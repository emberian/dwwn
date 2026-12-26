module

set_option autoImplicit false
public section
namespace Aurora.Exec

/-- C99 replay of Scaled384.verifyScheduled for the single packed circuit table.
The initial linear functional and each later evaluation constraint use the
same ordered sequence of folding challenges. At most 16 folds are required
by the circuit profile (16384 wires, 14 rounds and 7 final masks). A stage
opens `min(2^logq, 2^(n+rate))` rows, as `Scaled384.stageCount` does; the
shifted answers, the Merkle frontier and its positions live in the caller's
scratch, sized for the shipped 256 rows. -/
@[expose] def emitWhir384 : String :=
  r##"
/* Each nonterminal stage adds one equality polynomial for the DEEP point and
   one per opened row. Keep the defining data compactly and evaluate them
   when all challenges are known. idx points at the stage's checked index
   words inside the proof. */
typedef struct {
  F outside,beta;
  const uint8_t *idx;
  unsigned n,rate,count;
} WHIRPoints;
typedef struct {
  F rs[16];
  WHIRPoints points[4];
  U answers[3*WHIR_QUERIES];
  D384 nodes[WHIR_QUERIES];
  U at[WHIR_QUERIES];
} WHIRScratch;

/* MLE of the authenticated row. Adjacent pairs differ in the low bit. */
static APRF_NOINLINE F whir384_fold(const uint8_t *row,unsigned k,const F *rs) {
  F left[4];
  unsigned width=1u<<k;
  for(unsigned i=0;i<width;i++) {
    F v=field_at(row,3*i);
    unsigned j=0;
    while((i>>j)&1u) {
      v=line(left[j],add(left[j],v),rs[j]);
      ++j;
    }
    if(j==k)return v;
    left[j]=v;
  }
  return (F){0,0,0};
}

/* Evaluate the DEEP and the count shifted code constraints at their shared
   suffix of the folding point, with coefficients beta, beta^2, ... in the
   order they were added. Gruen.advance multiplies by (1+x+r). The opened
   row i sits at the upper-half position i + 2^(n+rate) of the additive
   domain, a subfield element. */
static APRF_NOINLINE F whir384_extend_weight(F acc,const WHIRPoints *p,const F *rs) {
  F coeff=p->beta;
  for(unsigned i=0;i<=p->count;i++) {
    F w=coeff,z=p->outside;
    U c=i?le(p->idx+8*(i-1))+(UINT64_C(1)<<(p->n+p->rate)):0;
    for(unsigned j=0;j<p->n;j++) {
      F x;
      if(i) {
        x=(F){c,0,0};
        c=whir_lch_next(c,j);
      } else {
        x=z;
        if(j+1<p->n) {
          F t=add(gf192_mul(z,z),z);
          U scale=whir_lch_factor(j);
          z=(F){mul(scale,t.x),mul(scale,t.y),mul(scale,t.z)};
        }
      }
      x.x^=1;
      w=gf192_mul(w,add(x,rs[j]));
    }
    acc=add(acc,w);
    coeff=gf192_mul(coeff,p->beta);
  }
  return acc;
}

/* Folded root precedes the OOD draw. Bind the answer before sampling any
   position. Row i occupies its own stratum of 2^(n+rate)/count positions;
   when the stage opens the whole domain the strata are single rows and no
   word is drawn. The index words of the proof must equal the derived ones. */
static APRF_NOINLINE int whir384_queries(WHIRPoints *p,D384 *seed,
                                        const uint8_t *stage,const uint8_t *idx) {
  U words[6];
  read_words(words,stage,6);
  D384 draw=fs384(*seed,0x4f4f44,words,6);
  p->outside=sample384(draw);
  if(!p->outside.z)p->outside.z=1;
  read_words(words,stage+48,3);
  *seed=fs384(draw,0x594f4f44,words,3);
  U block=(UINT64_C(1)<<(p->n+p->rate))/p->count;
  for(unsigned i=0;i<p->count;i++) {
    U ordinal=i,at=ordinal*block;
    if(block>1) {
      D384 word=fs384(*seed,0x515259,&ordinal,1);
      at+=word.x[0]%block;
    }
    if(at!=le(idx+8*i))return 0;
  }
  p->idx=idx;
  return 1;
}

/* k Gruen pairs. In characteristic two g1 = claim + g2. */
static APRF_NOINLINE void whir384_rounds(D384 *seed,F *v,F *rs,
                                         const uint8_t *buf,unsigned k) {
  for(unsigned j=0;j<k;j++) {
    U words[6];
    read_words(words,buf+48*j,6);
    *seed=fs384(*seed,0x53554348,words,6);
    F a=getF(words),b=getF(words+3);
    rs[j]=sample384(*seed);
    *v=line(a,line(add(*v,b),b,rs[j]),rs[j]);
  }
}

/* logq is the statement's query budget. No word of the proof selects the
   number of stages, the rows opened by a stage or the height of its tree. */
static APRF_NOINLINE int whir384(const uint8_t *buf,size_t bytes,unsigned m,unsigned logq,
                                 D384 seed,D384 root,F v,const CLinear *linear,
                                 WHIRScratch *sc) {
  if(m<8 || m>16 || logq>APRF_LOG_QUERIES)return 0;
  unsigned used=0,step=0;
  while(used<m) {
    unsigned k=m-used<4?m-used:4, n=m-used-k;
    unsigned width=1u<<k, tables=step?1u:2u, symbols=tables*width;
    unsigned rate=2+step, h=n+rate;
    unsigned count=1u<<(logq<h?logq:h);
    /* Messages, root, OOD, count rows, count salts, count indices and sibling count. */
    size_t row=24*(size_t)symbols;
    size_t fixed=48*k+72+(row+48+8)*count+8;
    if(bytes<fixed)return 0;
    const uint8_t *stage=buf+48*k,*rows=stage+72,*salts=rows+row*count,*idx=salts+48*(size_t)count;
    U aux=le(idx+8*count);
    if(aux>(U)h*count || aux>(bytes-fixed)/48)return 0;
    WHIRPoints *p=&sc->points[step];
    p->n=n;p->rate=rate;p->count=count;
    F *rs=sc->rs+used;
    whir384_rounds(&seed,&v,rs,buf,k);
    if(!whir384_queries(p,&seed,stage,idx))return 0;
    if(!whir_auth384(root,h,idx,count,rows,salts,symbols,buf+fixed,aux,sc->nodes,sc->at))return 0;
    root=get384(stage);
    F ood=field_at(stage,6);
    for(unsigned i=0;i<count;i++) {
      F y=whir384_fold(rows+row*i,k,rs);
      if(!step)y=line(y,linear->gamma,whir384_fold(rows+row*i+24*(size_t)width,k,rs));
      if(!n && !eq(y,ood))return 0;
      putF(sc->answers+3*i,y);
    }
    size_t size=fixed+48*(size_t)aux;
    bytes-=size;
    buf+=size;
    if(!n) {
      if(bytes || !eq384(root,whir_row384(stage+48,1)))return 0;
      F weight=c384_weight(linear,sc->rs,m);
      for(unsigned i=0;i<step;i++) {
        const WHIRPoints *prev=&sc->points[i];
        weight=whir384_extend_weight(weight,prev,sc->rs+(m-prev->n));
      }
      return eq(v,gf192_mul(weight,ood));
    }
    /* Extend in the order OOD, then the authenticated answers. */
    seed=fs384(seed,0x424154,sc->answers,3*(size_t)count);
    p->beta=sample384(seed);
    F coeff=p->beta;
    v=line(v,coeff,ood);
    for(unsigned i=0;i<count;i++) {
      coeff=gf192_mul(coeff,p->beta);
      v=line(v,coeff,getF(sc->answers+3*i));
    }
    used+=k;
    ++step;
  }
  return 0;
}
"##

end Aurora.Exec
end
