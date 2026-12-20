module

set_option autoImplicit false
public section
namespace Aurora.Exec

/-- C99 replay of Scaled384.verifySteps for the single packed circuit table.
The initial linear functional and each later evaluation constraint use the
same ordered sequence of folding challenges. At most 14 folds are required
by the circuit profile (4096 wires, 12 rounds and 7 final masks). -/
@[expose] def emitWhir384 : String :=
  r##"
/* Each nonterminal round group adds five equality polynomials. Keep their
   defining points compactly and evaluate them when all challenges are known. */
typedef struct {
  F outside,beta;
  U ix[4];
  unsigned n,rate;
} WHIRPoints;
typedef struct {
  F rs[14];
  WHIRPoints points[4];
  U answers[12];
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

/* Evaluate the DEEP and four shifted code constraints at their shared
   suffix of the folding point. Gruen.advance multiplies by (1+x+r). */
static APRF_NOINLINE F whir384_extend_weight(F acc,const WHIRPoints *p,const F *rs) {
  F coeff=p->beta;
  for(unsigned i=0;i<5;i++) {
    F w=coeff,z=p->outside;
    for(unsigned j=0;j<p->n;j++) {
      F x;
      if(i) x=whir_coset384(p->n,p->rate,p->ix[i-1],j);
      else {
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

/* Folded root precedes the OOD draw. Bind the answer before sampling
   any of the four positions. Each occupies its own disjoint stratum. */
static APRF_NOINLINE int whir384_queries(WHIRPoints *p,D384 *seed,
                                        const uint8_t *stage,const uint8_t *idx) {
  U words[6];
  read_words(words,stage,6);
  D384 draw=fs384(*seed,0x4f4f44,words,6);
  p->outside=sample384(draw);
  if(!p->outside.z)p->outside.z=1;
  read_words(words,stage+48,3);
  *seed=fs384(draw,0x594f4f44,words,3);
  U block=UINT64_C(1)<<(p->n+p->rate-2);
  for(unsigned i=0;i<4;i++) {
    U ordinal=i;
    D384 index=fs384(*seed,0x515259,&ordinal,1);
    p->ix[i]=ordinal*block+index.x[0]%block;
    if(p->ix[i]!=le(idx+8*i))return 0;
  }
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

static APRF_NOINLINE int whir384(const uint8_t *buf,size_t bytes,unsigned m,
                                 D384 seed,D384 root,F v,const CLinear *linear,
                                 WHIRScratch *sc) {
  if(m<8 || m>14)return 0;
  unsigned used=0,step=0;
  while(used<m) {
    unsigned k=m-used<4?m-used:4, n=m-used-k;
    unsigned width=1u<<k, rate=2+step, h=n+rate;
    /* Messages, root, OOD, four rows, four indices and sibling count. */
    size_t fixed=48*k+72+96*width+40;
    if(bytes<fixed)return 0;
    const uint8_t *stage=buf+48*k,*rows=stage+72,*idx=rows+96*width;
    U count=le(idx+32);
    if(count>4*h || count>(bytes-fixed)/48)return 0;
    WHIRPoints *p=&sc->points[step];
    p->n=n;p->rate=rate;
    F *rs=sc->rs+used;
    whir384_rounds(&seed,&v,rs,buf,k);
    if(!whir384_queries(p,&seed,stage,idx))return 0;
    if(!whir_auth384(root,h,p->ix,rows,width,buf+fixed,(unsigned)count))return 0;
    root=get384(stage);
    F ood=field_at(stage,6);
    for(unsigned i=0;i<4;i++) {
      F y=whir384_fold(rows+24*width*i,k,rs);
      if(!n && !eq(y,ood))return 0;
      putF(sc->answers+3*i,y);
    }
    size_t size=fixed+48*(size_t)count;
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
    /* Extend in the order OOD, then the four authenticated answers. */
    seed=fs384(seed,0x424154,sc->answers,12);
    p->beta=sample384(seed);
    F coeff=p->beta;
    v=line(v,coeff,ood);
    for(unsigned i=0;i<4;i++) {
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
