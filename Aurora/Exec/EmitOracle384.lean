module

public import Aurora.Exec.WhirEncode

/-!
# C99 receiver for ordered WHIR openings

Emit the normalization constants from the shared additive basis. A verifier
query needs only the univariate coordinate and one field element per layer.
The Steiner frontier of up to 256 ordered rows is reduced in place in
caller-provided storage. Its cursor must consume the exact number of digests
given by the enclosing length-checked reader.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec

@[expose] def emitOracle384 : String :=
  r##"
static U whir_lch_factor(unsigned j) {
  static const U factors[]={
    "## ++ String.intercalate ",\n    " (Scaled.Lch.factors.toList.map fun x =>
      s!"UINT64_C({x})") ++ r##"
  };
  return j<sizeof factors/sizeof *factors?factors[j]:0;
}

/* One LCH step: normalize x^2 + x by its value on the next basis vector. */
static U whir_lch_next(U x,unsigned j) { return mul(mul(x,x)^x,whir_lch_factor(j)); }

static APRF_NOINLINE D384 whir_row384(const uint8_t *row,unsigned count) {
  U s[25]={UINT64_C(0x57485232)};
  unsigned pos=1;
  for(unsigned c=0;c<count;c++) {
    for(unsigned w=0;w<3;w++,row+=8) {
      s[pos++]^=le(row);
      if(pos==13) { keccak_f1600(s);pos=0; }
    }
  }
  s[pos]^=0x100;
  s[12]^=UINT64_C(1)<<63;
  s[13]^=0x100;
  keccak_f1600(s);
  return (D384){{s[0],s[1],s[2],s[3],s[4],s[5]}};
}

static APRF_NOINLINE D384 whir_row384_salted(const uint8_t *salt,const uint8_t *row,unsigned count) {
  U s[25]={UINT64_C(0x57485233)};
  unsigned pos=1;
  for(unsigned w=0;w<6;w++,salt+=8)s[pos++]^=le(salt);
  for(unsigned c=0;c<count;c++) {
    for(unsigned w=0;w<3;w++,row+=8) {
      s[pos++]^=le(row);
      if(pos==13) { keccak_f1600(s);pos=0; }
    }
  }
  s[pos]^=0x100;
  s[12]^=UINT64_C(1)<<63;
  s[13]^=0x100;
  keccak_f1600(s);
  return (D384){{s[0],s[1],s[2],s[3],s[4],s[5]}};
}

static APRF_NOINLINE D384 whir_parent384(const D384 *l,const D384 *r) {
  U s[25]={0};
  for(unsigned j=0;j<6;j++) { s[j]=l->x[j];s[j+6]=r->x[j]; }
  s[12]=UINT64_C(0x8000000000000001);
  keccak_f1600(s);
  return (D384){{s[0],s[1],s[2],s[3],s[4],s[5]}};
}

/* rows has count rows of symbols field elements, salts has count 48-byte leaf
   salts, idx the count checked positions in increasing order and aux has
   num_aux 48-byte digests. Positions are zero-based within a level. Adjacent
   siblings share one compression. Otherwise a node consumes the next auxiliary
   digest, level by level from the leaves. nodes and at each hold count entries
   of caller storage. */
static APRF_NOINLINE int whir_auth384(D384 root,unsigned h,const uint8_t *idx,unsigned count,
    const uint8_t *rows,const uint8_t *salts,unsigned symbols,const uint8_t *aux,U num_aux,
    D384 *nodes,U *at) {
  if(h<2||h>=64||!symbols||symbols>32||!count||count>WHIR_QUERIES||num_aux>(U)h*count)return 0;
  for(unsigned j=0;j<count;j++) {
    at[j]=le(idx+8*j);
    if(at[j]>=(UINT64_C(1)<<h)||(j&&at[j-1]>=at[j]))return 0;
    nodes[j]=whir_row384_salted(salts+48*(size_t)j,rows+24*(size_t)symbols*j,symbols);
  }
  for(unsigned level=0;level<h;level++) {
    unsigned dst=0;
    for(unsigned src=0;src<count;dst++) {
      U p=at[src];
      if(!(p&1)&&src+1<count&&at[src+1]==p+1) {
        nodes[dst]=whir_parent384(&nodes[src],&nodes[src+1]);
        src+=2;
      } else {
        if(!num_aux)return 0;
        D384 side=get384(aux);
        aux+=48; num_aux--;
        nodes[dst]=(p&1)?whir_parent384(&side,&nodes[src]):
                         whir_parent384(&nodes[src],&side);
        src++;
      }
      at[dst]=p>>1;
    }
    count=dst;
  }
  return !num_aux&&count==1&&at[0]==0&&eq384(root,nodes[0]);
}
"##

end Aurora.Exec
end
