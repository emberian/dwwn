module

public import Aurora.Exec.WhirEncode

/-!
# C99 receiver for four disjoint WHIR queries

Emit the normalization constants from the shared additive basis. A verifier
query needs only the univariate coordinate and one field element per layer.
The Steiner frontier is reduced in place. Its cursor must consume the exact
number of digests given by the enclosing length-checked reader.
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

/* The high coset omits all points of the unshifted additive domain. */
static F whir_coset384(unsigned n,unsigned rate,U i,unsigned j) {
  if(j>=n||rate>=64||n>=64-rate)return (F){0,0,0};
  U x=i+(UINT64_C(1)<<(n+rate));
  for(unsigned k=0;k<j;k++) x=mul(mul(x,x)^x,whir_lch_factor(k));
  return (F){x,0,0};
}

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

static APRF_NOINLINE D384 whir_parent384(const D384 *l,const D384 *r) {
  U s[25]={0};
  for(unsigned j=0;j<6;j++) { s[j]=l->x[j];s[j+6]=r->x[j]; }
  s[12]=UINT64_C(0x8000000000000001);
  keccak_f1600(s);
  return (D384){{s[0],s[1],s[2],s[3],s[4],s[5]}};
}

/* rows has 4*width symbols and aux has num_aux 48-byte digests.
   Positions are zero-based within a level. Adjacent siblings share one
   compression. Otherwise each node needs exactly one auxiliary digest. */
static APRF_NOINLINE int whir_auth384(D384 root,unsigned h,const U indices[4],
    const uint8_t *rows,unsigned width,const uint8_t *aux,unsigned num_aux) {
  U p[4];
  D384 nodes[4];
  if(h<2||h>=64||!width||width>16||num_aux>4*h)return 0;
  for(unsigned j=0;j<4;j++) {
    p[j]=indices[j];
    if(p[j]>=(UINT64_C(1)<<h)||(j&&p[j-1]>=p[j]))return 0;
    nodes[j]=whir_row384(rows+24*width*j,width);
  }
  unsigned count=4;
  for(unsigned level=0;level<h;level++) {
    unsigned dst=0;
    for(unsigned src=0;src<count;dst++) {
      U at=p[src];
      if(!(at&1)&&src+1<count&&p[src+1]==at+1) {
        nodes[dst]=whir_parent384(&nodes[src],&nodes[src+1]);
        src+=2;
      } else {
        if(!num_aux)return 0;
        D384 side=get384(aux);
        aux+=48; num_aux--;
        nodes[dst]=(at&1)?whir_parent384(&side,&nodes[src]):
                          whir_parent384(&nodes[src],&side);
        src++;
      }
      p[dst]=at>>1;
    }
    count=dst;
  }
  return !num_aux&&count==1&&p[0]==0&&eq384(root,nodes[0]);
}
"##

end Aurora.Exec
end
