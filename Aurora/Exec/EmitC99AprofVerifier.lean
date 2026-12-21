module

public import Aurora.Target.ZeroGcC99Wasm
public import Aurora.Exec.EmitCircuit384

set_option autoImplicit false

public section

namespace Aurora.Exec

open Aurora.Core.Syntax Aurora.Target.NativeWasm

/-- Shared C99 prelude of the receiver: the native two-input conservation check. -/
@[expose] def renderAprofHarness : String :=
  renderC99Verifier ⟨2, [.loadInput 0, .loadInput 1, .subWires 0 1, .assertZero 2], rfl⟩

@[expose] def emitC99AprofVerifier : String :=
  renderAprofHarness ++ r##"
/* APRF circuit proofs. Wire buffers may be unaligned. No input pointer is cast. */
/* Keep unrelated profiles out of the same automatic frame. */
#if defined(__GNUC__) || defined(__clang__)
#define APRF_NOINLINE __attribute__((noinline))
#else
#define APRF_NOINLINE
#endif
typedef uint64_t U;
typedef struct { U x[4]; } H;
typedef struct { U x,y,z; } F;
static U le(const uint8_t *p) {
  U x=0;
  for (unsigned i=0;i<8;i++) x|=(U)p[i]<<(8*i);
  return x;
}
static U rol(U x,unsigned k) { return k ? (x<<k)|(x>>(64-k)) : x; }
static void keccak_f1600(U s[25]) {
  static const U rc[24]={
    1,0x8082,0x800000000000808a,0x8000000080008000,0x808b,0x80000001,
    0x8000000080008081,0x8000000000008009,0x8a,0x88,0x80008009,0x8000000a,
    0x8000808b,0x800000000000008b,0x8000000000008089,0x8000000000008003,
    0x8000000000008002,0x8000000000000080,0x800a,0x800000008000000a,
    0x8000000080008081,0x8000000000008080,0x80000001,0x8000000080008008};
  static const unsigned r[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
  for(unsigned a=0;a<24;a++) {
    U c[5],b[25];
    for(unsigned x=0;x<5;x++) c[x]=s[x]^s[x+5]^s[x+10]^s[x+15]^s[x+20];
    for(unsigned y=0;y<5;y++) for(unsigned x=0;x<5;x++) {
      unsigned j=x+5*y;
      b[y+5*((2*x+3*y)%5)]=rol(s[j]^c[(x+4)%5]^rol(c[(x+1)%5],1),r[j]);
    }
    for(unsigned i=0;i<25;i+=5) for(unsigned x=0;x<5;x++)
      s[i+x]=b[i+x]^((~b[i+(x+1)%5])&b[i+(x+2)%5]);
    s[0]^=rc[a];
  }
}
static unsigned absorb(U s[25],unsigned i,U w) {
  s[i++]^=w;
  if(i==17) { keccak_f1600(s);return 0; }
  return i;
}
static H finalize(U s[25],unsigned i,U tag) {
  s[i]^=tag;
  if(tag==6) s[17]^=6;
  else {
    s[16]^=UINT64_C(1)<<63;
    if(tag==256)s[17]^=256; /* leaf finalization, including a full last lane */
  }
  keccak_f1600(s);
  return (H){{s[0],s[1],s[2],s[3]}};
}
static APRF_NOINLINE H sponge(const U *p,size_t n,U tag) {
  U s[25]={0}; unsigned i=0;
  for(size_t j=0;j<n;j++)i=absorb(s,i,p[j]);
  return finalize(s,i,tag);
}
static H hash(const U *v,size_t n) { return sponge(v,n,256); }
static APRF_NOINLINE H parent(H a,H b) {
  U w[8];for(unsigned i=0;i<4;i++) {w[i]=a.x[i];w[4+i]=b.x[i];}
  return sponge(w,8,257);
}
/* Pool5 packs DRGQN5K, four 32-byte children and the 0x81 Keccak
   padding byte into one 136-byte rate block, in little-endian lanes. */
static H pool5_quad(H a,H b,H c,H d) {
  const H child[4]={a,b,c,d};
  U s[25]={UINT64_C(0x4b354e51475244)};
  for(unsigned i=0;i<16;i++) {
    U w=child[i/4].x[i%4];
    s[i]|=w<<56;
    s[i+1]=w>>8;
  }
  s[16]|=UINT64_C(0x81)<<56;
  keccak_f1600(s);
  return (H){{s[0],s[1],s[2],s[3]}};
}
static int heq(H a,H b) {
  U d=0;for(unsigned i=0;i<4;i++)d|=a.x[i]^b.x[i];return !d;
}
static void putH(U *p,H h) { for(unsigned i=0;i<4;i++)p[i]=h.x[i]; }
static F first(H h) { return (F){h.x[0],h.x[1],h.x[2]}; }
static F challenge(const U *v,size_t n) { return first(sponge(v,n,6)); }
static F add(F a,F b) { return (F){a.x^b.x,a.y^b.y,a.z^b.z}; }
static int eq(F a,F b) { return a.x==b.x && a.y==b.y && a.z==b.z; }
static F getF(const U *v) { return (F){v[0],v[1],v[2]}; }
static void putF(U *v,F a) { v[0]=a.x;v[1]=a.y;v[2]=a.z; }
static void clmul64(U a,U b,U *lo,U *hi) {
#if defined(__PCLMUL__) && (defined(__GNUC__) || defined(__clang__))
  /* The builtin needs no intrinsic header and hence no hosted library. */
  typedef long long pair64 __attribute__((vector_size(16)));
  pair64 p=__builtin_ia32_pclmulqdq128((pair64){(long long)a,0},(pair64){(long long)b,0},0);
  *lo=(U)p[0];*hi=(U)p[1];
#else
  U l=0,h=0;
  /* Four independent masked terms per nibble, as in clmul64Nibble.
     The two right shifts split at bit 63 to avoid a shift by 64. */
  for(unsigned i=0;i<64;i+=4) {
    for(unsigned j=i;j<i+4;j++) {
      U mask=0-((a>>j)&1);
      l^=(b<<j)&mask;
      h^=((b>>1)>>(63-j))&mask;
    }
  }
  *lo=l;*hi=h;
#endif
}
static U reduce_0x1b(U l,U h) {
  U t=(h>>60)^(h>>61)^(h>>63);
  h^=t;return l^h^(h<<1)^(h<<3)^(h<<4);
}
static U mul(U a,U b) { U l,h; clmul64(a,b,&l,&h);return reduce_0x1b(l,h); }
static F gf192_mul(F a,F b) {
  U x=mul(a.x,b.x),y=mul(a.y,b.y),z=mul(a.z,b.z);
  U xy=mul(a.x^a.y,b.x^b.y)^x^y,xz=mul(a.x^a.z,b.x^b.z)^x^z,yz=mul(a.y^a.z,b.y^b.z)^y^z;
  return (F){x^yz,xy^yz^z,xz^y^z};
}
static F line(F a,F b,F x) { return add(a,gf192_mul(b,x)); }
/* Fixed-width accesses after the exact framing checks. Read large fields
   directly from the buffer, without allocating a second transcript. */
static void read_words(U *out,const uint8_t *p,size_t n) {
  for(size_t i=0;i<n;i++)out[i]=le(p+8*i);
}
static F field_at(const uint8_t *p,unsigned off) {
  F a; p+=8*off;
  a.x=le(p);a.y=le(p+8);a.z=le(p+16);
  return a;
}
static H hash_at(const uint8_t *p,unsigned off) {
  H h;read_words(h.x,p+8*off,4);return h;
}
static unsigned absorb_wire(U s[25],unsigned i,const uint8_t *p,size_t n) {
  for(size_t j=0;j<n;j++)i=absorb(s,i,le(p+8*j));
  return i;
}
static F horner_wire(const uint8_t *p,unsigned n,F x) {
  F y={0,0,0};
  while(n)y=line(field_at(p,3*(--n)),y,x);
  return y;
}
"## ++ emitCircuit384 ++ r##"
#ifdef AURORA_APROF_MAIN
#include <stdio.h>
#include <string.h>
/* The APIs above have no file I/O. The single-shot hosted driver reserves
   both input buffers statically and rejects bytes beyond either limit. */
#if SIZE_MAX < 524288UL
#define APRF_INPUT_LIMIT SIZE_MAX
#else
#define APRF_INPUT_LIMIT 524288UL
#endif
static int read_file(const char *path,uint8_t *buf,size_t cap,size_t *len) {
  FILE *fp=fopen(path,"rb");if(!fp)return 66;
  *len=fread(buf,1,cap,fp);
  int extra=(*len==cap && fgetc(fp)!=EOF);
  int err=ferror(fp);fclose(fp);
  return err?74:extra;
}
int main(int argc,char **argv) {
  static uint8_t buf[46080u],stmt[APRF_INPUT_LIMIT];
  size_t n,s;
  if(argc!=5)return 64;
  unsigned i=!strcmp(argv[1],"--dynamic-stmt")?1:3, j=4-i;
  if(strcmp(argv[i],"--dynamic-stmt") || strcmp(argv[j],"--proof"))return 64;
  int rc=read_file(argv[i+1],stmt,sizeof stmt,&s);
  if(rc)return rc;
  rc=read_file(argv[j+1],buf,sizeof buf,&n);
  return rc?rc:aurora_verify_circuit384(stmt,s,buf,n);
}
#endif
"##

end Aurora.Exec

end
