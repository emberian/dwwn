module

public import Aurora.Target.ZeroGcC99Wasm
public import Aurora.Exec.EmitCircuit384
public import Aurora.Exec.SumcheckAndPcs

set_option autoImplicit false

public section

namespace Aurora.Exec

open Aurora.Core.Syntax Aurora.Target.NativeWasm

/-- The native two-input conservation check is used by the join-split verifier. -/
@[expose] def renderAprofHarness : String :=
  renderC99Verifier ⟨2, [.loadInput 0, .loadInput 1, .subWires 0 1, .assertZero 2], rfl⟩

/-- The closed profiles fix their public parameters. Generate the exact same
prefix as the Lean receiver, then hash the received payload in C. Neither
statement nor payload digest is included in the table. -/
@[expose] def fixtureEnvelopePrefixes : String :=
  let workloads : List ExecWorkloadId := [.w1StagedIsaBlock, .w2DreggFiJoinSplit, .w3Mxfp4MicroBlock]
  let modes : List ExecBackendMode := [.gentleWhirOpeningShipped, .akitaWhiteoutAjtai,
    .voleInTheHeadQuicksilver]
  String.join (workloads.flatMap fun w => modes.map fun m =>
    let hdr := Aurora.Target.Receiver.encodeEnvelopePrefix (runProver w m).envelope
    let words := String.intercalate "," (hdr.map fun x => "UINT64_C(" ++ toString x ++ ")")
    let tag := 4 * (workloadNumber w).toNat + (backendNumber m).toNat
    "  case " ++ toString tag ++ ": { static const U hdr[]={" ++ words ++
      "};pre=hdr;n=sizeof hdr/sizeof hdr[0];break;}\n")

@[expose] def emitC99AprofVerifier : String :=
  renderAprofHarness ++ r##"
/* APRF circuit proofs and closed fixtures. Wire buffers may be unaligned. No input pointer is cast. */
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
static APRF_NOINLINE size_t workload(unsigned id,U *v) {
  if(id==1) {
    v[0]=UINT64_C(0x123456789abcdeff)^37;v[1]=v[0]^704;v[2]=v[1]^1011;
    return 3;
  }
  if(id==2) {
    const U a[4]={83,57,49,84},bind=UINT64_C(0x504f4f4c3542494e);
    const U route=UINT64_C(0x504f4f4c35524f55);
    H cm[4],zero={{0}},asset=hash((U[]){route,42},2),key=hash((U[]){bind,73},2);
    H owner=parent((H){{bind,0,0,1}},key);
    for(unsigned i=0;i<4;i++){
      H salt=hash((U[]){11+i},1);
      cm[i]=parent(parent((H){{bind,a[i],0,0}},asset),parent(owner,salt));
    }
    H root=pool5_quad(cm[0],cm[1],zero,zero),empty=zero;
    for(unsigned level=1;level<16;level++) {
      empty=pool5_quad(empty,empty,empty,empty);
      root=pool5_quad(root,empty,empty,empty);
    }
    v[0]=a[0]+a[1];v[1]=a[2]+a[3]+5+2;
    if(aurora_verify_prog(v,2))return 0;
    putH(v+2,root);
    for(unsigned i=0;i<2;i++) {
      H spend_tag=parent((H){{route,i,0,1}},key);
      putH(v+6+4*i,parent(parent((H){{route,0,0,2}},cm[i]),spend_tag));
    }
    putH(v+14,cm[2]);putH(v+18,cm[3]);return 22;
  }
  static const int palette[16]={-12,-8,-6,-4,-3,-2,-1,0,0,1,2,3,4,6,8,12};
  int dot=0,xx=0,buckets[16]={0},svo=0;
  for(int i=0;i<32;i++){
    int x=palette[(5*i+3)%16],w=(7*i+1)%16;
    dot+=x*palette[w];xx+=x*x;buckets[w]+=x;
  }
  for(unsigned i=0;i<16;i++)svo+=buckets[i]*palette[i];
  if(dot!=svo || dot>4608 || dot<0)return 0;
  int q=dot*3/8,r=dot*3%8;
  q+=r>4 || (r==4 && (q&1));
  v[0]=8192+dot;v[1]=8192+svo;v[2]=8192+q;
  F blinded=first(hash((U[]){UINT64_C(0x4d58465034),32},2));blinded.x^=3;
  putF(v+3,blinded);H tap=hash(v+3,3);v[6]=(U)dot*tap.x[0]+(U)xx*tap.x[1];
  return 7;
}
/* Recompute the three closed fixtures in a streaming pass. There is no
   full padded array or heap of Merkle nodes on the stack. */
static F fixture_cell(const U *v,size_t n,H st,unsigned i) {
  if(i<48)return (F){i<n?v[i]:0,0,0};
  U pad[6]={0x504144,i};putH(pad+2,st);return first(hash(pad,6));
}
static APRF_NOINLINE int fixture_row(const U *v,size_t n,H st,unsigned i,
                                    const uint8_t *row,H *out) {
  U s[25]={0};unsigned at=0;
  for(unsigned col=0;col<16;col++){
    F t={0,0,0};
    for(int k=7;k>=0;k--)
      t=line(fixture_cell(v,n,st,16*k+col),t,(F){i,0,0});
    if(row && !eq(t,field_at(row,3*col)))return 0;
    at=absorb(s,at,t.x);at=absorb(s,at,t.y);at=absorb(s,at,t.z);
  }
  *out=finalize(s,at,256);
  return 1;
}
static APRF_NOINLINE int fixture_tree(const U *v,size_t n,H st,H root,
                                     const uint8_t *op,unsigned j) {
  H frontier[5];
  for(unsigned i=0;i<16;i++) {
    H h;unsigned level=0;
    const uint8_t *row=(i==j || i==j+1)?op+8*(1+48*(i-j)):NULL;
    if(!fixture_row(v,n,st,i,row,&h))return 0;
    for(unsigned node=i;;node>>=1,level++) {
      if(level>0 && level<4 && node==((j>>level)^1) &&
         !heq(h,hash_at(op,97+4*(level-1))))return 0;
      if(!(node&1)) {frontier[level]=h;break;}
      h=parent(frontier[level],h);
    }
  }
  return heq(frontier[4],root);
}
static APRF_NOINLINE int fixture_whir(const U *v,size_t n,H st,H root,const uint8_t *op) {
  U input[8];putH(input,st);putH(input+4,root);
  F r=challenge(input,8),r16=r;
  unsigned j=2*(r.x%8);
  if(le(op)!=j)return 0;
  const uint8_t *fold=op+8*109;
  /* Four adjacent-pair folds at r,r^2,r^4,r^8 equal Horner evaluation
     of each 16-coefficient block at r. */
  for(unsigned k=0;k<8;k++) {
    F a={0,0,0};
    for(int i=15;i>=0;i--)a=line(fixture_cell(v,n,st,16*k+i),a,r);
    if(!eq(a,field_at(fold,3*k)))return 0;
  }
  for(unsigned i=0;i<2;i++)
    if(!eq(horner_wire(op+8*(1+48*i),16,r),horner_wire(fold,8,(F){j+i,0,0})))return 0;
  for(unsigned i=0;i<4;i++)r16=gf192_mul(r16,r16);
  return eq(field_at(op,133),horner_wire(fold,8,r16));
}
typedef struct { U c[4]; } CycloModQ;
#define APRF_Q UINT64_C(65537)
static void multAdd(CycloModQ *t,CycloModQ a,CycloModQ b) {
  for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++) {
    unsigned k=(i+j)&3;U v=(a.c[i]*b.c[j])%APRF_Q;
    t->c[k]=(t->c[k]+(i+j>=4?APRF_Q-v:v))%APRF_Q;
  }
}
/* Two negacyclic rows over Z_65537[X]/(X^4+1). Check the wire
   representatives before modular multiplication, including the target. */
static APRF_NOINLINE int check_matrix(const U *ids,size_t n,const uint8_t *op) {
  U sq=0;
  CycloModQ t[2]={{{0}},{{0}}};
  for(unsigned j=0;j<n;j++) {
    CycloModQ z;
    for(unsigned i=0;i<4;i++){
      U x=le(op+8*(8+4*j+i));
      if(x>=APRF_Q)return 0;
      U norm=x<APRF_Q-x?x:APRF_Q-x;
      if(norm>32 || norm*2>=APRF_Q)return 0;
      sq+=norm*norm;z.c[i]=x;
    }
    U id=ids[j];
    for(unsigned i=0;i<2;i++){
      H col=hash((U[]){0x414a544149,j,id,i},4); CycloModQ a;
      for(unsigned k=0;k<4;k++)a.c[k]=col.x[k]%APRF_Q;
      multAdd(t+i,a,z);
    }
  }
  for(unsigned i=0;i<8;i++)if(t[i/4].c[i%4]!=le(op+8*i))return 0;
  return sq<=n*UINT64_C(4096);
}
static APRF_NOINLINE int fixture_ajtai(const U *cells,size_t n,H st,H root,const uint8_t *op) {
  U target[8];read_words(target,op,8);
  if(!heq(root,hash(target,8)))return 0;
  for(unsigned j=0;j<n;j++){
    U seed[7]={0x424f58,j,cells[j]};putH(seed+3,st);
    H mask=hash(seed,7);
    for(unsigned i=0;i<4;i++){
      if(le(op+8*(8+4*j+i))!=(mask.x[i]%63+APRF_Q-31+(i==0))%APRF_Q)return 0;
    }
  }
  return check_matrix(cells,n,op);
}
static H child(H seed,U side) {
  U w[6]={0x505247,side};putH(w+2,seed);return hash(w,6);
}
static APRF_NOINLINE int fixture_vole(F a,F b,H root,const uint8_t *op) {
  H lo=child(root,0),hi=child(root,1);
  F u=first(child(lo,0)),v=first(child(lo,1)),w=first(child(hi,0));
  F a0=field_at(op,0),a1=field_at(op,3),qa=field_at(op,6),qb=field_at(op,9),qc=field_at(op,12);
  if(!eq(a0,gf192_mul(u,v)) || !eq(a1,add(add(gf192_mul(u,b),gf192_mul(v,a)),w)))return 0;
  U t[10];putH(t,root);putF(t+4,a0);putF(t+7,a1);
  F d=challenge(t,10);
  return eq(qa,line(u,a,d)) && eq(qb,line(v,b,d)) && eq(qc,line(w,gf192_mul(a,b),d))
    && eq(line(gf192_mul(qa,qb),qc,d),line(a0,a1,d));
}
static APRF_NOINLINE int fixture_sumcheck(F a0,F b0,H st,H root,const uint8_t *msg,const uint8_t *seal) {
  U fs[24]={0x5345414c},*round=fs+9;
  putH(fs+1,st);putH(fs+5,root);read_words(round,msg,12);
  F a1=first(st),b1=first(root),da=add(a0,a1),db=add(b0,b1);
  F claim=getF(round),g0=getF(round+3),g2=getF(round+6),g3=getF(round+9);
  if(!eq(g0,gf192_mul(a0,b0))||!eq(g2,gf192_mul(da,db))||
     !eq(claim,add(g0,gf192_mul(a1,b1)))||!eq(g3,(F){0,0,0}))return 0;
  F x=challenge(fs+1,20),alpha=field_at(seal,0),t=field_at(seal,3),z=field_at(seal,6);
  if(!eq(alpha,first(hash(fs,21))))return 0;
  F aa=line(a0,da,x),bb=line(b0,db,x),g1=add(claim,add(g2,g3));
  F y=line(g0,line(g1,line(g2,g3,x),x),x);
  if(!eq(y,gf192_mul(aa,bb))||!eq(t,gf192_mul(alpha,bb)))return 0;
  putF(fs+21,t);F e=challenge(fs+1,23);
  return eq(z,line(alpha,aa,e)) && eq(gf192_mul(z,bb),line(t,y,e));
}
/* Consume each tag once, with exact fixed widths and no trailing bytes.
   The caller checks mode-specific sizes before reading either variable field. */
static int frames(const uint8_t *buf,size_t len,const uint8_t **p,size_t *sz) {
  if(!buf||len<26||len>=46080||buf[0]!=65||buf[1]!=80||buf[2]!=82||buf[3]!=70||buf[4]!=1)return 1;
  static const size_t fixed[5]={2,32,32,96,72};
  size_t pos=5;
  for(unsigned i=0;i<7;i++) {
    if(len-pos<3 || buf[pos]!=i+1)return 2;
    size_t s=buf[pos+1]+256u*buf[pos+2];pos+=3;
    if(s>len-pos || (i<5 ? s!=fixed[i] : s%8!=0))return 3;
    p[i]=buf+pos;sz[i]=s;pos+=s;
  }
  if(p[0][1]<1||p[0][1]>3)return 4;
  return pos==len?0:5;
}
/* Each nonempty fixture frame has fewer than 512 words. Its natural
   length therefore encodes as one limb, prefixed by the limb count. */
static unsigned fixture_frame(U s[25],unsigned i,const uint8_t *p,size_t n) {
  i=absorb(s,i,n?1:0);
  if(n)i=absorb(s,i,n);
  return absorb_wire(s,i,p,n);
}
static APRF_NOINLINE int fixture_tail(unsigned w,unsigned m,const uint8_t **p,size_t k) {
  const U *pre;size_t n;
  switch(4*w+m) {
"## ++ fixtureEnvelopePrefixes ++ r##"
  default:return 0;
  }
  U s[25]={UINT64_C("## ++ toString Aurora.Target.Receiver.envelopePayloadDomain ++ r##")};
  unsigned at=absorb_wire(s,1,p[2],4);
  at=fixture_frame(s,at,p[5],k);
  at=fixture_frame(s,at,p[3],12);
  H payload=finalize(s,fixture_frame(s,at,p[4],9),256);
  for(unsigned j=0;j<25;j++)s[j]=0;
  at=0;
  for(size_t j=0;j<n;j++)at=absorb(s,at,pre[j]);
  at=absorb_wire(s,at,p[1],4);
  for(unsigned j=0;j<4;j++)at=absorb(s,at,payload.x[j]);
  return heq(finalize(s,at,256),hash_at(p[6],0));
}
int aurora_verify_aprof(const uint8_t *buf,size_t len) {
  const uint8_t *p[7];size_t sz[7];
  int rc=frames(buf,len,p,sz);if(rc)return rc;
  unsigned w=p[0][0],m=p[0][1];
  if(w<1||w>3)return 4;
  size_t count=w==1?3:w==2?22:7;
  if(sz[5]!=(m==1?1088:m==2?64+32*count:120) || sz[6]!=32)return 3;
  U cells[24]={w,m};
  size_t n=workload(w,cells+2),k=sz[5]/8;
  if(!n)return 6;
  H st=hash(cells,2+n),root=hash_at(p[2],0);
  if(!heq(st,hash_at(p[1],0)))return 7;
  if(!fixture_tail(w,m,p,k))return 8;
  F a[2]={{0,0,0},{0,0,0}};
  for(size_t i=0;i<n;i++)a[i&1].x^=mul(cells[i+2],(i%16)+1);
  if(!fixture_sumcheck(a[0],a[1],st,root,p[3],p[4]))return 9;
  if(m==1)return !fixture_whir(cells+2,n,st,root,p[5]) ||
    !fixture_tree(cells+2,n,st,root,p[5],(unsigned)le(p[5]));
  if(m==2)return !fixture_ajtai(cells+2,n,st,root,p[5]);
  return !(heq(root,child(st,0)) && fixture_vole(a[0],a[1],root,p[5]));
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
  if(argc==2) {
    int rc=read_file(argv[1],buf,sizeof buf,&n);
    return rc?rc:aurora_verify_aprof(buf,n);
  }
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
