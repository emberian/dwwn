module

public import Aurora.Exec.EmitOracle384
public import Aurora.Exec.EmitCircuitLinear
public import Aurora.Exec.EmitWhir384
public import Aurora.Exec.CircuitCodec

set_option autoImplicit false
public section
namespace Aurora.Exec

open Aurora.Exec.Circuit384 in
/-- The receiver's size constants, printed from the definitions the Lean
verifier uses: the largest admitted query exponent, the statement caps, the
reader's byte cap and the worst-case proof size at the shipped budget. -/
@[expose] def emitCircuitLimits : String :=
  s!"
/* Largest admitted query exponent: a stage opens at most 2^{shippedLogQueries} rows. */
#define APRF_LOG_QUERIES {shippedLogQueries}u
/* Largest number of wires, inputs or rows, and the longest statement. */
#define APRF_BANK {CircuitDynamicStatement.transportBank}u
#define APRF_STATEMENT_WORDS {CircuitDynamicStatement.transportWords}ul
#define WHIR_QUERIES (1u<<APRF_LOG_QUERIES)
/* A proof of this many bytes or more is refused before any other read. */
#define APRF_PROOF_LIMIT {circuitProofMaxBytes}ul
/* No accepted proof is longer than this at the largest query budget. */
#define APRF_PROOF_MAX {Wire.transportProofBytes (2^shippedLogQueries)}ul
"

/-- Freestanding circuit verifier. This fragment follows the shared field
and Keccak operations in the APRF translation unit. -/
@[expose] def emitCircuit384 : String := emitCircuitLimits ++ r##"
/* Circuit profile. A transcript frame is a protocol tag, a label, payload
   word count, all six words of the previous digest and the payload itself. */
typedef struct { U x[6]; } D384;
static D384 get384(const uint8_t *p) {
  D384 h;
  read_words(h.x,p,6);
  return h;
}
static int eq384(D384 a,D384 b) {
  U d=0;
  for(unsigned i=0;i<6;i++)d|=a.x[i]^b.x[i];
  return !d;
}
static F sample384(D384 d) { return getF(d.x); }
static void fs384_begin(U s[25],D384 seed,U label,size_t n) {
  s[0]=UINT64_C(0x324653525541);
  s[1]=label;s[2]=(U)n;
  for(unsigned i=0;i<6;i++)s[3+i]=seed.x[i];
  for(unsigned i=9;i<25;i++)s[i]=0;
}
static D384 fs384_end(U s[25],unsigned i) {
  s[i]^=6;s[17]^=6;
  keccak_f1600(s);
  return (D384){{s[0],s[1],s[2],s[3],s[4],s[5]}};
}
static APRF_NOINLINE D384 fs384(D384 seed,U label,const U *ws,size_t n) {
  U s[25];unsigned i=9;
  fs384_begin(s,seed,label,n);
  for(size_t j=0;j<n;j++)i=absorb(s,i,ws[j]);
  return fs384_end(s,i);
}
static APRF_NOINLINE D384 fs384_wire(D384 seed,U label,const uint8_t *p,size_t n) {
  U s[25];
  fs384_begin(s,seed,label,n);
  return fs384_end(s,absorb_wire(s,9,p,n));
}
"## ++ emitOracle384 ++ emitCircuitLinear ++ emitWhir384 ++ r##"
/* No recursive calls or input-sized allocations. All counts are compared
   with the remaining word count before conversion to a native index. */
static APRF_NOINLINE int c384_shell(const uint8_t **cursor,size_t *left,U count) {
  const uint8_t *p=*cursor;
  size_t rem=*left;
  if(count>rem/9)return 0;
  for(U j=0;j<count;j++) {
    if(rem<9)return 0;
    U tag=le(p);
    H leaf=hash_at(p,1),root=hash_at(p,5);
    rem-=9;p+=72;
    if(tag==2) {
      if(!rem)return 0;
      U depth=le(p);
      rem--;p+=8;
      if(depth>64 || depth>rem/5)return 0;
      for(U k=0;k<depth;k++) {
        H sib=hash_at(p,0);
        U right=le(p+32);
        if(right>1)return 0;
        leaf=right?parent(leaf,sib):parent(sib,leaf);
        rem-=5;p+=40;
      }
    } else if(tag!=1 && (tag<3 || tag>5))return 0;
    /* Tags 1, 3, 4 and 5 are the four boundary kinds: two equal digests. */
    if(!heq(leaf,root))return 0;
  }
  *cursor=p;*left=rem;
  return 1;
}
static unsigned c384_log(unsigned n) {
  unsigned d=0;
  while(n>1){n=(n+1)/2;d++;}
  return d;
}
/* Header: magic, wires, public inputs, rows, shell operations, query exponent. */
static APRF_NOINLINE int c384_statement(const uint8_t *p,size_t bytes,CLinear *c) {
  if(!p||bytes<48||bytes%8||bytes/8>APRF_STATEMENT_WORDS||
     le(p)!=UINT64_C(0x33534d54525541))return 0;
  U wires=le(p+8),inputs=le(p+16),rows=le(p+24),ops=le(p+32),logq=le(p+40);
  size_t left=bytes/8-6;
  if(wires>APRF_BANK||inputs>APRF_BANK||rows>APRF_BANK||logq>APRF_LOG_QUERIES||inputs>left/3)return 0;
  c->count=(unsigned)rows;c->n=(unsigned)wires;c->logq=(unsigned)logq;
  c->d=c384_log(c->count);
  c->pub=p+48;
  p=c->pub+24*(size_t)inputs;
  left-=3*(size_t)inputs;
  if(!c384_shell(&p,&left,ops))return 0;
  c->rows=p;
  /* Three affine forms per row. Their two coefficient banks use
     independent public and private index spaces. */
  for(unsigned i=0;i<3*c->count;i++) {
    if(left<5)return 0;
    U a=le(p+24),b=le(p+32);
    left-=5;p+=40;
    if(a>left/4||b>left/4-a)return 0;
    for(U j=0;j<a+b;j++) {
      if(le(p)>=(j<a?inputs:wires))return 0;
      p+=32;
    }
    left-=4*(size_t)(a+b);
  }
  return !left;
}

/* In characteristic two, the omitted coefficient is s + g2 + g3. */
static APRF_NOINLINE F c384_cubic(F s,const uint8_t *p,F x) {
  F g0=field_at(p,0),g2=field_at(p,3),g3=field_at(p,6);
  F g1=add(s,add(g2,g3));
  return line(g0,line(g1,line(g2,g3,x),x),x);
}

/* Record the challenges for the public linear functional, never accept
   challenges supplied by the proof. The equality factor simplifies to
   (1+x)(1+tau)+x*tau = 1+x+tau over the binary field. */
static APRF_NOINLINE int c384_zerocheck(CLinear *c,F *xs,const uint8_t *p,
                                       D384 init,D384 *last) {
  D384 seed=init;
  const F one={1,0,0};
  F s={0,0,0},w=one;
  for(unsigned i=0;i<c->d;i++) {
    U index=i;
    F tau=sample384(fs384(init,UINT64_C(0x544155),&index,1));
    seed=fs384_wire(seed,UINT64_C(0x43554249),p,9);
    xs[i]=sample384(seed);
    w=gf192_mul(w,add(one,add(xs[i],tau)));
    s=c384_cubic(s,p,xs[i]);
    p+=72;
  }
  c->xs=xs;c->w=w;c->opening=p;
  F residual=add(gf192_mul(field_at(p,0),field_at(p,3)),field_at(p,6));
  if(!eq(s,line(field_at(p,9),w,residual)))return 0;
  seed=fs384_wire(seed,UINT64_C(0x5345414c),p,18);
  c->e=sample384(seed);
  seed=fs384_wire(seed,UINT64_C(0x42415443),p+144,6);
  c->beta=sample384(seed);
  c->sigma=field_at(p,24);
  *last=fs384_wire(seed,UINT64_C(0x4d534b),p+192,3);
  c->gamma=sample384(*last);
  if(!c->gamma.z)c->gamma.z=1;
  return 1;
}

/* All working storage of one verification that grows with the query
   budget: the Merkle frontier, its positions and the shifted answers of one
   stage at WHIR_QUERIES rows. Nothing here is sized by the proof. */
typedef struct {
  CLinear linear;
  F xs[14];
  WHIRScratch whir;
  D384 root,seed;
} AuroraCircuit384Scratch;

/* Keep the duplex and WHIR scratch frames disjoint. */
static APRF_NOINLINE int c384_prepare(const uint8_t *stmt,size_t stmtlen,
                                     const uint8_t *proof,size_t prooflen,
                                     AuroraCircuit384Scratch *tmp) {
  if(!tmp||!proof||prooflen>=APRF_PROOF_LIMIT||prooflen%8||prooflen<40*8||
     le(proof)!=UINT64_C(0x335046525541))return 1;
  CLinear *c=&tmp->linear;
  if(!c384_statement(stmt,stmtlen,c))return 2;
  if(prooflen<8*(40+9*c->d))return 3;
  D384 st=fs384_wire((D384){{0}},UINT64_C(0x53544d54),stmt,stmtlen/8);
  if(!eq384(st,get384(proof+8)))return 4;
  tmp->root=get384(proof+56);
  D384 init=fs384(st,UINT64_C(0x524f4f54),tmp->root.x,6);
  return c384_zerocheck(c,tmp->xs,proof+104,init,&tmp->seed)?0:5;
}

static inline int c384_verify_core(const uint8_t *stmt,size_t stmtlen,
                                   const uint8_t *proof,size_t prooflen,
                                   AuroraCircuit384Scratch *tmp,int allow_test) {
  int rc=c384_prepare(stmt,stmtlen,proof,prooflen,tmp);
  if(rc)return rc;
  CLinear *c=&tmp->linear;
  if(!allow_test && c->logq!=APRF_LOG_QUERIES)return 2;
  size_t header=8*(40+9*c->d);
  unsigned m=1+c384_log(c->n+3*c->d+7);
  if(m<8)m=8;
  if(m<c->logq+5)m=c->logq+5;
  F offset=line(c384_offset(c),c->gamma,c->sigma);
  return whir384(proof+header,prooflen-header,m,c->logq,tmp->seed,tmp->root,offset,c,
                 &tmp->whir)?0:6;
}

/* Reentrant shipped-profile entry point: enforces logq == APRF_LOG_QUERIES
   (256 queries per stage). Supply a distinct workspace per concurrent call.
   The workspace must not overlap the statement or proof bytes. */
int aurora_verify_circuit384_with_scratch(const uint8_t *stmt,size_t stmtlen,
                                         const uint8_t *proof,size_t prooflen,
                                         AuroraCircuit384Scratch *tmp) {
  return c384_verify_core(stmt,stmtlen,proof,prooflen,tmp,0);
}

/* Reentrant test-profile entry point: accepts any 0 <= logq <= APRF_LOG_QUERIES. */
int aurora_verify_circuit384_allow_test_with_scratch(const uint8_t *stmt,size_t stmtlen,
                                                     const uint8_t *proof,size_t prooflen,
                                                     AuroraCircuit384Scratch *tmp) {
  return c384_verify_core(stmt,stmtlen,proof,prooflen,tmp,1);
}

#if defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L
static _Thread_local AuroraCircuit384Scratch c384_tls_scratch;
#elif defined(__GNUC__) || defined(__clang__)
static __thread AuroraCircuit384Scratch c384_tls_scratch;
#else
static AuroraCircuit384Scratch c384_tls_scratch;
#endif

/* Convenience shipped-profile entry point (enforces logq == APRF_LOG_QUERIES).
   Use the caller-owned API for nested calls or on hosts without thread-local storage. */
int aurora_verify_circuit384(const uint8_t *stmt,size_t stmtlen,
                             const uint8_t *proof,size_t prooflen) {
  return aurora_verify_circuit384_with_scratch(stmt,stmtlen,proof,prooflen,&c384_tls_scratch);
}

/* Convenience test-profile entry point (accepts any 0 <= logq <= APRF_LOG_QUERIES). */
int aurora_verify_circuit384_allow_test(const uint8_t *stmt,size_t stmtlen,
                                        const uint8_t *proof,size_t prooflen) {
  return aurora_verify_circuit384_allow_test_with_scratch(stmt,stmtlen,proof,prooflen,
                                                          &c384_tls_scratch);
}
"##

end Aurora.Exec
end
