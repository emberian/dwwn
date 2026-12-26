module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Init

set_option autoImplicit false

public section

namespace Aurora.Exec

/-- Freestanding evaluation of the six public linear constraints in
`Circuit384.batch`. The constant coefficient becomes the initial claim.
For the terminal check each committed cell is replaced by its Boolean
basis polynomial evaluated at the full WHIR challenge vector. The verifier
streams sparse terms directly from the validated statement. -/
@[expose] def emitCircuitLinear : String := r##"
/* pub, rows and opening are slices of already checked frames. All indices
   and term counts have passed the statement parser's range checks. */
typedef struct {
  const uint8_t *pub, *rows, *opening;
  unsigned n, count, d, logq;
  const F *xs;
  F w, e, beta, sigma, gamma;
} CLinear;

/* Little-endian address, first challenge for the low bit. */
static APRF_NOINLINE F c384_basis(const F *xs,unsigned d,unsigned i) {
  F v={1,0,0};
  for(unsigned j=0;j<d;j++,i>>=1) {
    F t=xs[j];
    t.x^=1u^(i&1u);
    v=gf192_mul(v,t);
  }
  return v;
}

/* For the offset pass (rs == NULL), read only constants and public terms.
   Otherwise evaluate just the wire coefficients at the terminal point. */
static APRF_NOINLINE void c384_columns(const CLinear *c,const F *rs,unsigned m,F out[3]) {
  const uint8_t *p=c->rows;
  out[0]=out[1]=out[2]=(F){0,0,0};
  for(unsigned i=0;i<c->count;i++) {
    F basis=c384_basis(c->xs,c->d,i);
    for(unsigned j=0;j<3;j++) {
      size_t ni=(size_t)le(p+24), nw=(size_t)le(p+32);
      F t=rs?(F){0,0,0}:field_at(p,0);
      p+=40;
      const uint8_t *end=p+32*(ni+nw);
      if(rs)p+=32*ni;
      for(size_t k=rs?nw:ni;k;k--,p+=32) {
        unsigned index=(unsigned)le(p);
        F value=rs?c384_basis(rs,m,index):field_at(c->pub+(size_t)index*24,0);
        t=line(t,field_at(p,1),value);
      }
      p=end;
      out[j]=line(out[j],basis,t);
    }
  }
}

/* The pad-claim recurrence starts at zero. Its three coefficients in
   round i are 1, x+x^2, x+x^3, and the previous claim is scaled by x. */
static APRF_NOINLINE F c384_mask(const CLinear *c,const F *rs,unsigned m) {
  F v={0,0,0};
  for(unsigned i=0;i<c->d;i++) {
    unsigned j=c->n+3*i;
    F x=c->xs[i],x2=gf192_mul(x,x);
    v=line(c384_basis(rs,m,j),x,v);
    v=line(v,add(x,x2),c384_basis(rs,m,j+1));
    v=line(v,line(x,x,x2),c384_basis(rs,m,j+2));
  }
  return v;
}

/* The offsets in opening are three hats, correction, k0, k1, ra, rb.
   The two nonces are committed at base+5 and base+6. */
static APRF_NOINLINE F c384_product(const CLinear *c,const F *rs,unsigned m,F col,F mask) {
  const uint8_t *p=c->opening;
  F u,v;
  if(rs) {
    unsigned j=c->n+3*c->d+5;
    u=line(c384_basis(rs,m,j),c->e,c384_basis(rs,m,j+1));
    v=mask;
  } else {
    u=line(field_at(p,12),c->e,field_at(p,15));
    u=line(u,c->w,gf192_mul(field_at(p,18),field_at(p,21)));
    v=line(field_at(p,9),c->w,line(field_at(p,6),field_at(p,0),field_at(p,3)));
  }
  return line(u,gf192_mul(c->e,c->e),line(v,c->w,col));
}

static APRF_NOINLINE F c384_batch(const CLinear *c,const F *rs,unsigned m) {
  F col[3];
  c384_columns(c,rs,m,col);
  F mask=rs?c384_mask(c,rs,m):(F){0,0,0};
  F acc=c384_product(c,rs,m,col[2],mask);
  /* Horner order evaluates the six residuals with weights 1 through beta^5. */
  for(unsigned i=5;i>0;i--) {
    unsigned j=i-1;
    F pad=rs?c384_basis(rs,m,c->n+3*c->d+j):field_at(c->opening,j<3?3*j:3*j+9);
    F v=j<3?col[j]:gf192_mul(c->e,col[j-3]);
    acc=line(add(v,pad),c->beta,acc);
  }
  return acc;
}

static F c384_offset(const CLinear *linear) {
  return c384_batch(linear,NULL,0);
}
static F c384_weight(const CLinear *linear,const F *rs,unsigned m) {
  return c384_batch(linear,rs,m);
}
"##

end Aurora.Exec

end
