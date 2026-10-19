# CX114 actual formal representative contraction

Exclusive author scope: this directory; no Git or old source/cache changes.
Published consumer: Lashof Aarhus1970 printed pp298–300, the formal side of
restriction from a disk to its centre (the assertion labelled (b)). This is
an actual representative-level deformation, not yet a mapping-space homotopy
equivalence or S2/full A/B theorem.

Let E be a real normed vector space, A any topological parameter space, Q an
E-model topological manifold, U:Opens E convex with 0∈U. Use the EXISTING
canonical tangentMicrobundle and BundleMapRepresentative, with no replacement
microbundle definition or topology. Given the ORIGINAL f:C(A×U,Q) and
F:BundleMapRepresentative (snd*τU) τQ f, construct

```lean
def contractRepresentative ... : BundleMapRepresentative
  (pullback (tangentMicrobundle (E:=E) (M:=U))
    (ContinuousMap.snd : C((A×unitInterval)×U,U)))
  (tangentMicrobundle (E:=E) (M:=Q)) (contractBase ... f)
```

Here c_t(x)=(1-t)•x is an actual U-valued continuous map, and
contractBase((a,t),x)=f(a,c_t(x)). On a tangent point ((a,t),x,y), set
v=c_t(x)+y-x in the ORIGINAL E. The TRUE source is exactly
v∈U AND the transported original tangent point
((a,c_t(x)),(c_t(x),v))∈F.source. This is genuinely open and contains
the WHOLE diagonal section for all parameters, times, and x∈U.
The representative equals F at that transported point on this source;
outside the source its total function is the target section at contractBase.
ContinuousOn and fibrewise injectivity are proved, not supplied.

Required public exact laws:

* time0 source iff the original tangent point is in F.source, and on that
  original source the value is the SAME F.toFun value;
* time1 source iff y-x∈U and ((a,0),(0,y-x))∈F.source, and on that source
  the value is F at precisely that zero-fibre point;
* at x=0, for EVERY time, source iff the original fixed-zero-fibre point
  is in F.source, with the SAME original value on that source;
* original and new base formulas, whole-section and original source
  membership retained explicitly. No global F-defined-on-E premise.

The source contraction is not an immersion at time1 and is never used as
one. Each individual tangent-fibre transport is translation and is injective;
this is enough for the actual formal representative. No T2/compact A input
is needed for this construction. A concrete nonconstant real-line formal
family will check the output and the fixed-zero-fibre law.

Unclosed consumer: combine the actual/formal disk comparisons and fixed-point
d/s inverse in the mapping-space/semisimplicial πk argument, with domain and
relative-face data. No such equivalence or moving-base derivative agreement
is assumed or claimed by this package.
