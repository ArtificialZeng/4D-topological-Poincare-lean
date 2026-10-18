# Independent semantic review — one physical polygonal corner

PASS without a requested source repair. All 175 source lines, TARGET, proof
notes, calibration terms and verifier were read independently. The reviewer
is not an author of this target. Earlier reviewer work on the derivative peer
bank is a provenance role only; the actual current proof imports native
Mathlib/toolchain modules, no RegularFamily/formal derivative/DeepSeek proof.

1. Lines19–27 use the actual coordinate vectors in EuclideanSpace ℝ(Fin4).
   Evaluating at coordinates0 and1 proves real coefficient uniqueness for
   the standard pair; no abstract normalized pair is substituted for u,v.
2. Lines31–39 construct an actual isomorphism between the spans via their
   coefficient equivalences, then extend it to a linear equivalence of the
   SAME ambient E4. The actual native theorem was read at
   Mathlib/LinearAlgebra/FiniteDimensional/Basic.lean:89–103:
   Submodule.exists_linearEquiv_restrict_eq requires only a linear isomorphism
   of the two submodules and finite-dimensionality of the source submodule.
   These are supplied here. It does not assume the desired ambient extension.
   Finite-dimensional native continuity gives the genuine ≃L used below.
3. Lines41–51 transform the independent pair to (−u,v+u). Its coefficient
   transformation (a,b)↦(b−a,b) is invertible, so neither orthogonality nor any
   specific angle or normal framing is an additional premise.
4. Lines55–72 construct the global shear x↦x+max(x0,0)e1 and the stated
   subtracting inverse. The zeroth coordinate is unchanged because (e1)0=0;
   this justifies using the SAME coefficient in both inverse formulas.
   Both functions are continuous in the original Euclidean topology. At
   x0≤0 the shear is literally the identity, including the boundary plane.
5. Lines79–114 choose B e0=−u and B e1=v+u and define H=B∘shear, in that
   order. For t≤0 the axis formula is (−t)u; for t≥0 it is tv. At t=0 both
   agree with0. The image proof handles BOTH set inclusions on the WHOLE
   unbounded axis, with inverse ray parameters −s and+s. It does not only
   show that a bounded face is contained in the desired union.
6. Lines117–146 translate by the ORIGINAL arbitrary z. The same single H
   fixes the center to z, preserves both full parameter formulas, and gives
   H''(H⁻¹'O∩axis)=O∩corner(z,u,v) for EVERY physical set O. In particular,
   if O is an open neighborhood of z, H⁻¹'O is a genuine open neighborhood
   of0 and the displayed equality is a true local ambient pair chart. The
   source uses no desired local-flatness or coordinate certificate input.
7. Lines149–173 keep ORIGINAL a,z,b. The explicit difference-pair independence
   premise excludes collapsed sides and a collinear bend. The defined
   cornerArc is the union of the two closed affine parameter segments
   z+s(a−z), z+s(b−z), 0≤s≤1; these are the original closed segments, not
   replacements. The sign split proves exact image equality of the full
   closed axis interval [−1,1] in both directions, with H0=z,H(−e0)=a,H(e0)=b.
   This is an ambient chart for the finite arc; restricting the homeomorphism
   to that compact axis interval also gives the usual arc embedding. No
   new published parameterized Path/finite-sequence theorem is claimed here.

The segment-avoidance theorem upstream returns ¬Collinear {a,z,b}. The current
arc theorem explicitly takes LinearIndependent ![a−z,b−z], an equivalent native
affine criterion, not a hidden desired chart. Its formal conversion is not
packaged as a new DS002 consumer in this module. The existing native
collinear_iff_not_affineIndependent and affineIndependent_iff_linearIndependent_vsub
APIs were located during early review; this review does not claim a separate
compiled bridge to the upstream producer.

## Relative boundary and calibration

The exact relative output is Hx=Bx on x0≤0 (or z+Bx after translation), where
B is the NEW selected linear equivalence. It is not identity on a neighborhood
containing the bend, not agreement with an arbitrary already-fixed incoming
TOP chart/normal frame, and not prescribed compact support or corridor control.
Those restrictions are explicit in the frozen statements and author report.

The native-calibrated standard e0/e1 instance supplies a truly nonidentity
ambient witness: H(−e0)=e0 contradicts the identity at coordinate0. The second
instance uses the genuine nonzero vertex e0+e1 and original distinct endpoints
(e0+e1)+e0 and (e0+e1)+e1. Both instantiate the actual producers and retain
complete set/endpoint conclusions; neither assumes H or local flatness. Both
proof terms were independently recompiled and inspected for axioms/safety.

Codex authored this arbitrary-pair extension and exact local/finite pair proof.
Native Mathlib supplies the span extension, topology and elementary shear
mechanism. The disclosed concurrent DeepSeek elementary shear is not imported
or reviewed here, and no second finite-shear-sequence result is credited.
No arbitrary TOP transition extension, infinite/proper/locally-finite global
ray, normal tube, S2, or original theorem follows as a named result here.
