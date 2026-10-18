# Actual ambient straightening of one independent polygonal corner

Status: constructed mathematical source; formal author gate pending. This is a
single exact geometric producer, not a global proper-ray or normal-tube result.

The authoritative exact statements are in `PolygonalCorner.lean`, namespace
`LashofPolygonalCorner`, with E4 = EuclideanSpace ℝ (Fin 4). Let e0,e1 be the
actual Euclidean coordinate vectors. No arbitrary homeomorphism or extension
certificate is an input.

`exists_corner_straightening (u v : E4)
(huv : LinearIndependent ℝ ![u,v])` returns actual B : E4 ≃L[ℝ] E4 and
H : E4 ≃ₜ E4, with B e0 = −u, B e1 = v+u, H 0 = 0, and

- H(t • e0) = (−t) • u for every t≤0;
- H(t • e0) = t • v for every 0≤t;
- H '' axis = ray u ∪ ray v (whole sets, both inclusions);
- H x = B x on the WHOLE incoming halfspace x 0≤0.

Here axis = range (fun t : ℝ => t • e0), and ray u is the NONNEGATIVE
ray {x | ∃s≥0, x=s•u}. Incoming-halfspace agreement is relative to the B
actually constructed here, not an arbitrary existing TOP chart or normal frame.

`exists_translated_corner (z u v) huv` gives the same exact formulas after
translation by the ORIGINAL vertex z. Its single H satisfies
H '' (H ⁻¹' O ∩ axis) = O ∩ corner z u v for EVERY physical set O, hence
in particular every original open neighbourhood of z. This is exact local
pair equality, not merely line containment.

`exists_corner_arc_chart (a z b) (hab : LinearIndependent ℝ ![a-z,b-z])`
returns H with H 0=z, H(−e0)=a, H e0=b and the exact image equality from
the closed axis interval [−1,1] onto the two ORIGINAL closed segments z→a
and z→b. The hypothesis fixes a genuine noncollinear bend and in particular
excludes collapsed sides. No reparameterization of original endpoints is hidden.

Actual witness: first S x = x + max (x 0) 0 • e1, whose inverse subtracts
the same term because e1's zeroth coordinate is zero. Then construct B from
native span-isomorphism extension with e0↦−u, e1↦v+u; H=B∘S.
The pair is independent because coefficient equality reduces to the original
independent u,v. Finite-dimensional continuity supplies an actual continuous
linear equivalence, with no topology change or desired ambient map input.

Nonvacuity: the external strict calibration proves an actual nonidentity H for
u=e0,v=e1, and a finite arc with nonzero original vertex e0+e1.

Reuse: native `LinearIndependent.linearCombinationEquiv`,
`Submodule.exists_linearEquiv_restrict_eq`, `LinearEquiv.toContinuousLinearEquiv`,
translation homeomorphisms, and the native triangular-shear mechanism
`Homeomorph.shearAddRight`. The needed max-dependent shear is explicitly
constructed rather than assumed. Concurrent DeepSeek author-only
`positiveShearAtHomeomorph`/`shearSeq` independently implements the elementary
buffered shear/finite sequence; that overlap is acknowledged and not counted as
a second finite-sequence result. This source neither imports nor audits it.

Scope excludes compact support, prescribed corridors, arbitrary incoming-frame
matching, arbitrarily patched TOP chart transitions, proper rays, normal tubes,
S2 and the full Poincare theorem. Old/frozen/shared sources and Git stay unchanged.
