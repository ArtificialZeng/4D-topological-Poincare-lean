# DS165 actual bidisk boundary extension: author compiled

Mathematical author DeepSeek flash/max, under the DS165 contract. The first real
action wrote the full two-complex-dimensional product module from the frozen
DS164 `ActualCubeBoundaryExtension` pattern. The first compile (main001) failed
because the bidisk complex notation `ℂ` was not yet in scope through
`UnitSquareBoundaryExtension`; the bounded repair added
`Mathlib.Analysis.Complex.Basic`. The second compile (main002) then exposed two
genuine product-type errors: the inverse of the bidisk homeomorphism is a pair
of closed-ball subtypes, so its continuity must be assembled by
`Continuous.prodMk` of two `Continuous.subtype_mk` proofs, and the inverse value
is a pair rather than a single subtype with a `.val`. The repair replaced the
invalid pair lemma by the two exact component lemmas
`bidiskBall_symm_apply_fst` and `bidiskBall_symm_apply_snd`, and assembled the
four continuity components explicitly. Main003 compiled with exit 0 and an
empty log. One final Audit (Audit001) compiled with exit 0 and scanned all 36
owned declarations of `ActualBidiskBoundaryExtension`.

Module `Poincare4D.ActualBidiskBoundaryExtension` imports the built
`UnitSquareBoundaryExtension` (which supplies the existing
`DifferentialGeometry.Topology.closedBallHomeomorphExtension` and
`_apply_sphere`) and Mathlib's complex analysis basics. The ambient space is
the actual four-real-dimensional product `ℂ × ℂ` with the existing product sup
norm; it is not a Euclidean round ball.

Proved and supplied:

- `Bidisk a b = closedBall (0 : ℂ) a × closedBall (0 : ℂ) b`, the literal
  product of the two actual complex closed balls, with the actual positive
  radii.
- `boundary a b = {z | ‖z.1.val‖ = a ∨ ‖z.2.val‖ = b}`, definitionally the
  literal original product boundary (no desired-image definition).
- `bidiskBall ha hb : Bidisk a b ≃ₜ closedBall (0 : ℂ × ℂ) 1` with forward
  normalization exactly `(a⁻¹ • z.1.val, b⁻¹ • z.2.val)` and actual inverse
  exactly `(a • u.1, b • u.2)`; the closed-ball membership proofs handle the
  origin and give `bidiskBall_apply`,
  `bidiskBall_symm_apply_fst`, `bidiskBall_symm_apply_snd`; both inverse
  identities and both continuities are explicit.
- `boundary_iff_norm_one ha hb z : ‖(bidiskBall ha hb z).val‖ = 1 ↔
  z ∈ boundary a b`, using `Prod.norm_def` (the sup of the two ordinary
  complex norms) and a proved elementary radial `max` equivalence.
- `boundarySphere ha hb : boundary a b ≃ₜ sphere (0 : ℂ × ℂ) 1` whose forward
  map is the same exact normalization, with the definitional theorem
  `boundarySphere_val`.
- `extend ha hb f : Bidisk a b ≃ₜ Bidisk a b` for an actually supplied
  `f : boundary a b ≃ₜ boundary a b`, using only the existing sphere radial
  extension, and `extend_boundary : extend ha hb f z.val = (f z).val`.

The only input hypotheses are the two positive radii `ha : 0 < a`,
`hb : 0 < b` and the single actual supplied boundary homeomorphism `f`. No
boundary certificate, sphere identification, desired whole-handle map, chart,
framing, standardness, `FullProductExists`, psi data or Casson/DET hypothesis is
assumed or produced. The actual consumer can instantiate the generic theorem at
`CompactHandle n = closedBall (0 : ℂ) (4*(n+1)) × closedBall (0 : ℂ)
normalRadius`; the positivity of those actual radii is proved separately by
the consumer, as required.

Audit rejects owned axioms/unsafe/partial/`implementedBy`; all 36 owned
constants depend only on `propext`, `Classical.choice`, `Quot.sound`, and the
five requested terminal axiom queries print that same standard triple. Failed
receipts main001 and main002 and their logs are preserved. No `sorry`, `admit`,
new axiom, dependency rebuild, or original-theorem completion claim is made.
Root owns Git/Engine; this report is not a Git commit or a full
Phi/psi/Casson/DET/Poincare completion claim.
