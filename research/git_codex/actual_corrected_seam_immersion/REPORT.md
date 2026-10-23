# Original corrected seam geometry and rank — author verified

Frozen target `afcfa1870` is proved by
`Poincare4D.ActualCorrectedSeamImmersion.correctedSeamImmersionTarget_holds`.
The exact raw consumer uses the same original 19 parent pieces and actual child physical map,
for every finite parent/child sign family and every original kink, over the whole closed seam domain.
No successful immersion, rank, framing, or geometry certificate is assumed.

`original_corrected_seam_geometry_and_rank` additionally consumes Claude's actual
`correctedSeamSmoothPiecesTarget_holds` (ad9765a2d), combining full closed-piece cover,
actual parent/child quotient representatives, corrected coherence and smooth physical extensions
with these derivative-injectivity proofs. This is an assembly of supplied theorems, not a conditional
assumption of seam geometry. Exact parent maps and normal radii are preserved.

## Proof

SeamParameters constructs explicit inverse affine coordinates for the first half and the reversed
outside half (2−2t). Its complex normal scaling is the original positive radius/normalRadius ratio.
The full original closed normal disk maps into the already-proved outside strip, without reducing
the radius. SeamParentImmersion composes original 18-cell rank (734ef6144), original whole outside
rank (d48480b97), these actual affine coordinates and finite-block translation. All 19 branches,
both endpoints and closed-cell corners are retained.

SeamChildImmersion differentiates the actual phase cylinder: its first complex coordinate recovers
the real time component and its second recovers the complex normal component. The positive original
outer radius is supplied. The corrected child lift has the actual inverse of opposite twist
(cd9fbf30d); differentiating this identity gives its derivative injectivity. Their composition is
literally the original child physical map, for arbitrary child kink count/signs.

## Verification

Official Lean 4.35.0; seven final modules including the audit, ALL46/private0/generated10,
union transitive closure42667, standard propext/Classical.choice/Quot.sound only.
All owned declarations are checked for axiom/unsafe/partial/implementedBy; the full dependency
closure rejects nonstandard axioms and unsafe dependencies. Both final theorems have #print axioms.
Exact frozen Raw consumer and joint assembly compile, zero final warnings. VERIFICATION.json
records source/object/log/environment-bound successful receipts; failed attempts remain preserved.
Dependencies reused; no whole-library rebuild or independent whole-chain acceptance claimed.

## Scope and next mathematical obligations

This proves piecewise smooth regularity of the exact original attachment, not global smoothness
across its nonsmooth corners. Full Stage piecewise-smooth atlas/corner compatibility and the
specified Kirby reference framing (K1–K4) remain open. Also open: actual Casson moves/geometric
duals, infinite Casson/design/controlled shrinking, prescribed locally flat embedded Whitney disks,
DET, unconditional actual 2/3 cancellation and the SAME-W proper product. The original topological
Poincare theorem is still incomplete. A whole-project completion percentage is not inferred.
