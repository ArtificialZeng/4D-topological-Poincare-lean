# Actual compact vertical displacement: author verification

AUTHOR FINAL PASS, two new complete Mathlib-only sources (147 lines). This author record is not an independent review.

The actual scan `aarhus-36.png`, printed Lashof p.317 step 2, asks for an ambient isotopy fixing the protected regions and squeezing an inner set vertically away from a compact obstacle. This batch proves the translation/transport ingredient of that step from literal coordinates, continuous cutoff values, compact sets, and a nonzero direction. It does not assume the wanted ambient isotopy or its endpoint avoidance. The actual disk/box coordinate homeomorphism and geometric cutoff remain for the downstream consumer; full good-position production and Lashof B are not claimed.

## Precise constructed maps

For any topological A and any real normed space F, `exists_positive_translation_avoiding C D hC hD v hv` produces d>0 such that y+d•v∉D for every y∈C. It uses positive norm bounds R,S on the compact sets and the explicit positive number d=(R+S+1)/‖v‖. The triangle inequality rules out any intersection. No finite-dimensionality or completeness hypothesis is used.

`verticalFamily χ d v` is an actual homeomorphism of I×(A×F), with literal formula

    (t,(a,y)) ↦ (t,(a,y+((t:ℝ)*χ(a)*d)•v)).

Its actual inverse subtracts the same amount. Both maps are jointly continuous on the full product, and both time and the horizontal coordinate are preserved. The whole time-zero map is identity. At every a with χ(a)=0 the entire fibre is fixed at all times.

Given L,R⊆A, continuous χ equal to 1 on L and 0 on R, compact C⊆F and compact K⊆A×F, `exists_vertical_displacement` produces d>0 with whole R×F fixed at every time and the physical time-one image of L×C disjoint from K. Compactness of prod.snd''K is obtained by actual projection, then the preceding escape theorem is applied. No dimension, separation of A, compactness/closedness of L or R, range restriction on χ, or compact-support assertion is required.

For a given actual e:B≃ₜF, `transferredFamily e χ d v` is conjugation by identity×e (with time unchanged), not an assumed chart-domain assertion. Its formula is

    (t,(a,b)) ↦ (t,(a,e.symm(e(b)+((t:ℝ)*χ(a)*d)•v))).

The inverse formula has minus. `exists_transferred_vertical_displacement` applies the compact theorem to the actual images e''C and (identity×e)''K, and returns the same fixing/endpoint-escape result in B. Thus an actual open disk or box direction coordinate can be supplied later without altering this construction.

The hypotheses are nonvacuous: A=PUnit, F=ℝ, v=1, χ=1, L=univ, R=∅, C={0}, K={(PUnit.unit,0)} satisfy them and force a genuine positive displacement of the source point away from the obstacle.

## Actual verification

* Official Lean 4.35.0, fresh empty own object prefix, two complete source logs empty; no target development/author object fallback.
* Native ownership census: 17 declarations, split 2 + 15; 12 public and 5 generated/internal, no private declarations. Every owned declaration was queried, including the abel-generated proof and all homeomorphism proof fields.
* Recursive native collectAxioms allows only propext, Classical.choice and Quot.sound. Own axiom/unsafe/partial/implemented_by were rejected. All passed.
* 3310 actual loaded headers including Init, of which 3308 are old native Mathlib/package/toolchain objects. Every old source and physical object matched exactly to accepted peer provenance; none of the old research modules is imported. No full Mathlib rebuild is claimed.
* 35174 source/cache/tool/config/receipt hashes were unchanged before/after. Complete actual loader, compiler runs, cache-family artifact hashes and source resolution are recorded in evidence.

## Frozen source hashes

| Module | SHA256 |
|---|---|
| CompactTranslationEscape | 2f970659ad8eb920aeddd210cab8e797c4ec9ddc2315c39b9fda51f0b985ad5e |
| VerticalDisplacement | 2f0dddafd27c4c70089998f8389a1f76b352de9523dbd3cd2304032fe44416d1 |

`evidence/verification.json` SHA256: `0a53755e4a41e6dd47fdd34890ca049605b7b990fe3a4cff36b6a4c275055675`.

No canonical or frozen prerequisite file was edited. No compact support, full good-position theorem, or Lashof B result is asserted.
