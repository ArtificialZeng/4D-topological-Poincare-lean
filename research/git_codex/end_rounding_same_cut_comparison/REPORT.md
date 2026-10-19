# Original physical end rounding: first comparison checkpoint

## Proved (official Lean 4.35.0)

* `LowerFixedObstruction.exists_actual_boundary_point` constructs an actual four-dimensional Morse point at original physical time 0 with original normal value `c-ε` and initial rounder value strictly positive. Requiring all of the original closed lower sublevel to be pointwise fixed by a map into that rounded sublevel is therefore a false auxiliary requirement. The existing `WholeUpperComparison` contract already requires only deep-sublevel fixedness and does not need to change.
* `coneRoundingHomeomorph` is an explicit ambient homeomorphism on the unchanged `MorseModel n × ℝ`. It scales the positive block by `sqrt λ` and the original physical time by `λ`, where `λ = smoothCap(a) / max(r²,a-2ε)`, and retains the negative block. Its inverse, continuity, halfspace preservation, exact zero-end trace and sharp-cone/attached-cone membership equivalence are proved.
* `endFamily_zero_iff` proves that the zero sublevel of the already constructed smooth initial end rounder is **exactly** `b+2t ≤ smoothCap(a)`, under the original explicit radius/height inequalities. No comparison homeomorphism is an assumption.
* `coneRound_initial_iff` connects that explicit ambient homeomorphism to the actual smooth family at `s=0`.

## Exact remaining gap

The sharp cone uses a **combined positive-radius and physical-time half-ellipsoid**. The previous all-strata attachment theorem uses the literal original `D^(4-k) × I` parameter box, after its proved common-cut reparameterization. These sets have not been silently identified. Their relative pair comparison, deep fixedness, physical ceiling restriction, original chart transfer and finite patching remain to be supplied before claiming `WholeUpperComparison`.

The original four-dimensional topological Poincaré theorem is not yet formalized. The counterexample concerns only an overstrong auxiliary pointwise-fixed specification; it does not change the original theorem or its hypotheses.

## Sources and validation

Imports the checkpoint `14a2801cfdaefac64916ba8e642ce55398061a9b`, its actual physical end family, and the existing `modelSharpUnionRound`/`Unround` formulas in reference `ModelCell.lean`. All sources, all failed local receipts, and the exact compilation environment are preserved. `Audit.lean` enumerates every declaration owned by these three modules (including generated/private declarations), rejects unsafe/partial/implementedBy and mathematical axioms, and permits only `propext`, `Classical.choice`, and `Quot.sound`.
