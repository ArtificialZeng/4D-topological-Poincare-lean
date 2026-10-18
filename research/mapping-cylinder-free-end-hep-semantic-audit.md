# Independent audit: mapping-cylinder free-end homotopy extension

Frozen source: `formal435/Poincare4D/MappingCylinderFreeEndHEP.lean`, SHA-256 `023ae37679bd8c6dfed999d0a700f9809108684bd1144694280110893c8fa5df`. No source edits.

Result: **pass for the stated absolute homotopy-extension property**. No repair recommendation.

The square prism is an actual continuous formula. The interval position is carried to the real unit ball by 2u-1, retracted by the reference ball prism, and carried back. Multiplying the returned time by the returned interval position is essential: it sends the complete original seam u=0 to (0,0), retains the bottom pointwise, and retains the free end u=1 pointwise. Its image is proved to lie in bottom union free end. This is a genuine retraction onto that locus, rather than merely a homotopy or a pointwise existence assertion.

`prismRep_rel` checks the actual mapping-cylinder generating seam for every homotopy time. The product representative at (a,0) maps to time 0 at the original attaching point f(a), exactly the same value as the original-X representative. This permits the actual quotient lift. `continuous_prismRetract` proves joint continuity through the actual quotient-product interface and an actual product/sum homeomorphism; it does not infer joint continuity from continuity at fixed times. The bottom, free-end and image statements then give a genuine continuous retraction of I times the actual mapping cylinder onto the required prism locus.

For extension into an arbitrary topological target Y, the proof uses a finite closed cover of that locus. The free-end range is actually closedly embedded, derived from the given closed embedding of f. The inverse into A is the actual free-end-to-range homeomorphism, not an unmarked homeomorphism. The two prescribed maps agree on the intersection precisely by the supplied time-zero compatibility. Finite closed-cover pasting works with arbitrary Y, so no target separation assumption is hidden. Composing that actual pasted map with the actual prism retraction proves both exact required equations.

The actual child outer marking inherits this extension property through the already proved absorption homeomorphism. The exact free-end marking identifies the pulled-back and pushed-forward boundary values, and the homeomorphism inverse identities give the initial whole-child map pointwise. No homotopy-extension field or cofibration oracle is supplied to the final concrete child theorem.

Scope: the result prescribes the entire map at homotopy time 0 and the free-end/outer-mark values at every time. It does not prescribe a separate whole-space value at time 1 or prove a stronger extension relative to arbitrary extra parameter/end subsets. It therefore should not be used as an already proved relative-endpoint gluing theorem or as a proof of general ordinary-pushout homotopy invariance.

Independent verification: fresh direct-source Lean and ten key axiom queries succeeded with zero warnings; all use only `propext`, `Classical.choice`, and `Quot.sound`. The target and six relevant dependency-source hashes were unchanged. Evidence: `research/mapping_cylinder_free_end_hep_semantic/{Axioms.lean,kernel.log,axioms.log,verification.json}`. These checks use the retained rc3 environment; the official stable project build is a separate verification gate.
