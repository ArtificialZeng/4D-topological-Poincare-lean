# Original puncture contractibility — verified auxiliary theorem

`PunctureContractibility.lean` proves that every puncture of a Hausdorff topological four-manifold homotopy equivalent to the standard S⁴ is contractible, under exactly the original benchmark hypotheses. It also proves contractibility of every actual chart-disk exterior. No compactness, smoothness, CW type, ANR, filling, retraction, or contractibility hypothesis is added.

The proof uses the reference library's actual radial deformation, transported sphere-map nullity, an exact characteristic-sphere disk filling, genuine closed-cover pasting to a whole-manifold retraction, and the supplied homotopy equivalence. See the independent semantic audit in `../puncture_contractibility_peer_review/REPORT.md`.

The canonical integrated source is `../../stable435/formal/Poincare4D/PunctureContractibility.lean`. Official Lean 4.35.0 complete-source checking and both transitive axiom queries passed, with only the standard three axioms. The integrated 196-module project also passed its 3627-query unified audit. Evidence is retained in this directory and `../build435stable/`.

This does not prove Euclidean recognition of the puncture, the final M≃ₜS⁴ endpoint, or website acceptance. Those remain incomplete.
