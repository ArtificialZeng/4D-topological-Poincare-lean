# CX-ACTUAL-MORSE-INDEX-REVERSAL

Author of two new mathematical sources: internal Codex `progress_deepseek`, not external DeepSeek. The unchanged reference module `DifferentialGeometry.Topology.Morse.Rearrangement.NegDual` is inherited work and is not credited as new Codex mathematics.

## Actual proved interfaces

- `Poincare4D.ActualMorseIndexReversal.morseIndex_neg_add_finrank`: for any finite-dimensional real normed model E, any ModelWithCorners and actual nondegenerate critical point, `morseIndex I (-f) p + morseIndex I f p = Module.finrank ℝ E`. No desired Hessian signature, rank certificate or index duality is a premise. The proof uses the actual nondegenerate Hessian's associated bilinear map to identify its radical with bottom, then applies Mathlib's signature-plus-radical finrank identity. The true existing negative-Hessian identity is reused.
- `actual_native_index_neg_add D q hq`: consumes the ORIGINAL `OriginalMorseData U g f0 f1` and a genuine original native critical point. `D.morse q hq` internally supplies nondegeneracy; the real native model `Euclidean4 × EuclideanSpace ℝ (Fin 1)` has finrank five. The result is the literal native equality `index(-g,q)+index(g,q)=5`.
- `actual_native_index_reversal D q hq`: supplies the actual negative function's criticalness and nondegeneracy at the SAME point, its exact index `5-index(g,q)`, and the genuine implication `index(g,q)≤2 → 3≤index(-g,q)`. Existing reference negation iff theorems supply critical/nondegenerate preservation, rather than new assumptions.

There is NO whole-space Boundaryless assumption or added ambient smoothness premise in the actual terminal. No coordinate model is silently replaced; the generic finrank result applies directly to the original native model.

## Existing reference reused, not rediscovered

Source-level examination found exact existing critical/negative-nondegenerate iff results and the index formula on function models `Fin n → ℝ` in `NegDual.lean`. The latter does not directly accept native E4×E1. This scope adds the finite-dimensional-model generalization and the actual original-D instantiation, rather than re-proving the finite-function case or relabeling an arbitrary chart index.

No listed existing object bank contained `NegDual.olean`, although its MonotoneShift prerequisites were already compiled. Only that single unchanged reference source was compiled for the first time into this scope's OWN real `dependency_objects/DifferentialGeometry/.../NegDual.olean`; its resolved output path was checked to remain under this scope. Existing reference objects are reused via read-only leaf symlinks. No other reference/Mathlib source or object was modified or rebuilt. The exact inherited source snapshot/hash/pin, original official compilation record and separate inherited declaration count are retained.

## Consumer and strict boundaries

The real consumer is a future bounded reverse-slab argument: genuinely low original index becomes high negative index. This module does NOT construct `OriginalMorseData U (-g) (-f0) (-f1)`: negative-function sublevels may fail compactness. It does not license applying a theorem that requires such global negative data. Reverse attachment, finite reverse iteration, physical-boundary control for a reverse slab and an actual common working level are separate obligations.

No ambient-W-to-level simple-connectedness inference, Whitney disks/moves, DET, handle cancellation, proper product or original Poincare completion follows. Human expert full-Freedman semantic certification has not been performed. No progress percentage or architecture is changed.

## Actual final gate

Official Lean4.35.0: two new mathematical modules exit 0/zero warnings (8.112099 seconds total); combined Audit-003 exit 0/zero warnings in 5.437269 seconds. New-source owned count is 6 (three public mathematical theorems plus actual generated proof/equation declarations); inherited unchanged NegDual count is 53. All are checked separately for transitive standard-three axioms and safety. Exact types, source hashes, commands, failed diagnostics and separate inherited attribution are retained.
