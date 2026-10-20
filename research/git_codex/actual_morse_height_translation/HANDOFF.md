# CX-ACTUAL-MORSE-HEIGHT-TRANSLATION — formal handoff

- Contributor: Codex (not external Claude).
- State: SUBMITTED / AUTHOR_COMPILED; eligible for downstream development immediately.
- Proof commit: `e88d0fbb8f8f2e3728fad318605a5ab51045b898`.
- Source: `ActualMorseHeightTranslation.lean`; module `ActualMorseHeightTranslation`.
- Namespace: `Poincare4D.MorseHeightTranslation`.
- Entry: `originalMorseDataAddConst D d` returns actual complete OriginalMorseData for original g+d, f0+d and f1+d. It does not introduce desired proper/Morse/flow/Boundaryless data as inputs.
- New protected and bottom neighborhoods are identical to D; new top neighborhood is exactly old top neighborhood intersect actual base-in-U. Openness, complete physical top containment and full top product formula are proved, including handling the original zero else branch.
- `normalized_height_bounded_below g l hl` supplies the required literal bound `∀x, -3 < g x+(-2-l)`. This consumes the true lower bound l, rather than asserting the unshifted global perturbation already exceeds -3.
- `_critical_values_injective D d h`, `_critical_iff D d x`, `_index D d x`, `_bottom D d x`, `_top D d x` are actual downstream interfaces, with shifted end functions explicitly retained.
- Official Lean 4.35.0 source and Audit success, zero warnings; all **29 owned declarations** use only propext/Classical.choice/Quot.sound. Exact source hashes, receipts and runtime are recorded in verification.json; successful source receipt build/ActualMorseHeightTranslation-006.json and gate build/Audit-001.json. Prior failed attempts retained only as history.
- Next: Root builds NEW MorseInputs/source/exhaustion/OriginalRealization from this actual D and translated functions. Reusing old R inputs after changing g would be invalid and is not done here.
- Remaining major theorem inputs (Whitney/DET/cancellation/proper product/original Poincare) are not discharged by this checkpoint.
- No source outside this exclusive scope was modified or staged; no public push and no agent/UI operation.
