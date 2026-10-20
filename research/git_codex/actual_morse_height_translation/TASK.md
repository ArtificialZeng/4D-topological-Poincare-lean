# CX-ACTUAL-MORSE-HEIGHT-TRANSLATION

Owner: Codex. Exclusive scope actual_morse_height_translation.

Construct `Poincare4D.MorseHeightTranslation.originalMorseDataAddConst (D : OriginalMorseData U g f0 f1) (d : ℝ) : OriginalMorseData U (fun x => g x+d) (fun x => f0 x+d) (fun x => f1 x+d)` on the literal native capped cylinder, with no Boundaryless premise. Use the already proved constant derivative/Hessian/index lemmas, actual addRight homeomorphism for properness and shifted original compact sublevels. Keep protected and bottom neighborhoods, but lawfully shrink the top neighborhood to oldTop ∩ {z | z.val.1 ∈ U}: the original top formula has an else-zero branch, so simple translation on all of oldTop would be false.

Prove actual critical/index preservation, critical-value injectivity preservation, exact shifted sublevels and genuine lower-bound normalization: `(∀x, l < g x) → ∀x, -3 < g x+(-2-l)`. Both end functions really change by d. Root separately builds new MorseInputs/OriginalRealization; this scope does not reuse the old realization's data for a new function.

Nonvacuity: d=0 is permitted for every actual D and gives an actual full data object (with lawful top-neighborhood restriction). The target theorem's data construction is not an assumed certificate. All new sources compile on official Lean4.35 and all owned declarations use at most standard three axioms. No claim of Whitney/DET/cancellation/Poincare completion.
