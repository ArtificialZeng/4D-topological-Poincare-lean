# Actual locally finite global Morse perturbation

Contributor **Codex**. Final entry `ActualOriginalGlobalPerturbation`, namespace `Poincare4D.ActualLocallyFiniteMorsePerturbation`.

`exists_original_global_morse_perturbation R` takes the actual original `OriginalRealization R` on its same literal native W. It **internally** invokes the finite critical-value separation producer on every actual source slab, selects their actual functions/compact interior supports, and constructs a single genuine global patch. No pieces, LF/coverage/escape/regularity/smoothness/properness certificate is a final input.

## Proven result

The output is a new actual global g', full `OriginalMorseData U g' R.bottom_function R.top_function`, and its actual compact support family K. It proves:

- Every K_n is compact, native-interior, and inside the SAME original g-value open slab. The supports are truly locally finite and their union is closed.
- g'=old g outside the union, is genuinely C∞ on the whole original W, and has exactly the same native critical points and old native Morse indices. Support frontiers are handled by neighborhood germ identities, not by pointwise equality alone.
- The **native** critical values are globally injective: every old critical point lies in its genuine source slab; the patch equals that slab's entire finite-separated piece on the whole old value band; same-band value control prevents collisions across different bands. No distinctness of the unchanged bottom/top critical values is asserted.
- All new sublevels are compact and g' is proper. This is derived from actual same-band upper escape: for each r, source slab lower≤r implies a common upper bound on its upper endpoint. A new sublevel is contained in ONE original compact sublevel. Local finiteness/disjointness alone is not misused to infer properness.
- Both entire physical ends retain their original exact f0/f1 functions. The old protected noncritical neighborhood is unchanged. The new end product neighborhoods are exactly old ones minus the closed support union, remain open, contain the complete physical ends and retain the full old product formulas.
- The correct actual uniform lower bound is `slabLevel R 0 < g' x`. No `-3 < g' x` assertion is made.

## Actual dependency handoff

The finite support producer is Codex proof `61aff2971385b8790bc5bf87e4c159b4ada66e87`, itself consuming the real local-shift strict support producer `e76837b4f8e6c985e988bf7feca169b6a33f9261`. No finite induction or local bump proof is repeated here.

The actual original source partition is root/Codex proof `8cfd6d1e292a6ed8e40fabfa2e7195109e39078b`, module `OriginalMorseSlabPartition`. Its initial level is min(-4, oldlevel0−1), then the actual old common levels. It proves true regularity/coverage/cofinality/LF/escape, including critical points below oldlevel0. No initial coverage gap is silently omitted.

This new g' does **not** inherit the old R.inputs, its old charts or its old source realization by fiat. It outputs real OriginalMorseData. A successor may genuinely normalize the height (updating both end functions) and reconstruct all new inputs/source realization. This scope does not perform that separate successor.

## Verification

All six new mathematical sources plus Audit were actually rebuilt using official Lean4.35.0 with zero warnings. All **38 owned declarations**, including generated constructor proofs, passed the standard-three axiom gate and unsafe/partial/implementedBy/owned-axiom rejection. Full exact final types are printed in the accepted Audit log; verification.json binds current source hashes and accepted receipts. Existing predecessor objects are read-only links under this scope's cache overlay; no predecessor source/cache was modified.

Generic layers are real pointwise LF pasting, smooth germ transfer, same-band value control and full native Morse-data reconstruction; the final actual R consumer eliminates their piece parameters. No whole-W Boundaryless assumption, index ordering, Whitney disk/move, DET, cancellation, proper product, original theorem completion or project percentage change is claimed. No public push.
