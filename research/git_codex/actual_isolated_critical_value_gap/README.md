# Actual isolated critical-value gaps

Contributor **Codex**, task CX-ACTUAL-ISOLATED-CRITICAL-VALUE-GAP. No frozen source or original definition is changed.

`exists_punctured_gap B hfinite c` proves at EVERY real center c (including c∈B):

```lean
∃δ : ℝ, 0<δ ∧ δ≤1 ∧ ∀t : ℝ, |t-c|<δ → t≠c → t∉B
```

It removes only the center from the finite original clip B∩[c−1,c+1], uses closedness of that finite remainder, and obtains a real neighborhood in its complement. Center membership is never ruled out by a hidden premise. Actual singleton and empty-set residents cover both cases.

The original-data terminal `exists_actual_punctured_regular_gap` consumes the pre-existing `badValues_locally_finite` producer from InputsSupplier.lean (proof 506cc7c50ef31d80c77448f9a6519fc9c601f07b), then uses the EXISTING `RegularAt`/`regularAt_iff_not_bad` definitions from ActualMorseInputs.lean. Its only data are original native g properness/finite compact critical sets and original f0/f1 smooth proper Morse hypotheses. It does not require a desired gap, selected regular value, chart radius or result regularity as input. The same δ serves all three ORIGINAL strata.

`exists_original_morse_punctured_gap` is a convenience consumer of the existing OriginalMorseData record, not a redefinition. `exists_original_native_punctured_gap` further uses its actual original bottom/top product formulas to prove the literal function identities g∘bottom=f0 and g∘top=f1, so the output uses the genuine g boundary restrictions, not just separately named f0/f1. The ambient and both boundary restrictions are globally noncritical on each punctured level. Positive/negative closed-side bands inherit the full regularity.

Actual consumer: choose the ORIGINAL Morse chart scale so genuine belt and attaching levels lie in this gap; that chart/tube work is root-owned and not duplicated here. This supplier alone neither selects the chart nor constructs a dual sphere/Whitney disk. Original smooth P is retained where required. No whole-W Boundaryless, level group, geometric dual, Whitney, DET, cancellation, proper product or final theorem is asserted.

All three mathematical sources and the complete owned Audit were actually compiled under official Lean4.35.0 with zero warnings. Thirteen owned declarations (including generated helper) have only propext/Classical.choice/Quot.sound; unsafe/partial/implementedBy and owned axioms are rejected. verification.json binds accepted current-byte hashes and successful receipts; failed intermediate receipts are diagnostic only. This is author-compiled, not independent milestone acceptance.
