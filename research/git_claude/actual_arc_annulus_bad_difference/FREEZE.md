# Freeze — CL-ACTUAL-ARC-ANNULUS-BAD-DIFFERENCE

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3 axioms. Hashes are in
`TARGET_FREEZE.json`; the generator is `spec/gen_target.py`. Probe run 001 compiled the same Target without receipts.
Only Mathlib is imported.

Definitions:
- `badDifference a I b J = (fun p => b p.2 - a p.1) '' (I ×ˢ J)`, the contract's literal definition;
- `pointBad p a I = (fun s => a s - p) '' I`.

`arcAnnulusBadDifferenceTarget` (universes `u` for spaces, `v` for index types). Hypotheses are only
`DifferentiableOn`:
- **(1)** For `finrank V = 4`: `dimH (badDifference) ≤ 3`, `Dense (badDifference)ᶜ`, and
  `v ∉ badDifference ↔ Disjoint ((· + v) ∘ a '' I) (b '' J)`.
- **(2)** For countable index types: `dimH (⋃ pairs) ≤ 3`, and for every `ε > 0` there is one `v` with `‖v‖ < ε`
  avoiding EVERY arc-piece/annulus-piece pair.
- **(3)** The same family statement for the literal `EuclideanSpace ℝ (Fin 4)` and for `ℂ × ℂ`.
- **(4)** For `finrank V = 2`, countable points `P` and countable arcs: `p + v ∈ a '' I ↔ v ∈ pointBad`,
  `dimH (⋃) ≤ 1`, and one small `v` moves every point off every arc.
- **(5)** The literal `EuclideanSpace ℝ (Fin 2)` companion.

No success premise, and the vector is not assumed. NOT claimed: the actual arcs or annular shadows, ambient isotopy,
boundary preservation, Stage PS, 4.3, K4, DET.
