# Freeze — CL-ACTUAL-SMOOTH-PIECE-LOCALIZATION

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3.
- The exact command is recorded in `TARGET_FREEZE.json` (`build_command`). Generator: `spec/gen_target.py`.
- The official Target is byte-identical to probe run `001-TargetProbe`.
- Only import: the canonical `Poincare4D.FinitePhysicalInteriorCover`. No new definitions.

## The target `smoothPieceLocalizationTarget`

**Inputs ONLY:**
- a generic normed real `E`, a finite `ι`, and original `n`, `sign`;
- charts `c : ι → ChartIndex n`;
- compact `D j` and globally C∞ `f j : E → Ambient`;
- `hfs : f j '' D j ⊆ sourceSet (c j)`;
- a chosen `i`, and a compact `K ⊆ sourceSet i`.

**Outputs:** `D'`, `b`, `hD : D' j ⊆ D j` and `hb : b j x ∈ sourceSet i`, with:
1. `D' j` compact;
2. `b j = transition sign (c j) i ∘ f j`, and it is C∞;
3. `b j '' D' j ⊆ K`;
4. for ORIGINAL `x ∈ D j`: `x ∈ D' j ↔ chartMap (c j) ⟨f j x, hfs …⟩ ∈ chartMap i '' (val⁻¹' K)`;
5. for `x ∈ D' j`: `chartMap i ⟨b j x, hb …⟩ = chartMap (c j) ⟨f j x, hfs …⟩`, with no reparametrization;
6. `⋃ chartMap i '' (val⁻¹' (b j '' D' j)) = (⋃ chartMap (c j) '' (val⁻¹' (f j '' D j))) ∩ chartMap i '' (val⁻¹' K)`.

There is no localization, cover, margin, move, image-equality or regularity input. Empty pieces and `E = ℝ` are
included.
