# Freeze — CL-ACTUAL-FINITE-SMOOTH-IMAGE-TRANSPORT

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3.
- The exact command is in `TARGET_FREEZE.json`. Generator: `spec/gen_target.py`.
- The official Target is byte-identical to probe run `001-TargetProbe`.
- Only import: root's sealed `FiniteChartRegularTarget` (`06e3707c9`), which defines `SmoothChartTransport`. No new
  definitions.

## The target `finiteSmoothImageTransportTarget`

**Inputs:** original `n`, `sign`; a generic normed `E`; a finite `ι`; charts `c j`; compact `D j`; C∞ `f j` with
`hfs : f j '' D j ⊆ sourceSet (c j)`.

**Outputs:**
1. `IsCompact (⋃ j, chartMap (c j) '' (val⁻¹' (f j '' D j)))`.
2. For every `H` with `SmoothChartTransport sign H`: `c'`, `D'` and `g` indexed by `ι × Bool`, plus
   `hD' : D' jb ⊆ D jb.1` and `hg : g jb (t,x) ∈ sourceSet (c' jb)`, such that:
   - `D' jb` is compact, and `⋃ b, D' (j,b) = D j`;
   - `g jb` is C∞;
   - `chartMap (c' jb) ⟨g jb (t,x),_⟩ = H t (chartMap (c jb.1) ⟨f jb.1 x,_⟩)` for every `t` and every `x ∈ D' jb`;
   - `⋃ jb, chartMap (c' jb) '' (val⁻¹' ((g jb (t,·)) '' D' jb)) = H t '' A` for every `t`;
   - every slice is C∞ with a compact domain;
   - `H t '' A` is compact.

There is no reparametrization and no image or compactness premise. The at-most-two class is not claimed to be closed
under composition.
