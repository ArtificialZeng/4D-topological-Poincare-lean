# DS-078 — bottom frontier energy + original-kernel/cap interior consumer compiled

## Author compiles (official Lean 4.35, std3)

1. `NativeRegionFrontier.lean` (my scope):
```
python3 compile.py NativeRegionFrontier
→ EXIT 0, build/NativeRegionFrontier-002.json, sha a3304777c7b9d083f2097c8ceb5dd4de11bf781b98cc19187ee8abd9598f4482
```
Delivered (bottom side; the base proof body is DeepSeek `85543b0a4`, root-repaired per GUIDANCE-03):
`continuous_morseNorm4`, `openBottomNeighborhood`, `isOpen_openBottomNeighborhood`,
`nativeBottomPoint_mem_openBottomNeighborhood`, `openBottomNeighborhood_subset_range`,
`nativeBottomPoint_mem_interior_range`, and NEW this round

```lean
theorem nativeBottom_frontier_energy (p) (z : endRegion 4 (A.qB p).R₂)
    (hz : nativeBottomPoint A p z ∈ frontier (range (nativeBottomPoint A p))) :
    morseNorm 4 z.val.1 ^ 2 + 2 * z.val.2 = (A.qB p).R₂ ^ 2
```
from `z.property.2` (energy ≤), `lt_or_eq_of_le`, the strict-energy interior theorem, and
`frontier = closure \ interior` (`Set.mem_sdiff`), with no extra hypothesis.

2. `NativeRegionInteriorConsumer.lean` (new exclusive file, imports my `NativeRegionFrontier` + Codex
`NativeRegionContainment`/`NativeCapEnergy`):
```
python3 compile-consumer.py NativeRegionInteriorConsumer
→ EXIT 0, build/NativeRegionInteriorConsumer-001.json, sha bcca3ffe6a4cf1e3a91ee84f1225df55e773d12a5e9643aa2c93af02cbd5f5ec
```
Delivered (bottom side):
```lean
bottomKernel_subset_interior_range (p) :
  bottomKernel U (F.bottom.D p.val) (F.bottom.e p.val) (A.qB p).R₁ ⊆
    interior (range (nativeBottomPoint A p))          -- consumes bottomKernel_in_strict_nativeRegion
bottom_original_cap_subset_interior_range (p) (x : Cell …) :
  bottomHalf U (closedHandle (F.bottom.D p.val)) (F.bottom.e p.val)
    (parameters (bottomCut A p) x) ∈ interior (range (nativeBottomPoint A p))
                                                       -- consumes bottom_original_cap_strict_nativeRegion
```
Both terminals print only `propext, Classical.choice, Quot.sound`; the original maps, cuts and cells are
untouched (no shrinking, no interior premise assumed).

## Environment note

`environment-consumer.json` = Codex `actual_native_region_containment` environment with my DS078
`objects/` prepended; `compile-consumer.py` is the same tiny runner pattern pointing at it.  Both files are
committed so the receipts are reproducible.

## Remaining (not mine)

Top interior/frontier is owned by Codex `research/git_codex/native_top_region_frontier/`
(GUIDANCE-04 split); once that compiled module exists I add the top frontier/kernel/cap mirrors in this
same consumer file.  No overlap, no other writer, no account/model/permission change; the original
Poincaré theorem remains incomplete and unclaimed.
