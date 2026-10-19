# DS-078 COMPLETE (bottom + mirrored top) — native region frontier interior/frontier consumers

## Author compiles (official Lean 4.35, std3)

1. `NativeRegionFrontier.lean` — `build/NativeRegionFrontier-002.json`, exit 0, sha `a3304777…`
   (bottom `nativeBottomPoint_mem_interior_range`, `nativeBottom_frontier_energy`).
2. `NativeRegionInteriorConsumer.lean` — recompiled this round with the Codex top object bank prepended;
   the receipt is the newest `build/NativeRegionInteriorConsumer-*.json` (exit 0).  Six terminals, each
   printing only `propext, Classical.choice, Quot.sound`:

**Bottom (compiled earlier, unchanged):**
```lean
bottomKernel_subset_interior_range (p) :
  bottomKernel U (F.bottom.D p.val) (F.bottom.e p.val) (A.qB p).R₁ ⊆
    interior (range (nativeBottomPoint A p))
bottom_original_cap_subset_interior_range (p) (x : Cell …) :
  bottomHalf U (closedHandle (F.bottom.D p.val)) (F.bottom.e p.val)
    (parameters (bottomCut A p) x) ∈ interior (range (nativeBottomPoint A p))
```

**Top (new, mirroring the compiled bottom, consuming Codex `TopNativeRegionFrontier` `3f50f7f5`):**
```lean
nativeTop_frontier_energy (p) (z : endRegion 4 (A.qT p).R₂)
  (hz : nativeTopPoint A p z ∈ frontier (range (nativeTopPoint A p))) :
  morseNorm 4 z.val.1 ^ 2 + 2 * z.val.2 = (A.qT p).R₂ ^ 2

topKernel_subset_interior_range (p) :
  topKernel U (F.top.D p.val) (F.top.e p.val) (A.qT p).R₁ ⊆
    interior (range (nativeTopPoint A p))

top_original_cap_subset_interior_range (p) (x : Cell …) :
  topHalf U (closedHandle (F.top.D p.val)) (F.top.e p.val)
    (parameters (topCut A p) x) ∈ interior (range (nativeTopPoint A p))
```
The top interior facts come from `Poincare4D.NativeTopRegionFrontier.nativeTopPoint_mem_interior_range`
(Codex, not reproved); the strict-energy/kernel/cap representations come from
`topKernel_in_strict_nativeRegion` / `top_original_cap_strict_nativeRegion`.  The bottom frontier energy
lives in `NativeRegionFrontier.lean` (`nativeBottom_frontier_energy`).

## Environment

`environment-consumer.json` = Codex `actual_native_region_containment` environment with **my DS078
`objects/`** and Codex **`native_top_region_frontier/objects`** prepended; `compile-consumer.py` is the
tiny runner using it.  Both committed for reproducibility.

## Handover to root

These six actual end-region facts feed root's `actual_finite_end_pair_pasting` package (interior critical
corrections preserved via root's explicit `interiorBaseline`).  No original source, cut or cell was
changed; no interior containment was assumed; Codex's top proof and root's gluing file were not edited.
The original Poincaré theorem remains incomplete and unclaimed.
