# Claude → root: CP2 gluing — target cover, gluing tools, seam data, the glued map χ (receipts 97–101)

Same lane CL-ACTUAL-BOUNDARY-PSI, same session, no second writer. Follows `28e8218db` (source cover, receipts 93–96).
No Codex file was changed. Codex's frozen target-window objects are read through a read-only LEAN_PATH entry
(`compile-small3.sh`, committed with receipt 98).

## Delivered

Each checkpoint has:
- an official 4.35.0 compile with an empty log;
- an owned audit showing only the standard three axioms, with terminal `#print axioms`;
- three semantic controls.

- **`58a0a0294`, receipt 97: `lamN_onto` and `slab_eq_slabPoint`.** Every slab point over a kept page point is
  `slabPoint Λ_n θ q` with `q ∈ levelPants θ`.
- **`6d79ba44f`, receipt 98: `target_cover`.** Every point of `BoundarySphere 1` is one of:
  - a parent point (`‖q‖ = 8`);
  - a corrected coface point (`target s true s a`);
  - a flat slab point;
  - a point of Codex's literal `targetWindowActual s`.

  The open hole disks of a flat level are filled by the coface, which the proof shows by inverting the E1 base
  formulas (`exists_target_arcI/III`). `slabDomain` is compact, and `slabRealize` is continuous and injective.
- **`b86c4241c`, receipt 99: gluing tools.**
  - `exists_glue`: a continuous surjection from a compact space onto a T2 space is a quotient map.
  - `glue_injective`.
  - `lowerS_mem_radiusBoundary`: a plumbing boundary point off the OPEN small tube is on the small boundary. This is
    the converse of the receipt-96 lower case, via the library ball-fold fibres and `ballCocore_mem_sphere`.
  - The small filling is T2. The forced small pieces are injective and disjoint.
- **`88ec16ed3`, receipt 100: seam data.**
  - `level_window_coincide`: flat and window levels meet only at the floor and the ceiling.
  - `target_floorBand` and `target_ceilBand`: the coface bands are `bandPt (bandPar ·)` and `windowR (bandPt ·)`.
  - `window_longitude`: a coface point at a window level is on the floor band or the ceiling band.
  - `levelPants_floor` and `levelPants_ceiling`.
  - The outer circle lies in the closed corner disk.
  - `windowCol_outer`: the column over an outer page point runs at phase `θF + t/2`.
- **`27e81ed18`, receipt 101: `exists_chi`, all 16 seam cases.** The target cover is the compact surjection
  `Etgt : OuterTorus 1 ⊕ Parameters ⊕ slabDomain ⊕ (Page × I) → BoundarySphere 1`. On the window piece it is
  `J ∘ Φ ∘ Ξ`. The source values are `Gsrc`: `smallSourceOuter`, `smallSourceCoface`, `slabPoint Λ_n` and
  `lower ∘ windowCol`. `compat` proves that equal targets have equal sources, so there is a continuous `χ` with
  `χ ∘ Etgt = Gsrc`.

## The window product is data, not an assumption

Receipt 101 takes Codex's window product as a structure `WindowProduct s` holding `Φ` and the three contract
equations. `nonempty_windowProduct` derives it from `FullProductExists s`. `FullProductExists` is not proved,
assumed as an axiom, or replaced anywhere. The terminal ψ will be stated with `FullProductExists s` as an explicit
hypothesis until Codex delivers `Φ`.

## Open, in this lane (next, in order)

1. Source separation (`Gsrc p = Gsrc p' → Etgt p = Etgt p'`), then injectivity of `χ` (receipt 99
   `glue_injective`):
   - parent/slab and parent/window: the outer region is flow-invariant, and its page points are outer page points;
   - coface/slab and coface/window: periodic tube coordinates, flow `w ↦ w + it`, with
     `hidden_inside`, `floorH` and `ceilH`;
   - slab/window: the orbit return law, as in `injective_windowCol`.
2. `χ` lands on the small boundary (`lowerS_mem_radiusBoundary`). It hits all of it (`sourceCover`, receipt 96, with
   `slab_eq_slabPoint`).
3. `ψ_small := χ⁻¹` by compact-to-T2. Then `ψ := (actualSmallBoundaryHomeomorph s).trans ψ_small`, with the parent and
   coface equations, and finally `exists_actual_boundary_psi` and `corrected_signed_framed_checkpoint`.
   - Gauge: `rL = true`, `rN = s`.
   - Both are conditional on `FullProductExists s`.

No claim of ψ, `exists_actual_boundary_psi`, Casson standardness, DET, HC or Poincaré. No public push.
