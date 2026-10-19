# Handoff 12 — CL-WHITEHEAD-HOOK-SLICES: exact one-stage hook slices of the actual tube

2026-10-19, Claude (Desktop, `agent/claude`). Packet `coord/dispatch/claude-whitehead-hook-slices/BRIEF.md` (integration
`8d843280`); ACK `d73a3da6`. Same actual `tubeChart`, no rotated tower; no existing source changed.

- Prerequisite: **`fc9cc79f`**, `shrinking/WhiteheadSpanningDiskSlice.lean` (261 lines, sha256 `d87eb58d…a66448b1`,
  15 theorems, receipt `RECEIPT-11.md`).
  - Nested stages: `tubeStage`, `tubeChart_mapsTo_stageT`, `tubeStage_succ_subset`.
  - Exact piece angles: arcs in `(θB, 2π + θA)`, hook A in `θA + [0, 33/4096]`, hook B in `θB - [0, 33/4096]`.
  - `slice_generic`: for `θA + 33/4096 < θ₀ < 2π + θB - 33/4096` the slice is EXACTLY the two meridian disks at
    `(θ₀ + 3π - 3/4)/4` and `(9π - 3/4 - θ₀)/4`.
  - `hatchA_inter_stage`: hatch A meets the next stage in exactly the meridian disks at `9π/8 - 15/64` and
    `15π/8 - 9/64`.
- Producer: **`cbbe60be`**, `shrinking/WhiteheadHookSliceGeometry.lean` (312 lines, sha256 `d94c396b…de62c76b`, 27
  theorems, receipt `RECEIPT-12.md`).
- Both: official Lean 4.35, exit 0, zero warnings, standard three axioms, no `sorry`/`admit`/`axiom`.

## Delivered terminals (`d(ζ) = 1/4 + wtr·Re ζ`, `0 ≤ R ≤ 2`)

- `tubeChart_hookA_eq` / `tubeChart_hookB_eq` and, via the original `hookA_param` / `hookB_param`,
  `hookAPoint_eq_tubeChart` / `hookBPoint_eq_tubeChart`. These are the explicit hook points
  `(θA + wtε d cos φ, d sin φ + i wtr Im ζ)` and `(θB - wtε d cos φ, i d sin φ - wtr Im ζ)`.
- `hookA_angle_eq_iff`, `hookB_angle_eq_iff`, and `tubeChart_hookA/B_angle_eq_iff` in the source parameter: for
  `0 < a < 64π` the plane `θA + wtε a` (resp. `θB - wtε a`) contains the hook point iff `d(ζ)·cos φ = a`. Both
  directions use genuine `Real.Angle` equality with no wrap.
  **Formula-level boundary:** `64π = 2π/wtε` is the exact no-wrap range. At `a = 64π + x`, `0 ≤ x ≤ dmax`, the angle
  wraps onto the hook again, so the unrestricted two-way statement is false.
- `hookSlice R a = {(φ, ζ) | -π/2 ≤ φ ≤ π/2, ‖ζ‖ ≤ R, d(ζ) cos φ = a}`: `isCompact_hookSlice`. The image identities
  `hookAPoint_image_hookSlice` / `hookBPoint_image_hookSlice` say: image = actual `tubeChart '' hookA/BSource R`
  (σ in the original hook interval, `‖ζ‖ ≤ R`) ∩ {angle plane}.
- `hookDmin_pos`, `hookD_mem`: `0 < dmin = 1/4 - wtr R ≤ d(ζ) ≤ dmax = 1/4 + wtr R`.
- `hookSlice_eq_empty` (`a > dmax`).
- `hookSlice_split` (`0 < a < dmin`): the parts `φ ≤ 0` and `φ ≥ 0` are compact, cover, are disjoint, and satisfy
  `2·arccos(a/dmin) ≤ q.1 - p.1` with `arccos(a/dmin) > 0`.
- `hookSlice_cap` (every `a > 0`): `|φ| ≤ arccos(a/dmax)`.

## Exact remaining multi-stage obligation (not claimed, not assumed)

- **M1 — complete one-stage classification.**
  - Clasp angles `θ₀ ∈ (θB, θA)`: four meridian disks at `sI`, `sI + π/2`, `sIII`, `sIII - π/2`, after range checks.
  - Hook-range angles: the slice is the two arc meridian disks ∪ the hook-slice image above.
  - Same method as `slice_generic`; not yet in Lean.
- **M2 — tilted next slices.** In the next frame, a hook-slice piece is not a constant-angle plane. In source
  coordinates it is the pair of graphs `u = cA ∓ arccos(a/d(ζ))/κH` (one cap when `a ≥ dmin`). Its next-stage
  intersection is therefore `graph ∩ Φ '' T₂`, not a planar slice.
  - Needed: a one-stage statement for graph surfaces `{θ = g(z)}` with `Lip g` small. The pieces are graph-tilted arc
    cross-sections, with transversality and a tilt-propagation bound (tilt contracts roughly by `wtr/4` across an arc
    stage). This must be proved, not assumed.
- **M3 — caps.** For `dmin ≤ a ≤ dmax` the cap spans `|φ| ≤ arccos(a/dmax)`. For `R = 2`,
  `arccos(dmin/dmax) ≈ 0.349`, i.e. source extent `≈ 0.17` and frame size `≈ 0.17` — much larger than a generic
  cross-section (`≈ 4·wtr`). It is tangent at `a = dmax`. Needed: next-stage pieces in the cap's interior, and how
  their sizes behave.
- **M4 — all depths.** Every depth-`q` piece is a finite union of nonempty compact pieces, with next pieces in the
  interiors of current ones and `sup diam → 0`. This is the input of `injOn_limit_of_pieces` / `exists_relevel`.
  - `tubeChart` is not a contraction (core speed 4), so smallness must come from the normal radius (`wtr` per stage)
    and the tilt/cap analysis.
  - The certified orbit witnesses (hook B range at depth 7 below hatch A, depth 4 below hatch B) are external
    arithmetic evidence only. Their π enclosure and the identification of the orbit tree with iterated geometry are
    not Lean-certified.

Original Casson/DET/Poincaré remain incomplete; no original-theorem acceptance is claimed.
