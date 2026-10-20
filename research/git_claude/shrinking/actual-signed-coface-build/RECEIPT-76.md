# Compile and axiom receipt 76 — E2.7n–o: the negative-sign local region cut at height `ρ`; the rectangle loop

- Same task, CL-ACTUAL-BOUNDARY-PSI. Builds on receipts 71–75. It is the first part of the `s = true` Hopf region, which
  the receipt 75 pants map `Λ_n` needs.
- Sources:
  - `research/git_claude/shrinking/ActualBoundaryPsiHLow.lean`, 768 lines, sha256
    `1c439cceca986ba91e655980686bcfa4c7e4386e3edc5bc4e97fbce4e66352fe`;
  - `research/git_claude/shrinking/ActualBoundaryPsiRectLoop.lean`, 312 lines, sha256
    `06fe7d569d6ed3b7666d1e441a465a5e74841ef6549e754eab83f554fa5ad29d`.
- Official Lean 4.35.0 via `compile-small2.sh`: both exit 0 with empty logs (`compile-psi-e2r-HLow.txt`,
  `compile-psi-e2r-RectLoop.txt`).
- Owned audit (`AuditHLow.lean.txt`, both modules): `AUDIT-HLOW owned declarations=183 nonstandard=0`
  (`audit-psi-e2r.txt`). Only `propext`, `Classical.choice`, `Quot.sound`.
- Controls (`ControlPsi-e2r.lean.txt`, `control-psi-e2r.txt`; exit 1). All three fail semantically:
  1. The crosscut is claimed to lie at the port height. The goal left is `rho true = gap`.
  2. The lower cell is claimed to be the kept local region at heights `≥ ρ`. The goal left is the set equation with `≤`
     on one side and `≥` on the other.
  3. The inside of the rectangle loop is claimed to be the closed rectangle. The goal left is
     `repr '' oRect a b c d = repr '' cRect a b c d`.

## Proved

**The library local kept region (`ActualBoundaryPsiHLow`).** For `s = true` the strip bends inside the Hopf annulus,
so below height `ρ` the kept Hopf region is not a product. The file uses the library planar model `planeMap` of the
whole local kept piece.
- `range_pm`: its image is `closure (inside J₀)`. Here `J₀` is the library boundary curve: two seams and two ports.
- `pm_re`: the first plane coordinate is the Hopf height.
- `pm_top`: at height `ρ` the library section angle is `π/2`. So the kept point of meridian angle `kHinv X` goes to
  `rep (ρ, kHinv X - 3π/2)`.
- `kept_level_rho`: every kept local point at height `ρ` is of this form.

**The cut at height `ρ`.**
- Seam heights are `sigA t` up to the local time `tρ = 2 ℓ_H(ρ)`. After `tρ` they are `≤ ρ`, and they equal `ρ` only
  at `tρ`. The port heights are `±gap`.
- `cutJ0`: `J₀` is cut at the two seam points of time `tρ` into two arcs. `Aup` lies at heights `≥ ρ` and runs through
  the port `+gap`. `Alow` lies at heights `≤ ρ` and runs through the port `-gap`.
- `Pc`: the crosscut is the kept segment at height `ρ`, parametrized by `kHinv`.
  - `Pc_zero`, `Pc_one`: it runs between the two cut points.
  - `hPC_low`: off its ends it lies inside `J₀`.
- `cells_rho` (DG `closed_crosscut_regions`): the closed region is the union of the closed cells of `Aup ∪ Pc` and
  `Alow ∪ Pc`, and the two cells meet exactly in `Pc`.
- `closure_inside_re_le/ge`: a Jordan curve in a closed half-plane has its closed cell in it. The proof uses a ray to
  infinity and `subset_outside_of_unbounded`.
- **`D_low_eq` and `D_up_eq`**: the lower cell is exactly the kept local points at heights `≤ ρ`. The upper cell is
  exactly those at heights `≥ ρ`.

**The rectangle loop (`ActualBoundaryPsiRectLoop`, generic).** Take `a < b` and `c < d`.
- `loop_rect`: the four straight sides give a loop `eL · eU · eR⁻¹ · eD⁻¹`.
- `image_rect`: its image is the rectangle boundary.
- `inside_rect`: its inside is the open rectangle.
- `closure_inside_rect`: its closed cell is the closed rectangle.

## Not claimed

None of the following is proved here:
- the cell map of the lower cell onto a rectangle;
- `HRegion true`, hence `Λ_n` for `s = true`;
- the choice of `kW`;
- the band part of the chart and the homeomorphism `A`;
- the isotopy, the window, E2, CP2 and ψ.
