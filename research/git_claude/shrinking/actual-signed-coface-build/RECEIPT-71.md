# Compile and axiom receipt 71 — E2.7g–h: the torus side of the outside region as two Jordan cells

- Same task, CL-ACTUAL-BOUNDARY-PSI. Builds on receipts 69–70. Design: `E2-SOURCE-CHART-DESIGN.md`, step 5.
- Sources (`research/git_claude/shrinking/`):
  - `ActualBoundaryPsiAnnulusCells.lean`, 119 lines, sha256 `9eb74eebacd354dcc1f53c213916f9b898a615feabe6f0139f1869f9dd4bea4e`;
  - `ActualBoundaryPsiTargetCells.lean`, 955 lines, sha256 `0ef1178b16ce087a82f11e2cfee92216b2b1d0132d58f90b8d6fe3d5de8b127b`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log for both (`compile-psi-e2m-*.txt`).
- Owned audit (`AuditTargetCells.lean.txt`): `AUDIT-TARGETCELLS owned declarations=248 nonstandard=0`
  (`audit-psi-e2m.txt`). Only `propext`, `Classical.choice`, `Quot.sound`.
- Controls (`ControlPsi-e2m.lean.txt`, `control-psi-e2m.txt`; exit 1). All three fail semantically:
  1. The two closed target cells are claimed to meet in the straight cut only. The goal left is `eK1 ∪ eK2 = eK1`.
  2. The straight cut is claimed to reach the lower semicircle at the left corner point. The goal left is `pR = pL`.
  3. The cells are claimed to fill the whole rectangle, corner disk included. The goal left is
     `rep '' closedRect = rep '' (closedRect \ ball c₀ (1/40))`.

## Proved

- **`annulus_cells`** (generic, `AnnulusCells`). Take a planar Jordan annulus: an outer curve `Ou ∪ Od` cut at
  `a, b`, and an inner curve `Iu ∪ Id`. Join them by cuts `K1` (from `a` to `c`) and `K2` (from `d` to `b`). Assume the
  two DG crosscut conditions, and that the cuts avoid `inside (Iu ∪ Id)`. Then:
  - `(Ou ∪ Od ∪ inside) \ inside (Iu ∪ Id)` is the union of the closed cells bounded by `Ou ∪ P` and `A1 ∪ Id`, where
    `P = K1 ∪ Iu ∪ K2` and `A1 = K1 ∪ Od ∪ K2`;
  - the two cells meet exactly in `K1 ∪ K2`.

  Every Jordan curve involved comes from `PlanarJordan.isJordanCurve_cut_arc_union`. This is receipt 69's argument
  with the geometry removed.
- **The torus side of the outside region** (`TargetCells`), in unsheared torus coordinates `A'`.
  - The region is the rectangle `[-1/4, 1/4] × [1/2, 1]` minus the corner disk of radius `1/40` about `c₀ = (0, 3/4)`.
  - Cut `K1` is straight, from the port point `T = (1/8, 1)` to `R = (1/40, 3/4)`.
  - Cut `K2` is bent, from `B = (1/8, 1/2)` through `V = (-1/8, 5/8)` to `L = (-1/40, 3/4)`.
  - Every piece is identified with an explicit coordinate set (`range_g*`), including both semicircles via `arg`.
  - All pairwise meets, both cut pairs and the outer Jordan curve are proved.
  - `inside_Out`: the inside of the rectangle boundary is the open rectangle, by
    `connectedComponentIn_eq_of_frontier_disjoint`.
  - `inside_In`: the inside of the corner circle is the open disk.
  - `hPC2`: the open upper semicircle is inside the second-step curve. Its top point is not inside `Lu`, because the
    vertical ray above it avoids `Lu`. A connectedness argument then places the whole semicircle inside.
  - **`target_cells`**: `rep '' (Q \ ball c₀ (1/40))` is the union of `closure (inside Lu)` and
    `closure (inside Ld)`, and the two meet exactly in `K1 ∪ K2`.
- The layout is the same for both signs. Lifting `rep`-coordinates through the boundary charts:
  - for `s = true`, the bottom edge of the lower Hopf region is parametrized so that the base point `-5/4` also sits at
    `X = 1/8`;
  - the pairing with the source cells `Lup`, `Ldn` of receipt 69 is linear on every piece (recorded in the next
    handoff).

## Not claimed

The boundary loops and the Schoenflies cell maps, the negative-sign lower Hopf region, the pasted chart `A`, `Λ_n`, the
isotopy, the window, E2, CP2, ψ.
