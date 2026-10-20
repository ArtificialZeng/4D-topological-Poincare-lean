# Compile and axiom receipt 72 — E2.7i: the two outside cell maps

- Same task, CL-ACTUAL-BOUNDARY-PSI. Builds on receipts 69 (page cells) and 71 (torus cells). Pairing table:
  handoff `e5b9299ad`.
- Source: `research/git_claude/shrinking/ActualBoundaryPsiCellMaps.lean`, 606 lines, sha256
  `a42eab4542eed4365c099bf21075a7852d6807186e98e7b29efc94d9c2c90e9b`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e2n-CellMaps.txt`).
- Owned audit (`AuditCellMaps.lean.txt`): `AUDIT-CELLMAPS owned declarations=151 nonstandard=0` (`audit-psi-e2n.txt`).
  Only `propext`, `Classical.choice`, `Quot.sound`.
- Controls (`ControlPsi-e2n.lean.txt`, `control-psi-e2n.txt`; exit 1). All three fail semantically:
  1. The lower corner semicircle is claimed paired with `semiD`. The goal left is `semiU 1 = semiD (1/2)`, that is
     `-3 = -3i`.
  2. The first half of the lower-right boundary loop is claimed to end at `R`. The goal left is `rep cBR = rep R`.
  3. The lower-right loop is claimed to trace the upper-left cell. The goal left is `Lu = Ld`.

## Proved

- **`exists_cell_map`** (generic). Two loops with the same parameter give a plane homeomorphism `F`, with
  `F (g t) = f t` on the boundary and `F '' closure (inside (g '' I)) = closure (inside (f '' I))`.
  - The proof uses the receipt 65 loop lemma, then `Schoenflies.jordan_schoenflies_of_homeomorph`, then
    `PlanarJordan.image_inside`.
- **Pairings descend to pieces** (`pair_cat`, `pair_rev`), through the library glued parametrisation
  `Schoenflies.concatenate`.
- **The four boundary loops** are proved to be loops (`Schoenflies.IsLoop.concatenate`, every meet checked). Their images
  are exactly the receipt 71 cell boundaries `Target.Lu`, `Target.Ld` and the receipt 69 cell boundaries `Lup`, `Ldn`.
- **`cell_up`**: a plane homeomorphism with `F '' closure (inside Target.Lu) = closure (inside Lup)`. Its boundary values
  on the six pieces are:

  | torus piece | page piece |
  |---|---|
  | `Iu` | `semiU` |
  | `K2` | `kapL` |
  | `BR` | `aUL` |
  | `RS` | `edge false` |
  | `TR` | `aUR` |
  | `K1` | `kapR` |

- **`cell_dn`**: the same for `Target.Ld` onto `Ldn`, with:

  | torus piece | page piece |
  |---|---|
  | `K1` | `kapR` |
  | `TL` | `aDR` |
  | `LS` | `edge true` |
  | `BL` | `aDL` |
  | `K2` | `kapL` |
  | `Id` | `semiD` |

  The two cell maps therefore agree pointwise on both cuts.

## Not claimed

The page-valued outside map, the negative-sign lower Hopf region, the pasted chart `A`, `Λ_n`, the isotopy, the window,
E2, CP2, ψ.
