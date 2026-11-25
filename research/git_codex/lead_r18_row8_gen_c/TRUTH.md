# TRUTH — Definition & Edge-Case Audit (`LEAD-R18-D` / `Poincare4D.A9G`)

## Verdict: **SURVIVES** (all four clauses (a)–(d), T1, and T2)

Before writing official modules, all four clauses mentioned in the unreviewed note
`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_a9/c2/GENERAL.md` part (a)
were checked directly against the frozen Lean definitions (`Row3GeometryR32`, `NormalCrossings`,
`BasedSurface`, `Complement`, `collarPortParams`, `collarCylRaw`, `joinedTorus`) and tested on
degenerate inputs in `dev/probe/TruthAndFullCheck.lean`.

---

## 1. Clauses (a) `core_disjoint` and (b) `other_core` — including sibling ports on the SAME level-1 block

- **Closed child disks (`‖x‖ ≤ r_a`, `‖y‖ ≤ r_b`, including seam boundary `‖x‖ = r_a`):**
  `collarCore_disk` maps into depth-2 vertex `(Q.children 1).symm a`. Distinct ports `a ≠ b` give
  distinct depth-2 vertices (`(Q.children 1).symm.injective`), whose full `nodeBlock` images are
  disjoint in `Handle Q` by `CassonDesignRealization.ArbitraryTree.disjoint_regions Q 2` (even on
  block boundaries).
- **Closed child disk vs. strict exterior (`‖y‖ ≤ r_b`, `r_a < ‖x‖`) and vs. `joinedTorus a`:**
  For `r_a < ‖x‖`, `u = r_a / ‖x‖ ∈ (0, 1)`, so `collarCylRaw_interior_iff` places `(collarCore x).val`
  in `blockInterior (Q.sign 1 a.1)` at depth 1. Likewise `inwardTorus_raw_read` gives
  `‖v.1‖ = witnessedRadius * normalRadius < normalRadius`, placing `(joinedTorus a p).val` in
  `blockInterior (Q.sign 1 a.1)` at depth 1. `SmoothStageLead.nodeBlock_eq_of_interior` separates any
  depth-1 block-interior point from any depth-2 point (`1 ≠ 2`).
- **Strict exterior vs. strict exterior on distinct level-1 vertices (`a.1 ≠ b.1`):**
  Separated by `disjoint_regions Q 1`.
- **Sibling ports on the SAME level-1 block (`a.1 = b.1 =: v`, `a.2 =: k ≠ l := b.2`):**
  Unfolding `collarCylRaw 1 u τ` (`0 < u < 1`) across all four `τ`-strips (`conePiece false`,
  `localPiece`, `conePiece true`, `outsidePiece`), every strict-exterior block point `p` satisfies
  `PortPieceProp (Q.sign 1 v) k p`:
  1. **Type I (`localInclusion` strictly inside port faces):** `p = localInclusion sign k q` with
     both `closedRealization` coordinates of norm `< portRadius` (holds on `localPiece` because
     `collarDepthProf > 0` for `u < 1`, and on the `dist < portRadius` branch of `cdisk` by
     `cdisk_le` + `patchCoord_norms_le`).
  2. **Type II (`outsideInclusion` confined to the `k`-th strip):** `p = outsideInclusion sign o`
     with `|(o.1 : ℂ).re - 4 * k.val| < 3 / 2` (holds on the `portRadius ≤ dist < 1/2` branch of
     `cdisk` since `(center (k, j)).re = 4 * k.val ± 1`, and on `outsidePiece` since
     `blockCenter k = 4 * k.val` and `|(gamma t 0).re| ≤ 1` on `t ∈ [0, 1]`).
  For `k ≠ l`:
  - Type I_k vs. Type I_l: `isClosedEmbedding_localsInclusion` is injective on `Σ k, LocalPatch`, forcing `k = l`.
  - Type I vs. Type II: `ThreeStageSmoothAtlas.cell_ne_lower` forbids equality with any `outsideInclusion` point.
  - Type II_k vs. Type II_l: `isClosedEmbedding_outsideInclusion` forces `(oa.1 : ℂ).re = (ob.1 : ℂ).re`,
    contradicting `|4 * k.val - 4 * l.val| ≥ 4 > 3/2 + 3/2`.
  Moreover `joinedTorus a p` always satisfies Type I for `a.2`, so the exact same lemma
  `portPieceProp_disjoint` proves `other_core` (`joinedTorus_disjoint_collarCore`).

---

## 2. Clause (c) `crossings` — ports with 0 child kinks and ports with ≥ 2 child kinks

- Checked `NormalCrossings` (`R4DStatements.lean:59–68`) with `count := childCount Q 1 a`,
  `first i := center (i, false)`, `second i := center (i, true)`:
  - **Zero child kinks (`childCount Q 1 a = 0`, non-`LowNonterminal` tree):**
    `outerRadius 0 = 4 > 0`, `Fin 0` is empty, and `collarCore_noExteriorDoublePoints` +
    `childDisk_coincidence_classification` on `Fin 0` show `collarCore` is globally injective, so
    `NormalCrossings` holds with `count = 0`.
  - **Multiple child kinks (`childCount Q 1 a ≥ 2`):**
    `joinedCore_child_centres_meet` and `joinedCore_child_crossing_det` already hold for arbitrary
    `i : Fin (childCount Q 1 a)`. For `simple : collarCore (center (i, false)) = collarCore (center (j, false)) → i = j`,
    `childDisk_coincidence_classification` either equates the source points (giving `i = j` via
    `center_separation`) or equates a `(·, false)` center (`4 * m + 1`) with a `(k, true)` center
    (`4 * k - 1`), which is impossible over `ℤ` (`4 * m + 1 ≠ 4 * k - 1`).
  - Compiled non-vacuously on `zeroTwoChildTree` (`childCount = 2` on `zeroTwoPos`, `childCount = 0`
    on `zeroTwoNeg`, `¬ LowNonterminal zeroTwoChildTree 2`) and `multiPortTree` (`childCount = 2` and `1`).

---

## 3. Clause (d) `core_based` — `BasedSurface` and unconditional path-connectedness of `Complement Q`

- **Subtlety found during attack:** `generalCollarGeometryR2` does **not** assume `LowNonterminal Q 2`,
  whereas `Row4Design.B4A.complement_pathConnected` (`B4AConn.lean:177`) requires `LowNonterminal Q 2`!
- **Verification on arbitrary `LevelTree`:** Inspecting `B4AConn` and `LowSpineCollar`/`CollarSurjectivity`
  revealed that `LowNonterminal Q 2` was used *only* to pick one initial point of
  `ThreeStageLowSpineComplement Q`. Every geometric step works for arbitrary `n = 0, 1, 2, …`:
  - `outerRadius n = 4 * (n + 1) > 0` even when `n = 0`, so every terminal depth-0/1/2 block has
    path-connected `Space sign`, nonempty path-connected `coreCompl sign`, and a nonempty attaching
    circle (`Edge.seam`) into its parent block off `RootCore Q`.
  - `pushX1`, `pushY1`, `pushTrack`, and `collarFree_flatPiece` take no nonterminality hypothesis;
    applying `FlatPiece.whisker` (when needed) to `pushX1 (rootBase Q b₀)` produces a basepoint of
    `ThreeStageLowSpineComplement Q` for **every** `Q : LevelTree`.
- **Conclusion:** `PathConnectedSpace (Complement Q)` holds unconditionally for **every** `Q : LevelTree`
  (`complement_pathConnected_general`), so `collarCore_based` holds with the **exact same** basepoint
  `base := (collarPortParams S hSeam a₀).collarCore 0` as `unaryCollarGeometryR2`.

---

## 4. Syntactic gate-type check for T1

- In `A9ZInhabitantsR2`, `unaryCollarGeometryR2` resolves `FourSpace` to `Poincare4D.A9Y.FourSpace`.
- `dev/probe/TruthAndFullCheck.lean` peels the first 7 `forallE` binders of `unaryCollarGeometryR2`,
  drops `hport`, `k₀`, `hk` via `lowerLooseBVars 3 3`, and checks syntactic `Expr` equality (`==`)
  against `Poincare4D.A9G.generalCollarGeometryR2`: **exact match**.
