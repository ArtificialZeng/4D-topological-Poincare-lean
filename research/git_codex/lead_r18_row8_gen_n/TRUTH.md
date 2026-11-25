# TRUTH — Verification of `GENERAL.md` Part (a) and Clauses (a)–(d) of `Row3GeometryR32`

Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r18_row8_gen_n`
Date: 2026-11-25

## Overall Verdict: **SURVIVES (all four clauses (a)–(d) are TRUE for every `LevelTree` `Q`, `SmoothStage Q 2` `S`, `SeamRead S` `hSeam`, and `a₀ : PortIndex Q 1`, with NO `LowNonterminal` or uniqueness hypothesis).**

## Clause-by-Clause Attack and Verification

1. **Clause (a): `core_disjoint : ∀ a b, a ≠ b → Disjoint (range (core a)) (range (core b))` — SURVIVES**
   - **Cases tested against definitions:**
     - Strict child disks (`‖x‖ < r_a`, `‖y‖ < r_b`): lie in block interiors of depth-2 blocks `(Q.children 1).symm a ≠ (Q.children 1).symm b`; separated by `SmoothStageLead.nodeBlock_eq_of_interior`.
     - Strict child disk vs. closed exterior (`‖x‖ < r_a`, `‖y‖ ≥ r_b`, including seam points `‖y‖ = r_b` where `u = 1`): depth 2 vs. depth 1; separated by `SmoothStageLead.nodeBlock_eq_of_interior` (`2 ≠ 1`).
     - Closed exterior vs. closed exterior on distinct level-1 blocks (`a.1 ≠ b.1`, including `u = 1` seam points): separated by `CassonDesignRealization.ArbitraryTree.disjoint_regions Q 1` together with `region_layer_cover`.
     - **Sibling ports on the SAME level-1 block (`a.1 = b.1`, `a.2 ≠ b.2`), opposite kink signs (`false`/`true`), across all 4 branches of `collarCylRaw` (`conePiece false`, `localPiece`, `conePiece true`, `outsidePiece`) and at `u = 1`:**
       Every exterior point of port `k = a.2` satisfies `PortZone (Q.sign 1 v) k p`: either `p ∈ range (localInclusion _ k)` or `p = outsideInclusion _ o` with `|(o.1 : ℂ).re - 4k| < 3/2` (since `outsidePiece` has `|(gamma(t,0)).re| ≤ 1` and `conePiece` uses `cReg (k, j)` with `dist z (center (k, j)) < 1/2`, hence `|z.re - 4k| < 1 + 1/2 = 3/2`).
       For `k ≠ l`, `|4k - 4l| ≥ 4`. Local-vs-local is separated by `FiniteKinkPlumbing.disjoint_locals`; outside-vs-outside by injectivity of `outsideInclusion` (`3/2 + 3/2 = 3 < 4`); local-vs-outside by `adjunction_cell_eq_lower_iff` forcing `|(o.1 : ℂ).re - 4k| ≤ 1 + portRadius = 5/4` (`5/4 + 3/2 = 11/4 < 4`).

2. **Clause (b): `other_core : ∀ a b, a ≠ b → Disjoint (range (torus a)) (range (core b))` — SURVIVES**
   - **Cases tested against definitions:**
     - `joinedTorus a p` lies in `blockIn Q 2 1 one_le_two a.1 (localInclusion (Q.sign 1 a.1) a.2 _)` (by `inwardTorus_raw_read`), which satisfies `PortZone (Q.sign 1 a.1) a.2` directly.
     - Separated from strict child disk of `b` by `nodeBlock_eq_of_interior` (`2 ≠ 1`), from exterior of `b` with `b.1 ≠ a.1` by `disjoint_regions Q 1`, and from sibling port exterior (`b.1 = a.1`, `b.2 ≠ a.2`, all 4 `collarCylRaw` pieces, both signs, `u ∈ (0, 1]`) by `portZone_disjoint`.

3. **Clause (c): `crossings : ∀ a, NormalCrossings (core_immersion a)` — SURVIVES**
   - **Degenerate and general cases tested:**
     - `childCount Q 1 a = 0` (no child kinks): `NormalCrossings` permits `count := 0`; `distinct`, `transverse`, `simple` are vacuous on `Fin 0`, and `complete` holds because `collarCore_noExteriorDoublePoints` and `childDisk_coincidence_classification` rule out all double points.
     - `childCount Q 1 a ≥ 2` (several child kinks): `count := childCount Q 1 a`, `first k := center (k, false)`, `second k := center (k, true)`. Transversality uses `joinedCore_child_crossing_det` for arbitrary `k`; `simple` follows from `childDisk_coincidence_classification` and `FiniteKinkPorts.center_separation` (`center (i, false) ≠ center (j, false)` for `i ≠ j` and `center (u, false) ≠ center (v, true)` for all `u, v`).

4. **Clause (d): `core_based : ∀ a, BasedSurface (core a) base` — SURVIVES (on the SAME `base := (collarPortParams S hSeam a₀).collarCore 0`, with NO `LowNonterminal` hypothesis)**
   - **Checked against definitions:**
     - `BasedSurface f base` requires `point : Plane`, `whisker : Path base (f point)`, and `access : ∀ z, Path point z`. With `point := 0` and `access z := Path.segment 0 z`, only `Joined base (core a 0)` in `Complement Q` is needed.
     - Inspecting `B4AConn.lean` (`complement_pathConnected`) revealed that `LowNonterminal Q 2` was ONLY used there to establish `Nonempty (ThreeStageLowSpineComplement Q)` — the actual joining proof `Joined x y` in `RootComplement Q` and `ThreeStageLowSpineComplement Q` (and hence `Complement Q` via `complementHomeomorph` and `r2_spines_eq`) holds unconditionally for EVERY `Q : LevelTree` (including trees with `kinkCount = 0` vertices, i.e., NOT `LowNonterminal`).

## Compiled Probe Evidence

- `dev/probe/ProbeAll.lean`, run `004-ProbeAll`: **exit 0** (226 s, peak RSS 4.32 GB).
- Verified all four clauses (a)–(d), `generalCollarGeometryR2` (T1, exact type checked against `unaryCollarGeometryR2`), `anyTreeGeometryR2` (universal inhabitant for every `Q : LevelTree` with `a₀ : PortIndex Q 1`), and `multiPortGeometryR2` on `dualSignMultiPortTree` (which simultaneously instantiates: two sibling ports on block 0 of opposite signs `false`/`true`, a third port on block 1, and child kink counts `2`, `0`, `1` — note that `dualSignMultiPortTree` is NOT `LowNonterminal` at depth 2 because vertex 1 at depth 2 has `kinkCount = 0`).
- All 7 targets print axioms `[propext, Classical.choice, Quot.sound]` only.
