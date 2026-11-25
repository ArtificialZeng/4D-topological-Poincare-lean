# HANDOFF — `LEAD-R18-A` (`H1A`: Closed H1 Frame Assembly & Master Frame H1 Discharge)

- **Parent Scope**: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r18_h1_asm_c`
- **Active Nested Scope (for acceptance gate)**: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r18_h1_asm_c/u1`
- **Module / Namespace**: `H1AAssembly` / `Poincare4D.H1A`
- **Main Status**: **CLOSED** — **H1 open leaves: 3 → 0** (master frame R4 open leaves: **49 → 46**; `poincare_4d_topological` / `H9Target.{u}` remains **INCOMPLETE**).

---

## 0. Environment Clash Report & Soundness of Nested Scope `u1`

Running the pre-existing `dev/probe/LeadImport.lean` in the parent scope (`dev/probe/runs/001-LeadImport/log.txt`, 249 s, `exit=1`) revealed why the 240 s cap had cut it off right before failure and exposed two environment issues across the four predecessor scopes (`I4`, `I3`, `I5`, and `H345MasterR4`), without editing, copying, or rebuilding any accepted `.olean`:

1. **`DifferentialGeometry` package-root split (import error in `001-LeadImport`)**:
   - **Failing module**: `DifferentialGeometry.Topology.Morse.Rearrangement.NegDual` (along with its 5 sibling `DifferentialGeometry.*` modules imported transitively by `H345MasterR4`: `Analysis.ODE.TimeDependentFlow.FiniteOrder.CompactSupportFlow`, `Analysis.ODE.TimeDependentFlow.FiniteOrder.Suspension`, `Topology.VanKampen.CellAttachment`, `Topology.VanKampen.CellAttachmentFundamentalGroup`, and `Topology.VanKampen.SimplyConnectedCover`).
   - **Directory 1 (`[23]` in parent `LEAN_PATH`)**: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/dev/staging/union` — contains `1,874` `DifferentialGeometry` `.olean`s (`1,804` base symlinks + `70` staged H1 I5/I3/I4 objects including `Topology.PlanarJordan.SmoothSchoenflies` and `Analysis.Calculus.CurveSubdivision`), **missing** the `6` `H345MasterR4` modules above.
   - **Directory 2 (`[1364]` in parent `LEAN_PATH`)**: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h7_first_seam_r16/environment/H345DependencyOverlay` — contains `1,810` `DifferentialGeometry` `.olean`s (the **exact same** `1,804` base `.olean`s + the `6` `H345MasterR4` symlink objects), **missing** the `70` H1 I5/I3/I4 modules.
   - **SHA-256 verification**: Across all `1,804` `DifferentialGeometry` `.olean`s in their intersection, **0 SHA-256 hashes differ** (every shared `.olean` is byte-for-byte identical). However, in Lean 4.35.0, `Lean.SearchPath.findWithExt` resolves hierarchical `DifferentialGeometry.*` modules exclusively from the **first** `LEAN_PATH` entry containing a `DifferentialGeometry/` directory, without falling back to later entries when a submodule `.olean` is absent. Neither Directory 1 nor Directory 2 alone contains all `1,880` (`1,804 + 70 + 6`) modules.
   - **Resolution (zero copies, zero rebuilds)**: Created `u1/environment/dg_symlink_union/DifferentialGeometry` containing **only read-only `os.symlink` pointers** (`5,057` symlinks covering all `1,880` `.olean` files together with their `.olean.server`, `.olean.private`, `.ilean`, and `.ir` companions) directly to the underlying accepted read-only targets.

2. **`PlacementGeometry.olean` flat-module version order**:
   - Exhaustive SHA-256 comparison across all `~10,488` flat `.olean`s and all `Poincare4D` (`860`), `PoincareLib` (`41`), and `ClassifyingBundles` (`14`) `.olean`s of the four predecessor scopes found **0 package differences** and **exactly 1 flat `.olean` hash difference**:
     - `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_unified_environment_r2/union_r2/PlacementGeometry.olean` (`1c3d3b6975c2a47d...`, present in I4, I3, I5 base paths).
     - `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_unified_environment_r3/union_r3/PlacementGeometry.olean` (`2bf5912fb48af8cc...`, against which `H345MasterR4` was compiled).
   - **Path order used in `u1`** (created via `mkscope_from.py` with `base = lead_r18_h1_asm_c/environment/environment.json`):
     `[u1/objects, u1/environment/dg_symlink_union] + M4_LEAN_PATH_DIRS + remaining_H1A_LEAN_PATH_DIRS` (`1,462` entries, `max_seconds = 900`).
   - **Why this order is sound**:
     - `H345MasterR4` (`M4`) resolves **every single flat and hierarchical `.olean`** (`10,488` flat + `1,810` `DifferentialGeometry`) to the **exact SHA-256** it was compiled against (`0` diffs; `union_r3/PlacementGeometry.olean` precedes `union_r2`).
     - `I4VCloseI4`, `I3WConclusion`, and `I5XCircleClosure` do **not** import `PlacementGeometry` (an H4/H5 placement module outside H1's transitive closure) and resolve **every `.olean` in their transitive closures** (including all `1,874` `DifferentialGeometry` `.olean`s) to the **exact SHA-256** each accepted H1 module was compiled against (`0` diffs).

---

## 1. Gate Roots (PROVED, Official Build Exit 0)

All three targets of the brief are proved with **exact** kernel `Expr.beq` (`==`) types in `u1/source/H1AAssembly.lean` (60 lines):

| Target | Fully Qualified Name | Module | Official Receipt | Source SHA-256 | `.olean` SHA-256 |
|---|---|---|---|---|---|
| **T1** | `Poincare4D.H1A.exists_anchored_h1Target` | `H1AAssembly` | `u1/build/H1AAssembly-001.json` (exit 0, 206 s) | `62d226e3c9f1eb1c6c0c13b5e74521d712fb397d7b3f51b59d108fb584ff3133` | `dcdae21911a0979ce0d1989abb147a118ddf6f720702fce69ce7699bfc7871c0` |
| **T2** | `Poincare4D.H1A.ownH1LeavesR22_holds` | `H1AAssembly` | `u1/build/H1AAssembly-001.json` (exit 0, 206 s) | `62d226e3c9f1eb1c6c0c13b5e74521d712fb397d7b3f51b59d108fb584ff3133` | `dcdae21911a0979ce0d1989abb147a118ddf6f720702fce69ce7699bfc7871c0` |
| **T3** | `Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed` | `H1AAssembly` | `u1/build/H1AAssembly-001.json` (exit 0, 206 s) | `62d226e3c9f1eb1c6c0c13b5e74521d712fb397d7b3f51b59d108fb584ff3133` | `dcdae21911a0979ce0d1989abb147a118ddf6f720702fce69ce7699bfc7871c0` |

Exact type checks verified in `u1/dev/probe/AuditH1A.lean` (`u1/dev/probe/runs/006-AuditH1A/log.txt`, `exit=0`):
- **T1**: Kernel `Expr.beq` (`==`) identical to `Poincare4D.H1.Handle.I4V.exists_anchored_i4_closed` with `I4C.i4GeometryWR22 R ∧ (i3GeometryW R → i5GeometryW R → H1Target R)` replaced by `H1Target R`.
- **T2**: Kernel `Expr.beq` (`==`) identical to `Poincare4D.H345.OwnH1LeavesR22` (`levelParams = []`).
- **T3**: Kernel `Expr.beq` (`==`) and `levelParams = [u]` identical to `Poincare4D.H345.poincare_of_all_named_leaves_R4` with its 5th binder `(h1 : OwnH1LeavesR22)` removed and every other binder and conclusion `H9Target.{u}` unchanged in the same order.

---

## 2. Non-Vacuity Labels & Producers (COMMON §3.2)

- **T1 (`Poincare4D.H1A.exists_anchored_h1Target`) — NON-VACUOUS (PROVED UNCONDITIONAL on every Type-0 homotopy 4-sphere `(M, h : M ≃ₕ Sphere4, p : M)`)**:
  - **Accepted realization producer**: `Poincare4D.OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition h p` supplies the smooth puncture structure and initial decomposition `(c, hc, U, ⟨R₀⟩)` on `({p}ᶜ : Set M)`; `Poincare4D.H1.Handle.H1F.anchoredOriginalRealization R₀` (via `H1F.exists_anchored_original_countable_morse_decomposition` in `H1FAnchoredRealization`, threaded through `I4U.exists_anchored_r24_homotopic_half_arc` and `I4V.exists_anchored_i4_closed` in `I4VCloseI4`) re-anchors the compact exhaustion on the same `(c, hc, U)` to produce `R : OriginalRealization U` satisfying `H1F.InitialExhaustionMeetsSides R ∧ stagesMeetFrontier R`. Applying `I3W.i3GeometryW_holds R` (`I3WConclusion`) and `I5X.i5GeometryW_holds R` (`I5XCircleClosure`) to `I4V.exists_anchored_i4_closed h p` (which already supplies `I4V.i4HomotopicHalfArcLeaf_holds R`, `H1I2.R16.i2GeometryW_holds R`, and `neatLevelTarget_holds U`) yields `H1Target R` unconditionally on that `R`.

- **T2 (`Poincare4D.H1A.ownH1LeavesR22_holds : Poincare4D.H345.OwnH1LeavesR22`) — NON-VACUOUS (PROVED UNCONDITIONAL)**:
  - **What inhabits the own realizations quantified over**: `OwnH1LeavesR22 = OnOwnRealizations H1LeavesR22` universally quantifies over `(N : Type) [TopologicalSpace N] [T2Space N] [ChartedSpace Euclidean4 N] (_h : N ≃ₕ Sphere4) (p : N) (c : ChartedSpace Euclidean4 ({p}ᶜ : Set N)) (hc : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set N)) (U : Opens ({p}ᶜ : Set N)) (seed : OriginalRealization U)`. For **every** Type-0 homotopy 4-sphere `(N, hN : N ≃ₕ Sphere4)` and **every** puncture `p : N` — and specifically at `p := hN.invFun ⟨x, hx⟩` where the terminal consumer `Poincare4D.TopChainTerminal.terminal_of_ownProduct` (`OriginalRealizationTerminal`) instantiates the own-realization chain — the accepted producer `Poincare4D.OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition hN p` inhabits `(c, hc, U, ⟨seed⟩)` with `seed : OriginalRealization U`. At each such `seed`, `H1F.anchoredOriginalRealization seed : OriginalRealization U` is inhabited and `ownH1LeavesR22_holds` supplies `H1LeavesR22 seed` (`i3`, `i4`, `i5`), which `H345.h1Target_of_namedLeavesR22 seed` converts into `H1Target (H1F.anchoredOriginalRealization seed)` (compiled witness checked in `u1/dev/probe/AuditH1A.lean`, `006-AuditH1A`, `exit=0`).

- **T3 (`Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed`) — PROVED as the frozen target implication of `LEAD-R18-A`; CONDITIONAL / OPEN as a route to `H9Target.{u}`**:
  - Discharges `OwnH1LeavesR22` unconditionally from `Poincare4D.H345.poincare_of_all_named_leaves_R4` (H1 open leaves: `3 → 0`; master frame R4 top-level leaf contracts: `4 → 3`; master frame R4 open leaves: `49 → 46`).
  - As a route to `H9Target.{u}` (`poincare_4d_topological`), it remains **CONDITIONAL** on the remaining explicit binders of T3 (see §3 below), whose joint anchored B-active witness is still OPEN.

---

## 3. REDUCED Results (Remaining Master-Frame Hypotheses Outside H1)

- None of T1, T2, or T3 has any unproved H1 hypothesis (`H1 open leaves: 3 → 0`).
- For the project's top-level conclusion `Section10Skeleton.H9Target.{u}`, `Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed` retains the exact non-H1 hypotheses of `poincare_of_all_named_leaves_R4`:
  1. `(LabelsAdmissible : Diagram106Labels → Prop)`
  2. `(labels : Diagram106Labels)`
  3. `(_labels : LabelsAdmissible labels)`
  4. `(K : H3Policy labels)`
  5. `(h2 : OwnH2LeavesR2 labels)` — OPEN (`20` open leaves in `MASTER_R4.md`)
  6. `(h345 : OwnH345LeavesR4 K)` — OPEN (`20` open leaf groups in `MASTER_R4.md`)
  7. `(h67 : OwnH67LeavesR4 K)` — OPEN (`6` open leaves in `MASTER_R4.md`)

---

## 4. REFUTED Statements

- None.

---

## 5. NOT BUILT Material & Scope Layout

- **None** in `u1/source/` (`H1AAssembly.lean` is the sole module in `u1/source/` and is officially built with `exit_code = 0` on attempt `001`).
- The parent scope `source/` and `build/` are intentionally empty so `u1` is the single self-contained gated scope; probes are archived in:
  - `dev/probe/LeadImport.lean` (`runs/001-LeadImport`, `exit=1` — parent import-clash diagnosis)
  - `u1/dev/probe/LeadImport.lean` (`runs/003-LeadImport`, `exit=0` — union import + T1–T3 pre-build probe)
  - `u1/dev/probe/AuditH1A.lean` (`runs/006-AuditH1A`, `exit=0` — constant audit, supplier consumption, exact `Expr.beq` signature checks, non-vacuity witness, and `#print axioms` of T1–T3)

---

## 6. Audit Summary, Next Steps, and Lead Decisions

### Audit Verification (`u1/dev/probe/AuditH1A.lean`, `run=006-AuditH1A`, `exit=0`)
- **Owned constants**: `WORKER_MODULES = 1`, `OWNED_CONSTANTS = 3` (`exists_anchored_h1Target`, `ownH1LeavesR22_holds`, `poincare_of_named_leaves_R4_h1_closed`) — **CLEAN** (`0` `_unsafe_rec`, `0` `isUnsafe`, `0` `isPartial`, `0` `implemented_by`, `0` `opaque`, `0` worker `axiom`).
- **`#print axioms` of T1–T3**:
  - `'Poincare4D.H1A.exists_anchored_h1Target' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'Poincare4D.H1A.ownH1LeavesR22_holds' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed' depends on axioms: [propext, Classical.choice, Quot.sound]`
- **Direct supplier consumption (`CONSUMES_OK`)**:
  - `exists_anchored_h1Target` consumes `I4V.exists_anchored_i4_closed`, `I3W.i3GeometryW_holds`, `I5X.i5GeometryW_holds`.
  - `ownH1LeavesR22_holds` consumes `I3W.i3GeometryW_holds`, `I4V.i4GeometryWR22_holds`, `I5X.i5GeometryW_holds`, `H1F.anchoredOriginalRealization`.
  - `poincare_of_named_leaves_R4_h1_closed` consumes `H345.poincare_of_all_named_leaves_R4`, `ownH1LeavesR22_holds`.

### What the Lead Must Decide / Next Steps
1. **Run the acceptance gate on the nested scope** `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r18_h1_asm_c/u1` (relative path `research/git_codex/lead_r18_h1_asm_c/u1` in `codex-2`), which carries `u1/environment/environment.json` (`u1/environment/dg_symlink_union` + `M4` before remaining H1 union).
2. **Practical timing note for `mkgate.py` on this union**: importing `H1AAssembly` takes ~206 s on today's loaded machine, and each interpreted `v.value.getUsedConstants` closure walk over the combined ~140k-constant H1+M4 graph takes ~230 s (`004-AuditH1A` hit 905 s when running 3 full walks back-to-back in one file). Running `mkgate.py` with 1–2 `--expect`/`check` walks per invocation (or bumping `max_seconds` above 900 s in `mkgate.py` if all 3 walks run in one gate file) avoids a false watchdog timeout.
3. **Downstream dispatch**: H1 is now completely closed (`H1 open leaves: 3 → 0`) and `OwnH1LeavesR22` is eliminated from the R4 master frame (`poincare_of_named_leaves_R4_h1_closed`); all remaining open work lies in H2 (`20`), H3–H5 (`20`), and H6–H7 (`6`) on the canonical anchored output `O : AnchoredOutput seed` supplied unconditionally by `exists_anchored_h1Target` / `ownH1LeavesR22_holds`.
