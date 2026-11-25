# HANDOFF — LEAD-R18-A (`lead_r18_h1_asm_n`)

Status: **CLOSED** (H1 assembly open leaves: 3 → 0; master frame H1 hypothesis `OwnH1LeavesR22` discharged unconditionally).
Nested scope built and audited: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r18_h1_asm_n/asm`.

## 1. Gate roots (PROVED, official build exit 0)

All three gate roots live in module `H1AClose` (`asm/source/H1AClose.lean`), built under `asm/environment/environment.json`.

| Target | Fully qualified constant | Class | Module | Official receipt |
|---|---|---|---|---|
| T1 | `Poincare4D.H1A.exists_anchored_h1Target` | PROVED | `H1AClose` | `asm/build/H1AClose-001.json` (exit 0, empty log, 5,143,744 KB RSS) |
| T2 | `Poincare4D.H1A.ownH1LeavesR22_holds` | PROVED | `H1AClose` | `asm/build/H1AClose-001.json` (exit 0, empty log, 5,143,744 KB RSS) |
| T3 | `Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed` | PROVED | `H1AClose` | `asm/build/H1AClose-001.json` (exit 0, empty log, 5,143,744 KB RSS) |

Hashes pinned in `asm/build/H1AClose-001.json`:
- `source_sha256`: `6ca94661a121600371c30a90ddc2590e9d492ec89fb50d1fb06c9c70c983b653`
- `olean_sha256`: `bfe1e6e1c564aded7f41a2e5a7c5b98e1868906f0fa8418eff1daeeafb325a11`
- `log_sha256`: `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` (0 bytes, zero warnings)
- `environment_sha256`: `e9c9a45b5b0824ac4a67ca705b30f81d810bdb54cdfdfaa0cebd4bae14fee3dc`

### Audit probe (`asm/dev/probe/H1AAudit.lean`, run `007-H1AAudit`)

- Exit 0 (`secs=898`, `peak_rss_kb=4707360`, zero warnings).
- Owned declarations in `H1AClose`: 3 (`ownH1LeavesR22_holds`, `exists_anchored_h1Target`, `poincare_of_named_leaves_R4_h1_closed`). None is an axiom, unsafe, partial, `implemented_by`, or `_unsafe_rec`.
- Full transitive kernel dependency closure of `H1AClose`: 127,774 constants, zero unsafe/partial declarations, axioms = `[Quot.sound, Classical.choice, propext]` only.
- Exact signature verification (`H1AAudit ALL_CHECKS PASS`):
  - T1 is a theorem with `levelParams = []`, `Meta.isDefEq` to the frozen brief specification, and uses only constants already present in `Poincare4D.H1.Handle.I4V.exists_anchored_i4_closed`.
  - T2 is a theorem with `levelParams = []` and `Meta.isDefEq` to `Poincare4D.H345.OwnH1LeavesR22`.
  - T3 is a theorem with `levelParams = [u]` matching `Poincare4D.H345.poincare_of_all_named_leaves_R4`, 7 binders matching the master theorem's 8 binders with binder 4 (`OwnH1LeavesR22`) removed, identical binder infos, and `Meta.isDefEq`.
- `#print axioms`:
  - `Poincare4D.H1A.exists_anchored_h1Target`: `[propext, Classical.choice, Quot.sound]`
  - `Poincare4D.H1A.ownH1LeavesR22_holds`: `[propext, Classical.choice, Quot.sound]`
  - `Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed`: `[propext, Classical.choice, Quot.sound]`

## 2. Non-vacuity (COMMON §3.2)

- **T1 (`Poincare4D.H1A.exists_anchored_h1Target`)**: **NON-VACUOUS (unconditional existence on every homotopy 4-sphere `(M, h : M ≃ₕ Sphere4, p : M)`)**.
  - Producer: directly supplied by `Poincare4D.H1.Handle.I4V.exists_anchored_i4_closed` (in `I4VCloseI4`), which obtains `(c, hc, U, R)` with `H1F.InitialExhaustionMeetsSides R` and `stagesMeetFrontier R` from `Poincare4D.H1.Handle.H1F.exists_anchored_original_countable_morse_decomposition` (built on `Poincare4D.OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition` via `Poincare4D.H1.Handle.H1F.anchoredOriginalRealization`), and then discharges `i3GeometryW R` and `i5GeometryW R` via `I3W.i3GeometryW_holds R` and `I5X.i5GeometryW_holds R`.
- **T2 (`Poincare4D.H1A.ownH1LeavesR22_holds`)**: **NON-VACUOUS**.
  - `Poincare4D.H345.OwnH1LeavesR22` (`OnOwnRealizations H1LeavesR22`) quantifies over own realizations `(N, h : N ≃ₕ Sphere4, p : N, c, hc, U, seed : OriginalRealization U)`.
  - Producer inhabiting those inputs: `Poincare4D.OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition h p` on every homotopy 4-sphere `(N, h, p)` (and concretely on the standard 4-sphere by `Poincare4D.H345.sphere_anchored_entry` in `H345Sanity`). Each `H1LeavesR22 seed` is proved on the canonical `Poincare4D.H1.Handle.H1F.anchoredOriginalRealization seed` consumed by `Poincare4D.H345.h1Target_of_namedLeavesR22` and `Poincare4D.H345.poincare_of_all_named_leaves_R4`.
- **T3 (`Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed`)**: **PROVED as the exact master-frame H1-closed target** (non-vacuity of the own-realization domain as in T2; remaining hypotheses are the master frame's non-H1 hypotheses below).

## 3. Environment findings and nested scope soundness

Running `dev/probe/LeadImport.lean` in the root scope failed after 272 s with:
`error: object file '/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/dev/staging/union/DifferentialGeometry/Topology/Morse/Rearrangement/NegDual.olean' of module DifferentialGeometry.Topology.Morse.Rearrangement.NegDual does not exist`.

Full environment audit of all 1,460 `LEAN_PATH` entries across the four accepted scopes (`I4`, `I3`, `I5`, `master`) found exactly two obstructions (no accepted module was copied or rebuilt):

1. **Hierarchical package-root split on `DifferentialGeometry/`**:
   - Dir 1 (index 23 in base path): `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/dev/staging/union/DifferentialGeometry` — 1,874 `.olean` symlinks (contains 70 modules required by I5/I3/I4, e.g. `DifferentialGeometry.Topology.PlanarJordan.SmoothSchoenflies` and `DifferentialGeometry.Analysis.Calculus.SmoothExtension.Closed`, but lacks 6 modules required by `H345MasterR4`).
   - Dir 2 (index 1364 in base path): `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h7_first_seam_r16/environment/H345DependencyOverlay/DifferentialGeometry` — 1,810 `.olean` symlinks (contains those 6 modules: `Topology/Morse/Rearrangement/NegDual.olean`, `Analysis/ODE/TimeDependentFlow/FiniteOrder/CompactSupportFlow.olean`, `Suspension.olean`, `Topology/VanKampen/CellAttachment.olean`, `CellAttachmentFundamentalGroup.olean`, `SimplyConnectedCover.olean`, plus 6 `.olean.server`/`.olean.private` companion links, but lacks the 70 I5/I3/I4 modules).
   - Overlap check: all 1,804 shared `DifferentialGeometry/**/*.olean` files have **identical SHA-256 (`diff = 0`)**. Because Lean 4 resolves `DifferentialGeometry.*` only inside the first `LEAN_PATH` entry containing `DifferentialGeometry/`, neither ordering of Dir 1 and Dir 2 alone can resolve both sets.
2. **Top-level module clash on `PlacementGeometry.olean`**:
   - Dir 1 (index 63 in base path, used by `I4`/`I3`/`I5` environments): `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_unified_environment_r2/union_r2/PlacementGeometry.olean` (realpath `codex-4/research/git_codex/lead_section10_skeleton/objects/PlacementGeometry.olean`, 1,754,208 bytes, sha256 prefix `1c3d3b6975c2a47d`).
   - Dir 2 (index 1365 in base path, used by `master` `H345MasterR4`): `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_unified_environment_r3/union_r3/PlacementGeometry.olean` (realpath `codex-3/research/git_codex/lead_placement_contract/objects/PlacementGeometry.olean`, 1,954,872 bytes, sha256 prefix `2bf5912fb48af8cc`).
   - Out of all 9,062 shared top-level `.olean` files between `union_r2` and `union_r3`, `PlacementGeometry.olean` is the sole hash difference. `H345MasterR4` consumes `union_r3`'s `PlacementGeometry.olean`, while I4/I3/I5 do not consume `PlacementGeometry`. (Note: `lead_placement_contract/objects` also holds an older `ControlledSBPlacementTarget.olean` of size 1,338,256 vs 1,338,560 used by all four scopes, so `lead_placement_contract/objects` was NOT prepended wholesale.)

**Path order used and soundness**:
Created nested scope `asm/` via `mkscope_from.py` with `LEAN_PATH` = `asm/objects` : `asm/environment/H1ADependencyOverlay` : `<base scope LEAN_PATH>`.
`asm/environment/H1ADependencyOverlay` contains 3,242 pure symlinks (0 regular files, 0 broken symlinks, 0 copies, 0 rebuilds):
- `DifferentialGeometry/**`: symlink union of all 1,874 `.olean` (+ `.ilean`/`.ir`/`.olean.server`/`.olean.private`) links from `dev/staging/union` and the 6 missing `.olean` links from `H345DependencyOverlay` (1,880 `.olean` symlinks total; 100% hash-identical to what I4, I3, I5, and master were each built against).
- `PlacementGeometry.olean`: symlink to `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract/objects/PlacementGeometry.olean` (the exact object `H345MasterR4` was built against; unused by I4/I3/I5).

## 4. REDUCED results / remaining master-frame hypotheses

- T1 and T2 are **unconditional** (zero open hypotheses).
- T3 (`Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed`) closes the H1 hypothesis of `Poincare4D.H345.poincare_of_all_named_leaves_R4` completely; the remaining non-H1 hypotheses of the master frame (unchanged and out of scope for H1) are:
  - `(LabelsAdmissible : Poincare4D.H2F.Diagram106Labels → Prop)`
  - `(labels : Poincare4D.H2F.Diagram106Labels)`
  - `(_labels : LabelsAdmissible labels)`
  - `(K : Poincare4D.H345.R4.H3Policy labels)`
  - `(h2 : Poincare4D.H345.OwnH2LeavesR2 labels)`
  - `(h345 : Poincare4D.H345.R4.OwnH345LeavesR4 K)`
  - `(h67 : Poincare4D.H345.R4.OwnH67LeavesR4 K)`

## 5. REFUTED statements

None.

## 6. NOT BUILT material

None in `source/` or `asm/source/` (root `source/` is empty; `asm/source/` contains only `H1AClose.lean` with exit-0 receipt `asm/build/H1AClose-001.json`). Development probes live solely under `dev/probe/` and `asm/dev/probe/` (`H1AProbe.lean`, `H1AAudit.lean`).

## 7. Next steps and lead decisions

- **Lead decision**: Accept the nested scope `asm/` (with `asm/environment/H1ADependencyOverlay` symlink overlay and `asm/objects/H1AClose.olean`), or incorporate the unified 1,880-file `DifferentialGeometry` symlink overlay and `union_r3` `PlacementGeometry.olean` precedence into the project's next unified environment (`union_r4`).
- **Next mathematical step**: H1 is closed (0 open leaves). Remaining open work for `Poincare4D.Section10Skeleton.H9Target` lies strictly in the remaining hypotheses `h2`, `h345`, `h67` (and `LabelsAdmissible`).
