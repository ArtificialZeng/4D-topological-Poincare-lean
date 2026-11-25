# LEAD-R18-A — H1: assemble the closed frame and discharge the master frame's H1 hypothesis

Round 18, paired comparison (lead: Claude, 2026-11-25). Read FIRST and completely — it is binding:
`/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R18.md`.

- Your scope (the only place you write): `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r18_h1_asm_n`
- Module prefix: `H1A`. Namespace of the gate roots: `Poincare4D.H1A`.
- Time box: 180 minutes, hard. If you close everything earlier, stop and report at once: the time is measured.

## State (all accepted by the lead's gates; nothing here is to be re-proved, copied or rebuilt)

Every leaf of the frame H1 is proved, but in scopes that were never imported together, so the frame's target has no
unconditional theorem and the master frame still carries its H1 hypothesis.

| Piece | Theorem | Module | Scope |
|---|---|---|---|
| I2 | `Poincare4D.H1I2.R16.i2GeometryW_holds` | already consumed by `Poincare4D.H345.h1Target_of_namedLeavesR22` | master frame |
| I3 | `Poincare4D.H1.Handle.I3W.i3GeometryW_holds (R : OriginalRealization U) : i3GeometryW R` | `I3WConclusion` | `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r17_h1_i3/c3` |
| I4 | `Poincare4D.H1.Handle.I4V.i4GeometryWR22_holds (R : OriginalRealization U) : I4C.i4GeometryWR22 R` and `Poincare4D.H1.Handle.I4V.exists_anchored_i4_closed` | `I4VCloseI4` | `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_h1_i4_arc` |
| I5 | `Poincare4D.H1.Handle.I5X.i5GeometryW_holds (R : OriginalRealization U) : i5GeometryW R` | `I5XCircleClosure` | `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/r6` |
| master frame | `Poincare4D.H345.H1LeavesR22`, `OnOwnRealizations`, `OwnH1LeavesR22` (module `H345Leaves`); `Poincare4D.H345.poincare_of_all_named_leaves_R4` (module `H345MasterR4`) | | `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h7_first_seam_r16` and its nested scope `r4` |

Your scope's environment is the UNION of the four environments (1460 `LEAN_PATH` entries: your `objects/`, then the paths
of I4, I3 and I5, then the master frame's). The lead's import probe of the union, `dev/probe/LeadImport.lean` (it imports `I4VCloseI4`, `I3WConclusion`, `I5XCircleClosure` and `H345MasterR4` together and checks six constants), did NOT finish before your launch: the machine is slow today, and the probe was stopped by the old 240 s cap while still loading, without any error message. Whether the union is consistent is therefore UNKNOWN. Running that probe is your first Lean action (the cap is now 900 s); read the sources named above while it runs.

## Targets — gate roots with EXACT names and types

T1. `Poincare4D.H1A.exists_anchored_h1Target`:
```lean
theorem exists_anchored_h1Target
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃ hc : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃ U : Opens ({p}ᶜ : Set M), ∃ R : OriginalRealization U,
          H1F.InitialExhaustionMeetsSides R ∧ stagesMeetFrontier R ∧ H1Target R
```
This is the accepted `I4V.exists_anchored_i4_closed` with its last two conjuncts
`I4C.i4GeometryWR22 R ∧ (i3GeometryW R → i5GeometryW R → H1Target R)` replaced by `H1Target R`; every other symbol denotes
the same constant as there.

T2. `Poincare4D.H1A.ownH1LeavesR22_holds : Poincare4D.H345.OwnH1LeavesR22`.

T3. `Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed`: exactly the statement of
`Poincare4D.H345.poincare_of_all_named_leaves_R4` with its single hypothesis of type `OwnH1LeavesR22` removed — every other
binder and the conclusion unchanged, in the same order.

No hypothesis may be added to any of the three. No definition of the frame is restated: use the accepted constants.

## Rules specific to this brief

- Environment. If two different object files of one module name sit on the path (a real clash: an import or
  "already declared" error), do NOT copy or rebuild an accepted module. Report the module and the two directories, and
  build the assembly in a nested scope whose path order works (`mkscope_from.py`, COMMON §4); say which order you used and
  why it is sound (which object each accepted consumer was built against).
- Non-vacuity (COMMON §3.2). T1 is an existence statement on EVERY homotopy 4-sphere `(M, h, p)`: say which accepted producer
  supplies the realization. For T2, name what inhabits the own realizations it quantifies over.
- Audit, as a probe in `dev/probe/`: the constants of your modules (three standard axioms; nothing unsafe) and
  `#print axioms` of T1–T3.
- Not in scope: any change of the master frame, of the statements of H2–H7, or of a layout.

## Final message

As in COMMON §6. First line `CLOSED` only if T1, T2 and T3 are official exit-0 theorems with exactly the types above;
otherwise `REDUCED` (exact remaining obstacle) or `NOT DONE`.
