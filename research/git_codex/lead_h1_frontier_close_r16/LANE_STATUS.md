# R16 H1 frontier and realization index

## Accepted producer and consumer

Integration commit `2a2c0683ea`, `research/git_codex/lead_h1_frontier_anchored_realization/source/H1FAnchoredRealization.lean:168`, gives the following theorem in `Poincare4D.H1.Handle.H1F`.

```lean
theorem exists_anchored_original_countable_morse_decomposition
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃ hc : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃ U : Opens ({p}ᶜ : Set M), ∃ R' : OriginalRealization U,
          InitialExhaustionMeetsSides R' ∧ stagesMeetFrontier R'
```

The existing H1 consumer is at line 183, with the following ambient variables.

```lean
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

theorem improveTargets_of_geometry_for_anchoredOriginalRealization
    (R : OriginalRealization U) :
    let R' := anchoredOriginalRealization R
    i2GeometryW R' → i3GeometryW R' → i4GeometryWR21 R' → i5GeometryW R' →
      ∀ k, k < 5 → improveTarget R' k
```

The unconditional frontier theorem is
`anchoredOriginalRealization_stagesMeetFrontier (R : OriginalRealization U) :
stagesMeetFrontier (anchoredOriginalRealization R)` (line 129). The value of
`U`, capped cylinder, ambient function and side functions are preserved
(lines 100–109 and 141–148). The exhaustion is restarted, and the selected levels
are built from that exhaustion. The existential producer supplies the property on
its chosen witness. The H1 consumer uses the re-chosen index in every premise
and in the conclusion. For an already fixed arbitrary `R`, this producer gives
frontier evidence for the re-chosen index only. A proof of equality of the two
realizations would allow transport of the frontier evidence.

`H1FCMain` tests the actual frontier condition at a fixed realization.
`not_stagesMeetFrontier_of_topStrictlyAboveFour` proves
`(∀ u : U, R.inputs.level 4 < R.top_function u) → ¬ stagesMeetFrontier R`.
The whole top side lies in the interior of the first stage-0 tail under this
inequality. Every point in the relevant side component is then in that interior,
so the component misses the tail frontier.
`anchored_ne_of_not_stagesMeetFrontier` certifies that
`¬ stagesMeetFrontier R` forces `anchoredOriginalRealization R ≠ R`.

The old `sideNonContainment_requires_topBelowFour`
(`research/git_codex/lead_h1_stages_frontier/source/H1FNonContainment.lean:110`)
gives a necessary low-point inequality for the sufficient
`SideNonContainment` criterion. The frontier condition itself talks about
`frontier X` in the whole capped cylinder, so that necessary condition alone
does not refute the frontier property.

## Where the realization is fixed

Paths in this section are relative to the integration worktree.

| Source | Binding and dependency |
| --- | --- |
| `research/git_claude/lead_h1_exchanges/source/H1Target.lean:153–159` | `H1Output (R : OriginalRealization U)` contains `ImprovedEndsR2 R` and `BandProvenance R`. The frozen target is exactly `def H1Target (R : OriginalRealization U) : Prop := Nonempty (H1Output R)`. The realization is the argument, and the output witness is the only existential here. |
| `research/git_claude/lead_h2_export_r5/source/H2R5ReindexR21.lean:18,40–48` | `h1_h2_chainR21` takes `h1 : H1.H1Target R` and `h2 : H2TargetR21 R`. At line 47 it chooses an `O : H1Output R` from `h1`; line 48 passes that very `O` to H2. |
| `research/git_claude/lead_h2_export_r5/source/H2R5TargetR21.lean:138–144,250–255` | `BlueprintR21 {R} (O : H1.H1Output R)` contains a `Blueprint R O.ends.raw`. `H2TargetR21 R` quantifies over all `O : H1.H1Output R` at the fixed `R`. |
| `research/git_claude/lead_h1_exchanges/source/H1Assembly.lean:109–112` | The cofinality theorem used by H6 T2 takes `{R : OriginalRealization U} (O : H1Output R)` and reads `O.ends.raw`. |
| `research/git_codex/lead_h456_migration/source/H456Gate.lean:55–58` and `research/git_codex/lead_h456_migration/source/H456H6.lean:491–504` | The migrated H6 input keeps `{R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}`; its port is over that blueprint and H5 data. At both bindings, the caller supplies the realization through these dependent inputs. |
| `research/git_claude/top_chain_terminal/source/OriginalRealizationTerminal.lean:32–42` | This outer terminal obtains `R` with the original unanchored producer at line 37 and passes it to the product callback at line 41. The frozen callback `OwnRealizationProduct` takes an arbitrary realization at `OriginalRealizationTerminalTarget.lean:50–57`. Its conclusion is indexed by `U`, so an implementation can re-choose internally before binding the H1–H6 chain. |

The dependent types enforce one shared realization through H1, H2 and H6 once
the caller supplies it. The types carry no anchoring condition. The inspected
terminal selects an original witness, and the inspected H1/H2/H6 interfaces
accept a supplied index. The lead can bind the anchored witness before starting
the dependent chain and supply all its leaves at that witness. If the calling
lane must keep a previously fixed `R`, it needs frontier evidence at that
index or transport from a certified equal realization.

The frozen H1 target already serves a chosen anchored index directly.
`H1FCMain.exists_anchored_h1Target_of_i3_i4_i5` packages the puncture's charts,
smooth structure and cap with one existential realization, its anchor and
frontier evidence, and the H1 implication at that exact index. The remaining
hypotheses there are `i3GeometryW R`, `i4GeometryWR21 R` and `i5GeometryW R`,
each open in this lane. The accepted
`Poincare4D.H1.neatLevelTarget_holds`
(`research/git_codex/lead_h1_neat_level/source/H1NeatLevel.lean:41`) discharges the
neat-level premise of `h1Target_of_leaves`
(`research/git_claude/lead_h1_exchanges/source/H1NeatPiece.lean:55–57`).
