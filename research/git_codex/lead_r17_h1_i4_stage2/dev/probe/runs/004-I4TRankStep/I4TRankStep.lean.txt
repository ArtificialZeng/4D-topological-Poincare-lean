import I4SAssembly
import I4SActualInput

/-!
# LEAD-R17-H1-I4S2, T2: a route-neutral rank-drop residue for Stage 2

`I4T.I4Stage2RankDropStep R` asks, on a tail in the Stage 2 state with nonzero relative
`H₂` and rank bound `k+1`, for ONE step of the frozen move program
`stepW i4AllowedR22` inside the fixed band `band R m b₂` (any allowed placement:
`.interior`, `.half s`, `.mixed s`; any disjoint batch) after which every result is
again in the Stage 2 state with rank bound `k`.

Unlike `I4S.I4Stage2ControlledGeneratorStep`, it has no universally quantified
(adversarial) spanning set and does not fix the placement.  Compiled here:
* `i4Stage2ArchFreeR23_of_rank_drop_step`: residue → frozen target (`L₂ = r`);
* `rank_drop_step_of_controlled_generator_step`: the R16 residue implies it
  (so it is weaker);
* `i4GeometryWR22_of_stage1_and_rank_drop_step`: conditional assembly.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.H1.Handle.I4T
open Poincare4D.H1 Poincare4D.H1.Handle I4C I4S
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The complete per-tail state of the fixed-band Stage 2 induction, rank bound `k`. -/
def Stage2State (R : OriginalRealization U) (m n b₂ k : ℕ) (Y : Set (W U)) : Prop :=
  IsClosed Y ∧ Y ⊆ {x | R.inputs.level m < R.function x} ∧ InvUpTo 3 n Y ∧
    ComponentsMeetFrontier U (minusSide n) Y ∧ FrontierComponentsMeetSide U (minusSide n) Y ∧
    Stage2BandState R m n b₂ Y ∧ H2GenBound n k Y

/-- Route-neutral rank-drop residue (NEW, open): one allowed step in the fixed band
lowers the rank bound by one and returns the Stage 2 state. -/
def I4Stage2RankDropStep (R : OriginalRealization U) : Prop :=
  ∀ (m n b₂ k : ℕ), 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X),
    Stage2State R m n b₂ (k + 1) X →
    ¬ Subsingleton (integralRelativeHomology 2 (minusBoundary n X)) →
    stepW i4AllowedR22 (band R m b₂) X N (fun Y _ => Stage2State R m n b₂ k Y)

/-- Monotonicity of one weak step in its postcondition. -/
theorem stepW_mono {allowed : Mode → Placement → ℕ → Prop} {B X : Set (W U)}
    {N : NeatFrontier U X} {Q Q' : (Y : Set (W U)) → NeatFrontier U Y → Prop}
    (h : stepW allowed B X N Q) (hQ : ∀ Y NY, Q Y NY → Q' Y NY) :
    stepW allowed B X N Q' := by
  obtain ⟨mode, j, S, hall, hdisj, O, hO, hSO, hOB, hRes⟩ := h
  exact ⟨mode, j, S, hall, hdisj, O, hO, hSO, hOB, fun Res => hQ _ _ (hRes Res)⟩

/-- The residue suffices for the frozen Stage 2 target, with `L₂ = r`. -/
theorem i4Stage2ArchFreeR23_of_rank_drop_step (R : OriginalRealization U)
    (hStep : I4Stage2RankDropStep R) : I4Stage2ArchFreeR23 R := by
  intro m n b₁ b₂ r hn hbb
  have hRun : ∀ (k : ℕ) (X : Set (W U)) (N : NeatFrontier U X), Stage2State R m n b₂ k X →
      iterProg (stepW i4AllowedR22) k (band R m b₂) X N (fun Y _ => InvUpTo 4 n Y) := by
    intro k
    induction k with
    | zero =>
      intro X N hS
      exact stage2_zero_rank N hS.2.2.1 hS.2.2.2.2.2.2 0
    | succ k ih =>
      intro X N hS
      by_cases hSub : Subsingleton (integralRelativeHomology 2 (minusBoundary n X))
      · exact stage2_zero_rank N hS.2.2.1 ((h2GenBound_zero_iff n X).mpr hSub) (k + 1)
      · exact stepW_mono (hStep m n b₂ k hn X N hS hSub) fun Y NY hY => ih Y NY hY
  refine ⟨r, fun Y NY hY hAbove hfr hdeep hInv hMeet hFront hAF hGen hPi => ?_⟩
  exact hRun r Y NY ⟨hY, hAbove, hInv, hMeet, hFront,
    stage2BandState_of_r23_input R hbb hfr hdeep hAF hPi, hGen⟩

/-- The R16 residue implies the rank-drop residue: it is a special case
(interior placement, a member of an arbitrary spanning set). -/
theorem rank_drop_step_of_controlled_generator_step (R : OriginalRealization U)
    (hStep : I4Stage2ControlledGeneratorStep R) : I4Stage2RankDropStep R := by
  classical
  intro m n b₂ k hn X N hS hSub
  obtain ⟨hX, hAbove, hInv, hMeet, hFront, hState, s, hs, hspan⟩ := hS
  have he : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h =>
    hSub ((h2GenBound_zero_iff n X).mp ⟨s, by simp [h], hspan⟩))
  obtain ⟨g, hg, S, hk, hp, O, hO, hSO, hCl, hRes⟩ :=
    hStep m n b₂ hn X N hX hAbove hInv hMeet hFront hState hSub s he hspan
  have hOB : O ⊆ band R m b₂ := (subset_closure.trans hCl).trans inter_subset_left
  have hOI : O ⊆ interiorStratum U := (subset_closure.trans hCl).trans inter_subset_right
  refine ⟨.subtract, 1, S, fun i => ⟨rfl, Or.inr (Subsingleton.elim i 0 ▸ hk)⟩,
    fun i j hij => False.elim (hij (Subsingleton.elim i j)), O, hO,
    fun i => Subsingleton.elim i 0 ▸ hSO, hOB, ?_⟩
  intro Res
  obtain ⟨hkill, hNext⟩ := hRes Res
  have hK : IsCompact (frontier Res.tail) := by
    obtain ⟨b', _, _, hdeep', _, _⟩ := hNext
    exact isCompact_frontier_of_compactCompl (isCompact_compactCompl_of_deep R (h := b') hdeep')
  exact ⟨Res.closed, Res.nested.trans hAbove,
    invUpTo_three_of_single_interior_subtract R hX hp hOB Res hInv,
    single_interior_componentsMeetFrontier hOI Res hMeet,
    frontierComponentsMeetSide_of_single_interior_subtract N hp Res hFront, hNext,
    h2GenBound_drop_of_single_interior_kill n N hp hk
      (hCl.trans inter_subset_right) Res hK s hs hspan hg hkill⟩

/-- CONDITIONAL non-vacuity of the residue's input state on the anchored realization
(conditional on the I3 geometry and Stage 1; the band leaf is the proved
`i4BandRelPi1Leaf_holds`). -/
theorem stage2State_inhabited_conditional (R : OriginalRealization U)
    (h3 : i3GeometryW (H1F.anchoredOriginalRealization R))
    (hStage1 : I4Stage1ArchFree (H1F.anchoredOriginalRealization R)) (m : ℕ) :
    ∃ (n b₂ r : ℕ) (Y : Set (W U)) (_NY : NeatFrontier U Y), 0 < n ∧
      Stage2State (H1F.anchoredOriginalRealization R) m n b₂ r Y := by
  obtain ⟨n, b₂, r, Y, NY, hn, hY, hAb, hInv, hMeet, hFront, hGen, hSt⟩ :=
    actual_anchored_stage2_input R h3 hStage1 (i4BandRelPi1Leaf_holds _) m
  exact ⟨n, b₂, r, Y, NY, hn, hY, hAb, hInv, hMeet, hFront, hSt, hGen⟩

/-- Conditional assembly with the new residue (Stage 1 kept as a hypothesis). -/
theorem i4GeometryWR22_of_stage1_and_rank_drop_step (R : OriginalRealization U)
    (hStep : I4Stage2RankDropStep R) : I4Stage1ArchFree R → i4GeometryWR22 R := fun h1 =>
  i4GeometryWR22_of_stage1_stage2_R23 R h1 (i4BandRelPi1Leaf_holds R)
    (i4Stage2ArchFreeR23_of_rank_drop_step R hStep)

end Poincare4D.H1.Handle.I4T
