import GPLCoveredPlanTrace
import GPLPreparedTileNative

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {T : ImmersedSurface M g}
  {P : Problem D S T} {K : OriginalIncidenceCover P} {cores : OriginalIncidenceCores K}
  {F₀ : PreparedCoreFamily P P cores.protectedCore} {upper ε : ℝ} {j : ℕ}

theorem CoveredPlanTrace.frames_length {V : CoveredPlanStage cores F₀.δ ε j}
    (path : CoveredPlanTrace cores F₀ ε V) : path.frames.length = j := by
  induction path with
  | start => rfl
  | next prev hj W Fnew hnew ih =>
    simp only [CoveredPlanTrace.frames_next, List.length_append, List.length_cons, List.length_nil, ih]

/-- The recorded time-one ambient maps compose in the same order as the
literal cumulative endpoint. -/
theorem CoveredPlanTrace.frames_ambient {V : CoveredPlanStage cores F₀.δ ε j}
    (path : CoveredPlanTrace cores F₀ ε V) :
    path.frames.foldl (fun H step => H.trans (step.H 1)) (Homeomorph.refl M.Space) =
      V.state.mark.H := by
  induction path with
  | start => rfl
  | @next j V prev hj W Fnew hnew ih =>
    rw [CoveredPlanTrace.frames_next, List.foldl_append, ih]
    change V.state.mark.H.trans ((W.family.pasted W.v).H 1) = W.cumulative.mark.H
    rw [W.exact_update]
    rfl

/-- The same ordered fold is literal for the native lifts. -/
theorem CoveredPlanTrace.frames_native {V : CoveredPlanStage cores F₀.δ ε j}
    (path : CoveredPlanTrace cores F₀ ε V) :
    path.frames.foldl (fun h step => h.trans (step.lift 1)) (Homeomorph.refl X) =
      V.state.mark.lift := by
  induction path with
  | start => rfl
  | @next j V prev hj W Fnew hnew ih =>
    rw [CoveredPlanTrace.frames_next, List.foldl_append, ih]
    change V.state.mark.lift.trans (W.family.lift W.v 1) = W.cumulative.mark.lift
    rw [W.exact_update]
    rfl

/-- The actual prefix induction. At each successor the immutable plan at
j is processed using the currently refreshed native Problem and tiles. -/
theorem coveredPlanPrefix_exists (cores : OriginalIncidenceCores K)
    (F₀ : PreparedCoreFamily P P cores.protectedCore)
    (d : CoveredPlanBudget cores F₀ upper) :
    ∀ j ≤ K.n, ∃ V : CoveredPlanStage cores F₀.δ d.ε j,
      Nonempty (CoveredPlanTrace cores F₀ d.ε V) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨CoveredPlanStage.initial cores F₀ d.ε, ⟨CoveredPlanTrace.start⟩⟩
  | succ j ih =>
    intro hj
    have hnext : j < K.n := hj
    obtain ⟨V, ⟨prev⟩⟩ := ih (Nat.le_of_succ_le hj)
    let i : Fin K.n := ⟨j, hnext⟩
    have hb : 0 ≤ (j : ℝ) * d.ε := mul_nonneg (by positivity) d.ε_pos.le
    have hbδ : (j : ℝ) * d.ε < (K.plan i).δ :=
      (d.prefix_lt V.j_le).trans (d.plan_gap i)
    obtain ⟨W⟩ := plannedSardStep_holds P (K.center i) (K.capture i) (K.plan i)
      V.problem V.state V.inputs ((j : ℝ) * d.ε) d.ε hb hbδ V.forward_bound d.ε_pos
    obtain ⟨Fnew, hnew⟩ := cores.tiles_after_plan i V.state W
    exact ⟨V.advance hnext W Fnew hnew, ⟨CoveredPlanTrace.next prev hnext W Fnew hnew⟩⟩

/-- Global native transversality of the actual terminal map for the
ordered finite cover. All inputs are the fixed original data. -/
theorem finiteCoveredPlan_holds (P : Problem D S T) (K : OriginalIncidenceCover P)
    (cores : OriginalIncidenceCores K) (upper : ℝ) :
    finiteCoveredPlanTarget P K cores upper := by
  intro hu
  obtain ⟨F₀⟩ := protectedCoreTiles_holds P K cores
  let d := chooseCoveredPlanBudget cores F₀ upper hu
  obtain ⟨V, ⟨path⟩⟩ := coveredPlanPrefix_exists cores F₀ d K.n le_rfl
  have hforward (y : M.Space) : D.metric.dist (V.state.mark.H y) y < d.B :=
    (V.forward_bound y).trans_lt (d.prefix_lt le_rfl)
  have hinverse (y : M.Space) : D.metric.dist (V.state.mark.H.symm y) y < d.B :=
    (V.inverse_bound y).trans_lt (d.prefix_lt le_rfl)
  let F (i : Fin K.n) : PreparedCoreFamily P V.problem (cores.core i) := V.processed i
  have hf (i : Fin K.n) : d.B ≤ (F i).δ := by
    change d.B ≤ (V.processed i).δ
    rw [V.processed_gap]
    exact (d.plan_gap _).le
  have hprot : d.B ≤ V.protectedFamily.δ := by
    rw [V.protected_gap]
    exact d.protected_gap.le
  refine ⟨⟨F₀, d, V, path, hforward, hinverse, ?_, ?_⟩⟩
  · exact V.support_prefix
  · intro a b hab
    rcases cores.covers_current_hit V.protectedFamily F V.state.mark
      d.gap.le hprot hf hforward a b hab with ⟨i, hi⟩ | ⟨i, k, hk⟩
    · exact (V.protectedFamily.tile i).transverse_of_carries a b hi hab
    · exact ((F i).tile k).transverse_of_carries a b hk hab

theorem FiniteCoveredPlanOutcome.literal_terminal (U : FiniteCoveredPlanOutcome cores upper) :
    U.terminal.map = moved U.terminal.state.mark.lift f :=
  U.terminal.state.mark.literal

/-- In the empty-cover case the actual run is the literal identity. -/
theorem FiniteCoveredPlanOutcome.identity_if_empty (U : FiniteCoveredPlanOutcome cores upper)
    (h : K.n = 0) :
    U.terminal.state.mark.H = Homeomorph.refl M.Space ∧
    U.terminal.state.mark.lift = Homeomorph.refl X := by
  have hlen := U.trace.frames_length.trans h
  have he : U.trace.frames = [] := List.length_eq_zero_iff.mp hlen
  have ha := U.trace.frames_ambient
  have hn := U.trace.frames_native
  rw [he, List.foldl_nil] at ha hn
  exact ⟨ha.symm, hn.symm⟩

/-- If only the original open cover is given, obtain its closed cores from
the accepted producer before the same literal induction. -/
theorem finiteCoveredPlan_from_original_cover (P : Problem D S T) (K : OriginalIncidenceCover P)
    (upper : ℝ) (hu : 0 < upper) :
    ∃ cores : OriginalIncidenceCores K, Nonempty (FiniteCoveredPlanOutcome cores upper) := by
  obtain ⟨cores⟩ := originalIncidenceCores_holds P K
  exact ⟨cores, finiteCoveredPlan_holds P K cores upper hu⟩

end Poincare4D.GPL.Global
