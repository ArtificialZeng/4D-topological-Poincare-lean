import GPLJointCoveredPlan
import GPLCompositeChartSmall
import GPLFiniteNativeHits

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {T : ImmersedSurface M g} {P : Problem D S T}
  {K : OriginalIncidenceCover P} {cores : OriginalIncidenceCores K} {upper : ℝ}

/-- Old separation bounds every actual terminal intersection into the literal
original windows, using the terminal mark on the first sheet. -/
theorem FiniteCoveredPlanOutcome.hits_in_original_windows
    (O : FiniteCoveredPlanOutcome cores upper) (hupper : upper ≤ P.buffer)
    (a : A) (b : B) (h : O.terminal.map a = g b) :
    a ∈ P.first.window ∧ b ∈ P.second.window := by
  let : MetricSpace M.Space := D.metric
  have hd := O.forward_small (M.into (f a))
  rw [← O.terminal.state.mark.point a, h] at hd
  have hclose : D.metric.dist (M.into (f a)) (M.into (g b)) < P.buffer := by
    rw [dist_comm]
    exact hd.trans (O.budget.requested.trans_le hupper)
  constructor
  · by_contra hn
    exact (not_le_of_gt hclose) (P.separated a b (Or.inl hn))
  · by_contra hn
    exact (not_le_of_gt hclose) (P.separated a b (Or.inr hn))

/-- The frozen Global GPL target on the original carrier, atlas, metric and
windows, using the actual time composition and its literal terminal hits. -/
theorem globalDiskTransversality_holds : globalDiskTransversalityTarget := by
  intro X A B _ _ _ M D f g S T P ε hε
  obtain ⟨K⟩ := originalIncidenceCover_holds P
  obtain ⟨cores⟩ := originalIncidenceCores_holds P K
  let U : Set M.Space := ⋃ i : Fin K.n, (K.plan i).outer
  have hU : IsCompact U := isCompact_iUnion (fun i => (K.plan i).compact_outer)
  have hUr : U ⊆ M.charts.regular := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact P.region_regular ((K.plan i).outer_region hi).1
  obtain ⟨δ, hδ, hmargin⟩ := compactCompositeChartMargin D hU hUr hε
  let τ := min δ (min ε (P.buffer / 2))
  have hτ : 0 < τ := lt_min hδ (lt_min hε (half_pos P.buffer_pos))
  have hτδ : τ ≤ δ := min_le_left _ _
  have hτε : τ ≤ min ε (P.buffer / 2) := min_le_right _ _
  have hτbuf : τ ≤ P.buffer :=
    hτε.trans ((min_le_right _ _).trans (half_le_self P.buffer_pos.le))
  obtain ⟨O⟩ := finiteCoveredPlan_holds P K cores τ hτ
  let J := jointCoveredPlan_holds O
  have hBδ : O.budget.B < δ := O.budget.requested.trans_le hτδ
  have hsupport : O.terminal.state.support = U := O.exact_support
  have hBε : O.budget.B < min ε (P.buffer / 2) := O.budget.requested.trans_le hτε
  have hcsmall : ChartSmall D O.jointH ε := by
    intro t x
    by_cases hx : x ∈ O.terminal.state.support
    · exact Or.inr (hmargin x (hsupport ▸ hx) _ ((J.small t x).1.trans hBδ))
    · exact Or.inl (J.fixed t x hx).1
  have hcsmalli : ChartSmall D (fun t => (O.jointH t).symm) ε := by
    intro t x
    by_cases hx : x ∈ O.terminal.state.support
    · exact Or.inr (hmargin x (hsupport ▸ hx) _ ((J.small t x).2.trans hBδ))
    · exact Or.inl (J.fixed t x hx).2
  have hfinite := finiteNativeHits_holds P O.terminal.immersion
    (O.hits_in_original_windows hτbuf) O.transverse
  have hincidence := GPL.finiteIncidence_native O.terminal.immersion T hfinite O.transverse
  have hmap : O.terminal.map = moved (O.jointLift 1) f := by
    rw [J.lift_terminal 1 le_rfl]
    exact O.literal_terminal
  have hterminal : ∃ I : ImmersedSurface M (moved (O.jointLift 1) f),
      I.source = S.source ∧ Nonempty (FiniteIntersections I T) := by
    rw [← hmap]
    exact ⟨O.terminal.immersion, O.terminal.state.mark.geometry.source, hincidence⟩
  obtain ⟨I, hsame, hI⟩ := hterminal
  exact ⟨{
    H := O.jointH
    lift := O.jointLift
    marking := J.marking
    joint := J.joint
    joint_inverse := J.joint_inverse
    lift_joint := J.lift_joint
    lift_joint_inverse := J.lift_joint_inverse
    smooth := J.smooth
    smooth_inverse := J.smooth_inverse
    initial := J.initial
    lift_initial := J.lift_initial
    terminal := fun t ht => (J.terminal t ht).trans (J.terminal 1 le_rfl).symm
    lift_terminal := fun t ht => (J.lift_terminal t ht).trans (J.lift_terminal 1 le_rfl).symm
    support := O.terminal.state.support
    compact_support := O.terminal.state.compact
    support_region := fun _ hx => (O.terminal.state.allowed hx).1
    disjoint_fixedSet := disjoint_left.mpr (fun _ hx hy => (O.terminal.state.allowed hx).2 hy)
    fixed := J.fixed
    fixed_near := J.fixed_near
    small := fun t x => ⟨(J.small t x).1.trans hBε, (J.small t x).2.trans hBε⟩
    chart_small := hcsmall
    chart_small_inverse := hcsmalli
    immersion := I
    same_source := hsame
    intersections := hI
  }⟩

end Poincare4D.GPL.Global
