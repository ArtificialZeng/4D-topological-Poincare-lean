import I3VAttack
import I3UCutObstruction

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3V

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3U

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Degenerate `BoundaryCut` carrier and split-tail point-set lemmas -/

/-- Any regular boundary-cut arc has empty interior in `Disk 2`, so the degenerate
carrier `range curved ∪ range edge` makes `BoundaryCut.carrier_clear` vacuous. -/
theorem interior_degenerate_carrier_empty {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} {i : Fin E.presentation.count} {a d : ℝ} (hOrd : a < d)
    (edge : Icc a d → Disk 2) (hEdgeC : ∀ t, edge t ∈ cutCircle)
    (curved : Path (edge ⟨a, le_rfl, hOrd.le⟩) (edge ⟨d, hOrd.le, le_rfl⟩))
    (hLevel : ∀ t, curved t ∈ diskFrontierPreimage N (E.disk i).read) :
    interior (range curved ∪ range edge) = ∅ := by
  ext z
  simp only [mem_empty_iff_false, iff_false]
  intro hz
  obtain ⟨ε, hε, hBallInt⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have hBall : ball z ε ⊆ range curved ∪ range edge := hBallInt.trans interior_subset
  have hzD : z ∈ cutDisk := by
    rcases interior_subset hz with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact (hLevel t).1
    · exact sphere_subset_closedBall (hEdgeC t)
  have hHit : ∃ w : Disk 2, w ∈ ball z ε ∩ ball 0 1 := by
    by_cases hlt : ‖z‖ < 1
    · exact ⟨z, mem_ball_self hε, mem_ball_zero_iff.mpr hlt⟩
    · have hz1 : ‖z‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hzD) (not_lt.mp hlt)
      let t : ℝ := max (1 - ε / 2) 0
      have ht0 : 0 ≤ t := le_max_right _ _
      have ht1 : t < 1 := max_lt (by linarith) zero_lt_one
      have h1t : 1 - t ≤ ε / 2 := by
        have : 1 - ε / 2 ≤ t := le_max_left _ _
        linarith
      refine ⟨t • z, ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm]
        have hsub : t • z - z = (t - 1) • z := by rw [sub_smul, one_smul]
        rw [hsub, norm_smul, hz1, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith
      · rw [mem_ball_zero_iff, norm_smul, hz1, mul_one, Real.norm_eq_abs, abs_of_nonneg ht0]
        exact ht1
  obtain ⟨w, hwε, hw1⟩ := hHit
  have hOpen : IsOpen (ball z ε ∩ ball (0 : Disk 2) 1) := isOpen_ball.inter isOpen_ball
  obtain ⟨δ, hδ, hW⟩ := Metric.isOpen_iff.mp hOpen w ⟨hwε, hw1⟩
  have hConst : ∀ u ∈ ball w δ, N.ρ ((E.disk i).read u) = N.c := by
    intro u hu
    have hu1 : u ∈ ball (0 : Disk 2) 1 := (hW hu).2
    have huU : u ∈ range curved ∪ range edge := hBall (hW hu).1
    rcases huU with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact (hLevel t).2
    · exact False.elim ((mem_ball_zero_iff.mp hu1).ne (mem_sphere_zero_iff_norm.mp (hEdgeC t)))
  have hEq : (N.ρ ∘ (E.disk i).read) =ᶠ[𝓝 w] fun _ => N.c :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds w hδ) hConst
  have hZero : fderivWithin ℝ (N.ρ ∘ (E.disk i).read) cutDisk w = 0 := by
    rw [fderivWithin_eq_fderiv (DGP.disk_uniqueMDiff w (ball_subset_closedBall hw1)).uniqueDiffWithinAt]
    · rw [hEq.fderiv_eq]
      exact fderiv_const_apply N.c
    · have hc : DifferentiableAt ℝ (fun _ : Disk 2 => N.c) w := differentiableAt_const N.c
      exact hc.congr_of_eventuallyEq hEq
  exact (E.disk i).regular w (ball_subset_closedBall hw1) (hConst w (mem_ball_self hδ)) hZero

/-- Degenerate-carrier constructor: `BoundaryCut` does not constrain the interior of the
Jordan region bounded by `curved ∪ edge`. -/
def degenerate_carrier_boundaryCut {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (i : Fin E.presentation.count) (a d : ℝ)
    (ordered : a < d) (interval : Icc a d ⊆ Icc 0 1)
    (a_level : N.ρ ((E.boundary i).upper a) = N.c)
    (d_level : N.ρ ((E.boundary i).upper d) = N.c)
    (off_level : ∀ t ∈ Ioo a d, N.ρ ((E.boundary i).upper t) ≠ N.c)
    (edge : Icc a d → Disk 2) (edge_cont : Continuous edge) (edge_emb : Injective edge)
    (edge_on_circle : ∀ t, edge t ∈ cutCircle)
    (edge_read : ∀ t, (E.disk i).read (edge t) = (E.boundary i).upper t.val)
    (curved : Path (edge ⟨a, le_rfl, ordered.le⟩) (edge ⟨d, ordered.le, le_rfl⟩))
    (curved_emb : IsEmbedding (curved : unitInterval → Disk 2))
    (curved_level : ∀ t, curved t ∈ diskFrontierPreimage N (E.disk i).read)
    (curved_inside : ∀ t, t ≠ 0 → t ≠ 1 → curved t ∈ cutBall) : BoundaryCut E where
  i := i
  a := a
  d := d
  ordered := ordered
  interval := interval
  a_level := a_level
  d_level := d_level
  off_level := off_level
  edge := edge
  edge_cont := edge_cont
  edge_emb := edge_emb
  edge_on_circle := edge_on_circle
  edge_read := edge_read
  curved := curved
  curved_emb := curved_emb
  curved_level := curved_level
  curved_inside := curved_inside
  carrier := range curved ∪ range edge
  compact_carrier := (isCompact_range curved.continuous).union (isCompact_range edge_cont)
  carrier_in := union_subset (by rintro _ ⟨t, rfl⟩; exact (curved_level t).1)
    (by rintro _ ⟨t, rfl⟩; exact sphere_subset_closedBall (edge_on_circle t))
  carrier_boundary := by
    have hComp : IsCompact (range curved ∪ range edge) :=
      (isCompact_range curved.continuous).union (isCompact_range edge_cont)
    rw [frontier, hComp.isClosed.closure_eq,
      interior_degenerate_carrier_empty ordered edge edge_on_circle curved curved_level,
      sdiff_empty]
  carrier_clear := by
    intro z hz
    rw [interior_degenerate_carrier_empty ordered edge edge_on_circle curved curved_level] at hz
    exact False.elim hz

/-- Widening the support window of a `HandleResultR2`. -/
def widenHandleResult {X : Set (W U)} {N : NeatFrontier U X} {mode : Mode} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N mode} {O₁ O₂ : Set (W U)} (hO : O₁ ⊆ O₂)
    (r : HandleResultR2 X N mode S O₁) : HandleResultR2 X N mode S O₂ where
  tail := r.tail
  closed := r.closed
  neat := r.neat
  outside := equal_off_band_of_equal_off_window r.outside hO
  nested := r.nested
  core_done := r.core_done
  cocore i := { r.cocore i with in_support := (r.cocore i).in_support.trans hO }
  retract_core := r.retract_core
  retract_cocore := r.retract_cocore

/-- The frontier of a disjoint union of two closed sets is the union of their frontiers. -/
theorem frontier_union_disjoint_closed {Z : Type*} [TopologicalSpace Z] {A B : Set Z}
    (hA : IsClosed A) (hB : IsClosed B) (hD : Disjoint A B) :
    frontier (A ∪ B) = frontier A ∪ frontier B := by
  ext x
  constructor
  · rintro ⟨hCl, hNotInt⟩
    rw [(hA.union hB).closure_eq] at hCl
    rcases hCl with hxA | hxB
    · exact Or.inl ⟨hA.closure_eq.symm ▸ hxA, fun h => hNotInt (interior_mono subset_union_left h)⟩
    · exact Or.inr ⟨hB.closure_eq.symm ▸ hxB, fun h => hNotInt (interior_mono subset_union_right h)⟩
  · rintro (⟨hxA, hNotA⟩ | ⟨hxB, hNotB⟩)
    · rw [hA.closure_eq] at hxA
      refine ⟨(hA.union hB).closure_eq.symm ▸ Or.inl hxA, fun hInt => hNotA ?_⟩
      have hOpen : IsOpen (interior (A ∪ B) \ B) := isOpen_interior.sdiff hB
      have hSub : interior (A ∪ B) \ B ⊆ A := fun y hy => (interior_subset hy.1).resolve_right hy.2
      exact interior_maximal hSub hOpen ⟨hInt, fun hxB => disjoint_left.mp hD hxA hxB⟩
    · rw [hB.closure_eq] at hxB
      refine ⟨(hA.union hB).closure_eq.symm ▸ Or.inr hxB, fun hInt => hNotB ?_⟩
      have hOpen : IsOpen (interior (A ∪ B) \ A) := isOpen_interior.sdiff hA
      have hSub : interior (A ∪ B) \ A ⊆ B := fun y hy => (interior_subset hy.1).resolve_left hy.2
      exact interior_maximal hSub hOpen ⟨hInt, fun hxA => disjoint_left.mp hD hxA hxB⟩

end Poincare4D.H1.Handle.I3V
