import FinitePlumbingRoomsTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFinitePlumbingRooms
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualDoublePointPlumbing OriginalRawGenericWhitneyFilling

/-- A positive strict lower bound for finitely many positive bounds. No nonempty
index assumption: the empty-family branch chooses 1. -/
theorem finite_common_positive_radius {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (ha : ∀ i, 0 < a i) : ∃ r : ℝ, 0 < r ∧ ∀ i, r < a i := by
  suffices ∀ s : Finset ι, ∃ r : ℝ, 0 < r ∧ ∀ i ∈ s, r < a i by
    obtain ⟨r,hr,h⟩ := this Finset.univ
    exact ⟨r,hr,fun i => h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨r,hr,h⟩ := ih
    have hm : 0 < min r (a i) := lt_min hr (ha i)
    refine ⟨min r (a i)/2,half_pos hm,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact lt_of_lt_of_le (half_lt_self hm) (min_le_right _ _)
    · exact (lt_of_lt_of_le (half_lt_self hm) (min_le_left _ _)).trans (h j hj)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ}

/-- All actual target and source restrictions hold for every sufficiently small
positive closed-polydisk radius in this SAME chosen packet chart. -/
theorem point_room_radius (P : IsolatedDoublePointPacket d S) (i : P.representatives) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε →
      r < (P.normal_form i).radius ∧
      closedPolydisk r ⊆ (P.normal_form i).chart.target ∧
      closedRoom P i r ⊆ P.target i ∧
      sourceClosedBall i.val.val.1 r ⊆ P.source_left i ∧
      sourceClosedBall i.val.val.2 r ⊆ P.source_right i := by
  let C := P.normal_form i
  have hz : (0 : Ambient) ∈ C.chart.target :=
    C.center_eq ▸ C.chart.toOpenPartialHomeomorph.map_source C.center_mem
  have hc0 : C.chart.symm (0 : Ambient) = d i.val.val.1 := by
    rw [← C.center_eq]
    exact C.chart.toOpenPartialHomeomorph.left_inv C.center_mem
  have hcont : ContinuousAt C.chart.symm (0 : Ambient) :=
    C.chart.symm.contMDiffOn.continuousOn.continuousAt (C.chart.open_target.mem_nhds hz)
  have hroom : C.chart.symm ⁻¹' P.target i ∈ 𝓝 (0 : Ambient) :=
    hcont.preimage_mem_nhds ((P.target_open i).mem_nhds (hc0.symm ▸ P.target_center i))
  obtain ⟨a,ha,hA⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (C.chart.open_target.mem_nhds hz) hroom)
  have hleft : (fun u : ℂ => i.val.val.1+u) ⁻¹' P.source_left i ∈ 𝓝 (0 : ℂ) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      ((P.source_left_open i).mem_nhds (by simpa using P.source_left_center i))
  have hright : (fun u : ℂ => i.val.val.2+u) ⁻¹' P.source_right i ∈ 𝓝 (0 : ℂ) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      ((P.source_right_open i).mem_nhds (by simpa using P.source_right_center i))
  obtain ⟨b,hb,hB⟩ := Metric.mem_nhds_iff.mp hleft
  obtain ⟨c,hc,hC⟩ := Metric.mem_nhds_iff.mp hright
  let ε := min C.radius (min a (min b c))
  have hε : 0 < ε := lt_min C.radius_pos (lt_min ha (lt_min hb hc))
  refine ⟨ε,hε,?_⟩
  intro r _hpos hr
  have hrc : r < C.radius := lt_of_lt_of_le hr (min_le_left _ _)
  have hra : r < a := lt_of_lt_of_le hr ((min_le_right _ _).trans (min_le_left _ _))
  have hrb : r < b := lt_of_lt_of_le hr
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrr : r < c := lt_of_lt_of_le hr
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hinside (z : Ambient) (hzz : z ∈ closedPolydisk r) :
      z ∈ C.chart.target ∧ C.chart.symm z ∈ P.target i := by
    apply hA
    change max (dist z.1 0) (dist z.2 0) < a
    exact max_lt (lt_of_le_of_lt (Metric.mem_closedBall.mp hzz.1) hra)
      (lt_of_le_of_lt (Metric.mem_closedBall.mp hzz.2) hra)
  refine ⟨hrc,fun z hz => (hinside z hz).1,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (hinside z hz).2
  · rintro _ ⟨u,hu,rfl⟩
    exact hB (lt_of_le_of_lt (Metric.mem_closedBall.mp hu) hrb)
  · rintro _ ⟨u,hu,rfl⟩
    exact hC (lt_of_le_of_lt (Metric.mem_closedBall.mp hu) hrr)

end Poincare4D.ActualFinitePlumbingRooms
