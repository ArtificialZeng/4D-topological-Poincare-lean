import A2XSide
import A2XSlabs

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.A2X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5 H2F
open H1.Handle DifferentialGeometry.Topology

/-- The compact image of a positive closed coordinate ball, contained in a
specified open set and containing the given point in its interior. -/
theorem exists_closed_chart_ball {D : Type} [TopologicalSpace D] [ChartedSpace Euclidean4 D]
    {V : Set D} (hV : IsOpen V) {p : D} (hp : p ∈ V) :
    ∃ (r : ℝ), 0 < r ∧
      let e := chartAt Euclidean4 p
      let B := e.symm '' Metric.closedBall (e p) r
      Metric.closedBall (e p) r ⊆ e.target ∧
      IsCompact B ∧ p ∈ interior B ∧ B ⊆ V := by
  let e := chartAt Euclidean4 p
  have hps : p ∈ e.source := mem_chart_source _ _
  have hW : IsOpen (e '' (e.source ∩ V)) := e.isOpen_image_source_inter hV
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hW (e p) ⟨p,⟨hps,hp⟩,rfl⟩
  have hsmall : Metric.closedBall (e p) (ε/2) ⊆ e '' (e.source ∩ V) := by
    apply Subset.trans _ hball
    exact Metric.closedBall_subset_ball (by linarith)
  have ht : Metric.closedBall (e p) (ε/2) ⊆ e.target := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := hsmall hy
    exact e.map_source hz.1
  refine ⟨ε/2, by linarith, ht,
    (isCompact_closedBall (e p) (ε/2)).image_of_continuousOn (e.symm.continuousOn.mono ht), ?_, ?_⟩
  · let G := e.source ∩ e ⁻¹' Metric.ball (e p) (ε/2)
    have hG : IsOpen G := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hs : G ⊆ e.symm '' Metric.closedBall (e p) (ε/2) := by
      rintro x ⟨hxs,hx⟩
      exact ⟨e x, Metric.ball_subset_closedBall hx, e.left_inv hxs⟩
    exact interior_maximal hs hG ⟨hps, Metric.mem_ball_self (by linarith)⟩
  · rintro y ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩ := hsmall hz
    rw [e.left_inv hx.1]
    exact hx.2

theorem exists_compact_chart_patch {D : Type} [TopologicalSpace D] [ChartedSpace Euclidean4 D]
    {V : Set D} (hV : IsOpen V) {p : D} (hp : p ∈ V) :
    ∃ B : Set D, IsCompact B ∧ p ∈ interior B ∧ B ⊆ V := by
  obtain ⟨r,_,_,hc,hi,hs⟩ := exists_closed_chart_ball hV hp
  exact ⟨(chartAt Euclidean4 p).symm '' Metric.closedBall (chartAt Euclidean4 p p) r,hc,hi,hs⟩

private theorem open_has_other_point {D : Type} [TopologicalSpace D] [ChartedSpace Euclidean4 D]
    {V : Set D} (hV : IsOpen V) {p : D} (hp : p ∈ V) :
    ∃ q ∈ V, q ≠ p := by
  let e := chartAt Euclidean4 p
  have hps : p ∈ e.source := mem_chart_source _ _
  have hW : IsOpen (e '' (e.source ∩ V)) := e.isOpen_image_source_inter hV
  have hmem : e p ∈ e '' (e.source ∩ V) := ⟨p,⟨hps,hp⟩,rfl⟩
  have hperf : PerfectSpace Euclidean4 := perfectSpace_of_module ℝ Euclidean4
  obtain ⟨z,hz,hne⟩ := preperfect_iff_nhds.mp hW.preperfect (e p) hmem univ (by simp)
  obtain ⟨q,hq,rfl⟩ := hz.2
  exact ⟨q,hq.2,fun he => hne (congrArg e he)⟩

/-- Three disjoint genuine compact coordinate patches in a nonempty open
region, with distinct interior residents. -/
theorem three_patches {D : Type} [TopologicalSpace D] [T2Space D] [ChartedSpace Euclidean4 D]
    {V : Set D} (hV : IsOpen V) {p : D} (hp : p ∈ V) :
    ∃ A B C : Set D, IsCompact A ∧ IsCompact B ∧ IsCompact C ∧
      (interior A).Nonempty ∧ (interior B).Nonempty ∧ (interior C).Nonempty ∧
      A ⊆ V ∧ B ⊆ V ∧ C ⊆ V ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C := by
  obtain ⟨q,hq,hqp⟩ := open_has_other_point hV hp
  obtain ⟨r,hr,hrq⟩ := open_has_other_point (hV.sdiff isClosed_singleton)
    (show q ∈ V \ {p} from ⟨hq,hqp⟩)
  have hrp : r ≠ p := hr.2
  obtain ⟨A₁₂,A₂₁,hA₁₂,hA₂₁,hp₁₂,hq₂₁,hd₁₂⟩ := t2_separation hqp.symm
  obtain ⟨A₁₃,A₃₁,hA₁₃,hA₃₁,hp₁₃,hr₃₁,hd₁₃⟩ := t2_separation hrp.symm
  obtain ⟨A₂₃,A₃₂,hA₂₃,hA₃₂,hq₂₃,hr₃₂,hd₂₃⟩ := t2_separation hrq.symm
  obtain ⟨A,hAc,hAi,hAs⟩ := exists_compact_chart_patch ((hV.inter hA₁₂).inter hA₁₃)
    (show p ∈ (V ∩ A₁₂) ∩ A₁₃ from ⟨⟨hp,hp₁₂⟩,hp₁₃⟩)
  obtain ⟨B,hBc,hBi,hBs⟩ := exists_compact_chart_patch ((hV.inter hA₂₁).inter hA₂₃)
    (show q ∈ (V ∩ A₂₁) ∩ A₂₃ from ⟨⟨hq,hq₂₁⟩,hq₂₃⟩)
  obtain ⟨C,hCc,hCi,hCs⟩ := exists_compact_chart_patch ((hV.inter hA₃₁).inter hA₃₂)
    (show r ∈ (V ∩ A₃₁) ∩ A₃₂ from ⟨⟨hr.1,hr₃₁⟩,hr₃₂⟩)
  exact ⟨A,B,C,hAc,hBc,hCc,⟨p,hAi⟩,⟨q,hBi⟩,⟨r,hCi⟩,
    fun _ h => (hAs h).1.1, fun _ h => (hBs h).1.1, fun _ h => (hCs h).1.1,
    hd₁₂.mono (fun _ h => (hAs h).1.2) (fun _ h => (hBs h).1.2),
    hd₁₃.mono (fun _ h => (hAs h).2) (fun _ h => (hCs h).1.2),
    hd₂₃.mono (fun _ h => (hBs h).2) (fun _ h => (hCs h).2)⟩

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Pull an open ambient set through the actual collar. A whole initial
collar rectangle lies in it, with base in the specified physical end. -/
theorem collar_rectangle {G : Set (W U)} (hG : IsOpen G) (s : Side)
    {x : W U} (hx : x ∈ sideSet U s) (hxG : x ∈ G) :
    ∃ (V : Set (P ⊕ U)) (m : P ⊕ U) (ε : ℝ),
      IsOpen V ∧ m ∈ V ∧ V ⊆ endBases U s ∧ 0 < ε ∧ foot U m = x ∧
      ∀ p ∈ V, ∀ a : WidthTwo, (a : ℝ) < ε → (boundaryCollar U).map (p,a) ∈ G := by
  rw [← foot_image_endBases] at hx
  obtain ⟨m,hm,rfl⟩ := hx
  have ho : IsOpen ((boundaryCollar U).map ⁻¹' G) :=
    hG.preimage (boundaryCollar U).map.continuous
  obtain ⟨V,T,hV,hmV,hT,h0,hsub⟩ := mem_nhds_prod_iff'.mp (ho.mem_nhds hxG)
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hT collarZero h0
  refine ⟨V ∩ endBases U s,m,ε,hV.inter (isOpen_endBases s),⟨hmV,hm⟩,
    inter_subset_right,hε,rfl,?_⟩
  intro p hp a ha
  apply hsub
  refine ⟨hp.1,hball ?_⟩
  change dist (a : ℝ) 0 < ε
  simpa [Real.dist_eq, abs_of_nonneg a.property.1] using ha

end Poincare4D.A2X
