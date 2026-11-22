import B7ARimRank
import SSRimRounding
import SmoothStageReduction

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology Manifold ContDiff ContinuousMap
namespace Poincare4D.B7A

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage SmoothStage SmoothEmbedding4 GeometricTower)
open SmoothStageLead SSRimCharts

variable {T U : LevelTree} {B : StageBase T 1} {s : SeamIndex T 1}

local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "H" => Set.ofPred (fun y : E => 0 ≤ y 0)

/-- Every continuous parametrization into the actual branch has the same
eventual inequalities in the rounded chart at a real-rim preimage. -/
theorem eventually_rimChart_branch_bounds_of_range_subset (C : SeamCollar B s)
    (f : C(Stage U 0, Stage T 1))
    (hRange : range f ⊆ Row4Design.branchSet T 0 (seamRootPort s))
    (x : Stage U 0) (hx : f x = C.Γ (0, (s.delta : ℂ))) :
    ∀ᶠ y in 𝓝 x, f y ∈ (rimChart C 0 0).source ∧
      0 ≤ (rimChart C 0 0 (f y)).val 0 ∧ (rimChart C 0 0 (f y)).val 2 ≤ 0 := by
  let e := rimChart C 0 0
  have hxsrc : f x ∈ e.source := by
    change f x ∈ (rimChart C 0 0).source
    rw [hx, rimChart_source]
    exact ⟨_, (rimChart_real_rim C).1, rfl⟩
  have hevent : ∀ᶠ y in 𝓝 x, f y ∈ e.source :=
    f.continuous.continuousAt.tendsto.eventually (e.open_source.mem_nhds hxsrc)
  filter_upwards [hevent] with y hy
  have ht : e (f y) ∈ rimTarget C 0 0 := by
    rw [← rimChart_target C 0 0]
    exact e.map_source hy
  let q := inverseModel s.delta (e (f y))
  have hq : q ∈ rimSrc C 0 0 := inverseModel_mem_source C 0 0 ht
  have hΓ : C.Γ q = f y :=
    (rimChart_symm_apply C 0 0 _ ht).symm.trans (e.left_inv hy)
  have hb : C.Γ q ∈ Row4Design.branchSet T 0 (seamRootPort s) := by
    rw [hΓ]
    exact hRange (mem_range_self y)
  have hbounds := rimChart_branch_bounds C 0 0 q hq hb
  rw [hΓ] at hbounds
  exact ⟨hy, hbounds⟩

/-- A smooth parametrization into the branch has a noninjective derivative
at every real-rim preimage in a host atlas containing the actual rounded chart. -/
theorem not_injective_mfderiv_at_real_rim_of_range_subset (C : SeamCollar B s)
    (S : SmoothStage U 0) (P : SmoothStage T 1)
    (hatlas : rimChart C 0 0 ∈ P.charts.atlas)
    (f : C(Stage U 0, Stage T 1))
    (hRange : range f ⊆ Row4Design.branchSet T 0 (seamRootPort s))
    (x : Stage U 0) (hx : f x = C.Γ (0, (s.delta : ℂ))) :
    letI := S.charts
    letI := P.charts
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f x →
      ¬ Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) f x) := by
  let _ := S.charts
  let _ := P.charts
  let _ : IsManifold (𝓡∂ 4) ∞ (Stage U 0) := S.manifold
  let _ : IsManifold (𝓡∂ 4) ∞ (Stage T 1) := P.manifold
  let e := rimChart C 0 0
  change ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f x →
    ¬ Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) f x)
  intro hf hinj
  have hb := eventually_rimChart_branch_bounds_of_range_subset C f hRange x hx
  have hsrc : f x ∈ e.source := hb.self_of_nhds.1
  have he : e.MDifferentiable (𝓡∂ 4) (𝓡∂ 4) := mdifferentiable_of_mem_atlas hatlas
  have hf' := hf.mdifferentiableAt (by simp)
  have he' := he.mdifferentiableAt hsrc
  let g : Stage U 0 → H4 := e ∘ f
  let D : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) (g x) :=
    (mfderiv (𝓡∂ 4) (𝓡∂ 4) e (f x)).comp (mfderiv (𝓡∂ 4) (𝓡∂ 4) f x)
  have hD : HasMFDerivAt (𝓡∂ 4) (𝓡∂ 4) g x D :=
    he'.hasMFDerivAt.comp x hf'.hasMFDerivAt
  have hDi : Function.Injective D := (he.mfderiv_injective hsrc).comp hinj
  let L : E →L[ℝ] E :=
    (tangentSpaceCastModel (𝓡∂ 4) (g x)).toContinuousLinearMap.comp
      (D.comp (tangentSpaceCastModel (𝓡∂ 4) x).symm.toContinuousLinearMap)
  have hLi : Function.Injective L :=
    (tangentSpaceCastModel (𝓡∂ 4) (g x)).injective.comp
      (hDi.comp (tangentSpaceCastModel (𝓡∂ 4) x).symm.injective)
  let X := extChartAt (𝓡∂ 4) x
  let F : E → E := fun z => (g (X.symm z)).val
  have hder : HasFDerivWithinAt F L H (X x) := by
    have h := hD.2
    change HasFDerivWithinAt F L (range (𝓡∂ 4)) (X x) at h
    rwa [range_modelWithCornersEuclideanHalfSpace] at h
  have hbase : X x ∈ H := by
    change 0 ≤ (X x) 0
    exact (chartAt (EuclideanHalfSpace 4) x x).property
  have hxx : X.symm (X x) = x := extChartAt_to_inv (I := 𝓡∂ 4) x
  have ht : Tendsto X.symm (𝓝[H] (X x)) (𝓝 x) := by
    have hc : ContinuousWithinAt X.symm H (X x) :=
      (continuousAt_extChartAt_symm (I := 𝓡∂ 4) x).continuousWithinAt
    simpa only [hxx] using hc.tendsto
  obtain ⟨_, _, h₀, h₂⟩ := rimChart_real_rim C
  have hF₀ : F (X x) 0 = 0 := by
    change (e (f (X.symm (X x)))).val 0 = 0
    rw [hxx, hx]
    exact h₀
  have hF₂ : F (X x) 2 = 0 := by
    change (e (f (X.symm (X x)))).val 2 = 0
    rw [hxx, hx]
    exact h₂
  have hFbounds : ∀ᶠ z in 𝓝[H] (X x), 0 ≤ F z 0 ∧ F z 2 ≤ 0 :=
    (ht.eventually hb).mono fun _ hz => hz.2
  exact not_injective_of_halfSpace_bounds hbase hder hF₀ hF₂ hFbounds hLi

/-- An exact closed branch image is incompatible with the original
smooth-embedding condition in an atlas containing its rounded rim chart. -/
theorem not_smoothEmbedding4_of_exact_branch_range (C : SeamCollar B s)
    (S : SmoothStage U 0) (P : SmoothStage T 1)
    (hatlas : rimChart C 0 0 ∈ P.charts.atlas)
    (f : C(Stage U 0, Stage T 1))
    (hRange : range f = Row4Design.branchSet T 0 (seamRootPort s)) :
    letI := S.charts
    letI := P.charts
    ¬ SmoothEmbedding4 f := by
  let _ := S.charts
  let _ := P.charts
  change ¬ (ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ f ∧ Topology.IsEmbedding f ∧
    ∀ y, Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) f y))
  intro h
  have hmem : C.Γ (0, (s.delta : ℂ)) ∈ range f := by
    rw [hRange]
    exact (rimChart_real_rim C).2.1
  obtain ⟨x, hx⟩ := hmem
  have hsubset : range f ⊆ Row4Design.branchSet T 0 (seamRootPort s) := by rw [hRange]
  exact not_injective_mfderiv_at_real_rim_of_range_subset C S P hatlas f hsubset x hx
    (h.1 x) (h.2.2 x)

/-- The actual real-rim chart is a chart of the host assembled from the supplied collars. -/
theorem rimChart_mem_canonical_stage_atlas
    (C : ∀ t : SeamIndex T 1, SeamCollar B t) (s : SeamIndex T 1) :
    rimChart (C s) 0 0 ∈ (smoothStageOf B (fun t => SSRimRounding.roundedSeam (C t))).charts.atlas := by
  let R : ∀ t : SeamIndex T 1, RoundedSeam B t := fun t => SSRimRounding.roundedSeam (C t)
  let i : AtlasIndex B R := Sum.inr (Sum.inr ⟨s, Sum.inr (0, 0)⟩)
  have hi := smoothStageOf_atlas B R i
  change rimChart (C s) 0 0 ∈ (smoothStageOf B R).charts.atlas at hi
  exact hi

/-- The original range and smoothness fields of a subtower contradict
each other at stage one in the host constructed from the supplied collars. -/
theorem not_nonempty_subTower_of_canonical_stage
    (C : ∀ t : SeamIndex T 1, SeamCollar B t) (s : SeamIndex T 1)
    (G : GeometricTower T 1)
    (hG : G.smoothStage = smoothStageOf B (fun t => SSRimRounding.roundedSeam (C t))) :
    ¬ Nonempty (Row4Design.SubTower (m := 0) G (seamRootPort s)) := by
  rintro ⟨W⟩
  have hatlas : rimChart (C s) 0 0 ∈ G.smoothStage.charts.atlas := by
    rw [hG]
    exact rimChart_mem_canonical_stage_atlas C s
  exact not_smoothEmbedding4_of_exact_branch_range (C s)
    W.tower.smoothStage G.smoothStage hatlas W.into W.range_eq W.smooth

end Poincare4D.B7A
