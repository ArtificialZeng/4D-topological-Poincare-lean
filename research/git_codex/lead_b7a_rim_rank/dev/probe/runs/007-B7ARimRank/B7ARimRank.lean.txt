import B7ARimRankAnalytic
import B7ARimLocalization
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology Manifold ContDiff
namespace Poincare4D.B7A

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage SmoothStage)
open SmoothStageLead SSRimCharts

variable {T : LevelTree} {B : StageBase T 1} {s : SeamIndex T 1}

local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "H" => Set.ofPred (fun y : E => 0 ≤ y 0)

/-- The actual inclusion stays in the open rounded chart and satisfies
both coordinate bounds on a neighborhood of a preimage of the real rim. -/
theorem eventually_rimChart_into_bounds (C : SeamCollar B s)
    (x : Stage (tree T (seamRootPort s)) 0)
    (hx : into T (seamRootPort s) 0 x = C.Γ (0, (s.delta : ℂ))) :
    ∀ᶠ y in 𝓝 x,
      into T (seamRootPort s) 0 y ∈ (rimChart C 0 0).source ∧
        0 ≤ (rimChart C 0 0 (into T (seamRootPort s) 0 y)).val 0 ∧
        (rimChart C 0 0 (into T (seamRootPort s) 0 y)).val 2 ≤ 0 := by
  let f := into T (seamRootPort s) 0
  let e := rimChart C 0 0
  have hxsrc : f x ∈ e.source := by
    change into T (seamRootPort s) 0 x ∈ (rimChart C 0 0).source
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
  have hΓ : C.Γ q = f y := by
    calc
      C.Γ q = e.symm (e (f y)) := (rimChart_symm_apply C 0 0 _ ht).symm
      _ = f y := e.left_inv hy
  have hb : C.Γ q ∈ Row4Design.branchSet T 0 (seamRootPort s) := by
    rw [hΓ, ← into_range]
    exact mem_range_self y
  have hbounds := rimChart_branch_bounds C 0 0 q hq hb
  rw [hΓ] at hbounds
  exact ⟨hy, hbounds⟩

/-- At any actual preimage of the real rim, smoothness of the inclusion
forces a noninjective derivative if the host atlas contains the rounded chart. -/
theorem into_not_injective_mfderiv_at_real_rim (C : SeamCollar B s)
    (S : SmoothStage (tree T (seamRootPort s)) 0) (P : SmoothStage T 1)
    (hatlas : rimChart C 0 0 ∈ P.charts.atlas)
    (x : Stage (tree T (seamRootPort s)) 0)
    (hx : into T (seamRootPort s) 0 x = C.Γ (0, (s.delta : ℂ))) :
    letI := S.charts
    letI := P.charts
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (into T (seamRootPort s) 0) x →
      ¬ Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (into T (seamRootPort s) 0) x) := by
  let _ := S.charts
  let _ := P.charts
  let _ : IsManifold (𝓡∂ 4) ∞ (Stage (tree T (seamRootPort s)) 0) := S.manifold
  let _ : IsManifold (𝓡∂ 4) ∞ (Stage T 1) := P.manifold
  let f := into T (seamRootPort s) 0
  let e := rimChart C 0 0
  change ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f x →
    ¬ Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) f x)
  intro hf hinj
  have hb := eventually_rimChart_into_bounds C x hx
  have hsrc : f x ∈ e.source := hb.self_of_nhds.1
  have he : e.MDifferentiable (𝓡∂ 4) (𝓡∂ 4) := mdifferentiable_of_mem_atlas hatlas
  have hf' := hf.mdifferentiableAt (by simp)
  have he' := he.mdifferentiableAt hsrc
  let g : Stage (tree T (seamRootPort s)) 0 → H4 := e ∘ f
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
    change (e (into T (seamRootPort s) 0 (X.symm (X x)))).val 0 = 0
    rw [hxx, hx]
    exact h₀
  have hF₂ : F (X x) 2 = 0 := by
    change (e (into T (seamRootPort s) 0 (X.symm (X x)))).val 2 = 0
    rw [hxx, hx]
    exact h₂
  have hFbounds : ∀ᶠ z in 𝓝[H] (X x), 0 ≤ F z 0 ∧ F z 2 ≤ 0 :=
    (ht.eventually hb).mono fun _ hz => hz.2
  exact not_injective_of_halfSpace_bounds hbase hder hF₀ hF₂ hFbounds hLi

end Poincare4D.B7A
