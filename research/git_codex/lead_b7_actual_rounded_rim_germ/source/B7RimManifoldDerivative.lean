import B7RimBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Function
open scoped Manifold ContDiff
namespace Poincare4D.B7RimGerm

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage SmoothStage)
open InteriorHalfSpace (E4)
open GlobalPlumbingInteriorAtlas (ambientEquiv)
open ThreeStageSmoothAtlas (logMap expMap_zero contDiffOn_logMap)
open SmoothStageLead SSRimCharts
open SSLeafCrossing (crossingPatch)

variable {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
  {s' : SeamIndex S n} {s : SeamIndex Q m}

/-- The actual manifold derivative, under the same explicit atlas hypotheses.
The smooth polar readout is a left inverse into the full source model. -/
theorem localFormula_mfderiv_injective (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ)
    (hc : c ≠ 0) (A' : SmoothStage S n) (A : SmoothStage Q m)
    (hSource : rimChart C' τ θ ∈ A'.charts.atlas) (hHost : (crossingPatch C τ).half ∈ A.charts.atlas)
    (x : sourceDomain C' C τ θ r c) :
    letI := A'.charts
    letI := A.charts
    Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (localFormula C' C τ θ r c) x.val) := by
  let := A'.charts
  let := A.charts
  let _ : IsManifold (𝓡∂ 4) ∞ (Stage S n) := A'.manifold
  let _ : IsManifold (𝓡∂ 4) ∞ (Stage Q m) := A.manifold
  let e := rimChart C' τ θ
  let f := (crossingPatch C τ).half
  let F := localFormula C' C τ θ r c
  let g : E4 → E4 := fun z => inverse r c θ (ambientEquiv.symm (logMap z))
  let G : Stage Q m → E4 := g ∘ f.extend (𝓡∂ 4)
  have hSource' : e ∈ IsManifold.maximalAtlas (𝓡∂ 4) 1 (Stage S n) :=
    IsManifold.subset_maximalAtlas hSource
  have hHost' : f ∈ IsManifold.maximalAtlas (𝓡∂ 4) 1 (Stage Q m) :=
    IsManifold.subset_maximalAtlas hHost
  have hfx := localMap_host_chart C' C τ θ r c x
  have hF : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) F x.val :=
    ((localFormula_contMDiffOn C' C τ θ r c A' A hSource hHost).contMDiffAt
      ((sourceDomain_open C' C τ θ r c).mem_nhds x.property)).mdifferentiableAt (by simp)
  have hread : f.extend (𝓡∂ 4) (F x.val) = hostCoordinates r c (e x.val).val := hfx.2
  let z := f.extend (𝓡∂ 4) (F x.val)
  have hzpos : 0 < z 0 := by
    change 0 < (f.extend (𝓡∂ 4) (F x.val)) 0
    rw [hread, hostCoordinates, expMap_zero]
    exact Real.exp_pos _
  have hz : ambientEquiv.symm (logMap z) = targetModel C' C τ θ r c x := by
    change ambientEquiv.symm (logMap (f.extend (𝓡∂ 4) (F x.val))) = _
    rw [hread, hostCoordinates, AmbientPatch.logMap_expMap, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hlog : ContDiffAt ℝ ∞ logMap z := contDiffOn_logMap.contDiffAt
    ((isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous)).mem_nhds hzpos)
  have hreadSmooth : ContDiffAt ℝ ∞ g z := by
    have hk : ContDiffAt ℝ ∞ (fun z : E4 => ambientEquiv.symm (logMap z)) z :=
      ambientEquiv.symm.contDiff.contDiffAt.comp z (f := logMap) hlog
    have hi : ambientEquiv.symm (logMap z) ∈ polarTarget θ := by
      rw [hz]
      exact forward_mem_polarTarget x.property.2.1
    exact (inverse_contDiffAt r c θ hi).comp z (f := fun z => ambientEquiv.symm (logMap z)) hk
  have hg : MDifferentiableAt (𝓘(ℝ, E4)) (𝓘(ℝ, E4)) g z :=
    (hreadSmooth.differentiableAt (by simp)).mdifferentiableAt
  have hfExt : MDifferentiableAt (𝓡∂ 4) (𝓘(ℝ, E4)) (f.extend (𝓡∂ 4)) (F x.val) :=
    f.mdifferentiableAt_extend hHost' hfx.1
  have hG : MDifferentiableAt (𝓡∂ 4) (𝓘(ℝ, E4)) G (F x.val) :=
    hg.comp (F x.val) hfExt
  have hEq : (e.extend (𝓡∂ 4) : Stage S n → E4) =ᶠ[𝓝 x.val] G ∘ F := by
    filter_upwards [(sourceDomain_open C' C τ θ r c).mem_nhds x.property] with y hy
    have hread' : f.extend (𝓡∂ 4) (F y) = hostCoordinates r c (e y).val :=
      (localMap_host_chart C' C τ θ r c ⟨y,hy⟩).2
    change (e y).val = inverse r c θ (ambientEquiv.symm (logMap (f.extend (𝓡∂ 4) (F y))))
    rw [hread', hostCoordinates, AmbientPatch.logMap_expMap, ContinuousLinearEquiv.symm_apply_apply]
    exact (inverse_forward hc hy.2.1).symm
  have heq := ((hG.hasMFDerivAt.comp x.val hF.hasMFDerivAt).congr_of_eventuallyEq hEq).mfderiv
  have hInjective := (isInvertible_mfderiv_extend hSource' x.property.1).injective
  intro a b hab
  apply hInjective
  rw [heq]
  exact congrArg (mfderiv (𝓡∂ 4) (𝓘(ℝ, E4)) G (F x.val)) hab

end Poincare4D.B7RimGerm
