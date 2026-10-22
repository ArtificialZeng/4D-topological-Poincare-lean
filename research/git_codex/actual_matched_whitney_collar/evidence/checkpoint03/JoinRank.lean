import FourActualJoins

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMatchedWhitneyCollar
open WholeWhitneyCollar NormalTubeParallelTransversality
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

private theorem linear_rank_of_normal {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : Plane→L[ℝ]V) (N : V→L[ℝ]E2) {ν : E2} (hν : ν≠0)
    (hσ : N (D (1,0))=ν) (hτ : N (D (0,1))=0) (ht : D (0,1)≠0) : Injective D := by
  apply D.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro z hz
  change D z=0 at hz
  have he : z=z.1 • (1,0)+z.2 • (0,1) := by ext <;> simp
  have hD : D z=z.1 • D (1,0)+z.2 • D (0,1) :=
    (congrArg D he).trans (by simp only [map_add,map_smul])
  have hN : z.1 • ν=0 := by
    have h := congrArg N hz
    change N (D z)=N 0 at h
    simpa only [hD,map_add,map_smul,hσ,hτ,smul_zero,add_zero,map_zero] using h
  have hz1 : z.1=0 := (smul_eq_zero.mp hN).resolve_right hν
  have hz2 : z.2=0 := by
    have h : z.2 • D (0,1)=0 := by simpa only [hD,hz1,zero_smul,zero_add] using hz
    exact (smul_eq_zero.mp h).resolve_right ht
  exact Prod.ext hz1 hz2

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]

/-- Derive rank from the actual longitudinal curve and its separating actual
normal velocity. Inward normal data are computed before this criterion is
applied; no rank certificate for a blended map is assumed. -/
theorem rank_of_actual_axis_normal (F : Plane→X) (G : X→E2) (α : ℝ→X)
    (t : ℝ) (hF : ContMDiffAt planeModel (𝓡∂ 4) ∞ F (0,t))
    (hG : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,E2) ∞ G (F (0,t)))
    (hα : (fun q=>F (0,q)) =ᶠ[𝓝 t] α)
    (hαr : mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) α t 1≠0)
    {ν c : E2} (hν : ν≠0)
    (hσ : HasDerivAt (fun σ=>G (F (σ,t))) ν 0)
    (hτ : (fun q=>G (F (0,q))) =ᶠ[𝓝 t] (fun _=>c)) :
    Injective (mfderiv planeModel (𝓡∂ 4) F (0,t)) := by
  let iσ : ℝ→Plane := fun σ=>(σ,t)
  let iτ : ℝ→Plane := fun q=>(0,q)
  let Lσ : ℝ→L[ℝ]Plane := (ContinuousLinearMap.id ℝ ℝ).prod 0
  let Lτ : ℝ→L[ℝ]Plane := (0 : ℝ→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ ℝ)
  have hs : HasFDerivAt iσ Lσ 0 := (hasFDerivAt_id 0).prodMk (hasFDerivAt_const t 0)
  have ht : HasFDerivAt iτ Lτ t := (hasFDerivAt_const (0:ℝ) t).prodMk (hasFDerivAt_id t)
  have hsmooth : ContMDiff 𝓘(ℝ,ℝ) planeModel ∞ iσ := (contDiff_id.prodMk contDiff_const).contMDiff
  have htsmooth : ContMDiff 𝓘(ℝ,ℝ) planeModel ∞ iτ := (contDiff_const.prodMk contDiff_id).contMDiff
  have hsD : mfderiv 𝓘(ℝ,ℝ) planeModel iσ 0=Lσ := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ iσ 0=Lσ
    exact hs.fderiv
  have htD : mfderiv 𝓘(ℝ,ℝ) planeModel iτ t=Lτ := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ iτ t=Lτ
    exact ht.fderiv
  let D := mfderiv planeModel (𝓡∂ 4) F (0,t)
  let N := mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) G (F (0,t))
  have hGF : ContMDiffAt planeModel 𝓘(ℝ,E2) ∞ (G ∘ F) (0,t) := hG.comp (0,t) hF
  have hns : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ((G ∘ F) ∘ iσ) 0 1=ν := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun σ=>G (F (σ,t))) 0 1=ν
    rw [hσ.hasFDerivAt.fderiv]
    simp
  rw [mfderiv_comp 0 (hGF.mdifferentiableAt (by simp)) (hsmooth.mdifferentiableAt (by simp)),
    hsD,mfderiv_comp (0,t) (hG.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))] at hns
  have hNσ : N (D (1,0))=ν := hns
  have hnt : HasDerivAt (fun q=>G (F (0,q))) 0 t :=
    hτ.hasDerivAt_iff.mpr (hasDerivAt_const t c)
  have hnt' : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ((G ∘ F) ∘ iτ) t 1=0 := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun q=>G (F (0,q))) t 1=0
    rw [hnt.hasFDerivAt.fderiv]
    simp
  rw [mfderiv_comp t (hGF.mdifferentiableAt (by simp)) (htsmooth.mdifferentiableAt (by simp)),
    htD,mfderiv_comp (0,t) (hG.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))] at hnt'
  have hNτ : N (D (0,1))=0 := hnt'
  have haxis : F ∘ iτ =ᶠ[𝓝 t] α := hα
  have hdτ := mfderiv_comp t (hF.mdifferentiableAt (by simp)) (htsmooth.mdifferentiableAt (by simp))
  rw [haxis.mfderiv_eq,htD] at hdτ
  have hDτ : D (0,1)≠0 := by
    intro hzero
    apply hαr
    have hh := DFunLike.congr_fun hdτ (1:ℝ)
    exact hh.trans hzero
  exact linear_rank_of_normal (V:=EuclideanSpace ℝ (Fin 4)) D N hν hNσ hNτ hDτ

/-- Extend a map only outside its actual OPEN domain. All smoothness claims
remain on that domain, where the extension is literally the same map. -/
def extendOpen {Y Z : Type} [TopologicalSpace Y] (U : Opens Y) (f : U→Z) (d : Z) : Y→Z :=
  Function.extend Subtype.val f (fun _=>d)

theorem extend_open_apply {Y Z : Type} [TopologicalSpace Y] (U : Opens Y) (f : U→Z) (d : Z) (x : U) :
    extendOpen U f d x.val=f x := by
  exact congrFun (Function.extend_comp Subtype.val_injective f (fun _=>d)) x

theorem extend_open_smooth {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (ℝ×ℝ) Y] (U : Opens Y) (f : U→X) (d : X)
    (hf : ContMDiff planeModel (𝓡∂ 4) ∞ f) :
    ContMDiffOn planeModel (𝓡∂ 4) ∞ (extendOpen U f d) U := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  apply (contMDiffAt_subtype_iff (x:=⟨x,hx⟩)).mp
  have he : (fun y : U=>extendOpen U f d y.val)=f := funext (extend_open_apply U f d)
  rw [he]
  exact hf _

end Poincare4D.ActualMatchedWhitneyCollar
