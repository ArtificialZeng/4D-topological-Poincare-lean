import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_12_PunctureGeometryReduction4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3LocalMoves4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Regularity of an arbitrary immersed spherical parameter chart. In
particular the parameter need only be smooth on an enlarged disk, not
globally stereographic after the relative puncture adjustment. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

theorem cdx25B2_local_sphere_coordinates
    {σ : Euc 2 → Euc 3} {q : Euc 2}
    (hσ : ContDiffAt ℝ ∞ σ q)
    (hS : ∀ᶠ p in 𝓝 q, ‖σ p‖ = 1)
    (hImm : Injective (fderiv ℝ σ q)) :
    ∃ (y : SphereS2) (h : Euc 2 → Euc 2),
      y.1 = σ q ∧ h q = sphereLocalCoord4D y ∧
      ContDiffAt ℝ ∞ h q ∧ Bijective (fderiv ℝ h q) ∧
      (sphereLocalParam4D y ∘ h) =ᶠ[𝓝 q] σ := by
  let y : SphereS2 := ⟨σ q,mem_sphere_zero_iff_norm.mpr hS.self_of_nhds⟩
  let h : Euc 2 → Euc 2 := fun u =>
    if 0 ≤ y.1 2 then WithLp.toLp 2 ![σ u 0 / (1+σ u 2),σ u 1 / (1+σ u 2)]
    else WithLp.toLp 2 ![σ u 0 / (1-σ u 2),-(σ u 1 / (1-σ u 2))]
  have hq : h q = sphereLocalCoord4D y := rfl
  have h0 : ContDiffAt ℝ ∞ (fun u => σ u 0) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.comp q hσ
  have h1 : ContDiffAt ℝ ∞ (fun u => σ u 1) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.comp q hσ
  have h2 : ContDiffAt ℝ ∞ (fun u => σ u 2) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp q hσ
  have hcd : ContDiffAt ℝ ∞ h q := by
    by_cases hz : 0 ≤ y.1 2
    · have hne : 1+σ q 2 ≠ 0 := by change 1+y.1 2 ≠ 0; linarith
      simp only [h,hz,ite_true]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp q
        (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact h0.div (contDiffAt_const.add h2) hne
      · exact h1.div (contDiffAt_const.add h2) hne
    · have hne : 1-σ q 2 ≠ 0 := by change 1-y.1 2 ≠ 0; linarith
      simp only [h,hz,ite_false]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp q
        (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact h0.div (contDiffAt_const.sub h2) hne
      · exact (h1.div (contDiffAt_const.sub h2) hne).neg
  have hev : (sphereLocalParam4D y ∘ h) =ᶠ[𝓝 q] σ := by
    by_cases hz : 0 ≤ y.1 2
    · have hlt : -1 < σ q 2 := by change -1 < y.1 2; linarith
      filter_upwards [hS,h2.continuousAt.eventually (Ioi_mem_nhds hlt)] with u hu hu'
      let x : SphereS2 := ⟨σ u,mem_sphere_zero_iff_norm.mpr hu⟩
      change sphereLocalParam4D y (h u) = σ u
      simpa only [sphereLocalParam4D,h,hz,ite_true,sphereUPlus,x] using
        (sphereS2HemispherePlus_uPlus (y := x) hu')
    · have hlt : σ q 2 < 1 := by change y.1 2 < 1; linarith
      filter_upwards [hS,h2.continuousAt.eventually (Iio_mem_nhds hlt)] with u hu hu'
      let x : SphereS2 := ⟨σ u,mem_sphere_zero_iff_norm.mpr hu⟩
      change sphereLocalParam4D y (h u) = σ u
      simpa only [sphereLocalParam4D,h,hz,ite_false,sphereUMinus,x] using
        (sphereS2HemisphereMinusOriented_uMinus (y := x) hu')
  have hPar : ContDiff ℝ ∞ (sphereLocalParam4D y) := by
    unfold sphereLocalParam4D
    split_ifs
    · exact contDiff_sphereS2HemispherePlus
    · exact contDiff_sphereS2HemisphereMinusOriented
  have hfd : fderiv ℝ σ q =
      (fderiv ℝ (sphereLocalParam4D y) (h q)).comp (fderiv ℝ h q) := by
    rw [← hev.fderiv_eq, fderiv_comp q (hPar.differentiable (by simp) _) (hcd.differentiableAt (by simp))]
  have hinj : Injective (fderiv ℝ h q) := by
    intro a b hab
    apply hImm
    rw [hfd]
    simp only [ContinuousLinearMap.comp_apply,hab]
  exact ⟨y,h,rfl,hq,hcd,⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩,hev⟩

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

/-- A smooth immersed chart into the sphere lifts to a regular
four-dimensional framing, with no assumption on its orientation. -/
theorem cdx25B2_lift_sphere_param_regular
    {K : Set M} (G : CInfFramedSphere M K)
    (hG : ∀ (y : SphereS2) (v : ClosedD2), Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (y,v)) ∘ sphereLocalFramedMap4D G y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y,v.1))))
    {σ : Euc 2 → Euc 3} {q : Euc 2} (w : ClosedD2)
    (hσ : ContDiffAt ℝ ∞ σ q)
    (hS : ∀ᶠ p in 𝓝 q, ‖σ p‖ = 1)
    (hImm : Injective (fderiv ℝ σ q)) :
    let F : Euc4 → M := fun z => G.extMap (σ (euc4FstCLM z),euc4SndCLM z)
    Bijective (fderiv ℝ (chartAt Euc4 (F (euc2ProdToEuc4 (q,w.1))) ∘ F)
      (euc2ProdToEuc4 (q,w.1))) := by
  intro F
  obtain ⟨y,h,hy,hq,hcd,hbij,hev⟩ := cdx25B2_local_sphere_coordinates hσ hS hImm
  let z := euc2ProdToEuc4 (q,w.1)
  let T : Euc4 → Euc4 := fun p => euc2ProdToEuc4 (h (euc4FstCLM p),euc4SndCLM p)
  let L := sphereLocalFramedMap4D G y
  have hz1 : euc4FstCLM z = q := by simp [z,euc4FstCLM,euc4ToEuc2Prod_euc2ProdToEuc4]
  have hz2 : euc4SndCLM z = w.1 := by simp [z,euc4SndCLM,euc4ToEuc2Prod_euc2ProdToEuc4]
  have hTz : T z = euc2ProdToEuc4 (sphereLocalCoord4D y,w.1) := by
    simp only [T,hz1,hz2,hq]
  have hFz : F z = G.framing (y,w) := by
    change G.extMap (σ (euc4FstCLM z),euc4SndCLM z) = _
    rw [hz1,hz2,← hy,G.extMap_eq]
  have hLz : L (T z) = G.framing (y,w) := by
    rw [hTz]
    simp only [L,sphereLocalFramedMap4D,euc4ToEuc2Prod_euc2ProdToEuc4,
      sphereLocalParam4D_sphereLocalCoord4D,G.extMap_eq]
  have hEq : F =ᶠ[𝓝 z] (L ∘ T) := by
    have hEv := euc4FstCLM.continuous.continuousAt.eventually (hz1 ▸ hev)
    filter_upwards [hEv] with p hp
    change G.extMap (σ (euc4FstCLM p),euc4SndCLM p) =
      G.extMap (sphereLocalParam4D y (euc4ToEuc2Prod (T p)).1,(euc4ToEuc2Prod (T p)).2)
    rw [show T p = euc2ProdToEuc4 (h (euc4FstCLM p),euc4SndCLM p) from rfl,
      euc4ToEuc2Prod_euc2ProdToEuc4]
    exact congrArg (fun u => G.extMap (u,euc4SndCLM p)) hp.symm
  have hTfd : HasFDerivAt T
      ((euc2ProdToEuc4CLM).comp (((fderiv ℝ h q).comp euc4FstCLM).prod euc4SndCLM)) z := by
    have hh := (hcd.differentiableAt (by simp)).hasFDerivAt
    have hh' : HasFDerivAt (h ∘ euc4FstCLM) ((fderiv ℝ h q).comp euc4FstCLM) z :=
      by
        have hh0 : HasFDerivAt h (fderiv ℝ h q) (euc4FstCLM z) := by rwa [hz1]
        exact hh0.comp z euc4FstCLM.hasFDerivAt
    exact euc2ProdToEuc4CLM.hasFDerivAt.comp z (hh'.prodMk euc4SndCLM.hasFDerivAt)
  have hTbij : Bijective (fderiv ℝ T z) := by
    rw [hTfd.fderiv]
    have hinj : Injective (euc2ProdToEuc4CLM.comp (((fderiv ℝ h q).comp euc4FstCLM).prod euc4SndCLM)) := by
      intro a b hab
      have hp : ((fderiv ℝ h q (euc4FstCLM a)),euc4SndCLM a) =
          ((fderiv ℝ h q (euc4FstCLM b)),euc4SndCLM b) :=
        euc4ProdCLE.symm.injective hab
      have ha : euc4FstCLM a = euc4FstCLM b :=
        hbij.1 (congrArg Prod.fst hp)
      have hb := congrArg (fun p : Euc 2 × Euc 2 => p.2) hp
      have hs : euc4ToEuc2Prod a = euc4ToEuc2Prod b := Prod.ext ha hb
      exact euc4ProdCLE.injective hs
    exact ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let c := chartAt Euc4 (G.framing (y,w))
  have hPar : ContDiff ℝ ∞ (sphereLocalParam4D y) := by
    unfold sphereLocalParam4D
    split_ifs
    · exact contDiff_sphereS2HemispherePlus
    · exact contDiff_sphereS2HemisphereMinusOriented
  have hL : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ L :=
    G.contMDiff_extMap.comp ((hPar.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff).contMDiff
  have hc : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ c (L (T z)) :=
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      (c.open_source.mem_nhds (hLz.symm ▸ mem_chart_source Euc4 _))
  have hdiff : DifferentiableAt ℝ (c ∘ L) (T z) :=
    ((hc.comp _ hL.contMDiffAt).contDiffAt).differentiableAt (by simp)
  change Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)
  rw [hFz,(hEq.fun_comp c).fderiv_eq]
  change Bijective (fderiv ℝ ((c ∘ L) ∘ T) z)
  rw [fderiv_comp z hdiff hTfd.differentiableAt]
  exact (show Bijective (fderiv ℝ (c ∘ L) (T z)) by rw [hTz]; exact hG y w).comp hTbij

#print axioms cdx25B2_local_sphere_coordinates
#print axioms cdx25B2_lift_sphere_param_regular
end Poincare4DModern.Core
