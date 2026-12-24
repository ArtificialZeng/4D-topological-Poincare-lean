import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAIRootBaseMeridianTransport4D
import Submission.P4D.Poincare4DModern.Core.OAISpherePatchExterior4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A genuine regular smooth cap cut from the V3 transverse sphere
at a small standard stereographic latitude. This is a framed
parametrized disk, not only a continuous meridian nullhomotopy. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Topology

private lemma hemisphereMinus_injective_v3 : Injective sphereS2HemisphereMinus := by
  intro u v h
  have hstU : 0 < stereoDenom u := by unfold stereoDenom; positivity
  have hstV : 0 < stereoDenom v := by unfold stereoDenom; positivity
  have h1z : ∀ w : Euc2, 1 - sphereS2HemisphereMinus w 2 = 2 / stereoDenom w := fun w => by
    change 1 - (w 0 ^ 2 + w 1 ^ 2 - 1) / (1 + w 0 ^ 2 + w 1 ^ 2) = 2 / (1 + w 0 ^ 2 + w 1 ^ 2)
    have hst : 1 + w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by positivity
    field_simp [hst]; ring
  have h2eq : 1 - sphereS2HemisphereMinus u 2 = 1 - sphereS2HemisphereMinus v 2 := by rw [h]
  rw [h1z u,h1z v] at h2eq
  have hst_eq : stereoDenom u = stereoDenom v := by
    have := (div_eq_div_iff hstU.ne' hstV.ne').mp h2eq
    linarith
  ext i; fin_cases i
  · have h0 := congrArg (fun x : Euc3 => x 0) h
    change 2 * u 0 / stereoDenom u = 2 * v 0 / stereoDenom v at h0
    rw [hst_eq] at h0
    have h0' := (div_left_inj' hstV.ne').mp h0
    change u 0 = v 0
    linarith
  · have h0 := congrArg (fun x : Euc3 => x 1) h
    change 2 * u 1 / stereoDenom u = 2 * v 1 / stereoDenom v at h0
    rw [hst_eq] at h0
    have h0' := (div_left_inj' hstV.ne').mp h0
    change u 1 = v 1
    linarith

lemma puncturedSphereCap_injective_v3 (p : SphereS2) {R : ℝ} (hR : 0 < R) :
    Injective (puncturedSphereCap p hR) := by
  intro x y h
  have he := congrArg (fun u : SphereS2 => sphereReflectTo p u.1) h
  change sphereReflectTo p (sphereReflectTo p (sphereS2HemisphereMinus (R⁻¹ • x.1))) =
    sphereReflectTo p (sphereReflectTo p (sphereS2HemisphereMinus (R⁻¹ • y.1))) at he
  rw [sphereReflectTo_involutive,sphereReflectTo_involutive] at he
  exact Subtype.ext (smul_right_injective Euc2 (inv_ne_zero hR.ne') (hemisphereMinus_injective_v3 he))

/-- The global smooth framed map of the complementary stereographic disk. -/
def puncturedSphereFramedMap4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} (g : CInfFramedSphere M K) (pole : SphereS2) (R : ℝ) (z : Euc4) : M :=
  g.extMap (sphereReflectTo pole (sphereS2HemisphereMinus (R⁻¹ • (euc4ToEuc2Prod z).1)),
    (euc4ToEuc2Prod z).2)

lemma puncturedSphereFramedMap4D_smooth
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} (g : CInfFramedSphere M K) (pole : SphereS2) (R : ℝ) :
    ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (puncturedSphereFramedMap4D g pole R) :=
  g.contMDiff_extMap.comp
    (((contDiff_sphereReflectTo pole).comp (contDiff_sphereS2HemisphereMinus.comp
      (contDiff_euc4ToEuc2Prod.fst.const_smul R⁻¹))).prodMk
      contDiff_euc4ToEuc2Prod.snd).contMDiff

lemma puncturedSphereFramedMap4D_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} (g : CInfFramedSphere M K) (pole : SphereS2) {R : ℝ} (hR : 0 < R)
    (p : StandardHandle) :
    puncturedSphereFramedMap4D g pole R (handleToEuc4 p) =
      g.framing (puncturedSphereCap pole hR p.1,p.2) := by
  rw [← g.extMap_eq]
  simp [puncturedSphereFramedMap4D, handleToEuc4, puncturedSphereCap,
    euc4ToEuc2Prod_euc2ProdToEuc4]

/-- Coordinate-change regularity of the complementary disk; the
normal coordinates are literally the original framed sphere fibres. -/
theorem puncturedSphereFramedMap4D_regular
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} (g : CInfFramedSphere M K)
    (hreg : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (x,v)) ∘ sphereLocalFramedMap4D g x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x,v.1))))
    (pole : SphereS2) {R : ℝ} (hR : 0 < R) (p : StandardHandle) :
    Function.Bijective
      (fderiv ℝ ((chartAt Euc4 (puncturedSphereFramedMap4D g pole R (handleToEuc4 p))) ∘
        puncturedSphereFramedMap4D g pole R) (handleToEuc4 p)) := by
  let ψ : Euc2 → Euc3 := fun u =>
    sphereReflectTo pole (sphereS2HemisphereMinus (R⁻¹ • u))
  let q : SphereS2 := puncturedSphereCap pole hR p.1
  let z := handleToEuc4 p
  have hz : euc4ToEuc2Prod z = (p.1.1,p.2.1) := euc4ToEuc2Prod_handleToEuc4 p
  let h : Euc2 → Euc2 := fun u =>
    if 0 ≤ q.1 2 then WithLp.toLp 2 ![ψ u 0 / (1+ψ u 2), ψ u 1 / (1+ψ u 2)]
    else WithLp.toLp 2 ![ψ u 0 / (1-ψ u 2), -(ψ u 1 / (1-ψ u 2))]
  have hcoord := sphereHemisphereMinus_bijective_coord pole false 0
    (c := R⁻¹) (inv_pos.mpr hR) p.1.1
  have hh : h p.1.1 = sphereLocalCoord4D q ∧
      ContDiffAt ℝ ∞ h p.1.1 ∧ Function.Bijective (fderiv ℝ h p.1.1) ∧
      ∀ᶠ u in 𝓝 p.1.1, sphereLocalParam4D q (h u) = ψ u := by
    simp [flipEuc2] at hcoord
    exact hcoord
  obtain ⟨hhx,hhcd,hhbij,hev⟩ := hh
  let loc : Euc4 → Euc4 := fun w => euc2ProdToEuc4
    (h (euc4ToEuc2Prod w).1,(euc4ToEuc2Prod w).2)
  have hlocz : loc z = euc2ProdToEuc4 (sphereLocalCoord4D q,p.2.1) := by
    simp [loc,hz,hhx]
  have hlocfd : HasFDerivAt loc
      (euc4ProdCLE.symm.toContinuousLinearMap.comp
        (((fderiv ℝ h p.1.1).prodMap (ContinuousLinearMap.id ℝ Euc2)).comp
          euc4ProdCLE.toContinuousLinearMap)) z := by
    have hf : HasFDerivAt h (fderiv ℝ h p.1.1) p.1.1 :=
      (hhcd.differentiableAt (by simp)).hasFDerivAt
    have hf' : HasFDerivAt (fun x : Euc2 × Euc2 => (h x.1,x.2))
        ((fderiv ℝ h p.1.1).prodMap (ContinuousLinearMap.id ℝ Euc2)) (euc4ToEuc2Prod z) := by
      rw [hz]
      exact HasFDerivAt.prodMap (p := (p.1.1,p.2.1)) hf (hasFDerivAt_id (𝕜 := ℝ) p.2.1)
    exact euc4ProdCLE.symm.toContinuousLinearMap.hasFDerivAt.comp z
      (hf'.comp z euc4ProdCLE.toContinuousLinearMap.hasFDerivAt)
  have hlocbij : Function.Bijective (fderiv ℝ loc z) := by
    rw [hlocfd.fderiv]
    exact euc4ProdCLE.symm.bijective.comp ((show Function.Bijective
      ((fderiv ℝ h p.1.1).prodMap (ContinuousLinearMap.id ℝ Euc2)) from
        ⟨fun a b he => Prod.ext (hhbij.1 (congrArg Prod.fst he)) (by simpa using congrArg Prod.snd he),
          fun ⟨u,v⟩ => let ⟨a,ha⟩ := hhbij.2 u; ⟨(a,v),Prod.ext ha rfl⟩⟩).comp euc4ProdCLE.bijective)
  have hev' : puncturedSphereFramedMap4D g pole R =ᶠ[𝓝 z]
      (sphereLocalFramedMap4D g q) ∘ loc := by
    have hcont : Continuous (fun w : Euc4 => (euc4ToEuc2Prod w).1) := euc4ProdCLE.continuous.fst
    have hep : ∀ᶠ w in 𝓝 z, sphereLocalParam4D q (h (euc4ToEuc2Prod w).1) =
        ψ (euc4ToEuc2Prod w).1 := by
      have hz1 := congrArg Prod.fst hz
      have hv : ∀ᶠ u in 𝓝 (euc4ToEuc2Prod z).1, sphereLocalParam4D q (h u) = ψ u :=
        hz1.symm ▸ hev
      exact hcont.continuousAt.eventually hv
    filter_upwards [hep] with w hw
    simp only [puncturedSphereFramedMap4D,sphereLocalFramedMap4D,loc,Function.comp_apply,
      euc4ToEuc2Prod_euc2ProdToEuc4,hw,ψ]
  have hvalue := puncturedSphereFramedMap4D_eq g pole hR p
  have hchart : sphereLocalFramedMap4D g q (loc z) = g.framing (q,p.2) := by
    exact (hev'.self_of_nhds).symm.trans hvalue
  have hparam_cd : ContDiff ℝ ∞ (sphereLocalParam4D q) := by
    unfold sphereLocalParam4D
    by_cases hzq : 0 ≤ q.1 2
    · simpa [hzq] using contDiff_sphereS2HemispherePlus
    · simp only [hzq, ↓reduceIte]
      unfold sphereS2HemisphereMinusOriented
      exact contDiff_sphereS2HemisphereMinus.comp
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
          fin_cases i
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg))
  have hsm : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (sphereLocalFramedMap4D g q) :=
    g.contMDiff_extMap.comp ((hparam_cd.comp contDiff_euc4ToEuc2Prod.fst).prodMk
      contDiff_euc4ToEuc2Prod.snd).contMDiff
  let c := chartAt Euc4 (g.framing (q,p.2))
  have hch : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ c (sphereLocalFramedMap4D g q (loc z)) := by
    rw [hchart]
    exact (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (g.framing (q,p.2)))).contMDiffAt
      (c.open_source.mem_nhds (mem_chart_source Euc4 _))
  have hfd : DifferentiableAt ℝ (c ∘ sphereLocalFramedMap4D g q) (loc z) :=
    (contMDiffAt_iff_contDiffAt.mp (hch.comp _ hsm.contMDiffAt)).differentiableAt (by simp)
  change Function.Bijective (fderiv ℝ (chartAt Euc4 (puncturedSphereFramedMap4D g pole R z) ∘
    puncturedSphereFramedMap4D g pole R) z)
  rw [hvalue, (hev'.fun_comp c).fderiv_eq]
  change Function.Bijective (fderiv ℝ ((c ∘ sphereLocalFramedMap4D g q) ∘ loc) z)
  rw [fderiv_comp z hfd hlocfd.differentiableAt,hlocz]
  exact (hreg q p.2).comp hlocbij

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.puncturedSphereFramedMap4D_regular
