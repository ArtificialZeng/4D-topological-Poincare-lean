import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckEndpointChart5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckCapInverse5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual annular framing charts in the three exact cap coordinates used by
the blend. Local coordinate regularity comes from the sphere chart transition,
not from global embedding of an immersed sphere. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open scoped Topology Manifold ContDiff BigOperators
open Set Metric Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
namespace Poincare4DModern.Outer

/-- The frame chart around an actual offset point, permitting any fixed
invertible linear normal coordinate change. -/
def step3CapFrameMap {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M} (g : AnnularCInfFramedSphere M K)
    (cap : Euc 2 → Euc 3) (v : Euc 2) (B : Euc 2 ≃L[ℝ] Euc 2) (z : Euc4) : M :=
  g.extMap (cap (euc4PrjL_A6 z),v+B (euc4PrjR_A6 z))

theorem step3_capFrameMap_regular
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M} (g : AnnularCInfFramedSphere M K)
    (θ : SphereS2) (v : ClosedD2) (B : Euc 2 ≃L[ℝ] Euc 2)
    (hreg : Function.Bijective (fderiv ℝ
      (chartAt Euc4 (g.framing (θ,v)) ∘ annularSphereLocalFramedMap4D g θ)
      (euc2ProdToEuc4 (sphereLocalCoord4D θ,v.1))))
    (cap : Euc 2 → Euc 3) (hcap : ContDiff ℝ ∞ cap)
    (hmem : ∀ u, cap u∈SphereS2) (hcap0 : cap 0=θ.1)
    (τ : Euc 2 → Euc 2) (hτ0 : τ 0=sphereLocalCoord4D θ)
    (hτcd : ContDiffAt ℝ ∞ τ 0) (hτbij : Function.Bijective (fderiv ℝ τ 0))
    (hτ : cap =ᶠ[𝓝 (0:Euc 2)] sphereLocalParam4D θ ∘ τ) :
    let F := step3CapFrameMap g cap v.1 B;
    ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F ∧ F 0=g.framing (θ,v) ∧
    Function.Bijective (fderiv ℝ (chartAt Euc4 (F 0) ∘ F) 0) ∧
    (∀ (β : Euc 2 → M) (y : Euc 2),
      IsManifoldTransverseAt 4 (F ∘ euc4IncL_A6) β 0 y ↔
      IsManifoldTransverseAt 4 (fun u : Euc 2 => g.extMap (sphereLocalParam4D θ u,v.1)) β
        (sphereLocalCoord4D θ) y) := by
  intro F
  have hFsm : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F := by
    apply g.contMDiffOn_extMap.comp_contMDiff
    · exact ((hcap.comp euc4PrjL_A6.contDiff).prodMk
        (contDiff_const.add (B.contDiff.comp euc4PrjR_A6.contDiff))).contMDiff
    · intro z; exact mem_annularSphereDomain_of_sphere ⟨_,hmem (euc4PrjL_A6 z)⟩ _
  have hF0 : F 0=g.framing (θ,v) := by
    change g.extMap (cap (euc4PrjL_A6 0),v.1+B (euc4PrjR_A6 0))=_
    simp only [map_zero,add_zero,hcap0]
    exact g.extMap_eq θ v
  let T : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (τ (euc4PrjL_A6 z),v.1+B (euc4PrjR_A6 z))
  let C := annularSphereLocalFramedMap4D g θ
  have hT0 : T 0=euc2ProdToEuc4 (sphereLocalCoord4D θ,v.1) := by simp [T,hτ0]
  have hC0 : C (T 0)=F 0 := by
    rw [hT0,hF0]
    change g.extMap (sphereLocalParam4D θ (euc4ToEuc2Prod (euc2ProdToEuc4
      (sphereLocalCoord4D θ,v.1))).1,(euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D θ,v.1))).2)=_
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,sphereLocalParam4D_apply_coord]
    exact g.extMap_eq θ v
  have hTfd : HasFDerivAt T (euc4ToEuc2ProdCLE_A6.symm.toContinuousLinearMap.comp
      (((fderiv ℝ τ 0).comp euc4PrjL_A6).prod (B.toContinuousLinearMap.comp euc4PrjR_A6))) 0 := by
    have ht : HasFDerivAt τ (fderiv ℝ τ 0) (euc4PrjL_A6 0) := by
      simp only [map_zero]; exact (hτcd.differentiableAt (by simp)).hasFDerivAt
    have hb : HasFDerivAt (fun z : Euc4 => v.1+B (euc4PrjR_A6 z))
        (B.toContinuousLinearMap.comp euc4PrjR_A6) 0 :=
      (B.toContinuousLinearMap.hasFDerivAt.comp 0 euc4PrjR_A6.hasFDerivAt).const_add _
    exact euc4ToEuc2ProdCLE_A6.symm.hasFDerivAt.comp 0 ((ht.comp 0 euc4PrjL_A6.hasFDerivAt).prodMk hb)
  have hTbij : Function.Bijective (fderiv ℝ T 0) := by
    rw [hTfd.fderiv]
    have hinj : Function.Injective (euc4ToEuc2ProdCLE_A6.symm.toContinuousLinearMap.comp
        (((fderiv ℝ τ 0).comp euc4PrjL_A6).prod (B.toContinuousLinearMap.comp euc4PrjR_A6))) := by
      intro a b he
      have hh := congrArg euc4ToEuc2ProdCLE_A6 he
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearMap.prod_apply,Prod.mk.injEq] at hh
      apply euc4ToEuc2ProdCLE_A6.injective
      exact Prod.ext (hτbij.1 hh.1) (B.injective hh.2)
    exact ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩
  let e := chartAt Euc4 (F 0)
  have hCs : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ C :=
    contMDiff_annularSphereLocalFramedMap4D g θ
  have heAt : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ e (F 0) :=
    (contMDiffOn_chart (I:=𝓘(ℝ,Euc4)) (x:=F 0)).contMDiffAt
      (e.open_source.mem_nhds (mem_chart_source _ _))
  have hCc : ContDiffAt ℝ ∞ (e ∘ C) (T 0) :=
    contMDiffAt_iff_contDiffAt.mp ((hC0.symm ▸ heAt).comp _ hCs.contMDiffAt)
  have hFTeq : F =ᶠ[𝓝 (0:Euc4)] C ∘ T := by
    have hpt : Tendsto euc4PrjL_A6 (𝓝 (0:Euc4)) (𝓝 (0:Euc 2)) := by
      have hc : ContinuousAt euc4PrjL_A6 (0:Euc4) := euc4PrjL_A6.continuous.continuousAt
      change Tendsto euc4PrjL_A6 (𝓝 (0:Euc4)) (𝓝 (euc4PrjL_A6 0)) at hc
      simpa only [map_zero] using hc
    filter_upwards [hpt.eventually hτ] with z hz
    change g.extMap (cap (euc4PrjL_A6 z),v.1+B (euc4PrjR_A6 z)) =
      g.extMap (sphereLocalParam4D θ (euc4ToEuc2Prod (T z)).1,(euc4ToEuc2Prod (T z)).2)
    dsimp only [T]; rw [euc4ToEuc2Prod_euc2ProdToEuc4,hz]
    rfl
  have hregC : Function.Bijective (fderiv ℝ (e ∘ C) (T 0)) := by
    rw [hT0]; dsimp [e,C]; rw [hF0]; exact hreg
  have hFbij : Function.Bijective (fderiv ℝ (e ∘ F) 0) := by
    have heq : e ∘ F =ᶠ[𝓝 (0:Euc4)] (e ∘ C) ∘ T := hFTeq.fun_comp e
    rw [heq.fderiv_eq,((hCc.differentiableAt (by simp)).hasFDerivAt.comp 0 hTfd).fderiv]
    rw [← hTfd.fderiv]
    exact hregC.comp hTbij
  refine ⟨hFsm,hF0,hFbij,?_⟩
  intro β y
  let A : Euc 2 → M := fun u => g.extMap (sphereLocalParam4D θ u,v.1)
  have hA0 : A (sphereLocalCoord4D θ)=F 0 := by
    rw [hF0]; dsimp [A]; rw [sphereLocalParam4D_apply_coord]; exact g.extMap_eq θ v
  have hAcd : ContMDiff (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ A :=
    g.contMDiffOn_extMap.comp_contMDiff ((contDiff_sphereLocalParam4D θ).prodMk contDiff_const).contMDiff
      (fun u => ⟨sphereLocalParam4D_ne_zero _ _,trivial⟩)
  have hAC : ContDiffAt ℝ ∞ (e ∘ A) (sphereLocalCoord4D θ) :=
    contMDiffAt_iff_contDiffAt.mp ((hA0.symm ▸ heAt).comp _ hAcd.contMDiffAt)
  have hαeq : F ∘ euc4IncL_A6 =ᶠ[𝓝 (0:Euc 2)] A ∘ τ := by
    filter_upwards [hτ] with q hq
    change g.extMap (cap (euc4PrjL_A6 (euc4IncL_A6 q)),v.1+B (euc4PrjR_A6 (euc4IncL_A6 q))) =
      g.extMap (sphereLocalParam4D θ (τ q),v.1)
    have hl : euc4PrjL_A6 (euc4IncL_A6 q)=q := by rw [euc4PrjL_A6_apply,euc4IncL_A6_apply,euc4ToEuc2Prod_euc2ProdToEuc4]
    have hr : euc4PrjR_A6 (euc4IncL_A6 q)=0 := by rw [euc4PrjR_A6_apply,euc4IncL_A6_apply,euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hl,hr,map_zero,add_zero,hq]; rfl
  have hArange : LinearMap.range (fderiv ℝ (e ∘ (F ∘ euc4IncL_A6)) 0).toLinearMap =
      LinearMap.range (fderiv ℝ (e ∘ A) (sphereLocalCoord4D θ)).toLinearMap := by
    have heq : e ∘ (F ∘ euc4IncL_A6) =ᶠ[𝓝 (0:Euc 2)] (e ∘ A) ∘ τ := hαeq.fun_comp e
    rw [heq.fderiv_eq]
    have ha : HasFDerivAt (e ∘ A) (fderiv ℝ (e ∘ A) (sphereLocalCoord4D θ)) (τ 0) := by
      rw [hτ0]; exact (hAC.differentiableAt (by simp)).hasFDerivAt
    rw [(ha.comp 0 (hτcd.differentiableAt (by simp)).hasFDerivAt).fderiv]
    ext z; constructor
    · rintro ⟨q,rfl⟩; exact ⟨fderiv ℝ τ 0 q,rfl⟩
    · rintro ⟨q,rfl⟩
      obtain ⟨p,hp⟩ := hτbij.2 q
      exact ⟨p,by change (fderiv ℝ (e ∘ A) (sphereLocalCoord4D θ)) (fderiv ℝ τ 0 p)=_; rw [hp]; rfl⟩
  change IsManifoldTransverseAt 4 (F ∘ euc4IncL_A6) β 0 y ↔
    IsManifoldTransverseAt 4 A β (sphereLocalCoord4D θ) y
  unfold IsManifoldTransverseAt
  simp only [Function.comp_apply,map_zero,hA0]
  change (F 0=β y → LinearMap.range (fderiv ℝ (e ∘ (F ∘ euc4IncL_A6)) 0).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e ∘ β) y).toLinearMap=⊤) ↔ _
  rw [hArange]


lemma neckGnomonicInv_eq_gnomonicN (u : Euc 2) :
    neckGnomonicInv 1 u=(gnomonicN u).1 := by
  have hv : (WithLp.toLp 2 ![u 0,u 1,(1:ℝ)] : Euc 3)=mkEuc3 u 1 := rfl
  have hn : ‖mkEuc3 u 1‖=Real.sqrt (‖u‖^2+1) := by
    rw [← Real.sqrt_sq (norm_nonneg (mkEuc3 u 1))]
    congr 1
    rw [norm_sq_mkEuc3];ring
  rw [neckGnomonicInv,hv,unitVec3,hn]
  simp [gnomonicN,one_div]

lemma neckGnomonicInv_eq_gnomonicS (u : Euc 2) :
    neckGnomonicInv (-1) u=(gnomonicS u).1 := by
  have hv : (WithLp.toLp 2 ![u 0,u 1,(-1:ℝ)] : Euc 3)=mkEuc3 u (-1) := rfl
  have hn : ‖mkEuc3 u (-1)‖=Real.sqrt (‖u‖^2+1) := by
    rw [← Real.sqrt_sq (norm_nonneg (mkEuc3 u (-1)))]
    congr 1
    rw [norm_sq_mkEuc3];ring
  rw [neckGnomonicInv,hv,unitVec3,hn]
  simp [gnomonicS,one_div]

/-- Doubled south stereographic coordinates have the regular oriented
stereographic transition required by step3_capFrameMap_regular. -/
theorem neckSouthStereoInv_regular_chart :
    ContDiff ℝ ∞ neckSouthStereoInv ∧ (∀ u, neckSouthStereoInv u∈SphereS2) ∧
    neckSouthStereoInv 0=southPoleS2.1 ∧
    ∃ τ : Euc 2 → Euc 2, τ 0=sphereLocalCoord4D southPoleS2 ∧
      ContDiffAt ℝ ∞ τ 0 ∧ Function.Bijective (fderiv ℝ τ 0) ∧
      neckSouthStereoInv =ᶠ[𝓝 (0:Euc 2)] sphereLocalParam4D southPoleS2 ∘ τ := by
  let τ : Euc 2 →L[ℝ] Euc 2 := (1/2:ℝ) • reflectV1Euc2CLE.toContinuousLinearMap
  have hτ0 : τ 0=sphereLocalCoord4D southPoleS2 := by
    rw [map_zero]
    ext i;fin_cases i <;> norm_num [sphereLocalCoord4D,southPoleS2]
  have hτb : Function.Bijective τ := by
    constructor
    · intro a b he
      apply reflectV1Euc2CLE.injective
      have h : (1/2:ℝ) • reflectV1Euc2CLE a=(1/2:ℝ) • reflectV1Euc2CLE b := he
      exact (smul_right_injective (Euc 2) (by norm_num : (1/2:ℝ)≠0)) h
    · intro b
      refine ⟨reflectV1Euc2CLE.symm ((2:ℝ) • b),?_⟩
      change (1/2:ℝ) • reflectV1Euc2CLE (reflectV1Euc2CLE.symm ((2:ℝ) • b))=b
      rw [ContinuousLinearEquiv.apply_symm_apply,smul_smul]
      norm_num
  have hτeq : neckSouthStereoInv = sphereLocalParam4D southPoleS2 ∘ τ := by
    funext u
    have hneg : ¬ 0≤southPoleS2.1 2 := by change ¬ (0:ℝ)≤ -1; norm_num
    unfold neckSouthStereoInv
    change sphereS2HemisphereMinus ((1/2:ℝ) • u)=sphereLocalParam4D southPoleS2 (τ u)
    rw [sphereLocalParam4D,if_neg hneg,sphereS2HemisphereMinusOriented]
    congr 1
    ext i;fin_cases i <;> simp [τ,reflectV1Euc2CLE]
  refine ⟨contDiff_neckSouthStereoInv,fun u => sphereS2HemisphereMinus_mem_sphere _,
    ?_,τ,hτ0,τ.contDiff.contDiffAt,by rw [τ.hasFDerivAt.fderiv];exact hτb,Filter.EventuallyEq.of_eq hτeq⟩
  rw [hτeq,Function.comp_apply,hτ0,sphereLocalParam4D_apply_coord]

theorem neckGnomonicInv_north_regular_chart :
    ContDiff ℝ ∞ (neckGnomonicInv 1) ∧ (∀ u, neckGnomonicInv 1 u∈SphereS2) ∧
    neckGnomonicInv 1 0=northPoleS2.1 ∧
    ∃ τ : Euc 2 → Euc 2, τ 0=sphereLocalCoord4D northPoleS2 ∧
      ContDiffAt ℝ ∞ τ 0 ∧ Function.Bijective (fderiv ℝ τ 0) ∧
      neckGnomonicInv 1 =ᶠ[𝓝 (0:Euc 2)] sphereLocalParam4D northPoleS2 ∘ τ := by
  have hcap : neckGnomonicInv 1 = fun u => (gnomonicN u).1 := funext neckGnomonicInv_eq_gnomonicN
  refine ⟨by rw [hcap]; exact contDiff_gnomonicN_val,
    fun u => by rw [neckGnomonicInv_eq_gnomonicN]; exact (gnomonicN u).2, ?_,
    gnomonicToStereoN northPoleS2,gnomonicToStereoN_zero _,
    contDiffAt_gnomonicToStereoN_zero _,bijective_fderiv_gnomonicToStereoN_zero _,?_⟩
  · rw [hcap]; change (gnomonicN 0).1=northPoleS2.1
    rw [gnomonicN_zero]; rfl
  · have h := (eventuallyEq_sphereLocalParam4D_gnomonicToStereoN northPoleS2).symm
    have hhh (u : Euc 3) : householder3 northPoleU3 northPoleS2 u=u := by
      have hp : northPoleU3=northPoleS2 := rfl
      unfold householder3; rw [dite_eq_left hp];rfl
    filter_upwards [h] with u hu
    change neckGnomonicInv 1 u=sphereLocalParam4D northPoleS2 (gnomonicToStereoN northPoleS2 u)
    rw [hcap,← hu,hhh]

theorem neckGnomonicInv_south_regular_chart :
    ContDiff ℝ ∞ (neckGnomonicInv (-1)) ∧ (∀ u, neckGnomonicInv (-1) u∈SphereS2) ∧
    neckGnomonicInv (-1) 0=southPoleS2.1 ∧
    ∃ τ : Euc 2 → Euc 2, τ 0=sphereLocalCoord4D southPoleS2 ∧
      ContDiffAt ℝ ∞ τ 0 ∧ Function.Bijective (fderiv ℝ τ 0) ∧
      neckGnomonicInv (-1) =ᶠ[𝓝 (0:Euc 2)] sphereLocalParam4D southPoleS2 ∘ τ := by
  have hcap : neckGnomonicInv (-1) = fun u => (gnomonicS u).1 := funext neckGnomonicInv_eq_gnomonicS
  refine ⟨by rw [hcap]; exact contDiff_gnomonicS_val,
    fun u => by rw [neckGnomonicInv_eq_gnomonicS]; exact (gnomonicS u).2, ?_,
    gnomonicToStereoS southPoleS2,gnomonicToStereoS_zero _,
    contDiffAt_gnomonicToStereoS_zero _,bijective_fderiv_gnomonicToStereoS_zero _,?_⟩
  · rw [hcap]; change (gnomonicS 0).1=southPoleS2.1
    rw [gnomonicS_zero]; rfl
  · have h := (eventuallyEq_sphereLocalParam4D_gnomonicToStereoS southPoleS2).symm
    have hhh (u : Euc 3) : householder3 southPoleU3 southPoleS2 u=u := by
      have hp : southPoleU3=southPoleS2 := rfl
      unfold householder3; rw [dite_eq_left hp];rfl
    filter_upwards [h] with u hu
    change neckGnomonicInv (-1) u=sphereLocalParam4D southPoleS2 (gnomonicToStereoS southPoleS2 u)
    rw [hcap,← hu,hhh]

#print axioms step3_capFrameMap_regular
#print axioms neckSouthStereoInv_regular_chart
#print axioms neckGnomonicInv_north_regular_chart
#print axioms neckGnomonicInv_south_regular_chart
end Poincare4DModern.Outer
