import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckCapFrameMatches5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_EndpointDeterminants5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact orientation factors of the three cap coordinates and of the
four normal-fiber maps that occur in the actual exact strip formulas. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open scoped ContDiff Manifold Topology BigOperators
open Set Metric Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
namespace Poincare4DModern.Outer

lemma det_reflectV0Euc2CLE : LinearMap.det reflectV0Euc2CLE.toLinearEquiv.toLinearMap = -1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hm : LinearMap.toMatrix b b reflectV0Euc2CLE.toLinearEquiv.toLinearMap =
      Matrix.diagonal ![(-1:ℝ),1] := by
    ext i j;fin_cases i <;> fin_cases j <;>
      simp [b,LinearMap.toMatrix_apply,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr,
        reflectV0Euc2CLE,EuclideanSpace.single,PiLp.single_apply,Matrix.diagonal]
  rw [hm,Matrix.det_diagonal,Fin.prod_univ_two]
  norm_num

lemma det_reflectV1Euc2CLE : LinearMap.det reflectV1Euc2CLE.toLinearEquiv.toLinearMap = -1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hm : LinearMap.toMatrix b b reflectV1Euc2CLE.toLinearEquiv.toLinearMap =
      Matrix.diagonal ![(1:ℝ),-1] := by
    ext i j;fin_cases i <;> fin_cases j <;>
      simp [b,LinearMap.toMatrix_apply,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr,
        reflectV1Euc2CLE,EuclideanSpace.single,PiLp.single_apply,Matrix.diagonal]
  rw [hm,Matrix.det_diagonal,Fin.prod_univ_two]
  norm_num

lemma det_reflectV1_trans_reflectV0 :
    LinearMap.det (reflectV1Euc2CLE.trans reflectV0Euc2CLE).toLinearEquiv.toLinearMap=1 := by
  have hh : (reflectV1Euc2CLE.trans reflectV0Euc2CLE).toLinearEquiv.toLinearMap =
      reflectV0Euc2CLE.toLinearEquiv.toLinearMap.comp reflectV1Euc2CLE.toLinearEquiv.toLinearMap := rfl
  rw [hh,LinearMap.det_comp,det_reflectV0Euc2CLE,det_reflectV1Euc2CLE]
  norm_num

/-- Explicit linear stereo transition for the unoriented south cap. -/
def neckSouthStereoTransition : Euc 2 →L[ℝ] Euc 2 :=
  (1/2:ℝ) • reflectV1Euc2CLE.toContinuousLinearMap

lemma neckSouthStereoInv_eq_transition :
    neckSouthStereoInv=sphereLocalParam4D southPoleS2 ∘ neckSouthStereoTransition := by
  funext u
  have hneg : ¬0≤southPoleS2.1 2 := by change ¬(0:ℝ)≤ -1; norm_num
  change sphereS2HemisphereMinus ((1/2:ℝ)•u)=
    sphereLocalParam4D southPoleS2 (neckSouthStereoTransition u)
  rw [sphereLocalParam4D,if_neg hneg,sphereS2HemisphereMinusOriented]
  congr 1
  ext i;fin_cases i <;> simp [neckSouthStereoTransition,reflectV1Euc2CLE]

lemma neckSouthStereoTransition_zero : neckSouthStereoTransition 0=sphereLocalCoord4D southPoleS2 := by
  rw [map_zero]
  ext i;fin_cases i <;> norm_num [sphereLocalCoord4D,southPoleS2]

lemma det_neckSouthStereoTransition :
    LinearMap.det (fderiv ℝ neckSouthStereoTransition 0).toLinearMap= -1/4 := by
  rw [neckSouthStereoTransition.hasFDerivAt.fderiv]
  change LinearMap.det ((1/2:ℝ) • reflectV1Euc2CLE.toLinearEquiv.toLinearMap)=_
  rw [LinearMap.det_smul,det_reflectV1Euc2CLE,finrank_euclideanSpace_fin]
  norm_num

/-- Exact radial factor in the gnomonic-to-stereographic transition. -/
def neckGnomonicStereoScale (u : Euc 2) : ℝ := (Real.sqrt (‖u‖^2+1)+1)⁻¹

lemma neckGnomonicStereoScale_contDiff : ContDiff ℝ ∞ neckGnomonicStereoScale := by
  unfold neckGnomonicStereoScale
  have hnorm : ContDiff ℝ ∞ (fun u : Euc 2 => ‖u‖^2) := contDiff_norm_sq ℝ
  have hs : ContDiff ℝ ∞ (fun u : Euc 2 => Real.sqrt (‖u‖^2+1)) :=
    (hnorm.add contDiff_const).sqrt (fun u => by positivity)
  exact (hs.add contDiff_const).inv (fun u => by positivity)

lemma neckGnomonicToStereoN_formula (u : Euc 2) :
    gnomonicToStereoN northPoleS2 u = neckGnomonicStereoScale u • u := by
  have hp : northPoleU3=northPoleS2 := rfl
  have hH (v : Euc 3) : householder3 northPoleU3 northPoleS2 v=v := by
    unfold householder3;rw [dite_eq_left hp];rfl
  have hpos : 0≤northPoleS2.1 2 := by change 0≤(1:ℝ);norm_num
  have hs : 0<Real.sqrt (‖u‖^2+1) := Real.sqrt_pos.mpr (by positivity)
  have hd : 0<1+1/Real.sqrt (‖u‖^2+1) := by positivity
  unfold gnomonicToStereoN
  rw [hH,sphereLocalInv4D,if_pos hpos]
  ext i;fin_cases i <;> simp [gnomonicN,mkEuc3,neckGnomonicStereoScale,div_eq_mul_inv] <;>
    field_simp [hs.ne',ne_of_gt (show 0<Real.sqrt (‖u‖^2+1)+1 by positivity)] <;> ring

lemma neckGnomonicToStereoS_formula (u : Euc 2) :
    gnomonicToStereoS southPoleS2 u = neckGnomonicStereoScale u • reflectV1Euc2CLE u := by
  have hp : southPoleU3=southPoleS2 := rfl
  have hH (v : Euc 3) : householder3 southPoleU3 southPoleS2 v=v := by
    unfold householder3;rw [dite_eq_left hp];rfl
  have hneg : ¬0≤southPoleS2.1 2 := by change ¬0≤(-1:ℝ);norm_num
  have hs : 0<Real.sqrt (‖u‖^2+1) := Real.sqrt_pos.mpr (by positivity)
  unfold gnomonicToStereoS
  rw [hH,sphereLocalInv4D,if_neg hneg]
  ext i;fin_cases i <;> simp [gnomonicS,mkEuc3,neckGnomonicStereoScale,div_eq_mul_inv,reflectV1Euc2CLE] <;>
    field_simp [hs.ne',ne_of_gt (show 0<Real.sqrt (‖u‖^2+1)+1 by positivity)] <;> ring

lemma fderiv_neckGnomonicToStereoN_zero :
    fderiv ℝ (gnomonicToStereoN northPoleS2) 0=(1/2:ℝ) • ContinuousLinearMap.id ℝ (Euc 2) := by
  have hf : gnomonicToStereoN northPoleS2=fun u => neckGnomonicStereoScale u • u :=
    funext neckGnomonicToStereoN_formula
  rw [hf]
  have h := (neckGnomonicStereoScale_contDiff.differentiable (by simp) (0:Euc 2)).hasFDerivAt.smul
    (hasFDerivAt_id (0:Euc 2))
  change fderiv ℝ (neckGnomonicStereoScale • (id : Euc 2→Euc 2)) 0=_
  rw [h.fderiv]
  simp [neckGnomonicStereoScale] <;> norm_num

lemma fderiv_neckGnomonicToStereoS_zero :
    fderiv ℝ (gnomonicToStereoS southPoleS2) 0=neckSouthStereoTransition := by
  have hf : gnomonicToStereoS southPoleS2=fun u => neckGnomonicStereoScale u • reflectV1Euc2CLE u :=
    funext neckGnomonicToStereoS_formula
  rw [hf]
  have h := (neckGnomonicStereoScale_contDiff.differentiable (by simp) (0:Euc 2)).hasFDerivAt.smul
    (reflectV1Euc2CLE.hasFDerivAt (x:=0))
  change fderiv ℝ (neckGnomonicStereoScale • (reflectV1Euc2CLE : Euc 2→Euc 2)) 0=_
  rw [h.fderiv]
  simp [neckGnomonicStereoScale,neckSouthStereoTransition] <;> norm_num

lemma det_neckGnomonicToStereoN_zero :
    LinearMap.det (fderiv ℝ (gnomonicToStereoN northPoleS2) 0).toLinearMap=1/4 := by
  rw [fderiv_neckGnomonicToStereoN_zero]
  change LinearMap.det ((1/2:ℝ) • (LinearMap.id : Euc 2 →ₗ[ℝ] Euc 2))=_
  rw [LinearMap.det_smul,LinearMap.det_id,finrank_euclideanSpace_fin]
  norm_num

lemma det_neckGnomonicToStereoS_zero :
    LinearMap.det (fderiv ℝ (gnomonicToStereoS southPoleS2) 0).toLinearMap= -1/4 := by
  rw [fderiv_neckGnomonicToStereoS_zero,← neckSouthStereoTransition.hasFDerivAt.fderiv]
  exact det_neckSouthStereoTransition

/-- Determinant of the full cap-coordinate derivative in the canonical
horizontal/normal splitting. Repacking into Euc4 does not change it. -/
theorem step3_capFrameCoord_det
    (A B : Euc 2 →L[ℝ] Euc 2) :
    LinearMap.det (euc4ToEuc2ProdCLE_A6.symm.toContinuousLinearMap.comp
      ((A.comp euc4PrjL_A6).prod (B.comp euc4PrjR_A6))).toLinearMap =
      LinearMap.det A.toLinearMap * LinearMap.det B.toLinearMap := by
  let e := euc4ToEuc2ProdCLE_A6.toLinearEquiv
  have hconj : (euc4ToEuc2ProdCLE_A6.symm.toContinuousLinearMap.comp
      ((A.comp euc4PrjL_A6).prod (B.comp euc4PrjR_A6))).toLinearMap =
      (e.symm : (Euc 2 × Euc 2) →ₗ[ℝ] Euc4) ∘ₗ
      (LinearMap.prodMap A.toLinearMap B.toLinearMap) ∘ₗ
      (e : Euc4 →ₗ[ℝ] Euc 2 × Euc 2) := by
    apply LinearMap.ext
    intro z
    rfl
  rw [hconj]
  have heq := LinearMap.det_conj (LinearMap.prodMap A.toLinearMap B.toLinearMap) e.symm
  exact heq.trans (LinearMap.det_prodMap _ _)


section FrameSigns
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M}

/-- Exact multiplicative change in the full frame derivative determinant
under the cap-coordinate transition and normal coordinate change. -/
theorem step3_capFrameMap_det_transport
    (g : AnnularCInfFramedSphere M K) (θ : SphereS2) (v : ClosedD2)
    (B : Euc 2 ≃L[ℝ] Euc 2) (cap : Euc 2→Euc 3)
    (τ : Euc 2→Euc 2) (hτ0 : τ 0=sphereLocalCoord4D θ)
    (hτcd : DifferentiableAt ℝ τ 0)
    (hτ : cap=ᶠ[𝓝 (0:Euc 2)] sphereLocalParam4D θ ∘ τ) :
    let F := step3CapFrameMap g cap v.1 B;
    LinearMap.det (fderiv ℝ (chartAt Euc4 (F 0) ∘ F) 0).toLinearMap =
      LinearMap.det (fderiv ℝ (chartAt Euc4 (g.framing (θ,v)) ∘ annularSphereLocalFramedMap4D g θ)
        (euc2ProdToEuc4 (sphereLocalCoord4D θ,v.1))).toLinearMap *
      (LinearMap.det (fderiv ℝ τ 0).toLinearMap * LinearMap.det B.toLinearEquiv.toLinearMap) := by
  intro F
  have hcap0 : cap 0=θ.1 := by rw [hτ.eq_of_nhds,Function.comp_apply,hτ0,sphereLocalParam4D_apply_coord]
  have hF0 : F 0=g.framing (θ,v) := by
    change g.extMap (cap (euc4PrjL_A6 0),v.1+B (euc4PrjR_A6 0))=_
    simp only [map_zero,add_zero,hcap0]
    exact g.extMap_eq θ v
  let T : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (τ (euc4PrjL_A6 z),v.1+B (euc4PrjR_A6 z))
  let C := annularSphereLocalFramedMap4D g θ
  let p := euc2ProdToEuc4 (sphereLocalCoord4D θ,v.1)
  have hT0 : T 0=p := by simp [T,p,hτ0]
  have hC0 : C p=F 0 := by
    rw [hF0]
    change g.extMap (sphereLocalParam4D θ (euc4ToEuc2Prod (euc2ProdToEuc4
      (sphereLocalCoord4D θ,v.1))).1,(euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D θ,v.1))).2)=_
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,sphereLocalParam4D_apply_coord]
    exact g.extMap_eq θ v
  have hTfd : HasFDerivAt T (euc4ToEuc2ProdCLE_A6.symm.toContinuousLinearMap.comp
      (((fderiv ℝ τ 0).comp euc4PrjL_A6).prod (B.toContinuousLinearMap.comp euc4PrjR_A6))) 0 := by
    have ht : HasFDerivAt τ (fderiv ℝ τ 0) (euc4PrjL_A6 0) := by
      simp only [map_zero]; exact hτcd.hasFDerivAt
    have hb : HasFDerivAt (fun z : Euc4 => v.1+B (euc4PrjR_A6 z))
        (B.toContinuousLinearMap.comp euc4PrjR_A6) 0 :=
      (B.toContinuousLinearMap.hasFDerivAt.comp 0 euc4PrjR_A6.hasFDerivAt).const_add _
    exact euc4ToEuc2ProdCLE_A6.symm.hasFDerivAt.comp 0 ((ht.comp 0 euc4PrjL_A6.hasFDerivAt).prodMk hb)
  let e := chartAt Euc4 (F 0)
  have heAt : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ e (F 0) :=
    (contMDiffOn_chart (I:=𝓘(ℝ,Euc4)) (x:=F 0)).contMDiffAt
      (e.open_source.mem_nhds (mem_chart_source _ _))
  have hCc : ContDiffAt ℝ ∞ (e ∘ C) p :=
    contMDiffAt_iff_contDiffAt.mp ((hC0.symm ▸ heAt).comp _
      (contMDiff_annularSphereLocalFramedMap4D g θ).contMDiffAt)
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
  have heq : e ∘ F =ᶠ[𝓝 (0:Euc4)] (e ∘ C) ∘ T := hFTeq.fun_comp e
  have hCfd : HasFDerivAt (e ∘ C) (fderiv ℝ (e ∘ C) p) (T 0) := by
    rw [hT0]; exact (hCc.differentiableAt (by simp)).hasFDerivAt
  change LinearMap.det (fderiv ℝ (e ∘ F) 0).toLinearMap=_
  rw [heq.fderiv_eq,(hCfd.comp 0 hTfd).fderiv]
  change LinearMap.det ((fderiv ℝ (e ∘ C) p).toLinearMap.comp
    (euc4ToEuc2ProdCLE_A6.symm.toContinuousLinearMap.comp
      (((fderiv ℝ τ 0).comp euc4PrjL_A6).prod (B.toContinuousLinearMap.comp euc4PrjR_A6))).toLinearMap)=_
  rw [LinearMap.det_comp,step3_capFrameCoord_det]
  dsimp [e,C,p]
  rw [hF0]

/-- The cap-coordinate tangential orientation factor also transfers the
actual manifold transverse sign against any fixed second surface. -/
theorem step3_capFrameMap_transverseSign_transport
    (orient : SmoothOrientation4D M)
    (g : AnnularCInfFramedSphere M K) (θ : SphereS2) (v : ClosedD2)
    (B : Euc 2 ≃L[ℝ] Euc 2) (cap : Euc 2→Euc 3)
    (τ : Euc 2→Euc 2) (hτ0 : τ 0=sphereLocalCoord4D θ)
    (hτcd : DifferentiableAt ℝ τ 0)
    (hτdet : LinearMap.det (fderiv ℝ τ 0).toLinearMap≠0)
    (hτ : cap=ᶠ[𝓝 (0:Euc 2)] sphereLocalParam4D θ ∘ τ)
    (β : Euc 2→M) (y : Euc 2) :
    let F := step3CapFrameMap g cap v.1 B;
    let A := fun u : Euc 2 => g.extMap (sphereLocalParam4D θ u,v.1);
    manifoldTransverseSign4D orient (F ∘ euc4IncL_A6) β 0 y =
      (if 0<LinearMap.det (fderiv ℝ τ 0).toLinearMap then 1 else -1) *
      manifoldTransverseSign4D orient A β (sphereLocalCoord4D θ) y := by
  intro F A
  have hαeq : F ∘ euc4IncL_A6 =ᶠ[𝓝 (0:Euc 2)] A ∘ τ := by
    filter_upwards [hτ] with q hq
    change g.extMap (cap (euc4PrjL_A6 (euc4IncL_A6 q)),v.1+B (euc4PrjR_A6 (euc4IncL_A6 q))) =
      g.extMap (sphereLocalParam4D θ (τ q),v.1)
    have hl : euc4PrjL_A6 (euc4IncL_A6 q)=q := by rw [euc4PrjL_A6_apply,euc4IncL_A6_apply,euc4ToEuc2Prod_euc2ProdToEuc4]
    have hr : euc4PrjR_A6 (euc4IncL_A6 q)=0 := by rw [euc4PrjR_A6_apply,euc4IncL_A6_apply,euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hl,hr,map_zero,add_zero,hq]; rfl
  have hsign : manifoldTransverseSign4D orient (F ∘ euc4IncL_A6) β 0 y =
      manifoldTransverseSign4D orient (A ∘ τ) β 0 y := by
    have hp := hαeq.eq_of_nhds
    dsimp only [manifoldTransverseSign4D,Function.comp_apply]
    rw [show F (euc4IncL_A6 0)=A (τ 0) from hp]
    unfold transverseSign transverseDiffMap
    dsimp only
    have heq : (chartAt Euc4 (A (τ 0)) ∘ (F ∘ euc4IncL_A6))=ᶠ[𝓝 (0:Euc 2)]
      (chartAt Euc4 (A (τ 0)) ∘ (A ∘ τ)) := hαeq.fun_comp _
    rw [heq.fderiv_eq]
  rw [hsign,← hτ0]
  apply manifoldTransverseSign4D_comp_diffeo_left orient
  · let e := chartAt Euc4 (A (τ 0))
    have heAt : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ e (A (τ 0)) :=
      (contMDiffOn_chart (I:=𝓘(ℝ,Euc4)) (x:=A (τ 0))).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source _ _))
    have hAcd : ContMDiff (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ A :=
      g.contMDiffOn_extMap.comp_contMDiff ((contDiff_sphereLocalParam4D θ).prodMk contDiff_const).contMDiff
        (fun u => ⟨sphereLocalParam4D_ne_zero _ _,trivial⟩)
    exact (contMDiffAt_iff_contDiffAt.mp (heAt.comp (τ 0) hAcd.contMDiffAt)).differentiableAt (by simp)
  · exact hτcd
  · exact hτdet

end FrameSigns

#print axioms det_neckSouthStereoTransition
#print axioms det_neckGnomonicToStereoN_zero
#print axioms det_neckGnomonicToStereoS_zero
#print axioms step3_capFrameCoord_det
#print axioms step3_capFrameMap_det_transport
#print axioms step3_capFrameMap_transverseSign_transport
end Poincare4DModern.Outer
