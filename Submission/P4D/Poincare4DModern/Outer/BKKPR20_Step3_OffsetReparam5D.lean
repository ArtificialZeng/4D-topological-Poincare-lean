import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothOffsetHitGraph5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Normal-dependent reparametrization by rotations of the domain sphere:
this preserves the entire core and every shifted core as a set, and
preserves nonsingularity of the full four-dimensional framing. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold RealInnerProductSpace

private def offsetEuc4CLE : Euc4 ≃L[ℝ] Euc 2 × Euc 2 :=
  ({ toFun := euc4ToEuc2Prod
     invFun := euc2ProdToEuc4
     left_inv := euc2ProdToEuc4_euc4ToEuc2Prod
     right_inv := euc4ToEuc2Prod_euc2ProdToEuc4
     map_add' := fun _ _ => Prod.ext
       (PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl)
       (PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl)
     map_smul' := fun _ _ => Prod.ext
       (PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl)
       (PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl) } :
    Euc4 ≃ₗ[ℝ] Euc 2 × Euc 2).toContinuousLinearEquiv

private lemma offsetParam_cd (x : SphereS2) :
    ContDiff ℝ ∞ (sphereLocalParam4D x) := by
  unfold sphereLocalParam4D; split_ifs
  · exact contDiff_sphereS2HemispherePlus
  · have hc : ContDiff ℝ ∞ (fun u : Euc 2 => (WithLp.toLp 2 ![u 0,-u 1] : Euc 2)) := by
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
        (contDiff_pi.mpr fun i => by
          fin_cases i
          · exact (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).contDiff
          · exact (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff.neg)
    exact contDiff_sphereS2HemisphereMinus.comp hc

private lemma offsetStereo_left (x₀ : SphereS2) (u : Euc 2) :
    sphereStereoInvFor x₀ (sphereLocalParam4D x₀ u) = u := by
  unfold sphereStereoInvFor sphereLocalParam4D
  split_ifs with h0le
  · have hden : 0 < stereoDenom u := by unfold stereoDenom; positivity
    have h1z : 1 + sphereS2HemispherePlus u 2 = 2 / stereoDenom u := by
      simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      unfold stereoDenom; field_simp [hden.ne']; ring
    refine PiLp.ext fun i => match i with
      | 0 => by
        change (2 * u 0 / stereoDenom u) / (1 + sphereS2HemispherePlus u 2) = u 0
        rw [h1z]; field_simp [hden.ne']
      | 1 => by
        change (2 * u 1 / stereoDenom u) / (1 + sphereS2HemispherePlus u 2) = u 1
        rw [h1z]; field_simp [hden.ne']
  · have hden : 0 < stereoDenom (WithLp.toLp 2 ![u 0, -u 1] : Euc 2) := by unfold stereoDenom; positivity
    have hden_eq : stereoDenom (WithLp.toLp 2 ![u 0, -u 1] : Euc 2) = stereoDenom u := by
      unfold stereoDenom; simp
    have h1z : 1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) 2 = 2 / stereoDenom u := by
      simp only [sphereS2HemisphereMinus, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Matrix.cons_val_zero, Matrix.cons_val_one, hden_eq, neg_sq]
      unfold stereoDenom; field_simp [(hden_eq ▸ hden).ne']; ring
    refine PiLp.ext fun i => match i with
      | 0 => by
        change (2 * u 0 / stereoDenom (WithLp.toLp 2 ![u 0, -u 1])) /
          (1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) 2) = u 0
        rw [hden_eq, h1z]; field_simp [(hden_eq ▸ hden).ne']
      | 1 => by
        change -((2 * -u 1 / stereoDenom (WithLp.toLp 2 ![u 0, -u 1])) /
          (1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) 2)) = u 1
        rw [hden_eq, h1z]; field_simp [(hden_eq ▸ hden).ne']

private lemma offsetStereo_right_eventually {F : Type*} [TopologicalSpace F] {f : F→Euc 3}
    {a : F} {w : SphereS2} (hf : ContinuousAt f a) (he : f a=w.1)
    (hm : ∀ z, f z ∈ SphereS2) :
    ∀ᶠ z in 𝓝 a, sphereLocalParam4D w (sphereStereoInvFor w (f z))=f z := by
  have hc : ContinuousAt (fun z => f z 2) a :=
    (EuclideanSpace.proj (𝕜:=ℝ) (2:Fin 3)).continuous.continuousAt.comp hf
  by_cases hw : 0≤w.1 2
  · have hlt : -1 < f a 2 := by rw [he];linarith
    filter_upwards [hc.eventually (Ioi_mem_nhds hlt)] with z hz
    exact sphereLocalParam4D_sphereStereoInvFor (hm z) (Or.inl ⟨hw,hz⟩)
  · have hlt : f a 2 < 1 := by rw [he];linarith
    filter_upwards [hc.eventually (Iio_mem_nhds hlt)] with z hz
    exact sphereLocalParam4D_sphereStereoInvFor (hm z) (Or.inr ⟨lt_of_not_ge hw,hz⟩)

section FiberRotate
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M}
  (G : AnnularCInfFramedSphere M K)
  (R I : Euc 3 × Euc 2 → Euc 3)
  (hR : ContDiff ℝ ∞ R) (hI : ContDiff ℝ ∞ I)
  (hRn : ∀ w v, ‖R (w,v)‖=‖w‖)
  (hInv : ∀ w v, I (R (w,v),v)=w)
  (η : ℝ) (hη : 0<η) (hη1 : η≤1)

private def offsetFrameMap (p : SphereS2 × ClosedD2) : SphereS2 × ClosedD2 :=
  (⟨R (p.1.1,p.2.1),mem_sphere_zero_iff_norm.mpr
    ((hRn _ _).trans (mem_sphere_zero_iff_norm.mp p.1.2))⟩,
   ⟨η • p.2.1,mem_closedBall_zero_iff.mpr (by
     rw [norm_smul,Real.norm_eq_abs,abs_of_pos hη]
     exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) hη.le).trans (by simpa using hη1))⟩)

include hR in
private lemma offsetFrameMap_continuous :
    Continuous (offsetFrameMap R hRn η hη hη1) := by
  exact ((hR.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _).prodMk
      (((continuous_subtype_val.comp continuous_snd : Continuous (fun p : SphereS2×ClosedD2 => p.2.1)).const_smul η).subtype_mk _)

include I hInv in
private lemma offsetFrameMap_injective :
    Function.Injective (offsetFrameMap R hRn η hη hη1) := by
  intro p q hp
  have hn : η • p.2.1 = η • q.2.1 := congrArg (fun a : SphereS2×ClosedD2=>a.2.1) hp
  have hv : p.2=q.2 := Subtype.ext (smul_right_injective _ hη.ne' hn)
  have hw : R (p.1.1,p.2.1)=R (q.1.1,q.2.1) :=
    congrArg (fun a : SphereS2×ClosedD2=>a.1.1) hp
  rw [hv] at hw
  have he := congrArg (fun z : Euc 3 => I (z,q.2.1)) hw
  rw [hInv,hInv] at he
  exact Prod.ext (Subtype.ext he) hv

include G R I hR hRn hInv η hη hη1 in
/-- Transport the annular framing by a smooth base rotation depending on the
normal coordinate. The new framing lies entirely within the original one. -/
def AnnularCInfFramedSphere.reparamFiberRotation :
    AnnularCInfFramedSphere M K where
  framing :=
    { toFun := fun p => G.framing (offsetFrameMap R hRn η hη hη1 p)
      continuous_toFun := G.framing.continuous.comp (offsetFrameMap_continuous R hR hRn η hη hη1) }
  disjoint_K := G.disjoint_K.mono_left (by
    rintro _ ⟨p,rfl⟩;exact ⟨offsetFrameMap R hRn η hη hη1 p,rfl⟩)
  locally_injective := fun p => by
    let f := offsetFrameMap R hRn η hη hη1
    obtain ⟨U,hU,hinj⟩ := G.locally_injective (f p)
    exact ⟨f⁻¹' U,(offsetFrameMap_continuous R hR hRn η hη hη1).continuousAt.preimage_mem_nhds hU,
      fun a ha b hb he => offsetFrameMap_injective R I hRn hInv η hη hη1 (hinj ha hb he)⟩
  extMap := fun p => G.extMap (R p,η • p.2)
  contMDiffOn_extMap := G.contMDiffOn_extMap.comp
    (hR.prodMk ((contDiff_const : ContDiff ℝ ∞ (fun _ : Euc 3 × Euc 2=>η)).smul contDiff_snd)).contMDiff.contMDiffOn (by
      intro p hp
      refine ⟨?_,trivial⟩
      intro hzero
      change R p=0 at hzero
      have h : ‖p.1‖ = 0 := (hRn p.1 p.2).symm.trans (by rw [hzero,norm_zero])
      exact hp.1 (norm_eq_zero.mp h))
  extMap_eq := fun w v => G.extMap_eq (offsetFrameMap R hRn η hη hη1 (w,v)).1
    (offsetFrameMap R hRn η hη hη1 (w,v)).2

lemma AnnularCInfFramedSphere.reparamFiberRotation_range_subset :
    Set.range (G.reparamFiberRotation R I hR hRn hInv η hη hη1).framing ⊆ Set.range G.framing := by
  rintro _ ⟨p,rfl⟩
  exact ⟨offsetFrameMap R hRn η hη hη1 p,rfl⟩

lemma AnnularCInfFramedSphere.reparamFiberRotation_core
    (h0 : ∀ w, R (w,0)=w) :
    (G.reparamFiberRotation R I hR hRn hInv η hη hη1).core=G.core := by
  ext w
  change G.framing (offsetFrameMap R hRn η hη hη1 (w,⟨0,mem_closedBall_self zero_le_one⟩)) =
    G.framing (w,⟨0,mem_closedBall_self zero_le_one⟩)
  congr 1
  exact Prod.ext (Subtype.ext (h0 w.1)) (Subtype.ext (smul_zero _))

set_option maxHeartbeats 400000 in
include hI in
theorem AnnularCInfFramedSphere.reparamFiberRotation_bijective_fderiv
    (hG : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (x,v)) ∘ annularSphereLocalFramedMap4D G x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x,v.1))))
    (x : SphereS2) (v : ClosedD2) :
    let G' := G.reparamFiberRotation R I hR hRn hInv η hη hη1
    Function.Bijective (fderiv ℝ (chartAt Euc4 (G'.framing (x,v)) ∘ annularSphereLocalFramedMap4D G' x)
      (euc2ProdToEuc4 (sphereLocalCoord4D x,v.1))) := by
  intro G'
  let p' := offsetFrameMap R hRn η hη hη1 (x,v)
  let x' := p'.1
  let v' := p'.2
  let z₀ := euc2ProdToEuc4 (sphereLocalCoord4D x,v.1)
  let z₁ := euc2ProdToEuc4 (sphereLocalCoord4D x',v'.1)
  let A : Euc4→Euc 3 := fun z => R (sphereLocalParam4D x (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2)
  have hA : ContDiff ℝ ∞ A := hR.comp (((offsetParam_cd x).comp
    (contDiff_fst.comp offsetEuc4CLE.contDiff)).prodMk (contDiff_snd.comp offsetEuc4CLE.contDiff))
  have hA0 : A z₀=x'.1 := by
    dsimp only [A,z₀];rw [euc4ToEuc2Prod_euc2ProdToEuc4,sphereLocalParam4D_apply_coord];rfl
  have hAm (z : Euc4) : A z∈SphereS2 := by
    rw [mem_sphere_zero_iff_norm]
    change ‖R (_,_)‖=1
    rw [hRn];exact mem_sphere_zero_iff_norm.mp (sphereLocalParam4D_mem_sphere x _)
  let B : Euc4→Euc 3 := fun z => I (sphereLocalParam4D x' (euc4ToEuc2Prod z).1,η⁻¹ • (euc4ToEuc2Prod z).2)
  have hB : ContDiff ℝ ∞ B := hI.comp (((offsetParam_cd x').comp
    (contDiff_fst.comp offsetEuc4CLE.contDiff)).prodMk
      ((contDiff_snd.comp offsetEuc4CLE.contDiff).const_smul η⁻¹))
  have hB1 : B z₁=x.1 := by
    dsimp only [B,z₁];rw [euc4ToEuc2Prod_euc2ProdToEuc4,sphereLocalParam4D_apply_coord]
    change I (R (x.1,v.1),η⁻¹ • (η • v.1))=x.1
    rw [smul_smul,inv_mul_cancel₀ hη.ne',one_smul,hInv]
  let T : Euc4→Euc4 := fun z => euc2ProdToEuc4
    (sphereStereoInvFor x' (A z),η • (euc4ToEuc2Prod z).2)
  let S : Euc4→Euc4 := fun z => euc2ProdToEuc4
    (sphereStereoInvFor x (B z),η⁻¹ • (euc4ToEuc2Prod z).2)
  have hT0 : T z₀=z₁ := by
    dsimp only [T,z₀,z₁]
    rw [show A (euc2ProdToEuc4 (sphereLocalCoord4D x,v.1))=x'.1 from hA0,
      sphereStereoInvFor_self,euc4ToEuc2Prod_euc2ProdToEuc4];rfl
  have hT : ContDiffAt ℝ ∞ T z₀ := by
    have hc : ContDiffAt ℝ ∞ (sphereStereoInvFor x') (A z₀) := by rw [hA0];exact contDiffAt_sphereStereoInvFor x'
    exact offsetEuc4CLE.symm.contDiff.contDiffAt.comp z₀
      ((hc.comp z₀ hA.contDiffAt).prodMk
        ((contDiff_snd.comp offsetEuc4CLE.contDiff).const_smul η).contDiffAt)
  have hS : ContDiffAt ℝ ∞ S z₁ := by
    have hc : ContDiffAt ℝ ∞ (sphereStereoInvFor x) (B z₁) := by rw [hB1];exact contDiffAt_sphereStereoInvFor x
    exact offsetEuc4CLE.symm.contDiff.contDiffAt.comp z₁
      ((hc.comp z₁ hB.contDiffAt).prodMk
        ((contDiff_snd.comp offsetEuc4CLE.contDiff).const_smul η⁻¹).contDiffAt)
  have hright := offsetStereo_right_eventually hA.continuous.continuousAt hA0 hAm
  have hST : S ∘ T =ᶠ[𝓝 z₀] id := by
    filter_upwards [hright] with z hz
    change S (T z)=z
    dsimp only [S,T,B]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,hz,smul_smul,inv_mul_cancel₀ hη.ne',one_smul]
    rw [show A z=R (sphereLocalParam4D x (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2) from rfl,
      hInv,offsetStereo_left,euc2ProdToEuc4_euc4ToEuc2Prod]
  have hT_bij : Function.Bijective (fderiv ℝ T z₀) := by
    have hSd : DifferentiableAt ℝ S (T z₀) := by rw [hT0];exact hS.differentiableAt (by simp)
    have he : fderiv ℝ (S ∘ T) z₀=fderiv ℝ id z₀ := hST.fderiv_eq
    rw [fderiv_comp z₀ hSd (hT.differentiableAt (by simp)),fderiv_id] at he
    have hi : Function.Injective (fderiv ℝ T z₀) := by
      intro a b hab
      have ha := congrArg (fun f : Euc4→L[ℝ]Euc4=>f a) he
      have hb := congrArg (fun f : Euc4→L[ℝ]Euc4=>f b) he
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at ha hb
      rw [hab] at ha
      exact ha.symm.trans hb
    exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
  have hfr : G'.framing (x,v)=G.framing (x',v') := rfl
  have hev : (chartAt Euc4 (G'.framing (x,v)) ∘ annularSphereLocalFramedMap4D G' x)=ᶠ[𝓝 z₀]
      (chartAt Euc4 (G.framing (x',v')) ∘ annularSphereLocalFramedMap4D G x') ∘ T := by
    filter_upwards [hright] with z hz
    rw [Function.comp_apply,hfr]
    change chartAt Euc4 (G.framing (x',v'))
      (G.extMap (A z,η • (euc4ToEuc2Prod z).2)) =
      chartAt Euc4 (G.framing (x',v'))
        (G.extMap (sphereLocalParam4D x' (euc4ToEuc2Prod (T z)).1,(euc4ToEuc2Prod (T z)).2))
    dsimp only [T]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,hz]
  have hgdiff : DifferentiableAt ℝ
      (chartAt Euc4 (G.framing (x',v')) ∘ annularSphereLocalFramedMap4D G x') (T z₀) := by
    rw [hT0]
    have hmd := (contMDiff_annularSphereLocalFramedMap4D G x').contMDiffAt (x:=z₁)
    have hpt : annularSphereLocalFramedMap4D G x' z₁=G.framing (x',v') := by
      dsimp only [z₁,annularSphereLocalFramedMap4D,annularLocalFramedMap4D]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4,sphereLocalParam4D_apply_coord];exact G.extMap_eq x' v'
    have hsrc : annularSphereLocalFramedMap4D G x' z₁ ∈ (chartAt Euc4 (G.framing (x',v'))).source := by rw [hpt]; exact mem_chart_source _ _
    have hc := (contMDiffOn_chart (I:=𝓘(ℝ,Euc4)) (n:=∞) (x:=G.framing (x',v'))).contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds hsrc)
    exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ hmd)).differentiableAt (by simp)
  rw [show euc2ProdToEuc4 (sphereLocalCoord4D x,v.1)=z₀ from rfl,
    hev.fderiv_eq, fderiv_comp z₀ hgdiff (hT.differentiableAt (by simp)),hT0]
  exact (hG x' v').comp hT_bij

end FiberRotate

#print axioms AnnularCInfFramedSphere.reparamFiberRotation_bijective_fderiv
end Poincare4DModern.Outer
