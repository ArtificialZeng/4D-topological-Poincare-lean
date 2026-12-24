import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_GuideTwistTransport5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Independent global horizontal and arch reflections preserve the guide
axis exactly, normalize both compatible determinant signs, and combine
with independently supported endpoint swirls to yield the actual A6
positive triangular derivative normal form at both ends. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

def guideFlip2 (b : Bool) : Euc 2 ≃L[ℝ] Euc 2 :=
  ({toFun:=fun z => WithLp.toLp 2 ![(if b then -z 0 else z 0),z 1],
    invFun:=fun z => WithLp.toLp 2 ![(if b then -z 0 else z 0),z 1],
    left_inv:=fun z => by cases b <;> ext i <;> fin_cases i <;> simp,
    right_inv:=fun z => by cases b <;> ext i <;> fin_cases i <;> simp,
    map_add':=fun z w => by cases b <;> ext i <;> fin_cases i <;> simp <;> ring,
    map_smul':=fun c z => by cases b <;> ext i <;> fin_cases i <;> simp} :
    Euc 2 ≃ₗ[ℝ] Euc 2).toContinuousLinearEquiv

lemma guideFlip2_invol (b : Bool) (z : Euc 2) : guideFlip2 b (guideFlip2 b z)=z :=
  (guideFlip2 b).symm_apply_apply z

lemma guideFlip2_det (b : Bool) : LinearMap.det (guideFlip2 b).toLinearEquiv.toLinearMap = if b then -1 else 1 := by
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix B,Matrix.det_fin_two]
  cases b <;> simp [B,guideFlip2,LinearMap.toMatrix_apply]

def guideFlip4 (bh bv : Bool) : Euc4 ≃L[ℝ] Euc4 :=
  ({toFun:=fun z => euc2ProdToEuc4 (guideFlip2 bh (euc4ToEuc2Prod z).1,guideFlip2 bv (euc4ToEuc2Prod z).2),
    invFun:=fun z => euc2ProdToEuc4 (guideFlip2 bh (euc4ToEuc2Prod z).1,guideFlip2 bv (euc4ToEuc2Prod z).2),
    left_inv:=fun z => by dsimp only; rw [euc4ToEuc2Prod_euc2ProdToEuc4,guideFlip2_invol,guideFlip2_invol,euc2ProdToEuc4_euc4ToEuc2Prod],
    right_inv:=fun z => by dsimp only; rw [euc4ToEuc2Prod_euc2ProdToEuc4,guideFlip2_invol,guideFlip2_invol,euc2ProdToEuc4_euc4ToEuc2Prod],
    map_add':=fun z w => by cases bh <;> cases bv <;> ext i <;> fin_cases i <;> simp [guideFlip2,euc2ProdToEuc4,euc4ToEuc2Prod] <;> ring,
    map_smul':=fun c z => by cases bh <;> cases bv <;> ext i <;> fin_cases i <;> simp [guideFlip2,euc2ProdToEuc4,euc4ToEuc2Prod]} :
    Euc4 ≃ₗ[ℝ] Euc4).toContinuousLinearEquiv

lemma guideFlip4_norm (bh bv : Bool) (z : Euc4) : ‖guideFlip4 bh bv z‖=‖z‖ := by
  have he : ‖guideFlip4 bh bv z‖^2=‖z‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_four,Fin.sum_univ_four]
    cases bh <;> cases bv <;>
      simp [guideFlip4,guideFlip2,euc2ProdToEuc4,euc4ToEuc2Prod,Real.norm_eq_abs,sq_abs]
  nlinarith [norm_nonneg (guideFlip4 bh bv z),norm_nonneg z]

lemma guideFlip4_axis (bh bv : Bool) (s : ℝ) : guideFlip4 bh bv (step3GuideAxisParam s)=step3GuideAxisParam s := by
  cases bh <;> cases bv <;> ext i <;> fin_cases i <;>
    simp [guideFlip4,guideFlip2,step3GuideAxisParam,euc2ProdToEuc4,euc4ToEuc2Prod]

lemma guideFlip4_plane (bh bv : Bool) (z : Euc4) :
    ((guideFlip4 bh bv z) 0=0 ∧ (guideFlip4 bh bv z) 1=0) ↔ (z 0=0 ∧ z 1=0) := by
  cases bh <;> cases bv <;> simp [guideFlip4,guideFlip2,euc2ProdToEuc4,euc4ToEuc2Prod]

lemma guideFlip4_thickening (bh bv : Bool) (ρ : ℝ) :
    (guideFlip4 bh bv) '' Metric.thickening ρ step3GuideAxis ⊆ Metric.thickening ρ step3GuideAxis := by
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨w,hw,hd⟩ := Metric.mem_thickening_iff.mp hz
  obtain ⟨s,hs,rfl⟩ := hw
  refine Metric.mem_thickening_iff.mpr ⟨step3GuideAxisParam s,⟨s,hs,rfl⟩,?_⟩
  rw [← guideFlip4_axis bh bv s,dist_eq_norm,←map_sub,guideFlip4_norm,←dist_eq_norm]
  exact hd

lemma exists_guideFlip_normalize_two (P₀ P₁ : Euc 2 →L[ℝ] Euc 2)
    (h : 0<LinearMap.det P₀.toLinearMap * LinearMap.det P₁.toLinearMap) :
    ∃ b : Bool, 0<LinearMap.det ((guideFlip2 b).toContinuousLinearMap.comp P₀).toLinearMap ∧
      0<LinearMap.det ((guideFlip2 b).toContinuousLinearMap.comp P₁).toLinearMap := by
  have hdet (b : Bool) (P : Euc 2→L[ℝ]Euc 2) : LinearMap.det ((guideFlip2 b).toContinuousLinearMap.comp P).toLinearMap =
      (if b then -1 else 1) * LinearMap.det P.toLinearMap := by
    change LinearMap.det ((guideFlip2 b).toLinearEquiv.toLinearMap.comp P.toLinearMap)=_
    rw [LinearMap.det_comp,guideFlip2_det]
  rcases mul_pos_iff.mp h with h|h
  · refine ⟨false,?_,?_⟩
    · rw [hdet]; simpa using h.1
    · rw [hdet]; simpa using h.2
  · refine ⟨true,?_,?_⟩ <;> rw [hdet] <;> simp <;> linarith [h.1,h.2]

/-- The final precomposition of the guide chart: the reflections set the
common horizontal and arch signs, while the two swirls align the second
columns of the Schur complements. No radius is required to be uniform
between different guide pairs. -/
theorem exists_step3GuideEndpointNormalForm
    {ρ : ℝ} (hρ : 0<ρ)
    (J₀ J₁ : (Euc 2×Euc 2) →L[ℝ] (Euc 2×Euc 2))
    (P₀ P₁ B₀ B₁ K₀ K₁ Q₀ Q₁ : Euc 2 →L[ℝ] Euc 2)
    (hJ₀ : ∀ w v : Euc 2,J₀ (w,v)=(P₀ w+B₀ v,K₀ (P₀ w+B₀ v)+Q₀ v))
    (hJ₁ : ∀ w v : Euc 2,J₁ (w,v)=(P₁ w+B₁ v,K₁ (P₁ w+B₁ v)+Q₁ v))
    (hP : 0<LinearMap.det P₀.toLinearMap*LinearMap.det P₁.toLinearMap)
    (hQ : 0<LinearMap.det Q₀.toLinearMap*LinearMap.det Q₁.toLinearMap) :
    ∃ (D : Euc4≃ₜEuc4) (ρ' : ℝ) (P'₀ P'₁ K'₀ K'₁ : Euc 2→L[ℝ]Euc 2)
      (Bx₀ Bx₁ Bt₀ Bt₁ : Euc 2) (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ),
      0<ρ' ∧ ContDiff ℝ ∞ D ∧ ContDiff ℝ ∞ D.symm ∧
      D (step3GuideAxisParam (-1))=step3GuideAxisParam (-1) ∧
      D (step3GuideAxisParam 1)=step3GuideAxisParam 1 ∧
      (∀ z, ((D z) 0=0 ∧ (D z) 1=0) ↔ (z 0=0 ∧ z 1=0)) ∧
      D '' Metric.thickening ρ' step3GuideAxis ⊆ Metric.thickening ρ step3GuideAxis ∧
      0<LinearMap.det P'₀.toLinearMap ∧ 0<LinearMap.det P'₁.toLinearMap ∧
      0<a₀ ∧ 0<a₁ ∧ 0<c₀ ∧ 0<c₁ ∧
      (∀ w v : Euc 2,
        let X := P'₀ w+v 0 • Bx₀+v 1 • Bt₀
        fderiv ℝ D.symm (step3GuideAxisParam (-1)) (euc2ProdToEuc4 (J₀ (w,v))) =
          euc2ProdToEuc4 (X,K'₀ X+WithLp.toLp 2 ![a₀*v 0,b₀*v 0+c₀*v 1])) ∧
      (∀ w v : Euc 2,
        let X := P'₁ w+v 0 • Bx₁+v 1 • Bt₁
        fderiv ℝ D.symm (step3GuideAxisParam 1) (euc2ProdToEuc4 (J₁ (w,v))) =
          euc2ProdToEuc4 (X,K'₁ X+WithLp.toLp 2 ![a₁*v 0,b₁*v 0+c₁*v 1])) := by
  obtain ⟨bh,hP₀,hP₁⟩ := exists_guideFlip_normalize_two P₀ P₁ hP
  obtain ⟨bv,hQ₀,hQ₁⟩ := exists_guideFlip_normalize_two Q₀ Q₁ hQ
  let Fh := (guideFlip2 bh).toContinuousLinearMap
  let Fv := (guideFlip2 bv).toContinuousLinearMap
  let R := guideFlip4 bh bv
  let eY : Euc 2 := WithLp.toLp 2 ![(0:ℝ),1]
  let Q'₀ := Fv.comp Q₀
  let Q'₁ := Fv.comp Q₁
  have hne (Q : Euc 2→L[ℝ]Euc 2) (hdet : 0<LinearMap.det Q.toLinearMap) : Q eY≠0 := by
    intro h
    have hu := (det_ne_zero_iff_injective Q).mp hdet.ne' (h.trans Q.map_zero.symm)
    have hu1 := congrArg (fun z : Euc 2 => z 1) hu
    norm_num [eY] at hu1
  obtain ⟨T,θ₀,θ₁,hT,hTi,hT₀,hT₁,hTnormal,⟨ρ',hρ',hTsub⟩,hD₀,hD₁,hA₀,hA₁⟩ :=
    exists_step3GuideEndpointTwist hρ (Q'₀ eY) (Q'₁ eY) (hne Q'₀ hQ₀) (hne Q'₁ hQ₁)
  let D : Euc4≃ₜEuc4 := T.trans R.toHomeomorph
  have hD : ContDiff ℝ ∞ D := R.contDiff.comp hT
  have hDi : ContDiff ℝ ∞ D.symm := hTi.comp R.symm.contDiff
  have hDderiv (s θ : ℝ) (h : ∀ z:Euc4,fderiv ℝ T.symm (step3GuideAxisParam s) z =
      euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,rot2Mat (-θ) (euc4ToEuc2Prod z).2)) (z : Euc4) :
      fderiv ℝ D.symm (step3GuideAxisParam s) z = euc2ProdToEuc4 (Fh (euc4ToEuc2Prod z).1,
        rot2Mat (-θ) (Fv (euc4ToEuc2Prod z).2)) := by
    have hc : R.symm (step3GuideAxisParam s) = step3GuideAxisParam s := guideFlip4_axis bh bv s
    change fderiv ℝ ((T.symm : Euc4→Euc4) ∘ R.symm) (step3GuideAxisParam s) z = _
    have hd := ((hTi.differentiable (by simp) (R.symm (step3GuideAxisParam s))).hasFDerivAt.comp
      (step3GuideAxisParam s) R.symm.hasFDerivAt).fderiv
    rw [hd,ContinuousLinearMap.comp_apply,hc,h]
    change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (Fh (euc4ToEuc2Prod z).1,Fv (euc4ToEuc2Prod z).2))).1,
      rot2Mat (-θ) (euc4ToEuc2Prod (euc2ProdToEuc4 (Fh (euc4ToEuc2Prod z).1,Fv (euc4ToEuc2Prod z).2))).2) = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hAlign₀ : rot2Mat (-θ₀) (Q'₀ eY)=WithLp.toLp 2 ![(0:ℝ),‖Q'₀ eY‖] := by
    rw [hD₀,euc4ToEuc2Prod_euc2ProdToEuc4] at hA₀
    simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).2) hA₀
  have hAlign₁ : rot2Mat (-θ₁) (Q'₁ eY)=WithLp.toLp 2 ![(0:ℝ),‖Q'₁ eY‖] := by
    rw [hD₁,euc4ToEuc2Prod_euc2ProdToEuc4] at hA₁
    simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).2) hA₁
  let O₀ := (step3GuideRot2CLM (-θ₀)).comp Fv
  let O₁ := (step3GuideRot2CLM (-θ₁)).comp Fv
  have hformat
      (J : (Euc 2×Euc 2)→L[ℝ](Euc 2×Euc 2)) (P B K Q : Euc 2→L[ℝ]Euc 2)
      (hJ : ∀ w v,J (w,v)=(P w+B v,K (P w+B v)+Q v))
      (θ : ℝ) (hQ' : 0<LinearMap.det (Fv.comp Q).toLinearMap)
      (hA : rot2Mat (-θ) ((Fv.comp Q) eY)=WithLp.toLp 2 ![(0:ℝ),‖(Fv.comp Q) eY‖]) :
      let O := (step3GuideRot2CLM (-θ)).comp Fv
      ∃ (K' : Euc 2→L[ℝ]Euc 2) (Bx Bt : Euc 2) (a b c : ℝ), 0<a ∧ 0<c ∧
        ∀ w v : Euc 2, let X:= (Fh.comp P) w+v 0 • Bx+v 1 • Bt
        (Fh (J (w,v)).1,O (J (w,v)).2)=(X,K' X+WithLp.toLp 2 ![a*v 0,b*v 0+c*v 1]) := by
    intro O
    let J' := ((Fh.comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))).prod
      (O.comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)))).comp J
    let K' := O.comp (K.comp Fh)
    have hJ' (w v : Euc 2) : J' (w,v)=((Fh.comp P) w+(Fh.comp B) v,
        K' ((Fh.comp P) w+(Fh.comp B) v)+(O.comp Q) v) := by
      change (Fh (J (w,v)).1,O (J (w,v)).2) = _
      rw [hJ]
      simp only [ContinuousLinearMap.comp_apply]
      change (Fh (P w+B v), O (K (P w+B v)+Q v)) =
        (Fh (P w)+Fh (B v),O (K (Fh (Fh (P w)+Fh (B v)))) + O (Q v))
      have hFh (z : Euc 2) : Fh (Fh z)=z := guideFlip2_invol bh z
      rw [← Fh.map_add,hFh,O.map_add]
    obtain ⟨ha,hc,ht⟩ := step3_rotatedSchur_positive (Fv.comp Q) hQ' θ hA
    obtain ⟨Bx,Bt,a,b,c,ha',hc',hh⟩ := step3_endpointSchur_triangular J' (Fh.comp P) (Fh.comp B) K' (O.comp Q) hJ' ha hc ht
    exact ⟨K',Bx,Bt,a,b,c,ha',hc',hh⟩
  obtain ⟨K'₀,Bx₀,Bt₀,a₀,b₀,c₀,ha₀,hc₀,hFmt₀⟩ := hformat J₀ P₀ B₀ K₀ Q₀ hJ₀ θ₀ hQ₀ hAlign₀
  obtain ⟨K'₁,Bx₁,Bt₁,a₁,b₁,c₁,ha₁,hc₁,hFmt₁⟩ := hformat J₁ P₁ B₁ K₁ Q₁ hJ₁ θ₁ hQ₁ hAlign₁
  refine ⟨D,ρ',Fh.comp P₀,Fh.comp P₁,K'₀,K'₁,Bx₀,Bx₁,Bt₀,Bt₁,a₀,a₁,b₀,b₁,c₀,c₁,
    hρ',hD,hDi,?_,?_,?_,?_,hP₀,hP₁,ha₀,ha₁,hc₀,hc₁,?_,?_⟩
  · change R (T (step3GuideAxisParam (-1))) = _; rw [hT₀,guideFlip4_axis]
  · change R (T (step3GuideAxisParam 1)) = _; rw [hT₁,guideFlip4_axis]
  · intro z
    change (R (T z) 0=0 ∧ R (T z) 1=0) ↔ _
    rw [guideFlip4_plane]
    have h0 : T z 0=z 0 := congrArg (fun u:Euc 2 => u 0) (hTnormal z)
    have h1 : T z 1=z 1 := congrArg (fun u:Euc 2 => u 1) (hTnormal z)
    rw [h0,h1]
  · rintro _ ⟨z,hz,rfl⟩; exact guideFlip4_thickening bh bv ρ ⟨T z,hTsub ⟨z,hz,rfl⟩,rfl⟩
  · intro w v
    rw [hDderiv (-1) θ₀ hD₀,euc4ToEuc2Prod_euc2ProdToEuc4]
    exact congrArg euc2ProdToEuc4 (hFmt₀ w v)
  · intro w v
    rw [hDderiv 1 θ₁ hD₁,euc4ToEuc2Prod_euc2ProdToEuc4]
    exact congrArg euc2ProdToEuc4 (hFmt₁ w v)

#print axioms exists_step3GuideEndpointNormalForm
end Poincare4DModern.Outer
