import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_19_SmoothRetainedStrip4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_08_ExteriorAnnulusAssembly4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A full-dimensional annulus coordinate exchange: polar radius becomes
the longitudinal base coordinate, while the second framing coordinate
becomes the normal radius. No degeneracy of the circle direction occurs. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private lemma cdx25B_fst_prod (u v : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (u,v)) = u := by
  ext i; fin_cases i <;> rfl

private lemma cdx25B_snd_prod (u v : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (u,v)) = v := by
  ext i; fin_cases i <;> rfl

def cdx25B_baseAnnulusCoord (Ψ : SmoothEucDiffeo 2) (y d R e : ℝ) (z : Euc4) : Euc4 :=
  let u := euc4FstCLM z
  let w := euc4SndCLM z
  euc2ProdToEuc4 (Ψ.toEquiv (WithLp.toLp 2 ![‖u‖-5/4, y+d*w 0]),
    ((R+e*w 1)/‖u‖) • u)

def cdx25B_baseAnnulusInv (Ψ : SmoothEucDiffeo 2) (y d R e : ℝ) (z : Euc4) : Euc4 :=
  let p := Ψ.toEquiv.symm (euc4FstCLM z)
  let v := euc4SndCLM z
  euc2ProdToEuc4 (((p 0+5/4)/‖v‖) • v,
    WithLp.toLp 2 ![(p 1-y)/d, (‖v‖-R)/e])

def cdx25B_baseAnnulusDom (R e : ℝ) : Set Euc4 :=
  {z | euc4FstCLM z ≠ 0 ∧ 0 < R+e*(euc4SndCLM z) 1}

lemma cdx25B_baseAnnulusDom_open (R e : ℝ) : IsOpen (cdx25B_baseAnnulusDom R e) := by
  exact (isOpen_ne.preimage euc4FstCLM.continuous).inter
    (isOpen_lt continuous_const
      (continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4SndCLM.continuous))))

lemma cdx25B_baseAnnulus_norm (Ψ : SmoothEucDiffeo 2) (y d R e : ℝ)
    {z : Euc4} (hz : z ∈ cdx25B_baseAnnulusDom R e) :
    ‖euc4SndCLM (cdx25B_baseAnnulusCoord Ψ y d R e z)‖ =
      R+e*(euc4SndCLM z) 1 := by
  dsimp [cdx25B_baseAnnulusDom] at hz
  rw [cdx25B_baseAnnulusCoord,cdx25B_snd_prod,norm_smul,
    Real.norm_of_nonneg (div_nonneg hz.2.le (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz.1)]

lemma cdx25B_baseAnnulus_left_inv (Ψ : SmoothEucDiffeo 2) (y : ℝ) {d R e : ℝ}
    (hd : d ≠ 0) (he : e ≠ 0) {z : Euc4} (hz : z ∈ cdx25B_baseAnnulusDom R e) :
    cdx25B_baseAnnulusInv Ψ y d R e (cdx25B_baseAnnulusCoord Ψ y d R e z) = z := by
  have hnorm := cdx25B_baseAnnulus_norm Ψ y d R e hz
  have hu : ‖euc4FstCLM z‖ ≠ 0 := norm_ne_zero_iff.mpr hz.1
  have hr : R+e*(euc4SndCLM z) 1 ≠ 0 := ne_of_gt hz.2
  unfold cdx25B_baseAnnulusInv
  dsimp only
  rw [hnorm]
  unfold cdx25B_baseAnnulusCoord
  simp only [cdx25B_fst_prod,cdx25B_snd_prod,Equiv.symm_apply_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,WithLp.ofLp_toLp]
  have h1 : ‖euc4FstCLM z‖ - 5/4 + 5/4 = ‖euc4FstCLM z‖ := by ring
  have h2 : ((y+d*(euc4SndCLM z) 0)-y)/d = (euc4SndCLM z) 0 := by field_simp; ring
  have h3 : ((R+e*(euc4SndCLM z) 1)-R)/e = (euc4SndCLM z) 1 := by field_simp; ring
  rw [h1,h2,h3,smul_smul]
  have h4 : ‖euc4FstCLM z‖ / (R+e*(euc4SndCLM z) 1) *
      ((R+e*(euc4SndCLM z) 1)/‖euc4FstCLM z‖) = 1 := by field_simp
  rw [h4,one_smul]
  have hw : (WithLp.toLp 2 ![(euc4SndCLM z) 0,(euc4SndCLM z) 1] : Euc 2) =
      euc4SndCLM z := by ext i; fin_cases i <;> rfl
  rw [hw]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma cdx25B_baseAnnulus_contDiffOn (Ψ : SmoothEucDiffeo 2) (y d R e : ℝ) :
    ContDiffOn ℝ ∞ (cdx25B_baseAnnulusCoord Ψ y d R e) (cdx25B_baseAnnulusDom R e) := by
  let U := cdx25B_baseAnnulusDom R e
  have hnorm : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖) U := fun z hz =>
    ((contDiffAt_norm ℝ hz.1).comp z euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
  have hw (i : Fin 2) : ContDiff ℝ ∞ (fun z : Euc4 => (euc4SndCLM z) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp euc4SndCLM.contDiff
  have hpair : ContDiffOn ℝ ∞ (fun z : Euc4 => (WithLp.toLp 2
      ![‖euc4FstCLM z‖-5/4, y+d*(euc4SndCLM z) 0] : Euc 2)) U := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun i => ?_)
    fin_cases i
    · exact hnorm.sub contDiffOn_const
    · exact (contDiff_const.add (contDiff_const.mul (hw 0))).contDiffOn
  have hr : ContDiffOn ℝ ∞ (fun z : Euc4 => (R+e*(euc4SndCLM z) 1)/‖euc4FstCLM z‖) U :=
    (contDiff_const.add (contDiff_const.mul (hw 1))).contDiffOn.div hnorm
      (fun z hz => norm_ne_zero_iff.mpr hz.1)
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    ((Ψ.contDiff_toFun.comp_contDiffOn hpair).prodMk
      (hr.smul euc4FstCLM.contDiff.contDiffOn))

lemma cdx25B_baseAnnulusInv_contDiffOn (Ψ : SmoothEucDiffeo 2) (y d R e : ℝ) :
    ContDiffOn ℝ ∞ (cdx25B_baseAnnulusInv Ψ y d R e) {z : Euc4 | euc4SndCLM z ≠ 0} := by
  let V := {z : Euc4 | euc4SndCLM z ≠ 0}
  have hnorm : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4SndCLM z‖) V := fun z hz =>
    ((contDiffAt_norm ℝ hz).comp z euc4SndCLM.contDiff.contDiffAt).contDiffWithinAt
  have hp (i : Fin 2) : ContDiff ℝ ∞ (fun z : Euc4 => (Ψ.toEquiv.symm (euc4FstCLM z)) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      (Ψ.contDiff_invFun.comp euc4FstCLM.contDiff)
  have hpair : ContDiffOn ℝ ∞ (fun z : Euc4 => (WithLp.toLp 2
    ![((Ψ.toEquiv.symm (euc4FstCLM z)) 1-y)/d,(‖euc4SndCLM z‖-R)/e] : Euc 2)) V := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun i => ?_)
    fin_cases i
    · exact ((hp 1).contDiffOn.sub contDiffOn_const).div_const d
    · exact (hnorm.sub contDiffOn_const).div_const e
  have hr : ContDiffOn ℝ ∞ (fun z : Euc4 =>
    ((Ψ.toEquiv.symm (euc4FstCLM z)) 0+5/4)/‖euc4SndCLM z‖) V :=
    ((hp 0).contDiffOn.add contDiffOn_const).div hnorm (fun z hz => norm_ne_zero_iff.mpr hz)
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    ((hr.smul euc4SndCLM.contDiff.contDiffOn).prodMk hpair)

set_option maxHeartbeats 800000 in
theorem cdx25B_baseAnnulus_regular (Ψ : SmoothEucDiffeo 2) (y : ℝ) {d R e : ℝ}
    (hd : d ≠ 0) (he : e ≠ 0) :
    Set.InjOn (cdx25B_baseAnnulusCoord Ψ y d R e) (cdx25B_baseAnnulusDom R e) ∧
    (∀ z ∈ cdx25B_baseAnnulusDom R e,
      Function.Bijective (fderiv ℝ (cdx25B_baseAnnulusCoord Ψ y d R e) z)) := by
  let F := cdx25B_baseAnnulusCoord Ψ y d R e
  let I := cdx25B_baseAnnulusInv Ψ y d R e
  let U := cdx25B_baseAnnulusDom R e
  let V := {z : Euc4 | euc4SndCLM z ≠ 0}
  have hU := cdx25B_baseAnnulusDom_open R e
  have hV : IsOpen V := isOpen_ne.preimage euc4SndCLM.continuous
  have hleft : ∀ z ∈ U, I (F z) = z := fun z hz => cdx25B_baseAnnulus_left_inv Ψ y hd he hz
  refine ⟨fun a ha b hb eq => (hleft a ha).symm.trans ((congrArg I eq).trans (hleft b hb)),?_⟩
  intro z hz
  have hzV : F z ∈ V := norm_ne_zero_iff.mp
    (by rw [cdx25B_baseAnnulus_norm Ψ y d R e hz]; exact ne_of_gt hz.2)
  have hF := ((cdx25B_baseAnnulus_contDiffOn Ψ y d R e).contDiffAt
    (hU.mem_nhds hz)).differentiableAt (by simp)
  have hI := ((cdx25B_baseAnnulusInv_contDiffOn Ψ y d R e).contDiffAt
    (hV.mem_nhds hzV)).differentiableAt (by simp)
  have hev : I ∘ F =ᶠ[𝓝 z] id :=
    Filter.eventually_of_mem (hU.mem_nhds hz) hleft
  have hcomp : (fderiv ℝ I (F z)).comp (fderiv ℝ F z) = ContinuousLinearMap.id ℝ Euc4 :=
    ((hI.hasFDerivAt.comp z hF.hasFDerivAt).congr_of_eventuallyEq hev.symm).fderiv.symm.trans
      (hasFDerivAt_id z).fderiv
  have hinj : Function.Injective (fderiv ℝ F z) := by
    intro a b hab
    have h1 := congrArg (fun A : Euc4 →L[ℝ] Euc4 => A a) hcomp
    have h2 := congrArg (fun A : Euc4 →L[ℝ] Euc4 => A b) hcomp
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1,← h2,hab]
  exact ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

#print axioms cdx25B_baseAnnulus_norm
#print axioms cdx25B_baseAnnulus_left_inv
#print axioms cdx25B_baseAnnulus_contDiffOn
#print axioms cdx25B_baseAnnulusInv_contDiffOn
#print axioms cdx25B_baseAnnulus_regular
end Poincare4DModern.Core
