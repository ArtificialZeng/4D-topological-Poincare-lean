import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_WideMeridianExit4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_08_ExteriorAnnulusAssembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ExteriorCollar4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
A smooth regular local exit of the full B framed seam, parameterized
on the annulus used by the literal ChildB assembly interface.
The outer annular boundary is the shell attachment; the inner
boundary is the already certified positive-time wide meridian exit.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private def mer39Scale (a : ℝ) : Euc4 →L[ℝ] Euc4 :=
  euc2ProdToEuc4CLM.comp ((a • euc4FstCLM).prod euc4SndCLM)

private lemma mer39Scale_eq (a : ℝ) (z : Euc4) :
    mer39Scale a z = euc2ProdToEuc4 (a • (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2) := rfl

private lemma mer39Scale_bij {a : ℝ} (ha : a ≠ 0) :
    Function.Bijective (mer39Scale a) := by
  have h1 : ∀ z : Euc4, mer39Scale a⁻¹ (mer39Scale a z) = z := by
    intro z
    rw [mer39Scale_eq,mer39Scale_eq,euc4ToEuc2Prod_euc2ProdToEuc4,smul_smul,
      inv_mul_cancel₀ ha,one_smul,euc2ProdToEuc4_euc4ToEuc2Prod]
  have h2 : ∀ z : Euc4, mer39Scale a (mer39Scale a⁻¹ z) = z := by
    intro z
    rw [mer39Scale_eq,mer39Scale_eq,euc4ToEuc2Prod_euc2ProdToEuc4,smul_smul,
      mul_inv_cancel₀ ha,one_smul,euc2ProdToEuc4_euc4ToEuc2Prod]
  exact ⟨Function.LeftInverse.injective h1,Function.RightInverse.surjective h2⟩

/-- A fixed open neighborhood of the model ChildB annulus. -/
def cdxUltra25_meridianExitAnnulusDom : Set Euc4 :=
  {z | (1/2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ < 2 ∧
    |(euc4ToEuc2Prod z).2 0| < 2 ∧ |(euc4ToEuc2Prod z).2 1| < 2}

/-- Precomposition of the standard exterior B collar with a radial
change carrying the annulus radii [1,3/2] to [1-d,1]. -/
def cdxUltra25_meridianExitAnnulusModel (d : ℝ) : Euc4 → Euc4 :=
  extBasisModel4D true ∘ collarLinMap (3*d) ∘ mer39Scale (2/3)

theorem cdxUltra25_meridianExitAnnulusDom_open : IsOpen cdxUltra25_meridianExitAnnulusDom := by
  have h (i : Fin 2) : Continuous (fun z : Euc4 => (euc4ToEuc2Prod z).2 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp euc4SndCLM.continuous
  exact (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
    ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      ((isOpen_lt (h 0).abs continuous_const).inter (isOpen_lt (h 1).abs continuous_const)))

theorem cdxUltra25_annulus_sub_exitDom : cdx25B_annulus ⊆ cdxUltra25_meridianExitAnnulusDom := by
  intro z hz
  have h (i : Fin 2) : |(euc4ToEuc2Prod z).2 i| ≤ 1 :=
    (by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (euc4ToEuc2Prod z).2 i) :
      |(euc4ToEuc2Prod z).2 i| ≤ ‖(euc4ToEuc2Prod z).2‖).trans hz.2.2
  exact ⟨by linarith [hz.1],by linarith [hz.2.1], (h 0).trans_lt (by norm_num),
    (h 1).trans_lt (by norm_num)⟩

private lemma mer39NormScale (z : Euc4) :
    ‖(euc4ToEuc2Prod (mer39Scale (2/3) z)).1‖ =
      2/3 * ‖(euc4ToEuc2Prod z).1‖ := by
  rw [mer39Scale_eq,euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3)]

private lemma mer39PreData {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/16)
    {z : Euc4} (hz : z ∈ cdxUltra25_meridianExitAnnulusDom) :
    let w := mer39Scale (2/3) z
    let v := collarLinMap (3*d) w
    0 < ‖(euc4ToEuc2Prod w).1‖ ∧
    0 < 1-(3*d)*(1-‖(euc4ToEuc2Prod w).1‖) ∧
    v ∈ extBasisDom ∧
    ‖(euc4ToEuc2Prod v).1‖ = 1+d*(2*‖(euc4ToEuc2Prod z).1‖-3) ∧
    3/4 < ‖(euc4ToEuc2Prod v).1‖ := by
  intro w v
  have hnorm := mer39NormScale z
  change ‖(euc4ToEuc2Prod w).1‖ = _ at hnorm
  have hzlo := hz.1
  have hzhi := hz.2.1
  have hp : 0 < ‖(euc4ToEuc2Prod w).1‖ := by rw [hnorm]; linarith
  have hcoef : 3/4 < 1-(3*d)*(1-‖(euc4ToEuc2Prod w).1‖) := by
    rw [hnorm]
    nlinarith [mul_nonneg hd (show 0 ≤ ‖(euc4ToEuc2Prod z).1‖-1/2 by linarith)]
  have hcoef' : 1-(3*d)*(1-‖(euc4ToEuc2Prod w).1‖) < 3/2 := by
    rw [hnorm]
    nlinarith [mul_nonneg hd (show 0 ≤ 2-‖(euc4ToEuc2Prod z).1‖ by linarith)]
  have hvnorm := collarLinMap_norm_fst hp (show 0 < 1-(3*d)*(1-‖(euc4ToEuc2Prod w).1‖) by linarith)
  change ‖(euc4ToEuc2Prod v).1‖ = _ at hvnorm
  have hvsnd : (euc4ToEuc2Prod v).2 = (euc4ToEuc2Prod z).2 := by
    dsimp only [v,w]
    rw [collarLinMap_snd,mer39Scale_eq,euc4ToEuc2Prod_euc2ProdToEuc4]
  refine ⟨hp,by linarith,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · rw [hvnorm]; linarith
  · rw [hvnorm]; exact hcoef'
  · rw [hvsnd]; exact hz.2.2.1
  · rw [hvsnd]; exact hz.2.2.2
  · rw [hvnorm,hnorm]; ring
  · rw [hvnorm]; exact hcoef

/-- Smooth, regular, injective model exit on an open four-dimensional
domain. This upgrades a continuous collar to the actual regular
annulus chart format. -/
theorem cdxUltra25_meridianExitAnnulus_regular {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/16) :
    let U := cdxUltra25_meridianExitAnnulusDom
    let L := cdxUltra25_meridianExitAnnulusModel d
    ContDiffOn ℝ ∞ L U ∧ (∀ z ∈ U, Function.Bijective (fderiv ℝ L z)) ∧
    Set.InjOn L U ∧ Set.MapsTo L U swarmParTorusOpenDom ∧
    (∀ z ∈ U, ‖torusThickInvV (L z)‖ =
      1+d*(3-2*‖(euc4ToEuc2Prod z).1‖)) := by
  intro U L
  let B := mer39Scale (2/3)
  let T := collarLinMap (3*d) ∘ B
  have hData (z : Euc4) (hz : z ∈ U) := mer39PreData hd.le hd' hz
  have hBcd : ContDiff ℝ ∞ B := B.contDiff
  have hTcd : ContDiffOn ℝ ∞ T U :=
    (collarLinMap_contDiffOn (3*d)).comp hBcd.contDiffOn (fun z hz => (hData z hz).1)
  have hTdom : MapsTo T U extBasisDom := fun z hz => (hData z hz).2.2.1
  have hLcd : ContDiffOn ℝ ∞ L U :=
    (contDiffOn_extBasisModel4D true).comp hTcd hTdom
  refine ⟨hLcd,?_,?_,?_,?_⟩
  · intro z hz
    have hLd := ((contDiffOn_extBasisModel4D true).contDiffAt
      (isOpen_extBasisDom.mem_nhds (hTdom hz))).differentiableAt (by simp)
    have hTd := (hTcd.contDiffAt (cdxUltra25_meridianExitAnnulusDom_open.mem_nhds hz)).differentiableAt (by simp)
    have hC := ((collarLinMap_contDiffOn (3*d)).contDiffAt
      ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds (hData z hz).1)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ (extBasisModel4D true ∘ T) z)
    rw [fderiv_comp z hLd hTd]
    have hTbij : Function.Bijective (fderiv ℝ T z) := by
      unfold T
      rw [fderiv_comp z hC B.differentiableAt,B.fderiv]
      exact (collarLinMap_bijective_fderiv (by positivity : 0 < 3*d)
        (hData z hz).1 (hData z hz).2.1).comp (mer39Scale_bij (by norm_num : (2/3:ℝ) ≠ 0))
    exact (extBasisModel4D_bijective_fderiv true (hTdom hz)).comp hTbij
  · intro z hz w hw hEq
    have hEqT := extBasisModel4D_injOn true (hTdom hz) (hTdom hw) hEq
    have hEqB := congrArg (collarLinMap (3*d)⁻¹) hEqT
    change collarLinMap (3*d)⁻¹ (collarLinMap (3*d) (B z)) =
      collarLinMap (3*d)⁻¹ (collarLinMap (3*d) (B w)) at hEqB
    rw [collarLinMap_leftInv (by positivity : 0 < 3*d) (hData z hz).1 (hData z hz).2.1,
      collarLinMap_leftInv (by positivity : 0 < 3*d) (hData w hw).1 (hData w hw).2.1] at hEqB
    exact (mer39Scale_bij (by norm_num : (2/3:ℝ) ≠ 0)).1 hEqB
  · intro z hz
    have h := extBasisModel4D_torusInv true (hTdom hz)
    have hn : ‖torusThickInvV (L z)‖ < 5/4 := by
      change ‖torusThickInvV (extBasisModel4D true (T z))‖ < 5/4
      rw [h.2.2.2.2]
      have hlow : (3/4 : ℝ) < ‖(euc4ToEuc2Prod (T z)).1‖ := (hData z hz).2.2.2.2
      linarith
    refine ⟨h.1,?_⟩
    have hv (i : Fin 2) : |torusThickInvV (L z) i| ≤ ‖torusThickInvV (L z)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (torusThickInvV (L z)) i
    exact ⟨(hv 0).trans_lt hn,(hv 1).trans_lt hn⟩
  · intro z hz
    change ‖torusThickInvV (extBasisModel4D true (T z))‖ = _
    have hnorm : ‖(euc4ToEuc2Prod (T z)).1‖ = 1+d*(2*‖(euc4ToEuc2Prod z).1‖-3) :=
      (hData z hz).2.2.2.1
    rw [(extBasisModel4D_torusInv true (hTdom hz)).2.2.2.2,hnorm]
    ring

private lemma mer39PreApply (d R : ℝ) (hR : 0 < R)
    (u w : Euc 2) (hu : ‖u‖ = 1) :
    (collarLinMap (3*d) ∘ mer39Scale (2/3)) (euc2ProdToEuc4 (R • u,w)) =
      euc2ProdToEuc4 ((1+d*(2*R-3)) • u,w) := by
  simp only [Function.comp_apply]
  rw [mer39Scale_eq,euc4ToEuc2Prod_euc2ProdToEuc4,smul_smul]
  unfold collarLinMap
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  dsimp only [Prod.fst,Prod.snd]
  rw [norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2/3*R),hu,mul_one,smul_smul]
  congr 1
  · congr 1
    field_simp [hR.ne']
    ring

/-- Exact outer boundary: literal model B attaching map, no rotation
or normal thinning of either framing coordinate. -/
theorem cdxUltra25_meridianExitAnnulus_outer (d : ℝ) (q : attachingRegion) :
    cdxUltra25_meridianExitAnnulusModel d
      (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) = torusBasisBMap q := by
  unfold cdxUltra25_meridianExitAnnulusModel
  change extBasisModel4D true ((collarLinMap (3*d) ∘ mer39Scale (2/3))
    (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1))) = _
  rw [mer39PreApply d (3/2) (by norm_num) _ _ (mem_sphere_zero_iff_norm.mp q.2)]
  rw [show (1:ℝ)+d*(2*(3/2)-3)=1 by ring,one_smul]
  exact extBasisModel4D_seam true q

/-- Exact inner boundary: the full framed radial exit at positive
time one, rather than just its central circle. -/
theorem cdxUltra25_meridianExitAnnulus_inner {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/16)
    (q : attachingRegion) :
    cdxUltra25_meridianExitAnnulusModel d (handleToEuc4 q.1) =
      cdxUltra25_wideExitRawFramed d (1,q) := by
  have hu := mem_sphere_zero_iff_norm.mp q.2
  unfold cdxUltra25_meridianExitAnnulusModel handleToEuc4
  change extBasisModel4D true ((collarLinMap (3*d) ∘ mer39Scale (2/3))
    (euc2ProdToEuc4 (q.1.1.1,q.1.2.1))) = _
  rw [← one_smul ℝ q.1.1.1,mer39PreApply d 1 zero_lt_one _ _ hu]
  rw [show (1:ℝ)+d*(2*1-3)=1-d by ring]
  unfold extBasisModel4D cdxUltra25_wideExitRawFramed
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hOne : ((1 : unitInterval) : ℝ) = 1 := rfl
  dsimp only [Prod.fst,Prod.snd]
  simp only [↓reduceIte,hOne,one_mul]
  let u := q.1.1.1
  let w := q.1.2.1
  change torusThickMap (rotAngle2D (w 0/8) torusAntiE0)
    (‖(1-d) • u‖⁻¹ • ((1-d) • u))
    ((2-‖(1-d) • u‖) • rotAngle2D (w 1/8) torusAntiE0) =
    torusThickMap (rotAngle2D ((1/8:ℝ)*w 0) torusAntiE0) u
      ((1+d) • rotAngle2D ((1/8:ℝ)*w 1) torusAntiE0)
  have hnorm : ‖(1-d) • u‖ = 1-d := by
    rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ 1-d),show ‖u‖ = 1 from hu,mul_one]
  rw [hnorm,smul_smul,inv_mul_cancel₀ (by linarith : 1-d ≠ 0),one_smul,
    show 2-(1-d)=1+d by ring]
  congr 1 <;> congr 1 <;> ring

/-- Every open-annular point is strictly outside the entire closed
shell model. -/
theorem cdxUltra25_meridianExitAnnulus_open_disj_shell {d : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1/16) :
    Disjoint (cdxUltra25_meridianExitAnnulusModel d '' cdx25B_openAnnulus) swarmFullThickTorus4D := by
  obtain ⟨_,_,_,_,hrad⟩ := cdxUltra25_meridianExitAnnulus_regular hd hd'
  rw [Set.disjoint_left]
  rintro z ⟨w,hw,rfl⟩ ⟨θ,φ,v,hθ,hφ,hv,hEq⟩
  have hu : w ∈ cdxUltra25_meridianExitAnnulusDom :=
    cdxUltra25_annulus_sub_exitDom ⟨hw.1,hw.2.1.le,hw.2.2⟩
  have hinv := (torusThickInv_leftInverse hθ hφ hv).2.2
  have hr := hrad w hu
  rw [hEq,hinv] at hr
  nlinarith [mul_pos hd (show 0 < 3-2*‖(euc4ToEuc2Prod w).1‖ by linarith [hw.2.1])]

#print axioms cdxUltra25_meridianExitAnnulusDom_open
#print axioms cdxUltra25_annulus_sub_exitDom
#print axioms cdxUltra25_meridianExitAnnulus_regular
#print axioms cdxUltra25_meridianExitAnnulus_outer
#print axioms cdxUltra25_meridianExitAnnulus_inner
#print axioms cdxUltra25_meridianExitAnnulus_open_disj_shell
end Poincare4DModern.Core
