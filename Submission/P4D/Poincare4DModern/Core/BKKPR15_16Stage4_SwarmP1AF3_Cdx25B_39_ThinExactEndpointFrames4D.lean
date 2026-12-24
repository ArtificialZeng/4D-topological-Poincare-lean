import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_38_ConcreteBaseSegment4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4V3NormalReparam4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Uniformly narrow a genuine thickened annulus so that both complete
framing disks, not merely the central circles, lie in the prescribed
endpoint coordinate germs. All original geometric avoidance and budgets
then persist by image containment. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

def cdx25B_annulusThin (s : ℝ) (hs : 0 < s) : SmoothEucDiffeo 4 :=
  SmoothEucDiffeo.v3NormalLift (swarmNormalScale2D s hs)

lemma cdx25B_annulusThin_apply (s : ℝ) (hs : 0 < s) (u w : Euc 2) :
    (cdx25B_annulusThin s hs).toEquiv (euc2ProdToEuc4 (u,w)) =
      euc2ProdToEuc4 (u,s • w) := by
  change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (u,w))).1,
    s • (euc4ToEuc2Prod (euc2ProdToEuc4 (u,w))).2) = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

lemma cdx25B_annulusThin_mapsTo {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    MapsTo (cdx25B_annulusThin s hs).toEquiv cdx25B_annulus cdx25B_annulus := by
  intro z hz
  change euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,s • (euc4ToEuc2Prod z).2) ∈ cdx25B_annulus
  unfold cdx25B_annulus
  simp only [mem_ofPred_eq,euc4ToEuc2Prod_euc2ProdToEuc4]
  refine ⟨hz.1,hz.2.1,?_⟩
  rw [norm_smul,Real.norm_of_nonneg hs.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans hz.2.2

lemma cdx25B_baseAnnulus_exact_frame
    (Ψ : SmoothEucDiffeo 2) (y d R w : ℝ) {s : ℝ} (hs : 0 < s)
    (q : attachingRegion) :
    cdx25B_baseAnnulusCoord Ψ y d R w
      (euc2ProdToEuc4 (s • q.1.1.1,q.1.2.1)) =
      euc2ProdToEuc4
        (Ψ.toEquiv (WithLp.toLp 2 ![s-5/4,y+d*(q.1.2 : Euc 2) 0]),
          (R+w*(q.1.2 : Euc 2) 1) • q.1.1.1) := by
  have hnorm : ‖s • (q.1.1 : Euc 2)‖ = s := by
    rw [norm_smul,Real.norm_of_nonneg hs.le,mem_sphere_zero_iff_norm.mp q.2,mul_one]
  unfold cdx25B_baseAnnulusCoord
  change euc2ProdToEuc4 (Ψ.toEquiv (WithLp.toLp 2
    ![‖(euc4ToEuc2Prod (euc2ProdToEuc4 (s • q.1.1.1,q.1.2.1))).1‖-5/4,
      y+d*(euc4ToEuc2Prod (euc2ProdToEuc4 (s • q.1.1.1,q.1.2.1))).2 0]),
    ((R+w*(euc4ToEuc2Prod (euc2ProdToEuc4 (s • q.1.1.1,q.1.2.1))).2 1)/
      ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (s • q.1.1.1,q.1.2.1))).1‖) •
        (euc4ToEuc2Prod (euc2ProdToEuc4 (s • q.1.1.1,q.1.2.1))).1) = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  simp only [hnorm,smul_smul]
  rw [div_mul_cancel₀ _ hs.ne']

section
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

set_option maxHeartbeats 1100000 in
theorem cdx25B_thin_regular_annulus
    {U : Set Euc4} {F : Euc4 → M}
    (hU : IsOpen U) (hAnn : cdx25B_annulus ⊆ U)
    (hcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U)
    (hbij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hinj : Set.InjOn F cdx25B_annulus)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    let T := cdx25B_annulusThin s hs
    let V := T.toEquiv ⁻¹' U
    IsOpen V ∧ cdx25B_annulus ⊆ V ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (F ∘ T.toEquiv) V ∧
      (∀ z ∈ V, Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((F ∘ T.toEquiv) z) ∘ (F ∘ T.toEquiv)) z)) ∧
      Set.InjOn (F ∘ T.toEquiv) cdx25B_annulus ∧
      (F ∘ T.toEquiv) '' cdx25B_annulus ⊆ F '' cdx25B_annulus := by
  intro T V
  have hm := cdx25B_annulusThin_mapsTo hs hs1
  have hV : IsOpen V := hU.preimage T.contDiff_toFun.continuous
  refine ⟨hV,fun _ hz => hAnn (hm hz),
    hcd.comp T.contDiff_toFun.contMDiff.contMDiffOn (fun _ hz => hz),?_,?_,?_⟩
  · intro z hz
    let c := chartAt Euc4 (F (T.toEquiv z))
    have hDc : DifferentiableAt ℝ (c ∘ F) (T.toEquiv z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (hcd.contMDiffAt (hU.mem_nhds hz)))).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((c ∘ F) ∘ T.toEquiv) z)
    rw [fderiv_comp _ hDc (T.contDiff_toFun.differentiable (by simp) _)]
    exact (hbij _ hz).comp (T.bijective_fderiv z)
  · intro z hz w hw he
    exact T.toEquiv.injective (hinj (hm hz) (hm hw) he)
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨T.toEquiv z,hm hz,rfl⟩

end

section
variable {M : Type}

set_option maxHeartbeats 1100000 in
/-- With a uniform positive normal thinning, the full source and target
framed circles have exact formulas in their original coordinate germs.
The parameter choice is independent of the angular variable. -/
theorem cdx25B_thin_into_endpoint_germs
    (B : Euc4 → M) (H H_A H_B : SmoothEucDiffeo 4)
    (Ψ : SmoothEucDiffeo 2) (y d R w : ℝ)
    {a b : Euc 2} {δA δB : ℝ} (hδA : 0 < δA) (hδB : 0 < δB)
    (ha : Ψ.toEquiv (WithLp.toLp 2 ![-(1/4 : ℝ),y]) = a)
    (hb : Ψ.toEquiv (WithLp.toLp 2 ![(1/4 : ℝ),y]) = b)
    (hA : ∀ u v : Euc 2, u ∈ Metric.ball a δA →
      H.toEquiv (euc2ProdToEuc4 (u,v)) = H_A.toEquiv (euc2ProdToEuc4 (u,v)))
    (hB : ∀ u v : Euc 2, u ∈ Metric.ball b δB →
      H.toEquiv (euc2ProdToEuc4 (u,v)) = H_B.toEquiv (euc2ProdToEuc4 (u,v)))
    {F : Euc4 → M}
    (hF : ∀ z : Euc4, F z = B (H.toEquiv (cdx25B_baseAnnulusCoord Ψ y d R w z))) :
    ∃ (s : ℝ) (hs : 0 < s), s ≤ 1 ∧
      let F' := F ∘ (cdx25B_annulusThin s hs).toEquiv
      (F' '' cdx25B_annulus ⊆ F '' cdx25B_annulus) ∧
      (∀ q : attachingRegion, F' (handleToEuc4 q.1) =
        B (H_A.toEquiv (euc2ProdToEuc4
          (Ψ.toEquiv (WithLp.toLp 2 ![-(1/4 : ℝ),y+d*s*(q.1.2 : Euc 2) 0]),
           (R+w*s*(q.1.2 : Euc 2) 1) • q.1.1.1)))) ∧
      (∀ q : attachingRegion, F' (euc2ProdToEuc4 ((3/2 : ℝ) • q.1.1.1,q.1.2.1)) =
        B (H_B.toEquiv (euc2ProdToEuc4
          (Ψ.toEquiv (WithLp.toLp 2 ![(1/4 : ℝ),y+d*s*(q.1.2 : Euc 2) 0]),
           (R+w*s*(q.1.2 : Euc 2) 1) • q.1.1.1)))) := by
  let f (x t : ℝ) : Euc 2 := Ψ.toEquiv (WithLp.toLp 2 ![x,y+d*t])
  have hf (x : ℝ) : Continuous (f x) := by
    apply Ψ.contDiff_toFun.continuous.comp
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_const.add (continuous_const.mul continuous_id)
  have hfa : f (-(1/4)) 0 = a := by simpa only [f,mul_zero,add_zero] using ha
  have hfb : f (1/4) 0 = b := by simpa only [f,mul_zero,add_zero] using hb
  obtain ⟨rA,hrA,hrAsub⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.preimage (hf (-(1/4)))) 0
    (show f (-(1/4)) 0 ∈ Metric.ball a δA by rw [hfa]; exact mem_ball_self hδA)
  obtain ⟨rB,hrB,hrBsub⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.preimage (hf (1/4))) 0
    (show f (1/4) 0 ∈ Metric.ball b δB by rw [hfb]; exact mem_ball_self hδB)
  let s := min (1/2) (min (rA/2) (rB/2))
  have hs : 0 < s := lt_min (by norm_num) (lt_min (half_pos hrA) (half_pos hrB))
  have hs1 : s ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hsA : s < rA := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hrA))
  have hsB : s < rB := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hrB))
  have hq (q : attachingRegion) : |s*(q.1.2 : Euc 2) 0| ≤ s := by
    rw [abs_mul,abs_of_pos hs]
    exact mul_le_of_le_one_right hs.le
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q.1.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp q.1.2.2))
  have hroomA (q : attachingRegion) :
      Ψ.toEquiv (WithLp.toLp 2 ![-(1/4 : ℝ),y+d*s*(q.1.2 : Euc 2) 0]) ∈ Metric.ball a δA := by
    have hm : s*(q.1.2 : Euc 2) 0 ∈ Metric.ball (0 : ℝ) rA :=
      mem_ball_zero_iff.mpr (by simpa only [Real.norm_eq_abs] using (hq q).trans_lt hsA)
    have hh : f (-(1/4)) (s*(q.1.2 : Euc 2) 0) ∈ Metric.ball a δA := hrAsub hm
    simpa [f,mul_assoc] using hh
  have hroomB (q : attachingRegion) :
      Ψ.toEquiv (WithLp.toLp 2 ![(1/4 : ℝ),y+d*s*(q.1.2 : Euc 2) 0]) ∈ Metric.ball b δB := by
    have hm : s*(q.1.2 : Euc 2) 0 ∈ Metric.ball (0 : ℝ) rB :=
      mem_ball_zero_iff.mpr (by simpa only [Real.norm_eq_abs] using (hq q).trans_lt hsB)
    have hh : f (1/4) (s*(q.1.2 : Euc 2) 0) ∈ Metric.ball b δB := hrBsub hm
    simpa [f,mul_assoc] using hh
  have hcoord (u v : Euc 2) :
      cdx25B_baseAnnulusCoord Ψ y d R w (euc2ProdToEuc4 (u,s • v)) =
      cdx25B_baseAnnulusCoord Ψ y (d*s) R (w*s) (euc2ProdToEuc4 (u,v)) := by
    unfold cdx25B_baseAnnulusCoord
    change euc2ProdToEuc4
      (Ψ.toEquiv (WithLp.toLp 2 ![‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u,s • v))).1‖-5/4,
        y+d*(euc4ToEuc2Prod (euc2ProdToEuc4 (u,s • v))).2 0]),
        ((R+w*(euc4ToEuc2Prod (euc2ProdToEuc4 (u,s • v))).2 1)/
          ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u,s • v))).1‖) •
            (euc4ToEuc2Prod (euc2ProdToEuc4 (u,s • v))).1) = _
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
    have he0 : (s • v) 0 = s*(v 0) := rfl
    have he1 : (s • v) 1 = s*(v 1) := rfl
    have hfst : euc4FstCLM (euc2ProdToEuc4 (u,v)) = u := by ext i; fin_cases i <;> rfl
    have hsnd : euc4SndCLM (euc2ProdToEuc4 (u,v)) = v := by ext i; fin_cases i <;> rfl
    rw [hfst,hsnd]
    rw [he0,he1,← mul_assoc d s,← mul_assoc w s]
  refine ⟨s,hs,hs1,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,cdx25B_annulusThin_mapsTo hs hs1 hz,rfl⟩
  · intro q
    change F ((cdx25B_annulusThin s hs).toEquiv (euc2ProdToEuc4 (q.1.1.1,q.1.2.1))) = _
    rw [cdx25B_annulusThin_apply,hF,hcoord]
    have he := cdx25B_baseAnnulus_exact_frame Ψ y (d*s) R (w*s)
      (show (0:ℝ)<1 by norm_num) q
    rw [one_smul,show (1:ℝ)-5/4 = -(1/4) by norm_num] at he
    rw [he,hA _ _ (hroomA q)]
  · intro q
    change F ((cdx25B_annulusThin s hs).toEquiv (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1))) = _
    rw [cdx25B_annulusThin_apply,hF,hcoord,
      cdx25B_baseAnnulus_exact_frame Ψ y (d*s) R (w*s) (show (0:ℝ)<3/2 by norm_num) q,
      show (3/2:ℝ)-5/4=1/4 by norm_num,hB _ _ (hroomB q)]
end

#print axioms cdx25B_annulusThin_mapsTo
#print axioms cdx25B_baseAnnulus_exact_frame
#print axioms cdx25B_thin_regular_annulus
#print axioms cdx25B_thin_into_endpoint_germs
end Poincare4DModern.Core
