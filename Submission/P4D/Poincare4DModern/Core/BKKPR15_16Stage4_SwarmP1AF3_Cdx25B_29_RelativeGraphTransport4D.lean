import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_28_ControlledSphereArrivalCap4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_03B_OwnProbeAndGraphShear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Moving-centre graph transport. The support lies in the prescribed open
base region, rather than a fixed box which might include an obstacle. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- A normal-coordinate-dependent translation is a global regular coordinate change. -/
def cdx25B_graphTranslation (a : Euc 2 → Euc 2) (ha : ContDiff ℝ ∞ a) : SmoothEucDiffeo 4 where
  toEquiv :=
    { toFun := fun z => euc2ProdToEuc4 (euc4FstCLM z + a (euc4SndCLM z), euc4SndCLM z)
      invFun := fun z => euc2ProdToEuc4 (euc4FstCLM z - a (euc4SndCLM z), euc4SndCLM z)
      left_inv := by
        intro z
        change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4
          (euc4FstCLM z + a (euc4SndCLM z), euc4SndCLM z))).1 -
          a (euc4ToEuc2Prod (euc2ProdToEuc4
          (euc4FstCLM z + a (euc4SndCLM z), euc4SndCLM z))).2,
          (euc4ToEuc2Prod (euc2ProdToEuc4
          (euc4FstCLM z + a (euc4SndCLM z), euc4SndCLM z))).2) = z
        rw [euc4ToEuc2Prod_euc2ProdToEuc4,add_sub_cancel_right]
        exact euc2ProdToEuc4_euc4ToEuc2Prod z
      right_inv := by
        intro z
        change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4
          (euc4FstCLM z - a (euc4SndCLM z), euc4SndCLM z))).1 +
          a (euc4ToEuc2Prod (euc2ProdToEuc4
          (euc4FstCLM z - a (euc4SndCLM z), euc4SndCLM z))).2,
          (euc4ToEuc2Prod (euc2ProdToEuc4
          (euc4FstCLM z - a (euc4SndCLM z), euc4SndCLM z))).2) = z
        rw [euc4ToEuc2Prod_euc2ProdToEuc4,sub_add_cancel]
        exact euc2ProdToEuc4_euc4ToEuc2Prod z }
  contDiff_toFun := euc2ProdToEuc4CLM.contDiff.comp
    ((euc4FstCLM.contDiff.add (ha.comp euc4SndCLM.contDiff)).prodMk euc4SndCLM.contDiff)
  contDiff_invFun := euc2ProdToEuc4CLM.contDiff.comp
    ((euc4FstCLM.contDiff.sub (ha.comp euc4SndCLM.contDiff)).prodMk euc4SndCLM.contDiff)

lemma cdx25B_graphTranslation_apply (a : Euc 2 → Euc 2) (ha : ContDiff ℝ ∞ a)
    (u v : Euc 2) :
    (cdx25B_graphTranslation a ha).toEquiv (euc2ProdToEuc4 (u,v)) =
      euc2ProdToEuc4 (u+a v,v) := by
  change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (u,v))).1 +
    a (euc4ToEuc2Prod (euc2ProdToEuc4 (u,v))).2,
    (euc4ToEuc2Prod (euc2ProdToEuc4 (u,v))).2) = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

lemma cdx25B_graphTranslation_symm_apply (a : Euc 2 → Euc 2) (ha : ContDiff ℝ ∞ a)
    (u v : Euc 2) :
    (cdx25B_graphTranslation a ha).toEquiv.symm (euc2ProdToEuc4 (u,v)) =
      euc2ProdToEuc4 (u-a v,v) := by
  change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (u,v))).1 -
    a (euc4ToEuc2Prod (euc2ProdToEuc4 (u,v))).2,
    (euc4ToEuc2Prod (euc2ProdToEuc4 (u,v))).2) = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

/-- A small graph displacement admits a smooth transport whose support moves
with the initial graph. It fixes every base point outside the prescribed
room, including all puncture seams and the straightened neck point. -/
theorem cdx25B_small_relative_graph_transport
    {d R S : ℝ} (hd : 0 < d) (hR : 0 < R) (hRS : R < S) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (a b : Euc 2 → Euc 2), ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
        (∀ v : Euc 2, ‖v‖ ≤ S → ‖b v-a v‖ ≤ c) →
        ∃ H : SmoothEucDiffeo 4,
          (∀ z : Euc4, euc4SndCLM (H.toEquiv z) = euc4SndCLM z) ∧
          (∀ u v : Euc 2, (‖v‖ ≥ S ∨ ‖u-a v‖ ≥ 6*d) →
            H.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v)) ∧
          (∀ v : Euc 2, ‖v‖ ≤ R →
            H.toEquiv (euc2ProdToEuc4 (a v,v)) = euc2ProdToEuc4 (b v,v)) := by
  obtain ⟨c,hc,hMk⟩ := s2b_exists_2d_graph_shear4D (0 : Euc 2) hd hR hRS
  refine ⟨c,hc,fun a b ha hb hsmall => ?_⟩
  obtain ⟨Φ,hΦsnd,hΦout,hΦin⟩ := hMk (hb.sub ha) hsmall
  let T := cdx25B_graphTranslation a ha
  let H := (T.symm.trans Φ).trans T
  have hH (u v : Euc 2) :
      H.toEquiv (euc2ProdToEuc4 (u,v)) =
        T.toEquiv (Φ.toEquiv (euc2ProdToEuc4 (u-a v,v))) := by
    change T.toEquiv (Φ.toEquiv (T.toEquiv.symm (euc2ProdToEuc4 (u,v)))) = _
    rw [cdx25B_graphTranslation_symm_apply]
  have hTsnd (z : Euc4) : euc4SndCLM (T.toEquiv z) = euc4SndCLM z := by
    -- work directly in the original product coordinates
    change (euc4ToEuc2Prod (euc2ProdToEuc4
      (euc4FstCLM z+a (euc4SndCLM z),euc4SndCLM z))).2 = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  refine ⟨H,fun z => ?_,fun u v hz => ?_,fun v hv => ?_⟩
  · have hz := euc2ProdToEuc4_euc4ToEuc2Prod z
    conv_lhs => rw [← hz]
    rw [hH,hTsnd,hΦsnd]
    change (euc4ToEuc2Prod (euc2ProdToEuc4
      ((euc4ToEuc2Prod z).1-a (euc4ToEuc2Prod z).2,(euc4ToEuc2Prod z).2))).2 = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rfl
  · rw [hH,hΦout,cdx25B_graphTranslation_apply,sub_add_cancel]
    intro h
    have h0 : |(u-a v) 0| < 3*d := by
      have hh := h.1
      change (u-a v) 0 ∈ Ioo (0-3*d) (0+3*d) at hh
      exact abs_lt.mpr (by simpa only [mem_Ioo,zero_sub,zero_add] using hh)
    have h1 : |(u-a v) 1| < 3*d := by
      have hh := h.2.1
      change (u-a v) 1 ∈ Ioo (0-3*d) (0+3*d) at hh
      exact abs_lt.mpr (by simpa only [mem_Ioo,zero_sub,zero_add] using hh)
    have hn : ‖u-a v‖ ≤ |(u-a v) 0|+|(u-a v) 1| := by
      have hs : ‖u-a v‖^2 = ((u-a v) 0)^2+((u-a v) 1)^2 := by
        rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]; simp [Real.norm_eq_abs,sq_abs]
      nlinarith [norm_nonneg (u-a v),abs_nonneg ((u-a v) 0),abs_nonneg ((u-a v) 1),
        sq_abs ((u-a v) 0),sq_abs ((u-a v) 1),
        mul_nonneg (abs_nonneg ((u-a v) 0)) (abs_nonneg ((u-a v) 1))]
    have hn' : ‖v‖ < S := by
      have hv := h.2.2
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u-a v,v))).2‖ < S at hv
      rwa [euc4ToEuc2Prod_euc2ProdToEuc4] at hv
    rcases hz with hz|hz <;> linarith
  · rw [hH,sub_self,hΦin 0 v,cdx25B_graphTranslation_apply]
    · congr 1
      abel_nf
    · simp; linarith
    · simp; linarith
    · exact hv

#print axioms cdx25B_small_relative_graph_transport
end Poincare4DModern.Core
