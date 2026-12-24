import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_50_WideDirectChildAssembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Control budget for joined direct meridian segments. Distinct native
rooms may be used, provided that adjacent compact sets meet along
the full attaching seam. The open smoothing room is constructed at
the direct top-cap budget, without asserting a common native room. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

abbrev cdx25B_directIncomingRadius (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (extra05_r1CapRadius η_fill) 4 (by omega)

lemma cdx25B_directIncomingRadius_eq (η_fill : ControlRadius) (t : HalfLine) :
    cdx25B_directIncomingRadius η_fill t = (1/16 : ℝ) * extra05_r1CapRadius η_fill t := by
  unfold cdx25B_directIncomingRadius
  rw [chainControlRadius_eq_div_of_one_lipschitz _ (extra05E_r1CapRadius_one_lipschitz η_fill)]
  norm_num; ring

lemma cdx25B_native_cap_weight (η_fill : ControlRadius) (t : HalfLine) :
    stage4TwoRoundEta_v4 η_fill t ≤ (1/12000 : ℝ) * extra05_r1CapRadius η_fill t := by
  have h := extra05E_twoRoundEta_le_thousandth_r1Whit η_fill t
  rw [extra05E_r1Whit_eq_twelfth_r1Cap η_fill t] at h
  linarith

theorem cdx25B_two_native_segments_small {M : Type} {r : M → HalfLine}
    (η_fill : ControlRadius) {A B : Set M}
    (hA : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) A)
    (hB : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) B)
    (hAB : (A ∩ B).Nonempty) :
    HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A ∪ B) := by
  exact extra05E_hasControlDiameter_union_weighted
    (chainControlRadius_one_lipschitz _ (by omega))
    (c₁ := 1/4) (c₂ := 1/4) (by norm_num) (by norm_num)
    (fun t => by rw [cdx25B_directIncomingRadius_eq]; linarith [cdx25B_native_cap_weight η_fill t,(extra05_r1CapRadius η_fill).pos t])
    (fun t => by rw [cdx25B_directIncomingRadius_eq]; linarith [cdx25B_native_cap_weight η_fill t,(extra05_r1CapRadius η_fill).pos t])
    (by norm_num) hA hB hAB

theorem cdx25B_incoming_and_exit_small {M : Type} {r : M → HalfLine}
    (η_fill : ControlRadius) {A B : Set M}
    (hA : HasControlDiameter r (cdx25B_directIncomingRadius η_fill) A)
    (hB : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) B)
    (hAB : (A ∩ B).Nonempty) :
    HasControlDiameter r (cdx25B_directMerRadius η_fill) (A ∪ B) := by
  exact extra05E_hasControlDiameter_union_weighted
    (chainControlRadius_one_lipschitz _ (by omega))
    (c₁ := 1/2) (c₂ := 1/4) (by norm_num) (by norm_num)
    (fun t => by rw [cdx25B_directIncomingRadius_eq,cdx25B_directMerRadius_eq]; ring_nf; rfl)
    (fun t => by rw [cdx25B_directMerRadius_eq]; linarith [cdx25B_native_cap_weight η_fill t,(extra05_r1CapRadius η_fill).pos t])
    (by norm_num) hA hB hAB

theorem cdx25B_annulus_compact : IsCompact cdx25B_annulus := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
      ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const))
  · apply (Metric.isBounded_closedBall (x := (0:Euc4)) (r := 2)).subset
    intro z hz
    rw [mem_closedBall_zero_iff]
    have hs := v0_euc4_norm_sq_split z
    have h₁ : ‖euc4FstCLM z‖ ≤ 3/2 := hz.2.1
    have h₂ : ‖euc4SndCLM z‖ ≤ 1 := hz.2.2
    nlinarith [norm_nonneg z,norm_nonneg (euc4FstCLM z),norm_nonneg (euc4SndCLM z)]

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {r : M → HalfLine}

lemma cdx25B_regular_annulus_compact (A : Cdx25B2RegularAnnulus M) :
    IsCompact (A.F '' cdx25B_annulus) :=
  cdx25B_annulus_compact.image_of_continuousOn
    (A.hcd.continuousOn.mono A.hSub)

theorem cdx25B_joined_meridian_room (η_fill : ControlRadius)
    (hr : Continuous r) (A B : Cdx25B2RegularAnnulus M)
    (hA : HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A.F '' cdx25B_annulus))
    (hB : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (B.F '' cdx25B_annulus))
    (hSeam : ∀ q : attachingRegion,
      A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) = B.F (handleToEuc4 q.1)) :
    ∃ W : Set M, IsOpen W ∧
      A.F '' cdx25B_annulus ∪ B.F '' cdx25B_annulus ⊆ W ∧
      HasControlDiameter r (cdx25B_directMerRadius η_fill) W := by
  have hMeet : (A.F '' cdx25B_annulus ∩ B.F '' cdx25B_annulus).Nonempty := by
    let q : attachingRegion := extra05E_baseAttPt
    refine ⟨B.F (handleToEuc4 q.1),⟨_,cdx25B2_param_mem (by norm_num) le_rfl q,hSeam q⟩,
      ⟨_,?_,rfl⟩⟩
    simpa [handleToEuc4] using cdx25B2_param_mem (by norm_num : (1:ℝ) ≤ 1) (by norm_num) q
  exact s2b_exists_open_nhd_controlDiam hr
    ((cdx25B_regular_annulus_compact A).union (cdx25B_regular_annulus_compact B))
    (cdx25B_incoming_and_exit_small η_fill hA hB hMeet)

#print axioms cdx25B_directIncomingRadius_eq
#print axioms cdx25B_native_cap_weight
#print axioms cdx25B_two_native_segments_small
#print axioms cdx25B_incoming_and_exit_small
#print axioms cdx25B_annulus_compact
#print axioms cdx25B_regular_annulus_compact
#print axioms cdx25B_joined_meridian_room
end Poincare4DModern.Core
