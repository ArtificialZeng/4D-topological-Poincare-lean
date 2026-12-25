import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_17_StraightenedBaseExterior4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B3A_Stage1SeamAndPathCaps4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! The straightening in the punctured-sphere interface preserves the
entire retained-base set and its normal radial exterior. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private r2b_stage1_Aret_helpers from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B3A_Stage1SeamAndPathCaps4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}





set_option maxHeartbeats 800000 in
/-- A uniform outward normal collar on the entire straightened retained
base avoids any closed obstacle disjoint from the retained base. This
provides the radial clearance needed along the constructed base path,
independently of its particular parametrization. -/
theorem cdx25B_straightened_normal_collar_clear
    {Z_body : Set M} {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphere Qv hLift S1 sep Z_body k)
    {Z : Set M} (hZ_cl : IsClosed Z)
    (hZ_disj : Disjoint (S1.B.swarmRetainedBase S1.ρ k) Z) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ Sph.ε_punc ∧
      ∀ u v : Euc 2,
        ‖u‖ ≤ 1 → (∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u-(S1.C k).u j‖) →
        1 < ‖v‖ → ‖v‖ ≤ 1 + ε →
        ((S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv) (euc2ProdToEuc4 (u,v)) ∉
          Z ∪ S1.B.swarmRetainedBase S1.ρ k := by
  let A : Set (Euc 2) := {u | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g,
    (S1.δ k).1 j ≤ ‖u-(S1.C k).u j‖}
  let D := euc2ProdToEuc4 '' (A ×ˢ Metric.closedBall (0 : Euc 2) 1)
  let F := (S1.B.base k).F (S1.ρ k)
  let Fstr := F ∘ Sph.Φ_str.toEquiv
  obtain ⟨hA, _, hRet⟩ := r2b_stage1_Aret_helpers Qv hLift S1 k
  have hD : IsCompact D := (hA.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hImage : Fstr '' D = S1.B.swarmRetainedBase S1.ρ k := by
    rw [Set.image_comp, cdx25B_straightening_image_retained Sph]
    exact hRet
  obtain ⟨U,hU,hsub,hcd,_,_⟩ := Sph.hFstr_open_dom
  let V := U ∩ Fstr ⁻¹' Zᶜ
  have hV : IsOpen V := hcd.continuousOn.isOpen_inter_preimage hU hZ_cl.isOpen_compl
  have hDV : D ⊆ V := by
    intro z hz
    refine ⟨?_, fun hZ => Set.disjoint_left.mp hZ_disj (hImage ▸ ⟨z,hz,rfl⟩) hZ⟩
    rcases hz with ⟨⟨u',v'⟩,⟨hu',hv'⟩,rfl⟩
    refine hsub ⟨(u',v'), ⟨hu',mem_closedBall_zero_iff.mpr ?_⟩,rfl⟩
    linarith [mem_closedBall_zero_iff.mp hv', Sph.hε_pos]
  obtain ⟨ρ,hρ,hρsub⟩ := hD.exists_thickening_subset_open hV hDV
  let ε := min (ρ/2) Sph.ε_punc
  have hε : 0 < ε := lt_min (half_pos hρ) Sph.hε_pos
  have hε_le : ε ≤ Sph.ε_punc := min_le_right _ _
  refine ⟨ε,hε,hε_le,fun u v hu hu_clear hv hvle => ?_⟩
  let w : Euc 2 := ‖v‖⁻¹ • v
  have hv_pos : 0 < ‖v‖ := by linarith
  have hwn : ‖w‖ = 1 := by
    dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
      inv_mul_cancel₀ hv_pos.ne']
  have hdiff : ‖v-w‖ = ‖v‖ - 1 := by
    have he : v-w = (1-‖v‖⁻¹) • v := by dsimp only [w]; rw [sub_smul,one_smul]
    rw [he,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hv.le)),
      sub_mul,one_mul,inv_mul_cancel₀ hv_pos.ne']
  have hdist : dist (euc2ProdToEuc4 (u,v)) (euc2ProdToEuc4 (u,w)) = ‖v-w‖ := by
    rw [dist_eq_norm]
    have hEq : euc2ProdToEuc4 (u,v)-euc2ProdToEuc4 (u,w) = euc2ProdToEuc4 (0,v-w) := by
      change euc2ProdToEuc4CLM (u,v) - euc2ProdToEuc4CLM (u,w) = euc2ProdToEuc4CLM (0,v-w)
      rw [← map_sub]; congr 1; exact Prod.ext (sub_self u) rfl
    rw [hEq]
    have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2),v-w)‖^2 = ‖v-w‖^2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [euc2ProdToEuc4]
    nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2),v-w)),norm_nonneg (v-w)]
  have hth : euc2ProdToEuc4 (u,v) ∈ Metric.thickening ρ D := by
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u,w),
      ⟨(u,w), ⟨⟨hu,hu_clear⟩,mem_closedBall_zero_iff.mpr hwn.le⟩,rfl⟩,?_⟩
    rw [hdist, hdiff]
    linarith [min_le_left (ρ/2) Sph.ε_punc]
  have hzV := hρsub hth
  rintro (hz | hz)
  · exact hzV.2 hz
  · exact cdx25B_straightened_normal_outside_retained Sph ⟨hu,hu_clear⟩ hv
      (by linarith [Sph.hε_pos]) hz

#print axioms cdx25B_straightened_normal_collar_clear
end Poincare4DModern.Core
