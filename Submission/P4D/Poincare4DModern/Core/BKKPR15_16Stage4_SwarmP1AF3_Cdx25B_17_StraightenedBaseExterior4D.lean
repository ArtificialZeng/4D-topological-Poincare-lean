import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_15_Stage1BasePath4D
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




/-- The normal-preserving straightening supported in the interior retained
box maps the full retained base contact domain onto itself. -/
theorem cdx25B_straightening_image_retained
    {Z_body : Set M} {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphere Qv hLift S1 sep Z_body k) :
    let A : Set (Euc 2) := {u | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g,
      (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖}
    let D := euc2ProdToEuc4 '' (A ×ˢ (Metric.closedBall (0 : Euc 2) 1))
    Sph.Φ_str.toEquiv '' D = D := by
  intro A D
  let Φ := Sph.Φ_str.toEquiv
  let B := Metric.ball Sph.x_hit.1 Sph.r_str_box
  have hmem (z : Euc4) :
      z ∈ D ↔ (euc4ToEuc2Prod z).1 ∈ A ∧ (euc4ToEuc2Prod z).2 ∈ Metric.closedBall (0 : Euc 2) 1 := by
    constructor
    · rintro ⟨⟨u,v⟩, ⟨hu,hv⟩, rfl⟩
      simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using And.intro hu hv
    · rintro ⟨hu,hv⟩
      exact ⟨euc4ToEuc2Prod z, ⟨hu,hv⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
  have hfix (z : Euc4) (hz : (euc4ToEuc2Prod z).1 ∉ B) : Φ z = z := by
    have he := Sph.hΦ_fix_out (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 hz
    rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at he
  have hsnd (z : Euc4) : (euc4ToEuc2Prod (Φ z)).2 = (euc4ToEuc2Prod z).2 := Sph.hΦ_snd z
  have hB_A : B ⊆ A := fun u hu => by
    obtain ⟨h1,h2⟩ := Sph.hBox_ret u (Metric.ball_subset_closedBall hu)
    exact ⟨h1.le, fun j => (h2 j).le⟩
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    by_cases hBz : (euc4ToEuc2Prod z).1 ∈ B
    · have hBΦ : (euc4ToEuc2Prod (Φ z)).1 ∈ B := by
        by_contra hnot
        have he : Φ (Φ z) = Φ z := hfix (Φ z) hnot
        have he' : Φ z = z := Φ.injective he
        exact hnot (by rw [he']; exact hBz)
      exact (hmem _).mpr ⟨hB_A hBΦ, by rw [hsnd]; exact ((hmem _).mp hz).2⟩
    · change Φ z ∈ D
      rw [hfix z hBz]; exact hz
  · intro hw
    let z := Φ.symm w
    have he : Φ z = w := Φ.apply_symm_apply w
    have hz : z ∈ D := by
      by_cases hBz : (euc4ToEuc2Prod z).1 ∈ B
      · exact (hmem z).mpr ⟨hB_A hBz, by rw [← hsnd z, he]; exact ((hmem w).mp hw).2⟩
      · have hzw : z = w := (hfix z hBz).symm.trans he
        rwa [hzw]
    exact ⟨z,hz,he⟩

set_option maxHeartbeats 800000 in
/-- Every retained-base coordinate and every normal fiber of radius strictly
above one, within the certified extended chart, is disjoint from the
actual retained-base thickening. -/
theorem cdx25B_straightened_normal_outside_retained
    {Z_body : Set M} {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphere Qv hLift S1 sep Z_body k)
    {u v : Euc 2}
    (hu : ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u-(S1.C k).u j‖)
    (hv : 1 < ‖v‖) (hv' : ‖v‖ ≤ 1 + 2*Sph.ε_punc) :
    ((S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv) (euc2ProdToEuc4 (u,v)) ∉
      S1.B.swarmRetainedBase S1.ρ k := by
  let A : Set (Euc 2) := {u | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g,
    (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖}
  let D := euc2ProdToEuc4 '' (A ×ˢ Metric.closedBall (0 : Euc 2) 1)
  let F := (S1.B.base k).F (S1.ρ k)
  let Fstr := F ∘ Sph.Φ_str.toEquiv
  obtain ⟨_, _, hRet⟩ := r2b_stage1_Aret_helpers Qv hLift S1 k
  have hImage : Fstr '' D = S1.B.swarmRetainedBase S1.ρ k := by
    rw [Set.image_comp, cdx25B_straightening_image_retained Sph]
    exact hRet
  obtain ⟨U,hU,hsub,hcd,hbij,hinj⟩ := Sph.hFstr_open_dom
  have hDsub : D ⊆ U := by
    rintro _ ⟨⟨u',v'⟩,⟨hu',hv'⟩,rfl⟩
    refine hsub ⟨(u',v'), ⟨hu',mem_closedBall_zero_iff.mpr ?_⟩,rfl⟩
    linarith [mem_closedBall_zero_iff.mp hv', Sph.hε_pos]
  have hz : euc2ProdToEuc4 (u,v) ∈ U := hsub ⟨(u,v), ⟨hu,mem_closedBall_zero_iff.mpr hv'⟩,rfl⟩
  intro h
  rw [← hImage] at h
  obtain ⟨w,hw,he⟩ := h
  have hew : w = euc2ProdToEuc4 (u,v) := hinj (hDsub hw) hz he
  rcases hw with ⟨⟨u',v'⟩,⟨_,hv1⟩,rfl⟩
  have hve := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).2) hew
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at hve
  exact (not_le_of_gt hv) (hve ▸ mem_closedBall_zero_iff.mp hv1)

#print axioms cdx25B_straightening_image_retained
#print axioms cdx25B_straightened_normal_outside_retained
end Poincare4DModern.Core
