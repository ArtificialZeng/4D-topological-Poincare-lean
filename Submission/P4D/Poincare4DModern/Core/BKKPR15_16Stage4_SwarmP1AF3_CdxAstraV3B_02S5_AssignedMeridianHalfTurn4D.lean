import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Z3_ProtectedDonorDiskExpansion4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02S4_MeridianNormalHalfTurn4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Realize the supported collar reversal in the assigned donor chart. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private theorem meridian_norm_sq (c : ℝ) (z : Euc4) :
    ‖cdxAstraV3B_meridianNormals c z‖ ^ 2 =
      (‖euc4FstCLM z‖-c)^2 + ‖euc4SndCLM z‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_four,euc2_norm_sq_expand]
  simp [cdxAstraV3B_meridianNormals, euc4SndCLM,euc4ToEuc2Prod,Real.norm_eq_abs,sq_abs]
  ring

private theorem meridian_norm_bound {c : ℝ} (hc : 0 ≤ c) (z : Euc4) :
    ‖z‖ ≤ c + ‖cdxAstraV3B_meridianNormals c z‖ := by
  let n := cdxAstraV3B_meridianNormals c z
  have h0 : ‖euc4FstCLM z‖-c ≤ ‖n‖ :=
    (le_abs_self (n 0)).trans (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le n 0)
  have h := meridian_norm_sq c z
  change ‖n‖^2 = _ at h
  have hsq : ‖z‖^2 ≤ (c+‖n‖)^2 := by
    rw [SwarmV5Close.euc4_norm_sq_eq_fst_snd]
    nlinarith [mul_nonneg hc (sub_nonneg.mpr h0)]
  exact le_of_sq_le_sq hsq (add_nonneg hc (norm_nonneg _))

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}



/-- On a uniform annulus about any positive assigned radius up to one quarter,
the ambient diffeomorphism reverses the radial collar and the first framing
direction. Its support fits inside the protected assigned chord chart. -/
theorem cdxAstraV3B_assigned_meridian_half_turn
    (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel)
    {c t : ℝ} (ht : 0 < t) (htc : 2*t < c) (hc : c ≤ 1/4) :
    let F := (D.torus p).torusMap ∘ torusChordMap
    let U := F '' ball (0:Euc4) (1/2)
    ∃ Φ : SmoothDiffeo4D M,
      (∀ y ∉ U, Φ y = y) ∧ MapsTo Φ U U ∧
      (∀ z ∈ closedBall (0:Euc4) (1/2), 2*t ≤ ‖cdxAstraV3B_meridianNormals c z‖ →
        Φ (F z) = F z) ∧
      ∀ (s : ℝ) (θ : BoundaryS1) (v : Euc2), |s-c| ≤ t/2 → ‖v‖ ≤ t/2 →
        Φ (F (euc2ProdToEuc4 (s • θ.1,v))) =
          F (euc2ProdToEuc4 ((2*c-s) • θ.1,tgReflX2D false v)) := by
  intro F U
  obtain ⟨hCD,hbij,hinj⟩ := cdxAstraV3B_assigned_donor_chord_regular D p
  have hc0 : 0 ≤ c := by linarith
  obtain ⟨g,hfix,hinner⟩ := cdxAstraV3B_meridian_normal_half_turn ht
    (show t < 2*t by linarith) htc
  have hfix' (z : Euc4) (hz : z ∉ ball (0:Euc4) (1/2)) : g.toEquiv z = z := by
    apply hfix
    have hz' : 1/2 ≤ ‖z‖ := not_lt.mp fun h => hz (mem_ball_zero_iff.mpr h)
    linarith [meridian_norm_bound hc0 z]
  obtain ⟨Φ,hΦ,hout,hmap⟩ := exists_smoothDiffeo4D_of_compact_supported
    isOpen_ball isOpen_ball (isCompact_closedBall (0:Euc4) (1/2))
    ball_subset_closedBall (closedBall_subset_ball (by norm_num : (1/2:ℝ) < 3/4))
    hCD hbij hinj g hfix'
  refine ⟨Φ,hout,hmap,fun z hz he => (hΦ z hz).trans (congrArg F (hfix z he)),?_⟩
  intro s θ v hr hv
  let z := euc2ProdToEuc4 (s • θ.1,v)
  have hs : 0 < s := by linarith [(abs_le.mp hr).1]
  have hfst : ‖euc4FstCLM z‖ = s := by
    rw [show euc4FstCLM z = s • θ.1 from congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 _),
      norm_smul,Real.norm_of_nonneg hs.le,mem_sphere_zero_iff_norm.mp θ.2,mul_one]
  have hsq := meridian_norm_sq c z
  rw [hfst,show euc4SndCLM z = v from congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 _)] at hsq
  have hN : ‖cdxAstraV3B_meridianNormals c z‖ ≤ t := by
    apply le_of_sq_le_sq _ ht.le
    have hrt := mul_self_le_mul_self (abs_nonneg (s-c)) hr
    rw [← sq, sq_abs] at hrt
    nlinarith [mul_self_le_mul_self (norm_nonneg v) hv]
  have hz : z ∈ closedBall (0:Euc4) (1/2) := mem_closedBall_zero_iff.mpr (by
    linarith [meridian_norm_bound hc0 z])
  exact (hΦ z hz).trans (congrArg F (hinner s θ v hs hN))

#print axioms cdxAstraV3B_assigned_meridian_half_turn
end Poincare4DModern.Core
