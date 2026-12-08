import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMidJ_02B2C_MasterSpliceAndSlot3Red_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_04T_TorusMiddleConnector4D

/-!
# Slot 3 Same-`D` Middle Segment `J` — Module SwMidJ_03: Unconditional Slot 3 & Milestone 1 Closure
(`BKKPR15_16Stage4_SwarmP1AF3_SwMidJ_03_CloseJointChildBAndV15Slot3_4D`)

Discharges `SwMidJTorusConnectorProp` unconditionally from ALREADY-COMPILED
`ChildBWire_04T_TorusMiddleConnector4D.childBWire_torus_descent_to_seam_connector4D`
(2.0M `.olean`, 0 warnings, std3) and closes:
1. Milestone 1 (`swMidJ_uncond_midJ_and_coreEntry`): on ONE fixed `(J.D, Sph, A_flip, E')` with
   disjoint closed ends `A_flip ⊥ E'`, constructs a single regular middle connector `J_mid`
   matching both `A_flip(3/2)` and `E'(1)` PLUS literal `CdxUltra25WideCoreEntryCap`.
2. Milestone 2 (`swMidJ_v15_slot3_joint_uncond : V0D04JointCaseAR2BV3AndChildB`): unconditional
   zero-assumption (`k = 0`) closure of root Slot 3 on the original `(G, Sel)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- `childBWireSeamFrameCLM` agrees pointwise with `swMidJSeamFrameCLM`. -/
lemma swMidJSeamFrameCLM_eq_childBWire (sgn : Bool) (w : Euc 2) :
    childBWireSeamFrameCLM sgn w = swMidJSeamFrameCLM sgn w := by
  ext i
  fin_cases i
  · change childBWireSgnVal sgn * w 1 = (if sgn then (-1 : ℝ) else 1) * w 1
    cases sgn <;> simp [childBWireSgnVal]
  · rfl

/-- Unconditional proof of `SwMidJTorusConnectorProp` via compiled
`ChildBWire_04T_TorusMiddleConnector4D`. -/
theorem swMidJ_torusConnector_uncond : SwMidJTorusConnectorProp := by
  intro τ φ s ε_s ε_t0 ε_t1 μ τ_m d σ δ_desc e_seam L_push δ_w_max
    hp sgn hμ0 hμ_le hτm0 hτm64 hτ_lo hτ_hi hφ_hi hd0 hd16 hσ0 hσ1
    hδdesc0 hδdesc_le hAng hPhi hCos he0 he_hi hLp0 hLp_ang hLp_eps hδwmax0
  obtain ⟨α_exit, r_end, δ_w, T,
    hα_lo, hα_hi, hr_lo, hr_hi, hδw0, hδw_max, hδw_desc, hδw_e, hδw_Lp,
    hIn, hOut, hAnn, hOpen⟩ :=
    childBWire_torus_descent_to_seam_connector4D hp sgn
      hμ0 hμ_le hτm0 hτm64 hτ_lo (by linarith) (by linarith)
      hd0 hd16 hσ0 hσ1 hδdesc0 hδdesc_le hAng hPhi hCos he0 he_hi
      hLp0 hLp_ang hLp_eps hδwmax0
  have hBox4_mono :
      cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push + δ_w)
        δ_w (1 + e_seam / 2) r_end ⊆
      cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push + δ_w)
        (2 * δ_w) (1 + e_seam / 2) r_end := by
    intro z hz
    obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
    exact cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, h1, h2, by linarith, h4, h5, rfl⟩
  refine ⟨α_exit, r_end, δ_w, T,
    hα_lo, hα_hi, hr_lo, hr_hi, hδw0, hδw_max, hδw_desc, hδw_e, hδw_Lp,
    ?_, hOut, ?_, ?_⟩
  · intro q
    rw [hIn q, swMidJSeamFrameCLM_eq_childBWire]
  · intro z hz
    rcases hAnn z hz with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (hBox4_mono h4)))
  · intro z hz
    rcases hOpen z hz with h1 | h2 | h3 | h4 | h5
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hBox4_mono h4))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

/-- Unconditional Milestone 1 + Milestone 2 per-puncture construction on one fixed `SwMidJJointBodyData`. -/
theorem swMidJ_uncond_midJ_and_coreEntry
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false}
    (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (J.D.B.branch x).g) :=
  swMidJ_coreEntry_and_midJ_of_torusConnector swMidJ_torusConnector_uncond J hFull probe hClear x j

/-- **Unconditional Zero-Assumption Closure of Root Slot 3 (`V0D04JointCaseAR2BV3AndChildB`)**. -/
theorem swMidJ_v15_slot3_joint_uncond : V0D04JointCaseAR2BV3AndChildB :=
  swMidJ_v15_slot3_joint_of_torusConnector swMidJ_torusConnector_uncond

#print axioms Poincare4DModern.Core.swMidJ_torusConnector_uncond
#print axioms Poincare4DModern.Core.swMidJ_uncond_midJ_and_coreEntry
#print axioms Poincare4DModern.Core.swMidJ_v15_slot3_joint_uncond

end Poincare4DModern.Core
