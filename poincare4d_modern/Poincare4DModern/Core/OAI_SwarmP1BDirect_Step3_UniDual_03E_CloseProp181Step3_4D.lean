import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03D3B_SlotSeparateG7Neg4D

/-!
# Pillar 1B Direct V2 Step 3 (Prop. 18.1 Step 3) — Part 3E:
# Unconditional Closure of `P1BStep3Prop181_Step3_Half2DualFMinusAndSeparate`
(`OAI_SwarmP1BDirect_Step3_UniDual_03E_CloseProp181Step3_4D`)

Combines the globally pairwise-disjoint balanced `(+)`-side caps `F7_pos` (within `(3, 10)`) and
globally pairwise-disjoint balanced `(-)`-side caps `F7_neg` (within `(36, 120)`) constructed by
`p1bStep3_uniDual_03D3B_build_F7_pos_and_neg` to unconditionally close
`P1BStep3Prop181_Step3_Half2DualFMinusAndSeparate` at exact mixed-chain radius `(36, 120) ≤ (48, 499)`.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-- **Unconditional Closure of BKKPR Prop. 18.1 Step 3 (`P1BStep3Prop181_Step3_Half2DualFMinusAndSeparate`)**:
For ANY `P2 : P1BStep3Prop181Step2Data D H5` (arbitrary non-constant `ε : ControlRadius`),
produces `P1BStep3Prop181Step3Data D H5` with globally pairwise core-disjoint balanced Level-7
outlet disks `F7` within exact mixed-chain radius `(36, 120) ≤ (48, 499)`! -/
theorem p1bStep3_uniDual_prop181_step3_uncond :
    P1BStep3Prop181_Step3_Half2DualFMinusAndSeparate := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 P2
  obtain ⟨F7_pos, F7_neg,
      hPos_own, hPos_for, hPos_obs, hPos_pw_same, hPos_pw_cross, hPos_mix,
      hNeg_own, hNeg_for, hNeg_obs, hNeg_pw_same, hNeg_pw_cross, hPos_disj_neg, hNeg_mix⟩ :=
    p1bStep3_uniDual_03D3B_build_F7_pos_and_neg P2
  let F7 : ∀ k (t : (P2.T6₂ k).tower.Terminal),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((P2.T6₂ k).tower.terminalBoundary t) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t) ((P2.T6₂ k).U_mod t) :=
    fun k t =>
      if h : (P2.dec₂ k).isPlusTerminal t = true then
        F7_pos k ⟨t, h⟩
      else
        F7_neg k ⟨t, Bool.eq_false_iff.mpr h⟩
  have hF7_pos : ∀ k t (h : (P2.dec₂ k).isPlusTerminal t = true),
      F7 k t = F7_pos k ⟨t, h⟩ := fun k t h => dite_eq_left h
  have hF7_neg : ∀ k t (h : (P2.dec₂ k).isPlusTerminal t ≠ true),
      F7 k t = F7_neg k ⟨t, Bool.eq_false_iff.mpr h⟩ := fun k t h => dite_eq_right h
  refine ⟨{
    T6' := P2.T6₂
    F7 := F7
    open_own := fun k t u hu => by
      by_cases h : (P2.dec₂ k).isPlusTerminal t = true
      · rw [hF7_pos k t h]; exact hPos_own k ⟨t, h⟩ u hu
      · rw [hF7_neg k t h]; exact hNeg_own k ⟨t, Bool.eq_false_iff.mpr h⟩ u hu
    foreign_base := fun k t l hkl => by
      by_cases h : (P2.dec₂ k).isPlusTerminal t = true
      · rw [hF7_pos k t h]; exact hPos_for k ⟨t, h⟩ l hkl
      · rw [hF7_neg k t h]; exact hNeg_for k ⟨t, Bool.eq_false_iff.mpr h⟩ l hkl
    obs_clear := fun k t => by
      by_cases h : (P2.dec₂ k).isPlusTerminal t = true
      · rw [hF7_pos k t h]; exact hPos_obs k ⟨t, h⟩
      · rw [hF7_neg k t h]; exact hNeg_obs k ⟨t, Bool.eq_false_iff.mpr h⟩
    pair_same := fun k t s hne => by
      dsimp only
      by_cases ht : (P2.dec₂ k).isPlusTerminal t = true
      · by_cases hs : (P2.dec₂ k).isPlusTerminal s = true
        · rw [hF7_pos k t ht, hF7_pos k s hs]
          exact @hPos_pw_same k ⟨t, ht⟩ ⟨s, hs⟩ (fun h => hne (congrArg Subtype.val h))
        · rw [hF7_pos k t ht, hF7_neg k s hs]
          exact hPos_disj_neg k ⟨t, ht⟩ k ⟨s, Bool.eq_false_iff.mpr hs⟩
      · by_cases hs : (P2.dec₂ k).isPlusTerminal s = true
        · rw [hF7_neg k t ht, hF7_pos k s hs]
          exact (hPos_disj_neg k ⟨s, hs⟩ k ⟨t, Bool.eq_false_iff.mpr ht⟩).symm
        · rw [hF7_neg k t ht, hF7_neg k s hs]
          exact @hNeg_pw_same k ⟨t, Bool.eq_false_iff.mpr ht⟩ ⟨s, Bool.eq_false_iff.mpr hs⟩
            (fun h => hne (congrArg Subtype.val h))
    pair_cross := fun k l hkl t s => by
      by_cases ht : (P2.dec₂ k).isPlusTerminal t = true
      · by_cases hs : (P2.dec₂ l).isPlusTerminal s = true
        · rw [hF7_pos k t ht, hF7_pos l s hs]
          exact hPos_pw_cross k l hkl ⟨t, ht⟩ ⟨s, hs⟩
        · rw [hF7_pos k t ht, hF7_neg l s hs]
          exact hPos_disj_neg k ⟨t, ht⟩ l ⟨s, Bool.eq_false_iff.mpr hs⟩
      · by_cases hs : (P2.dec₂ l).isPlusTerminal s = true
        · rw [hF7_neg k t ht, hF7_pos l s hs]
          exact (hPos_disj_neg l ⟨s, hs⟩ k ⟨t, Bool.eq_false_iff.mpr ht⟩).symm
        · rw [hF7_neg k t ht, hF7_neg l s hs]
          exact hNeg_pw_cross k l hkl ⟨t, Bool.eq_false_iff.mpr ht⟩ ⟨s, Bool.eq_false_iff.mpr hs⟩
    m_eps := 36
    m_del := 120
    hm_eps := by omega
    hm_del := by omega
    F7_mixed := fun k t x hx => by
      by_cases h : (P2.dec₂ k).isPlusTerminal t = true
      · rw [hF7_pos k t h] at hx
        exact p1bStep3_mixedChain_mono (by omega) (by omega) (hPos_mix k ⟨t, h⟩ x hx)
      · rw [hF7_neg k t h] at hx
        exact hNeg_mix k ⟨t, Bool.eq_false_iff.mpr h⟩ x hx
  }⟩

/-- **Literal `hP1B_3A` from Prop. 18.1 Steps 0–2** (with Step 3 unconditionally closed!). -/
theorem p1bStep3_uniDual_step3Sub1_of_steps012
    (hStep0 : P1BStep3Prop181_Step0_PrecontractDuals)
    (hStep1 : P1BStep3Prop181_Step1_Half1Height2AndR6Minus)
    (hStep2 : P1BStep3Prop181_Step2_MinusFillsG7) :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) :=
  p1bStep3_prop181_step3Sub1_of_steps0123 hStep0 hStep1 hStep2 p1bStep3_uniDual_prop181_step3_uncond

/-- **Unconditional Frozen `Poincare4DModern.Core.hP1B_v3` from Prop. 18.1 Steps 0–2**
(with Step 3 unconditionally closed!). -/
theorem p1bStep3_uniDual_hP1B_v3_of_steps012
    (hStep0 : P1BStep3Prop181_Step0_PrecontractDuals)
    (hStep1 : P1BStep3Prop181_Step1_Half1Height2AndR6Minus)
    (hStep2 : P1BStep3Prop181_Step2_MinusFillsG7) :
    Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_prop181_hP1B_v3_of_steps0123 hStep0 hStep1 hStep2 p1bStep3_uniDual_prop181_step3_uncond

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniDual_prop181_step3_uncond
#print axioms Poincare4DModern.Core.p1bStep3_uniDual_step3Sub1_of_steps012
#print axioms Poincare4DModern.Core.p1bStep3_uniDual_hP1B_v3_of_steps012
