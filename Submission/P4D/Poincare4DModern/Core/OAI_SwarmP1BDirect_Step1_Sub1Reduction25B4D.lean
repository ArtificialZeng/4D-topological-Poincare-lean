import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Sub1Reduction4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Hop25B4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Sub1Init4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Sub2L17_4Close4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1A — 25B-Hop 2nd-Level Reduction (`Sub1 + Sub2 + Sub3` Closed!)
(`OAI_SwarmP1BDirect_Step1_Sub1Reduction25B4D`)

Upgrades `OAI_SwarmP1BDirect_Step1_Sub1Reduction4D` to the tight 25B-hop control-diameter budget
from `OAI_SwarmP1BDirect_Step1_Hop25B4D` (`2 * step1Height9HopRadiusExact + 1 = 23_813_705_605 ≤
25_000_000_000`), wiring in ALL already-unconditionally-closed Step 1A sublemmas:
- **`Sub1`** (`step1A_sub1_initHeight2_uncond` from `Step1_Sub1Init4D`), and
- **`Sub2 + Sub3`** combined (`step1A_lemma17_4_uncond` from `Step1_Sub2L17_4Close4D`,
  exact hop growth `(rA, rB) ↦ (8 * rA + 3 * rB + 5, rB + 2 * rA + 1)`).

Remaining 2nd-level obligations reduced to ONLY three clean propositions:
1. `Step1A_Sub4_L17_5_RaiseBSide_25B`: BKKPR Lemma 17.5 with `2 * (rA + 4 * rB + 2) + 1 ≤ 25_000_000_000`
   (called on `(8 * rA + 3 * rB + 5, rB + 2 * rA + 1)`, where `rB ≤ rA` holds automatically).
2. `Step1A_Sub5_ContractSide_25B`: zero-hop A-side truncation (`B := Empty` in
   `step1_multiGrope_contract_and_pushOff`), preserving `(rA, rB)` with `2 * max rA rB + 1 ≤ 25_000_000_000`.
3. `Step1A_Sub6_ShellSep9To7` (verbatim from `Step1_Sub1Reduction4D`, already parameterized by
   arbitrary `r9`, `HasControlDiameter`, and `LocallyFinite`).

Exports:
- `swarm_p1bDirectV2_step1Sub1_of_sub456_25B` (`→ P1BDirectV2Step1Sub1_Raise2To7`)
- `swarm_p1bDirectV2_step1_of_sub456_25B` (`→ P1BDirectV2Step1`, via closed `swarm_p1b_1B_contract7To5`)
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

/-! ## Section 1 — 25B-Budget Sublemma Interfaces (`Sub4` and Zero-Hop `Sub5`) -/

/-- **2nd-Level Sublemma 1A.4 (25B budget)**: BKKPR Lemma 17.5 — upgrades every B-cap of a
separated `(a + 1, 1)` family to a height-`(a + 1)` grope, yielding `(a + 1, a + 2)` in hop rooms
`(rA, rA + 4 * rB + 2)` under `rB ≤ rA` and `2 * (rA + 4 * rB + 2) + 1 ≤ 25_000_000_000`. -/
def Step1A_Sub4_L17_5_RaiseBSide_25B : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG)
    (a : ℕ) (flipped : Bool) (rA rB : ℕ),
    rB ≤ rA →
    2 * (rA + 4 * rB + 2) + 1 ≤ 25_000_000_000 →
    Step1ASepAsymFamily D a flipped rA rB →
    Nonempty (Step1ABipGropeFamily D (a + 1) (a + 2) flipped rA (rA + 4 * rB + 2))

/-- **2nd-Level Sublemma 1A.5 (25B budget, zero-hop)**: symmetric side truncation via
`step1_multiGrope_contract_and_pushOff` with empty B-cap family (leaving B-side caps untouched
and costing zero extra hops):
(a) truncates `childA` `a + 2 → 1` and flips `A ↔ B` (`(a + 2, a + 3) → (a + 3, 1)` in `(rB, rA)`),
(b) at the final round `(8, 9)` (`flipped = true`), unswaps to `(9, 8)` (`flipped = false`),
    truncates `childA` `9 → 8`, and packages into `Step1AHeight9Family D (max rB rA)`. -/
def Step1A_Sub5_ContractSide_25B : Prop :=
  (∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG)
    (a : ℕ) (flipped : Bool) (rA rB : ℕ),
    2 * max rA rB + 1 ≤ 25_000_000_000 →
    Step1ABipGropeFamily D (a + 2) (a + 3) flipped rA rB →
    Nonempty (Step1ABipGropeFamily D (a + 3) 1 (!flipped) rB rA)) ∧
  (∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG)
    (rA rB : ℕ),
    2 * max rB rA + 1 ≤ 25_000_000_000 →
    Step1ABipGropeFamily D 8 9 true rA rB →
    Nonempty (Step1AHeight9Family D (max rB rA)))

/-! ## Section 2 — 25B-Budget Reduction (`Sub4 + Sub5 + Sub6 → Step1Sub1 & Step1`) -/

/-- Single BKKPR `(a + 1, 1) → (a + 1, a + 2)` raise step under the 25B hop schedule, directly
executing unconditional `step1A_lemma17_4_uncond` followed by `Step1A_Sub4_L17_5_RaiseBSide_25B`. -/
theorem step1A_singleRaise_25B
    (hSub4 : Step1A_Sub4_L17_5_RaiseBSide_25B)
    (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG)
    {a rA rB : ℕ} {flipped : Bool}
    (hle : rB ≤ rA)
    (hbd : 2 * ((8 * rA + 3 * rB + 5) + 4 * (rB + 2 * rA + 1) + 2) + 1 ≤ 25_000_000_000)
    (F : Step1ABipGropeFamily D (a + 1) 1 flipped rA rB) :
    Nonempty (Step1ABipGropeFamily D (a + 1) (a + 2) flipped
      (8 * rA + 3 * rB + 5) ((8 * rA + 3 * rB + 5) + 4 * (rB + 2 * rA + 1) + 2)) := by
  have hbd_sep : 2 * (8 * rA + 3 * rB + 5) + 1 ≤ 25_000_000_000 := by omega
  obtain ⟨sep⟩ := step1A_lemma17_4_uncond hle hbd_sep F
  exact hSub4 ε P OG D a flipped (8 * rA + 3 * rB + 5) (rB + 2 * rA + 1) (by omega) hbd sep

/-- **25B-Budget 2nd-Level Reduction for Pillar 1B Named Sublemma 1A (`P1BDirectV2Step1Sub1_Raise2To7`)**:
wires unconditional `step1A_sub1_initHeight2_uncond` (`Sub1`) and `step1A_lemma17_4_uncond`
(`Sub2 + Sub3`) across the exact 8-round BKKPR leapfrog `step1RaiseHopPairExact`
(`2 * step1Height9HopRadiusExact + 1 = 23_813_705_605 ≤ 25_000_000_000`), invokes
`step1HopRoom_hasControlDiameter_25B` and `step1HopRoom_locallyFinite_25B`, and applies
`Step1A_Sub6_ShellSep9To7`. -/
theorem swarm_p1bDirectV2_step1Sub1_of_sub456_25B
    (hSub4 : Step1A_Sub4_L17_5_RaiseBSide_25B)
    (hSub5 : Step1A_Sub5_ContractSide_25B)
    (hSub6 : Step1A_Sub6_ShellSep9To7) :
    P1BDirectV2Step1Sub1_Raise2To7 := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D
  have hIter : ∀ n : ℕ, n ≤ 7 →
      Nonempty (Step1ABipGropeFamily D (n + 1) 1 (Nat.bodd n)
        (step1RaiseHopPairExact n).1 (step1RaiseHopPairExact n).2) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact step1A_sub1_initHeight2_uncond ε P OG D
    | succ m ih =>
      intro hm
      obtain ⟨Fm⟩ := ih (by omega)
      have hbdm := step1RaiseHopPairExact_budget (n := m) (by omega)
      obtain ⟨Fup⟩ := step1A_singleRaise_25B hSub4 ε P OG D
        (step1RaiseHopPairExact_ge m) hbdm Fm
      cases m with
      | zero =>
        exact ⟨step1A_swap_false Fup⟩
      | succ k =>
        have hbodd : Nat.bodd (k + 2) = !Nat.bodd (k + 1) := by rw [Nat.bodd_succ]
        rw [hbodd]
        have hbd_sub5 :
            2 * max (8 * (step1RaiseHopPairExact (k + 1)).1 + 3 * (step1RaiseHopPairExact (k + 1)).2 + 5)
              ((8 * (step1RaiseHopPairExact (k + 1)).1 + 3 * (step1RaiseHopPairExact (k + 1)).2 + 5) +
                4 * ((step1RaiseHopPairExact (k + 1)).2 + 2 * (step1RaiseHopPairExact (k + 1)).1 + 1) + 2) +
              1 ≤ 25_000_000_000 := by
          dsimp only at hbdm
          omega
        exact hSub5.1 ε P OG D k (Nat.bodd (k + 1)) _ _ hbd_sub5 Fup
  obtain ⟨F7⟩ := hIter 7 le_rfl
  have hbd7 := step1RaiseHopPairExact_budget (n := 7) le_rfl
  obtain ⟨F89⟩ := step1A_singleRaise_25B hSub4 ε P OG D
    (step1RaiseHopPairExact_ge 7) hbd7 F7
  have hbd9 :
      2 * max ((step1RaiseHopPairExact 8).1) ((step1RaiseHopPairExact 8).2) + 1 ≤ 25_000_000_000 := by
    have hge := step1RaiseHopPairExact_ge 8
    have hle := step1Height9HopRadiusExact_le
    dsimp only [step1Height9HopRadiusExact] at hle
    omega
  obtain ⟨F9⟩ := hSub5.2 ε P OG D _ _ hbd9 F89
  exact hSub6 ε P OG D _
    (step1HopRoom_hasControlDiameter_25B D hbd9)
    (step1HopRoom_locallyFinite_25B D hbd9) F9

/-- **Direct Closure of ALL of `P1BDirectV2Step1`** from `Sub4 (25B) + Sub5 (25B) + Sub6`
by pairing with unconditionally closed `swarm_p1b_1B_contract7To5`. -/
theorem swarm_p1bDirectV2_step1_of_sub456_25B
    (hSub4 : Step1A_Sub4_L17_5_RaiseBSide_25B)
    (hSub5 : Step1A_Sub5_ContractSide_25B)
    (hSub6 : Step1A_Sub6_ShellSep9To7) :
    P1BDirectV2Step1 :=
  swarm_p1bDirectV2_step1_of_sublemmas
    ⟨swarm_p1bDirectV2_step1Sub1_of_sub456_25B hSub4 hSub5 hSub6, swarm_p1b_1B_contract7To5⟩

#print axioms swarm_p1bDirectV2_step1Sub1_of_sub456_25B
#print axioms swarm_p1bDirectV2_step1_of_sub456_25B

end Poincare4DModern.Core
