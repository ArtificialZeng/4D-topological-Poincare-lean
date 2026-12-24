import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_SeamLocality5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_NeckLocality5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Abstract the outcome of the actual slide construction behind its full
locality and tube equalities. The caller can eliminate the existential without
repeatedly unfolding the 5D slide. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop

set_option maxHeartbeats 1800000 in
theorem exists_step2_neckSlideHalf5D
    {W_hi M_mid M₁ κ : Type}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (Tnew : κ → (unitSphere 3 × Metric.closedBall (0:Euc 2) 2) → M_mid)
    (hcont : ∀ j, Continuous (Tnew j)) (hinj : ∀ j, Function.Injective (Tnew j))
    (hdisj : Pairwise (Disjoint on fun j => Set.range (Tnew j)))
    (hlf : LocallyFinite (fun j => Set.range (Tnew j)))
    (hinact : ∀ j, j ∉ S_active → Tnew j = H.hiTube j)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (htubes : ∀ j (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0:Euc 2) 2),
      ∃ hmem : H.hi.botEmb (Tnew j q) ∈ UpperHalfPeeledSlice H S_active,
        (Φ.homeo 1 ⟨H.hi.botEmb (Tnew j q),hmem⟩).1 = H.hi.botEmb (H.hiTube j q)) :
    ∃ H4 : RegularUpper3Half5D W_hi M_mid M₁ κ,
      H4.hi.botEmb = H.hi.botEmb ∧ H4.hi_r₀ = H.hi_r₀ ∧
      H4.hiTube = Tnew ∧
      (∀ j, j ∈ S_active → H4.hiBelt3 j = H.hiBelt3 j) ∧
      (∀ j, j ∉ S_active → H4.hi.H3 j = H.hi.H3 j ∧
        ∀ q : ModelH3, ((H4.hi.h3Chart j).symm q).1 = ((H.hi.h3Chart j).symm q).1) ∧
      (∀ m₁ (s : unitInterval), s₀ ≤ s.1 →
        (H4.hi.collarHiHomeo.symm (m₁,s)).1 = (H.hi.collarHiHomeo.symm (m₁,s)).1) ∧
      (∀ m₁ (hm₁ : m₁ ∈ (⋃ j ∈ S_active, U_top H j)ᶜ),
        (∀ t : unitInterval,
          Φ.homeo t ⟨(H.hi.collarHiHomeo.symm (m₁,0)).1, collarZero_mem_peeledSlice H S_active hm₁⟩ =
            ⟨(H.hi.collarHiHomeo.symm (m₁,0)).1, collarZero_mem_peeledSlice H S_active hm₁⟩) →
        ∀ s : unitInterval,
          (H4.hi.collarHiHomeo.symm (m₁,s)).1 = (H.hi.collarHiHomeo.symm (m₁,s)).1) := by
  refine ⟨slideUpperHalf_5d H S_active hs₀0 hs₀1 Tnew hcont hinj hdisj hlf hinact Φ htubes,
    rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact slideUpperHalf_5d_hiBelt3_active_local H S_active hs₀0 hs₀1 Tnew hcont hinj hdisj hlf hinact Φ htubes hj
  · intro j hj
    exact slideUpperHalf_5d_H3_not_mem_local H S_active hs₀0 hs₀1 Tnew hcont hinj hdisj hlf hinact Φ htubes hj
  · intro m₁ s hs
    exact slideUpperHalf_5d_collarHi_high H S_active hs₀0 hs₀1 Tnew hcont hinj hdisj hlf hinact Φ htubes m₁ s hs
  · intro m₁ hm₁ hfix s
    exact slideUpperHalf_5d_collarHi_outside_local H S_active hs₀0 hs₀1 Tnew hcont hinj hdisj hlf hinact Φ htubes hm₁ hfix s

#print axioms exists_step2_neckSlideHalf5D
end Poincare4DModern.Outer
