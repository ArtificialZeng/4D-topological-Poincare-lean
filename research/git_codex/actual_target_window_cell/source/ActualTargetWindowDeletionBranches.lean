import ActualTargetWindowArchAProfile

/-! Original tube longitude branches in the literal short target window. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualSignedRamifiedDesignBridge

/-- The actual tube over the short window is on the floor-side A interval
or its already-proved reflected B interval. This is recovered from the original
piecewise chart and angle equality, not supplied as a classification certificate. -/
theorem tube_core_window_cases {u : Real.Angle} {ζ : ℂ} {θ : ℝ}
    (hw : θ ∈ windowInterval) (hang : (tubeChart (u, ζ)).1 = (θ : Real.Angle)) :
    (∃ σ : ℝ, sI ≤ σ ∧ σ ≤ sIII ∧ u = (σ : Real.Angle)) ∨
    (∃ σ : ℝ, sI ≤ σ ∧ σ ≤ sIII ∧ u = ((cA + cB - σ : ℝ) : Real.Angle)) := by
  have hp := Real.two_le_pi
  change thF' ≤ θ ∧ θ ≤ 2 * Real.pi + 1 / 4 at hw
  have hu : u = ((sOf u : ℝ) : Real.Angle) := (coe_sOf u).symm
  rw [hu] at hang
  rcases sOf_cases u with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
  · rw [tubeChart_arcI_fst a1 a2] at hang
    obtain ⟨b1, b2⟩ := ΘI_mem a1 a2
    rcases coe_eq_cases hang (by unfold thF' at hw; linarith)
      (by unfold thF' at hw; linarith) with he | he | he
    · right
      let σ := cA + cB - sOf u - 2 * Real.pi
      refine ⟨σ, ?_, ?_, ?_⟩
      · dsimp [σ]; rw [cA_add_cB]
        unfold ΘI at he; unfold sI
        linarith [hw.2]
      · dsimp [σ]; rw [cA_add_cB]
        unfold sW4 at a1; unfold sIII
        linarith
      · rw [show cA + cB - σ = sOf u + 2 * Real.pi by dsimp [σ]; ring,
          Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
        exact hu
    · left
      refine ⟨sOf u, ?_, a2.le.trans (sW1_lt_sW2.le.trans sW2_lt_sIII.le), hu⟩
      unfold ΘI at he; unfold sI thF' at *
      linarith [hw.1]
    · exfalso
      unfold thF' at hw
      linarith
  · exact Or.inl ⟨sOf u, sI_lt_sW1.le.trans a1, a2.trans sW2_lt_sIII.le, hu⟩
  · rw [tubeChart_arcIII_fst a1 a2] at hang
    obtain ⟨b1, b2⟩ := ΘIII_mem a1 a2
    rcases coe_eq_cases hang (by unfold thF' at hw; linarith)
      (by unfold thF' at hw; linarith) with he | he | he
    · right
      let σ := cA + cB - sOf u
      refine ⟨σ, ?_, ?_, ?_⟩
      · dsimp [σ]; rw [cA_add_cB]
        unfold sW3 at a2; unfold sI
        linarith
      · dsimp [σ]; rw [cA_add_cB]
        unfold ΘIII at he; unfold sIII
        linarith [hw.2]
      · rw [show cA + cB - σ = sOf u by dsimp [σ]; ring]
        exact hu
    · left
      refine ⟨sOf u, sI_lt_sW1.le.trans (sW1_lt_sW2.le.trans a1.le), ?_, hu⟩
      unfold ΘIII at he; unfold sIII thF' at *
      linarith [hw.1]
    · exfalso
      unfold thF' at hw
      linarith
  · right
    let σ := cA + cB - sOf u
    have h1 : sW1 ≤ σ := by
      dsimp [σ]; rw [cA_add_cB]
      unfold sW1 sW4 at *; linarith
    have h2 : σ ≤ sW2 := by
      dsimp [σ]; rw [cA_add_cB]
      unfold sW2 sW3 at *; linarith
    refine ⟨σ, sI_lt_sW1.le.trans h1, h2.trans sW2_lt_sIII.le, ?_⟩
    rw [show cA + cB - σ = sOf u by dsimp [σ]; ring]
    exact hu

end Poincare4D.ActualBoundaryPsi.TargetWindowCell
