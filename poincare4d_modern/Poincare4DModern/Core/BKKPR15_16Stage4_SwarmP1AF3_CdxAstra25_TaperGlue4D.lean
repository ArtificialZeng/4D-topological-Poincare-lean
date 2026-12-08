import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09C_CloseChildAConcrete4D

/-! Glue the inner taper to the straightened longitude entry on the full handle. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- Smooth extension of two taper charts agreeing on the radial overlap.
The local formulas hold on each radial side, and the global extension equals
the local map on an open neighborhood of the closed handle. -/
theorem cdxAstra25_glue_taper (F_in F_out : Euc4 → Euc4)
    {U_Q : Set Euc4} (hOpen : IsOpen U_Q)
    (hOuter : {z : Euc4 | 29/32 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} ⊆ U_Q)
    (hInCd : ContDiffOn ℝ ∞ F_in {z : Euc4 | ‖euc4FstCLM z‖ < 61/64})
    (hOutCd : ContDiffOn ℝ ∞ F_out U_Q)
    (hOverlap : ∀ z : Euc4, 29/32 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 117/128 →
      F_in z = F_out z) :
    ∃ (F_local F_cap : Euc4 → Euc4) (U_eq : Set Euc4),
      (∀ z, ‖euc4FstCLM z‖ < 117/128 → F_local z = F_in z) ∧
      (∀ z, 29/32 < ‖euc4FstCLM z‖ → F_local z = F_out z) ∧
      ContDiff ℝ ∞ F_cap ∧ IsOpen U_eq ∧
      {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} ⊆ U_eq ∧
      ∀ z ∈ U_eq, F_cap z = F_local z := by
  let f (z : Euc4) := if ‖euc4FstCLM z‖ < 233/256 then F_in z else F_out z
  let I : Set Euc4 := {z | ‖euc4FstCLM z‖ < 117/128}
  let O : Set Euc4 := U_Q ∩ {z | 29/32 < ‖euc4FstCLM z‖}
  have hI : IsOpen I := isOpen_lt euc4FstCLM.continuous.norm continuous_const
  have hO : IsOpen O := hOpen.inter (isOpen_lt continuous_const euc4FstCLM.continuous.norm)
  have hfi (z : Euc4) (hz : ‖euc4FstCLM z‖ < 117/128) : f z = F_in z := by
    dsimp only [f]
    split_ifs with h
    · rfl
    · exact (hOverlap z (by linarith) hz.le).symm
  have hfo (z : Euc4) (hz : 29/32 < ‖euc4FstCLM z‖) : f z = F_out z := by
    dsimp only [f]
    split_ifs with h
    · exact hOverlap z hz.le (by linarith)
    · rfl
  have hCover : {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} ⊆ I ∪ O := by
    intro z hz
    by_cases hr : ‖euc4FstCLM z‖ < 117/128
    · exact Or.inl hr
    · have h29 : 29/32 < ‖euc4FstCLM z‖ := by linarith
      exact Or.inr ⟨hOuter ⟨h29.le,hz⟩,h29⟩
  have hs : ContDiffOn ℝ ∞ f (I ∪ O) := by
    rintro z (hz | hz)
    · have hi : ‖euc4FstCLM z‖ < 117/128 := hz
      have he : f =ᶠ[𝓝 z] F_in := by
        filter_upwards [hI.mem_nhds hz] with z' hz' using hfi z' hz'
      have hcd := hInCd.contDiffAt ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds
        (show ‖euc4FstCLM z‖ < 61/64 by linarith))
      exact (hcd.congr_of_eventuallyEq he).contDiffWithinAt
    · have he : f =ᶠ[𝓝 z] F_out := by
        filter_upwards [hO.mem_nhds hz] with z' hz' using hfo z' hz'.2
      exact ((hOutCd.contDiffAt (hOpen.mem_nhds hz.1)).congr_of_eventuallyEq he).contDiffWithinAt
  obtain ⟨g,U,hg,hU,hKU,he⟩ := r2b_09c_exists_global_extension (hI.union hO) hCover hs
  exact ⟨f,g,U,hfi,hfo,hg,hU,hKU,he⟩

#print axioms cdxAstra25_glue_taper
end Poincare4DModern.Core
