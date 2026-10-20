import FlowBandCoordinates

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology TopologicalSpace

namespace Poincare4D.ActualBandAmbientExtension

variable {L J : Type} [TopologicalSpace L] [TopologicalSpace J]

/-- The exact collar extension formula. The inverse uses the same homeomorphism
at the same collar parameter, rather than an independently chosen inverse. -/
def skewHomeomorph (E : ℝ → L ≃ₜ L) (χ : J → ℝ)
    (hχ : Continuous χ)
    (hE : Continuous (fun p : L × ℝ => E p.2 p.1))
    (hEi : Continuous (fun p : L × ℝ => (E p.2).symm p.1)) :
    (L × J) ≃ₜ (L × J) where
  toFun p := (E (χ p.2) p.1,p.2)
  invFun p := ((E (χ p.2)).symm p.1,p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun :=
    (hE.comp (continuous_fst.prodMk (hχ.comp continuous_snd))).prodMk continuous_snd
  continuous_invFun :=
    (hEi.comp (continuous_fst.prodMk (hχ.comp continuous_snd))).prodMk continuous_snd

def triangularCutoff (c δ s : ℝ) : ℝ := max 0 (1-|s-c|/δ)

theorem continuous_triangularCutoff (c δ : ℝ) : Continuous (triangularCutoff c δ) := by
  unfold triangularCutoff
  fun_prop

@[simp] theorem triangularCutoff_center (c δ : ℝ) : triangularCutoff c δ c=1 := by
  simp [triangularCutoff]

theorem triangularCutoff_off {c δ s : ℝ} (hδ : 0<δ)
    (hs : s∉closedBall c δ) : triangularCutoff c δ s=0 := by
  have hs' : δ < |s-c| := by simpa only [mem_closedBall,Real.dist_eq,not_le] using hs
  have hdiv : 1 ≤ |s-c|/δ := (le_div_iff₀ hδ).mpr (by simpa using hs'.le)
  exact max_eq_left (sub_nonpos.mpr hdiv)

theorem exists_closedBall_in_band {a b c : ℝ} (hc : c∈Ioo a b) :
    ∃δ : ℝ,0<δ ∧ closedBall c δ⊆Ioo a b := by
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp isOpen_Ioo c hc
  exact ⟨r/2,half_pos hr,(closedBall_subset_ball (half_lt_self hr)).trans hsub⟩

end Poincare4D.ActualBandAmbientExtension
