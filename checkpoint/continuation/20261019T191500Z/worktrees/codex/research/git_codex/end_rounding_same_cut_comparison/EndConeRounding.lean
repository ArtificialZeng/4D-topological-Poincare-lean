import LowerFixedObstruction

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff
namespace Poincare4D.EndRoundingSameCut
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

variable {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)

/-- Positive radial factor, measured in squared positive radius and in the
original linear inward time. No smooth atlas is changed. -/
def capRatio (y : MorseModel n) : ℝ :=
  smoothCap ε r δ (‖negPart hk y‖^2) /
    modelSharpUnionBound ε r (‖negPart hk y‖^2)

theorem capRatio_pos (hδ : 0 < δ) (hδr : δ < r^2) (y : MorseModel n) :
    0 < capRatio hk ε r δ y := by
  apply div_pos (smoothCap_pos hδ hδr)
  exact modelSharpUnionBound_pos (hr := by intro hr; rw [hr] at hδr; nlinarith)

theorem continuous_capRatio (hδ : 0 < δ) (hδr : δ < r^2) :
    Continuous (capRatio hk ε r δ) := by
  apply Continuous.div
  · exact (smoothCap_contDiff ε r δ).continuous.comp
      ((continuous_norm.comp (continuous_negPart hk)).pow 2)
  · exact continuous_const.max
      (((continuous_norm.comp (continuous_negPart hk)).pow 2).sub continuous_const)
  · intro y
    exact ne_of_gt (modelSharpUnionBound_pos (hr := by
      intro hr; rw [hr] at hδr; nlinarith))

/-- Ambient cone-preserving map. The old base chart remains unchanged;
only its explicit Morse coordinates and physical inward time are used. -/
def coneRound (z : MorseModel n × ℝ) : MorseModel n × ℝ :=
  (modelSharpUnionRound hk ε r δ z.1, capRatio hk ε r δ z.1 * z.2)

def coneUnround (z : MorseModel n × ℝ) : MorseModel n × ℝ :=
  (modelSharpUnionUnround hk ε r δ z.1, (capRatio hk ε r δ z.1)⁻¹ * z.2)

theorem capRatio_round (y : MorseModel n) :
    capRatio hk ε r δ (modelSharpUnionRound hk ε r δ y) = capRatio hk ε r δ y := by
  simp only [capRatio, modelSharpUnionRound_negPart]

theorem capRatio_unround (y : MorseModel n) :
    capRatio hk ε r δ (modelSharpUnionUnround hk ε r δ y) = capRatio hk ε r δ y := by
  simp only [capRatio, modelSharpUnionUnround_negPart]

theorem coneUnround_round (hδ : 0 < δ) (hδr : δ < r^2) (z : MorseModel n × ℝ) :
    coneUnround hk ε r δ (coneRound hk ε r δ z) = z := by
  apply Prod.ext
  · exact modelSharpUnionUnround_round hk ε r δ hδ hδr
  · change (capRatio hk ε r δ (modelSharpUnionRound hk ε r δ z.1))⁻¹ *
      (capRatio hk ε r δ z.1 * z.2) = z.2
    rw [capRatio_round]
    field_simp [ne_of_gt (capRatio_pos hk ε r δ hδ hδr z.1)]

theorem coneRound_unround (hδ : 0 < δ) (hδr : δ < r^2) (z : MorseModel n × ℝ) :
    coneRound hk ε r δ (coneUnround hk ε r δ z) = z := by
  apply Prod.ext
  · exact modelSharpUnionRound_unround hk ε r δ hδ hδr
  · change capRatio hk ε r δ (modelSharpUnionUnround hk ε r δ z.1) *
      ((capRatio hk ε r δ z.1)⁻¹ * z.2) = z.2
    rw [capRatio_unround]
    field_simp [ne_of_gt (capRatio_pos hk ε r δ hδ hδr z.1)]

def coneRoundingHomeomorph (hδ : 0 < δ) (hδr : δ < r^2) :
    (MorseModel n × ℝ) ≃ₜ (MorseModel n × ℝ) where
  toFun := coneRound hk ε r δ
  invFun := coneUnround hk ε r δ
  left_inv := coneUnround_round hk ε r δ hδ hδr
  right_inv := coneRound_unround hk ε r δ hδ hδr
  continuous_toFun := ((continuous_modelSharpUnionRound hk ε r δ hδ hδr).comp
    continuous_fst).prodMk
      (((continuous_capRatio hk ε r δ hδ hδr).comp continuous_fst).mul continuous_snd)
  continuous_invFun := ((continuous_modelSharpUnionUnround hk ε r δ hδ hδr).comp
    continuous_fst).prodMk
      ((((continuous_capRatio hk ε r δ hδ hδr).comp continuous_fst).inv₀
        (fun z => ne_of_gt (capRatio_pos hk ε r δ hδ hδr z.1))).mul continuous_snd)

theorem coneRound_boundary_iff (hδ : 0 < δ) (hδr : δ < r^2) (z : MorseModel n × ℝ) :
    (coneRound hk ε r δ z).2 = 0 ↔ z.2 = 0 := by
  change capRatio hk ε r δ z.1 * z.2 = 0 ↔ _
  simp [ne_of_gt (capRatio_pos hk ε r δ hδ hδr z.1)]

theorem coneRound_nonneg_iff (hδ : 0 < δ) (hδr : δ < r^2) (z : MorseModel n × ℝ) :
    0 ≤ (coneRound hk ε r δ z).2 ↔ 0 ≤ z.2 := by
  exact mul_nonneg_iff_of_pos_left (capRatio_pos hk ε r δ hδ hδr z.1)

/-- The sharp half-ellipsoidal union, with the physical halfspace included. -/
def sharpCone : Set (MorseModel n × ℝ) :=
  {z | 0 ≤ z.2 ∧ ‖posPart hk z.1‖^2+2*z.2 ≤
    modelSharpUnionBound ε r (‖negPart hk z.1‖^2)}

def attachedCone : Set (MorseModel n × ℝ) :=
  {z | 0 ≤ z.2 ∧ ‖posPart hk z.1‖^2+2*z.2 ≤
    smoothCap ε r δ (‖negPart hk z.1‖^2)}

theorem coneRound_mem_iff (hδ : 0 < δ) (hδr : δ < r^2) (z : MorseModel n × ℝ) :
    coneRound hk ε r δ z ∈ attachedCone hk ε r δ ↔ z ∈ sharpCone hk ε r := by
  have hpos := capRatio_pos hk ε r δ hδ hδr z.1
  have hB : 0 < modelSharpUnionBound ε r (‖negPart hk z.1‖^2) :=
    modelSharpUnionBound_pos (hr := by intro hr; rw [hr] at hδr; nlinarith)
  have heq : capRatio hk ε r δ z.1 *
      modelSharpUnionBound ε r (‖negPart hk z.1‖^2) =
      smoothCap ε r δ (‖negPart hk z.1‖^2) := by
    dsimp [capRatio]
    field_simp
  change (0 ≤ (coneRound hk ε r δ z).2 ∧ _) ↔ _
  rw [coneRound_nonneg_iff hk ε r δ hδ hδr z]
  change (0 ≤ z.2 ∧
    ‖posPart hk (modelSharpUnionRound hk ε r δ z.1)‖^2+
      2*(capRatio hk ε r δ z.1*z.2) ≤
      smoothCap ε r δ (‖negPart hk (modelSharpUnionRound hk ε r δ z.1)‖^2)) ↔ _
  rw [modelSharpUnionRound_negPart, modelSharpUnionRound_posPart_norm_sq hk ε r δ hδ hδr]
  change (0 ≤ z.2 ∧ capRatio hk ε r δ z.1*‖posPart hk z.1‖^2+
      2*(capRatio hk ε r δ z.1*z.2) ≤ _) ↔ _
  rw [←heq]
  have hrw : capRatio hk ε r δ z.1*‖posPart hk z.1‖^2+
      2*(capRatio hk ε r δ z.1*z.2) =
      capRatio hk ε r δ z.1*(‖posPart hk z.1‖^2+2*z.2) := by ring
  rw [hrw, mul_le_mul_iff_right₀ hpos]
  rfl

end Poincare4D.EndRoundingSameCut
