import SameChartLevelCoordinates

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualCriticalSurgeryComplement
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ActualMorseLevelSpheres

variable {n k : ℕ} {hk : k ≤ n} {c : ℝ}
variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel n) H} {f : X → ℝ}

theorem handleHeight_eq_radius_sq (D : MorseChart n k hk c I f) :
    handleHeight D = (handleRadius D)^2 := by
  dsimp [handleHeight,handleRadius]
  ring

def chartComplementRadius (D : MorseChart n k hk c I f) : ℝ :=
  min D.R D.smoothRadius/2

theorem chartComplementRadius_pos (D : MorseChart n k hk c I f) :
    0 < chartComplementRadius D := half_pos (lt_min D.radius_pos D.smoothRadius_pos)

theorem norm_le_chartRadius_of_sq_lt (D : MorseChart n k hk c I f)
    {y : MorseModel n} (hy : morseNorm n y^2 < (chartComplementRadius D)^2) :
    morseNorm n y ≤ D.R := by
  have hpos := chartComplementRadius_pos D
  have hle : chartComplementRadius D ≤ D.R :=
    (half_le_self (lt_min D.radius_pos D.smoothRadius_pos).le).trans (min_le_left _ _)
  have hnorm : 0 ≤ morseNorm n y := norm_nonneg _
  nlinarith

def incomingActualRegion (D : MorseChart n k hk c I f) (ρ : ℝ) : Set (AttachingLevel D) :=
  actualChartRegion D (c-handleHeight D)
    (incomingSet (handleHeight D) ρ (chartComplementRadius D))

def outgoingActualRegion (D : MorseChart n k hk c I f) (ρ : ℝ) : Set (BeltLevel D) :=
  actualChartRegion D (c+(handleRadius D)^2/2)
    (outgoingSet (handleHeight D) ρ (chartComplementRadius D))

theorem incoming_model_radius (D : MorseChart n k hk c I f) {ρ : ℝ}
    (p : SplitModel hk) (hp : p ∈ incomingSet (handleHeight D) ρ (chartComplementRadius D)) :
    morseNorm n (splitRecombine hk p) ≤ D.R := by
  apply norm_le_chartRadius_of_sq_lt D
  rw [morseNorm_splitRecombine_sq]
  exact hp.2.2

theorem outgoing_model_radius (D : MorseChart n k hk c I f) {ρ : ℝ}
    (p : SplitModel hk) (hp : p ∈ outgoingSet (handleHeight D) ρ (chartComplementRadius D)) :
    morseNorm n (splitRecombine hk p) ≤ D.R := by
  apply norm_le_chartRadius_of_sq_lt D
  rw [morseNorm_splitRecombine_sq]
  exact hp.2.2

theorem incoming_model_value (D : MorseChart n k hk c I f) {ρ : ℝ}
    (p : SplitModel hk) (hp : p ∈ incomingSet (handleHeight D) ρ (chartComplementRadius D)) :
    morseNormalForm hk c (splitRecombine hk p) = c-handleHeight D := by
  rw [morseNormalForm_split]
  simp only [splitRecombine,negPart_recombine,posPart_recombine]
  linarith [hp.1]

theorem outgoing_model_value (D : MorseChart n k hk c I f) {ρ : ℝ}
    (p : SplitModel hk) (hp : p ∈ outgoingSet (handleHeight D) ρ (chartComplementRadius D)) :
    morseNormalForm hk c (splitRecombine hk p) = c+(handleRadius D)^2/2 := by
  rw [morseNormalForm_split]
  simp only [splitRecombine,negPart_recombine,posPart_recombine]
  rw [←handleHeight_eq_radius_sq D]
  linarith [hp.1]

/-- Actual SAME original Morse-chart complement crossing. The original lower
c-h and upper c+r²/2 energies remain unchanged. The upper excluded belt radius
is transformed exactly, because these two original energies are asymmetric. -/
def actualMorseComplementHomeomorph (D : MorseChart n k hk c I f) (ρ : ℝ) :
    incomingActualRegion D ρ ≃ₜ outgoingActualRegion D ρ :=
  (sameChartRegionHomeomorph D (incoming_model_radius D) (incoming_model_value D)).symm.trans
    ((splitComplementHomeomorph (attachingHeight_pos D)).trans
      (sameChartRegionHomeomorph D (outgoing_model_radius D) (outgoing_model_value D)))

/-- Literal original inverse-chart formula; this is not an abstract existence
or a homeomorphism of a substitute quotient. -/
theorem actualMorseComplementHomeomorph_apply_val
    (D : MorseChart n k hk c I f) (ρ : ℝ) (x : incomingActualRegion D ρ) :
    (actualMorseComplementHomeomorph D ρ x).val.val =
      D.χ (splitRecombine hk (forward (handleHeight D)
        (splitCoordinates hk (D.χ.symm x.val.val)))) := rfl

theorem actualMorseComplementHomeomorph_symm_apply_val
    (D : MorseChart n k hk c I f) (ρ : ℝ) (x : outgoingActualRegion D ρ) :
    ((actualMorseComplementHomeomorph D ρ).symm x).val.val =
      D.χ (splitRecombine hk (backward (handleHeight D)
        (splitCoordinates hk (D.χ.symm x.val.val)))) := rfl

theorem actualMorseComplement_coordinates (D : MorseChart n k hk c I f)
    (ρ : ℝ) (x : incomingActualRegion D ρ) :
    splitCoordinates hk (D.χ.symm (actualMorseComplementHomeomorph D ρ x).val.val) =
      forward (handleHeight D) (splitCoordinates hk (D.χ.symm x.val.val)) := by
  rw [actualMorseComplementHomeomorph_apply_val,
    D.χ.left_inv (D.closedBall_subset_source _ (outgoing_model_radius D _
      (forward_mem (attachingHeight_pos D) x.property.2))),splitCoordinates_recombine]

theorem actualMorseComplement_morseNorm_sq (D : MorseChart n k hk c I f)
    (ρ : ℝ) (x : incomingActualRegion D ρ) :
    morseNorm n (D.χ.symm (actualMorseComplementHomeomorph D ρ x).val.val)^2 =
      morseNorm n (D.χ.symm x.val.val)^2 := by
  rw [morseNorm_sq_eq_negPart_add_posPart hk,morseNorm_sq_eq_negPart_add_posPart hk]
  have hcoord := actualMorseComplement_coordinates D ρ x
  have h₁ := congrArg (fun p : SplitModel hk => ‖p.1‖^2+‖p.2‖^2) hcoord
  change _ = _ at h₁
  exact h₁.trans (forward_total_norm_sq (attachingHeight_pos D) x.property.2)

/-- Exact original normal-coordinate cutoff transformation. -/
theorem actualMorseComplement_normal_cutoff (D : MorseChart n k hk c I f)
    (ρ : ℝ) (x : incomingActualRegion D ρ) :
    ‖negPart hk (D.χ.symm (actualMorseComplementHomeomorph D ρ x).val.val)‖^2 =
      ‖posPart hk (D.χ.symm x.val.val)‖^2+handleHeight D/2 := by
  have hcoord := congrArg Prod.fst (actualMorseComplement_coordinates D ρ x)
  change negPart hk (D.χ.symm (actualMorseComplementHomeomorph D ρ x).val.val) = _ at hcoord
  rw [hcoord]
  have hn := (forward_norms (attachingHeight_pos D) x.property.2).1
  change ‖_‖ = _ at hn
  have hh := attachingHeight_pos D
  rw [hn,Real.sq_sqrt (by positivity)]
  rfl

end Poincare4D.ActualCriticalSurgeryComplement
