import ActualMorseComplementChart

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

theorem incomingActualRegion_eq (D : MorseChart n k hk c I f) (ρ : ℝ) :
    incomingActualRegion D ρ =
      {x : AttachingLevel D | x.val ∈ D.χ.target ∧
        ρ^2 < ‖posPart hk (D.χ.symm x.val)‖^2 ∧
        morseNorm n (D.χ.symm x.val)^2 < (chartComplementRadius D)^2} := by
  ext x
  constructor
  · intro hx
    exact ⟨hx.1,hx.2.2.1,by
      rw [morseNorm_sq_eq_negPart_add_posPart hk]
      exact hx.2.2.2⟩
  · rintro ⟨ht,hρ,hL⟩
    have hv := D.normalForm_on _ (norm_le_chartRadius_of_sq_lt D hL)
    rw [D.χ.right_inv ht,morseNormalForm_split,x.property] at hv
    refine ⟨ht,?_,hρ,?_⟩
    · dsimp only [splitCoordinates]
      linarith
    · dsimp only [splitCoordinates]
      rw [←morseNorm_sq_eq_negPart_add_posPart hk]
      exact hL

theorem outgoingActualRegion_eq (D : MorseChart n k hk c I f) (ρ : ℝ) :
    outgoingActualRegion D ρ =
      {x : BeltLevel D | x.val ∈ D.χ.target ∧
        ρ^2+handleHeight D/2 < ‖negPart hk (D.χ.symm x.val)‖^2 ∧
        morseNorm n (D.χ.symm x.val)^2 < (chartComplementRadius D)^2} := by
  ext x
  constructor
  · intro hx
    exact ⟨hx.1,hx.2.2.1,by
      rw [morseNorm_sq_eq_negPart_add_posPart hk]
      exact hx.2.2.2⟩
  · rintro ⟨ht,hρ,hL⟩
    have hv := D.normalForm_on _ (norm_le_chartRadius_of_sq_lt D hL)
    rw [D.χ.right_inv ht,morseNormalForm_split,x.property] at hv
    have hh := handleHeight_eq_radius_sq D
    refine ⟨ht,?_,hρ,?_⟩
    · dsimp only [splitCoordinates]
      linarith
    · dsimp only [splitCoordinates]
      rw [←morseNorm_sq_eq_negPart_add_posPart hk]
      exact hL

theorem isOpen_incomingActualRegion (D : MorseChart n k hk c I f) (ρ : ℝ) :
    IsOpen (incomingActualRegion D ρ) := by
  rw [incomingActualRegion_eq]
  have hO : IsOpen {x : AttachingLevel D | x.val ∈ D.χ.target} :=
    D.χ.open_target.preimage continuous_subtype_val
  have hc : ContinuousOn (fun x : AttachingLevel D => D.χ.symm x.val)
      {x | x.val ∈ D.χ.target} :=
    D.χ.symm.continuousOn_toFun.comp continuous_subtype_val.continuousOn (fun _ hx => hx)
  have hnorm : Continuous (morseNorm n) := continuous_norm.comp (PiLp.continuous_toLp 2 _)
  have hQ : IsOpen {y : MorseModel n | ρ^2 < ‖posPart hk y‖^2 ∧
      morseNorm n y^2 < (chartComplementRadius D)^2} :=
    (isOpen_lt continuous_const ((continuous_posPart hk).norm.pow 2)).inter
      (isOpen_lt (hnorm.pow 2) continuous_const)
  exact hc.isOpen_inter_preimage hO hQ

theorem isOpen_outgoingActualRegion (D : MorseChart n k hk c I f) (ρ : ℝ) :
    IsOpen (outgoingActualRegion D ρ) := by
  rw [outgoingActualRegion_eq]
  have hO : IsOpen {x : BeltLevel D | x.val ∈ D.χ.target} :=
    D.χ.open_target.preimage continuous_subtype_val
  have hc : ContinuousOn (fun x : BeltLevel D => D.χ.symm x.val)
      {x | x.val ∈ D.χ.target} :=
    D.χ.symm.continuousOn_toFun.comp continuous_subtype_val.continuousOn (fun _ hx => hx)
  have hnorm : Continuous (morseNorm n) := continuous_norm.comp (PiLp.continuous_toLp 2 _)
  have hQ : IsOpen {y : MorseModel n | ρ^2+handleHeight D/2 < ‖negPart hk y‖^2 ∧
      morseNorm n y^2 < (chartComplementRadius D)^2} :=
    (isOpen_lt continuous_const ((continuous_negPart hk).norm.pow 2)).inter
      (isOpen_lt (hnorm.pow 2) continuous_const)
  exact hc.isOpen_inter_preimage hO hQ

def incomingActualOpen (D : MorseChart n k hk c I f) (ρ : ℝ) :
    TopologicalSpace.Opens (AttachingLevel D) :=
  ⟨incomingActualRegion D ρ,isOpen_incomingActualRegion D ρ⟩

def outgoingActualOpen (D : MorseChart n k hk c I f) (ρ : ℝ) :
    TopologicalSpace.Opens (BeltLevel D) :=
  ⟨outgoingActualRegion D ρ,isOpen_outgoingActualRegion D ρ⟩

end Poincare4D.ActualCriticalSurgeryComplement
