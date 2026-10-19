import DifferentialGeometry.Topology.Morse.Attachment.ManifoldHandle
import ActualJointRoundingContract
import InteriorMorseCorrection

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualInteriorModelOnCore

open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeCriticalAttachment

variable {m k : ℕ} {hk : k ≤ m + 1} {c η : ℝ}
  {H : Type} {X : Type} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : X → ℝ}
  {D : MorseChart (m + 1) k hk c I f} {q : RoundingData D η}

theorem continuous_morseNorm (m : ℕ) :
    Continuous (fun y : MorseModel (m + 1) => morseNorm (m + 1) y) := by
  dsimp [morseNorm]
  exact continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal))
    (β := fun _ : Fin (m + 1) => ℝ))

/-- Checkpoint 1 (family): on the open model core, the literal original isotopy
family IS the model family. -/
theorem original_family_on_core (s : ℝ) {y : MorseModel (m + 1)}
    (hy : morseNorm (m + 1) y < q.R₂) :
    morseSublevelIsotopyFamily hk c q.ε q.r q.δ q.R₀ q.R₁ D s (D.χ y) =
      modelSublevelFamily hk c q.ε q.r q.δ q.R₀ q.R₁ s y := by
  have hsrc : y ∈ D.χ.source :=
    D.closedBall_subset_source y (le_of_lt (lt_of_lt_of_le hy q.R₂_le))
  have hleft : D.χ.symm (D.χ y) = y := D.χ.left_inv hsrc
  have hround : morseRoundedFunction hk c q.ε q.r q.δ q.R₀ q.R₁ D (D.χ y) =
      modelRoundedFunction hk c q.ε q.r q.δ q.R₀ q.R₁ (D.χ.symm (D.χ y)) :=
    morseRoundedFunction_eq_model_of_mem_openBall hk c q.ε q.r q.δ q.R₀ q.R₁ q.R₂ D
      q.R₀_R₁ q.R₀_nonneg q.R₁_R₂ q.R₂_le (x := D.χ y) ⟨y, hy, rfl⟩
  have hnorm : f (D.χ y) = morseNormalForm hk c y :=
    D.normalForm_on y (le_of_lt (lt_of_lt_of_le hy q.R₂_le))
  simp only [morseSublevelIsotopyFamily, modelSublevelFamily, hround, hleft, hnorm]

/-- Checkpoint 1 (correction): the literal correction is the model correction. -/
theorem original_correction_on_core (s : ℝ) {y : MorseModel (m + 1)}
    (hy : morseNorm (m + 1) y < q.R₂) :
    ActualInteriorMorseCorrection.interiorCorrection (D := D) (q := q) (D.χ y, s) =
      modelSublevelFamily hk c q.ε q.r q.δ q.R₀ q.R₁ s y -
        (morseNormalForm hk c y - c + q.ε * (1 - 2 * s)) := by
  have hnorm : f (D.χ y) = morseNormalForm hk c y :=
    D.normalForm_on y (le_of_lt (lt_of_lt_of_le hy q.R₂_le))
  rw [show ActualInteriorMorseCorrection.interiorCorrection (D := D) (q := q) (D.χ y, s) =
      morseSublevelIsotopyFamily hk c q.ε q.r q.δ q.R₀ q.R₁ D s (D.χ y) -
        (f (D.χ y) - c + q.ε * (1 - 2 * s)) from rfl,
    original_family_on_core (D := D) (q := q) s hy, hnorm]

/-- The genuine open spatial core. -/
def interiorCore (D : MorseChart (m + 1) k hk c I f) (q : RoundingData D η) : Set X :=
  D.χ '' {z : MorseModel (m + 1) | morseNorm (m + 1) z < q.R₂}

theorem isOpen_interiorCore : IsOpen (interiorCore (D := D) (q := q)) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨y, hy, rfl⟩
  have hsrc : y ∈ D.χ.source :=
    D.closedBall_subset_source y (le_of_lt (lt_of_lt_of_le hy q.R₂_le))
  have hU : {z : MorseModel (m + 1) | morseNorm (m + 1) z < q.R₂} ∈ 𝓝 y :=
    IsOpen.mem_nhds (isOpen_lt (continuous_morseNorm m) continuous_const) hy
  exact D.χ.image_mem_nhds hsrc hU

theorem correctionBall_subset_interiorCore :
    ActualInteriorMorseCorrection.correctionBall (D := D) (q := q) ⊆
      interiorCore (D := D) (q := q) := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, lt_of_le_of_lt hy q.R₁_R₂, rfl⟩

/-- Checkpoint 2: at every core point one spatial neighbourhood works for ALL real
parameters with the literal chart formula. -/
theorem eventually_family_eq_model (x : X) (hx : x ∈ interiorCore (D := D) (q := q)) :
    ∀ᶠ z in 𝓝 x, ∀ s : ℝ,
      morseSublevelIsotopyFamily hk c q.ε q.r q.δ q.R₀ q.R₁ D s z =
        modelSublevelFamily hk c q.ε q.r q.δ q.R₀ q.R₁ s (D.χ.symm z) := by
  filter_upwards [isOpen_interiorCore (D := D) (q := q) |>.mem_nhds hx] with z hz s
  obtain ⟨y, hy, rfl⟩ := hz
  have hleft : D.χ.symm (D.χ y) = y :=
    D.χ.left_inv (D.closedBall_subset_source y (le_of_lt (lt_of_lt_of_le hy q.R₂_le)))
  rw [hleft]
  exact original_family_on_core (D := D) (q := q) s hy

end Poincare4D.ActualInteriorModelOnCore

#print axioms Poincare4D.ActualInteriorModelOnCore.original_family_on_core
#print axioms Poincare4D.ActualInteriorModelOnCore.original_correction_on_core
#print axioms Poincare4D.ActualInteriorModelOnCore.isOpen_interiorCore
#print axioms Poincare4D.ActualInteriorModelOnCore.eventually_family_eq_model
