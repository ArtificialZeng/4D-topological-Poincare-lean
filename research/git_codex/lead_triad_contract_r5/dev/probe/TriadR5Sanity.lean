import TriadContractR4Target

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR5

/-- D2' on the standard vertical side. No pointwise fixation premise. -/
structure HorizontalSideMap {P : Type} (S : Set P)
    (f : P × unitInterval → P × unitInterval) : Prop where
  side : ∀ x, x.1 ∈ S → (f x).1 ∈ S
  horizontal : ∀ x, x.1 ∈ S → (f x).1 = x.1
  lower_fixed : ∀ p, f (p,0) = (p,0)

def vertical {P : Type} (c : unitInterval) (x : P × unitInterval) : P × unitInterval :=
  (x.1,c*x.2)

theorem vertical_D2' {P : Type} (S : Set P) (c : unitInterval) :
    HorizontalSideMap S (vertical c) where
  side := by intro x hx; exact hx
  horizontal := by intro x hx; rfl
  lower_fixed := by intro p; simp [vertical]

def compressionFactor (c s : unitInterval) : unitInterval :=
  ⟨(1-(s:ℝ))*(c:ℝ)+(s:ℝ), by
    have hc0 : (0:ℝ) ≤ c := c.property.1
    have hc1 : (c:ℝ) ≤ 1 := c.property.2
    have hs0 : (0:ℝ) ≤ s := s.property.1
    have hs1 : (s:ℝ) ≤ 1 := s.property.2
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs1) hc0) hs0
    · nlinarith⟩

def verticalTransport {P : Type} (c s : unitInterval) :
    P × unitInterval → P × unitInterval := vertical (compressionFactor c s)

theorem verticalTransport_D2' {P : Type} (S : Set P) (c s : unitInterval) :
    HorizontalSideMap S (verticalTransport c s) := vertical_D2' S _

theorem verticalTransport_start {P : Type} (c : unitInterval) (x : P × unitInterval) :
    verticalTransport c 0 x = vertical c x := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    simp [verticalTransport,vertical,compressionFactor]

theorem verticalTransport_end {P : Type} (c : unitInterval) (x : P × unitInterval) :
    verticalTransport c 1 x = x := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    simp [verticalTransport,vertical,compressionFactor]

end Poincare4D.TriadContractR5
