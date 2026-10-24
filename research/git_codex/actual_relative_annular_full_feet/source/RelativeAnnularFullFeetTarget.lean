import RelativeNativeAnnularMain
import NativeAnnularFullDiskTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRelativeAnnularFullFeet
attribute [local instance] ActualFiniteChartRelativeAvoidance.blockTopology
open Set Metric Topology unitInterval
open scoped ContDiff
open GlobalSelfPlumbing (Ambient Plane)
open DifferentialGeometry.Topology (loopCircle)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualTerminalCompactChartCover (nativeBand)
open ActualRelativeNativeAnnularAvoidance (nativeEnds)
open ActualNativeAnnularFullDiskNext (fullBand)

/-- Literal full normal feet of the original annuli, using the original normal coordinates. -/
def normalFeet {n : ℕ} (sign : Fin n → Bool) {κ : Type}
    (k : κ → Fin n) (r s : κ → I) (δ : κ → ℝ) : Set (FiniteKinkPlumbing.Space sign) :=
  ⋃ l, (fullBand sign (k l) (r l) (s l) '' {p | ‖(p.2 : Plane)‖ ≤ δ l ∧ p.1.2 = 0}) ∪
    (fullBand sign (k l) (r l) (s l) '' {p | ‖(p.2 : Plane)‖ ≤ δ l ∧ p.1.2 = 1})

/-- Full closed normal thickening, not just the zero section. -/
def normalBands {n : ℕ} (sign : Fin n → Bool) {κ : Type}
    (k : κ → Fin n) (r s : κ → I) (δ : κ → ℝ) : Set (FiniteKinkPlumbing.Space sign) :=
  ⋃ l, fullBand sign (k l) (r l) (s l) '' {p | ‖(p.2 : Plane)‖ ≤ δ l}

/-- Original annuli thickened by positive derived radii can be moved off the original
arc image with ENTIRE original normal end feet fixed. No radius or successful move is input. -/
def relativeAnnularFullFeetTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (κ : Type) [Finite κ]
    (k : κ → Fin n) (r s : κ → I),
    (∀ l, 0 < (r l : ℝ) ∧ r l < s l ∧ (s l : ℝ) < 1) →
    ∀ (ι : Type) [Finite ι] (c : ι → ChartIndex n)
      (D : ι → Set ℝ) (f : ι → ℝ → Ambient)
      (U : Set (FiniteKinkPlumbing.Space sign)),
      (∀ j, IsCompact (D j)) → (∀ j, ContDiff ℝ ∞ (f j)) →
      (∀ j, f j '' D j ⊆ sourceSet (c j)) → IsOpen U →
      ((⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j))) ∩
        (⋃ l, range (nativeBand sign (k l) (r l) (s l))) ⊆ U) →
      Disjoint (⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j)))
        (nativeEnds sign k r s) →
      ∃ (G : ℝ → FiniteKinkPlumbing.Space sign ≃ₜ FiniteKinkPlumbing.Space sign)
        (K : Set (FiniteKinkPlumbing.Space sign)) (δ : κ → ℝ),
        (∀ l, 0 < δ l ∧ δ l < ExplicitFiniteGeneratorTubes.radius sign (k l)) ∧
        Continuous (fun p : ℝ × FiniteKinkPlumbing.Space sign => G p.1 p.2) ∧
        Continuous (fun p : ℝ × FiniteKinkPlumbing.Space sign => (G p.1).symm p.2) ∧
        G 0 = Homeomorph.refl (FiniteKinkPlumbing.Space sign) ∧
        (∀ t, 1 ≤ t → G t = G 1) ∧ IsCompact K ∧ K ⊆ U ∧
        Disjoint K (normalFeet sign k r s δ) ∧
        (∀ t x, x ∉ K → G t x = x ∧ (G t).symm x = x) ∧
        (∀ t, closure {x | G t x ≠ x} ⊆ K) ∧
        (∀ t x, x ∈ FiniteKinkBoundary.boundarySet sign → G t x = x ∧ (G t).symm x = x) ∧
        (∀ t x, x ∈ normalFeet sign k r s δ → G t x = x ∧ (G t).symm x = x) ∧
        (∀ t l, IsClosedEmbedding (fun p => G t (fullBand sign (k l) (r l) (s l) p))) ∧
        (∀ t l l', k l ≠ k l' → Disjoint
          (range fun p => G t (fullBand sign (k l) (r l) (s l) p))
          (range fun p => G t (fullBand sign (k l') (r l') (s l') p))) ∧
        Disjoint (G 1 '' normalBands sign k r s δ)
          (⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j)))

end Poincare4D.ActualRelativeAnnularFullFeet
