import NativeMultibandAvoidanceMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRelativeNativeAnnularAvoidance
attribute [local instance] ActualFiniteChartRelativeAvoidance.blockTopology
open Set Metric Topology unitInterval
open scoped ContDiff
open GlobalSelfPlumbing (Ambient)
open DifferentialGeometry.Topology (loopCircle)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualTerminalCompactChartCover (nativeBand)

/-- The ENTIRE two original end circles of every band, with their original parameters. -/
def nativeEnds {n : ℕ} (sign : Fin n → Bool) {κ : Type}
    (k : κ → Fin n) (r s : κ → I) : Set (FiniteKinkPlumbing.Space sign) :=
  ⋃ l, (range fun u => nativeBand sign (k l) (r l) (s l) (u,0)) ∪
    (range fun u => nativeBand sign (k l) (r l) (s l) (u,1))

/-- Move the actual annuli relative to BOTH original end circles, comparing
against the ORIGINAL fixed set of arc points. This does NOT require G to fix arc points;
that would prevent removing an existing intersection. Native end separation is explicit. -/
def relativeNativeAnnularTarget : Prop :=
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
        (K : Set (FiniteKinkPlumbing.Space sign)),
        Continuous (fun p : ℝ × FiniteKinkPlumbing.Space sign => G p.1 p.2) ∧
        Continuous (fun p : ℝ × FiniteKinkPlumbing.Space sign => (G p.1).symm p.2) ∧
        G 0 = Homeomorph.refl (FiniteKinkPlumbing.Space sign) ∧
        (∀ t, 1 ≤ t → G t = G 1) ∧ IsCompact K ∧ K ⊆ U ∧
        Disjoint K (nativeEnds sign k r s) ∧
        (∀ t x, x ∉ K → G t x = x ∧ (G t).symm x = x) ∧
        (∀ t, closure {x | G t x ≠ x} ⊆ K) ∧
        (∀ t x, x ∈ FiniteKinkBoundary.boundarySet sign → G t x = x ∧ (G t).symm x = x) ∧
        (∀ t l u, G t (nativeBand sign (k l) (r l) (s l) (u,0)) = nativeBand sign (k l) (r l) (s l) (u,0) ∧
          G t (nativeBand sign (k l) (r l) (s l) (u,1)) = nativeBand sign (k l) (r l) (s l) (u,1)) ∧
        (∀ t l, IsClosedEmbedding (fun p => G t (nativeBand sign (k l) (r l) (s l) p))) ∧
        (∀ t l l', k l ≠ k l' → Disjoint
          (range fun p => G t (nativeBand sign (k l) (r l) (s l) p))
          (range fun p => G t (nativeBand sign (k l') (r l') (s l') p))) ∧
        Disjoint (⋃ l, range fun p => G 1 (nativeBand sign (k l) (r l) (s l) p))
          (⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j)))

end Poincare4D.ActualRelativeNativeAnnularAvoidance
