import ActualMorseInputs
import DifferentialGeometry.Topology.Morse.Strip.Defs

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRelativeIndexOrdering
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- Genuine original compact native Morse strip. This does not add the
Boundaryless instance required by the reference ordering producer. -/
theorem original_morse_strip (D : OriginalMorseData U g f₀ f₁)
    {a b : ℝ} (hab : a<b)
    (ha : RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) a)
    (hb : RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) b) :
    MorseStrip nativeModel g a b := by
  refine ⟨D.smooth,hab,?_,?_,fun x _ hc=>D.morse x hc⟩
  · exact (D.sublevels b).of_isClosed_subset
      (isClosed_Icc.preimage D.smooth.continuous) (fun x hx=>hx.2)
  · intro x hx
    exact hx.elim (fun h=>ha.1 x h) (fun h=>hb.1 x h)

/-- All actual native critical points lie outside the original protected
boundary neighborhood, and hence in the actual native interior. -/
theorem original_critical_interior (D : OriginalMorseData U g f₀ f₁)
    (x : CappedCylinder (U:Set P)) (hc : IsCriticalPointAt nativeModel g x) :
    x∉D.neighborhood ∧ nativeModel.IsInteriorPoint x := by
  have hn : x∉D.neighborhood := fun hx=>D.noncritical x hx hc
  refine ⟨hn,?_⟩
  rcases nativeModel.isInteriorPoint_or_isBoundaryPoint x with hi|hb
  · exact hi
  · exact (hn (D.boundary_in hb)).elim

/-- What IS compact in the true boundaryless-interior candidate: the
finite actual critical set, not the entire original punctured slab. -/
theorem original_critical_set_compact (D : OriginalMorseData U g f₀ f₁) (a b : ℝ) :
    IsCompact {x | g x∈Icc a b ∧ IsCriticalPointAt nativeModel g x} := by
  have hcompact : IsCompact (g ⁻¹' Icc a b) :=
    (D.sublevels b).of_isClosed_subset
      (isClosed_Icc.preimage D.smooth.continuous) (fun x hx=>hx.2)
  exact (D.finite (g ⁻¹' Icc a b) hcompact).isCompact

end Poincare4D.ActualRelativeIndexOrdering
