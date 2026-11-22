import B2CNativeSwapAdapter
import B2CStatementsR2

set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport CountableMorseSupplier
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {Z : RelTriad U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The actual height support of the accepted rearrangement formula is legal
as soon as the actual trajectory cutoff has zero germ on the excluded region
in its active height window. The original theorem already handles the two
physical ends. -/
theorem native_rearrangement_support_in_collar_room
    {D : BoundaryData Z} {S : MorseState D} {f₀ : P → ℝ} {f₁ : U → ℝ}
    (original : OriginalMorseData U S.f f₀ f₁)
    {a b a₃ b₃ : ℝ} {μ : W U → ℝ} {ρ : ℝ → ℝ}
    (hμB : ∀ x ∈ nativeModel.boundary (W U), S.f x ∈ Ioo a b → ∀ᶠ y in 𝓝 x, μ y = 0)
    (hμRoom : ∀ x ∉ originalCancellationRoom D, S.f x ∈ Ioo a b →
      ∀ᶠ y in 𝓝 x, μ y = 0)
    (hρid : ∀ t, t ∉ Ioo a₃ b₃ → ρ t = t)
    (h₃ : a < a₃ ∧ b₃ < b) :
    let g := Rearrange.rearranged S.f μ ρ
    let K := tsupport (fun x => g x - S.f x)
    IsCompact K ∧ K ⊆ originalCancellationRoom D ∧
      (∀ x ∈ K, nativeModel.IsInteriorPoint x) ∧ EqOn g S.f Kᶜ := by
  let g := Rearrange.rearranged S.f μ ρ
  let K := tsupport (fun x => g x - S.f x)
  obtain ⟨hK,_,hKi,hEq⟩ := native_rearrangement_compact_interior_support original hμB hρid h₃
  refine ⟨hK,?_ ,hKi,hEq⟩
  intro x hx
  by_contra h
  have hnot : x ∉ K := by
    change x ∉ tsupport (fun y => g y - S.f y)
    rw [notMem_tsupport_iff_eventuallyEq]
    by_cases hxBand : S.f x ∈ Ioo a b
    · filter_upwards [hμRoom x h hxBand] with y hy
      simp only [g,Rearrange.rearranged_apply,hy,zero_mul,add_zero,sub_self,Pi.zero_apply]
    · filter_upwards [Rearrange.rearranged_eventuallyEq_of_notMem
        original.smooth.continuous hρid h₃ hxBand] with y hy
      exact sub_eq_zero.mpr hy
  exact hnot hx

end Poincare4D.B2S
