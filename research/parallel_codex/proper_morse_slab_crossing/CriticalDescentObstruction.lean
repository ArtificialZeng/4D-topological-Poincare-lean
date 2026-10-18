import ClosedHandleRealization

/-! An exact obstruction to the proposed whole-strip unit descent field.
It is impossible at a genuine critical point, independently of completeness. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped Manifold
namespace Poincare4D.ProperMorseSlabCrossing
open DifferentialGeometry.Topology.Morse
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ E H} {f : X→ℝ}

theorem no_unit_descent_at_critical {x : X} (hx : IsCriticalPointAt I f x)
    (v : TangentSpace I x) :
    (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ,ℝ) f x) v)≠-1 := by
  change mfderiv I 𝓘(ℝ,ℝ) f x=0 at hx
  rw [hx]
  norm_num [NormedSpace.fromTangentSpace]

theorem no_strip_unit_descent_of_critical {a b : ℝ} {x : X}
    (hx : IsCriticalPointAt I f x) (hab : f x∈Icc a b) :
    ¬∃v : (y:X)→TangentSpace I y,
      ∀y∈f ⁻¹' Icc a b,
        (NormedSpace.fromTangentSpace (f y)) ((mfderiv I 𝓘(ℝ,ℝ) f y) (v y))=-1 := by
  rintro ⟨v,hv⟩
  exact no_unit_descent_at_critical hx (v x) (hv x hab)
end Poincare4D.ProperMorseSlabCrossing
