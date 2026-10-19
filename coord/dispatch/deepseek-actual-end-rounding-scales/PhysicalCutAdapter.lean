import ActualEndRoundingScalesContract

noncomputable section
set_option autoImplicit false
open Set Manifold Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualEndRoundingScalesContract
open NativeCriticalAttachment CommonEndCutProducer
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment

/-- The physical end cut can use precisely the rounding crossing level ε.
The auxiliary rounding δ is not substituted for it. This adapter still requires
DS071's missing strict ε bound relative to the ORIGINAL chart. -/
theorem cutData_at_rounding_cut
    {n k : ℕ} {hk : k ≤ n} {c a : ℝ}
    {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : X → ℝ}
    (D D' : MorseChart n k hk c I f) (q : RoundingData D' a)
    (e : unitInterval) (he : 0 < (e : ℝ))
    (hcut : q.ε < handleHeight D / 2)
    (η : ℝ) (hη : 0 < η) :
    ∃ d : CutData, d.E = handleHeight D ∧ d.R = handleRadius D ∧
      d.e = (e : ℝ) ∧ d.δ = q.ε ∧ d.R^2*d.s^2+d.e*d.s < η := by
  exact exists_cutData D e he η q.ε hη q.ε_pos hcut

#print axioms cutData_at_rounding_cut
end Poincare4D.ActualEndRoundingScalesContract
