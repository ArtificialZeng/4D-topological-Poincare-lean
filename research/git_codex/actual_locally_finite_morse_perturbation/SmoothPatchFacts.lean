import LocallyFiniteRealPasting
import LocalShiftShape

noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Topology Manifold ContDiff

namespace Poincare4D.ActualLocallyFiniteMorsePerturbation
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

variable {ι E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}
variable (f : M→ℝ) (piece : ι→M→ℝ) (K : ι→Set M)
  (hLF : LocallyFinite K) (hclosed : ∀i,IsClosed (K i))
  (hdis : Pairwise (fun i j=>Disjoint (K i) (K j)))
  (heq : ∀i,EqOn (piece i) f (K i)ᶜ)

include hLF hclosed hdis heq

/-- The actual LF function is smooth by proved local germs, including at support frontiers. -/
theorem patchFunction_contMDiff (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f)
    (hp : ∀i,ContMDiff I 𝓘(ℝ,ℝ) ∞ (piece i)) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (patchFunction f piece K) := by
  intro x
  rcases patchFunction_local_germ f piece K hLF hclosed hdis heq x with ⟨i,hi⟩|h
  · exact (hp i x).congr_of_eventuallyEq hi
  · exact (hf x).congr_of_eventuallyEq h

theorem patchFunction_critical_iff
    (hcrit : ∀i x,IsCriticalPointAt I (piece i) x ↔ IsCriticalPointAt I f x) (x : M) :
    IsCriticalPointAt I (patchFunction f piece K) x ↔ IsCriticalPointAt I f x := by
  rcases patchFunction_local_germ f piece K hLF hclosed hdis heq x with ⟨i,hi⟩|h
  · exact (MonotoneShift.isCriticalPointAt_congr_nhds hi).trans (hcrit i x)
  · exact MonotoneShift.isCriticalPointAt_congr_nhds h

theorem patchFunction_morse
    (hf : ∀x,IsCriticalPointAt I f x → IsNondegenerateCriticalPointAt I f x)
    (hp : ∀i x,IsCriticalPointAt I (piece i) x → IsNondegenerateCriticalPointAt I (piece i) x) :
    ∀x,IsCriticalPointAt I (patchFunction f piece K) x →
      IsNondegenerateCriticalPointAt I (patchFunction f piece K) x := by
  intro x hc
  rcases patchFunction_local_germ f piece K hLF hclosed hdis heq x with ⟨i,hi⟩|h
  · exact (MonotoneShift.isNondegenerateCriticalPointAt_congr_nhds hi).mpr
      (hp i x ((MonotoneShift.isCriticalPointAt_congr_nhds hi).mp hc))
  · exact (MonotoneShift.isNondegenerateCriticalPointAt_congr_nhds h).mpr
      (hf x ((MonotoneShift.isCriticalPointAt_congr_nhds h).mp hc))

theorem patchFunction_index_eq
    (hindex : ∀i x,IsCriticalPointAt I f x → morseIndex I (piece i) x=morseIndex I f x)
    (x : M) (hc : IsCriticalPointAt I f x) :
    morseIndex I (patchFunction f piece K) x=morseIndex I f x := by
  rcases patchFunction_local_germ f piece K hLF hclosed hdis heq x with ⟨i,hi⟩|h
  · exact (MonotoneShift.morseIndex_congr_nhds hi).trans (hindex i x hc)
  · exact MonotoneShift.morseIndex_congr_nhds h

end Poincare4D.ActualLocallyFiniteMorsePerturbation
