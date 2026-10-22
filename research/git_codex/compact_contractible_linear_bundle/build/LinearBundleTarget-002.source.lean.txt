import Mathlib.Topology.VectorBundle.Constructions
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Complex.Basic

noncomputable section
set_option autoImplicit false
open Bundle Set Topology
universe u v
namespace Poincare4D.CompactContractibleLinearBundle

/-- The original raw vector-bundle target. All linear trivializations and transport
maps are conclusions, never successful raw premises. -/
def compactContractibleLinearTarget : Prop :=
  ∀ (B : Type u) [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [ContractibleSpace B] (E : B → Type v)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℝ ℂ E],
    ∃ e : Trivialization ℂ (π ℂ E), e.baseSet = univ ∧ e.IsLinear ℝ

end Poincare4D.CompactContractibleLinearBundle
