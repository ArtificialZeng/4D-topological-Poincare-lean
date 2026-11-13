import H3SanityR4
import RevH3R4Model
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H3.RevH3R4Cellular
open Poincare4D.H2R5 (BlueprintCore)
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E}

-- Literal CellularExportR4 rejects the parity-graded (0,1) cross-X entry.
theorem no_cross_X_two (G : CellularExportR4 Bc)
    (k0 : Fin (Bc.raw.Xhandles 0).two) (k1 : Fin (Bc.raw.Xhandles 1).two) :
    G.toR3.inc (hX2 Bc 0 k0) (hX2 Bc 1 k1) = 0 := by
  by_contra hn
  obtain ⟨i, hi | hi⟩ := G.support _ _ hn
  · obtain ⟨k, hk⟩ := hi.2.1
    simp [rowHandleR4, hX3, hX2] at hk
    rcases hk with ⟨rfl, hk⟩
    cases hk
  · obtain ⟨k, hk⟩ := hi.2.2
    simp [rowHandleR4, hX3, hX2] at hk
    rcases hk with ⟨rfl, hk⟩
    cases hk

theorem model_entry_rejects_export (G : CellularExportR4 Bc)
    (k0 : Fin (Bc.raw.Xhandles 0).two) (k1 : Fin (Bc.raw.Xhandles 1).two)
    (he : G.toR3.inc (hX2 Bc 0 k0) (hX2 Bc 1 k1) = RevH3R4Model.inc 0 1) : False := by
  have hz := no_cross_X_two G k0 k1
  norm_num [RevH3R4Model.inc, hz] at he

-- Even without G.support, the pair fields and tail equations forbid a singular block.
theorem pairs_reject_singular_block (G : CellularExportR4 Bc) (i : ℕ)
    (bad : ¬ Bijective (G.toR3.boundary i)) : False := bad (excisionR4 G i)

example : ¬ IncidenceSupportR4 (fun i : ℕ => ({Sum.inl i} : Set (ℕ ⊕ ℕ)))
    (fun i => {Sum.inr i}) (fun i => i % 2 = 1) SanityR4.reducedIncR4 :=
  SanityR4.review_model_rejectedR4

end Poincare4D.H3.RevH3R4Cellular
#print axioms Poincare4D.H3.excisionR4
#print axioms Poincare4D.H3.RevH3R4Cellular.model_entry_rejects_export
#print axioms Poincare4D.H3.RevH3R4Cellular.pairs_reject_singular_block
