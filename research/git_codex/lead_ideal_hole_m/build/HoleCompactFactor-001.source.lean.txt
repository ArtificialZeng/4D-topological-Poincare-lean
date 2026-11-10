import HoleQuotientTools
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology

/-- A continuous map of a compact resolution with exactly the fibres of a
continuous surjection induces a homeomorphism onto its image. -/
theorem compact_factor_embedding {A B X : Type} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] [T2Space B] [TopologicalSpace X] [T2Space X]
    (g : A → B) (hg : Continuous g) (hgs : Function.Surjective g)
    (f : A → X) (hf : Continuous f) (hker : ∀ a a', f a = f a' ↔ g a = g a') :
    Topology.IsClosedEmbedding (surjectiveFactor hgs f) := by
  have hB : IsCompact (univ : Set B) := by
    rw [← Set.range_eq_univ.mpr hgs]
    exact isCompact_range hg
  let : CompactSpace B := isCompact_univ_iff.mp hB
  have hgq : IsQuotientMap g := hg.isClosedMap.isQuotientMap hg hgs
  have hfc := continuous_surjectiveFactor hgq hf (fun a a' h => (hker a a').mpr h)
  have hfi := injective_surjectiveFactor hgs f (fun a a' h => (hker a a').mp h)
  exact hfc.isClosedEmbedding hfi

end Poincare4D.IdealDesign.HoleParam
