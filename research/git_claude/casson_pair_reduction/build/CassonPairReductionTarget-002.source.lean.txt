import CandidateTargets
import CountableSphereShrinking

/-!
# LEAD-011 first leaf, frozen target: the §9 relative pair reduction of Theorem 1.1

Freedman (1982), proof of Theorem 1.1, printed pp. 412–413:

> "Consider the proper map of pairs β: CH → CH/{gaps⁺}. Compose with the homeomorphism
> given by Theorem 8.3 to obtain a map of pairs β′: CH → H. Since W ∩ {gaps⁺} = ∅, β | W is a
> homeomorphism and β⁻¹β(W) = W. Delete the attaching regions and form the 1-point
> compactifications … we obtain a map f: S⁴ → S⁴ … f satisfies the hypotheses of Theorem 9.1."

`CompactifiedBetaData T` packages exactly these data for the ACTUAL candidate Casson handle
`CandidateCassonSpace T` (physical boundary deleted, open root attaching region kept) and the
standard open handle `StandardOpenHandle T`:
- the composite map of pairs `β`;
- the protected closed collar `W` on which it is an embedding and which it saturates;
- the one-point compactifications `jX`, `jH` of the attaching-region complements. These carry
  Theorem 2.1 for CH: `CH ∖ ∂⁻CH ≅ ℝ⁴`;
- the compactified map `f`;
- the countable-null condition (finitely many large fibres at every scale);
- nowhere density of the singular values.

None of these is assumed by the target statement. They are the named, still-unproduced inputs
whose producers are the actual design and Theorems 2.1, 5.1, 8.1/8.3 (see casson_lane_plan/PLAN.md).

The frozen target says that such data always yield the full PAIR conclusion `CandidatePairStandard T`,
by the already proved countable-null relative sphere shrinking theorem. This is a conditional
reduction (Core), not Theorem 1.1, not arbitrary Casson standardness, and not the original theorem.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.CassonPairReductionTargets

open Set Topology Function
open Poincare4D.CoreCassonTarget

variable (T : Tree)

/-- The actual candidate Casson handle as a type. -/
abbrev CH := ↥(CandidateCassonSpace T)

/-- The literal open root attaching region inside the actual candidate Casson handle. -/
abbrev CHAttach : Set (CH T) := range (attachingMap T)

/-- The literal attaching region `∂D² × int D²` of the standard open handle. -/
abbrev HAttach : Set (StandardOpenHandle T) := range (standardAttachingMap T)

/-- The actual candidate Casson handle with its attaching region deleted. -/
abbrev CHInterior := {x : CH T // x ∉ CHAttach T}

/-- The standard open handle with its attaching region deleted. -/
abbrev HInterior := {y : StandardOpenHandle T // y ∉ HAttach T}

/-- Freedman pp. 412–413: the compactified β-data on the SAME actual candidate Casson handle.
Every field is a genuine geometric obligation of the design and Theorems 2.1, 5.1 and 8.3. No
homeomorphism of the pair is a field. -/
structure CompactifiedBetaData where
  /-- `β′ = Θ ∘ β : CH → H` with `Θ` from Theorem 8.3. -/
  β : CH T → StandardOpenHandle T
  continuous_β : Continuous β
  surjective_β : Surjective β
  /-- A map of pairs, with the attaching regions saturated. -/
  pair : ∀ x, β x ∈ HAttach T ↔ x ∈ CHAttach T
  /-- The protected collar `W = ∂D² × D² × [0, ε]`, disjoint from all gaps⁺. -/
  collar : Set (CH T)
  isClosed_collar : IsClosed collar
  attach_subset_interior_collar : CHAttach T ⊆ interior collar
  /-- `β | W` is a homeomorphism onto its image. -/
  isEmbedding_collar : IsEmbedding (fun x : collar => β x)
  /-- `β⁻¹ β (W) = W`. -/
  saturated_collar : ∀ x y, y ∈ collar → β x = β y → x ∈ collar
  attach_subset_interior_image : HAttach T ⊆ interior (β '' collar)
  /-- One-point compactifications of the attaching-region complements (Theorem 2.1 for CH). -/
  nX : DiagramSphere
  nH : DiagramSphere
  jX : CHInterior T ≃ₜ {p : DiagramSphere // p ≠ nX}
  jH : HInterior T ≃ₜ {p : DiagramSphere // p ≠ nH}
  /-- The compactified map `f : S⁴ → S⁴`. -/
  f : DiagramSphere → DiagramSphere
  continuous_f : Continuous f
  f_nX : f nX = nH
  f_jX : ∀ x : CHInterior T,
    f (jX x).1 = (jH ⟨β x.1, fun h => x.2 ((pair x.1).1 h)⟩).1
  /-- `{gaps⁺}` is countable-null: finitely many large fibres at every positive scale. -/
  null : ∀ δ : ℝ, 0 < δ → (LargeFiberValues f δ).Finite
  /-- The singular values are nowhere dense (Freedman p. 413). -/
  nowhereDense : IsNowhereDense (SingularValues f)

/-- Frozen raw target of the first Casson-lane leaf: compactified β-data on the actual candidate
Casson handle yield the full pair homeomorphism with the standard open handle. -/
def cassonPairReductionTarget : Prop :=
  ∀ T : Tree, CompactifiedBetaData T → CandidatePairStandard T

end Poincare4D.CassonPairReductionTargets

#check @Poincare4D.CassonPairReductionTargets.CompactifiedBetaData
#print Poincare4D.CassonPairReductionTargets.cassonPairReductionTarget
