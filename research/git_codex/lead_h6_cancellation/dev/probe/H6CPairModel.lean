import H6CPair
/-! Frozen C2 interface only. No model homeomorphism is asserted here. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
namespace Poincare4D.Section10H6
open Section10Skeleton ProperCobordism
variable {P : Type} [TopologicalSpace P] {U : Opens P}

/-- The pair's actual attaching region, read on the top of the original collar. -/
def pairAttachingRegion {Z : RelTriad U} (D : CancellingPresentation Z) (k : Fin D.three) :
    Set Z.lower := {x | D.baseMap (x,1) ∈ pairCarrier D k}

/-- The lens above its actual attaching region. -/
abbrev PairLens {Z : RelTriad U} (D : CancellingPresentation Z) (k : Fin D.three)
    (τ : C(pairAttachingRegion D k,ℝ)) :=
  {p : pairAttachingRegion D k × ℝ // 0 ≤ p.2 ∧ p.2 ≤ τ p.1}

/-- Exact remaining C2 geometry: a relative lens model of the explicit crossing quotient. -/
structure PairLensModel [T2Space P] {Z : RelTriad U} (D : CancellingPresentation Z)
    (k : Fin D.three) where
  height : C(pairAttachingRegion D k,ℝ)
  nonneg : ∀ x, 0 ≤ height x
  zero_iff : ∀ x, height x = 0 ↔ x.val ∈ frontier (pairAttachingRegion D k)
  e : Quotient (pairSetoid D k) ≃ₜ PairLens D k height
  rel : ∀ x : pairAttachingRegion D k,
    e ((pairHomeomorph D k).symm ⟨D.baseMap (x.val,1),x.property⟩) =
      ⟨(x,0),le_rfl,nonneg x⟩
  top : ∀ q, (pairHomeomorph D k q).val ∈ Z.upper ↔ (e q).val.2 = height (e q).val.1

/-- Frozen C2 statement; it supplies only individual pair models, not global assembly. -/
def PairModelStatement : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P] {U : Opens P}
    (Z : RelTriad U), TopCertificate Z → ∀ (D : CancellingPresentation Z) (k : Fin D.three),
      Nonempty (PairLensModel D k)
end Poincare4D.Section10H6
