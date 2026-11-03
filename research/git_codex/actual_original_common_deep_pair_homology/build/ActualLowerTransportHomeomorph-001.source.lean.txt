import CommonDeepPairTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualOriginalCommonDeepPair

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
attribute [local instance] CappedBoundary.cappedChartedSpace
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c ρ : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- The literal lower point in the common-cut source, with identical physical value. -/
def literalLowerToCut (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ) (x : literalLowerCut F A) : A.cut.lowerSet :=
  ⟨x.val.val, by
    change g x.val.val ≤ c-A.cut.δ
    rw [A.cut_eq]
    exact x.property⟩

private theorem inverse_lower_mem [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction ≃ₜ upperCarrier F A) (hg : Continuous g)
    (y : transportedLowerCut F A a) :
    (A.cut.unionHomeomorph hg (a.symm y.val)).val ∈ A.cut.lowerSet := by
  rcases y.property with ⟨z, ⟨x, rfl⟩, hy⟩
  rw [←hy, a.symm_apply_apply, A.cut.unionHomeomorph_lower]
  exact x.property

/-- The inverse reads the actual physical value through the genuine union chart. -/
private def transportedToLiteral [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction ≃ₜ upperCarrier F A) (hg : Continuous g)
    (y : transportedLowerCut F A a) : literalLowerCut F A := by
  let x := (A.cut.unionHomeomorph hg (a.symm y.val)).val
  have hx : g x ≤ c-A.b/4 := by
    have h := inverse_lower_mem F A a hg y
    change g x ≤ c-A.cut.δ at h
    rwa [A.cut_eq] at h
  exact ⟨⟨x, by
    change g x ≤ c+A.b/4
    linarith [A.positive]⟩, hx⟩

/-- An actual homeomorphism between the TWO lower subspaces. No ambient
lower-preserving homeomorphism or equality of those subspaces is asserted. -/
def actualLowerTransport [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction ≃ₜ upperCarrier F A) (hg : Continuous g) :
    literalLowerCut F A ≃ₜ transportedLowerCut F A a where
  toFun x := ⟨a (A.cut.lowerCopy (literalLowerToCut F A x)),
    ⟨A.cut.lowerCopy (literalLowerToCut F A x),
      ⟨literalLowerToCut F A x, rfl⟩, rfl⟩⟩
  invFun := transportedToLiteral F A a hg
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    change (A.cut.unionHomeomorph hg
      (a.symm (a (A.cut.lowerCopy (literalLowerToCut F A x))))).val = x.val.val
    rw [a.symm_apply_apply, A.cut.unionHomeomorph_lower]
    rfl
  right_inv y := by
    rcases y with ⟨y, hy⟩
    rcases hy with ⟨z, ⟨x, rfl⟩, rfl⟩
    apply Subtype.ext
    apply congrArg a
    apply congrArg A.cut.lowerCopy
    apply Subtype.ext
    change (A.cut.unionHomeomorph hg
      (a.symm (a (A.cut.lowerCopy x)))).val = x.val
    rw [a.symm_apply_apply, A.cut.unionHomeomorph_lower]
  continuous_toFun := by
    have hcut : Continuous (literalLowerToCut F A) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact (a.continuous.comp
      ((continuous_adjunctionLower A.cut.inclusion A.cut.attaching).comp hcut)).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp
      ((A.cut.unionHomeomorph hg).continuous.comp
        (a.symm.continuous.comp continuous_subtype_val))

theorem actualLowerTransport_value [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction ≃ₜ upperCarrier F A) (hg : Continuous g)
    (x : literalLowerCut F A) :
    (actualLowerTransport F A a hg x).val =
      a (A.cut.lowerCopy (literalLowerToCut F A x)) := rfl

theorem actualLowerTransport_fixed_deep [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction ≃ₜ upperCarrier F A) (hg : Continuous g)
    (hdeep : ∀x : A.cut.lowerSet, g x.val ≤ c-A.b →
      (a (A.cut.lowerCopy x)).val = x.val)
    (x : deepCut F A) :
    (actualLowerTransport F A a hg ⟨x.val, deepToLiteral F A x.property⟩).val.val =
      x.val.val := by
  exact hdeep (literalLowerToCut F A ⟨x.val, deepToLiteral F A x.property⟩) x.property

#print axioms actualLowerTransport
#print axioms actualLowerTransport_value
#print axioms actualLowerTransport_fixed_deep

end Poincare4D.ActualOriginalCommonDeepPair
