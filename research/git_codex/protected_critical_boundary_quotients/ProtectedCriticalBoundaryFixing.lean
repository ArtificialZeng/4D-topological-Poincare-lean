import ProtectedCriticalBoundaryQuotients

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ProtectedCriticalBoundaryQuotients
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open HCAllStrataCriticalValueContract NativeComparisonTransport
open FiniteCommonCriticalAttachments ActualAllStrataPairPasting

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c η d : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}

/-- Every actual original bottom lower point at or below the prescribed d is
fixed, by the original physical end embedding's injectivity. -/
theorem bottom_fixes_lower (C : CommonCrossing F c η)
    (hfix : ∀x : C.scales.cut.lowerSet, g x.val≤d →
      (C.homeo (C.scales.cut.lowerCopy x)).val=x.val)
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x) (hg : Continuous g)
    (x : bottomBoundaryLower (T:=C.scales.cut)) (hx : f₀ x.val≤d) :
    (bottomHomeomorph C hbottom hg
      (adjunctionLower (i:=bottomBoundaryFaceInclusion (F:=F) (c:=c))
        (bottomBoundaryAttaching (T:=C.scales.cut) hbottom) x)).val=x.val := by
  apply (isEmbedding_originalBottom (U:=U)).injective
  exact (bottom_lower C hbottom hg x).trans
    (hfix ⟨bottom (U:Set P) x.val, by
      change g (bottom (U:Set P) x.val)≤c-C.scales.cut.δ
      rw [hbottom]
      exact x.property⟩ (by rw [hbottom]; exact hx))

/-- The top statement is on the actual original cap U, not a replacement
ambient P; it also covers an empty cap. -/
theorem top_fixes_lower (C : CommonCrossing F c η)
    (hfix : ∀x : C.scales.cut.lowerSet, g x.val≤d →
      (C.homeo (C.scales.cut.lowerCopy x)).val=x.val)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) (hg : Continuous g)
    (x : topBoundaryLower (T:=C.scales.cut)) (hx : f₁ x.val≤d) :
    (topHomeomorph C htop hg
      (adjunctionLower (i:=topBoundaryFaceInclusion (F:=F) (c:=c))
        (topBoundaryAttaching (T:=C.scales.cut) htop) x)).val=x.val := by
  apply (isEmbedding_originalTop (U:=U)).injective
  exact (top_lower C htop hg x).trans
    (hfix ⟨top (U:Set P) x.val, by
      change g (top (U:Set P) x.val)≤c-C.scales.cut.δ
      rw [htop]
      exact x.property⟩ (by rw [htop]; exact hx))

/-- A protected upper point is PROVED to belong to the original lower cut;
its inverse is the literal lower copy. No lower-cut membership is an input. -/
theorem bottom_inverse_fixes (C : CommonCrossing F c η)
    (hbound : d≤c-C.scales.b)
    (hfix : ∀x : C.scales.cut.lowerSet, g x.val≤d →
      (C.homeo (C.scales.cut.lowerCopy x)).val=x.val)
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x) (hg : Continuous g)
    (y : {x : P // f₀ x≤c+C.scales.b/4}) (hy : f₀ y.val≤d) :
    ∃hlow : f₀ y.val≤c-C.scales.cut.δ,
      (bottomHomeomorph C hbottom hg).symm y=
        adjunctionLower (i:=bottomBoundaryFaceInclusion (F:=F) (c:=c))
          (bottomBoundaryAttaching (T:=C.scales.cut) hbottom) ⟨y.val,hlow⟩ := by
  have hlow : f₀ y.val≤c-C.scales.cut.δ := by
    rw [C.scales.cut_eq]
    linarith [C.scales.positive]
  refine ⟨hlow,?_⟩
  apply (bottomHomeomorph C hbottom hg).injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  exact (bottom_fixes_lower C hfix hbottom hg ⟨y.val,hlow⟩ hy).symm

/-- Actual original-cap analogue of the bottom inverse-fixing statement. -/
theorem top_inverse_fixes (C : CommonCrossing F c η)
    (hbound : d≤c-C.scales.b)
    (hfix : ∀x : C.scales.cut.lowerSet, g x.val≤d →
      (C.homeo (C.scales.cut.lowerCopy x)).val=x.val)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) (hg : Continuous g)
    (y : {x : U // f₁ x≤c+C.scales.b/4}) (hy : f₁ y.val≤d) :
    ∃hlow : f₁ y.val≤c-C.scales.cut.δ,
      (topHomeomorph C htop hg).symm y=
        adjunctionLower (i:=topBoundaryFaceInclusion (F:=F) (c:=c))
          (topBoundaryAttaching (T:=C.scales.cut) htop) ⟨y.val,hlow⟩ := by
  have hlow : f₁ y.val≤c-C.scales.cut.δ := by
    rw [C.scales.cut_eq]
    linarith [C.scales.positive]
  refine ⟨hlow,?_⟩
  apply (topHomeomorph C htop hg).injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  exact (top_fixes_lower C hfix htop hg ⟨y.val,hlow⟩ hy).symm

end Poincare4D.ProtectedCriticalBoundaryQuotients
