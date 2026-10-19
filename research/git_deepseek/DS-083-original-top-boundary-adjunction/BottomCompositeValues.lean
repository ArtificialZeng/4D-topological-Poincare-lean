import OriginalBoundaryAdjunction

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualAllStrataPairPasting
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open HCCommonEndCutContract
open ActualJointGlobalRegularFamily ActualJointUpperTransport HCAllStrataCriticalValueContract
open NativeComparisonTransport
open Poincare4D.AllStrataPairBoundaryPreservation

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c η ρ : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- The bottom-embedding stage keeps the literal original point: its value is
the actual original bottom inclusion of the underlying original point. -/
theorem bottomBoundaryEmbedHomeomorph_apply
    (T : CutFamily F c η)
    (y : {y : P // y ∈ bottomBoundaryLower (T:=T) ∪
      range (bottomBoundaryCellMap (T:=T))}) :
    (bottomBoundaryEmbedHomeomorph (T:=T) y).val =
      bottom (U:Set P) y.val := by
  simp [bottomBoundaryEmbedHomeomorph, subtypeInterHomeomorph,
    originalBottomEndHomeomorph_apply]

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The trace-union stage is literally the restriction of the actual original
union homeomorphism `A.cut.unionHomeomorph`, so its underlying cylinder value
is that union value. -/
theorem bottomBoundaryTraceUnionHomeomorph_val
    (A : JointRoundings F c ρ) (hg : Continuous g)
    (z : {z : A.cut.adjunction // originalBottomTrace A z}) :
    (bottomBoundaryTraceUnionHomeomorph A hg z).val =
      (A.cut.unionHomeomorph hg z.val).val := rfl

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Inverse value of the trace-union stage: applying the actual original union
homeomorphism to the underlying point of the inverse trace map returns the
literal trace-restricted cylinder point. -/
theorem bottomBoundaryTraceUnionHomeomorph_symm_union
    (A : JointRoundings F c ρ) (hg : Continuous g)
    (w : {w : CappedCylinder (U:Set P) //
      w ∈ (A.cut.lowerSet ∪ range A.cut.allCellMap) ∧
      w ∈ range (bottom (U:Set P))}) :
    (A.cut.unionHomeomorph hg
      ((bottomBoundaryTraceUnionHomeomorph A hg).symm w).val).val = w.val := by
  have h := congrArg Subtype.val
    (Homeomorph.apply_symm_apply (bottomBoundaryTraceUnionHomeomorph A hg) w)
  rwa [bottomBoundaryTraceUnionHomeomorph_val] at h

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The complete composite bottom-boundary homeomorphism has the literal
original union value `bottom U` of the first-stage real point.  This is the
actual value through all four construction stages, not only the first. -/
theorem bottomBoundaryAdjunctionHomeomorph_union_val
    (A : JointRoundings F c ρ)
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x) (hg : Continuous g)
    (z : bottomBoundaryAdjunction (T:=A.cut) hbottom) :
    (A.cut.unionHomeomorph hg
      ((bottomBoundaryAdjunctionHomeomorph A hbottom hg z).val)).val =
      bottom (U:Set P)
        ((bottomBoundaryUnionHomeomorph (T:=A.cut) hbottom hg z)).val := by
  rw [bottomBoundaryAdjunctionHomeomorph]
  simp only [Homeomorph.trans_apply]
  rw [bottomBoundaryTraceUnionHomeomorph_symm_union]
  exact bottomBoundaryEmbedHomeomorph_apply (T:=A.cut) _

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- CP1, complete composite lower-copy formula: the genuine bottom boundary
adjunction homeomorphism sends the literal lower copy to the actual original
adjunction lower copy of the original bottom point. -/
theorem bottomBoundaryAdjunctionHomeomorph_lower
    (A : JointRoundings F c ρ)
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x) (hg : Continuous g)
    (x : bottomBoundaryLower (T:=A.cut)) :
    (bottomBoundaryAdjunctionHomeomorph A hbottom hg
      (adjunctionLower (i:=bottomBoundaryFaceInclusion (F:=F) (c:=c))
        (bottomBoundaryAttaching (T:=A.cut) hbottom) x)).val =
      A.cut.lowerCopy ⟨bottom (U:Set P) x.val, by
        change g (bottom (U:Set P) x.val) ≤ c-A.cut.δ
        rw [hbottom]
        exact x.property⟩ := by
  refine (A.cut.unionHomeomorph hg).injective ?_
  apply Subtype.ext
  rw [bottomBoundaryAdjunctionHomeomorph_union_val]
  rw [A.cut.unionHomeomorph_lower]
  rw [bottomBoundaryUnionHomeomorph_lower]

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- CP1, complete composite whole-cell-copy formula: the genuine bottom
boundary adjunction homeomorphism sends the literal zero-time cell copy to
the actual original adjunction whole-cell copy of the same original cell. -/
theorem bottomBoundaryAdjunctionHomeomorph_cell
    (A : JointRoundings F c ρ)
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x) (hg : Continuous g)
    (q : BottomBoundaryCells (F:=F) (c:=c)) :
    (bottomBoundaryAdjunctionHomeomorph A hbottom hg
      (adjunctionCell (i:=bottomBoundaryFaceInclusion (F:=F) (c:=c))
        (bottomBoundaryAttaching (T:=A.cut) hbottom) q)).val =
      A.cut.cellCopy (bottomBoundaryCellInclusion (T:=A.cut) q) := by
  refine (A.cut.unionHomeomorph hg).injective ?_
  apply Subtype.ext
  rw [bottomBoundaryAdjunctionHomeomorph_union_val]
  rw [A.cut.unionHomeomorph_cell]
  rw [bottomBoundaryUnionHomeomorph_cell]
  exact bottom_bottomBoundaryCellMap (T:=A.cut) q

end Poincare4D.ActualAllStrataPairPasting
