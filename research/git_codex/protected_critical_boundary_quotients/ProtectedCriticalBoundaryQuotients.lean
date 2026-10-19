import ProtectedCommonCrossing
import BottomCompositeValues
import TopBoundaryQuotient
import OriginalAdjunctionEndRestrictions

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ProtectedCriticalBoundaryQuotients
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open HCAllStrataCriticalValueContract NativeComparisonTransport
open FiniteCommonCriticalAttachments ProtectedFiniteCriticalAttachments
open ActualAllStrataPairPasting

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}

/-- The actual bottom four-dimensional adjunction is sent to the original
bottom upper sublevel using the SAME already produced protected crossing. -/
def bottomHomeomorph (C : CommonCrossing F c η)
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x) (hg : Continuous g) :
    bottomBoundaryAdjunction (T:=C.scales.cut) hbottom ≃ₜ
      {x : P // f₀ x≤c+C.scales.b/4} :=
  (bottomBoundaryAdjunctionHomeomorph C.scales hbottom hg).trans
    ((originalBottomTraceHomeomorph C.scales C.homeo (fun z => (C.ends z).1)).trans
      (originalBottomSublevelHomeomorph C.scales hbottom).symm)

/-- The top construction uses that same crossing and the actual original cap,
without a nonemptiness assumption on the cap. -/
def topHomeomorph (C : CommonCrossing F c η)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) (hg : Continuous g) :
    topBoundaryAdjunction (T:=C.scales.cut) htop ≃ₜ
      {x : U // f₁ x≤c+C.scales.b/4} :=
  (topBoundaryAdjunctionHomeomorph C.scales htop hg).trans
    ((originalTopTraceHomeomorph C.scales C.homeo (fun z => (C.ends z).2)).trans
      (originalTopSublevelHomeomorph C.scales htop).symm)

theorem bottom_point (C : CommonCrossing F c η)
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x) (hg : Continuous g)
    (z : bottomBoundaryAdjunction (T:=C.scales.cut) hbottom) :
    bottom (U:Set P) ((bottomHomeomorph C hbottom hg z).val)=
      (C.homeo ((bottomBoundaryAdjunctionHomeomorph C.scales hbottom hg z).val)).val := by
  have h := congrArg Subtype.val ((originalBottomSublevelHomeomorph C.scales hbottom).apply_symm_apply
    (originalBottomTraceHomeomorph C.scales C.homeo (fun z => (C.ends z).1)
      (bottomBoundaryAdjunctionHomeomorph C.scales hbottom hg z)))
  change bottom (U:Set P) ((bottomHomeomorph C hbottom hg z).val)=
    (C.homeo ((bottomBoundaryAdjunctionHomeomorph C.scales hbottom hg z).val)).val at h
  exact h

theorem top_point (C : CommonCrossing F c η)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) (hg : Continuous g)
    (z : topBoundaryAdjunction (T:=C.scales.cut) htop) :
    top (U:Set P) ((topHomeomorph C htop hg z).val)=
      (C.homeo ((topBoundaryAdjunctionHomeomorph C.scales htop hg z).val)).val := by
  have h := congrArg Subtype.val ((originalTopSublevelHomeomorph C.scales htop).apply_symm_apply
    (originalTopTraceHomeomorph C.scales C.homeo (fun z => (C.ends z).2)
      (topBoundaryAdjunctionHomeomorph C.scales htop hg z)))
  change top (U:Set P) ((topHomeomorph C htop hg z).val)=
    (C.homeo ((topBoundaryAdjunctionHomeomorph C.scales htop hg z).val)).val at h
  exact h

theorem bottom_inverse_point (C : CommonCrossing F c η)
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x) (hg : Continuous g)
    (y : {x : P // f₀ x≤c+C.scales.b/4}) :
    (C.homeo ((bottomBoundaryAdjunctionHomeomorph C.scales hbottom hg
      ((bottomHomeomorph C hbottom hg).symm y)).val)).val=bottom (U:Set P) y.val := by
  have h := bottom_point C hbottom hg ((bottomHomeomorph C hbottom hg).symm y)
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

theorem top_inverse_point (C : CommonCrossing F c η)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) (hg : Continuous g)
    (y : {x : U // f₁ x≤c+C.scales.b/4}) :
    (C.homeo ((topBoundaryAdjunctionHomeomorph C.scales htop hg
      ((topHomeomorph C htop hg).symm y)).val)).val=top (U:Set P) y.val := by
  have h := top_point C htop hg ((topHomeomorph C htop hg).symm y)
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

theorem bottom_lower (C : CommonCrossing F c η)
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x) (hg : Continuous g)
    (x : bottomBoundaryLower (T:=C.scales.cut)) :
    bottom (U:Set P) ((bottomHomeomorph C hbottom hg
      (adjunctionLower (i:=bottomBoundaryFaceInclusion (F:=F) (c:=c))
        (bottomBoundaryAttaching (T:=C.scales.cut) hbottom) x)).val)=
      (C.homeo (C.scales.cut.lowerCopy ⟨bottom (U:Set P) x.val, by
        change g (bottom (U:Set P) x.val)≤c-C.scales.cut.δ
        rw [hbottom]
        exact x.property⟩)).val := by
  rw [bottom_point, bottomBoundaryAdjunctionHomeomorph_lower]

theorem top_lower (C : CommonCrossing F c η)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) (hg : Continuous g)
    (x : topBoundaryLower (T:=C.scales.cut)) :
    top (U:Set P) ((topHomeomorph C htop hg
      (adjunctionLower (i:=topBoundaryFaceInclusion (F:=F) (c:=c))
        (topBoundaryAttaching (T:=C.scales.cut) htop) x)).val)=
      (C.homeo (C.scales.cut.lowerCopy ⟨top (U:Set P) x.val, by
        change g (top (U:Set P) x.val)≤c-C.scales.cut.δ
        rw [htop]
        exact x.property⟩)).val := by
  rw [top_point, topBoundaryAdjunctionHomeomorph_lower]

theorem bottom_cell (C : CommonCrossing F c η)
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x) (hg : Continuous g)
    (q : BottomBoundaryCells (F:=F) (c:=c)) :
    bottom (U:Set P) ((bottomHomeomorph C hbottom hg
      (adjunctionCell (i:=bottomBoundaryFaceInclusion (F:=F) (c:=c))
        (bottomBoundaryAttaching (T:=C.scales.cut) hbottom) q)).val)=
      (C.homeo (C.scales.cut.cellCopy (bottomBoundaryCellInclusion (T:=C.scales.cut) q))).val := by
  rw [bottom_point, bottomBoundaryAdjunctionHomeomorph_cell]

theorem top_cell (C : CommonCrossing F c η)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) (hg : Continuous g)
    (q : TopBoundaryCells (F:=F) (c:=c)) :
    top (U:Set P) ((topHomeomorph C htop hg
      (adjunctionCell (i:=topBoundaryFaceInclusion (F:=F) (c:=c))
        (topBoundaryAttaching (T:=C.scales.cut) htop) q)).val)=
      (C.homeo (C.scales.cut.cellCopy (topBoundaryCellInclusion (T:=C.scales.cut) q))).val := by
  rw [top_point, topBoundaryAdjunctionHomeomorph_cell]

end Poincare4D.ProtectedCriticalBoundaryQuotients
