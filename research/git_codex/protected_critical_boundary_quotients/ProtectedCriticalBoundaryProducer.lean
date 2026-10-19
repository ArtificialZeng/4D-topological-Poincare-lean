import ProtectedCriticalBoundaryFixing

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ProtectedCriticalBoundaryQuotients
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open HCAllStrataCriticalValueContract NativeComparisonTransport
open FiniteCommonCriticalAttachments ProtectedFiniteCriticalAttachments ActualAllStrataPairPasting

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}

/-- Output certificates for the SAME actual protected critical crossing and
both genuine original four-dimensional boundary quotients. None of these maps
or fixing properties is an extra input of the original-data producer below. -/
structure BoundaryComparison (C : CommonCrossing F c η) (d : ℝ)
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) (hg : Continuous g) where
  protected_cut : d≤c-C.scales.b
  bottomMap : bottomBoundaryAdjunction (T:=C.scales.cut) hbottom ≃ₜ
    {x : P // f₀ x≤c+C.scales.b/4}
  topMap : topBoundaryAdjunction (T:=C.scales.cut) htop ≃ₜ
    {x : U // f₁ x≤c+C.scales.b/4}
  bottomMap_eq : bottomMap=bottomHomeomorph C hbottom hg
  topMap_eq : topMap=topHomeomorph C htop hg
  bottom_points : ∀z, bottom (U:Set P) (bottomMap z).val=
    (C.homeo ((bottomBoundaryAdjunctionHomeomorph C.scales hbottom hg z).val)).val
  top_points : ∀z, top (U:Set P) (topMap z).val=
    (C.homeo ((topBoundaryAdjunctionHomeomorph C.scales htop hg z).val)).val
  bottom_inverse_points : ∀y,
    (C.homeo ((bottomBoundaryAdjunctionHomeomorph C.scales hbottom hg (bottomMap.symm y)).val)).val=
      bottom (U:Set P) y.val
  top_inverse_points : ∀y,
    (C.homeo ((topBoundaryAdjunctionHomeomorph C.scales htop hg (topMap.symm y)).val)).val=
      top (U:Set P) y.val
  bottom_lower_points : ∀x : bottomBoundaryLower (T:=C.scales.cut),
    bottom (U:Set P) (bottomMap
      (adjunctionLower (i:=bottomBoundaryFaceInclusion (F:=F) (c:=c))
        (bottomBoundaryAttaching (T:=C.scales.cut) hbottom) x)).val=
      (C.homeo (C.scales.cut.lowerCopy ⟨bottom (U:Set P) x.val, by
        change g (bottom (U:Set P) x.val)≤c-C.scales.cut.δ
        rw [hbottom]
        exact x.property⟩)).val
  top_lower_points : ∀x : topBoundaryLower (T:=C.scales.cut),
    top (U:Set P) (topMap
      (adjunctionLower (i:=topBoundaryFaceInclusion (F:=F) (c:=c))
        (topBoundaryAttaching (T:=C.scales.cut) htop) x)).val=
      (C.homeo (C.scales.cut.lowerCopy ⟨top (U:Set P) x.val, by
        change g (top (U:Set P) x.val)≤c-C.scales.cut.δ
        rw [htop]
        exact x.property⟩)).val
  bottom_cell_points : ∀q : BottomBoundaryCells (F:=F) (c:=c),
    bottom (U:Set P) (bottomMap
      (adjunctionCell (i:=bottomBoundaryFaceInclusion (F:=F) (c:=c))
        (bottomBoundaryAttaching (T:=C.scales.cut) hbottom) q)).val=
      (C.homeo (C.scales.cut.cellCopy (bottomBoundaryCellInclusion (T:=C.scales.cut) q))).val
  top_cell_points : ∀q : TopBoundaryCells (F:=F) (c:=c),
    top (U:Set P) (topMap
      (adjunctionCell (i:=topBoundaryFaceInclusion (F:=F) (c:=c))
        (topBoundaryAttaching (T:=C.scales.cut) htop) q)).val=
      (C.homeo (C.scales.cut.cellCopy (topBoundaryCellInclusion (T:=C.scales.cut) q))).val
  bottom_fixed : ∀x : bottomBoundaryLower (T:=C.scales.cut), f₀ x.val≤d →
    (bottomMap (adjunctionLower (i:=bottomBoundaryFaceInclusion (F:=F) (c:=c))
      (bottomBoundaryAttaching (T:=C.scales.cut) hbottom) x)).val=x.val
  top_fixed : ∀x : topBoundaryLower (T:=C.scales.cut), f₁ x.val≤d →
    (topMap (adjunctionLower (i:=topBoundaryFaceInclusion (F:=F) (c:=c))
      (topBoundaryAttaching (T:=C.scales.cut) htop) x)).val=x.val
  bottom_inverse_fixed : ∀y : {x : P // f₀ x≤c+C.scales.b/4}, f₀ y.val≤d →
    ∃hlow : f₀ y.val≤c-C.scales.cut.δ,
      bottomMap.symm y=adjunctionLower (i:=bottomBoundaryFaceInclusion (F:=F) (c:=c))
        (bottomBoundaryAttaching (T:=C.scales.cut) hbottom) ⟨y.val,hlow⟩
  top_inverse_fixed : ∀y : {x : U // f₁ x≤c+C.scales.b/4}, f₁ y.val≤d →
    ∃hlow : f₁ y.val≤c-C.scales.cut.δ,
      topMap.symm y=adjunctionLower (i:=topBoundaryFaceInclusion (F:=F) (c:=c))
        (topBoundaryAttaching (T:=C.scales.cut) htop) ⟨y.val,hlow⟩

variable [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.isManifold_capped

/-- From the ORIGINAL F and prescribed d, select the protected crossing ONCE
and produce both actual original boundary quotient comparisons and all point,
cell and relative fixing statements. No crossing, homeomorphism, field, flow or
relative certificate is an input. This is a finite critical-boundary consumer,
not geometric handle cancellation, a proper product, Whitney or DET. -/
theorem exists_protected_critical_boundary_quotients
    (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (d c : ℝ) (hdc : d<c) (hc : c∈allCriticalValues F) (η : ℝ) (hη : 0<η)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀a : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤a})
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) :
    ∃C : CommonCrossing F c η, Nonempty (BoundaryComparison C d hbottom htop hg.continuous) := by
  obtain ⟨C,hbound,hfix,_⟩ :=
    exists_protected_common_crossing F hends d c hdc hc η hη hg hsub hbottom htop
  exact ⟨C,⟨{
    protected_cut := hbound
    bottomMap := bottomHomeomorph C hbottom hg.continuous
    topMap := topHomeomorph C htop hg.continuous
    bottomMap_eq := rfl
    topMap_eq := rfl
    bottom_points := bottom_point C hbottom hg.continuous
    top_points := top_point C htop hg.continuous
    bottom_inverse_points := bottom_inverse_point C hbottom hg.continuous
    top_inverse_points := top_inverse_point C htop hg.continuous
    bottom_lower_points := bottom_lower C hbottom hg.continuous
    top_lower_points := top_lower C htop hg.continuous
    bottom_cell_points := bottom_cell C hbottom hg.continuous
    top_cell_points := top_cell C htop hg.continuous
    bottom_fixed := bottom_fixes_lower C hfix hbottom hg.continuous
    top_fixed := top_fixes_lower C hfix htop hg.continuous
    bottom_inverse_fixed := bottom_inverse_fixes C hbound hfix hbottom hg.continuous
    top_inverse_fixed := top_inverse_fixes C hbound hfix htop hg.continuous }⟩⟩

end Poincare4D.ProtectedCriticalBoundaryQuotients
