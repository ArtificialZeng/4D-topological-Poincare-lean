import CellularReadNormalizationTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualOriginalCellularReadNormalization

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualOriginalUpperSelectedRead ActualOriginalSelectedCellCollapse
open ActualOriginalCommonDeepPair ActualOriginalTwoCoreRelativeRead
attribute [local instance] CappedBoundary.cappedChartedSpace
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c ρ : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

/-- The entire SAME original closed source core, with the exact transported
selected-cell point formula. Continuity uses the actual adjunction cell map,
the SAME cell parameters and the actual upper homeomorphism. -/
def actualSourceCoreMap [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction ≃ₜ upperCarrier F A) (_hg : Continuous g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    C(ClosedCell 2,upperCarrier F A) := by
  refine ⟨fun q => upperSelectedPoint A.cut a p h₂ (q,⟨0,by simp⟩), ?_⟩
  change Continuous (fun q : ClosedCell 2 =>
    a (A.cut.cellCopy ⟨.inl p,selectedCellParameters F p h₂ (q,⟨0,by simp⟩)⟩))
  exact a.continuous.comp
    ((continuous_adjunctionCell A.cut.inclusion A.cut.attaching).comp
      (continuous_sigmaMk.comp ((selectedCellParameters F p h₂).continuous.comp
        (continuous_id.prodMk continuous_const))))

theorem actualSourceCoreMap_point_formula [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction ≃ₜ upperCarrier F A) (hg : Continuous g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (q : ClosedCell 2) :
    actualSourceCoreMap F A a hg p h₂ q=
      upperSelectedPoint A.cut a p h₂ (q,⟨0,by simp⟩) := rfl

/-- Every original source boundary point lies in the transported LOWER itself.
This uses the actual first-face law and actual adjunction coherence; the
larger infinity fibre, which also contains other cells, is not used. -/
theorem actualSourceCoreMap_boundary_maps [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction ≃ₜ upperCarrier F A) (hg : Continuous g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    MapsTo (actualSourceCoreMap F A a hg p h₂) sourceBoundary
      (transportedLowerCut F A a) := by
  intro q hq
  have hlower : selectedPhysical A.cut p h₂ (q,⟨0,by simp⟩) ∈ A.cut.lowerSet :=
    (selectedPhysical_lower_iff A.cut p h₂ (q,⟨0,by simp⟩)).mpr hq
  let σ : A.cut.cells := ⟨.inl p,selectedCellParameters F p h₂ (q,⟨0,by simp⟩)⟩
  have hface : onFace F c σ.1 σ.2 := (A.cut.cellMap_lower_iff σ.1 σ.2).mp hlower
  let f : A.cut.face := ⟨σ,hface⟩
  refine ⟨A.cut.lowerCopy (A.cut.attaching f),⟨A.cut.attaching f,rfl⟩,?_⟩
  change a (A.cut.lowerCopy (A.cut.attaching f))=a (A.cut.cellCopy (A.cut.inclusion f))
  exact congrArg a (adjunction_coherence A.cut.inclusion A.cut.attaching f).symm

/-- Actual SAME-cell source map and the provenance of its entire attaching
boundary, with no homological coefficient or basis statement as an input. -/
def actualMarkedSourceCore [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction ≃ₜ upperCarrier F A) (hg : Continuous g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    MarkedSourceCore F A a p h₂ where
  map := actualSourceCoreMap F A a hg p h₂
  point_formula := actualSourceCoreMap_point_formula F A a hg p h₂
  boundary_maps := actualSourceCoreMap_boundary_maps F A a hg p h₂

#print axioms actualSourceCoreMap
#print axioms actualSourceCoreMap_point_formula
#print axioms actualSourceCoreMap_boundary_maps
#print axioms actualMarkedSourceCore

end Poincare4D.ActualOriginalCellularReadNormalization
