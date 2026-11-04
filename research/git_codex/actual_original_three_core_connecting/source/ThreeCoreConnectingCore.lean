import ThreeCoreConnectingTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalThreeCoreConnecting
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ProperMorseHandleCharts ProperMorseHandleAttachment OriginalSmoothSphereTubes
open ActualOriginalHandleBoundary ActualOriginalThreeCoreBoundaryRadial ActualSphereHomologyOutwardComparison
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c ε : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

def normalizedThreeCore (F : JointFamily U g f₀ f₁ u v N)
    (T : CutFamily F c ε) {Y : Set (CappedCylinder (U:Set P))}
    (a : T.adjunction≃ₜY) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (h₃ : F.interior.k p.val=3) : C(CoreDisk,Y) :=
  ⟨fun q=>a (T.cellCopy ⟨.inl p,threeCellParameters F p h₃ (q,closedCellCenter 2)⟩),
    a.continuous.comp ((continuous_adjunctionCell T.inclusion T.attaching).comp
      (continuous_sigmaMk.comp ((threeCellParameters F p h₃).continuous.comp
        (continuous_id.prodMk continuous_const))))⟩

def actualLowerTransport (F : JointFamily U g f₀ f₁ u v N)
    (T : CutFamily F c ε) {Y : Set (CappedCylinder (U:Set P))}
    (a : T.adjunction≃ₜY) : C(T.lowerSet,transportedCutLower F T a) :=
  ⟨fun x=>⟨a (T.lowerCopy x),⟨T.lowerCopy x,⟨x,rfl⟩,rfl⟩⟩,
    (a.continuous.comp (continuous_adjunctionLower T.inclusion T.attaching)).subtype_mk _⟩

/-- Real quotient coherence identifies the entire normalized core boundary
with the actual lower copy, before applying any homology map. -/
theorem normalizedThreeCore_boundary_point (F : JointFamily U g f₀ f₁ u v N)
    (T : CutFamily F c ε) {Y : Set (CappedCylinder (U:Set P))}
    (a : T.adjunction≃ₜY) (hg : Continuous g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3)
    (z : CoreSphere) :
    normalizedThreeCore F T a p h₃ (source3BoundaryParam z)=
      a (T.lowerCopy (cutBoundaryMap F T p h₃ z)) := by
  change a (T.cellCopy ⟨.inl p,threeCellParameters F p h₃
      (source3BoundaryParam z,closedCellCenter 2)⟩)=
    a (T.lowerCopy (cutBoundaryMap F T p h₃ z))
  apply congrArg a
  apply (T.unionHomeomorph hg).injective
  apply Subtype.ext
  rw [T.unionHomeomorph_cell,T.unionHomeomorph_lower]
  exact cutCore_point F T p h₃ (source3BoundaryParam z)

theorem normalizedThreeCore_boundary_maps (F : JointFamily U g f₀ f₁ u v N)
    (T : CutFamily F c ε) {Y : Set (CappedCylinder (U:Set P))}
    (a : T.adjunction≃ₜY) (hg : Continuous g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3) :
    MapsTo (normalizedThreeCore F T a p h₃) coreBoundary (transportedCutLower F T a) := by
  intro q hq
  let z : CoreSphere := coreBoundarySphere.symm ⟨q,hq⟩
  have hz : source3BoundaryParam z=q := by
    exact congrArg Subtype.val (coreBoundarySphere.apply_symm_apply ⟨q,hq⟩)
  rw [←hz]
  exact ⟨T.lowerCopy (cutBoundaryMap F T p h₃ z),⟨cutBoundaryMap F T p h₃ z,rfl⟩,
    (normalizedThreeCore_boundary_point F T a hg p h₃ z).symm⟩

def transportedOldBoundary (F : JointFamily U g f₀ f₁ u v N)
    (T : CutFamily F c ε) {Y : Set (CappedCylinder (U:Set P))}
    (a : T.adjunction≃ₜY) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (h₃ : F.interior.k p.val=3) : C(CoreSphere,transportedCutLower F T a) :=
  (actualLowerTransport F T a).comp (oldBoundaryMap F T p h₃)

def normalizedBoundaryHomotopy (F : JointFamily U g f₀ f₁ u v N)
    (T : CutFamily F c ε) {Y : Set (CappedCylinder (U:Set P))}
    (a : T.adjunction≃ₜY) (hg : Continuous g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3) :
    ((singularPairRestriction (normalizedThreeCore F T a p h₃)
      (normalizedThreeCore_boundary_maps F T a hg p h₃)).comp
      (⟨coreBoundarySphere,coreBoundarySphere.continuous⟩ : C(CoreSphere,coreBoundary))).Homotopy
      (transportedOldBoundary F T a p h₃) := by
  let H := actualBoundaryRadialHomotopy F T p h₃
  let l := actualLowerTransport F T a
  let f : C(unitInterval×CoreSphere,transportedCutLower F T a) := l.comp H.toContinuousMap
  refine { toContinuousMap := f, map_zero_left := ?_,map_one_left := ?_ }
  · intro z
    change l (H (0,z))=_
    apply Subtype.ext
    change (l (H (0,z))).val=
      normalizedThreeCore F T a p h₃ (source3BoundaryParam z)
    exact (congrArg (fun x=>(l x).val) (H.map_zero_left z)).trans
      (normalizedThreeCore_boundary_point F T a hg p h₃ z).symm
  · intro z
    change l (H (1,z))=l (oldBoundaryMap F T p h₃ z)
    exact congrArg l (H.map_one_left z)

theorem normalizedThreeCore_connecting (F : JointFamily U g f₀ f₁ u v N)
    (T : CutFamily F c ε) {Y : Set (CappedCylinder (U:Set P))}
    (a : T.adjunction≃ₜY) (hg : Continuous g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3) :
    integralRelativeConnecting 2 (transportedCutLower F T a)
      (integralRelativeHomologyMap 3 (normalizedThreeCore F T a p h₃)
        (normalizedThreeCore_boundary_maps F T a hg p h₃) coreFundamentalClass)=
      integralSingularHomologyMap 2 (transportedOldBoundary F T a p h₃) integralCanonicalSphereClass := by
  let K := normalizedThreeCore F T a p h₃
  let hK := normalizedThreeCore_boundary_maps F T a hg p h₃
  let b : C(CoreSphere,coreBoundary) := ⟨coreBoundarySphere,coreBoundarySphere.continuous⟩
  have hn := LinearMap.congr_fun (integralRelativeConnecting_natural 2 K hK) coreFundamentalClass
  simp only [LinearMap.comp_apply] at hn
  rw [coreFundamentalClass_boundary] at hn
  calc
    integralRelativeConnecting 2 (transportedCutLower F T a)
        (integralRelativeHomologyMap 3 K hK coreFundamentalClass)=
        integralSingularHomologyMap 2 (singularPairRestriction K hK) coreBoundaryClass := hn.symm
    _=integralSingularHomologyMap 2 ((singularPairRestriction K hK).comp b)
        integralCanonicalSphereClass := by
      rw [integralSingularHomologyMap_comp]
      rfl
    _=integralSingularHomologyMap 2 (transportedOldBoundary F T a p h₃)
        integralCanonicalSphereClass :=
      congrArg (fun f=>f integralCanonicalSphereClass)
        (integralSingularHomologyMap_homotopic 2 ⟨normalizedBoundaryHomotopy F T a hg p h₃⟩)

theorem threeCoreConnectingProperty_holds (F : JointFamily U g f₀ f₁ u v N)
    (T : CutFamily F c ε) {Y : Set (CappedCylinder (U:Set P))}
    (a : T.adjunction≃ₜY) (hg : Continuous g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3) :
    threeCoreConnectingProperty F T a p h₃ := by
  refine ⟨normalizedThreeCore F T a p h₃,(fun _=>rfl),
    normalizedThreeCore_boundary_maps F T a hg p h₃,actualLowerTransport F T a,(fun _=>rfl),
    transportedOldBoundary F T a p h₃,(fun _=>rfl),normalizedBoundaryHomotopy F T a hg p h₃,
    (fun _ _=>rfl),normalizedThreeCore_connecting F T a hg p h₃⟩

#print axioms normalizedThreeCore
#print axioms actualLowerTransport
#print axioms normalizedThreeCore_boundary_point
#print axioms normalizedThreeCore_boundary_maps
#print axioms normalizedBoundaryHomotopy
#print axioms normalizedThreeCore_connecting
#print axioms threeCoreConnectingProperty_holds
end Poincare4D.ActualOriginalThreeCoreConnecting
