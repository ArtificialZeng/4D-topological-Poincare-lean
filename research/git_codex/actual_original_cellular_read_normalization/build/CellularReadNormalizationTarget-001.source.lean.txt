import OriginalCommonDeepPairMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalCellularReadNormalization
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualAllStrataPairPasting ActualJointGlobalRegularFamily ActualJointDeepTransport
open HCAllStrataCriticalValueContract NativeComparisonTransport ControlledAllStrataAttachment
open ActualOriginalUpperSelectedRead ActualOriginalSelectedCellCollapse ActualOriginalTwoHandleCollapse
open ActualOriginalCommonDeepPair ActualOriginalTwoCoreRelativeRead
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ρ : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- Only actual geometric facts already internally supplied by the ORIGINAL
parent: no desired homology/basis/unit/zero is stored here. -/
structure ReadGeometry (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) where
  smooth : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g
  sublevels : ∀d : ℝ,IsCompact {x : CappedCylinder (U:Set P) | g x≤d}
  bottom : ∀x : P,g (ProperCobordism.bottom (U:Set P) x)=f₀ x
  top : ∀x : U,g (ProperCobordism.top (U:Set P) x)=f₁ x
  regular : lowerBandRegularity F A
  deep : ∀x : A.cut.lowerSet,g x.val≤c-A.b → (a (A.cut.lowerCopy x)).val=x.val

/-- Canonical comparison induced by the TWO TRUE original identity pair maps;
no abstract chosen homology equivalence or desired coefficient is an input. -/
def literalTransportEquiv [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (C : ReadGeometry F A a) :
    integralRelativeHomology 2 (literalLowerCut F A) ≃ₗ[ℤ]
      integralRelativeHomology 2 (transportedLowerCut F A a) :=
  (LinearEquiv.ofBijective (deepLiteralComparison 2 F A)
    (actualDeepLiteralComparison_bijective F A C.smooth C.sublevels C.bottom C.top C.regular 2)).symm.trans
    (LinearEquiv.ofBijective
      (deepTransportedComparison 2 F A a (deepToTransported F A a C.deep))
      (actualDeepTransportedComparison_bijective F A a C.smooth C.sublevels C.bottom C.top
        C.regular C.deep 2))

/-- SAME original closed2core and its ENTIRE attaching boundary in the true
transported LOWER, not merely in some infinity fibre containing other cells. -/
structure MarkedSourceCore (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) where
  map : C(ClosedCell 2,upperCarrier F A)
  point_formula : ∀q,map q=upperSelectedPoint A.cut a p h₂ (q,⟨0,by simp⟩)
  boundary_maps : MapsTo map sourceBoundary (transportedLowerCut F A a)

def sourceCoreOnLiteral [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (C : ReadGeometry F A a)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (K : MarkedSourceCore F A a p h₂) :
    integralRelativeHomology 2 sourceBoundary →ₗ[ℤ]
      integralRelativeHomology 2 (literalLowerCut F A) :=
  (literalTransportEquiv F A a C).symm.toLinearMap.comp
    (integralRelativeHomologyMap 2 K.map K.boundary_maps)

def readOnLiteral [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (C : ReadGeometry F A a)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hR : MapsTo (actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous)
      (transportedLowerCut F A a) targetPoint) :
    integralRelativeHomology 2 (literalLowerCut F A) →ₗ[ℤ]
      integralRelativeHomology 2 targetPoint :=
  (integralRelativeHomologyMap 2
    (actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous) hR).comp
    (literalTransportEquiv F A a C).toLinearMap

def normalizedReadFamilyProperty [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (C : ReadGeometry F A a) : Prop :=
  ∃K : ∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₂ : F.interior.k p.val=2,
      MarkedSourceCore F A a p h₂,
    ∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₂ : F.interior.k p.val=2,
      ∃hR : MapsTo (actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous)
        (transportedLowerCut F A a) targetPoint,
        Bijective ((readOnLiteral F A a C p h₂ hR).comp
          (sourceCoreOnLiteral F A a C p h₂ (K p h₂))) ∧
        ∀q : InteriorAt (g:=g) (u:=u) (v:=v) c,∀hᵩ : F.interior.k q.val=2,q≠p →
          (readOnLiteral F A a C p h₂ hR).comp
            (sourceCoreOnLiteral F A a C q hᵩ (K q hᵩ))=0

def normalizedReadFamilyTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (c ρ : ℝ) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (C : ReadGeometry F A a),
    normalizedReadFamilyProperty F A a C

/-- ORIGINAL consumer retains entire old tuple and constructs actual geometry,
source maps, boundary provenance and normalized pair readings internally. -/
def originalNormalizedReadFamilyTarget : Prop :=
∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N)
    (_hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (_hc : c∈allCriticalValues F) (η : ℝ) (_hη : 0<η)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (_hsub : ∀d : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤d})
    (_hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (_htop : ∀x : U, g (top (U:Set P) x)=f₁ x),
∃ρ : ℝ, 0<ρ ∧ ρ≤η ∧ ∃A : JointRoundings F c ρ,
      ∃E : CappedCylinder (U:Set P)≃ₜCappedCylinder (U:Set P),
      ∃e : (A.cut.lowerSet∪range A.cut.allCellMap : Set (CappedCylinder (U:Set P))) ≃ₜ
        ({x : CappedCylinder (U:Set P) | g x≤c+A.b/4} : Set _),
        (∀x, (e x).val=E (controlledAllStrataPastingHomeomorph A x).val) ∧
        (∀x, g x.val≤c-A.b → (e x).val=x.val) ∧
        (∀y, g y.val≤c-A.b → (e.symm y).val=y.val) ∧
        (∀x, ((e x).val∈range (bottom (U:Set P)) ↔ x.val∈range (bottom (U:Set P))) ∧
          ((e x).val∈range (top (U:Set P)) ↔ x.val∈range (top (U:Set P)))) ∧
        (∀y, ((e.symm y).val∈range (bottom (U:Set P)) ↔ y.val∈range (bottom (U:Set P))) ∧
          ((e.symm y).val∈range (top (U:Set P)) ↔ y.val∈range (top (U:Set P)))) ∧
        (∀x, g x≤c-A.b → E x=x ∧ E.symm x=x) ∧
        ∃a : A.cut.adjunction≃ₜ({x : CappedCylinder (U:Set P) | g x≤c+A.b/4} : Set _),
          (∀z, (a z).val=(e (A.cut.unionHomeomorph hg.continuous z)).val) ∧
          (∀x : A.cut.lowerSet, (a (A.cut.lowerCopy x)).val=
            (e ⟨x.val,Or.inl x.property⟩).val) ∧
          (∀x : A.cut.lowerSet, g x.val≤c-A.b → (a (A.cut.lowerCopy x)).val=x.val) ∧
          (∀q : A.cut.cells, (a (A.cut.cellCopy q)).val=
            (e ⟨A.cut.allCellMap q,Or.inr ⟨q,rfl⟩⟩).val) ∧
          (∀z, ((a z).val∈range (bottom (U:Set P)) ↔
            (∃x : A.cut.lowerSet, x.val∈range (bottom (U:Set P)) ∧ z=A.cut.lowerCopy x) ∨
            (∃q : A.cut.cells, A.cut.allCellMap q∈range (bottom (U:Set P)) ∧ z=A.cut.cellCopy q)) ∧
            ((a z).val∈range (top (U:Set P)) ↔
            (∃x : A.cut.lowerSet, x.val∈range (top (U:Set P)) ∧ z=A.cut.lowerCopy x) ∨
            (∃q : A.cut.cells, A.cut.allCellMap q∈range (top (U:Set P)) ∧ z=A.cut.cellCopy q))) ∧
          lowerBandRegularity F A ∧
          commonDeepPairProperty F A a ∧
          ∃C : ReadGeometry F A a,normalizedReadFamilyProperty F A a C ∧
          ∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₂ : F.interior.k p.val=2,
            ∃R : C(({x : CappedCylinder (U:Set P) | g x≤c+A.b/4}:Set _),OnePoint OpenCore),
              upperSelectedReadSpecification A.cut a p h₂ R ∧
              ∀y,g y.val≤c-A.b → R y=OnePoint.infty

end Poincare4D.ActualOriginalCellularReadNormalization
#print axioms Poincare4D.ActualOriginalCellularReadNormalization.normalizedReadFamilyTarget
#print axioms Poincare4D.ActualOriginalCellularReadNormalization.originalNormalizedReadFamilyTarget
