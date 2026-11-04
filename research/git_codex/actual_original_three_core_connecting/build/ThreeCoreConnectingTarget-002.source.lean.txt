import OriginalConstructedCellLevelTraceMain
import OriginalThreeCoreBoundaryRadialMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualOriginalThreeCoreConnecting

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ProperMorseHandleCharts ProperMorseHandleAttachment OriginalSmoothSphereTubes
open ActualJointRoundingContract ActualAllStrataPairPasting ActualJointGlobalRegularFamily
open ActualJointDeepTransport HCAllStrataCriticalValueContract NativeComparisonTransport
open ControlledAllStrataAttachment NativeJointSuspension
open ActualOriginalUpperSelectedRead ActualOriginalSelectedCellCollapse ActualOriginalTwoHandleCollapse
open ActualOriginalCommonDeepPair ActualOriginalTwoCoreRelativeRead ActualOriginalCellularReadNormalization
open ActualConstructedCellLevelTrace ActualOriginalHandleBoundary ActualOriginalThreeCoreBoundaryRadial
open ActualSphereHomologyOutwardComparison
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c ε : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- The image of the actual lower copy under the SAME attachment equivalence.
It is not the larger selected-read infinity fibre or the literal lower cut. -/
def transportedCutLower (F : JointFamily U g f₀ f₁ u v N) (T : CutFamily F c ε)
    {Y : Set (CappedCylinder (U:Set P))} (a : T.adjunction≃ₜY) : Set Y :=
  a '' range T.lowerCopy

/-- Entire actual normalized source3core, its true boundary pair map, the SAME
S9 lower homotopy transported pointwise by lowerCopy/a, and its genuine LES
boundary on the previously proved canonical source3class. No geometry,
homotopy, class value, basis, zero or unit conclusion is a caller premise. -/
def threeCoreConnectingProperty [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (T : CutFamily F c ε)
    {Y : Set (CappedCylinder (U:Set P))} (a : T.adjunction≃ₜY)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3) : Prop :=
  let L := transportedCutLower F T a
  ∃ K : C(CoreDisk,Y),
    (∀q, K q=a (T.cellCopy ⟨.inl p,
      threeCellParameters F p h₃ (q,closedCellCenter 2)⟩)) ∧
    ∃ hK : MapsTo K coreBoundary L,
    ∃ ℓ : C(T.lowerSet,L),
      (∀x, (ℓ x).val=a (T.lowerCopy x)) ∧
      ∃ b : C(CoreSphere,L),
        (∀z, b z=ℓ (oldBoundaryMap F T p h₃ z)) ∧
        ∃ H : ((singularPairRestriction K hK).comp
          (⟨coreBoundarySphere,coreBoundarySphere.continuous⟩ : C(CoreSphere,coreBoundary))).Homotopy b,
          (∀s z, H (s,z)=ℓ (actualBoundaryRadialHomotopy F T p h₃ (s,z))) ∧
          integralRelativeConnecting 2 L
            (integralRelativeHomologyMap 3 K hK coreFundamentalClass)=
            integralSingularHomologyMap 2 b integralCanonicalSphereClass

/-- Fixed actual cut family and actual attachment equivalence. All output maps,
whole-boundary membership, homotopy and connecting equality are constructed. -/
def threeCoreConnectingTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P) → ℝ)
    (f₀ : P → ℝ) (f₁ : U → ℝ) (u v c ε : ℝ)
    (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (T : CutFamily F c ε)
    (Y : Set (CappedCylinder (U:Set P))) (a : T.adjunction≃ₜY)
    (_hg : Continuous g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3),
    threeCoreConnectingProperty F T a p h₃

/-- SAME full original S8 tuple, mechanically retained before appending the
new actual normalized3core/transported-lower connecting statement. -/
def originalThreeCoreConnectingTarget : Prop :=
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
      ∃S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200),
      ∃E : CappedCylinder (U:Set P)≃ₜCappedCylinder (U:Set P),
        E=S.endpointHomeomorph ∧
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
          constructedCellLevelTraceProperty F A a ∧
          (∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₂ : F.interior.k p.val=2,
            ∃R : C(({x : CappedCylinder (U:Set P) | g x≤c+A.b/4}:Set _),OnePoint OpenCore),
              upperSelectedReadSpecification A.cut a p h₂ R ∧
              ∀y,g y.val≤c-A.b → R y=OnePoint.infty) ∧
          ∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₃ : F.interior.k p.val=3,
            threeCoreConnectingProperty F A.cut a p h₃

#print axioms transportedCutLower
#print axioms threeCoreConnectingProperty
#print axioms threeCoreConnectingTarget
#print axioms originalThreeCoreConnectingTarget

end Poincare4D.ActualOriginalThreeCoreConnecting
