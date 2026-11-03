import OriginalUpperSelectedReadMain
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeComparison

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalCommonDeepPair
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualAllStrataPairPasting ActualJointGlobalRegularFamily ActualJointDeepTransport
open HCAllStrataCriticalValueContract NativeComparisonTransport ControlledAllStrataAttachment
open ActualOriginalUpperSelectedRead ActualOriginalSelectedCellCollapse ActualOriginalTwoHandleCollapse
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ρ : ℝ} {N : Set (CappedCylinder (U:Set P))}

def upperCarrier (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ) :=
  ({x : CappedCylinder (U:Set P) | g x≤c+A.b/4}:Set _)

def deepCut (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ) :
    Set (upperCarrier F A) := {y | g y.val≤c-A.b}

def literalLowerCut (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ) :
    Set (upperCarrier F A) := {y | g y.val≤c-A.b/4}

def transportedLowerCut (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) : Set (upperCarrier F A) :=
  a '' range A.cut.lowerCopy

theorem deepToLiteral (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ) :
    MapsTo (ContinuousMap.id (upperCarrier F A)) (deepCut F A) (literalLowerCut F A) := by
  intro y hy
  change g y.val≤c-A.b/4
  change g y.val≤c-A.b at hy
  linarith [A.positive]

/-- Literal identity of the SAME entire original upper space as a pair map. -/
def deepLiteralComparison (n : ℕ) (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ) :
    integralRelativeHomology n (deepCut F A) →ₗ[ℤ]
      integralRelativeHomology n (literalLowerCut F A) :=
  integralRelativeHomologyMap n (ContinuousMap.id (upperCarrier F A)) (deepToLiteral F A)

def deepTransportedComparison (n : ℕ) (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ) (a : A.cut.adjunction≃ₜupperCarrier F A)
    (h : deepCut F A⊆transportedLowerCut F A a) :
    integralRelativeHomology n (deepCut F A) →ₗ[ℤ]
      integralRelativeHomology n (transportedLowerCut F A a) :=
  integralRelativeHomologyMap n (ContinuousMap.id (upperCarrier F A)) h

def commonDeepPairProperty (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ) (a : A.cut.adjunction≃ₜupperCarrier F A) : Prop :=
  ∃h : deepCut F A⊆transportedLowerCut F A a,
    (∀n,Bijective (deepLiteralComparison n F A)) ∧
    ∀n,Bijective (deepTransportedComparison n F A a h)

def commonDeepPairTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (c ρ : ℝ) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (_hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (_hsub : ∀d : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤d})
    (_hbottom : ∀x : P,g (bottom (U:Set P) x)=f₀ x)
    (_htop : ∀x : U,g (top (U:Set P) x)=f₁ x)
    (_hreg : lowerBandRegularity F A)
    (_hdeep : ∀x : A.cut.lowerSet,g x.val≤c-A.b → (a (A.cut.lowerCopy x)).val=x.val),
    commonDeepPairProperty F A a

/-- Entire previous ORIGINAL upper/read/regularity tuple retained, internally
supplying BOTH true common-deep identity-ambient relative homology maps. -/
def originalCommonDeepPairTarget : Prop :=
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
          ∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₂ : F.interior.k p.val=2,
            ∃R : C(({x : CappedCylinder (U:Set P) | g x≤c+A.b/4}:Set _),OnePoint OpenCore),
              upperSelectedReadSpecification A.cut a p h₂ R ∧
              ∀y,g y.val≤c-A.b → R y=OnePoint.infty

end Poincare4D.ActualOriginalCommonDeepPair
#print axioms Poincare4D.ActualOriginalCommonDeepPair.commonDeepPairTarget
#print axioms Poincare4D.ActualOriginalCommonDeepPair.originalCommonDeepPairTarget
