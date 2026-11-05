import NormalizedDiskReadMain
import ColevelCellPairTarget
import OriginalCellularReadNormalizationMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualColevelTwoBasis
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut
open ActualJointRoundingContract ActualOriginalCommonDeepPair
open ActualOriginalTwoCoreRelativeRead ActualOriginalCellularReadNormalization
open ActualOriginalUpperSelectedRead ActualOriginalSelectedCellCollapse
open ActualAllStrataLocalTwoPair
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ρ : ℝ} {N : Set (CappedCylinder (U:Set P))}

abbrev AllTwo (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :=
  {j : Index F c // cellDegree F c j=2}

/-- Literally SAME a after original cellCopy after canonical original core. -/
def allUpperCore2 (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (j : AllTwo F c) :
    C(ClosedCell 2,upperCarrier F A) :=
  (⟨a,a.continuous⟩ : C(A.cut.adjunction,upperCarrier F A)).comp
    ((ActualColevelCellPairExcision.cellIntoAdjunction A.cut j.val).comp
      (allCellCore2 F c j.val j.property))

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem allUpperCore2_maps (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (j : AllTwo F c) :
    MapsTo (allUpperCore2 F A a j) sourceBoundary (transportedLowerCut F A a) := by
  intro q hq
  refine ⟨A.cut.cellCopy ⟨j.val,allCellCore2 F c j.val j.property q⟩,?_,rfl⟩
  exact ActualColevelCellPairExcision.cellIntoAdjunction_maps A.cut j.val
    (allCellCore2_maps F c j.val j.property hq)

/-- Actual finite linear combination of genuine core classes of ONE fixed,
independently normalized μ; no favorable equivalence is selected by output. -/
def colevelBasisMap (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) :
    (AllTwo F c→₀ℤ) →ₗ[ℤ] integralRelativeHomology 2 (transportedLowerCut F A a) :=
  Finsupp.linearCombination ℤ (fun j : AllTwo F c =>
    integralRelativeHomologyMap 2 (allUpperCore2 F A a j) (allUpperCore2_maps F A a j)
      normalizedSourceClass)

/-- ALL strata completeness and exact actual interior coordinate reads.
There is no assumed basis, excision, local iso, generator or desired value. -/
def colevelTwoBasisTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v c ρ : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (C : ReadGeometry F A a),
    Function.Bijective (colevelBasisMap F A a) ∧
    ∀ (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
      (x : AllTwo F c→₀ℤ),
      integralRelativeHomologyMap 2
        (actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous)
        (actualReadMapsTo F A a C p h₂) (colevelBasisMap F A a x)=
          x ⟨.inl p,h₂⟩ • targetGenerator

#print axioms allUpperCore2_maps
#print axioms colevelBasisMap
#print axioms colevelTwoBasisTarget
end Poincare4D.ActualColevelTwoBasis
