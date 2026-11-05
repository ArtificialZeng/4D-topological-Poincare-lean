import ChosenColevelCoordinatesMain
import ColevelThreeBasisMain
import NativeThreeLowerReadCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualAdjacentColevelBoundary
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ProperCobordism ProperJointHandles AllStrataCommonCut
open ActualJointRoundingContract ActualOriginalCommonDeepPair
open ActualOriginalCellularReadNormalization ActualOriginalTwoCoreRelativeRead
open ActualOriginalTwoHandleCollapse ActualOriginalUpperSelectedRead ActualOriginalSelectedCellCollapse
open ActualAllStrataLocalTwoPair ActualColevelTwoBasis ActualColevelThreeBasis
open ActualChosenColevelCoordinates ActualOriginalHandleBoundary ActualNativeThreeLowerRead
open ActualSameBandReadExtension ActualNativeStageInclusionPi1
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c₂ c₃ ρ₂ ρ₃ : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- Actual inverse lower-copy transport followed by SAME geometric Sret. -/
def lowerThreeToUpperTwo (F : JointFamily U g f₀ f₁ u v N)
    (A₂ : JointRoundings F c₂ ρ₂) (A₃ : JointRoundings F c₃ ρ₃)
    (a₃ : A₃.cut.adjunction≃ₜupperCarrier F A₃) (hg : Continuous g)
    (hαβ : c₂+A₂.b/4≤c₃-A₃.cut.δ)
    (Sret : StrongSublevelRetraction g (c₂+A₂.b/4) (c₃-A₃.cut.δ) hαβ) :
    C(transportedLowerCut F A₃ a₃,upperCarrier F A₂) :=
  Sret.retract.comp
    (⟨(wholeLowerHomeomorph F A₃ a₃ hg).symm,
      (wholeLowerHomeomorph F A₃ a₃ hg).symm.continuous⟩)

/-- True relative connecting map, actual lower transport, SAME Sret, then the
actual absolute-to-relative map. No successful boundary formula is an input. -/
def geometricBoundary (F : JointFamily U g f₀ f₁ u v N)
    (A₂ : JointRoundings F c₂ ρ₂) (a₂ : A₂.cut.adjunction≃ₜupperCarrier F A₂)
    (A₃ : JointRoundings F c₃ ρ₃) (a₃ : A₃.cut.adjunction≃ₜupperCarrier F A₃)
    (hg : Continuous g) (hαβ : c₂+A₂.b/4≤c₃-A₃.cut.δ)
    (Sret : StrongSublevelRetraction g (c₂+A₂.b/4) (c₃-A₃.cut.δ) hαβ) :
    integralRelativeHomology 3 (transportedLowerCut F A₃ a₃) →ₗ[ℤ]
      integralRelativeHomology 2 (transportedLowerCut F A₂ a₂) :=
  (integralAbsoluteToRelative 2 (transportedLowerCut F A₂ a₂)).comp
    ((integralSingularHomologyMap 2 (lowerThreeToUpperTwo F A₂ A₃ a₃ hg hαβ Sret)).comp
      (integralRelativeConnecting 2 (transportedLowerCut F A₃ a₃)))

/-- Integer operator constructed from the actual two bases and true geometric
boundary, not from chosen numerical entries or desired readouts. -/
def adjacentBoundaryMap (F : JointFamily U g f₀ f₁ u v N)
    (A₂ : JointRoundings F c₂ ρ₂) (a₂ : A₂.cut.adjunction≃ₜupperCarrier F A₂)
    (C₂ : ReadGeometry F A₂ a₂)
    (A₃ : JointRoundings F c₃ ρ₃) (a₃ : A₃.cut.adjunction≃ₜupperCarrier F A₃)
    (hαβ : c₂+A₂.b/4≤c₃-A₃.cut.δ)
    (Sret : StrongSublevelRetraction g (c₂+A₂.b/4) (c₃-A₃.cut.δ) hαβ) :
    (AllThree F c₃→₀ℤ) →ₗ[ℤ] (AllTwo F c₂→₀ℤ) :=
  (colevelCoordinates F A₂ a₂ C₂).comp
    ((geometricBoundary F A₂ a₂ A₃ a₃ C₂.smooth.continuous hαβ Sret).comp
      (colevelThreeBasisMap F A₃ a₃))

def adjacentBoundaryEntry (F : JointFamily U g f₀ f₁ u v N)
    (A₂ : JointRoundings F c₂ ρ₂) (a₂ : A₂.cut.adjunction≃ₜupperCarrier F A₂)
    (C₂ : ReadGeometry F A₂ a₂)
    (A₃ : JointRoundings F c₃ ρ₃) (a₃ : A₃.cut.adjunction≃ₜupperCarrier F A₃)
    (hαβ : c₂+A₂.b/4≤c₃-A₃.cut.δ)
    (Sret : StrongSublevelRetraction g (c₂+A₂.b/4) (c₃-A₃.cut.δ) hαβ)
    (i : AllTwo F c₂) (j : AllThree F c₃) : ℤ :=
  adjacentBoundaryMap F A₂ a₂ C₂ A₃ a₃ hαβ Sret (Finsupp.single j 1) i

/-- Actual ALL-strata integer boundary matrix, its commuting square, full
column expansion and SAME chosen original interior row reads. No actual entry
zero/unit/invertibility or homological success is assumed or asserted. -/
def adjacentColevelBoundaryTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v c₂ c₃ ρ₂ ρ₃ : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N)
    (A₂ : JointRoundings F c₂ ρ₂) (a₂ : A₂.cut.adjunction≃ₜupperCarrier F A₂)
    (C₂ : ReadGeometry F A₂ a₂)
    (A₃ : JointRoundings F c₃ ρ₃) (a₃ : A₃.cut.adjunction≃ₜupperCarrier F A₃)
    (hαβ : c₂+A₂.b/4≤c₃-A₃.cut.δ)
    (Sret : StrongSublevelRetraction g (c₂+A₂.b/4) (c₃-A₃.cut.δ) hαβ),
    (∀x : AllThree F c₃→₀ℤ,
      colevelBasisMap F A₂ a₂ (adjacentBoundaryMap F A₂ a₂ C₂ A₃ a₃ hαβ Sret x)=
        geometricBoundary F A₂ a₂ A₃ a₃ C₂.smooth.continuous hαβ Sret
          (colevelThreeBasisMap F A₃ a₃ x)) ∧
    (∀(x : AllThree F c₃→₀ℤ) (i : AllTwo F c₂),
      adjacentBoundaryMap F A₂ a₂ C₂ A₃ a₃ hαβ Sret x i=
        ∑j∈x.support,x j*adjacentBoundaryEntry F A₂ a₂ C₂ A₃ a₃ hαβ Sret i j) ∧
    ∀(p : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (h₂ : F.interior.k p.val=2)
      (R : C(upperCarrier F A₂,OnePoint OpenCore))
      (hR : upperSelectedReadSpecification A₂.cut a₂ p h₂ R) (j : AllThree F c₃),
      integralRelativeHomologyMap 2 R (chosenRead_maps F A₂ a₂ p h₂ R hR)
        (geometricBoundary F A₂ a₂ A₃ a₃ C₂.smooth.continuous hαβ Sret
          (integralRelativeHomologyMap 3 (allUpperCore3 F A₃ a₃ j)
            (allUpperCore3_maps F A₃ a₃ j) coreFundamentalClass))=
        adjacentBoundaryEntry F A₂ a₂ C₂ A₃ a₃ hαβ Sret ⟨.inl p,h₂⟩ j • targetGenerator

#print axioms lowerThreeToUpperTwo
#print axioms geometricBoundary
#print axioms adjacentBoundaryMap
#print axioms adjacentColevelBoundaryTarget
end Poincare4D.ActualAdjacentColevelBoundary
