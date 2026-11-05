import ColevelTwoBasisMain
import ColevelReadCoordinates

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualChosenColevelCoordinates
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ProperCobordism ProperJointHandles AllStrataCommonCut
open ActualJointRoundingContract ActualOriginalCommonDeepPair
open ActualOriginalCellularReadNormalization ActualOriginalTwoCoreRelativeRead
open ActualOriginalTwoHandleCollapse ActualOriginalUpperSelectedRead ActualOriginalSelectedCellCollapse
open ActualAllStrataLocalTwoPair ActualColevelTwoBasis
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ρ : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- Inverse of the actual already-proved SAME-a full ALL-strata basis. -/
def colevelCoordinates (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (C : ReadGeometry F A a) :
    integralRelativeHomology 2 (transportedLowerCut F A a) →ₗ[ℤ] (AllTwo F c→₀ℤ) :=
  (LinearEquiv.ofBijective (colevelBasisMap F A a)
    (actual_colevel_two_basis P U g f₀ f₁ u v c ρ N F A a C).1).symm.toLinearMap

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- Literal original chosen read pair map. The actual discarded-lower field
supplies maps-to; it does not assume any homological coefficient. -/
theorem chosenRead_maps (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (R : C(upperCarrier F A,OnePoint OpenCore))
    (hR : upperSelectedReadSpecification A.cut a p h₂ R) :
    MapsTo R (transportedLowerCut F A a) targetPoint := by
  rintro y ⟨z,⟨x,rfl⟩,rfl⟩
  exact hR.2.2.2.2 x

/-- Keep the actual previously chosen R and arbitrary actual class ξ. The
full old geometric read specification is the only R hypothesis. -/
def chosenColevelCoordinatesTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v c ρ : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (C : ReadGeometry F A a),
    (∀x : AllTwo F c→₀ℤ,colevelCoordinates F A a C (colevelBasisMap F A a x)=x) ∧
    (∀ξ : integralRelativeHomology 2 (transportedLowerCut F A a),
      colevelBasisMap F A a (colevelCoordinates F A a C ξ)=ξ) ∧
    ∀ (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
      (R : C(upperCarrier F A,OnePoint OpenCore))
      (hR : upperSelectedReadSpecification A.cut a p h₂ R),
      R=actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous ∧
      ∀ξ : integralRelativeHomology 2 (transportedLowerCut F A a),
        integralRelativeHomologyMap 2 R (chosenRead_maps F A a p h₂ R hR) ξ=
          (colevelCoordinates F A a C ξ) ⟨.inl p,h₂⟩ • targetGenerator

#print axioms colevelCoordinates
#print axioms chosenRead_maps
#print axioms chosenColevelCoordinatesTarget
end Poincare4D.ActualChosenColevelCoordinates
