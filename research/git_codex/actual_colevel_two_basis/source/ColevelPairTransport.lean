import ColevelLocalCoordinates

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualColevelTwoBasis
open DifferentialGeometry.Topology
open ProperCobordism ProperJointHandles AllStrataCommonCut
open ActualJointRoundingContract ActualOriginalCommonDeepPair
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ρ : ℝ} {N : Set (CappedCylinder (U:Set P))}

theorem adjunctionToUpper_maps (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) :
    MapsTo a (range A.cut.lowerCopy) (transportedLowerCut F A a) :=
  fun x hx => ⟨x,hx,rfl⟩

theorem upperToAdjunction_maps (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) :
    MapsTo a.symm (transportedLowerCut F A a) (range A.cut.lowerCopy) := by
  rintro y ⟨x,hx,rfl⟩
  simpa only [Homeomorph.symm_apply_apply] using hx

/-- Actual pair map of SAME a, with both original lower-copy maps supplied. -/
def adjunctionPairTransport (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) :
    integralRelativeHomology 2 (range A.cut.lowerCopy) →ₗ[ℤ]
      integralRelativeHomology 2 (transportedLowerCut F A a) :=
  integralRelativeHomologyMap 2 ⟨a,a.continuous⟩ (adjunctionToUpper_maps F A a)

theorem adjunctionPairTransport_bijective (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ) (a : A.cut.adjunction≃ₜupperCarrier F A) :
    Bijective (adjunctionPairTransport F A a) := by
  let e:=integralRelativeHomologyHomeomorphIso 2 a (range A.cut.lowerCopy)
    (transportedLowerCut F A a) (adjunctionToUpper_maps F A a) (upperToAdjunction_maps F A a)
  have hl (x) : e.inv.hom (e.hom.hom x)=x :=
    congrArg (fun f => f.hom x) e.hom_inv_id
  have hr (x) : e.hom.hom (e.inv.hom x)=x :=
    congrArg (fun f => f.hom x) e.inv_hom_id
  change Bijective e.hom.hom
  constructor
  · intro x y h
    have hh:=congrArg e.inv.hom h
    simpa only [hl] using hh
  · intro x
    exact ⟨e.inv.hom x,hr x⟩

/-- Concrete geometric assembly map, not an arbitrary chosen equivalence.
Its bijectivity awaits actual colevelCellSum excision; its local coordinate
factor is already proved from the true ALL-strata models. -/
def colevelAssembly (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) :
    (AllTwo F c→₀ℤ) →+ integralRelativeHomology 2 (transportedLowerCut F A a) :=
  (adjunctionPairTransport F A a).toAddMonoidHom.comp
    ((ActualColevelCellPairExcision.colevelCellSum A.cut).toAddMonoidHom.comp
      (actualMixedCellCoordinates F c))

theorem colevelAssembly_bijective_of_actual_cell_sum
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (h : Bijective (ActualColevelCellPairExcision.colevelCellSum A.cut)) :
    Bijective (colevelAssembly F A a) :=
  (adjunctionPairTransport_bijective F A a).comp
    (h.comp (actualMixedCellCoordinates_bijective F c))

#print axioms adjunctionPairTransport_bijective
#print axioms colevelAssembly_bijective_of_actual_cell_sum
end Poincare4D.ActualColevelTwoBasis
