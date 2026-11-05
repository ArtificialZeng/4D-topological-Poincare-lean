import AdjacentColevelBoundaryTarget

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

/-- The full finite-support matrix expansion of an actual integer linear
map; no finite or nonempty hypothesis on either index type. -/
theorem linearMap_finsupp_column_expansion {I J : Type}
    (D : (J→₀ℤ) →ₗ[ℤ] (I→₀ℤ)) (x : J→₀ℤ) (i : I) :
    D x i=∑j∈x.support,x j*D (Finsupp.single j 1) i := by
  have heq : D.toAddMonoidHom=
      (Finsupp.linearCombination ℤ (fun j => D (Finsupp.single j 1))).toAddMonoidHom := by
    apply Finsupp.addHom_ext'
    intro j
    apply AddMonoidHom.ext_int
    change D (Finsupp.single j 1)=
      Finsupp.linearCombination ℤ (fun j => D (Finsupp.single j 1)) (Finsupp.single j 1)
    rw [Finsupp.linearCombination_single,one_smul]
  have hx := congrArg (fun f : (J→₀ℤ) →+ (I→₀ℤ) => f x) heq
  change D x=Finsupp.linearCombination ℤ (fun j => D (Finsupp.single j 1)) x at hx
  rw [hx]
  simp [Finsupp.linearCombination_apply,Finsupp.sum]

/-- True basis-coordinate conjugation of the geometric relative boundary,
with the SAME actual connecting/transport/retraction maps. -/
theorem adjacentColevelBoundaryTarget_holds : adjacentColevelBoundaryTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v c₂ c₃ ρ₂ ρ₃ N F A₂ a₂ C₂ A₃ a₃ hαβ Sret
  refine ⟨?_,?_,?_⟩
  · intro x
    exact basis_colevelCoordinates F A₂ a₂ C₂
      (geometricBoundary F A₂ a₂ A₃ a₃ C₂.smooth.continuous hαβ Sret
        (colevelThreeBasisMap F A₃ a₃ x))
  · intro x i
    exact linearMap_finsupp_column_expansion
      (adjacentBoundaryMap F A₂ a₂ C₂ A₃ a₃ hαβ Sret) x i
  · intro p h₂ R hR j
    change integralRelativeHomologyMap 2 R _
      (geometricBoundary F A₂ a₂ A₃ a₃ C₂.smooth.continuous hαβ Sret
        (integralRelativeHomologyMap 3 (allUpperCore3 F A₃ a₃ j)
          (allUpperCore3_maps F A₃ a₃ j) coreFundamentalClass))=
      (colevelCoordinates F A₂ a₂ C₂
        (geometricBoundary F A₂ a₂ A₃ a₃ C₂.smooth.continuous hαβ Sret
          (colevelThreeBasisMap F A₃ a₃ (Finsupp.single j 1)))) ⟨.inl p,h₂⟩ • targetGenerator
    rw [colevelThreeBasisMap,Finsupp.linearCombination_single,one_smul]
    exact chosen_read_colevel_coordinates F A₂ a₂ C₂ p h₂ R hR _

/-- The true basis changes preserve bijectivity in BOTH directions. This is
an equivalence, not a claim that the actual geometric boundary is invertible. -/
theorem adjacentBoundary_bijective_iff (F : JointFamily U g f₀ f₁ u v N)
    (A₂ : JointRoundings F c₂ ρ₂) (a₂ : A₂.cut.adjunction≃ₜupperCarrier F A₂)
    (C₂ : ReadGeometry F A₂ a₂)
    (A₃ : JointRoundings F c₃ ρ₃) (a₃ : A₃.cut.adjunction≃ₜupperCarrier F A₃)
    (hαβ : c₂+A₂.b/4≤c₃-A₃.cut.δ)
    (Sret : StrongSublevelRetraction g (c₂+A₂.b/4) (c₃-A₃.cut.δ) hαβ) :
    Bijective (adjacentBoundaryMap F A₂ a₂ C₂ A₃ a₃ hαβ Sret) ↔
      Bijective (geometricBoundary F A₂ a₂ A₃ a₃ C₂.smooth.continuous hαβ Sret) := by
  let C:=colevelCoordinates F A₂ a₂ C₂
  let B:=colevelThreeBasisMap F A₃ a₃
  let G:=geometricBoundary F A₂ a₂ A₃ a₃ C₂.smooth.continuous hαβ Sret
  have hC : Bijective C :=
    (LinearEquiv.ofBijective (colevelBasisMap F A₂ a₂)
      (actual_colevel_two_basis P U g f₀ f₁ u v c₂ ρ₂ N F A₂ a₂ C₂).1).symm.bijective
  have hB : Bijective B :=
    actual_colevel_three_basis P U g f₀ f₁ u v c₃ ρ₃ N F A₃ a₃ C₂.smooth.continuous
  change Bijective (C ∘ G ∘ B) ↔ Bijective G
  constructor
  · intro h
    constructor
    · intro x y hxy
      obtain ⟨u,rfl⟩:=hB.2 x
      obtain ⟨v,rfl⟩:=hB.2 y
      apply congrArg B
      exact h.1 (congrArg C hxy)
    · intro z
      obtain ⟨x,hx⟩:=h.2 (C z)
      exact ⟨B x,hC.1 hx⟩
  · intro h
    exact hC.comp (h.comp hB)

#print axioms adjacentBoundary_bijective_iff

#print axioms linearMap_finsupp_column_expansion
#print axioms adjacentColevelBoundaryTarget_holds
end Poincare4D.ActualAdjacentColevelBoundary
