import ChosenColevelCoordinatesTarget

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

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Work over the literal sublevel carrier of the original specification;
this avoids implicit Membership instances mixing two reducible carrier names. -/
theorem upperSelectedRead_unique (F : JointFamily U g f₀ f₁ u v N)
    (ε t : ℝ) (T : CutFamily F c ε)
    (a : T.adjunction≃ₜ({x : CappedCylinder (U:Set P) | g x≤t}:Set _))
    (hg : Continuous g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (R : C(({x : CappedCylinder (U:Set P) | g x≤t}:Set _),OnePoint OpenCore))
    (hR : upperSelectedReadSpecification T a p h₂ R) :
    R=actualUpperSelectedRead T a p h₂ hg := by
  apply ContinuousMap.ext
  intro y
  by_cases hy:y∈upperDiscarded T a p
  · exact ((hR.2.1 y).mpr hy).trans
      ((actualUpperSelectedRead_infty_iff T a p h₂ hg y).mpr hy).symm
  · obtain ⟨Q,e,hQ,he⟩:=hR.1
    have hyQ : y∈(Q : Set _) := by rw [hQ];exact hy
    obtain ⟨w,hw⟩:=e.surjective ⟨y,hyQ⟩
    have hpoint : y=upperSelectedPoint T a p h₂ (interiorHandle w) := by
      simpa only [hw] using he w
    rw [hpoint]
    exact (hR.2.2.1 (closedCore w.1) w.2).trans
      (actualUpperSelectedRead_closed_cell T a p h₂ hg (closedCore w.1) w.2).symm

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Actual chosen read on SAME original A and same original carrier. -/
theorem chosenRead_eq_actual (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (C : ReadGeometry F A a)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (R : C(upperCarrier F A,OnePoint OpenCore))
    (hR : upperSelectedReadSpecification A.cut a p h₂ R) :
    R=actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous :=
  upperSelectedRead_unique F ρ (c+A.b/4) A.cut a C.smooth.continuous p h₂ R hR

theorem colevelCoordinates_basis (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (C : ReadGeometry F A a)
    (x : AllTwo F c→₀ℤ) :
    colevelCoordinates F A a C (colevelBasisMap F A a x)=x :=
  (LinearEquiv.ofBijective (colevelBasisMap F A a)
    (actual_colevel_two_basis P U g f₀ f₁ u v c ρ N F A a C).1).symm_apply_apply x

theorem basis_colevelCoordinates (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (C : ReadGeometry F A a)
    (ξ : integralRelativeHomology 2 (transportedLowerCut F A a)) :
    colevelBasisMap F A a (colevelCoordinates F A a C ξ)=ξ :=
  (LinearEquiv.ofBijective (colevelBasisMap F A a)
    (actual_colevel_two_basis P U g f₀ f₁ u v c ρ N F A a C).1).apply_symm_apply ξ

/-- Same R, actual ξ: compare actual pair maps, then use the genuine full
basis inverse. No coefficient or vanishing is an input. -/
theorem chosen_read_colevel_coordinates
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (C : ReadGeometry F A a)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (R : C(upperCarrier F A,OnePoint OpenCore))
    (hR : upperSelectedReadSpecification A.cut a p h₂ R)
    (ξ : integralRelativeHomology 2 (transportedLowerCut F A a)) :
    integralRelativeHomologyMap 2 R (chosenRead_maps F A a p h₂ R hR) ξ=
      (colevelCoordinates F A a C ξ) ⟨.inl p,h₂⟩ • targetGenerator := by
  have heq:=chosenRead_eq_actual F A a C p h₂ R hR
  subst R
  have h:=actual_read_basis_coordinates F A a C p h₂ (colevelCoordinates F A a C ξ)
  rw [basis_colevelCoordinates] at h
  exact h

theorem chosenColevelCoordinatesTarget_holds : chosenColevelCoordinatesTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v c ρ N F A a C
  refine ⟨colevelCoordinates_basis F A a C,basis_colevelCoordinates F A a C,?_⟩
  intro p h₂ R hR
  exact ⟨chosenRead_eq_actual F A a C p h₂ R hR,
    chosen_read_colevel_coordinates F A a C p h₂ R hR⟩

#print axioms chosenRead_eq_actual
#print axioms chosen_read_colevel_coordinates
#print axioms chosenColevelCoordinatesTarget_holds
end Poincare4D.ActualChosenColevelCoordinates
