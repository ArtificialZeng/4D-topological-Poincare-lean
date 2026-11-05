import ColevelCoreReadFunctions

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualColevelTwoBasis
open DifferentialGeometry.Topology
open ProperCobordism ProperJointHandles AllStrataCommonCut
open ActualJointRoundingContract ActualOriginalCommonDeepPair
open ActualAllStrataLocalTwoPair ActualOriginalTwoCoreRelativeRead
open ActualOriginalCellularReadNormalization ActualOriginalSelectedCellCollapse
open ActualOriginalUpperSelectedRead
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

private theorem relativePairMap_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (A : Set X) (B : Set Y) (f g : C(X,Y))
    (hf : MapsTo f A B) (hg : MapsTo g A B) (h : f=g) :
    integralRelativeHomologyMap n f hf=integralRelativeHomologyMap n g hg := by
  cases h
  rfl

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ρ : ℝ} {N : Set (CappedCylinder (U:Set P))}

def actualInteriorRelativeRead (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ) (a : A.cut.adjunction≃ₜupperCarrier F A)
    (C : ReadGeometry F A a)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    integralRelativeHomology 2 (transportedLowerCut F A a) →ₗ[ℤ]
      integralRelativeHomology 2 targetPoint :=
  integralRelativeHomologyMap 2 (actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous)
    (actualReadMapsTo F A a C p h₂)

theorem actual_read_selected_core_class (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ) (a : A.cut.adjunction≃ₜupperCarrier F A)
    (C : ReadGeometry F A a)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    actualInteriorRelativeRead F A a C p h₂
      (integralRelativeHomologyMap 2 (allUpperCore2 F A a ⟨.inl p,h₂⟩)
        (allUpperCore2_maps F A a ⟨.inl p,h₂⟩) normalizedSourceClass)=targetGenerator := by
  let R:=actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous
  let K:=allUpperCore2 F A a ⟨.inl p,h₂⟩
  have heq:=relativePairMap_congr 2 sourceBoundary targetPoint (R.comp K) closedDiskReadMap
    ((actualReadMapsTo F A a C p h₂).comp (allUpperCore2_maps F A a ⟨.inl p,h₂⟩))
    closedDiskReadMap_boundary_maps (allUpperCore2_same_read_function F A a C p h₂)
  change integralRelativeHomologyMap 2 R _
    (integralRelativeHomologyMap 2 K _ normalizedSourceClass)=_
  rw [←LinearMap.comp_apply,←integralRelativeHomologyMap_comp,heq]
  exact normalizedSourceClass_read

theorem actual_read_other_core_class (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ) (a : A.cut.adjunction≃ₜupperCarrier F A)
    (C : ReadGeometry F A a)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (j : AllTwo F c) (hj : j.val≠.inl p) :
    actualInteriorRelativeRead F A a C p h₂
      (integralRelativeHomologyMap 2 (allUpperCore2 F A a j)
        (allUpperCore2_maps F A a j) normalizedSourceClass)=0 := by
  have hz:=relativeHomologyMap_zero_of_image_subspace 2
    ((actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous).comp (allUpperCore2 F A a j))
    ((actualReadMapsTo F A a C p h₂).comp (allUpperCore2_maps F A a j))
    (fun q => allUpperCore2_other_read_infty F A a C p h₂ j hj q)
  change integralRelativeHomologyMap 2 _ _ (integralRelativeHomologyMap 2 _ _ normalizedSourceClass)=0
  rw [←LinearMap.comp_apply,←integralRelativeHomologyMap_comp,hz,LinearMap.zero_apply]

def coordinateRead (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) (i : AllTwo F c) :
    (AllTwo F c→₀ℤ) →+ integralRelativeHomology 2 targetPoint where
  toFun x := x i • targetGenerator
  map_zero' := by simp
  map_add' x y := by simp [add_zsmul]

theorem actual_read_basis_coordinates (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ) (a : A.cut.adjunction≃ₜupperCarrier F A)
    (C : ReadGeometry F A a)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (x : AllTwo F c→₀ℤ) :
    actualInteriorRelativeRead F A a C p h₂ (colevelBasisMap F A a x)=
      x ⟨.inl p,h₂⟩ • targetGenerator := by
  have heq : (actualInteriorRelativeRead F A a C p h₂).toAddMonoidHom.comp
      (colevelBasisMap F A a).toAddMonoidHom=coordinateRead F c ⟨.inl p,h₂⟩ := by
    apply Finsupp.addHom_ext'
    intro j
    apply AddMonoidHom.ext_int
    change actualInteriorRelativeRead F A a C p h₂ (colevelBasisMap F A a (Finsupp.single j 1))=
      coordinateRead F c ⟨.inl p,h₂⟩ (Finsupp.single j 1)
    simp only [coordinateRead,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    rw [colevelBasisMap,Finsupp.linearCombination_single,one_smul]
    by_cases hj:j=⟨.inl p,h₂⟩
    · subst j
      rw [Finsupp.single_eq_same,one_zsmul]
      exact actual_read_selected_core_class F A a C p h₂
    · have hv : j.val≠.inl p := fun h => hj (Subtype.ext h)
      rw [Finsupp.single_eq_of_ne' hj,zero_zsmul]
      exact actual_read_other_core_class F A a C p h₂ j hv
  simpa only [AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,
    coordinateRead,AddMonoidHom.coe_mk,ZeroHom.coe_mk,int_smul_eq_zsmul]
    using congrArg (fun f => f x) heq

#print axioms actual_read_basis_coordinates
end Poincare4D.ActualColevelTwoBasis
