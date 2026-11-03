import ActualCrossCellRead
import ActualSameCoreRead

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

theorem actual_normalized_read_family : normalizedReadFamilyTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N F c ρ A a C
  let K := fun (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)=>
    actualMarkedSourceCore F A a C.smooth.continuous p h₂
  refine ⟨K,?_⟩
  intro p h₂
  refine ⟨actualReadMapsTo F A a C p h₂,?_,?_⟩
  · rw [literal_read_core_composition]
    exact actualSameCoreRead_bijective F A a C p h₂
  · intro q hᵩ hqp
    exact differentCore_literal_pair_zero F A a C p h₂ q hᵩ hqp (K q hᵩ)
      (actualReadMapsTo F A a C p h₂)

/-- All actual geometry/context, source maps, boundary facts and normalized
pair readings are internally constructed while retaining the entire old tuple. -/
theorem actual_original_normalized_read_family : originalNormalizedReadFamilyTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N F hends c hc η hη hg hsub hbottom htop
  obtain ⟨ρ,hρ,hρη,A,E,e,hevalue,hefix,heifix,heends,heiends,hdeep,
    a,havalue,halower,halowerdeep,hacell,haends,hreg,hcommon,hreads⟩ :=
    actual_original_common_deep_pair P U g f₀ f₁ u v N F hends c hc η hη hg hsub hbottom htop
  let C : ReadGeometry F A a := ⟨hg,hsub,hbottom,htop,hreg,halowerdeep⟩
  refine ⟨ρ,hρ,hρη,A,E,e,hevalue,hefix,heifix,heends,heiends,hdeep,
    a,havalue,halower,halowerdeep,hacell,haends,hreg,hcommon,C,?_,hreads⟩
  exact actual_normalized_read_family P U g f₀ f₁ u v N F c ρ A a C

theorem actual_normalized_read_family_literal :
∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (c ρ : ℝ) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (C : ReadGeometry F A a),
    normalizedReadFamilyProperty F A a C :=
  actual_normalized_read_family

theorem actual_original_normalized_read_family_literal :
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
              ∀y,g y.val≤c-A.b → R y=OnePoint.infty :=
  actual_original_normalized_read_family

end Poincare4D.ActualOriginalCellularReadNormalization
#print axioms Poincare4D.ActualOriginalCellularReadNormalization.actual_original_normalized_read_family
