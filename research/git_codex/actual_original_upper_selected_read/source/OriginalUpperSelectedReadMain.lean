import ActualUpperSelectedRead
import LowerBandIsolation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalUpperSelectedRead
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualAllStrataPairPasting ActualJointGlobalRegularFamily ActualJointDeepTransport
open HCAllStrataCriticalValueContract NativeComparisonTransport ControlledAllStrataAttachment
open ActualOriginalSelectedCellCollapse ActualOriginalTwoHandleCollapse
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem actual_original_upper_selected_read : originalUpperSelectedReadTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N F hends c hc η hη hg hsub hbottom htop
  obtain ⟨r,hr,_hinside,hgiso,hf₀iso,hf₁iso⟩ := common_band_checkpoint F hends c hc
  let η' : ℝ := min η (r/2)
  have hη' : 0<η' := lt_min hη (half_pos hr)
  obtain ⟨ρ,hρ,hρη,A,E,e,hevalue,hefix,heifix,heends,heiends,hdeep,
    a,havalue,halower,halowerdeep,hacell,haends⟩ :=
    exists_actual_relative_all_cell_attachment F hends c hc η' hη' hg hsub hbottom htop
  have hρηold : ρ≤η := hρη.trans (min_le_left η (r/2))
  have hbr : A.b≤r := by
    have hbsmall : A.b≤r/2 := A.small.trans (hρη.trans (min_le_right η (r/2)))
    linarith
  have hregular : lowerBandRegularity F A :=
    lowerBandRegularity_of_isolation F A hbr hgiso hf₀iso hf₁iso
  refine ⟨ρ,hρ,hρηold,A,E,e,hevalue,hefix,heifix,heends,heiends,hdeep,
    a,havalue,halower,halowerdeep,hacell,haends,hregular,?_⟩
  intro p h₂
  refine ⟨actualUpperSelectedRead A.cut a p h₂ hg.continuous,
    actualUpperSelectedRead_specification A.cut a p h₂ hg.continuous,?_⟩
  intro y hy
  let x : A.cut.lowerSet := ⟨y.val,by
    change g y.val≤c-A.cut.δ
    rw [A.cut_eq]
    linarith [A.positive]⟩
  have hxy : a (A.cut.lowerCopy x)=y := Subtype.ext (halowerdeep x hy)
  rw [←hxy]
  exact actualUpperSelectedRead_lower A.cut a p h₂ hg.continuous x

theorem actual_upper_selected_read_literal :
∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (c ε t : ℝ) (T : CutFamily F c ε)
    (a : T.adjunction≃ₜ({x : CappedCylinder (U:Set P) | g x≤t}:Set _))
    (_hg : Continuous g) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (h₂ : F.interior.k p.val=2),
    ∃R : C(({x : CappedCylinder (U:Set P) | g x≤t}:Set _),OnePoint OpenCore),
      upperSelectedReadSpecification T a p h₂ R :=
  actual_upper_selected_read

theorem actual_original_upper_selected_read_literal :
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
          ∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₂ : F.interior.k p.val=2,
            ∃R : C(({x : CappedCylinder (U:Set P) | g x≤c+A.b/4}:Set _),OnePoint OpenCore),
              upperSelectedReadSpecification A.cut a p h₂ R ∧
              ∀y,g y.val≤c-A.b → R y=OnePoint.infty :=
  actual_original_upper_selected_read

end Poincare4D.ActualOriginalUpperSelectedRead
#print axioms Poincare4D.ActualOriginalUpperSelectedRead.actual_original_upper_selected_read
