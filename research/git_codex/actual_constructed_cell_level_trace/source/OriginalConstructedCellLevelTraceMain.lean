import ConstructedCellTraceCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualConstructedCellLevelTrace
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualAllStrataPairPasting ActualJointGlobalRegularFamily ActualJointDeepTransport
open HCAllStrataCriticalValueContract NativeComparisonTransport ControlledAllStrataAttachment NativeJointSuspension
open ActualOriginalUpperSelectedRead ActualOriginalSelectedCellCollapse ActualOriginalTwoHandleCollapse
open ActualOriginalCommonDeepPair ActualOriginalTwoCoreRelativeRead ActualOriginalCellularReadNormalization
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem actual_original_constructed_cell_level_trace : originalConstructedCellLevelTraceTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N F hends c hc η hη hg hsub hbottom htop
  obtain ⟨r,hr,_hinside,hgiso,hf₀iso,hf₁iso⟩ := common_band_checkpoint F hends c hc
  let η' : ℝ := min η (r/2)
  have hη' : 0<η' := lt_min hη (half_pos hr)
  obtain ⟨ρ,hρ,hρη,A,S,E,hE,hdeep,_hupper,_hEends,_hEiends,
    e0,he0,_he0inverse,he0ends,he0iends⟩ :=
    exists_actual_joint_upper_transport_fixing_deep F hends c hc η' hη' hg hsub hbottom htop
  have hρηold : ρ≤η := hρη.trans (min_le_left η (r/2))
  have hbr : A.b≤r := by
    have hsmall : A.b≤r/2 := A.small.trans (hρη.trans (min_le_right η (r/2)))
    linarith
  have hreg : lowerBandRegularity F A :=
    lowerBandRegularity_of_isolation F A hbr hgiso hf₀iso hf₁iso
  let e : (A.cut.lowerSet∪range A.cut.allCellMap : Set (CappedCylinder (U:Set P))) ≃ₜ
      ({x : CappedCylinder (U:Set P) | g x≤c+A.b/4}:Set _) :=
    (controlledAllStrataPastingHomeomorph A).trans e0
  have hevalue (x) : (e x).val=E (controlledAllStrataPastingHomeomorph A x).val :=
    he0 (controlledAllStrataPastingHomeomorph A x)
  have hefix (x) (hx : g x.val≤c-A.b) : (e x).val=x.val := by
    calc (e x).val=E (controlledAllStrataPastingHomeomorph A x).val := hevalue x
         _=E x.val := congrArg E (controlledAllStrataPastingHomeomorph_deep_fixed A x hx)
         _=x.val := (hdeep x.val hx).1
  have heifix (y) (hy : g y.val≤c-A.b) : (e.symm y).val=y.val := by
    let x : (A.cut.lowerSet∪range A.cut.allCellMap : Set (CappedCylinder (U:Set P))) :=
      ⟨y.val,Or.inl (by change g y.val≤c-A.cut.δ;rw [A.cut_eq];linarith [A.positive])⟩
    have hh : e x=y := Subtype.ext (hefix x hy)
    calc (e.symm y).val=(e.symm (e x)).val := congrArg (fun z=>(e.symm z).val) hh.symm
         _=x.val := congrArg Subtype.val (e.symm_apply_apply x)
         _=y.val := rfl
  have heends (x) := And.intro
    ((he0ends (controlledAllStrataPastingHomeomorph A x)).1.trans
      (controlledAllStrataPastingHomeomorph_ends_iff A x).1)
    ((he0ends (controlledAllStrataPastingHomeomorph A x)).2.trans
      (controlledAllStrataPastingHomeomorph_ends_iff A x).2)
  have heiends (y) := And.intro
    ((controlledAllStrataPastingHomeomorph_symm_ends_iff A (e0.symm y)).1.trans (he0iends y).1)
    ((controlledAllStrataPastingHomeomorph_symm_ends_iff A (e0.symm y)).2.trans (he0iends y).2)
  let a := (A.cut.unionHomeomorph hg.continuous).trans e
  have halower (x : A.cut.lowerSet) :
      (a (A.cut.lowerCopy x)).val=(e ⟨x.val,Or.inl x.property⟩).val := by
    exact congrArg (fun z=>(e z).val) (Subtype.ext (A.cut.unionHomeomorph_lower hg.continuous x))
  have halowerdeep (x : A.cut.lowerSet) (hx : g x.val≤c-A.b) :
      (a (A.cut.lowerCopy x)).val=x.val := by
    rw [halower]
    exact hefix ⟨x.val,Or.inl x.property⟩ hx
  have hacell (q : A.cut.cells) : (a (A.cut.cellCopy q)).val=
      (e ⟨A.cut.allCellMap q,Or.inr ⟨q,rfl⟩⟩).val := by
    exact congrArg (fun z=>(e z).val) (Subtype.ext (A.cut.unionHomeomorph_cell hg.continuous q))
  have haends (z) := And.intro
    ((heends (A.cut.unionHomeomorph hg.continuous z)).1.trans
      (A.cut.unionHomeomorph_trace hg.continuous (range (bottom (U:Set P))) z))
    ((heends (A.cut.unionHomeomorph hg.continuous z)).2.trans
      (A.cut.unionHomeomorph_trace hg.continuous (range (top (U:Set P))) z))
  have hcommon : commonDeepPairProperty F A a :=
    actual_common_deep_pair P U g f₀ f₁ u v N F c ρ A a hg hsub hbottom htop hreg halowerdeep
  let C : ReadGeometry F A a := ⟨hg,hsub,hbottom,htop,hreg,halowerdeep⟩
  have hnorm : normalizedReadFamilyProperty F A a C :=
    actual_normalized_read_family P U g f₀ f₁ u v N F c ρ A a C
  have haconstruct (z) : (a z).val=S.endpointHomeomorph
      (controlledAllStrataPastingHomeomorph A (A.cut.unionHomeomorph hg.continuous z)).val := by
    change (e (A.cut.unionHomeomorph hg.continuous z)).val=_
    rw [hevalue,hE]
  have htrace : constructedCellLevelTraceProperty F A a :=
    actual_constructed_cell_level_trace P U g f₀ f₁ u v N F c ρ A hg S a haconstruct
  refine ⟨ρ,hρ,hρηold,A,S,E,hE,e,hevalue,hefix,heifix,heends,heiends,hdeep,
    a,(fun _=>rfl),halower,halowerdeep,hacell,haends,hreg,hcommon,C,hnorm,htrace,?_⟩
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

theorem actual_endpoint_zero_literal :
∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (H : CappedCylinder (U:Set P)×ℝ→ℝ) (ε : ℝ)
    (S : GeneralComparisonSuspension U H ε) (x : CappedCylinder (U:Set P)),
    H (S.endpointHomeomorph x,1)=0 ↔ H (x,0)=0 :=
  actual_endpoint_zero

theorem actual_initial_cell_level_trace_literal :
∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (c ρ : ℝ) (A : JointRoundings F c ρ)
    (hg : Continuous g) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (h₂ : F.interior.k p.val=2) (q : ClosedCell 2) (b : ClosedCell 3),
    normalizedFamily A
      ((controlledAllStrataPastingHomeomorph A
        (A.cut.unionHomeomorph hg (selectedPoint A.cut p h₂ (q,b)))).val,0)=0 ↔ ‖b.val‖=1 :=
  actual_initial_cell_level_trace

theorem actual_constructed_cell_level_trace_literal :
∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (c ρ : ℝ) (A : JointRoundings F c ρ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (_ha : ∀z,(a z).val=S.endpointHomeomorph
      (controlledAllStrataPastingHomeomorph A (A.cut.unionHomeomorph hg.continuous z)).val),
    constructedCellLevelTraceProperty F A a :=
  actual_constructed_cell_level_trace

theorem actual_original_constructed_cell_level_trace_literal :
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
      ∃S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200),
      ∃E : CappedCylinder (U:Set P)≃ₜCappedCylinder (U:Set P),
        E=S.endpointHomeomorph ∧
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
          constructedCellLevelTraceProperty F A a ∧
          ∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₂ : F.interior.k p.val=2,
            ∃R : C(({x : CappedCylinder (U:Set P) | g x≤c+A.b/4}:Set _),OnePoint OpenCore),
              upperSelectedReadSpecification A.cut a p h₂ R ∧
              ∀y,g y.val≤c-A.b → R y=OnePoint.infty :=
  actual_original_constructed_cell_level_trace

end Poincare4D.ActualConstructedCellLevelTrace
#print axioms Poincare4D.ActualConstructedCellLevelTrace.actual_original_constructed_cell_level_trace
