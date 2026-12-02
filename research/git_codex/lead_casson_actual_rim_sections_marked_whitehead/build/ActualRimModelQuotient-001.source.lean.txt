import ActualRimMarkedCoordinates
import DesignComponents

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CoreCassonTarget (NoTerminalVertices)
open CassonDesignRealization.ArbitraryTree
open ActualSignedRamifiedDesignBridge (Parameters)
open ActualDepthDesign
open ActualDesignComplement
open ActualDesignDecomposition (endRel disjoint_actPath parameterDecomposition_holds)
open ActualDesignComponents (componentRel act_nested_tubes endRel_iff_componentRel
  parameterWhiteheadStructure_holds)
open ActualStableStage (definingData region_eq)
open CorrectedPresentation (definingData_relation_eq relation_iff)

private abbrev actualTubeRelation (T : LevelTree) : Parameters → Parameters → Prop :=
  endRel (actualEnds T) (fun d v => range (actPath T d v))

variable {T : LevelTree} (hT : NoTerminalVertices T)

private theorem rimRelation_iff_related (x y : normalRim T) :
    rimRelation hT x y ↔ (actualRegions T).Related x.val y.val := by
  unfold rimRelation
  rw [definingData_relation_eq _ (region_eq hT), ← relation_iff]

/-- Comparing relations uses the next original region to recover the
whole original parent rim section, including its corner parameters. -/
theorem rimRelation_iff_parameter (a b : Parameters) :
    rimRelation hT (rimCoordinates T a) (rimCoordinates T b) ↔
      endRel (actualEnds T) (fun d v => range (actPath T d v)) a b := by
  rw [rimRelation_iff_related hT]
  constructor
  · rintro (h | h)
    · exact Or.inl ((rimCoordinates T).injective (Subtype.ext h))
    have shared : ∀ d, ∃ v : Vertex T d,
        a ∈ range (actPath T d v) ∧ b ∈ range (actPath T d v) := by
      intro d
      obtain ⟨v,ha,hb⟩ := h (d+1)
      refine ⟨(T.children d v).1, (rimCoordinates_mem_node T d _ a).mp ?_,
        (rimCoordinates_mem_node T d _ b).mp ?_⟩
      · exact childRegion_inter_rim_subset_parentSection T d v ⟨ha,(rimCoordinates T a).property⟩
      · exact childRegion_inter_rim_subset_parentSection T d v ⟨hb,(rimCoordinates T b).property⟩
    right
    refine ⟨mem_iInter.mpr (fun d => ?_), mem_iInter.mpr (fun d => ?_), ?_⟩
    · obtain ⟨v,ha,_⟩ := shared d
      exact mem_iUnion.mpr ⟨v,ha⟩
    · obtain ⟨v,_,hb⟩ := shared d
      exact mem_iUnion.mpr ⟨v,hb⟩
    · intro d v
      obtain ⟨w,ha,hb⟩ := shared d
      constructor
      · intro hva
        have he : v = w := by
          by_contra hne
          exact disjoint_left.mp (disjoint_actPath T d v w hne) hva ha
        rwa [he]
      · intro hvb
        have he : v = w := by
          by_contra hne
          exact disjoint_left.mp (disjoint_actPath T d v w hne) hvb hb
        rwa [he]
  · rintro (rfl | ⟨ha,_,hab⟩)
    · exact Or.inl rfl
    · right
      intro d
      obtain ⟨v,hva⟩ := mem_iUnion.mp (mem_iInter.mp ha d)
      exact ⟨v,nodeRimSection_subset_region T d v ((rimCoordinates_mem_node T d v a).mpr hva),
        nodeRimSection_subset_region T d v ((rimCoordinates_mem_node T d v b).mpr ((hab d v).mp hva))⟩

private theorem rimInverseRespects {x y : normalRim T} (h : rimRelation hT x y) :
    actualTubeRelation T ((rimCoordinates T).symm x) ((rimCoordinates T).symm y) := by
  apply (rimRelation_iff_parameter hT _ _).mp
  simpa only [Homeomorph.apply_symm_apply] using h

/-- The bijection of the two literal quotients acts by the same original
coface parametrization on representatives. -/
def parameterRimHomeomorph :
    Quot (endRel (actualEnds T) (fun d v => range (actPath T d v))) ≃ₜ RimQuotient hT where
  toFun := Quot.map (rimCoordinates T) (fun _ _ h => (rimRelation_iff_parameter hT _ _).mpr h)
  invFun := Quot.map (rimCoordinates T).symm (fun _ _ h => rimInverseRespects hT h)
  left_inv := Quot.ind fun a => congrArg (Quot.mk (actualTubeRelation T))
    ((rimCoordinates T).symm_apply_apply a)
  right_inv := Quot.ind fun x => congrArg (Quot.mk (rimRelation hT))
    ((rimCoordinates T).apply_symm_apply x)
  continuous_toFun := continuous_quot_map _ (rimCoordinates T).continuous
  continuous_invFun := continuous_quot_map _ (rimCoordinates T).symm.continuous

private theorem actualComponentRelation (a b : Parameters) :
    endRel (actualEnds T) (fun d v => range (actPath T d v)) a b ↔
      componentRel (actualEnds T) a b :=
  endRel_iff_componentRel (act_nested_tubes T) a b

/-- The parameter comparison supplied by the same simultaneous signed
design, on the connected-component decompositions. -/
private theorem markedComponentComparison (T : LevelTree) :
    ∃ h : Quot (componentRel (actualEnds T)) ≃ₜ Quot (componentRel (standardEnds T)),
      (∀ x : actualExterior T, h (Quot.mk _ x.val) = Quot.mk _ (designExteriorHomeomorph T x).val) ∧
      (∀ x ∈ actualEnds T, ∀ y ∈ standardEnds T,
        (∀ d (v : Vertex T d), x ∈ range (actPath T d v) ↔ y ∈ range (stdPath T d v)) →
        h (Quot.mk _ x) = Quot.mk _ y) := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := parameterWhiteheadStructure_holds T
  exact h

/-- A representative in the *original* positive frontier, applying the
original quotient map to the literal source coface point. -/
def positiveFrontierPoint (a : Parameters) : (definingData T hT).positiveFrontier :=
  rimFrontierHomeomorph hT (Quot.mk (rimRelation hT) (rimCoordinates T a))

theorem positiveFrontierPoint_read (a : Parameters) :
    (positiveFrontierPoint hT a).val = (definingData T hT).q (rimCoordinates T a).val :=
  rimFrontierHomeomorph_read hT (rimCoordinates T a)

/-- The original positive frontier and the standard signed parameter
model have the same connected-component quotient with the same exterior
and branch reads. -/
def standardPositiveFrontierHomeomorph :
    (definingData T hT).positiveFrontier ≃ₜ Quot (componentRel (standardEnds T)) :=
  (rimFrontierHomeomorph hT).symm.trans ((parameterRimHomeomorph hT).symm.trans
    ((CorrectedPresentation.quotientHomeomorph (actualComponentRelation (T := T))).trans
      (Classical.choose (markedComponentComparison T))))

private theorem standardPositiveFrontierHomeomorph_rep (a : Parameters) :
    standardPositiveFrontierHomeomorph hT (positiveFrontierPoint hT a) =
      Classical.choose (markedComponentComparison T) (Quot.mk _ a) := by
  have hparam : (parameterRimHomeomorph hT).symm
      (Quot.mk (rimRelation hT) (rimCoordinates T a)) =
      Quot.mk (actualTubeRelation T) a :=
    (parameterRimHomeomorph hT).symm_apply_eq.mpr rfl
  simp only [standardPositiveFrontierHomeomorph, positiveFrontierPoint, Homeomorph.trans_apply,
    Homeomorph.symm_apply_apply, hparam]
  rfl

theorem standardPositiveFrontierHomeomorph_exterior (a : actualExterior T) :
    standardPositiveFrontierHomeomorph hT (positiveFrontierPoint hT a.val) =
      Quot.mk _ (designExteriorHomeomorph T a).val := by
  rw [standardPositiveFrontierHomeomorph_rep]
  exact (Classical.choose_spec (markedComponentComparison T)).1 a

theorem standardPositiveFrontierHomeomorph_sameBranch
    (a : Parameters) (ha : a ∈ actualEnds T) (b : Parameters) (hb : b ∈ standardEnds T)
    (hab : ∀ d (v : Vertex T d), (rimCoordinates T a).val ∈ nodeRimSection T d v ↔
        b ∈ range (stdPath T d v)) :
    standardPositiveFrontierHomeomorph hT (positiveFrontierPoint hT a) = Quot.mk _ b := by
  rw [standardPositiveFrontierHomeomorph_rep]
  apply (Classical.choose_spec (markedComponentComparison T)).2 a ha b hb
  intro d v
  exact (rimCoordinates_mem_node T d v a).symm.trans (hab d v)

theorem standardPositiveFrontierHomeomorph_outer (a : Parameters) (ha : ‖(a.2 : ℂ)‖ = 2) :
    standardPositiveFrontierHomeomorph hT (positiveFrontierPoint hT a) = Quot.mk _ a := by
  have h := standardPositiveFrontierHomeomorph_exterior hT ⟨a,boundaryP_mem_actualExterior T a ha⟩
  rwa [designExteriorHomeomorph_outer T a ha] at h

/-- Both directions of branch matching use the whole original node section
at every depth. -/
theorem actualRimBranch_correspondence :
    (∀ a ∈ actualEnds T, ∃ b ∈ standardEnds T, ∀ d (v : Vertex T d),
      (rimCoordinates T a).val ∈ nodeRimSection T d v ↔ b ∈ range (stdPath T d v)) ∧
    (∀ b ∈ standardEnds T, ∃ a ∈ actualEnds T, ∀ d (v : Vertex T d),
      (rimCoordinates T a).val ∈ nodeRimSection T d v ↔ b ∈ range (stdPath T d v)) := by
  obtain ⟨_,_,_,hAB,hBA,_⟩ := parameterDecomposition_holds T
  constructor
  · intro a ha
    obtain ⟨b,hb,hab⟩ := hAB a ha
    exact ⟨b,hb,fun d v => (rimCoordinates_mem_node T d v a).trans (hab d v)⟩
  · intro b hb
    obtain ⟨a,ha,hab⟩ := hBA b hb
    exact ⟨a,ha,fun d v => (rimCoordinates_mem_node T d v a).trans (hab d v)⟩

/-- Restricting an original branch fiber to the normal rim reads every
one of its original vertex labels in the signed parameter model. -/
theorem rimCoordinates_mem_branchFiber (b : CassonGeometricControl.End T) (a : Parameters) :
    (rimCoordinates T a).val ∈ (actualRegions T).branchFiber b ↔
      ∀ d, a ∈ range (actPath T d (b.val d)) := by
  calc
    _ ↔ (rimCoordinates T a).val ∈ (actualRegions T).branchFiber b ∩ normalRim T :=
      ⟨fun h => ⟨h,(rimCoordinates T a).property⟩, And.left⟩
    _ ↔ _ := by
      rw [originalBranchFiber_inter_rim_eq]
      simp only [mem_iInter]
      exact forall_congr' (fun d => rimCoordinates_mem_node T d (b.val d) a)

/-- Every original four-dimensional branch point has a representative
whose standard class retains its original vertex at every depth. -/
theorem standardPositiveFrontierHomeomorph_originalBranch (b : CassonGeometricControl.End T) :
    ∃ (a y : Parameters), (positiveFrontierPoint hT a).val =
      (definingData T hT).q ((actualRegions T).branchPoint b) ∧ y ∈ standardEnds T ∧
      (∀ d, y ∈ range (stdPath T d (b.val d))) ∧
      standardPositiveFrontierHomeomorph hT (positiveFrontierPoint hT a) = Quot.mk _ y := by
  obtain ⟨x,hx,hr⟩ := originalBranchFiber_meets_normalRim T b
  obtain ⟨a,ha⟩ := (rimCoordinates T).surjective ⟨x,hr⟩
  have hf : (rimCoordinates T a).val ∈ (actualRegions T).branchFiber b := ha.symm ▸ hx
  have hpath := (rimCoordinates_mem_branchFiber b a).mp hf
  have hend : a ∈ actualEnds T := mem_iInter.mpr fun d => mem_iUnion.mpr ⟨b.val d,hpath d⟩
  obtain ⟨y,hy,hxy⟩ := actualRimBranch_correspondence.1 a hend
  refine ⟨a,y,?_,hy,fun d => (hxy d (b.val d)).mp
    ((rimCoordinates_mem_node T d (b.val d) a).mpr (hpath d)),
    standardPositiveFrontierHomeomorph_sameBranch hT a hend y hy hxy⟩
  rw [positiveFrontierPoint_read]
  exact ((defining_q_branchFiber_iff hT b (rimCoordinates T a).val).mpr hf).symm

end Poincare4D.ActualFrontier
