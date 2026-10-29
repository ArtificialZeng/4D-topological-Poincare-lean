import OriginalSourceGraphTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSourceGraph
open Set Function Metric Topology
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualOriginalJointPlumbing
open ActualOriginalFiniteMixedPlumbing ActualOriginalFiniteSelfPlumbing ActualOriginalCutOpposingSelfPlumbing
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  {cap g : ℂ → X} {S C : Set ℂ}

lemma original_generators_finite (J : JointFinitePlumbing cap g S C) : Finite (JointIndex cap g S C) := by
  let : Fintype (MixedPairs cap g S C) := J.mixed.finite_pairs.fintype
  let : Fintype (SelfCenters cap S) := J.capSelf.finite_images.fintype
  let : Fintype (SelfCenters g C) := J.opposingSelf.finite_images.fintype
  infer_instance

lemma source_endpoint_value (J : JointFinitePlumbing cap g S C) :
    ∀ j,sourceEval cap g (sourceLeft J j)=sourceEval cap g (sourceRight J j) := by
  rintro (p|q|q)
  · exact p.property.2.2
  · exact (J.capSelf.left_value q).trans (J.capSelf.right_value q).symm
  · exact (J.opposingSelf.left_value q).trans (J.opposingSelf.right_value q).symm

lemma source_endpoints_related (J : JointFinitePlumbing cap g S C) (j : JointIndex cap g S C) :
    sourceSetoid J (sourceLeft J j) (sourceRight J j) :=
  Relation.EqvGen.rel _ _ ⟨j,rfl,rfl⟩

lemma source_edge_value (J : JointFinitePlumbing cap g S C) {p q : SourceSum S C}
    (h : SourceEdge J p q) : sourceEval cap g p=sourceEval cap g q := by
  obtain ⟨j,rfl,rfl⟩ := h
  exact source_endpoint_value J j

lemma source_generated_value (J : JointFinitePlumbing cap g S C) {p q : SourceSum S C}
    (h : sourceSetoid J p q) : sourceEval cap g p=sourceEval cap g q := by
  change Relation.EqvGen (SourceEdge J) p q at h
  induction h with
  | rel _ _ h => exact source_edge_value J h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- A genuine original off-diagonal pair produces its actual physical self
center, and all_preimages gives precisely the two chosen ORIGINAL orders. -/
lemma actual_two_preimages {f : ℂ → X} {R : Set ℂ} {M : Set X}
    (A : FiniteSelfAvoidingAtlas f R M) (x y : R) (hne : x.val≠y.val) (h : f x.val=f y.val) :
    ∃ q : SelfCenters f R,
      (x.val=A.leftPoint q ∧ y.val=A.rightPoint q) ∨
      (x.val=A.rightPoint q ∧ y.val=A.leftPoint q) := by
  have hDouble : f x.val∈doublePointImages f R :=
    ⟨x.val,⟨(x.val,y.val),⟨x.property,y.property,hne,h⟩,rfl⟩,rfl⟩
  let q : SelfCenters f R := ⟨f x.val,hDouble⟩
  have hx := A.all_preimages q x.val x.property rfl
  have hy := A.all_preimages q y.val y.property h.symm
  refine ⟨q,?_⟩
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact False.elim (hne (hx.trans hy.symm))
  · exact Or.inl ⟨hx,hy⟩
  · exact Or.inr ⟨hx,hy⟩
  · exact False.elim (hne (hx.trans hy.symm))

lemma original_cap_pair_related (J : JointFinitePlumbing cap g S C) (x y : S)
    (h : cap x.val=cap y.val) : sourceSetoid J (Sum.inl x) (Sum.inl y) := by
  by_cases hxy : x=y
  · subst y;exact Relation.EqvGen.refl _
  have hne : x.val≠y.val := fun e => hxy (Subtype.ext e)
  obtain ⟨q,(⟨hx,hy⟩|⟨hx,hy⟩)⟩ := actual_two_preimages J.capSelf x y hne h
  · have hl : (Sum.inl x : SourceSum S C)=sourceLeft J (Sum.inr (Sum.inl q)) :=
      congrArg Sum.inl (Subtype.ext hx)
    have hr : (Sum.inl y : SourceSum S C)=sourceRight J (Sum.inr (Sum.inl q)) :=
      congrArg Sum.inl (Subtype.ext hy)
    rw [hl,hr]
    exact source_endpoints_related J _
  · have hr : (Sum.inl x : SourceSum S C)=sourceRight J (Sum.inr (Sum.inl q)) :=
      congrArg Sum.inl (Subtype.ext hx)
    have hl : (Sum.inl y : SourceSum S C)=sourceLeft J (Sum.inr (Sum.inl q)) :=
      congrArg Sum.inl (Subtype.ext hy)
    rw [hr,hl]
    exact Relation.EqvGen.symm _ _ (source_endpoints_related J _)

lemma original_opposing_pair_related (J : JointFinitePlumbing cap g S C) (x y : C)
    (h : g x.val=g y.val) : sourceSetoid J (Sum.inr x) (Sum.inr y) := by
  by_cases hxy : x=y
  · subst y;exact Relation.EqvGen.refl _
  have hne : x.val≠y.val := fun e => hxy (Subtype.ext e)
  obtain ⟨q,(⟨hx,hy⟩|⟨hx,hy⟩)⟩ := actual_two_preimages J.opposingSelf x y hne h
  · have hl : (Sum.inr x : SourceSum S C)=sourceLeft J (Sum.inr (Sum.inr q)) :=
      congrArg Sum.inr (Subtype.ext hx)
    have hr : (Sum.inr y : SourceSum S C)=sourceRight J (Sum.inr (Sum.inr q)) :=
      congrArg Sum.inr (Subtype.ext hy)
    rw [hl,hr]
    exact source_endpoints_related J _
  · have hr : (Sum.inr x : SourceSum S C)=sourceRight J (Sum.inr (Sum.inr q)) :=
      congrArg Sum.inr (Subtype.ext hx)
    have hl : (Sum.inr y : SourceSum S C)=sourceLeft J (Sum.inr (Sum.inr q)) :=
      congrArg Sum.inr (Subtype.ext hy)
    rw [hr,hl]
    exact Relation.EqvGen.symm _ _ (source_endpoints_related J _)

lemma original_mixed_pair_related (J : JointFinitePlumbing cap g S C) (x : S) (y : C)
    (h : cap x.val=g y.val) : sourceSetoid J (Sum.inl x) (Sum.inr y) := by
  let p : MixedPairs cap g S C := ⟨(x.val,y.val),⟨x.property,y.property,h⟩⟩
  exact source_endpoints_related J (Sum.inl p)

/-- Exact fibers are a THEOREM of the finite endpoint graph, not its definition. -/
lemma source_value_generated (J : JointFinitePlumbing cap g S C) {p q : SourceSum S C}
    (h : sourceEval cap g p=sourceEval cap g q) : sourceSetoid J p q := by
  rcases p with x|x <;> rcases q with y|y
  · exact original_cap_pair_related J x y h
  · exact original_mixed_pair_related J x y h
  · exact Relation.EqvGen.symm _ _ (original_mixed_pair_related J y x h.symm)
  · exact original_opposing_pair_related J x y h

lemma original_source_relation_iff (J : JointFinitePlumbing cap g S C) (p q : SourceSum S C) :
    sourceSetoid J p q ↔ sourceEval cap g p=sourceEval cap g q :=
  ⟨source_generated_value J,source_value_generated J⟩

theorem originalSourceGraphTarget_holds : originalSourceGraphTarget := by
  intro X _ _ _ _ cap g S C J
  exact ⟨{
    generators_finite := original_generators_finite J
    endpoint_value := source_endpoint_value J
    relation_iff := original_source_relation_iff J }⟩

end Poincare4D.ActualOriginalSourceGraph
#print axioms Poincare4D.ActualOriginalSourceGraph.originalSourceGraphTarget_holds
