import PlumbingCollisionQuotientTarget
import GlobalPlumbingConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPlumbingCollisionClassification
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

open ActualGlobalPlumbingCompatibility
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

variable {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}

theorem step_source_interior (G : CompatiblePlumbingData d S P) {p q : Ambient}
    (h : originalPlumbingStep G p q) : p.1∈interior S ∧ q.1∈interior S := by
  obtain ⟨i,hp,hq,_⟩ := h
  constructor
  · apply (G.source_interior i).1
    refine ⟨p.1-i.val.val.1,ball_subset_closedBall hp,?_⟩
    abel
  · apply (G.source_interior i).2
    refine ⟨q.1-i.val.val.2,ball_subset_closedBall hq,?_⟩
    abel

/-- Equivalence closure cannot create new boundary identifications. -/
theorem prescribed_eq_or_interior (G : CompatiblePlumbingData d S P) (r : ℝ)
    {p q : CompactParameters S r} (h : (prescribedPlumbingSetoid G r).r p q) :
    p=q ∨ (p.val.1∈interior S ∧ q.val.1∈interior S) := by
  change Relation.EqvGen (fun p q : CompactParameters S r=>originalPlumbingStep G p.val q.val) p q at h
  induction h with
  | rel a b hab => exact Or.inr (step_source_interior G hab)
  | refl a => exact Or.inl rfl
  | symm a b hab ih =>
    rcases ih with he | hi
    · exact Or.inl he.symm
    · exact Or.inr ⟨hi.2,hi.1⟩
  | trans a b c hab hbc ih1 ih2 =>
    rcases ih1 with he | hi1
    · subst b
      exact ih2
    · rcases ih2 with he | hi2
      · subst c
        exact Or.inr hi1
      · exact Or.inr ⟨hi1.1,hi2.2⟩

theorem original_boundary_quotient_eq_iff (G : CompatiblePlumbingData d S P) (r : ℝ)
    (p q : CompactParameters S r) (hp : p.val.1∈frontier S) :
    (Quotient.mk (prescribedPlumbingSetoid G r) p=Quotient.mk _ q ↔ p=q) := by
  refine ⟨?_,fun h=>congrArg (Quotient.mk _) h⟩
  intro he
  rcases prescribed_eq_or_interior G r (Quotient.exact he) with he | hi
  · exact he
  · exact False.elim (Set.disjoint_left.mp disjoint_interior_frontier hi.1 hp)

end Poincare4D.ActualPlumbingCollisionClassification
