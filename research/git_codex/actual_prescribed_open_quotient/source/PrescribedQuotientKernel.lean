import PrescribedQuotientRoom
import Mathlib.Topology.Constructions
import LocalDiffeomorphRoom

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPrescribedOpenQuotient
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing ActualFinitePlumbingRooms
open OriginalRawGenericWhitneyFilling ActualPrescribedThickeningNextSpec
open ActualPrescribedPlumbingNextSpec ActualSameHNonlinearPlumbing
open ActualPrescribedGlobalCollisionNextSpec

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {S O : Set ℂ} {u : ∀ z:ℂ,TangentSpace JFour (d z)}


open ActualPrescribedQuotientNextSpec ActualPrescribedGlobalCollisions ActualEmbeddedNormalNeighborhood
set_option linter.style.haveILetI false

variable {P : IsolatedDoublePointPacket d S} {δ ρ : ℝ}

/-- Each genuine nonlinear generator lies over original interior source points.
The partial-chart inverse laws are applied on their actual targets. -/
theorem step_source_interior (Tn : PrescribedThickening d S O u)
    (J : ∀ i:P.representatives,SameHPairNormalization Tn P i δ ρ) {p q : Ambient}
    (h : prescribedPlumbingStep Tn P J p q) : p.1∈interior S ∧ q.1∈interior S := by
  obtain ⟨i,hp,hq,_⟩ := h
  have hl := ((J i).left_room _ ((J i).left.toPartialEquiv.map_target hp)).1.2
  have hr := ((J i).right_room _ ((J i).right.toPartialEquiv.map_target hq)).1.2
  rw [(J i).left.toPartialEquiv.right_inv hp] at hl
  rw [(J i).right.toPartialEquiv.right_inv hq] at hr
  have hc : i.val.val.1+(p.1-i.val.val.1)=p.1 := by abel
  have hd : i.val.val.2+(q.1-i.val.val.2)=q.1 := by abel
  exact ⟨hc ▸ hl,hd ▸ hr⟩

/-- The explicitly generated setoid equals the actual H fibers, as a theorem. -/
theorem nonlinear_kernel (Tn : PrescribedThickening d S O u)
    (J : ∀ i:P.representatives,SameHPairNormalization Tn P i δ ρ)
    (Ω : Set ℂ) (r : ℝ)
    (hclass : ∀ p∈OpenParameters Ω r,∀ q∈OpenParameters Ω r,
      Tn.H p=Tn.H q ↔ p=q ∨ prescribedPlumbingStep Tn P J p q ∨ prescribedPlumbingStep Tn P J q p) :
    ∀ p q : OpenParameters Ω r,
      (nonlinearPlumbingSetoid Tn P J Ω r).r p q ↔ Tn.H p.val=Tn.H q.val := by
  intro p q
  constructor
  · intro he
    change Relation.EqvGen (fun p q : OpenParameters Ω r=>prescribedPlumbingStep Tn P J p.val q.val) p q at he
    induction he with
    | rel a b hab => exact prescribed_step_equal Tn J hab
    | refl a => rfl
    | symm a b hab ih => exact ih.symm
    | trans a b c hab hbc ih1 ih2 => exact ih1.trans ih2
  · intro he
    rcases (hclass p.val p.property q.val q.property).mp he with he | he | he
    · have heq : p=q := Subtype.ext he
      subst q
      exact Relation.EqvGen.refl p
    · exact Relation.EqvGen.rel p q he
    · exact Relation.EqvGen.symm q p (Relation.EqvGen.rel q p he)

/-- Equivalence closure preserves equality or interior endpoints. -/
theorem nonlinear_eq_or_interior (Tn : PrescribedThickening d S O u)
    (J : ∀ i:P.representatives,SameHPairNormalization Tn P i δ ρ)
    (Ω : Set ℂ) (r : ℝ) {p q : OpenParameters Ω r}
    (h : (nonlinearPlumbingSetoid Tn P J Ω r).r p q) :
    p=q ∨ (p.val.1∈interior S ∧ q.val.1∈interior S) := by
  change Relation.EqvGen (fun p q : OpenParameters Ω r=>prescribedPlumbingStep Tn P J p.val q.val) p q at h
  induction h with
  | rel a b hab => exact Or.inr (step_source_interior Tn J hab)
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

/-- The whole original source frontier acquires no extra identifications. -/
theorem frontier_quotient_eq_iff (Tn : PrescribedThickening d S O u)
    (J : ∀ i:P.representatives,SameHPairNormalization Tn P i δ ρ)
    (Ω : Set ℂ) (r : ℝ) (p q : OpenParameters Ω r) (hp : p.val.1∈frontier S) :
    (Quotient.mk (nonlinearPlumbingSetoid Tn P J Ω r) p=Quotient.mk _ q ↔ p=q) := by
  refine ⟨?_,fun h=>congrArg (Quotient.mk _) h⟩
  intro he
  rcases nonlinear_eq_or_interior Tn J Ω r (Quotient.exact he) with he | hi
  · exact he
  · exact False.elim (Set.disjoint_left.mp disjoint_interior_frontier hi.1 hp)

end Poincare4D.ActualPrescribedOpenQuotient
