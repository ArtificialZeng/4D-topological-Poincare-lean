import LocalSignedParameters

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLocalSignedQuotient
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling ActualPlumbingCollisionClassification
open DifferentialGeometry.Topology KinkyPlumbing
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}
variable (G : CompatiblePlumbingData d S P) (i : P.representatives) (a r : ℝ) (ha : CutRadius G a)

def physical (σ : Bool) : LocalDomain G i a r → (ℂ × ℂ) :=
  (Sum.elim (fun z : Tube a r => z.val) (fun z : Tube a r => signedSwap σ z.val)) ∘
    (parameterHomeomorph G i a r ha).symm

theorem physical_left (σ : Bool) (z : Tube a r) :
    physical G i a r ha σ (leftParameter G i a r ha z) = z.val := by
  change Sum.elim _ _ ((parameterHomeomorph G i a r ha).symm
    ((parameterHomeomorph G i a r ha) (Sum.inl z))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem physical_right (σ : Bool) (z : Tube a r) :
    physical G i a r ha σ (rightParameter G i a r ha z) = signedSwap σ z.val := by
  change Sum.elim _ _ ((parameterHomeomorph G i a r ha).symm
    ((parameterHomeomorph G i a r ha) (Sum.inr z))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem physical_continuous (σ : Bool) : Continuous (physical G i a r ha σ) :=
  (continuous_subtype_val.sumElim ((signedSwap σ).continuous.comp continuous_subtype_val)).comp
    (parameterHomeomorph G i a r ha).symm.continuous

theorem not_step_from_right (z : Tube a r) (q : LocalDomain G i a r) :
    ¬stepAt G i (rightParameter G i a r ha z).val.val q.val.val := by
  intro h
  have hL : dist (i.val.val.2+z.val.1) i.val.val.1 ≤ G.delta := by
    have hb := mem_ball_zero_iff.mp h.1
    change ‖i.val.val.2+z.val.1-i.val.val.1‖ < G.delta at hb
    simpa [dist_eq_norm] using hb.le
  have hR : dist (i.val.val.2+z.val.1) i.val.val.2 ≤ G.delta := by
    simpa [dist_eq_norm] using z.property.1.trans ha.lt_delta.le
  exact rooms_separate G i hL hR

theorem not_step_to_left (p : LocalDomain G i a r) (z : Tube a r) :
    ¬stepAt G i p.val.val (leftParameter G i a r ha z).val.val := by
  intro h
  have hL : dist (i.val.val.1+z.val.1) i.val.val.1 ≤ G.delta := by
    simpa [dist_eq_norm] using z.property.1.trans ha.lt_delta.le
  have hR : dist (i.val.val.1+z.val.1) i.val.val.2 ≤ G.delta := by
    have hb := mem_ball_zero_iff.mp h.2.1
    change ‖i.val.val.1+z.val.1-i.val.val.2‖ < G.delta at hb
    simpa [dist_eq_norm] using hb.le
  exact rooms_separate G i hL hR

theorem step_left_right (σ : Bool)
    (hσ : plumbingTransition (G.jets.left i).change (G.jets.right i).change = signedSwap σ)
    (z w : Tube a r) :
    stepAt G i (leftParameter G i a r ha z).val.val (rightParameter G i a r ha w).val.val ↔
      w.val = signedSwap σ z.val := by
  have hL : z.val.1 ∈ ball (0 : ℂ) G.delta := mem_ball_zero_iff.mpr (z.property.1.trans_lt ha.lt_delta)
  have hR : w.val.1 ∈ ball (0 : ℂ) G.delta := mem_ball_zero_iff.mpr (w.property.1.trans_lt ha.lt_delta)
  change (i.val.val.1+z.val.1-i.val.val.1 ∈ ball (0 : ℂ) G.delta ∧
    i.val.val.2+w.val.1-i.val.val.2 ∈ ball (0 : ℂ) G.delta ∧
    (i.val.val.2+w.val.1-i.val.val.2,w.val.2) =
      plumbingTransition (G.jets.left i).change (G.jets.right i).change
        (i.val.val.1+z.val.1-i.val.val.1,z.val.2)) ↔ _
  simpa only [add_sub_cancel_left,hL,hR,true_and,hσ]

/-- EXACT original EqvGen kernel, including the converse; no Confined premise. -/
theorem physical_kernel (σ : Bool)
    (hσ : plumbingTransition (G.jets.left i).change (G.jets.right i).change = signedSwap σ)
    (p q : LocalDomain G i a r) :
    (localSetoid G i a r).r p q ↔ physical G i a r ha σ p = physical G i a r ha σ q := by
  constructor
  · intro h
    change Relation.EqvGen (fun p q : LocalDomain G i a r => stepAt G i p.val.val q.val.val) p q at h
    induction h with
    | rel p q hpq =>
      obtain ⟨s,rfl⟩ := (parameterHomeomorph G i a r ha).surjective p
      obtain ⟨t,rfl⟩ := (parameterHomeomorph G i a r ha).surjective q
      cases s with
      | inl z => cases t with
        | inl w => exact False.elim (not_step_to_left G i a r ha _ w hpq)
        | inr w =>
          have hw := (step_left_right G i a r ha σ hσ z w).mp hpq
          change physical G i a r ha σ (leftParameter G i a r ha z) =
            physical G i a r ha σ (rightParameter G i a r ha w)
          rw [physical_left,physical_right,hw,signedSwap_involutive]
      | inr z => exact False.elim (not_step_from_right G i a r ha z _ hpq)
    | refl p => rfl
    | symm p q hpq ih => exact ih.symm
    | trans p q t hpq hqt ih1 ih2 => exact ih1.trans ih2
  · intro he
    obtain ⟨s,rfl⟩ := (parameterHomeomorph G i a r ha).surjective p
    obtain ⟨t,rfl⟩ := (parameterHomeomorph G i a r ha).surjective q
    cases s with
    | inl z => cases t with
      | inl w =>
        change physical G i a r ha σ (leftParameter G i a r ha z) =
          physical G i a r ha σ (leftParameter G i a r ha w) at he
        rw [physical_left,physical_left] at he
        have hz : z=w := Subtype.ext he
        subst w
        exact Relation.EqvGen.refl _
      | inr w =>
        change physical G i a r ha σ (leftParameter G i a r ha z) =
          physical G i a r ha σ (rightParameter G i a r ha w) at he
        rw [physical_left,physical_right] at he
        apply Relation.EqvGen.rel
        apply (step_left_right G i a r ha σ hσ z w).mpr
        simpa only [signedSwap_involutive] using (congrArg (signedSwap σ) he).symm
    | inr z => cases t with
      | inl w =>
        change physical G i a r ha σ (rightParameter G i a r ha z) =
          physical G i a r ha σ (leftParameter G i a r ha w) at he
        rw [physical_right,physical_left] at he
        apply Relation.EqvGen.symm
        apply Relation.EqvGen.rel
        apply (step_left_right G i a r ha σ hσ w z).mpr
        simpa only [signedSwap_involutive] using congrArg (signedSwap σ) he
      | inr w =>
        change physical G i a r ha σ (rightParameter G i a r ha z) =
          physical G i a r ha σ (rightParameter G i a r ha w) at he
        rw [physical_right,physical_right] at he
        have hz : z=w := Subtype.ext ((signedSwap σ).injective he)
        subst w
        exact Relation.EqvGen.refl _

end Poincare4D.ActualLocalSignedQuotient
