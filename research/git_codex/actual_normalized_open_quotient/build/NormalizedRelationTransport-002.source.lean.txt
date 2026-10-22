import NormalizedQuotientTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNormalizedOpenQuotient
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing ActualFinitePlumbingRooms
open OriginalRawGenericWhitneyFilling ActualPrescribedThickeningNextSpec
open ActualPrescribedPlumbingNextSpec ActualSameHNonlinearPlumbing
open ActualGlobalPlumbingCompatibility
open ActualPrescribedGlobalCollisionNextSpec ActualPrescribedQuotientNextSpec
open ActualRelativeGermPlumbing ActualRelativeGermFinite
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy ActualGlobalPlumbingPasting

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d:ℂ→X} {S O:Set ℂ} {u:∀z:ℂ,TangentSpace JFour (d z)}

/-- Every original partial-coordinate domain test remains explicit after
conjugation. No ambient equality-of-images is used to define a generator. -/
theorem normalizedStep_iff (Tn:PrescribedThickening d S O u)
    (P:IsolatedDoublePointPacket d S) {δ ρ:ℝ}
    (J:∀i:P.representatives,SameHPairNormalization Tn P i δ ρ)
    (K:Diff) (p q:ℂ × ℂ) : normalizedStep Tn P J K p q ↔
    ∃ i:P.representatives,
      ((K p).1-i.val.val.1,(K p).2)∈(J i).left.target ∧
      ((K q).1-i.val.val.2,(K q).2)∈(J i).right.target ∧
      plumbingTransition (J i).left_jet.change (J i).right_jet.change
        ((J i).left.symm ((K p).1-i.val.val.1,(K p).2))∈(J i).right.source ∧
      ((K q).1-i.val.val.2,(K q).2)=conjugatedTransition (J i).left (J i).right
        (J i).left_jet.change (J i).right_jet.change ((K p).1-i.val.val.1,(K p).2) := Iff.rfl

def parametersHomeomorph (K:Diff) (Ω:Set ℂ) (r:ℝ) :
    pulledParameters K Ω r ≃ₜ OpenParameters Ω r where
  toFun p := ⟨K p.val,p.property⟩
  invFun p := ⟨K.symm p.val,by change K (K.symm p.val)∈OpenParameters Ω r;rw [K.apply_symm_apply];exact p.property⟩
  left_inv p := by apply Subtype.ext;exact K.symm_apply_apply p.val
  right_inv p := by apply Subtype.ext;exact K.apply_symm_apply p.val
  continuous_toFun := (K.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (K.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem eqvGen_transport {α β:Type*} (e:α≃β) (r:β→β→Prop) (p q:α) :
    Relation.EqvGen (fun x y=>r (e x) (e y)) p q ↔ Relation.EqvGen r (e p) (e q) := by
  constructor
  · intro h
    induction h with
    | rel a b h => exact Relation.EqvGen.rel _ _ h
    | refl => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ hab hbc => exact Relation.EqvGen.trans _ _ _ hab hbc
  · intro h
    have back : ∀a b,Relation.EqvGen r a b →
        Relation.EqvGen (fun x y=>r (e x) (e y)) (e.symm a) (e.symm b) := by
      intro a b hh
      induction hh with
      | rel a b hh => apply Relation.EqvGen.rel;simpa only [e.apply_symm_apply] using hh
      | refl => exact Relation.EqvGen.refl _
      | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans a b c _ _ hab hbc => exact Relation.EqvGen.trans _ _ _ hab hbc
    simpa only [e.symm_apply_apply] using back _ _ h

theorem normalized_relation_iff (Tn:PrescribedThickening d S O u)
    (P:IsolatedDoublePointPacket d S) {δ ρ:ℝ}
    (J:∀i:P.representatives,SameHPairNormalization Tn P i δ ρ)
    (K:Diff) (Ω:Set ℂ) (r:ℝ) (p q:pulledParameters K Ω r) :
    (normalizedSetoid Tn P J K Ω r).r p q ↔
      (nonlinearPlumbingSetoid Tn P J Ω r).r
        (parametersHomeomorph K Ω r p) (parametersHomeomorph K Ω r q) :=
  eqvGen_transport (parametersHomeomorph K Ω r).toEquiv
    (fun p q:OpenParameters Ω r=>prescribedPlumbingStep Tn P J p.val q.val) p q

def quotientTransport (Tn:PrescribedThickening d S O u)
    (P:IsolatedDoublePointPacket d S) {δ ρ:ℝ}
    (J:∀i:P.representatives,SameHPairNormalization Tn P i δ ρ)
    (K:Diff) (Ω:Set ℂ) (r:ℝ) :
    NormalizedQuotient Tn P J K Ω r ≃ₜ NonlinearPlumbingQuotient Tn P J Ω r :=
  Homeomorph.Quotient.congr (parametersHomeomorph K Ω r)
    (normalized_relation_iff Tn P J K Ω r)

theorem quotientTransport_mk (Tn:PrescribedThickening d S O u)
    (P:IsolatedDoublePointPacket d S) {δ ρ:ℝ}
    (J:∀i:P.representatives,SameHPairNormalization Tn P i δ ρ)
    (K:Diff) (Ω:Set ℂ) (r:ℝ) (p:pulledParameters K Ω r) :
    quotientTransport Tn P J K Ω r (Quotient.mk _ p)=
      Quotient.mk _ ⟨K p.val,p.property⟩ := rfl

theorem quotientTransport_symm_mk (Tn:PrescribedThickening d S O u)
    (P:IsolatedDoublePointPacket d S) {δ ρ:ℝ}
    (J:∀i:P.representatives,SameHPairNormalization Tn P i δ ρ)
    (K:Diff) (Ω:Set ℂ) (r:ℝ) (p:OpenParameters Ω r) :
    (quotientTransport Tn P J K Ω r).symm (Quotient.mk _ p)=
      Quotient.mk _ ((parametersHomeomorph K Ω r).symm p) := rfl

theorem pulled_image_eq (Tn:PrescribedThickening d S O u)
    (K:Diff) (Ω:Set ℂ) (r:ℝ) :
    (Tn.H ∘ K) '' pulledParameters K Ω r=Tn.H '' OpenParameters Ω r := by
  ext y
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨K p,hp,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    refine ⟨K.symm p,?_,?_⟩
    · change K (K.symm p)∈OpenParameters Ω r
      simpa only [K.apply_symm_apply] using hp
    · simp only [Function.comp_apply,K.apply_symm_apply]

end Poincare4D.ActualNormalizedOpenQuotient
