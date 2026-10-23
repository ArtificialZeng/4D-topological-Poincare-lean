import CorrectedChildCollarTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCorrectedChildCollar
open Set Metric Topology Function
open GlobalSelfPlumbing (Plane normalRadius)
open FiniteKinkPorts (OuterTorus)
open unitInterval
variable {n : ℕ}

def parameterTwist (sign : Fin n → Bool) : OuterTorus n × I ≃ₜ OuterTorus n × I :=
  (FiniteCorrectedOuterMark.markingTwist sign).prodCongr (Homeomorph.refl I)

@[simp] theorem parameterTwist_apply (sign : Fin n → Bool) (a : OuterTorus n) (t : I) :
    parameterTwist sign (a,t) = (FiniteCorrectedOuterMark.markingTwist sign a,t) := rfl

def correctedCollar (sign : Fin n → Bool) :
    C(OuterTorus n × I, FiniteKinkPlumbing.Space sign) :=
  ⟨FiniteChildOuterCollar.collar sign ∘ parameterTwist sign,
    (FiniteChildOuterCollar.isClosedEmbedding_collar sign).continuous.comp
      (parameterTwist sign).continuous⟩

@[simp] theorem correctedCollar_apply (sign : Fin n → Bool) (a : OuterTorus n) (t : I) :
    correctedCollar sign (a,t) = FiniteChildOuterCollar.collar sign
      (FiniteCorrectedOuterMark.markingTwist sign a,t) := rfl

theorem isClosedEmbedding_correctedCollar (sign : Fin n → Bool) :
    IsClosedEmbedding (correctedCollar sign) :=
  (FiniteChildOuterCollar.isClosedEmbedding_collar sign).comp
    (parameterTwist sign).isClosedEmbedding

@[simp] theorem correctedCollar_zero (sign : Fin n → Bool) (a : OuterTorus n) :
    correctedCollar sign (a,0) = FiniteCorrectedOuterMark.correctedMark sign a := by
  rw [correctedCollar_apply,FiniteChildOuterCollar.collar_zero]
  rfl

theorem corrected_initial_image (sign : Fin n → Bool) :
    correctedCollar sign '' initialStrip n =
      FiniteChildOuterCollar.productCollar sign '' initialStrip n := by
  ext x
  constructor
  · rintro ⟨⟨a,t⟩,ht,rfl⟩
    exact ⟨(FiniteCorrectedOuterMark.markingTwist sign a,t),ht,rfl⟩
  · rintro ⟨⟨a,t⟩,ht,rfl⟩
    refine ⟨((FiniteCorrectedOuterMark.markingTwist sign).symm a,t),ht,?_⟩
    rw [correctedCollar_apply,(FiniteCorrectedOuterMark.markingTwist sign).apply_symm_apply]
    rfl

theorem isOpen_corrected_initial_image (sign : Fin n → Bool) :
    IsOpen (correctedCollar sign '' initialStrip n) := by
  rw [corrected_initial_image]
  exact FiniteChildOuterCollar.isOpen_image_initial_strip sign

theorem range_restrict_eq_image {α β : Type*} (f : α → β) (S : Set α) :
    range (fun a : S => f a.val) = f '' S := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a.val,a.property,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,ha⟩,rfl⟩

theorem initial_openEmbedding (sign : Fin n → Bool) :
    IsOpenEmbedding (fun p : initialStrip n => correctedCollar sign p.val) := by
  refine ⟨(isClosedEmbedding_correctedCollar sign).isEmbedding.comp
    IsEmbedding.subtypeVal,?_⟩
  rw [range_restrict_eq_image]
  exact isOpen_corrected_initial_image sign

theorem isOpen_strictStrip (n : ℕ) : IsOpen (strictStrip n) := by
  exact (isOpen_lt ((continuous_subtype_val.comp
    (continuous_snd.comp continuous_fst)).norm) continuous_const).inter
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)

theorem isOpen_corrected_strict_image (sign : Fin n → Bool) :
    IsOpen (correctedCollar sign '' strictStrip n) := by
  let S : Set (initialStrip n) := {p | ‖(p.val.1.2 : Plane)‖ < normalRadius}
  have hS : IsOpen S := isOpen_lt
    ((continuous_subtype_val.comp (continuous_snd.comp
      (continuous_fst.comp continuous_subtype_val))).norm) continuous_const
  have heq : correctedCollar sign '' strictStrip n =
      (fun p : initialStrip n => correctedCollar sign p.val) '' S := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p,hp.2⟩,hp.1,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.val,⟨hp,p.property⟩,rfl⟩
  rw [heq]
  exact (initial_openEmbedding sign).isOpenMap S hS

theorem strict_openEmbedding (sign : Fin n → Bool) :
    IsOpenEmbedding (fun p : strictStrip n => correctedCollar sign p.val) := by
  refine ⟨(isClosedEmbedding_correctedCollar sign).isEmbedding.comp
    IsEmbedding.subtypeVal,?_⟩
  rw [range_restrict_eq_image]
  exact isOpen_corrected_strict_image sign

theorem correctedCollar_in_mark_iff (sign : Fin n → Bool) (p : OuterTorus n × I) :
    correctedCollar sign p ∈ range (FiniteCorrectedOuterMark.correctedMark sign) ↔ p.2 = 0 := by
  constructor
  · rintro ⟨a,ha⟩
    have he : correctedCollar sign (a,0) = correctedCollar sign p :=
      (correctedCollar_zero sign a).trans ha
    exact (congrArg Prod.snd ((isClosedEmbedding_correctedCollar sign).injective he)).symm
  · intro ht
    rcases p with ⟨a,t⟩
    change t = 0 at ht
    subst t
    exact ⟨a,(correctedCollar_zero sign a).symm⟩

end Poincare4D.ActualCorrectedChildCollar
