import FiniteFamilyReplacement

/-!
The corrected/raw CHILD marking comparison for zero-kink children is exact,
with the EXPLICIT parent tubes held fixed. CandidateTargets instead uses the
older FiniteKinkActualChildren.attachMap; no equality with those tubes is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonGeneralConsumer
open Set Metric Topology
open DifferentialGeometry.Topology
open CassonStandardHandle CassonFiniteStandardPair
variable {n : ℕ}

abbrev ExplicitRawZeroFilled (sign : Fin n → Bool) :=
  FiniteKinkMarkedAttachment.Space (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool))
    (CoreFramedTubeBridge.explicitAttachMap sign (fun _ => 0))

/-- The actual quotient homeomorphism, fixing every point of the complete parent
and every complete child. Only the child zero-kink identity is used. -/
def explicitZeroChildComparison (sign : Fin n → Bool) :
    ZeroFilled sign ≃ₜ ExplicitRawZeroFilled sign :=
  adjunctionHomeomorph
    (CoreFramedTubeBridge.correctedChildMark (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)))
    (FiniteKinkMarkedAttachment.parentMark (CoreFramedTubeBridge.explicitAttachMap sign (fun _ => 0)))
    (FiniteKinkMarkedAttachment.childMark (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)))
    (FiniteKinkMarkedAttachment.parentMark (CoreFramedTubeBridge.explicitAttachMap sign (fun _ => 0)))
    (Equiv.refl _) (Homeomorph.refl _) (Homeomorph.refl _)
    (by
      rintro ⟨i,a⟩
      exact congrArg (Sigma.mk i) (FiniteCorrectedOuterMark.correctedMark_zero_kinks Fin.elim0 a))
    (fun _ => rfl)

theorem explicitZeroChildComparison_parent (sign : Fin n → Bool)
    (x : FiniteKinkPlumbing.Space sign) :
    explicitZeroChildComparison sign
      (CoreFramedTubeBridge.parentInclusion sign (fun _ => 0) (fun _ => Fin.elim0) x) =
      FiniteKinkMarkedAttachment.parentInclusion (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool))
        (CoreFramedTubeBridge.explicitAttachMap sign (fun _ => 0)) x := rfl

theorem explicitZeroChildComparison_children (sign : Fin n → Bool)
    (x : FiniteKinkMarkedAttachment.Children (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool))) :
    explicitZeroChildComparison sign
      (CoreFramedTubeBridge.childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0) x) =
      FiniteKinkMarkedAttachment.childrenInclusion (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool))
        (CoreFramedTubeBridge.explicitAttachMap sign (fun _ => 0)) x := rfl

def explicitRawOuterInclusion (sign : Fin n → Bool) (a : FiniteKinkPorts.OuterTorus n) :
    ExplicitRawZeroFilled sign :=
  FiniteKinkMarkedAttachment.parentInclusion (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool))
    (CoreFramedTubeBridge.explicitAttachMap sign (fun _ => 0))
      (FiniteCorrectedOuterMark.correctedMark sign a)

/-- Full outer-mark commutation, not just equality at the center circle. -/
theorem explicitZeroChildComparison_outer (sign : Fin n → Bool)
    (a : FiniteKinkPorts.OuterTorus n) :
    explicitZeroChildComparison sign (filledOuterInclusion sign a) =
      explicitRawOuterInclusion sign a := rfl

/-- A genuine one-kink pair result on the raw-child adjunction with EXPLICIT
tubes. It is deliberately NOT stated on CandidateTargets.FilledParent. -/
theorem exists_explicit_raw_finite_pair (sign : Fin 1 → Bool) :
    ∃ H : ExplicitRawZeroFilled sign ≃ₜ Bidisk,
      H '' range (explicitRawOuterInclusion sign) = range standardAttaching := by
  obtain ⟨H,hH⟩ := exists_actual_finite_standard_pair sign
  let F := explicitZeroChildComparison sign
  let K := F.symm.trans H
  refine ⟨K, ?_⟩
  calc
    K '' range (explicitRawOuterInclusion sign) =
        range (fun a => H (correctedInclusion sign a)) := by
      rw [← Set.range_comp']
      rfl
    _ = range standardAttaching := by
      rw [Set.range_comp']
      exact hH

end Poincare4D.CassonGeneralConsumer
