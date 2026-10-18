import Poincare4D.Freedman.Casson.TreeRealization.FiniteFamilyReplacement

/-!
A nonvacuous application on the existing explicit generator tubes: an arbitrary
finite-kink parent, with a genuine filled one-kink block on every generator.
This is a real two-level adjunction, not a structure assuming standardness.
The output has standard bidisk children and the exactly transported attachments.
This does NOT cancel the parent or identify the raw LevelTree stage.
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

/-- Every child has one kink, whose actual zero-kink filling is already proved. -/
def parentAttachments (parentSign : Fin n → Bool) (i : Fin n) :
    C(OriginalTrace, FiniteKinkPlumbing.Space parentSign) :=
  CoreFramedTubeBridge.explicitAttachMap parentSign (fun _ => 1) i

abbrev CappedChildrenSource (parentSign : Fin n → Bool) (childSign : Fin n → Fin 1 → Bool) :=
  FamilySource childSign (parentAttachments parentSign)

abbrev CappedChildrenTarget (parentSign : Fin n → Bool) (childSign : Fin n → Fin 1 → Bool) :=
  FamilyTarget (transportedAttachment childSign (parentAttachments parentSign))

private theorem continuous_filledFamilyMark (sign : Fin n → Fin 1 → Bool) :
    Continuous (filledFamilyMark sign) :=
  continuous_sigma fun i => continuous_sigmaMk.comp
    (isClosedEmbedding_correctedInclusion (sign i)).continuous

private theorem injective_filledFamilyMark (sign : Fin n → Fin 1 → Bool) :
    Function.Injective (filledFamilyMark sign) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have hij : i = j := congrArg Sigma.fst h
  subst j
  exact congrArg (Sigma.mk i)
    ((isClosedEmbedding_correctedInclusion (sign i)).injective
      (eq_of_heq (Sigma.mk.inj h).2))

private theorem injective_parentAttachments (parentSign : Fin n → Bool) :
    Function.Injective (familyParentMark (parentAttachments parentSign)) :=
  FiniteKinkMarkedAttachment.injective_parentMark
    (CoreFramedTubeBridge.explicitAttachMap parentSign (fun _ => 1))
    (fun i => (CoreFramedTubeBridge.isClosedEmbedding_explicitAttachMap
      parentSign (fun _ => 1) i).injective)
    (CoreFramedTubeBridge.disjoint_explicitAttachMaps parentSign (fun _ => 1))

private theorem continuous_parentAttachments (parentSign : Fin n → Bool) :
    Continuous (familyParentMark (parentAttachments parentSign)) :=
  continuous_sigma fun i => (parentAttachments parentSign i).continuous

instance cappedChildrenSourceCompact (parentSign : Fin n → Bool)
    (childSign : Fin n → Fin 1 → Bool) : CompactSpace (CappedChildrenSource parentSign childSign) :=
  (isQuotientMap_adjunctionMk (filledFamilyMark childSign)
    (familyParentMark (parentAttachments parentSign))).surjective.compactSpace
      (continuous_adjunctionMk _ _)

instance cappedChildrenSourceT2 (parentSign : Fin n → Bool)
    (childSign : Fin n → Fin 1 → Bool) : T2Space (CappedChildrenSource parentSign childSign) :=
  Manifold.Attachment.adjunction_t2Space (filledFamilyMark childSign)
    (familyParentMark (parentAttachments parentSign))
    (injective_filledFamilyMark childSign) (injective_parentAttachments parentSign)
    (continuous_filledFamilyMark childSign) (continuous_parentAttachments parentSign)

/-- A simultaneous replacement for arbitrary finite n and all parent/child signs.
Every child is the SAME original Filled object consumed by the finite theorem. -/
def cappedChildrenReplacement (parentSign : Fin n → Bool)
    (childSign : Fin n → Fin 1 → Bool) :
    CappedChildrenSource parentSign childSign ≃ₜ CappedChildrenTarget parentSign childSign :=
  finiteFamilyReplacement childSign (parentAttachments parentSign)

def sourceParentInclusion (parentSign : Fin n → Bool) (childSign : Fin n → Fin 1 → Bool) :
    C(FiniteKinkPlumbing.Space parentSign, CappedChildrenSource parentSign childSign) :=
  ⟨adjunctionLower (i := filledFamilyMark childSign)
    (familyParentMark (parentAttachments parentSign)), continuous_adjunctionLower _ _⟩

def targetParentInclusion (parentSign : Fin n → Bool) (childSign : Fin n → Fin 1 → Bool) :
    C(FiniteKinkPlumbing.Space parentSign, CappedChildrenTarget parentSign childSign) :=
  ⟨adjunctionLower (i := standardFamilyMark)
    (familyParentMark (transportedAttachment childSign (parentAttachments parentSign))),
    continuous_adjunctionLower _ _⟩

theorem isClosedEmbedding_sourceParentInclusion (parentSign : Fin n → Bool)
    (childSign : Fin n → Fin 1 → Bool) :
    IsClosedEmbedding (sourceParentInclusion parentSign childSign) :=
  Manifold.Attachment.isClosedEmbedding_adjunctionLower (filledFamilyMark childSign)
    (familyParentMark (parentAttachments parentSign))
    (injective_filledFamilyMark childSign) (injective_parentAttachments parentSign)
    (continuous_filledFamilyMark childSign) (continuous_parentAttachments parentSign)

/-- Exact pointwise commutation on the entire parent, stronger than merely its rim. -/
theorem cappedChildrenReplacement_parent (parentSign : Fin n → Bool)
    (childSign : Fin n → Fin 1 → Bool) (x : FiniteKinkPlumbing.Space parentSign) :
    cappedChildrenReplacement parentSign childSign (sourceParentInclusion parentSign childSign x) =
      targetParentInclusion parentSign childSign x := rfl

/-- The retained corrected outer marking of the parent on every parameter. -/
theorem cappedChildrenReplacement_outerMark (parentSign : Fin n → Bool)
    (childSign : Fin n → Fin 1 → Bool) (a : FiniteKinkPorts.OuterTorus n) :
    cappedChildrenReplacement parentSign childSign
      (sourceParentInclusion parentSign childSign (FiniteCorrectedOuterMark.correctedMark parentSign a)) =
      targetParentInclusion parentSign childSign
        (FiniteCorrectedOuterMark.correctedMark parentSign a) := rfl

/-- A real relative pair conclusion on the original host's full attaching torus. -/
theorem cappedChildrenReplacement_outerPair (parentSign : Fin n → Bool)
    (childSign : Fin n → Fin 1 → Bool) :
    cappedChildrenReplacement parentSign childSign ''
      range (fun a => sourceParentInclusion parentSign childSign
        (FiniteCorrectedOuterMark.correctedMark parentSign a)) =
      range (fun a => targetParentInclusion parentSign childSign
        (FiniteCorrectedOuterMark.correctedMark parentSign a)) := by
  rw [← Set.range_comp']
  rfl

/-- Explicit nonempty, nonzero-stage instance: one positive parent kink, one
positive child kink, and the child's actual zero-kink filling. -/
def positiveTwoLevelReplacement :
    CappedChildrenSource (fun _ : Fin 1 => false) (fun _ _ => false) ≃ₜ
      CappedChildrenTarget (fun _ : Fin 1 => false) (fun _ _ => false) :=
  cappedChildrenReplacement (fun _ => false) (fun _ _ => false)

theorem positiveTwoLevelSource_nonempty :
    Nonempty (CappedChildrenSource (fun _ : Fin 1 => false) (fun _ _ => false)) := by
  let z : Disk := ⟨0, by simp⟩
  exact ⟨adjunctionCell (filledFamilyMark (fun _ : Fin 1 => fun _ => false))
    (familyParentMark (parentAttachments (fun _ : Fin 1 => false)))
      ⟨0, (finitePair (fun _ => false)).symm (z,z)⟩⟩

end Poincare4D.CassonGeneralConsumer
