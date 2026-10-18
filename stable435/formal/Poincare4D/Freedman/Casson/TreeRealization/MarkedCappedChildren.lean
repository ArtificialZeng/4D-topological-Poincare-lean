import Poincare4D.Freedman.Casson.FiniteCancellation.ActualFiniteMarkedPair
import Poincare4D.Freedman.Casson.TreeRealization.CappedChildrenReplacement
import Poincare4D.FiniteKinkRepresentatives

/-! Replace filled one-kink children by literal zero-kink children, keeping
the parent's prescribed explicit generator tubes. The full closed normal
disk and the original longitude commute, not only the central loop. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonMarkedFamily
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CassonFiniteStandardPair CassonGeneralConsumer CoreFramedTubeBridge
open FiniteKinkPorts (outerRadius outerRadius_pos)

theorem zeroHomeomorph_outside (sign : Fin 0 → Bool) (p : FiniteKinkPorts.Outside 0) :
    FiniteKinkPlumbing.zeroHomeomorph sign (FiniteKinkPlumbing.outsideInclusion sign p) =
      FiniteKinkPlumbing.zeroOutsideHomeomorph p := by
  let e := Equiv.ofBijective (FiniteKinkPlumbing.outsideInclusion sign)
      ⟨(FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective,
        FiniteKinkPlumbing.surjective_outsideInclusion_zero sign⟩
  change FiniteKinkPlumbing.zeroOutsideHomeomorph (e.symm (e p)) = _
  exact congrArg FiniteKinkPlumbing.zeroOutsideHomeomorph (e.symm_apply_apply p)

theorem zeroHomeomorph_corrected (sign : Fin 0 → Bool)
    (a : FiniteKinkPorts.OuterTorus 0) :
    FiniteKinkPlumbing.zeroHomeomorph sign (FiniteCorrectedOuterMark.correctedMark sign a) =
      (⟨a.1, by simp [outerRadius]⟩,a.2) := by
  rw [FiniteCorrectedOuterMark.correctedMark_zero_kinks]
  exact zeroHomeomorph_outside sign (FiniteKinkPorts.outerMark a)

/-- Change the radius of the base disk, leaving the entire normal disk alone. -/
def baseRescale : OriginalCompactHandle ≃ₜ
    (closedBall (0 : ℂ) 4 × closedBall (0 : ℂ) normalRadius) :=
  (BoundaryTubeMarking.diskScale (outerRadius 1) 4 (outerRadius_pos 1)
    (by norm_num)).prodCongr (Homeomorph.refl _)

/-- Radius change on the original longitude; every normal parameter is unchanged. -/
def traceRescale : FiniteKinkPorts.OuterTorus 1 ≃ₜ FiniteKinkPorts.OuterTorus 0 :=
  ((FiniteOuterCoordinates.circleCoordinate 1).trans
    (FiniteOuterCoordinates.circleCoordinate 0).symm).prodCongr (Homeomorph.refl _)

theorem traceRescale_longitude (a : FiniteKinkPorts.OuterTorus 1) :
    FiniteOuterCoordinates.circleCoordinate 0 (traceRescale a).1 =
      FiniteOuterCoordinates.circleCoordinate 1 a.1 :=
  (FiniteOuterCoordinates.circleCoordinate 0).apply_symm_apply _

theorem baseRescale_boundary (a : FiniteKinkPorts.OuterTorus 1) :
    baseRescale (⟨a.1,sphere_subset_closedBall a.1.property⟩,a.2) =
      (⟨(traceRescale a).1, by simp [outerRadius]⟩,
        (traceRescale a).2) := by
  apply Prod.ext
  · apply Subtype.ext
    change (4 / outerRadius 1) • (a.1 : ℂ) =
      ((FiniteOuterCoordinates.circleCoordinate 0).symm
        (FiniteOuterCoordinates.circleCoordinate 1 a.1) : ℂ)
    have ha := FiniteOuterCoordinates.circleCoordinate_symm_coe 1
      (FiniteOuterCoordinates.circleCoordinate 1 a.1)
    rw [Homeomorph.symm_apply_apply] at ha
    rw [ha,FiniteOuterCoordinates.circleCoordinate_symm_coe,smul_smul,
      div_mul_cancel₀ _ (outerRadius_pos 1).ne']
    norm_num [outerRadius]
  · rfl

/-- Actual child replacement, whose only input is its sign. -/
def childReplacement (sign : Fin 1 → Bool) :
    FiniteSingleCancellation.Filled sign ≃ₜ FiniteKinkPlumbing.Space (Fin.elim0 : Fin 0 → Bool) :=
  ((exists_actual_finite_marked_pair sign).choose.trans baseRescale).trans
    (FiniteKinkPlumbing.zeroHomeomorph Fin.elim0).symm

theorem childReplacement_mark (sign : Fin 1 → Bool) (a : FiniteKinkPorts.OuterTorus 1) :
    childReplacement sign (correctedInclusion sign a) =
      FiniteCorrectedOuterMark.correctedMark Fin.elim0 (traceRescale a) := by
  apply (FiniteKinkPlumbing.zeroHomeomorph Fin.elim0).injective
  change FiniteKinkPlumbing.zeroHomeomorph Fin.elim0
    ((FiniteKinkPlumbing.zeroHomeomorph Fin.elim0).symm
      (baseRescale ((exists_actual_finite_marked_pair sign).choose (correctedInclusion sign a)))) = _
  rw [Homeomorph.apply_symm_apply,(exists_actual_finite_marked_pair sign).choose_spec,
    zeroHomeomorph_corrected,baseRescale_boundary]

variable {n : ℕ}

/-- The prescribed parent tube map is unchanged by the radius coordinate change. -/
theorem explicitAttachMap_rescale (parentSign : Fin n → Bool) (i : Fin n)
    (a : FiniteKinkPorts.OuterTorus 1) :
    explicitAttachMap parentSign (fun _ => 1) i a =
      explicitAttachMap parentSign (fun _ => 0) i (traceRescale a) := by
  apply congrArg (ExplicitFiniteGeneratorTubes.tube parentSign i)
  apply Prod.ext
  · exact (traceRescale_longitude a).symm
  · rfl

def childrenReplacement (sign : Fin n → Fin 1 → Bool) :
    FilledFamily sign ≃ₜ FiniteKinkMarkedAttachment.Children
      (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)) where
  toFun a := ⟨a.1,childReplacement (sign a.1) a.2⟩
  invFun a := ⟨a.1,(childReplacement (sign a.1)).symm a.2⟩
  left_inv := by
    rintro ⟨i,x⟩
    exact congrArg (Sigma.mk i) ((childReplacement (sign i)).symm_apply_apply x)
  right_inv := by
    rintro ⟨i,x⟩
    exact congrArg (Sigma.mk i) ((childReplacement (sign i)).apply_symm_apply x)
  continuous_toFun := continuous_sigma fun i =>
    continuous_sigmaMk.comp (childReplacement (sign i)).continuous
  continuous_invFun := continuous_sigma fun i =>
    continuous_sigmaMk.comp (childReplacement (sign i)).symm.continuous

def tracesRescale : OriginalFamilyTrace (fun _ : Fin n => 1) ≃
    FiniteKinkMarkedAttachment.Trace (fun _ : Fin n => 0) where
  toFun a := ⟨a.1,traceRescale a.2⟩
  invFun a := ⟨a.1,traceRescale.symm a.2⟩
  left_inv := by rintro ⟨i,a⟩; exact congrArg (Sigma.mk i) (traceRescale.symm_apply_apply a)
  right_inv := by rintro ⟨i,a⟩; exact congrArg (Sigma.mk i) (traceRescale.apply_symm_apply a)

/-- Simultaneous cancellation of each filled one-kink child in the actual
two-level family. The target is the existing corrected zero-child filling
of the SAME arbitrary-kink parent, with its literal explicit parent maps. -/
def markedCappedChildrenReplacement (parentSign : Fin n → Bool)
    (childSign : Fin n → Fin 1 → Bool) :
    CappedChildrenSource parentSign childSign ≃ₜ ZeroFilled parentSign :=
  adjunctionHomeomorph (filledFamilyMark childSign)
    (familyParentMark (parentAttachments parentSign))
    (correctedChildMark (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)))
    (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap parentSign (fun _ => 0)))
    tracesRescale (childrenReplacement childSign) (Homeomorph.refl _)
    (by rintro ⟨i,a⟩; exact congrArg (Sigma.mk i) (childReplacement_mark (childSign i) a))
    (by rintro ⟨i,a⟩; exact explicitAttachMap_rescale parentSign i a)

theorem markedCappedChildrenReplacement_parent (parentSign : Fin n → Bool)
    (childSign : Fin n → Fin 1 → Bool) (p : FiniteKinkPlumbing.Space parentSign) :
    markedCappedChildrenReplacement parentSign childSign
      (sourceParentInclusion parentSign childSign p) =
      parentInclusion parentSign (fun _ => 0) (fun _ => Fin.elim0) p := rfl

theorem markedCappedChildrenReplacement_child (parentSign : Fin n → Bool)
    (childSign : Fin n → Fin 1 → Bool) (i : Fin n)
    (p : FiniteSingleCancellation.Filled (childSign i)) :
    markedCappedChildrenReplacement parentSign childSign
      (adjunctionCell (filledFamilyMark childSign)
        (familyParentMark (parentAttachments parentSign)) ⟨i,p⟩) =
      childrenInclusion parentSign (fun _ => 0) (fun _ => Fin.elim0)
        ⟨i,childReplacement (childSign i) p⟩ := rfl

theorem markedCappedChildrenReplacement_outerMark (parentSign : Fin n → Bool)
    (childSign : Fin n → Fin 1 → Bool) (a : FiniteKinkPorts.OuterTorus n) :
    markedCappedChildrenReplacement parentSign childSign
      (sourceParentInclusion parentSign childSign
        (FiniteCorrectedOuterMark.correctedMark parentSign a)) =
      filledOuterInclusion parentSign a := rfl

/-- A real two-level pair, for either sign at each level. This does not assert
standardness of an arbitrary-kink parent or of an infinite Casson handle. -/
theorem exists_two_level_one_kink_marked_pair (parentSign : Fin 1 → Bool)
    (childSign : Fin 1 → Fin 1 → Bool) :
    ∃ H : CappedChildrenSource parentSign childSign ≃ₜ OriginalCompactHandle,
      ∀ a : FiniteKinkPorts.OuterTorus 1,
        H (sourceParentInclusion parentSign childSign
          (FiniteCorrectedOuterMark.correctedMark parentSign a)) =
          (⟨a.1,sphere_subset_closedBall a.1.property⟩,a.2) := by
  obtain ⟨G,hG⟩ := exists_actual_finite_marked_pair parentSign
  refine ⟨(markedCappedChildrenReplacement parentSign childSign).trans G,?_⟩
  intro a
  exact hG a

end Poincare4D.CassonMarkedFamily
