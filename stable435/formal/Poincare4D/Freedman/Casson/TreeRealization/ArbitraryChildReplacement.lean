import Poincare4D.Freedman.Casson.FiniteCancellation.FiniteMarkedPair
import Poincare4D.Freedman.Casson.TreeRealization.MarkedCappedChildren

/-! Actual arbitrary-finite child replacement in the OLD family adjunction.
Every filled child may have its own arbitrary finite signed kink count. The
same prescribed parent tubes and all original full trace parameters commute;
no child-pair homeomorphism is supplied as an input. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonMarkedFamily.Arbitrary
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CoreFramedTubeBridge CassonGeneralConsumer
open CassonDesignRealization.ArbitraryFinite (Filled CompactHandle outerIn zeroParentCoordinates
  zeroParentCoordinates_outer finitePair finitePair_outer)
open FiniteKinkPorts (outerRadius outerRadius_pos)

/-- Change only the original base radius; the entire normal disk is unchanged. -/
def baseRescale (m : ℕ) : CompactHandle m ≃ₜ CompactHandle 0 :=
  (BoundaryTubeMarking.diskScale (outerRadius m) (outerRadius 0)
    (outerRadius_pos m) (outerRadius_pos 0)).prodCongr (Homeomorph.refl _)

/-- The original longitude and every normal parameter survive this rescaling. -/
def traceRescale (m : ℕ) : FiniteKinkPorts.OuterTorus m ≃ₜ FiniteKinkPorts.OuterTorus 0 :=
  ((FiniteOuterCoordinates.circleCoordinate m).trans
    (FiniteOuterCoordinates.circleCoordinate 0).symm).prodCongr (Homeomorph.refl _)

theorem traceRescale_longitude {m : ℕ} (a : FiniteKinkPorts.OuterTorus m) :
    FiniteOuterCoordinates.circleCoordinate 0 (traceRescale m a).1 =
      FiniteOuterCoordinates.circleCoordinate m a.1 :=
  (FiniteOuterCoordinates.circleCoordinate 0).apply_symm_apply _

theorem traceRescale_normal {m : ℕ} (a : FiniteKinkPorts.OuterTorus m) :
    (traceRescale m a).2 = a.2 := rfl

theorem baseRescale_boundary {m : ℕ} (a : FiniteKinkPorts.OuterTorus m) :
    baseRescale m (⟨a.1,sphere_subset_closedBall a.1.property⟩,a.2) =
      (⟨(traceRescale m a).1,sphere_subset_closedBall (traceRescale m a).1.property⟩,
        (traceRescale m a).2) := by
  apply Prod.ext
  · apply Subtype.ext
    change (outerRadius 0 / outerRadius m) • (a.1 : Plane) =
      ((FiniteOuterCoordinates.circleCoordinate 0).symm
        (FiniteOuterCoordinates.circleCoordinate m a.1) : Plane)
    have ha := FiniteOuterCoordinates.circleCoordinate_symm_coe m
      (FiniteOuterCoordinates.circleCoordinate m a.1)
    rw [Homeomorph.symm_apply_apply] at ha
    rw [ha,FiniteOuterCoordinates.circleCoordinate_symm_coe,smul_smul,
      div_mul_cancel₀ _ (outerRadius_pos m).ne']
  · rfl

/-- Actual arbitrary-kink filled child to the literal zero-kink child.
The only inputs are its finite signed kink data. -/
def childReplacement {m : ℕ} (sign : Fin m → Bool) :
    Filled sign ≃ₜ FiniteKinkPlumbing.Space (Fin.elim0 : Fin 0 → Bool) :=
  ((finitePair sign).trans (baseRescale m)).trans (zeroParentCoordinates Fin.elim0).symm

theorem childReplacement_mark {m : ℕ} (sign : Fin m → Bool)
    (a : FiniteKinkPorts.OuterTorus m) :
    childReplacement sign (outerIn sign a) =
      FiniteCorrectedOuterMark.correctedMark Fin.elim0 (traceRescale m a) := by
  apply (zeroParentCoordinates Fin.elim0).injective
  change zeroParentCoordinates Fin.elim0 ((zeroParentCoordinates Fin.elim0).symm
    (baseRescale m (finitePair sign (outerIn sign a)))) = _
  rw [Homeomorph.apply_symm_apply,finitePair_outer,zeroParentCoordinates_outer,
    baseRescale_boundary]

variable {n : ℕ}

/-- The parent leg remains its exact originally prescribed periodic tube.
Only the child trace's base-radius coordinate changes. -/
theorem explicitAttachMap_rescale (parentSign : Fin n → Bool) (count : Fin n → ℕ)
    (i : Fin n) (a : FiniteKinkPorts.OuterTorus (count i)) :
    explicitAttachMap parentSign count i a =
      explicitAttachMap parentSign (fun _ => 0) i (traceRescale (count i) a) := by
  apply congrArg (ExplicitFiniteGeneratorTubes.tube parentSign i)
  apply Prod.ext
  · exact (traceRescale_longitude a).symm
  · rfl

def childrenReplacement (count : Fin n → ℕ) (sign : ∀ i, Fin (count i) → Bool) :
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

def tracesRescale (count : Fin n → ℕ) : OriginalFamilyTrace count ≃
    FiniteKinkMarkedAttachment.Trace (fun _ : Fin n => 0) where
  toFun a := ⟨a.1,traceRescale (count a.1) a.2⟩
  invFun a := ⟨a.1,(traceRescale (count a.1)).symm a.2⟩
  left_inv := by rintro ⟨i,a⟩; exact congrArg (Sigma.mk i) ((traceRescale (count i)).symm_apply_apply a)
  right_inv := by rintro ⟨i,a⟩; exact congrArg (Sigma.mk i) ((traceRescale (count i)).apply_symm_apply a)

/-- Exactly the existing family source, now allowing arbitrary child counts.
The quotient definition does not contain a standardness certificate. -/
abbrev CappedChildrenSource (parentSign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ i, Fin (count i) → Bool) :=
  FamilySource childSign (fun i => explicitAttachMap parentSign count i)

def sourceParentInclusion (parentSign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ i, Fin (count i) → Bool) :
    C(FiniteKinkPlumbing.Space parentSign,CappedChildrenSource parentSign count childSign) :=
  ⟨adjunctionLower (i := filledFamilyMark childSign)
    (familyParentMark (fun i => explicitAttachMap parentSign count i)), continuous_adjunctionLower _ _⟩

/-- All actual filled children are replaced simultaneously. The target is
precisely the corrected zero-child filling of the SAME original parent.
No replacement map, pair certificate, or altered parent tube is an input. -/
def markedCappedChildrenReplacement (parentSign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ i, Fin (count i) → Bool) :
    CappedChildrenSource parentSign count childSign ≃ₜ Filled parentSign :=
  adjunctionHomeomorph (filledFamilyMark childSign)
    (familyParentMark (fun i => explicitAttachMap parentSign count i))
    (correctedChildMark (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)))
    (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap parentSign (fun _ => 0)))
    (tracesRescale count) (childrenReplacement count childSign) (Homeomorph.refl _)
    (by rintro ⟨i,a⟩; exact congrArg (Sigma.mk i) (childReplacement_mark (childSign i) a))
    (by rintro ⟨i,a⟩; exact explicitAttachMap_rescale parentSign count i a)

theorem markedCappedChildrenReplacement_parent (parentSign : Fin n → Bool)
    (count : Fin n → ℕ) (childSign : ∀ i, Fin (count i) → Bool)
    (p : FiniteKinkPlumbing.Space parentSign) :
    markedCappedChildrenReplacement parentSign count childSign
      (sourceParentInclusion parentSign count childSign p) =
      parentInclusion parentSign (fun _ => 0) (fun _ => Fin.elim0) p := rfl

theorem markedCappedChildrenReplacement_child (parentSign : Fin n → Bool)
    (count : Fin n → ℕ) (childSign : ∀ i, Fin (count i) → Bool) (i : Fin n)
    (p : Filled (childSign i)) :
    markedCappedChildrenReplacement parentSign count childSign
      (adjunctionCell (filledFamilyMark childSign)
        (familyParentMark (fun i => explicitAttachMap parentSign count i)) ⟨i,p⟩) =
      childrenInclusion parentSign (fun _ => 0) (fun _ => Fin.elim0)
        ⟨i,childReplacement (childSign i) p⟩ := rfl

/-- Every complete old trace is sent to its exact original parent point. -/
theorem markedCappedChildrenReplacement_trace (parentSign : Fin n → Bool)
    (count : Fin n → ℕ) (childSign : ∀ i, Fin (count i) → Bool) (i : Fin n)
    (a : FiniteKinkPorts.OuterTorus (count i)) :
    markedCappedChildrenReplacement parentSign count childSign
      (adjunctionCell (filledFamilyMark childSign)
        (familyParentMark (fun i => explicitAttachMap parentSign count i))
        ⟨i,outerIn (childSign i) a⟩) =
      parentInclusion parentSign (fun _ => 0) (fun _ => Fin.elim0)
        (explicitAttachMap parentSign count i a) := by
  change markedCappedChildrenReplacement parentSign count childSign
    (adjunctionCell (filledFamilyMark childSign)
      (familyParentMark (fun i => explicitAttachMap parentSign count i))
      (filledFamilyMark childSign ⟨i,a⟩)) = _
  rw [adjunction_coherence]
  exact markedCappedChildrenReplacement_parent parentSign count childSign _

/-- The whole raw outer marking is fixed in the original parent. -/
theorem markedCappedChildrenReplacement_rawOuter (parentSign : Fin n → Bool)
    (count : Fin n → ℕ) (childSign : ∀ i, Fin (count i) → Bool)
    (a : FiniteKinkPorts.OuterTorus n) :
    markedCappedChildrenReplacement parentSign count childSign
      (sourceParentInclusion parentSign count childSign (FiniteKinkPlumbing.outerMark parentSign a)) =
      parentInclusion parentSign (fun _ => 0) (fun _ => Fin.elim0)
        (FiniteKinkPlumbing.outerMark parentSign a) := rfl

/-- The whole corrected outer marking is fixed, with all parameters retained. -/
theorem markedCappedChildrenReplacement_outerMark (parentSign : Fin n → Bool)
    (count : Fin n → ℕ) (childSign : ∀ i, Fin (count i) → Bool)
    (a : FiniteKinkPorts.OuterTorus n) :
    markedCappedChildrenReplacement parentSign count childSign
      (sourceParentInclusion parentSign count childSign
        (FiniteCorrectedOuterMark.correctedMark parentSign a)) = outerIn parentSign a := rfl

/-- A genuine arbitrary-finite two-level marked pair. All child kink counts
and all signs are arbitrary; the theorem consumes the proved parent pair. -/
theorem exists_two_level_finite_marked_pair (parentSign : Fin n → Bool)
    (count : Fin n → ℕ) (childSign : ∀ i, Fin (count i) → Bool) :
    ∃ H : CappedChildrenSource parentSign count childSign ≃ₜ CompactHandle n,
      ∀ a : FiniteKinkPorts.OuterTorus n,
        H (sourceParentInclusion parentSign count childSign
          (FiniteCorrectedOuterMark.correctedMark parentSign a)) =
          (⟨a.1,sphere_subset_closedBall a.1.property⟩,a.2) := by
  refine ⟨(markedCappedChildrenReplacement parentSign count childSign).trans (finitePair parentSign),?_⟩
  intro a
  exact finitePair_outer parentSign a

end Poincare4D.CassonMarkedFamily.Arbitrary
