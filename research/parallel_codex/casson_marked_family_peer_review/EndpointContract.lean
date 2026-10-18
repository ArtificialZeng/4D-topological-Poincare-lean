import MarkedCappedChildren
import ExplicitZeroChildComparison
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Poincare4D
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CassonFiniteStandardPair CassonGeneralConsumer CassonMarkedFamily CoreFramedTubeBridge

-- Literal existing source and target, with the original explicit zero-child tubes.
example {n : ℕ} (ps : Fin n → Bool) (cs : Fin n → Fin 1 → Bool) :
    AdjunctionSpace (filledFamilyMark cs)
      (familyParentMark (fun i => explicitAttachMap ps (fun _ => 1) i)) ≃ₜ
    AdjunctionSpace (correctedChildMark (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)))
      (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap ps (fun _ => 0))) :=
  markedCappedChildrenReplacement ps cs

example (s : Fin 1 → Bool) :
    FiniteSingleCancellation.Filled s ≃ₜ FiniteKinkPlumbing.Space (Fin.elim0 : Fin 0 → Bool) :=
  childReplacement s
example : FiniteKinkPorts.outerRadius 1 = 8 ∧ FiniteKinkPorts.outerRadius 0 = 4 := by
  norm_num [FiniteKinkPorts.outerRadius]
example (x : OriginalCompactHandle) : (baseRescale x).2 = x.2 := rfl
example (a : FiniteKinkPorts.OuterTorus 1) : (traceRescale a).2 = a.2 := rfl

-- Every longitude and every closed normal disk point, without an interior restriction.
example {n : ℕ} (ps : Fin n → Bool) (i : Fin n) (θ : loopCircle)
    (w : closedBall (0 : ℂ) normalRadius) :
    explicitAttachMap ps (fun _ => 1) i ((FiniteOuterCoordinates.circleCoordinate 1).symm θ,w) =
      explicitAttachMap ps (fun _ => 0) i ((FiniteOuterCoordinates.circleCoordinate 0).symm θ,w) := by
  have h := explicitAttachMap_rescale ps i ((FiniteOuterCoordinates.circleCoordinate 1).symm θ,w)
  simpa [traceRescale] using h

-- The forward formulas on both whole quotient legs and the inverse formulas.
example {n : ℕ} (ps : Fin n → Bool) (cs : Fin n → Fin 1 → Bool)
    (p : FiniteKinkPlumbing.Space ps) :
    (markedCappedChildrenReplacement ps cs).symm
      (parentInclusion ps (fun _ => 0) (fun _ => Fin.elim0) p) =
        sourceParentInclusion ps cs p := by
  apply (markedCappedChildrenReplacement ps cs).injective
  rw [Homeomorph.apply_symm_apply,markedCappedChildrenReplacement_parent]
example {n : ℕ} (ps : Fin n → Bool) (cs : Fin n → Fin 1 → Bool) (i : Fin n)
    (p : FiniteKinkPlumbing.Space (Fin.elim0 : Fin 0 → Bool)) :
    (markedCappedChildrenReplacement ps cs).symm
      (childrenInclusion ps (fun _ => 0) (fun _ => Fin.elim0) ⟨i,p⟩) =
      adjunctionCell (filledFamilyMark cs) (familyParentMark (parentAttachments ps))
        ⟨i,(childReplacement (cs i)).symm p⟩ := by
  apply (markedCappedChildrenReplacement ps cs).injective
  rw [Homeomorph.apply_symm_apply,markedCappedChildrenReplacement_child,Homeomorph.apply_symm_apply]
example {n : ℕ} (ps : Fin n → Bool) (cs : Fin n → Fin 1 → Bool)
    (p : CappedChildrenSource ps cs) :
    (markedCappedChildrenReplacement ps cs).symm (markedCappedChildrenReplacement ps cs p) = p :=
  (markedCappedChildrenReplacement ps cs).symm_apply_apply p
example {n : ℕ} (ps : Fin n → Bool) (cs : Fin n → Fin 1 → Bool) (p : ZeroFilled ps) :
    markedCappedChildrenReplacement ps cs ((markedCappedChildrenReplacement ps cs).symm p) = p :=
  (markedCappedChildrenReplacement ps cs).apply_symm_apply p

example (ps : Fin 1 → Bool) (cs : Fin 1 → Fin 1 → Bool) :
    ∃ H : CappedChildrenSource ps cs ≃ₜ
      (closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius 1) × closedBall (0 : ℂ) normalRadius),
      ∀ a : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius 1) × closedBall (0 : ℂ) normalRadius,
        H (sourceParentInclusion ps cs (FiniteCorrectedOuterMark.correctedMark ps a)) =
          (⟨a.1,sphere_subset_closedBall a.1.property⟩,a.2) :=
  exists_two_level_one_kink_marked_pair ps cs

-- A finite nonzero case with two distinct children exists; no Fin 0 vacuity.
example : Nonempty (CappedChildrenSource (fun _ : Fin 2 => false) (fun _ _ => true)) := by
  let a : FiniteKinkPorts.OuterTorus 2 :=
    ((FiniteOuterCoordinates.circleCoordinate 2).symm 0,⟨0,by norm_num [normalRadius]⟩)
  exact ⟨sourceParentInclusion (fun _ : Fin 2 => false) (fun _ _ => true)
    (FiniteCorrectedOuterMark.correctedMark (fun _ : Fin 2 => false) a)⟩
example : (0 : Fin 2) ≠ 1 := by decide
example : CappedChildrenSource (fun _ : Fin 2 => false) (fun _ _ => true) ≃ₜ
    CoreFramedTubeBridge.CorrectedNext (fun _ : Fin 2 => false) (fun _ => 0) (fun _ => Fin.elim0) :=
  markedCappedChildrenReplacement (fun _ => false) (fun _ _ => true)
example : Nonempty (CappedChildrenSource (fun _ : Fin 1 => false) (fun _ _ => false)) :=
  positiveTwoLevelSource_nonempty

-- An actual normal-rim input is included in the same all-parameter statement.
example {n : ℕ} (ps : Fin n → Bool) (i : Fin n) :
    ∃ a : FiniteKinkPorts.OuterTorus 1, ‖(a.2 : ℂ)‖ = normalRadius ∧
      explicitAttachMap ps (fun _ => 1) i a =
        explicitAttachMap ps (fun _ => 0) i (traceRescale a) := by
  let w : closedBall (0 : ℂ) normalRadius :=
    ⟨(normalRadius : ℂ),by norm_num [normalRadius,mem_closedBall_zero_iff]⟩
  let a : FiniteKinkPorts.OuterTorus 1 := ((FiniteOuterCoordinates.circleCoordinate 1).symm 0,w)
  exact ⟨a,by norm_num [a,w,normalRadius],explicitAttachMap_rescale ps i a⟩

-- Corrected/raw comparison fixes precisely the same explicit parent maps.
example {n : ℕ} (ps : Fin n → Bool) :
    ZeroFilled ps ≃ₜ FiniteKinkMarkedAttachment.Space
      (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)) (explicitAttachMap ps (fun _ => 0)) :=
  explicitZeroChildComparison ps

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  for (n,k) in #[(`Poincare4D.CassonMarkedFamily.childReplacement,1),
      (`Poincare4D.CassonMarkedFamily.markedCappedChildrenReplacement,3),
      (`Poincare4D.CassonMarkedFamily.exists_two_level_one_kink_marked_pair,2)] do
    let ci ← getConstInfo n
    unless ci.levelParams.isEmpty do throwError "Unexpected universe input: {n}"
    forallTelescope ci.type fun xs _ => do
      unless xs.size == k do throwError "Unexpected input count for {n}: {xs.size}"
      logInfo m!"INPUTS {n}: {xs.size} binders; no universe parameters"
      for x in xs do logInfo m!"  {x} : {← inferType x}"

#check @markedCappedChildrenReplacement
#check @exists_two_level_one_kink_marked_pair
#check @childReplacement
#check @explicitAttachMap_rescale
#check @replacementOfRelativeMarking
#check @finiteFamilyReplacement
#check @explicitZeroChildComparison
