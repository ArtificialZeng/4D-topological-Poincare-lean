import PlacementSanityR3
import Lean
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace PlacementR3ReviewWitnesses
open Poincare4D FiniteBranchingPlumbingTower GlobalSelfPlumbing ThreadingContract
open PlacementContractR3
variable {Q : LevelTree} {G : GeometricTower Q 5}

-- R2's raw-model assumptions cannot still be extracted from R3 source data.
def source_calibration_corrected {T : LevelTree} (D : SBDefiningData T) :
    CorrectedCalibration := D.calibration
example {T : LevelTree} (D : SBDefiningData T) : True := by
  fail_if_success
    have _old : PlacementContract.ZeroFramingCalibration T := D.zeroFraming
  trivial
example (s : Fin 1 → Bool) : True := by
  fail_if_success
    have _raw : CoreCassonTarget.FilledParent s ≃ₜ CoreCassonTarget.StandardCompactHandle 1 :=
      CassonDesignRealization.ArbitraryFinite.finitePair s
  trivial

-- Old frontier contradiction still fails; the actual root is not in the frontier.
theorem root_not_frontier (S : SourcePlacement G)
    (a : OpenTorus (CoreCassonTarget.rootKinks S.tree)) :
    S.intoTower (S.defining.openAttaching a) ∉ frontier (range S.intoTower) :=
  S.root_not_stage_frontier a
example (S : SourcePlacement G) (a : OpenTorus (CoreCassonTarget.rootKinks S.tree)) : True := by
  fail_if_success
    have _hf : S.intoTower (S.defining.openAttaching a) ∈ frontier (range S.intoTower) := by
      rw [S.stage_frontier]
      exact Or.inr ⟨a,rfl⟩
  trivial

def openRootPoint (T : LevelTree) : OpenTorus (CoreCassonTarget.rootKinks T) := by
  let r := FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks T)
  have hr : 0 < r := FiniteKinkPorts.outerRadius_pos _
  refine (⟨(r : ℂ),?_⟩,⟨0,?_⟩)
  · rw [mem_sphere_zero_iff_norm]
    change ‖(r : ℂ)‖ = r
    simp [abs_of_pos hr]
  · rw [mem_ball_zero_iff]
    norm_num [normalRadius]

theorem no_empty_retained (S : SourcePlacement G) [IsEmpty S.defining.Retained] : False :=
  isEmptyElim (⟨S.defining.openAttaching (openRootPoint S.tree),S.geometry.attaching_mem _⟩ : S.defining.Retained)
theorem no_compact_retained (S : SourcePlacement G) [CompactSpace S.defining.Retained] : False :=
  S.retained_not_compact inferInstance
 theorem no_singleton_K (S : SourcePlacement G) [Subsingleton S.defining.K] : False := by
  let a := openRootPoint S.tree
  have he : S.defining.q S.geometry.endPoint.val = S.defining.openAttaching a := Subsingleton.elim _ _
  have hp : S.defining.q S.geometry.endPoint.val ∈ S.defining.positiveFrontier :=
    ⟨S.geometry.endPoint.val,Or.inr S.geometry.endPoint.property,rfl⟩
  exact S.geometry.attaching_mem a (he ▸ hp)
theorem no_surjective_K (S : SourcePlacement G) : ¬ Function.Surjective S.intoTower :=
  S.no_surjective_K_map
 theorem no_finite_retained (S : SourcePlacement G) (T : LevelTree) (m : ℕ)
    (e : PlacementContractR3.Stage T m ≃ₜ S.defining.Retained) : False := S.no_finiteStage_retained T m e

example (S : SourcePlacement G) : True := by
  fail_if_success
    have _S : SourcePlacement G := {tree := Q,intoTower := ContinuousMap.id (PlacementContractR3.Stage Q 5)}
  trivial
example (_h : Consumers.ModelTowerStandard Q 5) : True := by
  fail_if_success
    have _s : Nonempty (SourcePlacement G) := _h
  trivial

def terminalTree : LevelTree where
  width := fun d => match d with | 0 => 1 | _+1 => 0
  width_zero := rfl
  kinkCount := fun _ _ => 0
  sign := fun _ _ => Fin.elim0
  children := fun _ =>
    { toFun := Fin.elim0
      invFun := fun z => Fin.elim0 z.2
      left_inv := fun x => Fin.elim0 x
      right_inv := fun z => Fin.elim0 z.2 }
 theorem terminal_rejected : ¬ Nonempty (GeometricTower terminalTree 5) :=
  PlacementContractR3.terminal_root_rejected rfl

-- M3's previous bad boundary contact is now excluded without assuming a lift.
theorem no_bad_boundary {cut : ℝ} (C : AdmissibleCollar Q cut) :
    ¬ ∃ z, C.closedFrame z ∈ PlacementContractR3.physicalBoundary Q 5 ∧ C.closedFrame z ∉ range (rootMark Q 5) :=
  C.no_extra_boundary_contact
 theorem bad_contact_no_lift {cut : ℝ} {C : AdmissibleCollar Q cut} (S : SourcePlacement G)
    (bad : ∃ z, C.closedFrame z ∈ PlacementContractR3.physicalBoundary Q 5 ∧ C.closedFrame z ∉ range (rootMark Q 5)) :
    ¬ Nonempty (CollarLift C S) := by
  rintro ⟨L⟩
  obtain ⟨z,hz,hn⟩ := bad
  exact hn (L.lift_boundary_condition z hz)

-- M2: an atlas chart now has exact finite provenance, domain and values.
theorem chart_provenance {T : LevelTree} {D : SBDefiningData T} (R : RetainedGeometry D)
    (r : OpenPartialHomeomorph D.Retained (EuclideanHalfSpace 4)) (hr : r ∈ R.charts.atlas) :
    ∃ n c, r = (R.finiteCharts n c).symm := R.chart_has_finite_origin r hr
 theorem chart_value {T : LevelTree} {D : SBDefiningData T} (R : RetainedGeometry D)
    (n : ℕ) (c : D.FiniteChart n) (p : EuclideanHalfSpace 4)
    (hp : p ∈ c.val.target) (hm : D.stableFinitePoint n (c.val.symm p)) :
    (R.finiteCharts n c p).val = D.finitePoint n (c.val.symm p) := R.finite_chart_agrees n c p hp hm

-- Unfolded joint-existence target, not a new existence proof.
example : controlledSBPlacementTargetR3 =
    (∀ (Q : LevelTree) (G : GeometricTower Q 5), ∃ cut : ℝ,
      ∃ C : AdmissibleCollar Q cut, Nonempty (ControlledSBPlacement G C)) := rfl

-- The R1/R2 ambient-frontier assertion does not follow by casting the stage assertion.
example {N : Type} [TopologicalSpace N] {F : FramedTower N Q}
    {C : AdmissibleCollar Q F.cut} (P : ControlledSBPlacement G C)
    (B : RawStageComparison Q) (_ho : IsOpen (range F.frame)) : True := by
  fail_if_success
    have _he : frontier (range (F.tower.e ∘ B.e ∘ P.source.intoTower)) =
        (F.tower.e ∘ B.e ∘ P.source.intoTower) '' P.source.defining.positiveFrontier ∪
        range (F.tower.e ∘ B.e ∘ P.source.intoTower ∘ P.source.defining.openAttaching) :=
      P.source.stage_frontier
  trivial
end PlacementR3ReviewWitnesses

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending : Array Name := #[`PlacementR3ReviewWitnesses.source_calibration_corrected, `PlacementR3ReviewWitnesses.root_not_frontier, `PlacementR3ReviewWitnesses.no_empty_retained, `PlacementR3ReviewWitnesses.no_compact_retained, `PlacementR3ReviewWitnesses.no_singleton_K, `PlacementR3ReviewWitnesses.no_surjective_K, `PlacementR3ReviewWitnesses.no_finite_retained, `PlacementR3ReviewWitnesses.terminal_rejected, `PlacementR3ReviewWitnesses.no_bad_boundary, `PlacementR3ReviewWitnesses.bad_contact_no_lift, `PlacementR3ReviewWitnesses.chart_provenance, `PlacementR3ReviewWitnesses.chart_value]
  let modules : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let ns := env.header.moduleData[i]!.constNames
        if ns.isEmpty then throwError "Empty gate module {m}"
        pending := pending ++ ns
    unless found do throwError "Missing gate module {m}"
  if pending.isEmpty then throwError "Vacuous closure gate"
  let rootCount := pending.size
  let initialRoots := pending
  let mut seen : Std.HashSet Name := {}
  let mut ax : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "UNKNOWN_CONSTANT_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then
        throwError "Unsafe/partial closure constant {n}"
      if initialRoots.contains n && (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Root has implementedBy {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Nonstandard closure axiom {n}"
        ax := ax.insert n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
      | _ => pure ()
  liftIO <| IO.println s!"REVIEW_CLOSURE_UNKNOWN_CHECK_PASS roots={rootCount} constants={seen.size} axioms={ax.size}"
