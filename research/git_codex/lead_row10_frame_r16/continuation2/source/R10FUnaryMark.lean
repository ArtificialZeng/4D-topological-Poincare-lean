import R10FRawStages
import JointAssociationSanity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.RawStages
open FiniteBranchingPlumbingTower JointAssociation
open GlobalSelfPlumbing (normalRadius)
open GlobalPlumbingCore (normalZero)
open FiniteCorrectedOuterMark (correctedMark markingTwist)
open FiniteOuterCoordinates (circleCoordinate torusCoordinates torusCoordinates_core)
open FiniteOuterTorusTwist (phaseCoordinate)
open DifferentialGeometry.Topology (loopCircle)
open ActualCorrectedFrontier (corrected_trace attaching)

private abbrev sign : Fin 1 → Bool := fun _ => false

private theorem correction_value : FiniteCorrectedOuterMark.correction sign = -2 := by
  norm_num [FiniteCorrectedOuterMark.correction, sign]

private def circleI : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

private def rimProbe : FiniteKinkPorts.OuterTorus 1 :=
  ((circleCoordinate 1).symm (phaseCoordinate.symm circleI),
    ⟨(normalRadius / 2 : ℝ), by
      have h : 0 < normalRadius := by norm_num [GlobalSelfPlumbing.normalRadius]
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos h)]
      linarith⟩)

theorem unary_first_child_mark_differs :
    ∃ a : FiniteKinkPorts.OuterTorus 1, correctedMark sign a ≠ FiniteKinkPlumbing.outerMark sign a := by
  refine ⟨rimProbe, ?_⟩
  intro h
  have ht : markingTwist sign rimProbe = rimProbe :=
    (FiniteKinkPlumbing.isClosedEmbedding_outerMark sign).injective h
  have hn := congrArg (fun t : FiniteKinkPorts.OuterTorus 1 => (t.2.val : ℂ)) ht
  change ((markingTwist sign
    ((circleCoordinate 1).symm (phaseCoordinate.symm circleI), rimProbe.2)).2.val : ℂ) =
      (rimProbe.2.val : ℂ) at hn
  rw [FiniteCorrectedOuterMark.markingTwist_normal_parameter, Homeomorph.apply_symm_apply,
    correction_value, Circle.coe_zpow] at hn
  change Complex.I ^ (-2 : ℤ) * (↑(normalRadius / 2 : ℝ) : ℂ) = ↑(normalRadius / 2 : ℝ) at hn
  have hi : Complex.I ^ (-2 : ℤ) = -1 := by
    rw [zpow_neg, zpow_ofNat, pow_two, Complex.I_mul_I]
    simp
  rw [hi] at hn
  have real := congrArg Complex.re hn
  simp only [neg_mul, one_mul, Complex.neg_re, Complex.ofReal_re] at real
  norm_num [GlobalSelfPlumbing.normalRadius] at real

private abbrev firstRoot : Vertex unary 0 := (0 : Fin 1)
private abbrev firstPort : PortIndex unary 0 := ⟨firstRoot, (0 : Fin 1)⟩
private abbrev firstChild : Vertex unary 1 := (0 : Fin 1)

/-- The original first parent maps agree on every center point, without
setting a transverse coordinate by fiat. -/
theorem unary_first_parent_center (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius 1)) :
    correctedFrontierMark unary 0 (traceFromRaw unary 0 ⟨firstPort, (z, normalZero)⟩) =
      rawFrontierMark unary 0 ⟨firstPort, (z, normalZero)⟩ := by
  have ht : (markingTwist sign).symm (z, normalZero) = (z, normalZero) :=
    (markingTwist sign).injective (by rw [Homeomorph.apply_symm_apply,
      FiniteCorrectedOuterMark.markingTwist_center])
  change (⟨firstRoot,
    CoreFramedTubeBridge.explicitAttachMap sign (fun _ => 1) 0
      ((markingTwist sign).symm (z, normalZero))⟩ : Frontier unary 0) =
      ⟨firstRoot, FiniteKinkGeneratorTubes.tube sign 0
        (torusCoordinates 1 _ (FiniteKinkGeneratorTubes.radius_pos sign 0) (z, normalZero))⟩
  rw [ht]
  apply congrArg (Sigma.mk firstRoot)
  change ExplicitFiniteGeneratorTubes.tube sign 0
      (torusCoordinates 1 _ (ExplicitFiniteGeneratorTubes.radius_pos sign 0) (z, normalZero)) = _
  rw [torusCoordinates_core, torusCoordinates_core]
  exact ContinuousMap.congr_fun (ExplicitFiniteGeneratorTubes.coreCircle_eq_original sign 0)
    (circleCoordinate 1 z)

private theorem first_raw_child_injective :
    Function.Injective (rawFrontierBlock unary 1 firstChild) :=
  ((isClosedEmbedding_frontierInclusion unary 1).comp
    (@IsClosedEmbedding.sigmaMk (Vertex unary 1) (Block unary 1) (fun _ => inferInstance) firstChild)).injective

/-- A first-depth obstruction to preserving the literal child point and
identifying the two parent maps in the uncorrected parameter. -/
theorem unary_firstStage_no_uncorrected_mark_read (e : Corrected unary 1 → Raw unary 1)
    (childRead : ∀ p,
      e (PlacementContractR3.blockIn unary 1 1 le_rfl firstChild p) =
        rawFrontierBlock unary 1 firstChild p)
    (parentRead : ∀ a : FiniteKinkPorts.OuterTorus 1,
      e (PlacementContractR3.stageMap unary (Nat.le_succ 0) (attaching unary 0 firstChild a)) =
        step unary 0 (attachingMap unary 0 firstPort a)) : False := by
  obtain ⟨a, ha⟩ := unary_first_child_mark_differs
  apply ha
  apply first_raw_child_injective
  have hc := congrArg e (corrected_trace unary 0 firstChild a)
  rw [childRead, parentRead] at hc
  exact hc.trans (attaching_coherence unary 0 firstPort a).symm

/-- For a map that reads both entire first blocks pointwise, the full
parent equation is forced by the original corrected and raw seam equations. -/
theorem unary_firstStage_pointwise_required (e : Corrected unary 1 → Raw unary 1)
    (childRead : ∀ p,
      e (PlacementContractR3.blockIn unary 1 1 le_rfl firstChild p) =
        rawFrontierBlock unary 1 firstChild p)
    (rootRead : ∀ p,
      e (PlacementContractR3.blockIn unary 1 0 (by decide) firstRoot p) =
        step unary 0 (rawFrontierBlock unary 0 firstRoot p)) :
    PointwiseParentComparison unary 0 := by
  rintro ⟨⟨v, k⟩, a⟩
  have hv : v = firstRoot := Fin.eq_zero v
  subst v
  have hk : k = (0 : Fin 1) := Fin.eq_zero k
  subst k
  let b := (markingTwist sign).symm a
  let p := CoreFramedTubeBridge.explicitAttachMap sign (fun _ => 1) 0 b
  have hc := congrArg e (corrected_trace unary 0 firstChild b)
  change e (PlacementContractR3.blockIn unary 1 1 le_rfl firstChild
      (correctedMark sign b)) =
    e (PlacementContractR3.blockIn unary 1 0 (by decide) firstRoot p) at hc
  rw [childRead, rootRead] at hc
  have hmark : correctedMark sign b = FiniteKinkPlumbing.outerMark sign a :=
    congrArg (FiniteKinkPlumbing.outerMark sign) ((markingTwist sign).apply_symm_apply a)
  rw [hmark] at hc
  have hr : rawFrontierBlock unary 1 firstChild (FiniteKinkPlumbing.outerMark sign a) =
      step unary 0 (attachingMap unary 0 firstPort a) :=
    attaching_coherence unary 0 firstPort a
  have hp := (isClosedEmbedding_step unary 0).injective (hc.symm.trans hr)
  exact (isClosedEmbedding_frontierInclusion unary 0).injective hp

/-- The exact first-depth problem for the prescribed pointwise block reads. -/
theorem unary_firstBridge_iff :
    (∃ e : Corrected unary 1 ≃ₜ Raw unary 1,
      (∀ p, e (PlacementContractR3.blockIn unary 1 1 le_rfl firstChild p) =
        rawFrontierBlock unary 1 firstChild p) ∧
      (∀ p, e (PlacementContractR3.blockIn unary 1 0 (by decide) firstRoot p) =
        step unary 0 (rawFrontierBlock unary 0 firstRoot p))) ↔
    PointwiseParentComparison unary 0 := by
  constructor
  · rintro ⟨e, hc, hr⟩
    exact unary_firstStage_pointwise_required e hc hr
  · intro h
    let H := identityRectification unary 1 (fun d hd => by
      have he : d = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hd)
      exact he.symm ▸ h)
    let E := markedPrefix unary H 1 le_rfl
    refine ⟨E.e, ?_, ?_⟩
    · intro p
      exact E.frontier_eq ⟨firstChild, p⟩
    · intro p
      have e := markedPrefix_parent unary H 0 (by decide)
        (PlacementContractR3.blockIn unary 0 0 le_rfl firstRoot p)
      exact e.trans (congrArg (step unary 0) (zeroComparison_block unary firstRoot p))

private def unaryRawPort : C(FiniteKinkPorts.OuterTorus 1, Frontier unary 0) :=
  frontierPort unary 0 firstPort 1

/-- The exposed marked core and even the whole port image leave a genuine
choice of transverse parametrization. This is a first-edge diagnostic, while
the raw map in the frozen stage definition remains the actual selected one. -/
theorem unary_first_core_data_insufficient :
    ∃ g : C(FiniteKinkPorts.OuterTorus 1, Frontier unary 0),
      IsClosedEmbedding g ∧ range g = range unaryRawPort ∧
      (∀ z, g (z, normalZero) = unaryRawPort (z, normalZero)) ∧
      ∃ a, correctedFrontierMark unary 0 (traceFromRaw unary 0 ⟨firstPort, a⟩) ≠ g a := by
  classical
  have hg := isClosedEmbedding_frontierPort unary 0 firstPort 1
  by_cases h : ∀ a : FiniteKinkPorts.OuterTorus 1,
      correctedFrontierMark unary 0 (traceFromRaw unary 0 ⟨firstPort, a⟩) = unaryRawPort a
  · let e := markingTwist sign
    let g := unaryRawPort.comp (⟨e, e.continuous⟩ : C(_, _))
    refine ⟨g, hg.comp e.isClosedEmbedding, ?_, ?_, ?_⟩
    · change range (unaryRawPort ∘ e) = range unaryRawPort
      exact e.surjective.range_comp _
    · intro z
      change unaryRawPort (markingTwist sign (z, normalZero)) = _
      rw [FiniteCorrectedOuterMark.markingTwist_center]
    · obtain ⟨a, ha⟩ := unary_first_child_mark_differs
      refine ⟨a, ?_⟩
      rw [h]
      intro he
      have he' : a = e a := hg.injective he
      exact ha (congrArg (FiniteKinkPlumbing.outerMark sign) he'.symm)
  · exact ⟨unaryRawPort, hg, rfl, fun _ => rfl, not_forall.mp h⟩

end Poincare4D.R10F.RawStages
