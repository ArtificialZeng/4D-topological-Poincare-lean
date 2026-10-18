import Poincare4D.Freedman.Casson.FiniteCancellation.SingleKinkCancellation
import Poincare4D.FiniteKinkRepresentatives
import Poincare4D.FiniteCorrectedOuterMark
import Poincare4D.Freedman.Casson.FiniteCancellation.ExplicitCorrectedAttachment
import Poincare4D.Freedman.Casson.FiniteCancellation.FiniteSingleGlobal

/-! Applying actual single-kink cancellation to the finite tower's concrete
zero-kink child, retaining every attaching solid-torus parameter. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
namespace Poincare4D.FiniteSingleCancellation
open Set Metric Topology
open DifferentialGeometry.Topology FiniteOuterTorusTwist ReferenceCancellation

def zeroChildCoordinates (sign : Fin 0 → Bool) {r : ℝ} (hr : 0 < r) :
    FiniteKinkPlumbing.Space sign ≃ₜ Disk × NormalDisk r :=
  (FiniteKinkPlumbing.zeroHomeomorph sign).trans
    ((BoundaryTubeMarking.diskScale 4 1 (by norm_num) (by norm_num)).prodCongr
      (BoundaryTubeMarking.diskScale GlobalSelfPlumbing.normalRadius r (by norm_num) hr))

theorem zeroHomeomorph_outside (sign : Fin 0 → Bool) (p : FiniteKinkPorts.Outside 0) :
    FiniteKinkPlumbing.zeroHomeomorph sign (FiniteKinkPlumbing.outsideInclusion sign p) =
      FiniteKinkPlumbing.zeroOutsideHomeomorph p := by
  have he : (FiniteKinkPlumbing.zeroHomeomorph sign).symm
      (FiniteKinkPlumbing.zeroOutsideHomeomorph p) = FiniteKinkPlumbing.outsideInclusion sign p :=
    rfl
  rw [← he, Homeomorph.apply_symm_apply]

/-- On the complete outer torus, the zero-kink child agrees with exactly
the circle and normal rescaling used by the explicit finite parent tube. -/
theorem zeroChildCoordinates_outerMark (sign : Fin 0 → Bool) {r : ℝ} (hr : 0 < r)
    (a : FiniteKinkPorts.OuterTorus 0) :
    zeroChildCoordinates sign hr (FiniteKinkPlumbing.outerMark sign a) =
      attachingInclusion r (FiniteOuterCoordinates.torusCoordinates 0 r hr a) := by
  change ((BoundaryTubeMarking.diskScale 4 1 (by norm_num) (by norm_num)).prodCongr
    (BoundaryTubeMarking.diskScale GlobalSelfPlumbing.normalRadius r (by norm_num) hr))
    (FiniteKinkPlumbing.zeroHomeomorph sign
      (FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkPorts.outerMark a))) = _
  rw [zeroHomeomorph_outside]
  apply Prod.ext
  · apply Subtype.ext
    change (1 / 4 : ℝ) • (a.1 : ℂ) =
      (phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 0 a.1) : ℂ)
    have he := congrArg (fun z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius 0) => (z : ℂ))
      ((FiniteOuterCoordinates.circleCoordinate 0).symm_apply_apply a.1)
    rw [FiniteOuterCoordinates.circleCoordinate_symm_coe] at he
    norm_num only [FiniteKinkPorts.outerRadius, Nat.cast_zero, zero_add, mul_one] at he
    change (4 : ℝ) • (phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 0 a.1) : ℂ) =
      (a.1 : ℂ) at he
    rw [← he, smul_smul]
    norm_num
  · rfl

theorem zeroChildCoordinates_correctedMark (sign : Fin 0 → Bool) {r : ℝ} (hr : 0 < r)
    (a : FiniteKinkPorts.OuterTorus 0) :
    zeroChildCoordinates sign hr (FiniteCorrectedOuterMark.correctedMark sign a) =
      attachingInclusion r (FiniteOuterCoordinates.torusCoordinates 0 r hr a) := by
  rw [FiniteCorrectedOuterMark.correctedMark_zero_kinks]
  exact zeroChildCoordinates_outerMark sign hr a

def zeroSign : Fin 0 → Bool := Fin.elim0
def zeroCount : Fin 1 → ℕ := fun _ => 0
def childSigns : ∀ k : Fin 1, Fin (zeroCount k) → Bool := fun _ => zeroSign

def childrenCoordinates {r : ℝ} (hr : 0 < r) :
    FiniteKinkMarkedAttachment.Children childSigns ≃ₜ Disk × NormalDisk r where
  toFun p := zeroChildCoordinates zeroSign hr p.2
  invFun p := ⟨0, (zeroChildCoordinates zeroSign hr).symm p⟩
  left_inv := by
    rintro ⟨k, x⟩
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    exact congrArg (Sigma.mk 0) ((zeroChildCoordinates zeroSign hr).symm_apply_apply x)
  right_inv := (zeroChildCoordinates zeroSign hr).apply_symm_apply
  continuous_toFun := continuous_sigma (fun _ => (zeroChildCoordinates zeroSign hr).continuous)
  continuous_invFun := continuous_sigmaMk.comp (zeroChildCoordinates zeroSign hr).symm.continuous

def traceCoordinates {r : ℝ} (hr : 0 < r) :
    FiniteKinkMarkedAttachment.Trace zeroCount ≃ loopCircle × NormalDisk r where
  toFun a := FiniteOuterCoordinates.torusCoordinates 0 r hr a.2
  invFun p := ⟨0, (FiniteOuterCoordinates.torusCoordinates 0 r hr).symm p⟩
  left_inv := by
    rintro ⟨k, a⟩
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    exact congrArg (Sigma.mk 0) ((FiniteOuterCoordinates.torusCoordinates 0 r hr).symm_apply_apply a)
  right_inv := (FiniteOuterCoordinates.torusCoordinates 0 r hr).apply_symm_apply

theorem childrenCoordinates_mark {r : ℝ} (hr : 0 < r)
    (a : FiniteKinkMarkedAttachment.Trace zeroCount) :
    childrenCoordinates hr (CoreFramedTubeBridge.correctedChildMark childSigns a) =
      attachingInclusion r (traceCoordinates hr a) :=
  zeroChildCoordinates_correctedMark zeroSign hr a.2

abbrev Filled (sign : Fin 1 → Bool) :=
  CoreFramedTubeBridge.CorrectedNext sign zeroCount childSigns

def tubeRadius (sign : Fin 1 → Bool) : ℝ := ExplicitFiniteGeneratorTubes.radius sign 0

theorem tubeRadius_pos (sign : Fin 1 → Bool) : 0 < tubeRadius sign :=
  ExplicitFiniteGeneratorTubes.radius_pos sign 0

theorem tubeRadius_le (sign : Fin 1 → Bool) :
    tubeRadius sign ≤ ExplicitPeriodicTube.radius (sign 0) :=
  ((ExplicitFiniteGeneratorTubes.radius_lt sign 0).trans
    (ExplicitProtectedTube.radius_lt (sign 0))).le

def outerCoordinates : FiniteKinkPorts.OuterTorus 1 ≃ₜ GlobalSelfPlumbing.OuterTorus :=
  (((BoundaryPhaseCoordinates.sphereScale (FiniteKinkPorts.outerRadius 1)
    (FiniteKinkPorts.outerRadius_pos 1)).symm.trans
      (BoundaryPhaseCoordinates.sphereScale 3 (by norm_num))).prodCongr (Homeomorph.refl _))

theorem outerCoordinates_base (a : FiniteKinkPorts.OuterTorus 1) :
    ((outerCoordinates a).1 : ℂ) = (3 / 8 : ℝ) • (a.1 : ℂ) := by
  change (3 : ℝ) • ((FiniteKinkPorts.outerRadius 1)⁻¹ • (a.1 : ℂ)) = _
  norm_num [FiniteKinkPorts.outerRadius, smul_smul]
  ring

theorem homeomorph_outerMark (sign : Fin 1 → Bool) (a : FiniteKinkPorts.OuterTorus 1) :
    CoreFramedTubeBridge.SingleKink.homeomorph sign (FiniteKinkPlumbing.outerMark sign a) =
      GlobalSelfPlumbing.outerMark (sign 0) (outerCoordinates a) := by
  change CoreFramedTubeBridge.SingleKink.homeomorph sign
    (FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkPorts.outerMark a)) = _
  rw [CoreFramedTubeBridge.SingleKink.homeomorph_outside]
  apply congrArg (GlobalSelfPlumbing.outsideInclusion (sign 0))
  apply Prod.ext
  swap
  · rfl
  apply Subtype.ext
  change CoreFramedTubeBridge.SingleKink.radialHomeomorph (a.1 : ℂ) =
    ((outerCoordinates a).1 : ℂ)
  have hn : ‖(a.1 : ℂ)‖ = 8 := by
    exact (mem_sphere_zero_iff_norm.mp a.1.property).trans
      (by norm_num [FiniteKinkPorts.outerRadius])
  rw [CoreFramedTubeBridge.SingleKink.radialHomeomorph_outer_eight hn, outerCoordinates_base]

/-- Transport of every parameter of the candidate corrected marking. This
retains the actual twist; it does not yet prove that this twist is Kirby zero. -/
theorem homeomorph_correctedMark (sign : Fin 1 → Bool) (a : FiniteKinkPorts.OuterTorus 1) :
    CoreFramedTubeBridge.SingleKink.homeomorph sign
      (FiniteCorrectedOuterMark.correctedMark sign a) =
      GlobalSelfPlumbing.outerMark (sign 0)
        (outerCoordinates (FiniteCorrectedOuterMark.markingTwist sign a)) :=
  homeomorph_outerMark sign (FiniteCorrectedOuterMark.markingTwist sign a)

theorem parent_trace (sign : Fin 1 → Bool)
    (a : FiniteKinkMarkedAttachment.Trace zeroCount) :
    CoreFramedTubeBridge.SingleKink.homeomorph sign
      (FiniteKinkMarkedAttachment.parentMark
        (CoreFramedTubeBridge.explicitAttachMap sign zeroCount) a) =
      SingleKinkCancellation.restrictedTube (sign 0) (tubeRadius_le sign)
        (traceCoordinates (tubeRadius_pos sign) a) := by
  rcases a with ⟨k, a⟩
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  change CoreFramedTubeBridge.SingleKink.homeomorph sign
    (ExplicitFiniteGeneratorTubes.tube sign 0
      (FiniteOuterCoordinates.torusCoordinates 0 (tubeRadius sign) (tubeRadius_pos sign) a)) = _
  exact CoreFramedTubeBridge.SingleKink.homeomorph_tube sign
    (FiniteOuterCoordinates.torusCoordinates 0 (tubeRadius sign) (tubeRadius_pos sign) a)

/-- An actual comparison of the finite attachment quotient. Both full trace
equations have been proved, with no input recognition or framing oracle. -/
def filledToSingle (sign : Fin 1 → Bool) :
    Filled sign ≃ₜ SingleKinkCancellation.RestrictedFilled (sign 0) (tubeRadius_le sign) :=
  adjunctionHomeomorph (CoreFramedTubeBridge.correctedChildMark childSigns)
    (FiniteKinkMarkedAttachment.parentMark (CoreFramedTubeBridge.explicitAttachMap sign zeroCount))
    (attachingInclusion (tubeRadius sign))
    (SingleKinkCancellation.restrictedTube (sign 0) (tubeRadius_le sign))
    (traceCoordinates (tubeRadius_pos sign)) (childrenCoordinates (tubeRadius_pos sign))
    (CoreFramedTubeBridge.SingleKink.homeomorph sign)
    (childrenCoordinates_mark (tubeRadius_pos sign)) (parent_trace sign)

theorem filledToSingle_children (sign : Fin 1 → Bool)
    (c : FiniteKinkMarkedAttachment.Children childSigns) :
    filledToSingle sign (CoreFramedTubeBridge.childrenInclusion sign zeroCount childSigns c) =
      adjunctionCell (attachingInclusion (tubeRadius sign))
        (SingleKinkCancellation.restrictedTube (sign 0) (tubeRadius_le sign))
        (childrenCoordinates (tubeRadius_pos sign) c) := rfl

theorem filledToSingle_parent (sign : Fin 1 → Bool) (p : FiniteKinkPlumbing.Space sign) :
    filledToSingle sign (CoreFramedTubeBridge.parentInclusion sign zeroCount childSigns p) =
      adjunctionLower (i := attachingInclusion (tubeRadius sign))
        (SingleKinkCancellation.restrictedTube (sign 0) (tubeRadius_le sign))
        (CoreFramedTubeBridge.SingleKink.homeomorph sign p) := rfl

def cancellation (sign : Fin 1 → Bool) : Filled sign ≃ₜ LargeDisk × NormalDisk (tubeRadius sign) :=
  (filledToSingle sign).trans
    (SingleKinkCancellation.cancellation (sign 0) (tubeRadius_pos sign) (tubeRadius_le sign))

/-- A finite one-kink parent filled by its actual zero-kink child, along the
explicit entire generator torus, is a closed four-ball. The original parent
outer marking is NOT asserted to be the standard marking of this ball. -/
def cancellationBall (sign : Fin 1 → Bool) :
    Filled sign ≃ₜ closedBall (0 : StandardKirbyReference.E4) 1 :=
  (filledToSingle sign).trans
    (SingleKinkCancellation.cancellationBall (sign 0) (tubeRadius_pos sign) (tubeRadius_le sign))

theorem cancellation_children_base (sign : Fin 1 → Bool)
    (c : FiniteKinkMarkedAttachment.Children childSigns) :
    ((cancellation sign (CoreFramedTubeBridge.childrenInclusion sign zeroCount childSigns c)).1 : ℂ) =
      (SingleKinkCancellation.diskShift (childrenCoordinates (tubeRadius_pos sign) c).1 : ℂ) := rfl

theorem cancellation_children_normal (sign : Fin 1 → Bool)
    (c : FiniteKinkMarkedAttachment.Children childSigns) :
    (cancellation sign (CoreFramedTubeBridge.childrenInclusion sign zeroCount childSigns c)).2 =
      (childrenCoordinates (tubeRadius_pos sign) c).2 := rfl

theorem cancellation_parent (sign : Fin 1 → Bool) (p : FiniteKinkPlumbing.Space sign) :
    cancellation sign (CoreFramedTubeBridge.parentInclusion sign zeroCount childSigns p) =
      SingleKinkCancellation.cancellation (sign 0) (tubeRadius_pos sign) (tubeRadius_le sign)
        (adjunctionLower (i := attachingInclusion (tubeRadius sign))
          (SingleKinkCancellation.restrictedTube (sign 0) (tubeRadius_le sign))
          (CoreFramedTubeBridge.SingleKink.homeomorph sign p)) := rfl

end Poincare4D.FiniteSingleCancellation
