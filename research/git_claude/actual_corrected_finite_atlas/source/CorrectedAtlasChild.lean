import CorrectedBoundaryMain

/-!
# CL-ACTUAL-CORRECTED-FINITE-ATLAS: the corrected child twist on the common child window

The corrected child marking is `outerMark ∘ markingTwist`, and the twist is the normal rotation by
`phase(θ)^correction`. This module extends that SAME circle factor radially over the canonical outer window
(`FiniteKinkAtlas.OuterWindow`), giving a homeomorphism `windowTwist` that fixes the base and rotates the normal disk.
- `windowTwist_mark`: on the outer torus it is exactly `markingTwist`.
- `childTwisted_boundary_iff`: the twisted actual child map has the same boundary as the untwisted one, so the canonical
  old/new child boundary correspondence carries over.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualCorrectedFiniteAtlasChild
open Set Metric Topology Function DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteKinkAtlas (OuterWindow outerWindow)
open FiniteOuterTorusTwist (phaseCoordinate)
open GlobalPlumbingPushOff (NormalDisk)

variable {m : ℕ}

theorem window_norm_pos (x : outerWindow m) : 0 < ‖(x:Plane)‖ := by
  have h := x.2.2
  have h4 : (0:ℝ) < FiniteKinkPorts.bandRadius m := by
    simp only [FiniteKinkPorts.bandRadius,FiniteKinkPorts.outerRadius]
    have : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
    linarith
  exact h4.trans h

/-- Radial projection of the window base onto the actual outer circle. -/
def windowCircle (x : outerWindow m) : sphere (0:Plane) (FiniteKinkPorts.outerRadius m) :=
  ⟨(FiniteKinkPorts.outerRadius m / ‖(x:Plane)‖) • (x:Plane),by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,
      abs_of_pos (div_pos (FiniteKinkPorts.outerRadius_pos m) (window_norm_pos x)),
      div_mul_cancel₀ _ (window_norm_pos x).ne']⟩

theorem continuous_windowCircle : Continuous (windowCircle (m:=m)) := by
  apply Continuous.subtype_mk
  exact (continuous_const.div (continuous_norm.comp continuous_subtype_val)
    (fun x => (window_norm_pos x).ne')).smul continuous_subtype_val

theorem windowCircle_outer (z : sphere (0:Plane) (FiniteKinkPorts.outerRadius m))
    (hz : (z:Plane) ∈ outerWindow m) : windowCircle ⟨(z:Plane),hz⟩ = z := by
  apply Subtype.ext
  change (FiniteKinkPorts.outerRadius m / ‖(z:Plane)‖) • (z:Plane) = (z:Plane)
  rw [mem_sphere_zero_iff_norm.mp z.2,div_self (FiniteKinkPorts.outerRadius_pos m).ne',one_smul]

variable (sign : Fin m → Bool)

/-- The circle factor of the actual corrected marking twist, extended radially over the whole outer window. -/
def twistFactor (x : outerWindow m) : Circle :=
  (phaseCoordinate (FiniteOuterCoordinates.circleCoordinate m (windowCircle x)))^
    (FiniteCorrectedOuterMark.correction sign)

theorem continuous_twistFactor : Continuous (twistFactor sign) :=
  (phaseCoordinate.continuous.comp ((FiniteOuterCoordinates.circleCoordinate m).continuous.comp
    continuous_windowCircle)).zpow _

def rotateDisk (c : Circle) (w : NormalDisk) : NormalDisk :=
  ⟨(c:Plane) * (w:Plane),by
    rw [mem_closedBall_zero_iff,norm_mul,Circle.norm_coe,one_mul]
    exact mem_closedBall_zero_iff.mp w.2⟩

theorem continuous_rotateDisk : Continuous (fun p : Circle × NormalDisk => rotateDisk p.1 p.2) :=
  ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem rotateDisk_norm (c : Circle) (w : NormalDisk) : ‖((rotateDisk c w : NormalDisk):Plane)‖ = ‖(w:Plane)‖ := by
  change ‖(c:Plane) * (w:Plane)‖ = _
  rw [norm_mul,Circle.norm_coe,one_mul]

theorem rotateDisk_inv (c : Circle) (w : NormalDisk) : rotateDisk c⁻¹ (rotateDisk c w) = w := by
  apply Subtype.ext
  change ((c⁻¹ : Circle):Plane) * ((c:Plane) * (w:Plane)) = (w:Plane)
  rw [← mul_assoc,← Circle.coe_mul,inv_mul_cancel,Circle.coe_one,one_mul]

theorem rotateDisk_inv' (c : Circle) (w : NormalDisk) : rotateDisk c (rotateDisk c⁻¹ w) = w := by
  apply Subtype.ext
  change (c:Plane) * (((c⁻¹ : Circle):Plane) * (w:Plane)) = (w:Plane)
  rw [← mul_assoc,← Circle.coe_mul,mul_inv_cancel,Circle.coe_one,one_mul]

/-- The actual corrected twist on the whole common child window: the base is FIXED, the normal disk is rotated by
the twist's own circle factor. -/
def windowTwist : OuterWindow m ≃ₜ OuterWindow m where
  toFun x := (x.1,rotateDisk (twistFactor sign x.1) x.2)
  invFun x := (x.1,rotateDisk (twistFactor sign x.1)⁻¹ x.2)
  left_inv _ := Prod.ext rfl (rotateDisk_inv _ _)
  right_inv _ := Prod.ext rfl (rotateDisk_inv' _ _)
  continuous_toFun := continuous_fst.prodMk
    (continuous_rotateDisk.comp (((continuous_twistFactor sign).comp continuous_fst).prodMk continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    (continuous_rotateDisk.comp ((((continuous_twistFactor sign).comp continuous_fst).inv).prodMk continuous_snd))

theorem windowTwist_fst (x : OuterWindow m) : (windowTwist sign x).1 = x.1 := rfl

theorem windowTwist_norm (x : OuterWindow m) : ‖((windowTwist sign x).2:Plane)‖ = ‖(x.2:Plane)‖ :=
  rotateDisk_norm _ _

theorem windowCircle_mark (a : FiniteKinkPorts.OuterTorus m) :
    windowCircle (FiniteKinkAttachmentAtlas.outerCoordinateMark m a).1 = a.1 :=
  windowCircle_outer a.1 _

theorem twistFactor_mark (a : FiniteKinkPorts.OuterTorus m) :
    twistFactor sign (FiniteKinkAttachmentAtlas.outerCoordinateMark m a).1 =
      (phaseCoordinate (FiniteOuterCoordinates.circleCoordinate m a.1))^(FiniteCorrectedOuterMark.correction sign) := by
  unfold twistFactor
  rw [windowCircle_mark]

/-- The pointwise equation: on the actual outer torus it IS the corrected marking twist. -/
theorem windowTwist_mark (a : FiniteKinkPorts.OuterTorus m) :
    windowTwist sign (FiniteKinkAttachmentAtlas.outerCoordinateMark m a) =
      FiniteKinkAttachmentAtlas.outerCoordinateMark m (FiniteCorrectedOuterMark.markingTwist sign a) := by
  apply Prod.ext
  · apply Subtype.ext
    change (a.1:Plane) = ((FiniteCorrectedOuterMark.markingTwist sign a).1:Plane)
    exact congrArg Subtype.val (FiniteCorrectedOuterMark.markingTwist_base sign a).symm
  · apply Subtype.ext
    change ((twistFactor sign (FiniteKinkAttachmentAtlas.outerCoordinateMark m a).1 : Circle):Plane) * (a.2:Plane) =
      ((FiniteCorrectedOuterMark.markingTwist sign a).2:Plane)
    rw [FiniteCorrectedOuterMark.markingTwist_normal,twistFactor_mark]

/-- The twisted actual child map and its whole-window boundary invariance. -/
def childTwistedMap : OuterWindow m → FiniteKinkPlumbing.Space sign :=
  FiniteKinkAttachmentAtlas.childNewMap sign ∘ windowTwist sign

theorem isOpenEmbedding_childTwistedMap : IsOpenEmbedding (childTwistedMap sign) :=
  (FiniteKinkAttachmentAtlas.isOpenEmbedding_childNewMap sign).comp (windowTwist sign).isOpenEmbedding

theorem childTwistedMap_mark (a : FiniteKinkPorts.OuterTorus m) :
    childTwistedMap sign (FiniteKinkAttachmentAtlas.outerCoordinateMark m a) =
      FiniteCorrectedOuterMark.correctedMark sign a := by
  change FiniteKinkAttachmentAtlas.childNewMap sign (windowTwist sign (FiniteKinkAttachmentAtlas.outerCoordinateMark m a)) = _
  rw [windowTwist_mark]
  rfl

theorem childNewMap_boundary_iff (x : OuterWindow m) :
    FiniteKinkAttachmentAtlas.childNewMap sign x ∈ FiniteKinkBoundary.boundarySet sign ↔
      ‖(x.1:Plane)‖ = FiniteKinkPorts.outerRadius m ∨ ‖(x.2:Plane)‖ = normalRadius := by
  change FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkAtlas.outerNew x) ∈ FiniteKinkBoundary.boundarySet sign ↔ _
  rw [FiniteKinkBoundary.outsideInclusion_mem_iff,FiniteKinkBoundary.outsideBoundary_iff]
  rfl

theorem childTwisted_boundary_iff (x : OuterWindow m) :
    childTwistedMap sign x ∈ FiniteKinkBoundary.boundarySet sign ↔
      FiniteKinkAttachmentAtlas.childNewMap sign x ∈ FiniteKinkBoundary.boundarySet sign := by
  change FiniteKinkAttachmentAtlas.childNewMap sign (windowTwist sign x) ∈ _ ↔ _
  rw [childNewMap_boundary_iff,childNewMap_boundary_iff,windowTwist_norm,windowTwist_fst]

end Poincare4D.ActualCorrectedFiniteAtlasChild
