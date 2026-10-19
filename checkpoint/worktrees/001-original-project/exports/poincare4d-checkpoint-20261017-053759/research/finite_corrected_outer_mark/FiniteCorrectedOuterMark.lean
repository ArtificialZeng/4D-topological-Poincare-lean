import Poincare4D.FiniteOuterTorusTwist
import Poincare4D.FiniteCorrectedIndex
import Poincare4D.FinitePeripheralHomotopy

/-! An actual entire outer solid-torus representative of the derived
finite-kink zero-count normal boundary class. The whole parameter map is
retained; it is not inferred from equality on the center circle. This does
not name a preferred framing or identify a parent's Kirby zero framing. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteCorrectedOuterMark
open Set Metric Topology
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius)
open GlobalPlumbingCore (normalZero)
open GlobalPlumbingPushOff (NormalDisk)
open FiniteKinkPorts (outerRadius)
open FiniteOuterTorusTwist FramingInvariant
variable {n : ℕ}

def correction (sign : Fin n → Bool) : ℤ :=
  (-2 : ℤ) * ∑ k : Fin n, (if sign k then (-1 : ℤ) else 1)

theorem correction_eq_actual_normalIndex (sign : Fin n → Bool) (w : Plane) (hw : w ≠ 0) :
    correction sign = ComplexNormalIndex.normalIndex (outerRadius n)
      (FiniteCorrectedSection.normalField sign w) :=
  (FiniteCorrectedSection.normalIndex_eq_signed_sum sign w hw).symm

@[simp] theorem correction_zero_kinks (sign : Fin 0 → Bool) : correction sign = 0 := by
  simp [correction]

def markingTwist (sign : Fin n → Bool) :
    FiniteKinkPorts.OuterTorus n ≃ₜ FiniteKinkPorts.OuterTorus n :=
  outerTwist n (correction sign)

theorem markingTwist_base (sign : Fin n → Bool) (p : FiniteKinkPorts.OuterTorus n) :
    (markingTwist sign p).1 = p.1 := outerTwist_base n (correction sign) p

theorem markingTwist_normal (sign : Fin n → Bool) (p : FiniteKinkPorts.OuterTorus n) :
    ((markingTwist sign p).2 : Plane) =
      ((phaseCoordinate (FiniteOuterCoordinates.circleCoordinate n p.1))^(correction sign) : Circle) *
        (p.2 : Plane) := outerTwist_normal n (correction sign) p

theorem markingTwist_norm (sign : Fin n → Bool) (p : FiniteKinkPorts.OuterTorus n) :
    ‖((markingTwist sign p).2 : Plane)‖ = ‖(p.2 : Plane)‖ :=
  outerTwist_norm n (correction sign) p

theorem markingTwist_center (sign : Fin n → Bool)
    (z : sphere (0 : Plane) (outerRadius n)) :
    markingTwist sign (z, normalZero) = (z, normalZero) := outerTwist_center n (correction sign) z

theorem markingTwist_boundary_iff (sign : Fin n → Bool) (p : FiniteKinkPorts.OuterTorus n) :
    ‖((markingTwist sign p).2 : Plane)‖ = normalRadius ↔ ‖(p.2 : Plane)‖ = normalRadius :=
  outerTwist_boundary_iff n (correction sign) p

theorem markingTwist_normal_parameter (sign : Fin n → Bool) (θ : loopCircle) (w : NormalDisk) :
    ((markingTwist sign ((FiniteOuterCoordinates.circleCoordinate n).symm θ, w)).2 : Plane) =
      ((phaseCoordinate θ)^(correction sign) : Circle) * (w : Plane) :=
  outerTwist_normal_parameter n (correction sign) θ w

def correctedMark (sign : Fin n → Bool) : FiniteKinkPorts.OuterTorus n → FiniteKinkPlumbing.Space sign :=
  FiniteKinkPlumbing.outerMark sign ∘ markingTwist sign

theorem isClosedEmbedding_correctedMark (sign : Fin n → Bool) : IsClosedEmbedding (correctedMark sign) :=
  (FiniteKinkPlumbing.isClosedEmbedding_outerMark sign).comp (markingTwist sign).isClosedEmbedding

/-- Equality on every point of the full closed solid-torus parameter space. -/
theorem correctedMark_product_formula (sign : Fin n → Bool)
    (z : sphere (0 : Plane) (outerRadius n)) (w : NormalDisk) :
    correctedMark sign (z, w) = FiniteKinkPlumbing.outerMark sign
      (z, (productTwist normalRadius (by norm_num) (correction sign)
        (FiniteOuterCoordinates.circleCoordinate n z, w)).2) := by
  apply congrArg (FiniteKinkPlumbing.outerMark sign)
  exact Prod.ext (markingTwist_base sign (z, w)) rfl

theorem correctedMark_center (sign : Fin n → Bool) (z : sphere (0 : Plane) (outerRadius n)) :
    correctedMark sign (z, normalZero) = FiniteKinkPlumbing.outerMark sign (z, normalZero) := by
  change FiniteKinkPlumbing.outerMark sign (markingTwist sign (z, normalZero)) = _
  rw [markingTwist_center]

theorem range_correctedMark (sign : Fin n → Bool) :
    range (correctedMark sign) = range (FiniteKinkPlumbing.outerMark sign) := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨markingTwist sign q, rfl⟩
  · rintro ⟨q, rfl⟩
    exact ⟨(markingTwist sign).symm q,
      congrArg (FiniteKinkPlumbing.outerMark sign) ((markingTwist sign).apply_symm_apply q)⟩

def torusBoundary (n : ℕ) : Set (FiniteKinkPorts.OuterTorus n) :=
  {p | ‖(p.2 : Plane)‖ = normalRadius}

theorem correctedMark_mem_boundary_iff (sign : Fin n → Bool) (p : FiniteKinkPorts.OuterTorus n) :
    correctedMark sign p ∈ FiniteKinkPlumbing.outerMark sign '' torusBoundary n ↔ p ∈ torusBoundary n := by
  constructor
  · rintro ⟨q, hq, he⟩
    have hqp : q = markingTwist sign p := (FiniteKinkPlumbing.isClosedEmbedding_outerMark sign).injective he
    rw [hqp] at hq
    exact (markingTwist_boundary_iff sign p).mp hq
  · intro hp
    exact ⟨markingTwist sign p, (markingTwist_boundary_iff sign p).mpr hp, rfl⟩

theorem correctedMark_boundary_image (sign : Fin n → Bool) :
    correctedMark sign '' torusBoundary n = FiniteKinkPlumbing.outerMark sign '' torusBoundary n := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (correctedMark_mem_boundary_iff sign q).mpr hq
  · rintro ⟨q, hq, rfl⟩
    let p := (markingTwist sign).symm q
    have hp : markingTwist sign p = q := (markingTwist sign).apply_symm_apply q
    refine ⟨p, ?_, ?_⟩
    · apply (markingTwist_boundary_iff sign p).mp
      rw [hp]
      exact hq
    · exact congrArg (FiniteKinkPlumbing.outerMark sign) hp

theorem correctedMark_zero_kinks (sign : Fin 0 → Bool) (p : FiniteKinkPorts.OuterTorus 0) :
    correctedMark sign p = FiniteKinkPlumbing.outerMark sign p := by
  change FiniteKinkPlumbing.outerMark sign (outerTwist 0 (correction sign) p) = _
  rw [correction_zero_kinks, outerTwist_zero]

def normalCircle (sign : Fin n → Bool) (w : PuncturedDisk normalRadius) :
    C(loopCircle, PuncturedDisk normalRadius) := rotatedNormal normalRadius (correction sign) w

theorem normalCircle_coe (sign : Fin n → Bool) (w : PuncturedDisk normalRadius) (θ : loopCircle) :
    ((normalCircle sign w θ).val : Plane) =
      ((phaseCoordinate θ)^(correction sign) : Circle) * (w.val : Plane) := rfl

theorem normalCircle_zero (sign : Fin n → Bool) (w : PuncturedDisk normalRadius) :
    normalCircle sign w 0 = w := rotatedNormal_zero _ _ _

theorem normalWinding_cast {r : ℝ} {x y : PuncturedDisk r} (p : Path x x) (h : y = x) :
    normalWinding (p.cast h h) = normalWinding p := by
  subst y
  rfl

theorem normalCircle_winding_positive (sign : Fin n → Bool) (a : ℝ) (ha : 0 < a)
    (har : a ≤ normalRadius) :
    normalWinding (baseCircleLoop.map
      (normalCircle sign (positivePoint normalRadius a ha har)).continuous) = correction sign := by
  have h := normalWinding_rotation normalRadius a ha har (correction sign)
  unfold normalRotationLoop at h
  rw [normalWinding_cast] at h
  exact h

def correctedParallel (sign : Fin n → Bool) (w : PuncturedDisk normalRadius) :
    C(loopCircle, FinitePeripheralHomotopy.CoreComplement sign) :=
  FinitePeripheralHomotopy.peripheralParallel sign (normalCircle sign w)

theorem correctedParallel_apply (sign : Fin n → Bool) (w : PuncturedDisk normalRadius) (θ : loopCircle) :
    (correctedParallel sign w θ : FiniteKinkPlumbing.Space sign) =
      correctedMark sign ((FiniteOuterCoordinates.circleCoordinate n).symm θ, w.val) := by
  change FiniteKinkPlumbing.outerMark sign
    ((FiniteOuterCoordinates.circleCoordinate n).symm θ, (normalCircle sign w θ).val) =
      FiniteKinkPlumbing.outerMark sign
        (markingTwist sign ((FiniteOuterCoordinates.circleCoordinate n).symm θ, w.val))
  apply congrArg (FiniteKinkPlumbing.outerMark sign)
  apply Prod.ext
  · exact (markingTwist_base sign _).symm
  · apply Subtype.ext
    exact (markingTwist_normal_parameter sign θ w.val).symm

theorem isClosedEmbedding_correctedParallel (sign : Fin n → Bool) (w : PuncturedDisk normalRadius) :
    IsClosedEmbedding (correctedParallel sign w) :=
  FinitePeripheralHomotopy.isClosedEmbedding_peripheralParallel sign _

end Poincare4D.FiniteCorrectedOuterMark
