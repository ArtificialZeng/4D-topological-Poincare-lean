import CorrectedMarkSmoothLiftTarget
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# CL-ACTUAL-CORRECTED-MARK-SMOOTH-LIFT: proof

The child-side B2 supplier: the ORIGINAL corrected solid-torus marking in the SAME actual outside coordinates.

- **Smooth lifts.** `lift m (t,w) = (t, e^{2πi m t} w)` is `ContDiff ℝ ∞` on all of `ℝ × ℂ`
  (`contDiff_circleExp` through `Circle.coe_exp` and `Complex.contDiff_exp`). `lift (-m)` is its two-sided inverse
  (`Circle.exp_add`).
- **Smooth physical pair.** `physical sign = (outerRadius n • e^{2πit}, (lift (correction sign) (t,w)).2)` is
  `ContDiff ℝ ∞`.
- **Literal marking.** These consume the canonical formulas; `closedSolidTorusTwist` is not reproved.
  - `twist_base`: `markingTwist_base`, `circleCoordinate_symm_coe`, `phaseCoordinate_real`.
  - `twist_normal`: `markingTwist_normal_parameter`, `phaseCoordinate_real`, `Circle.exp_intCast_mul`.
- **Representative.** `correctedMark = outsideInclusion ∘ FiniteKinkPorts.outerMark ∘ markingTwist` holds by `rfl`.
  Its physical pair is `physical sign (t,w)`.
- **Radius and boundary.** Preserved, by `markingTwist_norm` and `markingTwist_boundary_iff`.

NOT claimed: a smooth structure on the concave-boundary Stage, K1 reference zero framing, K3 relative Euler
identification, Whitney/DET, Casson standardness, 4.3.
-/

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCorrectedMarkSmoothLiftProof
open Set Metric Topology
open scoped ContDiff
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Plane normalRadius)
open ActualCorrectedMarkSmoothLiftNext (lift physical)

/-- A smooth real phase composed with the circle exponential is smooth. -/
theorem contDiff_circleExp {θ : ℝ × ℂ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ => (Circle.exp (θ p) : ℂ)) := by
  have he : (fun p : ℝ × ℂ => (Circle.exp (θ p) : ℂ)) = fun p => Complex.exp (((θ p : ℝ) : ℂ) * Complex.I) := by
    funext p
    rw [Circle.coe_exp]
  rw [he]
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hθ).mul contDiff_const)

theorem contDiff_lift (m : ℤ) : ContDiff ℝ ∞ (lift m) := by
  have hθ : ContDiff ℝ ∞ (fun p : ℝ × ℂ => (m:ℝ)*(2*Real.pi*p.1)) :=
    contDiff_const.mul (contDiff_const.mul contDiff_fst)
  exact contDiff_fst.prodMk ((contDiff_circleExp hθ).mul contDiff_snd)

theorem lift_neg_lift (m : ℤ) (p : ℝ × ℂ) : lift (-m) (lift m p) = p := by
  refine Prod.ext rfl ?_
  change (Circle.exp (((-m:ℤ):ℝ)*(2*Real.pi*p.1)) : ℂ) * ((Circle.exp ((m:ℝ)*(2*Real.pi*p.1)) : ℂ) * p.2) = p.2
  rw [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, Int.cast_neg, neg_mul, neg_add_cancel, Circle.exp_zero,
    Circle.coe_one, one_mul]

theorem lift_lift_neg (m : ℤ) (p : ℝ × ℂ) : lift m (lift (-m) p) = p := by
  have h := lift_neg_lift (-m) p
  rwa [neg_neg] at h

theorem contDiff_physical {n : ℕ} (sign : Fin n → Bool) : ContDiff ℝ ∞ (physical sign) := by
  have hθ : ContDiff ℝ ∞ (fun p : ℝ × ℂ => 2*Real.pi*p.1) := contDiff_const.mul contDiff_fst
  exact ((contDiff_circleExp hθ).const_smul (FiniteKinkPorts.outerRadius n)).prodMk
    (contDiff_snd.comp (contDiff_lift (FiniteCorrectedOuterMark.correction sign)))

variable {n : ℕ} (sign : Fin n → Bool) (t : ℝ) (w : GlobalPlumbingPushOff.NormalDisk)

theorem twist_base :
    ((FiniteCorrectedOuterMark.markingTwist sign
        ((FiniteOuterCoordinates.circleCoordinate n).symm (t:loopCircle),w)).1 : Plane) =
      FiniteKinkPorts.outerRadius n • (Circle.exp (2*Real.pi*t) : ℂ) := by
  rw [FiniteCorrectedOuterMark.markingTwist_base, FiniteOuterCoordinates.circleCoordinate_symm_coe]
  have h := FiniteOuterTorusTwist.phaseCoordinate_real t
  exact congrArg (fun c : Circle => FiniteKinkPorts.outerRadius n • (c : ℂ)) h

theorem twist_normal :
    ((FiniteCorrectedOuterMark.markingTwist sign
        ((FiniteOuterCoordinates.circleCoordinate n).symm (t:loopCircle),w)).2 : Plane) =
      (lift (FiniteCorrectedOuterMark.correction sign) (t,(w:Plane))).2 := by
  rw [FiniteCorrectedOuterMark.markingTwist_normal_parameter, FiniteOuterTorusTwist.phaseCoordinate_real,
    ← Circle.exp_intCast_mul]
  rfl

/-- **The frozen target.** -/
theorem correctedMarkSmoothLiftTarget_holds : ActualCorrectedMarkSmoothLiftNext.correctedMarkSmoothLiftTarget := by
  refine ⟨fun m => ⟨contDiff_lift m,contDiff_lift (-m),lift_neg_lift m,lift_lift_neg m⟩,
    fun n sign => contDiff_physical sign,fun n sign t w => ?_⟩
  refine ⟨twist_base sign t w,twist_normal sign t w,rfl,?_,
    FiniteCorrectedOuterMark.markingTwist_norm sign _,FiniteCorrectedOuterMark.markingTwist_boundary_iff sign _⟩
  exact Prod.ext (twist_base sign t w) (twist_normal sign t w)

end Poincare4D.ActualCorrectedMarkSmoothLiftProof

#print axioms Poincare4D.ActualCorrectedMarkSmoothLiftProof.correctedMarkSmoothLiftTarget_holds
