import Poincare4D.SphereCutTube

/-! Public literal first/last-quarter readings of the actual cut tube.
The full transverse pair, including its imaginary parameter, is retained. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutTubeSeamRead
open Set Metric Topology ContinuousMap unitInterval
open GlobalSelfPlumbing ActualParentKirbyBridge BoundaryPeriodicFamily CutGeneratorLift

/-- The two nested path compositions give the original first-quarter speed. -/
theorem cutFamily_first_quarter (negative : Bool) (q : Transverse) (t : I)
    (ht : (t : ℝ) ≤ 1/4) :
    cutFamily negative (t,q) =
      firstLift negative (⟨4*(t:ℝ),by constructor <;> linarith [t.2.1]⟩,q) := by
  change cutPath negative q t = _
  unfold cutPath
  rw [Path.trans_apply,dite_eq_left (show (t:ℝ) ≤ 1/2 by linarith)]
  rw [Path.trans_apply,dite_eq_left (show 2*(t:ℝ) ≤ 1/2 by linarith)]
  change firstLift negative (⟨2*(2*(t:ℝ)),_⟩,q) = _
  congr 1
  apply Prod.ext
  · apply Subtype.ext; dsimp; ring
  · rfl

/-- Last-quarter speed, with the actual endpoint included. -/
theorem cutFamily_last_quarter (negative : Bool) (q : Transverse) (t : I)
    (ht : 3/4 < (t : ℝ)) :
    cutFamily negative (t,q) =
      lastLift negative (⟨4*(t:ℝ)-3,by constructor <;> linarith [t.2.2]⟩,q) := by
  change cutPath negative q t = _
  unfold cutPath
  rw [Path.trans_apply,dite_eq_right (show ¬ (t:ℝ) ≤ 1/2 by linarith)]
  rw [Path.trans_apply,dite_eq_right (show ¬ 2*(t:ℝ)-1 ≤ 1/2 by linarith)]
  change lastLift negative (⟨2*(2*(t:ℝ)-1)-1,_⟩,q) = _
  congr 1
  apply Prod.ext
  · apply Subtype.ext; dsimp; ring
  · rfl

/-- Distance from the selected endpoint in the original cut-tube time. -/
def endParameter (b : Bool) (τ : I) : I :=
  if b then ⟨1-(τ:ℝ),by constructor <;> linarith [τ.2.1,τ.2.2]⟩ else τ

/-- The actual outside-family time, rather than the quarter-path time. -/
def outsideParameter (b : Bool) (τ : I) (hτ : (τ:ℝ) < 1/4) : I :=
  ⟨if b then 1/2+2*(τ:ℝ) else 1/2-2*(τ:ℝ),by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> linarith [τ.2.1]⟩

/-- The actual near-end outside point in the original selected half. -/
def endOutside (negative b : Bool) (τ : I) (hτ : (τ:ℝ) < 1/4)
    (q : Transverse) : halfOutside b :=
  ⟨outsidePoint negative (outsideParameter b τ hτ) q,by
    cases b
    · exact BoundaryPeriodicOutside.gamma_re_nonneg
        (t := 1/2-2*(τ:ℝ)) ⟨by linarith,by linarith [τ.2.1]⟩ q.1
    · change (BoundaryPeriodicOutside.gamma (1/2+2*(τ:ℝ)) q.1).re ≤ 0
      rw [show (1/2:ℝ)+2*(τ:ℝ) = 1-(1/2-2*(τ:ℝ)) by ring,
        BoundaryPeriodicOutside.gamma_reflect]
      simpa using neg_nonpos.mpr (BoundaryPeriodicOutside.gamma_re_nonneg
        (t := 1/2-2*(τ:ℝ)) ⟨by linarith,by linarith [τ.2.1]⟩ q.1)⟩

/-- One statement for both endpoint pieces and every original transverse pair. -/
theorem cutFamily_end_read (negative b : Bool) (τ : I) (hτ : (τ:ℝ) < 1/4)
    (q : Transverse) :
    cutFamily negative (endParameter b τ,q) =
      cutLower negative ⟨b,endOutside negative b τ hτ q⟩ := by
  cases b
  · rw [show endParameter false τ = τ from rfl,
      cutFamily_first_quarter negative q τ hτ.le]
    apply congrArg (cutLower negative)
    apply congrArg (Sigma.mk false)
    apply Subtype.ext
    change outsidePoint negative (firstTime ⟨4*(τ:ℝ),_⟩) q =
      outsidePoint negative (outsideParameter false τ hτ) q
    congr 1
    apply Subtype.ext
    dsimp [firstTime,outsideParameter]
    ring
  · rw [cutFamily_last_quarter negative q (endParameter true τ)
      (by change 3/4 < 1-(τ:ℝ); linarith)]
    apply congrArg (cutLower negative)
    apply congrArg (Sigma.mk true)
    apply Subtype.ext
    change outsidePoint negative (lastTime ⟨4*(1-(τ:ℝ))-3,_⟩) q =
      outsidePoint negative (outsideParameter true τ hτ) q
    congr 1
    apply Subtype.ext
    dsimp [lastTime,outsideParameter]
    ring

/-- Complete complex-disk specialization of the public quarter reading. -/
theorem cutTube_end_read (negative b : Bool) (τ : I) (hτ : (τ:ℝ) < 1/4)
    (w : CutGeneratorLift.NormalDisk negative) :
    cutTube negative (endParameter b τ,w) =
      cutLower negative ⟨b,endOutside negative b τ hτ
        (ExplicitPeriodicTube.transverseCoordinates
          (ExplicitPeriodicTube.radius_lt_width negative) w)⟩ :=
  cutFamily_end_read negative b τ hτ _

end Poincare4D.CutTubeSeamRead
