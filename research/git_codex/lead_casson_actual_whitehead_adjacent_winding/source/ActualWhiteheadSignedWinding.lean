import ActualWhiteheadAdjacentPhase

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum
open Set Real Topology Metric
open BingShrinking.Whitehead
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- The actual ambient mirror of the original real-angle lift. -/
def mirrorLift (b : Bool) : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) :=
  if b then (Homeomorph.refl ℝ).prodCongr Complex.conjCLE.toHomeomorph else Homeomorph.refl _

def adjacentSignedCore (b : Bool) (u : Real.Angle) : ℝ × ℂ := mirrorLift b (adjacentCore u)

/-- Projection keeps the exact source phase of both signed core markings. -/
theorem adjacentSignedCore_project (b : Bool) (u : Real.Angle) :
    projectLift (adjacentSignedCore b u) =
      let a : Parameters := (u,⟨0,mem_closedBall_self (by norm_num)⟩)
      ((signedTubeParam₀ b a).1,((signedTubeParam₀ b a).2 : ℂ)) := by
  let a : Parameters := (u,⟨0,mem_closedBall_self (by norm_num)⟩)
  cases b
  · change projectLift (adjacentCore u) =
      ((signedTubeParam₀ false a).1,((signedTubeParam₀ false a).2 : ℂ))
    rw [projectLift_adjacentCore u]
    simpa [a] using (prototypeTube_holds.1 a).symm
  · have h := congrArg (fun x : Real.Angle × ℂ => (x.1,(starRingEnd ℂ) x.2))
        (projectLift_adjacentCore u)
    change ((fun x : Real.Angle × ℂ => (x.1,(starRingEnd ℂ) x.2)) (projectLift (adjacentCore u))) =
      ((signedTubeParam₀ true a).1,((signedTubeParam₀ true a).2 : ℂ))
    refine h.trans ?_
    simpa [a] using (prototypeTube_holds.2 a).symm

abbrev SignedLiftComplement (b : Bool) :=
  ↥((mirrorLift b '' (liftedSpan '' spanEdge))ᶜ)

private def pullMirror (b : Bool) (x : SignedLiftComplement b) : ↥((liftedSpan '' spanEdge)ᶜ) :=
  ⟨(mirrorLift b).symm x.val,fun h =>
    x.property ⟨_,h,(mirrorLift b).apply_symm_apply x.val⟩⟩

/-- Use the unmirrored normalized detector in the reflected coordinates
and reflect its target phase in the mirrored case. -/
def signedAngleDetector (b : Bool) (x : SignedLiftComplement b) : Real.Angle :=
  let a := AddCircle.homeomorphCircle'.symm (normalizedLiftDetector (pullMirror b x))
  if b then -a else a

private theorem signedAdjacent_avoids (b : Bool) (t : unitInterval) :
    mirrorLift b (adjacentAtTime t) ∉ mirrorLift b '' (liftedSpan '' spanEdge) := by
  rintro ⟨x,hx,he⟩
  exact adjacentCore_avoids_edge _ ((mirrorLift b).injective he ▸ hx)

def signedAdjacentAngleValue (b : Bool) (t : unitInterval) : Real.Angle :=
  signedAngleDetector b ⟨mirrorLift b (adjacentAtTime t),signedAdjacent_avoids b t⟩

theorem signedAdjacentAngleValue_read (b : Bool) (t : unitInterval) :
    signedAdjacentAngleValue b t = if b then -adjacentAngleValue t else adjacentAngleValue t := by
  have h : pullMirror b ⟨mirrorLift b (adjacentAtTime t),signedAdjacent_avoids b t⟩ =
      ⟨adjacentAtTime t,adjacentCore_avoids_edge _⟩ :=
    Subtype.ext ((mirrorLift b).symm_apply_apply _)
  simp only [signedAdjacentAngleValue,signedAngleDetector,h,adjacentAngleValue,adjacentCircleValue]

def signedAdjacentDetectorLoop (b : Bool) :
    Path (signedAdjacentAngleValue b 0) (signedAdjacentAngleValue b 0) where
  toFun := signedAdjacentAngleValue b
  continuous_toFun := by
    have h : signedAdjacentAngleValue b = fun t => if b then -adjacentAngleValue t else adjacentAngleValue t :=
      funext (signedAdjacentAngleValue_read b)
    rw [h]
    cases b
    · exact continuous_adjacentAngleValue
    · exact continuous_adjacentAngleValue.neg
  source' := rfl
  target' := by rw [signedAdjacentAngleValue_read,signedAdjacentAngleValue_read,adjacentAngleValue_endpoints]

theorem signedAdjacentDetector_winding (b : Bool) :
    AddCircle.windingNumber (FundamentalGroup.fromPath ⟦signedAdjacentDetectorLoop b⟧) =
      if b then 1 else -1 := by
  let f : C(unitInterval,ℝ) := ⟨fun t => if b then -adjacentRealPhase t else adjacentRealPhase t,
    by cases b
       · exact continuous_adjacentRealPhase
       · exact continuous_adjacentRealPhase.neg⟩
  have hf : ((↑) : ℝ → Real.Angle) ∘ f = signedAdjacentDetectorLoop b := by
    funext t
    change ((if b then -adjacentRealPhase t else adjacentRealPhase t : ℝ) : Real.Angle) =
      signedAdjacentAngleValue b t
    rw [signedAdjacentAngleValue_read]
    cases b
    · exact adjacentRealPhase_lifts t
    · simpa only [Bool.true_eq,ite_true,Real.Angle.coe_neg] using
        congrArg Neg.neg (adjacentRealPhase_lifts t)
  apply Int.cast_injective (α := ℝ)
  refine (AddCircle.windingNumber_eq_div (signedAdjacentDetectorLoop b) f hf).trans ?_
  have hne : (2 * π : ℝ) ≠ 0 := by positivity
  cases b
  · change (adjacentRealPhase 1 - adjacentRealPhase 0) / (2 * π) = ((-1 : ℤ) : ℝ)
    rw [adjacentRealPhase_endpoint,neg_div,div_self hne]
    norm_num
  · change (-adjacentRealPhase 1 - -adjacentRealPhase 0) / (2 * π) = ((1 : ℤ) : ℝ)
    rw [show -adjacentRealPhase 1 - -adjacentRealPhase 0 =
      -(adjacentRealPhase 1 - adjacentRealPhase 0) by ring,
      adjacentRealPhase_endpoint,neg_neg,div_self hne]
    norm_num

end Poincare4D.ActualDesignDatum
