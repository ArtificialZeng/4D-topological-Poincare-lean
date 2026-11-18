import ActualWhiteheadLiftedTube

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum
open Set Real Topology Metric
open scoped unitInterval
open BingShrinking.Whitehead
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)
open ActualDesignOpenCharts (toPair)

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

abbrev LongitudeNormal := sphere (0 : ℂ) 2

/-- The prescribed unmodified normal-rim parameter at a fixed normal direction. -/
def longitudeParam (w : LongitudeNormal) (u : Real.Angle) : Parameters :=
  (u,⟨w.val,sphere_subset_closedBall w.property⟩)

theorem continuous_longitudeParam (w : LongitudeNormal) : Continuous (longitudeParam w) :=
  continuous_id.prodMk continuous_const

/-- Radial homotopy in the actual compact lift. All its points avoid
the complete, fixed different lifted core. -/
def liftedLongitudeRadial (b : Bool) (w : LongitudeNormal) :
    C(unitInterval × Real.Angle,SignedLiftComplement b) :=
  ⟨fun p => ⟨continuousLiftedTube b (tubeRadial (p.1,longitudeParam w p.2)),
      continuousLiftedTube_avoids_oldCore b _⟩,
    ((continuousLiftedTube b).continuous.comp
      (continuous_tubeRadial.comp (continuous_fst.prodMk ((continuous_longitudeParam w).comp
        continuous_snd)))).subtype_mk _⟩

theorem liftedLongitudeRadial_project (b : Bool) (w : LongitudeNormal) (t : unitInterval)
    (u : Real.Angle) :
    projectLift (liftedLongitudeRadial b w (t,u)).val =
      toPair (signedTubeParam₀ b (tubeRadial (t,longitudeParam w u))) :=
  continuousLiftedTube_project b _

theorem liftedLongitudeRadial_zero (b : Bool) (w : LongitudeNormal) (u : Real.Angle) :
    (liftedLongitudeRadial b w (0,u)).val = adjacentSignedCore b u := by
  change continuousLiftedTube b (tubeRadial (0,longitudeParam w u)) = _
  rw [tubeRadial_zero,continuousLiftedTube_core]
  rfl

theorem liftedLongitudeRadial_one (b : Bool) (w : LongitudeNormal) (u : Real.Angle) :
    (liftedLongitudeRadial b w (1,u)).val = continuousLiftedTube b (longitudeParam w u) := by
  change continuousLiftedTube b (tubeRadial (1,longitudeParam w u)) = _
  rw [tubeRadial_one]

private theorem continuous_signedAngleDetector' (b : Bool) : Continuous (signedAngleDetector b) := by
  let p : SignedLiftComplement b → ↥((liftedSpan '' spanEdge)ᶜ) :=
    fun x => ⟨(mirrorLift b).symm x.val,fun h =>
      x.property ⟨_,h,(mirrorLift b).apply_symm_apply x.val⟩⟩
  have hp : Continuous p := ((mirrorLift b).symm.continuous.comp continuous_subtype_val).subtype_mk _
  let q : SignedLiftComplement b → Real.Angle :=
    AddCircle.homeomorphCircle'.symm ∘ normalizedLiftDetector ∘ p
  have hq : Continuous q :=
    AddCircle.homeomorphCircle'.symm.continuous.comp (normalizedLiftDetector.continuous.comp hp)
  cases b
  · exact hq
  · exact hq.neg

def longitudeSource (t : unitInterval) : Real.Angle := (adjacentSigma t : Real.Angle)

theorem continuous_longitudeSource : Continuous longitudeSource :=
  Real.Angle.continuous_coe.comp continuous_adjacentSigma

theorem longitudeSource_endpoints : longitudeSource 1 = longitudeSource 0 :=
  injective_adjacentCore adjacentAtTime_endpoints

/-- The true closed lift of the longitude when traversed in the original
increasing phase direction. -/
def liftedLongitudeLoop (b : Bool) (w : LongitudeNormal) :
    Path (liftedLongitudeRadial b w (1,longitudeSource 0)) (liftedLongitudeRadial b w (1,longitudeSource 0)) where
  toFun t := liftedLongitudeRadial b w (1,longitudeSource t)
  continuous_toFun := (liftedLongitudeRadial b w).continuous.comp
    (continuous_const.prodMk continuous_longitudeSource)
  source' := rfl
  target' := by rw [longitudeSource_endpoints]

theorem liftedLongitudeLoop_project (b : Bool) (w : LongitudeNormal) (t : unitInterval) :
    projectLift (liftedLongitudeLoop b w t).val =
      toPair (signedTubeParam₀ b (longitudeParam w (longitudeSource t))) := by
  change projectLift (liftedLongitudeRadial b w (1,longitudeSource t)).val = _
  rw [liftedLongitudeRadial_one,continuousLiftedTube_project]

def longitudeDetectorLoop (b : Bool) (w : LongitudeNormal) :=
  (liftedLongitudeLoop b w).map (continuous_signedAngleDetector' b)

private def radialDetectorFamily (b : Bool) (w : LongitudeNormal) :
    C(unitInterval × unitInterval, Real.Angle) :=
  ⟨fun p => signedAngleDetector b (liftedLongitudeRadial b w (p.1,longitudeSource p.2)),
    (continuous_signedAngleDetector' b).comp ((liftedLongitudeRadial b w).continuous.comp
      (continuous_fst.prodMk (continuous_longitudeSource.comp continuous_snd)))⟩

private theorem radialDetectorFamily_zero (b : Bool) (w : LongitudeNormal) (t : unitInterval) :
    radialDetectorFamily b w (0,t) = signedAdjacentAngleValue b t := by
  have hn : liftedLongitudeRadial b w (0,longitudeSource t) =
      ⟨mirrorLift b (adjacentAtTime t), by
        have h := (liftedLongitudeRadial b w (0,longitudeSource t)).property
        rwa [liftedLongitudeRadial_zero] at h⟩ := by
    apply Subtype.ext
    exact liftedLongitudeRadial_zero b w (longitudeSource t)
  exact congrArg (signedAngleDetector b) hn

private def signedStartPhase (b : Bool) : C(unitInterval,ℝ) :=
  ⟨fun t => if b then -adjacentRealPhase t else adjacentRealPhase t,by
    cases b
    · exact continuous_adjacentRealPhase
    · exact continuous_adjacentRealPhase.neg⟩

private theorem radialDetectorFamily_start (b : Bool) (w : LongitudeNormal) (t : unitInterval) :
    radialDetectorFamily b w (0,t) = (signedStartPhase b t : Real.Angle) := by
  rw [radialDetectorFamily_zero,signedAdjacentAngleValue_read]
  cases b
  · exact (adjacentRealPhase_lifts t).symm
  · change -adjacentAngleValue t = ((-adjacentRealPhase t : ℝ) : Real.Angle)
    rw [Real.Angle.coe_neg,adjacentRealPhase_lifts]

/-- The native winding is unchanged by the actual radial homotopy of free
loops. Both the physical basepoint and its selected real lift may move. -/
theorem longitudeDetector_winding (b : Bool) (w : LongitudeNormal) :
    AddCircle.windingNumber (FundamentalGroup.fromPath ⟦longitudeDetectorLoop b w⟧) =
      if b then 1 else -1 := by
  let F := radialDetectorFamily b w
  let L := whiteheadAngleCover.liftHomotopy F (signedStartPhase b) (radialDetectorFamily_start b w)
  have hL (s t : unitInterval) : (L (s,t) : Real.Angle) = F (s,t) :=
    congrFun (whiteheadAngleCover.liftHomotopy_lifts F (signedStartPhase b)
      (radialDetectorFamily_start b w)) (s,t)
  have hz (t : unitInterval) : L (0,t) = signedStartPhase b t :=
    whiteheadAngleCover.liftHomotopy_zero F (signedStartPhase b)
      (radialDetectorFamily_start b w) t
  let D : unitInterval → ℝ := fun s => L (s,1) - L (s,0)
  have hD : Continuous D :=
    (L.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (L.continuous.comp (continuous_id.prodMk continuous_const))
  have hDq (s : unitInterval) : (D s : Real.Angle) = 0 := by
    change ((L (s,1) - L (s,0) : ℝ) : Real.Angle) = 0
    rw [Real.Angle.coe_sub,hL,hL]
    change signedAngleDetector b (liftedLongitudeRadial b w (s,longitudeSource 1)) -
      signedAngleDetector b (liftedLongitudeRadial b w (s,longitudeSource 0)) = 0
    rw [longitudeSource_endpoints,sub_self]
  have hDconst : D 1 = D 0 :=
    whiteheadAngleCover.const_of_comp hD (fun s t => (hDq s).trans (hDq t).symm) 1 0
  let f : C(unitInterval,ℝ) := ⟨fun t => L (1,t),
    L.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hf : ((↑) : ℝ → Real.Angle) ∘ f = longitudeDetectorLoop b w := funext (hL 1)
  apply Int.cast_injective (α := ℝ)
  refine (AddCircle.windingNumber_eq_div (longitudeDetectorLoop b w) f hf).trans ?_
  change D 1 / (2 * π) = _
  rw [hDconst]
  change (L (0,1) - L (0,0)) / (2 * π) = _
  rw [hz,hz]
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
