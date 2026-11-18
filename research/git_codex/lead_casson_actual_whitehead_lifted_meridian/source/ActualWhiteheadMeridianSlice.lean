import ActualWhiteheadPrototypeExterior

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum
open Set Real Topology Metric
open BingShrinking.Whitehead
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)
open ActualBoundaryPsi (injective_signedTubeParam₀)
open ActualDesignOpenCharts (toPair conjH toPair_signedTube)

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- Return from the chosen whole adjacent lift to the original lift. -/
def unshiftPeriod (x : ℝ × ℂ) : ℝ × ℂ := (x.1 - 2 * π,x.2)

theorem shiftPeriod_unshiftPeriod (x : ℝ × ℂ) :
    shiftPeriod (unshiftPeriod x) = x := by
  exact Prod.ext (sub_add_cancel _ _) rfl

theorem projectLift_unshiftPeriod (x : ℝ × ℂ) :
    projectLift (unshiftPeriod x) = projectLift x := by
  have h := projectLift_shiftPeriod (unshiftPeriod x)
  rw [shiftPeriod_unshiftPeriod] at h
  exact h.symm

def oldTubeLift (b : Bool) : C(Parameters,ℝ × ℂ) :=
  ⟨fun p => unshiftPeriod (continuousLiftedTube b p),
    ((continuous_fst.sub continuous_const).prodMk continuous_snd).comp
      (continuousLiftedTube b).continuous⟩

theorem oldTubeLift_project (b : Bool) (p : Parameters) :
    projectLift (oldTubeLift b p) = toPair (signedTubeParam₀ b p) := by
  change projectLift (unshiftPeriod (continuousLiftedTube b p)) = _
  rw [projectLift_unshiftPeriod,continuousLiftedTube_project]

theorem oldTubeLift_core (b : Bool) (u : Real.Angle) :
    oldTubeLift b (zeroTubeParam u) =
      mirrorLift b (liftedSpan (capsuleEdgeCoordinates.symm u).val) := by
  change unshiftPeriod (continuousLiftedTube b (zeroTubeParam u)) = _
  rw [continuousLiftedTube_core,adjacentSignedCore,adjacentCore]
  cases b <;> exact Prod.ext (add_sub_cancel_right _ _) rfl

private theorem locEdge_mem : (mI,(1 : ℝ)) ∈ spanEdge := by
  have hcap : spanCap 1 = 0 := spanCap_of_abs_eq_one abs_one
  refine mem_spanEdge.mpr ⟨mem_spanDomain.mpr ⟨by norm_num,?_,?_⟩,?_⟩
  · change spanA - spanCap 1 ≤ mI
    rw [hcap]
    unfold spanA mI
    linarith [pi_gt']
  · change mI ≤ spanB + spanCap 1
    rw [hcap]
    unfold spanB mI
    linarith [pi_gt']
  · intro h
    have ht := (mem_spanInner.mp h).1
    norm_num at ht

private theorem locEdge_coordinates :
    capsuleEdgeCoordinates ⟨(mI,1),locEdge_mem⟩ = locθ₀ := by
  have h1 : sW4 < mI := by unfold sW4 mI; linarith [pi_gt']
  have h2 : mI < sW1 := by unfold sW1 mI; linarith [pi_gt']
  have h := tubeChart_zero_arcI h1 h2
  rw [ΘI_mI] at h
  have hsrc : ((mI : Real.Angle),(0 : ℂ)) ∈ tubeChart.source :=
    mem_tubeChart_source (by norm_num [wtR])
  rw [locθ₀_eq,capsuleEdgeCoordinates_apply]
  change (tubeChart.symm (spanMap (mI,1))).1 = (mI : Real.Angle)
  rw [← h,tubeChart.left_inv hsrc]

theorem WI_loc : WI mI = lq :=
  WI_of_ge (by unfold mI; linarith [pi_gt'])

theorem oldTubeLift_loc_core (b : Bool) :
    oldTubeLift b (zeroTubeParam locθ₀) = mirrorLift b (mI,lq) := by
  rw [oldTubeLift_core,← locEdge_coordinates,Homeomorph.symm_apply_apply]
  change mirrorLift b (liftedSpan (mI,1)) = _
  have he : liftedSpan (mI,1) = (mI,lq) := by simp [liftedSpan,WI_loc]
  rw [he]

private theorem signedTube_loc (b : Bool) (w : closedBall (0 : ℂ) 2) :
    toPair (signedTubeParam₀ b (locθ₀,w)) =
      conjH b (locθ₀,lq + (wtr : ℂ) * ((locθ₀.toCircle : ℂ) ^ 2 * (w : ℂ))) := by
  rw [toPair_signedTube,tubeChart_locθ₀]

/-- The entire actual lifted fibre, with its original prescribed phase,
lies in the same unwrapped angle plane as its own core. -/
theorem oldTubeLift_loc (b : Bool) (w : closedBall (0 : ℂ) 2) :
    oldTubeLift b (locθ₀,w) =
      mirrorLift b (mI,lq + (wtr : ℂ) * ((locθ₀.toCircle : ℂ) ^ 2 * (w : ℂ))) := by
  have hcont : Continuous (fun t : unitInterval => (oldTubeLift b (tubeRadial (t,(locθ₀,w)))).1) :=
    continuous_fst.comp ((oldTubeLift b).continuous.comp (continuous_tubeRadial.comp
      (continuous_id.prodMk continuous_const)))
  have ha (t : unitInterval) :
      ((oldTubeLift b (tubeRadial (t,(locθ₀,w)))).1 : Real.Angle) = locθ₀ := by
    change (projectLift (oldTubeLift b (tubeRadial (t,(locθ₀,w))))).1 = _
    rw [oldTubeLift_project]
    let w' := (tubeRadial (t,(locθ₀,w))).2
    change (toPair (signedTubeParam₀ b (locθ₀,w'))).1 = _
    rw [signedTube_loc]
    rfl
  have h := whiteheadAngleCover.const_of_comp hcont (fun t t' => (ha t).trans (ha t').symm) 1 0
  rw [tubeRadial_one,tubeRadial_zero,oldTubeLift_loc_core] at h
  have hproj := (oldTubeLift_project b (locθ₀,w)).trans (signedTube_loc b w)
  have hnormal := congrArg (fun x : Real.Angle × ℂ => x.2) hproj
  apply Prod.ext
  · cases b <;> exact h
  · cases b <;> exact hnormal

private theorem oldCore_project (b : Bool) (p : spanEdge) :
    projectLift (mirrorLift b (liftedSpan p.val)) =
      toPair (signedTubeParam₀ b (zeroTubeParam (capsuleEdgeCoordinates p))) := by
  have h := oldTubeLift_core b (capsuleEdgeCoordinates p)
  rw [Homeomorph.symm_apply_apply] at h
  rw [← h,oldTubeLift_project]

/-- Every original nonzero normal point of this closed lift avoids its own
complete lifted core. This uses the literal injective signed tube chart. -/
theorem oldTubeLift_avoids_ownCore (b : Bool) (p : Parameters) (hp : (p.2 : ℂ) ≠ 0) :
    oldTubeLift b p ∉ mirrorLift b '' (liftedSpan '' spanEdge) := by
  rintro ⟨_,⟨x,hx,rfl⟩,he⟩
  have h := congrArg projectLift he
  have hp' := (oldCore_project b ⟨x,hx⟩).symm.trans (h.trans (oldTubeLift_project b p))
  have hi : Function.Injective toPair := by
    intro a d ha
    have h1 := congrArg (fun x : Real.Angle × ℂ => x.1) ha
    have h2 := congrArg (fun x : Real.Angle × ℂ => x.2) ha
    exact Prod.ext h1 (Subtype.ext h2)
  have e := injective_signedTubeParam₀ b (hi hp')
  exact hp (congrArg (fun z : Parameters => (z.2 : ℂ)) e).symm

end Poincare4D.ActualDesignDatum
