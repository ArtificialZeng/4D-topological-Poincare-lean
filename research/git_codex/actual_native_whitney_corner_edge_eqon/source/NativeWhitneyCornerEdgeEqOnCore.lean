import NativeWhitneyCornerEdgeEqOnLiteral

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyCornerEdgeEqOn
open WholeWhitneyCollar PrescribedLocalCornerPatch
open ManifoldRelativeImmersion (JFour)
open ActualNativeWhitneyLensSeamCoordinates
open ActualNativeWhitneySmoothInwardGerm (nativeStripCoords)
open ActualNativeWhitneyCollarPaste

private theorem square_eq_ball (ε : ℝ) :
    openSquare (ε/2) = ball (0 : ℝ) ε ×ˢ ball (0 : ℝ) ε := by
  ext z
  have hTwo : 2 * (ε/2) = ε := by ring
  have hNegTwo : -2 * (ε/2) = -ε := by ring
  change (z.1 ∈ Ioo (-2*(ε/2)) (2*(ε/2)) ∧
    z.2 ∈ Ioo (-2*(ε/2)) (2*(ε/2))) ↔
    dist z.1 0 < ε ∧ dist z.2 0 < ε
  simp only [hTwo,hNegTwo,mem_Ioo,Real.dist_eq,sub_zero,abs_lt]

private theorem physical_corner_agreement (rev : Bool) {ε : ℝ} (hε : ε ≤ 1/8)
    {z : Plane} (hz : z ∈ openSquare (ε/2)) :
    seamCornerHomeo rev z = seamCornerSource rev z := by
  have h : ε/2 ≤ (1:ℝ)/8 := by linarith
  cases rev
  · exact sourceCornerHomeoZero_eq h hz
  · exact sourceCornerHomeoOne_eq h hz

private theorem native_corner_image (rev : Bool) {ε : ℝ} (hε : ε ≤ 1/8) :
    nativeCornerPatch rev ε =
      seamCornerSource rev '' (ball (0 : ℝ) ε ×ˢ ball (0 : ℝ) ε) := by
  change seamCornerHomeo rev '' openSquare (ε/2) =
    seamCornerSource rev '' (ball (0 : ℝ) ε ×ˢ ball (0 : ℝ) ε)
  rw [←square_eq_ball]
  exact image_eq_of_agree _ _ _ (fun _ hz => physical_corner_agreement rev hε hz)

private theorem physical_corner_time (rev diskSide : Bool) {ε : ℝ} (hε : ε ≤ 1/8)
    {z p : Plane} (hz : z ∈ openSquare (ε/2))
    (h : seamCornerHomeo rev z = seamEdgeChart diskSide p) :
    seamTime rev p.1 = z.1 + z.2 := by
  rw [physical_corner_agreement rev hε hz] at h
  have hf : (seamEdgeChart diskSide p).1 = p.1 := by cases diskSide <;> rfl
  have ht := congrArg Prod.fst h
  rw [hf] at ht
  cases rev
  · change z.1 + z.2 = p.1 at ht
    exact ht.symm
  · change 1 - z.1 - z.2 = p.1 at ht
    change 1 - p.1 = z.1 + z.2
    linarith

theorem nativeWhitneyCornerEdgeEqOnTarget_holds : nativeWhitneyCornerEdgeEqOnTarget := by
  intro rev diskSide η δ _ hη _ _
  have hSeam := (nativeWhitneyLensSeamCoordinatesTarget_holds.2 rev).2.2.2 diskSide η hη
  have hOverlap (p : Plane) (hp : p ∈ nativeEdgeStrip η δ)
      (hc : seamEdgeChart diskSide p ∈ nativeCornerPatch rev η) :
      seamTime rev p.1 ∈ Ioo (η/2) (2*η) ∧ 0 < seamScale rev p.1 ∧
      p ∈ seamRoom rev diskSide η ∧
      (seamCornerHomeo rev).symm (seamEdgeChart diskSide p) =
        nativeStripCoords diskSide (seamToStrip rev p) := by
    obtain ⟨z,hz,hzp⟩ := hc
    have ht := physical_corner_time rev diskSide hη hz hzp
    have hu : seamTime rev p.1 < 2*η := by
      rw [ht]
      linarith [hz.1.2,hz.2.2]
    have hl : η/2 < seamTime rev p.1 := by
      cases rev
      · exact hp.1.1
      · change η/2 < 1 - p.1
        linarith [hp.1.2]
    have hs : 0 < seamScale rev p.1 := by
      unfold seamScale
      linarith
    have hRoom : p ∈ seamRoom rev diskSide η := by
      apply (hSeam.2.1 p).mpr
      refine ⟨hs,?_⟩
      rw [←native_corner_image rev hη]
      exact ⟨z,hz,hzp⟩
    exact ⟨⟨hl,hu⟩,hs,hRoom,hSeam.2.2.2.1 p hRoom⟩
  refine ⟨hOverlap,?_⟩
  intro X H P hAgree q hq
  obtain ⟨p,hp,hpq⟩ := hq.2
  have hc : seamEdgeChart diskSide p ∈ nativeCornerPatch rev η := by
    rw [hpq]
    exact hq.1
  obtain ⟨ht,_,hRoom,hRead⟩ := hOverlap p hp hc
  rw [←hpq]
  change H ((seamCornerHomeo rev).symm (seamEdgeChart diskSide p)) =
    P (seamEdgeChart diskSide (seamEdgeChart diskSide p))
  rw [hRead, (nativeWhitneyLensSeamCoordinatesTarget_holds.1 diskSide).2.1 p]
  exact (hAgree p hp ht hRoom).symm

private theorem corner_chart_smooth (rev : Bool) {ε : ℝ} (hε : ε ≤ 1/8)
    (W : Set Plane) (hW : W = ball (0 : ℝ) ε ×ˢ ball (0 : ℝ) ε) :
    ContDiffOn ℝ ∞ (seamCornerHomeo rev : Plane → Plane) W ∧
      ContDiffOn ℝ ∞ ((seamCornerHomeo rev).symm : Plane → Plane)
        (seamCornerHomeo rev '' W) := by
  rw [hW, ←square_eq_ball]
  have h : ε/2 ≤ (1:ℝ)/8 := by linarith
  cases rev
  · exact zero_source_smooth h
  · exact one_source_smooth h

private def edgeHomeo (diskSide : Bool) : Plane ≃ₜ Plane :=
  let h := nativeWhitneyLensSeamCoordinatesTarget_holds.1 diskSide
  { toFun := seamEdgeChart diskSide
    invFun := seamEdgeChart diskSide
    left_inv := h.2.1
    right_inv := h.2.1
    continuous_toFun := h.1.continuous
    continuous_invFun := h.1.continuous }

private theorem compact_axis_open_rectangle {a b : ℝ} (hab : a ≤ b) {U : Set Plane}
    (hU : IsOpen U) (hAxis : ∀ t ∈ Icc a b, (t,0) ∈ U) :
    ∃ l u r : ℝ, l < a ∧ b < u ∧ 0 < r ∧ Ioo l u ×ˢ Ioo (-r) r ⊆ U := by
  let K : Set Plane := (fun t : ℝ => (t,0)) '' Icc a b
  have hK : IsCompact K := isCompact_Icc.image (continuous_id.prodMk continuous_const)
  have hKU : K ⊆ U := by
    rintro p ⟨t,ht,rfl⟩
    exact hAxis t ht
  obtain ⟨r,hr,hThick⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨a-r,b+r,r,by linarith,by linarith,hr,?_⟩
  intro p hp
  apply hThick
  have hNear (v : ℝ) (hv : v ∈ Icc a b) (hDist : |p.1-v| ≤ r) :
      p ∈ Metric.cthickening r K := by
    apply Metric.mem_cthickening_of_dist_le p (v,0) r K ⟨v,hv,rfl⟩
    rw [Prod.dist_eq]
    exact max_le_iff.mpr ⟨by simpa only [Real.dist_eq] using hDist,
      by simpa only [Real.dist_eq,sub_zero] using (abs_lt.mpr hp.2).le⟩
  rcases lt_or_ge p.1 a with hLeft | hLeft
  · apply hNear a ⟨le_rfl,hab⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hLeft.le)]
    linarith [hp.1.1]
  rcases le_or_gt p.1 b with hRight | hRight
  · exact hNear p.1 ⟨hLeft,hRight⟩ (by simpa using hr.le)
  · apply hNear b ⟨hab,le_rfl⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hRight.le)]
    linarith [hp.1.2]

private theorem seam_time_involutive (rev : Bool) (t : ℝ) :
    seamTime rev (seamTime rev t) = t := by
  cases rev <;> simp [seamTime]

theorem nativeWhitneyCornerEdgePullbackTarget_holds : nativeWhitneyCornerEdgePullbackTarget := by
  intro X _ _ _ _ rev diskSide ε H A a b hε hεs hab W hs hr hA hTime U P
  let e := seamCornerHomeo rev
  let f := edgeHomeo diskSide
  have hW : IsOpen W := isOpen_ball.prod isOpen_ball
  have hS := nativeWhitneyLensSeamCoordinatesTarget_holds.2 rev
  have hSeam := hS.2.2.2 diskSide ε hεs
  have hU : IsOpen U := hSeam.1
  have hsE := corner_chart_smooth rev hεs W rfl
  have hC := immersion_pullback_homeo e W hW hsE.1 hsE.2 H hs (fun p hp => (hr p hp).1)
  have hSEdge := (nativeWhitneyLensSeamCoordinatesTarget_holds.1 diskSide).1
  have hP := immersion_pullback_homeo f (e '' W) (e.isOpenMap _ hW)
    hSEdge.contDiffOn hSEdge.contDiffOn (H ∘ e.symm) hC.1 hC.2
  have hAxis (t : ℝ) (ht : t ∈ Icc a b) : (t,0) ∈ U := by
    obtain ⟨hlo,hhi⟩ := hTime t ht
    change 0 < seamScale rev t ∧ nativeStripCoords diskSide (seamToStrip rev (t,0)) ∈ W
    have htBall : seamTime rev t ∈ ball (0 : ℝ) ε := by
      simpa [mem_ball,Real.dist_eq,abs_of_nonneg hlo.le] using hhi
    have h0Ball : (0 : ℝ) ∈ ball 0 ε := mem_ball_self hε
    refine ⟨by unfold seamScale; linarith,?_⟩
    rw [hS.2.1 t]
    cases diskSide
    · simpa [nativeStripCoords] using (show (seamTime rev t,0) ∈ W from ⟨htBall,h0Ball⟩)
    · simpa [nativeStripCoords] using (show (0,seamTime rev t) ∈ W from ⟨h0Ball,htBall⟩)
  have hTarget (p : Plane) (hp : p ∈ U) : seamEdgeChart diskSide p ∈ e '' W := by
    refine ⟨nativeStripCoords diskSide (seamToStrip rev p),hp.2,?_⟩
    rw [←hSeam.2.2.2.1 p hp]
    exact e.apply_symm_apply _
  have hSub : U ⊆ f '' (e '' W) := by
    intro p hp
    exact ⟨seamEdgeChart diskSide p,hTarget p hp,
      (nativeWhitneyLensSeamCoordinatesTarget_holds.1 diskSide).2.1 p⟩
  have hIn (p : Plane) (hp : p ∈ U) :
      e.symm (seamEdgeChart diskSide p) ∈ W := by
    obtain ⟨z,hz,hEq⟩ := hTarget p hp
    rw [←hEq,e.symm_apply_apply]
    exact hz
  refine ⟨hU,compact_axis_open_rectangle hab hU hAxis,hP.1.mono hSub,?_,?_⟩
  · intro p hp
    exact ⟨hP.2 p (hSub hp),(hr _ (hIn p hp)).2⟩
  · intro t ht
    have hRead := hSeam.2.2.2.2 t ht
    have hw := hIn (t,0) ht
    change (seamCornerHomeo rev).symm (seamEdgeChart diskSide (t,0)) ∈ W at hw
    rw [hRead] at hw
    have hLocal : seamTime rev t ∈ Ioo (-ε) ε := by
      cases diskSide
      · exact abs_lt.mp (by simpa [mem_ball,Real.dist_eq] using hw.1)
      · exact abs_lt.mp (by simpa [mem_ball,Real.dist_eq] using hw.2)
    change H ((seamCornerHomeo rev).symm (seamEdgeChart diskSide (t,0))) = A t
    rw [hRead, hA _ hLocal, seam_time_involutive]

end Poincare4D.ActualNativeWhitneyCornerEdgeEqOn
#print axioms Poincare4D.ActualNativeWhitneyCornerEdgeEqOn.nativeWhitneyCornerEdgeEqOnTarget_holds
#print axioms Poincare4D.ActualNativeWhitneyCornerEdgeEqOn.nativeWhitneyCornerEdgePullbackTarget_holds
