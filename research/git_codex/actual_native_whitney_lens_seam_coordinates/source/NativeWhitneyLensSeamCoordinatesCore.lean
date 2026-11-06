import NativeWhitneyLensSeamCoordinatesLiteral

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyLensSeamCoordinates
open WholeWhitneyCollar
open ActualNativeWhitneySmoothInwardGerm (nativeStripCoords)
open PrescribedLocalCornerPatch (openSquare)

private theorem time_involutive (rev : Bool) (t : ℝ) :
    seamTime rev (seamTime rev t) = t := by
  cases rev <;> simp [seamTime]

private theorem time_smooth (rev : Bool) : ContDiff ℝ ∞ (seamTime rev) := by
  cases rev
  · exact contDiff_id
  · exact contDiff_const.sub contDiff_id

private theorem source_open (rev : Bool) : IsOpen {p : Plane | 0 < seamScale rev p.1} :=
  isOpen_lt continuous_const (continuous_const.sub ((time_smooth rev).continuous.comp continuous_fst))

private theorem to_strip_smooth (rev : Bool) :
    ContDiffOn ℝ ∞ (seamToStrip rev) {p : Plane | 0 < seamScale rev p.1} := by
  have ht : ContDiff ℝ ∞ (fun p : Plane => seamTime rev p.1) :=
    (time_smooth rev).comp contDiff_fst
  have hs : ContDiff ℝ ∞ (fun p : Plane => seamScale rev p.1) := contDiff_const.sub ht
  exact ht.contDiffOn.prodMk
    (contDiff_snd.contDiffOn.div hs.contDiffOn (fun _ hp => ne_of_gt hp))

private theorem from_strip_smooth (rev : Bool) : ContDiff ℝ ∞ (seamFromStrip rev) :=
  ((time_smooth rev).comp contDiff_fst).prodMk
    ((contDiff_const.sub contDiff_fst).mul contDiff_snd)

private theorem strip_coords_smooth (diskSide : Bool) : ContDiff ℝ ∞ (nativeStripCoords diskSide) := by
  cases diskSide
  · exact (contDiff_fst.sub contDiff_snd).prodMk contDiff_snd
  · exact contDiff_snd.prodMk (contDiff_fst.sub contDiff_snd)

private theorem strip_coords_sum (diskSide : Bool) (p : Plane) :
    (nativeStripCoords diskSide p).1 + (nativeStripCoords diskSide p).2 = p.1 := by
  cases diskSide <;> simp only [nativeStripCoords, Bool.false_eq_true, ite_false, ite_true] <;> ring

private theorem corner_source_read (rev : Bool) (z : Plane) :
    seamCornerSource rev z = (seamTime rev (z.1 + z.2), z.2 * (1 - (z.1 + z.2))) := by
  cases rev <;> apply Prod.ext <;>
    simp only [seamCornerSource, cornerSourceOne, cornerSourceZero, seamTime,
      Bool.false_eq_true, ite_false, ite_true] <;> ring

private theorem corner_source_injective_at (rev : Bool) (z w : Plane)
    (h : seamCornerSource rev z = seamCornerSource rev w)
    (hscale : 0 < 1 - (w.1 + w.2)) : z = w := by
  rw [corner_source_read, corner_source_read] at h
  have hsum : z.1 + z.2 = w.1 + w.2 := by
    simpa only [time_involutive] using
      congrArg (fun a : Plane => seamTime rev a.1) h
  have hmul : z.2 * (1 - (z.1 + z.2)) = w.2 * (1 - (w.1 + w.2)) :=
    congrArg Prod.snd h
  rw [hsum] at hmul
  have h2 : z.2 = w.2 := mul_right_cancel₀ (ne_of_gt hscale) hmul
  exact Prod.ext (by linarith) h2

private theorem actual_corner_source (rev diskSide : Bool) (p : Plane)
    (h : 0 < seamScale rev p.1) :
    seamCornerSource rev (nativeStripCoords diskSide (seamToStrip rev p)) =
      seamEdgeChart diskSide p := by
  rw [corner_source_read, strip_coords_sum]
  have hfirst : seamTime rev (seamToStrip rev p).1 = p.1 := time_involutive rev p.1
  have hmul : (seamTime rev p.1) * seamScale rev p.1 = p.1 * (1 - p.1) := by
    cases rev
    · rfl
    · simp [seamScale, seamTime, mul_comm]
  cases diskSide
  · apply Prod.ext
    · exact hfirst
    · change (p.2 / seamScale rev p.1) * seamScale rev p.1 = p.2
      exact div_mul_cancel₀ _ (ne_of_gt h)
  · apply Prod.ext
    · exact hfirst
    · change (seamTime rev p.1 - p.2 / seamScale rev p.1) * seamScale rev p.1 =
        p.1 * (1 - p.1) - p.2
      rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt h), hmul]

private theorem corner_homeo_agrees (rev : Bool) {ε : ℝ} (hε : ε ≤ 1/8)
    {z : Plane} (hz : z ∈ ball (0 : ℝ) ε ×ˢ ball (0 : ℝ) ε) :
    seamCornerHomeo rev z = seamCornerSource rev z := by
  have h1 : |z.1| < ε := by simpa [mem_ball, Real.dist_eq] using hz.1
  have h2 : |z.2| < ε := by simpa [mem_ball, Real.dist_eq] using hz.2
  have hpos : 0 < ε := (abs_nonneg _).trans_lt h1
  have hz' : z ∈ openSquare ε := by
    change z.1 ∈ Ioo (-2*ε) (2*ε) ∧ z.2 ∈ Ioo (-2*ε) (2*ε)
    rcases abs_lt.mp h1 with ⟨h1a,h1b⟩
    rcases abs_lt.mp h2 with ⟨h2a,h2b⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  cases rev
  · exact sourceCornerHomeoZero_eq hε hz'
  · exact sourceCornerHomeoOne_eq hε hz'

private def seamDiffeomorph (rev : Bool) :
    PartialDiffeomorph planeModel planeModel Plane Plane ∞ where
  toPartialEquiv := {
    toFun := seamToStrip rev
    invFun := seamFromStrip rev
    source := {p | 0 < seamScale rev p.1}
    target := {q | q.1 < 1}
    map_source' := by
      intro p hp
      change seamTime rev p.1 < 1
      exact sub_pos.mp hp
    map_target' := by
      intro q hq
      change 0 < seamScale rev (seamTime rev q.1)
      rw [seamScale, time_involutive]
      exact sub_pos.mpr hq
    left_inv' := by
      intro p hp
      apply Prod.ext
      · exact time_involutive rev p.1
      · change seamScale rev p.1 * (p.2 / seamScale rev p.1) = p.2
        rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hp)]
    right_inv' := by
      intro q hq
      apply Prod.ext
      · exact time_involutive rev q.1
      · change ((1 - q.1) * q.2) / seamScale rev (seamTime rev q.1) = q.2
        rw [seamScale, time_involutive, mul_comm, mul_div_cancel_right₀ _ (sub_pos.mpr hq).ne']
  }
  open_source := source_open rev
  open_target := isOpen_lt continuous_fst continuous_const
  contMDiffOn_toFun := (to_strip_smooth rev).contMDiffOn
  contMDiffOn_invFun := (from_strip_smooth rev).contMDiff.contMDiffOn

theorem nativeWhitneyLensSeamCoordinatesTarget_holds :
    nativeWhitneyLensSeamCoordinatesTarget := by
  constructor
  · intro diskSide
    cases diskSide
    · exact ⟨contDiff_id, fun _ => rfl, fun _ => rfl⟩
    · have hs : ContDiff ℝ ∞ (seamEdgeChart true) :=
        contDiff_fst.prodMk ((contDiff_fst.mul (contDiff_const.sub contDiff_fst)).sub contDiff_snd)
      refine ⟨hs, ?_, ?_⟩
      · intro p
        exact Prod.ext rfl (sub_sub_cancel _ _)
      · intro t
        exact Prod.ext rfl (sub_zero _)
  · intro rev
    have hAxis : ∀ t, seamToStrip rev (t,0) = (seamTime rev t,0) := by
      intro t
      exact Prod.ext rfl (zero_div _)
    refine ⟨⟨seamDiffeomorph rev,rfl,rfl,rfl,rfl⟩,hAxis,?_,?_⟩
    · intro t ht
      exact ⟨by simpa only [seamToStrip, id_eq, one_div] using
        (hasDerivAt_id (0 : ℝ)).div_const (seamScale rev t), inv_pos.mpr ht⟩
    · intro diskSide ε hε W U
      have hOn : ContinuousOn (fun p : Plane =>
          nativeStripCoords diskSide (seamToStrip rev p))
          {p | 0 < seamScale rev p.1} :=
        (strip_coords_smooth diskSide).continuous.comp_continuousOn (to_strip_smooth rev).continuousOn
      have hOpen : IsOpen U := hOn.isOpen_inter_preimage (source_open rev) (isOpen_ball.prod isOpen_ball)
      have hSource (p : Plane) (hp : p ∈ U) :=
        actual_corner_source rev diskSide p hp.1
      have hRead (p : Plane) (hp : p ∈ U) :
          (seamCornerHomeo rev).symm (seamEdgeChart diskSide p) =
            nativeStripCoords diskSide (seamToStrip rev p) := by
        rw [←hSource p hp, ←corner_homeo_agrees rev hε hp.2, Homeomorph.symm_apply_apply]
      refine ⟨hOpen, ?_, hSource, hRead, ?_⟩
      · intro p
        constructor
        · intro hp
          exact ⟨hp.1, ⟨_,hp.2,hSource p hp⟩⟩
        · rintro ⟨hp,z,hz,he⟩
          let w := nativeStripCoords diskSide (seamToStrip rev p)
          have hPos : 0 < 1 - (w.1 + w.2) := by
            dsimp only [w]
            rw [strip_coords_sum]
            exact hp
          have hzw : z = w := corner_source_injective_at rev z w
            (he.trans (actual_corner_source rev diskSide p hp).symm) hPos
          refine ⟨hp, ?_⟩
          change w ∈ W
          rwa [←hzw]
      · intro t ht
        rw [hRead (t,0) ht, hAxis t]
        cases diskSide <;> simp [nativeStripCoords]

/-- Literal equality of the two reads of the original ambient corner map. -/
theorem native_corner_read_on_seam {X : Type} (H : Plane → X)
    (rev diskSide : Bool) {ε : ℝ} (hε : ε ≤ 1/8) {p : Plane}
    (hp : p ∈ seamRoom rev diskSide ε) :
    (H ∘ (seamCornerHomeo rev).symm) (seamEdgeChart diskSide p) =
      H (nativeStripCoords diskSide (seamToStrip rev p)) := by
  have h := (((nativeWhitneyLensSeamCoordinatesTarget_holds.2 rev).2.2.2
    diskSide ε hε).2.2.2.1 p hp)
  exact congrArg H h

/-- Positive rescaling of the actual transverse derivative of the same read. -/
theorem native_seam_inward_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : Plane → E) (rev : Bool) (t : ℝ) (hscale : 0 < seamScale rev t)
    (v : E) (hv : v ≠ 0)
    (hN : HasDerivAt (fun σ => N (seamTime rev t,σ)) v 0) :
    HasDerivAt (fun s => N (seamToStrip rev (t,s))) ((seamScale rev t)⁻¹ • v) 0 ∧
      (seamScale rev t)⁻¹ • v ≠ 0 := by
  obtain ⟨hσ,hpos⟩ := (nativeWhitneyLensSeamCoordinatesTarget_holds.2 rev).2.2.1 t hscale
  have hN' : HasDerivAt (fun σ => N (seamTime rev t,σ)) v
      ((seamToStrip rev (t,0)).2) := by
    simpa only [seamToStrip, zero_div] using hN
  have hComp := hN'.scomp (0 : ℝ) hσ
  exact ⟨by simpa only [Function.comp_def, seamToStrip] using hComp,
    smul_ne_zero hpos.ne' hv⟩

end Poincare4D.ActualNativeWhitneyLensSeamCoordinates
#print axioms Poincare4D.ActualNativeWhitneyLensSeamCoordinates.nativeWhitneyLensSeamCoordinatesTarget_holds
#print axioms Poincare4D.ActualNativeWhitneyLensSeamCoordinates.native_corner_read_on_seam
#print axioms Poincare4D.ActualNativeWhitneyLensSeamCoordinates.native_seam_inward_derivative
