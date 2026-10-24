import CornerStage2Target
import CornerFormula
import ChildCoreBlock

/-! # Stage 2 proofs: the physical corner and its native readout

**Physical.** On `Iic (1/8)` and `Ici (1/8)` the physical curve is affine: the `max` branches of `cornerRadii` are
fixed. Its one-sided velocities are `(-(9/8) a₁, 0)` and `(0, (9/8) a₂)`. Since `UniqueDiffWithinAt` holds for
`Iic` and `Ici`, a two-sided derivative would equal both, which is impossible. The Stage 1 link is
`cornerFormulaTarget_holds` at `t = 1/8`.

**Native.** Let `v`, `j` be the parent vertex and kink. The parent's CP3 LEFT-port disk chart `a = (j, false)` is a
member of the SAME `ieFamily` (the parent chart index through `WIndex`, source `wSrc = blockSrc ∖ spine`).
- For `0 < r < 5/36`, the Stage 1 patch point `p` has `diskPoint a p = physicalCurve r + (center a, 0)`, because a
  left port's `portMap` is the identity. So `diskChart_diskPoint` gives the chart value `blockIn (localInclusion p)`,
  which is the ORIGINAL track.
- The point is off the spine by `track_mem`.
- Hence the ORIGINAL map is `fMap i (physicalCurve r + c)` near `r = 1/8`.
- If it were `MDifferentiableAt`, then `ψ.symm ∘ nativeCurve`, with `ψ = lChartDiffeo (ieFamily T v) i`, would be
  differentiable at `1/8`. It is eventually `physicalCurve + c`, which is not differentiable there: a contradiction. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualC3CornerFormula
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open ManifoldRelativeImmersion (JFour ICoord)
open FiniteKinkPorts (Label center)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ActualThirdCoreTrack (thirdCoreTrack radialSource crossingAngles)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily FIndex fSrc fMap fVal)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)

/-! ### Physical -/

theorem physical_left_eq : EqOn physicalCurve
    (fun r => (((1 - 1/8)/8 + (1 + 1/8) * (1/8 - r)) • ((crossingAngles false).1 : ℂ),
      ((1 - 1/8)/8 + (1 + 1/8) * 0) • ((crossingAngles false).2 : ℂ))) (Iic (1/8)) := by
  intro r hr
  have h1 : max (1/8 - r) 0 = 1/8 - r := max_eq_left (by simp only [mem_Iic] at hr; linarith)
  have h2 : max (r - 1/8) 0 = 0 := max_eq_right (by simp only [mem_Iic] at hr; linarith)
  simp only [physicalCurve, cornerRadii, h1, h2]
  rfl

theorem physical_right_eq : EqOn physicalCurve
    (fun r => (((1 - 1/8)/8 + (1 + 1/8) * 0) • ((crossingAngles false).1 : ℂ),
      ((1 - 1/8)/8 + (1 + 1/8) * (r - 1/8)) • ((crossingAngles false).2 : ℂ))) (Ici (1/8)) := by
  intro r hr
  have h1 : max (1/8 - r) 0 = 0 := max_eq_right (by simp only [mem_Ici] at hr; linarith)
  have h2 : max (r - 1/8) 0 = r - 1/8 := max_eq_left (by simp only [mem_Ici] at hr; linarith)
  simp only [physicalCurve, cornerRadii, h1, h2]
  rfl

theorem physical_left_deriv : HasDerivWithinAt physicalCurve leftVelocity (Iic (1/8)) (1/8) := by
  have hg : HasDerivAt (fun r : ℝ => (1 - 1/8)/8 + (1 + 1/8) * (1/8 - r)) (-(9/8)) (1/8) := by
    have h := (((hasDerivAt_id (1/8 : ℝ)).const_sub (1/8)).const_mul (1 + 1/8)).const_add ((1 - 1/8)/8)
    convert h using 1
    all_goals norm_num
  have hf := (hg.smul_const ((crossingAngles false).1 : ℂ)).prodMk
    (hasDerivAt_const (1/8 : ℝ) (((1 - 1/8)/8 + (1 + 1/8) * 0 : ℝ) • ((crossingAngles false).2 : ℂ)))
  refine hf.hasDerivWithinAt.congr (fun x hx => ?_) ?_
  · exact physical_left_eq hx
  · exact physical_left_eq (show (1/8 : ℝ) ∈ Iic (1/8) from le_refl _)

theorem physical_right_deriv : HasDerivWithinAt physicalCurve rightVelocity (Ici (1/8)) (1/8) := by
  have hg : HasDerivAt (fun r : ℝ => (1 - 1/8)/8 + (1 + 1/8) * (r - 1/8)) (9/8) (1/8) := by
    have h := (((hasDerivAt_id (1/8 : ℝ)).sub_const (1/8)).const_mul (1 + 1/8)).const_add ((1 - 1/8)/8)
    convert h using 1
    all_goals norm_num
  have hf := (hasDerivAt_const (1/8 : ℝ) (((1 - 1/8)/8 + (1 + 1/8) * 0 : ℝ) • ((crossingAngles false).1 : ℂ))).prodMk
    (hg.smul_const ((crossingAngles false).2 : ℂ))
  refine hf.hasDerivWithinAt.congr (fun x hx => ?_) ?_
  · exact physical_right_eq hx
  · exact physical_right_eq (show (1/8 : ℝ) ∈ Ici (1/8) from le_refl _)

theorem leftVelocity_ne_zero : leftVelocity ≠ 0 := by
  intro h
  have h1 := congrArg Prod.fst h
  simp only [leftVelocity, Prod.fst_zero] at h1
  exact smul_ne_zero (by norm_num) (Circle.coe_ne_zero _) h1

theorem rightVelocity_ne_zero : rightVelocity ≠ 0 := by
  intro h
  have h2 := congrArg Prod.snd h
  simp only [rightVelocity, Prod.snd_zero] at h2
  exact smul_ne_zero (by norm_num) (Circle.coe_ne_zero _) h2

theorem velocities_independent (c : ℝ) : leftVelocity ≠ c • rightVelocity := by
  intro h
  have h1 := congrArg Prod.fst h
  simp only [leftVelocity, rightVelocity, Prod.smul_fst, smul_zero] at h1
  exact smul_ne_zero (by norm_num) (Circle.coe_ne_zero _) h1

theorem physical_not_differentiable : ¬ DifferentiableAt ℝ physicalCurve (1/8) := by
  intro hd
  have hl := (uniqueDiffWithinAt_Iic (1/8 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt physical_left_deriv
  have hr := (uniqueDiffWithinAt_Ici (1/8 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt physical_right_deriv
  exact velocities_independent 1 (by rw [one_smul, ← hl, ← hr])

/-- **Stage 2, physical, holds.** -/
theorem physicalCornerTarget_holds : physicalCornerTarget :=
  ⟨physical_left_deriv, physical_right_deriv, leftVelocity_ne_zero, rightVelocity_ne_zero, velocities_independent,
    physical_not_differentiable, fun T w hk r h0 h1 => cornerFormulaTarget_holds T w hk _ r h0 h1⟩

theorem physicalCorner_exact : physicalCornerTarget := physicalCornerExactRaw physicalCornerTarget_holds

/-! ### Native -/

theorem physical_norm_snd {r : ℝ} (h0 : 0 < r) (h5 : r < 5/36) : ‖(physicalCurve r).2‖ < normalRadius := by
  have hc : 0 ≤ (cornerRadii ((1/8 : ℝ), r)).2 := by
    simp only [cornerRadii]; have := le_max_right (r - 1/8) 0; nlinarith
  change ‖(cornerRadii ((1/8 : ℝ), r)).2 • ((crossingAngles false).2 : ℂ)‖ < normalRadius
  rw [norm_real_smul_circle _ _ hc]
  simp only [cornerRadii]
  rcases le_total r (1/8) with hr | hr
  · rw [max_eq_right (by linarith : r - 1/8 ≤ 0)]; norm_num [normalRadius]
  · rw [max_eq_left (by linarith : 0 ≤ r - 1/8)]; norm_num [normalRadius]; linarith

/-- **Stage 2, native, holds.** -/
theorem nativeCornerTarget_holds : nativeCornerTarget := by
  intro T w hk
  letI := ThreeStageSmoothAtlas.lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := ThreeStageSmoothAtlas.lIsManifold (ieFamily T (T.children 1 w).1)
  let v := (T.children 1 w).1
  let a : Label (T.kinkCount 1 v) := ((T.children 1 w).2, false)
  let c : ℂ × ℂ := (center a, 0)
  -- the parent left-port chart reads the ORIGINAL track as `physicalCurve r + c`
  have hread : ∀ r : ℝ, 0 < r → r < 5/36 →
      ∃ hq : physicalCurve r + c ∈ ThreeStageSmoothAtlas.blockSrc (some a),
        ThreeStageSmoothAtlas.gMap T v (some a) ⟨physicalCurve r + c, hq⟩ =
          thirdCoreTrack T w ⟨1/8, by norm_num, by norm_num⟩
            (radialSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) r) := by
    intro r h0 h5
    obtain ⟨p, htr, hre⟩ := cornerFormulaTarget_holds T w hk ⟨1/8, by norm_num, by norm_num⟩ r h0 (by linarith)
    have hdp : ThreeStageSmoothAtlas.diskPoint (T.sign 1 v) a p = physicalCurve r + c := by
      unfold ThreeStageSmoothAtlas.diskPoint
      change ThreeStageSmoothAtlas.portMap (T.sign 1 v) a
          (KinkyPlumbing.closedRealization (T.sign 1 v a.1) (by norm_num : normalRadius ≤ portRadius) p) + c = _
      rw [hre]
      rfl
    have hq : physicalCurve r + c ∈ ThreeStageSmoothAtlas.blockSrc (some a) := by
      refine ⟨?_, ?_⟩
      · rw [← hdp]
        exact (ThreeStageSmoothAtlas.diskPoint_dist (T.sign 1 v) a p).trans_lt (by norm_num [portRadius])
      · change ‖(physicalCurve r).2 + 0‖ < normalRadius
        rw [add_zero]
        exact physical_norm_snd h0 h5
    refine ⟨hq, ?_⟩
    have key : ∀ q : ThreeStageSmoothAtlas.diskSource a, (q : Ambient) = ThreeStageSmoothAtlas.diskPoint (T.sign 1 v) a p →
        ThreeStageSmoothAtlas.diskChart (T.sign 1 v) a q = FiniteKinkPlumbing.localInclusion (T.sign 1 v) a.1 p := by
      rintro ⟨q, hq'⟩ hqp
      change q = _ at hqp
      subst hqp
      exact ThreeStageSmoothAtlas.diskChart_diskPoint (T.sign 1 v) a p hq'
    change blockIn T 1 v (ThreeStageSmoothAtlas.diskChart (T.sign 1 v) a ⟨physicalCurve r + c, hq⟩) = _
    rw [key ⟨physicalCurve r + c, hq⟩ hdp.symm, htr]
  -- the corner point is in the parent chart source, off the spine
  have hw : ∀ r : ℝ, 0 < r → r < 5/36 → physicalCurve r + c ∈ ThreeStageSmoothAtlas.wSrc T v (some a) := by
    intro r h0 h5
    obtain ⟨hq, he⟩ := hread r h0 h5
    refine ⟨⟨physicalCurve r + c, hq⟩, ?_, rfl⟩
    change ThreeStageSmoothAtlas.gMap T v (some a) ⟨physicalCurve r + c, hq⟩ ∉ ThreeStageMeridian.lowSpine T
    rw [he]
    exact (ActualTruncatedThirdCoreIncidence.track_mem T w _ _ (by norm_num)).2
  let i : FIndex T v :=
    Sum.inl (Sum.inl (Sum.inl (Sum.inl ⟨some a, ⟨_, hw (1/8) (by norm_num) (by norm_num)⟩⟩)))
  have hnear : ∀ᶠ r in 𝓝 (1/8 : ℝ), r ∈ Ioo (0 : ℝ) (5/36) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hev : ∀ᶠ r in 𝓝 (1/8 : ℝ), ∃ h : physicalCurve r + c ∈ fSrc T v i,
      nativeCurve T w r = fMap T v i ⟨physicalCurve r + c, h⟩ := by
    filter_upwards [hnear] with r hr
    refine ⟨hw r hr.1 hr.2, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change thirdCoreTrack T w ⟨1/8, by norm_num, by norm_num⟩ _ =
      ThreeStageSmoothAtlas.gMap T v (some a) ⟨physicalCurve r + c, _⟩
    obtain ⟨hq, he⟩ := hread r hr.1 hr.2
    exact he.symm
  refine ⟨i, c, hev, ?_⟩
  -- native non-differentiability through the SAME chart
  intro hd
  let ψ := ThreeStageSmoothAtlas.lChartDiffeo (ieFamily T v) i
  have hsrc : ψ.source = fSrc T v i := ThreeStageSmoothAtlas.lChartDiffeo_source (ieFamily T v) i
  have hψ : ∀ q (hq : q ∈ fSrc T v i), ψ.toPartialEquiv q = fMap T v i ⟨q, hq⟩ :=
    fun q hq => ThreeStageSmoothAtlas.lChartDiffeo_apply (ieFamily T v) i q hq
  have h0 : physicalCurve (1/8) + c ∈ ψ.source := by rw [hsrc]; exact hw (1/8) (by norm_num) (by norm_num)
  have hbase : nativeCurve T w (1/8) = ψ.toPartialEquiv (physicalCurve (1/8) + c) := by
    obtain ⟨h, he⟩ := hev.self_of_nhds
    rw [he, hψ]
  have hsymm : MDifferentiableAt JFour ICoord ψ.symm.toPartialEquiv (nativeCurve T w (1/8)) := by
    rw [hbase]
    exact ψ.symm.mdifferentiableAt (by simp) (ψ.map_source h0)
  have hcomp := hsymm.comp (1/8 : ℝ) hd
  have heq : (ψ.symm.toPartialEquiv ∘ nativeCurve T w) =ᶠ[𝓝 (1/8 : ℝ)] (fun r => physicalCurve r + c) := by
    filter_upwards [hev] with r ⟨h, he⟩
    change ψ.symm.toPartialEquiv (nativeCurve T w r) = physicalCurve r + c
    rw [he, ← hψ _ h]
    exact ψ.left_inv (by rw [hsrc]; exact h)
  have hdiff : DifferentiableAt ℝ (fun r => physicalCurve r + c) (1/8) :=
    mdifferentiableAt_iff_differentiableAt.mp (hcomp.congr_of_eventuallyEq heq.symm)
  have hphys : DifferentiableAt ℝ physicalCurve (1/8) := by
    have := hdiff.sub_const c
    simpa using this
  exact physical_not_differentiable hphys

theorem nativeCorner_exact : nativeCornerTarget := nativeCornerExactRaw nativeCornerTarget_holds

end Poincare4D.ActualC3CornerFormula
#print axioms Poincare4D.ActualC3CornerFormula.physicalCornerTarget_holds
#print axioms Poincare4D.ActualC3CornerFormula.nativeCornerTarget_holds
