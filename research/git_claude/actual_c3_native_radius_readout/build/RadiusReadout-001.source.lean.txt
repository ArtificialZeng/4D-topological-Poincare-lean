import RadiusReadoutTarget
import CornerFormula

/-! # CL-RESUME-C3-NATIVE-RADIUS-READOUT: the proof

The chart is the parent's ORIGINAL CP3 LEFT-port disk chart `a = (j, false)` (`v`, `j` the parent vertex and kink),
taken as ONE member `i` of the SAME `ieFamily` through `WIndex`. Its source is `wSrc = blockSrc ∖ lowSpine`. The
translation is ONE `c = (center a, 0)`. The argument is the `t = 1/8` readout of `CornerStage2` (`d0f565b1d`), now over
the whole rectangle:
- **Stage 1.** For `(t, r)` in the rectangle, the immutable supplier `cornerFormulaTarget_holds` (`7dddb35fb`) gives
  the ORIGINAL patch point `p`, with `closedRealization p = physical (t, r)`.
- **Port bounds.** `diskPoint a p = physical (t, r) + c`, because a left port's `portMap` is the identity. The first
  coordinate is within `portRadius` of the centre (`diskPoint_dist`). The second is `< normalRadius`: this is the
  rectangle bound `(1+t)(r-1/8) < t/8`.
- **Chart value.** `diskChart_diskPoint` gives `blockIn T 1 v (localInclusion p)`, which is the ORIGINAL track. It is
  off the spine by `track_mem`.
- **The map.** `truncC3Map_inr` (rfl) identifies the SAME original `truncC3Map` with that track.

All time and subtype bounds come from the rectangle: `1/16 < t < 3/16` gives `t ∈ I`, `t ≤ t₁`, `t < 1`, and
`31/256 < r < 33/256` gives `0 < r < 1/4`. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualC3NativeRadiusReadout
open Set Metric Function Filter Topology unitInterval
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ActualThirdCoreTrack (thirdCoreTrack radialSource crossingAngles)
open ThreeStageSmoothAtlas.Incoming (FIndex fSrc fMap fVal)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ActualC3CornerFormula (cornerRadii)

theorem isOpen_readoutRect : IsOpen readoutRect := isOpen_Ioo.prod isOpen_Ioo

theorem center_mem_readoutRect : ((1/8 : ℝ), (1/8 : ℝ)) ∈ readoutRect :=
  ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- **The actual port bound**: the normal coordinate stays below `normalRadius` on the rectangle. -/
theorem physical_norm_snd {x : ℝ × ℝ} (hx : x ∈ readoutRect) : ‖(physical x).2‖ < normalRadius := by
  obtain ⟨⟨ht0, ht1⟩, ⟨hr0, hr1⟩⟩ := hx
  have hm := le_max_right (x.2 - 1/8) 0
  have hc : 0 ≤ (cornerRadii x).2 := by simp only [cornerRadii]; nlinarith
  change ‖(cornerRadii x).2 • ((crossingAngles false).2 : ℂ)‖ < normalRadius
  rw [ActualC3CornerFormula.norm_real_smul_circle _ _ hc]
  simp only [cornerRadii]
  rcases le_total x.2 (1/8) with hr | hr
  · rw [max_eq_right (by linarith : x.2 - 1/8 ≤ 0)]; norm_num [normalRadius]; linarith
  · rw [max_eq_left (by linarith : 0 ≤ x.2 - 1/8)]
    norm_num [normalRadius]
    nlinarith [mul_nonneg (sub_nonneg.2 ht1.le) (sub_nonneg.2 hr)]

/-- The parent left-port chart reads the ORIGINAL track at every point of the rectangle. -/
theorem chart_reads_track (T : LevelTree) (w : Vertex T 2) (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = false)
    {x : ℝ × ℝ} (hx : x ∈ readoutRect) (h0 : x.1 ∈ I) :
    ∃ hq : physical x + (center (((T.children 1 w).2, false) : Label (T.kinkCount 1 (T.children 1 w).1)), 0) ∈
        ThreeStageSmoothAtlas.blockSrc (some ((T.children 1 w).2, false)),
      ThreeStageSmoothAtlas.gMap T (T.children 1 w).1 (some ((T.children 1 w).2, false)) ⟨_, hq⟩ =
        thirdCoreTrack T w ⟨x.1, h0⟩
          (radialSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) x.2) := by
  let v := (T.children 1 w).1
  let a : Label (T.kinkCount 1 v) := ((T.children 1 w).2, false)
  let c : ℂ × ℂ := (center a, 0)
  obtain ⟨⟨_, _⟩, ⟨hr0, hr1⟩⟩ := hx
  obtain ⟨p, htr, hre⟩ := ActualC3CornerFormula.cornerFormulaTarget_holds T w hk ⟨x.1, h0⟩ x.2
    (by linarith) (by linarith)
  have hdp : ThreeStageSmoothAtlas.diskPoint (T.sign 1 v) a p = physical x + c := by
    unfold ThreeStageSmoothAtlas.diskPoint
    change ThreeStageSmoothAtlas.portMap (T.sign 1 v) a
        (KinkyPlumbing.closedRealization (T.sign 1 v a.1) (by norm_num : normalRadius ≤ portRadius) p) + c = _
    rw [hre]
    rfl
  have hq : physical x + c ∈ ThreeStageSmoothAtlas.blockSrc (some a) := by
    refine ⟨?_, ?_⟩
    · rw [← hdp]
      exact (ThreeStageSmoothAtlas.diskPoint_dist (T.sign 1 v) a p).trans_lt (by norm_num [portRadius])
    · change ‖(physical x).2 + 0‖ < normalRadius
      rw [add_zero]
      exact physical_norm_snd ⟨⟨by assumption, by assumption⟩, ⟨hr0, hr1⟩⟩
  refine ⟨hq, ?_⟩
  have key : ∀ q : ThreeStageSmoothAtlas.diskSource a, (q : Ambient) = ThreeStageSmoothAtlas.diskPoint (T.sign 1 v) a p →
      ThreeStageSmoothAtlas.diskChart (T.sign 1 v) a q = FiniteKinkPlumbing.localInclusion (T.sign 1 v) a.1 p := by
    rintro ⟨q, hq'⟩ hqp
    change q = _ at hqp
    subst hqp
    exact ThreeStageSmoothAtlas.diskChart_diskPoint (T.sign 1 v) a p hq'
  change blockIn T 1 v (ThreeStageSmoothAtlas.diskChart (T.sign 1 v) a ⟨physical x + c, hq⟩) = _
  rw [key ⟨physical x + c, hq⟩ hdp.symm, htr]

theorem rect_time_mem {x : ℝ × ℝ} (hx : x ∈ readoutRect) : x.1 ∈ I :=
  ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩

/-- The chart source point is off the spine: it lies in `wSrc`. -/
theorem mem_wSrc (T : LevelTree) (w : Vertex T 2) (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = false)
    {x : ℝ × ℝ} (hx : x ∈ readoutRect) :
    physical x + (center (((T.children 1 w).2, false) : Label (T.kinkCount 1 (T.children 1 w).1)), 0) ∈
      ThreeStageSmoothAtlas.wSrc T (T.children 1 w).1 (some ((T.children 1 w).2, false)) := by
  obtain ⟨hq, he⟩ := chart_reads_track T w hk hx (rect_time_mem hx)
  refine ⟨⟨_, hq⟩, ?_, rfl⟩
  change ThreeStageSmoothAtlas.gMap T (T.children 1 w).1 (some ((T.children 1 w).2, false)) ⟨_, hq⟩ ∉
    ThreeStageMeridian.lowSpine T
  rw [he]
  exact (ActualTruncatedThirdCoreIncidence.track_mem T w _ _ (by change x.1 < 1; linarith [hx.1.2])).2

/-- The ONE chart: the parent left-port disk chart of kink `j`, as an `ieFamily` member. -/
def readoutIndex (T : LevelTree) (w : Vertex T 2) (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = false) :
    FIndex T (T.children 1 w).1 :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl ⟨some ((T.children 1 w).2, false), ⟨_, mem_wSrc T w hk center_mem_readoutRect⟩⟩)))

/-- The ONE translation. -/
def readoutShift (T : LevelTree) (w : Vertex T 2) : ℂ × ℂ :=
  (center (((T.children 1 w).2, false) : Label (T.kinkCount 1 (T.children 1 w).1)), 0)

/-- The explicit readout, with the named chart and translation. -/
theorem readout_explicit (T : LevelTree) (w : Vertex T 2) (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = false)
    {x : ℝ × ℝ} (hx : x ∈ readoutRect) :
    ∃ (h0 : x.1 ∈ I) (h1 : ((⟨x.1, h0⟩ : I) : ℝ) ≤ t₁)
      (h : physical x + readoutShift T w ∈ fSrc T (T.children 1 w).1 (readoutIndex T w hk)),
      truncC3Map T w (Sum.inr ⟨(⟨x.1, h0⟩,
        radialSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) x.2), h1⟩) =
        fMap T (T.children 1 w).1 (readoutIndex T w hk) ⟨physical x + readoutShift T w, h⟩ := by
  have h0 := rect_time_mem hx
  have h1 : ((⟨x.1, h0⟩ : I) : ℝ) ≤ t₁ := by
    change x.1 ≤ 1/4
    linarith [hx.1.2]
  refine ⟨h0, h1, mem_wSrc T w hk hx, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change thirdCoreTrack T w ⟨x.1, h0⟩ _ =
    ThreeStageSmoothAtlas.gMap T (T.children 1 w).1 (some ((T.children 1 w).2, false)) ⟨_, _⟩
  obtain ⟨hq, he⟩ := chart_reads_track T w hk hx h0
  exact he.symm

/-- **The frozen target holds.** -/
theorem nativeRadiusReadoutTarget_holds : nativeRadiusReadoutTarget :=
  ⟨isOpen_readoutRect, center_mem_readoutRect, fun T w hk =>
    ⟨readoutIndex T w hk, readoutShift T w, fun _ hx => readout_explicit T w hk hx⟩⟩

/-- The frozen literal raw consumer, applied to the real producer. -/
theorem nativeRadiusReadout_exact : nativeRadiusReadoutTarget :=
  nativeRadiusReadoutExactRaw nativeRadiusReadoutTarget_holds

end Poincare4D.ActualC3NativeRadiusReadout
#print axioms Poincare4D.ActualC3NativeRadiusReadout.nativeRadiusReadoutTarget_holds
