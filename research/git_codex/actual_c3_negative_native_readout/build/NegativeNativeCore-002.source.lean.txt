import NegativeNativeTarget
import NegativeCorner

/-! Actual negative C3 track in the parent left-port chart. Adapted from Claude's
positive RadiusReadout producer, with the original negativeCornerTarget_holds and
new piecewise normal bound. No differentiability claim at the negative corner. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualC3NegativeNativeReadout
open Set Metric Function Filter Topology unitInterval
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ActualThirdCoreTrack (thirdCoreTrack radialSource crossingAngles)
open ThreeStageSmoothAtlas.Incoming (FIndex fSrc fMap fVal)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ActualC3NativeRadiusReadout (readoutRect)

theorem isOpen_readoutRect : IsOpen readoutRect := isOpen_Ioo.prod isOpen_Ioo

theorem center_mem_readoutRect : ((1/8 : ℝ), (1/8 : ℝ)) ∈ readoutRect :=
  ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- The true normal coordinate stays in the ORIGINAL port on both branches. -/
theorem negativePhysical_norm_snd {x : ℝ × ℝ} (hx : x ∈ readoutRect) :
    ‖(negativePhysical x).2‖ < normalRadius := by
  have ht0 := hx.1.1
  have ht1 := hx.1.2
  have hr0 := hx.2.1
  have hr1 := hx.2.2
  by_cases hr : x.2 ≤ 1/8
  · simp only [negativePhysical, ite_eq_left hr]
    rw [ActualC3CornerFormula.norm_real_smul_circle _ _ (by linarith : 0 ≤ (1-x.1)/8)]
    norm_num [normalRadius]
    linarith
  · have hr' : 1/8 ≤ x.2 := (lt_of_not_ge hr).le
    have hc : 0 ≤ (1-x.1)/8+(1+x.1)*(x.2-1/8) := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1+x.1) (sub_nonneg.2 hr')]
    simp only [negativePhysical, ite_eq_right hr]
    rw [ActualC3CornerFormula.norm_real_smul_circle _ _ hc]
    norm_num [normalRadius]
    nlinarith [mul_nonneg (sub_nonneg.2 ht1.le) (sub_nonneg.2 hr')]

/-- The parent left-port chart reads the ORIGINAL track at every point of the rectangle. -/
theorem chart_reads_track (T : LevelTree) (w : Vertex T 2) (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true)
    {x : ℝ × ℝ} (hx : x ∈ readoutRect) (h0 : x.1 ∈ I) :
    ∃ hq : negativePhysical x + (center (((T.children 1 w).2, false) : Label (T.kinkCount 1 (T.children 1 w).1)), 0) ∈
        ThreeStageSmoothAtlas.blockSrc (some ((T.children 1 w).2, false)),
      ThreeStageSmoothAtlas.gMap T (T.children 1 w).1 (some ((T.children 1 w).2, false)) ⟨_, hq⟩ =
        thirdCoreTrack T w ⟨x.1, h0⟩
          (radialSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) x.2) := by
  let v := (T.children 1 w).1
  let a : Label (T.kinkCount 1 v) := ((T.children 1 w).2, false)
  let c : ℂ × ℂ := (center a, 0)
  obtain ⟨⟨_, _⟩, ⟨hr0, hr1⟩⟩ := hx
  obtain ⟨p, htr, hre⟩ := ActualC3NegativeCornerFormula.negativeCornerTarget_holds T w hk ⟨x.1, h0⟩ x.2
    (by linarith) (by linarith)
  have hdp : ThreeStageSmoothAtlas.diskPoint (T.sign 1 v) a p = negativePhysical x + c := by
    unfold ThreeStageSmoothAtlas.diskPoint
    change ThreeStageSmoothAtlas.portMap (T.sign 1 v) a
        (KinkyPlumbing.closedRealization (T.sign 1 v a.1) (by norm_num : normalRadius ≤ portRadius) p) + c = _
    rw [hre]
    rfl
  have hq : negativePhysical x + c ∈ ThreeStageSmoothAtlas.blockSrc (some a) := by
    refine ⟨?_, ?_⟩
    · rw [← hdp]
      exact (ThreeStageSmoothAtlas.diskPoint_dist (T.sign 1 v) a p).trans_lt (by norm_num [portRadius])
    · change ‖(negativePhysical x).2 + 0‖ < normalRadius
      rw [add_zero]
      exact negativePhysical_norm_snd ⟨⟨by assumption, by assumption⟩, ⟨hr0, hr1⟩⟩
  refine ⟨hq, ?_⟩
  have key : ∀ q : ThreeStageSmoothAtlas.diskSource a, (q : Ambient) = ThreeStageSmoothAtlas.diskPoint (T.sign 1 v) a p →
      ThreeStageSmoothAtlas.diskChart (T.sign 1 v) a q = FiniteKinkPlumbing.localInclusion (T.sign 1 v) a.1 p := by
    rintro ⟨q, hq'⟩ hqp
    change q = _ at hqp
    subst hqp
    exact ThreeStageSmoothAtlas.diskChart_diskPoint (T.sign 1 v) a p hq'
  change blockIn T 1 v (ThreeStageSmoothAtlas.diskChart (T.sign 1 v) a ⟨negativePhysical x + c, hq⟩) = _
  rw [key ⟨negativePhysical x + c, hq⟩ hdp.symm, htr]

theorem rect_time_mem {x : ℝ × ℝ} (hx : x ∈ readoutRect) : x.1 ∈ I :=
  ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩

/-- The chart source point is off the spine: it lies in `wSrc`. -/
theorem mem_wSrc (T : LevelTree) (w : Vertex T 2) (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true)
    {x : ℝ × ℝ} (hx : x ∈ readoutRect) :
    negativePhysical x + (center (((T.children 1 w).2, false) : Label (T.kinkCount 1 (T.children 1 w).1)), 0) ∈
      ThreeStageSmoothAtlas.wSrc T (T.children 1 w).1 (some ((T.children 1 w).2, false)) := by
  obtain ⟨hq, he⟩ := chart_reads_track T w hk hx (rect_time_mem hx)
  refine ⟨⟨_, hq⟩, ?_, rfl⟩
  change ThreeStageSmoothAtlas.gMap T (T.children 1 w).1 (some ((T.children 1 w).2, false)) ⟨_, hq⟩ ∉
    ThreeStageMeridian.lowSpine T
  rw [he]
  exact (ActualTruncatedThirdCoreIncidence.track_mem T w _ _ (by change x.1 < 1; linarith [hx.1.2])).2

/-- The ONE chart: the parent left-port disk chart of kink `j`, as an `ieFamily` member. -/
def readoutIndex (T : LevelTree) (w : Vertex T 2) (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true) :
    FIndex T (T.children 1 w).1 :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl ⟨some ((T.children 1 w).2, false), ⟨_, mem_wSrc T w hk center_mem_readoutRect⟩⟩)))

/-- The ONE translation. -/
def readoutShift (T : LevelTree) (w : Vertex T 2) : ℂ × ℂ :=
  (center (((T.children 1 w).2, false) : Label (T.kinkCount 1 (T.children 1 w).1)), 0)

/-- The explicit readout, with the named chart and translation. -/
theorem readout_explicit (T : LevelTree) (w : Vertex T 2) (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true)
    {x : ℝ × ℝ} (hx : x ∈ readoutRect) :
    ∃ (h0 : x.1 ∈ I) (h1 : ((⟨x.1, h0⟩ : I) : ℝ) ≤ t₁)
      (h : negativePhysical x + readoutShift T w ∈ fSrc T (T.children 1 w).1 (readoutIndex T w hk)),
      truncC3Map T w (Sum.inr ⟨(⟨x.1, h0⟩,
        radialSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) x.2), h1⟩) =
        fMap T (T.children 1 w).1 (readoutIndex T w hk) ⟨negativePhysical x + readoutShift T w, h⟩ := by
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


end Poincare4D.ActualC3NegativeNativeReadout
