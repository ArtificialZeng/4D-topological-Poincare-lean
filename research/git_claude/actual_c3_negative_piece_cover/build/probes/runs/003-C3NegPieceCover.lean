import C3NegPieceCoverTarget

/-! # CL-RESUME-C3-NEGATIVE-PIECE-COVER: the proof

1. **Clamps.** `clamp m ri ro x = m + ψ(x)(x - m)`, where `ψ` is a `ContDiffBump` at `m` with radii `ri < ro`. It is
   `C^∞`, it is the identity on `|x - m| ≤ ri`, and it stays in `|clamp x - m| < ro`.
   - `clampT` (`m = 5/32`, `ri = 3/32`, `ro = 7/64`) is the identity on `Icc (1/16) (1/4)`, with values in `(3/64, 17/64)`.
   - `clampR` (`m = 1/8`, `ri = 1/256`, `ro = 1/192`) is the identity on `Icc (31/256) (33/256)`, with values in `|r - 1/8| < 1/192`.
2. **Global chart source.** On the open buffer both ORIGINAL branches have nonzero coordinates of norm `< 1/8`, so root's
   `leftPortOffSpineTarget_holds` applies.
   - The first coordinates have norm `(1 - t)/8`.
   - The second RIGHT coordinate has norm `(1 - t)/8 + (1 + t)(r - 1/8)`. It lies in `(0, 1/8)` by the JOINT bound: `t > 3/64 > 1/23` and `t < 23/25`.
3. **Pieces.** `pieceLeft = φ ∘ (negLeft ∘ clampPt + readoutShift)` with the SAME chart `φ = lChartDiffeo … (readoutIndex T w hk)`, and likewise `pieceRight`. Each is GLOBALLY `ContMDiff IPlane JFour ∞`: `φ` is smooth on its open source, which contains every value.
4. **Labels.** `window_readout` holds on the WHOLE compact time interval, `t₁ = 1/4` included. It uses my all-`t` `negativeCornerTarget_holds` with root's disk-chart pattern. The old `t < 3/16` readout and the `t < 1/4` source chart are NOT used.
5. **Cover.** `pieceRect` is compact (`IsCompact.reProdIm`), and every window point is a labelled piece value at its true parameter. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualC3NegativePieceCover
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ActualThirdCoreTrack (thirdCoreTrack radialSource)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas (lChartedSpace lIsManifold lChartDiffeo)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily fSrc fMap)
open ManifoldRelativeImmersion (JFour IPlane ICoord)
open ActualC3NegativeNativeReadout (negativePhysical readoutIndex readoutShift)
open ActualC3CornerFormula (norm_real_smul_circle)

theorem normalRadius_val : (normalRadius : ℝ) = 1/8 := rfl

/-! ### The branches are the ORIGINAL readout formula -/

theorem physical_eq_left (x : ℝ × ℝ) (h : x.2 ≤ 1/8) : negativePhysical x = negLeft x := by
  simp only [negativePhysical, negLeft, h, ↓reduceIte]

theorem physical_eq_right (x : ℝ × ℝ) (h : 1/8 ≤ x.2) : negativePhysical x = negRight x := by
  obtain ⟨t, r⟩ := x
  change 1/8 ≤ r at h
  rcases h.eq_or_lt with h | h
  · subst h
    simp only [negativePhysical, negRight, le_refl, ↓reduceIte, add_sub_cancel_right, sub_self, mul_zero,
      add_zero]
  · have hn : ¬ r ≤ 1/8 := not_le.mpr h
    simp only [negativePhysical, negRight, hn, ↓reduceIte]

theorem pieceRect_isCompact : IsCompact pieceRect :=
  isCompact_Icc.reProdIm isCompact_Icc

/-! ### Smooth scalar clamps -/

/-- The bump at `m` with radii `ri < ro`. -/
def bump (m ri ro : ℝ) (h0 : 0 < ri) (h1 : ri < ro) : ContDiffBump m := ⟨ri, ro, h0, h1⟩

/-- A smooth scalar clamp: the identity on `|x - m| ≤ ri`, with values in `|· - m| < ro`. -/
def clamp (m ri ro : ℝ) (h0 : 0 < ri) (h1 : ri < ro) (x : ℝ) : ℝ :=
  m + bump m ri ro h0 h1 x * (x - m)

theorem clamp_contDiff (m ri ro : ℝ) (h0 : 0 < ri) (h1 : ri < ro) : ContDiff ℝ ∞ (clamp m ri ro h0 h1) :=
  contDiff_const.add ((bump m ri ro h0 h1).contDiff.mul (contDiff_id.sub contDiff_const))

theorem clamp_eq {m ri ro : ℝ} {h0 : 0 < ri} {h1 : ri < ro} {x : ℝ} (hx : |x - m| ≤ ri) :
    clamp m ri ro h0 h1 x = x := by
  have h : bump m ri ro h0 h1 x = 1 :=
    ContDiffBump.one_of_mem_closedBall _ (by rw [mem_closedBall, Real.dist_eq]; exact hx)
  simp only [clamp, h, one_mul]
  ring

theorem clamp_mem (m ri ro : ℝ) (h0 : 0 < ri) (h1 : ri < ro) (x : ℝ) : |clamp m ri ro h0 h1 x - m| < ro := by
  have hc : clamp m ri ro h0 h1 x - m = bump m ri ro h0 h1 x * (x - m) := by
    simp only [clamp]
    ring
  rw [hc, abs_mul, abs_of_nonneg (bump m ri ro h0 h1).nonneg]
  by_cases hd : ro ≤ dist x m
  · rw [(bump m ri ro h0 h1).zero_of_le_dist hd, zero_mul]
    linarith
  · rw [Real.dist_eq] at hd
    have hlt : |x - m| < ro := not_le.mp hd
    calc bump m ri ro h0 h1 x * |x - m| ≤ 1 * |x - m| :=
          mul_le_mul_of_nonneg_right (bump m ri ro h0 h1).le_one (abs_nonneg _)
      _ < ro := by linarith

/-- The time clamp: identity on `Icc (1/16) (1/4)`, values in `(3/64, 17/64)`. -/
def clampT : ℝ → ℝ := clamp (5/32) (3/32) (7/64) (by norm_num) (by norm_num)

/-- The radius clamp: identity on `Icc (31/256) (33/256)`, values in `|r - 1/8| < 1/192`. -/
def clampR : ℝ → ℝ := clamp (1/8) (1/256) (1/192) (by norm_num) (by norm_num)

theorem clampT_contDiff : ContDiff ℝ ∞ clampT := clamp_contDiff _ _ _ _ _

theorem clampR_contDiff : ContDiff ℝ ∞ clampR := clamp_contDiff _ _ _ _ _

theorem clampT_eq {t : ℝ} (ht : t ∈ Icc (1/16 : ℝ) (1/4)) : clampT t = t :=
  clamp_eq (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)

theorem clampR_eq {r : ℝ} (hr : r ∈ Icc (31/256 : ℝ) (33/256)) : clampR r = r :=
  clamp_eq (abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩)

theorem clampT_mem (x : ℝ) : 3/64 < clampT x ∧ clampT x < 17/64 := by
  have h : |clampT x - 5/32| < 7/64 := clamp_mem _ _ _ _ _ x
  rw [abs_lt] at h
  constructor <;> linarith [h.1, h.2]

theorem clampR_mem (x : ℝ) : |clampR x - 1/8| < 1/192 := clamp_mem _ _ _ _ _ x

/-- The clamped parameter point. -/
def clampPt (z : ℂ) : ℝ × ℝ := (clampT z.re, clampR z.im)

theorem clampPt_contDiff : ContDiff ℝ ∞ clampPt :=
  (clampT_contDiff.comp Complex.reCLM.contDiff).prodMk (clampR_contDiff.comp Complex.imCLM.contDiff)

/-! ### The ORIGINAL branches are smooth and stay in the actual chart source -/

theorem negLeft_contDiff : ContDiff ℝ ∞ negLeft := by
  have hθ : ContDiff ℝ ∞ (fun x : ℝ × ℝ => 3 * Real.pi / 2 + x.2 - 1/8) :=
    (contDiff_const.add contDiff_snd).sub contDiff_const
  have hu : ContDiff ℝ ∞ (fun x : ℝ × ℝ => ((Circle.exp (3 * Real.pi / 2 + x.2 - 1/8) : Circle) : ℂ)) := by
    simp only [Circle.coe_exp]
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hθ).mul contDiff_const)
  have ha : ContDiff ℝ ∞ (fun x : ℝ × ℝ => (1 - x.1) / 8) := (contDiff_const.sub contDiff_fst).div_const _
  exact (ha.smul hu).prodMk (ha.smul hu)

theorem negRight_contDiff : ContDiff ℝ ∞ negRight := by
  have ha : ContDiff ℝ ∞ (fun x : ℝ × ℝ => (1 - x.1) / 8) := (contDiff_const.sub contDiff_fst).div_const _
  have hb : ContDiff ℝ ∞ (fun x : ℝ × ℝ => (1 - x.1) / 8 + (1 + x.1) * (x.2 - 1/8)) :=
    ha.add ((contDiff_const.add contDiff_fst).mul (contDiff_snd.sub contDiff_const))
  exact (ha.smul contDiff_const).prodMk (hb.smul contDiff_const)

/-- The LEFT branch on the open buffer lies in the actual chart source. -/
theorem left_mem (T : LevelTree) (w : Vertex T 2) (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true)
    (x : ℝ × ℝ) (ht : 3/64 < x.1 ∧ x.1 < 17/64) :
    negLeft x + readoutShift T w ∈ fSrc T (T.children 1 w).1 (readoutIndex T w hk) := by
  have hn : ‖(negLeft x).1‖ = (1 - x.1) / 8 :=
    norm_real_smul_circle ((1 - x.1) / 8) (Circle.exp (3 * Real.pi / 2 + x.2 - 1/8)) (by linarith [ht.2])
  have hn2 : ‖(negLeft x).2‖ = (1 - x.1) / 8 :=
    norm_real_smul_circle ((1 - x.1) / 8) (Circle.exp (3 * Real.pi / 2 + x.2 - 1/8)) (by linarith [ht.2])
  exact ActualC3RoundingNative.leftPortOffSpineTarget_holds T (T.children 1 w).1 (T.children 1 w).2 (negLeft x)
    (norm_ne_zero_iff.mp (ne_of_gt (by rw [hn]; linarith [ht.2])))
    (norm_ne_zero_iff.mp (ne_of_gt (by rw [hn2]; linarith [ht.2])))
    (by rw [hn, normalRadius_val]; linarith [ht.1])
    (by rw [hn2, normalRadius_val]; linarith [ht.1])

/-- The RIGHT branch on the open buffer lies in the actual chart source (the JOINT bound). -/
theorem right_mem (T : LevelTree) (w : Vertex T 2) (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true)
    (x : ℝ × ℝ) (ht : 3/64 < x.1 ∧ x.1 < 17/64) (hr : |x.2 - 1/8| < 1/192) :
    negRight x + readoutShift T w ∈ fSrc T (T.children 1 w).1 (readoutIndex T w hk) := by
  have hd := abs_lt.mp hr
  have hlo := mul_lt_mul_of_pos_left hd.1 (by linarith [ht.1] : (0 : ℝ) < 1 + x.1)
  have hhi := mul_lt_mul_of_pos_left hd.2 (by linarith [ht.1] : (0 : ℝ) < 1 + x.1)
  have hpos : 0 < (1 - x.1) / 8 + (1 + x.1) * (x.2 - 1/8) := by linarith [ht.2]
  have hlt : (1 - x.1) / 8 + (1 + x.1) * (x.2 - 1/8) < 1/8 := by linarith [ht.1]
  have hn : ‖(negRight x).1‖ = (1 - x.1) / 8 :=
    norm_real_smul_circle ((1 - x.1) / 8) (Circle.exp (3 * Real.pi / 2)) (by linarith [ht.2])
  have hn2 : ‖(negRight x).2‖ = (1 - x.1) / 8 + (1 + x.1) * (x.2 - 1/8) :=
    norm_real_smul_circle _ (Circle.exp (3 * Real.pi / 2)) hpos.le
  exact ActualC3RoundingNative.leftPortOffSpineTarget_holds T (T.children 1 w).1 (T.children 1 w).2 (negRight x)
    (norm_ne_zero_iff.mp (ne_of_gt (by rw [hn]; linarith [ht.2])))
    (norm_ne_zero_iff.mp (ne_of_gt (by rw [hn2]; exact hpos)))
    (by rw [hn, normalRadius_val]; linarith [ht.1])
    (by rw [hn2, normalRadius_val]; exact hlt)

/-! ### The two global smooth pieces -/

/-- The LEFT piece: the SAME chart, on the clamped ORIGINAL left branch. -/
def pieceLeft (T : LevelTree) (w : Vertex T 2) (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true) :
    ℂ → ieSet T (T.children 1 w).1 :=
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  (lChartDiffeo (ieFamily T (T.children 1 w).1) (readoutIndex T w hk)).toPartialEquiv ∘
    fun z => negLeft (clampPt z) + readoutShift T w

/-- The RIGHT piece: the SAME chart, on the clamped ORIGINAL right branch. -/
def pieceRight (T : LevelTree) (w : Vertex T 2) (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true) :
    ℂ → ieSet T (T.children 1 w).1 :=
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  (lChartDiffeo (ieFamily T (T.children 1 w).1) (readoutIndex T w hk)).toPartialEquiv ∘
    fun z => negRight (clampPt z) + readoutShift T w

theorem pieceLeft_contMDiff (T : LevelTree) (w : Vertex T 2)
    (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    ContMDiff IPlane JFour ∞ (pieceLeft T w hk) := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  intro z
  let φ := lChartDiffeo (ieFamily T (T.children 1 w).1) (readoutIndex T w hk)
  have hg : ContDiff ℝ ∞ (fun z : ℂ => negLeft (clampPt z) + readoutShift T w) :=
    (negLeft_contDiff.comp clampPt_contDiff).add contDiff_const
  have hp : negLeft (clampPt z) + readoutShift T w ∈ φ.toPartialEquiv.source := by
    rw [ThreeStageSmoothAtlas.lChartDiffeo_source]
    exact left_mem T w hk (clampPt z) (clampT_mem z.re)
  have hφ : ContMDiffAt ICoord JFour ∞ φ.toPartialEquiv (negLeft (clampPt z) + readoutShift T w) :=
    φ.contMDiffOn_toFun.contMDiffAt (φ.open_source.mem_nhds hp)
  exact hφ.comp z hg.contMDiff.contMDiffAt

theorem pieceRight_contMDiff (T : LevelTree) (w : Vertex T 2)
    (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    ContMDiff IPlane JFour ∞ (pieceRight T w hk) := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  intro z
  let φ := lChartDiffeo (ieFamily T (T.children 1 w).1) (readoutIndex T w hk)
  have hg : ContDiff ℝ ∞ (fun z : ℂ => negRight (clampPt z) + readoutShift T w) :=
    (negRight_contDiff.comp clampPt_contDiff).add contDiff_const
  have hp : negRight (clampPt z) + readoutShift T w ∈ φ.toPartialEquiv.source := by
    rw [ThreeStageSmoothAtlas.lChartDiffeo_source]
    exact right_mem T w hk (clampPt z) (clampT_mem z.re) (clampR_mem z.im)
  have hφ : ContMDiffAt ICoord JFour ∞ φ.toPartialEquiv (negRight (clampPt z) + readoutShift T w) :=
    φ.contMDiffOn_toFun.contMDiffAt (φ.open_source.mem_nhds hp)
  exact hφ.comp z hg.contMDiff.contMDiffAt

theorem clampPt_on_rect {z : ℂ} (hz : z ∈ pieceRect) : clampPt z = (z.re, z.im) :=
  Prod.ext (clampT_eq hz.1) (clampR_eq hz.2)

/-- On `K` the LEFT piece is the SAME old chart on the ORIGINAL left branch at the true parameter. -/
theorem pieceLeft_on_rect (T : LevelTree) (w : Vertex T 2)
    (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true) {z : ℂ} (hz : z ∈ pieceRect) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    pieceLeft T w hk z = (lChartDiffeo (ieFamily T (T.children 1 w).1) (readoutIndex T w hk)).toPartialEquiv
      (negLeft (z.re, z.im) + readoutShift T w) := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  change (lChartDiffeo (ieFamily T (T.children 1 w).1) (readoutIndex T w hk)).toPartialEquiv
    (negLeft (clampPt z) + readoutShift T w) = _
  rw [clampPt_on_rect hz]

/-- On `K` the RIGHT piece is the SAME old chart on the ORIGINAL right branch at the true parameter. -/
theorem pieceRight_on_rect (T : LevelTree) (w : Vertex T 2)
    (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true) {z : ℂ} (hz : z ∈ pieceRect) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    pieceRight T w hk z = (lChartDiffeo (ieFamily T (T.children 1 w).1) (readoutIndex T w hk)).toPartialEquiv
      (negRight (z.re, z.im) + readoutShift T w) := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  change (lChartDiffeo (ieFamily T (T.children 1 w).1) (readoutIndex T w hk)).toPartialEquiv
    (negRight (clampPt z) + readoutShift T w) = _
  rw [clampPt_on_rect hz]

/-! ### The ORIGINAL readout on the whole compact time interval -/

/-- The parent left-port disk chart reads the ORIGINAL track at EVERY time `t : I`, for `0 < r < 1/4`. -/
theorem window_reads_track (T : LevelTree) (w : Vertex T 2)
    (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true) {t r : ℝ} (h0 : t ∈ I) (hr : 0 < r ∧ r < 1/4)
    (hq : negativePhysical (t, r) + readoutShift T w ∈
      ThreeStageSmoothAtlas.blockSrc (some ((T.children 1 w).2, false))) :
    ThreeStageSmoothAtlas.gMap T (T.children 1 w).1 (some ((T.children 1 w).2, false)) ⟨_, hq⟩ =
      thirdCoreTrack T w ⟨t, h0⟩
        (radialSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) r) := by
  let v := (T.children 1 w).1
  let a : Label (T.kinkCount 1 v) := ((T.children 1 w).2, false)
  obtain ⟨p, htr, hre⟩ := ActualC3NegativeCornerFormula.negativeCornerTarget_holds T w hk ⟨t, h0⟩ r hr.1 hr.2
  have hdp : ThreeStageSmoothAtlas.diskPoint (T.sign 1 v) a p = negativePhysical (t, r) + readoutShift T w := by
    unfold ThreeStageSmoothAtlas.diskPoint
    change ThreeStageSmoothAtlas.portMap (T.sign 1 v) a
        (KinkyPlumbing.closedRealization (T.sign 1 v a.1) (by norm_num : normalRadius ≤ portRadius) p) +
          (center a, 0) = _
    rw [hre]
    rfl
  have key : ∀ q : ThreeStageSmoothAtlas.diskSource a,
      (q : Ambient) = ThreeStageSmoothAtlas.diskPoint (T.sign 1 v) a p →
      ThreeStageSmoothAtlas.diskChart (T.sign 1 v) a q = FiniteKinkPlumbing.localInclusion (T.sign 1 v) a.1 p := by
    rintro ⟨q, hq'⟩ hqp
    change q = _ at hqp
    subst hqp
    exact ThreeStageSmoothAtlas.diskChart_diskPoint (T.sign 1 v) a p hq'
  change blockIn T 1 v (ThreeStageSmoothAtlas.diskChart (T.sign 1 v) a
    ⟨negativePhysical (t, r) + readoutShift T w, hq⟩) = _
  rw [key ⟨negativePhysical (t, r) + readoutShift T w, hq⟩ hdp.symm, htr]

/-- The ORIGINAL value is `fMap` of the SAME chart at the physical point. -/
theorem window_readout (T : LevelTree) (w : Vertex T 2)
    (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true) {t r : ℝ} (h0 : t ∈ I)
    (h1 : ((⟨t, h0⟩ : I) : ℝ) ≤ t₁) (hr : 0 < r ∧ r < 1/4)
    (h : negativePhysical (t, r) + readoutShift T w ∈ fSrc T (T.children 1 w).1 (readoutIndex T w hk)) :
    truncC3Map T w (Sum.inr ⟨(⟨t, h0⟩, radialSource (T.kinkCount 2 w) true r), h1⟩) =
      fMap T (T.children 1 w).1 (readoutIndex T w hk) ⟨negativePhysical (t, r) + readoutShift T w, h⟩ := by
  have hrad : radialSource (T.kinkCount 2 w) true r =
      radialSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) r := by
    rw [hk]
  apply Subtype.ext
  apply Subtype.ext
  change thirdCoreTrack T w ⟨t, h0⟩ (radialSource (T.kinkCount 2 w) true r) =
    ThreeStageSmoothAtlas.gMap T (T.children 1 w).1 (some ((T.children 1 w).2, false)) ⟨_, _⟩
  rw [hrad]
  exact (window_reads_track T w hk h0 hr _).symm

theorem plane_re (t r : ℝ) : ((t : ℂ) + (r : ℂ) * Complex.I).re = t := by simp

theorem plane_im (t r : ℝ) : ((t : ℂ) + (r : ℂ) * Complex.I).im = r := by simp

theorem plane_mem {t r : ℝ} (ht : t ∈ Icc (1/16 : ℝ) (1/4)) (hr : r ∈ Icc (31/256 : ℝ) (33/256)) :
    ((t : ℂ) + (r : ℂ) * Complex.I) ∈ pieceRect := by
  refine ⟨?_, ?_⟩
  · rw [plane_re]
    exact ht
  · rw [plane_im]
    exact hr

/-- **LEFT label**: for `r ≤ 1/8` the ORIGINAL value is the LEFT piece at the true parameter. -/
theorem left_label (T : LevelTree) (w : Vertex T 2)
    (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true) {t r : ℝ} (h0 : t ∈ I)
    (h1 : ((⟨t, h0⟩ : I) : ℝ) ≤ t₁) (ht : t ∈ Icc (1/16 : ℝ) (1/4)) (hr : r ∈ Icc (31/256 : ℝ) (33/256))
    (hle : r ≤ 1/8) :
    truncC3Map T w (Sum.inr ⟨(⟨t, h0⟩, radialSource (T.kinkCount 2 w) true r), h1⟩) =
      pieceLeft T w hk ((t : ℂ) + (r : ℂ) * Complex.I) := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  have hx : negativePhysical (t, r) = negLeft (t, r) := physical_eq_left (t, r) hle
  have h : negativePhysical (t, r) + readoutShift T w ∈ fSrc T (T.children 1 w).1 (readoutIndex T w hk) := by
    rw [hx]
    exact left_mem T w hk (t, r) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [window_readout T w hk h0 h1 ⟨by linarith [hr.1], by linarith [hr.2]⟩ h,
    pieceLeft_on_rect T w hk (plane_mem ht hr), plane_re, plane_im, ← hx]
  exact (ThreeStageSmoothAtlas.lChartDiffeo_apply (ieFamily T (T.children 1 w).1) (readoutIndex T w hk) _ h).symm

/-- **RIGHT label**: for `1/8 ≤ r` the ORIGINAL value is the RIGHT piece at the true parameter. -/
theorem right_label (T : LevelTree) (w : Vertex T 2)
    (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true) {t r : ℝ} (h0 : t ∈ I)
    (h1 : ((⟨t, h0⟩ : I) : ℝ) ≤ t₁) (ht : t ∈ Icc (1/16 : ℝ) (1/4)) (hr : r ∈ Icc (31/256 : ℝ) (33/256))
    (hge : 1/8 ≤ r) :
    truncC3Map T w (Sum.inr ⟨(⟨t, h0⟩, radialSource (T.kinkCount 2 w) true r), h1⟩) =
      pieceRight T w hk ((t : ℂ) + (r : ℂ) * Complex.I) := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  have hx : negativePhysical (t, r) = negRight (t, r) := physical_eq_right (t, r) hge
  have h : negativePhysical (t, r) + readoutShift T w ∈ fSrc T (T.children 1 w).1 (readoutIndex T w hk) := by
    rw [hx]
    exact right_mem T w hk (t, r) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      (abs_lt.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  rw [window_readout T w hk h0 h1 ⟨by linarith [hr.1], by linarith [hr.2]⟩ h,
    pieceRight_on_rect T w hk (plane_mem ht hr), plane_re, plane_im, ← hx]
  exact (ThreeStageSmoothAtlas.lChartDiffeo_apply (ieFamily T (T.children 1 w).1) (readoutIndex T w hk) _ h).symm

/-- **The literal compact image cover** of the ORIGINAL window. -/
theorem window_cover (T : LevelTree) (w : Vertex T 2)
    (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true) :
    originalWindow T w ⊆ pieceLeft T w hk '' pieceRect ∪ pieceRight T w hk '' pieceRect := by
  rintro y ⟨t, r, h0, h1, ht, hr, rfl⟩
  by_cases hle : r ≤ 1/8
  · exact Or.inl ⟨_, plane_mem ht hr, (left_label T w hk h0 h1 ht hr hle).symm⟩
  · exact Or.inr ⟨_, plane_mem ht hr, (right_label T w hk h0 h1 ht hr (not_le.mp hle).le).symm⟩

/-- **The frozen Target001 holds.** -/
theorem negativePieceCoverTarget_holds : negativePieceCoverTarget := by
  refine ⟨physical_eq_left, physical_eq_right, pieceRect_isCompact, fun T w hk => ?_⟩
  exact ⟨pieceLeft T w hk, pieceRight T w hk, pieceLeft_contMDiff T w hk, pieceRight_contMDiff T w hk,
    fun z hz => pieceLeft_on_rect T w hk hz, fun z hz => pieceRight_on_rect T w hk hz,
    fun t r h0 h1 ht hr => ⟨left_label T w hk h0 h1 ht hr, right_label T w hk h0 h1 ht hr⟩,
    window_cover T w hk⟩

/-- The frozen literal raw consumer, applied to the real producer. -/
theorem negativePieceCover_exact : negativePieceCoverTarget :=
  negativePieceCoverExactRaw negativePieceCoverTarget_holds

end Poincare4D.ActualC3NegativePieceCover
#print axioms Poincare4D.ActualC3NegativePieceCover.negativePieceCoverTarget_holds
