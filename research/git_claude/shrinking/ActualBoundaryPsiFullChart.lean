import ActualBoundaryPsiHLowMap

/-!
# E2.7q: the full source chart (the kept chart and the band chart, glued and descended to the torus)

Same task (CL-ACTUAL-BOUNDARY-PSI), source chart `A'`. Fix a Hopf region `h : HRegion s`.

The lift region is `Kfull = Kpage ∪ Bstrip`.
* `Kpage = [-1/4, 1/4] × [0, 1]` minus the corner disk at `c₀ = (0, 3/4)` (receipt 74).
* `Bstrip = [1/4, 3/4] × [0, 1]` is the band column.

**`gF`**: `pageStr θF ∘ gK` on `Kpage` and the band chart `bandPiece` (receipt 70) on `Bstrip`.
* It is continuous on `Kfull`. The two parts agree on the seam `X = 1/4` (`pageStr_leftEdge`).
* `gF_fib`: it is constant on the fibres of `π`. The seam `X = -1/4 ~ 3/4` uses `pageStr_rightEdge`; the seam
  `Y = 0 ~ 1` uses `gK_seam`.
* `gF_inj`: it identifies only points of the same fibre. Over the kept page, `pageStr θF` is injective. A kept point and
  a band point meet only on the edge `x = ρ`, which goes to `X = 3/4`.
* `gF_surj`: it is onto the whole page.
  * Away from the band, `pageStr θF` covers everything by the intermediate value theorem on `levelStr θF`.
  * The band chart covers the stretched band `[eL θF, eR θF]`.

**`AfullHomeo h : π '' Kfull ≃ₜ Page s`**: the descended chart. It is a continuous bijection from a compact space onto
a Hausdorff space, so a homeomorphism.

**The shear.**
* `image_Kfull_eq`: the torus region of the full chart is the torus minus the open corner disk at `c₀`.
* `torSurf_eq`: the floor-chart model surface `torSurf` (receipt 65) is the torus minus the open corner disk at `0`.
* `Wsh_image_ball`: the shear `W` (receipt 75, profile `1/4` on the corner column) moves the first disk rigidly onto
  the second. So `W` carries `π '' Kfull` onto `torSurf` (`Wsh_image_Kfull`).
* **`Achart kW h : Page s ≃ₜ torSurf`**, the full source chart `A = W ∘ A'`.
* `Achart_lamN`: on `refPants`, `A ∘ pageStr θF ∘ Λ_n = floorChart ∘ levelNormal θF⁻¹`.

Not claimed:
* that `A⁻¹ ∘ Θ` is the actual floor correspondence of the window (the E1 floor and the coface band);
* the isotopies;
* E2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open Poincare4D.CoreFramedTubeBridge
open TorusCore (π Tor)

variable (s : Bool)

/-! ### The band column -/

/-- The band column of the lift. -/
def Bstrip : Set ℂ := {w | 1 / 4 ≤ w.re ∧ w.re ≤ 3 / 4 ∧ 0 ≤ w.im ∧ w.im ≤ 1}

/-- The full lift region. -/
def Kfull : Set ℂ := Kpage ∪ Bstrip

theorem isClosed_Bstrip : IsClosed Bstrip :=
  (isClosed_le continuous_const Complex.continuous_re).inter ((isClosed_le Complex.continuous_re continuous_const).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le Complex.continuous_im continuous_const)))

theorem isCompact_Bstrip : IsCompact Bstrip := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_Bstrip ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset ?_
  rintro z ⟨h1, h2, h3, h4⟩
  rw [mem_closedBall_zero_iff]
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ 3 / 4 + 1 := add_le_add (abs_le.mpr ⟨by linarith, h2⟩) (abs_le.mpr ⟨by linarith, h4⟩)
    _ ≤ 2 := by norm_num

theorem isCompact_Kfull : IsCompact Kfull := isCompact_Kpage.union isCompact_Bstrip

/-- The clamped band abscissa. -/
def clampBand (x : ℝ) : Icc (1 / 4 : ℝ) (3 / 4) :=
  ⟨max (1 / 4) (min (3 / 4) x), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clampBand_val {x : ℝ} (h1 : 1 / 4 ≤ x) (h2 : x ≤ 3 / 4) : (clampBand x : ℝ) = x := by
  show max (1 / 4) (min (3 / 4) x) = x
  rw [min_eq_right h2, max_eq_right h1]

theorem continuous_clampBand : Continuous clampBand :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

/-- The band chart on the lift. -/
def bandLift (w : ℂ) : Page s := bandPiece s (clampBand w.re, ((w.im : ℝ) : loopCircle))

theorem continuous_bandLift : Continuous (bandLift s) :=
  (continuous_bandPiece s).comp ((continuous_clampBand.comp Complex.continuous_re).prodMk
    ((AddCircle.continuous_mk' 1).comp Complex.continuous_im))

/-! ### The full chart on the lift -/

/-- **The full source chart on the lift**: the stretched kept chart on `Kpage`, the band chart on `Bstrip`. -/
def gF (h : HRegion s) (w : ℂ) : Page s := if w.re ≤ 1 / 4 then pageStr s thF (gK s h w) else bandLift s w

theorem Kpage_re {w : ℂ} (hw : w ∈ Kpage) : -1 / 4 ≤ w.re ∧ w.re ≤ 1 / 4 ∧ 0 ≤ w.im ∧ w.im ≤ 1 := by
  rcases hw with ⟨h1, h2, h3, h4⟩ | ⟨⟨h1, h2, h3, h4⟩, -⟩
  · exact ⟨h1, h2, h3, by linarith⟩
  · exact ⟨h1, h2, by linarith, h4⟩

theorem side_mem_Kpage {X Y : ℝ} (hX : |X| = 1 / 4) (h0 : 0 ≤ Y) (h1 : Y ≤ 1) : (⟨X, Y⟩ : ℂ) ∈ Kpage := by
  have hb : -1 / 4 ≤ X ∧ X ≤ 1 / 4 := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4)).mp hX with h | h <;> constructor <;> linarith
  rcases le_total Y (1 / 2) with hY | hY
  · exact Or.inl ⟨hb.1, hb.2, h0, hY⟩
  · refine Or.inr ⟨⟨hb.1, hb.2, hY, h1⟩, ?_⟩
    rw [mem_ball, dist_eq_norm]
    intro hlt
    have := Complex.abs_re_le_norm ((⟨X, Y⟩ : ℂ) - OutsideCells.Target.c0)
    simp only [Complex.sub_re, OutsideCells.Target.c0] at this hlt
    rw [sub_zero, hX] at this
    linarith

theorem gF_K (h : HRegion s) {w : ℂ} (hw : w ∈ Kpage) : gF s h w = pageStr s thF (gK s h w) := by
  unfold gF; rw [ite_eq_left (Kpage_re hw).2.1]

theorem gF_B (h : HRegion s) {w : ℂ} (hw : w ∈ Bstrip) : gF s h w = bandLift s w := by
  unfold gF
  by_cases hr : w.re ≤ 1 / 4
  · rw [ite_eq_left hr]
    have he : w.re = 1 / 4 := le_antisymm hr hw.1
    have hw' : w = ⟨1 / 4, w.im⟩ := Complex.ext he rfl
    rw [hw', gK_right s h hw.2.2.1 hw.2.2.2, pageStr_leftEdge]
    unfold bandLift
    congr 2
    apply Subtype.ext
    show (1 / 4 : ℝ) = (clampBand (1 / 4) : ℝ)
    rw [clampBand_val (by norm_num) (by norm_num)]
  · rw [ite_eq_right hr]

theorem continuousOn_gF (h : HRegion s) : ContinuousOn (gF s h) Kfull :=
  ContinuousOn.union_of_isClosed
    ((((continuous_pageStr s).comp (continuous_const.prodMk continuous_id)).comp_continuousOn
      (continuousOn_gK s h)).congr (fun _ hw => gF_K s h hw))
    ((continuous_bandLift s).continuousOn.congr (fun _ hw => gF_B s h hw)) isCompact_Kpage.isClosed isClosed_Bstrip

/-! ### Constancy on the fibres of `π` -/

theorem Kfull_bounds {w : ℂ} (hw : w ∈ Kfull) : -1 / 4 ≤ w.re ∧ w.re ≤ 3 / 4 ∧ 0 ≤ w.im ∧ w.im ≤ 1 := by
  rcases hw with hw | ⟨h1, h2, h3, h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := Kpage_re hw; exact ⟨h1, by linarith, h3, h4⟩
  · exact ⟨by linarith, h2, h3, h4⟩

theorem mem_Kpage_of_le {w : ℂ} (hw : w ∈ Kfull) (hr : w.re ≤ 1 / 4) : w ∈ Kpage := by
  rcases hw with hw | hw
  · exact hw
  · have he : w.re = 1 / 4 := le_antisymm hr hw.1
    have : w = ⟨1 / 4, w.im⟩ := Complex.ext he rfl
    rw [this]; exact side_mem_Kpage (by norm_num) hw.2.2.1 hw.2.2.2

theorem mem_Bstrip_of_lt {w : ℂ} (hw : w ∈ Kfull) (hr : 1 / 4 < w.re) : w ∈ Bstrip := by
  rcases hw with hw | hw
  · exact absurd (Kpage_re hw).2.1 (not_le.mpr hr)
  · exact hw

theorem coe_zero_eq_one : ((0 : ℝ) : loopCircle) = ((1 : ℝ) : loopCircle) :=
  TorusCore.coe_eq_coe_iff_int.mpr ⟨-1, by push_cast; ring⟩

/-- The seam `Y = 0 ~ 1`. -/
theorem gF_im_shift (h : HRegion s) {w : ℂ} (hw : w ∈ Kfull) (h1 : w.im = 1) :
    gF s h ⟨w.re, 0⟩ = gF s h w := by
  have hb := Kfull_bounds hw
  have hw1 : w = ⟨w.re, 1⟩ := Complex.ext rfl h1
  by_cases hr : w.re ≤ 1 / 4
  · have hK0 : (⟨w.re, 0⟩ : ℂ) ∈ Kpage := Or.inl ⟨hb.1, hr, le_rfl, by norm_num⟩
    rw [gF_K s h hK0, gF_K s h (mem_Kpage_of_le hw hr), hw1, gK_seam s h hb.1 hr]
  · have hB0 : (⟨w.re, 0⟩ : ℂ) ∈ Bstrip := ⟨(not_le.mp hr).le, hb.2.1, le_rfl, by norm_num⟩
    rw [gF_B s h hB0, gF_B s h (mem_Bstrip_of_lt hw (not_le.mp hr))]
    unfold bandLift
    rw [hw1]
    show bandPiece s (clampBand w.re, ((0 : ℝ) : loopCircle)) = bandPiece s (clampBand w.re, ((1 : ℝ) : loopCircle))
    rw [coe_zero_eq_one]

/-- The seam `X = -1/4 ~ 3/4`. -/
theorem gF_re_shift (h : HRegion s) {w : ℂ} (hw : w ∈ Kfull) (h1 : w.re = 3 / 4) :
    gF s h ⟨-1 / 4, w.im⟩ = gF s h w := by
  have hb := Kfull_bounds hw
  have hB : w ∈ Bstrip := mem_Bstrip_of_lt hw (by rw [h1]; norm_num)
  rw [gF_K s h (side_mem_Kpage (by norm_num) hb.2.2.1 hb.2.2.2), gK_left s h hb.2.2.1 hb.2.2.2,
    pageStr_rightEdge, gF_B s h hB]
  unfold bandLift
  congr 2
  apply Subtype.ext
  show (3 / 4 : ℝ) = (clampBand w.re : ℝ)
  rw [h1, clampBand_val (by norm_num) (by norm_num)]

/-- The canonical lift: `X ∈ [-1/4, 3/4)`, `Y ∈ [0, 1)`. -/
def canon (w : ℂ) : ℂ := ⟨if w.re = 3 / 4 then -1 / 4 else w.re, if w.im = 1 then 0 else w.im⟩

theorem π_canon (w : ℂ) : π (canon w) = π w := by
  apply TorusCore.π_eq_π_iff.mpr
  refine ⟨if w.re = 3 / 4 then -1 else 0, if w.im = 1 then -1 else 0, Complex.ext ?_ ?_⟩
  · unfold canon
    by_cases h1 : w.re = 3 / 4
    · simp only [h1, ↓reduceIte, Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im,
        Complex.I_re, Complex.I_im]
      norm_num
    · simp only [h1, ↓reduceIte, Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im,
        Complex.I_re, Complex.I_im]
      norm_num
  · unfold canon
    by_cases h2 : w.im = 1
    · simp only [h2, ↓reduceIte, Complex.add_im, Complex.intCast_re, Complex.mul_im, Complex.intCast_im,
        Complex.I_re, Complex.I_im]
      norm_num
    · simp only [h2, ↓reduceIte, Complex.add_im, Complex.intCast_re, Complex.mul_im, Complex.intCast_im,
        Complex.I_re, Complex.I_im]
      norm_num

theorem canon_re_bounds {w : ℂ} (hw : w ∈ Kfull) : -1 / 4 ≤ (canon w).re ∧ (canon w).re < 3 / 4 := by
  obtain ⟨a1, a2, -, -⟩ := Kfull_bounds hw
  show -1 / 4 ≤ (if w.re = 3 / 4 then -1 / 4 else w.re) ∧ (if w.re = 3 / 4 then -1 / 4 else w.re) < 3 / 4
  by_cases h1 : w.re = 3 / 4
  · rw [ite_eq_left h1]; norm_num
  · rw [ite_eq_right h1]; exact ⟨a1, lt_of_le_of_ne a2 h1⟩

theorem canon_im_bounds {w : ℂ} (hw : w ∈ Kfull) : 0 ≤ (canon w).im ∧ (canon w).im < 1 := by
  obtain ⟨-, -, a3, a4⟩ := Kfull_bounds hw
  show 0 ≤ (if w.im = 1 then 0 else w.im) ∧ (if w.im = 1 then 0 else w.im) < 1
  by_cases h2 : w.im = 1
  · rw [ite_eq_left h2]; norm_num
  · rw [ite_eq_right h2]; exact ⟨a3, lt_of_le_of_ne a4 h2⟩

theorem canon_inj {w w' : ℂ} (hw : w ∈ Kfull) (hw' : w' ∈ Kfull) (he : π w = π w') : canon w = canon w' := by
  have he' : π (canon w) = π (canon w') := by rw [π_canon, π_canon, he]
  obtain ⟨m, n, hmn⟩ := TorusCore.π_eq_π_iff.mp he'
  have hre := congrArg Complex.re hmn
  have him := congrArg Complex.im hmn
  simp at hre him
  obtain ⟨a1, a2⟩ := canon_re_bounds hw
  obtain ⟨a3, a4⟩ := canon_im_bounds hw
  obtain ⟨b1, b2⟩ := canon_re_bounds hw'
  obtain ⟨b3, b4⟩ := canon_im_bounds hw'
  have hm : m = 0 := by
    have h1 : (m : ℝ) < 1 := by linarith
    have h2 : (-1 : ℝ) < m := by linarith
    have h1' : m < 1 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    omega
  have hn : n = 0 := by
    have h1 : (n : ℝ) < 1 := by linarith
    have h2 : (-1 : ℝ) < n := by linarith
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    omega
  subst hm hn
  simpa using hmn

theorem gF_canon (h : HRegion s) {w : ℂ} (hw : w ∈ Kfull) : gF s h (canon w) = gF s h w := by
  by_cases h1 : w.re = 3 / 4
  · by_cases h2 : w.im = 1
    · have hc : canon w = ⟨-1 / 4, 0⟩ := by unfold canon; rw [ite_eq_left h1, ite_eq_left h2]
      have hw1 : w = ⟨3 / 4, 1⟩ := Complex.ext h1 h2
      have hm : (⟨-1 / 4, 1⟩ : ℂ) ∈ Kfull := Or.inl (side_mem_Kpage (by norm_num) (by norm_num) le_rfl)
      have hm' : (⟨3 / 4, 1⟩ : ℂ) ∈ Kfull := Or.inr ⟨by norm_num, le_rfl, by norm_num, le_rfl⟩
      rw [hc, hw1, ← gF_re_shift s h hm' rfl]
      exact gF_im_shift s h hm rfl
    · have hc : canon w = ⟨-1 / 4, w.im⟩ := by unfold canon; rw [ite_eq_left h1, ite_eq_right h2]
      rw [hc]; exact gF_re_shift s h hw h1
  · by_cases h2 : w.im = 1
    · have hc : canon w = ⟨w.re, 0⟩ := by unfold canon; rw [ite_eq_right h1, ite_eq_left h2]
      rw [hc]; exact gF_im_shift s h hw h2
    · have hc : canon w = w := by unfold canon; rw [ite_eq_right h1, ite_eq_right h2]
      rw [hc]

theorem gF_fib (h : HRegion s) : ∀ w ∈ Kfull, ∀ w' ∈ Kfull, π w = π w' → gF s h w = gF s h w' := by
  intro w hw w' hw' he
  rw [← gF_canon s h hw, ← gF_canon s h hw', canon_inj hw hw' he]

/-! ### Injectivity up to the fibres of `π` -/

theorem π_add_I (z : ℂ) : π (z + Complex.I) = π z := by
  apply TorusCore.π_eq_π_iff.mpr
  exact ⟨0, 1, by push_cast; ring⟩

theorem gK_kept (h : HRegion s) {w : ℂ} (hw : w ∈ Kpage) : gK s h w ∈ keptPage s := by
  rw [← image_gK s h]; exact ⟨w, hw, rfl⟩

theorem inj_KK (h : HRegion s) {w w' : ℂ} (hw : w ∈ Kpage) (hw' : w' ∈ Kpage)
    (he : pageStr s thF (gK s h w) = pageStr s thF (gK s h w')) : π w = π w' := by
  have := pageStr_injOn s thF_mem (gK_kept s h hw) (gK_kept s h hw') he
  rcases gK_inj s h hw hw' this with h0 | ⟨-, h0⟩ | ⟨-, h0⟩
  · rw [h0]
  · rw [h0, π_add_I]
  · rw [h0, π_add_I]

theorem inj_BB {w w' : ℂ} (hw : w ∈ Bstrip) (hw' : w' ∈ Bstrip) (he : bandLift s w = bandLift s w') :
    π w = π w' := by
  have h := bandPiece_injective s he
  have h1 : w.re = w'.re := by
    have := congrArg (fun p => ((p.1 : Icc (1 / 4 : ℝ) (3 / 4)) : ℝ)) h
    simp only at this
    rwa [clampBand_val hw.1 hw.2.1, clampBand_val hw'.1 hw'.2.1] at this
  have h2 : ((w.im : ℝ) : loopCircle) = ((w'.im : ℝ) : loopCircle) := congrArg Prod.snd h
  show ((w.re : AddCircle (1 : ℝ)), (w.im : AddCircle (1 : ℝ))) = ((w'.re : AddCircle (1 : ℝ)), (w'.im : AddCircle (1 : ℝ)))
  rw [h1]
  exact Prod.ext rfl h2

/-- A kept point and a band point of the stretched page meet only on the edge `x = ρ`, at `X = 3/4`. -/
theorem inj_KB (h : HRegion s) {w w' : ℂ} (hw : w ∈ Kpage) (hw' : w' ∈ Bstrip) (hr : 1 / 4 < w'.re)
    (he : pageStr s thF (gK s h w) = bandLift s w') : π w = π w' := by
  have hk := gK_kept s h hw
  have hX' : (clampBand w'.re : ℝ) = w'.re := clampBand_val hw'.1 hw'.2.1
  by_cases hc : gK s h w ∈ range (pageChart s)
  · obtain ⟨y, hy⟩ := hc
    have hky := hk y hy
    rw [← hy, pageStr_chart] at he
    unfold bandLift bandPiece at he
    have he' := Prod.ext_iff.mp (pageChart_injective s he)
    have hx : levelStr s thF y.2 = xOfX s (clampBand w'.re) := congrArg Subtype.val he'.2
    rw [hX'] at hx
    have hlo : eL s thF < xOfX s w'.re := by
      rw [← xOfX_left]; exact xOfX_strictMonoOn s ⟨le_rfl, by norm_num⟩ ⟨hw'.1, hw'.2.1⟩ hr
    have hhi : xOfX s w'.re ≤ eR s thF := by
      rw [← xOfX_right]; exact (xOfX_strictMonoOn s).monotoneOn ⟨hw'.1, hw'.2.1⟩ ⟨by norm_num, le_rfl⟩ hw'.2.1
    rcases le_abs'.mp hky with hneg | hpos
    · exfalso
      have : levelStr s thF y.2 ≤ eL s thF := by
        rw [← levelStr_neg_rho s thF]
        exact (levelStr_strictMonoOn_left s thF).monotoneOn hneg (Set.mem_Iic.mpr le_rfl) hneg
      linarith
    · have hy2 : (y.2 : ℝ) = rho s := by
        by_contra hne
        have hlt : rho s < y.2 := lt_of_le_of_ne hpos (Ne.symm hne)
        have := (levelStr_strictMonoOn_right s thF) (Set.mem_Ici.mpr le_rfl) hpos hlt
        rw [levelStr_rho] at this
        linarith
      have hX3 : w'.re = 3 / 4 := by
        have h3 : xOfX s w'.re = xOfX s (3 / 4) := by
          rw [xOfX_right]
          have h4 : eR s thF ≤ levelStr s thF y.2 := by rw [hy2, levelStr_rho]
          linarith
        exact (xOfX_strictMonoOn s).injOn ⟨hw'.1, hw'.2.1⟩ ⟨by norm_num, le_rfl⟩ h3
      have hy1 : y.1 = ((w'.im : ℝ) : loopCircle) := he'.1
      have hm : (⟨-1 / 4, w'.im⟩ : ℂ) ∈ Kpage := side_mem_Kpage (by norm_num) hw'.2.2.1 hw'.2.2.2
      have hgk : gK s h w = gK s h ⟨-1 / 4, w'.im⟩ := by
        rw [gK_left s h hw'.2.2.1 hw'.2.2.2, ← hy]
        congr 1
        exact Prod.ext hy1 (Subtype.ext hy2)
      have h2 : π w = π ⟨-1 / 4, w'.im⟩ := by
        rcases gK_inj s h hw hm hgk with h0 | ⟨-, h0⟩ | ⟨-, h0⟩
        · rw [h0]
        · rw [h0]; exact (π_add_I _).symm
        · rw [h0]; exact π_add_I _
      rw [h2]
      have hw'e : w' = ⟨3 / 4, w'.im⟩ := Complex.ext hX3 rfl
      rw [hw'e]
      apply TorusCore.π_eq_π_iff.mpr
      exact ⟨-1, 0, Complex.ext (by simp; norm_num) (by simp)⟩
  · exfalso
    rw [pageStr_of_not_mem s thF hc] at he
    exact hc ⟨((((w'.im : ℝ) : loopCircle)), (⟨xOfX s (clampBand w'.re), xOfX_mem s _⟩ : Strip s)), he.symm⟩

/-- **The full chart identifies only points of the same fibre.** -/
theorem gF_inj (h : HRegion s) {w w' : ℂ} (hw : w ∈ Kfull) (hw' : w' ∈ Kfull) (he : gF s h w = gF s h w') :
    π w = π w' := by
  have kind : ∀ {z : ℂ}, z ∈ Kfull → (z ∈ Kpage ∧ gF s h z = pageStr s thF (gK s h z)) ∨
      (z ∈ Bstrip ∧ 1 / 4 < z.re ∧ gF s h z = bandLift s z) := by
    intro z hz
    by_cases hr : z.re ≤ 1 / 4
    · have hzK := mem_Kpage_of_le hz hr
      exact Or.inl ⟨hzK, gF_K s h hzK⟩
    · have hzB := mem_Bstrip_of_lt hz (not_le.mp hr)
      exact Or.inr ⟨hzB, not_le.mp hr, gF_B s h hzB⟩
  rcases kind hw with ⟨hK, e1⟩ | ⟨hB, hr, e1⟩ <;> rcases kind hw' with ⟨hK', e2⟩ | ⟨hB', hr', e2⟩
  · rw [e1, e2] at he; exact inj_KK s h hK hK' he
  · rw [e1, e2] at he; exact inj_KB s h hK hB' hr' he
  · rw [e1, e2] at he; exact (inj_KB s h hK' hB hr he.symm).symm
  · rw [e1, e2] at he; exact inj_BB s hB hB' he

/-! ### Surjectivity -/

theorem continuous_levelStr_thF : Continuous (levelStr s thF) :=
  (continuous_levelStr s).comp (continuous_const.prodMk continuous_id)

/-- Every strip coordinate `x ≥ eR θF` is the stretch of a kept coordinate `x₀ ≥ ρ`. -/
theorem exists_levelStr_right {x : ℝ} (hx : eR s thF ≤ x) (hx2 : x < rhoTwo s) :
    ∃ x₀ : ℝ, rho s ≤ x₀ ∧ x₀ < rhoTwo s ∧ levelStr s thF x₀ = x := by
  have hρ := rho_pos s
  have h1 := rho_lt_rhoOne s
  have h12 : rhoOne s < rhoTwo s := by have := rhoOne_sub_rho s; unfold rhoTwo; linarith
  by_cases hx1 : rhoOne s ≤ x
  · exact ⟨x, by linarith, hx2, levelStr_of_ge s thF hx1⟩
  · have hiv := intermediate_value_Icc h1.le (continuous_levelStr_thF s).continuousOn
    rw [levelStr_rho, levelStr_of_ge s thF le_rfl] at hiv
    obtain ⟨x₀, hx₀, hx₀e⟩ := hiv ⟨hx, (not_le.mp hx1).le⟩
    exact ⟨x₀, hx₀.1, by linarith [hx₀.2], hx₀e⟩

/-- Every strip coordinate `x ≤ eL θF` is the stretch of a kept coordinate `x₀ ≤ -ρ`. -/
theorem exists_levelStr_left {x : ℝ} (hx : x ≤ eL s thF) (hx2 : -rhoTwo s < x) :
    ∃ x₀ : ℝ, x₀ ≤ -rho s ∧ -rhoTwo s < x₀ ∧ levelStr s thF x₀ = x := by
  have hρ := rho_pos s
  have h1 := rho_lt_rhoOne s
  have h12 : rhoOne s < rhoTwo s := by have := rhoOne_sub_rho s; unfold rhoTwo; linarith
  by_cases hx1 : x ≤ -rhoOne s
  · exact ⟨x, by linarith, hx2, levelStr_of_le s thF hx1⟩
  · have hiv := intermediate_value_Icc (show -rhoOne s ≤ -rho s by linarith)
      (continuous_levelStr_thF s).continuousOn
    rw [levelStr_neg_rho, levelStr_of_le s thF le_rfl] at hiv
    obtain ⟨x₀, hx₀, hx₀e⟩ := hiv ⟨(not_le.mp hx1).le, hx⟩
    exact ⟨x₀, hx₀.2, by linarith [hx₀.1], hx₀e⟩

/-- **The full chart is onto the page.** -/
theorem gF_surj (h : HRegion s) (p : Page s) : ∃ w ∈ Kfull, gF s h w = p := by
  have kept_of : ∀ y : loopCircle × Strip s, rho s ≤ |(y.2 : ℝ)| → pageChart s y ∈ keptPage s := by
    intro y hy y' hy'
    rw [pageChart_injective s hy']; exact hy
  have via_kept : ∀ k ∈ keptPage s, ∃ w ∈ Kpage, gK s h w = k := by
    intro k hk; rw [← image_gK s h] at hk; exact hk
  by_cases hc : p ∈ range (pageChart s)
  · obtain ⟨⟨ℓ, x⟩, rfl⟩ := hc
    have hxs := x.2
    by_cases hR : eR s thF ≤ (x : ℝ)
    · obtain ⟨x₀, h1, h2, h3⟩ := exists_levelStr_right s hR hxs.2
      have hx₀ : x₀ ∈ Strip s := ⟨by linarith [rho_pos s], h2⟩
      obtain ⟨w, hw, hwe⟩ := via_kept _ (kept_of (ℓ, ⟨x₀, hx₀⟩) (by
        show rho s ≤ |x₀|; rw [abs_of_pos (by linarith [rho_pos s])]; exact h1))
      refine ⟨w, Or.inl hw, ?_⟩
      rw [gF_K s h hw, hwe, pageStr_chart]
      congr 2
      exact Subtype.ext h3
    · by_cases hL : (x : ℝ) ≤ eL s thF
      · obtain ⟨x₀, h1, h2, h3⟩ := exists_levelStr_left s hL hxs.1
        have hx₀ : x₀ ∈ Strip s := ⟨h2, by linarith [rho_pos s]⟩
        obtain ⟨w, hw, hwe⟩ := via_kept _ (kept_of (ℓ, ⟨x₀, hx₀⟩) (by
          show rho s ≤ |x₀|; rw [abs_of_neg (by linarith [rho_pos s])]; linarith))
        refine ⟨w, Or.inl hw, ?_⟩
        rw [gF_K s h hw, hwe, pageStr_chart]
        congr 2
        exact Subtype.ext h3
      · have hiv := intermediate_value_Icc (show (1 / 4 : ℝ) ≤ 3 / 4 by norm_num) (continuous_xOfX s).continuousOn
        rw [xOfX_left, xOfX_right] at hiv
        obtain ⟨X, hX, hXe⟩ := hiv ⟨(not_le.mp hL).le, (not_le.mp hR).le⟩
        obtain ⟨Y, hY0, hY1, hYe⟩ := lift_rep ℓ
        have hB : (⟨X, Y⟩ : ℂ) ∈ Bstrip := ⟨hX.1, hX.2, hY0, hY1.le⟩
        refine ⟨⟨X, Y⟩, Or.inr hB, ?_⟩
        rw [gF_B s h hB]
        unfold bandLift bandPiece
        congr 2
        apply Subtype.ext
        show xOfX s (clampBand X) = x
        rw [clampBand_val hX.1 hX.2]; exact hXe
  · have hk : p ∈ keptPage s := fun y hy => absurd ⟨y, hy⟩ hc
    obtain ⟨w, hw, hwe⟩ := via_kept p hk
    exact ⟨w, Or.inl hw, by rw [gF_K s h hw, hwe, pageStr_of_not_mem s thF hc]⟩

/-! ### The descended full chart -/

/-- **The full source chart on the torus** (minus the corner disk at `c₀`). -/
def Afull (h : HRegion s) : π '' Kfull → Page s :=
  (exists_descend isCompact_Kfull (gF s h) (continuousOn_gF s h) (gF_fib s h)).choose

theorem continuous_Afull (h : HRegion s) : Continuous (Afull s h) :=
  (exists_descend isCompact_Kfull (gF s h) (continuousOn_gF s h) (gF_fib s h)).choose_spec.1

theorem Afull_π (h : HRegion s) {w : ℂ} (hw : w ∈ Kfull) : Afull s h ⟨π w, w, hw, rfl⟩ = gF s h w :=
  (exists_descend isCompact_Kfull (gF s h) (continuousOn_gF s h) (gF_fib s h)).choose_spec.2 w hw

theorem Afull_injective (h : HRegion s) : Function.Injective (Afull s h) := by
  rintro ⟨_, w, hw, rfl⟩ ⟨_, w', hw', rfl⟩ he
  rw [Afull_π s h hw, Afull_π s h hw'] at he
  exact Subtype.ext (gF_inj s h hw hw' he)

theorem Afull_surjective (h : HRegion s) : Function.Surjective (Afull s h) := by
  intro p
  obtain ⟨w, hw, rfl⟩ := gF_surj s h p
  exact ⟨⟨π w, w, hw, rfl⟩, Afull_π s h hw⟩

instance : CompactSpace (π '' Kfull) :=
  isCompact_iff_compactSpace.mp (isCompact_Kfull.image TorusCore.continuous_π)

/-- **The full source chart as a homeomorphism** from the torus minus the corner disk at `c₀` onto the page. -/
def AfullHomeo (h : HRegion s) : π '' Kfull ≃ₜ Page s :=
  (continuous_Afull s h).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (Afull s h) ⟨Afull_injective s h, Afull_surjective s h⟩)

theorem AfullHomeo_apply (h : HRegion s) (x : π '' Kfull) : AfullHomeo s h x = Afull s h x := rfl

/-- On the kept part the full chart is the stretched kept chart. -/
theorem AfullHomeo_kept (h : HRegion s) {w : ℂ} (hw : w ∈ Kpage) :
    AfullHomeo s h ⟨π w, w, Or.inl hw, rfl⟩ = pageStr s thF (gK s h w) := by
  rw [AfullHomeo_apply, Afull_π s h (Or.inl hw), gF_K s h hw]

/-- On the band column the full chart is the band chart. -/
theorem AfullHomeo_band (h : HRegion s) {w : ℂ} (hw : w ∈ Bstrip) :
    AfullHomeo s h ⟨π w, w, Or.inr hw, rfl⟩ = bandLift s w := by
  rw [AfullHomeo_apply, Afull_π s h (Or.inr hw), gF_B s h hw]

/-! ### The shear `W`: the full chart onto the floor-chart model surface -/

theorem exists_rep (z : ℂ) (a b : ℝ) :
    ∃ z' : ℂ, π z' = π z ∧ a ≤ z'.re ∧ z'.re < a + 1 ∧ b ≤ z'.im ∧ z'.im < b + 1 := by
  obtain ⟨x0, hx0, hx1, k, hk⟩ := frac_rep (z.re - a)
  obtain ⟨y0, hy0, hy1, l, hl⟩ := frac_rep (z.im - b)
  refine ⟨⟨a + x0, b + y0⟩, ?_, show a ≤ a + x0 by linarith, show a + x0 < a + 1 by linarith,
    show b ≤ b + y0 by linarith, show b + y0 < b + 1 by linarith⟩
  apply TorusCore.π_eq_π_iff.mpr
  refine ⟨-k, -l, Complex.ext ?_ ?_⟩ <;> simp <;> linarith

theorem rep_eq {w v : ℂ} (he : π w = π v) : ∃ m n : ℤ, w.re = v.re + m ∧ w.im = v.im + n := by
  obtain ⟨m, n, hmn⟩ := TorusCore.π_eq_π_iff.mp he
  exact ⟨m, n, by rw [hmn]; simp, by rw [hmn]; simp⟩

theorem int_eq_zero_of {m : ℤ} (h1 : (m : ℝ) < 1) (h2 : -1 < (m : ℝ)) : m = 0 := by
  have h1' : m < 1 := by exact_mod_cast h1
  have h2' : -1 < m := by exact_mod_cast h2
  omega

theorem ball_c0_bounds {v : ℂ} (hv : v ∈ ball OutsideCells.Target.c0 (1 / 40)) :
    |v.re| < 1 / 40 ∧ |v.im - 3 / 4| < 1 / 40 := by
  rw [mem_ball, dist_eq_norm] at hv
  have h1 := Complex.abs_re_le_norm (v - OutsideCells.Target.c0)
  have h2 := Complex.abs_im_le_norm (v - OutsideCells.Target.c0)
  simp only [Complex.sub_re, Complex.sub_im, OutsideCells.Target.c0, sub_zero] at h1 h2 hv
  exact ⟨by linarith, by linarith⟩

/-- **The torus region of the full chart is the torus minus the open corner disk at `c₀`.** -/
theorem image_Kfull_eq : π '' Kfull = (π '' ball OutsideCells.Target.c0 (1 / 40))ᶜ := by
  ext x; constructor
  · rintro ⟨w, hw, rfl⟩ ⟨v, hv, hve⟩
    obtain ⟨m, n, hm, hn⟩ := rep_eq hve.symm
    obtain ⟨hvr, hvi⟩ := ball_c0_bounds hv
    obtain ⟨a1, a2, a3, a4⟩ := Kfull_bounds hw
    have hm0 : m = 0 := int_eq_zero_of (by linarith [abs_lt.mp hvr]) (by linarith [abs_lt.mp hvr])
    have hn0 : n = 0 := int_eq_zero_of (by linarith [abs_lt.mp hvi]) (by linarith [abs_lt.mp hvi])
    subst hm0 hn0
    have hwv : w = v := Complex.ext (by simpa using hm) (by simpa using hn)
    subst hwv
    rcases hw with (h1 | ⟨-, h2⟩) | hB
    · have := h1.2.2.2; linarith [abs_lt.mp hvi]
    · exact h2 hv
    · have := hB.1; linarith [abs_lt.mp hvr]
  · intro hx
    obtain ⟨z, rfl⟩ := TorusCore.π_surjective x
    obtain ⟨z', hz'e, h1, h2, h3, h4⟩ := exists_rep z (-1 / 4) 0
    rw [← hz'e] at hx ⊢
    refine ⟨z', ?_, rfl⟩
    by_cases hr : 1 / 4 ≤ z'.re
    · exact Or.inr ⟨hr, by linarith, h3, by linarith⟩
    · refine Or.inl (mem_Kpage_of h1 (not_le.mp hr).le h3 (by linarith) ?_)
      by_contra hlt
      exact hx ⟨z', by rw [mem_ball, dist_eq_norm]; exact not_le.mp hlt, rfl⟩

/-- **The floor-chart model surface is the torus minus the open corner disk at `0`.** -/
theorem torSurf_eq : TorusCore.torSurf = (π '' ball 0 (1 / 40))ᶜ := by
  ext x; constructor
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) ⟨v, hv, hve⟩
    · obtain ⟨m, n, hm, hn⟩ := rep_eq hve.symm
      rw [mem_ball, dist_zero_right] at hv
      have hvr := abs_lt.mp ((Complex.abs_re_le_norm v).trans_lt hv)
      have hvi := abs_lt.mp ((Complex.abs_im_le_norm v).trans_lt hv)
      obtain ⟨h1, h2, h3⟩ := hw
      have hm0 : m = 0 := int_eq_zero_of (by linarith [abs_le.mp h1]) (by linarith [abs_le.mp h1])
      have hn0 : n = 0 := int_eq_zero_of (by linarith [abs_le.mp h2]) (by linarith [abs_le.mp h2])
      subst hm0 hn0
      have hwv : w = v := Complex.ext (by simpa using hm) (by simpa using hn)
      subst hwv
      have hsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      nlinarith [norm_nonneg w]
    · obtain ⟨m, n, hm, -⟩ := rep_eq hve.symm
      rw [mem_ball, dist_zero_right] at hv
      have hvr := abs_lt.mp ((Complex.abs_re_le_norm v).trans_lt hv)
      obtain ⟨h1, h2⟩ := hw
      rcases le_or_gt m 0 with hm0 | hm0
      · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
        linarith
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
        linarith
  · intro hx
    obtain ⟨z, rfl⟩ := TorusCore.π_surjective x
    obtain ⟨z', hz'e, h1, h2, h3, h4⟩ := exists_rep z (-1 / 4) (-1 / 2)
    rw [← hz'e] at hx ⊢
    by_cases hr : 1 / 4 ≤ z'.re
    · exact Or.inr ⟨z', ⟨hr, by linarith⟩, rfl⟩
    · refine Or.inl ⟨z', ⟨abs_le.mpr ⟨by linarith, (not_le.mp hr).le⟩, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩, rfl⟩
      by_contra hlt
      apply hx
      refine ⟨z', ?_, rfl⟩
      rw [mem_ball, dist_zero_right]
      have hsq : ‖z'‖ ^ 2 = z'.re ^ 2 + z'.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      by_contra hge
      nlinarith [norm_nonneg z', not_lt.mp hge]

variable (kW : ℤ)

theorem Wsh_π (z : ℂ) : Wsh s kW (π z) = π (z + ((Gsh s kW z.re : ℝ) : ℂ) * Complex.I) := by
  rw [Wsh, TorusCore.vShearTor_π]; rfl

theorem Gsh_corner {x : ℝ} (h1 : -1 / 40 ≤ x) (h2 : x ≤ 1 / 40) : Gsh s kW x = 1 / 4 := by
  rw [Gsh_eq s kW (by linarith) (by linarith), G0_corner s kW h1 h2]

/-- **The shear carries the corner disk at `c₀` onto the corner disk at `0`.** -/
theorem Wsh_image_ball : Wsh s kW '' (π '' ball OutsideCells.Target.c0 (1 / 40)) = π '' ball 0 (1 / 40) := by
  ext x; constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨hvr, -⟩ := ball_c0_bounds hv
    rw [Wsh_π, Gsh_corner s kW (by linarith [abs_lt.mp hvr]) (by linarith [abs_lt.mp hvr])]
    refine ⟨v - OutsideCells.Target.c0, ?_, ?_⟩
    · rw [mem_ball, dist_zero_right, ← dist_eq_norm]; exact hv
    · apply TorusCore.π_eq_π_iff.mpr
      refine ⟨0, -1, ?_⟩
      apply Complex.ext
      · simp [OutsideCells.Target.c0]
      · simp [OutsideCells.Target.c0]; ring
  · rintro ⟨u, hu, rfl⟩
    have hur : |u.re| < 1 / 40 := by
      rw [mem_ball, dist_zero_right] at hu; exact (Complex.abs_re_le_norm u).trans_lt hu
    refine ⟨π (u + OutsideCells.Target.c0), ⟨u + OutsideCells.Target.c0, ?_, rfl⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_right, ← dist_zero_right]; exact hu
    · have hre : (u + OutsideCells.Target.c0).re = u.re := by simp [OutsideCells.Target.c0]
      rw [Wsh_π, hre, Gsh_corner s kW (by linarith [abs_lt.mp hur]) (by linarith [abs_lt.mp hur])]
      apply TorusCore.π_eq_π_iff.mpr
      refine ⟨0, 1, ?_⟩
      apply Complex.ext
      · simp [OutsideCells.Target.c0]
      · simp [OutsideCells.Target.c0]; ring

/-- **The shear carries the torus region of the full chart onto the floor-chart model surface.** -/
theorem Wsh_image_Kfull : Wsh s kW '' (π '' Kfull) = TorusCore.torSurf := by
  rw [image_Kfull_eq, Set.image_compl_eq (Wsh s kW).bijective, Wsh_image_ball, torSurf_eq]

/-- **The full source chart** `A : Page ≃ₜ torSurf`: the inverse of the descended chart, followed by the shear `W`. -/
def Achart (h : HRegion s) : Page s ≃ₜ TorusCore.torSurf :=
  (AfullHomeo s h).symm.trans (((Wsh s kW).image (π '' Kfull)).trans (Homeomorph.setCongr (Wsh_image_Kfull s kW)))

theorem Achart_eq (h : HRegion s) {p : Page s} {x : π '' Kfull} (hx : Afull s h x = p) :
    (Achart s kW h p : Tor) = Wsh s kW x := by
  have hs : (AfullHomeo s h).symm p = x := by rw [Homeomorph.symm_apply_eq, AfullHomeo_apply, hx]
  unfold Achart
  rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hs]
  rfl

theorem Afull_kept' (h : HRegion s) {x : Tor} (hx : x ∈ π '' Kpage) (hx' : x ∈ π '' Kfull) :
    Afull s h ⟨x, hx'⟩ = pageStr s thF (Gtor s h ⟨x, hx⟩) := by
  obtain ⟨w, hw, rfl⟩ := hx
  rw [Afull_π s h (Or.inl hw), gF_K s h hw, Gtor_π s h hw]

/-- **The full chart carries the stretched normalized pants map to the floor chart.** -/
theorem Achart_lamN (h : HRegion s) {q : ℂ} (hq : q ∈ refPants) :
    (Achart s kW h (pageStr s thF (lamN s kW h q)) : Tor) = TorusCore.floorChart (lnInv s q) := by
  have hm := lam_mem s kW hq
  have hm' : (Wsh s kW).symm (TorusCore.floorChart (lnInv s q)) ∈ π '' Kfull := image_mono subset_union_left hm
  rw [Achart_eq s kW h (x := ⟨_, hm'⟩) (by rw [lamN_of_mem s kW h hq]; exact Afull_kept' s h hm hm')]
  exact (Wsh s kW).apply_symm_apply _

end Poincare4D.ActualBoundaryPsi
