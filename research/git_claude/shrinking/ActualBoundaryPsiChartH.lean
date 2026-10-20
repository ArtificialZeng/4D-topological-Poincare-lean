import ActualBoundaryPsiStripH
import ActualBoundaryPsiForcedBand
import ActualBoundaryPsiOutsideArcs

/-!
# E2.7f: the explicit Hopf-annulus chart (torus model to source page)

Same task (CL-ACTUAL-BOUNDARY-PSI), `E2-SOURCE-CHART-DESIGN.md` step 2. In the unsheared torus coordinates `A'`
(`A = W ∘ A'`, `W` a vertical shear), the kept Hopf annulus is the explicit rectangle `[-1/4, 1/4] × [0, Yhi]`.
* the height `Y` is the loop parameter of the strip: `σ = sigA (2Y)`;
* the abscissa `X` is a piecewise-linear chart `kHinv` of the kept meridian angle, with
  `-1/4 ↦ π/2 + ρ/2` (the right kept edge), `1/8 ↦ 2π`, `1/4 ↦ 5π/2 - ρ/2` (the left kept edge).

* `pageChart_hopf'`: the strip on the local arc in Hopf coordinates on the WHOLE strip `|x| < 2ρ` (before the bend).
* `hChartInv`, with continuity, injectivity, membership in the kept page, and the two edge values: the vertical sides
  are the kept band edges `pageChart (Y, ±ρ)`.

Not claimed: the band and outside pieces, the shear, the chart `A`, `Λ_n`, E2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology
open DifferentialGeometry.Topology
open Poincare4D.CoreFramedTubeBridge
open GeneratorCompressionDisk GeneratorAnnulusCut GeneratorSeifertSurface
open Poincare4D.BoundaryPeriodicLocal

variable (s : Bool)

/-! ### The whole strip in Hopf coordinates -/

theorem rhoTwo_lt_gap : rhoTwo s < gap := by
  have h1 := rhoTwo_le_periodic s
  have h2 := ExplicitPeriodicTube.radius_lt_width s
  have h3 : BoundaryPeriodicFamily.width ≤ gap / 2 := min_le_left _ _
  have := gap_pos
  linarith

theorem sigma_mem_strip (t : unitInterval) (x : Strip s) :
    (localCoordinates s (longitudinal s t, (x : ℝ), 0)).1 ∈ Icc (-gap) gap :=
  sigma_mem_of_between s _ _ 0 (longitudinal_mem s t)
    (by have h1 := x.2.1; have h2 := x.2.2; rw [abs_lt]; constructor <;> linarith [rhoTwo_lt_gap s])

/-- **The strip on the local arc is the library ribbon coordinates**, on the whole strip. -/
theorem pageChart_local' (t : unitInterval) (x : Strip s) :
    pageChart s ((((t : ℝ) / 2 : ℝ) : loopCircle), x) =
      annulusPage s (ribbonCoordinates s (longitudinal s t) x (sigma_mem_strip s t x)) := by
  apply Subtype.ext
  apply Subtype.ext
  have he := annulusMap_ribbon s (longitudinal s t) x (sigma_mem_strip s t x)
  change (annulusMap s (ribbonCoordinates s (longitudinal s t) x (sigma_mem_strip s t x))).val = _ at he
  change (BoundaryPeriodicFamily.periodicFamily s
      (((((t : ℝ) / 2 : ℝ) : loopCircle)), (⟨(x : ℝ), ?_⟩, 0)) : GlobalSelfPlumbing.Space s) =
    GlobalSelfPlumbing.localInclusion s (annulusMap s _).val
  rw [BoundaryPeriodicSeamInjectivity.periodicFamily_local_time]
  exact (congrArg (GlobalSelfPlumbing.localInclusion s) he).symm

/-- **The whole strip crosses the Hopf annulus radially before the bend.** -/
theorem pageChart_hopf' (t : unitInterval) (x : Strip s) (hb : s = true → (x : ℝ) / 2 ≤ sigA s t) :
    ∃ hσ : sigA s t ∈ Icc (-gap) gap,
      pageChart s ((((t : ℝ) / 2 : ℝ) : loopCircle), x) =
        annulusPage s (hopfPt ⟨sigA s t, hσ⟩ (Real.pi / 2 + (x : ℝ) / 2)) := by
  have h := localCoordinates_zero s (longitudinal s t, (x : ℝ))
  rw [baseHomeomorph_strip s t hb] at h
  have h1 : (localCoordinates s (longitudinal s t, (x : ℝ), 0)).1 = sigA s t := h.1
  have h2 : (localCoordinates s (longitudinal s t, (x : ℝ), 0)).2.1 = Real.pi / 2 + (x : ℝ) / 2 := h.2
  have hσ : sigA s t ∈ Icc (-gap) gap := h1 ▸ sigma_mem_strip s t x
  refine ⟨hσ, ?_⟩
  rw [pageChart_local' s t x]
  congr 1
  exact Prod.ext (Subtype.ext h1) (by
    change Circle.exp (localCoordinates s (longitudinal s t, (x : ℝ), 0)).2.1 = _
    rw [h2]; rfl)

/-! ### The height chart -/

/-- The loop parameter of the strip at Hopf height `σ` (inverse of `σ = sigA (2Y)`). -/
def ellH (σ : ℝ) : ℝ := if s then (gap - σ) / (2 * (Real.pi + 2 * gap)) else (1 - σ / gap) / 4

theorem sigA_two_ellH (σ : ℝ) : sigA s (2 * ellH s σ) = σ := by
  have hg := gap_pos
  have hp := Real.pi_pos
  unfold sigA ellH
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]; field_simp; ring
  · simp only [↓reduceIte]; field_simp; ring

theorem ellH_sigA (t : ℝ) : ellH s (sigA s t) = t / 2 := by
  have hg := gap_pos
  have hp := Real.pi_pos
  unfold sigA ellH
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]; field_simp; ring
  · simp only [↓reduceIte]; field_simp; ring

/-! ### The angle chart -/

/-- The piecewise-linear inverse angle chart of the kept meridian arc. -/
def kHinv (X : ℝ) : ℝ :=
  if X ≤ 1 / 8 then (Real.pi / 2 + rho s / 2) + (X + 1 / 4) / (3 / 8) * (3 * Real.pi / 2 - rho s / 2)
  else 2 * Real.pi + (X - 1 / 8) / (1 / 8) * (Real.pi / 2 - rho s / 2)

theorem rho_lt_pi_chart : rho s < Real.pi := by
  have := rho_lt_eighth s; linarith [Real.two_le_pi]

theorem continuous_kHinv : Continuous (kHinv s) := by
  unfold kHinv
  apply Continuous.if_le
  · fun_prop
  · fun_prop
  · fun_prop
  · fun_prop
  · intro X hX; rw [hX]; ring

theorem kHinv_left : kHinv s (-1 / 4) = Real.pi / 2 + rho s / 2 := by
  unfold kHinv; rw [ite_eq_left (by norm_num)]; ring

theorem kHinv_right : kHinv s (1 / 4) = 5 * Real.pi / 2 - rho s / 2 := by
  unfold kHinv; rw [ite_eq_right (by norm_num)]; ring

theorem kHinv_mid : kHinv s (1 / 8) = 2 * Real.pi := by
  unfold kHinv; rw [ite_eq_left le_rfl]; ring

theorem kHinv_strictMonoOn : StrictMonoOn (kHinv s) (Icc (-1 / 4) (1 / 4)) := by
  have hp := Real.pi_pos
  have hr := rho_lt_pi_chart s
  have hr0 := rho_pos s
  intro X hX X' hX' hlt
  unfold kHinv
  by_cases h1 : X ≤ 1 / 8 <;> by_cases h2 : X' ≤ 1 / 8
  · rw [ite_eq_left h1, ite_eq_left h2]
    have : 0 < 3 * Real.pi / 2 - rho s / 2 := by linarith
    have := mul_lt_mul_of_pos_right (show (X + 1 / 4) / (3 / 8) < (X' + 1 / 4) / (3 / 8) by
      apply div_lt_div_of_pos_right _ (by norm_num); linarith) this
    linarith
  · rw [ite_eq_left h1, ite_eq_right h2]
    have hd : 0 ≤ 3 * Real.pi / 2 - rho s / 2 := by linarith
    have e1 : (X + 1 / 4) / (3 / 8) * (3 * Real.pi / 2 - rho s / 2) ≤ 1 * (3 * Real.pi / 2 - rho s / 2) :=
      mul_le_mul_of_nonneg_right ((div_le_one (by norm_num)).mpr (by linarith)) hd
    have e2 : 0 < (X' - 1 / 8) / (1 / 8) * (Real.pi / 2 - rho s / 2) :=
      mul_pos (div_pos (by linarith) (by norm_num)) (by linarith)
    linarith
  · exact absurd (hlt.le.trans h2) h1
  · rw [ite_eq_right h1, ite_eq_right h2]
    have : 0 < Real.pi / 2 - rho s / 2 := by linarith
    have := mul_lt_mul_of_pos_right (show (X - 1 / 8) / (1 / 8) < (X' - 1 / 8) / (1 / 8) by
      apply div_lt_div_of_pos_right _ (by norm_num); linarith) this
    linarith

theorem kHinv_mem {X : ℝ} (hX : X ∈ Icc (-1 / 4 : ℝ) (1 / 4)) :
    Real.pi / 2 + rho s / 2 ≤ kHinv s X ∧ kHinv s X ≤ 5 * Real.pi / 2 - rho s / 2 := by
  constructor
  · rw [← kHinv_left]; exact (kHinv_strictMonoOn s).monotoneOn ⟨le_rfl, by norm_num⟩ hX hX.1
  · rw [← kHinv_right]; exact (kHinv_strictMonoOn s).monotoneOn hX ⟨by norm_num, le_rfl⟩ hX.2

/-! ### The Hopf chart -/

/-- The clamped Hopf height of the torus height `Y`. -/
def sigY (Y : ℝ) : Icc (-gap) gap :=
  ⟨max (-gap) (min gap (sigA s (2 * Y))), le_max_left _ _, max_le (by linarith [gap_pos]) (min_le_left _ _)⟩

theorem continuous_sigY : Continuous (sigY s) := by
  apply Continuous.subtype_mk
  unfold sigA
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem sigY_val {Y : ℝ} (h : sigA s (2 * Y) ∈ Icc (-gap) gap) : ((sigY s Y : Icc (-gap) gap) : ℝ) = sigA s (2 * Y) := by
  show max (-gap) (min gap (sigA s (2 * Y))) = _
  rw [min_eq_right h.2, max_eq_right h.1]

/-- **The Hopf chart** (torus model to page). -/
def hChartInv (p : ℝ × ℝ) : Page s := annulusPage s (sigY s p.2, Circle.exp (kHinv s p.1))

theorem continuous_annulusPage : Continuous (annulusPage s) :=
  (annulusInclusion s).continuous.subtype_mk _

theorem continuous_hChartInv : Continuous (hChartInv s) := by
  unfold hChartInv
  exact (continuous_annulusPage s).comp (((continuous_sigY s).comp continuous_snd).prodMk
    (Circle.exp.continuous.comp ((continuous_kHinv s).comp continuous_fst)))

theorem annulusPage_injective : Function.Injective (annulusPage s) := by
  intro a b h
  exact (isClosedEmbedding_annulusInclusion s).injective (congrArg Subtype.val h)

theorem sigA_injective : Function.Injective (sigA s) := by
  intro a b h
  have hg := gap_pos
  have hp := Real.pi_pos
  unfold sigA at h
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    have : gap * (a - b) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · linarith
  · simp only [↓reduceIte] at h
    have : (a - b) * (Real.pi + 2 * gap) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · linarith

/-- The valid heights: the height chart stays in the annulus. -/
def validY (Y : ℝ) : Prop := sigA s (2 * Y) ∈ Icc (-gap) gap

theorem hChartInv_injOn {p q : ℝ × ℝ} (hp : p.1 ∈ Icc (-1 / 4 : ℝ) (1 / 4)) (hq : q.1 ∈ Icc (-1 / 4 : ℝ) (1 / 4))
    (hpY : validY s p.2) (hqY : validY s q.2) (h : hChartInv s p = hChartInv s q) : p = q := by
  have h' := annulusPage_injective s h
  have h1 := congrArg (fun a : Annulus => (a.1 : ℝ)) h'
  have h2 := congrArg (fun a : Annulus => a.2) h'
  simp only at h1 h2
  rw [sigY_val s hpY, sigY_val s hqY] at h1
  have hY : p.2 = q.2 := by
    have := sigA_injective s h1; linarith
  have hk1 := kHinv_mem s hp
  have hk2 := kHinv_mem s hq
  have hr := rho_pos s
  have hX : kHinv s p.1 = kHinv s q.1 := by
    have he : Complex.exp ((kHinv s p.1 : ℂ) * Complex.I) = Complex.exp ((kHinv s q.1 : ℂ) * Complex.I) := by
      have := congrArg (fun c : Circle => (c : ℂ)) h2
      simpa only [Circle.coe_exp] using this
    apply OutsideCells.eq_of_exp_I_eq he
    rw [abs_lt]; constructor <;> linarith
  have := (kHinv_strictMonoOn s).injOn hp hq hX
  exact Prod.ext this hY

/-! ### The two vertical sides are the kept band edges -/

/-- The local strip time of a torus height. -/
def tOfY {Y : ℝ} (h0 : 0 ≤ Y) (h1 : Y ≤ 1 / 2) : unitInterval := ⟨2 * Y, by constructor <;> linarith⟩

theorem loop_tOfY {Y : ℝ} (h0 : 0 ≤ Y) (h1 : Y ≤ 1 / 2) :
    ((((tOfY h0 h1 : unitInterval) : ℝ) / 2 : ℝ) : loopCircle) = ((Y : ℝ) : loopCircle) := by
  congr 1; show 2 * Y / 2 = Y; ring

theorem hChartInv_right_edge {Y : ℝ} (h0 : 0 ≤ Y) (h1 : Y ≤ 1 / 2) (hv : validY s Y)
    (hb : s = true → rho s / 2 ≤ sigA s (2 * Y)) :
    hChartInv s (-1 / 4, Y) = pageChart s (((Y : ℝ) : loopCircle), rightEdge s) := by
  obtain ⟨hσ, he⟩ := pageChart_hopf' s (tOfY h0 h1) (rightEdge s) hb
  rw [loop_tOfY] at he
  rw [he]
  unfold hChartInv hopfPt
  congr 1
  refine Prod.ext (Subtype.ext (sigY_val s hv)) ?_
  show Circle.exp (kHinv s (-1 / 4)) = Circle.exp (Real.pi / 2 + rho s / 2)
  rw [kHinv_left]

theorem hChartInv_left_edge {Y : ℝ} (h0 : 0 ≤ Y) (h1 : Y ≤ 1 / 2) (hv : validY s Y)
    (hb : s = true → -rho s / 2 ≤ sigA s (2 * Y)) :
    hChartInv s (1 / 4, Y) = pageChart s (((Y : ℝ) : loopCircle), leftEdge s) := by
  obtain ⟨hσ, he⟩ := pageChart_hopf' s (tOfY h0 h1) (leftEdge s) (by
    intro hs; have := hb hs; show -rho s / 2 ≤ _; exact this)
  rw [loop_tOfY] at he
  rw [he]
  unfold hChartInv hopfPt
  congr 1
  refine Prod.ext (Subtype.ext (sigY_val s hv)) ?_
  show Circle.exp (kHinv s (1 / 4)) = Circle.exp (Real.pi / 2 + -rho s / 2)
  rw [kHinv_right, show 5 * Real.pi / 2 - rho s / 2 = Real.pi / 2 + -rho s / 2 + 2 * Real.pi by ring,
    Circle.exp_add_two_pi]

/-! ### The band piece -/

/-- The strip coordinate of the band abscissa `X ∈ [1/4, 3/4]`: the inverse of `X = bandX (2π - arccos (x/ρ))`. -/
def xOfX (X : ℝ) : ℝ := rho s * Real.cos (2 * Real.pi - TorusCore.bandXinv X)

theorem continuous_xOfX : Continuous (xOfX s) := by
  unfold xOfX TorusCore.bandXinv; fun_prop

theorem bandXinv_mem {X : ℝ} (hX : X ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    vR thF ≤ 2 * Real.pi - TorusCore.bandXinv X ∧ 2 * Real.pi - TorusCore.bandXinv X ≤ Real.pi - vL thF := by
  have hs := TorusCore.sI_lt_sIII
  have h1 : TorusCore.sI ≤ TorusCore.bandXinv X := by
    unfold TorusCore.bandXinv; nlinarith [hX.1]
  have h2 : TorusCore.bandXinv X ≤ TorusCore.sIII := by
    unfold TorusCore.bandXinv; nlinarith [hX.2]
  exact band_range_iff.mpr ⟨by linarith, by linarith⟩

theorem abs_xOfX_le (X : ℝ) : |xOfX s X| ≤ rho s := by
  unfold xOfX
  rw [abs_mul, abs_of_pos (rho_pos s)]
  exact mul_le_of_le_one_right (rho_pos s).le (Real.abs_cos_le_one _)

theorem xOfX_mem (X : ℝ) : xOfX s X ∈ Ioo (-rhoTwo s) (rhoTwo s) := by
  have := abs_xOfX_le s X
  have hr := rho_pos s
  rw [abs_le] at this
  constructor <;> unfold rhoTwo <;> linarith

theorem xOfX_strictMonoOn : StrictMonoOn (xOfX s) (Icc (1 / 4) (3 / 4)) := by
  intro X hX X' hX' hlt
  have h := bandXinv_mem hX
  have h' := bandXinv_mem hX'
  have hR := vR_thF_mem
  have hL := vL_thF_mem
  have hs := TorusCore.sI_lt_sIII
  have hb : TorusCore.bandXinv X < TorusCore.bandXinv X' := by
    unfold TorusCore.bandXinv; nlinarith
  unfold xOfX
  apply mul_lt_mul_of_pos_left _ (rho_pos s)
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

theorem xOfX_left : xOfX s (1 / 4) = eL s thF := by
  unfold xOfX eL
  rw [show TorusCore.bandXinv (1 / 4) = TorusCore.sI by unfold TorusCore.bandXinv; ring]
  rw [show 2 * Real.pi - TorusCore.sI = Real.pi - vL thF by unfold TorusCore.sI vL; rw [thF_eq]; ring,
    Real.cos_pi_sub]; ring

theorem xOfX_right : xOfX s (3 / 4) = eR s thF := by
  unfold xOfX eR
  rw [show TorusCore.bandXinv (3 / 4) = TorusCore.sIII by unfold TorusCore.bandXinv; ring]
  rw [show 2 * Real.pi - TorusCore.sIII = vR thF by unfold TorusCore.sIII vR; rw [thF_eq]; ring]

/-- **The band piece** (torus model to page). -/
def bandPiece (p : Icc (1 / 4 : ℝ) (3 / 4) × loopCircle) : Page s :=
  pageChart s (p.2, ⟨xOfX s p.1, xOfX_mem s p.1⟩)

theorem continuous_bandPiece : Continuous (bandPiece s) := by
  unfold bandPiece
  have hc : Continuous (fun p : Icc (1 / 4 : ℝ) (3 / 4) × loopCircle =>
      ((p.2, ⟨xOfX s p.1, xOfX_mem s p.1⟩) : loopCircle × Strip s)) :=
    continuous_snd.prodMk (((continuous_xOfX s).comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _)
  exact (isOpenEmbedding_pageChart s).continuous.comp hc

theorem bandPiece_injective : Function.Injective (bandPiece s) := by
  intro p q h
  have h' := Prod.ext_iff.mp (pageChart_injective s h)
  have hx : xOfX s p.1 = xOfX s q.1 := congrArg Subtype.val h'.2
  exact Prod.ext (Subtype.ext ((xOfX_strictMonoOn s).injOn p.1.2 q.1.2 hx)) h'.1

/-- The stretched kept edges are the band edges. -/
theorem pageStr_leftEdge (ℓ : loopCircle) :
    pageStr s thF (pageChart s (ℓ, leftEdge s)) = bandPiece s (⟨1 / 4, by norm_num, by norm_num⟩, ℓ) := by
  rw [pageStr_chart]
  unfold bandPiece
  congr 2
  apply Subtype.ext
  show levelStr s thF (-rho s) = xOfX s (1 / 4)
  rw [levelStr_neg_rho, xOfX_left]

theorem pageStr_rightEdge (ℓ : loopCircle) :
    pageStr s thF (pageChart s (ℓ, rightEdge s)) = bandPiece s (⟨3 / 4, by norm_num, by norm_num⟩, ℓ) := by
  rw [pageStr_chart]
  unfold bandPiece
  congr 2
  apply Subtype.ext
  show levelStr s thF (rho s) = xOfX s (3 / 4)
  rw [levelStr_rho, xOfX_right]

end Poincare4D.ActualBoundaryPsi
