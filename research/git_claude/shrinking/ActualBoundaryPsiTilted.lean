import ActualBoundaryPsiSourceSlab

/-!
# E1.2′: the tilted source slab under the horizontal target levels

Same task, small boundary at `ρ = smallRadius (tubeRadius (sgn s))` (radius consumer `b9979d321`). On every horizontal
target level `θ ∈ [1/4, 2π - 1/4]` the target tube is two horizontal `arcMap` cross-sections: arc III at chart parameter
`2π - vR θ` and arc I at `π + vL θ` (`rL = true`). Here
`vR θ = (θ - π + 3/4)/4` and `vL θ = (θ - π - 3/4)/4`.
So the matching source level surface meets the small tube boundary in two DIFFERENT meridian circles.
* right (cap `w = +ρ`) at the tube point `ρ e^{i vR}`;
* left (cap `w = -ρ`) at `-ρ e^{-i vL}`.
Its heights are therefore different: `ρ sin vR` and `ρ sin vL`.

This file builds that tilted slab over the kept page. Its points are flow points
`boundaryAction (pageHgt θ p̄, p̄)` at the stretched page point `p̄ = pageStr θ p`.
* `continuous_of_openChart_paste`: pasting through an open chart with compact support.
* `pageChart`: the real page strip of the tube is an open chart of the library Seifert page.
* `str`, `hgt`: the explicit level stretch and level height. Both are supported in `|x| ≤ 7ρ/4`.
* the slab point formulas on the two strips, the seams with the two meridian circles, and the far region (pure flow);
  continuity; injectivity on `levelRange × kept page`; avoidance of the open small tube.

Not claimed: the target-side level map `Λ_θ`, the planar disk map, the slab image, the window E2, the gluing, ψ.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualFilledCutBallBoundary
open Poincare4D.ActualCofaceSmallRadiusTransport
open Poincare4D.CoreFramedTubeBridge

/-! ### Pasting through an open chart -/

/-- A family of maps that is a continuous chart formula on an open chart and a continuous default off a compact part of
the chart is continuous. -/
theorem continuous_of_openChart_paste {T X Y Z : Type*} [TopologicalSpace T] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [T2Space X] {j : Y → X} (hj : IsOpenEmbedding j)
    {K : Set Y} (hK : IsCompact K) {F : T × X → Z} {g : T × Y → Z} (hg : Continuous g)
    {f₀ : T × X → Z} (hf₀ : Continuous f₀)
    (hFj : ∀ t y, F (t, j y) = g (t, y)) (hFout : ∀ t x, x ∉ j '' K → F (t, x) = f₀ (t, x)) :
    Continuous F := by
  have hjprod : IsOpenEmbedding (Prod.map (id : T → T) j) :=
    (Homeomorph.refl T).isOpenEmbedding.prodMap hj
  have hcomp : Continuous (F ∘ Prod.map id j) := hg.congr (fun p => (hFj p.1 p.2).symm)
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t, x⟩
  by_cases hx : x ∈ range j
  · obtain ⟨y, rfl⟩ := hx
    exact hjprod.continuousAt_iff.mp (hcomp.continuousAt (x := (t, y)))
  · have hxK : x ∉ j '' K := fun hm => hx ((image_subset_range _ _) hm)
    apply hf₀.continuousAt.congr_of_eventuallyEq
    filter_upwards [(((hK.image hj.continuous).isClosed.isOpen_compl).preimage
      continuous_snd).mem_nhds (show (t, x) ∈ Prod.snd ⁻¹' (j '' K)ᶜ from hxK)] with p hp
    exact hFout p.1 p.2 hp

variable (s : Bool)

/-! ### Radii -/

/-- The chart radius of the tilted constructions. -/
abbrev rhoTwo : ℝ := 2 * rho s

/-- The outer edge of the height transition. -/
abbrev rhoTr : ℝ := 7 * rho s / 4

theorem rho_lt_eighth : rho s < 1 / 8 := by
  have h1 := rho_le_half_tube s
  have h2 := FiniteSingleCancellation.tubeRadius_le (sgn s)
  have h3 : rad s ≤ ExplicitPeriodicTube.radius s := h2
  have h4 := SingleKinkCancellation.radius_lt_eighth s
  have h5 := FiniteSingleCancellation.tubeRadius_pos (sgn s)
  have h6 : 0 < rad s := h5
  linarith

theorem rhoTwo_le_ribbon : rhoTwo s ≤ GeneratorOutsideRibbon.radius := by
  unfold rhoTwo; linarith [rho_le_half_ribbon s]

theorem rhoTwo_le_periodic : rhoTwo s ≤ ExplicitPeriodicTube.radius s := by
  have h1 := rho_le_half_tube s
  have h2 := FiniteSingleCancellation.tubeRadius_le (sgn s)
  have h3 : rad s ≤ ExplicitPeriodicTube.radius s := h2
  unfold rhoTwo
  linarith

theorem rhoTwo_lt_one : rhoTwo s < 1 := by unfold rhoTwo; linarith [rho_lt_eighth s]

/-- The library Seifert surface in the tube chart up to radius `2ρ`: exactly `Im w = 0`. -/
theorem tube_mem_surfaceSet_iff_two (θ : loopCircle) (w : CutGeneratorLift.NormalDisk s)
    (hw : ‖(w : ℂ)‖ ≤ rhoTwo s) :
    (ExplicitPeriodicTube.tube s (θ, w) : GlobalSelfPlumbing.Space s) ∈ GeneratorSeifertSurface.surfaceSet s ↔
      (w : ℂ).im = 0 := by
  have hu : |((ActualCutGeneratorBallTube.tq s w).1 : ℝ)| ≤ GeneratorOutsideRibbon.radius :=
    (Complex.abs_re_le_norm _).trans (hw.trans (rhoTwo_le_ribbon s))
  have hv : |(ActualCutGeneratorBallTube.tq s w).2| < 1 :=
    (Complex.abs_im_le_norm _).trans_lt (hw.trans_lt (rhoTwo_lt_one s))
  exact GeneratorSeifertSurface.periodicFamily_mem_surfaceSet_iff s θ _ hu hv

/-! ### The Seifert page and its real tube strip -/

/-- The library Seifert page, as a subspace of the plumbing boundary. -/
abbrev Page := {p : GlobalPlumbingBoundaryDefs.BoundarySpace s //
  (p : GlobalSelfPlumbing.Space s) ∈ GeneratorSeifertSurface.surfaceSet s}

/-- The real strip parameter. -/
abbrev Strip := Ioo (-rhoTwo s) (rhoTwo s)

theorem strip_mem_ball (x : Strip s) :
    ((x : ℝ) : ℂ) ∈ ball (0 : ℂ) (ExplicitPeriodicTube.radius s) := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  exact (abs_lt.2 x.2).trans_le (rhoTwo_le_periodic s)

/-- The strip as a disk point. -/
def stripBall (x : Strip s) : ball (0 : ℂ) (ExplicitPeriodicTube.radius s) := ⟨((x : ℝ) : ℂ), strip_mem_ball s x⟩

theorem isEmbedding_stripBall : Topology.IsEmbedding (stripBall s) := by
  have h : Topology.IsEmbedding (fun x : Strip s => ((x : ℝ) : ℂ)) :=
    Complex.isometry_ofReal.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  exact h.codRestrict _ (fun x => strip_mem_ball s x)

theorem strip_mem_page (z : loopCircle) (x : Strip s) :
    (ExplicitPeriodicTube.interiorTube s (z, stripBall s x) : GlobalSelfPlumbing.Space s) ∈
      GeneratorSeifertSurface.surfaceSet s := by
  have hn : ‖(((x : ℝ) : ℂ))‖ ≤ rhoTwo s := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_lt.2 x.2).le
  exact (tube_mem_surfaceSet_iff_two s z ⟨_, ball_subset_closedBall (strip_mem_ball s x)⟩ hn).2
    (Complex.ofReal_im _)

/-- **The page chart**: the real strip `|x| < 2ρ` of the tube, inside the Seifert page. -/
def pageChart (y : loopCircle × Strip s) : Page s :=
  ⟨ExplicitPeriodicTube.interiorTube s (y.1, stripBall s y.2), strip_mem_page s y.1 y.2⟩

theorem pageChart_val (y : loopCircle × Strip s) :
    ((pageChart s y : Page s) : GlobalPlumbingBoundaryDefs.BoundarySpace s) =
      ExplicitPeriodicTube.tube s (y.1, ⟨((y.2 : ℝ) : ℂ), ball_subset_closedBall (strip_mem_ball s y.2)⟩) := rfl

/-- The page points of the open `2ρ`-tube are exactly the chart points. -/
theorem mem_range_pageChart_iff (p : Page s) :
    p ∈ range (pageChart s) ↔ (p : GlobalPlumbingBoundaryDefs.BoundarySpace s) ∈
      ExplicitPeriodicTube.interiorTube s '' {y | ‖(y.2 : ℂ)‖ < rhoTwo s} := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨(y.1, stripBall s y.2), ?_, rfl⟩
    change ‖(((y.2 : ℝ) : ℂ))‖ < rhoTwo s
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 y.2.2
  · rintro ⟨⟨z, w⟩, hw, hp⟩
    change ‖(w : ℂ)‖ < rhoTwo s at hw
    have hmem : (ExplicitPeriodicTube.tube s (z, ⟨w, ball_subset_closedBall w.2⟩) : GlobalSelfPlumbing.Space s) ∈
        GeneratorSeifertSurface.surfaceSet s := by
      have : (ExplicitPeriodicTube.interiorTube s (z, w) : GlobalSelfPlumbing.Space s) =
          (p : GlobalSelfPlumbing.Space s) := congrArg Subtype.val hp
      change (ExplicitPeriodicTube.interiorTube s (z, w) : GlobalSelfPlumbing.Space s) ∈ _
      rw [this]; exact p.2
    have him : (w : ℂ).im = 0 := (tube_mem_surfaceSet_iff_two s z _ hw.le).1 hmem
    have hre : |(w : ℂ).re| < rhoTwo s := (Complex.abs_re_le_norm _).trans_lt hw
    refine ⟨(z, ⟨(w : ℂ).re, abs_lt.1 hre⟩), ?_⟩
    apply Subtype.ext
    rw [← hp]
    change ExplicitPeriodicTube.interiorTube s (z, stripBall s _) = ExplicitPeriodicTube.interiorTube s (z, w)
    congr 2
    apply Subtype.ext
    change (((w : ℂ).re : ℝ) : ℂ) = (w : ℂ)
    apply Complex.ext <;> simp [him]

theorem isOpenEmbedding_pageChart : IsOpenEmbedding (pageChart s) := by
  have he : Topology.IsEmbedding (fun y : loopCircle × Strip s =>
      ExplicitPeriodicTube.interiorTube s (y.1, stripBall s y.2)) :=
    (ExplicitPeriodicTube.isOpenEmbedding_interiorTube s).isEmbedding.comp
      (Topology.IsEmbedding.id.prodMap (isEmbedding_stripBall s))
  refine ⟨he.codRestrict _ (fun y => strip_mem_page s y.1 y.2), ?_⟩
  have hU : IsOpen (ExplicitPeriodicTube.interiorTube s '' {y | ‖(y.2 : ℂ)‖ < rhoTwo s}) :=
    (ExplicitPeriodicTube.isOpenEmbedding_interiorTube s).isOpenMap _
      (isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)) continuous_const)
  have : range (pageChart s) = Subtype.val ⁻¹'
      (ExplicitPeriodicTube.interiorTube s '' {y | ‖(y.2 : ℂ)‖ < rhoTwo s}) := by
    ext p; exact mem_range_pageChart_iff s p
  rw [this]
  exact hU.preimage continuous_subtype_val

theorem pageChart_injective : Function.Injective (pageChart s) := (isOpenEmbedding_pageChart s).injective

/-! ### The tilted level angles, edges and heights -/

/-- The target levels of the big slab. -/
def levelRange : Set ℝ := Icc (1 / 4) (2 * Real.pi - 1 / 4)

/-- Right meridian angle (cap `w = +ρ`, arc III) at target level `θ`. -/
def vR (θ : ℝ) : ℝ := (θ - Real.pi + 3 / 4) / 4

/-- Left meridian angle (cap `w = -ρ`, arc I) at target level `θ`, measured upward from `-ρ`. -/
def vL (θ : ℝ) : ℝ := (θ - Real.pi - 3 / 4) / 4

theorem levelBound_lt : (Real.pi + 1 / 2) / 4 < Real.pi / 3 := by linarith [Real.two_le_pi]

theorem levelBound_lt_half_pi : (Real.pi + 1 / 2) / 4 < Real.pi / 2 := by linarith [Real.two_le_pi]

theorem abs_vR_le {θ : ℝ} (h : θ ∈ levelRange) : |vR θ| ≤ (Real.pi + 1 / 2) / 4 := by
  obtain ⟨h1, h2⟩ := h
  unfold vR
  rw [abs_le]
  constructor <;> linarith [Real.two_le_pi]

theorem abs_vL_le {θ : ℝ} (h : θ ∈ levelRange) : |vL θ| ≤ (Real.pi + 1 / 2) / 4 := by
  obtain ⟨h1, h2⟩ := h
  unfold vL
  rw [abs_le]
  constructor <;> linarith [Real.two_le_pi]

theorem half_le_cos_of_abs_le {v : ℝ} (hv : |v| ≤ (Real.pi + 1 / 2) / 4) : 1 / 2 ≤ Real.cos v := by
  rw [← Real.cos_abs]
  have h3 : |v| ≤ Real.pi / 3 := hv.trans levelBound_lt.le
  calc (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
    _ ≤ Real.cos |v| := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg v) (by linarith [Real.pi_pos]) h3

theorem mem_Icc_half_pi_of_abs_le {v : ℝ} (hv : |v| ≤ (Real.pi + 1 / 2) / 4) :
    v ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  exact ⟨by linarith [levelBound_lt_half_pi], by linarith [levelBound_lt_half_pi]⟩

/-- Right band edge `ρ cos vR`. -/
def eR (θ : ℝ) : ℝ := rho s * Real.cos (vR θ)
/-- Left band edge `-ρ cos vL`. -/
def eL (θ : ℝ) : ℝ := -(rho s * Real.cos (vL θ))
/-- Right height `ρ sin vR`. -/
def hR (θ : ℝ) : ℝ := rho s * Real.sin (vR θ)
/-- Left height `ρ sin vL`. -/
def hL (θ : ℝ) : ℝ := rho s * Real.sin (vL θ)

theorem eR_ge {θ : ℝ} (h : θ ∈ levelRange) : rho s / 2 ≤ eR s θ := by
  have := half_le_cos_of_abs_le (abs_vR_le h)
  unfold eR; nlinarith [rho_pos s]

theorem eR_le (θ : ℝ) : eR s θ ≤ rho s := by
  unfold eR; nlinarith [rho_pos s, Real.cos_le_one (vR θ)]

theorem eL_le {θ : ℝ} (h : θ ∈ levelRange) : eL s θ ≤ -(rho s / 2) := by
  have := half_le_cos_of_abs_le (abs_vL_le h)
  unfold eL; nlinarith [rho_pos s]

theorem eL_ge (θ : ℝ) : -rho s ≤ eL s θ := by
  unfold eL; nlinarith [rho_pos s, Real.cos_le_one (vL θ)]

theorem abs_hR_le (θ : ℝ) : |hR s θ| ≤ rho s := by
  unfold hR
  rw [abs_mul, abs_of_pos (rho_pos s)]
  nlinarith [Real.abs_sin_le_one (vR θ), rho_pos s]

theorem abs_hL_le (θ : ℝ) : |hL s θ| ≤ rho s := by
  unfold hL
  rw [abs_mul, abs_of_pos (rho_pos s)]
  nlinarith [Real.abs_sin_le_one (vL θ), rho_pos s]

theorem eR_sq_add_hR_sq (θ : ℝ) : eR s θ ^ 2 + hR s θ ^ 2 = rho s ^ 2 := by
  unfold eR hR
  have := Real.sin_sq_add_cos_sq (vR θ)
  nlinarith [this]

theorem eL_sq_add_hL_sq (θ : ℝ) : eL s θ ^ 2 + hL s θ ^ 2 = rho s ^ 2 := by
  unfold eL hL
  have := Real.sin_sq_add_cos_sq (vL θ)
  nlinarith [this]

theorem hR_strictMonoOn : StrictMonoOn (hR s) levelRange := by
  intro θ hθ θ' hθ' hlt
  have hv : vR θ < vR θ' := by unfold vR; linarith
  have := Real.strictMonoOn_sin (mem_Icc_half_pi_of_abs_le (abs_vR_le hθ))
    (mem_Icc_half_pi_of_abs_le (abs_vR_le hθ')) hv
  unfold hR
  exact mul_lt_mul_of_pos_left this (rho_pos s)

theorem hL_strictMonoOn : StrictMonoOn (hL s) levelRange := by
  intro θ hθ θ' hθ' hlt
  have hv : vL θ < vL θ' := by unfold vL; linarith
  have := Real.strictMonoOn_sin (mem_Icc_half_pi_of_abs_le (abs_vL_le hθ))
    (mem_Icc_half_pi_of_abs_le (abs_vL_le hθ')) hv
  unfold hL
  exact mul_lt_mul_of_pos_left this (rho_pos s)

theorem continuous_eR : Continuous (eR s) := by unfold eR vR; fun_prop
theorem continuous_eL : Continuous (eL s) := by unfold eL vL; fun_prop
theorem continuous_hR : Continuous (hR s) := by unfold hR vR; fun_prop
theorem continuous_hL : Continuous (hL s) := by unfold hL vL; fun_prop

/-! ### Clamped interpolation weights -/

/-- `max 0 (min 1 x)`. -/
def clampI (x : ℝ) : ℝ := max 0 (min 1 x)

theorem continuous_clampI : Continuous clampI := by unfold clampI; fun_prop

theorem clampI_of_nonpos {x : ℝ} (h : x ≤ 0) : clampI x = 0 := by
  unfold clampI; rw [min_eq_right (by linarith)]; exact max_eq_left h

theorem clampI_of_one_le {x : ℝ} (h : 1 ≤ x) : clampI x = 1 := by
  unfold clampI; rw [min_eq_left h]; norm_num

theorem clampI_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clampI x = x := by
  unfold clampI; rw [min_eq_right h1]; exact max_eq_right h0

theorem clampI_nonneg (x : ℝ) : 0 ≤ clampI x := le_max_left _ _

theorem clampI_le_one (x : ℝ) : clampI x ≤ 1 := by
  unfold clampI; exact max_le (by norm_num) (min_le_left _ _)

/-! ### The level stretch -/

/-- Right hat: `1` at `x = ρ`, `0` for `x ≤ -ρ` and for `x ≥ ρ₁`, linear in between. -/
def hatR (x : ℝ) : ℝ := min (clampI ((x + rho s) / (2 * rho s))) (clampI ((rhoOne s - x) / (rhoOne s - rho s)))

/-- Left hat: `1` at `x = -ρ`, `0` for `x ≥ ρ` and for `x ≤ -ρ₁`, linear in between. -/
def hatL (x : ℝ) : ℝ := min (clampI ((rho s - x) / (2 * rho s))) (clampI ((x + rhoOne s) / (rhoOne s - rho s)))

/-- **The level stretch.** It moves the band edges `±ρ` of the kept page to the level-`θ` edges `eR θ`, `eL θ`, and it
is the identity for `|x| ≥ ρ₁`. -/
def levelStr (θ x : ℝ) : ℝ := x + (eR s θ - rho s) * hatR s x + (eL s θ + rho s) * hatL s x

theorem continuous_levelStr : Continuous (fun p : ℝ × ℝ => levelStr s p.1 p.2) := by
  unfold levelStr hatR hatL
  have := continuous_eR s
  have := continuous_eL s
  have := continuous_clampI
  fun_prop

theorem rhoOne_sub_rho : rhoOne s - rho s = rho s / 2 := by unfold rhoOne; ring

theorem hatR_of_right {x : ℝ} (h1 : rho s ≤ x) (h2 : x ≤ rhoOne s) :
    hatR s x = (rhoOne s - x) / (rhoOne s - rho s) := by
  have hρ := rho_pos s
  have hd : 0 < rhoOne s - rho s := by rw [rhoOne_sub_rho]; linarith
  have ha : clampI ((x + rho s) / (2 * rho s)) = 1 := clampI_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hb : clampI ((rhoOne s - x) / (rhoOne s - rho s)) = (rhoOne s - x) / (rhoOne s - rho s) :=
    clampI_of_mem (div_nonneg (by linarith) hd.le) (by rw [div_le_one hd]; linarith)
  unfold hatR
  rw [ha, hb]
  exact min_eq_right (by rw [div_le_one hd]; linarith)

theorem hatR_of_ge {x : ℝ} (h : rhoOne s ≤ x) : hatR s x = 0 := by
  have hd : 0 < rhoOne s - rho s := by rw [rhoOne_sub_rho]; linarith [rho_pos s]
  unfold hatR
  rw [clampI_of_nonpos (show (rhoOne s - x) / (rhoOne s - rho s) ≤ 0 from div_nonpos_of_nonpos_of_nonneg
    (by linarith) hd.le)]
  exact min_eq_right (clampI_nonneg _)

theorem hatR_of_left {x : ℝ} (h : x ≤ -rho s) : hatR s x = 0 := by
  have hρ := rho_pos s
  unfold hatR
  rw [clampI_of_nonpos (show (x + rho s) / (2 * rho s) ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith))]
  exact min_eq_left (clampI_nonneg _)

theorem hatL_of_left {x : ℝ} (h1 : -rhoOne s ≤ x) (h2 : x ≤ -rho s) :
    hatL s x = (x + rhoOne s) / (rhoOne s - rho s) := by
  have hρ := rho_pos s
  have hd : 0 < rhoOne s - rho s := by rw [rhoOne_sub_rho]; linarith
  have ha : clampI ((rho s - x) / (2 * rho s)) = 1 := clampI_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hb : clampI ((x + rhoOne s) / (rhoOne s - rho s)) = (x + rhoOne s) / (rhoOne s - rho s) :=
    clampI_of_mem (div_nonneg (by linarith) hd.le) (by rw [div_le_one hd]; linarith)
  unfold hatL
  rw [ha, hb]
  exact min_eq_right (by rw [div_le_one hd]; linarith)

theorem hatL_of_le {x : ℝ} (h : x ≤ -rhoOne s) : hatL s x = 0 := by
  have hd : 0 < rhoOne s - rho s := by rw [rhoOne_sub_rho]; linarith [rho_pos s]
  unfold hatL
  rw [clampI_of_nonpos (show (x + rhoOne s) / (rhoOne s - rho s) ≤ 0 from div_nonpos_of_nonpos_of_nonneg
    (by linarith) hd.le)]
  exact min_eq_right (clampI_nonneg _)

theorem hatL_of_right {x : ℝ} (h : rho s ≤ x) : hatL s x = 0 := by
  have hρ := rho_pos s
  unfold hatL
  rw [clampI_of_nonpos (show (rho s - x) / (2 * rho s) ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith))]
  exact min_eq_left (clampI_nonneg _)

theorem hat_of_middle {x : ℝ} (h : |x| ≤ rho s) :
    hatR s x = (x + rho s) / (2 * rho s) ∧ hatL s x = (rho s - x) / (2 * rho s) := by
  have hρ := rho_pos s
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hd : 0 < rhoOne s - rho s := by rw [rhoOne_sub_rho]; linarith
  have h2ρ : (0 : ℝ) < 2 * rho s := by linarith
  have hR1 : clampI ((x + rho s) / (2 * rho s)) = (x + rho s) / (2 * rho s) :=
    clampI_of_mem (div_nonneg (by linarith) h2ρ.le) (by rw [div_le_one h2ρ]; linarith)
  have hR2 : clampI ((rhoOne s - x) / (rhoOne s - rho s)) = 1 := clampI_of_one_le (by rw [le_div_iff₀ hd]; linarith)
  have hL1 : clampI ((rho s - x) / (2 * rho s)) = (rho s - x) / (2 * rho s) :=
    clampI_of_mem (div_nonneg (by linarith) h2ρ.le) (by rw [div_le_one h2ρ]; linarith)
  have hL2 : clampI ((x + rhoOne s) / (rhoOne s - rho s)) = 1 := clampI_of_one_le (by rw [le_div_iff₀ hd]; linarith)
  unfold hatR hatL
  rw [hR1, hR2, hL1, hL2]
  exact ⟨min_eq_left (by rw [div_le_one h2ρ]; linarith), min_eq_left (by rw [div_le_one h2ρ]; linarith)⟩

theorem levelStr_of_ge (θ : ℝ) {x : ℝ} (h : rhoOne s ≤ x) : levelStr s θ x = x := by
  unfold levelStr
  rw [hatR_of_ge s h, hatL_of_right s (le_trans (rho_lt_rhoOne s).le h)]
  ring

theorem levelStr_of_le (θ : ℝ) {x : ℝ} (h : x ≤ -rhoOne s) : levelStr s θ x = x := by
  unfold levelStr
  rw [hatR_of_left s (le_trans h (by linarith [rho_lt_rhoOne s])), hatL_of_le s h]
  ring

theorem levelStr_of_abs_ge (θ : ℝ) {x : ℝ} (h : rhoOne s ≤ |x|) : levelStr s θ x = x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h; exact levelStr_of_ge s θ h
  · rw [abs_of_neg hx] at h; exact levelStr_of_le s θ (by linarith)

theorem levelStr_of_right (θ : ℝ) {x : ℝ} (h1 : rho s ≤ x) (h2 : x ≤ rhoOne s) :
    levelStr s θ x = x + (eR s θ - rho s) * ((rhoOne s - x) / (rhoOne s - rho s)) := by
  unfold levelStr
  rw [hatR_of_right s h1 h2, hatL_of_right s h1]
  ring

theorem levelStr_of_left (θ : ℝ) {x : ℝ} (h1 : -rhoOne s ≤ x) (h2 : x ≤ -rho s) :
    levelStr s θ x = x + (eL s θ + rho s) * ((x + rhoOne s) / (rhoOne s - rho s)) := by
  unfold levelStr
  rw [hatR_of_left s h2, hatL_of_left s h1 h2]
  ring

theorem levelStr_of_middle (θ : ℝ) {x : ℝ} (h : |x| ≤ rho s) :
    levelStr s θ x = ((x + rho s) * eR s θ + (rho s - x) * eL s θ) / (2 * rho s) := by
  have hρ := rho_pos s
  obtain ⟨hR', hL'⟩ := hat_of_middle s h
  unfold levelStr
  rw [hR', hL']
  field_simp
  ring

theorem levelStr_rho (θ : ℝ) : levelStr s θ (rho s) = eR s θ := by
  rw [levelStr_of_right s θ le_rfl (rho_lt_rhoOne s).le]
  have hd : rhoOne s - rho s ≠ 0 := (sub_pos.2 (rho_lt_rhoOne s)).ne'
  rw [div_self hd]
  ring

theorem levelStr_neg_rho (θ : ℝ) : levelStr s θ (-rho s) = eL s θ := by
  rw [levelStr_of_left s θ (by linarith [rho_lt_rhoOne s]) le_rfl]
  have hd : rhoOne s - rho s ≠ 0 := (sub_pos.2 (rho_lt_rhoOne s)).ne'
  rw [show -rho s + rhoOne s = rhoOne s - rho s by ring, div_self hd]
  ring

theorem levelStr_right_bounds (θ : ℝ) {x : ℝ} (h1 : rho s ≤ x) (h2 : x ≤ rhoOne s) :
    eR s θ ≤ levelStr s θ x ∧ levelStr s θ x ≤ rhoOne s := by
  have hd : 0 < rhoOne s - rho s := sub_pos.2 (rho_lt_rhoOne s)
  have hρne : rho s ≠ 0 := (rho_pos s).ne'
  have he := eR_le s θ
  rw [levelStr_of_right s θ h1 h2]
  have key1 : x + (eR s θ - rho s) * ((rhoOne s - x) / (rhoOne s - rho s)) - eR s θ =
      (x - rho s) * (rhoOne s - eR s θ) / (rhoOne s - rho s) := by field_simp; ring
  have key2 : rhoOne s - (x + (eR s θ - rho s) * ((rhoOne s - x) / (rhoOne s - rho s))) =
      (rhoOne s - x) * (rhoOne s - eR s θ) / (rhoOne s - rho s) := by field_simp; ring
  have hp1 : 0 ≤ (x - rho s) * (rhoOne s - eR s θ) / (rhoOne s - rho s) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith [rho_lt_rhoOne s])) hd.le
  have hp2 : 0 ≤ (rhoOne s - x) * (rhoOne s - eR s θ) / (rhoOne s - rho s) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith [rho_lt_rhoOne s])) hd.le
  constructor <;> linarith

theorem levelStr_left_bounds (θ : ℝ) {x : ℝ} (h1 : -rhoOne s ≤ x) (h2 : x ≤ -rho s) :
    -rhoOne s ≤ levelStr s θ x ∧ levelStr s θ x ≤ eL s θ := by
  have hd : 0 < rhoOne s - rho s := sub_pos.2 (rho_lt_rhoOne s)
  have hρne : rho s ≠ 0 := (rho_pos s).ne'
  have he := eL_ge s θ
  rw [levelStr_of_left s θ h1 h2]
  have key1 : x + (eL s θ + rho s) * ((x + rhoOne s) / (rhoOne s - rho s)) + rhoOne s =
      (x + rhoOne s) * (rhoOne s + eL s θ) / (rhoOne s - rho s) := by field_simp; ring
  have key2 : eL s θ - (x + (eL s θ + rho s) * ((x + rhoOne s) / (rhoOne s - rho s))) =
      (-rho s - x) * (rhoOne s + eL s θ) / (rhoOne s - rho s) := by field_simp; ring
  have hp1 : 0 ≤ (x + rhoOne s) * (rhoOne s + eL s θ) / (rhoOne s - rho s) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith [rho_lt_rhoOne s])) hd.le
  have hp2 : 0 ≤ (-rho s - x) * (rhoOne s + eL s θ) / (rhoOne s - rho s) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith [rho_lt_rhoOne s])) hd.le
  constructor <;> linarith

/-- The stretch keeps the strip `|x| < 2ρ`. -/
theorem abs_levelStr_lt (θ : ℝ) {x : ℝ} (hx : |x| < rhoTwo s) : |levelStr s θ x| < rhoTwo s := by
  have hρ := rho_pos s
  have h1 := rho_lt_rhoOne s
  have hT : rhoOne s < rhoTwo s := by unfold rhoOne rhoTwo; linarith
  have heR := eR_le s θ
  have heR' : -rho s ≤ eR s θ := by unfold eR; nlinarith [Real.neg_one_le_cos (vR θ)]
  have heL := eL_ge s θ
  have heL' : eL s θ ≤ rho s := by unfold eL; nlinarith [Real.neg_one_le_cos (vL θ)]
  by_cases hge : rhoOne s ≤ |x|
  · rw [levelStr_of_abs_ge s θ hge]; exact hx
  · rw [not_le] at hge
    obtain ⟨hx1, hx2⟩ := abs_lt.1 hge
    rw [abs_lt]
    by_cases hr : rho s ≤ x
    · obtain ⟨a, b⟩ := levelStr_right_bounds s θ hr hx2.le
      constructor <;> linarith
    · by_cases hl : x ≤ -rho s
      · obtain ⟨a, b⟩ := levelStr_left_bounds s θ hx1.le hl
        constructor <;> linarith
      · rw [not_le] at hr hl
        rw [levelStr_of_middle s θ (abs_le.2 ⟨hl.le, hr.le⟩)]
        have h2ρ : (0 : ℝ) < 2 * rho s := by linarith
        constructor
        · rw [lt_div_iff₀ h2ρ]; nlinarith
        · rw [div_lt_iff₀ h2ρ]; nlinarith

/-- On the kept page the stretch is injective and keeps the sides. -/
theorem levelStr_pos_of_right {θ : ℝ} (hθ : θ ∈ levelRange) {x : ℝ} (h : rho s ≤ x) : 0 < levelStr s θ x := by
  have hρ := rho_pos s
  by_cases h2 : x ≤ rhoOne s
  · exact lt_of_lt_of_le (by linarith [eR_ge s hθ]) (levelStr_right_bounds s θ h h2).1
  · rw [not_le] at h2; rw [levelStr_of_ge s θ h2.le]; linarith

theorem levelStr_neg_of_left {θ : ℝ} (hθ : θ ∈ levelRange) {x : ℝ} (h : x ≤ -rho s) : levelStr s θ x < 0 := by
  have hρ := rho_pos s
  by_cases h2 : -rhoOne s ≤ x
  · exact lt_of_le_of_lt (levelStr_left_bounds s θ h2 h).2 (by linarith [eL_le s hθ])
  · rw [not_le] at h2; rw [levelStr_of_le s θ h2.le]; linarith

theorem levelStr_strictMonoOn_right (θ : ℝ) : StrictMonoOn (levelStr s θ) (Ici (rho s)) := by
  have hd : 0 < rhoOne s - rho s := sub_pos.2 (rho_lt_rhoOne s)
  have hρne : rho s ≠ 0 := (rho_pos s).ne'
  have he := eR_le s θ
  have h1 := rho_lt_rhoOne s
  intro x hx x' hx' hlt
  change rho s ≤ x at hx
  change rho s ≤ x' at hx'
  by_cases h2 : x' ≤ rhoOne s
  · rw [levelStr_of_right s θ hx (hlt.le.trans h2), levelStr_of_right s θ hx' h2]
    have : (x' - x) * (rhoOne s - eR s θ) / (rhoOne s - rho s) > 0 :=
      div_pos (mul_pos (by linarith) (by linarith)) hd
    have key : x' + (eR s θ - rho s) * ((rhoOne s - x') / (rhoOne s - rho s)) -
        (x + (eR s θ - rho s) * ((rhoOne s - x) / (rhoOne s - rho s))) =
        (x' - x) * (rhoOne s - eR s θ) / (rhoOne s - rho s) := by field_simp; ring
    linarith
  · rw [not_le] at h2
    rw [levelStr_of_ge s θ h2.le]
    by_cases h3 : x ≤ rhoOne s
    · exact lt_of_le_of_lt (levelStr_right_bounds s θ hx h3).2 h2
    · rw [not_le] at h3; rw [levelStr_of_ge s θ h3.le]; exact hlt

theorem levelStr_strictMonoOn_left (θ : ℝ) : StrictMonoOn (levelStr s θ) (Iic (-rho s)) := by
  have hd : 0 < rhoOne s - rho s := sub_pos.2 (rho_lt_rhoOne s)
  have hρne : rho s ≠ 0 := (rho_pos s).ne'
  have he := eL_ge s θ
  have h1 := rho_lt_rhoOne s
  intro x hx x' hx' hlt
  change x ≤ -rho s at hx
  change x' ≤ -rho s at hx'
  by_cases h2 : -rhoOne s ≤ x
  · rw [levelStr_of_left s θ h2 hx, levelStr_of_left s θ (h2.trans hlt.le) hx']
    have : (x' - x) * (rhoOne s + eL s θ) / (rhoOne s - rho s) > 0 :=
      div_pos (mul_pos (by linarith) (by linarith)) hd
    have key : x' + (eL s θ + rho s) * ((x' + rhoOne s) / (rhoOne s - rho s)) -
        (x + (eL s θ + rho s) * ((x + rhoOne s) / (rhoOne s - rho s))) =
        (x' - x) * (rhoOne s + eL s θ) / (rhoOne s - rho s) := by field_simp; ring
    linarith
  · rw [not_le] at h2
    rw [levelStr_of_le s θ h2.le]
    by_cases h3 : -rhoOne s ≤ x'
    · exact lt_of_lt_of_le h2 (levelStr_left_bounds s θ h3 hx').1
    · rw [not_le] at h3; rw [levelStr_of_le s θ h3.le]; exact hlt

theorem levelStr_injOn_kept {θ : ℝ} (hθ : θ ∈ levelRange) {x x' : ℝ} (hx : rho s ≤ |x|) (hx' : rho s ≤ |x'|)
    (h : levelStr s θ x = levelStr s θ x') : x = x' := by
  have hρ := rho_pos s
  rcases le_or_gt 0 x with h0 | h0 <;> rcases le_or_gt 0 x' with h0' | h0'
  · rw [abs_of_nonneg h0] at hx; rw [abs_of_nonneg h0'] at hx'
    exact (levelStr_strictMonoOn_right s θ).injOn hx hx' h
  · rw [abs_of_nonneg h0] at hx; rw [abs_of_neg h0'] at hx'
    have := levelStr_pos_of_right s hθ hx
    have := levelStr_neg_of_left s hθ (show x' ≤ -rho s by linarith)
    linarith
  · rw [abs_of_neg h0] at hx; rw [abs_of_nonneg h0'] at hx'
    have := levelStr_neg_of_left s hθ (show x ≤ -rho s by linarith)
    have := levelStr_pos_of_right s hθ hx'
    linarith
  · rw [abs_of_neg h0] at hx; rw [abs_of_neg h0'] at hx'
    exact (levelStr_strictMonoOn_left s θ).injOn (show x ≤ -rho s by linarith) (show x' ≤ -rho s by linarith) h

/-! ### The level height -/

/-- Height cutoff: `1` for `|x| ≤ ρ₁`, `0` for `|x| ≥ 7ρ/4`. -/
def betaC (x : ℝ) : ℝ := clampI ((rhoTr s - |x|) / (rhoTr s - rhoOne s))

/-- Side weight: `1` for `x ≥ ρ/2`, `0` for `x ≤ -ρ/2`. -/
def sigC (x : ℝ) : ℝ := clampI ((x + rho s / 2) / rho s)

/-- **The level height**: `ρ sin vR` on the right strip, `ρ sin vL` on the left strip, `θ` for `|x| ≥ 7ρ/4`. -/
def levelHgt (θ x : ℝ) : ℝ := θ + betaC s x * (sigC s x * (hR s θ - θ) + (1 - sigC s x) * (hL s θ - θ))

theorem continuous_levelHgt : Continuous (fun p : ℝ × ℝ => levelHgt s p.1 p.2) := by
  unfold levelHgt betaC sigC
  have := continuous_hR s
  have := continuous_hL s
  have := continuous_clampI
  fun_prop

theorem rhoTr_sub_rhoOne : rhoTr s - rhoOne s = rho s / 4 := by unfold rhoTr rhoOne; ring

theorem betaC_of_le {x : ℝ} (h : |x| ≤ rhoOne s) : betaC s x = 1 := by
  have hd : 0 < rhoTr s - rhoOne s := by rw [rhoTr_sub_rhoOne]; linarith [rho_pos s]
  unfold betaC
  exact clampI_of_one_le (by rw [le_div_iff₀ hd]; linarith)

theorem betaC_of_ge {x : ℝ} (h : rhoTr s ≤ |x|) : betaC s x = 0 := by
  have hd : 0 < rhoTr s - rhoOne s := by rw [rhoTr_sub_rhoOne]; linarith [rho_pos s]
  unfold betaC
  exact clampI_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)

theorem sigC_of_ge {x : ℝ} (h : rho s / 2 ≤ x) : sigC s x = 1 := by
  have hρ := rho_pos s
  unfold sigC
  exact clampI_of_one_le (by rw [le_div_iff₀ hρ]; linarith)

theorem sigC_of_le {x : ℝ} (h : x ≤ -(rho s / 2)) : sigC s x = 0 := by
  have hρ := rho_pos s
  unfold sigC
  exact clampI_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hρ.le)

theorem levelHgt_of_ge (θ : ℝ) {x : ℝ} (h : rhoTr s ≤ |x|) : levelHgt s θ x = θ := by
  unfold levelHgt; rw [betaC_of_ge s h]; ring

theorem levelHgt_right (θ : ℝ) {x : ℝ} (h1 : rho s / 2 ≤ x) (h2 : x ≤ rhoOne s) : levelHgt s θ x = hR s θ := by
  have hρ := rho_pos s
  have hx : |x| ≤ rhoOne s := abs_le.2 ⟨by linarith, h2⟩
  unfold levelHgt; rw [betaC_of_le s hx, sigC_of_ge s h1]; ring

theorem levelHgt_left (θ : ℝ) {x : ℝ} (h1 : -rhoOne s ≤ x) (h2 : x ≤ -(rho s / 2)) : levelHgt s θ x = hL s θ := by
  have hρ := rho_pos s
  have hx : |x| ≤ rhoOne s := abs_le.2 ⟨h1, by linarith [rho_lt_rhoOne s]⟩
  unfold levelHgt; rw [betaC_of_le s hx, sigC_of_le s h2]; ring

theorem levelHgt_eq_convex (θ x : ℝ) :
    levelHgt s θ x = (1 - betaC s x) * θ + betaC s x * (sigC s x * hR s θ + (1 - sigC s x) * hL s θ) := by
  unfold levelHgt; ring

theorem convex3_pos {b c d1 d2 d3 : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (h1 : 0 < d1) (h2 : 0 < d2) (h3 : 0 < d3) : 0 < (1 - b) * d1 + b * (c * d2 + (1 - c) * d3) := by
  set m := min d1 (min d2 d3) with hm
  have hm0 : 0 < m := lt_min h1 (lt_min h2 h3)
  have hm1 : m ≤ d1 := min_le_left _ _
  have hm2 : m ≤ d2 := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : m ≤ d3 := (min_le_right _ _).trans (min_le_right _ _)
  have e1 := mul_le_mul_of_nonneg_left hm1 (sub_nonneg.2 hb1)
  have e2 := mul_le_mul_of_nonneg_left hm2 (mul_nonneg hb0 hc0)
  have e3 := mul_le_mul_of_nonneg_left hm3 (mul_nonneg hb0 (sub_nonneg.2 hc1))
  nlinarith

theorem convex3_mem {b c a1 a2 a3 L U : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (h1 : a1 ∈ Icc L U) (h2 : a2 ∈ Icc L U) (h3 : a3 ∈ Icc L U) :
    (1 - b) * a1 + b * (c * a2 + (1 - c) * a3) ∈ Icc L U := by
  obtain ⟨l1, u1⟩ := h1
  obtain ⟨l2, u2⟩ := h2
  obtain ⟨l3, u3⟩ := h3
  have k1 := mul_le_mul_of_nonneg_left l1 (sub_nonneg.2 hb1)
  have k2 := mul_le_mul_of_nonneg_left l2 (mul_nonneg hb0 hc0)
  have k3 := mul_le_mul_of_nonneg_left l3 (mul_nonneg hb0 (sub_nonneg.2 hc1))
  have k4 := mul_le_mul_of_nonneg_left u1 (sub_nonneg.2 hb1)
  have k5 := mul_le_mul_of_nonneg_left u2 (mul_nonneg hb0 hc0)
  have k6 := mul_le_mul_of_nonneg_left u3 (mul_nonneg hb0 (sub_nonneg.2 hc1))
  constructor <;> nlinarith

/-- **Strict monotonicity of the level height** in the target level, at EVERY strip point. -/
theorem levelHgt_strictMonoOn (x : ℝ) : StrictMonoOn (fun θ => levelHgt s θ x) levelRange := by
  intro θ hθ θ' hθ' hlt
  change levelHgt s θ x < levelHgt s θ' x
  rw [levelHgt_eq_convex, levelHgt_eq_convex]
  have hpos := convex3_pos (b := betaC s x) (c := sigC s x) (clampI_nonneg _) (clampI_le_one _) (clampI_nonneg _)
    (clampI_le_one _) (sub_pos.2 hlt) (sub_pos.2 (hR_strictMonoOn s hθ hθ' hlt))
    (sub_pos.2 (hL_strictMonoOn s hθ hθ' hlt))
  nlinarith

/-- The level heights lie in `[-ρ, 2π - 1/4]`. -/
theorem levelHgt_mem {θ : ℝ} (hθ : θ ∈ levelRange) (x : ℝ) :
    levelHgt s θ x ∈ Icc (-rho s) (2 * Real.pi - 1 / 4) := by
  have hρ := rho_lt_eighth s
  have hρ0 := rho_pos s
  obtain ⟨h1, h2⟩ := hθ
  rw [levelHgt_eq_convex]
  have aR := abs_le.1 (abs_hR_le s θ)
  have aL := abs_le.1 (abs_hL_le s θ)
  have hπ := Real.two_le_pi
  exact convex3_mem (clampI_nonneg _) (clampI_le_one _) (clampI_nonneg _) (clampI_le_one _)
    ⟨by linarith, h2⟩ ⟨aR.1, by linarith⟩ ⟨aL.1, by linarith⟩

/-! ### The pasted page maps and the slab map -/

theorem levelStr_mem_strip (θ : ℝ) (x : Strip s) : levelStr s θ x ∈ Ioo (-rhoTwo s) (rhoTwo s) :=
  abs_lt.1 (abs_levelStr_lt s θ (abs_lt.2 x.2))

/-- The stretched strip point. -/
def stripStr (θ : ℝ) (x : Strip s) : Strip s := ⟨levelStr s θ x, levelStr_mem_strip s θ x⟩

theorem continuous_stripStr : Continuous (fun q : ℝ × Strip s => stripStr s q.1 q.2) :=
  ((continuous_levelStr s).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- **The level-`θ` page stretch**: the chart formula on the real tube strip, the identity elsewhere. -/
def pageStr (θ : ℝ) : Page s → Page s :=
  Function.extend (pageChart s) (fun y => pageChart s (y.1, stripStr s θ y.2)) id

/-- **The level-`θ` page height**: the level height on the real tube strip, `θ` elsewhere. -/
def pageHgt (θ : ℝ) : Page s → ℝ :=
  Function.extend (pageChart s) (fun y => levelHgt s θ (y.2 : ℝ)) (fun _ => θ)

theorem pageStr_chart (θ : ℝ) (y : loopCircle × Strip s) :
    pageStr s θ (pageChart s y) = pageChart s (y.1, stripStr s θ y.2) :=
  (pageChart_injective s).extend_apply _ _ y

theorem pageStr_of_not_mem (θ : ℝ) {p : Page s} (hp : p ∉ range (pageChart s)) : pageStr s θ p = p :=
  Function.extend_apply' _ _ p hp

theorem pageHgt_chart (θ : ℝ) (y : loopCircle × Strip s) :
    pageHgt s θ (pageChart s y) = levelHgt s θ (y.2 : ℝ) :=
  (pageChart_injective s).extend_apply _ _ y

theorem pageHgt_of_not_mem (θ : ℝ) {p : Page s} (hp : p ∉ range (pageChart s)) : pageHgt s θ p = θ :=
  Function.extend_apply' _ _ p hp

theorem rhoTr_lt_rhoTwo : rhoTr s < rhoTwo s := by unfold rhoTr rhoTwo; linarith [rho_pos s]

theorem rhoOne_lt_rhoTr : rhoOne s < rhoTr s := by unfold rhoTr rhoOne; linarith [rho_pos s]

/-- The compact support of the chart formulas: `|x| ≤ 7ρ/4`. -/
def supportSet : Set (loopCircle × Strip s) :=
  range (fun q : loopCircle × Icc (-rhoTr s) (rhoTr s) =>
    ((q.1, ⟨q.2, by
      have h := q.2.2
      exact ⟨by linarith [h.1, rhoTr_lt_rhoTwo s], by linarith [h.2, rhoTr_lt_rhoTwo s]⟩⟩) : loopCircle × Strip s))

theorem isCompact_supportSet : IsCompact (supportSet s) := by
  apply isCompact_range
  exact continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

theorem mem_supportSet_of_abs_le (y : loopCircle × Strip s) (h : |(y.2 : ℝ)| ≤ rhoTr s) : y ∈ supportSet s := by
  refine ⟨(y.1, ⟨y.2, abs_le.1 h⟩), ?_⟩
  rfl

theorem rhoTr_lt_abs_of_not_mem (y : loopCircle × Strip s) (h : y ∉ supportSet s) : rhoTr s < |(y.2 : ℝ)| := by
  by_contra h'
  exact h (mem_supportSet_of_abs_le s y (le_of_not_gt h'))

theorem pageStr_of_not_mem_support (θ : ℝ) {p : Page s} (hp : p ∉ pageChart s '' supportSet s) :
    pageStr s θ p = p := by
  by_cases hr : p ∈ range (pageChart s)
  · obtain ⟨y, rfl⟩ := hr
    have hy : y ∉ supportSet s := fun hm => hp ⟨y, hm, rfl⟩
    have hb := rhoTr_lt_abs_of_not_mem s y hy
    rw [pageStr_chart]
    congr 1
    refine Prod.ext rfl (Subtype.ext ?_)
    exact levelStr_of_abs_ge s θ ((rhoOne_lt_rhoTr s).le.trans hb.le)
  · exact pageStr_of_not_mem s θ hr

theorem pageHgt_of_not_mem_support (θ : ℝ) {p : Page s} (hp : p ∉ pageChart s '' supportSet s) :
    pageHgt s θ p = θ := by
  by_cases hr : p ∈ range (pageChart s)
  · obtain ⟨y, rfl⟩ := hr
    have hy : y ∉ supportSet s := fun hm => hp ⟨y, hm, rfl⟩
    rw [pageHgt_chart]
    exact levelHgt_of_ge s θ (rhoTr_lt_abs_of_not_mem s y hy).le
  · exact pageHgt_of_not_mem s θ hr

theorem continuous_pageStr : Continuous (fun q : ℝ × Page s => pageStr s q.1 q.2) := by
  refine continuous_of_openChart_paste (isOpenEmbedding_pageChart s) (isCompact_supportSet s)
    (g := fun q : ℝ × (loopCircle × Strip s) => pageChart s (q.2.1, stripStr s q.1 q.2.2)) ?_
    (f₀ := fun q : ℝ × Page s => q.2) continuous_snd ?_ ?_
  · exact (isOpenEmbedding_pageChart s).continuous.comp ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_stripStr s).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  · intro t y; exact pageStr_chart s t y
  · intro t x hx; exact pageStr_of_not_mem_support s t hx

theorem continuous_pageHgt : Continuous (fun q : ℝ × Page s => pageHgt s q.1 q.2) := by
  refine continuous_of_openChart_paste (isOpenEmbedding_pageChart s) (isCompact_supportSet s)
    (g := fun q : ℝ × (loopCircle × Strip s) => levelHgt s q.1 (q.2.2 : ℝ)) ?_
    (f₀ := fun q : ℝ × Page s => q.1) continuous_fst ?_ ?_
  · exact (continuous_levelHgt s).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  · intro t y; exact pageHgt_chart s t y
  · intro t x hx; exact pageHgt_of_not_mem_support s t hx

/-- **The tilted slab map** at target level `θ` over the kept page point `p`: the flow point at the level height over the
stretched page point. -/
def slabMap (θ : ℝ) (p : Page s) : GlobalPlumbingBoundaryDefs.BoundarySpace s :=
  CassonNormalProduct.boundaryAction s
    (pageHgt s θ (pageStr s θ p), (pageStr s θ p : GlobalPlumbingBoundaryDefs.BoundarySpace s))

theorem continuous_slabMap : Continuous (fun q : ℝ × Page s => slabMap s q.1 q.2) := by
  unfold slabMap
  have h1 := continuous_pageStr s
  have h2 : Continuous (fun q : ℝ × Page s => pageHgt s q.1 (pageStr s q.1 q.2)) :=
    (continuous_pageHgt s).comp (continuous_fst.prodMk h1)
  exact (CassonNormalProduct.boundaryAction s).continuous.comp (h2.prodMk (continuous_subtype_val.comp h1))

/-- Far from the tube strip the slab is the pure phase flow. -/
theorem slabMap_far (θ : ℝ) {p : Page s} (hp : p ∉ pageChart s '' supportSet s) :
    slabMap s θ p = CassonNormalProduct.boundaryAction s (θ, (p : GlobalPlumbingBoundaryDefs.BoundarySpace s)) := by
  unfold slabMap
  rw [pageStr_of_not_mem_support s θ hp, pageHgt_of_not_mem_support s θ hp]

/-! ### The slab over the two strips and the two meridian seams -/

theorem norm_strip_point_le {a b : ℝ} (ha : |a| ≤ rhoOne s) (hb : |b| ≤ rho s) :
    ‖((a : ℂ) + (b : ℂ) * Complex.I)‖ ≤ rhoTwo s := by
  have hρ := rho_pos s
  have hsq : ‖((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  have ha2 : a ^ 2 ≤ rhoOne s ^ 2 := by
    have := sq_abs a; nlinarith [abs_nonneg a]
  have hb2 : b ^ 2 ≤ rho s ^ 2 := by
    have := sq_abs b; nlinarith [abs_nonneg b]
  have h0 : 0 ≤ ‖((a : ℂ) + (b : ℂ) * Complex.I)‖ := norm_nonneg _
  by_contra hc
  rw [not_le] at hc
  have : rhoTwo s ^ 2 < ‖((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 := by
    have h2 : 0 < rhoTwo s := by unfold rhoTwo; linarith
    nlinarith
  unfold rhoTwo rhoOne at *
  nlinarith

theorem abs_levelStr_le_rhoOne_right {θ : ℝ} (hθ : θ ∈ levelRange) {x : ℝ} (h1 : rho s ≤ x)
    (h2 : x ≤ rhoOne s) : |levelStr s θ x| ≤ rhoOne s := by
  obtain ⟨a, b⟩ := levelStr_right_bounds s θ h1 h2
  have := eR_ge s hθ
  have := rho_pos s
  exact abs_le.2 ⟨by linarith [rho_lt_rhoOne s], b⟩

theorem abs_levelStr_le_rhoOne_left {θ : ℝ} (hθ : θ ∈ levelRange) {x : ℝ} (h1 : -rhoOne s ≤ x)
    (h2 : x ≤ -rho s) : |levelStr s θ x| ≤ rhoOne s := by
  obtain ⟨a, b⟩ := levelStr_left_bounds s θ h1 h2
  have := eL_le s hθ
  have := rho_pos s
  exact abs_le.2 ⟨a, by linarith [rho_lt_rhoOne s]⟩

/-- A tube point with an explicit normal of norm `≤ 2ρ`. -/
def tubeAt (z : loopCircle) (w : ℂ) (hw : ‖w‖ ≤ rhoTwo s) : GlobalPlumbingBoundaryDefs.BoundarySpace s :=
  ExplicitPeriodicTube.tube s (z, ⟨w, mem_closedBall_zero_iff.2 (hw.trans (rhoTwo_le_periodic s))⟩)

theorem pageChart_val_tubeAt (y : loopCircle × Strip s) :
    ((pageChart s y : Page s) : GlobalPlumbingBoundaryDefs.BoundarySpace s) =
      tubeAt s y.1 ((y.2 : ℝ) : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_lt.2 y.2.2).le) := rfl

theorem boundaryAction_tubeAt (t : ℝ) (z : loopCircle) (w w' : ℂ) (hw : ‖w‖ ≤ rhoTwo s) (hw' : ‖w'‖ ≤ rhoTwo s)
    (h : w' = w + (t : ℂ) * Complex.I) :
    CassonNormalProduct.boundaryAction s (t, tubeAt s z w hw) = tubeAt s z w' hw' :=
  boundaryAction_tube s t z _ _ h

/-- **The slab over the right strip** `ρ ≤ x ≤ ρ₁`: the tube point `(z, levelStr θ x + i ρ sin vR)`. -/
theorem slabMap_right {θ : ℝ} (hθ : θ ∈ levelRange) (z : loopCircle) (x : Strip s)
    (h1 : rho s ≤ (x : ℝ)) (h2 : (x : ℝ) ≤ rhoOne s) :
    slabMap s θ (pageChart s (z, x)) = tubeAt s z (((levelStr s θ x : ℝ) : ℂ) + (hR s θ : ℂ) * Complex.I)
      (norm_strip_point_le s (abs_levelStr_le_rhoOne_right s hθ h1 h2) (abs_hR_le s θ)) := by
  obtain ⟨b1, b2⟩ := levelStr_right_bounds s θ h1 h2
  have hhgt : levelHgt s θ (levelStr s θ x) = hR s θ := levelHgt_right s θ ((eR_ge s hθ).trans b1) b2
  unfold slabMap
  rw [pageStr_chart, pageHgt_chart, pageChart_val_tubeAt]
  change CassonNormalProduct.boundaryAction s (levelHgt s θ (levelStr s θ x), _) = _
  rw [hhgt]
  exact boundaryAction_tubeAt s _ z _ _ _ _ rfl

/-- **The slab over the left strip** `-ρ₁ ≤ x ≤ -ρ`: the tube point `(z, levelStr θ x + i ρ sin vL)`. -/
theorem slabMap_left {θ : ℝ} (hθ : θ ∈ levelRange) (z : loopCircle) (x : Strip s)
    (h1 : -rhoOne s ≤ (x : ℝ)) (h2 : (x : ℝ) ≤ -rho s) :
    slabMap s θ (pageChart s (z, x)) = tubeAt s z (((levelStr s θ x : ℝ) : ℂ) + (hL s θ : ℂ) * Complex.I)
      (norm_strip_point_le s (abs_levelStr_le_rhoOne_left s hθ h1 h2) (abs_hL_le s θ)) := by
  obtain ⟨b1, b2⟩ := levelStr_left_bounds s θ h1 h2
  have hhgt : levelHgt s θ (levelStr s θ x) = hL s θ := levelHgt_left s θ b1 (b2.trans (eL_le s hθ))
  unfold slabMap
  rw [pageStr_chart, pageHgt_chart, pageChart_val_tubeAt]
  change CassonNormalProduct.boundaryAction s (levelHgt s θ (levelStr s θ x), _) = _
  rw [hhgt]
  exact boundaryAction_tubeAt s _ z _ _ _ _ rfl

/-- The right meridian point `ρ e^{i vR}`. -/
theorem eR_add_hR_I (θ : ℝ) :
    ((eR s θ : ℝ) : ℂ) + (hR s θ : ℂ) * Complex.I = (rho s : ℂ) * (Circle.exp (vR θ) : ℂ) := by
  rw [Circle.coe_exp]
  unfold eR hR
  push_cast
  rw [Complex.exp_mul_I]
  ring

/-- The left meridian point `-ρ e^{-i vL} = ρ e^{i(π - vL)}`. -/
theorem eL_add_hL_I (θ : ℝ) :
    ((eL s θ : ℝ) : ℂ) + (hL s θ : ℂ) * Complex.I = (rho s : ℂ) * (Circle.exp (Real.pi - vL θ) : ℂ) := by
  rw [Circle.coe_exp]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    unfold eL
    rw [Real.cos_pi_sub]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    unfold hL
    rw [Real.sin_pi_sub]
    ring

/-- The right band edge point of the kept page. -/
def rightEdge : Strip s := ⟨rho s, by have := rho_pos s; exact ⟨by unfold rhoTwo; linarith, by unfold rhoTwo; linarith⟩⟩
/-- The left band edge point of the kept page. -/
def leftEdge : Strip s := ⟨-rho s, by have := rho_pos s; exact ⟨by unfold rhoTwo; linarith, by unfold rhoTwo; linarith⟩⟩

theorem norm_rho_circle (u : ℝ) : ‖(rho s : ℂ) * (Circle.exp u : ℂ)‖ ≤ rhoTwo s := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (rho_pos s).le]
  unfold rhoTwo; linarith [rho_pos s]

/-- **Right seam.** The level-`θ` slab over the right band edge is the meridian circle point `ρ e^{i vR θ}`. -/
theorem slabMap_rightEdge {θ : ℝ} (hθ : θ ∈ levelRange) (z : loopCircle) :
    slabMap s θ (pageChart s (z, rightEdge s)) = tubeAt s z ((rho s : ℂ) * (Circle.exp (vR θ) : ℂ))
      (norm_rho_circle s _) := by
  rw [slabMap_right s hθ z (rightEdge s) le_rfl (rho_lt_rhoOne s).le]
  have : levelStr s θ (rightEdge s : ℝ) = eR s θ := levelStr_rho s θ
  simp only [this, eR_add_hR_I]

/-- **Left seam.** The level-`θ` slab over the left band edge is the meridian circle point `ρ e^{i(π - vL θ)}`. -/
theorem slabMap_leftEdge {θ : ℝ} (hθ : θ ∈ levelRange) (z : loopCircle) :
    slabMap s θ (pageChart s (z, leftEdge s)) = tubeAt s z ((rho s : ℂ) * (Circle.exp (Real.pi - vL θ) : ℂ))
      (norm_rho_circle s _) := by
  rw [slabMap_left s hθ z (leftEdge s) (by change -rhoOne s ≤ -rho s; linarith [rho_lt_rhoOne s]) le_rfl]
  have : levelStr s θ (leftEdge s : ℝ) = eL s θ := levelStr_neg_rho s θ
  simp only [this, eL_add_hL_I]

/-! ### Injectivity and avoidance of the open small tube -/

/-- **The page law of the phase flow** over a phase window shorter than `2π`. -/
theorem boundaryAction_page_eq {p q : Page s} {a b : ℝ} (hab : |a - b| < 2 * Real.pi)
    (h : CassonNormalProduct.boundaryAction s (a, (p : GlobalPlumbingBoundaryDefs.BoundarySpace s)) =
      CassonNormalProduct.boundaryAction s (b, (q : GlobalPlumbingBoundaryDefs.BoundarySpace s))) :
    a = b ∧ p = q := by
  have h1 : CassonNormalProduct.parentAction s (a, (p : GlobalSelfPlumbing.Space s)) =
      CassonNormalProduct.parentAction s (b, (q : GlobalSelfPlumbing.Space s)) := congrArg Subtype.val h
  have h2 : CassonNormalProduct.parentAction s (-b + a, (p : GlobalSelfPlumbing.Space s)) =
      (q : GlobalSelfPlumbing.Space s) := by
    have := congrArg (fun x => CassonNormalProduct.parentAction s (-b, x)) h1
    simp only [CassonNormalProduct.parentAction_add] at this
    rw [neg_add_cancel, CassonNormalProduct.parentAction_zero] at this
    exact this
  have hmem : CassonNormalProduct.parentAction s (-b + a, (p : GlobalSelfPlumbing.Space s)) ∈
      GeneratorSeifertSurface.surfaceSet s := h2 ▸ q.2
  have h3 : Circle.exp (-b + a) = 1 := (CassonNormalProduct.parentAction_surface_iff s (-b + a) _ p.2).1 hmem
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h3
  have hπ := Real.pi_pos
  have habs : |(n : ℝ)| * (2 * Real.pi) < 2 * Real.pi := by
    have : |(n : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
      rw [← hn, show -b + a = a - b by ring]; exact hab
    rwa [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.pi)] at this
  have hn1 : |(n : ℝ)| < 1 := by nlinarith
  have hn0 : n = 0 := by
    have := abs_lt.1 hn1
    have h1' : (n : ℝ) < 1 := this.2
    have h2' : (-1 : ℝ) < n := this.1
    have : n < 1 := by exact_mod_cast h1'
    have : -1 < n := by exact_mod_cast h2'
    omega
  rw [hn0] at hn
  simp only [Int.cast_zero, zero_mul] at hn
  have hab' : a = b := by linarith
  refine ⟨hab', ?_⟩
  rw [show -b + a = 0 by linarith, CassonNormalProduct.parentAction_zero] at h2
  exact Subtype.ext (Subtype.ext h2)

/-- The kept page: the Seifert page minus the open small tube strip `|x| < ρ`. -/
def keptPage : Set (Page s) := {p | ∀ y : loopCircle × Strip s, pageChart s y = p → rho s ≤ |(y.2 : ℝ)|}

theorem pageHgt_mem {θ : ℝ} (hθ : θ ∈ levelRange) (p : Page s) :
    pageHgt s θ p ∈ Icc (-rho s) (2 * Real.pi - 1 / 4) := by
  by_cases hr : p ∈ range (pageChart s)
  · obtain ⟨y, rfl⟩ := hr
    rw [pageHgt_chart]
    exact levelHgt_mem s hθ _
  · rw [pageHgt_of_not_mem s θ hr]
    obtain ⟨h1, h2⟩ := hθ
    exact ⟨by linarith [rho_pos s], h2⟩

theorem pageHgt_strictMonoOn (p : Page s) : StrictMonoOn (fun θ => pageHgt s θ p) levelRange := by
  by_cases hr : p ∈ range (pageChart s)
  · obtain ⟨y, rfl⟩ := hr
    intro θ hθ θ' hθ' hlt
    change pageHgt s θ (pageChart s y) < pageHgt s θ' (pageChart s y)
    rw [pageHgt_chart, pageHgt_chart]
    exact levelHgt_strictMonoOn s _ hθ hθ' hlt
  · intro θ _ θ' _ hlt
    change pageHgt s θ p < pageHgt s θ' p
    rw [pageHgt_of_not_mem s θ hr, pageHgt_of_not_mem s θ' hr]
    exact hlt

theorem pageStr_mem_range_iff (θ : ℝ) (p : Page s) :
    pageStr s θ p ∈ range (pageChart s) ↔ p ∈ range (pageChart s) := by
  constructor
  · intro h
    by_contra hr
    rw [pageStr_of_not_mem s θ hr] at h
    exact hr h
  · rintro ⟨y, rfl⟩
    rw [pageStr_chart]
    exact ⟨_, rfl⟩

theorem pageStr_injOn {θ : ℝ} (hθ : θ ∈ levelRange) {p p' : Page s} (hp : p ∈ keptPage s)
    (hp' : p' ∈ keptPage s) (h : pageStr s θ p = pageStr s θ p') : p = p' := by
  by_cases hr : p ∈ range (pageChart s)
  · obtain ⟨y, rfl⟩ := hr
    have hr' : p' ∈ range (pageChart s) := (pageStr_mem_range_iff s θ p').1 (h ▸ ⟨_, (pageStr_chart s θ y).symm⟩)
    obtain ⟨y', rfl⟩ := hr'
    rw [pageStr_chart, pageStr_chart] at h
    have he := Prod.ext_iff.1 (pageChart_injective s h)
    have h1 : y.1 = y'.1 := he.1
    have h2 : levelStr s θ y.2 = levelStr s θ y'.2 := congrArg Subtype.val he.2
    have h3 : (y.2 : ℝ) = y'.2 := levelStr_injOn_kept s hθ (hp y rfl) (hp' y' rfl) h2
    rw [show y = y' from Prod.ext h1 (Subtype.ext h3)]
  · have hr' : p' ∉ range (pageChart s) := by
      intro hm
      have := (pageStr_mem_range_iff s θ p').2 hm
      rw [← h, pageStr_of_not_mem s θ hr] at this
      exact hr this
    rw [pageStr_of_not_mem s θ hr, pageStr_of_not_mem s θ hr'] at h
    exact h

theorem height_diff_lt {a b : ℝ} (ha : a ∈ Icc (-rho s) (2 * Real.pi - 1 / 4))
    (hb : b ∈ Icc (-rho s) (2 * Real.pi - 1 / 4)) : |a - b| < 2 * Real.pi := by
  have := rho_lt_eighth s
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  rw [abs_lt]; constructor <;> linarith

/-- **Injectivity of the tilted slab** on the level range times the kept page. -/
theorem slabMap_injOn {θ θ' : ℝ} (hθ : θ ∈ levelRange) (hθ' : θ' ∈ levelRange) {p p' : Page s}
    (hp : p ∈ keptPage s) (hp' : p' ∈ keptPage s) (h : slabMap s θ p = slabMap s θ' p') : θ = θ' ∧ p = p' := by
  unfold slabMap at h
  obtain ⟨hh, hstr⟩ := boundaryAction_page_eq s
    (height_diff_lt s (pageHgt_mem s hθ _) (pageHgt_mem s hθ' _)) h
  rw [hstr] at hh
  have hθθ : θ = θ' := (pageHgt_strictMonoOn s (pageStr s θ' p')).injOn hθ hθ' hh
  subst hθθ
  exact ⟨rfl, pageStr_injOn s hθ hp hp' hstr⟩

/-- **The tilted slab avoids the open small tube**: no slab point over the kept page is a tube point of normal norm
`< ρ`. -/
theorem slabMap_not_tube {θ : ℝ} (hθ : θ ∈ levelRange) {p : Page s} (hp : p ∈ keptPage s) (z : loopCircle)
    (w : ℂ) (hw : ‖w‖ < rho s) :
    slabMap s θ p ≠ tubeAt s z w (hw.le.trans (by unfold rhoTwo; linarith [rho_pos s])) := by
  intro h
  have hρ := rho_pos s
  have hre : |w.re| < rhoTwo s := (Complex.abs_re_le_norm w).trans_lt (hw.trans (by unfold rhoTwo; linarith))
  set y : loopCircle × Strip s := (z, ⟨w.re, abs_lt.1 hre⟩) with hy
  have htube : tubeAt s z w (hw.le.trans (by unfold rhoTwo; linarith)) =
      CassonNormalProduct.boundaryAction s (w.im, ((pageChart s y : Page s) : GlobalPlumbingBoundaryDefs.BoundarySpace s)) := by
    rw [pageChart_val_tubeAt]
    refine (boundaryAction_tubeAt s _ z _ _ _ _ ?_).symm
    apply Complex.ext <;> simp [hy]
  rw [htube] at h
  unfold slabMap at h
  have him : |w.im| ≤ rho s := (Complex.abs_im_le_norm w).trans hw.le
  obtain ⟨hh, hstr⟩ := boundaryAction_page_eq s
    (height_diff_lt s (pageHgt_mem s hθ _) ⟨by linarith [(abs_le.1 him).1], by
      have := rho_lt_eighth s; have := (abs_le.1 him).2; linarith [Real.two_le_pi]⟩) h
  have hr : p ∈ range (pageChart s) := (pageStr_mem_range_iff s θ p).1 (hstr ▸ ⟨y, rfl⟩)
  obtain ⟨y', rfl⟩ := hr
  rw [pageStr_chart] at hstr
  rw [pageStr_chart, pageHgt_chart] at hh
  have he := pageChart_injective s hstr
  have hx : levelStr s θ y'.2 = w.re := congrArg (fun q => ((q.2 : Strip s) : ℝ)) he
  have hk := hp y' rfl
  have hsq : w.re ^ 2 + w.im ^ 2 < rho s ^ 2 := by
    have h0 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have : ‖w‖ ^ 2 < rho s ^ 2 := by nlinarith [norm_nonneg w]
    linarith
  have hwre : |w.re| < rho s := by
    have := sq_abs w.re
    nlinarith [abs_nonneg w.re, sq_nonneg w.im]
  change levelHgt s θ (levelStr s θ y'.2) = w.im at hh
  rcases le_or_gt 0 (y'.2 : ℝ) with h0 | h0
  · rw [abs_of_nonneg h0] at hk
    by_cases h2 : (y'.2 : ℝ) ≤ rhoOne s
    · obtain ⟨b1, b2⟩ := levelStr_right_bounds s θ hk h2
      rw [levelHgt_right s θ ((eR_ge s hθ).trans b1) b2] at hh
      have heR := eR_ge s hθ
      have hsum := eR_sq_add_hR_sq s θ
      rw [hx] at b1
      have : eR s θ ^ 2 ≤ w.re ^ 2 := by nlinarith
      rw [← hh] at hsq
      linarith
    · rw [not_le] at h2
      rw [levelStr_of_ge s θ h2.le] at hx
      rw [hx] at h2
      have := abs_lt.1 hwre
      linarith [rho_lt_rhoOne s]
  · rw [abs_of_neg h0] at hk
    by_cases h2 : -rhoOne s ≤ (y'.2 : ℝ)
    · obtain ⟨b1, b2⟩ := levelStr_left_bounds s θ h2 (by linarith)
      rw [levelHgt_left s θ b1 (b2.trans (eL_le s hθ))] at hh
      have heL := eL_le s hθ
      have hsum := eL_sq_add_hL_sq s θ
      rw [hx] at b2
      have : eL s θ ^ 2 ≤ w.re ^ 2 := by nlinarith
      rw [← hh] at hsq
      linarith
    · rw [not_le] at h2
      rw [levelStr_of_le s θ h2.le] at hx
      rw [hx] at h2
      have := abs_lt.1 hwre
      linarith [rho_lt_rhoOne s]

/-! ### The meridian-disk part of the slab and the cap seams -/

/-- The meridian angle of side `b` at level `θ`. It is `vR θ` on the right (`b = true`, cap `w = +ρ`) and `π - vL θ`
on the left. -/
def sideAngle (b : Bool) (θ : ℝ) : ℝ := if b then vR θ else Real.pi - vL θ

theorem rho_circle_mem (u : ℝ) : rho s • ((Circle.exp u : Circle) : ℂ) ∈ closedBall (0 : ℂ) (rho s) := by
  rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (rho_pos s).le]

/-- **The meridian-disk part of the tilted slab**: the child cell over `d` at the side-`b` meridian point of level
`θ`. -/
def capSlab (θ : ℝ) (b : Bool) (d : GeneratorRadiusChange.HandleDisk) :
    GeneratorRadiusChange.Filled s (rho_protected s) :=
  adjunctionCell (GeneratorRadiusChange.handleAttach (rho s)) (GeneratorRadiusChange.restrictedTube s (rho_protected s))
    (d, ⟨rho s • ((Circle.exp (sideAngle b θ) : Circle) : ℂ), rho_circle_mem s _⟩)

/-- The kept band edge of side `b`. -/
def sideEdge (b : Bool) : Strip s := if b then rightEdge s else leftEdge s

theorem slabMap_sideEdge {θ : ℝ} (hθ : θ ∈ levelRange) (z : loopCircle) (b : Bool) :
    slabMap s θ (pageChart s (z, sideEdge s b)) = tubeAt s z ((rho s : ℂ) * (Circle.exp (sideAngle b θ) : ℂ))
      (norm_rho_circle s _) := by
  cases b
  · exact slabMap_leftEdge s hθ z
  · exact slabMap_rightEdge s hθ z

/-- **The cap seams.** In the small filled space, the level-`θ` slab over the side-`b` band edge at loop angle `z` IS the
meridian cell over the boundary point `z` of the handle disk. -/
theorem slabMap_cap_seam {θ : ℝ} (hθ : θ ∈ levelRange) (z : loopCircle) (b : Bool) :
    adjunctionLower (i := GeneratorRadiusChange.handleAttach (rho s))
        (GeneratorRadiusChange.restrictedTube s (rho_protected s))
        ((slabMap s θ (pageChart s (z, sideEdge s b)) : GlobalPlumbingBoundaryDefs.BoundarySpace s) :
          GlobalSelfPlumbing.Space s) =
      capSlab s θ b ⟨(AddCircle.homeomorphCircle one_ne_zero z : Circle), by simp⟩ := by
  rw [slabMap_sideEdge s hθ z b]
  unfold capSlab
  change _ = adjunctionCell _ _ (GeneratorRadiusChange.handleAttach (rho s) (z, ⟨_, rho_circle_mem s _⟩))
  rw [adjunction_coherence]
  congr 1

/-- The page chart misses everything outside the tube strip: such page points are moved by the pure phase flow. -/
theorem slabMap_of_not_mem_range (θ : ℝ) {p : Page s} (hp : p ∉ range (pageChart s)) :
    slabMap s θ p = CassonNormalProduct.boundaryAction s (θ, (p : GlobalPlumbingBoundaryDefs.BoundarySpace s)) :=
  slabMap_far s θ (fun hm => hp ((image_subset_range _ _) hm))

end Poincare4D.ActualBoundaryPsi
