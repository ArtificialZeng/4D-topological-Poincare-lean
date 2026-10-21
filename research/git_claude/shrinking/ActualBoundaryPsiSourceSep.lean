import ActualBoundaryPsiChi

/-!
# CP2.9: source separation of the four pieces

Same task (CL-ACTUAL-BOUNDARY-PSI), `CP2-GLUING-DESIGN.md`, source separation. Where a slab or window source point
lies on another source piece, the source parameter is on the corresponding seam.

* **Lower points of the forced pieces.**
  * `coface_eq_lowerS`: a small coface point that is a lower point is on the coface edge `‖z‖ = 2`, where it is the
    tube point `(loopOf z, ρ e^{iu})`. This uses the library `adjunctionCell_eq_lower_iff`.
  * `outer_eq_lowerS`: a small parent point that is a lower point is in the outer region.
* **The outer region.**
  * `flow_mem_outer`: the outer region is invariant under the phase flow.
  * `page_outer`: its page points are the outer page points `outerPage x`, `‖x‖ = 8`. This uses `surfaceSet_eq_union`,
    `outsideCondition` and `disjoint_outerMark_localInclusion`.
* **The closed small tube.**
  * `slabMap_tube_closed`: a slab point over a kept page point in the CLOSED small tube is over a band edge
    `pageChart (z, ±ρ)`. This is the closed version of `slabMap_not_tube`.
  * `windowCol_tube_closed`: a window column point in the closed small tube is on the tube circle `‖w‖ = ρ`. It is
    either a column bottom on the floor tube shadow (`Im w ≥ 0`, `Re w ∈ [eL θF, eR θF]`) or a column top on the
    ceiling tube shadow (`Im w ≤ 0`, `Re w ∈ [eL θC, eR θC]`).
* **`slab_eq_window`**: a slab point over a kept page point that is a window column point is on the floor slab at a
  column bottom, or on the ceiling slab at a column top. This uses the orbit return law and
  `pageHgt ≤ floorAt`, `ceilAt ≤ pageHgt`.
* **`coface_window_longitude`**: a small coface point that is a window column point has its longitude in the floor
  band range `[vR θF, π - vL θF]` or in the ceiling band range `[π - vL θC, 2π + vR θC]`.

Not claimed: the target side of the separation, injectivity of `χ`, ψ.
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

variable (s : Bool)

section SourceSep

/-! ### Lower points of the forced pieces -/

theorem lowerS_injective : Function.Injective (lowerS s) :=
  Manifold.Attachment.adjunctionLower_injective _ _ (handleAttach_injective (rho s))

theorem norm_rho_toCircle (u : Real.Angle) : ‖rho s • ((u.toCircle : Circle) : ℂ)‖ = rho s := by
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (rho_pos s).le]

theorem norm_rho_toCircle_le (u : Real.Angle) : ‖rho s • ((u.toCircle : Circle) : ℂ)‖ ≤ rhoTwo s := by
  rw [norm_rho_toCircle]; unfold rhoTwo; linarith [rho_pos s]

/-- **A small coface point that is a lower point is a tube point of the coface edge.** -/
theorem coface_eq_lowerS {a : Parameters} {P : GlobalSelfPlumbing.Space s}
    (h : ((smallSourceCoface s a : radiusBoundary s (rho_pos s) (rho_protected s)) :
      GeneratorRadiusChange.Filled s (rho_protected s)) = lowerS s P) :
    ∃ hz : ‖(a.2 : ℂ)‖ = 2, P = ((tubeAt s (loopOf a.2 hz) (rho s • ((a.1.toCircle : Circle) : ℂ))
      (norm_rho_toCircle_le s a.1) : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s) := by
  obtain ⟨c, hc1, hc2⟩ := (Manifold.Attachment.adjunctionCell_eq_lower_iff _ _ (handleAttach_injective (rho s)) _ P).1 h
  have hd : ((AddCircle.homeomorphCircle one_ne_zero c.1 : Circle) : ℂ) = (1 / 2 : ℝ) • (a.2 : ℂ) :=
    congrArg (fun x : GeneratorRadiusChange.HandleDisk × closedBall (0 : ℂ) (rho s) => ((x.1 : ℂ))) hc1
  have hw : (c.2 : ℂ) = rho s • ((a.1.toCircle : Circle) : ℂ) :=
    congrArg (fun x : GeneratorRadiusChange.HandleDisk × closedBall (0 : ℂ) (rho s) => ((x.2 : ℂ))) hc1
  have hz : ‖(a.2 : ℂ)‖ = 2 := by
    have h1 := congrArg norm hd
    rw [Circle.norm_coe, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
    linarith
  refine ⟨hz, ?_⟩
  have hc : c.1 = loopOf a.2 hz :=
    (AddCircle.homeomorphCircle one_ne_zero).injective (Circle.ext (hd.trans (homeomorphCircle_loopOf a.2 hz).symm))
  have hce : c = (loopOf a.2 hz, ⟨rho s • ((a.1.toCircle : Circle) : ℂ),
      mem_closedBall_zero_iff.2 (norm_rho_toCircle s a.1).le⟩) := Prod.ext hc (Subtype.ext hw)
  rw [← hc2, hce]
  rfl

/-- **A small parent point that is a lower point is in the outer region.** -/
theorem outer_eq_lowerS {a : FiniteKinkPorts.OuterTorus 1} {P : GlobalPlumbingBoundaryDefs.BoundarySpace s}
    (h : ((smallSourceOuter s a : radiusBoundary s (rho_pos s) (rho_protected s)) :
      GeneratorRadiusChange.Filled s (rho_protected s)) = lowerS s (P : GlobalSelfPlumbing.Space s)) :
    P ∈ outerRegion s := by
  set m := FiniteSingleCancellation.outerCoordinates (FiniteCorrectedOuterMark.markingTwist (sgn s) a) with hm
  have h' : lowerS s (GlobalSelfPlumbing.outsideInclusion s (GlobalSelfPlumbing.outerMarkOutside m)) =
      lowerS s (P : GlobalSelfPlumbing.Space s) := h
  exact ⟨GlobalSelfPlumbing.outerMarkOutside m, mem_sphere_zero_iff_norm.1 m.1.2, (lowerS_injective s h').symm⟩

/-! ### The outer region -/

/-- **The outer region is flow invariant.** -/
theorem flow_mem_outer (φ : ℝ) {x : GlobalPlumbingBoundaryDefs.BoundarySpace s}
    (h : CassonNormalProduct.boundaryAction s (φ, x) ∈ outerRegion s) : x ∈ outerRegion s := by
  obtain ⟨p, hp3, hpx⟩ := h
  have hx : x = CassonNormalProduct.boundaryAction s (-φ, CassonNormalProduct.boundaryAction s (φ, x)) := by
    rw [boundaryAction_add, neg_add_cancel, boundaryAction_zero']
  refine ⟨CassonNormalProduct.outsideAction (-φ) p, hp3, ?_⟩
  rw [hx]
  change CassonNormalProduct.parentAction s (-φ, ((CassonNormalProduct.boundaryAction s (φ, x) :
    GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s)) = _
  rw [hpx, CassonNormalProduct.parentAction_outside]

/-- **The page points of the outer region are the outer page points.** -/
theorem page_outer {k : Page s} (hk : (k : GlobalPlumbingBoundaryDefs.BoundarySpace s) ∈ outerRegion s) :
    ∃ (x : ℂ) (hx : ‖x‖ = 8), (k : GlobalPlumbingBoundaryDefs.BoundarySpace s) = outerPage s hx := by
  obtain ⟨p, hp3, hpk⟩ := hk
  have hmem := (Set.ext_iff.mp (GeneratorSeifertSurface.surfaceSet_eq_union s) _).mp k.property
  have hcond : GeneratorSeifertSurface.outsideCondition s p := by
    rcases hmem with ⟨y, _, hy⟩ | ⟨p', hp', hp'e⟩
    · exfalso
      have hpo : GlobalSelfPlumbing.outsideInclusion s p =
          GlobalSelfPlumbing.outerMark s (⟨(p.1 : ℂ), mem_sphere_zero_iff_norm.2 hp3⟩, p.2) := rfl
      apply Set.disjoint_left.1 (GlobalSelfPlumbing.disjoint_outerMark_localInclusion s)
        ⟨(⟨(p.1 : ℂ), mem_sphere_zero_iff_norm.2 hp3⟩, p.2), rfl⟩
      rw [← hpo, ← hpk]
      exact ⟨y, hy⟩
    · have : p' = p := (GlobalSelfPlumbing.isClosedEmbedding_outsideInclusion s).injective (hp'e.trans hpk)
      rw [← this]; exact hp'
  have hx8 : ‖(8 / 3 : ℝ) • (p.1 : ℂ)‖ = 8 := by
    rw [norm_smul, hp3, Real.norm_of_nonneg (by norm_num)]; norm_num
  refine ⟨(8 / 3 : ℝ) • (p.1 : ℂ), hx8, ?_⟩
  apply Subtype.ext
  rw [hpk]
  have hb : (⟨(3 / 8 : ℝ) • ((8 / 3 : ℝ) • (p.1 : ℂ)), outer_three_mem hx8⟩ : sphere (0 : ℂ) 3) =
      ⟨(p.1 : ℂ), mem_sphere_zero_iff_norm.2 hp3⟩ :=
    Subtype.ext (show (3 / 8 : ℝ) • ((8 / 3 : ℝ) • (p.1 : ℂ)) = (p.1 : ℂ) by rw [smul_smul]; norm_num)
  have hob : GeneratorOutsideSurface.outerBase ⟨(3 / 8 : ℝ) • ((8 / 3 : ℝ) • (p.1 : ℂ)), outer_three_mem hx8⟩ = p.1 := by
    rw [hb]; rfl
  change GlobalSelfPlumbing.outsideInclusion s p = GlobalSelfPlumbing.outsideInclusion s
    (GeneratorOutsideSurface.outerBase ⟨(3 / 8 : ℝ) • ((8 / 3 : ℝ) • (p.1 : ℂ)), outer_three_mem hx8⟩, _)
  congr 1
  refine Prod.ext hob.symm (Subtype.ext ?_)
  rw [hcond]
  simp only [hob]

/-! ### The closed small tube -/

theorem tubeAt_eq_flow (z : loopCircle) (w : ℂ) (hw2 : ‖w‖ ≤ rhoTwo s) (hw : ‖w‖ ≤ rho s) :
    ∃ y : loopCircle × Strip s, (y.2 : ℝ) = w.re ∧ y.1 = z ∧ tubeAt s z w hw2 =
      CassonNormalProduct.boundaryAction s (w.im, ((pageChart s y : Page s) : GlobalPlumbingBoundaryDefs.BoundarySpace s)) := by
  have hρ := rho_pos s
  have hre : |w.re| < rhoTwo s := (Complex.abs_re_le_norm w).trans_lt (hw.trans_lt (by unfold rhoTwo; linarith))
  refine ⟨(z, ⟨w.re, abs_lt.1 hre⟩), rfl, rfl, ?_⟩
  rw [pageChart_val_tubeAt]
  refine (boundaryAction_tubeAt s _ z _ _ _ _ ?_).symm
  apply Complex.ext <;> simp

theorem tube_sq_le {w : ℂ} (hw : ‖w‖ ≤ rho s) : w.re ^ 2 + w.im ^ 2 ≤ rho s ^ 2 := by
  have h0 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  nlinarith [norm_nonneg w]

theorem norm_eq_of_sq {w : ℂ} (h : w.re ^ 2 + w.im ^ 2 = rho s ^ 2) : ‖w‖ = rho s := by
  have h0 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [h] at h0
  exact (sq_eq_sq₀ (norm_nonneg w) (rho_pos s).le).1 h0

/-- **A slab point over a kept page point in the CLOSED small tube is over a band edge.** -/
theorem slabMap_tube_closed {θ : ℝ} (hθ : θ ∈ levelRange) {p : Page s} (hp : p ∈ keptPage s) (z : loopCircle)
    (w : ℂ) (hw2 : ‖w‖ ≤ rhoTwo s) (hw : ‖w‖ ≤ rho s) (h : slabMap s θ p = tubeAt s z w hw2) :
    p = pageChart s (z, rightEdge s) ∨ p = pageChart s (z, leftEdge s) := by
  have hρ := rho_pos s
  obtain ⟨y, hy2, hy1, htube⟩ := tubeAt_eq_flow s z w hw2 hw
  rw [htube] at h
  unfold slabMap at h
  have him : |w.im| ≤ rho s := (Complex.abs_im_le_norm w).trans hw
  obtain ⟨hh, hstr⟩ := boundaryAction_page_eq s
    (height_diff_lt s (pageHgt_mem s hθ _) ⟨by linarith [(abs_le.1 him).1], by
      have := rho_lt_eighth s; have := (abs_le.1 him).2; linarith [Real.two_le_pi]⟩) h
  have hr : p ∈ range (pageChart s) := (pageStr_mem_range_iff s θ p).1 (hstr ▸ ⟨y, rfl⟩)
  obtain ⟨y', rfl⟩ := hr
  rw [pageStr_chart] at hstr
  rw [pageStr_chart, pageHgt_chart] at hh
  have he := pageChart_injective s hstr
  have hz : y'.1 = z := (congrArg Prod.fst he).trans hy1
  have hx : levelStr s θ y'.2 = w.re := (congrArg (fun q => ((q.2 : Strip s) : ℝ)) he).trans hy2
  have hk := hp y' rfl
  have hsq := tube_sq_le s hw
  have hwre : |w.re| ≤ rho s := by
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
      have hle : w.re ≤ eR s θ := by
        rw [← hh] at hsq
        nlinarith
      have heq : w.re = eR s θ := le_antisymm hle b1
      have hy2' : (y'.2 : ℝ) = rho s :=
        (levelStr_strictMonoOn_right s θ).injOn hk (mem_Ici.2 le_rfl) (by rw [hx, heq, levelStr_rho])
      left
      exact congrArg (pageChart s) (Prod.ext hz (Subtype.ext hy2'))
    · rw [not_le] at h2
      rw [levelStr_of_ge s θ h2.le] at hx
      rw [hx] at h2
      have := abs_le.1 hwre
      linarith [rho_lt_rhoOne s]
  · rw [abs_of_neg h0] at hk
    have hk' : (y'.2 : ℝ) ≤ -rho s := by linarith
    by_cases h2 : -rhoOne s ≤ (y'.2 : ℝ)
    · obtain ⟨b1, b2⟩ := levelStr_left_bounds s θ h2 hk'
      rw [levelHgt_left s θ b1 (b2.trans (eL_le s hθ))] at hh
      have heL := eL_le s hθ
      have hsum := eL_sq_add_hL_sq s θ
      rw [hx] at b2
      have hle : eL s θ ≤ w.re := by
        rw [← hh] at hsq
        nlinarith
      have heq : w.re = eL s θ := le_antisymm b2 hle
      have hy2' : (y'.2 : ℝ) = -rho s :=
        (levelStr_strictMonoOn_left s θ).injOn hk' (mem_Iic.2 le_rfl) (by rw [hx, heq, levelStr_neg_rho])
      right
      exact congrArg (pageChart s) (Prod.ext hz (Subtype.ext hy2'))
    · rw [not_le] at h2
      rw [levelStr_of_le s θ h2.le] at hx
      rw [hx] at h2
      have := abs_le.1 hwre
      linarith [rho_lt_rhoOne s]

theorem colH_zero (p : Page s) : colH s (p, 0) = floorAt s p := by unfold colH; simp

theorem colH_one (p : Page s) : colH s (p, 1) = 2 * Real.pi + ceilAt s (pageTau s p) := by unfold colH; simp

/-- **A window column point in the closed small tube is on the tube circle, at a column bottom over the floor tube
shadow or at a column top over the ceiling tube shadow.** -/
theorem windowCol_tube_closed (q : Page s × I) (z : loopCircle) (w : ℂ) (hw2 : ‖w‖ ≤ rhoTwo s)
    (hw : ‖w‖ ≤ rho s) (h : windowCol s q = tubeAt s z w hw2) :
    ‖w‖ = rho s ∧ ((q.2 = 0 ∧ 0 ≤ w.im ∧ eL s thF ≤ w.re ∧ w.re ≤ eR s thF) ∨
      (q.2 = 1 ∧ w.im ≤ 0 ∧ eL s thC ≤ w.re ∧ w.re ≤ eR s thC)) := by
  have hρ := rho_pos s
  have hρ8 := rho_lt_eighth s
  obtain ⟨y, hy2, _, htube⟩ := tubeAt_eq_flow s z w hw2 hw
  rw [htube] at h
  unfold windowCol at h
  have him : |w.im| ≤ rho s := (Complex.abs_im_le_norm w).trans hw
  have hsq := tube_sq_le s hw
  have hwre : |w.re| ≤ rho s := by
    have := sq_abs w.re
    nlinarith [abs_nonneg w.re, sq_nonneg w.im]
  have hnn : 0 ≤ rho s ^ 2 - w.re ^ 2 := by nlinarith [sq_nonneg w.im]
  have hsqrt : |w.im| ≤ Real.sqrt (rho s ^ 2 - w.re ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hsq2 := Real.sq_sqrt hnn
  obtain ⟨hc1, hc2⟩ := colH_mem s q
  have hF := floorAt_le_colH s q
  have hT := colH_le_top s q
  have hpi := Real.two_le_pi
  have hwre1 : |w.re| ≤ rhoOne s := hwre.trans (rho_lt_rhoOne s).le
  by_cases hd : colH s q - w.im < Real.pi
  · -- the same page: a column bottom
    obtain ⟨hcw, hpq⟩ := boundaryAction_page_eq s (by
      rw [abs_lt]; constructor <;> linarith [(abs_le.1 him).2, (abs_le.1 him).1]) h
    have hfl : floorAt s q.1 = floorH s w.re := by rw [hpq, floorAt_chart, hy2]
    have hfh : Real.sqrt (rho s ^ 2 - w.re ^ 2) ≤ floorH s w.re := le_max_right _ _
    have e1 : w.im = Real.sqrt (rho s ^ 2 - w.re ^ 2) := by
      apply le_antisymm (le_trans (le_abs_self _) hsqrt)
      linarith
    have e2 : colH s q = floorAt s q.1 := by linarith
    have hq2 : q.2 = 0 := by
      have : colH s (q.1, q.2) = colH s (q.1, 0) := by rw [colH_zero]; exact e2
      exact (colH_strictMono s q.1).injective this
    have hfeq : floorH s w.re = Real.sqrt (rho s ^ 2 - w.re ^ 2) := by linarith
    have hlev : levelHgt s thF w.re ≤ Real.sqrt (rho s ^ 2 - w.re ^ 2) := hfeq ▸ le_max_left _ _
    refine ⟨norm_eq_of_sq s (by rw [e1, hsq2]; ring), Or.inl ⟨hq2, by rw [e1]; exact Real.sqrt_nonneg _, ?_, ?_⟩⟩
    · by_contra hc
      rw [not_le] at hc
      have heL := eL_le s thF_mem
      rw [levelHgt_left s thF (by linarith [(abs_le.1 hwre1).1]) (by linarith)] at hlev
      have hpos := hL_thF_pos s
      have hsum := eL_sq_add_hL_sq s thF
      have : hL s thF ^ 2 ≤ rho s ^ 2 - w.re ^ 2 := by
        have := mul_le_mul hlev hlev hpos.le (Real.sqrt_nonneg _)
        nlinarith
      nlinarith
    · by_contra hc
      rw [not_le] at hc
      have heR := eR_ge s thF_mem
      rw [levelHgt_right s thF (by linarith) (by linarith [(abs_le.1 hwre1).2])] at hlev
      have hpos := hR_thF_pos s
      have hsum := eR_sq_add_hR_sq s thF
      have : hR s thF ^ 2 ≤ rho s ^ 2 - w.re ^ 2 := by
        have := mul_le_mul hlev hlev hpos.le (Real.sqrt_nonneg _)
        nlinarith
      nlinarith
  · -- the next page: a column top
    rw [not_lt] at hd
    have h' : CassonNormalProduct.boundaryAction s (colH s q - 2 * Real.pi,
        ((pageTau s q.1 : Page s) : GlobalPlumbingBoundaryDefs.BoundarySpace s)) =
        CassonNormalProduct.boundaryAction s (w.im, ((pageChart s y : Page s) :
          GlobalPlumbingBoundaryDefs.BoundarySpace s)) := by
      rw [← h, ← boundaryAction_two_pi_add]; congr 2; ring
    have hcl := ceilAt_le s (pageTau s q.1)
    obtain ⟨hcw, hpq⟩ := boundaryAction_page_eq s (by
      rw [abs_lt]; constructor <;> linarith [(abs_le.1 him).2, (abs_le.1 him).1]) h'
    have hcel : ceilAt s (pageTau s q.1) = ceilH s w.re := by rw [hpq, ceilAt_chart, hy2]
    have hbump : ceilBump s w.re = -Real.sqrt (rho s ^ 2 - w.re ^ 2) := by
      unfold ceilBump
      rw [max_eq_left (by linarith [hwre]), mul_zero, zero_div, add_zero]
    have hch : ceilH s w.re ≤ -Real.sqrt (rho s ^ 2 - w.re ^ 2) := hbump ▸ min_le_right _ _
    have e1 : w.im = -Real.sqrt (rho s ^ 2 - w.re ^ 2) := by
      apply le_antisymm (by linarith)
      linarith [neg_abs_le w.im]
    have e2 : colH s q = 2 * Real.pi + ceilAt s (pageTau s q.1) := by linarith
    have hq2 : q.2 = 1 := by
      have : colH s (q.1, q.2) = colH s (q.1, 1) := by rw [colH_one]; exact e2
      exact (colH_strictMono s q.1).injective this
    have hceq : ceilH s w.re = -Real.sqrt (rho s ^ 2 - w.re ^ 2) := by linarith
    have hlev : -Real.sqrt (rho s ^ 2 - w.re ^ 2) ≤ levelHgt s thC w.re := hceq ▸ min_le_left _ _
    refine ⟨norm_eq_of_sq s (by rw [e1, neg_sq, hsq2]; ring),
      Or.inr ⟨hq2, by rw [e1]; exact neg_nonpos.2 (Real.sqrt_nonneg _), ?_, ?_⟩⟩
    · by_contra hc
      rw [not_le] at hc
      have heL := eL_le s thC_mem
      rw [levelHgt_left s thC (by linarith [(abs_le.1 hwre1).1]) (by linarith)] at hlev
      have hneg := hL_thC_neg s
      have hsum := eL_sq_add_hL_sq s thC
      have : hL s thC ^ 2 ≤ rho s ^ 2 - w.re ^ 2 := by
        have h3 : -hL s thC ≤ Real.sqrt (rho s ^ 2 - w.re ^ 2) := by linarith
        have := mul_le_mul h3 h3 (by linarith) (Real.sqrt_nonneg _)
        nlinarith
      nlinarith
    · by_contra hc
      rw [not_le] at hc
      have heR := eR_ge s thC_mem
      rw [levelHgt_right s thC (by linarith) (by linarith [(abs_le.1 hwre1).2])] at hlev
      have hneg := hR_thC_neg s
      have hsum := eR_sq_add_hR_sq s thC
      have : hR s thC ^ 2 ≤ rho s ^ 2 - w.re ^ 2 := by
        have h3 : -hR s thC ≤ Real.sqrt (rho s ^ 2 - w.re ^ 2) := by linarith
        have := mul_le_mul h3 h3 (by linarith) (Real.sqrt_nonneg _)
        nlinarith
      nlinarith


/-! ### Slab points that are window column points -/

theorem pageHgt_le_floorAt {θ : ℝ} (hθ : θ ∈ levelRange) (p : Page s) : pageHgt s θ p ≤ floorAt s p := by
  by_cases hr : p ∈ range (pageChart s)
  · obtain ⟨y, rfl⟩ := hr
    rw [pageHgt_chart, floorAt_chart]
    exact le_trans ((levelHgt_strictMonoOn s _).monotoneOn hθ thF_mem hθ.2) (le_max_left _ _)
  · rw [pageHgt_of_not_mem s θ hr, floorAt_of_not_mem s hr]; exact hθ.2

theorem ceilAt_le_pageHgt {θ : ℝ} (hθ : θ ∈ levelRange) (p : Page s) : ceilAt s p ≤ pageHgt s θ p := by
  by_cases hr : p ∈ range (pageChart s)
  · obtain ⟨y, rfl⟩ := hr
    rw [pageHgt_chart, ceilAt_chart]
    exact le_trans (min_le_left _ _) ((levelHgt_strictMonoOn s _).monotoneOn thC_mem hθ hθ.1)
  · rw [pageHgt_of_not_mem s θ hr, ceilAt_of_not_mem s hr]; exact hθ.1

/-- **A slab point that is a window column point** is on the floor slab at a column bottom, or on the ceiling slab
at a column top. -/
theorem slab_eq_window {θ : ℝ} (hθ : θ ∈ levelRange) (k : Page s) (q : Page s × I)
    (h : slabMap s θ k = windowCol s q) : (θ = thF ∧ q.2 = 0) ∨ (θ = thC ∧ q.2 = 1) := by
  have hρ := rho_pos s
  have hρ8 := rho_lt_eighth s
  have hpi := Real.two_le_pi
  unfold slabMap windowCol at h
  set k' := pageStr s θ k with hk'
  have hm := pageHgt_mem s hθ k'
  obtain ⟨hc1, hc2⟩ := colH_mem s q
  have hF := floorAt_le_colH s q
  have hT := colH_le_top s q
  by_cases hd : colH s q - pageHgt s θ k' < Real.pi
  · obtain ⟨he, hk⟩ := boundaryAction_page_eq s (by rw [abs_lt]; constructor <;> linarith [hm.1, hm.2]) h
    left
    have he' : pageHgt s θ q.1 = colH s q := by rw [← hk]; exact he
    have hF' : floorAt s k' ≤ colH s q := by rw [hk]; exact hF
    have h1 := pageHgt_le_floorAt s thF_mem k'
    have h2 : floorAt s k' ≤ pageHgt s θ k' := by linarith
    have hθF : θ = thF := by
      by_contra hne
      have hlt : θ < thF := lt_of_le_of_ne hθ.2 hne
      have := pageHgt_strictMonoOn s k' hθ thF_mem hlt
      linarith
    refine ⟨hθF, ?_⟩
    have e : colH s q = floorAt s q.1 := by
      have := pageHgt_le_floorAt s hθ q.1
      linarith
    have : colH s (q.1, q.2) = colH s (q.1, 0) := by rw [colH_zero]; exact e
    exact (colH_strictMono s q.1).injective this
  · rw [not_lt] at hd
    have h' : CassonNormalProduct.boundaryAction s (pageHgt s θ k', (k' : GlobalPlumbingBoundaryDefs.BoundarySpace s)) =
        CassonNormalProduct.boundaryAction s (colH s q - 2 * Real.pi,
          ((pageTau s q.1 : Page s) : GlobalPlumbingBoundaryDefs.BoundarySpace s)) := by
      rw [h, ← boundaryAction_two_pi_add]; congr 2; ring
    have hcl := ceilAt_le s (pageTau s q.1)
    have hcl2 := neg_rho_le_ceilAt s (pageTau s q.1)
    obtain ⟨he, hk⟩ := boundaryAction_page_eq s (by rw [abs_lt]; constructor <;> linarith [hm.1, hm.2]) h'
    right
    have he' : pageHgt s θ (pageTau s q.1) = colH s q - 2 * Real.pi := by rw [← hk]; exact he
    have hT' : colH s q ≤ 2 * Real.pi + ceilAt s k' := by rw [hk]; exact hT
    have h1 := ceilAt_le_pageHgt s thC_mem k'
    have h2 : pageHgt s θ k' ≤ ceilAt s k' := by linarith
    have hθC : θ = thC := by
      by_contra hne
      have hlt : thC < θ := lt_of_le_of_ne hθ.1 (Ne.symm hne)
      have := pageHgt_strictMonoOn s k' thC_mem hθ hlt
      linarith
    refine ⟨hθC, ?_⟩
    have e : colH s q = 2 * Real.pi + ceilAt s (pageTau s q.1) := by
      have := ceilAt_le_pageHgt s hθ (pageTau s q.1)
      linarith
    have : colH s (q.1, q.2) = colH s (q.1, 1) := by rw [colH_one]; exact e
    exact (colH_strictMono s q.1).injective this

/-! ### Coface points that are window column points -/

/-- **The source window longitudes.** A small coface point that is a window column point is on the coface edge,
with longitude in the floor band range or in the ceiling band range. -/
theorem coface_window_longitude {a : Parameters} {q : Page s × I}
    (h : ((smallSourceCoface s a : radiusBoundary s (rho_pos s) (rho_protected s)) :
      GeneratorRadiusChange.Filled s (rho_protected s)) =
        lowerS s ((windowCol s q : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s)) :
    ‖(a.2 : ℂ)‖ = 2 ∧
    ((∃ u : ℝ, vR thF ≤ u ∧ u ≤ Real.pi - vL thF ∧ a.1 = ((u : ℝ) : Real.Angle)) ∨
     (∃ u : ℝ, Real.pi - vL thC ≤ u ∧ u ≤ 2 * Real.pi + vR thC ∧ a.1 = ((u : ℝ) : Real.Angle))) := by
  have hρ := rho_pos s
  have hpi := Real.two_le_pi
  have hpi4 := Real.pi_le_four
  obtain ⟨hz, hP⟩ := coface_eq_lowerS s h
  have hP' : windowCol s q = tubeAt s (loopOf a.2 hz) (rho s • ((a.1.toCircle : Circle) : ℂ))
      (norm_rho_toCircle_le s a.1) := Subtype.ext hP
  obtain ⟨_, hcase⟩ := windowCol_tube_closed s q _ _ _ (norm_rho_toCircle s a.1).le hP'
  refine ⟨hz, ?_⟩
  set t := a.1.toReal with ht
  have hat : a.1 = ((t : ℝ) : Real.Angle) := (Real.Angle.coe_toReal a.1).symm
  have htl := Real.Angle.neg_pi_lt_toReal a.1
  have htu := Real.Angle.toReal_le_pi a.1
  have hre : (rho s • ((a.1.toCircle : Circle) : ℂ)).re = rho s * Real.cos t := by
    rw [hat, Real.Angle.toCircle_coe, Circle.coe_exp, Complex.smul_re, Complex.exp_ofReal_mul_I_re]; rfl
  have him : (rho s • ((a.1.toCircle : Circle) : ℂ)).im = rho s * Real.sin t := by
    rw [hat, Real.Angle.toCircle_coe, Circle.coe_exp, Complex.smul_im, Complex.exp_ofReal_mul_I_im]; rfl
  rcases hcase with ⟨_, h1, h2, h3⟩ | ⟨_, h1, h2, h3⟩
  · left
    rw [him] at h1
    rw [hre] at h2 h3
    have hsin : 0 ≤ Real.sin t := (mul_nonneg_iff_of_pos_left hρ).1 h1
    have ht0 : 0 ≤ t := by
      by_contra hc
      rw [not_le] at hc
      have := Real.sin_neg_of_neg_of_neg_pi_lt hc htl
      linarith
    have hvR : vR thF = (Real.pi + 1 / 2) / 4 := by unfold vR; rw [thF_eq]; ring
    have hvL : Real.pi - vL thF = (3 * Real.pi + 1) / 4 := by unfold vL; rw [thF_eq]; ring
    refine ⟨t, ?_, ?_, hat⟩
    · by_contra hc
      rw [not_le] at hc
      have hc' := Real.strictAntiOn_cos ⟨ht0, htu⟩ ⟨by rw [hvR]; linarith, by rw [hvR]; linarith⟩ hc
      unfold eR at h3
      nlinarith
    · by_contra hc
      rw [not_le] at hc
      have hc' := Real.strictAntiOn_cos ⟨by rw [hvL]; linarith, by rw [hvL]; linarith⟩ ⟨ht0, htu⟩ hc
      rw [Real.cos_pi_sub] at hc'
      unfold eL at h2
      nlinarith
  · right
    rw [him] at h1
    rw [hre] at h2 h3
    have hsin : Real.sin t ≤ 0 := by
      by_contra hc
      rw [not_le] at hc
      have := mul_pos hρ hc
      linarith
    have hcase2 : t ≤ 0 ∨ t = Real.pi := by
      rcases le_or_gt t 0 with h0 | h0
      · exact Or.inl h0
      · rcases lt_or_eq_of_le htu with h' | h'
        · exfalso
          have := Real.sin_pos_of_pos_of_lt_pi h0 h'
          linarith
        · exact Or.inr h'
    obtain ⟨u, hu, hcu, hπu, hu2π⟩ : ∃ u : ℝ, a.1 = ((u : ℝ) : Real.Angle) ∧ Real.cos u = Real.cos t ∧
        Real.pi ≤ u ∧ u ≤ 2 * Real.pi := by
      rcases hcase2 with h0 | h0
      · exact ⟨t + 2 * Real.pi, by rw [hat, Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero],
          Real.cos_add_two_pi t, by linarith, by linarith⟩
      · exact ⟨t, hat, rfl, h0.ge, by linarith⟩
    have hv0 : 0 ≤ 2 * Real.pi - u := by linarith
    have hvπ : 2 * Real.pi - u ≤ Real.pi := by linarith
    have hcv : Real.cos (2 * Real.pi - u) = Real.cos t := by rw [Real.cos_two_pi_sub, hcu]
    have hvL : Real.pi + vL thC = (3 * Real.pi - 1 / 2) / 4 := by unfold vL; rw [thC_eq]; ring
    have hvR : -vR thC = (Real.pi - 1) / 4 := by unfold vR; rw [thC_eq]; ring
    refine ⟨u, ?_, ?_, hu⟩
    · by_contra hc
      rw [not_le] at hc
      have hlt : Real.pi + vL thC < 2 * Real.pi - u := by linarith
      have hc' := Real.strictAntiOn_cos ⟨by rw [hvL]; linarith, by rw [hvL]; linarith⟩ ⟨hv0, hvπ⟩ hlt
      rw [hcv, Real.cos_add, Real.cos_pi, Real.sin_pi] at hc'
      unfold eL at h2
      nlinarith
    · by_contra hc
      rw [not_le] at hc
      have hlt : 2 * Real.pi - u < -vR thC := by linarith
      have hc' := Real.strictAntiOn_cos ⟨hv0, hvπ⟩ ⟨by rw [hvR]; linarith, by rw [hvR]; linarith⟩ hlt
      rw [hcv, Real.cos_neg] at hc'
      unfold eR at h3
      nlinarith

end SourceSep

end Poincare4D.ActualBoundaryPsi
