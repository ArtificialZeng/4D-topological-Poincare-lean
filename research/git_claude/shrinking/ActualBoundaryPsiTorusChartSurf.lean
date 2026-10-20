import ActualBoundaryPsiTorusChartBand
import WhiteheadSpanningDiskTube

/-!
# E2.5f: the target floor surface in window coordinates, and its chart onto the torus

Same task (CL-ACTUAL-BOUNDARY-PSI), route `E2-TORUS-ROUTE.md`, step 2.

Window coordinates are `(ϑ, q)`: the unwrapped level `ϑ ∈ [2π - 1/4, 2π + 1/4]` and the base `q`. The floor surface
`floorSurf c = ({θF} × floorPage) ∪ bandPt c '' Bpar` is the floor page together with the window part of the boundary of
tube A, `bandPt c (σ, ζ) = (bandLev (σ, ζ), 4 C (tubeChart (σ, ζ)).2)` from the library Whitehead tube chart
(`c = xor s true`, `C = conj^c`).

* `bandLev`: the unwrapped level, pasted from arc I, hook A and arc III; `tubeChart_band_fst` identifies it as an angle
  with the actual tube chart level.
* `continuousOn_bandPt`, `injOn_bandPt` (from `tubeChart.injOn`).
* `bandPt_sI`, `bandPt_sIII`: the two floor crossings are the hole points of `floorChart_holeI/III`;
  `bandLev_eq_thF`: those are the only band points on the floor level.
* `glue_injOn`: a generic gluing lemma.
* **`floorSurfHomeo c : floorSurf c ≃ₜ torSurf`**, `torSurf = π '' Lpage ∪ π '' Lband`, equal to `floorChart` on the
  page and to `bandChart c` on the band.

Not claimed: the identification with the actual target `BoundarySphere 1`, `Z`, E2.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.TorusCore

open Complex Set Metric Topology Filter
open Poincare4D.BingShrinking.Whitehead

/-! ### Constants -/

/-- The unwrapped floor level `θF = 2π - 1/4`. -/
def thF' : ℝ := 2 * Real.pi - 1 / 4

theorem ΘI_sI : ΘI sI = thF' := by unfold ΘI sI thF'; ring
theorem ΘIII_sIII : ΘIII sIII = thF' := by unfold ΘIII sIII thF'; ring
theorem sW4_lt_sI : sW4 < sI := by unfold sW4 sI; linarith [Real.two_le_pi]
theorem sI_lt_sW1 : sI < sW1 := by unfold sI sW1; linarith
theorem sW1_lt_sW2 : sW1 < sW2 := by unfold sW1 sW2; linarith [Real.two_le_pi]
theorem sW2_lt_sIII : sW2 < sIII := by unfold sW2 sIII; linarith
theorem sIII_lt_sW3 : sIII < sW3 := by unfold sIII sW3; linarith [Real.two_le_pi]
theorem ΘI_sW1 : ΘI sW1 = 2 * Real.pi + θA := by unfold ΘI sW1 θA; ring
theorem ΘIII_sW2 : ΘIII sW2 = 2 * Real.pi + θA := by unfold ΘIII sW2 θA; ring

theorem φA_mem {σ : ℝ} (h1 : sW1 ≤ σ) (h2 : σ ≤ sW2) : -(Real.pi / 2) ≤ φA σ ∧ φA σ ≤ Real.pi / 2 := by
  have hk := κH_pos
  have e1 := φA_sW1
  have e2 := φA_sW2
  unfold φA at *
  constructor <;> nlinarith

theorem cos_φA_nonneg {σ : ℝ} (h1 : sW1 ≤ σ) (h2 : σ ≤ sW2) : 0 ≤ Real.cos (φA σ) :=
  Real.cos_nonneg_of_mem_Icc (φA_mem h1 h2)

theorem bconj_add (c : Bool) (a b : ℂ) : bconj c (a + b) = bconj c a + bconj c b := by
  unfold bconj; split_ifs <;> simp

theorem bconj_ofReal (c : Bool) (r : ℝ) : bconj c (r : ℂ) = r := by
  unfold bconj; split_ifs <;> simp [Complex.conj_ofReal]

theorem bconj_neg (c : Bool) (a : ℂ) : bconj c (-a) = -bconj c a := by
  unfold bconj; split_ifs <;> simp

/-! ### The band in window coordinates -/

/-- The unwrapped level of the floor band. -/
def bandLev (p : ℝ × ℂ) : ℝ :=
  if p.1 ≤ sW1 then ΘI p.1
  else if p.1 ≤ sW2 then 2 * Real.pi + θA + wtε * ((1 / 4 + wtr * p.2.re) * Real.cos (φA p.1))
  else ΘIII p.1

/-- The floor band point in window coordinates. -/
def bandPt (c : Bool) (p : ℝ × ℂ) : ℝ × ℂ :=
  (bandLev p, 4 * bconj c (tubeChart (((p.1 : ℝ) : Real.Angle), p.2)).2)

theorem mem_source_of_Bpar {p : ℝ × ℂ} (hp : p ∈ Bpar) : (((p.1 : ℝ) : Real.Angle), p.2) ∈ tubeChart.source :=
  mem_tubeChart_source (by show ‖p.2‖ < wtR; rw [hp.2.2]; norm_num [wtR])

theorem tubeChart_band_fst {p : ℝ × ℂ} (hp : p ∈ Bpar) :
    (tubeChart (((p.1 : ℝ) : Real.Angle), p.2)).1 = ((bandLev p : ℝ) : Real.Angle) := by
  obtain ⟨σ, ζ⟩ := p
  obtain ⟨h1, h2, -⟩ := hp
  simp only at h1 h2 ⊢
  unfold bandLev
  rcases lt_trichotomy σ sW1 with hσ | hσ | hσ
  · rw [tubeChart_arcI (lt_of_lt_of_le sW4_lt_sI h1) hσ, ite_eq_left hσ.le]
    rfl
  · subst hσ
    rw [tubeChart_hookA le_rfl sW1_lt_sW2.le, ite_eq_left le_rfl, φA_sW1, Real.cos_pi_div_two, mul_zero, mul_zero,
      Real.Angle.coe_zero, add_zero, ΘI_sW1, Real.Angle.coe_add, Real.Angle.coe_two_pi, zero_add]
  · rcases le_or_gt σ sW2 with hσ2 | hσ2
    · rw [tubeChart_hookA hσ.le hσ2, ite_eq_right (not_le.mpr hσ), ite_eq_left hσ2, ← Real.Angle.coe_add,
        show 2 * Real.pi + θA + wtε * ((1 / 4 + wtr * ζ.re) * Real.cos (φA σ)) =
          (θA + wtε * ((1 / 4 + wtr * ζ.re) * Real.cos (φA σ))) + 2 * Real.pi by ring,
        Real.Angle.coe_add _ (2 * Real.pi), Real.Angle.coe_two_pi, add_zero]
    · rw [tubeChart_arcIII hσ2 (lt_of_le_of_lt h2 sIII_lt_sW3), ite_eq_right (not_le.mpr hσ),
        ite_eq_right (not_le.mpr hσ2)]
      rfl

theorem isClosed_Bpar : IsClosed Bpar := by
  unfold Bpar
  simp only [Set.ofPred_and]
  exact (isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_fst continuous_const).inter
    (isClosed_eq (continuous_norm.comp continuous_snd) continuous_const))

theorem isCompact_Bpar : IsCompact Bpar := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_Bpar ?_
  refine ((Metric.isBounded_Icc sI sIII).prod (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2))).subset ?_
  rintro ⟨σ, ζ⟩ ⟨h1, h2, h3⟩
  exact ⟨⟨h1, h2⟩, by rw [Metric.mem_closedBall, dist_zero_right]; exact h3.le⟩

theorem continuousOn_bandLev : ContinuousOn bandLev Bpar := by
  have hc1 : Continuous (fun p : ℝ × ℂ => ΘI p.1) := by unfold ΘI; fun_prop
  have hc2 : Continuous (fun p : ℝ × ℂ =>
      2 * Real.pi + θA + wtε * ((1 / 4 + wtr * p.2.re) * Real.cos (φA p.1))) := by unfold φA; fun_prop
  have hc3 : Continuous (fun p : ℝ × ℂ => ΘIII p.1) := by unfold ΘIII; fun_prop
  have hA : ContinuousOn bandLev {p : ℝ × ℂ | p.1 ≤ sW1} :=
    hc1.continuousOn.congr (fun p hp => ite_eq_left hp)
  have hB : ContinuousOn bandLev {p : ℝ × ℂ | sW1 ≤ p.1 ∧ p.1 ≤ sW2} := by
    refine hc2.continuousOn.congr (fun p hp => ?_)
    show bandLev p = 2 * Real.pi + θA + wtε * ((1 / 4 + wtr * p.2.re) * Real.cos (φA p.1))
    unfold bandLev
    rcases eq_or_lt_of_le hp.1 with h | h
    · rw [ite_eq_left h.symm.le, ← h, ΘI_sW1, φA_sW1, Real.cos_pi_div_two]; ring
    · rw [ite_eq_right (not_le.mpr h), ite_eq_left hp.2]
  have hC : ContinuousOn bandLev {p : ℝ × ℂ | sW2 ≤ p.1} := by
    refine hc3.continuousOn.congr (fun p hp => ?_)
    show bandLev p = ΘIII p.1
    unfold bandLev
    rcases eq_or_lt_of_le (show sW2 ≤ p.1 from hp) with h | h
    · rw [ite_eq_right (not_le.mpr (h ▸ sW1_lt_sW2)), ite_eq_left h.symm.le, ← h, ΘIII_sW2, φA_sW2, Real.cos_neg,
        Real.cos_pi_div_two]; ring
    · rw [ite_eq_right (not_le.mpr (lt_trans sW1_lt_sW2 h)), ite_eq_right (not_le.mpr h)]
  have hAc : IsClosed {p : ℝ × ℂ | p.1 ≤ sW1} := isClosed_le continuous_fst continuous_const
  have hBc : IsClosed {p : ℝ × ℂ | sW1 ≤ p.1 ∧ p.1 ≤ sW2} := by
    simp only [Set.ofPred_and]
    exact (isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_fst continuous_const)
  have hCc : IsClosed {p : ℝ × ℂ | sW2 ≤ p.1} := isClosed_le continuous_const continuous_fst
  refine ((hA.union_of_isClosed hB hAc hBc).union_of_isClosed hC (hAc.union hBc) hCc).mono ?_
  intro p _
  by_cases h1 : p.1 ≤ sW1
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : p.1 ≤ sW2
    · exact Or.inl (Or.inr ⟨(not_le.mp h1).le, h2⟩)
    · exact Or.inr (not_le.mp h2).le

theorem continuousOn_bandPt (c : Bool) : ContinuousOn (bandPt c) Bpar := by
  refine continuousOn_bandLev.prodMk ?_
  have h : ContinuousOn (fun p : ℝ × ℂ => tubeChart (((p.1 : ℝ) : Real.Angle), p.2)) Bpar :=
    tubeChart.continuousOn.comp ((Real.Angle.continuous_coe.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun p hp => mem_source_of_Bpar hp)
  exact continuousOn_const.mul ((continuous_bconj c).comp_continuousOn (continuous_snd.comp_continuousOn h))

theorem injOn_bandPt (c : Bool) : InjOn (bandPt c) Bpar := by
  intro p hp p' hp' h
  have h1 : bandLev p = bandLev p' := congrArg Prod.fst h
  have h2 : 4 * bconj c (tubeChart (((p.1 : ℝ) : Real.Angle), p.2)).2 =
      4 * bconj c (tubeChart (((p'.1 : ℝ) : Real.Angle), p'.2)).2 := congrArg Prod.snd h
  have h2' : (tubeChart (((p.1 : ℝ) : Real.Angle), p.2)).2 = (tubeChart (((p'.1 : ℝ) : Real.Angle), p'.2)).2 := by
    have := congrArg (bconj c) (mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h2)
    rwa [bconj_bconj, bconj_bconj] at this
  have hfst : (tubeChart (((p.1 : ℝ) : Real.Angle), p.2)).1 = (tubeChart (((p'.1 : ℝ) : Real.Angle), p'.2)).1 := by
    rw [tubeChart_band_fst hp, tubeChart_band_fst hp', h1]
  have heq := tubeChart.injOn (mem_source_of_Bpar hp) (mem_source_of_Bpar hp') (Prod.ext hfst h2')
  have hσ : ((p.1 : ℝ) : Real.Angle) = ((p'.1 : ℝ) : Real.Angle) :=
    congrArg (fun x : Real.Angle × ℂ => x.1) heq
  have hζ : p.2 = p'.2 := congrArg (fun x : Real.Angle × ℂ => x.2) heq
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hσ
  have hd := sIII_sub_sI
  obtain ⟨a1, a2, -⟩ := hp
  obtain ⟨b1, b2, -⟩ := hp'
  have hk0 : k = 0 := by
    apply int_eq_zero_of_abs_lt
    have hp0 := Real.two_le_pi
    rw [abs_lt]; constructor <;> nlinarith
  rw [hk0] at hk
  push_cast at hk
  exact Prod.ext (by linarith) hζ

/-! ### The two floor crossings -/

theorem thF'_ge : 3 / 8 + 1 / 128 ≤ thF' := by unfold thF'; linarith [Real.two_le_pi]

theorem thF'_ge_one : (1 : ℝ) ≤ thF' := by unfold thF'; linarith [Real.two_le_pi]

theorem tubeChart_sI (ζ : ℂ) :
    (tubeChart (((sI : ℝ) : Real.Angle), ζ)).2 = ((1 / 4 : ℝ) : ℂ) + ((1 / 256 : ℝ) : ℂ) * ζ := by
  rw [tubeChart_arcI sW4_lt_sI sI_lt_sW1 ζ, ΘI_sI]
  simp only [arcMap, WI_of_ge thF'_ge, AI_of_ge thF'_ge_one, frameMap, lq, wtr, Bool.false_eq_true, ↓reduceIte]
  simp

theorem tubeChart_sIII (ζ : ℂ) :
    (tubeChart (((sIII : ℝ) : Real.Angle), ζ)).2 = -((1 / 4 : ℝ) : ℂ) - ((1 / 256 : ℝ) : ℂ) * (starRingEnd ℂ) ζ := by
  rw [tubeChart_arcIII sW2_lt_sIII sIII_lt_sW3 ζ, ΘIII_sIII]
  simp only [arcMap, WIII, AIII, WI_of_ge thF'_ge, AI_of_ge thF'_ge_one, frameMap, lq, wtr, ↓reduceIte, add_zero,
    Complex.exp_pi_mul_I]
  ring

theorem bandPt_sI (c : Bool) (ζ : ℂ) : bandPt c (sI, ζ) = (thF', 1 + ((1 / 64 : ℝ) : ℂ) * bconj c ζ) := by
  unfold bandPt bandLev
  refine Prod.ext ?_ ?_
  · show (if sI ≤ sW1 then ΘI sI else _) = thF'
    rw [ite_eq_left sI_lt_sW1.le, ΘI_sI]
  · show 4 * bconj c (tubeChart (((sI : ℝ) : Real.Angle), ζ)).2 = _
    rw [tubeChart_sI, bconj_add, bconj_ofReal, bconj_real_mul]
    push_cast; ring

theorem bandPt_sIII (c : Bool) (ζ : ℂ) :
    bandPt c (sIII, ζ) = (thF', -1 - ((1 / 64 : ℝ) : ℂ) * bconj c ((starRingEnd ℂ) ζ)) := by
  unfold bandPt bandLev
  refine Prod.ext ?_ ?_
  · show (if sIII ≤ sW1 then ΘI sIII else if sIII ≤ sW2 then _ else ΘIII sIII) = thF'
    rw [ite_eq_right (not_le.mpr (lt_trans sW1_lt_sW2 sW2_lt_sIII)), ite_eq_right (not_le.mpr sW2_lt_sIII),
      ΘIII_sIII]
  · show 4 * bconj c (tubeChart (((sIII : ℝ) : Real.Angle), ζ)).2 = _
    rw [tubeChart_sIII, sub_eq_add_neg, bconj_add, bconj_neg, bconj_ofReal, bconj_neg, bconj_real_mul]
    push_cast; ring

theorem bandLev_eq_thF {p : ℝ × ℂ} (hp : p ∈ Bpar) (h : bandLev p = thF') : p.1 = sI ∨ p.1 = sIII := by
  obtain ⟨σ, ζ⟩ := p
  obtain ⟨h1, h2, h3⟩ := hp
  simp only at h1 h2 h3 ⊢
  unfold bandLev at h
  simp only at h
  split_ifs at h with hσ1 hσ2
  · left; unfold ΘI thF' at h; unfold sI; linarith
  · exfalso
    have hc := cos_φA_nonneg (not_le.mp hσ1).le hσ2
    have hre : |ζ.re| ≤ 2 := (Complex.abs_re_le_norm ζ).trans h3.le
    have hρ : 0 ≤ 1 / 4 + wtr * ζ.re := by unfold wtr; nlinarith [abs_le.mp hre]
    have := mul_nonneg hρ hc
    unfold thF' θA wtε at h
    nlinarith
  · right; unfold ΘIII thF' at h; unfold sIII; linarith

/-! ### A generic gluing lemma -/

theorem glue_injOn {X Y : Type*} {F : X → Y} {A B : Set X} (hA : InjOn F A) (hB : InjOn F B)
    (hseam : ∀ x ∈ A, ∀ y ∈ B, F x = F y → x ∈ B) : InjOn F (A ∪ B) := by
  refine injOn_union_of_cross hA hB (fun x hx y hy h => hB (hseam x hx y hy h) hy h)

/-! ### The floor surface and its chart -/

/-- The floor page part in window coordinates. -/
def pagePart : Set (ℝ × ℂ) := {thF'} ×ˢ floorPage

/-- **The target floor surface**, in window coordinates. -/
def floorSurf (c : Bool) : Set (ℝ × ℂ) := pagePart ∪ bandPt c '' Bpar

/-- The torus model surface: the torus minus the open corner disk of radius `1/40`. -/
def torSurf : Set Tor := π '' Lpage ∪ π '' Lband

/-- The chart of the floor surface. -/
def surfChart (c : Bool) (x : ℝ × ℂ) : Tor :=
  if x.1 = thF' then floorChart x.2 else bandChart c (Function.invFunOn (bandPt c) Bpar x)

theorem surfChart_page {x : ℝ × ℂ} (hx : x ∈ pagePart) (c : Bool) : surfChart c x = floorChart x.2 :=
  ite_eq_left hx.1

theorem surfChart_band (c : Bool) {p : ℝ × ℂ} (hp : p ∈ Bpar) : surfChart c (bandPt c p) = bandChart c p := by
  have hinv : Function.invFunOn (bandPt c) Bpar (bandPt c p) = p :=
    (injOn_bandPt c).leftInvOn_invFunOn hp
  unfold surfChart
  split_ifs with h
  · rcases bandLev_eq_thF hp h with h1 | h1
    · have hpe : p = (sI, p.2) := Prod.ext h1 rfl
      rw [hpe, bandPt_sI]
      exact floorChart_holeI c hp.2.2
    · have hpe : p = (sIII, p.2) := Prod.ext h1 rfl
      rw [hpe, bandPt_sIII]
      exact floorChart_holeIII c hp.2.2
  · rw [hinv]

theorem holeI_mem_floorPage (c : Bool) {ζ : ℂ} (hζ : ‖ζ‖ = 2) : 1 + ((1 / 64 : ℝ) : ℂ) * bconj c ζ ∈ floorPage := by
  apply mem_floorPage_of_collarI
  have hn : ‖(1 + ((1 / 64 : ℝ) : ℂ) * bconj c ζ) - 1‖ = 1 / 32 := by
    rw [add_sub_cancel_left, norm_mul, norm_bconj, hζ, Complex.norm_real]; norm_num
  exact ⟨by rw [hn], by rw [hn]; norm_num⟩

theorem holeIII_mem_floorPage (c : Bool) {ζ : ℂ} (hζ : ‖ζ‖ = 2) :
    -1 - ((1 / 64 : ℝ) : ℂ) * bconj c ((starRingEnd ℂ) ζ) ∈ floorPage := by
  apply mem_floorPage_of_collarIII
  have hn : ‖(-1 - ((1 / 64 : ℝ) : ℂ) * bconj c ((starRingEnd ℂ) ζ)) + 1‖ = 1 / 32 := by
    rw [show (-1 - ((1 / 64 : ℝ) : ℂ) * bconj c ((starRingEnd ℂ) ζ)) + 1 =
      -(((1 / 64 : ℝ) : ℂ) * bconj c ((starRingEnd ℂ) ζ)) by ring, norm_neg, norm_mul, norm_bconj,
      Complex.norm_conj, hζ, Complex.norm_real]; norm_num
  exact ⟨by rw [hn], by rw [hn]; norm_num⟩

theorem isCompact_floorPage : IsCompact floorPage := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_floorPage ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 8)).subset ?_
  intro q hq; rw [Metric.mem_closedBall, dist_zero_right]; exact hq.1

theorem isCompact_pagePart : IsCompact pagePart := isCompact_singleton.prod isCompact_floorPage

theorem isCompact_bandPart (c : Bool) : IsCompact (bandPt c '' Bpar) :=
  isCompact_Bpar.image_of_continuousOn (continuousOn_bandPt c)

theorem isCompact_floorSurf (c : Bool) : IsCompact (floorSurf c) := isCompact_pagePart.union (isCompact_bandPart c)

theorem continuousOn_surfChart (c : Bool) : ContinuousOn (surfChart c) (floorSurf c) := by
  have hP : ContinuousOn (surfChart c) pagePart :=
    (continuousOn_floorChart.comp continuous_snd.continuousOn (fun x hx => hx.2)).congr
      (fun x hx => surfChart_page hx c)
  -- the band part: through the homeomorphism `Bpar ≃ₜ bandPt c '' Bpar`
  have hbij : BijOn (bandPt c) Bpar (bandPt c '' Bpar) :=
    ⟨mapsTo_image _ _, injOn_bandPt c, surjOn_image _ _⟩
  have : CompactSpace Bpar := isCompact_iff_compactSpace.mp isCompact_Bpar
  let e : Bpar ≃ₜ (bandPt c '' Bpar) :=
    ((continuousOn_bandPt c).mapsToRestrict (mapsTo_image _ _)).homeoOfEquivCompactToT2 (f := hbij.equiv _)
  have hB : ContinuousOn (surfChart c) (bandPt c '' Bpar) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (bandPt c '' Bpar).domRestrict (surfChart c) = fun y => bandChart c (e.symm y : ℝ × ℂ) := by
      funext y
      have hy : (e (e.symm y) : ℝ × ℂ) = y := congrArg Subtype.val (e.apply_symm_apply y)
      show surfChart c (y : ℝ × ℂ) = _
      rw [← hy]
      exact surfChart_band c (e.symm y).2
    rw [hfun]
    exact (continuousOn_bandChart c).comp_continuous (continuous_subtype_val.comp e.symm.continuous)
      (fun y => (e.symm y).2)
  exact hP.union_of_isClosed hB isCompact_pagePart.isClosed (isCompact_bandPart c).isClosed

theorem injOn_surfChart (c : Bool) : InjOn (surfChart c) (floorSurf c) := by
  have hP : InjOn (surfChart c) pagePart := by
    intro x hx y hy h
    rw [surfChart_page hx, surfChart_page hy] at h
    exact Prod.ext (hx.1.trans hy.1.symm) (injOn_floorChart hx.2 hy.2 h)
  have hB : InjOn (surfChart c) (bandPt c '' Bpar) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ h
    rw [surfChart_band c hp, surfChart_band c hp'] at h
    rw [injOn_bandChart c hp hp' h]
  refine glue_injOn hP hB ?_
  rintro x hx _ ⟨p, hp, rfl⟩ h
  rw [surfChart_page hx, surfChart_band c hp] at h
  have h1 : floorChart x.2 ∈ π '' Lpage := image_floorChart ▸ ⟨x.2, hx.2, rfl⟩
  have h2 : floorChart x.2 ∈ π '' Lband := by rw [h, ← image_bandChart c]; exact ⟨p, hp, rfl⟩
  obtain ⟨ζ, hζ, hor⟩ := seam_page_band h1 h2 c
  rcases hor with he | he
  · have hq := injOn_floorChart hx.2 (holeI_mem_floorPage c hζ) (he.trans (floorChart_holeI c hζ).symm)
    refine ⟨(sI, ζ), ⟨le_rfl, sI_lt_sIII.le, hζ⟩, ?_⟩
    rw [bandPt_sI]; exact Prod.ext hx.1.symm hq.symm
  · have hq := injOn_floorChart hx.2 (holeIII_mem_floorPage c hζ) (he.trans (floorChart_holeIII c hζ).symm)
    refine ⟨(sIII, ζ), ⟨sI_lt_sIII.le, le_rfl, hζ⟩, ?_⟩
    rw [bandPt_sIII]; exact Prod.ext hx.1.symm hq.symm

theorem image_surfChart (c : Bool) : surfChart c '' floorSurf c = torSurf := by
  rw [floorSurf, image_union, torSurf, ← image_floorChart, ← image_bandChart c]
  congr 1
  · ext t
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx.2, (surfChart_page hx c).symm⟩
    · rintro ⟨q, hq, rfl⟩
      have hm : (thF', q) ∈ pagePart := ⟨Set.mem_singleton thF', hq⟩
      exact ⟨(thF', q), hm, surfChart_page hm c⟩
  · ext t
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, (surfChart_band c hp).symm⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨bandPt c p, ⟨p, hp, rfl⟩, surfChart_band c hp⟩

/-- **The chart of the target floor surface** onto the torus model. -/
def floorSurfHomeo (c : Bool) : floorSurf c ≃ₜ torSurf := by
  have : CompactSpace (floorSurf c) := isCompact_iff_compactSpace.mp (isCompact_floorSurf c)
  have hmaps : MapsTo (surfChart c) (floorSurf c) torSurf := fun x hx => image_surfChart c ▸ mem_image_of_mem _ hx
  have hbij : BijOn (surfChart c) (floorSurf c) torSurf :=
    ⟨hmaps, injOn_surfChart c, (image_surfChart c).symm ▸ surjOn_image _ _⟩
  exact ((continuousOn_surfChart c).mapsToRestrict hmaps).homeoOfEquivCompactToT2 (f := hbij.equiv _)

theorem floorSurfHomeo_apply (c : Bool) (x : floorSurf c) : (floorSurfHomeo c x : Tor) = surfChart c x := rfl

end Poincare4D.ActualBoundaryPsi.TorusCore
