import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_DualPre_01_NormalCompress4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_DualPre_03A_ChainsAndShift4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Stage6OuterContract4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_LiftTowerToGrope4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_01A_ShiftAndContract4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_04A_Prop181Step0_CleanRooms4D

/-!
# Pillar 1B Direct V2 Step 3A (Route B) — Part 4B1: Shifted Caps, Surface-Only Stage-6 Lift & `uniDual_diagShift` Collar Glue
(`OAI_SwarmP1BDirect_Step3A_RouteB_04B1_ShiftedCapAndChildCap4D`)

Provides the three core unobstructed geometric primitives for closing **BKKPR Prop. 18.1 Step 0**
(`P1BStep3Prop181_Step0_PrecontractDuals`) via `.second`-contracted parallel-shifted towers
(completely bypassing Stage-6 `.first`-cap twists `k_p ∈ ℤ`):
1. **`routeB_smoothCap_shiftIm`**: Shifts any `SmoothCap4D` `C` with OAI collar germ along a
   `HeightTranslation` `q.shift s` (`0 < s < s_cap`), producing `C_s` whose range stays inside
   `range C`, open interior stays inside `C.openInt`, boundary lies at `s/2 ≤ w.2.im, ‖w.2‖ ≤ 3s/2`,
   and collar germ agrees identically with `(Φ ∘ q.shift s) ∘ g.chart`.
2. **`routeB_stage6_surface_outerContract_spec`**: Surface-only `P1BStep3PolarLiftSpec 0` for
   `r₆.surface` (requiring ONLY `r₆.surface.image ⊆ W` and `r₆.surface.interiorImage ⊆ U_box`,
   never touching twisted Stage-6 `.first` caps `r₆.cap p`!), handling both empty and nonempty sites.
3. **`routeB_glue_diagShift_collar_cap`**: Glues the global `C^∞` shear diffeomorphism
   `H (z₁, z₂) = (z₁, z₂ + uniDual_diagShift s (χ_rad ‖z₁‖))` + normal rescale
   `Ψ_scale (u, v) = (u, φ_v ‖u‖ • v)` onto any shifted inner cap `C_in` agreeing with
   `Φ ∘ g.chart ∘ (· + i*s) ∘ polarCollarMap ∘ TW` on `r_cut ≤ ‖p.1‖ ≤ 1`, producing a
   `SmoothCap4D b` whose rotated sub-cap `(C_out.rotNegPiDivTwo).subCap α ρ` (`α ≠ 0`,
   `ρ ≤ |sin α| / 4`) avoids `w = 0` everywhere in the collar!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open scoped Manifold ContDiff Topology Real
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Imaginary-Shifted Smooth Cap (`routeB_smoothCap_shiftIm`) -/

section ShiftedCap

private def rbShiftDeriv (a t : ℝ) : ℝ :=
  let u := Real.smoothTransition ((t ^ 2 - (a / 2) ^ 2) / (a ^ 2 - (a / 2) ^ 2))
  (1 - u) + u * (a / 4)

private lemma rbShiftDeriv_contDiff (a : ℝ) : ContDiff ℝ ∞ (rbShiftDeriv a) := by
  unfold rbShiftDeriv
  have hs : ContDiff ℝ ∞ (fun t : ℝ =>
      Real.smoothTransition ((t ^ 2 - (a / 2) ^ 2) / (a ^ 2 - (a / 2) ^ 2))) :=
    Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)
  exact (contDiff_const.sub hs).add (hs.mul contDiff_const)

private lemma rbShiftDeriv_even (a t : ℝ) : rbShiftDeriv a (-t) = rbShiftDeriv a t := by
  simp [rbShiftDeriv]

private lemma rbShiftDeriv_bounds {a : ℝ} (ha1 : a ≤ 1) (t : ℝ) :
    a / 4 ≤ rbShiftDeriv a t ∧ rbShiftDeriv a t ≤ 1 := by
  unfold rbShiftDeriv
  set u := Real.smoothTransition ((t ^ 2 - (a / 2) ^ 2) / (a ^ 2 - (a / 2) ^ 2))
  have hu0 : 0 ≤ u := Real.smoothTransition.nonneg _
  have hu1 : u ≤ 1 := Real.smoothTransition.le_one _
  constructor <;> nlinarith only [ha1, hu0, hu1]

private lemma rbShiftDeriv_eq_one {a t : ℝ} (ha0 : 0 < a) (ht : |t| ≤ a / 2) :
    rbShiftDeriv a t = 1 := by
  unfold rbShiftDeriv
  have hden : 0 < a ^ 2 - (a / 2) ^ 2 := by nlinarith only [ha0]
  have hnum : t ^ 2 - (a / 2) ^ 2 ≤ 0 := by
    have h1 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    nlinarith only [h1, ht, abs_nonneg t, ha0]
  have hu : Real.smoothTransition ((t ^ 2 - (a / 2) ^ 2) / (a ^ 2 - (a / 2) ^ 2)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le)
  simp [hu]

private lemma rbShiftDeriv_eq_low {a t : ℝ} (ha0 : 0 < a) (ht : a ≤ |t|) :
    rbShiftDeriv a t = a / 4 := by
  unfold rbShiftDeriv
  have hden : 0 < a ^ 2 - (a / 2) ^ 2 := by nlinarith only [ha0]
  have hge : 1 ≤ (t ^ 2 - (a / 2) ^ 2) / (a ^ 2 - (a / 2) ^ 2) := by
    rw [one_le_div hden]
    have h1 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    nlinarith only [h1, ht, abs_nonneg t, ha0]
  have hu : Real.smoothTransition ((t ^ 2 - (a / 2) ^ 2) / (a ^ 2 - (a / 2) ^ 2)) = 1 :=
    Real.smoothTransition.one_of_one_le hge
  simp [hu]

private def rbShift1D (a x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, rbShiftDeriv a t

private lemma rbShift1D_hasDerivAt (a x : ℝ) : HasDerivAt (rbShift1D a) (rbShiftDeriv a x) x := by
  have hc : Continuous (rbShiftDeriv a) := (rbShiftDeriv_contDiff a).continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 x) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private lemma rbShift1D_contDiff (a : ℝ) : ContDiff ℝ ∞ (rbShift1D a) := by
  rw [contDiff_infty]
  intro n
  cases n with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (rbShift1D_hasDerivAt a x).continuousAt)
  | succ k =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun x => (rbShift1D_hasDerivAt a x).differentiableAt, ?_⟩
    have hdeq : deriv (rbShift1D a) = rbShiftDeriv a := funext fun x => (rbShift1D_hasDerivAt a x).deriv
    rw [hdeq]
    exact ⟨fun h => absurd h (by simp), contDiff_infty.mp (rbShiftDeriv_contDiff a) k⟩

private lemma rbShift1D_strictMono {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) : StrictMono (rbShift1D a) := by
  refine strictMono_of_deriv_pos fun x => ?_
  rw [(rbShift1D_hasDerivAt a x).deriv]
  linarith only [ha0, (rbShiftDeriv_bounds ha1 x).1]

private lemma rbShift1D_neg (a x : ℝ) : rbShift1D a (-x) = -rbShift1D a x := by
  unfold rbShift1D
  have h := intervalIntegral.integral_comp_neg (fun t => rbShiftDeriv a t) (a := (0 : ℝ)) (b := x)
  simp only [neg_zero, rbShiftDeriv_even] at h
  rw [intervalIntegral.integral_symm 0 (-x)] at h
  linarith only [h]

private lemma rbShift1D_eq_self {a x : ℝ} (ha0 : 0 < a) (hx : |x| ≤ a / 2) : rbShift1D a x = x := by
  unfold rbShift1D
  have hcon : EqOn (rbShiftDeriv a) (fun _ => (1 : ℝ)) (uIcc (0 : ℝ) x) := by
    intro t ht
    refine rbShiftDeriv_eq_one ha0 ?_
    rcases le_total 0 x with h0 | h0
    · rw [uIcc_of_le h0] at ht
      rw [abs_of_nonneg ht.1]; exact ht.2.trans ((le_abs_self x).trans hx)
    · rw [uIcc_of_ge h0] at ht
      rw [abs_of_nonpos ht.2]
      have hx' : -x ≤ a / 2 := (neg_le_abs x).trans hx
      linarith only [ht.1, hx']
  rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]

private lemma rbShift1D_abs_le {a x : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hx : |x| ≤ 1) :
    |rbShift1D a x| ≤ 5 * a / 4 := by
  have hc : Continuous (rbShiftDeriv a) := (rbShiftDeriv_contDiff a).continuous
  have hnn : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ rbShift1D a y ∧ rbShift1D a y ≤ 5 * a / 4 := by
    intro y hy0 hy1
    have hge0 : 0 ≤ rbShift1D a y := by
      simpa [rbShift1D] using (rbShift1D_strictMono ha0 ha1).monotone hy0
    refine ⟨hge0, ?_⟩
    by_cases hya : y ≤ a
    · have hle : rbShift1D a y ≤ ∫ _ in (0 : ℝ)..y, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hy0 (hc.intervalIntegrable 0 y)
          intervalIntegrable_const (fun t _ => (rbShiftDeriv_bounds ha1 t).2)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hle
      linarith only [hle, hya, ha0]
    · push Not at hya
      have hsplit : rbShift1D a y =
          (∫ t in (0 : ℝ)..a, rbShiftDeriv a t) + (∫ t in a..y, rbShiftDeriv a t) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a y)).symm
      have h1 : (∫ t in (0 : ℝ)..a, rbShiftDeriv a t) ≤ ∫ _ in (0 : ℝ)..a, (1 : ℝ) :=
        intervalIntegral.integral_mono_on ha0.le (hc.intervalIntegrable 0 a)
          intervalIntegrable_const (fun t _ => (rbShiftDeriv_bounds ha1 t).2)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at h1
      have h2 : (∫ t in a..y, rbShiftDeriv a t) = ∫ _ in a..y, (a / 4 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hya.le] at ht
        exact rbShiftDeriv_eq_low ha0 (by rw [abs_of_nonneg (ha0.le.trans ht.1)]; exact ht.1)
      rw [h2, intervalIntegral.integral_const, smul_eq_mul] at hsplit
      nlinarith only [hsplit, h1, ha0, hy1]
  rcases le_total 0 x with h0 | h0
  · have hb := hnn x h0 ((abs_of_nonneg h0) ▸ hx)
    rw [abs_of_nonneg hb.1]; exact hb.2
  · have hb := hnn (-x) (by linarith only [h0]) (by rwa [abs_of_nonpos h0] at hx)
    rw [← neg_neg x, rbShift1D_neg, abs_neg, abs_of_nonneg hb.1]; exact hb.2

private def rbProj4 (i : Fin 4) : Euc4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp (EuclideanSpace.equiv (Fin 4) ℝ).toContinuousLinearMap

private lemma rbProj4_apply (i : Fin 4) (z : Euc4) : rbProj4 i z = z i := rfl

private def rbShift4D (s : ℝ) (z : Euc4) : Euc4 :=
  mkEuc4 (z 0) (z 1) (rbShift1D (s / 8) (z 2)) (s + rbShift1D (s / 8) (z 3))

private lemma rbShift4D_contDiff (s : ℝ) : ContDiff ℝ ∞ (rbShift4D s) := by
  have hg := rbShift1D_contDiff (s / 8)
  change ContDiff ℝ ∞ (fun z : Euc4 =>
    (EuclideanSpace.equiv (Fin 4) ℝ).symm ![z 0, z 1, rbShift1D (s / 8) (z 2), s + rbShift1D (s / 8) (z 3)])
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (rbProj4 0).contDiff
  · exact (rbProj4 1).contDiff
  · exact hg.comp (rbProj4 2).contDiff
  · exact contDiff_const.add (hg.comp (rbProj4 3).contDiff)

private lemma rbShift4D_bij_fderiv {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (z : Euc4) :
    Function.Bijective (fderiv ℝ (rbShift4D s) z) := by
  have ha0 : 0 < s / 8 := by positivity
  have ha1 : s / 8 ≤ 1 := by linarith only [hs1]
  have hd : DifferentiableAt ℝ (rbShift4D s) z := (rbShift4D_contDiff s).differentiable (by decide) z
  have hcoord : ∀ (i : Fin 4) (w : Euc4),
      fderiv ℝ (rbShift4D s) z w i = fderiv ℝ (fun x : Euc4 => rbShift4D s x i) z w := fun i w => by
    have hcomp := (rbProj4 i).hasFDerivAt.comp z hd.hasFDerivAt
    exact congrArg (fun L : Euc4 →L[ℝ] ℝ => L w) hcomp.fderiv.symm
  have hfd2 : fderiv ℝ (fun x : Euc4 => rbShift1D (s / 8) (x 2)) z =
      rbShiftDeriv (s / 8) (z 2) • rbProj4 2 := by
    have hc := (rbShift1D_hasDerivAt (s / 8) (z 2)).hasFDerivAt.comp z (rbProj4 2).hasFDerivAt
    change fderiv ℝ (rbShift1D (s / 8) ∘ rbProj4 2) z = _
    rw [hc.fderiv]; ext w; simp [rbProj4_apply, mul_comm]
  have hfd3 : fderiv ℝ (fun x : Euc4 => s + rbShift1D (s / 8) (x 3)) z =
      rbShiftDeriv (s / 8) (z 3) • rbProj4 3 := by
    have h1 : HasDerivAt (fun t : ℝ => s + rbShift1D (s / 8) t) (rbShiftDeriv (s / 8) (z 3)) (z 3) :=
      (rbShift1D_hasDerivAt (s / 8) (z 3)).const_add s
    have hc := h1.hasFDerivAt.comp z (rbProj4 3).hasFDerivAt
    change fderiv ℝ ((fun t => s + rbShift1D (s / 8) t) ∘ rbProj4 3) z = _
    rw [hc.fderiv]; ext w; simp [rbProj4_apply, mul_comm]
  have hinj : Function.Injective (fderiv ℝ (rbShift4D s) z).toLinearMap := by
    intro w₁ w₂ heq
    have hzero : fderiv ℝ (rbShift4D s) z (w₁ - w₂) = 0 := by rw [map_sub, sub_eq_zero]; exact heq
    set w := w₁ - w₂
    have hw0 : ∀ i : Fin 4, fderiv ℝ (rbShift4D s) z w i = 0 := fun i => by rw [hzero]; rfl
    have hw_eq : w = 0 := by
      ext i; fin_cases i
      · have h := hw0 0; rw [hcoord 0 w] at h
        have he : (fun x : Euc4 => rbShift4D s x 0) = rbProj4 0 := funext fun x => by simp [rbShift4D, mkEuc4, rbProj4_apply]
        rw [he] at h; simpa [rbProj4_apply] using h
      · have h := hw0 1; rw [hcoord 1 w] at h
        have he : (fun x : Euc4 => rbShift4D s x 1) = rbProj4 1 := funext fun x => by simp [rbShift4D, mkEuc4, rbProj4_apply]
        rw [he] at h; simpa [rbProj4_apply] using h
      · have h := hw0 2; rw [hcoord 2 w] at h
        have he : (fun x : Euc4 => rbShift4D s x 2) = fun x => rbShift1D (s / 8) (x 2) := funext fun x => by simp [rbShift4D, mkEuc4]
        rw [he, hfd2] at h
        have hpos : rbShiftDeriv (s / 8) (z 2) ≠ 0 := by linarith only [ha0, (rbShiftDeriv_bounds ha1 (z 2)).1]
        exact (mul_eq_zero.mp (by simpa [rbProj4_apply] using h)).resolve_left hpos
      · have h := hw0 3; rw [hcoord 3 w] at h
        have he : (fun x : Euc4 => rbShift4D s x 3) = fun x => s + rbShift1D (s / 8) (x 3) := funext fun x => by simp [rbShift4D, mkEuc4]
        rw [he, hfd3] at h
        have hpos : rbShiftDeriv (s / 8) (z 3) ≠ 0 := by linarith only [ha0, (rbShiftDeriv_bounds ha1 (z 3)).1]
        exact (mul_eq_zero.mp (by simpa [rbProj4_apply] using h)).resolve_left hpos
    exact sub_eq_zero.mp hw_eq
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Imaginary-Shifted Smooth Cap (`routeB_smoothCap_shiftIm`)**:
Given any `C : SmoothCap4D b_orig` whose `extMap ∘ complexTwoToEuc4CLE_A8` agrees on `𝓝ˢ attachingCircle`
with `Φ ∘ g.chart`, and any `HeightTranslation` `q` whose shift agrees near `{0} ×ˢ attachingCircle`
with `(z, w) ↦ (z, w + i * s)`, produces for every small `0 < s < s_cap` a shifted cap
`C_s : SmoothCap4D b_s` staying inside `range C` (and `C.openInt`), with boundary lying strictly in
`{‖w.1‖ = 1, ‖w.2‖ ≤ 3s/2, s/2 ≤ w.2.im}` and exact `𝓝ˢ attachingCircle` collar germ equal to
`(Φ ∘ q.shift s) ∘ g.chart`! -/
theorem routeB_smoothCap_shiftIm
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b_orig : FramedDiskBoundary M K}
    (C : SmoothCap4D b_orig) (g : FramedCircle)
    {Φ : complexTwoSpace → M} (q : HeightTranslation)
    (hCollar : (C.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle] (Φ ∘ g.chart))
    (hq_germ : ∀ᶠ p : ℝ × complexTwoSpace in 𝓝ˢ ({(0 : ℝ)} ×ˢ attachingCircle),
      q.shift p.1 (g.chart p.2) = g.chart (p.2.1, p.2.2 + Complex.I * (p.1 : ℂ))) :
    ∃ s_cap : ℝ, 0 < s_cap ∧
      ∀ s : ℝ, 0 < s → s < s_cap →
        ∃ (b_s : FramedDiskBoundary M K) (C_s : SmoothCap4D b_s),
          Set.range C_s.disc.framing ⊆ Set.range C.disc.framing ∧
          C_s.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
            C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
          (∀ p : attachingRegion, ∃ w : complexTwoSpace,
            ‖w.1‖ = 1 ∧ ‖w.2‖ ≤ 3 * s / 2 ∧ s / 2 ≤ w.2.im ∧ b_s.map p = Φ (g.chart w)) ∧
          ((C_s.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
            ((Φ ∘ q.shift s) ∘ g.chart)) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  obtain ⟨V_c, hVc_nhds, hVc_eq⟩ := Filter.eventually_iff_exists_mem.mp hCollar
  obtain ⟨V_c', hVc'_o, hVc'_sub, hVc'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVc_nhds
  obtain ⟨ε_c, hεc0, hεc_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hVc'_o hVc'_sub
  obtain ⟨V_q, hVq_nhds, hVq_eq⟩ := Filter.eventually_iff_exists_mem.mp hq_germ
  obtain ⟨V_q', hVq'_o, hVq'_sub, hVq'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVq_nhds
  obtain ⟨I_q, U_q, hIq_o, hUq_o, h0_Iq, hAC_Uq, hIU_sub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_attachingCircle hVq'_o hVq'_sub
  obtain ⟨s_q, hsq0, hsq_ball⟩ := Metric.isOpen_iff.mp hIq_o 0 (h0_Iq rfl)
  obtain ⟨ε_q, hεq0, hεq_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hUq_o hAC_Uq
  let s_cap : ℝ := min (1 / 4) (min (ε_c / 4) s_q)
  have hscap0 : 0 < s_cap := lt_min (by norm_num) (lt_min (by positivity) hsq0)
  refine ⟨s_cap, hscap0, fun s hs0 hs_lt => ?_⟩
  have hs_4 : s < 1 / 4 := lt_of_lt_of_le hs_lt (min_le_left _ _)
  have hs_ec : s < ε_c / 4 := lt_of_lt_of_le hs_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hs_sq : s < s_q := lt_of_lt_of_le hs_lt ((min_le_right _ _).trans (min_le_right _ _))
  have ha0 : 0 < s / 8 := by positivity
  have ha1 : s / 8 ≤ 1 := by linarith only [hs_4]
  have hv_bd : ∀ v : ClosedD2,
      let v' : Euc2 := mkEuc2 (rbShift1D (s / 8) (v.1 0)) (s + rbShift1D (s / 8) (v.1 1))
      ‖v'‖ ≤ 3 * s / 2 ∧ s / 2 ≤ v' 1 := by
    intro v v'
    have h0 : |v.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2)
    have h1 : |v.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2)
    have hb0 : |rbShift1D (s / 8) (v.1 0)| ≤ 5 * s / 32 := by
      have := rbShift1D_abs_le ha0 ha1 h0; linarith only [this]
    have hb1 : |rbShift1D (s / 8) (v.1 1)| ≤ 5 * s / 32 := by
      have := rbShift1D_abs_le ha0 ha1 h1; linarith only [this]
    have h1_lo : 27 * s / 32 ≤ s + rbShift1D (s / 8) (v.1 1) := by linarith only [(abs_le.mp hb1).1]
    have h1_hi : s + rbShift1D (s / 8) (v.1 1) ≤ 37 * s / 32 := by linarith only [(abs_le.mp hb1).2]
    have hsq : ‖v'‖ ^ 2 ≤ (3 * s / 2) ^ 2 := by
      rw [euc2_norm_sq_expand]
      change (rbShift1D (s / 8) (v.1 0)) ^ 2 + (s + rbShift1D (s / 8) (v.1 1)) ^ 2 ≤ (3 * s / 2) ^ 2
      have h0sq : (rbShift1D (s / 8) (v.1 0)) ^ 2 ≤ (5 * s / 32) ^ 2 := by
        rw [← sq_abs]; nlinarith only [hb0, abs_nonneg (rbShift1D (s / 8) (v.1 0)), hs0]
      nlinarith only [h0sq, h1_lo, h1_hi, hs0]
    refine ⟨by nlinarith only [hsq, norm_nonneg v', hs0], ?_⟩
    change s / 2 ≤ s + rbShift1D (s / 8) (v.1 1); linarith only [h1_lo, hs0]
  let vMap : ClosedD2 → ClosedD2 := fun v =>
    ⟨mkEuc2 (rbShift1D (s / 8) (v.1 0)) (s + rbShift1D (s / 8) (v.1 1)),
     mem_closedBall_zero_iff.mpr ((hv_bd v).1.trans (by linarith only [hs_4]))⟩
  have hvMap_cont : Continuous vMap := by
    refine Continuous.subtype_mk ?_ _
    have hg_c : Continuous (rbShift1D (s / 8)) := (rbShift1D_contDiff (s / 8)).continuous
    change Continuous (fun v : ClosedD2 =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![rbShift1D (s / 8) (v.1 0), s + rbShift1D (s / 8) (v.1 1)])
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact hg_c.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val)
    · exact continuous_const.add
        (hg_c.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val))
  have hvMap_inj : Function.Injective vMap := fun v₁ v₂ h => by
    have hinj := (rbShift1D_strictMono ha0 ha1).injective
    have hv : (vMap v₁).1 = (vMap v₂).1 := congrArg Subtype.val h
    apply Subtype.ext; ext i; fin_cases i
    · exact hinj (by simpa [vMap, mkEuc2] using congrFun (congrArg WithLp.ofLp hv) 0)
    · have h1 : s + rbShift1D (s / 8) (v₁.1 1) = s + rbShift1D (s / 8) (v₂.1 1) := by
        simpa [vMap, mkEuc2] using congrFun (congrArg WithLp.ofLp hv) 1
      exact hinj (add_left_cancel h1)
  let hMap : StandardHandle → StandardHandle := fun p => (p.1, vMap p.2)
  have hhMap_eq (p : StandardHandle) : rbShift4D s (handleToEuc4 p) = handleToEuc4 (hMap p) := by
    ext i; fin_cases i <;> simp [rbShift4D, handleToEuc4, euc2ProdToEuc4, hMap, vMap, mkEuc4, mkEuc2]
  have hhMap_cont : Continuous hMap := continuous_fst.prodMk (hvMap_cont.comp continuous_snd)
  have hhMap_inj : Function.Injective hMap := fun p₁ p₂ h =>
    Prod.ext (by simpa [hMap] using congrArg Prod.fst h)
      (hvMap_inj (by simpa [hMap] using congrArg Prod.snd h))
  let attMap : attachingRegion → attachingRegion := fun p => ⟨hMap p.1, p.2⟩
  have hatt_cont : Continuous attMap := (hhMap_cont.comp continuous_subtype_val).subtype_mk _
  have hatt_inj : Function.Injective attMap := fun p₁ p₂ h =>
    Subtype.ext (hhMap_inj (congrArg Subtype.val h))
  let b_s : FramedDiskBoundary M K := {
    map := b_orig.map ∘ attMap
    isEmbedding := ((b_orig.isEmbedding.continuous.comp hatt_cont).isClosedEmbedding
      (b_orig.isEmbedding.injective.comp hatt_inj)).isEmbedding
    disjoint_obstacle := b_orig.disjoint_obstacle.mono_left (range_comp_subset_range attMap b_orig.map)
  }
  let ext_s : Euc4 → M := C.disc.extMap ∘ rbShift4D s
  have hext_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ext_s :=
    C.disc.contMDiff_extMap.comp (rbShift4D_contDiff s).contMDiff
  let f_s : CInfFramedDisc b_s := {
    framing := ⟨C.disc.framing ∘ hMap, C.disc.framing.continuous.comp hhMap_cont⟩
    agrees_boundary := fun q => C.disc.agrees_boundary (attMap q)
    disjoint_K := C.disc.disjoint_K.mono_left (range_comp_subset_range hMap C.disc.framing)
    locally_injective := fun p => by
      obtain ⟨U, hU_nhds, hU_inj⟩ := C.disc.locally_injective (hMap p)
      exact ⟨hMap ⁻¹' U, hhMap_cont.continuousAt.preimage_mem_nhds hU_nhds,
        fun p₁ hp₁ p₂ hp₂ heq => hhMap_inj (hU_inj hp₁ hp₂ heq)⟩
    extMap := ext_s
    contMDiff_extMap := hext_cd
    extMap_eq := fun p => by
      change C.disc.extMap (rbShift4D s (handleToEuc4 p)) = C.disc.framing (hMap p)
      rw [hhMap_eq p, C.disc.extMap_eq (hMap p)]
  }
  let C_s : SmoothCap4D b_s := {
    disc := f_s
    bij_fderiv := fun p => by
      have hcomp_eq : chartAt Euc4 (ext_s (handleToEuc4 p)) ∘ ext_s =
          (chartAt Euc4 (C.disc.extMap (handleToEuc4 (hMap p))) ∘ C.disc.extMap) ∘ rbShift4D s := by
        funext z; simp [ext_s, hhMap_eq p]
      rw [hcomp_eq]
      have hd1 : DifferentiableAt ℝ
          (chartAt Euc4 (C.disc.extMap (handleToEuc4 (hMap p))) ∘ C.disc.extMap)
          (rbShift4D s (handleToEuc4 p)) := by
        rw [hhMap_eq p]
        have hmd := (C.disc.contMDiff_extMap (handleToEuc4 (hMap p))).mdifferentiableAt (by simp)
        have hdw : DifferentiableWithinAt ℝ
            (chartAt Euc4 (C.disc.extMap (handleToEuc4 (hMap p))) ∘ C.disc.extMap)
            univ (handleToEuc4 (hMap p)) := by
          simpa [DifferentiableWithinAtProp, Function.comp_def] using hmd.2
        exact hdw.differentiableAt Filter.univ_mem
      have hd2 : DifferentiableAt ℝ (rbShift4D s) (handleToEuc4 p) :=
        (rbShift4D_contDiff s).differentiable (by decide) _
      rw [fderiv_comp _ hd1 hd2, hhMap_eq p]
      exact (C.bij_fderiv (hMap p)).comp (rbShift4D_bij_fderiv hs0 (by linarith only [hs_4]) (handleToEuc4 p))
    open_disj_bdy := C.open_disj_bdy.mono
      (by rintro _ ⟨p, hp, rfl⟩; exact ⟨hMap p, hp, rfl⟩)
      (range_comp_subset_range attMap b_orig.map)
  }
  refine ⟨b_s, C_s, range_comp_subset_range hMap C.disc.framing,
    by rintro _ ⟨p, hp, rfl⟩; exact ⟨hMap p, hp, rfl⟩, ?_, ?_⟩
  · intro p
    have hnorm_symm (u : Euc2) : ‖complexToEuc2CLE_A8.symm u‖ = ‖u‖ := by
      have hsq : ‖complexToEuc2CLE_A8.symm u‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, euc2_norm_sq_expand]
        change (u 0) * (u 0) + (u 1) * (u 1) = (u 0) ^ 2 + (u 1) ^ 2; ring
      nlinarith only [hsq, norm_nonneg (complexToEuc2CLE_A8.symm u), norm_nonneg u]
    let w : complexTwoSpace := complexTwoToEuc4CLE_A8.symm (handleToEuc4 (hMap p.1))
    have hw1 : ‖w.1‖ = 1 := by
      have : ‖w.1‖ = ‖(p.1.1 : Euc2)‖ := by
        dsimp only [w, hMap, handleToEuc4]; rw [complexTwoToEuc4CLE_A8_symm_prod]; exact hnorm_symm _
      rw [this]; exact mem_sphere_zero_iff_norm.mp p.2
    have hw2_norm : ‖w.2‖ ≤ 3 * s / 2 := by
      have : ‖w.2‖ = ‖(vMap p.1.2).1‖ := by
        dsimp only [w, hMap, handleToEuc4]; rw [complexTwoToEuc4CLE_A8_symm_prod]; exact hnorm_symm _
      rw [this]; exact (hv_bd p.1.2).1
    have hw2_im : s / 2 ≤ w.2.im := by
      have him : w.2.im = (vMap p.1.2).1 1 := by
        dsimp only [w, hMap, handleToEuc4]; rw [complexTwoToEuc4CLE_A8_symm_prod]
        rfl
      rw [him]; exact (hv_bd p.1.2).2
    have hw_Vc : w ∈ V_c := hVc'_mem (hεc_thick (Metric.mem_thickening_iff.mpr
      ⟨(w.1, 0), attachingCircle_iff.mpr ⟨hw1, rfl⟩, by
        rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg w.2)]
        linarith only [hw2_norm, hs_ec, hεc0]⟩))
    have hEq_b : b_s.map p = Φ (g.chart w) := by
      change b_orig.map (attMap p) = _
      rw [← C.disc.agrees_boundary (attMap p), ← C.disc.extMap_eq (hMap p.1)]
      have hwe : handleToEuc4 (hMap p.1) = complexTwoToEuc4CLE_A8 w :=
        (complexTwoToEuc4CLE_A8.apply_symm_apply _).symm
      rw [hwe]
      exact hVc_eq w hw_Vc
    exact ⟨w, hw1, hw2_norm, hw2_im, hEq_b⟩
  · let δ_n : ℝ := min (s / 16) (min (ε_c / 4) ε_q)
    have hδn0 : 0 < δ_n := lt_min (by positivity) (lt_min (by positivity) hεq0)
    refine Filter.eventually_iff_exists_mem.mpr ⟨Metric.thickening δ_n attachingCircle,
      isOpen_thickening.mem_nhdsSet.mpr (Metric.self_subset_thickening hδn0 _), fun w hw => ?_⟩
    obtain ⟨w₀, hw₀_ac, hdist⟩ := Metric.mem_thickening_iff.mp hw
    obtain ⟨hw₀1, hw₀2⟩ := attachingCircle_iff.mp hw₀_ac
    have hdist1 : dist w.1 w₀.1 < δ_n := (max_lt_iff.mp (by rwa [Prod.dist_eq] at hdist)).1
    have hdist2 : ‖w.2‖ < δ_n := by
      have h2 := (max_lt_iff.mp (by rwa [Prod.dist_eq] at hdist)).2
      rwa [hw₀2, dist_zero_right] at h2
    have hδ_s : δ_n ≤ s / 16 := min_le_left _ _
    have hδ_ec : δ_n ≤ ε_c / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_eq : δ_n ≤ ε_q := (min_le_right _ _).trans (min_le_right _ _)
    have hw2_re : |w.2.re| ≤ (s / 8) / 2 := (Complex.abs_re_le_norm w.2).trans (by linarith only [hdist2, hδ_s])
    have hw2_im : |w.2.im| ≤ (s / 8) / 2 := (Complex.abs_im_le_norm w.2).trans (by linarith only [hdist2, hδ_s])
    have hsh_eq : rbShift4D s (complexTwoToEuc4CLE_A8 w) =
        complexTwoToEuc4CLE_A8 (w.1, w.2 + Complex.I * (s : ℂ)) := by
      have hc0 (q : complexTwoSpace) : complexTwoToEuc4CLE_A8 q 0 = q.1.re := rfl
      have hc1 (q : complexTwoSpace) : complexTwoToEuc4CLE_A8 q 1 = q.1.im := rfl
      have hc2 (q : complexTwoSpace) : complexTwoToEuc4CLE_A8 q 2 = q.2.re := rfl
      have hc3 (q : complexTwoSpace) : complexTwoToEuc4CLE_A8 q 3 = q.2.im := rfl
      ext i; fin_cases i
      · change complexTwoToEuc4CLE_A8 w 0 = complexTwoToEuc4CLE_A8 (w.1, w.2 + Complex.I * (s : ℂ)) 0
        rw [hc0, hc0]
      · change complexTwoToEuc4CLE_A8 w 1 = complexTwoToEuc4CLE_A8 (w.1, w.2 + Complex.I * (s : ℂ)) 1
        rw [hc1, hc1]
      · change rbShift1D (s / 8) (complexTwoToEuc4CLE_A8 w 2) =
          complexTwoToEuc4CLE_A8 (w.1, w.2 + Complex.I * (s : ℂ)) 2
        rw [hc2, hc2, rbShift1D_eq_self ha0 hw2_re]; simp
      · change s + rbShift1D (s / 8) (complexTwoToEuc4CLE_A8 w 3) =
          complexTwoToEuc4CLE_A8 (w.1, w.2 + Complex.I * (s : ℂ)) 3
        rw [hc3, hc3, rbShift1D_eq_self ha0 hw2_im]; simp [add_comm]
    have hw_sh_Vc : (w.1, w.2 + Complex.I * (s : ℂ)) ∈ V_c := hVc'_mem (hεc_thick (Metric.mem_thickening_iff.mpr
      ⟨w₀, hw₀_ac, by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨by linarith only [hdist1, hδ_ec, hεc0], ?_⟩
        rw [hw₀2, dist_zero_right]
        calc ‖w.2 + Complex.I * (s : ℂ)‖ ≤ ‖w.2‖ + ‖Complex.I * (s : ℂ)‖ := norm_add_le _ _
          _ = ‖w.2‖ + s := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
          _ < ε_c := by linarith only [hdist2, hδ_ec, hs_ec, hεc0]⟩))
    have hsw_Vq : (s, w) ∈ V_q := hVq'_mem (hIU_sub ⟨hsq_ball (by
      rw [mem_ball, dist_zero_right, Real.norm_of_nonneg hs0.le]; exact hs_sq),
      hεq_thick (Metric.mem_thickening_iff.mpr ⟨w₀, hw₀_ac, by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨lt_of_lt_of_le hdist1 hδ_eq, by rw [hw₀2, dist_zero_right]; exact lt_of_lt_of_le hdist2 hδ_eq⟩⟩)⟩)
    change C.disc.extMap (rbShift4D s (complexTwoToEuc4CLE_A8 w)) = Φ (q.shift s (g.chart w))
    rw [hsh_eq]
    have hVc' : C.disc.extMap (complexTwoToEuc4CLE_A8 (w.1, w.2 + Complex.I * (s : ℂ))) =
        Φ (g.chart (w.1, w.2 + Complex.I * (s : ℂ))) := hVc_eq _ hw_sh_Vc
    rw [hVc', hVq_eq (s, w) hsw_Vq]

end ShiftedCap

/-! ## Section 2 — Surface-Only Stage-6 Outer Contraction (`routeB_stage6_surface_outerContract_spec`) -/

section SurfaceOnlyStage6

set_option maxHeartbeats 1200000 in
/-- **Surface-Only Stage-6 Outer Contraction (`routeB_stage6_surface_outerContract_spec`)**:
Produces `P1BStep3PolarLiftSpec 0 r₆.surface.attachingBoundary W U_box Φ (⋃ o, range C_out o) (⋃ o, openInt C_out o)`
requiring ONLY `r₆.surface.image ⊆ W` and `r₆.surface.interiorImage ⊆ U_box` (never referencing
twisted Stage-6 `.first` caps `r₆.cap p`!). -/
theorem routeB_stage6_surface_outerContract_spec
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (r₆ : TowerStage .partiallyCapped)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hr₆_surf_W : r₆.surface.image ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W)
    (hUbox_sub : r₆.surface.interiorImage ⊆ U_box)
    (hUbox_disj_bdy : Disjoint U_box r₆.surface.attachingBoundary.support)
    {b_out : r₆.Outlet → FramedDiskBoundary M K}
    (C_out : ∀ o : r₆.Outlet, SmoothCap4D (b_out o))
    (hOut_collar : ∀ o : r₆.Outlet,
      ((C_out o).disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle] (Φ ∘ (r₆.outletCircle o).chart))
    (hOut_disj : ∀ o : r₆.Outlet,
      Disjoint ((C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Φ '' r₆.surface.image)) :
    P1BStep3PolarLiftSpec (K := K) 0 r₆.surface.attachingBoundary W U_box Φ
      (⋃ o : r₆.Outlet, Set.range (C_out o).disc.framing)
      (⋃ o : r₆.Outlet, (C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
  classical
  by_cases hne : r₆.surface.sites.sites.Nonempty
  · obtain ⟨η₀, hη₀_pos, hη₀_half, hη₀_sites⟩ := p1bStep3_sites_exists_eta r₆.surface.sites
    refine ⟨η₀, hη₀_pos, hη₀_half.le, fun {η} hη0 hη_lt => ?_⟩
    have hη1 : η < 1 / 2 := lt_trans hη_lt hη₀_half
    have hη_sites : ∀ p ∈ r₆.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η :=
      fun p hp => by linarith only [hη₀_sites p hp, hη_lt]
    obtain ⟨ρ_surf, ρ_tube, hρsurf_pos, hρtube_pos, hSurf⟩ :=
      p1bStep3_oaiStage_to_smoothModelSurface r₆.surface hne
        hWo hΦ_cd hΦ_bij hΦ_inj hr₆_surf_W hW_K hη0 hη1 hη_sites
    obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
    obtain ⟨hKs_cpt, hKs_sub, hKs_disj⟩ :=
      p1bStep3_oai_surface_innerCore_compact r₆.surface hη0 hη1 hη_sites
    let K_s0 : Set complexTwoSpace := r₆.surface.chart '' ((r₆.surface.sites.planeInclusion ''
          (r₆.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
        ⋃ p ∈ r₆.surface.sites.sites, r₆.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ
          ({(0 : ℂ)} : Set ℂ))
    have hKs0_cpt : IsCompact K_s0 :=
      (hKs_cpt.prod isCompact_singleton).image_of_continuousOn
        (r₆.surface.diffeoOn.cont.mono fun _ h => ⟨hKs_sub h.1, h.2⟩)
    have hKs0_U : K_s0 ⊆ U_box := by
      rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      exact hUbox_sub ⟨⟨s, hKs_sub hs, rfl⟩, Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩
    obtain ⟨O_v, hOv_o, hKs0_Ov, hOv_cl_cpt, hOv_cl_sub⟩ :=
      p1bStep3_compact_sub_open_closure hKs0_cpt hUbox_o hKs0_U
    have hOv_W : O_v ⊆ W := subset_closure.trans (hOv_cl_sub.trans hUbox_W)
    let V_amb : Set M := Φ '' O_v
    have hVamb_o : IsOpen V_amb := p1bStep3_open_image_of_contMDiff_bij hWo hΦ_cd hΦ_bij hOv_o hOv_W
    have hVamb_K : Disjoint V_amb K := hW_K.mono_left (image_mono hOv_W)
    have hVamb_Kbody : V_amb ⊆ Φ '' closure O_v := image_mono subset_closure
    obtain ⟨ρ_V, hρV_pos, hρV_sub⟩ :=
      p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo hr₆_surf_W hKs_cpt hKs_sub hOv_o hKs0_Ov
    let η_c : ℝ := min (1 / 4 : ℝ) (min (ρ_tube / 2) (4 * ρ_V))
    have hηc0 : 0 < η_c := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hηc1 : η_c < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hηc_tube : η_c ≤ ρ_tube / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hηc_V : η_c ≤ 4 * ρ_V := (min_le_right _ _).trans (min_le_right _ _)
    have hOut_supp_sub : ∀ o : r₆.Outlet, (r₆.outletCircle o).support ⊆ r₆.surface.image := fun o =>
      (r₆.surface.outgoingBoundary_subset_interior o.1).trans sdiff_subset
    have hRep_ex : ∀ o : r₆.Outlet, ∃ (K_o : Set M) (ρ_o ρ_sep_o : ℝ),
        IsCompact K_o ∧ K_o ⊆ (C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
        0 < ρ_o ∧ 0 < ρ_sep_o ∧
        Disjoint K_o (Φ '' (r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_o)))) ∧
        ∀ (ρ_c : ℝ), 0 < ρ_c → ρ_c < ρ_o →
          ∀ {b_c : FramedDiskBoundary M K} {TW_c : Euc4 → Euc4}
            (_hTW_cd : ContDiff ℝ ∞ TW_c)
            (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW_c z))
            (_hTW_inj : Function.Injective TW_c)
            (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW_c z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
            (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW_c z)).2 = (euc4ToEuc2Prod z).2)
            (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η_c / 2 → TW_c z = z)
            {sgn_c : ℝ} (_hsgn_c : |sgn_c| = 1),
            (∀ p : attachingRegion,
              b_c.map p = Φ ((r₆.outletCircle o).chart
                (p1bStep3_polarCollarMap η_c ρ_c sgn_c (TW_c (handleToEuc4 p.1))))) →
            ∃ C' : SmoothCap4D b_c,
              Set.range C'.disc.framing ⊆ Set.range (C_out o).disc.framing ∧
              C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
                (C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
              ∀ p : StandardHandle, ‖(p.1 : Euc2)‖ < 1 →
                C'.disc.framing p ∈ K_o ∨
                (1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                  C'.disc.framing p = Φ ((r₆.outletCircle o).chart
                    (p1bStep3_polarCollarMap η_c ρ_c sgn_c (TW_c (handleToEuc4 p))))) := fun o => by
      obtain ⟨K_o, ρ_o, hKo_cpt, hKo_sub, hρo_pos, hRep⟩ :=
        p1bStep3_outletCap_reparam_to_polar (C_out o) (r₆.outletCircle o) hWo hΦ_inj
          ((hOut_supp_sub o).trans hr₆_surf_W) (hOut_collar o)
          ((hOut_disj o).mono_right (image_mono (hOut_supp_sub o))) hηc0 hηc1
      have hOo_open : IsOpen (W ∩ Φ ⁻¹' K_oᶜ) :=
        hΦ_cd.continuousOn.isOpen_inter_preimage hWo hKo_cpt.isClosed.isOpen_compl
      have hOo_sub : r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ W ∩ Φ ⁻¹' K_oᶜ := by
        rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        have hw0 : w = 0 := hw; subst hw0
        exact ⟨hr₆_surf_W ⟨s, hs, rfl⟩,
          Set.disjoint_right.mp ((hOut_disj o).mono_left hKo_sub) ⟨_, ⟨s, hs, rfl⟩, rfl⟩⟩
      obtain ⟨ρ_sep_o, hρsep_pos, hsep_sub⟩ :=
        p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo hr₆_surf_W
          r₆.surface.sites.isCompact_surface Subset.rfl hOo_open hOo_sub
      refine ⟨K_o, ρ_o, ρ_sep_o, hKo_cpt, hKo_sub, hρo_pos, hρsep_pos, ?_, hRep⟩
      rw [Set.disjoint_right]
      rintro _ ⟨y, hy, rfl⟩ hmem; exact (hsep_sub hy).2 hmem
    choose K_o ρ_o ρ_sep_o hKo_cpt hKo_sub hρo_pos hρsep_pos hKo_disj hRep using hRep_ex
    let _instF : Fintype r₆.Outlet := Fintype.ofFinite r₆.Outlet
    let K_ext : Set M := ⋃ o : r₆.Outlet, K_o o
    have hKext_cpt : IsCompact K_ext := isCompact_iUnion hKo_cpt
    have hKext_sub : K_ext ⊆ ⋃ o : r₆.Outlet, (C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
      iUnion_mono hKo_sub
    obtain ⟨ρ_max, hρmax_pos, hρm_surf, hρm_V, hρm_pt, hρm_tube, hρm_rad, hρm_pi, hρm_o, hρm_sep⟩ :
        ∃ ρ_max : ℝ, 0 < ρ_max ∧ ρ_max ≤ ρ_surf ∧ ρ_max ≤ ρ_V ∧ ρ_max ≤ 4 * δ_pt ∧
          ρ_max ≤ ρ_tube / 2 ∧ ρ_max ≤ 4 * (1 - η_c / 8) ∧ ρ_max ≤ 1 / (2 * Real.pi) ∧
          (∀ o : r₆.Outlet, ρ_max ≤ 8 * ρ_o o) ∧ (∀ o : r₆.Outlet, ρ_max ≤ ρ_sep_o o) := by
      let R_all : Finset ℝ :=
        insert ρ_surf (insert ρ_V (insert (4 * δ_pt) (insert (ρ_tube / 2)
          (insert (4 * (1 - η_c / 8)) (insert (1 / (2 * Real.pi))
            ((Finset.univ.image fun o : r₆.Outlet => 8 * ρ_o o) ∪
             (Finset.univ.image fun o : r₆.Outlet => ρ_sep_o o)))))))
      have hRne : R_all.Nonempty := Finset.insert_nonempty _ _
      refine ⟨R_all.min' hRne, ?_,
        Finset.min'_le R_all _ (by simp [R_all]),
        Finset.min'_le R_all _ (by simp [R_all]),
        Finset.min'_le R_all _ (by simp [R_all]),
        Finset.min'_le R_all _ (by simp [R_all]),
        Finset.min'_le R_all _ (by simp [R_all]),
        Finset.min'_le R_all _ (by simp [R_all]),
        fun o => Finset.min'_le R_all _ (by
          simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨o, rfl⟩))))))),
        fun o => Finset.min'_le R_all _ (by
          simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨o, rfl⟩)))))))⟩
      rw [Finset.lt_min'_iff]; intro x hx
      simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | ⟨o, rfl⟩ | ⟨o, rfl⟩
      · exact hρsurf_pos
      · exact hρV_pos
      · positivity
      · positivity
      · linarith only [hηc1]
      · positivity
      · linarith only [hρo_pos o]
      · exact hρsep_pos o
    refine ⟨ρ_max, closure O_v, K_ext, hρmax_pos, hOv_cl_cpt, hOv_cl_sub, hKext_cpt, hKext_sub,
      fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
    obtain ⟨e, S₆, hG, hS₆_W, hS₆_tube, hS₆_twoZone, hS₆_torSub, hS₆_torNorm, hS₆_basis, _, _, _⟩ :=
      hSurf ρ_base hρ0 (lt_of_lt_of_le hρ_lt hρm_surf) hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
    let ρ_tor : ℝ := ρ_base / 8
    let lam_tor : ℝ := 2 * Real.pi * ρ_tor
    have hρtor_pos : 0 < ρ_tor := by positivity
    have hlam0 : 0 < lam_tor := by positivity
    have hlam1 : lam_tor ≤ 1 := by
      dsimp only [lam_tor, ρ_tor]
      have h1 : 2 * Real.pi * (ρ_base / 8) < 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) :=
        mul_lt_mul_of_pos_left (by linarith only [hρ_lt, hρm_pi]) (by positivity)
      have h2 : 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) = 1 / 8 := by field_simp [Real.pi_ne_zero]
      linarith only [h1, h2]
    obtain ⟨hH_cd, hH_pos, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
    let TW_next : Euc4 → Euc4 := p1bStep3_collarTwistEuc4 η_c (p1bStep3_pinchBridgeLift lam_tor)
    obtain ⟨hTWn_cd, hTWn_bij, hTWn_inj, hTWn_norm, hTWn_snd, hTWn_id⟩ :=
      p1bStep3_collarTwistEuc4_props hηc0 (by linarith only [hηc1]) hH_cd hH_pos hH_per
    let _instS : Fintype r₆.surface.sites.sites := r₆.surface.sites.finite.fintype
    let outOf : Fin S₆.toThickened.genus → r₆.Outlet := fun j => ⟨(e (j.cast hG), .second), Or.inr rfl⟩
    have hOutChart_eq : ∀ j : Fin S₆.toThickened.genus,
        (r₆.outletCircle (outOf j)).chart =
          r₆.surface.chart ∘ r₆.surface.sites.outletChart (e (j.cast hG)).1 .second 1 := fun j => by
      rw [TowerStage.outletCircle, r₆.surface.outgoingBoundary_eq, r₆.freeFactorUntwisted _ (outOf j).2]
    have hC_B_ex : ∀ j : Fin S₆.toThickened.genus, ∃ CB : SmoothCap4D (S₆.toThickened.basisB j),
        Set.range CB.disc.framing ⊆ Set.range (C_out (outOf j)).disc.framing ∧
        CB.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ K_o (outOf j) ∪ V_amb ∧
        Disjoint (CB.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) S₆.toThickened.thickening := by
      intro j
      have hb_match : ∀ p : attachingRegion,
          (S₆.toThickened.basisB j).map p =
            Φ ((r₆.outletCircle (outOf j)).chart
              (p1bStep3_polarCollarMap η_c ρ_tor (-sgn) (TW_next (handleToEuc4 p.1)))) := fun p => by
        have h1 := (hS₆_basis (j.cast hG) η_c hηc0 p).2
        have hcast : (j.cast hG).cast hG.symm = j := Fin.ext rfl
        rw [hcast] at h1
        rw [h1, hOutChart_eq j, Function.comp_apply]
        dsimp only [TW_next, lam_tor, ρ_tor]
        rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith only [hηc1]) p]
      obtain ⟨CB, hCBrng, _, hCBzone⟩ :=
        hRep (outOf j) ρ_tor hρtor_pos (by dsimp [ρ_tor]; linarith only [hρ_lt, hρm_o (outOf j)])
          hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id (by rwa [abs_neg]) hb_match
      have hCB_col : ∀ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ → ‖(p.1 : Euc2)‖ < 1 →
          let w_pol := p1bStep3_polarCollarMap η_c ρ_tor (-sgn) (TW_next (handleToEuc4 p))
          (TorusFactor.second.outletCoordinates w_pol).1 ∈ puncturedTorus ∧
          ρ_tor < ‖(TorusFactor.second.outletCoordinates w_pol).2‖ ∧
          ‖(TorusFactor.second.outletCoordinates w_pol).2‖ < ρ_tube ∧
          ‖(TorusFactor.second.outletCoordinates w_pol).2‖ ≤ 2 * ρ_V := by
        intro p hge hplt w_pol
        set u_t := (euc4ToEuc2Prod (TW_next (handleToEuc4 p))).1
        set v_t := (euc4ToEuc2Prod (TW_next (handleToEuc4 p))).2
        have hu_lo : 1 - η_c / 8 ≤ ‖u_t‖ := by rw [hTWn_norm]; simpa [handleToEuc4] using hge
        have hu_lt : ‖u_t‖ < 1 := by rw [hTWn_norm]; simpa [handleToEuc4] using hplt
        have hp2_le : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
          simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
        have hv0 : |v_t 0| ≤ 3 / 2 := by
          dsimp only [v_t]; rw [hTWn_snd]
          have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 (0 : Fin 2)).trans hp2_le
          linarith only [h1]
        have hv1 : |v_t 1| ≤ 3 / 2 := by
          dsimp only [v_t]; rw [hTWn_snd]
          have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 (1 : Fin 2)).trans hp2_le
          linarith only [h1]
        have hρtor_rad : ρ_tor < (1 - η_c / 8) / 2 := by dsimp [ρ_tor]; linarith only [hρ_lt, hρm_rad]
        have hout := p1bStep3_polarCollarMap_outlet_props hηc0 (by linarith only [hηc1]) hρtor_pos (by rwa [abs_neg])
          hρtor_rad hu_lo hu_lt.le hv0 hv1 .second
        have hexit := p1bStep3_polarCollarMap_exit_norm_gt hηc0 (by linarith only [hηc1]) hρtor_pos (by rwa [abs_neg])
          hρtor_rad hu_lo hu_lt hv1 .second
        have hw_eq : w_pol = p1bStep3_polarCollarMap η_c ρ_tor (-sgn) (euc2ProdToEuc4 (u_t, v_t)) := by
          simp [w_pol, u_t, v_t, euc2ProdToEuc4_euc4ToEuc2Prod]
        rw [hw_eq]
        refine ⟨hδpt .second _ _ (lt_of_le_of_lt hout.2.2.2 (by dsimp [ρ_tor]; linarith only [hρ_lt, hρm_pt, hρ0])),
          hexit, by have h1 := hout.2.2.1; dsimp only [ρ_tor] at h1 ⊢; linarith only [h1, hu_lo, hηc_tube, hρ_lt, hρm_tube, hρtube_pos],
          by have h1 := hout.2.2.1; dsimp only [ρ_tor] at h1 ⊢; linarith only [h1, hu_lo, hηc_V, hρ_lt, hρm_V, hρV_pos]⟩
      refine ⟨CB, hCBrng, ?_, ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        have hplt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
        rcases hCBzone p hplt with hKo_mem | ⟨hge, hEq⟩
        · exact Or.inl hKo_mem
        · obtain ⟨ht_mem, _, _, hleV⟩ := hCB_col p hge hplt
          rw [hEq, hOutChart_eq j]
          simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq]
          exact Or.inr ⟨_, hρV_sub ⟨(r₆.surface.sites.torusInclusion (e (j.cast hG)).1
            (TorusFactor.second.outletCoordinates _).1, (TorusFactor.second.outletCoordinates _).2),
            ⟨Or.inr (mem_iUnion₂.mpr ⟨(e (j.cast hG)).1, (e (j.cast hG)).2, _, ht_mem, rfl⟩),
             mem_closedBall_zero_iff.mpr hleV⟩, rfl⟩, rfl⟩
      · rw [Set.disjoint_left]
        rintro _ ⟨p, hp, rfl⟩ hSmem
        have hplt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
        rcases hCBzone p hplt with hKo_mem | ⟨hge, hEq⟩
        · have hsub_sep : Φ '' (r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base))) ⊆
              Φ '' (r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_o (outOf j)))) :=
            image_mono (image_mono (Set.prod_mono Subset.rfl
              (closedBall_subset_closedBall (by linarith only [hρ_lt, hρm_sep (outOf j)]))))
          exact Set.disjoint_left.mp (hKo_disj (outOf j)) hKo_mem (hsub_sep (hS₆_tube hSmem))
        · obtain ⟨ht_mem, hexit, hz_lt, _⟩ := hCB_col p hge hplt
          rw [hEq, hOutChart_eq j] at hSmem
          simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq] at hSmem
          have hle_tor := hS₆_torNorm (j.cast hG) (TorusFactor.second.outletCoordinates _).1
            (TorusFactor.second.outletCoordinates _).2 ht_mem hSmem hz_lt
          dsimp only [ρ_tor] at hexit; linarith only [hexit, hle_tor]
    choose C_B hCB_rng hCB_open hCB_disj using hC_B_ex
    have hVamb_tor : ∀ j : Fin S₆.toThickened.genus, S₆.torusMap j '' modelPuncturedTorus4D ⊆ V_amb := fun j y hy => by
      rcases hS₆_torSub j hy with ⟨x, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
      exact ⟨_, hρV_sub ⟨(s, w), ⟨Or.inr hs, closedBall_subset_closedBall (by linarith only [hρ_lt, hρm_V]) hw⟩, rfl⟩, rfl⟩
    obtain ⟨C_fin, _, _, _, hCfin_rng, hCfin_open⟩ :=
      asymmetricContractSurfaceStageB S₆ C_B hCB_disj V_amb hVamb_o hVamb_tor hVamb_K
    refine ⟨C_fin, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩; exact hS₆_W (S₆.toThickened.bdry_subset ⟨p, rfl⟩)
    · rintro _ ⟨p, rfl⟩; exact Or.inr ⟨p.1, by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith only [hη0], hb_eq p⟩
    · intro y hy
      rcases hCfin_rng hy with (hTh | hCB) | hV
      · rcases hS₆_twoZone y hTh with hInner | ⟨p, hge, hEq⟩
        · rcases hInner with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
          exact Or.inl (Or.inl ⟨_, subset_closure (hρV_sub ⟨(s, w), ⟨hs, closedBall_subset_closedBall (by linarith only [hρ_lt, hρm_V]) hw⟩, rfl⟩), rfl⟩)
        · exact Or.inr ⟨_, ⟨_, ⟨_, ⟨_, ⟨p, hge, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hEq.symm⟩
      · rcases mem_iUnion.mp hCB with ⟨j, hj⟩
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨outOf j, hCB_rng j hj⟩))
      · exact Or.inl (Or.inl (hVamb_Kbody hV))
    · intro y hy
      rcases hCfin_open hy with (⟨hTh, hnb⟩ | hCB) | hV
      · rcases hS₆_twoZone y hTh with hInner | ⟨p, hge, hEq⟩
        · rcases hInner with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
          exact Or.inl (Or.inl ⟨_, subset_closure (hρV_sub ⟨(s, w), ⟨hs, closedBall_subset_closedBall (by linarith only [hρ_lt, hρm_V]) hw⟩, rfl⟩), rfl⟩)
        · have hplt : ‖(p.1 : Euc2)‖ < 1 := by
            by_contra hnot; push Not at hnot
            have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) hnot
            exact hnb ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, by rw [hb_eq]; exact hEq.symm⟩
          exact Or.inr ⟨p, hge, hplt, hEq⟩
      · rcases mem_iUnion.mp hCB with ⟨j, hj⟩
        rcases hCB_open j hj with hKo | hV
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨outOf j, hKo⟩))
        · exact Or.inl (Or.inl (hVamb_Kbody hV))
      · exact Or.inl (Or.inl (hVamb_Kbody hV))
  · -- Empty sites (`r₆.surface.sites.sites = ∅`): `r₆.surface.attachingBoundary.chart` is already a framed disk!
    have hEmpty : r₆.surface.sites.sites = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hpd_eq : r₆.surface.sites.puncturedDisk = closedUnitDisk := by
      ext z; constructor
      · exact fun h => h.1
      · intro hz; exact ⟨hz, by rw [HandleSites.puncturedPlane, r₆.surface.sites.remainingPlane_iff]; intro p hp; rw [hEmpty] at hp; exact hp.elim⟩
    have hd_dif : DiffeoOn r₆.surface.attachingBoundary.chart (zeroSlice closedUnitDisk) := by
      rw [r₆.surface.attachingBoundary_eq, ← hpd_eq]
      exact r₆.surface.sites.thickenedBase_diffeoOn.join r₆.surface.diffeoOn r₆.surface.sites.thickenedBase_maps
    have hd_open : r₆.surface.attachingBoundary.chart '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_box := by
      rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      have hz_lt1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      refine hUbox_sub ⟨⟨r₆.surface.sites.planeInclusion z,
        r₆.surface.sites.plane_mem_surface (hpd_eq ▸ mem_closedUnitDisk_iff.mpr hz_lt1.le), rfl⟩, ?_⟩
      rintro ⟨u, hu, hEq⟩
      obtain ⟨hu1, hu2⟩ := attachingCircle_iff.mp hu
      have hu_eq : u = (u.1, 0) := Prod.ext rfl hu2
      have h1 := hd_dif.injOn (x₁ := (u.1, 0)) (x₂ := (z, 0))
        ⟨mem_closedUnitDisk_iff.mpr hu1.le, rfl⟩ ⟨mem_closedUnitDisk_iff.mpr hz_lt1.le, rfl⟩
        (by rw [← hu_eq]; exact hEq)
      rw [congrArg Prod.fst h1] at hu1; linarith only [hu1, hz_lt1]
    refine ⟨1 / 2, by norm_num, le_rfl, fun {η} hη0 hη1 => ?_⟩
    obtain ⟨K_in, ρ_max, hKin_cpt, hKin_sub, hρ_pos, hCap⟩ :=
      p1bStep3_framedDisk_to_smoothCap r₆.surface.attachingBoundary r₆.surface.attachingBoundary.chart
        hWo hΦ_cd hΦ_bij hΦ_inj hW_K hUbox_o hUbox_W
        (r₆.surface.attachingBoundary_subset_image.trans hr₆_surf_W)
        hUbox_disj_bdy ⟨hd_dif.localDiffeoAt, fun z hz => hd_open ⟨(z, 0), ⟨mem_ball_zero_iff.mpr hz, rfl⟩, rfl⟩⟩ Filter.EventuallyEq.rfl hη0 hη1
    refine ⟨ρ_max, K_in, ∅, hρ_pos, hKin_cpt, hKin_sub, isCompact_empty, empty_subset _,
      fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
    obtain ⟨C, hCrng, hCzone⟩ :=
      hCap ρ_base hρ0 hρ_lt hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
    refine ⟨C, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩; rw [← C.disc.agrees_boundary p]; exact hCrng ⟨p.1, rfl⟩
    · rintro _ ⟨p, rfl⟩; exact Or.inr ⟨p.1, by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith only [hη0], hb_eq p⟩
    · rintro _ ⟨p, rfl⟩
      by_cases hp : ‖(p.1 : Euc2)‖ < 1
      · rcases hCzone p hp with hKin | ⟨hge, hEq⟩
        · exact Or.inl (Or.inl hKin)
        · exact Or.inr ⟨_, ⟨_, ⟨_, ⟨_, ⟨p, hge, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hEq.symm⟩
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        rw [C.disc.agrees_boundary q, hb_eq q]
        exact Or.inr ⟨_, ⟨_, ⟨_, ⟨_, ⟨p, show 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ by linarith only [hp1, hη0], rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      have hplt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
      rcases hCzone p hplt with hKin | ⟨hge, hEq⟩
      · exact Or.inl (Or.inl hKin)
      · exact Or.inr ⟨p, hge, hplt, hEq⟩

end SurfaceOnlyStage6

/-! ## Section 3 — `uniDual_diagShift` Shear Collar Glue (`routeB_glue_diagShift_collar_cap`) -/

section DiagShiftCollarGlue

private lemma rb_scaledRotCone {η ρ_base sgn α ρ lam : ℝ}
    (hρb0 : 0 < ρ_base) (hsgn : |sgn| = 1)
    (hα0 : 0 < |α|) (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ |Real.sin α| / 4)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {z : Euc4} {u0 v : Euc2} (hu0 : 7 / 8 ≤ ‖u0‖) (hv : ‖v‖ ≤ 1)
    (hz2 : (euc4ToEuc2Prod z).2 =
      lam • (euc4ToEuc2Prod (collarRotMap (-(Real.pi / 2))
        (euc2ProdToEuc4 (u0, WithLp.toLp 2 ![ρ * v 0, Real.sin α + ρ * v 1])))).2) :
    let pc := p1bStep3_polarCollarMap η ρ_base sgn z
    |pc.2.im| < |pc.2.re| ∧ |pc.2.im| ≤ 2 * ρ_base := by
  intro pc
  have hsin_pos : 0 < |Real.sin α| := fplus_abs_sin_pos hα0 hα
  have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans hv
  have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans hv
  have htr : Real.smoothTransition (16 * (‖u0‖ ^ 2 - 9 / 16)) = 1 :=
    Real.smoothTransition.one_of_one_le (by nlinarith only [hu0])
  have hrot_eq : (euc4ToEuc2Prod z).2 =
      lam • WithLp.toLp 2 ![Real.sin α + ρ * v 1, -(ρ * v 0)] := by
    rw [hz2]; congr 1
    simp only [collarRotMap, euc4ToEuc2Prod_euc2ProdToEuc4, htr, mul_one]
    ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hz2_0 : (euc4ToEuc2Prod z).2 0 = lam * (Real.sin α + ρ * v 1) := by rw [hrot_eq]; rfl
  have hz2_1 : (euc4ToEuc2Prod z).2 1 = -(lam * (ρ * v 0)) := by rw [hrot_eq]; simp
  have hz2_norm : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := by
    rw [hz2, norm_smul, Real.norm_of_nonneg hlam0.le]
    have hnorm1 : ‖(euc4ToEuc2Prod (collarRotMap (-(Real.pi / 2))
        (euc2ProdToEuc4 (u0, WithLp.toLp 2 ![ρ * v 0, Real.sin α + ρ * v 1])))).2‖ ≤ 1 := by
      simp only [collarRotMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_rotAngle2D]
      have := normalStripBlendMap_maps_closedD2 hα hρ0 (fplus_rho_le_32 hα hρ) (u := torusBaseE0) hv
      rwa [normalStripBlendMap_eq_affine (by rw [p1bStep3_norm_torusBaseE0]; norm_num)] at this
    nlinarith only [hlam0, hlam1, hnorm1, norm_nonneg (euc4ToEuc2Prod (collarRotMap (-(Real.pi / 2))
      (euc2ProdToEuc4 (u0, WithLp.toLp 2 ![ρ * v 0, Real.sin α + ρ * v 1])))).2]
  have him_le_2ρ : |pc.2.im| ≤ 2 * ρ_base :=
    (Complex.abs_im_le_norm pc.2).trans (fplus_polarCollarMap_snd_norm_le hρb0 hsgn hz2_norm)
  have hre_ge : (ρ_base / 8) * (lam * ((3 / 4 : ℝ) * |Real.sin α|)) ≤ |pc.2.re| := by
    dsimp only [pc]
    rw [fplus_polarCollarMap_re_eq, hz2_0, abs_mul, abs_of_pos (by positivity : 0 < ρ_base / 8),
      abs_mul, abs_of_pos hlam0]
    have hmul : |ρ * v 1| ≤ |Real.sin α| / 4 := by
      rw [abs_mul, abs_of_pos hρ0]; nlinarith only [hρ, hv1, hρ0]
    have htri := abs_sub_abs_le_abs_sub (Real.sin α) (-(ρ * v 1))
    rw [sub_neg_eq_add, abs_neg] at htri
    have h34 : (3 / 4 : ℝ) * |Real.sin α| ≤ |Real.sin α + ρ * v 1| := by linarith only [htri, hmul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h34 hlam0.le) (by positivity)
  have hw1_le : |(euc4ToEuc2Prod z).2 1| ≤ lam * (|Real.sin α| / 4) := by
    rw [hz2_1, abs_neg, abs_mul, abs_of_pos hlam0, abs_mul, abs_of_pos hρ0]
    have : ρ * |v 0| ≤ |Real.sin α| / 4 := by nlinarith only [hρ, hv0, hρ0]
    nlinarith only [this, hlam0]
  have him_le : |pc.2.im| ≤ (ρ_base / 8) * (lam * (|Real.sin α| / 4)) := by
    dsimp only [pc]
    set w1 : ℝ := (euc4ToEuc2Prod z).2 1
    by_cases hle : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2
    · rw [p1bStep3_polarCollarMap_eq_inner hle]
      change |sgn * ((ρ_base / 8) * w1)| ≤ _
      rw [abs_mul, hsgn, one_mul, abs_mul, abs_of_pos (by positivity : 0 < ρ_base / 8)]
      nlinarith only [hw1_le, hρb0]
    · rw [p1bStep3_polarCollarMap_eq_outer (lt_of_not_ge hle)]
      set χ := p1bStep3_collarChi η ‖(euc4ToEuc2Prod z).1‖
      have hχ := p1bStep3_collarChi_mem_Icc η ‖(euc4ToEuc2Prod z).1‖
      dsimp only [p1bStep3_radNorm2D]
      change |sgn * ((1 - χ) * (ρ_base / 8) * w1 + χ * ρ_base * Real.sin (w1 / 8))| ≤ _
      rw [abs_mul, hsgn, one_mul]
      have hsin_le : |Real.sin (w1 / 8)| ≤ |w1| / 8 := by
        calc |Real.sin (w1 / 8)| ≤ |w1 / 8| := Real.abs_sin_le_abs
          _ = |w1| / 8 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      have h1 : |(1 - χ) * (ρ_base / 8) * w1| ≤ (1 - χ) * ((ρ_base / 8) * |w1|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hχ.2]), abs_of_pos (by positivity : 0 < ρ_base / 8), mul_assoc]
      have h2 : |χ * ρ_base * Real.sin (w1 / 8)| ≤ χ * ((ρ_base / 8) * |w1|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hχ.1, abs_of_pos hρb0]
        have : χ * ρ_base * |Real.sin (w1 / 8)| ≤ χ * ρ_base * (|w1| / 8) :=
          mul_le_mul_of_nonneg_left hsin_le (mul_nonneg hχ.1 hρb0.le)
        linarith only [this]
      have htri := abs_add_le ((1 - χ) * (ρ_base / 8) * w1) (χ * ρ_base * Real.sin (w1 / 8))
      have hcomb : (1 - χ) * ((ρ_base / 8) * |w1|) + χ * ((ρ_base / 8) * |w1|) = (ρ_base / 8) * |w1| := by ring
      have hle_w : |sgn * ((1 - χ) * (ρ_base / 8) * w1 + χ * ρ_base * Real.sin (w1 / 8))| ≤ (ρ_base / 8) * |w1| := by
        rw [abs_mul, hsgn, one_mul]; linarith only [htri, h1, h2, hcomb]
      have hle_fin : (ρ_base / 8) * |w1| ≤ (ρ_base / 8) * (lam * (|Real.sin α| / 4)) :=
        mul_le_mul_of_nonneg_left hw1_le (by positivity)
      linarith only [htri, h1, h2, hcomb, hle_fin]
  have hstrict : (ρ_base / 8) * (lam * (|Real.sin α| / 4)) < (ρ_base / 8) * (lam * ((3 / 4 : ℝ) * |Real.sin α|)) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (by linarith only [hsin_pos]) hlam0) (by positivity)
  exact ⟨lt_of_le_of_lt him_le (lt_of_lt_of_le hstrict hre_ge), him_le_2ρ⟩

set_option maxHeartbeats 4000000 in
/-- **Diagonal-Shift Shear Collar Glue (`routeB_glue_diagShift_collar_cap`)**:
Given an inner shifted `SmoothCap4D b_s` (`C_in`) whose framing on `{r_cut ≤ ‖p.1‖ ≤ 1}` agrees
with `Φ (g.chart (w_pol.1, w_pol.2 + i * s))` where `w_pol = p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))`,
glues the global `C^∞` shear diffeomorphism `H (z₁, z₂) = (z₁, z₂ + uniDual_diagShift s (χ_rad ‖z₁‖))`
composed with the normal-scaling diffeomorphism `Ψ_scale (u, v) = (u, φ_v ‖u‖ • v)` to produce
a genuine `SmoothCap4D b` whose boundary matches `Φ ∘ g.chart ∘ polarCollarMap ∘ TW` identically and
whose rotated sub-cap `(C_out.rotNegPiDivTwo).subCap` avoids `w = 0` everywhere on the collar! -/
theorem routeB_glue_diagShift_collar_cap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (g : FramedCircle)
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hW_K : Disjoint (Φ '' W) K)
    {e_g : OpenPartialHomeomorph complexTwoSpace complexTwoSpace}
    (he_dif : DiffeoOn (⇑e_g) e_g.source) (he_eq : ⇑e_g = g.chart)
    {η ρ_base sgn s r_cut : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (hρ0 : 0 < ρ_base) (hsgn : |sgn| = 1)
    (hs0 : 0 < s) (hrcut_lo : max (7 / 8 : ℝ) (1 - η / 8) ≤ r_cut) (hrcut_lt : r_cut < 1)
    (hρ_rcut : ρ_base < (1 - r_cut) / 32) (hρ_s : 4 * ρ_base ≤ s)
    {C_η : ℝ} (hC_pos : 0 < C_η) (hC_bd : ∀ r : ℝ, |deriv (p1bStep3_collarChi η) r| ≤ C_η)
    (hρ_Cη : ρ_base * C_η ≤ 1 / 4) (hρ_rad : ρ_base < (1 - η / 2) / 2)
    {TW : Euc4 → Euc4}
    (hTW_cd : ContDiff ℝ ∞ TW)
    (hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
    (hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
    (hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
    (hTube_mem : ∀ w : complexTwoSpace, r_cut - (1 - r_cut) / 8 ≤ ‖w.1‖ → ‖w.1‖ ≤ 1 + (1 - r_cut) / 8 →
      ‖w.2‖ ≤ 3 * ρ_base + 2 * s → w ∈ e_g.source ∧ g.chart w ∈ W)
    {b_s : FramedDiskBoundary M K} (C_in : SmoothCap4D b_s)
    (hCin_col : ∀ p : StandardHandle, r_cut ≤ ‖(p.1 : Euc2)‖ →
      let w_pol := p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))
      C_in.disc.framing p = Φ (g.chart (w_pol.1, w_pol.2 + Complex.I * (s : ℂ))))
    {b : FramedDiskBoundary M K}
    (hb_eq : ∀ p : attachingRegion,
      b.map p = Φ (g.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p.1)))))
    (hCin_disj_b : Disjoint (Set.range C_in.disc.framing) (Set.range b.map))
    (hCol_open_disj_b : ∀ p : StandardHandle, r_cut ≤ ‖(p.1 : Euc2)‖ → ‖(p.1 : Euc2)‖ < 1 →
      ∀ (t lam : ℝ), 0 ≤ t → t ≤ 1 → 1 / 2 ≤ lam → lam ≤ 1 →
        let w_pol := p1bStep3_polarCollarMap η ρ_base sgn
          (TW (euc2ProdToEuc4 (p.1.1, lam • p.2.1)))
        Φ (g.chart (w_pol.1, w_pol.2 + uniDual_diagShift s t)) ∉ Set.range b.map) :
    ∃ C_out : SmoothCap4D b,
      (∀ p : StandardHandle,
        C_out.disc.framing p ∈ Set.range C_in.disc.framing ∨
        (r_cut ≤ ‖(p.1 : Euc2)‖ ∧
          ∃ (t lam : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ 1 / 2 ≤ lam ∧ lam ≤ 1 ∧
            let w_pol := p1bStep3_polarCollarMap η ρ_base sgn
              (TW (euc2ProdToEuc4 (p.1.1, lam • p.2.1)))
            C_out.disc.framing p = Φ (g.chart (w_pol.1, w_pol.2 + uniDual_diagShift s t)))) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ < 1 →
        C_out.disc.framing p ∈ C_in.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} ∨
        (r_cut ≤ ‖(p.1 : Euc2)‖ ∧
          ∃ (t lam : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ 1 / 2 ≤ lam ∧ lam ≤ 1 ∧
            let w_pol := p1bStep3_polarCollarMap η ρ_base sgn
              (TW (euc2ProdToEuc4 (p.1.1, lam • p.2.1)))
            C_out.disc.framing p = Φ (g.chart (w_pol.1, w_pol.2 + uniDual_diagShift s t)))) ∧
      (∀ {α ρ : ℝ} (hα0 : 0 < |α|) (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ |Real.sin α| / 4),
        have hρ32 : ρ ≤ 1 / 32 := fplus_rho_le_32 hα hρ
        ∀ p : StandardHandle,
          (C_out.rotNegPiDivTwo.subCap hα hρ0 hρ32).disc.framing p ∈ Set.range C_in.disc.framing ∨
          ∃ w : complexTwoSpace,
            r_cut - (1 - r_cut) / 8 ≤ ‖w.1‖ ∧ ‖w.1‖ < 1 ∧ ‖w.2‖ ≤ 2 * ρ_base + 2 * s ∧
            w.2 ≠ 0 ∧ (C_out.rotNegPiDivTwo.subCap hα hρ0 hρ32).disc.framing p = Φ (g.chart w)) := by
  classical
  have hrcut_78 : 7 / 8 ≤ r_cut := le_trans (le_max_left _ _) hrcut_lo
  have hrcut_η : 1 - η / 8 ≤ r_cut := le_trans (le_max_right _ _) hrcut_lo
  have hrcut_pos : 0 < r_cut := by linarith only [hrcut_78]
  let δ : ℝ := (1 - r_cut) / 8
  have hδ0 : 0 < δ := by dsimp [δ]; linarith only [hrcut_lt]
  let r_mid : ℝ := r_cut + 2 * δ
  let r_hi : ℝ := r_cut + 6 * δ
  let a₁ : ℝ := r_cut + 3 * δ
  let a₂ : ℝ := r_cut + 5 * δ
  -- Smooth radial normal-scaling factor `φ_v r ∈ [1/2, 1]`: `1/2` on `r ≤ r_mid`, `1` on `r ≥ r_hi`.
  let φ_v : ℝ → ℝ := fun r => 1 / 2 + (1 / 2) * Real.smoothTransition ((r - r_mid) / (r_hi - r_mid))
  have hφv_cd : ContDiff ℝ ∞ φ_v :=
    contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)))
  have hφv_mem : ∀ r, 1 / 2 ≤ φ_v r ∧ φ_v r ≤ 1 := fun r => by
    dsimp [φ_v]; have h0 := Real.smoothTransition.nonneg ((r - r_mid) / (r_hi - r_mid))
    have h1 := Real.smoothTransition.le_one ((r - r_mid) / (r_hi - r_mid))
    constructor <;> linarith only [h0, h1]
  have hφv_half : ∀ r, r ≤ r_mid → φ_v r = 1 / 2 := fun r hr => by
    dsimp [φ_v]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [hr]) (by dsimp [r_mid, r_hi]; linarith only [hδ0]))]
    ring
  have hφv_one : ∀ r, r_hi ≤ r → φ_v r = 1 := fun r hr => by
    dsimp [φ_v]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by dsimp [r_mid, r_hi]; linarith only [hδ0])).mpr (by linarith only [hr]))]
    ring
  -- Smooth radial shift weight `χ_rad r ∈ [0, 1]`: `1` on `r ≤ a₁`, `0` on `r ≥ a₂`.
  let χ_rad : ℝ → ℝ := fun r => 1 - Real.smoothTransition ((r - a₁) / (a₂ - a₁))
  have hχ_cd : ContDiff ℝ ∞ χ_rad :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hχ_mem : ∀ r, 0 ≤ χ_rad r ∧ χ_rad r ≤ 1 := fun r => by
    dsimp [χ_rad]; have h0 := Real.smoothTransition.nonneg ((r - a₁) / (a₂ - a₁))
    have h1 := Real.smoothTransition.le_one ((r - a₁) / (a₂ - a₁))
    constructor <;> linarith only [h0, h1]
  have hχ_one : ∀ r, r ≤ a₁ → χ_rad r = 1 := fun r hr => by
    dsimp [χ_rad]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [hr]) (by dsimp [a₁, a₂]; linarith only [hδ0])), sub_zero]
  have hχ_zero : ∀ r, a₂ ≤ r → χ_rad r = 0 := fun r hr => by
    dsimp [χ_rad]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by dsimp [a₁, a₂]; linarith only [hδ0])).mpr (by linarith only [hr])), sub_self]
  -- Global `C^∞` normal-scaling diffeomorphism `Ψ_sc` on `{‖u‖ > 0}` with explicit inverse `Ψ_sc_inv`!
  let Ψ_sc : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, φ_v ‖(euc4ToEuc2Prod z).1‖ • (euc4ToEuc2Prod z).2)
  let Ψ_sc_inv : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (φ_v ‖(euc4ToEuc2Prod z).1‖)⁻¹ • (euc4ToEuc2Prod z).2)
  have hΨ_cd_at : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ≠ 0 →
      ContDiffAt ℝ ∞ Ψ_sc z ∧ ContDiffAt ℝ ∞ Ψ_sc_inv z := fun z hz => by
    have hnorm : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖) z :=
      (contDiffAt_norm ℝ hz).comp z euc4FstCLM.contDiff.contDiffAt
    have hφ : ContDiffAt ℝ ∞ (fun w : Euc4 => φ_v ‖(euc4ToEuc2Prod w).1‖) z := hφv_cd.contDiffAt.comp z hnorm
    refine ⟨contDiff_euc2ProdToEuc4.contDiffAt.comp z (euc4FstCLM.contDiff.contDiffAt.prodMk
        (hφ.smul euc4SndCLM.contDiff.contDiffAt)),
      contDiff_euc2ProdToEuc4.contDiffAt.comp z (euc4FstCLM.contDiff.contDiffAt.prodMk
        ((hφ.inv (by linarith only [(hφv_mem ‖(euc4ToEuc2Prod z).1‖).1])).smul euc4SndCLM.contDiff.contDiffAt))⟩
  have hΨ_inv_left : ∀ z : Euc4, Ψ_sc_inv (Ψ_sc z) = z := fun z => by
    dsimp only [Ψ_sc, Ψ_sc_inv]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ (by linarith only [(hφv_mem ‖(euc4ToEuc2Prod z).1‖).1]),
      one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hΨ_bij : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ≠ 0 → Function.Bijective (fderiv ℝ Ψ_sc z) := fun z hz => by
    have h1 := (hΨ_cd_at z hz).1.differentiableAt (by simp)
    have h2 := (hΨ_cd_at (Ψ_sc z) (by simpa [Ψ_sc] using hz)).2.differentiableAt (by simp)
    have hcomp : (fderiv ℝ Ψ_sc_inv (Ψ_sc z)).comp (fderiv ℝ Ψ_sc z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z h2 h1, show Ψ_sc_inv ∘ Ψ_sc = id from funext hΨ_inv_left, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ Ψ_sc z) := fun v₁ v₂ hEq => by
      have h := congrArg (fderiv ℝ Ψ_sc_inv (Ψ_sc z)) hEq
      simpa [← ContinuousLinearMap.comp_apply, hcomp] using h
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Global `C^∞` shear diffeomorphism `H` on `{w.1 ≠ 0}` with explicit inverse `H_inv`!
  let H : complexTwoSpace → complexTwoSpace := fun w =>
    (w.1, w.2 + uniDual_diagShift s (χ_rad ‖w.1‖))
  let H_inv : complexTwoSpace → complexTwoSpace := fun w =>
    (w.1, w.2 - uniDual_diagShift s (χ_rad ‖w.1‖))
  have hH_cd_at : ∀ w : complexTwoSpace, w.1 ≠ 0 → ContDiffAt ℝ ∞ H w ∧ ContDiffAt ℝ ∞ H_inv w := fun w hw => by
    have hnorm : ContDiffAt ℝ ∞ (fun q : complexTwoSpace => ‖q.1‖) w :=
      (contDiffAt_norm ℝ hw).comp w contDiff_fst.contDiffAt
    have hsh : ContDiffAt ℝ ∞ (fun q : complexTwoSpace => uniDual_diagShift s (χ_rad ‖q.1‖)) w :=
      (uniDual_diagShift_contDiff s).contDiffAt.comp w (hχ_cd.contDiffAt.comp w hnorm)
    exact ⟨contDiff_fst.contDiffAt.prodMk (contDiff_snd.contDiffAt.add hsh),
      contDiff_fst.contDiffAt.prodMk (contDiff_snd.contDiffAt.sub hsh)⟩
  have hH_inv_left : ∀ w : complexTwoSpace, H_inv (H w) = w := fun w => by
    simp [H, H_inv]
  have hH_bij : ∀ w : complexTwoSpace, w.1 ≠ 0 → Function.Bijective (fderiv ℝ H w) := fun w hw => by
    have h1 := (hH_cd_at w hw).1.differentiableAt (by simp)
    have h2 := (hH_cd_at (H w) (by simpa [H] using hw)).2.differentiableAt (by simp)
    have hcomp : (fderiv ℝ H_inv (H w)).comp (fderiv ℝ H w) = ContinuousLinearMap.id ℝ complexTwoSpace := by
      rw [← fderiv_comp w h2 h1, show H_inv ∘ H = id from funext hH_inv_left, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ H w) := fun v₁ v₂ hEq => by
      have h := congrArg (fderiv ℝ H_inv (H w)) hEq
      simpa [← ContinuousLinearMap.comp_apply, hcomp] using h
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Polar collar smoothness & bijectivity.
  obtain ⟨hUpol_o, hpol_cd, hpol_bij, _⟩ :=
    p1bStep3_polarCollarMap_contDiff_bij_inj hη0 (by linarith only [hη1]) hρ0 hsgn hC_pos hC_bd hρ_Cη hρ_rad
  -- Bounds on `w_pol = polarCollarMap (TW (Ψ_sc z))` on `{r_cut < ‖u‖ < 1 + δ / 2, ‖v‖ < 5 / 4}`!
  have hwpol_bounds : ∀ z : Euc4, r_cut ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 1 + δ / 2 →
      ‖(euc4ToEuc2Prod z).2‖ < 5 / 4 →
      let w_pol := p1bStep3_polarCollarMap η ρ_base sgn (TW (Ψ_sc z))
      ‖(euc4ToEuc2Prod z).1‖ - ρ_base ≤ ‖w_pol.1‖ ∧
      ‖w_pol.1‖ ≤ ‖(euc4ToEuc2Prod z).1‖ + ρ_base ∧
      (‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖w_pol.1‖ < 1) ∧
      ‖w_pol.2‖ ≤ 3 * ρ_base := by
    intro z hu_lo hu_hi hv_hi w_pol
    set u_t := (euc4ToEuc2Prod (TW (Ψ_sc z))).1
    set v_t := (euc4ToEuc2Prod (TW (Ψ_sc z))).2
    have hut_norm : ‖u_t‖ = ‖(euc4ToEuc2Prod z).1‖ := by
      dsimp only [u_t]; rw [hTW_norm]; simp [Ψ_sc]
    have hvt_eq : v_t = φ_v ‖(euc4ToEuc2Prod z).1‖ • (euc4ToEuc2Prod z).2 := by
      dsimp only [v_t]; rw [hTW_snd]; simp [Ψ_sc]
    have hvt_norm : ‖v_t‖ < 5 / 4 := by
      rw [hvt_eq, norm_smul, Real.norm_of_nonneg (by linarith only [(hφv_mem ‖(euc4ToEuc2Prod z).1‖).1])]
      nlinarith only [hv_hi, (hφv_mem ‖(euc4ToEuc2Prod z).1‖).2, norm_nonneg (euc4ToEuc2Prod z).2]
    have hgt : 1 - η / 2 < ‖u_t‖ := by rw [hut_norm]; linarith only [hu_lo, hrcut_η, hη0]
    have hv0 : |v_t 0| < 5 / 4 := lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_t (0 : Fin 2)) hvt_norm
    have hv1 : |v_t 1| < 5 / 4 := lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_t (1 : Fin 2)) hvt_norm
    have hχ1 : p1bStep3_collarChi η ‖u_t‖ = 1 :=
      p1bStep3_collarChi_one hη0 (by rw [hut_norm]; linarith only [hu_lo, hrcut_η])
    have hw_eq : w_pol = (((‖u_t‖ - ρ_base * Real.cos (v_t 1 / 8)) / ‖u_t‖) • euc2ToComplex_A9 u_t,
        ⟨(ρ_base / 8) * v_t 0, sgn * (ρ_base * Real.sin (v_t 1 / 8))⟩) := by
      dsimp only [w_pol]; rw [p1bStep3_polarCollarMap_eq_outer hgt]
      simp only [p1bStep3_radNorm2D, hχ1, mul_one, sub_self, zero_mul, zero_add, one_mul, u_t, v_t]
    have hcos_pos : 1 / 2 ≤ Real.cos (v_t 1 / 8) := by
      have hc := Real.one_sub_sq_div_two_le_cos (x := v_t 1 / 8)
      have hsq : (v_t 1 / 8) ^ 2 ≤ (1 / 4) ^ 2 := by
        have h1 : |v_t 1 / 8| ≤ 1 / 4 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hv1]
        rw [← sq_abs]; nlinarith only [h1, abs_nonneg (v_t 1 / 8)]
      linarith only [hc, hsq]
    have hcos_le1 : Real.cos (v_t 1 / 8) ≤ 1 := Real.cos_le_one _
    have hr_pos : 0 < ‖u_t‖ - ρ_base * Real.cos (v_t 1 / 8) := by
      rw [hut_norm]; nlinarith only [hu_lo, hrcut_78, hρ0, hρ_rcut, hrcut_lt, hcos_le1]
    have hw1_n : ‖w_pol.1‖ = ‖u_t‖ - ρ_base * Real.cos (v_t 1 / 8) := by
      rw [hw_eq]; dsimp only
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le (by rw [hut_norm]; linarith only [hu_lo, hrcut_78])),
        LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by rw [hut_norm]; linarith only [hu_lo, hrcut_78])]
    have hw2_n : ‖w_pol.2‖ ≤ 3 * ρ_base := by
      rw [hw_eq]; dsimp only
      have hre : |(ρ_base / 8) * v_t 0| ≤ ρ_base := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < ρ_base / 8)]; nlinarith only [hv0, hρ0]
      have him : |sgn * (ρ_base * Real.sin (v_t 1 / 8))| ≤ ρ_base := by
        rw [abs_mul, hsgn, one_mul, abs_mul, abs_of_pos hρ0]
        nlinarith only [Real.abs_sin_le_one (v_t 1 / 8), hρ0]
      have hsq : ‖(⟨(ρ_base / 8) * v_t 0, sgn * (ρ_base * Real.sin (v_t 1 / 8))⟩ : ℂ)‖ ^ 2 ≤ (3 * ρ_base) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have h1 : ((ρ_base / 8) * v_t 0) ^ 2 ≤ ρ_base ^ 2 := by
          rw [← sq_abs]; nlinarith only [hre, abs_nonneg ((ρ_base / 8) * v_t 0), hρ0]
        have h2 : (sgn * (ρ_base * Real.sin (v_t 1 / 8))) ^ 2 ≤ ρ_base ^ 2 := by
          rw [← sq_abs]; nlinarith only [him, abs_nonneg (sgn * (ρ_base * Real.sin (v_t 1 / 8))), hρ0]
        nlinarith only [h1, h2, hρ0]
      nlinarith only [hsq, norm_nonneg (⟨(ρ_base / 8) * v_t 0, sgn * (ρ_base * Real.sin (v_t 1 / 8))⟩ : ℂ), hρ0]
    refine ⟨by rw [hw1_n, hut_norm]; nlinarith only [hcos_le1, hρ0],
      by rw [hw1_n, hut_norm]; nlinarith only [hcos_pos, hρ0],
      fun hle1 => by rw [hw1_n, hut_norm]; nlinarith only [hcos_pos, hρ0, hle1], hw2_n⟩
  -- Define piecewise map `F : Euc4 → M` on open `U_dom := {‖u‖ < 1 + δ / 2, ‖v‖ < 5 / 4}`!
  let U_dom : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 + δ / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ < 5 / 4}
  have hUdom_o : IsOpen U_dom :=
    (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
      (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
  have hHandle_sub : handleToEuc4 '' (Set.univ : Set StandardHandle) ⊆ U_dom := by
    rintro _ ⟨p, _, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      linarith only [mem_closedBall_zero_iff.mp p.1.2, hδ0]
    · simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      linarith only [mem_closedBall_zero_iff.mp p.2.2]
  let F_in : Euc4 → M := fun z => C_in.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (1 / 2 : ℝ) • (euc4ToEuc2Prod z).2))
  let F_col : Euc4 → M := fun z => Φ (g.chart (H (p1bStep3_polarCollarMap η ρ_base sgn (TW (Ψ_sc z)))))
  let F : Euc4 → M := fun z => if ‖(euc4ToEuc2Prod z).1‖ < r_cut + δ then F_in z else F_col z
  -- Exact overlap on open `{r_cut < ‖u‖ < r_mid, ‖v‖ < 5 / 4}`!
  have hOverlap : ∀ z : Euc4, r_cut < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < r_mid →
      ‖(euc4ToEuc2Prod z).2‖ < 5 / 4 → F_in z = F_col z := fun z hu_lo hu_hi hv_hi => by
    have hu_lt1 : ‖(euc4ToEuc2Prod z).1‖ < 1 := by dsimp [r_mid, δ] at hu_hi; linarith only [hu_hi, hrcut_lt]
    have hv_half : ‖(1 / 2 : ℝ) • (euc4ToEuc2Prod z).2‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith only [hv_hi]
    let p_h : StandardHandle :=
      (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu_lt1.le⟩,
       ⟨(1 / 2 : ℝ) • (euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv_half⟩)
    have hφ_eq : φ_v ‖(euc4ToEuc2Prod z).1‖ = 1 / 2 := hφv_half _ hu_hi.le
    have hΨ_eq : Ψ_sc z = handleToEuc4 p_h := by
      dsimp only [Ψ_sc, p_h, handleToEuc4]; rw [hφ_eq]
    have hbd := hwpol_bounds z hu_lo.le (by linarith only [hu_lt1, hδ0]) hv_hi
    have hw1_le : ‖(p1bStep3_polarCollarMap η ρ_base sgn (TW (Ψ_sc z))).1‖ ≤ a₁ := by
      have : ρ_base < δ := by dsimp [δ]; linarith only [hρ_rcut, hrcut_lt]
      dsimp [r_mid, a₁] at hu_hi ⊢; linarith only [hbd.2.1, hu_hi, this]
    have hH_eq : H (p1bStep3_polarCollarMap η ρ_base sgn (TW (Ψ_sc z))) =
        ((p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p_h))).1,
         (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p_h))).2 + Complex.I * (s : ℂ)) := by
      dsimp only [H]; rw [hχ_one _ hw1_le, uniDual_diagShift_one le_rfl, hΨ_eq]
    dsimp only [F_in, F_col]
    rw [hH_eq, ← hCin_col p_h hu_lo.le, ← C_in.disc.extMap_eq p_h]; rfl
  -- Smoothness & bijective derivative of `F` on `U_dom` (and `F` stays off `K` on `U_dom`).
  let linHalf : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Euc2).comp euc4SndCLM))
  have hlinHalf_apply (z : Euc4) : linHalf z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (1 / 2 : ℝ) • (euc4ToEuc2Prod z).2) := by
    ext i; fin_cases i <;> simp [linHalf, euc2ProdToEuc4CLM, euc2ProdToEuc4, euc4ToEuc2Prod, euc4FstCLM, euc4SndCLM]
  have hlinHalf_bij : Function.Bijective linHalf := by
    let linTwo : Euc4 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (((2 : ℝ) • ContinuousLinearMap.id ℝ Euc2).comp euc4SndCLM))
    refine ⟨fun x y hxy => ?_, fun y => ⟨linTwo y, ?_⟩⟩
    · have h1 := congrArg euc4ToEuc2Prod hxy
      rw [hlinHalf_apply x, hlinHalf_apply y, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
      have ha := (Prod.mk.inj h1).1
      have hb := smul_right_injective Euc2 (by norm_num : (1 / 2 : ℝ) ≠ 0) (Prod.mk.inj h1).2
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y, Prod.ext ha hb]
    · ext i; fin_cases i <;>
        simp [linHalf, linTwo, euc2ProdToEuc4CLM, euc2ProdToEuc4, euc4ToEuc2Prod, euc4FstCLM, euc4SndCLM] <;> ring
  have hF_reg : ∀ z ∈ U_dom, ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F z ∧
      (∀ p : StandardHandle, z = handleToEuc4 p →
        Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) := by
    intro z hz
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < r_cut + (3 / 2 : ℝ) * δ
    · have hEv : F =ᶠ[𝓝 z] F_in := by
        have hO : IsOpen {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < r_cut + (3 / 2 : ℝ) * δ ∧ ‖(euc4ToEuc2Prod w).2‖ < 5 / 4} :=
          (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
            (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
        filter_upwards [hO.mem_nhds ⟨hlt, hz.2⟩] with w hw
        dsimp only [F]
        split_ifs with h1
        · rfl
        · push Not at h1
          exact (hOverlap w (by linarith only [h1, hδ0]) (by dsimp [r_mid]; linarith only [hw.1, hδ0]) hw.2).symm
      have hFin_eq : F_in = C_in.disc.extMap ∘ linHalf := funext fun w => by dsimp [F_in]; rw [hlinHalf_apply]
      have hFin_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_in z := by
        rw [hFin_eq]; exact C_in.disc.contMDiff_extMap.contMDiffAt.comp z linHalf.contDiff.contDiffAt.contMDiffAt
      refine ⟨hFin_cd.congr_of_eventuallyEq hEv, fun p hp => ?_⟩
      have hch : (chartAt Euc4 (F z) ∘ F) =ᶠ[𝓝 z] (chartAt Euc4 (F_in z) ∘ F_in) := by
        filter_upwards [hEv] with w hw; simp only [Function.comp_def, hw, hEv.self_of_nhds]
      rw [hch.fderiv_eq, hFin_eq]
      let p' : StandardHandle :=
        (p.1, ⟨(1 / 2 : ℝ) • p.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith only [mem_closedBall_zero_iff.mp p.2.2])⟩)
      have hlin_p : linHalf z = handleToEuc4 p' := by
        rw [hp, hlinHalf_apply]; simp [p', handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hd1 : DifferentiableAt ℝ (chartAt Euc4 (C_in.disc.extMap (linHalf z)) ∘ C_in.disc.extMap) (linHalf z) := by
        have hmd := (C_in.disc.contMDiff_extMap (linHalf z)).mdifferentiableAt (by simp)
        have hdw : DifferentiableWithinAt ℝ (chartAt Euc4 (C_in.disc.extMap (linHalf z)) ∘ C_in.disc.extMap) univ (linHalf z) := by
          simpa [DifferentiableWithinAtProp, Function.comp_def] using hmd.2
        exact hdw.differentiableAt Filter.univ_mem
      change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C_in.disc.extMap (linHalf z)) ∘ C_in.disc.extMap) ∘ linHalf) z)
      rw [fderiv_comp z hd1 linHalf.differentiableAt, linHalf.fderiv, hlin_p]
      exact (C_in.bij_fderiv p').comp hlinHalf_bij
    · push Not at hlt
      have hEv : F =ᶠ[𝓝 z] F_col := by
        have hO : IsOpen {w : Euc4 | r_cut + δ < ‖(euc4ToEuc2Prod w).1‖} :=
          isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
        filter_upwards [hO.mem_nhds (show r_cut + δ < ‖(euc4ToEuc2Prod z).1‖ by linarith only [hlt, hδ0])] with w hw
        dsimp only [F]; rw [ite_eq_right (not_lt.mpr hw.le)]
      have hz_u_ne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_ne_zero_iff.mp (by linarith only [hlt, hrcut_pos, hδ0])
      have hbd := hwpol_bounds z (by linarith only [hlt, hδ0]) hz.1 hz.2
      set w_pol := p1bStep3_polarCollarMap η ρ_base sgn (TW (Ψ_sc z))
      have hw1_pos : 0 < ‖w_pol.1‖ := by linarith only [hbd.1, hlt, hrcut_78, hρ_rcut, hrcut_lt, hδ0]
      have hw1_ne : w_pol.1 ≠ 0 := norm_ne_zero_iff.mp hw1_pos.ne'
      have hH_tube : H w_pol ∈ e_g.source ∧ g.chart (H w_pol) ∈ W := by
        refine hTube_mem (H w_pol) ?_ ?_ ?_
        · change r_cut - (1 - r_cut) / 8 ≤ ‖w_pol.1‖
          dsimp [δ] at hlt; linarith only [hbd.1, hlt, hρ_rcut, hrcut_lt]
        · change ‖w_pol.1‖ ≤ 1 + (1 - r_cut) / 8
          have hz1 : ‖(euc4ToEuc2Prod z).1‖ < 1 + (1 - r_cut) / 8 / 2 := hz.1
          linarith only [hbd.2.1, hz1, hρ_rcut, hrcut_lt]
        · change ‖w_pol.2 + uniDual_diagShift s (χ_rad ‖w_pol.1‖)‖ ≤ 3 * ρ_base + 2 * s
          calc ‖w_pol.2 + uniDual_diagShift s (χ_rad ‖w_pol.1‖)‖
              ≤ ‖w_pol.2‖ + ‖uniDual_diagShift s (χ_rad ‖w_pol.1‖)‖ := norm_add_le _ _
            _ ≤ 3 * ρ_base + 2 * s := add_le_add hbd.2.2.2 (uniDual_diagShift_norm_le hs0.le _)
      have hTW_mem : TW (Ψ_sc z) ∈ {q : Euc4 | |(euc4ToEuc2Prod q).2 1| < 3 / 2} := by
        show |(euc4ToEuc2Prod (TW (Ψ_sc z))).2 1| < 3 / 2
        rw [hTW_snd]; dsimp only [Ψ_sc]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have h1 : |(φ_v ‖(euc4ToEuc2Prod z).1‖ • (euc4ToEuc2Prod z).2) 1| ≤
            ‖φ_v ‖(euc4ToEuc2Prod z).1‖ • (euc4ToEuc2Prod z).2‖ :=
          Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (1 : Fin 2)
        have h2 : ‖φ_v ‖(euc4ToEuc2Prod z).1‖ • (euc4ToEuc2Prod z).2‖ < 5 / 4 := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith only [(hφv_mem ‖(euc4ToEuc2Prod z).1‖).1])]
          nlinarith only [hz.2, (hφv_mem ‖(euc4ToEuc2Prod z).1‖).2, norm_nonneg (euc4ToEuc2Prod z).2]
        linarith only [h1, h2]
      have hld_g : LocalDiffeoAt g.chart (H w_pol) :=
        he_eq ▸ he_dif.localDiffeoAt (H w_pol) hH_tube.1
      have hg_cd : ContDiffAt ℝ ∞ g.chart (H w_pol) := hld_g.flat.smoothNear.contDiffAt
      have hg_bij : Function.Bijective (fderiv ℝ g.chart (H w_pol)) := by
        obtain ⟨e_l, he_l⟩ := hld_g.flat.2
        rw [he_l.fderiv]; exact e_l.bijective
      have h1_cd : ContDiffAt ℝ ∞ (TW ∘ Ψ_sc) z := hTW_cd.contDiffAt.comp z (hΨ_cd_at z hz_u_ne).1
      have h1_bij : Function.Bijective (fderiv ℝ (TW ∘ Ψ_sc) z) := by
        rw [fderiv_comp z (hTW_cd.differentiable (by decide) _) ((hΨ_cd_at z hz_u_ne).1.differentiableAt (by simp))]
        exact (hTW_bij (Ψ_sc z)).comp (hΨ_bij z hz_u_ne)
      have h2_cd : ContDiffAt ℝ ∞ (p1bStep3_polarCollarMap η ρ_base sgn ∘ (TW ∘ Ψ_sc)) z :=
        (hpol_cd.contDiffAt (hUpol_o.mem_nhds hTW_mem)).comp z h1_cd
      have h2_bij : Function.Bijective (fderiv ℝ (p1bStep3_polarCollarMap η ρ_base sgn ∘ (TW ∘ Ψ_sc)) z) := by
        rw [fderiv_comp z ((hpol_cd.contDiffAt (hUpol_o.mem_nhds hTW_mem)).differentiableAt (by simp)) (h1_cd.differentiableAt (by simp))]
        exact (hpol_bij _ hTW_mem).comp h1_bij
      have h3_cd : ContDiffAt ℝ ∞ (H ∘ (p1bStep3_polarCollarMap η ρ_base sgn ∘ (TW ∘ Ψ_sc))) z :=
        (hH_cd_at w_pol hw1_ne).1.comp z h2_cd
      have h3_bij : Function.Bijective (fderiv ℝ (H ∘ (p1bStep3_polarCollarMap η ρ_base sgn ∘ (TW ∘ Ψ_sc))) z) := by
        rw [fderiv_comp z ((hH_cd_at w_pol hw1_ne).1.differentiableAt (by simp)) (h2_cd.differentiableAt (by simp))]
        exact (hH_bij w_pol hw1_ne).comp h2_bij
      have h4_cd : ContDiffAt ℝ ∞ (g.chart ∘ (H ∘ (p1bStep3_polarCollarMap η ρ_base sgn ∘ (TW ∘ Ψ_sc)))) z :=
        hg_cd.comp z h3_cd
      have h4_bij : Function.Bijective (fderiv ℝ (g.chart ∘ (H ∘ (p1bStep3_polarCollarMap η ρ_base sgn ∘ (TW ∘ Ψ_sc)))) z) := by
        rw [fderiv_comp z (hg_cd.differentiableAt (by simp)) (h3_cd.differentiableAt (by simp))]
        exact hg_bij.comp h3_bij
      have hFcol_reg := p1bStep3_contMDiff_comp_chart hWo hΦ_cd hΦ_bij h4_cd h4_bij hH_tube.2
      refine ⟨hFcol_reg.1.congr_of_eventuallyEq hEv, fun _ _ => ?_⟩
      have hch : (chartAt Euc4 (F z) ∘ F) =ᶠ[𝓝 z] (chartAt Euc4 (F_col z) ∘ F_col) := by
        filter_upwards [hEv] with w hw; simp only [Function.comp_def, hw, hEv.self_of_nhds]
      rw [hch.fderiv_eq]; exact hFcol_reg.2
  obtain ⟨E_glob, hE_md, hE_ev, hE_eq⟩ :=
    extend_contMDiffOn_standardHandle_to_euc4 hUdom_o hHandle_sub
      (fun z hz => (hF_reg z hz).1.contMDiffWithinAt)
  have hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) (handleToEuc4 p)) := fun p => by
    have hev : (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (F (handleToEuc4 p)) ∘ F) := by
      filter_upwards [hE_ev (handleToEuc4 p) ⟨p, mem_univ _, rfl⟩] with w hw
      simp only [Function.comp_def, hw, hE_eq p]
    rw [hev.fderiv_eq]; exact (hF_reg _ (hHandle_sub ⟨p, mem_univ _, rfl⟩)).2 p rfl
  have hE_bdy : ∀ q : attachingRegion, E_glob (handleToEuc4 q.1) = b.map q := fun q => by
    rw [hE_eq q.1]; dsimp only [F]
    have hq1 : ‖(euc4ToEuc2Prod (handleToEuc4 q.1)).1‖ = 1 := by
      simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp q.2
    rw [ite_eq_right (by rw [hq1]; dsimp [δ]; linarith only [hrcut_lt])]
    have hφ1 : φ_v ‖(euc4ToEuc2Prod (handleToEuc4 q.1)).1‖ = 1 :=
      hφv_one _ (by rw [hq1]; dsimp [r_hi, δ]; linarith only [hrcut_lt])
    have hΨ_id : Ψ_sc (handleToEuc4 q.1) = handleToEuc4 q.1 := by
      dsimp only [Ψ_sc]; rw [hφ1, one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hbd := hwpol_bounds (handleToEuc4 q.1) (by rw [hq1]; exact hrcut_lt.le)
      (by rw [hq1]; linarith only [hδ0]) (by simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [mem_closedBall_zero_iff.mp q.1.2.2])
    have hw1_ge : a₂ ≤ ‖(p1bStep3_polarCollarMap η ρ_base sgn (TW (Ψ_sc (handleToEuc4 q.1)))).1‖ := by
      have : ρ_base < δ := by dsimp [δ]; linarith only [hρ_rcut, hrcut_lt]
      dsimp [a₂, δ] at *; linarith only [hbd.1, hq1, this, hrcut_lt]
    dsimp only [F_col, H]
    rw [hχ_zero _ hw1_ge, uniDual_diagShift_zero le_rfl, add_zero, hΨ_id, ← hb_eq q]
  have hE_disj_K : Disjoint (E_glob '' (handleToEuc4 '' (Set.univ : Set StandardHandle))) K := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩ hK
    rw [hE_eq p] at hK; dsimp only [F] at hK
    split_ifs at hK with h1
    · let p' : StandardHandle :=
        (p.1, ⟨(1 / 2 : ℝ) • p.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith only [mem_closedBall_zero_iff.mp p.2.2])⟩)
      have hEq : F_in (handleToEuc4 p) = C_in.disc.framing p' := by
        rw [← C_in.disc.extMap_eq p']; rfl
      rw [hEq] at hK
      exact Set.disjoint_left.mp C_in.disc.disjoint_K ⟨p', rfl⟩ hK
    · push Not at h1
      have hbd := hwpol_bounds (handleToEuc4 p) (by linarith only [h1, hδ0])
        (by simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [mem_closedBall_zero_iff.mp p.1.2, hδ0])
        (by simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [mem_closedBall_zero_iff.mp p.2.2])
      have hmem := hTube_mem (H (p1bStep3_polarCollarMap η ρ_base sgn (TW (Ψ_sc (handleToEuc4 p)))))
        (by change r_cut - (1 - r_cut) / 8 ≤ _; dsimp [δ] at h1; linarith only [hbd.1, h1, hρ_rcut, hrcut_lt])
        (by change ‖(p1bStep3_polarCollarMap η ρ_base sgn (TW (Ψ_sc (handleToEuc4 p)))).1‖ ≤ 1 + (1 - r_cut) / 8
            have hp1_le : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ≤ 1 := by
              simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
            linarith only [hbd.2.1, hp1_le, hρ_rcut, hrcut_lt])
        (by change ‖_ + uniDual_diagShift s _‖ ≤ _; exact (norm_add_le _ _).trans (add_le_add hbd.2.2.2 (uniDual_diagShift_norm_le hs0.le _)))
      exact Set.disjoint_left.mp hW_K ⟨_, hmem.2, rfl⟩ hK
  let d₀ := cinfFramedDisc_of_bijective_normalExp_manifold b (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) < 2 ^ 2) E_glob hE_md.contMDiffOn hE_bdy hE_disj_K
    (fun p => ⟨chartAt Euc4 (E_glob (handleToEuc4 p)),
      IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _,
      mem_chart_source Euc4 _, hE_bij p⟩)
  let disc_out : CInfFramedDisc b :=
    { framing := d₀.framing
      agrees_boundary := d₀.agrees_boundary
      disjoint_K := d₀.disjoint_K
      locally_injective := d₀.locally_injective
      extMap := E_glob
      contMDiff_extMap := hE_md
      extMap_eq := fun _ => rfl }
  have hΨ_handle (p : StandardHandle) :
      Ψ_sc (handleToEuc4 p) = euc2ProdToEuc4 (p.1.1, φ_v ‖(p.1 : Euc2)‖ • p.2.1) := by
    simp [Ψ_sc, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hOpen_disj : Disjoint (disc_out.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range b.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hb_mem
    have hfr : disc_out.framing p = F (handleToEuc4 p) := by
      rw [← disc_out.extMap_eq p]; exact hE_eq p
    rw [hfr] at hb_mem; dsimp only [F] at hb_mem
    split_ifs at hb_mem with h1
    · let p' : StandardHandle :=
        (p.1, ⟨(1 / 2 : ℝ) • p.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith only [mem_closedBall_zero_iff.mp p.2.2])⟩)
      have hEq : F_in (handleToEuc4 p) = C_in.disc.framing p' := by rw [← C_in.disc.extMap_eq p']; rfl
      rw [hEq] at hb_mem
      exact Set.disjoint_left.mp hCin_disj_b ⟨p', rfl⟩ hb_mem
    · push Not at h1
      have hu_ge : r_cut ≤ ‖(p.1 : Euc2)‖ := by
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1; linarith only [h1, hδ0]
      dsimp only [F_col, H] at hb_mem
      rw [hΨ_handle p] at hb_mem
      exact hCol_open_disj_b p hu_ge (mem_ball_zero_iff.mp hp)
        (χ_rad ‖(p1bStep3_polarCollarMap η ρ_base sgn (TW (euc2ProdToEuc4 (p.1.1, φ_v ‖(p.1 : Euc2)‖ • p.2.1)))).1‖)
        (φ_v ‖(p.1 : Euc2)‖) (hχ_mem _).1 (hχ_mem _).2 (hφv_mem _).1 (hφv_mem _).2 hb_mem
  obtain ⟨C_out, hCout_ext⟩ : ∃ C : SmoothCap4D b, C.disc.extMap = E_glob :=
    ⟨⟨disc_out, hE_bij, hOpen_disj⟩, rfl⟩
  have hCout_fr (p : StandardHandle) : C_out.disc.framing p = F (handleToEuc4 p) := by
    rw [← C_out.disc.extMap_eq p, hCout_ext]; exact hE_eq p
  refine ⟨C_out, ?_, ?_, ?_⟩
  · intro p
    rw [hCout_fr p]; dsimp only [F]
    split_ifs with h1
    · left
      let p' : StandardHandle :=
        (p.1, ⟨(1 / 2 : ℝ) • p.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith only [mem_closedBall_zero_iff.mp p.2.2])⟩)
      exact ⟨p', (C_in.disc.extMap_eq p').symm⟩
    · push Not at h1; right
      have hu_ge : r_cut ≤ ‖(p.1 : Euc2)‖ := by
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1; linarith only [h1, hδ0]
      exact ⟨hu_ge, χ_rad ‖(p1bStep3_polarCollarMap η ρ_base sgn (TW (Ψ_sc (handleToEuc4 p)))).1‖,
        φ_v ‖(p.1 : Euc2)‖, (hχ_mem _).1, (hχ_mem _).2, (hφv_mem _).1, (hφv_mem _).2,
        by dsimp only [F_col, H]; rw [hΨ_handle p]⟩
  · intro p hp_lt
    rw [hCout_fr p]; dsimp only [F]
    split_ifs with h1
    · left
      let p' : StandardHandle :=
        (p.1, ⟨(1 / 2 : ℝ) • p.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith only [mem_closedBall_zero_iff.mp p.2.2])⟩)
      exact ⟨p', mem_ball_zero_iff.mpr hp_lt, (C_in.disc.extMap_eq p').symm⟩
    · push Not at h1; right
      have hu_ge : r_cut ≤ ‖(p.1 : Euc2)‖ := by
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1; linarith only [h1, hδ0]
      exact ⟨hu_ge, χ_rad ‖(p1bStep3_polarCollarMap η ρ_base sgn (TW (Ψ_sc (handleToEuc4 p)))).1‖,
        φ_v ‖(p.1 : Euc2)‖, (hχ_mem _).1, (hχ_mem _).2, (hφv_mem _).1, (hφv_mem _).2,
        by dsimp only [F_col, H]; rw [hΨ_handle p]⟩
  · intro α ρ hα0 hα hρs0 hρ hρ32 p
    let v_nb : Euc2 := WithLp.toLp 2 ![ρ * (p.2 : Euc 2) 0, Real.sin α + ρ * (p.2 : Euc 2) 1]
    let v_rot : Euc2 := (euc4ToEuc2Prod (collarRotMap (-(Real.pi / 2)) (euc2ProdToEuc4 (p.1.1, v_nb)))).2
    have hvrot_le : ‖v_rot‖ ≤ 1 := by
      have hv_norm : ‖(p.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
      dsimp only [v_rot, v_nb, collarRotMap]
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [norm_rotAngle2D]
      have h1 := normalStripBlendMap_maps_closedD2 hα hρs0 hρ32 (u := torusBaseE0) hv_norm
      rwa [normalStripBlendMap_eq_affine (by rw [norm_torusBaseE0]; norm_num)] at h1
    let p_rot : StandardHandle := (p.1, ⟨v_rot, mem_closedBall_zero_iff.mpr hvrot_le⟩)
    have hrot_eq : (C_out.rotNegPiDivTwo.subCap hα hρs0 hρ32).disc.framing p = C_out.disc.framing p_rot := rfl
    rw [hrot_eq, hCout_fr p_rot]
    dsimp only [F]
    split_ifs with h1
    · left
      let p' : StandardHandle :=
        (p_rot.1, ⟨(1 / 2 : ℝ) • p_rot.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith only [mem_closedBall_zero_iff.mp p_rot.2.2])⟩)
      exact ⟨p', (C_in.disc.extMap_eq p').symm⟩
    · push Not at h1; right
      have hu_ge : r_cut ≤ ‖(p.1 : Euc2)‖ := by
        simp only [p_rot, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1; linarith only [h1, hδ0]
      have hu_78 : 7 / 8 ≤ ‖(p.1 : Euc2)‖ := le_trans hrcut_78 hu_ge
      set z_arg := TW (Ψ_sc (handleToEuc4 p_rot))
      have hz2_eq : (euc4ToEuc2Prod z_arg).2 =
          φ_v ‖(p.1 : Euc2)‖ • (euc4ToEuc2Prod (collarRotMap (-(Real.pi / 2))
            (euc2ProdToEuc4 (p.1.1, WithLp.toLp 2 ![ρ * p.2.1 0, Real.sin α + ρ * p.2.1 1])))).2 := by
        dsimp only [z_arg]; rw [hTW_snd, hΨ_handle p_rot, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hcone := rb_scaledRotCone (η := η) hρ0 hsgn hα0 hα hρs0 hρ
        (by linarith only [(hφv_mem ‖(p.1 : Euc2)‖).1]) (hφv_mem ‖(p.1 : Euc2)‖).2
        hu_78 (mem_closedBall_zero_iff.mp p.2.2) hz2_eq
      set w_pol := p1bStep3_polarCollarMap η ρ_base sgn z_arg
      have hbd := hwpol_bounds (handleToEuc4 p_rot) (by linarith only [h1, hδ0])
        (by simp only [p_rot, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [mem_closedBall_zero_iff.mp p.1.2, hδ0])
        (by simp only [p_rot, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [mem_closedBall_zero_iff.mp p_rot.2.2])
      have hw2_ne : w_pol.2 + uniDual_diagShift s (χ_rad ‖w_pol.1‖) ≠ 0 :=
        uniDual_diagShift_add_ne_zero hs0 (hcone.2.trans (by linarith only [hρ_s])) (ne_of_gt hcone.1)
      have hw2_norm : ‖w_pol.2 + uniDual_diagShift s (χ_rad ‖w_pol.1‖)‖ ≤ 2 * ρ_base + 2 * s := by
        have hpol_norm : ‖w_pol.2‖ ≤ 2 * ρ_base := by
          have hz_n : ‖(euc4ToEuc2Prod z_arg).2‖ ≤ 1 := by
            dsimp only [z_arg]; rw [hTW_snd, hΨ_handle p_rot, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
              Real.norm_of_nonneg (by linarith only [(hφv_mem ‖(p.1 : Euc2)‖).1])]
            nlinarith only [(hφv_mem ‖(p.1 : Euc2)‖).2, mem_closedBall_zero_iff.mp p_rot.2.2, norm_nonneg p_rot.2.1]
          exact fplus_polarCollarMap_snd_norm_le hρ0 hsgn hz_n
        exact (norm_add_le _ _).trans (add_le_add hpol_norm (uniDual_diagShift_norm_le hs0.le _))
      refine ⟨H w_pol, ?_, ?_, hw2_norm, hw2_ne, rfl⟩
      · change r_cut - (1 - r_cut) / 8 ≤ ‖w_pol.1‖
        dsimp [δ] at h1; linarith only [hbd.1, h1, hρ_rcut, hrcut_lt]
      · change ‖w_pol.1‖ < 1
        exact hbd.2.2.1 (by simpa [p_rot, handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)

end DiagShiftCollarGlue

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.routeB_smoothCap_shiftIm
#print axioms Poincare4DModern.Core.routeB_stage6_surface_outerContract_spec
#print axioms Poincare4DModern.Core.routeB_glue_diagShift_collar_cap
