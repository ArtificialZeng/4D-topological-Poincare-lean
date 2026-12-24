import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Stage0Prep4D
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Germ-Preserving Normal Compression (`OAI_SwarmP1BDirect_Step3_DualPre_01_NormalCompress4D`)

Provides unconditional normal-fiber compression of smooth caps and `SwarmLevel4OutletDisk`s
into ANY open neighborhood `V ⊇ range core` (with NO hypothesis on `range b.map`!):
- **`p1bStep3_cap_compressNormal_into_open`**: via an explicit odd `C^∞` integral diffeomorphism
  `g(x) = ∫_0^x d(t) dt` equal to `id` on `|x| ≤ a / 2`, compresses normal fibers inside `V`,
  preserving `core`, `discCoreMap4D`, `range` monotonicity, `openInt` monotonicity, and the exact
  `extMap` germ on `𝓝ˢ attachingCircle`.
- **`p1bStep3_outletDisk_compressNormal_into_open`**: lifts the compression to
  `SwarmLevel4OutletDisk`, preserving `dp_open`, `transverse`, `no_triple`, `balanced`, and `collar`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open scoped Manifold ContDiff Topology Real
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section NormalCompression

/-- Smooth positive derivative profile: `1` on `|t| ≤ a / 2`, `a / 4` on `|t| ≥ a`,
and in `[a / 4, 1]` everywhere for `a ≤ 1`. -/
private def p1bStep3_compDeriv (a t : ℝ) : ℝ :=
  let s := Real.smoothTransition ((t ^ 2 - (a / 2) ^ 2) / (a ^ 2 - (a / 2) ^ 2))
  (1 - s) + s * (a / 4)

private lemma p1bStep3_compDeriv_contDiff (a : ℝ) : ContDiff ℝ ∞ (p1bStep3_compDeriv a) := by
  unfold p1bStep3_compDeriv
  have hs : ContDiff ℝ ∞ (fun t : ℝ =>
      Real.smoothTransition ((t ^ 2 - (a / 2) ^ 2) / (a ^ 2 - (a / 2) ^ 2))) :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_id.pow 2).sub contDiff_const).div_const _)
  exact (contDiff_const.sub hs).add (hs.mul contDiff_const)

private lemma p1bStep3_compDeriv_even (a t : ℝ) :
    p1bStep3_compDeriv a (-t) = p1bStep3_compDeriv a t := by
  simp [p1bStep3_compDeriv]

private lemma p1bStep3_compDeriv_bounds {a : ℝ} (ha1 : a ≤ 1) (t : ℝ) :
    a / 4 ≤ p1bStep3_compDeriv a t ∧ p1bStep3_compDeriv a t ≤ 1 := by
  unfold p1bStep3_compDeriv
  set s := Real.smoothTransition ((t ^ 2 - (a / 2) ^ 2) / (a ^ 2 - (a / 2) ^ 2))
  have hs0 : 0 ≤ s := Real.smoothTransition.nonneg _
  have hs1 : s ≤ 1 := Real.smoothTransition.le_one _
  constructor <;> nlinarith

private lemma p1bStep3_compDeriv_eq_one {a t : ℝ} (ha0 : 0 < a) (ht : |t| ≤ a / 2) :
    p1bStep3_compDeriv a t = 1 := by
  unfold p1bStep3_compDeriv
  have hden : 0 < a ^ 2 - (a / 2) ^ 2 := by nlinarith
  have hnum : t ^ 2 - (a / 2) ^ 2 ≤ 0 := by
    have h1 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    nlinarith [abs_nonneg t]
  have hs : Real.smoothTransition ((t ^ 2 - (a / 2) ^ 2) / (a ^ 2 - (a / 2) ^ 2)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le)
  simp [hs]

private lemma p1bStep3_compDeriv_eq_low {a t : ℝ} (ha0 : 0 < a) (ht : a ≤ |t|) :
    p1bStep3_compDeriv a t = a / 4 := by
  unfold p1bStep3_compDeriv
  have hden : 0 < a ^ 2 - (a / 2) ^ 2 := by nlinarith
  have hge : 1 ≤ (t ^ 2 - (a / 2) ^ 2) / (a ^ 2 - (a / 2) ^ 2) := by
    rw [one_le_div hden]
    have h1 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    nlinarith [abs_nonneg t]
  have hs : Real.smoothTransition ((t ^ 2 - (a / 2) ^ 2) / (a ^ 2 - (a / 2) ^ 2)) = 1 :=
    Real.smoothTransition.one_of_one_le hge
  simp [hs]

/-- Odd smooth compression map `g(x) = ∫_0^x compDeriv a t dt`. -/
private def p1bStep3_comp1D (a x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, p1bStep3_compDeriv a t

private lemma p1bStep3_comp1D_hasDerivAt (a x : ℝ) :
    HasDerivAt (p1bStep3_comp1D a) (p1bStep3_compDeriv a x) x := by
  have hc : Continuous (p1bStep3_compDeriv a) := (p1bStep3_compDeriv_contDiff a).continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 x) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private lemma p1bStep3_comp1D_contDiff (a : ℝ) : ContDiff ℝ ∞ (p1bStep3_comp1D a) := by
  rw [contDiff_infty]
  intro n
  cases n with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (p1bStep3_comp1D_hasDerivAt a x).continuousAt)
  | succ k =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun x => (p1bStep3_comp1D_hasDerivAt a x).differentiableAt, ?_⟩
    have hdeq : deriv (p1bStep3_comp1D a) = p1bStep3_compDeriv a :=
      funext fun x => (p1bStep3_comp1D_hasDerivAt a x).deriv
    rw [hdeq]
    refine ⟨fun h => ?_, contDiff_infty.mp (p1bStep3_compDeriv_contDiff a) k⟩
    exact absurd h (by simp)

private lemma p1bStep3_comp1D_strictMono {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    StrictMono (p1bStep3_comp1D a) := by
  refine strictMono_of_deriv_pos fun x => ?_
  rw [(p1bStep3_comp1D_hasDerivAt a x).deriv]
  linarith [(p1bStep3_compDeriv_bounds ha1 x).1]

private lemma p1bStep3_comp1D_neg (a x : ℝ) :
    p1bStep3_comp1D a (-x) = -p1bStep3_comp1D a x := by
  unfold p1bStep3_comp1D
  have h := intervalIntegral.integral_comp_neg (fun t => p1bStep3_compDeriv a t)
    (a := (0 : ℝ)) (b := x)
  simp only [neg_zero, p1bStep3_compDeriv_even] at h
  rw [intervalIntegral.integral_symm 0 (-x)] at h
  linarith

private lemma p1bStep3_comp1D_eq_self {a x : ℝ} (ha0 : 0 < a) (hx : |x| ≤ a / 2) :
    p1bStep3_comp1D a x = x := by
  unfold p1bStep3_comp1D
  have hcon : EqOn (p1bStep3_compDeriv a) (fun _ => (1 : ℝ)) (uIcc (0 : ℝ) x) := by
    intro t ht
    refine p1bStep3_compDeriv_eq_one ha0 ?_
    rcases le_total 0 x with h0 | h0
    · rw [uIcc_of_le h0] at ht
      rw [abs_of_nonneg ht.1]
      exact ht.2.trans ((le_abs_self x).trans hx)
    · rw [uIcc_of_ge h0] at ht
      rw [abs_of_nonpos ht.2]
      have hx' : -x ≤ a / 2 := (neg_le_abs x).trans hx
      linarith [ht.1]
  rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, mul_one]

private lemma p1bStep3_comp1D_abs_le {a x : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hx : |x| ≤ 1) :
    |p1bStep3_comp1D a x| ≤ 5 * a / 4 := by
  have hc : Continuous (p1bStep3_compDeriv a) := (p1bStep3_compDeriv_contDiff a).continuous
  have hnonneg : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      0 ≤ p1bStep3_comp1D a y ∧ p1bStep3_comp1D a y ≤ 5 * a / 4 := by
    intro y hy0 hy1
    have hge0 : 0 ≤ p1bStep3_comp1D a y := by
      have hm := (p1bStep3_comp1D_strictMono ha0 ha1).monotone hy0
      simpa [p1bStep3_comp1D] using hm
    refine ⟨hge0, ?_⟩
    by_cases hya : y ≤ a
    · have hle : p1bStep3_comp1D a y ≤ ∫ _ in (0 : ℝ)..y, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hy0 (hc.intervalIntegrable 0 y)
          intervalIntegrable_const (fun t _ => (p1bStep3_compDeriv_bounds ha1 t).2)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hle
      linarith
    · push Not at hya
      have hsplit : p1bStep3_comp1D a y =
          (∫ t in (0 : ℝ)..a, p1bStep3_compDeriv a t) +
          (∫ t in a..y, p1bStep3_compDeriv a t) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a y)).symm
      have h1 : (∫ t in (0 : ℝ)..a, p1bStep3_compDeriv a t) ≤ ∫ _ in (0 : ℝ)..a, (1 : ℝ) :=
        intervalIntegral.integral_mono_on ha0.le (hc.intervalIntegrable 0 a)
          intervalIntegrable_const (fun t _ => (p1bStep3_compDeriv_bounds ha1 t).2)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at h1
      have h2 : (∫ t in a..y, p1bStep3_compDeriv a t) = ∫ _ in a..y, (a / 4 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hya.le] at ht
        exact p1bStep3_compDeriv_eq_low ha0 (by rw [abs_of_nonneg (ha0.le.trans ht.1)]; exact ht.1)
      rw [h2, intervalIntegral.integral_const, smul_eq_mul] at hsplit
      nlinarith
  rcases le_total 0 x with h0 | h0
  · have hb := hnonneg x h0 ((abs_of_nonneg h0) ▸ hx)
    rw [abs_of_nonneg hb.1]; exact hb.2
  · have hb := hnonneg (-x) (by linarith) (by rwa [abs_of_nonpos h0] at hx)
    rw [← neg_neg x, p1bStep3_comp1D_neg, abs_neg, abs_of_nonneg hb.1]; exact hb.2

/-- 4D diagonal normal-fiber compression `ψ4 a (u₀, u₁, v₀, v₁) = (u₀, u₁, g(v₀), g(v₁))`. -/
private def p1bStep3_comp4D (a : ℝ) (z : Euc4) : Euc4 :=
  mkEuc4 (z 0) (z 1) (p1bStep3_comp1D a (z 2)) (p1bStep3_comp1D a (z 3))

private def p1bStep3_proj4 (i : Fin 4) : Euc4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp (EuclideanSpace.equiv (Fin 4) ℝ).toContinuousLinearMap

private lemma p1bStep3_proj4_apply (i : Fin 4) (z : Euc4) : p1bStep3_proj4 i z = z i := rfl

private def p1bStep3_proj2 (i : Fin 2) : Euc2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private lemma p1bStep3_comp4D_contDiff (a : ℝ) : ContDiff ℝ ∞ (p1bStep3_comp4D a) := by
  have hg := p1bStep3_comp1D_contDiff a
  change ContDiff ℝ ∞ (fun z : Euc4 =>
    (EuclideanSpace.equiv (Fin 4) ℝ).symm ![z 0, z 1, p1bStep3_comp1D a (z 2), p1bStep3_comp1D a (z 3)])
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (p1bStep3_proj4 0).contDiff
  · exact (p1bStep3_proj4 1).contDiff
  · exact hg.comp (p1bStep3_proj4 2).contDiff
  · exact hg.comp (p1bStep3_proj4 3).contDiff

private lemma p1bStep3_comp4D_bij_fderiv {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (z : Euc4) :
    Function.Bijective (fderiv ℝ (p1bStep3_comp4D a) z) := by
  have hd : DifferentiableAt ℝ (p1bStep3_comp4D a) z :=
    (p1bStep3_comp4D_contDiff a).differentiable (by decide) z
  have hcoord : ∀ (i : Fin 4) (w : Euc4),
      fderiv ℝ (p1bStep3_comp4D a) z w i =
        fderiv ℝ (fun x : Euc4 => p1bStep3_comp4D a x i) z w := by
    intro i w
    have hcomp := (p1bStep3_proj4 i).hasFDerivAt.comp z hd.hasFDerivAt
    exact congrArg (fun L : Euc4 →L[ℝ] ℝ => L w) hcomp.fderiv.symm
  have hfd2 : fderiv ℝ (fun x : Euc4 => p1bStep3_comp1D a (x 2)) z =
      p1bStep3_compDeriv a (z 2) • p1bStep3_proj4 2 := by
    have hc := (p1bStep3_comp1D_hasDerivAt a (z 2)).hasFDerivAt.comp z
      (p1bStep3_proj4 2).hasFDerivAt
    change fderiv ℝ (p1bStep3_comp1D a ∘ p1bStep3_proj4 2) z = _
    rw [hc.fderiv]
    ext w; simp [p1bStep3_proj4_apply, mul_comm]
  have hfd3 : fderiv ℝ (fun x : Euc4 => p1bStep3_comp1D a (x 3)) z =
      p1bStep3_compDeriv a (z 3) • p1bStep3_proj4 3 := by
    have hc := (p1bStep3_comp1D_hasDerivAt a (z 3)).hasFDerivAt.comp z
      (p1bStep3_proj4 3).hasFDerivAt
    change fderiv ℝ (p1bStep3_comp1D a ∘ p1bStep3_proj4 3) z = _
    rw [hc.fderiv]
    ext w; simp [p1bStep3_proj4_apply, mul_comm]
  have hinj : Function.Injective (fderiv ℝ (p1bStep3_comp4D a) z).toLinearMap := by
    intro w₁ w₂ heq
    have hzero : fderiv ℝ (p1bStep3_comp4D a) z (w₁ - w₂) = 0 := by
      rw [map_sub, sub_eq_zero]; exact heq
    set w := w₁ - w₂
    have hw0 : ∀ i : Fin 4, fderiv ℝ (p1bStep3_comp4D a) z w i = 0 := fun i => by
      rw [hzero]; rfl
    have hw_eq : w = 0 := by
      ext i; fin_cases i
      · have h := hw0 0; rw [hcoord 0 w] at h
        have he : (fun x : Euc4 => p1bStep3_comp4D a x 0) = p1bStep3_proj4 0 := by
          funext x; simp [p1bStep3_comp4D, mkEuc4, p1bStep3_proj4_apply]
        rw [he] at h; simpa [p1bStep3_proj4_apply] using h
      · have h := hw0 1; rw [hcoord 1 w] at h
        have he : (fun x : Euc4 => p1bStep3_comp4D a x 1) = p1bStep3_proj4 1 := by
          funext x; simp [p1bStep3_comp4D, mkEuc4, p1bStep3_proj4_apply]
        rw [he] at h; simpa [p1bStep3_proj4_apply] using h
      · have h := hw0 2; rw [hcoord 2 w] at h
        have he : (fun x : Euc4 => p1bStep3_comp4D a x 2) = fun x => p1bStep3_comp1D a (x 2) := by
          funext x; simp [p1bStep3_comp4D, mkEuc4]
        rw [he, hfd2] at h
        have hpos : p1bStep3_compDeriv a (z 2) ≠ 0 := by
          linarith [(p1bStep3_compDeriv_bounds ha1 (z 2)).1]
        exact (mul_eq_zero.mp (by simpa [p1bStep3_proj4_apply] using h)).resolve_left hpos
      · have h := hw0 3; rw [hcoord 3 w] at h
        have he : (fun x : Euc4 => p1bStep3_comp4D a x 3) = fun x => p1bStep3_comp1D a (x 3) := by
          funext x; simp [p1bStep3_comp4D, mkEuc4]
        rw [he, hfd3] at h
        have hpos : p1bStep3_compDeriv a (z 3) ≠ 0 := by
          linarith [(p1bStep3_compDeriv_bounds ha1 (z 3)).1]
        exact (mul_eq_zero.mp (by simpa [p1bStep3_proj4_apply] using h)).resolve_left hpos
    exact sub_eq_zero.mp hw_eq
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **Unconditional Germ-Preserving Normal Compression (`p1bStep3_cap_compressNormal_into_open`)**:
Given ANY `C : SmoothCap4D b_orig` and ANY open `V ⊆ M` containing `range C.disc.core`
(NO assumption on `range b_orig.map`!), constructs `b'` and `C' : SmoothCap4D b'` with:
- `range C'.disc.framing ⊆ V ∩ range C.disc.framing`,
- `C'.openInt ⊆ C.openInt`,
- identical `discCoreMap4D` and `core`,
- identical `extMap` germ on `𝓝ˢ attachingCircle`. -/
theorem p1bStep3_cap_compressNormal_into_open
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b_orig : FramedDiskBoundary M K} (C : SmoothCap4D b_orig)
    {V : Set M} (hVo : IsOpen V) (hV : Set.range C.disc.core ⊆ V) :
    ∃ (b' : FramedDiskBoundary M K) (C' : SmoothCap4D b'),
      Set.range C'.disc.framing ⊆ V ∧
      Set.range C'.disc.framing ⊆ Set.range C.disc.framing ∧
      C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      Set.range b'.map ⊆ Set.range b_orig.map ∧
      discCoreMap4D C'.disc = discCoreMap4D C.disc ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  let A : Set Euc4 := euc2ProdToEuc4 '' (ClosedD2 ×ˢ {(0 : Euc2)})
  have hAc : IsCompact A :=
    ((isCompact_closedBall _ _).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hAV : A ⊆ C.disc.extMap ⁻¹' V := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hv0 : v = 0 := hv; subst hv0
    exact hV ⟨⟨u, hu⟩, (C.disc.extMap_eq (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm⟩
  obtain ⟨η, hη0, hηA⟩ := hAc.exists_thickening_subset_open
    (hVo.preimage C.disc.contMDiff_extMap.continuous) hAV
  let ρ : ℝ := min 1 (η / 2)
  have hρ0 : 0 < ρ := lt_min zero_lt_one (by positivity)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρη : ρ < η := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let a : ℝ := ρ / 2
  have ha0 : 0 < a := by dsimp only [a]; positivity
  have ha1 : a ≤ 1 := by dsimp only [a]; linarith
  have hcoord_le : ∀ (v : ClosedD2) (i : Fin 2), |v.1 i| ≤ 1 := fun v i => by
    have h := PiLp.norm_apply_le v.1 i
    rw [Real.norm_eq_abs] at h
    exact h.trans (mem_closedBall_zero_iff.mp v.2)
  have hnorm_v (v : ClosedD2) :
      ‖mkEuc2 (p1bStep3_comp1D a (v.1 0)) (p1bStep3_comp1D a (v.1 1))‖ ≤ ρ := by
    have hb0 := p1bStep3_comp1D_abs_le ha0 ha1 (hcoord_le v 0)
    have hb1 := p1bStep3_comp1D_abs_le ha0 ha1 (hcoord_le v 1)
    have hsq : ‖mkEuc2 (p1bStep3_comp1D a (v.1 0)) (p1bStep3_comp1D a (v.1 1))‖ ^ 2 =
        (p1bStep3_comp1D a (v.1 0)) ^ 2 + (p1bStep3_comp1D a (v.1 1)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [mkEuc2]
    have s0 : (p1bStep3_comp1D a (v.1 0)) ^ 2 ≤ (5 * a / 4) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (p1bStep3_comp1D a (v.1 0))]
    have s1 : (p1bStep3_comp1D a (v.1 1)) ^ 2 ≤ (5 * a / 4) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (p1bStep3_comp1D a (v.1 1))]
    dsimp only [a] at s0 s1
    nlinarith [norm_nonneg (mkEuc2 (p1bStep3_comp1D a (v.1 0)) (p1bStep3_comp1D a (v.1 1)))]
  let vMap (v : ClosedD2) : ClosedD2 :=
    ⟨mkEuc2 (p1bStep3_comp1D a (v.1 0)) (p1bStep3_comp1D a (v.1 1)),
      mem_closedBall_zero_iff.mpr ((hnorm_v v).trans hρ1)⟩
  have hvMap_cont : Continuous vMap := by
    refine Continuous.subtype_mk ?_ _
    have hg := (p1bStep3_comp1D_contDiff a).continuous
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact hg.comp ((p1bStep3_proj2 0).continuous.comp continuous_subtype_val)
    · exact hg.comp ((p1bStep3_proj2 1).continuous.comp continuous_subtype_val)
  have hvMap_inj : Function.Injective vMap := by
    intro v₁ v₂ h
    have hinj := (p1bStep3_comp1D_strictMono ha0 ha1).injective
    have hv := congrArg Subtype.val h
    apply Subtype.ext; ext i; fin_cases i
    · exact hinj (by simpa [vMap, mkEuc2] using congrFun (congrArg WithLp.ofLp hv) 0)
    · exact hinj (by simpa [vMap, mkEuc2] using congrFun (congrArg WithLp.ofLp hv) 1)
  have hvMap_zero :
      vMap ⟨0, mem_closedBall_self zero_le_one⟩ = ⟨0, mem_closedBall_self zero_le_one⟩ := by
    apply Subtype.ext; ext i; fin_cases i <;>
      simp [vMap, mkEuc2, p1bStep3_comp1D_eq_self ha0 (show |(0 : ℝ)| ≤ a / 2 by simp; linarith)]
  let hMap : StandardHandle → StandardHandle := fun p => (p.1, vMap p.2)
  have hhMap_eq (p : StandardHandle) : p1bStep3_comp4D a (handleToEuc4 p) = handleToEuc4 (hMap p) := by
    ext i; fin_cases i <;>
      simp [p1bStep3_comp4D, handleToEuc4, euc2ProdToEuc4, hMap, vMap, mkEuc4, mkEuc2]
  have hhMap_cont : Continuous hMap := continuous_fst.prodMk (hvMap_cont.comp continuous_snd)
  have hhMap_inj : Function.Injective hMap := fun p₁ p₂ h =>
    Prod.ext (by simpa [hMap] using congrArg Prod.fst h)
      (hvMap_inj (by simpa [hMap] using congrArg Prod.snd h))
  let attMap : attachingRegion → attachingRegion := fun q => ⟨hMap q.1, q.2⟩
  have hatt_cont : Continuous attMap := (hhMap_cont.comp continuous_subtype_val).subtype_mk _
  have hatt_inj : Function.Injective attMap := fun q₁ q₂ h =>
    Subtype.ext (hhMap_inj (congrArg Subtype.val h))
  let b' : FramedDiskBoundary M K := {
    map := b_orig.map ∘ attMap
    isEmbedding := ((b_orig.isEmbedding.continuous.comp hatt_cont).isClosedEmbedding
      (b_orig.isEmbedding.injective.comp hatt_inj)).isEmbedding
    disjoint_obstacle := b_orig.disjoint_obstacle.mono_left (range_comp_subset_range attMap b_orig.map)
  }
  let ext' : Euc4 → M := C.disc.extMap ∘ p1bStep3_comp4D a
  have hext'_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ext' :=
    C.disc.contMDiff_extMap.comp (p1bStep3_comp4D_contDiff a).contMDiff
  let f' : CInfFramedDisc b' := {
    framing := ⟨C.disc.framing ∘ hMap, C.disc.framing.continuous.comp hhMap_cont⟩
    agrees_boundary := fun q => C.disc.agrees_boundary (attMap q)
    disjoint_K := C.disc.disjoint_K.mono_left (range_comp_subset_range hMap C.disc.framing)
    locally_injective := fun p => by
      obtain ⟨U, hU_nhds, hU_inj⟩ := C.disc.locally_injective (hMap p)
      exact ⟨hMap ⁻¹' U, hhMap_cont.continuousAt.preimage_mem_nhds hU_nhds,
        fun p₁ hp₁ p₂ hp₂ heq => hhMap_inj (hU_inj hp₁ hp₂ heq)⟩
    extMap := ext'
    contMDiff_extMap := hext'_cd
    extMap_eq := fun p => by
      change C.disc.extMap (p1bStep3_comp4D a (handleToEuc4 p)) = C.disc.framing (hMap p)
      rw [hhMap_eq p, C.disc.extMap_eq (hMap p)]
  }
  let C' : SmoothCap4D b' := {
    disc := f'
    bij_fderiv := fun p => by
      have hcomp_eq : chartAt Euc4 (ext' (handleToEuc4 p)) ∘ ext' =
          (chartAt Euc4 (C.disc.extMap (handleToEuc4 (hMap p))) ∘ C.disc.extMap) ∘
            p1bStep3_comp4D a := by
        funext z; simp [ext', hhMap_eq p]
      rw [hcomp_eq]
      have hd1 : DifferentiableAt ℝ
          (chartAt Euc4 (C.disc.extMap (handleToEuc4 (hMap p))) ∘ C.disc.extMap)
          (p1bStep3_comp4D a (handleToEuc4 p)) := by
        rw [hhMap_eq p]
        have hmd := (C.disc.contMDiff_extMap (handleToEuc4 (hMap p))).mdifferentiableAt (by simp)
        have hdw : DifferentiableWithinAt ℝ
            (chartAt Euc4 (C.disc.extMap (handleToEuc4 (hMap p))) ∘ C.disc.extMap)
            univ (handleToEuc4 (hMap p)) := by
          simpa [DifferentiableWithinAtProp, Function.comp_def] using hmd.2
        exact hdw.differentiableAt Filter.univ_mem
      have hd2 : DifferentiableAt ℝ (p1bStep3_comp4D a) (handleToEuc4 p) :=
        (p1bStep3_comp4D_contDiff a).differentiable (by decide) _
      rw [fderiv_comp _ hd1 hd2, hhMap_eq p]
      exact (C.bij_fderiv (hMap p)).comp (p1bStep3_comp4D_bij_fderiv ha0 ha1 (handleToEuc4 p))
    open_disj_bdy := C.open_disj_bdy.mono
      (by rintro _ ⟨p, hp, rfl⟩; exact ⟨hMap p, hp, rfl⟩)
      (range_comp_subset_range attMap b_orig.map)
  }
  refine ⟨b', C', ?_, range_comp_subset_range hMap C.disc.framing,
    by rintro _ ⟨p, hp, rfl⟩; exact ⟨hMap p, hp, rfl⟩,
    range_comp_subset_range attMap b_orig.map, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    change C.disc.framing (hMap p) ∈ V
    rw [← C.disc.extMap_eq (hMap p)]
    refine hηA (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
      ⟨(p.1.1, 0), ⟨p.1.2, rfl⟩, rfl⟩, ?_⟩)
    rw [dist_eq_norm]
    have hdiff : handleToEuc4 (hMap p) - euc2ProdToEuc4 (p.1.1, 0) =
        mkEuc4 0 0 ((vMap p.2).1 0) ((vMap p.2).1 1) := by
      ext i; fin_cases i <;> simp [handleToEuc4, hMap, euc2ProdToEuc4, mkEuc4]
    have hnorm : ‖handleToEuc4 (hMap p) - euc2ProdToEuc4 (p.1.1, 0)‖ = ‖(vMap p.2).1‖ := by
      rw [hdiff]
      have hsq1 : ‖mkEuc4 0 0 ((vMap p.2).1 0) ((vMap p.2).1 1)‖ ^ 2 =
          ((vMap p.2).1 0) ^ 2 + ((vMap p.2).1 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [mkEuc4]
      have hsq2 : ‖(vMap p.2).1‖ ^ 2 = ((vMap p.2).1 0) ^ 2 + ((vMap p.2).1 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
      nlinarith [norm_nonneg (mkEuc4 0 0 ((vMap p.2).1 0) ((vMap p.2).1 1)), norm_nonneg (vMap p.2).1]
    rw [hnorm]; exact lt_of_le_of_lt (hnorm_v p.2) hρη
  · funext u
    change C.disc.extMap (p1bStep3_comp4D a (euc2ProdToEuc4 (u, 0))) =
      C.disc.extMap (euc2ProdToEuc4 (u, 0))
    congr 1; ext i; fin_cases i <;>
      simp [p1bStep3_comp4D, euc2ProdToEuc4, mkEuc4,
        p1bStep3_comp1D_eq_self ha0 (show |(0 : ℝ)| ≤ a / 2 by simp; linarith)]
  · intro u
    change C.disc.framing (hMap (u, ⟨0, mem_closedBall_self zero_le_one⟩)) =
      C.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    simp [hMap, hvMap_zero]
  · let O : Set complexTwoSpace := {w : complexTwoSpace |
      |(complexToEuc2CLE_A8 w.2) 0| < a / 2 ∧ |(complexToEuc2CLE_A8 w.2) 1| < a / 2}
    have hO_open : IsOpen O :=
      (isOpen_lt ((p1bStep3_proj2 0).continuous.comp
          (complexToEuc2CLE_A8.continuous.comp continuous_snd)).abs continuous_const).inter
        (isOpen_lt ((p1bStep3_proj2 1).continuous.comp
          (complexToEuc2CLE_A8.continuous.comp continuous_snd)).abs continuous_const)
    have hO_sub : attachingCircle ⊆ O := fun w hw => by
      have hw2 : w.2 = 0 := (attachingCircle_iff.mp hw).2
      simp [O, hw2, half_pos ha0]
    refine Filter.eventually_iff_exists_mem.mpr ⟨O, hO_open.mem_nhdsSet.mpr hO_sub, fun w hw => ?_⟩
    change C.disc.extMap (p1bStep3_comp4D a (complexTwoToEuc4CLE_A8 w)) =
      C.disc.extMap (complexTwoToEuc4CLE_A8 w)
    congr 1; ext i; fin_cases i
    · simp [p1bStep3_comp4D, mkEuc4]
    · simp [p1bStep3_comp4D, mkEuc4]
    · simp only [p1bStep3_comp4D, mkEuc4, complexTwoToEuc4CLE_A8_apply, euc2ProdToEuc4]
      exact p1bStep3_comp1D_eq_self ha0 (by simpa using hw.1.le)
    · simp only [p1bStep3_comp4D, mkEuc4, complexTwoToEuc4CLE_A8_apply, euc2ProdToEuc4]
      exact p1bStep3_comp1D_eq_self ha0 (by simpa using hw.2.le)

/-- **Unconditional Outlet-Disk Normal Compression (`p1bStep3_outletDisk_compressNormal_into_open`)**:
Compresses any `SwarmLevel4OutletDisk` into ANY open `V ⊇ range core`, preserving `core`,
`discCoreMap4D`, `collar`, `balanced`, `transverse`, `no_triple`, and `dp_open`. -/
theorem p1bStep3_outletDisk_compressNormal_into_open
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {orient : SmoothOrientation4D M} {K : Set M} {g : FramedCircle} {ψ : complexTwoSpace → M}
    {D_o : ambientSelfMap} {U_mod : Set complexTwoSpace}
    (D : SwarmLevel4OutletDisk orient K g ψ D_o U_mod)
    {V : Set M} (hVo : IsOpen V) (hV : Set.range D.disc.disc.core ⊆ V) :
    ∃ D' : SwarmLevel4OutletDisk orient K g ψ D_o U_mod,
      Set.range D'.disc.disc.framing ⊆ V ∧
      Set.range D'.disc.disc.framing ⊆ Set.range D.disc.disc.framing ∧
      D'.disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        D.disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      discCoreMap4D D'.disc.disc = discCoreMap4D D.disc.disc ∧
      (∀ u : ClosedD2, D'.disc.disc.core u = D.disc.disc.core u) := by
  obtain ⟨b', C', hVsub, hRsub, hOsub, _, hcm, hcore, hgerm⟩ :=
    p1bStep3_cap_compressNormal_into_open D.disc hVo hV
  have hbal : discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient D.disc.disc := by
    have h1 : (fun x : Euc2 => C'.disc.extMap (euc2ProdToEuc4 (x, 0))) =
        (fun x : Euc2 => D.disc.disc.extMap (euc2ProdToEuc4 (x, 0))) := hcm
    unfold discSelfInterSignSum selfInterSignSum4D
    dsimp only; rw [h1]
  exact ⟨{
    b := b'
    disc := C'
    dp_open := by simpa [hcm] using D.dp_open
    transverse := by simpa [hcm] using D.transverse
    no_triple := by simpa [hcm] using D.no_triple
    balanced := hbal.trans D.balanced
    collar := D.collar.trans hgerm.symm
    D_diffeo := D.D_diffeo
    D_germ := D.D_germ
    model_open := D.model_open
    model_disk := D.model_disk
  }, hVsub, hRsub, hOsub, hcm, hcore⟩

end NormalCompression

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_cap_compressNormal_into_open
#print axioms Poincare4DModern.Core.p1bStep3_outletDisk_compressNormal_into_open
