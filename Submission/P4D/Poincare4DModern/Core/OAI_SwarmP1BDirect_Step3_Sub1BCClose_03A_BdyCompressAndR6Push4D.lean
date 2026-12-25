import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_PushDownSeam4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_01_GenPosAndHopHelpers4D
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Boundary Normal Compression & Boundary-Excluding Stage-6 Push-Off
(`OAI_SwarmP1BDirect_Step3_Sub1BCClose_03A_BdyCompressAndR6Push4D`)

Provides the two exact geometric primitives needed by the `C → C₂` Push-Off + Push-Down Driver
(`Step3_Sub1BCClose_03B`):
1. **`p1bStep3_outletDisk_compressNormal_bdy_into_open`**:
   Given ANY `SwarmLevel4OutletDisk` `D` and ANY open `O_bdy ⊆ M` containing the core boundary circle
   `D.disc.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ = 1}`, normal-compresses `D` so that
   `range D'.b.map ⊆ O_bdy` while preserving `core`, `discCoreMap4D`, `collar`, `balanced`,
   `dp_open`, `transverse`, and `no_triple` identically!
2. **`p1bStep3_pushOff_childFramedSurface_to_parent_sdiff`**:
   Exact boundary-excluding upgrade of `p1bStep2_pushOff_childFramedSurface_to_parent` operating on
   `S_child := Φ_emb '' child.image \ B_excl` (handles BOTH distinct Stage-6 surfaces AND the same-`r₆`
   Case B where `C`'s own attaching circle `B_excl = ∂C` sits on a sibling handle `p_t ≠ p_s` of
   `child = r₆.surface`!).
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Boundary-Targeted Normal Compression (`range b'.map ⊆ O_bdy`) -/

section BdyNormalCompression

private def p1bStep3_bdyCompDeriv (a t : ℝ) : ℝ :=
  let s := Real.smoothTransition ((t ^ 2 - (a / 2) ^ 2) / (a ^ 2 - (a / 2) ^ 2))
  (1 - s) + s * (a / 4)

private lemma p1bStep3_bdyCompDeriv_contDiff (a : ℝ) : ContDiff ℝ ∞ (p1bStep3_bdyCompDeriv a) := by
  unfold p1bStep3_bdyCompDeriv
  have hs : ContDiff ℝ ∞ (fun t : ℝ =>
      Real.smoothTransition ((t ^ 2 - (a / 2) ^ 2) / (a ^ 2 - (a / 2) ^ 2))) :=
    Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)
  exact (contDiff_const.sub hs).add (hs.mul contDiff_const)

private lemma p1bStep3_bdyCompDeriv_even (a t : ℝ) :
    p1bStep3_bdyCompDeriv a (-t) = p1bStep3_bdyCompDeriv a t := by
  simp [p1bStep3_bdyCompDeriv]

private lemma p1bStep3_bdyCompDeriv_bounds {a : ℝ} (ha1 : a ≤ 1) (t : ℝ) :
    a / 4 ≤ p1bStep3_bdyCompDeriv a t ∧ p1bStep3_bdyCompDeriv a t ≤ 1 := by
  unfold p1bStep3_bdyCompDeriv
  set s := Real.smoothTransition ((t ^ 2 - (a / 2) ^ 2) / (a ^ 2 - (a / 2) ^ 2))
  have hs0 : 0 ≤ s := Real.smoothTransition.nonneg _
  have hs1 : s ≤ 1 := Real.smoothTransition.le_one _
  constructor <;> nlinarith

private lemma p1bStep3_bdyCompDeriv_eq_one {a t : ℝ} (ha0 : 0 < a) (ht : |t| ≤ a / 2) :
    p1bStep3_bdyCompDeriv a t = 1 := by
  unfold p1bStep3_bdyCompDeriv
  have hden : 0 < a ^ 2 - (a / 2) ^ 2 := by nlinarith
  have hnum : t ^ 2 - (a / 2) ^ 2 ≤ 0 := by
    have h1 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    nlinarith [abs_nonneg t]
  have hs : Real.smoothTransition ((t ^ 2 - (a / 2) ^ 2) / (a ^ 2 - (a / 2) ^ 2)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le)
  simp [hs]

private lemma p1bStep3_bdyCompDeriv_eq_low {a t : ℝ} (ha0 : 0 < a) (ht : a ≤ |t|) :
    p1bStep3_bdyCompDeriv a t = a / 4 := by
  unfold p1bStep3_bdyCompDeriv
  have hden : 0 < a ^ 2 - (a / 2) ^ 2 := by nlinarith
  have hge : 1 ≤ (t ^ 2 - (a / 2) ^ 2) / (a ^ 2 - (a / 2) ^ 2) := by
    rw [one_le_div hden]
    have h1 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    nlinarith [abs_nonneg t]
  have hs : Real.smoothTransition ((t ^ 2 - (a / 2) ^ 2) / (a ^ 2 - (a / 2) ^ 2)) = 1 :=
    Real.smoothTransition.one_of_one_le hge
  simp [hs]

private def p1bStep3_bdyComp1D (a x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, p1bStep3_bdyCompDeriv a t

private lemma p1bStep3_bdyComp1D_hasDerivAt (a x : ℝ) :
    HasDerivAt (p1bStep3_bdyComp1D a) (p1bStep3_bdyCompDeriv a x) x := by
  have hc : Continuous (p1bStep3_bdyCompDeriv a) := (p1bStep3_bdyCompDeriv_contDiff a).continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 x) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private lemma p1bStep3_bdyComp1D_contDiff (a : ℝ) : ContDiff ℝ ∞ (p1bStep3_bdyComp1D a) := by
  rw [contDiff_infty]
  intro n
  cases n with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (p1bStep3_bdyComp1D_hasDerivAt a x).continuousAt)
  | succ k =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun x => (p1bStep3_bdyComp1D_hasDerivAt a x).differentiableAt, ?_⟩
    have hdeq : deriv (p1bStep3_bdyComp1D a) = p1bStep3_bdyCompDeriv a :=
      funext fun x => (p1bStep3_bdyComp1D_hasDerivAt a x).deriv
    rw [hdeq]
    exact ⟨fun h => absurd h (by simp), contDiff_infty.mp (p1bStep3_bdyCompDeriv_contDiff a) k⟩

private lemma p1bStep3_bdyComp1D_strictMono {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    StrictMono (p1bStep3_bdyComp1D a) := by
  refine strictMono_of_deriv_pos fun x => ?_
  rw [(p1bStep3_bdyComp1D_hasDerivAt a x).deriv]
  linarith [(p1bStep3_bdyCompDeriv_bounds ha1 x).1]

private lemma p1bStep3_bdyComp1D_neg (a x : ℝ) :
    p1bStep3_bdyComp1D a (-x) = -p1bStep3_bdyComp1D a x := by
  unfold p1bStep3_bdyComp1D
  have h := intervalIntegral.integral_comp_neg (fun t => p1bStep3_bdyCompDeriv a t)
    (a := (0 : ℝ)) (b := x)
  simp only [neg_zero, p1bStep3_bdyCompDeriv_even] at h
  rw [intervalIntegral.integral_symm 0 (-x)] at h
  linarith

private lemma p1bStep3_bdyComp1D_eq_self {a x : ℝ} (ha0 : 0 < a) (hx : |x| ≤ a / 2) :
    p1bStep3_bdyComp1D a x = x := by
  unfold p1bStep3_bdyComp1D
  have hcon : EqOn (p1bStep3_bdyCompDeriv a) (fun _ => (1 : ℝ)) (uIcc (0 : ℝ) x) := by
    intro t ht
    refine p1bStep3_bdyCompDeriv_eq_one ha0 ?_
    rcases le_total 0 x with h0 | h0
    · rw [uIcc_of_le h0] at ht
      rw [abs_of_nonneg ht.1]; exact ht.2.trans ((le_abs_self x).trans hx)
    · rw [uIcc_of_ge h0] at ht
      rw [abs_of_nonpos ht.2]; have hx' : -x ≤ a / 2 := (neg_le_abs x).trans hx; linarith [ht.1]
  rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]

private lemma p1bStep3_bdyComp1D_abs_le {a x : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hx : |x| ≤ 1) :
    |p1bStep3_bdyComp1D a x| ≤ 5 * a / 4 := by
  have hc : Continuous (p1bStep3_bdyCompDeriv a) := (p1bStep3_bdyCompDeriv_contDiff a).continuous
  have hnonneg : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      0 ≤ p1bStep3_bdyComp1D a y ∧ p1bStep3_bdyComp1D a y ≤ 5 * a / 4 := by
    intro y hy0 hy1
    have hge0 : 0 ≤ p1bStep3_bdyComp1D a y := by
      have hm := (p1bStep3_bdyComp1D_strictMono ha0 ha1).monotone hy0
      simpa [p1bStep3_bdyComp1D] using hm
    refine ⟨hge0, ?_⟩
    by_cases hya : y ≤ a
    · have hle : p1bStep3_bdyComp1D a y ≤ ∫ _ in (0 : ℝ)..y, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hy0 (hc.intervalIntegrable 0 y)
          intervalIntegrable_const (fun t _ => (p1bStep3_bdyCompDeriv_bounds ha1 t).2)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hle; linarith
    · push Not at hya
      have hsplit : p1bStep3_bdyComp1D a y =
          (∫ t in (0 : ℝ)..a, p1bStep3_bdyCompDeriv a t) +
          (∫ t in a..y, p1bStep3_bdyCompDeriv a t) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a y)).symm
      have h1 : (∫ t in (0 : ℝ)..a, p1bStep3_bdyCompDeriv a t) ≤ ∫ _ in (0 : ℝ)..a, (1 : ℝ) :=
        intervalIntegral.integral_mono_on ha0.le (hc.intervalIntegrable 0 a)
          intervalIntegrable_const (fun t _ => (p1bStep3_bdyCompDeriv_bounds ha1 t).2)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at h1
      have h2 : (∫ t in a..y, p1bStep3_bdyCompDeriv a t) = ∫ _ in a..y, (a / 4 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hya.le] at ht
        exact p1bStep3_bdyCompDeriv_eq_low ha0 (by rw [abs_of_nonneg (ha0.le.trans ht.1)]; exact ht.1)
      rw [h2, intervalIntegral.integral_const, smul_eq_mul] at hsplit; nlinarith
  rcases le_total 0 x with h0 | h0
  · have hb := hnonneg x h0 ((abs_of_nonneg h0) ▸ hx)
    rw [abs_of_nonneg hb.1]; exact hb.2
  · have hb := hnonneg (-x) (by linarith) (by rwa [abs_of_nonpos h0] at hx)
    rw [← neg_neg x, p1bStep3_bdyComp1D_neg, abs_neg, abs_of_nonneg hb.1]; exact hb.2

private def p1bStep3_bdyComp4D (a : ℝ) (z : Euc4) : Euc4 :=
  mkEuc4 (z 0) (z 1) (p1bStep3_bdyComp1D a (z 2)) (p1bStep3_bdyComp1D a (z 3))

private def p1bStep3_bdyProj4 (i : Fin 4) : Euc4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp (EuclideanSpace.equiv (Fin 4) ℝ).toContinuousLinearMap

private def p1bStep3_bdyProj2 (i : Fin 2) : Euc2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private lemma p1bStep3_bdyComp4D_contDiff (a : ℝ) : ContDiff ℝ ∞ (p1bStep3_bdyComp4D a) := by
  have hg := p1bStep3_bdyComp1D_contDiff a
  change ContDiff ℝ ∞ (fun z : Euc4 =>
    (EuclideanSpace.equiv (Fin 4) ℝ).symm ![z 0, z 1, p1bStep3_bdyComp1D a (z 2), p1bStep3_bdyComp1D a (z 3)])
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (p1bStep3_bdyProj4 0).contDiff
  · exact (p1bStep3_bdyProj4 1).contDiff
  · exact hg.comp (p1bStep3_bdyProj4 2).contDiff
  · exact hg.comp (p1bStep3_bdyProj4 3).contDiff

private lemma p1bStep3_bdyComp4D_bij_fderiv {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (z : Euc4) :
    Function.Bijective (fderiv ℝ (p1bStep3_bdyComp4D a) z) := by
  have hd : DifferentiableAt ℝ (p1bStep3_bdyComp4D a) z :=
    (p1bStep3_bdyComp4D_contDiff a).differentiable (by decide) z
  have hcoord : ∀ (i : Fin 4) (w : Euc4),
      fderiv ℝ (p1bStep3_bdyComp4D a) z w i =
        fderiv ℝ (fun x : Euc4 => p1bStep3_bdyComp4D a x i) z w := fun i w =>
    congrArg (fun L : Euc4 →L[ℝ] ℝ => L w) ((p1bStep3_bdyProj4 i).hasFDerivAt.comp z hd.hasFDerivAt).fderiv.symm
  have hfd2 : fderiv ℝ (fun x : Euc4 => p1bStep3_bdyComp1D a (x 2)) z =
      p1bStep3_bdyCompDeriv a (z 2) • p1bStep3_bdyProj4 2 := by
    have hc := (p1bStep3_bdyComp1D_hasDerivAt a (z 2)).hasFDerivAt.comp z (p1bStep3_bdyProj4 2).hasFDerivAt
    change fderiv ℝ (p1bStep3_bdyComp1D a ∘ p1bStep3_bdyProj4 2) z = _
    rw [hc.fderiv]; ext w; simp [p1bStep3_bdyProj4, mul_comm]
  have hfd3 : fderiv ℝ (fun x : Euc4 => p1bStep3_bdyComp1D a (x 3)) z =
      p1bStep3_bdyCompDeriv a (z 3) • p1bStep3_bdyProj4 3 := by
    have hc := (p1bStep3_bdyComp1D_hasDerivAt a (z 3)).hasFDerivAt.comp z (p1bStep3_bdyProj4 3).hasFDerivAt
    change fderiv ℝ (p1bStep3_bdyComp1D a ∘ p1bStep3_bdyProj4 3) z = _
    rw [hc.fderiv]; ext w; simp [p1bStep3_bdyProj4, mul_comm]
  have hinj : Function.Injective (fderiv ℝ (p1bStep3_bdyComp4D a) z).toLinearMap := by
    intro w₁ w₂ heq
    have hzero : fderiv ℝ (p1bStep3_bdyComp4D a) z (w₁ - w₂) = 0 := by rw [map_sub, sub_eq_zero]; exact heq
    set w := w₁ - w₂
    have hw0 : ∀ i : Fin 4, fderiv ℝ (p1bStep3_bdyComp4D a) z w i = 0 := fun i => by rw [hzero]; rfl
    have hw_eq : w = 0 := by
      ext i; fin_cases i
      · have h := hw0 0; rw [hcoord 0 w] at h
        have he : (fun x : Euc4 => p1bStep3_bdyComp4D a x 0) = p1bStep3_bdyProj4 0 := by
          funext x; simp [p1bStep3_bdyComp4D, mkEuc4, p1bStep3_bdyProj4]
        rw [he] at h; simpa [p1bStep3_bdyProj4] using h
      · have h := hw0 1; rw [hcoord 1 w] at h
        have he : (fun x : Euc4 => p1bStep3_bdyComp4D a x 1) = p1bStep3_bdyProj4 1 := by
          funext x; simp [p1bStep3_bdyComp4D, mkEuc4, p1bStep3_bdyProj4]
        rw [he] at h; simpa [p1bStep3_bdyProj4] using h
      · have h := hw0 2; rw [hcoord 2 w] at h
        have he : (fun x : Euc4 => p1bStep3_bdyComp4D a x 2) = fun x => p1bStep3_bdyComp1D a (x 2) := by
          funext x; simp [p1bStep3_bdyComp4D, mkEuc4]
        rw [he, hfd2] at h
        have hpos : p1bStep3_bdyCompDeriv a (z 2) ≠ 0 := by linarith [(p1bStep3_bdyCompDeriv_bounds ha1 (z 2)).1]
        exact (mul_eq_zero.mp (by simpa [p1bStep3_bdyProj4] using h)).resolve_left hpos
      · have h := hw0 3; rw [hcoord 3 w] at h
        have he : (fun x : Euc4 => p1bStep3_bdyComp4D a x 3) = fun x => p1bStep3_bdyComp1D a (x 3) := by
          funext x; simp [p1bStep3_bdyComp4D, mkEuc4]
        rw [he, hfd3] at h
        have hpos : p1bStep3_bdyCompDeriv a (z 3) ≠ 0 := by linarith [(p1bStep3_bdyCompDeriv_bounds ha1 (z 3)).1]
        exact (mul_eq_zero.mp (by simpa [p1bStep3_bdyProj4] using h)).resolve_left hpos
    exact sub_eq_zero.mp hw_eq
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **Boundary-Targeted Normal Compression for `SmoothCap4D`**:
Given ANY `C : SmoothCap4D b_orig` and ANY open `O_bdy ⊆ M` containing the core boundary circle
`C.disc.core '' {u | ‖u‖ = 1}`, returns `(b', C')` with `range b'.map ⊆ O_bdy`,
identical `discCoreMap4D`, identical `core`, and identical `extMap` germ on `𝓝ˢ attachingCircle`! -/
theorem p1bStep3_cap_compressNormal_bdy_into_open
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b_orig : FramedDiskBoundary M K} (C : SmoothCap4D b_orig)
    {O_bdy : Set M} (hOo : IsOpen O_bdy)
    (hO_sub : C.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ = 1} ⊆ O_bdy) :
    ∃ (b' : FramedDiskBoundary M K) (C' : SmoothCap4D b'),
      Set.range b'.map ⊆ O_bdy ∧
      Set.range C'.disc.framing ⊆ Set.range C.disc.framing ∧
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
  let A_bdy : Set Euc4 := euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)})
  have hAc : IsCompact A_bdy :=
    ((isCompact_sphere (0 : Euc2) 1).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hAO : A_bdy ⊆ C.disc.extMap ⁻¹' O_bdy := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hv0 : v = 0 := hv; subst hv0
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    let u_cl : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩
    have hEq : C.disc.extMap (euc2ProdToEuc4 (u, 0)) = C.disc.core u_cl :=
      C.disc.extMap_eq (u_cl, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [mem_preimage, hEq]
    exact hO_sub ⟨u_cl, hu1, rfl⟩
  obtain ⟨η, hη0, hηA⟩ := hAc.exists_thickening_subset_open
    (hOo.preimage C.disc.contMDiff_extMap.continuous) hAO
  let ρ : ℝ := min 1 (η / 2)
  have hρ0 : 0 < ρ := lt_min zero_lt_one (by positivity)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρη : ρ < η := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let a : ℝ := ρ / 2
  have ha0 : 0 < a := by dsimp only [a]; positivity
  have ha1 : a ≤ 1 := by dsimp only [a]; linarith
  have hcoord_le : ∀ (v : ClosedD2) (i : Fin 2), |v.1 i| ≤ 1 := fun v i => by
    have h := PiLp.norm_apply_le v.1 i; rw [Real.norm_eq_abs] at h
    exact h.trans (mem_closedBall_zero_iff.mp v.2)
  have hnorm_v (v : ClosedD2) :
      ‖mkEuc2 (p1bStep3_bdyComp1D a (v.1 0)) (p1bStep3_bdyComp1D a (v.1 1))‖ ≤ ρ := by
    have hb0 := p1bStep3_bdyComp1D_abs_le ha0 ha1 (hcoord_le v 0)
    have hb1 := p1bStep3_bdyComp1D_abs_le ha0 ha1 (hcoord_le v 1)
    have hsq : ‖mkEuc2 (p1bStep3_bdyComp1D a (v.1 0)) (p1bStep3_bdyComp1D a (v.1 1))‖ ^ 2 =
        (p1bStep3_bdyComp1D a (v.1 0)) ^ 2 + (p1bStep3_bdyComp1D a (v.1 1)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [mkEuc2]
    have s0 : (p1bStep3_bdyComp1D a (v.1 0)) ^ 2 ≤ (5 * a / 4) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (p1bStep3_bdyComp1D a (v.1 0))]
    have s1 : (p1bStep3_bdyComp1D a (v.1 1)) ^ 2 ≤ (5 * a / 4) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (p1bStep3_bdyComp1D a (v.1 1))]
    dsimp only [a] at s0 s1
    nlinarith [norm_nonneg (mkEuc2 (p1bStep3_bdyComp1D a (v.1 0)) (p1bStep3_bdyComp1D a (v.1 1)))]
  let vMap (v : ClosedD2) : ClosedD2 :=
    ⟨mkEuc2 (p1bStep3_bdyComp1D a (v.1 0)) (p1bStep3_bdyComp1D a (v.1 1)),
      mem_closedBall_zero_iff.mpr ((hnorm_v v).trans hρ1)⟩
  have hvMap_cont : Continuous vMap := by
    refine Continuous.subtype_mk ?_ _
    have hg := (p1bStep3_bdyComp1D_contDiff a).continuous
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact hg.comp ((p1bStep3_bdyProj2 0).continuous.comp continuous_subtype_val)
    · exact hg.comp ((p1bStep3_bdyProj2 1).continuous.comp continuous_subtype_val)
  have hvMap_inj : Function.Injective vMap := by
    intro v₁ v₂ h
    have hinj := (p1bStep3_bdyComp1D_strictMono ha0 ha1).injective
    have hv := congrArg Subtype.val h
    apply Subtype.ext; ext i; fin_cases i
    · exact hinj (by simpa [vMap, mkEuc2] using congrFun (congrArg WithLp.ofLp hv) 0)
    · exact hinj (by simpa [vMap, mkEuc2] using congrFun (congrArg WithLp.ofLp hv) 1)
  have hvMap_zero :
      vMap ⟨0, mem_closedBall_self zero_le_one⟩ = ⟨0, mem_closedBall_self zero_le_one⟩ := by
    apply Subtype.ext; ext i; fin_cases i <;>
      simp [vMap, mkEuc2, p1bStep3_bdyComp1D_eq_self ha0 (show |(0 : ℝ)| ≤ a / 2 by simp; linarith)]
  let hMap : StandardHandle → StandardHandle := fun p => (p.1, vMap p.2)
  have hhMap_eq (p : StandardHandle) : p1bStep3_bdyComp4D a (handleToEuc4 p) = handleToEuc4 (hMap p) := by
    ext i; fin_cases i <;>
      simp [p1bStep3_bdyComp4D, handleToEuc4, euc2ProdToEuc4, hMap, vMap, mkEuc4, mkEuc2]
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
  let ext' : Euc4 → M := C.disc.extMap ∘ p1bStep3_bdyComp4D a
  have hext'_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ext' :=
    C.disc.contMDiff_extMap.comp (p1bStep3_bdyComp4D_contDiff a).contMDiff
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
      change C.disc.extMap (p1bStep3_bdyComp4D a (handleToEuc4 p)) = C.disc.framing (hMap p)
      rw [hhMap_eq p, C.disc.extMap_eq (hMap p)]
  }
  let C' : SmoothCap4D b' := {
    disc := f'
    bij_fderiv := fun p => by
      have hcomp_eq : chartAt Euc4 (ext' (handleToEuc4 p)) ∘ ext' =
          (chartAt Euc4 (C.disc.extMap (handleToEuc4 (hMap p))) ∘ C.disc.extMap) ∘
            p1bStep3_bdyComp4D a := by funext z; simp [ext', hhMap_eq p]
      rw [hcomp_eq]
      have hd1 : DifferentiableAt ℝ
          (chartAt Euc4 (C.disc.extMap (handleToEuc4 (hMap p))) ∘ C.disc.extMap)
          (p1bStep3_bdyComp4D a (handleToEuc4 p)) := by
        rw [hhMap_eq p]
        have hmd := (C.disc.contMDiff_extMap (handleToEuc4 (hMap p))).mdifferentiableAt (by simp)
        have hdw : DifferentiableWithinAt ℝ
            (chartAt Euc4 (C.disc.extMap (handleToEuc4 (hMap p))) ∘ C.disc.extMap)
            univ (handleToEuc4 (hMap p)) := by
          simpa [DifferentiableWithinAtProp, Function.comp_def] using hmd.2
        exact hdw.differentiableAt Filter.univ_mem
      have hd2 : DifferentiableAt ℝ (p1bStep3_bdyComp4D a) (handleToEuc4 p) :=
        (p1bStep3_bdyComp4D_contDiff a).differentiable (by decide) _
      rw [fderiv_comp _ hd1 hd2, hhMap_eq p]
      exact (C.bij_fderiv (hMap p)).comp (p1bStep3_bdyComp4D_bij_fderiv ha0 ha1 (handleToEuc4 p))
    open_disj_bdy := C.open_disj_bdy.mono
      (by rintro _ ⟨p, hp, rfl⟩; exact ⟨hMap p, hp, rfl⟩)
      (range_comp_subset_range attMap b_orig.map)
  }
  refine ⟨b', C', ?_, range_comp_subset_range hMap C.disc.framing,
    range_comp_subset_range attMap b_orig.map, ?_, ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    change b_orig.map (attMap q) ∈ O_bdy
    rw [← C.disc.agrees_boundary (attMap q)]
    change C.disc.framing (hMap q.1) ∈ O_bdy
    rw [← C.disc.extMap_eq (hMap q.1)]
    refine hηA (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (q.1.1.1, 0),
      ⟨(q.1.1.1, 0), ⟨q.2, rfl⟩, rfl⟩, ?_⟩)
    rw [dist_eq_norm]
    have hdiff : handleToEuc4 (hMap q.1) - euc2ProdToEuc4 (q.1.1.1, 0) =
        mkEuc4 0 0 ((vMap q.1.2).1 0) ((vMap q.1.2).1 1) := by
      ext i; fin_cases i <;> simp [handleToEuc4, hMap, euc2ProdToEuc4, mkEuc4]
    have hnorm : ‖handleToEuc4 (hMap q.1) - euc2ProdToEuc4 (q.1.1.1, 0)‖ = ‖(vMap q.1.2).1‖ := by
      rw [hdiff]
      have hsq1 : ‖mkEuc4 0 0 ((vMap q.1.2).1 0) ((vMap q.1.2).1 1)‖ ^ 2 =
          ((vMap q.1.2).1 0) ^ 2 + ((vMap q.1.2).1 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [mkEuc4]
      have hsq2 : ‖(vMap q.1.2).1‖ ^ 2 = ((vMap q.1.2).1 0) ^ 2 + ((vMap q.1.2).1 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
      nlinarith [norm_nonneg (mkEuc4 0 0 ((vMap q.1.2).1 0) ((vMap q.1.2).1 1)), norm_nonneg (vMap q.1.2).1]
    rw [hnorm]; exact lt_of_le_of_lt (hnorm_v q.1.2) hρη
  · funext u
    change C.disc.extMap (p1bStep3_bdyComp4D a (euc2ProdToEuc4 (u, 0))) =
      C.disc.extMap (euc2ProdToEuc4 (u, 0))
    congr 1; ext i; fin_cases i <;>
      simp [p1bStep3_bdyComp4D, euc2ProdToEuc4, mkEuc4,
        p1bStep3_bdyComp1D_eq_self ha0 (show |(0 : ℝ)| ≤ a / 2 by simp; linarith)]
  · intro u
    change C.disc.framing (hMap (u, ⟨0, mem_closedBall_self zero_le_one⟩)) =
      C.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    simp [hMap, hvMap_zero]
  · let O : Set complexTwoSpace := {w : complexTwoSpace |
      |(complexToEuc2CLE_A8 w.2) 0| < a / 2 ∧ |(complexToEuc2CLE_A8 w.2) 1| < a / 2}
    have hO_open : IsOpen O :=
      (isOpen_lt ((p1bStep3_bdyProj2 0).continuous.comp
          (complexToEuc2CLE_A8.continuous.comp continuous_snd)).abs continuous_const).inter
        (isOpen_lt ((p1bStep3_bdyProj2 1).continuous.comp
          (complexToEuc2CLE_A8.continuous.comp continuous_snd)).abs continuous_const)
    have hO_sub' : attachingCircle ⊆ O := fun w hw => by
      have hw2 : w.2 = 0 := (attachingCircle_iff.mp hw).2
      simp [O, hw2, half_pos ha0]
    refine Filter.eventually_iff_exists_mem.mpr ⟨O, hO_open.mem_nhdsSet.mpr hO_sub', fun w hw => ?_⟩
    change C.disc.extMap (p1bStep3_bdyComp4D a (complexTwoToEuc4CLE_A8 w)) =
      C.disc.extMap (complexTwoToEuc4CLE_A8 w)
    congr 1; ext i; fin_cases i
    · simp [p1bStep3_bdyComp4D, mkEuc4]
    · simp [p1bStep3_bdyComp4D, mkEuc4]
    · simp only [p1bStep3_bdyComp4D, mkEuc4, complexTwoToEuc4CLE_A8_apply, euc2ProdToEuc4]
      exact p1bStep3_bdyComp1D_eq_self ha0 (by simpa using hw.1.le)
    · simp only [p1bStep3_bdyComp4D, mkEuc4, complexTwoToEuc4CLE_A8_apply, euc2ProdToEuc4]
      exact p1bStep3_bdyComp1D_eq_self ha0 (by simpa using hw.2.le)

/-- **Boundary-Targeted Normal Compression for `SwarmLevel4OutletDisk`**:
Compresses `D.b` into ANY open `O_bdy ⊇ D.disc.disc.core '' {u | ‖u‖ = 1}`, preserving
`core`, `discCoreMap4D`, `collar`, `balanced`, `dp_open`, `transverse`, and `no_triple`! -/
theorem p1bStep3_outletDisk_compressNormal_bdy_into_open
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {orient : SmoothOrientation4D M} {K : Set M} {g : FramedCircle} {ψ : complexTwoSpace → M}
    {D_o : ambientSelfMap} {U_mod : Set complexTwoSpace}
    (D : SwarmLevel4OutletDisk orient K g ψ D_o U_mod)
    {O_bdy : Set M} (hOo : IsOpen O_bdy)
    (hO_sub : D.disc.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ = 1} ⊆ O_bdy) :
    ∃ D' : SwarmLevel4OutletDisk orient K g ψ D_o U_mod,
      Set.range D'.b.map ⊆ O_bdy ∧
      Set.range D'.disc.disc.framing ⊆ Set.range D.disc.disc.framing ∧
      discCoreMap4D D'.disc.disc = discCoreMap4D D.disc.disc ∧
      (∀ u : ClosedD2, D'.disc.disc.core u = D.disc.disc.core u) := by
  obtain ⟨b', C', hOb, hRsub, _, hcm, hcore, hgerm⟩ :=
    p1bStep3_cap_compressNormal_bdy_into_open D.disc hOo hO_sub
  have hbal : discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient D.disc.disc := by
    have h1 : (fun x : Euc2 => C'.disc.extMap (euc2ProdToEuc4 (x, 0))) =
        (fun x : Euc2 => D.disc.disc.extMap (euc2ProdToEuc4 (x, 0))) := hcm
    unfold discSelfInterSignSum selfInterSignSum4D
    dsimp only; rw [h1]
  exact ⟨{
    b := b', disc := C',
    dp_open := by simpa [hcm] using D.dp_open,
    transverse := by simpa [hcm] using D.transverse,
    no_triple := by simpa [hcm] using D.no_triple,
    balanced := hbal.trans D.balanced,
    collar := D.collar.trans hgerm.symm,
    D_diffeo := D.D_diffeo, D_germ := D.D_germ,
    model_open := D.model_open, model_disk := D.model_disk
  }, hOb, hRsub, hcm, hcore⟩

end BdyNormalCompression

/-! ## Section 2 — Boundary-Excluding `child → parent` Single-Crossing Push-Off (`r₆ → r₅` Case A + B) -/

section BoundaryExcludingPushOff

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Plane-to-plane slide in `ball 0 t_rim` with target `S_tgt := Φ_emb '' S.image \ B_excl`. -/
lemma p1bStep3_slide_plane_to_plane_in_ball_sdiff
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hImg_sub : S.image ⊆ W_amb)
    {t_rim : ℝ} (ht_pos : 0 < t_rim) (ht_le : t_rim ≤ 1)
    (hSites_rim : ∀ p ∈ S.sites.sites, ∀ z ∈ p.doubleDisk, ‖z‖ < t_rim)
    {z₀ z₁ : ℂ} (hz₀_ball : z₀ ∈ ball (0 : ℂ) t_rim) (hz₁_ball : z₁ ∈ ball (0 : ℂ) t_rim)
    (hz₀_rem : z₀ ∈ S.sites.remainingPlane (closedDisk (3 / 4)))
    (hz₁_rem : z₁ ∈ S.sites.remainingPlane (closedDisk (3 / 4)))
    {B_excl Ω_room Z_prot O_bdy X_forbid : Set M}
    (hB_disj_pl : Disjoint B_excl
      (Φ_emb '' (S.parametrization '' (S.sites.planeInclusion ''
        (ball (0 : ℂ) t_rim ∩ S.sites.remainingPlane (closedDisk (3 / 4)))))))
    (hΩ_open : IsOpen Ω_room) (hImg_Ω : Φ_emb '' S.image ⊆ Ω_room)
    (hO_open : IsOpen O_bdy) (hO_bdy : range b.map ⊆ O_bdy)
    (hO_Z : O_bdy ⊆ Z_prot) (hK_Z : K_obs ⊆ Z_prot)
    (hX_fin : X_forbid.Finite)
    (hZ_disj_pl : Disjoint (closure Z_prot)
      (Φ_emb '' (S.parametrization '' (S.sites.planeInclusion ''
        (ball (0 : ℂ) t_rim ∩ S.sites.remainingPlane (closedDisk (3 / 4)))))))
    (hp_mem : Φ_emb (S.parametrization (S.sites.planeInclusion z₀)) ∈ range C.disc.core ∩ (Φ_emb '' S.image \ B_excl))
    (hOther_X : (range C.disc.core ∩ (Φ_emb '' S.image \ B_excl)) \
      {Φ_emb (S.parametrization (S.sites.planeInclusion z₀))} ⊆ X_forbid)
    (hp_nX : Φ_emb (S.parametrization (S.sites.planeInclusion z₀)) ∉ X_forbid)
    (hq_nX : Φ_emb (S.parametrization (S.sites.planeInclusion z₁)) ∉ X_forbid)
    (h_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v)
    (h_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w) :
    let p_pt := Φ_emb (S.parametrization (S.sites.planeInclusion z₀))
    let q_pt := Φ_emb (S.parametrization (S.sites.planeInclusion z₁))
    ∃ (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b) (O_X : Set M),
      IsOpen O_X ∧ X_forbid ⊆ O_X ∧
      (∀ x ∉ Ω_room, Φ x = x) ∧
      (∀ x ∈ Z_prot, Φ x = x) ∧
      (∀ x ∈ O_X, Φ x = x) ∧
      Φ p_pt = q_pt ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ Ω_room ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      range C'.disc.core ∩ (Φ_emb '' S.image \ B_excl) =
        ((range C.disc.core ∩ (Φ_emb '' S.image \ B_excl)) \ {p_pt}) ∪ {q_pt} ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      (∀ u₀ ∈ ClosedD2, discCoreMap4D C.disc u₀ = p_pt →
        p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C'.disc) u₀ (S.sites.planeInclusion z₁) =
          p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C.disc) u₀ (S.sites.planeInclusion z₀)) := by
  intro p_pt q_pt
  have hrem_sub_src : S.sites.remainingPlane (closedDisk (3 / 4)) ⊆ S.sites.planeChartSource := fun z hz => by
    rw [HandleSites.planeChartSource, S.sites.remainingPlane_iff]
    intro p hp hmem
    exact S.sites.remainingPlane_iff.mp hz p hp (closedDisk_mem.mpr ((closedDisk_mem.mp hmem).trans (by norm_num)))
  by_cases hEqz : z₀ = z₁
  · subst hEqz
    refine ⟨SmoothDiffeo4D.refl M, C, univ, isOpen_univ, subset_univ _,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, by simp [SmoothDiffeo4D.refl], subset_union_left,
      by simp [SmoothDiffeo4D.refl], fun _ => rfl, ?_, h_dp_open, h_tr, h_no_triple, rfl, EventuallyEq.rfl, fun _ _ _ => rfl⟩
    ext y; simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
    exact ⟨fun hy => by by_cases h : y = p_pt <;> [exact Or.inr h; exact Or.inl ⟨hy, h⟩],
      by rintro (⟨hy, _⟩ | rfl); exact hy; exact hp_mem⟩
  let U_pl_C : Set ℂ := ball (0 : ℂ) t_rim ∩ S.sites.remainingPlane (closedDisk (3 / 4))
  let ψ_pl : ℂ → M := fun z => Φ_emb (S.parametrization (S.sites.planeInclusion z))
  have hψ_inj : InjOn ψ_pl U_pl_C := fun a ha b hb heq => by
    have ha_surf : S.sites.planeInclusion a ∈ S.sites.surface :=
      (S.sites.planeInclusion_mem_surface_iff (hrem_sub_src ha.2)).mpr
        (mem_closedUnitDisk_iff.mpr ((mem_ball_zero_iff.mp ha.1).le.trans ht_le))
    have hb_surf : S.sites.planeInclusion b ∈ S.sites.surface :=
      (S.sites.planeInclusion_mem_surface_iff (hrem_sub_src hb.2)).mpr
        (mem_closedUnitDisk_iff.mpr ((mem_ball_zero_iff.mp hb.1).le.trans ht_le))
    have h1 := hΦ_inj (hImg_sub (mem_image_of_mem _ ha_surf)) (hImg_sub (mem_image_of_mem _ hb_surf)) heq
    have h2 := S.embeddingOn_parametrization.injOn ha_surf hb_surf h1
    exact S.sites.diffeoOn_planeInclusion.injOn (hrem_sub_src ha.2) (hrem_sub_src hb.2) h2
  let Z_C : Set ℂ := U_pl_C ∩ ψ_pl ⁻¹' X_forbid
  have hZC_fin : Z_C.Finite :=
    Set.Finite.of_finite_image (hX_fin.subset (by rintro _ ⟨z, hz, rfl⟩; exact hz.2)) (hψ_inj.mono inter_subset_left)
  obtain ⟨γ, hγ_cd, hγ_inj, hγ_imm, hγ0, hγ1, hγ_in⟩ :=
    p1bStep2_planarArc_avoiding_sites_in_ball S.sites ht_pos hSites_rim hEqz hz₀_ball hz₁_ball
      hz₀_rem hz₁_rem hZC_fin (fun h => hp_nX h.2) (fun h => hq_nX h.2)
  let Γ : Set Euc2 := γ '' Icc (0 : ℝ) 1
  have hΓ_cpt : IsCompact Γ := isCompact_Icc.image hγ_cd.continuous
  have hUplC_open : IsOpen U_pl_C := by
    have hcomp_cpt : IsCompact (⋃ p ∈ S.sites.sites, p.parametrize '' closedDisk (3 / 4)) :=
      S.sites.finite.isCompact_biUnion fun p _ => (isCompact_closedDisk _).image p.continuous_parametrize
    exact isOpen_ball.inter hcomp_cpt.isClosed.isOpen_compl
  let U_pl_E : Set Euc2 := complexToEuc2CLE_A8.symm ⁻¹' U_pl_C
  have hUplE_open : IsOpen U_pl_E := hUplC_open.preimage complexToEuc2CLE_A8.symm.continuous
  have hΓ_UplE : Γ ⊆ U_pl_E := by rintro _ ⟨t, ht, rfl⟩; exact ⟨(hγ_in t ht).1, (hγ_in t ht).2.1⟩
  obtain ⟨ε_k, hεk_pos, hεk_sub⟩ := hΓ_cpt.exists_cthickening_subset_open hUplE_open hΓ_UplE
  let K_pl : Set Euc2 := Metric.cthickening ε_k Γ
  have hKpl_cpt : IsCompact K_pl :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_cthickening, hΓ_cpt.isBounded.cthickening⟩
  obtain ⟨W, inv, r_norm, hr_pos, hW_o, hFW_o, hF_cd, hinv_cd, hleft, hright, _, hF_zero, hBox⟩ :=
    p1bStep2_framedSurface_planeChart S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub hKpl_cpt
      (fun u hu => hrem_sub_src (hεk_sub hu).2)
      (fun u hu => by
        have hlt := mem_ball_zero_iff.mp (hεk_sub hu).1
        rw [complexToEuc2CLE_A8_symm_norm] at hlt; exact hlt.le.trans ht_le)
  let U_dom : Set Euc2 := Metric.thickening ε_k Γ
  have hUdom_open : IsOpen U_dom := Metric.isOpen_thickening
  have hUdom_sub : U_dom ⊆ K_pl := Metric.thickening_subset_cthickening ε_k Γ
  have hF0_eq (u : Euc2) :
      p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0)) = ψ_pl (complexToEuc2CLE_A8.symm u) := by
    simp [p1bStep2_planeChartMap, ψ_pl, FramedSurface.parametrization, HandleSites.thickenedBase]
  have hp_eq : p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (γ 0, 0)) = p_pt := by
    dsimp only [p_pt]; rw [hF0_eq, hγ0, complexToEuc2CLE_A8.symm_apply_apply]
  have hq_eq : p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (γ 1, 0)) = q_pt := by
    dsimp only [q_pt]; rw [hF0_eq, hγ1, complexToEuc2CLE_A8.symm_apply_apply]
  obtain ⟨Φ, C', O_X, hOX_o, hX_OX, hΦ_out, hΦ_Z, hΦ_OX, hΦp, hFr_eq, hFr_sub, hCo_eq, hCo_pt, hHit,
      hdp, htr, hnt, hsi, hgerm, hsign⟩ :=
    p1bStep2_slide_cap_along_arc_in_flatChart (S_tgt := Φ_emb '' S.image \ B_excl) orient C hr_pos hW_o hFW_o hF_cd hinv_cd hleft hright
      hγ_cd hγ_inj hγ_imm hUdom_open (Metric.self_subset_thickening hεk_pos Γ)
      (fun u hu w hw => hBox u (hUdom_sub hu) w hw)
      hΩ_open hO_open hO_bdy hO_Z hK_Z hX_fin (hp_eq.symm ▸ hOther_X)
      (fun u hu => by
        rw [hF0_eq]; have huC := hεk_sub (hUdom_sub hu)
        refine ⟨mem_image_of_mem Φ_emb (mem_image_of_mem S.parametrization
          ((S.sites.planeInclusion_mem_surface_iff (hrem_sub_src huC.2)).mpr
            (mem_closedUnitDisk_iff.mpr ((mem_ball_zero_iff.mp huC.1).le.trans ht_le)))), fun hB => ?_⟩
        exact Set.disjoint_left.mp hB_disj_pl hB
          (mem_image_of_mem Φ_emb (mem_image_of_mem S.parametrization (mem_image_of_mem S.sites.planeInclusion huC))))
      (fun z hz hm => (hF_zero z hz hm.1).1)
      (fun t ht => hImg_Ω (by
        rw [hF0_eq]
        exact mem_image_of_mem Φ_emb (mem_image_of_mem S.parametrization
          ((S.sites.planeInclusion_mem_surface_iff (hrem_sub_src (hγ_in t ht).2.1)).mpr
            (mem_closedUnitDisk_iff.mpr ((mem_ball_zero_iff.mp (hγ_in t ht).1).le.trans ht_le))))))
      (fun t ht hcl => by
        rw [hF0_eq] at hcl
        exact disjoint_left.mp hZ_disj_pl hcl
          (mem_image_of_mem Φ_emb (mem_image_of_mem S.parametrization
            (mem_image_of_mem S.sites.planeInclusion ⟨(hγ_in t ht).1, (hγ_in t ht).2.1⟩))))
      (fun t ht hx => (hγ_in t ht).2.2 ⟨⟨(hγ_in t ht).1, (hγ_in t ht).2.1⟩,
        show ψ_pl (complexToEuc2CLE_A8.symm (γ t)) ∈ X_forbid by rwa [← hF0_eq]⟩)
      (hp_eq.symm ▸ hp_mem) h_dp_open h_tr h_no_triple
  refine ⟨Φ, C', O_X, hOX_o, hX_OX, hΦ_out, hΦ_Z, hΦ_OX, hp_eq ▸ hq_eq ▸ hΦp,
    hFr_eq, hFr_sub, hCo_eq, hCo_pt, hp_eq ▸ hq_eq ▸ hHit, hdp, htr, hnt, hsi, hgerm, fun u₀ hu₀ hCu₀ => ?_⟩
  rw [p1bStep2_surfaceOrientedSign4D_plane orient S Φ_emb _ u₀ (hrem_sub_src hz₁_rem),
    p1bStep2_surfaceOrientedSign4D_plane orient S Φ_emb _ u₀ (hrem_sub_src hz₀_rem), ← hγ1, ← hγ0]
  exact hsign u₀ hu₀ (hCu₀.trans hp_eq.symm)

/-- Torus-to-seam slide on handle `p ∈ S.sites.sites` with target `S_tgt := Φ_emb '' S.image \ B_excl`. -/
lemma p1bStep3_slide_torus_to_seam_sdiff
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hImg_sub : S.image ⊆ W_amb)
    {p : ScaledDisk} (hp : p ∈ S.sites.sites)
    {w₀ : ℂ} (hw₀_sq : w₀ ∈ openUnitSquare) (hw₀_out : w₀ ∉ punctureDisk.openDisk)
    {B_excl Ω_room Z_prot O_bdy X_forbid : Set M}
    (hB_disj_tor : Disjoint B_excl
      (Φ_emb '' (S.parametrization '' (S.sites.torusInclusion p ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))))
    (hΩ_open : IsOpen Ω_room) (hImg_Ω : Φ_emb '' S.image ⊆ Ω_room)
    (hO_open : IsOpen O_bdy) (hO_bdy : range b.map ⊆ O_bdy)
    (hO_Z : O_bdy ⊆ Z_prot) (hK_Z : K_obs ⊆ Z_prot)
    (hX_fin : X_forbid.Finite)
    (hZ_disj_tor : Disjoint (closure Z_prot)
      (Φ_emb '' (S.parametrization '' (S.sites.torusInclusion p ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))))
    (hp_mem : Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam w₀))) ∈
      range C.disc.core ∩ (Φ_emb '' S.image \ B_excl))
    (hOther_X : (range C.disc.core ∩ (Φ_emb '' S.image \ B_excl)) \
      {Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam w₀)))} ⊆ X_forbid)
    (hp_nX : Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam w₀))) ∉ X_forbid)
    (h_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v)
    (h_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w) :
    let p_pt := Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam w₀)))
    ∃ (θ : ℂ) (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b) (O_X : Set M),
      θ ∈ unitCircleSet ∧
      Φ_emb (S.parametrization (S.sites.planeInclusion (p.parametrize θ))) ∉ X_forbid ∧
      IsOpen O_X ∧ X_forbid ⊆ O_X ∧
      (∀ x ∉ Ω_room, Φ x = x) ∧
      (∀ x ∈ Z_prot, Φ x = x) ∧
      (∀ x ∈ O_X, Φ x = x) ∧
      Φ p_pt = Φ_emb (S.parametrization (S.sites.planeInclusion (p.parametrize θ))) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ Ω_room ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      range C'.disc.core ∩ (Φ_emb '' S.image \ B_excl) =
        ((range C.disc.core ∩ (Φ_emb '' S.image \ B_excl)) \ {p_pt}) ∪
          {Φ_emb (S.parametrization (S.sites.planeInclusion (p.parametrize θ)))} ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      (∀ u₀ ∈ ClosedD2, discCoreMap4D C.disc u₀ = p_pt →
        p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C'.disc) u₀
          (S.sites.planeInclusion (p.parametrize θ)) =
        p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C.disc) u₀
          (S.sites.torusInclusion p (torusParam w₀))) := by
  intro p_pt
  have hU_open : IsOpen openUnitSquare :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  have hU_conv : Convex ℝ openUnitSquare := fun z₁ hz₁ z₂ hz₂ a b ha hb hab =>
    ⟨by simpa using convex_Ioo (0 : ℝ) 1 hz₁.1 hz₂.1 ha hb hab,
     by simpa using convex_Ioo (0 : ℝ) 1 hz₁.2 hz₂.2 ha hb hab⟩
  have hSeam_U : punctureDisk.parametrize '' unitCircleSet ⊆ openUnitSquare := by
    rintro _ ⟨θ, hθ, rfl⟩; exact punctureDisk_mem_openUnitSquare (by rw [mem_sphere_zero_iff_norm.mp hθ]; norm_num)
  have hw₀_rad : (1 / 64 : ℝ) ≤ ‖w₀ - squareCenter‖ := by
    by_contra hlt; push Not at hlt
    apply hw₀_out
    refine ⟨(64 : ℝ) • (w₀ - squareCenter), mem_ball_zero_iff.mpr ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith
    · simp only [ScaledDisk.parametrize, punctureDisk]; rw [smul_smul]; norm_num
  have hw₀_ne : w₀ - squareCenter ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let D_free : Set ℂ := openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)
  have hDfree_open : IsOpen D_free :=
    hU_open.sdiff ((isCompact_closedDisk _).image punctureDisk.continuous_parametrize).isClosed
  have hDfree_src : ∀ z ∈ D_free, torusParam z ∈ torusChartSource := fun z hz ⟨q, hq, heq⟩ => by
    have hqe := torusParam_eq_of_interior
      (openUnitSquare_subset (punctureDisk_mem_openUnitSquare ((closedDisk_mem.mp hq).trans (by norm_num))))
      hz.1 heq
    exact hz.2 ⟨q, hq, hqe⟩
  let ψ_tor : ℂ → M := fun z => Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam z)))
  have hψ_inj : InjOn ψ_tor D_free := fun a ha b hb heq => by
    have ha_s := S.sites.torusInclusion_mem_surface hp (hDfree_src a ha)
    have hb_s := S.sites.torusInclusion_mem_surface hp (hDfree_src b hb)
    have h1 := hΦ_inj (hImg_sub (mem_image_of_mem _ ha_s)) (hImg_sub (mem_image_of_mem _ hb_s)) heq
    have h2 := S.embeddingOn_parametrization.injOn ha_s hb_s h1
    have h3 := (S.sites.diffeoOn_torusInclusion hp).injOn (hDfree_src a ha) (hDfree_src b hb) h2
    exact torusParam_eq_of_interior (openUnitSquare_subset ha.1) hb.1 h3
  have hw₀_Dfree : w₀ ∈ D_free := ⟨hw₀_sq, fun ⟨q, hq, heq⟩ => by
    have h1 : ‖w₀ - squareCenter‖ = (1 / 64 : ℝ) * ‖q‖ := by
      rw [← heq]; simp [ScaledDisk.parametrize, punctureDisk]
    linarith [closedDisk_mem.mp hq]⟩
  let z_dir : ℂ := (‖w₀ - squareCenter‖⁻¹ : ℝ) • (w₀ - squareCenter)
  have hzdir_norm : ‖z_dir‖ = 1 := by
    dsimp [z_dir]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)]
  let θ_seq : ℕ → ℂ := fun n => z_dir * Complex.exp (Complex.I * ((1 / (10 * ((n : ℝ) + 1)) : ℝ) : ℂ))
  have hθ_unit (n : ℕ) : θ_seq n ∈ unitCircleSet := by
    rw [mem_unitCircleSet]; dsimp [θ_seq]
    rw [norm_mul, hzdir_norm, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hθ_inj : Injective θ_seq := fun n₁ n₂ heq => by
    have hz0 : z_dir ≠ 0 := norm_ne_zero_iff.mp (by rw [hzdir_norm]; norm_num)
    have h1 := mul_left_cancel₀ hz0 heq
    rw [Complex.exp_eq_exp_iff_exists_int] at h1
    obtain ⟨k, hk⟩ := h1
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero] at him
    have ha1 : (0 : ℝ) < 1 / (10 * ((n₁ : ℝ) + 1)) := by positivity
    have ha2 : (0 : ℝ) < 1 / (10 * ((n₂ : ℝ) + 1)) := by positivity
    have hb1 : 1 / (10 * ((n₁ : ℝ) + 1)) ≤ 1 / 10 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n₁])
    have hb2 : 1 / (10 * ((n₂ : ℝ) + 1)) ≤ 1 / 10 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n₂])
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
        nlinarith
    subst hk0; simp only [Int.cast_zero, zero_mul, add_zero] at him
    have hinv : 10 * ((n₁ : ℝ) + 1) = 10 * ((n₂ : ℝ) + 1) := by
      have := congrArg Inv.inv him; simpa using this
    exact Nat.cast_injective (R := ℝ) (by linarith)
  let Z_C : Set ℂ := D_free ∩ ψ_tor ⁻¹' X_forbid
  have hZC_fin : Z_C.Finite :=
    Set.Finite.of_finite_image (hX_fin.subset (by rintro _ ⟨z, hz, rfl⟩; exact hz.2)) (hψ_inj.mono inter_subset_left)
  let Bad_θ : Set ℂ := punctureDisk.parametrize ⁻¹' (Z_C ∪ {w₀})
  have hBad_fin : Bad_θ.Finite := (hZC_fin.union (finite_singleton w₀)).preimage punctureDisk.injective_parametrize.injOn
  obtain ⟨θ, ⟨n, rfl⟩, hθ_notBad⟩ := (infinite_range_of_injective hθ_inj).exists_notMem_finite hBad_fin
  let θ₀ := θ_seq n
  have hθ₀_unit : θ₀ ∈ unitCircleSet := hθ_unit n
  let w₁ : ℂ := punctureDisk.parametrize θ₀
  have hw₁_free : w₁ ∈ openUnitSquare := hSeam_U (mem_image_of_mem _ hθ₀_unit)
  have hw₁_Dfree : w₁ ∈ D_free := ⟨hw₁_free, fun ⟨q, hq, heq⟩ => by
    have hqe := punctureDisk.injective_parametrize heq
    have : ‖θ₀‖ ≤ 1 / 2 := hqe ▸ closedDisk_mem.mp hq
    linarith [mem_unitCircleSet.mp hθ₀_unit]⟩
  have hw₀₁_ne : w₀ ≠ w₁ := fun h => hθ_notBad (Or.inr h.symm)
  have hseam_eq : S.sites.planeInclusion (p.parametrize θ₀) = S.sites.torusInclusion p (torusParam w₁) :=
    S.sites.circle_identification hp hθ₀_unit
  have hq_nX : Φ_emb (S.parametrization (S.sites.planeInclusion (p.parametrize θ₀))) ∉ X_forbid := by
    rw [hseam_eq]; intro hx; exact hθ_notBad (Or.inl ⟨hw₁_Dfree, hx⟩)
  have hSeg_Dfree : segment ℝ w₀ w₁ ⊆ D_free := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨hU_conv hw₀_sq hw₁_free ha hb hab, ?_⟩
    rintro ⟨q, hq, heq⟩
    have hnorm_q : ‖(a • w₀ + b • w₁) - squareCenter‖ ≤ 1 / 128 := by
      rw [← heq]; simp only [ScaledDisk.parametrize, punctureDisk, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 64)]
      linarith [closedDisk_mem.mp hq]
    have hdiff : (a • w₀ + b • w₁) - squareCenter = a • (w₀ - squareCenter) + b • ((1 / 64 : ℝ) • θ₀) := by
      have : squareCenter = (a + b) • squareCenter := by rw [hab, one_smul]
      conv_lhs => rw [this, add_smul]
      simp only [w₁, ScaledDisk.parametrize, punctureDisk, smul_add, smul_sub]; abel
    let α_ang : ℝ := 1 / (10 * ((n : ℝ) + 1))
    have hα_pos : 0 < α_ang := by positivity
    have hα_le : α_ang ≤ 1 / 10 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hcos_ge : (7 / 8 : ℝ) ≤ Real.cos α_ang := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := α_ang); nlinarith
    have hinner_ge : (7 / 8 : ℝ) * (1 / 64) ^ 2 ≤ inner ℝ (w₀ - squareCenter) ((1 / 64 : ℝ) • θ₀) := by
      have hw0_eq : w₀ - squareCenter = ‖w₀ - squareCenter‖ • z_dir := by
        dsimp [z_dir]; rw [← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne), Complex.ofReal_one, one_mul]
      have hin : inner ℝ z_dir θ₀ = Real.cos α_ang := by
        rw [Complex.inner]
        have hmul : θ₀ * starRingEnd ℂ z_dir =
            (z_dir * starRingEnd ℂ z_dir) * Complex.exp ((α_ang : ℂ) * Complex.I) := by
          dsimp [θ₀, θ_seq, α_ang]; rw [mul_comm Complex.I]; ring
        rw [hmul, Complex.mul_conj', hzdir_norm, Complex.ofReal_one, one_pow, one_mul, Complex.exp_mul_I]
        simp [Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
      rw [hw0_eq, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hin]; nlinarith
    have hnsq : (7 / 8 : ℝ) * (1 / 64) ^ 2 ≤ ‖a • (w₀ - squareCenter) + b • ((1 / 64 : ℝ) • θ₀)‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, norm_smul,
        Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 64),
        mem_unitCircleSet.mp hθ₀_unit, mul_one, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
      have hsq1 : (1 / 64 : ℝ) ^ 2 ≤ ‖w₀ - squareCenter‖ ^ 2 := by nlinarith
      have hsq2 : (7 / 8 : ℝ) * (1 / 64) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by norm_num
      have hcomb : (a + b) ^ 2 = 1 := by rw [hab]; norm_num
      nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]
    rw [← hdiff] at hnsq
    have hsq_le : ‖(a • w₀ + b • w₁) - squareCenter‖ ^ 2 ≤ (1 / 128 : ℝ) ^ 2 := by
      nlinarith [norm_nonneg ((a • w₀ + b • w₁) - squareCenter)]
    linarith [hnsq, hsq_le]
  let U_tor_E : Set Euc2 := complexToEuc2CLE_A8.symm ⁻¹' D_free
  have hUtorE_open : IsOpen U_tor_E := hDfree_open.preimage complexToEuc2CLE_A8.symm.continuous
  have hSeg_E : segment ℝ (complexToEuc2CLE_A8 w₀) (complexToEuc2CLE_A8 w₁) ⊆ U_tor_E := by
    rintro u ⟨a, b, ha, hb, hab, rfl⟩
    change complexToEuc2CLE_A8.symm (a • complexToEuc2CLE_A8 w₀ + b • complexToEuc2CLE_A8 w₁) ∈ D_free
    rw [map_add, map_smul, map_smul, complexToEuc2CLE_A8.symm_apply_apply, complexToEuc2CLE_A8.symm_apply_apply]
    exact hSeg_Dfree ⟨a, b, ha, hb, hab, rfl⟩
  let Z_E : Set Euc2 := complexToEuc2CLE_A8 '' Z_C
  obtain ⟨γ, hγ_cd, hγ_inj, hγ_imm, hγ0, hγ1, hγ_U, hγ_Z⟩ :=
    p1bStep2_quadArc_in_open_avoiding_fin hUtorE_open
      (fun h => hw₀₁_ne (complexToEuc2CLE_A8.injective h))
      (fun t ht => hSeg_E ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩)
      (hZC_fin.image _)
      (fun ⟨z, hz, he⟩ => hp_nX (complexToEuc2CLE_A8.injective he ▸ hz.2))
      (fun ⟨z, hz, he⟩ => hθ_notBad (Or.inl (show w₁ ∈ Z_C from complexToEuc2CLE_A8.injective he ▸ hz)))
  let Γ : Set Euc2 := γ '' Icc (0 : ℝ) 1
  have hΓ_cpt : IsCompact Γ := isCompact_Icc.image hγ_cd.continuous
  obtain ⟨ε_k, hεk_pos, hεk_sub⟩ := hΓ_cpt.exists_cthickening_subset_open hUtorE_open hγ_U
  let K_tor : Set Euc2 := Metric.cthickening ε_k Γ
  have hKtor_cpt : IsCompact K_tor :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_cthickening, hΓ_cpt.isBounded.cthickening⟩
  obtain ⟨W, inv, r_norm, hr_pos, hW_o, hFW_o, hF_cd, hinv_cd, hleft, hright, _, hF_zero, hBox⟩ :=
    p1bStep2_framedSurface_torusChart S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub hp hKtor_cpt
      (fun u hu => hεk_sub hu)
  let U_dom : Set Euc2 := Metric.thickening ε_k Γ
  have hUdom_open : IsOpen U_dom := Metric.isOpen_thickening
  have hUdom_sub : U_dom ⊆ K_tor := Metric.thickening_subset_cthickening ε_k Γ
  have hF0_eq (u : Euc2) :
      p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (u, 0)) = ψ_tor (complexToEuc2CLE_A8.symm u) := by
    simp [p1bStep2_torusChartMap, ψ_tor, FramedSurface.parametrization]
  have hp_eq : p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (γ 0, 0)) = p_pt := by
    dsimp only [p_pt]; rw [hF0_eq, hγ0, complexToEuc2CLE_A8.symm_apply_apply]
  have hq_eq : p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (γ 1, 0)) =
      Φ_emb (S.parametrization (S.sites.planeInclusion (p.parametrize θ₀))) := by
    rw [hF0_eq, hγ1, complexToEuc2CLE_A8.symm_apply_apply, hseam_eq]
  obtain ⟨Φ, C', O_X, hOX_o, hX_OX, hΦ_out, hΦ_Z, hΦ_OX, hΦp, hFr_eq, hFr_sub, hCo_eq, hCo_pt, hHit,
      hdp, htr, hnt, hsi, hgerm, hsign⟩ :=
    p1bStep2_slide_cap_along_arc_in_flatChart (S_tgt := Φ_emb '' S.image \ B_excl) orient C hr_pos hW_o hFW_o hF_cd hinv_cd hleft hright
      hγ_cd hγ_inj hγ_imm hUdom_open (Metric.self_subset_thickening hεk_pos Γ)
      (fun u hu w hw => hBox u (hUdom_sub hu) w hw)
      hΩ_open hO_open hO_bdy hO_Z hK_Z hX_fin (hp_eq.symm ▸ hOther_X)
      (fun u hu => by
        rw [hF0_eq]
        refine ⟨mem_image_of_mem Φ_emb (mem_image_of_mem S.parametrization
          (S.sites.torusInclusion_mem_surface hp (hDfree_src _ (hεk_sub (hUdom_sub hu))))), fun hB => ?_⟩
        exact Set.disjoint_left.mp hB_disj_tor hB
          (mem_image_of_mem Φ_emb (mem_image_of_mem S.parametrization
            (mem_image_of_mem (S.sites.torusInclusion p) (mem_image_of_mem torusParam (hεk_sub (hUdom_sub hu)))))))
      (fun z hz hm => hF_zero z hz hm.1)
      (fun t ht => hImg_Ω (by
        rw [hF0_eq]
        exact mem_image_of_mem Φ_emb (mem_image_of_mem S.parametrization
          (S.sites.torusInclusion_mem_surface hp (hDfree_src _ (hγ_U ⟨t, ht, rfl⟩))))))
      (fun t ht hcl => by
        rw [hF0_eq] at hcl
        exact disjoint_left.mp hZ_disj_tor hcl
          (mem_image_of_mem Φ_emb (mem_image_of_mem S.parametrization
            (mem_image_of_mem (S.sites.torusInclusion p) (mem_image_of_mem torusParam (hγ_U ⟨t, ht, rfl⟩))))))
      (fun t ht hx => disjoint_left.mp hγ_Z ⟨t, ht, rfl⟩
        ⟨complexToEuc2CLE_A8.symm (γ t),
          ⟨hγ_U ⟨t, ht, rfl⟩, show ψ_tor (complexToEuc2CLE_A8.symm (γ t)) ∈ X_forbid by rwa [← hF0_eq]⟩,
          complexToEuc2CLE_A8.apply_symm_apply _⟩)
      (hp_eq.symm ▸ hp_mem) h_dp_open h_tr h_no_triple
  refine ⟨θ₀, Φ, C', O_X, hθ₀_unit, hq_nX, hOX_o, hX_OX, hΦ_out, hΦ_Z, hΦ_OX,
    hp_eq ▸ hq_eq ▸ hΦp, hFr_eq, hFr_sub, hCo_eq, hCo_pt, hp_eq ▸ hq_eq ▸ hHit,
    hdp, htr, hnt, hsi, hgerm, fun u₀ hu₀ hCu₀ => ?_⟩
  have hCu₀_tor : discCoreMap4D C.disc u₀ =
      p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (complexToEuc2CLE_A8 w₀, 0)) := by
    rw [hCu₀, ← hp_eq, hγ0]
  have hC'u₀_tor : discCoreMap4D C'.disc u₀ =
      p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (complexToEuc2CLE_A8 w₁, 0)) := by
    rw [hCo_pt u₀, hCu₀, ← hp_eq, hΦp, hγ1]
  rw [hseam_eq,
    p1bStep2_surfaceOrientedSign4D_torus orient S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub _ u₀ hp hw₁_Dfree hC'u₀_tor,
    p1bStep2_surfaceOrientedSign4D_torus orient S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub _ u₀ hp hw₀_Dfree hCu₀_tor,
    ← hγ1, ← hγ0]
  exact congrArg Neg.neg (hsign u₀ hu₀ (hCu₀.trans hp_eq.symm))

set_option maxHeartbeats 2400000 in
/-- **Boundary-Excluding Single-Crossing `child → parent` Push-Off**
(`p1bStep3_pushOff_childFramedSurface_to_parent_sdiff`):
Exact upgrade of `p1bStep2_pushOff_childFramedSurface_to_parent` operating on
`S_child := Φ_emb '' child.image \ B_excl` (with compact `B_excl` avoiding the planar band, the
crossing's torus handle, and the seam point `z = I`), so BOTH Case A (`B_excl = ∂C` disjoint from
`child`) and Case B (`B_excl = ∂C` on a sibling handle `p_t ≠ q` of `child = r₆`) run uniformly! -/
theorem p1bStep3_pushOff_childFramedSurface_to_parent_sdiff
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (parent child : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hPar_sub : parent.image ⊆ W_amb) (hChi_sub : child.image ⊆ W_amb)
    (hPar_inter_chi : parent.image ∩ child.image = child.attachingBoundary.support)
    (o : parent.Outlet)
    (hGerm : SameBoundaryGerm child.attachingBoundary.chart (parent.outgoingBoundary o).chart)
    {B_excl Ω_room Z_prot O_bdy X_forbid : Set M}
    (hB_cl : IsClosed B_excl)
    (hB_disj_pl : Disjoint B_excl
      (Φ_emb '' (child.parametrization '' (child.sites.planeInclusion ''
        (ball (0 : ℂ) 1 ∩ child.sites.remainingPlane (closedDisk (3 / 4)))))))
    (hB_nSeam : Φ_emb (parent.parametrization (parent.sites.generatingCircle o.1.1 o.2 p1bStep2_unitI)) ∉ B_excl)
    (hΩ_open : IsOpen Ω_room) (hChi_Ω : Φ_emb '' child.image ⊆ Ω_room)
    (hO_open : IsOpen O_bdy) (hO_bdy : range b.map ⊆ O_bdy)
    (hO_Z : O_bdy ⊆ Z_prot) (hK_Z : K_obs ⊆ Z_prot)
    (hX_fin : X_forbid.Finite)
    (hZ_disj_pl : Disjoint (closure Z_prot)
      (Φ_emb '' (child.parametrization '' (child.sites.planeInclusion ''
        (ball (0 : ℂ) 1 ∩ child.sites.remainingPlane (closedDisk (3 / 4)))))))
    (hqSeam_nclZ : Φ_emb (parent.parametrization (parent.sites.generatingCircle o.1.1 o.2 p1bStep2_unitI)) ∉ closure Z_prot)
    (hqSeam_nC : Φ_emb (parent.parametrization (parent.sites.generatingCircle o.1.1 o.2 p1bStep2_unitI)) ∉ range C.disc.core)
    (hqSeam_nX : Φ_emb (parent.parametrization (parent.sites.generatingCircle o.1.1 o.2 p1bStep2_unitI)) ∉ X_forbid)
    {y₀ : ClosedD2} (hy₀_open : y₀.1 ∈ OpenD2)
    {x₀ : child.sites.ambientSurface} (hx₀_reg : x₀ ∈ child.sites.regularInterior)
    (hTor_ok : ∀ q ∈ child.sites.sites, ∀ t ∈ puncturedTorus,
      child.sites.torusInclusion q t = x₀ →
      Disjoint B_excl (Φ_emb '' (child.parametrization '' (child.sites.torusInclusion q ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))) ∧
      Disjoint (closure Z_prot) (Φ_emb '' (child.parametrization '' (child.sites.torusInclusion q ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))))
    (hy₀_eq : C.disc.core y₀ = Φ_emb (child.parametrization x₀))
    (hy₀_nB : C.disc.core y₀ ∉ B_excl)
    (hy₀_uniq : ∀ v : ClosedD2, C.disc.core v = C.disc.core y₀ → v = y₀)
    (hy₀_sign : p1bStep2_surfaceOrientedSign4D orient child Φ_emb (discCoreMap4D C.disc) y₀.1 x₀ ≠ 0)
    (hOther_X : (range C.disc.core ∩ (Φ_emb '' child.image \ B_excl)) \ {C.disc.core y₀} ⊆ X_forbid)
    (hp_nX : C.disc.core y₀ ∉ X_forbid)
    (h_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v)
    (h_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w) :
    ∃ (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b) (O_X : Set M)
      (y_pos y_neg : ClosedD2) (x_pos x_neg : parent.sites.ambientSurface),
      IsOpen O_X ∧ X_forbid ⊆ O_X ∧
      (∀ x ∉ Ω_room, Φ x = x) ∧
      (∀ x ∈ Z_prot, Φ x = x) ∧
      (∀ x ∈ O_X, Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ Ω_room ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      range C'.disc.core ∩ (Φ_emb '' child.image \ B_excl) =
        (range C.disc.core ∩ (Φ_emb '' child.image \ B_excl)) \ {C.disc.core y₀} ∧
      y_pos.1 ∈ OpenD2 ∧ y_neg.1 ∈ OpenD2 ∧ y_pos ≠ y_neg ∧
      x_pos ∈ parent.sites.regularInterior ∧ x_neg ∈ parent.sites.regularInterior ∧
      C'.disc.core y_pos = Φ_emb (parent.parametrization x_pos) ∧
      C'.disc.core y_neg = Φ_emb (parent.parametrization x_neg) ∧
      C'.disc.core y_pos ≠ C'.disc.core y_neg ∧
      C'.disc.core y_pos ∉ range C.disc.core ∩ Φ_emb '' parent.image ∧
      C'.disc.core y_neg ∉ range C.disc.core ∩ Φ_emb '' parent.image ∧
      (∀ v : ClosedD2, C'.disc.core v = C'.disc.core y_pos → v = y_pos) ∧
      (∀ v : ClosedD2, C'.disc.core v = C'.disc.core y_neg → v = y_neg) ∧
      range C'.disc.core ∩ Φ_emb '' parent.image =
        (range C.disc.core ∩ Φ_emb '' parent.image) ∪ {C'.disc.core y_pos, C'.disc.core y_neg} ∧
      p1bStep2_surfaceOrientedSign4D orient parent Φ_emb (discCoreMap4D C'.disc) y_pos.1 x_pos ≠ 0 ∧
      p1bStep2_surfaceOrientedSign4D orient parent Φ_emb (discCoreMap4D C'.disc) y_neg.1 x_neg =
        - p1bStep2_surfaceOrientedSign4D orient parent Φ_emb (discCoreMap4D C'.disc) y_pos.1 x_pos := by
  classical
  obtain ⟨W_s0, inv_s, δ_s0, hδs0_pos, _, hWs0_o, hFWs0_o, hcl_Ws0, hFs_cd0, hinvs_cd0, hleft0, hright0,
      hFs_10, hPar_iff0, hChi_iff0, hSlice0⟩ :=
    p1bStep2_seamChart_near_I parent child hW_open hΦ_cd hΦ_inj hΦ_reg hPar_sub hChi_sub o hGerm
  set F_s := p1bStep2_seamChartMap parent Φ_emb o
  let z10 : Euc4 := WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]
  let q_seam : M := Φ_emb (parent.parametrization (parent.sites.generatingCircle o.1.1 o.2 p1bStep2_unitI))
  -- Shrink `W_s0` to `W_s := W_s0 ∩ F_s ⁻¹' B_exclᶜ` so `S_child = Φ_emb '' child.image \ B_excl` matches `hChi_iff`!
  let W_s : Set Euc4 := W_s0 ∩ F_s ⁻¹' B_exclᶜ
  have hWs_o : IsOpen W_s := hFs_cd0.continuousOn.isOpen_inter_preimage hWs0_o hB_cl.isOpen_compl
  have hWs_sub : W_s ⊆ W_s0 := inter_subset_left
  have hFWs_eq : F_s '' W_s = (F_s '' W_s0) ∩ B_exclᶜ := by
    ext y; constructor
    · rintro ⟨z, ⟨hz0, hzn⟩, rfl⟩; exact ⟨⟨z, hz0, rfl⟩, hzn⟩
    · rintro ⟨⟨z, hz0, rfl⟩, hzn⟩; exact ⟨z, ⟨hz0, hzn⟩, rfl⟩
  have hFWs_o : IsOpen (F_s '' W_s) := hFWs_eq ▸ hFWs0_o.inter hB_cl.isOpen_compl
  have h10_Ws : z10 ∈ W_s := ⟨hcl_Ws0 (mem_closedBall_self hδs0_pos.le), by rw [mem_preimage, hFs_10]; exact hB_nSeam⟩
  obtain ⟨δ_b, hδb_pos, hBδb⟩ := Metric.isOpen_iff.mp hWs_o z10 h10_Ws
  let δ_s : ℝ := min (δ_b / 2) δ_s0
  have hδs_pos : 0 < δ_s := lt_min (half_pos hδb_pos) hδs0_pos
  have hcl_Ws : closedBall z10 δ_s ⊆ W_s :=
    (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδb_pos))).trans hBδb
  have hFs_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_s W_s := hFs_cd0.mono hWs_sub
  have hinvs_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_s (F_s '' W_s) := hinvs_cd0.mono (image_mono hWs_sub)
  have hleft : ∀ z ∈ W_s, inv_s (F_s z) = z := fun z hz => hleft0 z (hWs_sub hz)
  have hright : ∀ y ∈ F_s '' W_s, F_s (inv_s y) = y := fun y hy => hright0 y (image_mono hWs_sub hy)
  have hPar_iff : ∀ z ∈ W_s, F_s z ∈ Φ_emb '' parent.image ↔ z 0 ^ 2 + z 1 ^ 2 = 1 ∧ z 3 = 0 :=
    fun z hz => hPar_iff0 z (hWs_sub hz)
  have hChi_iff : ∀ z ∈ W_s, F_s z ∈ Φ_emb '' child.image \ B_excl ↔ z 0 ^ 2 + z 1 ^ 2 ≤ 1 ∧ z 2 = 0 ∧ z 3 = 0 :=
    fun z hz => ⟨fun hm => (hChi_iff0 z (hWs_sub hz)).mp hm.1, fun h => ⟨(hChi_iff0 z (hWs_sub hz)).mpr h, hz.2⟩⟩
  have hSlice : ∀ z ∈ W_s, z 2 = 0 → z 3 = 0 →
      F_s z = p1bStep2_planeChartMap child Φ_emb (WithLp.toLp 2 ![-z 1, z 0, 0, 0]) :=
    fun z hz => hSlice0 z (hWs_sub hz)
  have hqSeam_in_chi : q_seam ∈ Φ_emb '' child.image := by
    dsimp only [q_seam]; rw [← hFs_10, hChi_iff0 z10 (hcl_Ws0 (mem_closedBall_self hδs0_pos.le))]
    exact ⟨by simp [z10], rfl, rfl⟩
  have hC_cpt : IsCompact (range C.disc.core) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
    exact isCompact_range C.disc.core.continuous
  let O_seam : Set M := Ω_room ∩ (closure Z_prot)ᶜ ∩ X_forbidᶜ ∩ (range C.disc.core)ᶜ
  have hOseam_open : IsOpen O_seam :=
    ((hΩ_open.inter isClosed_closure.isOpen_compl).inter hX_fin.isClosed.isOpen_compl).inter hC_cpt.isClosed.isOpen_compl
  have hU_0 : IsOpen (W_s ∩ F_s ⁻¹' O_seam) := hFs_cd.continuousOn.isOpen_inter_preimage hWs_o hOseam_open
  obtain ⟨δ_raw, hδraw_pos, hBδraw⟩ := Metric.isOpen_iff.mp hU_0 z10
    ⟨hcl_Ws (mem_closedBall_self hδs_pos.le), by rw [mem_preimage, hFs_10]; exact ⟨⟨⟨hChi_Ω hqSeam_in_chi, hqSeam_nclZ⟩, hqSeam_nX⟩, hqSeam_nC⟩⟩
  let δ_0 : ℝ := min (δ_raw / 2) (δ_s / 2)
  have hδ0_pos : 0 < δ_0 := lt_min (half_pos hδraw_pos) (half_pos hδs_pos)
  have hcl_δ0_O : ∀ z ∈ closedBall z10 δ_0, z ∈ W_s ∧ F_s z ∈ O_seam := fun z hz =>
    hBδraw (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδraw_pos)) hz)
  obtain ⟨ρ_c, _, hρc_lt1, hSites_c⟩ := p1bStep2_sites_doubleDisk_lt_one child.sites
  let ρ_x0 : ℝ := if h : ∃ z ∈ child.sites.puncturedDisk, child.sites.planeInclusion z = x₀ then ‖h.choose‖ else 0
  have hρx0_lt1 : ρ_x0 < 1 := by
    dsimp [ρ_x0]; split_ifs with h
    · exact (child.sites.planeInclusion_mem_interior_iff (child.sites.puncturedDisk_subset_chart h.choose_spec.1)).mp
        (h.choose_spec.2.symm ▸ hx₀_reg.1)
    · norm_num
  let ρ_need : ℝ := max ρ_c ρ_x0
  have hρneed_lt1 : ρ_need < 1 := max_lt hρc_lt1 hρx0_lt1
  let ε : ℝ := min (min (δ_0 / 240) (1 / 200)) ((1 - ρ_need) / 4)
  have hε_pos : 0 < ε := lt_min (lt_min (by positivity) (by norm_num)) (by linarith)
  have hε_lt : ε < 1 / 100 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
  have h60ε_lt : 60 * ε < δ_0 / 2 := by
    have h1 : ε ≤ δ_0 / 240 := (min_le_left _ _).trans (min_le_left _ _); linarith only [h1, hδ0_pos]
  let t_rim : ℝ := 1 - ε / 2
  have htrim_pos : 0 < t_rim := by dsimp [t_rim]; linarith
  have htrim_le1 : t_rim ≤ 1 := by dsimp [t_rim]; linarith
  have hρneed_lt_1m2ε : ρ_need < 1 - 2 * ε := by
    have h1 : ε ≤ (1 - ρ_need) / 4 := min_le_right _ _; linarith only [h1, hρneed_lt1]
  have hρc_lt_1m2ε : ρ_c < 1 - 2 * ε := lt_of_le_of_lt (le_max_left _ _) hρneed_lt_1m2ε
  have hSites_trim : ∀ q ∈ child.sites.sites, ∀ z ∈ q.doubleDisk, ‖z‖ < t_rim := fun q hq z hz =>
    lt_trans (hSites_c q hq z hz) (by dsimp [t_rim]; linarith only [hρc_lt_1m2ε, hε_pos])
  let K_box_ext : Set Euc4 := closedBall z10 δ_0 ∩ {z : Euc4 | t_rim ≤ z 0}
  have hKboxext_cpt : IsCompact K_box_ext :=
    (isCompact_closedBall z10 δ_0).inter_right (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous)
  let K_ext : Set M := F_s '' K_box_ext
  have hKext_cpt : IsCompact K_ext := hKboxext_cpt.image_of_continuousOn
    (hFs_cd.continuousOn.mono fun z hz => (hcl_δ0_O z hz.1).1)
  have hKext_disj_C : Disjoint K_ext (range C.disc.core) := by
    rw [disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hC; exact (hcl_δ0_O z hz.1).2.2 hC
  have hPar_cpt : IsCompact (Φ_emb '' parent.image) :=
    parent.isCompact_image.image_of_continuousOn (hΦ_cd.continuousOn.mono hPar_sub)
  have hPar_disj_chiInt : Disjoint (Φ_emb '' parent.image) (Φ_emb '' child.interiorImage) := by
    rw [disjoint_left]; rintro _ ⟨y, hyP, rfl⟩ ⟨y', hy'I, hEq⟩
    have hyEq := hΦ_inj (hPar_sub hyP) (hChi_sub hy'I.1) hEq.symm
    subst hyEq; exact hy'I.2 (hPar_inter_chi ▸ ⟨hyP, hy'I.1⟩)
  have hChiReg_sub_int : Φ_emb '' (child.parametrization '' child.sites.regularInterior) ⊆ Φ_emb '' child.interiorImage := by
    rw [child.interiorImage_eq_image]; exact image_mono (image_mono (by exact fun _ hx => hx.1))
  let Z_slide : Set M := Z_prot ∪ K_ext ∪ Φ_emb '' parent.image
  have hPl_sub_ball1 : Φ_emb '' (child.parametrization '' (child.sites.planeInclusion ''
      (ball (0 : ℂ) t_rim ∩ child.sites.remainingPlane (closedDisk (3 / 4))))) ⊆
      Φ_emb '' (child.parametrization '' (child.sites.planeInclusion ''
        (ball (0 : ℂ) 1 ∩ child.sites.remainingPlane (closedDisk (3 / 4))))) :=
    image_mono (image_mono (image_mono (inter_subset_inter_left _ (Metric.ball_subset_ball htrim_le1))))
  have hZext_disj_pl : Disjoint (closure Z_slide)
      (Φ_emb '' (child.parametrization '' (child.sites.planeInclusion ''
        (ball (0 : ℂ) t_rim ∩ child.sites.remainingPlane (closedDisk (3 / 4)))))) := by
    rw [closure_union, closure_union, hKext_cpt.isClosed.closure_eq, hPar_cpt.isClosed.closure_eq,
      disjoint_union_left, disjoint_union_left]
    have hPl_sub_reg : Φ_emb '' (child.parametrization '' (child.sites.planeInclusion ''
        (ball (0 : ℂ) t_rim ∩ child.sites.remainingPlane (closedDisk (3 / 4))))) ⊆
        Φ_emb '' (child.parametrization '' child.sites.regularInterior) := by
      rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      have hsrc : z ∈ child.sites.planeChartSource := by
        rw [HandleSites.planeChartSource, child.sites.remainingPlane_iff]
        intro q hq hm; exact child.sites.remainingPlane_iff.mp hz.2 q hq (closedDisk_mem.mpr ((closedDisk_mem.mp hm).trans (by norm_num)))
      have hint : child.sites.planeInclusion z ∈ child.sites.interior :=
        (child.sites.planeInclusion_mem_interior_iff hsrc).mpr (lt_of_lt_of_le (mem_ball_zero_iff.mp hz.1) htrim_le1)
      exact mem_image_of_mem _ (mem_image_of_mem _ ⟨hint, child.sites.planeInclusion_not_mem_axisCircles hsrc⟩)
    refine ⟨⟨hZ_disj_pl.mono_right hPl_sub_ball1, disjoint_left.mpr ?_⟩,
      hPar_disj_chiInt.mono_right (hPl_sub_reg.trans hChiReg_sub_int)⟩
    rintro y ⟨z, hz, rfl⟩ ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, hEq⟩
    have hu_src : u ∈ child.sites.planeChartSource := by
      rw [HandleSites.planeChartSource, child.sites.remainingPlane_iff]
      intro q hq hm; exact child.sites.remainingPlane_iff.mp hu.2 q hq (closedDisk_mem.mpr ((closedDisk_mem.mp hm).trans (by norm_num)))
    have hu_surf : child.sites.planeInclusion u ∈ child.sites.surface :=
      (child.sites.planeInclusion_mem_surface_iff hu_src).mpr (mem_closedUnitDisk_iff.mpr ((mem_ball_zero_iff.mp hu.1).le.trans htrim_le1))
    have hchi := (hChi_iff0 z (hWs_sub (hcl_δ0_O z hz.1).1)).mp (hEq ▸ mem_image_of_mem _ (mem_image_of_mem _ hu_surf))
    rw [hSlice z (hcl_δ0_O z hz.1).1 hchi.2.1 hchi.2.2] at hEq
    have hrot_norm : ‖toComplex (-z 1) (z 0)‖ ≥ t_rim := by
      have hz0 : t_rim ≤ z 0 := hz.2
      have h1 : t_rim ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2 := by nlinarith only [hz0, htrim_pos, sq_nonneg (z 1)]
      have h2 : ‖toComplex (-z 1) (z 0)‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [toComplex]; ring
      nlinarith only [h1, h2, norm_nonneg (toComplex (-z 1) (z 0)), htrim_pos]
    have hrot_src : toComplex (-z 1) (z 0) ∈ child.sites.planeChartSource := by
      rw [HandleSites.planeChartSource, child.sites.remainingPlane_iff]
      intro q hq hm
      have hlt := hSites_trim q hq _ (ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr ((closedDisk_mem.mp hm).trans (by norm_num))))
      linarith only [hlt, hrot_norm]
    have hrot_surf : child.sites.planeInclusion (toComplex (-z 1) (z 0)) ∈ child.sites.surface :=
      (child.sites.planeInclusion_mem_surface_iff hrot_src).mpr (mem_closedUnitDisk_iff.mpr (by
        have h2 : ‖toComplex (-z 1) (z 0)‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [toComplex]; ring
        nlinarith only [h2, hchi.1, norm_nonneg (toComplex (-z 1) (z 0))]))
    have hEq' : Φ_emb (child.parametrization (child.sites.planeInclusion (toComplex (-z 1) (z 0)))) =
        Φ_emb (child.parametrization (child.sites.planeInclusion u)) := by
      refine Eq.trans ?_ hEq.symm
      have hc := p1bStep2_c2e4_symm_coords (WithLp.toLp 2 ![-z 1, z 0, 0, 0])
      change Φ_emb (child.chart (child.sites.planeInclusion (toComplex (-z 1) (z 0)), 0)) =
        Φ_emb (child.chart (child.sites.planeInclusion (complexTwoToEuc4CLE_A8.symm _).1,
          (complexTwoToEuc4CLE_A8.symm _).2))
      rw [hc.1, hc.2]; rfl
    have h1 := hΦ_inj (hChi_sub (mem_image_of_mem _ hrot_surf)) (hChi_sub (mem_image_of_mem _ hu_surf)) hEq'
    have h2 := child.embeddingOn_parametrization.injOn hrot_surf hu_surf h1
    have h3 := child.sites.diffeoOn_planeInclusion.injOn hrot_src hu_src h2
    have hlt : ‖u‖ < t_rim := mem_ball_zero_iff.mp hu.1
    rw [← h3] at hlt; linarith only [hlt, hrot_norm]
  let z_tgt : ℂ := toComplex 0 (1 - ε)
  have hztgt_norm : ‖z_tgt‖ = 1 - ε := by
    have hsq : ‖z_tgt‖ ^ 2 = (1 - ε) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [z_tgt, toComplex]; ring
    nlinarith only [hsq, norm_nonneg z_tgt, hε_lt]
  have hztgt_ball : z_tgt ∈ ball (0 : ℂ) t_rim := by
    rw [mem_ball_zero_iff, hztgt_norm]; dsimp [t_rim]; linarith only [hε_pos]
  have hztgt_rem : z_tgt ∈ child.sites.remainingPlane (closedDisk (3 / 4)) := by
    rw [child.sites.remainingPlane_iff]; intro q hq hm
    have hlt := hSites_c q hq z_tgt (ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr ((closedDisk_mem.mp hm).trans (by norm_num))))
    rw [hztgt_norm] at hlt; linarith only [hlt, hρc_lt_1m2ε, hε_pos]
  have hSeg_cl : ∀ x ∈ Icc (1 - 60 * ε) (1 + 60 * ε), (WithLp.toLp 2 ![x, (0 : ℝ), 0, 0] : Euc4) ∈ closedBall z10 δ_0 := fun x hx => by
    rw [mem_closedBall, dist_eq_norm]
    have hsq : ‖(WithLp.toLp 2 ![x, (0 : ℝ), 0, 0] : Euc4) - z10‖ ^ 2 = (x - 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [z10]
    have hab : |x - 1| ≤ 60 * ε := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hsq2 : (x - 1) ^ 2 ≤ (60 * ε) ^ 2 := by rw [← sq_abs]; nlinarith only [hab, abs_nonneg (x - 1)]
    nlinarith only [hsq, hsq2, h60ε_lt, hε_pos, norm_nonneg ((WithLp.toLp 2 ![x, (0 : ℝ), 0, 0] : Euc4) - z10)]
  have h1mε_cl : (WithLp.toLp 2 ![1 - ε, (0 : ℝ), 0, 0] : Euc4) ∈ closedBall z10 δ_0 :=
    hSeg_cl (1 - ε) ⟨by linarith, by linarith⟩
  have hz_tgt_pt : F_s (WithLp.toLp 2 ![1 - ε, 0, 0, 0]) =
      Φ_emb (child.parametrization (child.sites.planeInclusion z_tgt)) := by
    rw [hSlice _ (hcl_δ0_O _ h1mε_cl).1 rfl rfl]
    have hvec : (WithLp.toLp 2 ![-(WithLp.toLp 2 ![1 - ε, (0 : ℝ), 0, 0] : Euc4) 1,
        (WithLp.toLp 2 ![1 - ε, (0 : ℝ), 0, 0] : Euc4) 0, 0, 0] : Euc4) =
        WithLp.toLp 2 ![0, 1 - ε, 0, 0] := by ext i; fin_cases i <;> simp
    rw [hvec]
    have hc := p1bStep2_c2e4_symm_coords (WithLp.toLp 2 ![(0 : ℝ), 1 - ε, 0, 0])
    change Φ_emb (child.chart (child.sites.planeInclusion (complexTwoToEuc4CLE_A8.symm _).1,
      (complexTwoToEuc4CLE_A8.symm _).2)) = Φ_emb (child.chart (child.sites.planeInclusion z_tgt, 0))
    rw [hc.1, hc.2]; rfl
  have hztgt_nX : Φ_emb (child.parametrization (child.sites.planeInclusion z_tgt)) ∉ X_forbid := by
    rw [← hz_tgt_pt]; exact (hcl_δ0_O _ h1mε_cl).2.1.2
  have hp_mem_chi : Φ_emb (child.parametrization x₀) ∈ range C.disc.core ∩ (Φ_emb '' child.image \ B_excl) :=
    ⟨⟨y₀, hy₀_eq⟩, ⟨mem_image_of_mem _ (mem_image_of_mem _ hx₀_reg.1.1), hy₀_eq ▸ hy₀_nB⟩⟩
  have hSlide : ∃ (Φ₁ : SmoothDiffeo4D M) (C₁ : SmoothCap4D b) (O_X1 : Set M),
      IsOpen O_X1 ∧ X_forbid ⊆ O_X1 ∧
      (∀ x ∉ Ω_room, Φ₁ x = x) ∧ (∀ x ∈ Z_slide, Φ₁ x = x) ∧ (∀ x ∈ O_X1, Φ₁ x = x) ∧
      Φ₁ (C.disc.core y₀) = F_s (WithLp.toLp 2 ![1 - ε, 0, 0, 0]) ∧
      range C₁.disc.framing = Φ₁ '' range C.disc.framing ∧
      range C₁.disc.framing ⊆ range C.disc.framing ∪ Ω_room ∧
      range C₁.disc.core = Φ₁ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C₁.disc u = Φ₁ (discCoreMap4D C.disc u)) ∧
      range C₁.disc.core ∩ (Φ_emb '' child.image \ B_excl) =
        ((range C.disc.core ∩ (Φ_emb '' child.image \ B_excl)) \ {C.disc.core y₀}) ∪ {F_s (WithLp.toLp 2 ![1 - ε, 0, 0, 0])} ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → discCoreMap4D C₁.disc u = discCoreMap4D C₁.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → discCoreMap4D C₁.disc u = discCoreMap4D C₁.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C₁.disc) (discCoreMap4D C₁.disc) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C₁.disc u = discCoreMap4D C₁.disc v → discCoreMap4D C₁.disc u = discCoreMap4D C₁.disc w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum orient C₁.disc = discSelfInterSignSum orient C.disc ∧
      ((C₁.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle] (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      p1bStep2_surfaceOrientedSign4D orient child Φ_emb (discCoreMap4D C₁.disc) y₀.1 (child.sites.planeInclusion z_tgt) ≠ 0 := by
    have hO_Zs : O_bdy ⊆ Z_slide := hO_Z.trans (subset_union_left.trans subset_union_left)
    have hK_Zs : K_obs ⊆ Z_slide := hK_Z.trans (subset_union_left.trans subset_union_left)
    rcases child.sites.mem_surface_iff.mp hx₀_reg.1.1 with ⟨z₀, hz₀_pd, hz₀_eq⟩ | ⟨q, hq_sites, t, ht_pt, ht_eq⟩
    · have hz₀_norm : ‖z₀‖ < t_rim := by
        have hex : ∃ z ∈ child.sites.puncturedDisk, child.sites.planeInclusion z = x₀ := ⟨z₀, hz₀_pd, hz₀_eq⟩
        have hch : hex.choose = z₀ := child.sites.diffeoOn_planeInclusion.injOn
          (child.sites.puncturedDisk_subset_chart hex.choose_spec.1) (child.sites.puncturedDisk_subset_chart hz₀_pd)
          (hex.choose_spec.2.trans hz₀_eq.symm)
        have hle : ‖z₀‖ ≤ ρ_need := by
          have : ρ_x0 = ‖z₀‖ := by dsimp [ρ_x0]; rw [dite_eq_left hex, hch]
          exact this ▸ le_max_right _ _
        dsimp [t_rim]; linarith only [hle, hρneed_lt_1m2ε, hε_pos]
      have hz₀_rem : z₀ ∈ child.sites.remainingPlane (closedDisk (3 / 4)) := by
        rw [child.sites.remainingPlane_iff]; intro q hq hm
        linarith [child.sites.mem_puncturedPlane_iff.mp hz₀_pd.2 q hq, closedDisk_mem.mp hm]
      obtain ⟨Φ₁, C₁, O_X1, hOX1_o, hX_OX1, hΦ₁_out, hΦ₁_Zs, hΦ₁_OX1, hΦ₁p, hFr₁, hFr₁_s, hCo₁, hCo₁_pt,
          hHit₁, hdp₁, htr₁, hnt₁, hsi₁, hgerm₁, hsign₁⟩ :=
        p1bStep3_slide_plane_to_plane_in_ball_sdiff orient C child hW_open hΦ_cd hΦ_inj hΦ_reg hChi_sub
          htrim_pos htrim_le1 hSites_trim (mem_ball_zero_iff.mpr hz₀_norm) hztgt_ball hz₀_rem hztgt_rem
          (hB_disj_pl.mono_right hPl_sub_ball1)
          hΩ_open hChi_Ω hO_open hO_bdy hO_Zs hK_Zs hX_fin hZext_disj_pl
          (hz₀_eq ▸ hp_mem_chi) (by rw [hz₀_eq, ← hy₀_eq]; exact hOther_X)
          (by rw [hz₀_eq, ← hy₀_eq]; exact hp_nX) hztgt_nX h_dp_open h_tr h_no_triple
      refine ⟨Φ₁, C₁, O_X1, hOX1_o, hX_OX1, hΦ₁_out, hΦ₁_Zs, hΦ₁_OX1,
        by rw [hy₀_eq, ← hz₀_eq, hΦ₁p, ← hz_tgt_pt], hFr₁, hFr₁_s, hCo₁, hCo₁_pt,
        by rw [hHit₁, hz₀_eq, ← hy₀_eq, ← hz_tgt_pt], hdp₁, htr₁, hnt₁, hsi₁, hgerm₁, ?_⟩
      rw [hsign₁ y₀.1 y₀.2 (by rw [discCoreMap4D_eq_core C.disc y₀, hy₀_eq, ← hz₀_eq])]
      rwa [hz₀_eq]
    · have ht_nax : t ∉ axes :=
        (child.sites.torusInclusion_axisCircles hq_sites (puncturedTorus_subset_chart ht_pt)).not.mp (ht_eq ▸ hx₀_reg.2)
      obtain ⟨w₀, hw₀, rfl⟩ : t ∈ torusParam '' (openUnitSquare \ punctureDisk.openDisk) := by
        rw [puncturedTorus_openUnitSquare]; exact ⟨ht_pt, ht_nax⟩
      obtain ⟨hB_q, hZ_q⟩ := hTor_ok q hq_sites (torusParam w₀) ht_pt ht_eq
      have hZext_disj_tor_q : Disjoint (closure Z_slide)
          (Φ_emb '' (child.parametrization '' (child.sites.torusInclusion q ''
            (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))) := by
        rw [closure_union, closure_union, hKext_cpt.isClosed.closure_eq, hPar_cpt.isClosed.closure_eq,
          disjoint_union_left, disjoint_union_left]
        have hD_src : ∀ w ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2), torusParam w ∈ torusChartSource :=
          fun w hw ⟨a, ha, hEq⟩ => hw.2 ⟨a, ha, torusParam_eq_of_interior
            (openUnitSquare_subset (punctureDisk_mem_openUnitSquare ((closedDisk_mem.mp ha).trans (by norm_num)))) hw.1 hEq⟩
        have hTor_sub_reg : Φ_emb '' (child.parametrization '' (child.sites.torusInclusion q ''
            (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2))))) ⊆
            Φ_emb '' (child.parametrization '' child.sites.regularInterior) := by
          rintro _ ⟨_, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, rfl⟩
          have hsrc := hD_src w hw
          have hax : torusParam w ∉ axes := by
            have hav := torusParam_avoids_axes hw.1; rintro (h1 | h2) <;> [exact hav.1 h1; exact hav.2 h2]
          exact mem_image_of_mem _ (mem_image_of_mem _
            ⟨child.sites.torusInclusion_mem_interior hq_sites hsrc,
             (child.sites.torusInclusion_axisCircles hq_sites hsrc).not.mpr hax⟩)
        refine ⟨⟨hZ_q, disjoint_left.mpr ?_⟩, hPar_disj_chiInt.mono_right (hTor_sub_reg.trans hChiReg_sub_int)⟩
        rintro y ⟨z, hz, rfl⟩ ⟨_, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, hEq⟩
        have hsrc_w := hD_src w hw
        have hsurf_w := child.sites.torusInclusion_mem_surface hq_sites hsrc_w
        have hchi := (hChi_iff0 z (hWs_sub (hcl_δ0_O z hz.1).1)).mp (hEq ▸ mem_image_of_mem _ (mem_image_of_mem _ hsurf_w))
        rw [hSlice z (hcl_δ0_O z hz.1).1 hchi.2.1 hchi.2.2] at hEq
        have hrot_norm : ‖toComplex (-z 1) (z 0)‖ ≥ t_rim := by
          have hz0 : t_rim ≤ z 0 := hz.2
          have h1 : t_rim ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2 := by nlinarith only [hz0, htrim_pos, sq_nonneg (z 1)]
          have h2 : ‖toComplex (-z 1) (z 0)‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; simp [toComplex]; ring
          nlinarith only [h1, h2, norm_nonneg (toComplex (-z 1) (z 0)), htrim_pos]
        have hrot_src : toComplex (-z 1) (z 0) ∈ child.sites.planeChartSource := by
          rw [HandleSites.planeChartSource, child.sites.remainingPlane_iff]
          intro q' hq' hm
          have hlt := hSites_trim q' hq' _ (ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr ((closedDisk_mem.mp hm).trans (by norm_num))))
          linarith only [hlt, hrot_norm]
        have hrot_surf : child.sites.planeInclusion (toComplex (-z 1) (z 0)) ∈ child.sites.surface :=
          (child.sites.planeInclusion_mem_surface_iff hrot_src).mpr (mem_closedUnitDisk_iff.mpr (by
            have h2 : ‖toComplex (-z 1) (z 0)‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply]; simp [toComplex]; ring
            nlinarith only [h2, hchi.1, norm_nonneg (toComplex (-z 1) (z 0))]))
        have hEq' : Φ_emb (child.parametrization (child.sites.planeInclusion (toComplex (-z 1) (z 0)))) =
            Φ_emb (child.parametrization (child.sites.torusInclusion q (torusParam w))) := by
          refine Eq.trans ?_ hEq.symm
          have hc := p1bStep2_c2e4_symm_coords (WithLp.toLp 2 ![-z 1, z 0, 0, 0])
          change Φ_emb (child.chart (child.sites.planeInclusion (toComplex (-z 1) (z 0)), 0)) =
            Φ_emb (child.chart (child.sites.planeInclusion (complexTwoToEuc4CLE_A8.symm _).1,
              (complexTwoToEuc4CLE_A8.symm _).2))
          rw [hc.1, hc.2]; rfl
        have h1 := hΦ_inj (hChi_sub (mem_image_of_mem _ hrot_surf)) (hChi_sub (mem_image_of_mem _ hsurf_w)) hEq'
        have h2 := child.embeddingOn_parametrization.injOn hrot_surf hsurf_w h1
        obtain ⟨u, hu_s, hu_pl, _⟩ := child.sites.exists_seam_coordinates hq_sites hrot_src hsrc_w h2
        have hlt := hSites_trim q hq_sites (q.parametrize u)
          ⟨u, closedDisk_mem.mpr (openSeamAnnulus_closedSeamAnnulus hu_s).2, rfl⟩
        rw [← hu_pl] at hlt; linarith only [hlt, hrot_norm]
      let q_pt := Φ_emb (child.parametrization (child.sites.planeInclusion z_tgt))
      have hpq_ne : C.disc.core y₀ ≠ q_pt := fun hEq =>
        (hcl_δ0_O _ h1mε_cl).2.2 ⟨y₀, hEq.trans hz_tgt_pt.symm⟩
      obtain ⟨θ, Φa, Ca, O_Xa, hθ_unit, hmid_nX, hOXa_o, hX_OXa, hΦa_out, hΦa_Zs, hΦa_OXa, hΦap,
          hFra, hFra_s, hCoa, hCoa_pt, hHita, hdpa, htra, hnta, hsia, hgerma, hsigna⟩ :=
        p1bStep3_slide_torus_to_seam_sdiff orient C child hW_open hΦ_cd hΦ_inj hΦ_reg hChi_sub hq_sites
          hw₀.1 hw₀.2 hB_q hΩ_open hChi_Ω hO_open hO_bdy hO_Zs hK_Zs
          (hX_fin.union (finite_singleton q_pt)) hZext_disj_tor_q
          (ht_eq ▸ hp_mem_chi) (by rw [ht_eq, ← hy₀_eq]; exact hOther_X.trans subset_union_left)
          (by rw [ht_eq, ← hy₀_eq]; exact fun h => h.elim hp_nX hpq_ne) h_dp_open h_tr h_no_triple
      let z_mid : ℂ := q.parametrize θ
      have hzmid_ball : z_mid ∈ ball (0 : ℂ) t_rim := mem_ball_zero_iff.mpr
        (hSites_trim q hq_sites z_mid (ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr (by
          rw [ScaledDisk.op_parametrize, mem_sphere_zero_iff_norm.mp hθ_unit]; norm_num))))
      have hzmid_rem : z_mid ∈ child.sites.remainingPlane (closedDisk (3 / 4)) := by
        have hpd := child.sites.circle_mem_puncturedDisk hq_sites hθ_unit
        rw [child.sites.remainingPlane_iff]; intro q' hq' hm
        linarith [child.sites.mem_puncturedPlane_iff.mp hpd.2 q' hq', closedDisk_mem.mp hm]
      have hmid_mem : Φ_emb (child.parametrization (child.sites.planeInclusion z_mid)) ∈
          range Ca.disc.core ∩ (Φ_emb '' child.image \ B_excl) := by rw [hHita]; exact Or.inr rfl
      have hOthera : (range Ca.disc.core ∩ (Φ_emb '' child.image \ B_excl)) \
          {Φ_emb (child.parametrization (child.sites.planeInclusion z_mid))} ⊆ X_forbid := by
        rw [hHita]; rintro y ⟨(hy | rfl), hne⟩
        · exact hOther_X (by rw [hy₀_eq, ← ht_eq]; exact hy)
        · exact (hne rfl).elim
      obtain ⟨Φb, Cb, O_Xb, hOXb_o, hX_OXb, hΦb_out, hΦb_Zs, hΦb_OXb, hΦbp, hFrb, hFrb_s, hCob, hCob_pt,
          hHitb, hdpb, htrb, hntb, hsib, hgermb, hsignb⟩ :=
        p1bStep3_slide_plane_to_plane_in_ball_sdiff orient Ca child hW_open hΦ_cd hΦ_inj hΦ_reg hChi_sub
          htrim_pos htrim_le1 hSites_trim hzmid_ball hztgt_ball hzmid_rem hztgt_rem
          (hB_disj_pl.mono_right hPl_sub_ball1)
          hΩ_open hChi_Ω hO_open hO_bdy hO_Zs hK_Zs hX_fin hZext_disj_pl
          hmid_mem hOthera (fun h => hmid_nX (Or.inl h)) hztgt_nX hdpa htra hnta
      refine ⟨Φa.trans Φb, Cb, O_Xa ∩ O_Xb, hOXa_o.inter hOXb_o,
        subset_inter (subset_union_left.trans hX_OXa) hX_OXb,
        fun x hx => by change Φb (Φa x) = x; rw [hΦa_out x hx, hΦb_out x hx],
        fun x hx => by change Φb (Φa x) = x; rw [hΦa_Zs x hx, hΦb_Zs x hx],
        fun x hx => by change Φb (Φa x) = x; rw [hΦa_OXa x hx.1, hΦb_OXb x hx.2],
        by change Φb (Φa (C.disc.core y₀)) = _; rw [hy₀_eq, ← ht_eq, hΦap, hΦbp, ← hz_tgt_pt],
        by rw [hFrb, hFra, ← image_comp]; rfl,
        hFrb_s.trans (union_subset hFra_s subset_union_right),
        by rw [hCob, hCoa, ← image_comp]; rfl,
        fun u => by change discCoreMap4D Cb.disc u = Φb (Φa (discCoreMap4D C.disc u)); rw [hCob_pt u, hCoa_pt u],
        ?_, hdpb, htrb, hntb, hsib.trans hsia, hgermb.trans hgerma, ?_⟩
      · rw [hHitb, hHita, ← hz_tgt_pt, hy₀_eq, ← ht_eq]
        ext y; simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
        constructor
        · rintro (⟨(⟨hy, hnp⟩ | rfl), hnm⟩ | rfl)
          · exact Or.inl ⟨hy, hnp⟩
          · exact (hnm rfl).elim
          · exact Or.inr rfl
        · rintro (⟨hy, hnp⟩ | rfl)
          · refine Or.inl ⟨Or.inl ⟨hy, hnp⟩, fun h => hmid_nX (Or.inl (h ▸ hOther_X (by rw [hy₀_eq, ← ht_eq]; exact ⟨hy, hnp⟩)))⟩
          · exact Or.inr rfl
      · have hCa_u : discCoreMap4D Ca.disc y₀.1 = Φ_emb (child.parametrization (child.sites.planeInclusion z_mid)) := by
          rw [hCoa_pt, discCoreMap4D_eq_core C.disc y₀, hy₀_eq, ← ht_eq, hΦap]
        rw [hsignb y₀.1 y₀.2 hCa_u, hsigna y₀.1 y₀.2 (by rw [discCoreMap4D_eq_core C.disc y₀, hy₀_eq, ← ht_eq])]
        rwa [ht_eq]
  obtain ⟨Φ₁, C₁, O_X1, hOX1_o, hX_OX1, hΦ₁_out, hΦ₁_Zs, hΦ₁_OX1, hΦ₁p, hFr₁, hFr₁_s, hCo₁, hCo₁_pt,
      hHit₁, hdp₁, htr₁, hnt₁, hsi₁, hgerm₁, hsign₁⟩ := hSlide
  have hC₁_y0 : C₁.disc.core y₀ = F_s (WithLp.toLp 2 ![1 - ε, 0, 0, 0]) := by
    rw [← discCoreMap4D_eq_core C₁.disc y₀, hCo₁_pt, discCoreMap4D_eq_core C.disc y₀, hΦ₁p]
  have hC₁_uniq : ∀ v : ClosedD2, C₁.disc.core v = C₁.disc.core y₀ → v = y₀ := fun v hv => by
    have h1 : Φ₁ (C.disc.core v) = Φ₁ (C.disc.core y₀) := by
      rw [← discCoreMap4D_eq_core C.disc v, ← discCoreMap4D_eq_core C.disc y₀, ← hCo₁_pt, ← hCo₁_pt,
        discCoreMap4D_eq_core C₁.disc v, discCoreMap4D_eq_core C₁.disc y₀, hv]
    exact hy₀_uniq v (Φ₁.injective h1)
  have hSeg_core : ∀ x ∈ Icc (1 - 60 * ε) (1 + 60 * ε),
      F_s (WithLp.toLp 2 ![x, 0, 0, 0]) ∈ range C₁.disc.core → x = 1 - ε := fun x hx hm => by
    by_cases hge : t_rim ≤ x
    · exfalso
      have hK : F_s (WithLp.toLp 2 ![x, 0, 0, 0]) ∈ K_ext := ⟨WithLp.toLp 2 ![x, 0, 0, 0], ⟨hSeg_cl x hx, hge⟩, rfl⟩
      rw [hCo₁] at hm; rcases hm with ⟨y, hyC, hEq⟩
      have hfix : Φ₁ (F_s (WithLp.toLp 2 ![x, 0, 0, 0])) = F_s (WithLp.toLp 2 ![x, 0, 0, 0]) :=
        hΦ₁_Zs _ (Or.inl (Or.inr hK))
      exact disjoint_left.mp hKext_disj_C hK ((Φ₁.injective (hEq.trans hfix.symm)) ▸ hyC)
    · push Not at hge
      have hchi : F_s (WithLp.toLp 2 ![x, 0, 0, 0]) ∈ Φ_emb '' child.image \ B_excl := by
        rw [hChi_iff _ (hcl_δ0_O _ (hSeg_cl x hx)).1]
        have hx0 : 0 ≤ x := by linarith [hx.1, hε_lt]
        have hx1 : x ≤ 1 := by dsimp [t_rim] at hge; linarith only [hge, hε_pos]
        exact ⟨by change x ^ 2 + 0 ^ 2 ≤ 1; nlinarith only [hx0, hx1], rfl, rfl⟩
      have hmem : F_s (WithLp.toLp 2 ![x, 0, 0, 0]) ∈ range C₁.disc.core ∩ (Φ_emb '' child.image \ B_excl) := ⟨hm, hchi⟩
      rw [hHit₁] at hmem
      rcases hmem with ⟨⟨hC, _⟩, _⟩ | hEq
      · exact ((hcl_δ0_O _ (hSeg_cl x hx)).2.2 hC).elim
      · exact congrArg (fun q : Euc4 => q 0) ((hleft _ (hcl_δ0_O _ (hSeg_cl x hx)).1).symm.trans
          ((congrArg inv_s hEq).trans (hleft _ (hcl_δ0_O _ h1mε_cl).1)))
  have hC₁_sign : manifoldTransverseSign4D orient (discCoreMap4D C₁.disc)
      (fun u => F_s (euc2ProdToEuc4 (u, 0))) y₀.1 (WithLp.toLp 2 ![1 - ε, 0]) ≠ 0 := by
    let rot90 : Euc2 → Euc2 := fun u => WithLp.toLp 2 ![-u 1, u 0]
    let F_pl : Euc2 → M := fun u => p1bStep2_planeChartMap child Φ_emb (euc2ProdToEuc4 (u, 0))
    have hrot_at : rot90 (WithLp.toLp 2 ![1 - ε, 0]) = complexToEuc2CLE_A8 z_tgt := by
      ext i; fin_cases i <;> simp [rot90, z_tgt, complexToEuc2CLE_A8, toComplex]
    have hev_slice : (fun u => F_s (euc2ProdToEuc4 (u, 0))) =ᶠ[𝓝 (WithLp.toLp 2 ![1 - ε, 0])] (F_pl ∘ rot90) := by
      have hO : IsOpen ((fun u : Euc2 => euc2ProdToEuc4 (u, 0)) ⁻¹' W_s) :=
        hWs_o.preimage (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
      have h0 : (WithLp.toLp 2 ![1 - ε, (0 : ℝ)] : Euc2) ∈ (fun u : Euc2 => euc2ProdToEuc4 (u, 0)) ⁻¹' W_s := by
        change euc2ProdToEuc4 (WithLp.toLp 2 ![1 - ε, 0], 0) ∈ W_s
        have hEq : euc2ProdToEuc4 (WithLp.toLp 2 ![1 - ε, 0], 0) = WithLp.toLp 2 ![1 - ε, 0, 0, 0] := by ext i; fin_cases i <;> rfl
        rw [hEq]; exact (hcl_δ0_O _ h1mε_cl).1
      filter_upwards [hO.mem_nhds h0] with u hu
      rw [hSlice _ hu rfl rfl]; rfl
    have hztgt_src : z_tgt ∈ child.sites.planeChartSource := by
      rw [HandleSites.planeChartSource, child.sites.remainingPlane_iff]
      intro q hq hm; exact child.sites.remainingPlane_iff.mp hztgt_rem q hq (closedDisk_mem.mpr ((closedDisk_mem.mp hm).trans (by norm_num)))
    rw [p1bStep2_surfaceOrientedSign4D_plane orient child Φ_emb _ y₀.1 hztgt_src] at hsign₁
    obtain ⟨W_pl, _, r_pl, hr_pl, hWpl_o, _, hFpl_cd, _, _, _, _, _, hBox_pl⟩ :=
      p1bStep2_framedSurface_planeChart child hW_open hΦ_cd hΦ_inj hΦ_reg hChi_sub
        (isCompact_singleton (x := complexToEuc2CLE_A8 z_tgt))
        (fun u hu => by rw [mem_singleton_iff.mp hu, complexToEuc2CLE_A8.symm_apply_apply]; exact hztgt_src)
        (fun u hu => by
          rw [mem_singleton_iff.mp hu, ← complexToEuc2CLE_A8_symm_norm, complexToEuc2CLE_A8.symm_apply_apply, hztgt_norm]; linarith)
    have hFpl_at : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ F_pl (complexToEuc2CLE_A8 z_tgt) :=
      ContMDiffAt.comp (g := p1bStep2_planeChartMap child Φ_emb) (f := fun u : Euc2 => euc2ProdToEuc4 (u, 0))
        (complexToEuc2CLE_A8 z_tgt)
        (hFpl_cd.contMDiffAt (hWpl_o.mem_nhds (hBox_pl _ rfl 0 (by simpa using hr_pl))))
        (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp _ (contDiffAt_id.prodMk contDiffAt_const)).contMDiffAt
    have hFpl_diff : DifferentiableAt ℝ (chartAt Euc4 (F_pl (rot90 (WithLp.toLp 2 ![1 - ε, 0]))) ∘ F_pl)
        (rot90 (WithLp.toLp 2 ![1 - ε, 0])) := by
      rw [hrot_at]
      exact (contMDiffAt_iff_contDiffAt.mp ((contMDiffOn_chart.contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ hFpl_at)).differentiableAt (by simp)
    have hrot_fd : HasFDerivAt rot90
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i : Fin 2 =>
            match i with
            | ⟨0, _⟩ => -(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
            | ⟨1, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) (WithLp.toLp 2 ![1 - ε, 0]) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp _ (hasFDerivAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.neg
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have hdet_rot : LinearMap.det (fderiv ℝ rot90 (WithLp.toLp 2 ![1 - ε, 0])).toLinearMap = 1 := by
      let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two, hrot_fd.fderiv]
      have hE (L : Euc2 →ₗ[ℝ] Euc2) (i j : Fin 2) : LinearMap.toMatrix b2 b2 L i j = (L (b2 j)) i := by
        rw [LinearMap.toMatrix_apply]; simp [b2]
      simp [hE, b2, EuclideanSpace.basisFun_apply]
    have hEq_s : discCoreMap4D C₁.disc y₀.1 = F_s (euc2ProdToEuc4 (WithLp.toLp 2 ![1 - ε, 0], 0)) := by
      rw [discCoreMap4D_eq_core C₁.disc y₀, hC₁_y0]; rfl
    have hEq_p : discCoreMap4D C₁.disc y₀.1 = F_pl (complexToEuc2CLE_A8 z_tgt) := by
      rw [hEq_s, hev_slice.eq_of_nhds, Function.comp_apply, hrot_at]
    rw [← manifoldTransverseSign4D_swap orient hEq_s,
      p1bStep2_manifoldTransverseSign4D_congr_nhds orient hev_slice EventuallyEq.rfl,
      manifoldTransverseSign4D_comp_diffeo_left orient hFpl_diff hrot_fd.differentiableAt (by rw [hdet_rot]; norm_num),
      hdet_rot, hrot_at, manifoldTransverseSign4D_swap orient hEq_p]
    simpa [F_pl] using hsign₁
  obtain ⟨Φ₂, C₂, O_X2, y_pos, y_neg, θ_pos, θ_neg, w_pos, w_neg,
      hOX2_o, hX_OX2, hΦ₂_out, hΦ₂_Z, hΦ₂_OX2, hFr₂, hFr₂_s, hCo₂, hCo₂_pt,
      hdp₂, htr₂, hnt₂, hsi₂, hgerm₂, hChild₂, hypos_o, hyneg_o, hy_ne,
      hθpos_lt, hθneg_lt, hwpos_pos, hwpos_lt, hwneg_gt, hwneg_neg,
      hypos_par, hyneg_par, hq_ne, hqp_nC₁, hqn_nC₁, huniq_pos, huniq_neg, hParent₂,
      hsgn_pos_ne, hsgn_neg_eq⟩ :=
    p1bStep2_flat_seam_pushOff_model orient C₁ hWs_o hFWs_o hFs_cd hinvs_cd hleft hright
      hε_pos hε_lt (by norm_num : (0 : ℝ) < 1 / 16) hΩ_open hO_open hO_bdy hO_Z hK_Z hX_fin
      hChi_iff hPar_iff hy₀_open hC₁_y0 hC₁_uniq hC₁_sign
      (fun x hx => (hcl_δ0_O _ (hSeg_cl x hx)).1)
      (fun x hx => (hcl_δ0_O _ (hSeg_cl x hx)).2.1.1.1)
      (fun x hx => (hcl_δ0_O _ (hSeg_cl x hx)).2.1.1.2)
      (fun x hx => (hcl_δ0_O _ (hSeg_cl x hx)).2.1.2)
      hSeg_core hdp₁ htr₁ hnt₁
  have hPar_C1_eq : range C₁.disc.core ∩ Φ_emb '' parent.image = range C.disc.core ∩ Φ_emb '' parent.image := by
    rw [hCo₁]; ext y; constructor
    · rintro ⟨⟨a, haC, rfl⟩, hyP⟩
      have hfix := hΦ₁_Zs (Φ₁ a) (Or.inr hyP)
      exact ⟨Φ₁.injective hfix.symm ▸ haC, hyP⟩
    · rintro ⟨hyC, hyP⟩; exact ⟨⟨y, hyC, hΦ₁_Zs y (Or.inr hyP)⟩, hyP⟩
  have hTor_pos := p1bStep2_seamChart_parentParam_to_torus orient parent hW_open hΦ_cd hΦ_inj hΦ_reg hPar_sub o
    (α := discCoreMap4D C₂.disc) (u₀ := y_pos.1) hθpos_lt hwpos_pos.ne'
    (by rw [abs_of_pos hwpos_pos]; exact hwpos_lt)
    (by rw [discCoreMap4D_eq_core C₂.disc y_pos]; exact hypos_par)
  dsimp only at hTor_pos; simp only [hwpos_pos, ↓reduceIte] at hTor_pos
  have hTor_neg := p1bStep2_seamChart_parentParam_to_torus orient parent hW_open hΦ_cd hΦ_inj hΦ_reg hPar_sub o
    (α := discCoreMap4D C₂.disc) (u₀ := y_neg.1) hθneg_lt hwneg_neg.ne
    (by rw [abs_of_neg hwneg_neg]; linarith only [hwneg_gt])
    (by rw [discCoreMap4D_eq_core C₂.disc y_neg]; exact hyneg_par)
  dsimp only at hTor_neg; simp only [not_lt.mpr hwneg_neg.le, ↓reduceIte] at hTor_neg
  let s_p : ℝ := 1 / 4 + θ_pos / (2 * π)
  let w_p : ℂ := match o.2 with | .first => toComplex s_p w_pos | .second => toComplex w_pos s_p
  let s_n : ℝ := 1 / 4 + θ_neg / (2 * π)
  let w_n : ℂ := match o.2 with | .first => toComplex s_n (w_neg + 1) | .second => toComplex (w_neg + 1) s_n
  refine ⟨Φ₁.trans Φ₂, C₂, O_X1 ∩ O_X2, y_pos, y_neg,
    parent.sites.torusInclusion o.1.1 (torusParam w_p), parent.sites.torusInclusion o.1.1 (torusParam w_n),
    hOX1_o.inter hOX2_o, subset_inter hX_OX1 hX_OX2,
    fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_out x hx, hΦ₂_out x hx],
    fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_Zs x (Or.inl (Or.inl hx)), hΦ₂_Z x hx],
    fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_OX1 x hx.1, hΦ₂_OX2 x hx.2],
    by rw [hFr₂, hFr₁, ← image_comp]; rfl,
    hFr₂_s.trans (union_subset hFr₁_s subset_union_right),
    by rw [hCo₂, hCo₁, ← image_comp]; rfl,
    fun u => by change discCoreMap4D C₂.disc u = Φ₂ (Φ₁ (discCoreMap4D C.disc u)); rw [hCo₂_pt u, hCo₁_pt u],
    hdp₂, htr₂, hnt₂, hsi₂.trans hsi₁, hgerm₂.trans hgerm₁, ?_,
    hypos_o, hyneg_o, hy_ne, hTor_pos.2.1, hTor_neg.2.1,
    hypos_par.trans hTor_pos.2.2.1.symm, hyneg_par.trans hTor_neg.2.2.1.symm, hq_ne,
    hPar_C1_eq ▸ hqp_nC₁, hPar_C1_eq ▸ hqn_nC₁, huniq_pos, huniq_neg, hPar_C1_eq ▸ hParent₂, ?_, ?_⟩
  · rw [hChild₂, hHit₁]
    ext y; simp only [Set.mem_sdiff, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨(⟨hy, hnp⟩ | rfl), hne⟩
      · exact ⟨hy, hnp⟩
      · exact (hne rfl).elim
    · rintro ⟨hy, hnp⟩
      refine ⟨Or.inl ⟨hy, hnp⟩, fun hEq => ?_⟩
      exact (hcl_δ0_O _ h1mε_cl).2.2 (hEq ▸ hy.1)
  · cases h2 : o.2 <;>
    · dsimp only [w_p, s_p]; simp only [h2] at hTor_pos ⊢; rw [hTor_pos.2.2.2]
      exact mul_ne_zero (by norm_num) hsgn_pos_ne
  · cases h2 : o.2 <;>
    · dsimp only [w_n, s_n, w_p, s_p]; simp only [h2] at hTor_pos hTor_neg ⊢
      rw [hTor_neg.2.2.2, hTor_pos.2.2.2, hsgn_neg_eq]; ring

end BoundaryExcludingPushOff

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_outletDisk_compressNormal_bdy_into_open
#print axioms Poincare4DModern.Core.p1bStep3_pushOff_childFramedSurface_to_parent_sdiff
