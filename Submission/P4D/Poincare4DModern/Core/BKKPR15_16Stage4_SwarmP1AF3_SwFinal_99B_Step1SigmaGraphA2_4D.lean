/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1SigmaGraphA_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Step 1 Slice A3a2: First-Coord Graph Inversion (`SwFinal_99B_Step1SigmaGraphA2_4D`)
Zero-`SwFinal_99B`-dependency `T₀` inversion for `h_core : Euc 2 → Euc4` near `r = 1`. -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SigmaGraphEucA2

/-- First-coordinate fiberwise diffeomorphism inversion `T₀` of `h_core : Euc 2 → Euc4`. -/
theorem s1sg_T0_invert_firstCoord
    {c₁ δ_r ε_req : ℝ} (hδr0 : 0 < δ_r) (hεreq0 : 0 < ε_req)
    (h_core : Euc 2 → Euc4)
    (h_cd : ContDiffOn ℝ ∞ h_core {q : Euc 2 | |q 0| < 3 / 16 ∧ |q 1 - 1| < δ_r})
    (h_bdy : ∀ s₁ : ℝ, |s₁| < 3 / 16 → h_core (WithLp.toLp 2 ![s₁, 1]) = WithLp.toLp 2 ![s₁, c₁, 1, 0])
    (h_cr_pos : ∀ s₁ : ℝ, |s₁| ≤ 23 / 128 → 0 < -(deriv (fun r : ℝ => h_core (WithLp.toLp 2 ![s₁, r]) 2) 1)) :
    let c_r : ℝ → ℝ := fun s₁ => -(deriv (fun r : ℝ => h_core (WithLp.toLp 2 ![s₁, r]) 2) 1)
    ∃ (c_min c_max M_all δ_u : ℝ) (u_of : ℝ × ℝ → ℝ),
      0 < c_min ∧ 1 ≤ c_max ∧ 1 ≤ M_all ∧ 0 < δ_u ∧ δ_u < δ_r ∧
      (∀ s₁ : ℝ, |s₁| ≤ 23 / 128 → c_min ≤ c_r s₁ ∧ c_r s₁ ≤ c_max) ∧
      (∀ s₁ r : ℝ, |s₁| ≤ 23 / 128 → |r - 1| ≤ δ_u →
        ∀ (k : Fin 4) (j : Fin 2),
          |fderiv ℝ (fun x : Euc 2 => h_core x k) (WithLp.toLp 2 ![s₁, r]) (EuclideanSpace.single j (1 : ℝ))| ≤ M_all) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ_u ∧
        ∀ s r : ℝ, |s| ≤ 23 / 128 → |r - 1| ≤ δ →
          |h_core (WithLp.toLp 2 ![s, r]) 0 - s| ≤ ε ∧
          |h_core (WithLp.toLp 2 ![s, r]) 1 - c₁| ≤ ε ∧
          |h_core (WithLp.toLp 2 ![s, r]) 2 - 1| ≤ ε ∧
          |h_core (WithLp.toLp 2 ![s, r]) 3| ≤ ε ∧
          |fderiv ℝ (fun x : Euc 2 => h_core x 0) (WithLp.toLp 2 ![s, r]) (EuclideanSpace.single 0 (1 : ℝ)) - 1| ≤ ε ∧
          |fderiv ℝ (fun x : Euc 2 => h_core x 2) (WithLp.toLp 2 ![s, r]) (EuclideanSpace.single 0 (1 : ℝ))| ≤ ε ∧
          |fderiv ℝ (fun x : Euc 2 => h_core x 2) (WithLp.toLp 2 ![s, r]) (EuclideanSpace.single 1 (1 : ℝ)) + c_r s| ≤ ε) ∧
      ContDiff ℝ ∞ u_of ∧
      (∀ w₀ : ℝ, |w₀| ≤ 11 / 64 → u_of (w₀, 1) = w₀) ∧
      (∀ w₀ r : ℝ, |w₀| ≤ 5 / 32 + 1 / 128 → |r - 1| ≤ δ_u / 2 →
        |u_of (w₀, r)| ≤ 11 / 64 ∧ h_core (WithLp.toLp 2 ![u_of (w₀, r), r]) 0 = w₀ ∧
        |u_of (w₀, r) - w₀| ≤ min (1 / 128) ε_req) ∧
      (∀ s₁ r : ℝ, |s₁| ≤ 11 / 64 → |r - 1| ≤ δ_u / 2 →
        u_of (h_core (WithLp.toLp 2 ![s₁, r]) 0, r) = s₁) := by
  classical
  intro c_r
  let Ω : Set (Euc 2) := {q : Euc 2 | |q 0| < 3 / 16 ∧ |q 1 - 1| < δ_r}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs continuous_const)
  let mk2 (s r : ℝ) : Euc 2 := WithLp.toLp 2 ![s, r]
  have hmk2_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => mk2 p.1 p.2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i => by fin_cases i; exact contDiff_fst; exact contDiff_snd)
  let pr2 (i : Fin 2) (q : Euc 2) : ℝ := q i
  let e2 (j : Fin 2) : Euc 2 := EuclideanSpace.single j (1 : ℝ)
  have hD_f (k : Fin 4) (j : Fin 2) :
      ContinuousOn (fun q : Euc 2 => fderiv ℝ (fun x : Euc 2 => h_core x k) q (e2 j)) Ω :=
    (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffOn.comp h_cd (fun _ _ => Set.mem_univ _)).continuousOn_fderiv_of_isOpen
      hΩ_open (by simp)).clm_apply continuousOn_const
  have hpart_eq (k : Fin 4) (s r : ℝ) (hmem : mk2 s r ∈ Ω) :
      deriv (fun t : ℝ => h_core (mk2 t r) k) s = fderiv ℝ (fun x : Euc 2 => h_core x k) (mk2 s r) (e2 0) ∧
      deriv (fun t : ℝ => h_core (mk2 s t) k) r = fderiv ℝ (fun x : Euc 2 => h_core x k) (mk2 s r) (e2 1) := by
    have hda : DifferentiableAt ℝ (fun x : Euc 2 => h_core x k) (mk2 s r) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffOn.comp h_cd (fun _ _ => Set.mem_univ _)).differentiableOn
        (by simp)).differentiableAt (hΩ_open.mem_nhds hmem)
    constructor
    · have h1 : HasDerivAt (fun t : ℝ => mk2 t r) (e2 0) s := by
        have hEq : (fun t : ℝ => mk2 t r) = fun t : ℝ => mk2 0 r + t • e2 0 := by
          funext t; ext i; fin_cases i <;> simp [mk2, e2, EuclideanSpace.single]
        rw [hEq]; simpa using ((hasDerivAt_id s).smul_const (e2 0)).const_add (mk2 0 r)
      exact (hda.hasFDerivAt.comp_hasDerivAt s h1).deriv
    · have h1 : HasDerivAt (fun t : ℝ => mk2 s t) (e2 1) r := by
        have hEq : (fun t : ℝ => mk2 s t) = fun t : ℝ => mk2 s 0 + t • e2 1 := by
          funext t; ext i; fin_cases i <;> simp [mk2, e2, EuclideanSpace.single]
        rw [hEq]; simpa using ((hasDerivAt_id r).smul_const (e2 1)).const_add (mk2 s 0)
      exact (hda.hasFDerivAt.comp_hasDerivAt r h1).deriv
  have hcr_cont : ContinuousOn c_r (Icc (-(23 / 128 : ℝ)) (23 / 128)) := by
    have hEq : Set.EqOn c_r (fun s => -(fderiv ℝ (fun x : Euc 2 => h_core x 2) (mk2 s 1) (e2 1)))
        (Icc (-(23 / 128 : ℝ)) (23 / 128)) := fun s hs => by
      have hm : mk2 s 1 ∈ Ω := ⟨by change |s| < 3 / 16; linarith [abs_le.mpr hs], by change |(1 : ℝ) - 1| < δ_r; simpa⟩
      dsimp only [c_r]; rw [(hpart_eq 2 s 1 hm).2]
    exact (((hD_f 2 1).comp (hmk2_cd.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun s hs => ⟨by change |s| < 3 / 16; linarith [abs_le.mpr hs], by change |(1 : ℝ) - 1| < δ_r; simpa⟩)).neg).congr hEq
  obtain ⟨s_min, hsmin_mem, hsmin_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num)) hcr_cont
  let c_min : ℝ := c_r s_min
  have hcmin_pos : 0 < c_min := h_cr_pos s_min (abs_le.mpr hsmin_mem)
  obtain ⟨s_max_c, _, hsmax_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num)) hcr_cont
  let c_max : ℝ := max 1 (c_r s_max_c)
  let d₀ : ℝ := δ_r / 2
  have hd0_pos : 0 < d₀ := half_pos hδr0
  let K_box : Set (Euc 2) := {q : Euc 2 | |q 0| ≤ 23 / 128 ∧ |q 1 - 1| ≤ d₀}
  have hKbox_sub : K_box ⊆ Ω := fun q hq => ⟨hq.1.trans_lt (by norm_num), hq.2.trans_lt (by dsimp only [d₀]; linarith)⟩
  have hKbox_cpt : IsCompact K_box := by
    have hEq : K_box = (fun p : ℝ × ℝ => mk2 p.1 p.2) '' (Icc (-(23 / 128 : ℝ)) (23 / 128) ×ˢ Icc (1 - d₀) (1 + d₀)) := by
      ext q; constructor
      · intro hq; refine ⟨(q 0, q 1), ⟨abs_le.mp hq.1, by have := abs_le.mp hq.2; exact ⟨by linarith, by linarith⟩⟩, ?_⟩
        ext i; fin_cases i <;> rfl
      · rintro ⟨⟨s, r⟩, ⟨hs, hr⟩, rfl⟩
        exact ⟨by change |s| ≤ _; exact abs_le.mpr hs, by change |r - 1| ≤ _; exact abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩
    rw [hEq]; exact (isCompact_Icc.prod isCompact_Icc).image hmk2_cd.continuous
  have hBnd_ex (p : Fin 4 × Fin 2) : ∃ M : ℝ, 1 ≤ M ∧
      ∀ q ∈ K_box, |fderiv ℝ (fun x : Euc 2 => h_core x p.1) q (e2 p.2)| ≤ M := by
    have hne : K_box.Nonempty := ⟨mk2 0 1, by change |(0 : ℝ)| ≤ _; norm_num, by change |(1 : ℝ) - 1| ≤ _; simpa using hd0_pos.le⟩
    obtain ⟨q₀, _, hq₀⟩ := hKbox_cpt.exists_isMaxOn hne ((hD_f p.1 p.2).mono hKbox_sub).abs
    exact ⟨max 1 |fderiv ℝ (fun x : Euc 2 => h_core x p.1) q₀ (e2 p.2)|,
      le_max_left _ _, fun q hq => (hq₀ hq).trans (le_max_right _ _)⟩
  choose M_p hMp1 hMp_le using hBnd_ex
  let M_all : ℝ := (Finset.univ : Finset (Fin 4 × Fin 2)).sup' ⟨(0, 0), Finset.mem_univ _⟩ M_p
  have hMall1 : 1 ≤ M_all := (hMp1 (0, 0)).trans (Finset.le_sup' M_p (Finset.mem_univ (0, 0)))
  have hMall_le (s r : ℝ) (hs : |s| ≤ 23 / 128) (hr : |r - 1| ≤ d₀) (k : Fin 4) (j : Fin 2) :
      |fderiv ℝ (fun x : Euc 2 => h_core x k) (mk2 s r) (e2 j)| ≤ M_all :=
    (hMp_le (k, j) (mk2 s r) ⟨hs, hr⟩).trans (Finset.le_sup' M_p (Finset.mem_univ (k, j)))
  have hUnif (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ d₀ ∧
      ∀ s r : ℝ, |s| ≤ 23 / 128 → |r - 1| ≤ δ →
        |h_core (mk2 s r) 0 - s| ≤ ε ∧ |h_core (mk2 s r) 1 - c₁| ≤ ε ∧
        |h_core (mk2 s r) 2 - 1| ≤ ε ∧ |h_core (mk2 s r) 3| ≤ ε ∧
        |fderiv ℝ (fun x : Euc 2 => h_core x 0) (mk2 s r) (e2 0) - 1| ≤ ε ∧
        |fderiv ℝ (fun x : Euc 2 => h_core x 2) (mk2 s r) (e2 0)| ≤ ε ∧
        |fderiv ℝ (fun x : Euc 2 => h_core x 2) (mk2 s r) (e2 1) + c_r s| ≤ ε := by
    let F_err : Euc 2 → ℝ := fun q =>
      max (max (max |h_core q 0 - q 0| |h_core q 1 - c₁|) (max |h_core q 2 - 1| |h_core q 3|))
        (max (max |fderiv ℝ (fun x : Euc 2 => h_core x 0) q (e2 0) - 1|
                  |fderiv ℝ (fun x : Euc 2 => h_core x 2) q (e2 0)|)
             |fderiv ℝ (fun x : Euc 2 => h_core x 2) q (e2 1) +
               (-(fderiv ℝ (fun x : Euc 2 => h_core x 2) (mk2 (q 0) 1) (e2 1)))|)
    have hFerr_cont : ContinuousOn F_err K_box := by
      have hc (k : Fin 4) : ContinuousOn (fun q : Euc 2 => h_core q k) K_box :=
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn (h_cd.continuousOn.mono hKbox_sub))
      have hp0 : ContinuousOn (pr2 0) K_box := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousOn
      have hq1 : ContinuousOn (fun q : Euc 2 => mk2 (q 0) 1) K_box :=
        hmk2_cd.continuous.comp_continuousOn (hp0.prodMk continuousOn_const)
      have hcr_q : ContinuousOn (fun q : Euc 2 => -(fderiv ℝ (fun x : Euc 2 => h_core x 2) (mk2 (q 0) 1) (e2 1))) K_box :=
        ((hD_f 2 1).comp hq1 (fun q hq => ⟨hq.1.trans_lt (by norm_num), by change |(1 : ℝ) - 1| < δ_r; simpa⟩)).neg
      exact ((continuous_abs.comp_continuousOn ((hc 0).sub hp0) |>.sup
          (continuous_abs.comp_continuousOn ((hc 1).sub continuousOn_const))).sup
        ((continuous_abs.comp_continuousOn ((hc 2).sub continuousOn_const)).sup
          (continuous_abs.comp_continuousOn (hc 3)))).sup
        (((continuous_abs.comp_continuousOn (((hD_f 0 0).mono hKbox_sub).sub continuousOn_const)).sup
          (continuous_abs.comp_continuousOn ((hD_f 2 0).mono hKbox_sub))).sup
          (continuous_abs.comp_continuousOn (((hD_f 2 1).mono hKbox_sub).add hcr_q)))
    have hFerr_zero (s : ℝ) (hs : |s| ≤ 23 / 128) : F_err (mk2 s 1) = 0 := by
      have hm : mk2 s 1 ∈ Ω := ⟨hs.trans_lt (by norm_num), by change |(1 : ℝ) - 1| < δ_r; simpa⟩
      have hb := h_bdy s (hs.trans_lt (by norm_num))
      have hd0_0 : fderiv ℝ (fun x : Euc 2 => h_core x 0) (mk2 s 1) (e2 0) = 1 := by
        rw [← (hpart_eq 0 s 1 hm).1]
        have hloc : (fun t : ℝ => h_core (mk2 t 1) 0) =ᶠ[nhds s] id := by
          filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (hs.trans_lt (by norm_num) : |s| < 3 / 16)] with t ht
          change h_core (WithLp.toLp 2 ![t, 1]) 0 = t; rw [h_bdy t ht]; rfl
        rw [hloc.deriv_eq]; exact deriv_id s
      have hd2_0 : fderiv ℝ (fun x : Euc 2 => h_core x 2) (mk2 s 1) (e2 0) = 0 := by
        rw [← (hpart_eq 2 s 1 hm).1]
        have hloc : (fun t : ℝ => h_core (mk2 t 1) 2) =ᶠ[nhds s] fun _ => (1 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (hs.trans_lt (by norm_num) : |s| < 3 / 16)] with t ht
          change h_core (WithLp.toLp 2 ![t, 1]) 2 = 1; rw [h_bdy t ht]; rfl
        rw [hloc.deriv_eq, deriv_const]
      dsimp only [F_err]
      have h0 : h_core (mk2 s 1) 0 = s := by change h_core (WithLp.toLp 2 ![s, 1]) 0 = s; rw [hb]; rfl
      have h1 : h_core (mk2 s 1) 1 = c₁ := by change h_core (WithLp.toLp 2 ![s, 1]) 1 = c₁; rw [hb]; rfl
      have h2 : h_core (mk2 s 1) 2 = 1 := by change h_core (WithLp.toLp 2 ![s, 1]) 2 = 1; rw [hb]; rfl
      have h3 : h_core (mk2 s 1) 3 = 0 := by change h_core (WithLp.toLp 2 ![s, 1]) 3 = 0; rw [hb]; rfl
      have hq0 : mk2 s 1 0 = s := rfl
      rw [h0, h1, h2, h3, hq0, hd0_0, hd2_0]; simp
    let K_bad : Set (Euc 2) := {q ∈ K_box | ε ≤ F_err q}
    have hKbad_cpt : IsCompact K_bad :=
      hKbox_cpt.of_isClosed_subset (hFerr_cont.preimage_isClosed_of_isClosed hKbox_cpt.isClosed isClosed_Ici) (fun _ h => h.1)
    have hExtract (s r : ℝ) (hs : |s| ≤ 23 / 128) (hlt : F_err (mk2 s r) < ε) :
        |h_core (mk2 s r) 0 - s| ≤ ε ∧ |h_core (mk2 s r) 1 - c₁| ≤ ε ∧
        |h_core (mk2 s r) 2 - 1| ≤ ε ∧ |h_core (mk2 s r) 3| ≤ ε ∧
        |fderiv ℝ (fun x : Euc 2 => h_core x 0) (mk2 s r) (e2 0) - 1| ≤ ε ∧
        |fderiv ℝ (fun x : Euc 2 => h_core x 2) (mk2 s r) (e2 0)| ≤ ε ∧
        |fderiv ℝ (fun x : Euc 2 => h_core x 2) (mk2 s r) (e2 1) + c_r s| ≤ ε := by
      have hm1 : mk2 s 1 ∈ Ω := ⟨hs.trans_lt (by norm_num), by change |(1 : ℝ) - 1| < δ_r; simpa⟩
      have hcr_eq : -(fderiv ℝ (fun x : Euc 2 => h_core x 2) (mk2 s 1) (e2 1)) = c_r s := by
        dsimp only [c_r]; rw [(hpart_eq 2 s 1 hm1).2]
      dsimp only [F_err] at hlt; simp only [max_lt_iff] at hlt
      refine ⟨hlt.1.1.1.le, hlt.1.1.2.le, hlt.1.2.1.le, hlt.1.2.2.le, hlt.2.1.1.le, hlt.2.1.2.le, ?_⟩
      have hlast := hlt.2.2.le
      change |fderiv ℝ (fun x : Euc 2 => h_core x 2) (mk2 s r) (e2 1) +
        -(fderiv ℝ (fun x : Euc 2 => h_core x 2) (mk2 s 1) (e2 1))| ≤ ε at hlast
      rwa [hcr_eq] at hlast
    by_cases hne : K_bad.Nonempty
    · obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := hKbad_cpt.exists_isMinOn hne
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs.continuousOn
      have hpos : 0 < |q₀ 1 - 1| := by
        rw [abs_pos, sub_ne_zero]; intro heq
        have hEq : q₀ = mk2 (q₀ 0) 1 := by ext i; fin_cases i; rfl; exact heq
        have h0 := hFerr_zero (q₀ 0) hq₀_mem.1.1
        rw [← hEq] at h0; linarith [hq₀_mem.2]
      refine ⟨min d₀ (|q₀ 1 - 1| / 2), lt_min hd0_pos (half_pos hpos), min_le_left _ _, fun s r hs hr => ?_⟩
      apply hExtract s r hs; by_contra hge; push Not at hge
      have hmin := hq₀_min ⟨⟨hs, hr.trans (min_le_left _ _)⟩, hge⟩
      have : |r - 1| ≤ |q₀ 1 - 1| / 2 := hr.trans (min_le_right _ _)
      change |q₀ 1 - 1| ≤ |r - 1| at hmin; linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨d₀, hd0_pos, le_rfl, fun s r hs hr => hExtract s r hs ?_⟩
      by_contra hge; push Not at hge
      have : mk2 s r ∈ K_bad := ⟨⟨hs, hr⟩, hge⟩; rw [hne] at this; exact this
  obtain ⟨M_p0, hMp0, hMp0_bd⟩ := s1sg_plateau_deriv_bound (a := 11 / 64) (b := 23 / 128) (by norm_num) (by norm_num)
  let ε_0 : ℝ := min (1 / (8 * (M_p0 + 1))) (min (1 / 128) ε_req)
  have hε0_pos : 0 < ε_0 := lt_min (by positivity) (lt_min (by norm_num) hεreq0)
  obtain ⟨δ_u, hδu0, hδu_le, hU0⟩ := hUnif ε_0 hε0_pos
  have hδu_lt : δ_u < δ_r := hδu_le.trans_lt (by dsimp only [d₀]; linarith)
  let χ_s0 (z : Euc4) : ℝ := swBBPushPlateau1D (11 / 64) (23 / 128) (z 0) *
    swBBPushPlateau1D (δ_u / 2) δ_u (z 1 - 1)
  have hχs0_cd : ContDiff ℝ ∞ χ_s0 :=
    ((swBBPushPlateau1D_contDiff _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).mul
      ((swBBPushPlateau1D_contDiff _ _).comp (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff).sub contDiff_const))
  let F_T0 : Euc4 → Euc4 := fun z =>
    WithLp.toLp 2 ![z 0 + χ_s0 z * (h_core (mk2 (z 0) (z 1)) 0 - z 0), z 1, z 2, z 3]
  have hFT0_cd : ContDiff ℝ ∞ F_T0 := by
    have hproj (k : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z k) := (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
    have h0_cd : ContDiff ℝ ∞ (fun z : Euc4 => χ_s0 z * (h_core (mk2 (z 0) (z 1)) 0 - z 0)) := by
      rw [contDiff_iff_contDiffAt]; intro z
      by_cases hz : |z 0| < 3 / 16 ∧ |z 1 - 1| < δ_r
      · have hcomp : ContDiffAt ℝ ∞ (fun w : Euc4 => h_core (mk2 (w 0) (w 1)) 0) z :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt.comp _
            (h_cd.contDiffAt (hΩ_open.mem_nhds hz))).comp z
            (hmk2_cd.contDiffAt.comp z ((hproj 0).contDiffAt.prodMk (hproj 1).contDiffAt))
        exact hχs0_cd.contDiffAt.mul (hcomp.sub (hproj 0).contDiffAt)
      · have hzero : (fun w : Euc4 => χ_s0 w * (h_core (mk2 (w 0) (w 1)) 0 - w 0)) =ᶠ[nhds z] fun _ => (0 : ℝ) := by
          have hnot : 23 / 128 < |z 0| ∨ δ_u < |z 1 - 1| := by
            by_contra h; push Not at h; exact hz ⟨h.1.trans_lt (by norm_num), h.2.trans_lt hδu_lt⟩
          rcases hnot with h | h
          · filter_upwards [(isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs).mem_nhds h] with w hw
            dsimp only [χ_s0]
            rw [swBBPushPlateau1D_zero_of_ge (a := 11 / 64) (b := 23 / 128) (by norm_num) (by norm_num) (show (23 / 128 : ℝ) ≤ |w 0| from hw.le)]; ring
          · filter_upwards [(isOpen_lt continuous_const (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.sub continuous_const).abs)).mem_nhds h] with w hw
            dsimp only [χ_s0]
            rw [swBBPushPlateau1D_zero_of_ge (a := δ_u / 2) (b := δ_u) (half_pos hδu0).le (half_lt_self hδu0) (show δ_u ≤ |w 1 - 1| from hw.le)]; ring
        exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hzero
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i; exact (hproj 0).add h0_cd; exact hproj 1; exact hproj 2; exact hproj 3)
  have hFT0_oth (z : Euc4) (k : Fin 4) (hk : k ≠ 0) : F_T0 z k = z k := by fin_cases k <;> first | rfl | exact (hk rfl).elim
  have hFT0_der (z : Euc4) : (1 / 2 : ℝ) ≤ deriv (fun t : ℝ => F_T0 (z + t • EuclideanSpace.single 0 (1 : ℝ)) 0) 0 := by
    by_cases hz : |z 0| ≤ 23 / 128 ∧ |z 1 - 1| ≤ δ_u
    · have hm : mk2 (z 0) (z 1) ∈ Ω := ⟨hz.1.trans_lt (by norm_num), hz.2.trans_lt hδu_lt⟩
      have hU := hU0 (z 0) (z 1) hz.1 hz.2
      let b1 : ℝ := swBBPushPlateau1D (δ_u / 2) δ_u (z 1 - 1)
      have hb1 : 0 ≤ b1 ∧ b1 ≤ 1 := swBBPushPlateau1D_bounds _ _ _
      let b0 : ℝ := swBBPushPlateau1D (11 / 64) (23 / 128) (z 0)
      have hb0 : 0 ≤ b0 ∧ b0 ≤ 1 := swBBPushPlateau1D_bounds _ _ _
      have hEq : (fun t : ℝ => F_T0 (z + t • EuclideanSpace.single 0 (1 : ℝ)) 0) =
          fun t : ℝ => (z 0 + t) + (b1 * swBBPushPlateau1D (11 / 64) (23 / 128) (z 0 + t)) *
            (h_core (mk2 (z 0 + t) (z 1)) 0 - (z 0 + t)) := by
        funext t; change (z 0 + t * 1) + (swBBPushPlateau1D (11 / 64) (23 / 128) (z 0 + t * 1) *
          swBBPushPlateau1D (δ_u / 2) δ_u (z 1 + t * 0 - 1)) *
          (h_core (mk2 (z 0 + t * 1) (z 1 + t * 0)) 0 - (z 0 + t * 1)) = _
        simp only [mul_zero, add_zero, mul_one, b1]; ring_nf
      rw [hEq]
      have hd_id : HasDerivAt (fun t : ℝ => z 0 + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add (z 0)
      have hd_b0 : HasDerivAt (fun t : ℝ => swBBPushPlateau1D (11 / 64) (23 / 128) (z 0 + t))
          (deriv (swBBPushPlateau1D (11 / 64) (23 / 128)) (z 0)) 0 := by
        have h : HasDerivAt (swBBPushPlateau1D (11 / 64) (23 / 128))
            (deriv (swBBPushPlateau1D (11 / 64) (23 / 128)) (z 0 + 0)) (z 0 + 0) :=
          ((swBBPushPlateau1D_contDiff (11 / 64) (23 / 128)).differentiable (by simp) _).hasDerivAt
        simpa [Function.comp_def, add_zero] using h.comp (0 : ℝ) hd_id
      have hd_hc : HasDerivAt (fun t : ℝ => h_core (mk2 (z 0 + t) (z 1)) 0)
          (fderiv ℝ (fun x : Euc 2 => h_core x 0) (mk2 (z 0) (z 1)) (EuclideanSpace.single 0 (1 : ℝ))) 0 := by
        have hda : DifferentiableAt ℝ (fun x : Euc 2 => h_core x 0) (mk2 (z 0 + 0) (z 1)) :=
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffOn.comp h_cd (fun _ _ => Set.mem_univ _)).differentiableOn
            (by simp)).differentiableAt (hΩ_open.mem_nhds (by simpa using hm))
        have h1 : HasDerivAt (fun t : ℝ => mk2 (z 0 + t) (z 1)) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 := by
          have hE : (fun t : ℝ => mk2 (z 0 + t) (z 1)) = fun t : ℝ => mk2 (z 0) (z 1) + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
            funext t; ext i; fin_cases i <;> simp [mk2, EuclideanSpace.single]
          rw [hE]; simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add (mk2 (z 0) (z 1))
        have h2 := hda.hasFDerivAt.comp_hasDerivAt 0 h1
        rw [add_zero] at h2; exact h2
      have hder : deriv (fun t : ℝ => (z 0 + t) + (b1 * swBBPushPlateau1D (11 / 64) (23 / 128) (z 0 + t)) *
          (h_core (mk2 (z 0 + t) (z 1)) 0 - (z 0 + t))) 0 =
          1 + (b1 * deriv (swBBPushPlateau1D (11 / 64) (23 / 128)) (z 0) * (h_core (mk2 (z 0 + 0) (z 1)) 0 - (z 0 + 0)) +
            b1 * swBBPushPlateau1D (11 / 64) (23 / 128) (z 0 + 0) *
              (fderiv ℝ (fun x : Euc 2 => h_core x 0) (mk2 (z 0) (z 1)) (EuclideanSpace.single 0 (1 : ℝ)) - 1)) :=
        (hd_id.add ((hd_b0.const_mul b1).mul (hd_hc.sub hd_id))).deriv
      rw [hder]; simp only [add_zero]
      have hε_1 : ε_0 ≤ 1 / (8 * (M_p0 + 1)) := min_le_left _ _
      have hε_2 : ε_0 ≤ 1 / 128 := (min_le_right _ _).trans (min_le_left _ _)
      have ht1 : |b1 * deriv (swBBPushPlateau1D (11 / 64) (23 / 128)) (z 0) * (h_core (mk2 (z 0) (z 1)) 0 - z 0)| ≤ 1 / 8 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hb1.1]
        have hM1 : M_p0 * ε_0 ≤ 1 / 8 := by
          calc M_p0 * ε_0 ≤ (M_p0 + 1) * (1 / (8 * (M_p0 + 1))) := by nlinarith [hMp0, hε0_pos, hε_1]
            _ = 1 / 8 := by field_simp [show (M_p0 + 1 : ℝ) ≠ 0 by linarith]
        have h3 := mul_le_mul (hMp0_bd (z 0)) hU.1 (abs_nonneg _) hMp0.le
        nlinarith [abs_nonneg (deriv (swBBPushPlateau1D (11 / 64) (23 / 128)) (z 0)), abs_nonneg (h_core (mk2 (z 0) (z 1)) 0 - z 0)]
      have ht2 : |b1 * b0 * (fderiv ℝ (fun x : Euc 2 => h_core x 0) (mk2 (z 0) (z 1)) (EuclideanSpace.single 0 (1 : ℝ)) - 1)| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hb1.1 hb0.1)]
        have h12 : b1 * b0 ≤ 1 := by nlinarith
        nlinarith [hU.2.2.2.2.1, abs_nonneg (fderiv ℝ (fun x : Euc 2 => h_core x 0) (mk2 (z 0) (z 1)) (EuclideanSpace.single 0 (1 : ℝ)) - 1)]
      linarith [(abs_le.mp ht1).1, (abs_le.mp ht2).1]
    · have hnot : 23 / 128 < |z 0| ∨ δ_u < |z 1 - 1| := by by_contra h; push Not at h; exact hz ⟨h.1, h.2⟩
      rcases hnot with h0 | h1
      · have hloc : (fun t : ℝ => F_T0 (z + t • EuclideanSpace.single 0 (1 : ℝ)) 0) =ᶠ[nhds 0] fun t => z 0 + t := by
          filter_upwards [(isOpen_lt continuous_const (continuous_const.add continuous_id).abs).mem_nhds (by simpa using h0 : 23 / 128 < |z 0 + 0|)] with t ht
          change (z 0 + t * 1) + (swBBPushPlateau1D (11 / 64) (23 / 128) (z 0 + t * 1) * _) * _ = z 0 + t
          rw [mul_one, swBBPushPlateau1D_zero_of_ge (a := 11 / 64) (b := 23 / 128) (by norm_num) (by norm_num) (show (23 / 128 : ℝ) ≤ |z 0 + t| from ht.le)]; ring
        rw [hloc.deriv_eq, (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (z 0) : HasDerivAt (fun t : ℝ => z 0 + t) 1 0).deriv]
        norm_num
      · have hEq : (fun t : ℝ => F_T0 (z + t • EuclideanSpace.single 0 (1 : ℝ)) 0) = fun t => z 0 + t := by
          funext t; change (z 0 + t * 1) + (_ * swBBPushPlateau1D (δ_u / 2) δ_u (z 1 + t * 0 - 1)) * _ = z 0 + t
          rw [mul_zero, add_zero, mul_one,
            swBBPushPlateau1D_zero_of_ge (a := δ_u / 2) (b := δ_u) (half_pos hδu0).le (half_lt_self hδu0) h1.le]; ring
        rw [hEq, (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (z 0) : HasDerivAt (fun t : ℝ => z 0 + t) 1 0).deriv]
        norm_num
  obtain ⟨T₀, hT0_eq, _, hT0_inv⟩ := swBBPush_fiberwise_euc4_diffeo 0 hFT0_cd hFT0_oth (by norm_num) hFT0_der
  let u_of : ℝ × ℝ → ℝ := fun p => T₀.symm (WithLp.toLp 2 ![p.1, p.2, 0, 0]) 0
  have hu_cd : ContDiff ℝ ∞ u_of :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp (hT0_inv.comp
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
        (contDiff_pi.mpr fun i => by fin_cases i; exact contDiff_fst; exact contDiff_snd; exact contDiff_const; exact contDiff_const)))
  have hT0_on (s r : ℝ) (hs : |s| ≤ 11 / 64) (hr : |r - 1| ≤ δ_u / 2) :
      T₀ (WithLp.toLp 2 ![s, r, 0, 0]) = WithLp.toLp 2 ![h_core (mk2 s r) 0, r, 0, 0] := by
    rw [hT0_eq]; ext k; fin_cases k
    · change s + (swBBPushPlateau1D (11 / 64) (23 / 128) s * swBBPushPlateau1D (δ_u / 2) δ_u (r - 1)) * (h_core (mk2 s r) 0 - s) = h_core (mk2 s r) 0
      rw [swBBPushPlateau1D_one_of_le (a := 11 / 64) (b := 23 / 128) (by norm_num) (by norm_num) hs,
        swBBPushPlateau1D_one_of_le (a := δ_u / 2) (b := δ_u) (half_pos hδu0).le (half_lt_self hδu0) hr]; ring
    · rfl
    · rfl
    · rfl
  have hT0_symm_oth (w₀ r : ℝ) :
      T₀.symm (WithLp.toLp 2 ![w₀, r, 0, 0]) = WithLp.toLp 2 ![u_of (w₀, r), r, 0, 0] := by
    have hq := T₀.apply_symm_apply (WithLp.toLp 2 ![w₀, r, 0, 0])
    rw [hT0_eq] at hq
    ext k; fin_cases k
    · rfl
    · simpa [F_T0] using congrArg (fun v : Euc4 => v 1) hq
    · simpa [F_T0] using congrArg (fun v : Euc4 => v 2) hq
    · simpa [F_T0] using congrArg (fun v : Euc4 => v 3) hq
  refine ⟨c_min, c_max, M_all, δ_u, u_of, hcmin_pos, le_max_left _ _, hMall1, hδu0, hδu_lt,
    fun s₁ hs₁ => ⟨hsmin_min (abs_le.mp hs₁), (hsmax_max (abs_le.mp hs₁)).trans (le_max_right _ _)⟩,
    fun s₁ r hs₁ hr k j => hMall_le s₁ r hs₁ (hr.trans hδu_le) k j,
    fun ε hε => by
      obtain ⟨δ, hδ0, hδ_d0, h⟩ := hUnif ε hε
      exact ⟨min δ δ_u, lt_min hδ0 hδu0, min_le_right _ _, fun s r hs hr => h s r hs (hr.trans (min_le_left _ _))⟩,
    hu_cd, ?_, ?_, ?_⟩
  · intro w₀ hw₀
    have h1 := hT0_on w₀ 1 hw₀ (by simpa using (half_pos hδu0).le)
    rw [h_bdy w₀ (hw₀.trans_lt (by norm_num))] at h1
    have h2 := congrArg (fun z : Euc4 => (T₀.symm z) 0) h1
    rw [T₀.symm_apply_apply] at h2; exact h2.symm
  · intro w₀ r hw0 hr
    have hε_128 : ε_0 ≤ min (1 / 128) ε_req := min_le_right _ _
    have hq_eq : T₀ (WithLp.toLp 2 ![u_of (w₀, r), r, 0, 0]) = WithLp.toLp 2 ![w₀, r, 0, 0] := by
      rw [← hT0_symm_oth]; exact T₀.apply_symm_apply _
    have h0 := congrArg (fun v : Euc4 => v 0) hq_eq
    rw [hT0_eq] at h0
    change u_of (w₀, r) + χ_s0 (WithLp.toLp 2 ![u_of (w₀, r), r, 0, 0]) *
      (h_core (mk2 (u_of (w₀, r)) r) 0 - u_of (w₀, r)) = w₀ at h0
    have hdiff : |u_of (w₀, r) - w₀| ≤ ε_0 := by
      by_cases hu : |u_of (w₀, r)| ≤ 23 / 128
      · have hU := hU0 (u_of (w₀, r)) r hu (hr.trans (half_lt_self hδu0).le)
        have hb0 := swBBPushPlateau1D_bounds (11 / 64) (23 / 128) (u_of (w₀, r))
        have hb1 := swBBPushPlateau1D_bounds (δ_u / 2) δ_u (r - 1)
        have hχ : 0 ≤ χ_s0 (WithLp.toLp 2 ![u_of (w₀, r), r, 0, 0]) ∧
            χ_s0 (WithLp.toLp 2 ![u_of (w₀, r), r, 0, 0]) ≤ 1 := by
          change 0 ≤ swBBPushPlateau1D (11 / 64) (23 / 128) (u_of (w₀, r)) * swBBPushPlateau1D (δ_u / 2) δ_u (r - 1) ∧
            swBBPushPlateau1D (11 / 64) (23 / 128) (u_of (w₀, r)) * swBBPushPlateau1D (δ_u / 2) δ_u (r - 1) ≤ 1
          exact ⟨mul_nonneg hb0.1 hb1.1, by nlinarith⟩
        have hsub : u_of (w₀, r) - w₀ = -(χ_s0 (WithLp.toLp 2 ![u_of (w₀, r), r, 0, 0]) *
            (h_core (mk2 (u_of (w₀, r)) r) 0 - u_of (w₀, r))) := by linarith
        rw [hsub, abs_neg, abs_mul, abs_of_nonneg hχ.1]
        nlinarith [hU.1, abs_nonneg (h_core (mk2 (u_of (w₀, r)) r) 0 - u_of (w₀, r))]
      · push Not at hu
        have hχ0 : χ_s0 (WithLp.toLp 2 ![u_of (w₀, r), r, 0, 0]) = 0 := by
          change swBBPushPlateau1D (11 / 64) (23 / 128) (u_of (w₀, r)) * swBBPushPlateau1D (δ_u / 2) δ_u (r - 1) = 0
          rw [swBBPushPlateau1D_zero_of_ge (a := 11 / 64) (b := 23 / 128) (by norm_num) (by norm_num) hu.le]; ring
        rw [hχ0, zero_mul, add_zero] at h0; rw [h0, sub_self, abs_zero]; exact hε0_pos.le
    have hule : |u_of (w₀, r)| ≤ 11 / 64 := by
      have := abs_add_le (u_of (w₀, r) - w₀) w₀; rw [sub_add_cancel] at this
      have h128 : ε_0 ≤ 1 / 128 := hε_128.trans (min_le_left _ _)
      linarith
    have h1 := hT0_on (u_of (w₀, r)) r hule hr
    rw [hq_eq] at h1
    exact ⟨hule, (congrArg (fun v : Euc4 => v 0) h1).symm, hdiff.trans hε_128⟩
  · intro s₁ r hs₁ hr
    have h1 := hT0_on s₁ r hs₁ hr
    have h2 := congrArg (fun z : Euc4 => (T₀.symm z) 0) h1
    rw [T₀.symm_apply_apply] at h2; exact h2.symm

end SigmaGraphEucA2

#print axioms Poincare4DModern.Core.s1sg_T0_invert_firstCoord

end Poincare4DModern.Core
