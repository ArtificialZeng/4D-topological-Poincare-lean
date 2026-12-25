import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B4B1_SmoothCoverAndParPush4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module 06C1: Smooth Transversality Re-Smoothing & Obstruction-14-Free Stage-1 Base Push-Down
(`BKKPR15_16Stage4_SwarmP1AF3_S32C_06C1_SmoothTransvAndBaseClear4D`)

Provides the Stage-1 retained-base clearing engine for Pass 1 (100% `v6StepDKbB Qv`-free and
Obstruction-14-free via `R2B_05B4A` + `R2B_05B4B1`):

1. **`s32c_resmooth_transv_on_lens`**:
   Clean wrapper around `03D1B.v6attack_resmooth_tubed_whitney_band_margin_shell_c0` +
   `R2B_05B4B1.r2b_wCore_contMDiffOn` / `r2b_wCore_bdry_eq` + `W.core_outer_eq_collarTwist`:
   re-smooths any continuous `f_core` on `parabLens2D` to a smooth `f_sm` on an open `U_f ⊇ parabLens2D`,
   `δ_C0`-close to `f_core`, avoiding `K_full`, staying in the `(c, L)`-shell, matching `Φ_col` on
   `parabLensBdry2D`, and transverse to a finite family `surf : Fin B → Euc 2 → M` at EVERY point
   where `f_sm p ∈ Q` (for any closed `Q` avoided by `Φ_col '' thickening ρ_c parabLensBdry4D`).
2. **`s32c_single_chart_pushdown_with_u_guard`**:
   `u`-guard upgrade of `S32C_04.s32c_single_chart_transverse_pushdown_cap`: pushes a smooth transverse
   disc `f` off `Ψ '' (A_full ×ˢ ClosedD2)` while preserving avoidance of `K_avoid` and using `hP_box`
   (`u`-preservation of `r2b_chart_radial_pushout_box`) to keep `A_full \ A ⊆ B_guard` completely clear.
3. **`s32c_stage1_clear_retainedBase_one`**:
   Obstruction-14-free clearing of a single Stage-1 retained base `S1.B.swarmRetainedBase S1.ρ l`
   via `R2B_05B4A.r2b_stage1_str_baseChart`, `r2b_stage1_str_base_cap_uncond`,
   `r2b_lift_meridian_cap_radius`, `R2B_05B4B1.r2b_chart_local_transv_cover`, and
   `s32c_single_chart_pushdown_with_u_guard` — preserving ALL of `K_ext` (including
   `v0Stage4Obs_noCapBdy Qv`, `v6StepDKbB Qv`, foreign `S1.T m`, and far Stage-2 bodies) inside the
   strict `(c, L)`-shell!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Smooth Transversality Re-Smoothing Wrapper on `parabLens2D` -/

section SmoothTransvResmooth

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Smooth Transversality Re-Smoothing on `parabLens2D` (`s32c_resmooth_transv_on_lens`)**:
Given a continuous map `f_core` on `parabLens2D` matching `Φ_col` on `parabLensBdry2D`, avoiding
closed `K_full`, staying in `< c * η_r2W (r p₀)`, and closed `Q` avoided by `Φ_col`'s collar,
produces a smooth `f_sm` on an open `U_f ⊇ parabLens2D` that is `δ_C0`-close to `f_core`, avoids
`K_full`, stays in the same shell, and is transverse to every `surf b` on `closedBall 0 1` at EVERY
point `p ∈ parabLens2D` with `f_sm p ∈ Q`. -/
theorem s32c_resmooth_transv_on_lens
    {r : M → HalfLine} (hr : Continuous r)
    {η_r2W : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ L * dist x y)
    {p₀ : M}
    {K_full : Set M} (hK_full : IsClosed K_full)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K_full)
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    {f_core : Euc 2 → M}
    (hf_cont : ContinuousOn f_core parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f_core p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f_core '' parabLens2D) K_full)
    (hf_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f_core p)) < c * η_r2W (r p₀))
    {δ_C0 : ℝ} (hδC0 : 0 < δ_C0)
    {Q : Set M} (hQ_closed : IsClosed Q)
    (hΦ_disj_Q : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) Q)
    {B_pr : ℕ} {surf : Fin B_pr → Euc 2 → M}
    (hsurf_sm : ∀ b, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf b)) :
    ∃ (f_sm : Euc 2 → M) (U_f : Set (Euc 2)),
      IsOpen U_f ∧ parabLens2D ⊆ U_f ∧
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_sm U_f ∧
      (∀ p ∈ parabLensBdry2D, f_sm p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f_sm '' parabLens2D) K_full ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f_sm p)) < c * η_r2W (r p₀)) ∧
      (∀ p ∈ parabLens2D, f_sm p ∈ Q →
        ∀ b : Fin B_pr, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
          IsManifoldTransverseAt 4 f_sm (surf b) p u) ∧
      (∀ p ∈ parabLens2D, dist (f_sm p) (f_core p) < δ_C0) := by
  obtain ⟨W, τ, hW_shell, _, _, _, _, hW_tr, _, _, hW_bandQ, hW_outer_th, hW_c0⟩ :=
    v6attack_resmooth_tubed_whitney_band_margin_shell_c0 hr hc hL hcL hη_lip hK_full
      hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell hf_cont hf_bdry hf_disj hf_shell
      hδC0 hQ_closed
      (fun p _ hmem => Set.disjoint_left.mp hΦ_disj_Q ⟨_, hmem, rfl⟩)
      hsurf_sm Set.finite_empty
      (C_pr := 0) (K_c := Fin.elim0) (curve := Fin.elim0) (fun c => c.elim0) (fun c => c.elim0)
  obtain ⟨hUf_open, hLens_Uf, hW_cd⟩ := r2b_wCore_contMDiffOn W
  refine ⟨W.wCore, _, hUf_open, hLens_Uf, hW_cd, fun p hp => r2b_wCore_bdry_eq W hp, ?_, ?_, ?_, hW_c0⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hK
    exact Set.disjoint_left.mp W.disj_K ⟨_, hLens_Uf hp, rfl⟩ hK
  · intro p hp
    exact hW_shell (W.wCore p) ⟨_, hLens_Uf hp, rfl⟩
  · intro p hp hQ b u hu
    by_cases hτ : p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ
    · exact hW_tr b p hτ u hu
    · by_cases hball : p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)
      · exact (hW_bandQ p hball hτ hQ).elim
      · have heq : W.wCore p = Φ_col (collarTwistMap W.m W.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) :=
          W.core_outer_eq_collarTwist p hp hball
        rw [heq] at hQ
        exact (Set.disjoint_left.mp hΦ_disj_Q ⟨_, hW_outer_th p hp hball, rfl⟩ hQ).elim

end SmoothTransvResmooth

/-! ## Section 2: `u`-Guarded Single-Chart Transverse Push-Down & Meridian Cap Surgery -/

section GuardedSingleChartPushDown

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 800000 in
/-- **`u`-Guarded Single-Chart Transverse Push-Down (`s32c_single_chart_pushdown_with_u_guard`)**:
Upgrade of `S32C_04.s32c_single_chart_transverse_pushdown_cap`: pushes a smooth transverse map `f`
off the full compact domain `A_full ×ˢ ClosedD2` when `A ⊆ A_full`, `A_full \ A ⊆ B_guard`,
`f` avoids `Ψ '' (B_guard ×ˢ closedBall 0 (1 + 2 * ε))`, and `Ψ` is injective on
`(A_full ∪ Metric.cthickening δ_u A) ×ˢ closedBall 0 (1 + 2 * ε)`.
Because `r2b_chart_radial_pushout_box` preserves the base coordinate `u`, NO new intersections with
`B_guard ×ˢ ClosedD2` are ever introduced! -/
theorem s32c_single_chart_pushdown_with_u_guard
    {Ψ : Euc4 → M} {U_Ψ : Set Euc4}
    (hUΨ_open : IsOpen U_Ψ)
    (hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_Ψ)
    (hΨ_bij : ∀ z ∈ U_Ψ, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ z) ∘ Ψ) z))
    {A A_full B_guard : Set (Euc 2)}
    (hA_cpt : IsCompact A) (hA_ne : A.Nonempty)
    (_hA_sub_full : A ⊆ A_full) (hFull_sdiff : A_full \ A ⊆ B_guard)
    {δ_u ε : ℝ} (hδu0 : 0 < δ_u) (hε0 : 0 < ε)
    (hFull_sub : euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ U_Ψ)
    (hFull_inj : Set.InjOn Ψ
      (euc2ProdToEuc4 '' ((A_full ∪ Metric.cthickening δ_u A) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))))
    {f : Euc 2 → M} {U_f : Set (Euc 2)}
    (hUf_open : IsOpen U_f) (hLens_Uf : parabLens2D ⊆ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_f)
    {K_avoid U_shell : Set M}
    (hf_avoid : Disjoint (f '' parabLens2D) K_avoid)
    (hf_shell : f '' parabLens2D ⊆ U_shell)
    (hNfull_avoid : Disjoint (Ψ '' (euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))) K_avoid)
    (hNfull_shell : Ψ '' (euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆ U_shell)
    (hNoGuard : ∀ p ∈ parabLens2D, ∀ u ∈ B_guard, ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε →
      f p ≠ Ψ (euc2ProdToEuc4 (u, v)))
    (hf_bdry_miss : Disjoint (f '' parabLensBdry2D)
      (Ψ '' (euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))))
    (hHit_intA : ∀ p ∈ parabLens2D, ∀ x ∈ A, f p = Ψ (euc2ProdToEuc4 (x, 0)) → x ∈ interior A)
    (hHit_tr : ∀ p ∈ parabLens2D, ∀ x ∈ A, f p = Ψ (euc2ProdToEuc4 (x, 0)) →
      IsManifoldTransverseAt 4 (fun u : Euc 2 => Ψ (euc2ProdToEuc4 (u, 0))) f x p)
    (hCap : ∀ x ∈ interior A,
      ∃ D_mer : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_mer (boundaryS1ToD2 z) = Ψ (euc2ProdToEuc4 (x, (1 + ε) • z.1))) ∧
        Disjoint (Set.range D_mer) (K_avoid ∪ Ψ '' (euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2))) ∧
        Set.range D_mer ⊆ U_shell) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = f p) ∧
      Disjoint (f' '' parabLens2D) (K_avoid ∪ Ψ '' (euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2))) ∧
      f' '' parabLens2D ⊆ U_shell := by
  classical
  let N_full : Set Euc4 :=
    euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  let D_inj : Set Euc4 :=
    euc2ProdToEuc4 '' ((A_full ∪ Metric.cthickening δ_u A) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  have hN_sub_D : N_full ⊆ D_inj := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; exact ⟨(u, v), ⟨Or.inr hu, hv⟩, rfl⟩
  have hN_inj : Set.InjOn Ψ N_full := hFull_inj.mono hN_sub_D
  have hmem_Nfull : ∀ u ∈ A, ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε → euc2ProdToEuc4 (u, v) ∈ N_full :=
    fun u hu v hv => ⟨(u, v), ⟨Metric.self_subset_cthickening A hu, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩
  have hf_cont : ContinuousOn f parabLens2D := hf_cd.continuousOn.mono hLens_Uf
  -- Step 1: Compactness & finiteness of `S_hit := {p ∈ parabLens2D | ∃ x ∈ A, f p = Ψ (x, 0)}`.
  let K_core : Set M := Ψ '' (euc2ProdToEuc4 '' (A ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))
  have hKcore_cpt : IsCompact K_core := by
    have h1 : IsCompact (euc2ProdToEuc4 '' (A ×ˢ ({(0 : Euc 2)} : Set (Euc 2)))) :=
      (hA_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
    refine h1.image_of_continuousOn (hΨ_cd.continuousOn.mono ?_)
    rintro _ ⟨⟨u, v⟩, ⟨hu, rfl⟩, rfl⟩; exact hFull_sub (hmem_Nfull u hu 0 (by simp; linarith))
  let S_hit : Set (Euc 2) := {p ∈ parabLens2D | ∃ x ∈ A, f p = Ψ (euc2ProdToEuc4 (x, 0))}
  have hShit_eq : S_hit = parabLens2D ∩ f ⁻¹' K_core := by
    ext p; simp only [S_hit, K_core, Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Set.mem_prod,
      Set.mem_singleton_iff, Set.mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨hp, x, hxA, hfx⟩; exact ⟨hp, _, ⟨x, 0, ⟨hxA, rfl⟩, rfl⟩, hfx.symm⟩
    · rintro ⟨hp, _, ⟨x, _, ⟨hxA, rfl⟩, rfl⟩, hfx⟩; exact ⟨hp, x, hxA, hfx.symm⟩
  have hShit_cpt : IsCompact S_hit := by
    rw [hShit_eq]
    exact isCompact_parabLens2D.of_isClosed_subset
      (hf_cont.preimage_isClosed_of_isClosed isCompact_parabLens2D.isClosed hKcore_cpt.isClosed)
      (fun _ h => h.1)
  have hShit_int : S_hit ⊆ parabLensInt2D := by
    intro p ⟨hpL, x, hxA, hfx⟩
    by_contra hnotInt
    have hpB : p ∈ parabLensBdry2D := by
      refine ⟨hpL.1, ?_⟩
      by_contra hnot
      push Not at hnot
      have h1 : |p 0| < 1 := lt_of_le_of_ne hpL.1 fun habs => by
        have hsq : p 0 ^ 2 = 1 := by rw [← sq_abs, habs]; norm_num
        exact hnot.1 (le_antisymm (by linarith [hpL.2.2]) (by linarith [hpL.2.1]))
      exact hnotInt ⟨h1, lt_of_le_of_ne hpL.2.1 (Ne.symm hnot.1), lt_of_le_of_ne hpL.2.2 hnot.2⟩
    exact Set.disjoint_left.mp hf_bdry_miss ⟨p, hpB, rfl⟩
      ⟨euc2ProdToEuc4 (x, 0), hmem_Nfull x hxA 0 (by simp; linarith), hfx.symm⟩
  have hShit_iso : ∀ p ∈ S_hit, ∃ ρ > 0, Metric.ball p ρ ∩ S_hit ⊆ {p} := by
    intro p hpS
    have hpInt : p ∈ parabLensInt2D := hShit_int hpS
    obtain ⟨hpL, x, hxA, hfx⟩ := hpS
    have hxInt : x ∈ interior A := hHit_intA p hpL x hxA hfx
    obtain ⟨rU, hrU0, hrUsub⟩ := Metric.isOpen_iff.mp isOpen_parabLensInt2D p hpInt
    obtain ⟨ρ, r₀, _, _, hρ0, _, _, hr₀1, _, _, _, huniq⟩ :=
      r2b_transverse_hit_to_meridian_circle hUΨ_open
        (hFull_sub (hmem_Nfull x hxA 0 (by simp; linarith))) hΨ_cd
        (hΨ_bij _ (hFull_sub (hmem_Nfull x hxA 0 (by simp; linarith))))
        hUf_open (hLens_Uf hpL) hf_cd hfx (hHit_tr p hpL x hxA hfx)
        isOpen_interior hxInt (half_pos hrU0) zero_lt_one
        ((Metric.closedBall_subset_ball (half_lt_self hrU0)).trans
          (hrUsub.trans (parabLensInt2D_subset_parabLens2D.trans hLens_Uf)))
        (fun u hu v hv => hFull_sub (hmem_Nfull u (interior_subset hu) v (by linarith)))
    refine ⟨ρ, hρ0, fun q ⟨hqB, hqS⟩ => ?_⟩
    by_contra hqp
    rcases hqS with ⟨_, x', hx'A, hfqx'⟩
    obtain ⟨u, huInt, v, hv0, hv1, hfquv⟩ := huniq q (Metric.ball_subset_closedBall hqB) hqp
    have hEq_z : euc2ProdToEuc4 (x', 0) = euc2ProdToEuc4 (u, v) :=
      hN_inj (hmem_Nfull x' hx'A 0 (by simp; linarith))
        (hmem_Nfull u (interior_subset huInt) v (by linarith))
        (hfqx'.symm.trans hfquv)
    have hv_zero : (0 : Euc 2) = v := by
      have := congrArg (fun z => (euc4ToEuc2Prod z).2) hEq_z
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
    rw [← hv_zero, norm_zero] at hv0
    exact lt_irrefl 0 hv0
  have hShit_fin : S_hit.Finite := s32c_finite_of_compact_isolated hShit_cpt hShit_iso
  -- Step 2: Enumerate hits and extract local homotopies `H a` and meridian caps `D_mer a`.
  let e := hShit_fin.equivFin
  let N : ℕ := Nat.card S_hit
  let p_hit : Fin N → Euc 2 := fun a => (e.symm a).1
  have hp_hit_inj : Function.Injective p_hit := fun a b h => e.symm.injective (Subtype.ext h)
  have hp_hit_mem : ∀ a : Fin N, p_hit a ∈ S_hit := fun a => (e.symm a).2
  have hp_hit_int : ∀ a : Fin N, p_hit a ∈ parabLensInt2D := fun a => hShit_int (hp_hit_mem a)
  choose x_hit hx_hitA hx_hit_eq using fun a : Fin N => (hp_hit_mem a).2
  have hx_hit_int : ∀ a : Fin N, x_hit a ∈ interior A := fun a =>
    hHit_intA (p_hit a) (hp_hit_mem a).1 (x_hit a) (hx_hitA a) (hx_hit_eq a)
  obtain ⟨r_max, hrmax0, hrmax_int, hrmax_pw⟩ :=
    s32c_exists_disjoint_radii_in_open hp_hit_inj isOpen_parabLensInt2D hp_hit_int
  have hLocal : ∀ a : Fin N,
      ∃ (ρ r₀ : ℝ) (sgn : Bool) (H : C(unitInterval × BoundaryS1, M)),
        0 < ρ ∧ ρ < r_max a ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
        (∀ z : BoundaryS1, H (0, z) = f (p_hit a + ρ • z.1)) ∧
        (∀ z : BoundaryS1,
          H (1, z) = Ψ (euc2ProdToEuc4 (x_hit a, r₀ • (if sgn then z else r2bReflS1 z).1))) ∧
        (∀ (t : unitInterval) (z : BoundaryS1),
          ∃ u ∈ interior A, ∃ v : Euc 2, 0 < ‖v‖ ∧ ‖v‖ ≤ r₀ ∧ H (t, z) = Ψ (euc2ProdToEuc4 (u, v))) := fun a => by
    obtain ⟨ρ, r₀, sgn, H, hρ0, hρlt, hr₀0, hr₀1, hH0, hH1, hHimg, -⟩ :=
      r2b_transverse_hit_to_meridian_circle hUΨ_open
        (hFull_sub (hmem_Nfull (x_hit a) (hx_hitA a) 0 (by simp; linarith))) hΨ_cd
        (hΨ_bij _ (hFull_sub (hmem_Nfull (x_hit a) (hx_hitA a) 0 (by simp; linarith))))
        hUf_open (hLens_Uf (hp_hit_mem a).1) hf_cd (hx_hit_eq a)
        (hHit_tr (p_hit a) (hp_hit_mem a).1 (x_hit a) (hx_hitA a) (hx_hit_eq a))
        isOpen_interior (hx_hit_int a) (hrmax0 a) zero_lt_one
        ((hrmax_int a).trans (parabLensInt2D_subset_parabLens2D.trans hLens_Uf))
        (fun u hu v hv => hFull_sub (hmem_Nfull u (interior_subset hu) v (by linarith)))
    exact ⟨ρ, r₀, sgn, H, hρ0, hρlt, hr₀0, hr₀1, hH0, hH1, hHimg⟩
  choose ρ r₀ sgn H hρ0 hρlt hr₀0 hr₀1 hH0 hH1 hHimg using hLocal
  choose D_mer hDmer_bdry hDmer_avoid hDmer_shell using fun a : Fin N => hCap (x_hit a) (hx_hit_int a)
  -- Step 3: Uniform normal clearance radius `r_lo ∈ (0, 1)` off `f '' K_rem ∪ ⋃ a, range (H a)`.
  let K_rem : Set (Euc 2) := parabLens2D \ ⋃ a : Fin N, Metric.ball (p_hit a) (ρ a)
  have hKrem_cpt : IsCompact K_rem :=
    isCompact_parabLens2D.of_isClosed_subset
      (isCompact_parabLens2D.isClosed.inter (isOpen_iUnion fun a => Metric.isOpen_ball).isClosed_compl)
      sdiff_subset
  let K_tot : Set M := (f '' K_rem) ∪ ⋃ a : Fin N, Set.range (H a)
  have hKtot_cl : IsClosed K_tot :=
    ((hKrem_cpt.image_of_continuousOn (hf_cont.mono sdiff_subset)).isClosed).union
      (isClosed_iUnion_of_finite fun a => (isCompact_range (H a).continuous).isClosed)
  have hA0_disj_Ktot : ∀ u ∈ A, Ψ (euc2ProdToEuc4 (u, 0)) ∉ K_tot := by
    intro u huA hmem
    rcases hmem with ⟨p, hpKrem, hfp⟩ | hmemH
    · have hpS : p ∈ S_hit := ⟨hpKrem.1, u, huA, hfp⟩
      let a : Fin N := e ⟨p, hpS⟩
      have hpa : p_hit a = p := congrArg Subtype.val (e.symm_apply_apply ⟨p, hpS⟩)
      exact hpKrem.2 (Set.mem_iUnion.mpr ⟨a, hpa ▸ Metric.mem_ball_self (hρ0 a)⟩)
    · rcases Set.mem_iUnion.mp hmemH with ⟨a, ⟨⟨t, z⟩, hEq⟩⟩
      obtain ⟨u', hu'Int, v, hv0, hv1, hHuv⟩ := hHimg a t z
      have hEq_z : euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (u', v) :=
        hN_inj (hmem_Nfull u huA 0 (by simp; linarith))
          (hmem_Nfull u' (interior_subset hu'Int) v (by linarith [hr₀1 a]))
          (hEq.symm.trans hHuv)
      have hv_zero : (0 : Euc 2) = v := by
        have := congrArg (fun z => (euc4ToEuc2Prod z).2) hEq_z
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
      rw [← hv_zero, norm_zero] at hv0
      exact lt_irrefl 0 hv0
  let r_cap : ℝ :=
    if h : (Finset.univ : Finset (Fin N)).Nonempty then
      min 1 ((Finset.univ.image r₀).min' (h.image r₀))
    else 1
  have hrcap0 : 0 < r_cap := by
    dsimp only [r_cap]; split_ifs with h
    · refine lt_min zero_lt_one ?_
      rw [Finset.lt_min'_iff]; rintro _ hmem
      rcases Finset.mem_image.mp hmem with ⟨a, _, rfl⟩; exact hr₀0 a
    · exact zero_lt_one
  have hrcap_le1 : r_cap ≤ 1 := by dsimp only [r_cap]; split_ifs; exact min_le_left _ _; exact le_rfl
  have hrcap_le_r0 : ∀ a : Fin N, r_cap ≤ r₀ a := fun a => by
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨a, Finset.mem_univ a⟩
    dsimp only [r_cap]; simp only [hne, ↓reduceDIte]
    exact (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem r₀ (Finset.mem_univ a)))
  obtain ⟨r_lo, hrlo0, hrlo_lt_cap, hrlo_disj⟩ :=
    s32c_exists_normal_clearance_radius hUΨ_open hΨ_cd.continuousOn hA_cpt hrcap0
      (fun u hu v hv => hFull_sub (hmem_Nfull u hu v (by linarith))) hKtot_cl hA0_disj_Ktot
  have hrlo1 : r_lo < 1 := lt_of_lt_of_le hrlo_lt_cap hrcap_le1
  -- Step 4: Global radial push-out `P : C(M, M)` preserving base coordinate `u`!
  obtain ⟨P, hP_out, hP_push, hP_box, hP_clear⟩ :=
    r2b_chart_radial_pushout_box hUΨ_open hΨ_cd hΨ_bij hA_cpt hA_ne hδu0 hrlo0 hrlo1 hε0 hFull_sub hN_inj
  let B_box : Set Euc4 :=
    euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})
  have hB_sub_N : B_box ⊆ N_full := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, _, hv2⟩, rfl⟩; exact ⟨(u, v), ⟨hu, mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩
  have hP_img : ∀ x : M, P x = x ∨ P x ∈ Ψ '' N_full := fun x => by
    by_cases hx : x ∈ Ψ '' B_box
    · rcases hx with ⟨z, hzB, rfl⟩
      obtain ⟨t, _, htzB, hEq⟩ := hP_box z hzB
      exact Or.inr ⟨_, hB_sub_N htzB, hEq.symm⟩
    · exact Or.inl (hP_out x hx)
  -- Step 5: Glue `P ∘ H a` to `D_mer a` (every `PH a` point has `‖v‖ = 1 + ε > 1`, so misses `A_full ×ˢ ClosedD2`!).
  have hPatch_ex : ∀ a : Fin N, ∃ D_patch : C(ClosedD2, M),
      (∀ z : BoundaryS1, D_patch (boundaryS1ToD2 z) = P (f (p_hit a + ρ a • z.1))) ∧
      Disjoint (Set.range D_patch) (K_avoid ∪ Ψ '' (euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2))) ∧
      Set.range D_patch ⊆ U_shell := fun a => by
    let PH : C(unitInterval × BoundaryS1, M) := P.comp (H a)
    have hPH0 : ∀ z : BoundaryS1, PH (0, z) = (P ∘ f) (p_hit a + ρ a • z.1) := fun z => by
      change P (H a (0, z)) = P (f (p_hit a + ρ a • z.1)); rw [hH0 a z]
    have hPH1 : ∀ z : BoundaryS1, PH (1, z) =
        Ψ (euc2ProdToEuc4 (x_hit a, (1 + ε) • (if sgn a then z else r2bReflS1 z).1)) := fun z => by
      change P (H a (1, z)) = _
      rw [hH1 a z]
      let w : BoundaryS1 := if sgn a then z else r2bReflS1 z
      have hwn : ‖w.1‖ = 1 := norm_eq_one_of_boundaryS1 w
      have hnv : ‖r₀ a • w.1‖ = r₀ a := by
        rw [norm_smul, Real.norm_of_nonneg (hr₀0 a).le, hwn, mul_one]
      have hrlo_le : r_lo ≤ ‖r₀ a • w.1‖ := by
        rw [hnv]; exact (hrlo_lt_cap.le).trans (hrcap_le_r0 a)
      have hle1e : ‖r₀ a • w.1‖ ≤ 1 + ε := by rw [hnv]; linarith [hr₀1 a]
      rw [hP_push (x_hit a) (hx_hitA a) (r₀ a • w.1) hrlo_le hle1e, hnv, smul_smul,
        div_mul_cancel₀ _ (hr₀0 a).ne']
    obtain ⟨D_patch, hDp_bdry, hDp_sub⟩ :=
      r2b_transverse_hit_meridian_cap_glue (f := P ∘ f) PH hPH0 hPH1 (D_mer a) (hDmer_bdry a)
    have hPH_range : ∀ (t : unitInterval) (z : BoundaryS1),
        ∃ u ∈ A, ∃ v' : Euc 2, ‖v'‖ = 1 + ε ∧ PH (t, z) = Ψ (euc2ProdToEuc4 (u, v')) := fun t z => by
      obtain ⟨u, huInt, v, hv0, hv1, hHuv⟩ := hHimg a t z
      have huA : u ∈ A := interior_subset huInt
      have hv_ge : r_lo ≤ ‖v‖ := by
        by_contra hlt; push Not at hlt
        exact hrlo_disj u huA v hlt (Or.inr (Set.mem_iUnion.mpr ⟨a, ⟨(t, z), hHuv⟩⟩))
      have hv_le : ‖v‖ ≤ 1 + ε := hv1.trans ((hr₀1 a).trans (by linarith))
      refine ⟨u, huA, ((1 + ε) / ‖v‖) • v, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hv0.le), div_mul_cancel₀ _ hv0.ne']
      · change P (H a (t, z)) = _; rw [hHuv, hP_push u huA v hv_ge hv_le]
    have hPH_sub_Nfull : Set.range PH ⊆ Ψ '' N_full := by
      rintro _ ⟨⟨t, z⟩, rfl⟩
      obtain ⟨u, huA, v', hv', hEq⟩ := hPH_range t z
      exact ⟨euc2ProdToEuc4 (u, v'), hmem_Nfull u huA v' (by linarith), hEq.symm⟩
    have hPH_disj_Afull : Disjoint (Set.range PH) (Ψ '' (euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2))) := by
      rw [Set.disjoint_left]
      rintro _ ⟨⟨t, z⟩, rfl⟩ ⟨_, ⟨⟨u₂, v₂⟩, ⟨hu₂, hv₂⟩, rfl⟩, hEq⟩
      obtain ⟨u₁, hu₁, v₁, hv₁, hPH_eq⟩ := hPH_range t z
      have hv₂_le : ‖v₂‖ ≤ 1 := mem_closedBall_zero_iff.mp hv₂
      have hz_eq : euc2ProdToEuc4 (u₁, v₁) = euc2ProdToEuc4 (u₂, v₂) :=
        hFull_inj (hN_sub_D (hmem_Nfull u₁ hu₁ v₁ (by linarith)))
          ⟨(u₂, v₂), ⟨Or.inl hu₂, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
          (hPH_eq.symm.trans hEq.symm)
      have hv_eq : v₁ = v₂ := by
        have := congrArg (fun z => (euc4ToEuc2Prod z).2) hz_eq
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
      rw [hv_eq] at hv₁; linarith
    refine ⟨D_patch, hDp_bdry, ?_, ?_⟩
    · exact (Disjoint.union_left (hDmer_avoid a)
        (Disjoint.union_right (hNfull_avoid.mono_left hPH_sub_Nfull) hPH_disj_Afull)).mono_left hDp_sub
    · exact hDp_sub.trans (Set.union_subset (hDmer_shell a) (hPH_sub_Nfull.trans hNfull_shell))
  choose D_patch hDp_bdry hDp_avoid hDp_shell using hPatch_ex
  -- Step 6: Simultaneous cut-and-cap surgery + `u`-guard check for `A_full \ A ⊆ B_guard`!
  obtain ⟨f', hf'_cont, _, hf'_bdry, hf'_sub⟩ :=
    s32c_parabLens_cut_and_cap_many (P.continuous.comp_continuousOn hf_cont)
      hρ0
      (fun a => (Metric.closedBall_subset_closedBall (hρlt a).le).trans (hrmax_int a))
      (fun a b hab => (hrmax_pw hab).mono
        (Metric.closedBall_subset_closedBall (hρlt a).le)
        (Metric.closedBall_subset_closedBall (hρlt b).le))
      D_patch hDp_bdry
  refine ⟨f', hf'_cont, ?_, ?_, ?_⟩
  · intro p hpB
    rw [hf'_bdry p hpB]
    exact hP_out (f p) fun hmem =>
      Set.disjoint_left.mp hf_bdry_miss ⟨p, hpB, rfl⟩ (Set.image_mono hB_sub_N hmem)
  · rw [Set.disjoint_left]
    rintro y hyf' hK
    rcases hf'_sub hyf' with ⟨p, hpKrem, rfl⟩ | hmemD
    · rcases hK with hKa | hKAfull
      · rcases hP_img (f p) with hsame | hNf
        · dsimp only [Function.comp_apply] at hKa; rw [hsame] at hKa
          exact Set.disjoint_left.mp hf_avoid ⟨p, hpKrem.1, rfl⟩ hKa
        · exact Set.disjoint_left.mp hNfull_avoid hNf hKa
      · rcases hKAfull with ⟨_, ⟨⟨u₀, v₀⟩, ⟨hu₀_full, hv₀⟩, rfl⟩, hEq⟩
        by_cases hu₀A : u₀ ∈ A
        · have hmiss : f p ∉ Ψ '' (euc2ProdToEuc4 '' (A ×ˢ {v : Euc 2 | ‖v‖ < r_lo})) := by
            rintro ⟨_, ⟨⟨u, v⟩, ⟨huA, hvlt⟩, rfl⟩, hEqf⟩
            exact hrlo_disj u huA v hvlt (Or.inl ⟨p, hpKrem, hEqf.symm⟩)
          exact hP_clear (f p) hmiss ⟨_, ⟨(u₀, v₀), ⟨hu₀A, hv₀⟩, rfl⟩, hEq⟩
        · have hu₀_g : u₀ ∈ B_guard := hFull_sdiff ⟨hu₀_full, hu₀A⟩
          have hv₀1 : ‖v₀‖ ≤ 1 := mem_closedBall_zero_iff.mp hv₀
          by_cases hfpB : f p ∈ Ψ '' B_box
          · rcases hfpB with ⟨z, hzB, hfz⟩
            obtain ⟨t, _, htzB, hPeq⟩ := hP_box z hzB
            rcases hzB with ⟨⟨u, v⟩, ⟨hu_cth, _, hv_hi⟩, rfl⟩
            rw [euc4ToEuc2Prod_euc2ProdToEuc4] at htzB hPeq
            dsimp only [Function.comp_apply] at hEq
            rw [← hfz, hPeq] at hEq
            have hz_eq : euc2ProdToEuc4 (u, t • v) = euc2ProdToEuc4 (u₀, v₀) :=
              hFull_inj (hN_sub_D (hB_sub_N htzB))
                ⟨(u₀, v₀), ⟨Or.inl hu₀_full, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
                hEq.symm
            have hu_eq : u = u₀ := by
              have := congrArg (fun w => (euc4ToEuc2Prod w).1) hz_eq
              simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
            rw [hu_eq] at hfz
            exact hNoGuard p hpKrem.1 u₀ hu₀_g v hv_hi hfz.symm
          · have hsame : P (f p) = f p := hP_out (f p) hfpB
            dsimp only [Function.comp_apply] at hEq
            rw [hsame] at hEq
            exact hNoGuard p hpKrem.1 u₀ hu₀_g v₀ (by linarith) hEq.symm
    · rcases Set.mem_iUnion.mp hmemD with ⟨a, ha⟩
      exact Set.disjoint_left.mp (hDp_avoid a) ha hK
  · intro y hyf'
    rcases hf'_sub hyf' with ⟨p, hpKrem, rfl⟩ | hmemD
    · rcases hP_img (f p) with hsame | hNf
      · dsimp only [Function.comp_apply]; rw [hsame]; exact hf_shell ⟨p, hpKrem.1, rfl⟩
      · exact hNfull_shell hNf
    · rcases Set.mem_iUnion.mp hmemD with ⟨a, ha⟩
      exact hDp_shell a ha

end GuardedSingleChartPushDown

/-! ## Section 3: Obstruction-14-Free Stage-1 Retained Base Push-Down (`s32c_stage1_clear_retainedBase_one`) -/

section Stage1ClearRetainedBase

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma s32c_norm_euc2ProdToEuc4_le (a b : Euc 2) :
    ‖euc2ProdToEuc4 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  have hsq : ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc2ProdToEuc4]; ring
  nlinarith [norm_nonneg (euc2ProdToEuc4 (a, b)), norm_nonneg a, norm_nonneg b]

private lemma s32c_euc2ProdToEuc4_sub (a₁ b₁ a₂ b₂ : Euc 2) :
    euc2ProdToEuc4 (a₁, b₁) - euc2ProdToEuc4 (a₂, b₂) = euc2ProdToEuc4 (a₁ - a₂, b₁ - b₂) := by
  ext i; fin_cases i <;> rfl

private lemma s32c_radial_proj_unit_dist (v : Euc 2) (r_max : ℝ) (hr : 0 ≤ r_max) (hv : ‖v‖ ≤ 1 + r_max) :
    ∃ v' : Euc 2, ‖v'‖ ≤ 1 ∧ dist v v' ≤ r_max := by
  by_cases h1 : ‖v‖ ≤ 1
  · exact ⟨v, h1, by simpa using hr⟩
  · push Not at h1
    have hpos : 0 < ‖v‖ := by linarith
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    · rw [dist_eq_norm, show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul,
        Real.norm_of_nonneg (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h1.le),
        sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
      linarith

set_option maxHeartbeats 1600000 in
/-- **Obstruction-14-Free Single Stage-1 Retained-Base Push-Down (`s32c_stage1_clear_retainedBase_one`)**:
Clears ANY continuous disc `f` on `parabLens2D` off `S1.B.swarmRetainedBase S1.ρ l` while
preserving `Φ_col` on `parabLensBdry2D`, staying inside the strict `(c, L)`-shell around `p₀`,
and preserving disjointness from ANY closed `K_ext` containing `v0Stage4Obs_noCapBdy Qv` (including
own-label `exactNeckAndSlab Qv l` and `v6StepDKbB Qv`)! -/
theorem s32c_stage1_clear_retainedBase_one
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ)
    {η_r2W : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ L * dist x y)
    {p₀ : M}
    {K_ext : Set M} (hK_cl : IsClosed K_ext)
    (hObs_sub_K : v0Stage4Obs_noCapBdy Qv ⊆ K_ext)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_ext)
    (hBase_avoid_noOwn : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖) → ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ K_ext →
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)
    (hS1_shell : ∀ y ∈ (S1.T l).stage.toThickened.thickening, dist (r p₀) (r y) < c * η_r2W (r p₀))
    (hSph_shell : ∀ y ∈ Set.range (S'.sphere l).core, dist (r p₀) (r y) < c * η_r2W (r p₀))
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj_K : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K_ext)
    (hΦ_disj_S1 : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (S1.T l).stage.toThickened.thickening)
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    {f : Euc 2 → M}
    (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj_K : Disjoint (f '' parabLens2D) K_ext)
    (hf_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < c * η_r2W (r p₀)) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f' '' parabLens2D) (K_ext ∪ S1.B.swarmRetainedBase S1.ρ l) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f' p)) < c * η_r2W (r p₀)) := by
  classical
  let U_shell : Set M := {y : M | dist (r p₀) (r y) < c * η_r2W (r p₀)}
  have hU_open : IsOpen U_shell :=
    isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  let ρ' : ℝ := ρ_c / 2
  have hρ'0 : 0 < ρ' := half_pos hρc0
  have hρ'1 : ρ' < 1 / 4 := by dsimp only [ρ']; linarith
  have hcth_sub : Metric.cthickening ρ' parabLensBdry4D ⊆ Metric.thickening ρ_c parabLensBdry4D :=
    Metric.cthickening_subset_thickening' hρc0 (half_lt_self hρc0) parabLensBdry4D
  have hth'_sub : Metric.thickening ρ' parabLensBdry4D ⊆ Metric.cthickening ρ' parabLensBdry4D :=
    Metric.thickening_subset_cthickening ρ' parabLensBdry4D
  let K_col : Set M := Φ_col '' Metric.cthickening ρ' parabLensBdry4D
  have hKcol_cl : IsClosed K_col :=
    (isCompact_parabLensBdry4D.cthickening.image_of_continuousOn (hΦ_sm.continuousOn.mono hcth_sub)).isClosed
  have hKcol_disj_K : Disjoint K_col K_ext := hΦ_disj_K.mono_left (Set.image_mono hcth_sub)
  have hKcol_disj_S1 : Disjoint K_col (S1.T l).stage.toThickened.thickening :=
    hΦ_disj_S1.mono_left (Set.image_mono hcth_sub)
  have hRet_sub_S1 : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]; exact Set.subset_union_left
  let K_img : Set M := f '' parabLens2D
  have hKimg_cl : IsClosed K_img := (isCompact_parabLens2D.image_of_continuousOn hf_cont).isClosed
  -- Step 1: Straightened base chart `F_str` and thickening injectivity radius `δ_inj`.
  let A_ret : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖}
  have hAret_cpt : IsCompact A_ret := r2b_stage1_Aret_isCompact Qv hLift S1 l
  obtain ⟨Φ, ε_max, hεmax0, _, hΦ_snd, hΦ_out, hΦ_iff, hBall_in, hpres_A, hpres_lt1, hpres_ret,
    _, hUF_open, hFstr_cd, hFstr_bij, hKret_sub, hKret_inj, hImg_eq⟩ :=
    r2b_stage1_str_baseChart Qv hLift ownProbe S1 hS1_own l
  let F := (S1.B.base l).F (S1.ρ l)
  let F_str : Euc4 → M := F ∘ Φ.toEquiv
  let UF_str : Set Euc4 := Φ.toEquiv ⁻¹' (S1.B.base l).UF (S1.ρ l)
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKret_cpt : IsCompact K_ret :=
    (hAret_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  obtain ⟨r_inj, hrinj0, hrinj_sub, hrinj⟩ :=
    r2b_injOn_open_nhds_of_compact hUF_open hKret_cpt hKret_sub hFstr_cd hFstr_bij hKret_inj
  have hdecomp : ∀ z : Euc4, z = euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) := fun z => by
    ext i; fin_cases i <;> rfl
  have hf_snd : ∀ u v : Euc 2, euc4SndCLM (euc2ProdToEuc4 (u, v)) = v := fun u v => by
    ext i; fin_cases i <;> rfl
  have hFstr_mem_S1 : ∀ u ∈ A_ret, ∀ v : Euc 2, ‖v‖ ≤ 1 →
      F_str (euc2ProdToEuc4 (u, v)) ∈ S1.B.swarmRetainedBase S1.ρ l := fun u hu v hv => by
    rw [← hImg_eq]
    exact ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨hu, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩, rfl⟩
  have hFstr_outer_K : ∀ u ∈ A_ret, ‖u‖ = 1 → ∀ v : Euc 2, ‖v‖ ≤ 1 →
      F_str (euc2ProdToEuc4 (u, v)) ∈ K_ext := fun u _ hu1 v hv => by
    have hnotb : u ∉ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) := fun hb =>
      (hBall_in u hb).1.ne hu1
    have hfix : F_str (euc2ProdToEuc4 (u, v)) = F (euc2ProdToEuc4 (u, v)) := by
      dsimp only [F_str, Function.comp_apply]; rw [hΦ_out u v fun h => hnotb h.1]
    rw [hfix]
    have h2 : (1 / 2 : ℝ) • u ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num), hu1]; norm_num
    let p_col : outerCollarAnnulus :=
      ⟨(⟨(1 / 2 : ℝ) • u, h2⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), by
        change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • u‖
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1]; norm_num⟩
    have hcol_eq : (Qv.Q.S.outerCollar l).collarMap p_col = F (euc2ProdToEuc4 (u, v)) := by
      rw [(S1.B.base l).closed_inward_match (S1.ρ l) (S1.B.a_room l).2 p_col (by
        change ‖(1 / 2 : ℝ) • u‖ ≤ 1 / 2
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1]; norm_num)]
      congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4, p_col, smul_smul]
    rw [← hcol_eq]
    refine hObs_sub_K (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, p_col, ?_, rfl⟩)))
    change (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℝ) • u‖
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1]; norm_num
  have hFstr_x0_K : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      F_str (euc2ProdToEuc4 ((ownProbe.x₀ l).1, v)) ∈ K_ext := fun v hv =>
    hObs_sub_K (Or.inr (Set.mem_iUnion.mpr ⟨l,
      (hΦ_iff (ownProbe.x₀ l).1 v (mem_closedBall_zero_iff.mp (ownProbe.x₀ l).2) (by linarith)).mpr rfl⟩))
  have hFstr_lt1_notK : ∀ u ∈ A_ret, ‖u‖ < 1 → u ≠ (ownProbe.x₀ l).1 → ∀ v : ClosedD2,
      F_str (euc2ProdToEuc4 (u, v.1)) ∉ K_ext := fun u hu hu1 hne v hmem => by
    have hv1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    let u' := euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v.1)))
    have hΦ_eq : Φ.toEquiv (euc2ProdToEuc4 (u, v.1)) = euc2ProdToEuc4 (u', v.1) := by
      have h := hdecomp (Φ.toEquiv (euc2ProdToEuc4 (u, v.1)))
      rw [hΦ_snd, hf_snd] at h; exact h
    have hu'A : u' ∈ A_ret := (hpres_A u v.1 hv1).mp hu
    have hu'1 : ‖u'‖ < 1 := (hpres_lt1 u v.1 hv1).mp hu1
    have hEqF : F_str (euc2ProdToEuc4 (u, v.1)) = F (euc2ProdToEuc4 (u', v.1)) := by
      dsimp only [F_str, Function.comp_apply]; rw [hΦ_eq]
    have hown : F_str (euc2ProdToEuc4 (u, v.1)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l := by
      rw [hEqF] at hmem ⊢; exact hBase_avoid_noOwn u' hu'1 hu'A.2 v hmem
    exact hne ((hΦ_iff u v.1 hu.1 (by linarith)).mp hown)
  -- Puncture geometric margins (handling `g = 0` cleanly!).
  let m_rad : ℝ :=
    if h : (Finset.univ : Finset (Fin (S1.C l).g)).Nonempty then
      (Finset.univ.image fun j => (S1.δ l).1 j).min' (h.image _)
    else 1
  have hmrad0 : 0 < m_rad := by
    dsimp only [m_rad]; split_ifs with h
    · rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩
      exact (S1.C l).size_pos (S1.δ l) j
    · exact zero_lt_one
  have hmrad_le : ∀ j : Fin (S1.C l).g, m_rad ≤ (S1.δ l).1 j := fun j => by
    have hne : (Finset.univ : Finset (Fin (S1.C l).g)).Nonempty := ⟨j, Finset.mem_univ j⟩
    dsimp only [m_rad]; simp only [hne, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let m_in : ℝ :=
    if h : (Finset.univ : Finset (Fin (S1.C l).g)).Nonempty then
      (Finset.univ.image fun j => 1 - (‖(S1.C l).u j‖ + (S1.δ l).1 j)).min' (h.image _)
    else 1
  have hmin0 : 0 < m_in := by
    dsimp only [m_in]; split_ifs with h
    · rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩
      linarith [(S1.C l).size_in (S1.δ l) j]
    · exact zero_lt_one
  have hmin_le : ∀ j : Fin (S1.C l).g, m_in ≤ 1 - (‖(S1.C l).u j‖ + (S1.δ l).1 j) := fun j => by
    have hne : (Finset.univ : Finset (Fin (S1.C l).g)).Nonempty := ⟨j, Finset.mem_univ j⟩
    dsimp only [m_in]; simp only [hne, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let m_gap : ℝ :=
    if h : (Finset.univ.offDiag : Finset (Fin (S1.C l).g × Fin (S1.C l).g)).Nonempty then
      (Finset.univ.offDiag.image fun q =>
        ‖(S1.C l).u q.1 - (S1.C l).u q.2‖ - ((S1.δ l).1 q.1 + (S1.δ l).1 q.2)).min' (h.image _)
    else 1
  have hmgap0 : 0 < m_gap := by
    dsimp only [m_gap]; split_ifs with h
    · rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨⟨j, m⟩, hjm, rfl⟩
      linarith [(S1.C l).size_gap (S1.δ l) (Finset.mem_offDiag.mp hjm).2.2]
    · exact zero_lt_one
  have hmgap_le : ∀ j m : Fin (S1.C l).g, j ≠ m →
      m_gap ≤ ‖(S1.C l).u j - (S1.C l).u m‖ - ((S1.δ l).1 j + (S1.δ l).1 m) := fun j m hjm => by
    have hmem : (j, m) ∈ (Finset.univ.offDiag : Finset (Fin (S1.C l).g × Fin (S1.C l).g)) :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ j, Finset.mem_univ m, hjm⟩
    have hne : (Finset.univ.offDiag : Finset (Fin (S1.C l).g × Fin (S1.C l).g)).Nonempty := ⟨(j, m), hmem⟩
    dsimp only [m_gap]; simp only [hne, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
  have hx0_lt1 : ‖(ownProbe.x₀ l).1‖ < 1 :=
    (hBall_in (ownProbe.x₀ l).1 (Metric.mem_ball_self (by linarith [ownProbe.hδ₀_pos l]))).1
  -- Step 2: Choose guard parameters `η_out, r_x0, ε_guard` so `K_guard` avoids `K_img ∪ K_col`.
  let S_bad0 : Set (Euc 2 × Euc 2) :=
    ({u ∈ A_ret | ‖u‖ = 1 ∨ u = (ownProbe.x₀ l).1}) ×ˢ Metric.closedBall (0 : Euc 2) 1
  have hSbad0_cpt : IsCompact S_bad0 := by
    refine (hAret_cpt.of_isClosed_subset (hAret_cpt.isClosed.inter
      ((isClosed_eq continuous_norm continuous_const).union isClosed_singleton)) fun u hu => hu.1).prod
      (isCompact_closedBall (0 : Euc 2) 1)
  let W_g : Set (Euc 2 × Euc 2) :=
    euc2ProdToEuc4 ⁻¹' (UF_str ∩ F_str ⁻¹' (K_img ∪ K_col)ᶜ)
  have hWg_open : IsOpen W_g :=
    (hFstr_cd.continuousOn.isOpen_inter_preimage hUF_open (hKimg_cl.union hKcol_cl).isOpen_compl).preimage
      euc2ProdToEuc4CLM.continuous
  have hSbad0_sub : S_bad0 ⊆ W_g := by
    rintro ⟨u, v⟩ ⟨⟨huA, hu1 | hux0⟩, hv⟩
    · have hv1 := mem_closedBall_zero_iff.mp hv
      refine ⟨hKret_sub ⟨(u, v), ⟨huA, hv⟩, rfl⟩, ?_⟩
      rintro (hi | hc)
      · exact Set.disjoint_left.mp hf_disj_K hi (hFstr_outer_K u huA hu1 v hv1)
      · exact Set.disjoint_left.mp hKcol_disj_K hc (hFstr_outer_K u huA hu1 v hv1)
    · subst hux0
      have hv1 := mem_closedBall_zero_iff.mp hv
      refine ⟨hKret_sub ⟨((ownProbe.x₀ l).1, v), ⟨huA, hv⟩, rfl⟩, ?_⟩
      rintro (hi | hc)
      · exact Set.disjoint_left.mp hf_disj_K hi (hFstr_x0_K v hv1)
      · exact Set.disjoint_left.mp hKcol_disj_K hc (hFstr_x0_K v hv1)
  obtain ⟨η₀, hη₀0, hη₀_sub⟩ := hSbad0_cpt.exists_thickening_subset_open hWg_open hSbad0_sub
  let η_out : ℝ := min (min (η₀ / 4) (1 / 8)) (min (m_in / 8) ((1 - ‖(ownProbe.x₀ l).1‖) / 8))
  have hηout0 : 0 < η_out :=
    lt_min (lt_min (by positivity) (by norm_num)) (lt_min (by positivity) (by linarith))
  have hηout_le1 : 2 * η_out < η₀ := by
    have h1 : η_out ≤ η₀ / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hηout_in : ∀ j : Fin (S1.C l).g, 2 * η_out < 1 - (‖(S1.C l).u j‖ + (S1.δ l).1 j) := fun j => by
    have : η_out ≤ m_in / 8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hmin_le j, hmin0]
  have hηout_x0 : 4 * η_out < 1 - ‖(ownProbe.x₀ l).1‖ := by
    have : η_out ≤ (1 - ‖(ownProbe.x₀ l).1‖) / 8 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let r_x0 : ℝ := min (min (η₀ / 4) (ownProbe.δ₀ l / 4)) ((1 - ‖(ownProbe.x₀ l).1‖) / 8)
  have hrx00 : 0 < r_x0 := lt_min (lt_min (by positivity) (by linarith [ownProbe.hδ₀_pos l])) (by linarith)
  have hrx0_le : 2 * r_x0 < η₀ := by
    have : r_x0 ≤ η₀ / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hrx0_d0 : 2 * r_x0 < ownProbe.δ₀ l := by
    have : r_x0 ≤ ownProbe.δ₀ l / 4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith [ownProbe.hδ₀_pos l]
  have hrx0_x0 : 4 * r_x0 < 1 - ‖(ownProbe.x₀ l).1‖ := by
    have : r_x0 ≤ (1 - ‖(ownProbe.x₀ l).1‖) / 8 := min_le_right _ _
    linarith
  let ε_guard : ℝ := min (min (η₀ / 4) ε_max) (r_inj / 8)
  have hεg0 : 0 < ε_guard := lt_min (lt_min (by positivity) hεmax0) (by positivity)
  have hεg_le : 2 * ε_guard < η₀ := by
    have : ε_guard ≤ η₀ / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  let B_guard : Set (Euc 2) := {u ∈ A_ret | 1 - 2 * η_out ≤ ‖u‖ ∨ ‖u - (ownProbe.x₀ l).1‖ ≤ 2 * r_x0}
  have hBg_cpt : IsCompact B_guard :=
    hAret_cpt.of_isClosed_subset
      (hAret_cpt.isClosed.inter
        ((isClosed_le continuous_const continuous_norm).union
          (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)))
      fun _ h => h.1
  have hBg_in_Wg : ∀ u ∈ B_guard, ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε_guard → (u, v) ∈ W_g := by
    intro u ⟨huA, hcase⟩ v hv
    obtain ⟨v', hv'1, hdv⟩ := s32c_radial_proj_unit_dist v (2 * ε_guard) (by positivity) hv
    refine hη₀_sub (Metric.mem_thickening_iff.mpr ?_)
    rcases hcase with hout | hx0
    · have hu_pos : 0 < ‖u‖ := by
        have : η_out ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
        linarith
      let u' : Euc 2 := ‖u‖⁻¹ • u
      have hu'1 : ‖u'‖ = 1 := by
        dsimp only [u']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
      have hu'A : u' ∈ A_ret := by
        refine ⟨hu'1.le, fun j => ?_⟩
        have htri := norm_sub_norm_le u' ((S1.C l).u j)
        rw [hu'1] at htri
        linarith [(S1.C l).size_in (S1.δ l) j]
      refine ⟨(u', v'), ⟨⟨hu'A, Or.inl hu'1⟩, mem_closedBall_zero_iff.mpr hv'1⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, lt_of_le_of_lt hdv hεg_le⟩
      rw [dist_eq_norm, show u - u' = -(‖u‖⁻¹ - 1) • u by dsimp only [u']; module, norm_smul, norm_neg,
        Real.norm_of_nonneg (by rw [sub_nonneg]; exact one_le_inv₀ hu_pos |>.mpr huA.1),
        sub_mul, one_mul, inv_mul_cancel₀ hu_pos.ne']
      linarith
    · have hx0A : (ownProbe.x₀ l).1 ∈ A_ret := by
        have hb := hBall_in (ownProbe.x₀ l).1 (Metric.mem_ball_self (by linarith [ownProbe.hδ₀_pos l]))
        exact ⟨hb.1.le, fun j => by linarith [hb.2 j, ownProbe.hδ₀_pos l]⟩
      refine ⟨((ownProbe.x₀ l).1, v'), ⟨⟨hx0A, Or.inr rfl⟩, mem_closedBall_zero_iff.mpr hv'1⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_le_of_lt (by rwa [dist_eq_norm]) hrx0_le, lt_of_le_of_lt hdv hεg_le⟩
  let K_guard : Set M := F_str '' (euc2ProdToEuc4 '' (B_guard ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_guard)))
  have hKguard_cl : IsClosed K_guard := by
    have h1 : IsCompact (euc2ProdToEuc4 '' (B_guard ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_guard))) :=
      (hBg_cpt.prod (isCompact_closedBall (0 : Euc 2) (1 + 2 * ε_guard))).image euc2ProdToEuc4CLM.continuous
    refine (h1.image_of_continuousOn (hFstr_cd.continuousOn.mono ?_)).isClosed
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact (hBg_in_Wg u hu v (mem_closedBall_zero_iff.mp hv)).1
  have hKguard_disj_img : Disjoint K_img K_guard := by
    rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
    exact (hBg_in_Wg u hu v (mem_closedBall_zero_iff.mp hv)).2 (Or.inl hy)
  have hKguard_disj_col : Disjoint K_col K_guard := by
    rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
    exact (hBg_in_Wg u hu v (mem_closedBall_zero_iff.mp hv)).2 (Or.inr hy)
  -- Step 3: Compact trimmed base `A_trim`, thickening `δ_good`, and sphere-disjoint seam margin `δ_sph`.
  let A_trim : Set (Euc 2) :=
    {u ∈ A_ret | ‖u‖ ≤ 1 - η_out / 2 ∧ r_x0 / 2 ≤ ‖u - (ownProbe.x₀ l).1‖}
  have hAtrim_cpt : IsCompact A_trim :=
    hAret_cpt.of_isClosed_subset
      (hAret_cpt.isClosed.inter
        ((isClosed_le continuous_norm continuous_const).inter
          (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)))
      fun _ h => h.1
  let u_test : Euc 2 := (ownProbe.x₀ l).1 + r_x0 • torusBaseE0
  have hu_test_mem : ∀ d : ℝ, 0 ≤ d →
      ‖u_test‖ ≤ 1 - η_out ∧ r_x0 ≤ ‖u_test - (ownProbe.x₀ l).1‖ ∧
      ∀ j : Fin (S1.C l).g, (S1.δ l).1 j - d ≤ ‖u_test - (S1.C l).u j‖ := fun d hd => by
    have hdu : ‖u_test - (ownProbe.x₀ l).1‖ = r_x0 := by
      dsimp only [u_test]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrx00.le,
        norm_torusBaseE0, mul_one]
    have hb : u_test ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) := by
      rw [Metric.mem_ball, dist_eq_norm, hdu]; linarith
    refine ⟨?_, hdu.ge, fun j => by linarith [(hBall_in u_test hb).2 j, ownProbe.hδ₀_pos l]⟩
    have htri := norm_add_le (ownProbe.x₀ l).1 (r_x0 • torusBaseE0)
    rw [norm_smul, Real.norm_of_nonneg hrx00.le, norm_torusBaseE0, mul_one] at htri
    linarith
  have hAtrim_ne : A_trim.Nonempty := by
    have h := hu_test_mem 0 le_rfl
    exact ⟨u_test, ⟨⟨by linarith [h.1], fun j => by simpa using h.2.2 j⟩, by linarith [h.1], by linarith [h.2.1]⟩⟩
  let W_ok : Set (Euc 2 × Euc 2) :=
    euc2ProdToEuc4 ⁻¹' (UF_str ∩ F_str ⁻¹' (U_shell ∩ (K_ext ∪ K_col)ᶜ))
  have hWok_open : IsOpen W_ok :=
    (hFstr_cd.continuousOn.isOpen_inter_preimage hUF_open
      (hU_open.inter (hK_cl.union hKcol_cl).isOpen_compl)).preimage euc2ProdToEuc4CLM.continuous
  have hAtrim_sub_Wok : A_trim ×ˢ Metric.closedBall (0 : Euc 2) 1 ⊆ W_ok := by
    rintro ⟨u, v⟩ ⟨⟨huA, hu_out, hu_x0⟩, hv⟩
    have hv1 := mem_closedBall_zero_iff.mp hv
    have hu1 : ‖u‖ < 1 := by linarith
    have hne : u ≠ (ownProbe.x₀ l).1 := fun h => by rw [h, sub_self, norm_zero] at hu_x0; linarith
    have hy_ret := hFstr_mem_S1 u huA v hv1
    refine ⟨hKret_sub ⟨(u, v), ⟨huA, hv⟩, rfl⟩, hS1_shell _ (hRet_sub_S1 hy_ret), ?_⟩
    rintro (hK | hC)
    · exact hFstr_lt1_notK u huA hu1 hne ⟨v, hv⟩ hK
    · exact Set.disjoint_left.mp hKcol_disj_S1 hC (hRet_sub_S1 hy_ret)
  obtain ⟨δ_ok, hδok0, hδok_sub⟩ :=
    (hAtrim_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).exists_thickening_subset_open hWok_open hAtrim_sub_Wok
  -- Sphere-disjointness of the puncture seam rings `{‖u - u_j‖ = δ_j} × ClosedD2`:
  let S_ring0 : Set (Euc 2 × Euc 2) :=
    ({u ∈ A_ret | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ = (S1.δ l).1 j}) ×ˢ Metric.closedBall (0 : Euc 2) 1
  have hSring0_cpt : IsCompact S_ring0 := by
    refine (hAret_cpt.of_isClosed_subset (IsClosed.inter (s₂ := {u : Euc 2 | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ = (S1.δ l).1 j})
      hAret_cpt.isClosed ?_) fun _ h => h.1).prod
      (isCompact_closedBall (0 : Euc 2) 1)
    have hEq : {u : Euc 2 | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ = (S1.δ l).1 j} =
        ⋃ j : Fin (S1.C l).g, {u : Euc 2 | ‖u - (S1.C l).u j‖ = (S1.δ l).1 j} := by
      ext u; simp
    change IsClosed {u : Euc 2 | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ = (S1.δ l).1 j}
    rw [hEq]
    exact isClosed_iUnion_of_finite fun j => isClosed_eq (continuous_id.sub continuous_const).norm continuous_const
  let W_sph : Set (Euc 2 × Euc 2) :=
    euc2ProdToEuc4 ⁻¹' (UF_str ∩ F_str ⁻¹' (Set.range (S'.sphere l).core)ᶜ)
  have hWsph_open : IsOpen W_sph :=
    (hFstr_cd.continuousOn.isOpen_inter_preimage hUF_open
      (isCompact_range (S'.sphere l).core.continuous).isClosed.isOpen_compl).preimage
      euc2ProdToEuc4CLM.continuous
  have hSring0_sub_Wsph : S_ring0 ⊆ W_sph := by
    rintro ⟨u, v⟩ ⟨⟨huA, j, hdj⟩, hv⟩
    have hv1 := mem_closedBall_zero_iff.mp hv
    refine ⟨hKret_sub ⟨(u, v), ⟨huA, hv⟩, rfl⟩, ?_⟩
    have hnotb : u ∉ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) := fun hb => by
      linarith [(hBall_in u hb).2 j, ownProbe.hδ₀_pos l]
    have hfix : F_str (euc2ProdToEuc4 (u, v)) = F (euc2ProdToEuc4 (u, v)) := by
      dsimp only [F_str, Function.comp_apply]; rw [hΦ_out u v fun h => hnotb h.1]
    change F_str (euc2ProdToEuc4 (u, v)) ∉ Set.range (S'.sphere l).core
    rw [hfix]
    have hmem : F (euc2ProdToEuc4 (u, v)) ∈ F '' (handleToEuc4 ''
        {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j}) :=
      ⟨euc2ProdToEuc4 (u, v), ⟨(⟨u, mem_closedBall_zero_iff.mpr huA.1⟩, ⟨v, hv⟩), hdj, rfl⟩, rfl⟩
    rw [← (S1.t l).hbase_inter_torus j] at hmem
    intro hS
    exact Set.disjoint_left.mp (S'.hDisj_tor l l j) hS hmem.2
  obtain ⟨δ_sph, hδsph0, hδsph_sub⟩ := hSring0_cpt.exists_thickening_subset_open hWsph_open hSring0_sub_Wsph
  -- Choose `δ_good`, `δ_u`, `ε`, `δ_max` cleanly from all positive bounds:
  let δ_good : ℝ := min (min (min (δ_ok / 4) (r_inj / 8)) (min (η_out / 4) (r_x0 / 4)))
    (min (min (m_rad / 4) (m_gap / 4)) (min (δ_sph / 4) ε_guard))
  have hδg0 : 0 < δ_good :=
    lt_min (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
      (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) hεg0))
  have hδg_ok : δ_good ≤ δ_ok / 4 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδg_inj : δ_good ≤ r_inj / 8 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδg_out : δ_good ≤ η_out / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδg_x0 : δ_good ≤ r_x0 / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hδg_rad : δ_good ≤ m_rad / 4 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδg_gap : δ_good ≤ m_gap / 4 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδg_sph : δ_good ≤ δ_sph / 4 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδg_epsg : δ_good ≤ ε_guard := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  let δ_u : ℝ := δ_good / 4
  let ε : ℝ := δ_good / 4
  let δ_max : ℝ := δ_good / 16
  have hδu0 : 0 < δ_u := by positivity
  have hε0 : 0 < ε := by positivity
  have hδmax0 : 0 < δ_max := by positivity
  -- Helper: any `w` with `‖w‖ ≤ 1 - η_out`, `r_x0 ≤ ‖w - x₀‖`, `∀ j, δ_j - d ≤ ‖w - u_j‖` (for `d ≤ δ_good / 2`)
  -- lies within distance `d` of `A_trim`!
  let A_ext : ℝ → Set (Euc 2) := fun d =>
    {u : Euc 2 | ‖u‖ ≤ 1 - η_out ∧ r_x0 ≤ ‖u - (ownProbe.x₀ l).1‖ ∧
      ∀ j : Fin (S1.C l).g, (S1.δ l).1 j - d ≤ ‖u - (S1.C l).u j‖}
  have hAext_cpt : ∀ d : ℝ, IsCompact (A_ext d) := fun d => by
    refine (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset ?_ fun u hu =>
      mem_closedBall_zero_iff.mpr (by linarith [hu.1])
    refine IsClosed.inter (s₁ := {u : Euc 2 | ‖u‖ ≤ 1 - η_out}) (isClosed_le continuous_norm continuous_const)
      (IsClosed.inter (s₁ := {u : Euc 2 | r_x0 ≤ ‖u - (ownProbe.x₀ l).1‖})
        (s₂ := {u : Euc 2 | ∀ j : Fin (S1.C l).g, (S1.δ l).1 j - d ≤ ‖u - (S1.C l).u j‖})
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm) ?_)
    have hEq : {u : Euc 2 | ∀ j : Fin (S1.C l).g, (S1.δ l).1 j - d ≤ ‖u - (S1.C l).u j‖} =
        ⋂ j : Fin (S1.C l).g, {u : Euc 2 | (S1.δ l).1 j - d ≤ ‖u - (S1.C l).u j‖} := by
      ext u; simp
    change IsClosed {u : Euc 2 | ∀ j : Fin (S1.C l).g, (S1.δ l).1 j - d ≤ ‖u - (S1.C l).u j‖}
    rw [hEq]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hAext_ne : ∀ d : ℝ, 0 ≤ d → (A_ext d).Nonempty := fun d hd => ⟨u_test, hu_test_mem d hd⟩
  have hAext_near_Atrim : ∀ d : ℝ, 0 ≤ d → d ≤ δ_good / 2 → ∀ w ∈ A_ext d,
      ∃ w' ∈ A_trim, dist w w' ≤ d := by
    intro d hd0 hd_le w hw
    by_cases hret : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖w - (S1.C l).u j‖
    · exact ⟨w, ⟨⟨by linarith [hw.1], hret⟩, by linarith [hw.1], by linarith [hw.2.1]⟩, by simpa using hd0⟩
    · push Not at hret
      rcases hret with ⟨j, hlt⟩
      have hdw_lo : (S1.δ l).1 j - d ≤ ‖w - (S1.C l).u j‖ := hw.2.2 j
      have hdw_pos : 0 < ‖w - (S1.C l).u j‖ := by linarith [hmrad_le j]
      let t_sc : ℝ := (S1.δ l).1 j / ‖w - (S1.C l).u j‖
      let w' : Euc 2 := (S1.C l).u j + t_sc • (w - (S1.C l).u j)
      have hw'_dist : dist w w' ≤ d := by
        have hcoef : (1 : ℝ) - t_sc = -(((S1.δ l).1 j - ‖w - (S1.C l).u j‖) / ‖w - (S1.C l).u j‖) := by
          dsimp only [t_sc]; field_simp [hdw_pos.ne']; ring
        have hsub : w - w' = -(((S1.δ l).1 j - ‖w - (S1.C l).u j‖) / ‖w - (S1.C l).u j‖) • (w - (S1.C l).u j) := by
          rw [← hcoef]; dsimp only [w']; module
        rw [dist_eq_norm, hsub, norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg (by linarith) hdw_pos.le),
          div_mul_cancel₀ _ hdw_pos.ne']
        linarith
      have hw'_j : ‖w' - (S1.C l).u j‖ = (S1.δ l).1 j := by
        dsimp only [w', t_sc]; rw [add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg ((S1.C l).size_pos (S1.δ l) j).le hdw_pos.le),
          div_mul_cancel₀ _ hdw_pos.ne']
      refine ⟨w', ⟨⟨?_, fun m => ?_⟩, ?_, ?_⟩, hw'_dist⟩
      · have := norm_sub_norm_le w' w; rw [← dist_eq_norm, dist_comm] at this; linarith [hw.1]
      · by_cases hmj : m = j
        · rw [hmj, hw'_j]
        · have htri := norm_sub_norm_le ((S1.C l).u j - (S1.C l).u m) ((S1.C l).u j - w')
          rw [show ((S1.C l).u j - (S1.C l).u m) - ((S1.C l).u j - w') = w' - (S1.C l).u m by abel,
            norm_sub_rev ((S1.C l).u j) w', hw'_j] at htri
          linarith [(S1.C l).size_gap (S1.δ l) (Ne.symm hmj)]
      · have := norm_sub_norm_le w' w; rw [← dist_eq_norm, dist_comm] at this; linarith [hw.1]
      · have htri := norm_sub_norm_le (w - (ownProbe.x₀ l).1) (w - w')
        rw [show (w - (ownProbe.x₀ l).1) - (w - w') = w' - (ownProbe.x₀ l).1 by abel,
          ← dist_eq_norm w w'] at htri
        linarith [hw.2.1]
  have hCth_sub_Wok : ∀ d : ℝ, 0 ≤ d → d ≤ δ_good / 2 →
      ∀ u ∈ Metric.cthickening δ_u (A_ext d), ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε → (u, v) ∈ W_ok := by
    intro d hd0 hd_le u hu v hv
    obtain ⟨w, hw, hduw⟩ := (hAext_cpt d).exists_infDist_eq_dist (hAext_ne d hd0) u
    have hduw_le : dist u w ≤ δ_u := by
      rw [← hduw]; exact ENNReal.toReal_le_of_le_ofReal hδu0.le (Metric.mem_cthickening_iff.mp hu)
    obtain ⟨w', hw', hdww'⟩ := hAext_near_Atrim d hd0 hd_le w hw
    obtain ⟨v', hv'1, hdv⟩ := s32c_radial_proj_unit_dist v (2 * ε) (by positivity) hv
    refine hδok_sub (Metric.mem_thickening_iff.mpr ⟨(w', v'), ⟨hw', mem_closedBall_zero_iff.mpr hv'1⟩, ?_⟩)
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_le_of_lt ((dist_triangle u w w').trans (add_le_add hduw_le hdww')) (by dsimp only [δ_u]; linarith),
      lt_of_le_of_lt hdv (by dsimp only [ε]; linarith)⟩
  have hCth_sub_inj : ∀ d : ℝ, 0 ≤ d → d ≤ δ_good / 2 →
      euc2ProdToEuc4 '' (((A_ret ∪ A_ext d) ∪ Metric.cthickening δ_u (A_ext d)) ×ˢ
        Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ Metric.thickening r_inj K_ret := by
    intro d hd0 hd_le
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hv_le := mem_closedBall_zero_iff.mp hv
    obtain ⟨v', hv'1, hdv⟩ := s32c_radial_proj_unit_dist v (2 * ε) (by positivity) hv_le
    have hu_near : ∃ w' ∈ A_ret, dist u w' ≤ δ_u + d := by
      rcases hu with (huR | huE) | huC
      · exact ⟨u, huR, by rw [dist_self]; positivity⟩
      · obtain ⟨w', hw', hdw⟩ := hAext_near_Atrim d hd0 hd_le u huE
        exact ⟨w', hw'.1, hdw.trans (by linarith)⟩
      · obtain ⟨w, hw, hduw⟩ := (hAext_cpt d).exists_infDist_eq_dist (hAext_ne d hd0) u
        have hduw_le : dist u w ≤ δ_u := by
          rw [← hduw]; exact ENNReal.toReal_le_of_le_ofReal hδu0.le (Metric.mem_cthickening_iff.mp huC)
        obtain ⟨w', hw', hdww'⟩ := hAext_near_Atrim d hd0 hd_le w hw
        exact ⟨w', hw'.1, (dist_triangle u w w').trans (add_le_add hduw_le hdww')⟩
    obtain ⟨w', hw'R, hduw'⟩ := hu_near
    refine Metric.mem_thickening_iff.mpr
      ⟨euc2ProdToEuc4 (w', v'), ⟨(w', v'), ⟨hw'R, mem_closedBall_zero_iff.mpr hv'1⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm, s32c_euc2ProdToEuc4_sub]
    calc ‖euc2ProdToEuc4 (u - w', v - v')‖
        ≤ ‖u - w'‖ + ‖v - v'‖ := s32c_norm_euc2ProdToEuc4_le _ _
      _ = dist u w' + dist v v' := by rw [dist_eq_norm, dist_eq_norm]
      _ ≤ (δ_u + d) + 2 * ε := add_le_add hduw' hdv
      _ < r_inj := by dsimp only [δ_u, ε]; linarith
  -- Step 4: Smooth transversality re-smoothing on `A_ext (2 * δ_max)` via `r2b_chart_local_transv_cover`!
  let g : Euc 2 → M := fun u => F_str (euc2ProdToEuc4 (u, 0))
  let U_g : Set (Euc 2) := (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) ⁻¹' UF_str
  have hUg_open : IsOpen U_g :=
    hUF_open.preimage (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  have hg_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g U_g :=
    hFstr_cd.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffOn
      fun _ hu => hu
  have hA2max_sub_Ug : A_ext (2 * δ_max) ⊆ U_g := fun u hu =>
    (hCth_sub_Wok (2 * δ_max) (by positivity) (by dsimp only [δ_max]; linarith) u
      (Metric.self_subset_cthickening (A_ext (2 * δ_max)) hu) 0 (by simp; positivity)).1
  obtain ⟨B_tr, surf_tr, hsurf_sm, hsurf_cov⟩ :=
    r2b_chart_local_transv_cover hUg_open (hAext_cpt (2 * δ_max)) hA2max_sub_Ug hg_cd
  let Q_core : Set M := g '' A_ext (2 * δ_max)
  have hQcore_cl : IsClosed Q_core :=
    ((hAext_cpt (2 * δ_max)).image_of_continuousOn (hg_cd.continuousOn.mono hA2max_sub_Ug)).isClosed
  have hΦ'_disj_Q : Disjoint (Φ_col '' Metric.thickening ρ' parabLensBdry4D) Q_core := by
    rw [Set.disjoint_left]; rintro y hy ⟨u, hu, rfl⟩
    exact (hCth_sub_Wok (2 * δ_max) (by positivity) (by dsimp only [δ_max]; linarith) u
      (Metric.self_subset_cthickening (A_ext (2 * δ_max)) hu) 0 (by simp; positivity)).2.2 (Or.inr (Set.image_mono hth'_sub hy))
  obtain ⟨f_sm, U_f, hUf_open, hLens_Uf, hf_cd, hf_sm_bdry, hf_sm_disj, hf_sm_shell, hf_sm_tr, -⟩ :=
    s32c_resmooth_transv_on_lens P.continuous_r hc hL hcL hη_lip (hK_cl.union hKguard_cl)
      hρ'0 hρ'1
      (hΦ_sm.mono (hth'_sub.trans hcth_sub))
      (hΦ_inj.mono (hth'_sub.trans hcth_sub))
      (fun z hz => hΦ_bij z (hcth_sub (hth'_sub hz)))
      (Disjoint.union_right (hKcol_disj_K.mono_left (Set.image_mono hth'_sub))
        (hKguard_disj_col.mono_left (Set.image_mono hth'_sub)))
      (fun y hy => hΦ_shell y (Set.image_mono (hth'_sub.trans hcth_sub) hy))
      hf_cont hf_bdry
      (Disjoint.union_right hf_disj_K hKguard_disj_img)
      hf_shell zero_lt_one hQcore_cl hΦ'_disj_Q hsurf_sm
  -- Step 5: Finiteness of hits on `A_ext δ_max` → pick `δ_seam ∈ (0, δ_max)` avoiding all puncture hit radii!
  have hHit_away_outer_x0 : ∀ p ∈ parabLens2D, ∀ x ∈ A_ext (2 * δ_max), f_sm p = g x →
      ‖x‖ < 1 - η_out ∧ r_x0 < ‖x - (ownProbe.x₀ l).1‖ := by
    intro p hp x hx hfx
    refine ⟨lt_of_le_of_ne hx.1 fun hEq => ?_, lt_of_le_of_ne hx.2.1 fun hEq => ?_⟩
    · have hxR : x ∈ A_ret := ⟨by linarith, fun j => by
        have htri := norm_sub_norm_le x ((S1.C l).u j)
        rw [hEq] at htri; linarith [hηout_in j]⟩
      exact Set.disjoint_left.mp hf_sm_disj ⟨p, hp, rfl⟩
        (Or.inr ⟨euc2ProdToEuc4 (x, 0), ⟨(x, 0), ⟨⟨hxR, Or.inl (by linarith)⟩,
          mem_closedBall_zero_iff.mpr (by simp; positivity)⟩, rfl⟩, hfx.symm⟩)
    · have hb : x ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) := by
        rw [Metric.mem_ball, dist_eq_norm, ← hEq]; linarith
      have hxR : x ∈ A_ret := ⟨(hBall_in x hb).1.le, fun j => by linarith [(hBall_in x hb).2 j, ownProbe.hδ₀_pos l]⟩
      exact Set.disjoint_left.mp hf_sm_disj ⟨p, hp, rfl⟩
        (Or.inr ⟨euc2ProdToEuc4 (x, 0), ⟨(x, 0), ⟨⟨hxR, Or.inr (by linarith)⟩,
          mem_closedBall_zero_iff.mpr (by simp; positivity)⟩, rfl⟩, hfx.symm⟩)
  have hAext_int : ∀ (d : ℝ) (x : Euc 2), ‖x‖ < 1 - η_out → r_x0 < ‖x - (ownProbe.x₀ l).1‖ →
      (∀ j : Fin (S1.C l).g, (S1.δ l).1 j - d < ‖x - (S1.C l).u j‖) → x ∈ interior (A_ext d) := by
    intro d x h1 h2 h3
    let V : Set (Euc 2) :=
      {u : Euc 2 | ‖u‖ < 1 - η_out} ∩ {u : Euc 2 | r_x0 < ‖u - (ownProbe.x₀ l).1‖} ∩
        ⋂ j : Fin (S1.C l).g, {u : Euc 2 | (S1.δ l).1 j - d < ‖u - (S1.C l).u j‖}
    have hV_open : IsOpen V :=
      ((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)).inter
        (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
    have hV_sub : V ⊆ A_ext d := fun u ⟨⟨hu1, hu2⟩, hu3⟩ =>
      ⟨hu1.le, hu2.le, fun j => (Set.mem_iInter.mp hu3 j).le⟩
    exact mem_interior.mpr ⟨V, hV_sub, hV_open, ⟨⟨h1, h2⟩, Set.mem_iInter.mpr h3⟩⟩
  let S_hit_max : Set (Euc 2) := {p ∈ parabLens2D | ∃ x ∈ A_ext δ_max, f_sm p = g x}
  have hShit_max_fin : S_hit_max.Finite := by
    have hK_cpt : IsCompact (g '' A_ext δ_max) :=
      (hAext_cpt δ_max).image_of_continuousOn (hg_cd.continuousOn.mono fun u hu => hA2max_sub_Ug
        ⟨hu.1, hu.2.1, fun j => by linarith [hu.2.2 j]⟩)
    have hShit_cpt : IsCompact S_hit_max := by
      have hEq : S_hit_max = parabLens2D ∩ f_sm ⁻¹' (g '' A_ext δ_max) := by
        ext p; simp [S_hit_max, eq_comm]
      rw [hEq]
      exact isCompact_parabLens2D.of_isClosed_subset
        ((hf_cd.continuousOn.mono hLens_Uf).preimage_isClosed_of_isClosed
          isCompact_parabLens2D.isClosed hK_cpt.isClosed)
        (fun _ h => h.1)
    have h2_inj : Set.InjOn F_str (euc2ProdToEuc4 '' (A_ext (2 * δ_max) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) :=
      hrinj.mono ((Set.image_mono (Set.prod_mono
        (fun u hu => Or.inl (Or.inr hu)) Set.Subset.rfl)).trans
        (hCth_sub_inj (2 * δ_max) (by positivity) (by dsimp only [δ_max]; linarith)))
    refine s32c_finite_of_compact_isolated hShit_cpt fun p hpS => ?_
    obtain ⟨hpL, x, hxM, hfx⟩ := hpS
    have hx2 : x ∈ A_ext (2 * δ_max) := ⟨hxM.1, hxM.2.1, fun j => by linarith [hxM.2.2 j]⟩
    have hx_o := hHit_away_outer_x0 p hpL x hx2 hfx
    have hxInt : x ∈ interior (A_ext (2 * δ_max)) :=
      hAext_int (2 * δ_max) x hx_o.1 hx_o.2 fun j => by linarith [hxM.2.2 j]
    have hpInt : p ∈ parabLensInt2D := by
      by_contra hnotInt
      have hpB : p ∈ parabLensBdry2D := by
        refine ⟨hpL.1, ?_⟩
        by_contra hnot; push Not at hnot
        have h1 : |p 0| < 1 := lt_of_le_of_ne hpL.1 fun habs => by
          have hsq : p 0 ^ 2 = 1 := by rw [← sq_abs, habs]; norm_num
          exact hnot.1 (le_antisymm (by linarith [hpL.2.2]) (by linarith [hpL.2.1]))
        exact hnotInt ⟨h1, lt_of_le_of_ne hpL.2.1 (Ne.symm hnot.1), lt_of_le_of_ne hpL.2.2 hnot.2⟩
      have hcol : f_sm p ∈ Φ_col '' Metric.thickening ρ' parabLensBdry4D := by
        rw [hf_sm_bdry p hpB]
        exact ⟨_, Metric.self_subset_thickening hρ'0 parabLensBdry4D ⟨by simp, by simp, hpB.1, hpB.2⟩, rfl⟩
      exact Set.disjoint_left.mp hΦ'_disj_Q hcol ⟨x, hx2, hfx.symm⟩
    obtain ⟨rU, hrU0, hrUsub⟩ := Metric.isOpen_iff.mp isOpen_parabLensInt2D p hpInt
    have htr : IsManifoldTransverseAt 4 g f_sm x p :=
      hsurf_cov f_sm p (hf_sm_tr p hpL ⟨x, hx2, hfx.symm⟩) x hx2
    obtain ⟨ρ, _, _, _, hρ0, _, _, _, _, _, _, huniq⟩ :=
      r2b_transverse_hit_to_meridian_circle hUF_open
        (hA2max_sub_Ug hx2) hFstr_cd (hFstr_bij _ (hA2max_sub_Ug hx2))
        hUf_open (hLens_Uf hpL) hf_cd hfx htr isOpen_interior hxInt (half_pos hrU0) zero_lt_one
        ((Metric.closedBall_subset_ball (half_lt_self hrU0)).trans
          (hrUsub.trans (parabLensInt2D_subset_parabLens2D.trans hLens_Uf)))
        (fun u hu v hv => (hCth_sub_Wok (2 * δ_max) (by positivity) (by dsimp only [δ_max]; linarith) u
          (Metric.self_subset_cthickening (A_ext (2 * δ_max)) (interior_subset hu)) v (by linarith)).1)
    refine ⟨ρ, hρ0, fun q ⟨hqB, hqS⟩ => ?_⟩
    by_contra hqp
    rcases hqS with ⟨_, x', hx'M, hfqx'⟩
    have hx'2 : x' ∈ A_ext (2 * δ_max) := ⟨hx'M.1, hx'M.2.1, fun j => by linarith [hx'M.2.2 j]⟩
    obtain ⟨u, huInt, v, hv0, hv1, hfquv⟩ := huniq q (Metric.ball_subset_closedBall hqB) hqp
    have hEq_z : euc2ProdToEuc4 (x', 0) = euc2ProdToEuc4 (u, v) :=
      h2_inj ⟨(x', 0), ⟨hx'2, mem_closedBall_zero_iff.mpr (by simp; positivity)⟩, rfl⟩
        ⟨(u, v), ⟨interior_subset huInt, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
        (hfqx'.symm.trans hfquv)
    have hv_zero : (0 : Euc 2) = v := by
      have := congrArg (fun z => (euc4ToEuc2Prod z).2) hEq_z
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
    rw [← hv_zero, norm_zero] at hv0; exact lt_irrefl 0 hv0
  choose x_of hx_ofM hx_of_eq using fun p : S_hit_max => p.2.2
  let Bad_δ : Set ℝ :=
    ⋃ p : S_hit_max, ⋃ j : Fin (S1.C l).g, {(S1.δ l).1 j - ‖x_of p - (S1.C l).u j‖}
  have hBad_fin : Bad_δ.Finite := by
    let _ : Finite S_hit_max := hShit_max_fin.to_subtype
    exact Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Set.finite_singleton _
  have hDiff_ne : (Set.Ioo (0 : ℝ) δ_max \ Bad_δ).Nonempty :=
    ((Set.Ioo_infinite hδmax0).sdiff hBad_fin).nonempty
  obtain ⟨δ_seam, ⟨hδs0, hδs_lt⟩, hδs_notBad⟩ := hDiff_ne
  -- Step 6: Meridian caps `hCap` at every `x ∈ interior (A_ext δ_seam)` avoiding `K_ext ∪ A_full ×ˢ ClosedD2`!
  let A_full : Set (Euc 2) := A_ret ∪ A_ext δ_seam
  let K_ring : Set M := F_str '' (euc2ProdToEuc4 ''
    ({u ∈ A_ext δ_seam | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j} ×ˢ
      Metric.closedBall (0 : Euc 2) 1))
  have hKring_cl : IsClosed K_ring := by
    have hU_cpt : IsCompact {u ∈ A_ext δ_seam | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j} := by
      refine (hAext_cpt δ_seam).of_isClosed_subset (IsClosed.inter
        (s₂ := {u : Euc 2 | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j}) (hAext_cpt δ_seam).isClosed ?_) fun _ h => h.1
      have hEq : {u : Euc 2 | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j} =
          ⋃ j : Fin (S1.C l).g, {u : Euc 2 | ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j} := by ext u; simp
      change IsClosed {u : Euc 2 | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j}
      rw [hEq]
      exact isClosed_iUnion_of_finite fun j => isClosed_le (continuous_id.sub continuous_const).norm continuous_const
    have h1 : IsCompact (euc2ProdToEuc4 '' ({u ∈ A_ext δ_seam | ∃ j : Fin (S1.C l).g,
        ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j} ×ˢ Metric.closedBall (0 : Euc 2) 1)) :=
      (hU_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
    refine (h1.image_of_continuousOn (hFstr_cd.continuousOn.mono ?_)).isClosed
    rintro _ ⟨⟨u, v⟩, ⟨⟨hu, _⟩, hv⟩, rfl⟩
    exact (hCth_sub_Wok δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith) u
      (Metric.self_subset_cthickening (A_ext δ_seam) hu) v (by linarith [mem_closedBall_zero_iff.mp hv])).1
  have hSph_disj_ring : Disjoint (Set.range (S'.sphere l).core) K_ring := by
    rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨u, v⟩, ⟨⟨huE, j, hdj⟩, hv⟩, rfl⟩, rfl⟩
    have hdw_lo : (S1.δ l).1 j - δ_seam ≤ ‖u - (S1.C l).u j‖ := huE.2.2 j
    have hdw_pos : 0 < ‖u - (S1.C l).u j‖ := by
      dsimp only [δ_max] at hδs_lt; linarith [hmrad_le j]
    let u' : Euc 2 := (S1.C l).u j + ((S1.δ l).1 j / ‖u - (S1.C l).u j‖) • (u - (S1.C l).u j)
    have hduu' : dist u u' ≤ δ_seam := by
      have hcoef : (1 : ℝ) - (S1.δ l).1 j / ‖u - (S1.C l).u j‖ =
          -(((S1.δ l).1 j - ‖u - (S1.C l).u j‖) / ‖u - (S1.C l).u j‖) := by
        field_simp [hdw_pos.ne']; ring
      have hsub : u - u' = -(((S1.δ l).1 j - ‖u - (S1.C l).u j‖) / ‖u - (S1.C l).u j‖) • (u - (S1.C l).u j) := by
        rw [← hcoef]; dsimp only [u']; module
      rw [dist_eq_norm, hsub, norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg (by linarith) hdw_pos.le),
        div_mul_cancel₀ _ hdw_pos.ne']
      linarith
    have hu'j : ‖u' - (S1.C l).u j‖ = (S1.δ l).1 j := by
      dsimp only [u']; rw [add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg ((S1.C l).size_pos (S1.δ l) j).le hdw_pos.le),
        div_mul_cancel₀ _ hdw_pos.ne']
    have hu'A : u' ∈ A_ret := by
      refine ⟨?_, fun m => ?_⟩
      · have := norm_sub_norm_le u' u; rw [← dist_eq_norm, dist_comm] at this
        dsimp only [δ_max] at hδs_lt; linarith [huE.1]
      · by_cases hmj : m = j
        · rw [hmj, hu'j]
        · have htri := norm_sub_norm_le ((S1.C l).u j - (S1.C l).u m) ((S1.C l).u j - u')
          rw [show ((S1.C l).u j - (S1.C l).u m) - ((S1.C l).u j - u') = u' - (S1.C l).u m by abel,
            norm_sub_rev ((S1.C l).u j) u', hu'j] at htri
          linarith [(S1.C l).size_gap (S1.δ l) (Ne.symm hmj)]
    have hmem_W : (u, v) ∈ W_sph := hδsph_sub (Metric.mem_thickening_iff.mpr
      ⟨(u', v), ⟨⟨hu'A, j, hu'j⟩, hv⟩, by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        dsimp only [δ_max] at hδs_lt; linarith⟩)
    exact hmem_W.2 hy
  have hDinj_inj : Set.InjOn F_str (euc2ProdToEuc4 ''
      ((A_full ∪ Metric.cthickening δ_u (A_ext δ_seam)) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) :=
    hrinj.mono (hCth_sub_inj δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith))
  have hAfull_sub_S1ring : F_str '' (euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2)) ⊆
      K_ring ∪ (S1.T l).stage.toThickened.thickening := by
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨huR | huE, hv⟩, rfl⟩, rfl⟩
    · exact Or.inr (hRet_sub_S1 (hFstr_mem_S1 u huR v (mem_closedBall_zero_iff.mp hv)))
    · by_cases hret : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖
      · exact Or.inr (hRet_sub_S1 (hFstr_mem_S1 u ⟨by linarith [huE.1], hret⟩ v (mem_closedBall_zero_iff.mp hv)))
      · push Not at hret; rcases hret with ⟨j, hlt⟩
        exact Or.inl ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨⟨huE, j, hlt.le⟩, hv⟩, rfl⟩, rfl⟩
  -- Helper: meridian cap at radius `1 + ε` for ANY `u₀ ∈ Metric.cthickening δ_u (A_ext δ_seam)`
  -- with `‖u₀‖ < 1`, `u₀ ≠ x₀ l`, `∀ j, δ_j < ‖u₀ - u_j‖`:
  have hCap_strict : ∀ u₀ : Euc 2, u₀ ∈ Metric.cthickening δ_u (A_ext δ_seam) →
      ‖u₀‖ < 1 → u₀ ≠ (ownProbe.x₀ l).1 →
      (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u₀ - (S1.C l).u j‖) →
      ∃ D_mer : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_mer (boundaryS1ToD2 z) = F_str (euc2ProdToEuc4 (u₀, (1 + ε) • z.1))) ∧
        Disjoint (Set.range D_mer) (K_ext ∪ F_str '' (euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2))) ∧
        Set.range D_mer ⊆ U_shell := by
    intro u₀ hu₀C hu₀1 hu₀_ne hu₀_ret
    have hBase_avoid' : ∀ u : Euc 2, ‖u‖ < 1 → u ≠ (ownProbe.x₀ l).1 →
        (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) → ∀ v : ClosedD2,
        F_str (euc2ProdToEuc4 (u, v.1)) ∉ K_ext ∪ K_ring := by
      intro u hu1 hune huret v hmem
      rcases hmem with hK | hR
      · exact hFstr_lt1_notK u ⟨hu1.le, fun j => (huret j).le⟩ hu1 hune v hK
      · rcases hR with ⟨_, ⟨⟨u', v'⟩, ⟨⟨hu'E, j, hdj⟩, hv'⟩, rfl⟩, hEq⟩
        have hz_eq : euc2ProdToEuc4 (u', v') = euc2ProdToEuc4 (u, v.1) :=
          hDinj_inj ⟨(u', v'), ⟨Or.inl (Or.inr hu'E), mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv'])⟩, rfl⟩
            ⟨(u, v.1), ⟨Or.inl (Or.inl ⟨hu1.le, fun j => (huret j).le⟩), mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp v.2])⟩, rfl⟩
            hEq
        have hu_eq : u' = u := by
          have := congrArg (fun w => (euc4ToEuc2Prod w).1) hz_eq
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
        rw [hu_eq] at hdj; linarith [huret j]
    have hSmall := r2b_stage1_str_base_cap_uncond Qv hLift ownProbe S1 S2_r1 S' l
      Φ ε_max hεmax0 hΦ_snd hΦ_out hΦ_iff hBall_in hpres_A hpres_lt1 hpres_ret
      hUF_open hFstr_cd hFstr_bij hKret_sub hKret_inj hImg_eq
      (hK_cl.union hKring_cl) hU_open (Disjoint.union_right hSph_avoid hSph_disj_ring)
      (fun y hy => hSph_shell y hy) hBase_avoid'
      (fun u hu1 huret v => hS1_shell _ (hRet_sub_S1 (hFstr_mem_S1 u ⟨hu1.le, fun j => (huret j).le⟩ v.1
        (mem_closedBall_zero_iff.mp v.2))))
      hu₀1 hu₀_ne hu₀_ret
    have hcap_res := r2b_lift_meridian_cap_radius
      (G_rad := fun s w => F_str (euc2ProdToEuc4 (u₀, min s (1 + ε) • w.1)))
      (K_bad := K_ext ∪ F_str '' (euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2))) (U_shell := U_shell) ?_ hε0 ?_ ?_
    · rcases hcap_res with ⟨D, hDb, hDd, hDs⟩
      exact ⟨D, fun w => by simpa [min_self] using hDb w, hDd, hDs⟩
    · intro ε₁ ε₂ hε₁0 hε₁₂
      have ht_c : Continuous (fun p : unitInterval × BoundaryS1 =>
          min ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁)) (1 + ε)) :=
        ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
          ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).min continuous_const)
      have hv_c : Continuous (fun p : unitInterval × BoundaryS1 =>
          min ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁)) (1 + ε) • p.2.1) :=
        ht_c.smul (continuous_subtype_val.comp continuous_snd)
      have harg : Continuous (fun p : unitInterval × BoundaryS1 =>
          euc2ProdToEuc4 (u₀, min ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁)) (1 + ε) • p.2.1)) :=
        euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk hv_c)
      exact hFstr_cd.continuousOn.comp_continuous harg fun p => by
        refine (hCth_sub_Wok δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith) u₀ hu₀C _ ?_).1
        have hpos_m : 0 ≤ min ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁)) (1 + ε) :=
          le_min (by nlinarith [p.1.2.1, p.1.2.2]) (by linarith)
        rw [norm_smul, norm_eq_one_of_boundaryS1 p.2, mul_one, Real.norm_of_nonneg hpos_m]
        exact (min_le_right _ _).trans (by linarith)
    · obtain ⟨ε₀, hε₀0, hD⟩ := hSmall
      refine ⟨min ε₀ ε, lt_min hε₀0 hε0, fun ε' hε'0 hε'le => ?_⟩
      obtain ⟨D, hDb, hDd, hDs⟩ := hD ε' hε'0 (hε'le.trans (min_le_left _ _))
      have hmin_eq : min (1 + ε') (1 + ε) = 1 + ε' := min_eq_left (by linarith [hε'le.trans (min_le_right _ _)])
      refine ⟨D, fun w => by simpa [hmin_eq, F_str, F] using hDb w, hDd.mono_right ?_, hDs⟩
      rintro y (hK | hAf)
      · exact Or.inl (Or.inl hK)
      · rcases hAfull_sub_S1ring hAf with hR | hS1
        · exact Or.inl (Or.inr hR)
        · exact Or.inr hS1
    · intro s hs1 hs_le w
      have hmin_eq : min s (1 + ε) = s := min_eq_left hs_le
      rw [hmin_eq]
      have hns : ‖s • w.1‖ = s := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w, mul_one]
      have hok := hCth_sub_Wok δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith) u₀ hu₀C
        (s • w.1) (by rw [hns]; linarith)
      refine ⟨?_, hok.2.1⟩
      rintro (hK | ⟨_, ⟨⟨u', v'⟩, ⟨hu'f, hv'⟩, rfl⟩, hEq⟩)
      · exact hok.2.2 (Or.inl hK)
      · have hz_eq : euc2ProdToEuc4 (u', v') = euc2ProdToEuc4 (u₀, s • w.1) :=
          hDinj_inj ⟨(u', v'), ⟨Or.inl hu'f, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv'])⟩, rfl⟩
            ⟨(u₀, s • w.1), ⟨Or.inr hu₀C, mem_closedBall_zero_iff.mpr (by rw [hns]; linarith)⟩, rfl⟩
            hEq
        have hv_eq : v' = s • w.1 := by
          have := congrArg (fun z => (euc4ToEuc2Prod z).2) hz_eq
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
        have hv'1 := mem_closedBall_zero_iff.mp hv'
        rw [hv_eq, hns] at hv'1; linarith
  -- Build `hCap` for EVERY `x ∈ interior (A_ext δ_seam)` (radial slide when `‖x - u_j‖ ≤ δ_j`!):
  have hCap_all : ∀ x ∈ interior (A_ext δ_seam),
      ∃ D_mer : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_mer (boundaryS1ToD2 z) = F_str (euc2ProdToEuc4 (x, (1 + ε) • z.1))) ∧
        Disjoint (Set.range D_mer) (K_ext ∪ F_str '' (euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2))) ∧
        Set.range D_mer ⊆ U_shell := by
    intro x hxInt
    have hxE : x ∈ A_ext δ_seam := interior_subset hxInt
    by_cases hstrict : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖x - (S1.C l).u j‖
    · exact hCap_strict x (Metric.self_subset_cthickening (A_ext δ_seam) hxE) (by linarith [hxE.1])
        (fun h => by have h2 := hxE.2.1; rw [h, sub_self, norm_zero] at h2; linarith) hstrict
    · push Not at hstrict
      rcases hstrict with ⟨j, hle⟩
      have hdx_lo : (S1.δ l).1 j - δ_seam ≤ ‖x - (S1.C l).u j‖ := hxE.2.2 j
      have hdx_pos : 0 < ‖x - (S1.C l).u j‖ := by dsimp only [δ_max] at hδs_lt; linarith [hmrad_le j]
      let x' : Euc 2 := (S1.C l).u j + (((S1.δ l).1 j + δ_seam) / ‖x - (S1.C l).u j‖) • (x - (S1.C l).u j)
      have hdx' : ‖x' - x‖ ≤ 2 * δ_seam := by
        have hcoef : (((S1.δ l).1 j + δ_seam) / ‖x - (S1.C l).u j‖) - 1 =
            (((S1.δ l).1 j + δ_seam) - ‖x - (S1.C l).u j‖) / ‖x - (S1.C l).u j‖ := by
          field_simp [hdx_pos.ne']
        have hsub : x' - x = ((((S1.δ l).1 j + δ_seam) - ‖x - (S1.C l).u j‖) / ‖x - (S1.C l).u j‖) • (x - (S1.C l).u j) := by
          rw [← hcoef]; dsimp only [x']; module
        rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hdx_pos.le),
          div_mul_cancel₀ _ hdx_pos.ne']
        linarith
      have hseg_cth : ∀ t : unitInterval, (1 - (t : ℝ)) • x + (t : ℝ) • x' ∈ Metric.cthickening δ_u (A_ext δ_seam) := fun t => by
        refine Metric.mem_cthickening_iff.mpr ?_
        have hd : dist ((1 - (t : ℝ)) • x + (t : ℝ) • x') x ≤ δ_u := by
          rw [dist_eq_norm, show (1 - (t : ℝ)) • x + (t : ℝ) • x' - x = (t : ℝ) • (x' - x) by module,
            norm_smul, Real.norm_of_nonneg t.2.1]
          calc (t : ℝ) * ‖x' - x‖ ≤ 1 * (2 * δ_seam) :=
                mul_le_mul t.2.2 hdx' (norm_nonneg _) zero_le_one
            _ ≤ δ_u := by dsimp only [δ_u, δ_max] at hδs_lt ⊢; linarith
        exact (Metric.infEDist_le_edist_of_mem hxE).trans (by
          rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hd)
      have hx'C : x' ∈ Metric.cthickening δ_u (A_ext δ_seam) := by
        simpa using hseg_cth 1
      have hx'1 : ‖x'‖ < 1 := by
        have := norm_sub_norm_le x' x; dsimp only [δ_max] at hδs_lt; linarith [hxE.1]
      have hx'_ne : x' ≠ (ownProbe.x₀ l).1 := fun h => by
        have h1 : ‖x - (ownProbe.x₀ l).1‖ = ‖x' - x‖ := by rw [← h, norm_sub_rev]
        dsimp only [δ_max] at hδs_lt; linarith [hxE.2.1, hdx']
      have hx'_j : ‖x' - (S1.C l).u j‖ = (S1.δ l).1 j + δ_seam := by
        dsimp only [x']; rw [add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg (by linarith [(S1.C l).size_pos (S1.δ l) j]) hdx_pos.le),
          div_mul_cancel₀ _ hdx_pos.ne']
      have hx'_ret : ∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖x' - (S1.C l).u m‖ := fun m => by
        by_cases hmj : m = j
        · rw [hmj, hx'_j]; linarith
        · have htri := norm_sub_norm_le ((S1.C l).u j - (S1.C l).u m) ((S1.C l).u j - x')
          rw [show ((S1.C l).u j - (S1.C l).u m) - ((S1.C l).u j - x') = x' - (S1.C l).u m by abel,
            norm_sub_rev ((S1.C l).u j) x', hx'_j] at htri
          dsimp only [δ_max] at hδs_lt; linarith [hmgap_le j m (Ne.symm hmj)]
      obtain ⟨D', hD'b, hD'd, hD's⟩ := hCap_strict x' hx'C hx'1 hx'_ne hx'_ret
      let H_slide : C(unitInterval × BoundaryS1, M) :=
        ⟨fun p => F_str (euc2ProdToEuc4 ((1 - (p.1 : ℝ)) • x + (p.1 : ℝ) • x', (1 + ε) • p.2.1)), by
          have ht1 : Continuous (fun p : unitInterval × BoundaryS1 => (1 - (p.1 : ℝ)) • x) :=
            (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const
          have ht2 : Continuous (fun p : unitInterval × BoundaryS1 => (p.1 : ℝ) • x') :=
            (continuous_subtype_val.comp continuous_fst).smul continuous_const
          have hu_c : Continuous (fun p : unitInterval × BoundaryS1 => (1 - (p.1 : ℝ)) • x + (p.1 : ℝ) • x') :=
            ht1.add ht2
          have hv_c : Continuous (fun p : unitInterval × BoundaryS1 => (1 + ε) • p.2.1) :=
            (continuous_subtype_val.comp continuous_snd).const_smul (1 + ε)
          have harg : Continuous (fun p : unitInterval × BoundaryS1 =>
              euc2ProdToEuc4 ((1 - (p.1 : ℝ)) • x + (p.1 : ℝ) • x', (1 + ε) • p.2.1)) :=
            euc2ProdToEuc4CLM.continuous.comp (hu_c.prodMk hv_c)
          exact hFstr_cd.continuousOn.comp_continuous harg fun p =>
            (hCth_sub_Wok δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith) _
              (hseg_cth p.1) ((1 + ε) • p.2.1) (by
                rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 p.2, mul_one]; linarith)).1⟩
      let γ_x : C(BoundaryS1, M) :=
        ⟨fun z => F_str (euc2ProdToEuc4 (x, (1 + ε) • z.1)), by
          have hv_c : Continuous (fun z : BoundaryS1 => (1 + ε) • z.1) :=
            continuous_subtype_val.const_smul (1 + ε)
          have harg : Continuous (fun z : BoundaryS1 => euc2ProdToEuc4 (x, (1 + ε) • z.1)) :=
            euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk hv_c)
          exact hFstr_cd.continuousOn.comp_continuous harg fun z =>
            (hCth_sub_Wok δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith) x
              (Metric.self_subset_cthickening (A_ext δ_seam) hxE) ((1 + ε) • z.1) (by
                rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 z, mul_one]; linarith)).1⟩
      obtain ⟨D_mer, hDb, hDs⟩ := swarm_glue_disc_and_boundary_homotopy D' γ_x H_slide
        (fun z => by change F_str (euc2ProdToEuc4 ((1 - (0 : ℝ)) • x + (0 : ℝ) • x', _)) = _; simp [γ_x])
        (fun z => by change F_str (euc2ProdToEuc4 ((1 - (1 : ℝ)) • x + (1 : ℝ) • x', _)) = _; simp [hD'b z])
      refine ⟨D_mer, hDb, ?_, ?_⟩
      · rw [Set.disjoint_left]; rintro y ⟨w, rfl⟩ hK
        rcases hDs w with ⟨w', hw'⟩ | ⟨⟨t, z⟩, hEq⟩
        · exact Set.disjoint_left.mp hD'd ⟨w', hw'⟩ hK
        · rw [← hEq] at hK
          have hnv : ‖(1 + ε) • z.1‖ = 1 + ε := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 z, mul_one]
          have hok := hCth_sub_Wok δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith)
            ((1 - (t : ℝ)) • x + (t : ℝ) • x') (hseg_cth t) ((1 + ε) • z.1) (by rw [hnv]; linarith)
          rcases hK with hKe | ⟨_, ⟨⟨u', v'⟩, ⟨hu'f, hv'⟩, rfl⟩, hEq'⟩
          · exact hok.2.2 (Or.inl hKe)
          · have hz_eq : euc2ProdToEuc4 (u', v') = euc2ProdToEuc4 ((1 - (t : ℝ)) • x + (t : ℝ) • x', (1 + ε) • z.1) :=
              hDinj_inj ⟨(u', v'), ⟨Or.inl hu'f, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv'])⟩, rfl⟩
                ⟨((1 - (t : ℝ)) • x + (t : ℝ) • x', (1 + ε) • z.1), ⟨Or.inr (hseg_cth t),
                  mem_closedBall_zero_iff.mpr (by rw [hnv]; linarith)⟩, rfl⟩
                hEq'
            have hv_eq : v' = (1 + ε) • z.1 := by
              have := congrArg (fun q => (euc4ToEuc2Prod q).2) hz_eq
              simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
            have hv'1 := mem_closedBall_zero_iff.mp hv'
            rw [hv_eq, hnv] at hv'1; linarith
      · rintro _ ⟨w, rfl⟩
        rcases hDs w with ⟨w', hw'⟩ | ⟨⟨t, z⟩, hEq⟩
        · exact hD's ⟨w', hw'⟩
        · rw [← hEq]
          exact (hCth_sub_Wok δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith)
            ((1 - (t : ℝ)) • x + (t : ℝ) • x') (hseg_cth t) ((1 + ε) • z.1) (by
              rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 z, mul_one]; linarith)).2.1
  -- Step 7: Call `s32c_single_chart_pushdown_with_u_guard`!
  obtain ⟨f', hf'_cont, hf'_bdry, hf'_disj, hf'_shell⟩ :=
    s32c_single_chart_pushdown_with_u_guard hUF_open hFstr_cd hFstr_bij
      (hAext_cpt δ_seam) (hAext_ne δ_seam hδs0.le) Set.subset_union_right
      (fun u ⟨huF, huNot⟩ => by
        rcases huF with huR | huE
        · refine ⟨huR, ?_⟩
          by_contra hnot; push Not at hnot
          exact huNot ⟨by linarith, by linarith, fun j => by linarith [huR.2 j]⟩
        · exact (huNot huE).elim)
      hδu0 hε0
      (by rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
          exact (hCth_sub_Wok δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith) u hu v
            (mem_closedBall_zero_iff.mp hv)).1)
      hDinj_inj hUf_open hLens_Uf hf_cd
      (K_avoid := K_ext) (U_shell := U_shell)
      (hf_sm_disj.mono_right Set.subset_union_left)
      (by rintro _ ⟨p, hp, rfl⟩; exact hf_sm_shell p hp)
      (by rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ hK
          exact (hCth_sub_Wok δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith) u hu v
            (mem_closedBall_zero_iff.mp hv)).2.2 (Or.inl hK))
      (by rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
          exact (hCth_sub_Wok δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith) u hu v
            (mem_closedBall_zero_iff.mp hv)).2.1)
      (fun p hp u huB v hv hEq =>
        Set.disjoint_left.mp hf_sm_disj ⟨p, hp, rfl⟩
          (Or.inr ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨huB,
            mem_closedBall_zero_iff.mpr (by dsimp only [ε] at hv; linarith)⟩, rfl⟩, hEq.symm⟩))
      (by rw [Set.disjoint_left]; rintro _ ⟨p, hpB, rfl⟩ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, hEq⟩
          have hcol : f_sm p ∈ K_col := by
            rw [hf_sm_bdry p hpB]
            exact ⟨_, Metric.self_subset_cthickening parabLensBdry4D ⟨by simp, by simp, hpB.1, hpB.2⟩, rfl⟩
          rw [← hEq] at hcol
          exact (hCth_sub_Wok δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith) u hu v
            (mem_closedBall_zero_iff.mp hv)).2.2 (Or.inr hcol))
      (fun p hp x hxS hfx => by
        have hxM : x ∈ A_ext δ_max := ⟨hxS.1, hxS.2.1, fun j => by linarith [hxS.2.2 j]⟩
        have hx2 : x ∈ A_ext (2 * δ_max) := ⟨hxM.1, hxM.2.1, fun j => by linarith [hxM.2.2 j]⟩
        have hxo := hHit_away_outer_x0 p hp x hx2 hfx
        refine hAext_int δ_seam x hxo.1 hxo.2 fun j => lt_of_le_of_ne (hxS.2.2 j) fun hEq => ?_
        have hpS : p ∈ S_hit_max := ⟨hp, x, hxM, hfx⟩
        have hxeq : x = x_of ⟨p, hpS⟩ := by
          have hz := hrinj
            (hCth_sub_inj δ_max hδmax0.le (by dsimp only [δ_max]; linarith)
              ⟨(x, 0), ⟨Or.inl (Or.inr hxM), mem_closedBall_zero_iff.mpr (by simp; positivity)⟩, rfl⟩)
            (hCth_sub_inj δ_max hδmax0.le (by dsimp only [δ_max]; linarith)
              ⟨(x_of ⟨p, hpS⟩, 0), ⟨Or.inl (Or.inr (hx_ofM ⟨p, hpS⟩)), mem_closedBall_zero_iff.mpr (by simp; positivity)⟩, rfl⟩)
            (hfx.symm.trans (hx_of_eq ⟨p, hpS⟩))
          have := congrArg (fun w => (euc4ToEuc2Prod w).1) hz
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
        apply hδs_notBad
        refine Set.mem_iUnion.mpr ⟨⟨p, hpS⟩, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
        rw [Set.mem_singleton_iff, ← hxeq]; linarith)
      (fun p hp x hxS hfx =>
        have hx2 : x ∈ A_ext (2 * δ_max) := ⟨hxS.1, hxS.2.1, fun j => by linarith [hxS.2.2 j]⟩
        hsurf_cov f_sm p (hf_sm_tr p hp ⟨x, hx2, hfx.symm⟩) x hx2)
      hCap_all
  refine ⟨f', hf'_cont, fun p hpB => (hf'_bdry p hpB).trans (hf_sm_bdry p hpB), ?_,
    fun p hp => hf'_shell ⟨p, hp, rfl⟩⟩
  refine hf'_disj.mono_right (Set.union_subset_union_right _ ?_)
  rw [← hImg_eq]
  exact Set.image_mono (Set.image_mono (Set.prod_mono Set.subset_union_left Set.Subset.rfl))

end Stage1ClearRetainedBase

#print axioms s32c_resmooth_transv_on_lens
#print axioms s32c_single_chart_pushdown_with_u_guard
#print axioms s32c_stage1_clear_retainedBase_one

end Poincare4DModern.Core
