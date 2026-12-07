import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_06A_Stage2StrOrthoAndRadialLift4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B4B1_SmoothCoverAndParPush4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03A_OnePassCorridorStepC4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03D2D_Sub32StepDFinWhitney4D

/-!
# Frontier #3 `Sub3.2` Pass 2B — Module 03D3A: Collar `M_B` Isolation, Transverse Pullbacks & Stage-2 `GB` Helpers
(`BKKPR15_16Stage4_SwarmP1AV6Attack_03D3A_Pass2GBHelpers4D`)

Provides the self-contained geometric primitives for Pass 2B (one-pass simultaneous vertical-corridor
clearing of all near Stage-2 `GB` bodies via `BdyV2_06A` + `V0_03A`):

1. **`v6_collar_MB_isolation_4d`**:
   Shrinks `(ρ_c, Φ_col)` to `ρ₁ ∈ (0, min ρ_c (8 * δ_strip)]` so `Φ_col '' thickening ρ₁ parabLensBdry4D`
   intersects `v6StepDKMB Qv M_B` ONLY on `parabSheetF '' {|s| < 1 + δ_strip ∧ |t| < δ_strip}`,
   yielding immediate corollaries:
   - `v6_collar_MB_int_clear` (`Φ_col (0, p 0, p 1, 0) ∉ v6StepDKMB Qv M_B` for `p ∈ parabLensInt2D`),
   - `v6_wCore_outer_noMB` (zero `v6StepDKMB Qv M_B` hits of `W.wCore` on the outer collar
     `parabLensInt2D \ (lensInnerMap W.ε '' ball 0 (1 - W.ε ^ 2 / 8))`).
2. **`v6_transverse_local_pullback_4d`** & **`v6_torus_transverse_local_pullback_4d`**:
   Extracts the exact local `C^∞` transverse pullback `(a, b)` on `Metric.ball 0 r_dom` for
   `BdyV2_06A.bdyV2_transverse_pullback_corridor_cap_sq` on BOTH base charts `Ψ(u, v)` and
   torus charts `G (r2bTorusLocalMap θ₀ φ₀ (u, v))`!
3. **`v6_stage2_GB_rim_and_cover_4d`**:
   For any `SmoothModelSurfaceStage4D b` whose boundary `Set.range b.map` is avoided by continuous
   `f_init` on `parabLens2D`, builds:
   - outer-rim margin `η_r > 0` and closed `K_rim` avoided by `f_init`,
   - finite global smooth 2D disc covers of the trimmed base `A_trim` and every torus `j₂`,
   - smooth 1D seam circles `seamCurve j₂` (`s ↦ st.baseMap (c j₂ + ρ • r2bUnitCircle (s 0), 0)`),
   - finiteness & strict-interiority of both base core hits and torus core hits for any smooth
     `f_sm` avoiding `K_rim`, avoiding `seamCurve j₂ '' closedBall 0 4`, and transverse to the covers.
4. **`v6_stage2_GB_trim_base_collar_4d`** & **`v6_stage2_GB_trim_torus_collar_4d`**:
   Extracts uniform normal collar radii `(δ_u, ε_base)` and `ε_tor` keeping `N_full` / `N_trim`
   inside `st.baseOpenDom` / `st.torusOpenDom j₂`, injective, inside `U_shell`, and disjoint from any
   closed obstacle `K_forbid` missed by the compact core subset.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Collar `v6StepDKMB` Sheet Isolation & Outer Zero-Hit Lemma -/

section CollarMBIsolation

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Collar `v6StepDKMB` Isolation (`v6_collar_MB_isolation_4d`)**:
Using `hΦ_sheetF`, `hF_strip_clean`, `hG_arc_off_B`, and `hCol_clear_foreignMB`, finds
`ρ₁ ∈ (0, min ρ_c (8 * δ_strip)]` such that `Φ_col '' Metric.thickening ρ₁ parabLensBdry4D` meets
`v6StepDKMB Qv M_B` ONLY on `parabSheetF '' {|s| < 1 + δ_strip ∧ |t| < δ_strip}`! -/
theorem v6_collar_MB_isolation_4d
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (M_B : ∀ k : Qv.Q.S.κ, SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)))
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (k_self : Qv.Q.S.κ) (φ_F : Euc 2 ≃ₜ Euc 2)
    {δ_strip : ℝ} (hδ0 : 0 < δ_strip) (hδ_lt : δ_strip < ρ_c / 4)
    (hΦ_sheetF : ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
      Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) =
        discCoreMap4D (M_B k_self).disc (φ_F (WithLp.toLp 2 ![s, t])))
    (hF_strip_clean : ∀ (k : Qv.Q.S.κ) (v : Euc 2), v ∈ Metric.closedBall (0 : Euc 2) 1 →
      ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
      discCoreMap4D (M_B k).disc v = Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) →
        k = k_self ∧ v = φ_F (WithLp.toLp 2 ![s, t]))
    (hG_arc_off_B : ∀ (k : Qv.Q.S.κ) (v : Euc 2), v ∈ Metric.closedBall (0 : Euc 2) 1 →
      ∀ s : ℝ, |s| < 1 →
      discCoreMap4D (M_B k).disc v ≠ Φ_col (parabSheetG (WithLp.toLp 2 ![0, s])))
    (hCol_clear_foreignMB : ∀ k : Qv.Q.S.κ, k ≠ k_self →
      Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (Set.range (M_B k).disc.core)) :
    ∃ ρ_1 : ℝ, 0 < ρ_1 ∧ ρ_1 ≤ ρ_c ∧ ρ_1 ≤ 8 * δ_strip ∧
      ∀ z ∈ Metric.thickening ρ_1 parabLensBdry4D, Φ_col z ∈ v6StepDKMB Qv M_B →
        ∃ s t : ℝ, |s| < 1 + δ_strip ∧ |t| < δ_strip ∧
          z = parabSheetF (WithLp.toLp 2 ![s, t]) := by
  let S_open : Set (Euc 2) := {p : Euc 2 | |p 0| < 1 + δ_strip ∧ |p 1| < δ_strip}
  have hS_open : IsOpen S_open :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
  let V_open : Set (Euc 2) := φ_F '' S_open
  have hV_open : IsOpen V_open := φ_F.isOpenMap _ hS_open
  let S_out : Set (Euc 2) := Metric.closedBall (0 : Euc 2) 1 \ V_open
  have hSout_cpt : IsCompact S_out := (isCompact_closedBall (0 : Euc 2) 1).diff hV_open
  let K_out : Set M := discCoreMap4D (M_B k_self).disc '' S_out
  have hMB_self_cont : Continuous (discCoreMap4D (M_B k_self).disc) :=
    ((M_B k_self).disc.contMDiff_extMap.comp
      (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).continuous
  have hKout_cl : IsClosed K_out := (hSout_cpt.image hMB_self_cont).isClosed
  have hBdry_disj_Kout : Disjoint (Φ_col '' parabLensBdry4D) K_out := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨v, ⟨hv1, hvnot⟩, hvEq⟩
    rcases hz with ⟨hz0, hz3, hzs, hlo | hhi⟩
    · have hzF : z = parabSheetF (WithLp.toLp 2 ![z 1, 0]) := by
        ext i; fin_cases i
        · exact hz0
        · rfl
        · exact hlo
        · exact hz3
      rw [hzF] at hvEq
      have hcl := hF_strip_clean k_self v hv1 (z 1) 0 (by linarith) (by simp; linarith) hvEq
      apply hvnot
      exact ⟨WithLp.toLp 2 ![z 1, 0], ⟨by simpa using (by linarith : |z 1| < 1 + δ_strip),
        by simpa using hδ0⟩, hcl.2.symm⟩
    · by_cases hlt : |z 1| < 1
      · have hzG : z = parabSheetG (WithLp.toLp 2 ![0, z 1]) := by
          ext i; fin_cases i
          · exact hz0
          · rfl
          · exact hhi
          · exact hz3
        rw [hzG] at hvEq
        exact hG_arc_off_B k_self v hv1 (z 1) hlt hvEq
      · have heq1 : |z 1| = 1 := le_antisymm hzs (not_lt.mp hlt)
        have hsq : z 1 ^ 2 = 1 := by rw [← sq_abs, heq1]; norm_num
        have hzF : z = parabSheetF (WithLp.toLp 2 ![z 1, 0]) := by
          ext i; fin_cases i
          · exact hz0
          · rfl
          · change z 2 = z 1 ^ 2 - 1; linarith
          · exact hz3
        rw [hzF] at hvEq
        have hcl := hF_strip_clean k_self v hv1 (z 1) 0 (by linarith) (by simp; linarith) hvEq
        apply hvnot
        exact ⟨WithLp.toLp 2 ![z 1, 0], ⟨by simpa using (by linarith : |z 1| < 1 + δ_strip),
          by simpa using hδ0⟩, hcl.2.symm⟩
  let U_pre : Set Euc4 := Metric.thickening ρ_c parabLensBdry4D ∩ Φ_col ⁻¹' K_outᶜ
  have hUpre_open : IsOpen U_pre :=
    hΦ_sm.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hKout_cl.isOpen_compl
  have hBdry_sub : parabLensBdry4D ⊆ U_pre := fun z hz =>
    ⟨Metric.self_subset_thickening hρc0 parabLensBdry4D hz,
      fun hK => Set.disjoint_left.mp hBdry_disj_Kout ⟨z, hz, rfl⟩ hK⟩
  obtain ⟨ρ_a, hρa0, hρa_sub⟩ := isCompact_parabLensBdry4D.exists_thickening_subset_open hUpre_open hBdry_sub
  let ρ_1 : ℝ := min ρ_a (min ρ_c (8 * δ_strip))
  have hρ10 : 0 < ρ_1 := lt_min hρa0 (lt_min hρc0 (by positivity))
  have hρ1_le_c : ρ_1 ≤ ρ_c := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨ρ_1, hρ10, hρ1_le_c, (min_le_right _ _).trans (min_le_right _ _), fun z hz hMB => ?_⟩
  rcases Set.mem_iUnion.mp hMB with ⟨k, ⟨v, hvEq⟩⟩
  have hz_c : z ∈ Metric.thickening ρ_c parabLensBdry4D := Metric.thickening_mono hρ1_le_c _ hz
  have hk_eq : k = k_self := by
    by_contra hne
    exact Set.disjoint_left.mp (hCol_clear_foreignMB k hne) ⟨z, hz_c, rfl⟩ ⟨v, hvEq⟩
  subst hk_eq
  have hv_dc : discCoreMap4D (M_B k).disc v.1 = Φ_col z := (discCoreMap4D_eq_core (M_B k).disc v).trans hvEq
  have hv_not_out : v.1 ∉ S_out := fun hout =>
    (hρa_sub (Metric.thickening_mono (min_le_left _ _) _ hz)).2 ⟨v.1, hout, hv_dc⟩
  have hv_in_V : v.1 ∈ V_open := by
    by_contra hnot; exact hv_not_out ⟨v.2, hnot⟩
  rcases hv_in_V with ⟨p, ⟨hs, ht⟩, hpEq⟩
  have hp_eq : p = WithLp.toLp 2 ![p 0, p 1] := by ext i; fin_cases i <;> rfl
  rw [hp_eq] at hpEq
  have hsh := hΦ_sheetF (p 0) (p 1) hs.le ht.le
  rw [hpEq, hv_dc] at hsh
  have hmem_F : parabSheetF (WithLp.toLp 2 ![p 0, p 1]) ∈ Metric.thickening ρ_c parabLensBdry4D :=
    v6_parabSheetF_mem_thickening hρc1 hδ0 hδ_lt hs.le ht.le
  exact ⟨p 0, p 1, hs, ht, (hΦ_inj hmem_F hz_c hsh).symm⟩

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Immediate interior clearance corollary for `03D1B.v6attack_resmooth_tubed_whitney_band_margin_shell_c0`. -/
lemma v6_collar_MB_int_clear
    {Φ_col : Euc4 → M} {ρ_1 δ_strip : ℝ} {K_MB : Set M}
    (hIso : ∀ z ∈ Metric.thickening ρ_1 parabLensBdry4D, Φ_col z ∈ K_MB →
      ∃ s t : ℝ, |s| < 1 + δ_strip ∧ |t| < δ_strip ∧ z = parabSheetF (WithLp.toLp 2 ![s, t]))
    {p : Euc 2} (hp : p ∈ parabLensInt2D)
    (hth : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening ρ_1 parabLensBdry4D) :
    Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ K_MB := by
  intro hMB
  obtain ⟨s, t, _, _, hz⟩ := hIso _ hth hMB
  have h1 : p 0 = s := by simpa [parabSheetF] using congrArg (fun z : Euc4 => z 1) hz
  have h2 : p 1 = s ^ 2 - 1 := by simpa [parabSheetF] using congrArg (fun z : Euc4 => z 2) hz
  have hgt : p 0 ^ 2 - 1 < p 1 := hp.2.1
  rw [h1, h2] at hgt
  linarith

omit [SecondCountableTopology M] in
/-- Outer collar zero-hit corollary for any `FramedWhitneyDiscOnCollar4D` on `(ρ_1, Φ_col)`:
`W.wCore` NEVER hits `K_MB` on `parabLensInt2D \ (lensInnerMap W.ε '' ball 0 (1 - W.ε ^ 2 / 8))`! -/
lemma v6_wCore_outer_noMB
    {η_r2W : ControlRadius} {K_full K_MB : Set M} {ρ_1 δ_strip : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r η_r2W K_full ρ_1 Φ_col)
    (hIso : ∀ z ∈ Metric.thickening ρ_1 parabLensBdry4D, Φ_col z ∈ K_MB →
      ∃ s t : ℝ, |s| < 1 + δ_strip ∧ |t| < δ_strip ∧ z = parabSheetF (WithLp.toLp 2 ![s, t]))
    (hW_outer_th : ∀ p ∈ parabLens2D, p ∉ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8) →
      collarTwistMap W.m W.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∈
        Metric.thickening ρ_1 parabLensBdry4D)
    {p : Euc 2} (hp : p ∈ parabLensInt2D)
    (hout : p ∉ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)) :
    W.wCore p ∉ K_MB := by
  intro hMB
  have hp_l := parabLensInt2D_subset_parabLens2D hp
  have hct := W.core_outer_eq_collarTwist p hp_l hout
  change W.Ψ_W _ ∈ K_MB at hMB
  rw [hct] at hMB
  obtain ⟨s, t, _, _, hz⟩ := hIso _ (hW_outer_th p hp_l hout) hMB
  exact (collarTwistMap_core_meet_sheets W.m W.hlam_pos W.hlam_lt hp.1 hp.2.1 hp.2.2).1
    (WithLp.toLp 2 ![s, t]) hz

end CollarMBIsolation

/-! ## Section 2: Local `C^∞` Transverse Pullbacks (Base & Torus Charts) -/

section TransverseLocalPullbacks

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Generic Chart Transverse Pullback (`v6_transverse_local_pullback_4d`)**:
Given a local 4D immersion `Ψ` on open `U_Ψ`, smooth `f` on open `U_f`, and a transverse core hit
`f p₀ = Ψ (euc2ProdToEuc4 (x₀, 0))`, extracts continuous `(a, b)` on `Metric.ball 0 r_dom` with
`a 0 = x₀`, `b 0 = 0`, `ContDiffAt ℝ ∞ b 0`, `Function.Bijective (fderiv ℝ b 0)`,
`f (p₀ + h) = Ψ (euc2ProdToEuc4 (a h, b h))`, `a h ∈ Metric.ball x₀ δ_x`, and `‖b h‖ ≤ r_norm`! -/
theorem v6_transverse_local_pullback_4d
    {Ψ : Euc4 → M} {U_Ψ : Set Euc4}
    (hUΨ_open : IsOpen U_Ψ) {x₀ : Euc 2}
    (hz₀_mem : euc2ProdToEuc4 (x₀, 0) ∈ U_Ψ)
    (hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_Ψ)
    (hΨ_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ (euc2ProdToEuc4 (x₀, 0))) ∘ Ψ)
      (euc2ProdToEuc4 (x₀, 0))))
    {f : Euc 2 → M} {U_f : Set (Euc 2)}
    (hUf_open : IsOpen U_f) {p₀ : Euc 2} (hp₀_mem : p₀ ∈ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_f)
    (hhit : f p₀ = Ψ (euc2ProdToEuc4 (x₀, 0)))
    (htr : IsManifoldTransverseAt 4 (fun u : Euc 2 => Ψ (euc2ProdToEuc4 (u, 0))) f x₀ p₀)
    {δ_x r_norm : ℝ} (hδx0 : 0 < δ_x) (hrnorm0 : 0 < r_norm) :
    ∃ (a b : Euc 2 → Euc 2) (r_dom : ℝ),
      0 < r_dom ∧
      ContinuousOn a (Metric.ball (0 : Euc 2) r_dom) ∧ a 0 = x₀ ∧
      ContinuousOn b (Metric.ball (0 : Euc 2) r_dom) ∧ b 0 = 0 ∧
      ContDiffAt ℝ ∞ b 0 ∧ Function.Bijective (fderiv ℝ b 0) ∧
      ∀ h ∈ Metric.ball (0 : Euc 2) r_dom,
        p₀ + h ∈ U_f ∧ euc2ProdToEuc4 (a h, b h) ∈ U_Ψ ∧
        a h ∈ Metric.ball x₀ δ_x ∧ ‖b h‖ ≤ r_norm ∧
        f (p₀ + h) = Ψ (euc2ProdToEuc4 (a h, b h)) := by
  let z₀ : Euc4 := euc2ProdToEuc4 (x₀, 0)
  let e := chartAt Euc4 (Ψ z₀)
  have hΨz₀_src : Ψ z₀ ∈ e.source := mem_chart_source Euc4 (Ψ z₀)
  have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (Ψ z₀))
  have hfΨ_cd : ContDiffAt ℝ ∞ (e ∘ Ψ) z₀ := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds hΨz₀_src)).comp z₀ (hΨ_cd.contMDiffAt (hUΨ_open.mem_nhds hz₀_mem)))
  have hff_cd : ContDiffAt ℝ ∞ (e ∘ f) p₀ := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds (hhit.symm ▸ hΨz₀_src))).comp p₀
      (hf_cd.contMDiffAt (hUf_open.mem_nhds hp₀_mem)))
  let L_Ψ : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ Ψ) z₀).toLinearMap hΨ_bij).toContinuousLinearEquiv
  have hLΨ_st : HasStrictFDerivAt (e ∘ Ψ) (L_Ψ : Euc4 →L[ℝ] Euc4) z₀ := by
    have : (L_Ψ : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ Ψ) z₀ := by ext v; rfl
    rw [this]; exact hfΨ_cd.hasStrictFDerivAt (by simp)
  let ph := hfΨ_cd.toOpenPartialHomeomorph (e ∘ Ψ) hLΨ_st.hasFDerivAt (by simp)
  have hz₀_ph : z₀ ∈ ph.source := hfΨ_cd.mem_toOpenPartialHomeomorph_source hLΨ_st.hasFDerivAt (by simp)
  let τ : Euc 2 → Euc4 := fun h => ph.symm (e (f (p₀ + h)))
  let a : Euc 2 → Euc 2 := fun h => (euc4ToEuc2Prod (τ h)).1
  let b : Euc 2 → Euc 2 := fun h => (euc4ToEuc2Prod (τ h)).2
  have hτ0 : τ 0 = z₀ := by
    dsimp only [τ]; rw [add_zero, hhit]; exact ph.left_inv hz₀_ph
  have ha0 : a 0 = x₀ := by dsimp only [a]; rw [hτ0]; exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (x₀, 0))
  have hb0 : b 0 = 0 := by dsimp only [b]; rw [hτ0]; exact congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (x₀, 0))
  have hph_symm_cd : ContDiffAt ℝ ∞ ph.symm (e (f p₀)) := by
    rw [hhit]; exact hfΨ_cd.to_localInverse hLΨ_st.hasFDerivAt (by simp)
  have hshift_cd : ContDiffAt ℝ ∞ (fun h : Euc 2 => (e ∘ f) (p₀ + h)) 0 :=
    ContDiffAt.comp (g := e ∘ f) (f := fun h => p₀ + h) (0 : Euc 2) (by simpa using hff_cd)
      (contDiff_const.add contDiff_id).contDiffAt
  have hτ_cd : ContDiffAt ℝ ∞ τ 0 :=
    ContDiffAt.comp (g := ph.symm) (f := fun h => e (f (p₀ + h))) (0 : Euc 2)
      (by simpa [add_zero] using hph_symm_cd) hshift_cd
  have hb_cd : ContDiffAt ℝ ∞ b 0 := euc4SndCLM.contDiff.contDiffAt.comp 0 hτ_cd
  have hinv_fd : HasFDerivAt ph.symm (L_Ψ.symm : Euc4 →L[ℝ] Euc4) (e (f p₀)) := by
    have hdiff_inv : DifferentiableAt ℝ ph.symm (e (Ψ z₀)) :=
      (hhit.symm ▸ hph_symm_cd).differentiableAt (by simp)
    have hev : (ph.symm ∘ e ∘ Ψ) =ᶠ[𝓝 z₀] id := by
      filter_upwards [ph.open_source.mem_nhds hz₀_ph] with z hz
      exact ph.left_inv hz
    have hcomp_id : (fderiv ℝ ph.symm (e (Ψ z₀))).comp (L_Ψ : Euc4 →L[ℝ] Euc4) =
        ContinuousLinearMap.id ℝ Euc4 := by
      have hc := (hdiff_inv.hasFDerivAt.comp z₀ hLΨ_st.hasFDerivAt).fderiv
      rw [hev.fderiv_eq, fderiv_id] at hc
      exact hc.symm
    have hfd_eq : fderiv ℝ ph.symm (e (Ψ z₀)) = (L_Ψ.symm : Euc4 →L[ℝ] Euc4) :=
      ContinuousLinearMap.ext fun v => by
        have h1 := congrArg (fun M : Euc4 →L[ℝ] Euc4 => M (L_Ψ.symm v)) hcomp_id
        simpa [ContinuousLinearMap.comp_apply] using h1
    rw [hhit, ← hfd_eq]
    exact hdiff_inv.hasFDerivAt
  have hτ_fd : fderiv ℝ τ 0 = (L_Ψ.symm : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (e ∘ f) p₀) := by
    have hadd_fd : HasFDerivAt (fun h : Euc 2 => p₀ + h) (ContinuousLinearMap.id ℝ (Euc 2)) 0 :=
      (hasFDerivAt_const p₀ (0 : Euc 2)).add (hasFDerivAt_id (0 : Euc 2)) |>.congr_fderiv (zero_add _)
    have hef_fd : HasFDerivAt (e ∘ f) (fderiv ℝ (e ∘ f) p₀) (p₀ + 0) := by
      rw [add_zero]; exact (hff_cd.differentiableAt (by simp)).hasFDerivAt
    have hinv_fd' : HasFDerivAt ph.symm (L_Ψ.symm : Euc4 →L[ℝ] Euc4) ((e ∘ f) (p₀ + 0)) := by
      simpa [add_zero] using hinv_fd
    exact (hinv_fd'.comp (0 : Euc 2) (hef_fd.comp (0 : Euc 2) hadd_fd)).fderiv.trans
      (by simp [ContinuousLinearMap.comp_id])
  have hb_fd : fderiv ℝ b 0 = euc4SndCLM.comp ((L_Ψ.symm : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (e ∘ f) p₀)) := by
    have hcomp := (euc4SndCLM.hasFDerivAt.comp (0 : Euc 2) (hτ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hτ_fd] at hcomp
    exact hcomp
  have hb_bij : Function.Bijective (fderiv ℝ b 0) := by
    rw [hb_fd]
    have hspan_raw := htr hhit.symm
    have hcore_fd : fderiv ℝ (e ∘ fun u : Euc 2 => Ψ (euc2ProdToEuc4 (u, 0))) x₀ =
        (L_Ψ : Euc4 →L[ℝ] Euc4).comp
          (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))) := by
      have h1 : HasFDerivAt (fun u : Euc 2 => euc2ProdToEuc4 (u, 0))
          (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))) x₀ :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const (0 : Euc 2) x₀))
      exact (hLΨ_st.hasFDerivAt.comp x₀ h1).fderiv
    have hspan : LinearMap.range ((L_Ψ : Euc4 →L[ℝ] Euc4).comp
        (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (e ∘ f) p₀).toLinearMap = ⊤ := by
      rw [← hcore_fd]; exact hspan_raw
    let Df : Euc 2 →L[ℝ] Euc4 := fderiv ℝ (e ∘ f) p₀
    let L_b : Euc 2 →L[ℝ] Euc 2 := euc4SndCLM.comp ((L_Ψ.symm : Euc4 →L[ℝ] Euc4).comp Df)
    suffices hinj : Function.Injective L_b.toLinearMap by
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let A : Submodule ℝ Euc4 := LinearMap.range ((L_Ψ : Euc4 →L[ℝ] Euc4).comp
      (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))).toLinearMap
    let B : Submodule ℝ Euc4 := LinearMap.range Df.toLinearMap
    have hfin4 : Module.finrank ℝ Euc4 = 4 := by simp [Euc4]
    have hfin2 : Module.finrank ℝ (Euc 2) = 2 := by simp
    have hA_le : Module.finrank ℝ A ≤ 2 := (LinearMap.finrank_range_le _).trans_eq hfin2
    have hB_le : Module.finrank ℝ B ≤ 2 := (LinearMap.finrank_range_le _).trans_eq hfin2
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq A B
    rw [hspan, finrank_top, hfin4] at hsum
    have hinf0 : Module.finrank ℝ (A ⊓ B : Submodule ℝ Euc4) = 0 := by omega
    have hB2 : Module.finrank ℝ B = 2 := by omega
    have hDf_inj : Function.Injective Df.toLinearMap := by
      have hker := LinearMap.finrank_range_add_finrank_ker Df.toLinearMap
      rw [hfin2] at hker
      have hk0 : Module.finrank ℝ (LinearMap.ker Df.toLinearMap) = 0 := by
        change Module.finrank ℝ B + Module.finrank ℝ (LinearMap.ker Df.toLinearMap) = 2 at hker; omega
      exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk0)
    have hAB_bot : A ⊓ B = ⊥ := Submodule.finrank_eq_zero.mp hinf0
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have hLb0 : euc4SndCLM (L_Ψ.symm (Df w)) = 0 := hw
    let u : Euc 2 := euc4FstCLM (L_Ψ.symm (Df w))
    have hrecon : L_Ψ.symm (Df w) = euc2ProdToEuc4 (u, 0) := by
      have h1 := euc2ProdToEuc4_euc4ToEuc2Prod (L_Ψ.symm (Df w))
      rw [← h1]; congr 1; exact Prod.ext rfl hLb0
    have hDf_eq : Df w = L_Ψ (euc2ProdToEuc4 (u, 0)) := by rw [← hrecon, L_Ψ.apply_symm_apply]
    have hmem_bot : Df w ∈ (⊥ : Submodule ℝ Euc4) := by rw [← hAB_bot]; exact ⟨⟨u, hDf_eq.symm⟩, ⟨w, rfl⟩⟩
    have hDf0 : Df w = 0 := hmem_bot
    exact hDf_inj (by change Df w = Df 0; rw [hDf0, map_zero])
  have hf_shift_c : ContinuousAt (fun h : Euc 2 => f (p₀ + h)) 0 :=
    ContinuousAt.comp (g := f) (f := fun h : Euc 2 => p₀ + h)
      (by simpa [add_zero] using hf_cd.continuousOn.continuousAt (hUf_open.mem_nhds hp₀_mem))
      (continuous_const.add continuous_id).continuousAt
  have hτ_c : ContinuousAt τ 0 := hτ_cd.continuousAt
  have hnb : ∀ᶠ h in 𝓝 (0 : Euc 2),
      p₀ + h ∈ U_f ∧ f (p₀ + h) ∈ e.source ∧ e (f (p₀ + h)) ∈ ph.target ∧
      τ h ∈ U_Ψ ∧ Ψ (τ h) ∈ e.source ∧
      a h ∈ Metric.ball x₀ δ_x ∧ ‖b h‖ < r_norm := by
    have h1 : ∀ᶠ h in 𝓝 (0 : Euc 2), p₀ + h ∈ U_f :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hUf_open.mem_nhds hp₀_mem)
    have h2 : ∀ᶠ h in 𝓝 (0 : Euc 2), f (p₀ + h) ∈ e.source :=
      hf_shift_c.preimage_mem_nhds (by simpa [hhit] using e.open_source.mem_nhds hΨz₀_src)
    have h3 : ∀ᶠ h in 𝓝 (0 : Euc 2), e (f (p₀ + h)) ∈ ph.target := by
      have h3a : ph.target ∈ 𝓝 (e (f (p₀ + 0))) := by
        rw [add_zero, hhit]; exact ph.open_target.mem_nhds (ph.map_source hz₀_ph)
      exact hshift_cd.continuousAt.preimage_mem_nhds h3a
    have h4 : ∀ᶠ h in 𝓝 (0 : Euc 2), τ h ∈ U_Ψ :=
      hτ_c.preimage_mem_nhds (by rw [hτ0]; exact hUΨ_open.mem_nhds hz₀_mem)
    have h5 : ∀ᶠ h in 𝓝 (0 : Euc 2), Ψ (τ h) ∈ e.source := by
      have hΨ_at : ContinuousAt Ψ (τ 0) := by
        rw [hτ0]; exact hΨ_cd.continuousOn.continuousAt (hUΨ_open.mem_nhds hz₀_mem)
      have h5a : e.source ∈ 𝓝 (Ψ (τ 0)) := by rw [hτ0]; exact e.open_source.mem_nhds hΨz₀_src
      exact (hΨ_at.comp hτ_c).preimage_mem_nhds h5a
    have h6 : ∀ᶠ h in 𝓝 (0 : Euc 2), a h ∈ Metric.ball x₀ δ_x := by
      have h6a : Metric.ball x₀ δ_x ∈ 𝓝 (a 0) := by rw [ha0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδx0)
      exact (euc4FstCLM.continuous.continuousAt.comp hτ_c).preimage_mem_nhds h6a
    have h7 : ∀ᶠ h in 𝓝 (0 : Euc 2), ‖b h‖ < r_norm := by
      have h7a : Set.Iio r_norm ∈ 𝓝 ‖b 0‖ := by rw [hb0, norm_zero]; exact isOpen_Iio.mem_nhds hrnorm0
      exact (euc4SndCLM.continuous.norm.continuousAt.comp hτ_c).preimage_mem_nhds h7a
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with h p1 p2 p3 p4 p5 p6 p7
    exact ⟨p1, p2, p3, p4, p5, p6, p7⟩
  obtain ⟨r_dom, hrdom0, hdom⟩ := Metric.eventually_nhds_iff.mp hnb
  have hτ_contOn : ContinuousOn τ (Metric.ball (0 : Euc 2) r_dom) := by
    have hfe : ContinuousOn (fun h : Euc 2 => e (f (p₀ + h))) (Metric.ball (0 : Euc 2) r_dom) := by
      refine e.continuousOn.comp
        (hf_cd.continuousOn.comp (continuous_const.add continuous_id).continuousOn
          fun h hh => (hdom (Metric.mem_ball.mp hh)).1)
        fun h hh => (hdom (Metric.mem_ball.mp hh)).2.1
    exact ph.continuousOn_symm.comp hfe fun h hh => (hdom (Metric.mem_ball.mp hh)).2.2.1
  refine ⟨a, b, r_dom, hrdom0,
    euc4FstCLM.continuous.continuousOn.comp hτ_contOn (Set.mapsTo_univ _ _), ha0,
    euc4SndCLM.continuous.continuousOn.comp hτ_contOn (Set.mapsTo_univ _ _), hb0,
    hb_cd, hb_bij, fun h hh => ?_⟩
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩ := hdom (Metric.mem_ball.mp hh)
  have hτ_eq : euc2ProdToEuc4 (a h, b h) = τ h := euc2ProdToEuc4_euc4ToEuc2Prod (τ h)
  refine ⟨hp1, hτ_eq.symm ▸ hp4, hp6, hp7.le, ?_⟩
  rw [hτ_eq]
  have he_eq : e (Ψ (τ h)) = e (f (p₀ + h)) := ph.right_inv hp3
  exact (e.injOn hp5 hp2 he_eq).symm

/-- **Torus Chart Transverse Pullback (`v6_torus_transverse_local_pullback_4d`)**:
Specializes `v6_transverse_local_pullback_4d` to `Ψ(u, v) := G (r2bTorusLocalMap θ₀ φ₀ (u, v))`
at `x₀ = 0`, returning `(a, b, r_dom)` directly compatible with
`BdyV2_06A.bdyV2_transverse_pullback_corridor_cap_sq`! -/
theorem v6_torus_transverse_local_pullback_4d
    {G : Euc4 → M} {UG : Set Euc4}
    (hUG_open : IsOpen UG)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    {θ₀ φ₀ : BoundaryS1}
    (h0_mem : torusThickMap θ₀.1 φ₀.1 0 ∈ UG)
    {f : Euc 2 → M} {U_f : Set (Euc 2)}
    (hUf_open : IsOpen U_f) {p₀ : Euc 2} (hp₀_mem : p₀ ∈ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_f)
    (hhit : f p₀ = G (torusThickMap θ₀.1 φ₀.1 0))
    (htr : IsManifoldTransverseAt 4
      (fun u : Euc 2 => G (r2bTorusLocalMap θ₀ φ₀ (euc2ProdToEuc4 (u, 0)))) f 0 p₀)
    {δ_u r_norm : ℝ} (hδu0 : 0 < δ_u) (hrnorm0 : 0 < r_norm) :
    ∃ (a b : Euc 2 → Euc 2) (r_dom : ℝ),
      0 < r_dom ∧
      ContinuousOn a (Metric.ball (0 : Euc 2) r_dom) ∧ a 0 = 0 ∧
      ContinuousOn b (Metric.ball (0 : Euc 2) r_dom) ∧ b 0 = 0 ∧
      ContDiffAt ℝ ∞ b 0 ∧ Function.Bijective (fderiv ℝ b 0) ∧
      ∀ h ∈ Metric.ball (0 : Euc 2) r_dom,
        p₀ + h ∈ U_f ∧
        a h ∈ Metric.ball (0 : Euc 2) δ_u ∧ ‖b h‖ ≤ r_norm ∧
        f (p₀ + h) = G (torusThickMap
          (s32cRotS1 (a h 0) θ₀).1 (s32cRotS1 (a h 1) φ₀).1 (b h)) := by
  let Lmap := r2bTorusLocalMap θ₀ φ₀
  let Ψ : Euc4 → M := G ∘ Lmap
  let U_Ψ : Set Euc4 := Lmap ⁻¹' UG
  have hUΨ_open : IsOpen U_Ψ := hUG_open.preimage (contDiff_r2bTorusLocalMap θ₀ φ₀).continuous
  have hz₀_mem : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) ∈ U_Ψ := by
    show r2bTorusLocalMap θ₀ φ₀ (euc2ProdToEuc4 (0, 0)) ∈ UG
    rw [r2bTorusLocalMap_zero_left]; exact h0_mem
  have hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_Ψ :=
    hG_cd.comp (contDiff_r2bTorusLocalMap θ₀ φ₀).contMDiff.contMDiffOn fun _ h => h
  have h0_eq : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = (0 : Euc4) := by
    ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  have hΨ_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ (euc2ProdToEuc4 (0, 0))) ∘ Ψ)
      (euc2ProdToEuc4 (0, 0))) := by
    have hL0 : Lmap (euc2ProdToEuc4 (0, 0)) = torusThickMap θ₀.1 φ₀.1 0 := r2bTorusLocalMap_zero_left θ₀ φ₀ 0
    have hcomp_eq : chartAt Euc4 (Ψ (euc2ProdToEuc4 (0, 0))) ∘ Ψ =
        (chartAt Euc4 (G (Lmap (euc2ProdToEuc4 (0, 0)))) ∘ G) ∘ Lmap := rfl
    rw [hcomp_eq]
    have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (G (Lmap (euc2ProdToEuc4 (0, 0)))))
        (chartAt Euc4 (G (Lmap (euc2ProdToEuc4 (0, 0))))).source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
    have hG_diff : DifferentiableAt ℝ (chartAt Euc4 (G (Lmap (euc2ProdToEuc4 (0, 0)))) ∘ G)
        (Lmap (euc2ProdToEuc4 (0, 0))) :=
      (contMDiffAt_iff_contDiffAt.mp ((he_on.contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        (hG_cd.contMDiffAt (hUG_open.mem_nhds hz₀_mem)))).differentiableAt (by simp)
    have hL_diff : DifferentiableAt ℝ Lmap (euc2ProdToEuc4 (0, 0)) :=
      ((contDiff_r2bTorusLocalMap θ₀ φ₀).contDiffAt).differentiableAt (by simp)
    rw [fderiv_comp _ hG_diff hL_diff]
    exact (hG_bij _ hz₀_mem).comp (by rw [h0_eq]; exact r2bTorusLocalMap_bij_fderiv_zero θ₀ φ₀)
  have hhit' : f p₀ = Ψ (euc2ProdToEuc4 (0, 0)) := by
    rw [hhit]; change G (torusThickMap θ₀.1 φ₀.1 0) = G (r2bTorusLocalMap θ₀ φ₀ (euc2ProdToEuc4 (0, 0)))
    rw [r2bTorusLocalMap_zero_left]
  obtain ⟨a, b, r_dom, hrdom0, ha_c, ha0, hb_c, hb0, hb_cd, hb_bij, hprops⟩ :=
    v6_transverse_local_pullback_4d hUΨ_open hz₀_mem hΨ_cd hΨ_bij hUf_open hp₀_mem hf_cd
      hhit' htr hδu0 hrnorm0
  refine ⟨a, b, r_dom, hrdom0, ha_c, ha0, hb_c, hb0, hb_cd, hb_bij, fun h hh => ?_⟩
  obtain ⟨h1, _, h3, h4, h5⟩ := hprops h hh
  refine ⟨h1, h3, h4, ?_⟩
  rw [h5]
  change G (r2bTorusLocalMap θ₀ φ₀ (euc2ProdToEuc4 (a h, b h))) = _
  unfold r2bTorusLocalMap
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  rfl

end TransverseLocalPullbacks

/-! ## Section 3: Stage-2 `SmoothModelSurfaceStage4D` Rim, Smooth Covers, Hit Finiteness & Collars -/

section Stage2GBHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
/-- Compactness of `A_ret` for a `SmoothModelSurfaceStage4D`. -/
lemma v6_stage_Aret_isCompact
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b) :
    IsCompact {u : Euc 2 | ‖u‖ ≤ 1 ∧
      ∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖} := by
  have hcl : IsClosed {u : Euc 2 | ‖u‖ ≤ 1 ∧
      ∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖} := by
    have hEq : {u : Euc 2 | ‖u‖ ≤ 1 ∧
        ∀ j₂ : Fin st.toThickened.genus,
          punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖} =
        {u : Euc 2 | ‖u‖ ≤ 1} ∩ ⋂ j₂ : Fin st.toThickened.genus,
          {u : Euc 2 | punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖} := by
      ext u; simp
    rw [hEq]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iInter fun j₂ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  exact (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hcl
    fun _ hu => mem_closedBall_zero_iff.mpr hu.1

/-- Smooth 1D seam curve `s ↦ st.baseMap (c j₂ + ρ • r2bUnitCircle (s 0), 0)` on `SmoothModelSurfaceStage4D`. -/
def v6StageSeamCurve {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) (j₂ : Fin st.toThickened.genus) (s : Euc 1) : M :=
  st.baseMap (euc2ProdToEuc4
    (punctureCenter st.toThickened.genus j₂ +
      punctureRadius st.toThickened.genus • (r2bUnitCircle (s 0)).1, 0))

omit [SecondCountableTopology M] in
lemma v6_stageSeamCurve_contMDiff
    {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) (j₂ : Fin st.toThickened.genus) :
    ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (v6StageSeamCurve st j₂) := by
  let g := st.toThickened.genus
  have hρ0 : 0 < punctureRadius g := punctureRadius_pos st.genus_pos
  have hcirc : ContDiff ℝ ∞ (fun s : Euc 1 => (r2bUnitCircle (s 0)).1) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      have hs0 : ContDiff ℝ ∞ (fun s : Euc 1 => s 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
      fin_cases i
      · exact ((Real.contDiff_cos.comp hs0).mul contDiff_const).sub ((Real.contDiff_sin.comp hs0).mul contDiff_const)
      · exact ((Real.contDiff_sin.comp hs0).mul contDiff_const).add ((Real.contDiff_cos.comp hs0).mul contDiff_const))
  have hin : ContDiff ℝ ∞ (fun s : Euc 1 => euc2ProdToEuc4
      (punctureCenter g j₂ + punctureRadius g • (r2bUnitCircle (s 0)).1, (0 : Euc 2))) := by
    have h1 : ContDiff ℝ ∞ (fun s : Euc 1 => punctureCenter g j₂ + punctureRadius g • (r2bUnitCircle (s 0)).1) :=
      contDiff_const.add (hcirc.const_smul (punctureRadius g))
    exact euc2ProdToEuc4CLM.contDiff.comp (h1.prodMk contDiff_const)
  refine st.contMDiffOn_baseMap.comp_contMDiff hin.contMDiff fun s => ?_
  let pat : attachingRegion := ⟨(boundaryS1ToD2 (r2bUnitCircle (s 0)), ⟨0, mem_closedBall_self zero_le_one⟩),
    (r2bUnitCircle (s 0)).2⟩
  have hpb : punctureSeamMap g st.genus_pos j₂ pat ∈ puncturedDiscBase g st.genus_pos :=
    punctureSeam_subset_puncturedDiscBase st.genus_pos j₂ (by
      change ‖(punctureCenter g j₂ + punctureRadius g • (r2bUnitCircle (s 0)).1) - punctureCenter g j₂‖ = punctureRadius g
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ0.le, norm_eq_one_of_boundaryS1, mul_one])
  exact st.base_subset_dom ⟨punctureSeamMap g st.genus_pos j₂ pat, hpb, rfl⟩

omit [SecondCountableTopology M] in
/-- Every seam circle point `c j₂ + ρ • e_rad` (`‖e_rad‖ = 1`) is hit by `v6StageSeamCurve st j₂`
at some `s ∈ Metric.closedBall (0 : Euc 1) 4`. -/
lemma v6_mem_range_stageSeamCurve
    {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) (j₂ : Fin st.toThickened.genus)
    {u : Euc 2} (hu : ‖u - punctureCenter st.toThickened.genus j₂‖ = punctureRadius st.toThickened.genus) :
    ∃ s ∈ Metric.closedBall (0 : Euc 1) 4,
      st.baseMap (euc2ProdToEuc4 (u, 0)) = v6StageSeamCurve st j₂ s := by
  have hρ0 : 0 < punctureRadius st.toThickened.genus := punctureRadius_pos st.genus_pos
  let w : Euc 2 := (punctureRadius st.toThickened.genus)⁻¹ • (u - punctureCenter st.toThickened.genus j₂)
  have hwn : ‖w‖ = 1 := by
    dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le), hu, inv_mul_cancel₀ hρ0.ne']
  let θ : ℝ := Complex.arg (Complex.ofReal (w 0) + Complex.ofReal (w 1) * Complex.I)
  have hθ_abs : |θ| ≤ 4 := by
    have h1 := Complex.neg_pi_lt_arg (Complex.ofReal (w 0) + Complex.ofReal (w 1) * Complex.I)
    have h2 := Complex.arg_le_pi (Complex.ofReal (w 0) + Complex.ofReal (w 1) * Complex.I)
    exact abs_le.mpr ⟨by linarith [Real.pi_lt_four], by linarith [Real.pi_lt_four]⟩
  have hnorm_c : ‖(Complex.ofReal (w 0) + Complex.ofReal (w 1) * Complex.I)‖ = 1 := by
    have hsq : w 0 ^ 2 + w 1 ^ 2 = 1 := by
      have := congrArg (· ^ 2) hwn
      rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
      simpa [Real.norm_eq_abs, sq_abs] using this
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    rw [show w 0 * w 0 + w 1 * w 1 = 1 by nlinarith, Real.sqrt_one]
  have hcos : Real.cos θ = w 0 := by
    have := Complex.cos_arg (show Complex.ofReal (w 0) + Complex.ofReal (w 1) * Complex.I ≠ 0 from
      fun h0 => by rw [h0, norm_zero] at hnorm_c; norm_num at hnorm_c)
    rw [hnorm_c, div_one] at this; simpa [θ] using this
  have hsin : Real.sin θ = w 1 := by
    have := Complex.sin_arg (Complex.ofReal (w 0) + Complex.ofReal (w 1) * Complex.I)
    rw [hnorm_c, div_one] at this; simpa [θ] using this
  have hrc : (r2bUnitCircle θ).1 = w := by
    ext i; fin_cases i
    · change Real.cos θ * 1 - Real.sin θ * 0 = w 0; simp [hcos]
    · change Real.sin θ * 1 + Real.cos θ * 0 = w 1; simp [hsin]
  let s : Euc 1 := WithLp.toLp 2 ![θ]
  refine ⟨s, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simpa [s, Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using hθ_abs
  · dsimp only [v6StageSeamCurve]
    have hs0 : s 0 = θ := rfl
    rw [hs0, hrc]
    congr 2; dsimp only [w]
    rw [smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul, add_sub_cancel]

/-- **Outer-Rim Margin + Finite Smooth Covers for a `SmoothModelSurfaceStage4D` (`v6_stage_rim_and_covers_4d`)**:
Given continuous `f_init` on `parabLens2D` avoiding `Set.range b.map`, builds:
- `η_r ∈ (0, 1 / 4)` and closed `K_rim` (`1 - 2 * η_r ≤ ‖u‖`) avoided by `f_init`,
- finite global smooth 2D disc cover `(B_base, surf_base)` of `A_trim := {u ∈ A_ret | ‖u‖ ≤ 1 - η_r}`,
- finite global smooth 2D disc cover `(B_tor j₂, surf_tor j₂)` of `torusPunctured2D` for each `j₂`. -/
theorem v6_stage_rim_and_covers_4d
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {f_init : Euc 2 → M} (hf_cont : ContinuousOn f_init parabLens2D)
    (hf_avoid_b : Disjoint (f_init '' parabLens2D) (Set.range b.map)) :
    let A_ret : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ 1 ∧
      ∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖}
    ∃ (η_r : ℝ) (B_base : ℕ) (surf_base : Fin B_base → Euc 2 → M)
      (B_tor : Fin st.toThickened.genus → ℕ)
      (surf_tor : ∀ j₂ : Fin st.toThickened.genus, Fin (B_tor j₂) → Euc 2 → M),
      0 < η_r ∧ η_r < 1 / 4 ∧
      (let K_rim : Set M := st.baseMap '' (euc2ProdToEuc4 ''
          ({u ∈ A_ret | 1 - 2 * η_r ≤ ‖u‖} ×ˢ Metric.closedBall (0 : Euc 2) 1));
        IsClosed K_rim ∧ Disjoint (f_init '' parabLens2D) K_rim) ∧
      (∀ k, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf_base k)) ∧
      (∀ (f : Euc 2 → M) (p : Euc 2),
        (∀ k, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 f (surf_base k) p u) →
        ∀ x ∈ A_ret, ‖x‖ ≤ 1 - η_r →
          IsManifoldTransverseAt 4 (fun u : Euc 2 => st.baseMap (euc2ProdToEuc4 (u, 0))) f x p) ∧
      (∀ j₂ k, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf_tor j₂ k)) ∧
      (∀ j₂ (f : Euc 2 → M) (p : Euc 2),
        (∀ k, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 f (surf_tor j₂ k) p u) →
        ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
          IsManifoldTransverseAt 4
            (fun u : Euc 2 => st.torusMap j₂ (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, 0)))) f 0 p) := by
  intro A_ret
  have hAret_cpt : IsCompact A_ret := v6_stage_Aret_isCompact st
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKret_cpt : IsCompact K_ret :=
    (hAret_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hKret_sub : K_ret ⊆ st.baseOpenDom := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact st.base_subset_dom ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.1⟩, ⟨v, hv⟩), hu.2, rfl⟩
  have hf_cpt : IsCompact (f_init '' parabLens2D) := isCompact_parabLens2D.image_of_continuousOn hf_cont
  let S_u : Set (Euc 2) := euc4FstCLM '' (K_ret ∩ st.baseMap ⁻¹' (f_init '' parabLens2D))
  have hSu_cpt : IsCompact S_u :=
    (hKret_cpt.of_isClosed_subset
      ((st.contMDiffOn_baseMap.continuousOn.mono hKret_sub).preimage_isClosed_of_isClosed
        hKret_cpt.isClosed hf_cpt.isClosed)
      Set.inter_subset_left).image euc4FstCLM.continuous
  have hSu_lt1 : ∀ u ∈ S_u, 0 < 1 - ‖u‖ := by
    rintro _ ⟨_, ⟨⟨⟨u, v⟩, ⟨huA, hv⟩, rfl⟩, hfv⟩, rfl⟩
    rw [show euc4FstCLM (euc2ProdToEuc4 (u, v)) = u from by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]]
    refine sub_pos.mpr (lt_of_le_of_ne huA.1 fun h1 => ?_)
    let pat : attachingRegion := ⟨(⟨u, mem_closedBall_zero_iff.mpr huA.1⟩, ⟨v, hv⟩),
      mem_sphere_zero_iff_norm.mpr h1⟩
    exact Set.disjoint_left.mp hf_avoid_b hfv ⟨pat, (st.agrees_b pat).symm⟩
  obtain ⟨η_r, hηr0, hηr_lt, hηr_gap⟩ : ∃ η_r : ℝ, 0 < η_r ∧ η_r < 1 / 4 ∧ ∀ u ∈ S_u, 2 * η_r < 1 - ‖u‖ := by
    by_cases hne : S_u.Nonempty
    · obtain ⟨u₀, hu₀, hmin⟩ := hSu_cpt.exists_isMinOn hne (continuous_const.sub continuous_norm).continuousOn
      refine ⟨min ((1 - ‖u₀‖) / 3) (1 / 8), lt_min (by linarith [hSu_lt1 u₀ hu₀]) (by norm_num),
        lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun u hu => ?_⟩
      have h1 : min ((1 - ‖u₀‖) / 3) (1 / 8) ≤ (1 - ‖u₀‖) / 3 := min_le_left _ _
      have h2 : 1 - ‖u₀‖ ≤ 1 - ‖u‖ := hmin hu
      linarith [hSu_lt1 u₀ hu₀]
    · exact ⟨1 / 8, by norm_num, by norm_num, fun u hu => (hne ⟨u, hu⟩).elim⟩
  let A_rim : Set (Euc 2) := {u ∈ A_ret | 1 - 2 * η_r ≤ ‖u‖}
  have hArim_cpt : IsCompact A_rim := hAret_cpt.of_isClosed_subset
    (hAret_cpt.isClosed.inter (isClosed_le continuous_const continuous_norm)) fun _ h => h.1
  have hKrim_cl : IsClosed (st.baseMap '' (euc2ProdToEuc4 '' (A_rim ×ˢ Metric.closedBall (0 : Euc 2) 1))) :=
    (((hArim_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
      (st.contMDiffOn_baseMap.continuousOn.mono
        ((Set.image_mono (Set.prod_mono (fun _ h => h.1) subset_rfl)).trans hKret_sub))).isClosed
  have hKrim_disj : Disjoint (f_init '' parabLens2D)
      (st.baseMap '' (euc2ProdToEuc4 '' (A_rim ×ˢ Metric.closedBall (0 : Euc 2) 1))) := by
    rw [Set.disjoint_left]; rintro y hyf ⟨_, ⟨⟨u, v⟩, ⟨⟨huA, hge⟩, hv⟩, rfl⟩, hEq⟩
    have hmem_pre : euc2ProdToEuc4 (u, v) ∈ st.baseMap ⁻¹' (f_init '' parabLens2D) := by
      show st.baseMap (euc2ProdToEuc4 (u, v)) ∈ f_init '' parabLens2D
      rw [hEq]; exact hyf
    have huS : u ∈ S_u := ⟨euc2ProdToEuc4 (u, v), ⟨⟨(u, v), ⟨huA, hv⟩, rfl⟩, hmem_pre⟩, by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]⟩
    linarith [hηr_gap u huS]
  let A_trim : Set (Euc 2) := {u ∈ A_ret | ‖u‖ ≤ 1 - η_r}
  have hAtrim_cpt : IsCompact A_trim := hAret_cpt.of_isClosed_subset
    (hAret_cpt.isClosed.inter (isClosed_le continuous_norm continuous_const)) fun _ h => h.1
  let U_g : Set (Euc 2) := (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) ⁻¹' st.baseOpenDom
  have hUg_open : IsOpen U_g :=
    st.isOpen_baseOpenDom.preimage (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  have hg_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
      (fun u : Euc 2 => st.baseMap (euc2ProdToEuc4 (u, 0))) U_g :=
    st.contMDiffOn_baseMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffOn
      fun _ h => h
  obtain ⟨B_base, surf_base, hsb_sm, hsb_tr⟩ := r2b_chart_local_transv_cover hUg_open hAtrim_cpt
    (fun u hu => hKret_sub ⟨(u, 0), ⟨hu.1, mem_closedBall_self zero_le_one⟩, rfl⟩) hg_cd
  have hTorCov : ∀ j₂ : Fin st.toThickened.genus,
      ∃ (B : ℕ) (surf : Fin B → Euc 2 → M),
        (∀ k, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf k)) ∧
        (∀ (f : Euc 2 → M) (p : Euc 2),
          (∀ k, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 f (surf k) p u) →
          ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
            IsManifoldTransverseAt 4
              (fun u : Euc 2 => st.torusMap j₂ (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, 0)))) f 0 p) := fun j₂ =>
    r2b_torus_local_transv_cover (st.isOpen_torusOpenDom j₂) (st.contMDiffOn_torusMap j₂)
      v0_isCompact_torusPunctured2D
      (fun q hq => st.torus_subset_dom j₂ ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, Set.mem_univ _⟩, rfl⟩)
  choose B_tor surf_tor hst_sm hst_tr using hTorCov
  exact ⟨η_r, B_base, surf_base, B_tor, surf_tor, hηr0, hηr_lt, ⟨hKrim_cl, hKrim_disj⟩,
    hsb_sm, fun f p htr x hx hxle => hsb_tr f p htr x ⟨hx, hxle⟩, hst_sm, hst_tr⟩

omit [SecondCountableTopology M] in
/-- **Trimmed Base Collar Extraction (`v6_stage_trim_base_collar_4d`)**:
For `A_trim = {u ∈ A_ret | ‖u‖ ≤ 1 - η_r}` on `SmoothModelSurfaceStage4D b`, finds `(δ_u, ε)` with
`0 < δ_u < η_r / 2`, `0 < ε < 1 / 8`, keeping `N_full = cthickening δ_u A_trim × closedBall 0 (1 + 2 * ε)`
inside `st.baseOpenDom`, `st.baseMap` injective on `(A_ret × ClosedD2) ∪ N_full`, and `st.baseMap '' N_full`
inside `U_shell` and disjoint from any closed `K_forbid` avoided by `st.baseMap '' (A_trim × ClosedD2)`! -/
theorem v6_stage_trim_base_collar_4d
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {η_r : ℝ} (hηr0 : 0 < η_r)
    {K_forbid U_shell : Set M} (hKforb_cl : IsClosed K_forbid) (hUsh_open : IsOpen U_shell)
    (hBase_sh : st.toThickened.thickening ⊆ U_shell)
    (hTrim_avoid : Disjoint (st.baseMap '' (euc2ProdToEuc4 ''
      ({u : Euc 2 | ‖u‖ ≤ 1 - η_r ∧ ∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖} ×ˢ
        Metric.closedBall (0 : Euc 2) 1))) K_forbid) :
    let A_ret : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ 1 ∧
      ∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖}
    let A_trim : Set (Euc 2) := {u ∈ A_ret | ‖u‖ ≤ 1 - η_r}
    ∃ (δ_u ε : ℝ), 0 < δ_u ∧ δ_u < η_r / 2 ∧ 0 < ε ∧ ε < 1 / 8 ∧
      (euc2ProdToEuc4 '' (Metric.cthickening δ_u A_trim ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆
        st.baseOpenDom ∧
      Set.InjOn st.baseMap (euc2ProdToEuc4 ''
        (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1 ∪
          Metric.cthickening δ_u A_trim ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ∧
      Disjoint (st.baseMap '' (euc2ProdToEuc4 ''
        (Metric.cthickening δ_u A_trim ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))) K_forbid ∧
      st.baseMap '' (euc2ProdToEuc4 ''
        (Metric.cthickening δ_u A_trim ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆ U_shell := by
  intro A_ret A_trim
  have hAret_cpt : IsCompact A_ret := v6_stage_Aret_isCompact st
  have hAtrim_cpt : IsCompact A_trim := hAret_cpt.of_isClosed_subset
    (hAret_cpt.isClosed.inter (isClosed_le continuous_norm continuous_const)) fun _ h => h.1
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKret_eq : K_ret = handleToEuc4 '' puncturedDiscBase st.toThickened.genus st.genus_pos := by
    ext z; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hup⟩, hv⟩, rfl⟩
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), hup, rfl⟩
    · rintro ⟨⟨⟨u, hu1⟩, ⟨v, hv⟩⟩, hup, rfl⟩
      exact ⟨(u, v), ⟨⟨mem_closedBall_zero_iff.mp hu1, hup⟩, hv⟩, rfl⟩
  have hKret_cpt : IsCompact K_ret :=
    (hAret_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hKret_sub : K_ret ⊆ st.baseOpenDom := hKret_eq.symm ▸ st.base_subset_dom
  have hKret_inj : Set.InjOn st.baseMap K_ret := hKret_eq.symm ▸ st.injOn_base
  obtain ⟨r_inj, hrinj0, hrinj_sub, hrinj⟩ := r2b_injOn_open_nhds_of_compact
    st.isOpen_baseOpenDom hKret_cpt hKret_sub st.contMDiffOn_baseMap st.bij_fderiv_baseMap hKret_inj
  let U_good : Set Euc4 := Metric.thickening r_inj K_ret ∩ st.baseMap ⁻¹' (U_shell ∩ K_forbidᶜ)
  have hUgood_open : IsOpen U_good :=
    (st.contMDiffOn_baseMap.continuousOn.mono hrinj_sub).isOpen_inter_preimage
      Metric.isOpen_thickening (hUsh_open.inter hKforb_cl.isOpen_compl)
  have hAtrim_sub : euc2ProdToEuc4 '' (A_trim ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ U_good := by
    rintro _ ⟨⟨u, v⟩, ⟨⟨huA, hule⟩, hv⟩, rfl⟩
    have hzk : euc2ProdToEuc4 (u, v) ∈ K_ret := ⟨(u, v), ⟨huA, hv⟩, rfl⟩
    have hy_th : st.baseMap (euc2ProdToEuc4 (u, v)) ∈ st.toThickened.thickening := by
      rw [st.thickening_eq]; exact Or.inl ⟨_, hKret_eq ▸ hzk, rfl⟩
    refine ⟨Metric.self_subset_thickening hrinj0 K_ret hzk, hBase_sh hy_th, fun hF => ?_⟩
    exact Set.disjoint_left.mp hTrim_avoid ⟨_, ⟨(u, v), ⟨⟨hule, huA.2⟩, hv⟩, rfl⟩, rfl⟩ hF
  obtain ⟨δ₀, ε₀, hδ₀0, hε₀0, hProd⟩ := s24c_exists_prod_thick_in_open hAtrim_cpt hUgood_open hAtrim_sub
  let δ_u : ℝ := min δ₀ (η_r / 3)
  let ε : ℝ := min ε₀ (1 / 16)
  have hδu0 : 0 < δ_u := lt_min hδ₀0 (by positivity)
  have hε0 : 0 < ε := lt_min hε₀0 (by norm_num)
  have hSub0 : euc2ProdToEuc4 '' (Metric.cthickening δ_u A_trim ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆
      euc2ProdToEuc4 '' (Metric.cthickening δ₀ A_trim ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε₀)) :=
    Set.image_mono (Set.prod_mono (Metric.cthickening_mono (min_le_left _ _) _)
      (Metric.closedBall_subset_closedBall (by linarith [min_le_left ε₀ (1 / 16 : ℝ)])))
  have hSub_good : euc2ProdToEuc4 '' (Metric.cthickening δ_u A_trim ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆
      U_good := hSub0.trans hProd
  refine ⟨δ_u, ε, hδu0, lt_of_le_of_lt (min_le_right _ _) (by linarith),
    hε0, lt_of_le_of_lt (min_le_right _ _) (by norm_num),
    fun z hz => hrinj_sub (hSub_good hz).1, ?_, ?_, ?_⟩
  · refine hrinj.mono ?_
    rintro z ⟨p, hp | hp, rfl⟩
    · exact Metric.self_subset_thickening hrinj0 K_ret ⟨p, hp, rfl⟩
    · exact (hSub_good ⟨p, hp, rfl⟩).1
  · rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hF; exact (hSub_good hz).2.2 hF
  · rintro _ ⟨z, hz, rfl⟩; exact (hSub_good hz).2.1

omit [SecondCountableTopology M] in
/-- **Trimmed Torus Collar Extraction (`v6_stage_trim_torus_collar_4d`)**:
For `st.torusMap j₂` on `SmoothModelSurfaceStage4D b` and seam margin `η_Q > 0`, finds `ε ∈ (0, 1 / 8)`
keeping `torusPunctured2D × closedBall 0 (1 + 2 * ε)` inside `st.torusOpenDom j₂` and injective,
and keeping `{1/16 + η_Q / 2 ≤ Q} × closedBall 0 (1 + 2 * ε)` inside `U_shell` and disjoint from any
closed `K_forbid` avoided on `{1/16 + η_Q / 2 ≤ Q} × ClosedD2`! -/
theorem v6_stage_trim_torus_collar_4d
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    (j₂ : Fin st.toThickened.genus) {η_Q : ℝ} (hηQ0 : 0 < η_Q)
    {K_forbid U_shell : Set M} (hKforb_cl : IsClosed K_forbid) (hUsh_open : IsOpen U_shell)
    (hTor_sh : st.torusMap j₂ '' modelPuncturedTorus4D ⊆ U_shell)
    (hTrim_avoid : ∀ θ φ : BoundaryS1,
      1 / 16 + η_Q / 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      ∀ v : ClosedD2, st.torusMap j₂ (torusThickMap θ.1 φ.1 v.1) ∉ K_forbid) :
    let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
    let Q_tr : Set (BoundaryS1 × BoundaryS1) :=
      {q | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2}
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 8 ∧
      mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ st.torusOpenDom j₂ ∧
      Set.InjOn (st.torusMap j₂)
        (mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ∧
      Disjoint (st.torusMap j₂ '' (mkT '' (Q_tr ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))) K_forbid ∧
      st.torusMap j₂ '' (mkT '' (Q_tr ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆ U_shell := by
  intro mkT Q_tr
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hmkT_c : Continuous mkT := s32c_torusThickMap_continuous.comp
    ((((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  obtain ⟨r_inj, hrinj0, hrinj_sub, hrinj⟩ := r2b_injOn_open_nhds_of_compact
    (st.isOpen_torusOpenDom j₂) s32c_isCompact_modelPuncturedTorus4D (st.torus_subset_dom j₂)
    (st.contMDiffOn_torusMap j₂) (st.bij_fderiv_torusMap j₂) (st.injOn_torus j₂)
  have hQtr_cpt : IsCompact Q_tr := (isClosed_le continuous_const
    ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
      (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))).isCompact
  let K_tr : Set Euc4 := mkT '' (Q_tr ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKtr_cpt : IsCompact K_tr := (hQtr_cpt.prod (isCompact_closedBall _ 1)).image hmkT_c
  let U_good : Set Euc4 := st.torusOpenDom j₂ ∩ st.torusMap j₂ ⁻¹' (U_shell ∩ K_forbidᶜ)
  have hUgood_open : IsOpen U_good :=
    (st.contMDiffOn_torusMap j₂).continuousOn.isOpen_inter_preimage
      (st.isOpen_torusOpenDom j₂) (hUsh_open.inter hKforb_cl.isOpen_compl)
  obtain ⟨r_g, hrg0, hrg_sub⟩ := hKtr_cpt.exists_thickening_subset_open hUgood_open (by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩
    have hmod : torusThickMap θ.1 φ.1 v ∈ modelPuncturedTorus4D :=
      ⟨((θ, φ), ⟨v, hv⟩), ⟨by show (1 / 16 : ℝ) ≤ _; linarith [show 1 / 16 + η_Q / 2 ≤ _ from hq], Set.mem_univ _⟩, rfl⟩
    exact ⟨st.torus_subset_dom j₂ hmod, hTor_sh ⟨_, hmod, rfl⟩, hTrim_avoid θ φ hq ⟨v, hv⟩⟩)
  let ε : ℝ := min (min (r_inj / 4) (r_g / 4)) (1 / 16)
  have hε0 : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hDist : ∀ (θ φ : BoundaryS1) (v : Euc 2), ‖v‖ ≤ 1 + 2 * ε →
      ∃ v₀ : Euc 2, ‖v₀‖ ≤ 1 ∧ dist (torusThickMap θ.1 φ.1 v) (torusThickMap θ.1 φ.1 v₀) < min r_inj r_g := by
    intro θ φ v hv
    let v₀ : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
    have hv₀ : ‖v₀‖ ≤ 1 := by
      dsimp only [v₀]; split_ifs with h1
      · exact h1
      · push Not at h1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
    have hdv : ‖v - v₀‖ ≤ 2 * ε := by
      dsimp only [v₀]; split_ifs with h1
      · rw [sub_self, norm_zero]; positivity
      · push Not at h1
        rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1.le)),
          sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]; linarith
    refine ⟨v₀, hv₀, ?_⟩
    have hsub_eq : torusThickMap θ.1 φ.1 v - torusThickMap θ.1 φ.1 v₀ =
        euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * v 0) • θ.1 - (1 + (1 / 4 : ℝ) * v₀ 0) • θ.1,
          (1 + (1 / 4 : ℝ) * v 1) • φ.1 - (1 + (1 / 4 : ℝ) * v₀ 1) • φ.1) := by
      ext i; fin_cases i <;> simp [torusThickMap, euc2ProdToEuc4]
    have h0 : ‖(1 + (1 / 4 : ℝ) * v 0) • θ.1 - (1 + (1 / 4 : ℝ) * v₀ 0) • θ.1‖ ≤ (1 / 4 : ℝ) * ‖v - v₀‖ := by
      rw [← sub_smul, norm_smul, norm_eq_one_of_boundaryS1 θ, mul_one,
        show 1 + (1 / 4 : ℝ) * v 0 - (1 + (1 / 4 : ℝ) * v₀ 0) = (1 / 4 : ℝ) * (v - v₀) 0 by simp; ring,
        Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - v₀) 0) (by norm_num)
    have h1 : ‖(1 + (1 / 4 : ℝ) * v 1) • φ.1 - (1 + (1 / 4 : ℝ) * v₀ 1) • φ.1‖ ≤ (1 / 4 : ℝ) * ‖v - v₀‖ := by
      rw [← sub_smul, norm_smul, norm_eq_one_of_boundaryS1 φ, mul_one,
        show 1 + (1 / 4 : ℝ) * v 1 - (1 + (1 / 4 : ℝ) * v₀ 1) = (1 / 4 : ℝ) * (v - v₀) 1 by simp; ring,
        Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - v₀) 1) (by norm_num)
    have hsq := s24c_euc2Prod_dist_le
      ((1 + (1 / 4 : ℝ) * v 0) • θ.1 - (1 + (1 / 4 : ℝ) * v₀ 0) • θ.1)
      ((1 + (1 / 4 : ℝ) * v 1) • φ.1 - (1 + (1 / 4 : ℝ) * v₀ 1) • φ.1) 0 0
    have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = (0 : Euc4) := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [h00, dist_zero_right, dist_zero_right, dist_zero_right] at hsq
    rw [dist_eq_norm, hsub_eq]
    have hε_r1 : ε ≤ r_inj / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hε_r2 : ε ≤ r_g / 4 := (min_le_left _ _).trans (min_le_right _ _)
    exact lt_min (by linarith) (by linarith)
  have hSub_th : mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆
      Metric.thickening r_inj modelPuncturedTorus4D := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩
    obtain ⟨v₀, hv₀, hd⟩ := hDist θ φ v (mem_closedBall_zero_iff.mp hv)
    exact Metric.mem_thickening_iff.mpr
      ⟨torusThickMap θ.1 φ.1 v₀, ⟨((θ, φ), ⟨v₀, mem_closedBall_zero_iff.mpr hv₀⟩), ⟨hq, Set.mem_univ _⟩, rfl⟩,
        lt_of_lt_of_le hd (min_le_left _ _)⟩
  have hSub_g : mkT '' (Q_tr ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ U_good := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩
    obtain ⟨v₀, hv₀, hd⟩ := hDist θ φ v (mem_closedBall_zero_iff.mp hv)
    exact hrg_sub (Metric.mem_thickening_iff.mpr
      ⟨torusThickMap θ.1 φ.1 v₀, ⟨((θ, φ), v₀), ⟨hq, mem_closedBall_zero_iff.mpr hv₀⟩, rfl⟩,
        lt_of_lt_of_le hd (min_le_right _ _)⟩)
  exact ⟨ε, hε0, lt_of_le_of_lt (min_le_right _ _) (by norm_num),
    hSub_th.trans hrinj_sub, hrinj.mono hSub_th,
    Set.disjoint_left.mpr (by rintro _ ⟨z, hz, rfl⟩ hF; exact (hSub_g hz).2.2 hF),
    by rintro _ ⟨z, hz, rfl⟩; exact (hSub_g hz).2.1⟩

set_option maxHeartbeats 1200000 in
omit [SecondCountableTopology M] in
/-- **Finite Base & Torus Core Hit Classification for a Smooth Transverse Map on `SmoothModelSurfaceStage4D`**:
If `f` is `C^∞` on `U_f ⊇ parabLens2D`, avoids `K_rim`, avoids all 1D seam circles `v6StageSeamCurve st j₂`,
misses `st.toThickened.thickening` on `parabLensBdry2D`, and is transverse to the base & torus cores,
then:
- `S_base := {p ∈ parabLens2D | ∃ x ∈ A_ret, f p = st.baseMap (euc2ProdToEuc4 (x, 0))}` is FINITE,
  `⊆ parabLensInt2D`, and EVERY hit has `‖x‖ < 1 - η_r` and `∀ j₂, punctureRadius g < ‖x - c j₂‖`!
- `S_tor j₂ := {p ∈ parabLens2D | ∃ q ∈ torusPunctured2D, f p = st.torusMap j₂ (torusThickMap q.1.1 q.2.1 0)}`
  is FINITE, `⊆ parabLensInt2D`, and EVERY hit has `1 / 16 < ‖q.1.1 - e₀‖² + ‖q.2.1 - e₀‖²`!
- `S_base` and all `S_tor j₂` are pairwise disjoint! -/
theorem v6_stage_core_hits_finite_4d
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {η_r : ℝ} (hηr0 : 0 < η_r)
    {f : Euc 2 → M} {U_f : Set (Euc 2)}
    (hUf_open : IsOpen U_f) (hLens_Uf : parabLens2D ⊆ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_f)
    (hf_bdry_miss : Disjoint (f '' parabLensBdry2D) st.toThickened.thickening)
    (hf_noRim : Disjoint (f '' parabLens2D) (st.baseMap '' (euc2ProdToEuc4 ''
      ({u : Euc 2 | ‖u‖ ≤ 1 ∧
        (∀ j₂ : Fin st.toThickened.genus,
          punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) ∧
        1 - 2 * η_r ≤ ‖u‖} ×ˢ Metric.closedBall (0 : Euc 2) 1))))
    (hf_noSeam : ∀ j₂ : Fin st.toThickened.genus, ∀ p ∈ parabLens2D,
      ∀ s ∈ Metric.closedBall (0 : Euc 1) 4, f p ≠ v6StageSeamCurve st j₂ s)
    (hf_base_tr : ∀ p ∈ parabLens2D, ∀ x : Euc 2, ‖x‖ ≤ 1 - η_r →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖x - punctureCenter st.toThickened.genus j₂‖) →
      f p = st.baseMap (euc2ProdToEuc4 (x, 0)) →
      IsManifoldTransverseAt 4 (fun u : Euc 2 => st.baseMap (euc2ProdToEuc4 (u, 0))) f x p)
    (hf_tor_tr : ∀ j₂ : Fin st.toThickened.genus, ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1,
      (θ, φ) ∈ torusPunctured2D → f p = st.torusMap j₂ (torusThickMap θ.1 φ.1 0) →
      IsManifoldTransverseAt 4
        (fun u : Euc 2 => st.torusMap j₂ (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, 0)))) f 0 p) :
    let A_ret : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ 1 ∧
      ∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖}
    let S_base : Set (Euc 2) := {p ∈ parabLens2D | ∃ x ∈ A_ret, f p = st.baseMap (euc2ProdToEuc4 (x, 0))}
    let S_tor (j₂ : Fin st.toThickened.genus) : Set (Euc 2) :=
      {p ∈ parabLens2D | ∃ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D ∧
        f p = st.torusMap j₂ (torusThickMap θ.1 φ.1 0)}
    S_base.Finite ∧ S_base ⊆ parabLensInt2D ∧
    (∀ p ∈ S_base, ∀ x ∈ A_ret, f p = st.baseMap (euc2ProdToEuc4 (x, 0)) →
      ‖x‖ < 1 - η_r ∧ ∀ j₂, punctureRadius st.toThickened.genus < ‖x - punctureCenter st.toThickened.genus j₂‖) ∧
    (∀ j₂, (S_tor j₂).Finite ∧ S_tor j₂ ⊆ parabLensInt2D ∧
      ∀ p ∈ S_tor j₂, ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
        f p = st.torusMap j₂ (torusThickMap θ.1 φ.1 0) →
        1 / 16 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2) ∧
    (∀ j₂, Disjoint S_base (S_tor j₂)) ∧
    Pairwise (fun j₁ j₂ => Disjoint (S_tor j₁) (S_tor j₂)) := by
  intro A_ret S_base S_tor
  have hAret_cpt : IsCompact A_ret := v6_stage_Aret_isCompact st
  have hf_cont : ContinuousOn f parabLens2D := hf_cd.continuousOn.mono hLens_Uf
  have hInt_of_not_bdry : ∀ {p : Euc 2}, p ∈ parabLens2D → p ∉ parabLensBdry2D → p ∈ parabLensInt2D := by
    intro p hpL hbd
    refine ⟨lt_of_le_of_ne hpL.1 ?_, lt_of_le_of_ne hpL.2.1 ?_, lt_of_le_of_ne hpL.2.2 ?_⟩
    · intro habs
      have hsq : p 0 ^ 2 = 1 := by have := congrArg (· ^ 2) habs; simpa [sq_abs] using this
      exact hbd ⟨hpL.1, Or.inl (by linarith [hpL.2.1, hpL.2.2])⟩
    · intro hlow; exact hbd ⟨hpL.1, Or.inl hlow.symm⟩
    · intro hhi; exact hbd ⟨hpL.1, Or.inr hhi⟩
  -- 1. Base hit strict interiority & finiteness:
  have hBase_strict : ∀ p ∈ S_base, ∀ x ∈ A_ret, f p = st.baseMap (euc2ProdToEuc4 (x, 0)) →
      ‖x‖ < 1 - η_r ∧ ∀ j₂, punctureRadius st.toThickened.genus < ‖x - punctureCenter st.toThickened.genus j₂‖ := by
    intro p hpS x hxA hfx
    constructor
    · by_contra hge; push Not at hge
      exact Set.disjoint_left.mp hf_noRim ⟨p, hpS.1, rfl⟩
        ⟨_, ⟨(x, 0), ⟨⟨hxA.1, hxA.2, by linarith⟩, mem_closedBall_self zero_le_one⟩, rfl⟩, hfx.symm⟩
    · intro j₂
      refine lt_of_le_of_ne (hxA.2 j₂) fun heq => ?_
      obtain ⟨s, hs, hse⟩ := v6_mem_range_stageSeamCurve st j₂ heq.symm
      exact hf_noSeam j₂ p hpS.1 s hs (hfx.trans hse)
  have hSbase_int : S_base ⊆ parabLensInt2D := fun p ⟨hpL, x, hxA, hfx⟩ =>
    hInt_of_not_bdry hpL fun hbd => Set.disjoint_left.mp hf_bdry_miss ⟨p, hbd, rfl⟩ (by
      rw [st.thickening_eq]; left
      let p_h : StandardHandle := (⟨x, mem_closedBall_zero_iff.mpr hxA.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      refine ⟨handleToEuc4 p_h, ⟨p_h, hxA.2, rfl⟩, ?_⟩
      change st.baseMap (euc2ProdToEuc4 (x, 0)) = f p; exact hfx.symm)
  have hSbase_fin : S_base.Finite := by
    have hK0_cpt : IsCompact (euc2ProdToEuc4 '' (A_ret ×ˢ ({(0 : Euc 2)} : Set (Euc 2)))) :=
      (hAret_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
    have hK0_sub : euc2ProdToEuc4 '' (A_ret ×ˢ ({(0 : Euc 2)} : Set (Euc 2))) ⊆ st.baseOpenDom := by
      rintro _ ⟨⟨u, _⟩, ⟨hu, rfl⟩, rfl⟩
      exact st.base_subset_dom ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩), hu.2, rfl⟩
    have hCore_cl : IsClosed (st.baseMap '' (euc2ProdToEuc4 '' (A_ret ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))) :=
      (hK0_cpt.image_of_continuousOn (st.contMDiffOn_baseMap.continuousOn.mono hK0_sub)).isClosed
    have hEq : S_base = parabLens2D ∩ f ⁻¹' (st.baseMap '' (euc2ProdToEuc4 '' (A_ret ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))) := by
      ext p; simp only [S_base, mem_inter_iff, mem_preimage, mem_image, mem_prod, mem_singleton_iff]
      constructor
      · rintro ⟨hp, x, hx, hfx⟩; exact ⟨hp, euc2ProdToEuc4 (x, 0), ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩, hfx.symm⟩
      · rintro ⟨hp, _, ⟨⟨x, _⟩, ⟨hx, rfl⟩, rfl⟩, hfx⟩; exact ⟨hp, x, hx, hfx.symm⟩
    have hSbase_cpt : IsCompact S_base :=
      isCompact_parabLens2D.of_isClosed_subset
        (hEq ▸ hf_cont.preimage_isClosed_of_isClosed isCompact_parabLens2D.isClosed hCore_cl)
        fun _ h => h.1
    -- Local isolation via `v6_transverse_local_pullback_4d` + `r2b_injOn_open_nhds_of_compact`:
    let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)
    have hKret_eq : K_ret = handleToEuc4 '' puncturedDiscBase st.toThickened.genus st.genus_pos := by
      ext z; constructor
      · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hup⟩, hv⟩, rfl⟩
        exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), hup, rfl⟩
      · rintro ⟨⟨⟨u, hu1⟩, ⟨v, hv⟩⟩, hup, rfl⟩
        exact ⟨(u, v), ⟨⟨mem_closedBall_zero_iff.mp hu1, hup⟩, hv⟩, rfl⟩
    have hKret_cpt : IsCompact K_ret :=
      (hAret_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
    have hKret_sub : K_ret ⊆ st.baseOpenDom := hKret_eq.symm ▸ st.base_subset_dom
    have hKret_inj : Set.InjOn st.baseMap K_ret := hKret_eq.symm ▸ st.injOn_base
    obtain ⟨r_inj, hrinj0, _, hrinj⟩ := r2b_injOn_open_nhds_of_compact st.isOpen_baseOpenDom
      hKret_cpt hKret_sub st.contMDiffOn_baseMap st.bij_fderiv_baseMap hKret_inj
    have hIso : ∀ p ∈ S_base, ∃ ρ > 0, Metric.ball p ρ ∩ S_base ⊆ {p} := by
      intro p hpS
      rcases hpS with ⟨hpL, x, hxA, hfx⟩
      obtain ⟨hxlt, hxout⟩ := hBase_strict p ⟨hpL, x, hxA, hfx⟩ x hxA hfx
      have htr := hf_base_tr p hpL x hxlt.le hxA.2 hfx
      have hz₀ : euc2ProdToEuc4 (x, 0) ∈ st.baseOpenDom :=
        hK0_sub ⟨(x, 0), ⟨hxA, rfl⟩, rfl⟩
      obtain ⟨a, b, r_dom, hrdom0, _, ha0, _, hb0, hb_cd, hb_bij, hpull⟩ :=
        v6_transverse_local_pullback_4d st.isOpen_baseOpenDom hz₀ st.contMDiffOn_baseMap
          (st.bij_fderiv_baseMap _ hz₀) hUf_open (hLens_Uf hpL) hf_cd hfx htr
          (show 0 < r_inj / 4 by positivity) (show 0 < min (r_inj / 4) 1 by positivity)
      obtain ⟨r_iso, hriso0, hriso_sub⟩ : ∃ r_iso : ℝ, 0 < r_iso ∧ r_iso ≤ r_dom ∧
          ∀ h ∈ Metric.ball (0 : Euc 2) r_iso, h ≠ 0 → b h ≠ 0 := by
        let L := fderiv ℝ b 0
        let L_inv : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective L.toLinearMap hb_bij).toContinuousLinearEquiv
        let c_L : ℝ := (‖(L_inv.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1)⁻¹
        have hcL : ∀ w : Euc 2, c_L * ‖w‖ ≤ ‖L w‖ := fun w => by
          have h1 : ‖w‖ = ‖(L_inv.symm : Euc 2 →L[ℝ] Euc 2) (L w)‖ := congrArg norm (L_inv.symm_apply_apply w).symm
          have h2 : ‖(L_inv.symm : Euc 2 →L[ℝ] Euc 2) (L w)‖ ≤ (‖(L_inv.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1) * ‖L w‖ := by
            nlinarith [(L_inv.symm : Euc 2 →L[ℝ] Euc 2).le_opNorm (L w), norm_nonneg (L w)]
          rw [← h1] at h2; dsimp only [c_L]; rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
        have ho := Metric.eventually_nhds_iff.mp
          ((Asymptotics.isLittleO_iff.mp ((hb_cd.differentiableAt (by simp)).hasFDerivAt.isLittleO))
            (show 0 < c_L / 2 by positivity))
        obtain ⟨r_o, hro0, hro⟩ := ho
        refine ⟨min r_dom r_o, lt_min hrdom0 hro0, min_le_left _ _, fun h hh hne hbz => ?_⟩
        have h1 := hro (by simpa [dist_zero_right] using lt_of_lt_of_le (mem_ball_zero_iff.mp hh) (min_le_right _ _))
        rw [hb0, hbz, sub_zero, zero_sub, norm_neg, sub_zero] at h1
        change ‖L h‖ ≤ c_L / 2 * ‖h‖ at h1
        have h2 := hcL h
        have hn : 0 < ‖h‖ := norm_pos_iff.mpr hne
        nlinarith [show 0 < c_L by positivity]
      refine ⟨r_iso, hriso0, fun q ⟨hqB, hqS⟩ => ?_⟩
      by_contra hqp
      let h := q - p
      have hh_mem : h ∈ Metric.ball (0 : Euc 2) r_iso := by
        rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]; exact hqB
      have hh_ne : h ≠ 0 := sub_ne_zero.mpr hqp
      have hh_dom : h ∈ Metric.ball (0 : Euc 2) r_dom :=
        Metric.ball_subset_ball hriso_sub.1 hh_mem
      obtain ⟨_, _, ha_in, hb_le, hfq⟩ := hpull h hh_dom
      rw [show p + h = q by simp [h]] at hfq
      rcases hqS with ⟨_, x', hx'A, hfq'⟩
      have hz_th : euc2ProdToEuc4 (a h, b h) ∈ Metric.thickening r_inj K_ret := by
        refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (x, 0), ⟨(x, 0), ⟨hxA, mem_closedBall_self zero_le_one⟩, rfl⟩, ?_⟩
        have hsub : euc2ProdToEuc4 (a h, b h) - euc2ProdToEuc4 (x, 0) = euc2ProdToEuc4 (a h - x, b h) := by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        rw [dist_eq_norm, hsub]
        have h1 : ‖a h - x‖ < r_inj / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using ha_in
        have h2 : ‖b h‖ ≤ r_inj / 4 := hb_le.trans (min_le_left _ _)
        have hsq := s24c_euc2Prod_dist_le (a h - x) (b h) 0 0
        have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = (0 : Euc4) := by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        rw [h00, dist_zero_right, dist_zero_right, dist_zero_right] at hsq
        linarith
      have hEq_z := hrinj hz_th
        (Metric.self_subset_thickening hrinj0 K_ret ⟨(x', 0), ⟨hx'A, mem_closedBall_self zero_le_one⟩, rfl⟩)
        (hfq.symm.trans hfq')
      have hbz : b h = 0 := by
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).2) hEq_z
      exact hriso_sub.2 h hh_mem hh_ne hbz
    choose ρ hρ0 hρ_iso using fun p : S_base => hIso p.1 p.2
    obtain ⟨s, hs⟩ := hSbase_cpt.elim_finite_subcover (fun p : S_base => Metric.ball p.1 (ρ p))
      (fun _ => Metric.isOpen_ball) (fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hρ0 ⟨p, hp⟩)⟩)
    refine (s.image Subtype.val).finite_toSet.subset fun p hp => ?_
    obtain ⟨q, hqs, hpq⟩ := Set.mem_iUnion₂.mp (hs hp)
    have hpeq : p = q.1 := Set.mem_singleton_iff.mp (hρ_iso q ⟨hpq, hp⟩)
    rw [hpeq]; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hqs)
  -- 2. Torus hit strict interiority & finiteness for each `j₂`:
  have hTor_all : ∀ j₂, (S_tor j₂).Finite ∧ S_tor j₂ ⊆ parabLensInt2D ∧
      ∀ p ∈ S_tor j₂, ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
        f p = st.torusMap j₂ (torusThickMap θ.1 φ.1 0) →
        1 / 16 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
    intro j₂
    have hTor_strict : ∀ p ∈ S_tor j₂, ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
        f p = st.torusMap j₂ (torusThickMap θ.1 φ.1 0) →
        1 / 16 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
      intro p hpS θ φ hq hfp
      refine lt_of_le_of_ne hq fun heq => ?_
      let q_b : torusPuncturedBdry := ⟨(θ, φ), heq.symm⟩
      let e_s : BoundaryS1 := (st.seamParam j₂).symm q_b
      let pat : attachingRegion := ⟨(boundaryS1ToD2 e_s, ⟨0, mem_closedBall_self zero_le_one⟩), e_s.2⟩
      have hgl := st.seam_glue j₂ pat
      have hsp : st.seamParam j₂ ⟨pat.1.1.1, pat.2⟩ = q_b := by
        have h1 : (⟨pat.1.1.1, pat.2⟩ : BoundaryS1) = e_s := Subtype.ext rfl
        rw [h1]; exact (st.seamParam j₂).apply_symm_apply q_b
      rw [hsp] at hgl
      have hbase_eq : st.baseMap (euc2ProdToEuc4
          (punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • e_s.1, 0)) =
          st.torusMap j₂ (torusThickMap θ.1 φ.1 0) := hgl
      have hu_eq : ‖(punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • e_s.1) -
          punctureCenter st.toThickened.genus j₂‖ = punctureRadius st.toThickened.genus := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (punctureRadius_pos st.genus_pos).le,
          norm_eq_one_of_boundaryS1, mul_one]
      obtain ⟨s, hs, hse⟩ := v6_mem_range_stageSeamCurve st j₂ hu_eq
      exact hf_noSeam j₂ p hpS.1 s hs (hfp.trans (hbase_eq.symm.trans hse))
    have hStor_int : S_tor j₂ ⊆ parabLensInt2D := fun p ⟨hpL, θ, φ, hq, hfp⟩ =>
      hInt_of_not_bdry hpL fun hbd => Set.disjoint_left.mp hf_bdry_miss ⟨p, hbd, rfl⟩ (by
        rw [st.thickening_eq]; right
        exact Set.mem_iUnion.mpr ⟨j₂, torusThickMap θ.1 φ.1 0,
          ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, Set.mem_univ _⟩, rfl⟩, hfp.symm⟩)
    have hStor_fin : (S_tor j₂).Finite := by
      have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
      let mk0 : BoundaryS1 × BoundaryS1 → Euc4 := fun q => torusThickMap q.1.1 q.2.1 0
      have hmk0_c : Continuous mk0 := s32c_torusThickMap_continuous.comp
        (((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).prodMk
          continuous_const)
      have hK0_cpt : IsCompact (mk0 '' torusPunctured2D) := v0_isCompact_torusPunctured2D.image hmk0_c
      have hK0_sub : mk0 '' torusPunctured2D ⊆ st.torusOpenDom j₂ := by
        rintro _ ⟨q, hq, rfl⟩
        exact st.torus_subset_dom j₂ ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, Set.mem_univ _⟩, rfl⟩
      have hCore_cl : IsClosed (st.torusMap j₂ '' (mk0 '' torusPunctured2D)) :=
        (hK0_cpt.image_of_continuousOn ((st.contMDiffOn_torusMap j₂).continuousOn.mono hK0_sub)).isClosed
      have hEq : S_tor j₂ = parabLens2D ∩ f ⁻¹' (st.torusMap j₂ '' (mk0 '' torusPunctured2D)) := by
        ext p; simp only [S_tor, mem_inter_iff, mem_preimage, mem_image, Prod.exists]
        constructor
        · rintro ⟨hp, θ, φ, hq, hfp⟩; exact ⟨hp, mk0 (θ, φ), ⟨θ, φ, hq, rfl⟩, hfp.symm⟩
        · rintro ⟨hp, _, ⟨θ, φ, hq, rfl⟩, hfp⟩; exact ⟨hp, θ, φ, hq, hfp.symm⟩
      have hStor_cpt : IsCompact (S_tor j₂) :=
        isCompact_parabLens2D.of_isClosed_subset
          (hEq ▸ hf_cont.preimage_isClosed_of_isClosed isCompact_parabLens2D.isClosed hCore_cl)
          fun _ h => h.1
      obtain ⟨r_inj, hrinj0, _, hrinj⟩ := r2b_injOn_open_nhds_of_compact (st.isOpen_torusOpenDom j₂)
        s32c_isCompact_modelPuncturedTorus4D (st.torus_subset_dom j₂)
        (st.contMDiffOn_torusMap j₂) (st.bij_fderiv_torusMap j₂) (st.injOn_torus j₂)
      have hIso : ∀ p ∈ S_tor j₂, ∃ ρ > 0, Metric.ball p ρ ∩ S_tor j₂ ⊆ {p} := by
        intro p hpS
        rcases hpS with ⟨hpL, θ₀, φ₀, hq₀, hfp⟩
        have h0_mem : torusThickMap θ₀.1 φ₀.1 0 ∈ st.torusOpenDom j₂ :=
          hK0_sub ⟨(θ₀, φ₀), hq₀, rfl⟩
        have htr := hf_tor_tr j₂ p hpL θ₀ φ₀ hq₀ hfp
        -- Choose `δ_u, r_norm` so `torusThickMap (rot u₀ θ₀) (rot u₁ φ₀) v ∈ thickening r_inj modelPuncturedTorus4D`:
        have hloc_th : ∀ᶠ z : Euc 2 × Euc 2 in 𝓝 ((0 : Euc 2), (0 : Euc 2)),
            r2bTorusLocalMap θ₀ φ₀ (euc2ProdToEuc4 z) ∈ Metric.thickening r_inj modelPuncturedTorus4D := by
          have hc : Continuous (fun z : Euc 2 × Euc 2 => r2bTorusLocalMap θ₀ φ₀ (euc2ProdToEuc4 z)) :=
            (contDiff_r2bTorusLocalMap θ₀ φ₀).continuous.comp euc2ProdToEuc4CLM.continuous
          refine hc.continuousAt.preimage_mem_nhds ?_
          rw [r2bTorusLocalMap_zero_left]
          exact Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hrinj0 _
            ⟨((θ₀, φ₀), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq₀, Set.mem_univ _⟩, rfl⟩)
        obtain ⟨δ_th, hδth0, hδth⟩ := Metric.eventually_nhds_iff.mp hloc_th
        obtain ⟨a, b, r_dom, hrdom0, _, ha0, _, hb0, hb_cd, hb_bij, hpull⟩ :=
          v6_torus_transverse_local_pullback_4d (st.isOpen_torusOpenDom j₂) (st.contMDiffOn_torusMap j₂)
            (st.bij_fderiv_torusMap j₂) h0_mem hUf_open (hLens_Uf hpL) hf_cd hfp htr
            (show 0 < min (δ_th / 2) (1 / 2) by positivity) (show 0 < min (δ_th / 2) (1 / 2) by positivity)
        obtain ⟨r_iso, hriso0, hriso_sub⟩ : ∃ r_iso : ℝ, 0 < r_iso ∧ r_iso ≤ r_dom ∧
            ∀ h ∈ Metric.ball (0 : Euc 2) r_iso, h ≠ 0 → b h ≠ 0 := by
          let L := fderiv ℝ b 0
          let L_inv : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective L.toLinearMap hb_bij).toContinuousLinearEquiv
          let c_L : ℝ := (‖(L_inv.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1)⁻¹
          have hcL : ∀ w : Euc 2, c_L * ‖w‖ ≤ ‖L w‖ := fun w => by
            have h1 : ‖w‖ = ‖(L_inv.symm : Euc 2 →L[ℝ] Euc 2) (L w)‖ := congrArg norm (L_inv.symm_apply_apply w).symm
            have h2 : ‖(L_inv.symm : Euc 2 →L[ℝ] Euc 2) (L w)‖ ≤ (‖(L_inv.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1) * ‖L w‖ := by
              nlinarith [(L_inv.symm : Euc 2 →L[ℝ] Euc 2).le_opNorm (L w), norm_nonneg (L w)]
            rw [← h1] at h2; dsimp only [c_L]; rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
          obtain ⟨r_o, hro0, hro⟩ := Metric.eventually_nhds_iff.mp
            ((Asymptotics.isLittleO_iff.mp ((hb_cd.differentiableAt (by simp)).hasFDerivAt.isLittleO))
              (show 0 < c_L / 2 by positivity))
          refine ⟨min r_dom r_o, lt_min hrdom0 hro0, min_le_left _ _, fun h hh hne hbz => ?_⟩
          have h1 := hro (by simpa [dist_zero_right] using lt_of_lt_of_le (mem_ball_zero_iff.mp hh) (min_le_right _ _))
          rw [hb0, hbz, sub_zero, zero_sub, norm_neg, sub_zero] at h1
          change ‖L h‖ ≤ c_L / 2 * ‖h‖ at h1
          have h2 := hcL h
          have hn : 0 < ‖h‖ := norm_pos_iff.mpr hne
          nlinarith [show 0 < c_L by positivity]
        refine ⟨r_iso, hriso0, fun q ⟨hqB, hqS⟩ => ?_⟩
        by_contra hqp
        let h := q - p
        have hh_mem : h ∈ Metric.ball (0 : Euc 2) r_iso := by
          rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]; exact hqB
        have hh_ne : h ≠ 0 := sub_ne_zero.mpr hqp
        have hh_dom : h ∈ Metric.ball (0 : Euc 2) r_dom := Metric.ball_subset_ball hriso_sub.1 hh_mem
        obtain ⟨_, ha_in, hb_le, hfq⟩ := hpull h hh_dom
        rw [show p + h = q by simp [h]] at hfq
        rcases hqS with ⟨_, θ', φ', hq', hfq'⟩
        have hz_th : torusThickMap (s32cRotS1 (a h 0) θ₀).1 (s32cRotS1 (a h 1) φ₀).1 (b h) ∈
            Metric.thickening r_inj modelPuncturedTorus4D := by
          have hdist : dist (a h, b h) ((0 : Euc 2), (0 : Euc 2)) < δ_th := by
            rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
            exact max_lt
              (lt_of_lt_of_le (mem_ball_zero_iff.mp ha_in) ((min_le_left _ _).trans (by linarith)))
              (lt_of_le_of_lt (hb_le.trans (min_le_left _ _)) (by linarith))
          have hm := hδth hdist
          simpa [r2bTorusLocalMap, euc4ToEuc2Prod_euc2ProdToEuc4, s32cRotS1] using hm
        have hEq_z := hrinj hz_th
          (Metric.self_subset_thickening hrinj0 _ ⟨((θ', φ'), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq', Set.mem_univ _⟩, rfl⟩)
          (hfq.symm.trans hfq')
        have hb_half : ‖b h‖ ≤ 1 / 2 := hb_le.trans (min_le_right _ _)
        have hU1 := (r2bTorusUnpack_torusThickMap (θ := s32cRotS1 (a h 0) θ₀) (φ := s32cRotS1 (a h 1) φ₀)
          (v := b h)
          (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le (b h) 0).trans hb_half); linarith)
          (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le (b h) 1).trans hb_half); linarith)).2.1
        have hU2 := (r2bTorusUnpack_torusThickMap (θ := θ') (φ := φ') (v := 0) (by simp) (by simp)).2.1
        have hbz : b h = 0 := by have := congrArg r2bTorusUnpackV hEq_z; rwa [hU1, hU2] at this
        exact hriso_sub.2 h hh_mem hh_ne hbz
      choose ρ hρ0 hρ_iso using fun p : S_tor j₂ => hIso p.1 p.2
      obtain ⟨s, hs⟩ := hStor_cpt.elim_finite_subcover (fun p : S_tor j₂ => Metric.ball p.1 (ρ p))
        (fun _ => Metric.isOpen_ball) (fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hρ0 ⟨p, hp⟩)⟩)
      refine (s.image Subtype.val).finite_toSet.subset fun p hp => ?_
      obtain ⟨q, hqs, hpq⟩ := Set.mem_iUnion₂.mp (hs hp)
      have hpeq : p = q.1 := Set.mem_singleton_iff.mp (hρ_iso q ⟨hpq, hp⟩)
      rw [hpeq]; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hqs)
    exact ⟨hStor_fin, hStor_int, hTor_strict⟩
  -- 3. Disjointness between `S_base` and `S_tor j₂`, and pairwise between `S_tor j₁` and `S_tor j₂`:
  have hBase_disj_tor : ∀ j₂, Disjoint S_base (S_tor j₂) := fun j₂ => by
    rw [Set.disjoint_left]; rintro p hpB hpT
    rcases hpB with ⟨hpL, x, hxA, hfx⟩
    rcases hpT with ⟨_, θ, φ, hq, hft⟩
    have hmem_inter : f p ∈ (st.baseMap '' (handleToEuc4 '' puncturedDiscBase st.toThickened.genus st.genus_pos)) ∩
        (st.torusMap j₂ '' modelPuncturedTorus4D) := by
      let p_h : StandardHandle := (⟨x, mem_closedBall_zero_iff.mpr hxA.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      exact ⟨⟨handleToEuc4 p_h, ⟨p_h, hxA.2, rfl⟩, hfx.symm⟩,
       ⟨torusThickMap θ.1 φ.1 0, ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, Set.mem_univ _⟩, rfl⟩, hft.symm⟩⟩
    rw [st.base_inter_torus j₂] at hmem_inter
    rcases hmem_inter with ⟨_, ⟨q_s, hqs, rfl⟩, hqs_eq⟩
    have hEq_z := st.injOn_base
      (⟨(⟨x, mem_closedBall_zero_iff.mpr hxA.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩), hxA.2, rfl⟩ :
        euc2ProdToEuc4 (x, 0) ∈ handleToEuc4 '' puncturedDiscBase st.toThickened.genus st.genus_pos)
      ⟨q_s, punctureSeam_subset_puncturedDiscBase st.genus_pos j₂ hqs, rfl⟩
      (hfx.symm.trans hqs_eq.symm)
    have hx_eq : x = q_s.1.1 := by
      simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).1) hEq_z
    have hstrict := (hBase_strict p ⟨hpL, x, hxA, hfx⟩ x hxA hfx).2 j₂
    rw [hx_eq] at hstrict; linarith [show ‖q_s.1.1 - punctureCenter st.toThickened.genus j₂‖ = punctureRadius st.toThickened.genus from hqs]
  have hTor_pw : Pairwise (fun j₁ j₂ => Disjoint (S_tor j₁) (S_tor j₂)) := fun j₁ j₂ hne => by
    dsimp only; rw [Set.disjoint_left]; rintro p ⟨_, θ₁, φ₁, hq₁, hf₁⟩ ⟨_, θ₂, φ₂, hq₂, hf₂⟩
    exact Set.disjoint_left.mp (st.torus_pw_disjoint hne)
      ⟨torusThickMap θ₁.1 φ₁.1 0, ⟨((θ₁, φ₁), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq₁, Set.mem_univ _⟩, rfl⟩, hf₁.symm⟩
      ⟨torusThickMap θ₂.1 φ₂.1 0, ⟨((θ₂, φ₂), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq₂, Set.mem_univ _⟩, rfl⟩, hf₂.symm⟩
  exact ⟨hSbase_fin, hSbase_int, hBase_strict, hTor_all, hBase_disj_tor, hTor_pw⟩

end Stage2GBHelpers

#print axioms v6_collar_MB_isolation_4d
#print axioms v6_collar_MB_int_clear
#print axioms v6_wCore_outer_noMB
#print axioms v6_transverse_local_pullback_4d
#print axioms v6_torus_transverse_local_pullback_4d
#print axioms v6_stage_rim_and_covers_4d
#print axioms v6_stage_trim_base_collar_4d
#print axioms v6_stage_trim_torus_collar_4d
#print axioms v6_stage_core_hits_finite_4d

end Poincare4DModern.Core
