import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_05_Stage1AndStage2TubedPushDown4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module 06A0: Trimmed Torus Push-Down & Universal Seam Clearance
(`BKKPR15_16Stage4_SwarmP1AF3_S32C_06A0_TrimTorusAndSeamStrip4D`)

Provides the three chart-level seam & torus primitives shared by BOTH Stage-1 and Stage-2
unconditional push-downs:

1. **`s32c_trimmed_torus_transverse_pushdown_cap`**:
   Trimmed-box upgrade of `S32C_04.s32c_single_torus_transverse_pushdown_cap` requiring
   `hNtrim_avoid`, `hNtrim_shell`, and `hf_bdry_miss` ONLY on the seam-separated collar
   `N_trim = {Q ≥ 1/16 + η_Q/2} × closedBall (1 + 2ε)`.
2. **`s32c_seam_local_QF_NF_derivs`**:
   Factored first-order differential lemma at any seam point `(u_s, w₀)` ↔ `(θ_s, φ_s, w₀)`:
   `D_v Q_F = 0`, `D_v N_F(v) = 2⟪w₀, v⟫`, `D_{z_s^⊥} Q_F = 0`, and `D_{z_s} Q_F < 0`!
3. **`s32c_seam_radial_strip_avoids_torus`** & **`s32c_torus_normal_shell_avoids_base`**:
   Dual `HasStrictFDerivAt` seam-clearance theorems:
   - pushing outward radially from the seam `(u_s + t • z_s, (1 + ε) • w)` stays off `G '' modelPuncturedTorus4D`,
   - pushing normally off the punctured torus `(θ, φ, (1 + ε) • w)` stays off `F '' (A_closed × ClosedD2)`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff InnerProductSpace
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop

namespace Poincare4DModern.Core

/-! ## Section 1: Trimmed-Box Single-Torus Transverse Push-Down -/

section TrimmedTorusPushDown

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 800000 in
omit [SecondCountableTopology M] in
/-- **Trimmed-Box Single-Torus Transverse Push-Down & Meridian Cap (`s32c_trimmed_torus_transverse_pushdown_cap`)**. -/
theorem s32c_trimmed_torus_transverse_pushdown_cap
    {G : Euc4 → M} {UG : Set Euc4}
    (hUG_open : IsOpen UG)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    {η_Q ε : ℝ} (hηQ0 : 0 < η_Q) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hFull_sub : (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ UG)
    (hFull_inj : Set.InjOn G ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))))
    {f : Euc 2 → M} {U_f : Set (Euc 2)}
    (hUf_open : IsOpen U_f) (hLens_Uf : parabLens2D ⊆ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_f)
    {K_avoid U_shell : Set M}
    (hf_avoid : Disjoint (f '' parabLens2D) K_avoid)
    (hf_shell : f '' parabLens2D ⊆ U_shell)
    (hNtrim_avoid : Disjoint (G '' ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
          Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))) K_avoid)
    (hNtrim_shell : G '' ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
          Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆ U_shell)
    (hf_bdry_miss : Disjoint (f '' parabLensBdry2D)
      (G '' ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
          Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))))
    (hNoSeam : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : ClosedD2,
      (θ, φ) ∈ torusPunctured2D →
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 < 1 / 16 + η_Q →
      f p ≠ G (torusThickMap θ.1 φ.1 v.1))
    (hHit_strictQ : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1,
      (θ, φ) ∈ torusPunctured2D → f p = G (torusThickMap θ.1 φ.1 0) →
      1 / 16 + η_Q < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2)
    (hHit_tr : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1,
      (θ, φ) ∈ torusPunctured2D → f p = G (torusThickMap θ.1 φ.1 0) →
      IsManifoldTransverseAt 4
        (fun u : Euc 2 => G (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, 0)))) f 0 p)
    (hCap : ∀ θ φ : BoundaryS1,
      1 / 16 + η_Q < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      ∃ D_mer : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_mer (boundaryS1ToD2 z) = G (torusThickMap θ.1 φ.1 ((1 + ε) • z.1))) ∧
        Disjoint (Set.range D_mer) (K_avoid ∪ G '' modelPuncturedTorus4D) ∧
        Set.range D_mer ⊆ U_shell) :
    let N_trim : Set Euc4 :=
      (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
          Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = f p) ∧
      Disjoint (f' '' parabLens2D) (K_avoid ∪ G '' modelPuncturedTorus4D) ∧
      f' '' parabLens2D ⊆ U_shell ∧
      ∃ (N : ℕ) (D_cap : Fin N → C(ClosedD2, M)),
        (∀ a : Fin N, Disjoint (Set.range (D_cap a)) (K_avoid ∪ G '' modelPuncturedTorus4D) ∧
          Set.range (D_cap a) ⊆ U_shell) ∧
        f' '' parabLens2D ⊆ f '' parabLens2D ∪ G '' N_trim ∪ ⋃ a : Fin N, Set.range (D_cap a) := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_cont : Continuous mkT :=
    s32c_torusThickMap_continuous.comp
      ((((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  let N_full : Set Euc4 := mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  let N_trim : Set Euc4 :=
    mkT '' ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
      Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  have hmem_Nfull : ∀ (θ φ : BoundaryS1), (θ, φ) ∈ torusPunctured2D → ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε →
      torusThickMap θ.1 φ.1 v ∈ N_full := fun θ φ hq v hv =>
    ⟨((θ, φ), v), ⟨hq, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩
  have hmem_Ntrim : ∀ (θ φ : BoundaryS1),
      1 / 16 + η_Q / 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε → torusThickMap θ.1 φ.1 v ∈ N_trim := fun θ φ hq v hv =>
    ⟨((θ, φ), v), ⟨hq, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩
  have hT_unpack_norm : ∀ (θ φ : BoundaryS1) (v : Euc 2), ‖v‖ ≤ 1 + 2 * ε →
      r2bTorusUnpackV (torusThickMap θ.1 φ.1 v) = v := fun θ φ v hv => by
    have h0 : |v 0| ≤ 1 + 2 * ε := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v (0 : Fin 2)).trans hv
    have h1 : |v 1| ≤ 1 + 2 * ε := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v (1 : Fin 2)).trans hv
    exact (r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
      (by linarith [(abs_le.mp h0).1]) (by linarith [(abs_le.mp h1).1])).2.1
  have hLocChart : ∀ (θ φ : BoundaryS1),
      1 / 16 + η_Q < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      let V_ang : Set (Euc 2) := {u : Euc 2 | 1 / 16 + η_Q <
        ‖(s32cRotS1 (u 0) θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(s32cRotS1 (u 1) φ : Euc 2) - torusBaseE0‖ ^ 2}
      let U_loc : Set Euc4 := (r2bTorusLocalMap θ φ) ⁻¹' UG
      IsOpen V_ang ∧ (0 : Euc 2) ∈ V_ang ∧ IsOpen U_loc ∧ euc2ProdToEuc4 ((0 : Euc 2), 0) ∈ U_loc ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (G ∘ r2bTorusLocalMap θ φ) U_loc ∧
      Function.Bijective (fderiv ℝ (chartAt Euc4 (G (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (0, 0)))) ∘
        (G ∘ r2bTorusLocalMap θ φ)) (euc2ProdToEuc4 (0, 0))) ∧
      (∀ u ∈ V_ang, ∀ v : Euc 2, ‖v‖ ≤ 1 →
        (s32cRotS1 (u 0) θ, s32cRotS1 (u 1) φ) ∈ torusPunctured2D ∧
        r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, v)) = torusThickMap (s32cRotS1 (u 0) θ).1 (s32cRotS1 (u 1) φ).1 v ∧
        euc2ProdToEuc4 (u, v) ∈ U_loc) := by
    intro θ φ hQ
    let V_ang : Set (Euc 2) := {u : Euc 2 | 1 / 16 + η_Q <
      ‖(s32cRotS1 (u 0) θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(s32cRotS1 (u 1) φ : Euc 2) - torusBaseE0‖ ^ 2}
    let U_loc : Set Euc4 := (r2bTorusLocalMap θ φ) ⁻¹' UG
    have hV_open : IsOpen V_ang :=
      isOpen_lt continuous_const
        (((((continuous_subtype_val.comp ((s32cRotS1_continuous θ).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)).sub continuous_const).norm).pow 2).add
          ((((continuous_subtype_val.comp ((s32cRotS1_continuous φ).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).sub continuous_const).norm).pow 2))
    have h0_V : (0 : Euc 2) ∈ V_ang := by
      simpa [V_ang, s32cRotS1, rotAngle2D_zero] using hQ
    have hUloc_open : IsOpen U_loc := hUG_open.preimage (contDiff_r2bTorusLocalMap θ φ).continuous
    have h0_UG : r2bTorusLocalMap θ φ (euc2ProdToEuc4 (0, 0)) ∈ UG := by
      rw [r2bTorusLocalMap_zero_left]
      exact hFull_sub (hmem_Nfull θ φ (by show (1 / 16 : ℝ) ≤ _; linarith) 0 (by simp; linarith))
    have hcd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (G ∘ r2bTorusLocalMap θ φ) U_loc :=
      hG_cd.comp (contDiff_r2bTorusLocalMap θ φ).contMDiff.contMDiffOn (fun _ hz => hz)
    have hbij : Function.Bijective (fderiv ℝ (chartAt Euc4 (G (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (0, 0)))) ∘
        (G ∘ r2bTorusLocalMap θ φ)) (euc2ProdToEuc4 (0, 0))) := by
      have hz0_eq : euc2ProdToEuc4 ((0 : Euc 2), 0) = (0 : Euc4) := by
        ext i; fin_cases i <;> rfl
      rw [hz0_eq]
      set e := chartAt Euc4 (G (r2bTorusLocalMap θ φ 0))
      have heG_diff : DifferentiableAt ℝ (e ∘ G) (r2bTorusLocalMap θ φ 0) := by
        have h0' : r2bTorusLocalMap θ φ 0 ∈ UG := by rwa [← hz0_eq]
        have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
          contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
        exact (contMDiffAt_iff_contDiffAt.mp ((he_on.contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ (hG_cd.contMDiffAt (hUG_open.mem_nhds h0')))).differentiableAt (by simp)
      have hloc_diff : DifferentiableAt ℝ (r2bTorusLocalMap θ φ) 0 :=
        (contDiff_r2bTorusLocalMap θ φ).differentiable (by simp) 0
      have hcomp_eq : fderiv ℝ (e ∘ (G ∘ r2bTorusLocalMap θ φ)) 0 =
          (fderiv ℝ (e ∘ G) (r2bTorusLocalMap θ φ 0)).comp (fderiv ℝ (r2bTorusLocalMap θ φ) 0) :=
        fderiv_comp (0 : Euc4) heG_diff hloc_diff
      rw [hcomp_eq]
      exact (hG_bij _ (by rwa [← hz0_eq])).comp (r2bTorusLocalMap_bij_fderiv_zero θ φ)
    refine ⟨hV_open, h0_V, hUloc_open, h0_UG, hcd, hbij, fun u hu v hv => ?_⟩
    have hq_mem : (s32cRotS1 (u 0) θ, s32cRotS1 (u 1) φ) ∈ torusPunctured2D := by
      show (1 / 16 : ℝ) ≤ _; linarith [show 1 / 16 + η_Q < _ from hu]
    have hEq : r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, v)) =
        torusThickMap (s32cRotS1 (u 0) θ).1 (s32cRotS1 (u 1) φ).1 v := by
      unfold r2bTorusLocalMap s32cRotS1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨hq_mem, hEq, ?_⟩
    change r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, v)) ∈ UG
    rw [hEq]
    exact hFull_sub (hmem_Nfull _ _ hq_mem v (by linarith))
  have hf_cont : ContinuousOn f parabLens2D := hf_cd.continuousOn.mono hLens_Uf
  let S_hit : Set (Euc 2) :=
    {p ∈ parabLens2D | ∃ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D ∧ f p = G (torusThickMap θ.1 φ.1 0)}
  have hShit_int : S_hit ⊆ parabLensInt2D := by
    intro p ⟨hpL, θ, φ, hq, hfp⟩
    by_cases hbd : p ∈ parabLensBdry2D
    · exfalso
      have hQ := hHit_strictQ p hpL θ φ hq hfp
      exact Set.disjoint_left.mp hf_bdry_miss ⟨p, hbd, rfl⟩
        ⟨torusThickMap θ.1 φ.1 0, hmem_Ntrim θ φ (by linarith) 0 (by simp; linarith), hfp.symm⟩
    · refine ⟨lt_of_le_of_ne hpL.1 ?_, lt_of_le_of_ne hpL.2.1 ?_, lt_of_le_of_ne hpL.2.2 ?_⟩
      · intro habs
        have hsq : p 0 ^ 2 = 1 := by have := congrArg (· ^ 2) habs; simpa [sq_abs] using this
        exact hbd ⟨hpL.1, Or.inl (by linarith [hpL.2.1, hpL.2.2])⟩
      · intro hlow; exact hbd ⟨hpL.1, Or.inl hlow.symm⟩
      · intro hhi; exact hbd ⟨hpL.1, Or.inr hhi⟩
  have hShit_cl : IsClosed S_hit := by
    have hQ_cpt : IsCompact torusPunctured2D :=
      (isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))).isCompact
    have hT0_cpt : IsCompact (mkT '' (torusPunctured2D ×ˢ ({(0 : Euc 2)} : Set (Euc 2)))) :=
      (hQ_cpt.prod isCompact_singleton).image hmkT_cont
    have hT0_sub : mkT '' (torusPunctured2D ×ˢ ({(0 : Euc 2)} : Set (Euc 2))) ⊆ N_full := by
      rintro _ ⟨⟨q, v⟩, ⟨hq, rfl⟩, rfl⟩; exact hmem_Nfull q.1 q.2 hq 0 (by simp; linarith)
    have hCore_cl : IsClosed (G '' (mkT '' (torusPunctured2D ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))) :=
      (hT0_cpt.image_of_continuousOn (hG_cd.continuousOn.mono (hT0_sub.trans hFull_sub))).isClosed
    have hEq : S_hit = parabLens2D ∩ f ⁻¹' (G '' (mkT '' (torusPunctured2D ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))) := by
      ext p; simp only [S_hit, mem_inter_iff, mem_preimage, mem_image, mem_prod, mem_singleton_iff]
      constructor
      · rintro ⟨hp, θ, φ, hq, hfp⟩
        exact ⟨hp, torusThickMap θ.1 φ.1 0, ⟨((θ, φ), 0), ⟨hq, rfl⟩, rfl⟩, hfp.symm⟩
      · rintro ⟨hp, _, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, rfl⟩, rfl⟩, hfp⟩
        exact ⟨hp, θ, φ, hq, hfp.symm⟩
    rw [hEq]
    exact hf_cont.preimage_isClosed_of_isClosed isCompact_parabLens2D.isClosed hCore_cl
  have hShit_cpt : IsCompact S_hit := isCompact_parabLens2D.of_isClosed_subset hShit_cl (fun _ h => h.1)
  have hShit_iso : ∀ p ∈ S_hit, ∃ ρ > 0, Metric.ball p ρ ∩ S_hit ⊆ {p} := by
    intro p ⟨hpL, θ, φ, hq, hfp⟩
    have hpInt : p ∈ parabLensInt2D := hShit_int ⟨hpL, θ, φ, hq, hfp⟩
    have hQ := hHit_strictQ p hpL θ φ hq hfp
    obtain ⟨hV_open, h0_V, hUloc_open, h0_loc, hloc_cd, hloc_bij, hloc_mem⟩ := hLocChart θ φ hQ
    obtain ⟨rU, hrU0, hrUsub⟩ := Metric.isOpen_iff.mp isOpen_parabLensInt2D p hpInt
    have hfp_loc : f p = (G ∘ r2bTorusLocalMap θ φ) (euc2ProdToEuc4 (0, 0)) := by
      change f p = G (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (0, 0)))
      rw [r2bTorusLocalMap_zero_left]; exact hfp
    obtain ⟨ρ, r₀, _, _, hρ0, _, _, hr₀1, _, _, _, huniq⟩ :=
      r2b_transverse_hit_to_meridian_circle hUloc_open h0_loc hloc_cd hloc_bij
        hUf_open (hLens_Uf hpL) hf_cd hfp_loc (hHit_tr p hpL θ φ hq hfp)
        hV_open h0_V (half_pos hrU0) zero_lt_one
        ((Metric.closedBall_subset_ball (half_lt_self hrU0)).trans
          (hrUsub.trans (parabLensInt2D_subset_parabLens2D.trans hLens_Uf)))
        (fun u hu v hv => (hloc_mem u hu v hv).2.2)
    refine ⟨ρ, hρ0, fun q ⟨hqB, hqS⟩ => ?_⟩
    by_contra hqp
    rcases hqS with ⟨_, θ', φ', hq', hfq⟩
    obtain ⟨u, huV, v, hv0, hv1, hfquv⟩ := huniq q (Metric.ball_subset_closedBall hqB) hqp
    obtain ⟨huq, hloc_eq, _⟩ := hloc_mem u huV v (hv1.trans hr₀1)
    have hfq_t : f q = G (torusThickMap (s32cRotS1 (u 0) θ).1 (s32cRotS1 (u 1) φ).1 v) := by
      simpa [Function.comp_apply, hloc_eq] using hfquv
    have hz_eq : torusThickMap θ'.1 φ'.1 0 = torusThickMap (s32cRotS1 (u 0) θ).1 (s32cRotS1 (u 1) φ).1 v :=
      hFull_inj (hmem_Nfull θ' φ' hq' 0 (by simp; linarith))
        (hmem_Nfull _ _ huq v (by linarith [hr₀1]))
        (hfq.symm.trans hfq_t)
    have hv_zero : (0 : Euc 2) = v := by
      have h1 := congrArg r2bTorusUnpackV hz_eq
      rw [hT_unpack_norm θ' φ' 0 (by simp; linarith),
        hT_unpack_norm _ _ v (by linarith [hr₀1])] at h1
      exact h1
    rw [← hv_zero, norm_zero] at hv0
    exact lt_irrefl 0 hv0
  have hShit_fin : S_hit.Finite := s32c_finite_of_compact_isolated hShit_cpt hShit_iso
  let e := hShit_fin.equivFin
  let N : ℕ := Nat.card S_hit
  let p_hit : Fin N → Euc 2 := fun a => (e.symm a).1
  have hp_hit_inj : Function.Injective p_hit := fun a b h => e.symm.injective (Subtype.ext h)
  have hp_hit_mem : ∀ a : Fin N, p_hit a ∈ S_hit := fun a => (e.symm a).2
  have hp_hit_int : ∀ a : Fin N, p_hit a ∈ parabLensInt2D := fun a => hShit_int (hp_hit_mem a)
  choose θ_hit φ_hit hq_hit hfp_hit using fun a : Fin N => (hp_hit_mem a).2
  have hQ_hit : ∀ a : Fin N,
      1 / 16 + η_Q < ‖(θ_hit a).1 - torusBaseE0‖ ^ 2 + ‖(φ_hit a).1 - torusBaseE0‖ ^ 2 := fun a =>
    hHit_strictQ (p_hit a) (hp_hit_mem a).1 (θ_hit a) (φ_hit a) (hq_hit a) (hfp_hit a)
  obtain ⟨r_max, hrmax0, hrmax_int, hrmax_pw⟩ :=
    s32c_exists_disjoint_radii_in_open hp_hit_inj isOpen_parabLensInt2D hp_hit_int
  have hLocal : ∀ a : Fin N,
      ∃ (ρ r₀ : ℝ) (sgn : Bool) (H : C(unitInterval × BoundaryS1, M)),
        0 < ρ ∧ ρ < r_max a ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
        (∀ z : BoundaryS1, H (0, z) = f (p_hit a + ρ • z.1)) ∧
        (∀ z : BoundaryS1,
          H (1, z) = G (torusThickMap (θ_hit a).1 (φ_hit a).1
            (r₀ • (if sgn then z else r2bReflS1 z).1))) ∧
        (∀ (t : unitInterval) (z : BoundaryS1),
          ∃ θ φ : BoundaryS1,
            1 / 16 + η_Q ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ∧
            ∃ v : Euc 2, 0 < ‖v‖ ∧ ‖v‖ ≤ r₀ ∧ H (t, z) = G (torusThickMap θ.1 φ.1 v)) := fun a => by
    obtain ⟨hV_open, h0_V, hUloc_open, h0_loc, hloc_cd, hloc_bij, hloc_mem⟩ :=
      hLocChart (θ_hit a) (φ_hit a) (hQ_hit a)
    have hfp_loc : f (p_hit a) = (G ∘ r2bTorusLocalMap (θ_hit a) (φ_hit a)) (euc2ProdToEuc4 (0, 0)) := by
      change f (p_hit a) = G (r2bTorusLocalMap (θ_hit a) (φ_hit a) (euc2ProdToEuc4 (0, 0)))
      rw [r2bTorusLocalMap_zero_left]; exact hfp_hit a
    obtain ⟨ρ, r₀, sgn, H, hρ0, hρlt, hr₀0, hr₀1, hH0, hH1, hHimg, -⟩ :=
      r2b_transverse_hit_to_meridian_circle hUloc_open h0_loc hloc_cd hloc_bij
        hUf_open (hLens_Uf (hp_hit_mem a).1) hf_cd hfp_loc
        (hHit_tr (p_hit a) (hp_hit_mem a).1 (θ_hit a) (φ_hit a) (hq_hit a) (hfp_hit a))
        hV_open h0_V (hrmax0 a) zero_lt_one
        ((hrmax_int a).trans (parabLensInt2D_subset_parabLens2D.trans hLens_Uf))
        (fun u hu v hv => (hloc_mem u hu v hv).2.2)
    refine ⟨ρ, r₀, sgn, H, hρ0, hρlt, hr₀0, hr₀1, hH0, fun z => ?_, fun t z => ?_⟩
    · rw [hH1 z]; change G (r2bTorusLocalMap (θ_hit a) (φ_hit a) (euc2ProdToEuc4 (0, _))) = _
      rw [r2bTorusLocalMap_zero_left]
    · obtain ⟨u, huV, v, hv0, hv1, hHuv⟩ := hHimg t z
      obtain ⟨_, hloc_eq, _⟩ := hloc_mem u huV v (hv1.trans hr₀1)
      refine ⟨s32cRotS1 (u 0) (θ_hit a), s32cRotS1 (u 1) (φ_hit a), (show 1 / 16 + η_Q < _ from huV).le,
        v, hv0, hv1, ?_⟩
      simpa [Function.comp_apply, hloc_eq] using hHuv
  choose ρ r₀ sgn H hρ0 hρlt hr₀0 hr₀1 hH0 hH1 hHimg using hLocal
  choose D_mer hDmer_bdry hDmer_avoid hDmer_shell using fun a : Fin N => hCap (θ_hit a) (φ_hit a) (hQ_hit a)
  let K_rem : Set (Euc 2) := parabLens2D \ ⋃ a : Fin N, Metric.ball (p_hit a) (ρ a)
  have hKrem_cpt : IsCompact K_rem :=
    isCompact_parabLens2D.of_isClosed_subset
      (isCompact_parabLens2D.isClosed.inter (isOpen_iUnion fun a => Metric.isOpen_ball).isClosed_compl)
      sdiff_subset
  let K_tot : Set M := (f '' K_rem) ∪ ⋃ a : Fin N, Set.range (H a)
  have hKtot_cl : IsClosed K_tot :=
    ((hKrem_cpt.image_of_continuousOn (hf_cont.mono sdiff_subset)).isClosed).union
      (isClosed_iUnion_of_finite fun a => (isCompact_range (H a).continuous).isClosed)
  have hT0_disj_Ktot : ∀ q ∈ torusPunctured2D, G (torusThickMap q.1.1 q.2.1 0) ∉ K_tot := by
    intro q hq hmem
    rcases hmem with ⟨p, hpKrem, hfp⟩ | hmemH
    · have hpS : p ∈ S_hit := ⟨hpKrem.1, q.1, q.2, hq, hfp⟩
      let a : Fin N := e ⟨p, hpS⟩
      have hpa : p_hit a = p := congrArg Subtype.val (e.symm_apply_apply ⟨p, hpS⟩)
      exact hpKrem.2 (Set.mem_iUnion.mpr ⟨a, hpa ▸ Metric.mem_ball_self (hρ0 a)⟩)
    · rcases Set.mem_iUnion.mp hmemH with ⟨a, ⟨⟨t, z⟩, hEq⟩⟩
      obtain ⟨θ', φ', hQ', v, hv0, hv1, hHuv⟩ := hHimg a t z
      have hq' : (θ', φ') ∈ torusPunctured2D := by show (1 / 16 : ℝ) ≤ _; linarith
      have hz_eq : torusThickMap q.1.1 q.2.1 0 = torusThickMap θ'.1 φ'.1 v :=
        hFull_inj (hmem_Nfull q.1 q.2 hq 0 (by simp; linarith))
          (hmem_Nfull θ' φ' hq' v (by linarith [hr₀1 a]))
          (hEq.symm.trans hHuv)
      have hv_zero : (0 : Euc 2) = v := by
        have h1 := congrArg r2bTorusUnpackV hz_eq
        rw [hT_unpack_norm q.1 q.2 0 (by simp; linarith),
          hT_unpack_norm θ' φ' v (by linarith [hr₀1 a])] at h1
        exact h1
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
    s32c_exists_torus_normal_clearance_radius hUG_open hG_cd.continuousOn hrcap0
      (fun q hq v hv => hFull_sub (hmem_Nfull q.1 q.2 hq v (by linarith))) hKtot_cl hT0_disj_Ktot
  have hrlo1 : r_lo < 1 := lt_of_lt_of_le hrlo_lt_cap hrcap_le1
  obtain ⟨P, hP_out, hP_push, hP_box, hP_clear⟩ :=
    r2b_torus_radial_pushout_box hUG_open hG_cd hG_bij hηQ0 hrlo0 hrlo1 hε0 hε1 hFull_sub hFull_inj
  let B_tor : Set Euc4 :=
    mkT '' ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
      {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})
  have hB_sub_Ntrim : B_tor ⊆ N_trim := by
    rintro _ ⟨⟨q, v⟩, ⟨hq, _, hv2⟩, rfl⟩
    exact hmem_Ntrim q.1 q.2 hq v hv2
  have hP_img : ∀ x : M, P x = x ∨ P x ∈ G '' N_trim := fun x => by
    by_cases hx : x ∈ G '' B_tor
    · rcases hx with ⟨z, hzB, rfl⟩
      obtain ⟨_, t, _, htzB, hEq⟩ := hP_box z hzB
      exact Or.inr ⟨_, hB_sub_Ntrim htzB, hEq.symm⟩
    · exact Or.inl (hP_out x hx)
  have hPatch_ex : ∀ a : Fin N, ∃ D_patch : C(ClosedD2, M),
      (∀ z : BoundaryS1, D_patch (boundaryS1ToD2 z) = P (f (p_hit a + ρ a • z.1))) ∧
      Disjoint (Set.range D_patch) (K_avoid ∪ G '' modelPuncturedTorus4D) ∧
      Set.range D_patch ⊆ U_shell ∧
      Set.range D_patch ⊆ G '' N_trim ∪ Set.range (D_mer a) := fun a => by
    let PH : C(unitInterval × BoundaryS1, M) := P.comp (H a)
    have hPH0 : ∀ z : BoundaryS1, PH (0, z) = (P ∘ f) (p_hit a + ρ a • z.1) := fun z => by
      change P (H a (0, z)) = P (f (p_hit a + ρ a • z.1)); rw [hH0 a z]
    have hPH1 : ∀ z : BoundaryS1, PH (1, z) =
        (G ∘ r2bTorusLocalMap (θ_hit a) (φ_hit a))
          (euc2ProdToEuc4 (0, (1 + ε) • (if sgn a then z else r2bReflS1 z).1)) := fun z => by
      change P (H a (1, z)) = G (r2bTorusLocalMap (θ_hit a) (φ_hit a) (euc2ProdToEuc4 (0, _)))
      rw [hH1 a z, r2bTorusLocalMap_zero_left]
      let w : BoundaryS1 := if sgn a then z else r2bReflS1 z
      have hwn : ‖w.1‖ = 1 := norm_eq_one_of_boundaryS1 w
      have hnv : ‖r₀ a • w.1‖ = r₀ a := by
        rw [norm_smul, Real.norm_of_nonneg (hr₀0 a).le, hwn, mul_one]
      have hrlo_le : r_lo ≤ ‖r₀ a • w.1‖ := by
        rw [hnv]; exact hrlo_lt_cap.le.trans (hrcap_le_r0 a)
      have hle1e : ‖r₀ a • w.1‖ ≤ 1 + ε := by rw [hnv]; linarith [hr₀1 a]
      rw [hP_push (θ_hit a) (φ_hit a) (hQ_hit a).le (r₀ a • w.1) hrlo_le hle1e, hnv, smul_smul,
        div_mul_cancel₀ _ (hr₀0 a).ne']
    have hDmer_loc : ∀ z : BoundaryS1, D_mer a (boundaryS1ToD2 z) =
        (G ∘ r2bTorusLocalMap (θ_hit a) (φ_hit a)) (euc2ProdToEuc4 (0, (1 + ε) • z.1)) := fun z => by
      change D_mer a (boundaryS1ToD2 z) = G (r2bTorusLocalMap (θ_hit a) (φ_hit a) (euc2ProdToEuc4 (0, _)))
      rw [r2bTorusLocalMap_zero_left]; exact hDmer_bdry a z
    obtain ⟨D_patch, hDp_bdry, hDp_sub⟩ :=
      r2b_transverse_hit_meridian_cap_glue (f := P ∘ f) PH hPH0 hPH1 (D_mer a) hDmer_loc
    have hPH_range : ∀ (t : unitInterval) (z : BoundaryS1),
        ∃ θ φ : BoundaryS1,
          1 / 16 + η_Q ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ∧
          ∃ v' : Euc 2, ‖v'‖ = 1 + ε ∧ PH (t, z) = G (torusThickMap θ.1 φ.1 v') := fun t z => by
      obtain ⟨θ, φ, hQ, v, hv0, hv1, hHuv⟩ := hHimg a t z
      have hq_mem : (θ, φ) ∈ torusPunctured2D := by show (1 / 16 : ℝ) ≤ _; linarith
      have hv_ge : r_lo ≤ ‖v‖ := by
        by_contra hlt; push Not at hlt
        exact hrlo_disj (θ, φ) hq_mem v hlt (Or.inr (Set.mem_iUnion.mpr ⟨a, ⟨(t, z), hHuv⟩⟩))
      have hv_le : ‖v‖ ≤ 1 + ε := hv1.trans ((hr₀1 a).trans (by linarith))
      refine ⟨θ, φ, hQ, ((1 + ε) / ‖v‖) • v, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hv0.le), div_mul_cancel₀ _ hv0.ne']
      · change P (H a (t, z)) = _; rw [hHuv, hP_push θ φ hQ v hv_ge hv_le]
    have hPH_sub_Ntrim : Set.range PH ⊆ G '' N_trim := by
      rintro _ ⟨⟨t, z⟩, rfl⟩
      obtain ⟨θ, φ, hQ, v', hv', hEq⟩ := hPH_range t z
      exact ⟨torusThickMap θ.1 φ.1 v', hmem_Ntrim θ φ (by linarith) v' (by linarith), hEq.symm⟩
    have hPH_disj_mod : Disjoint (Set.range PH) (G '' modelPuncturedTorus4D) := by
      rw [Set.disjoint_left]
      rintro _ ⟨⟨t, z⟩, rfl⟩ ⟨_, ⟨⟨⟨θ₂, φ₂⟩, v₂⟩, ⟨hq₂, _⟩, rfl⟩, hEq⟩
      obtain ⟨θ₁, φ₁, hQ₁, v₁, hv₁, hPH_eq⟩ := hPH_range t z
      have hq₁ : (θ₁, φ₁) ∈ torusPunctured2D := by show (1 / 16 : ℝ) ≤ _; linarith
      have hv₂_le : ‖v₂.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v₂.2
      have hz_eq : torusThickMap θ₁.1 φ₁.1 v₁ = torusThickMap θ₂.1 φ₂.1 v₂.1 :=
        hFull_inj (hmem_Nfull θ₁ φ₁ hq₁ v₁ (by linarith)) (hmem_Nfull θ₂ φ₂ hq₂ v₂.1 (by linarith))
          (hPH_eq.symm.trans hEq.symm)
      have hv_eq : v₁ = v₂.1 := by
        have h1 := congrArg r2bTorusUnpackV hz_eq
        rw [hT_unpack_norm θ₁ φ₁ v₁ (by linarith), hT_unpack_norm θ₂ φ₂ v₂.1 (by linarith)] at h1
        exact h1
      rw [hv_eq] at hv₁; linarith
    refine ⟨D_patch, hDp_bdry, ?_, ?_, ?_⟩
    · exact (Disjoint.union_left (hDmer_avoid a)
        (Disjoint.union_right (hNtrim_avoid.mono_left hPH_sub_Ntrim) hPH_disj_mod)).mono_left hDp_sub
    · exact hDp_sub.trans (Set.union_subset (hDmer_shell a) (hPH_sub_Ntrim.trans hNtrim_shell))
    · exact hDp_sub.trans (Set.union_subset Set.subset_union_right (hPH_sub_Ntrim.trans Set.subset_union_left))
  choose D_patch hDp_bdry hDp_avoid hDp_shell hDp_img using hPatch_ex
  obtain ⟨f', hf'_cont, hf'_out, hf'_bdry, hf'_sub⟩ :=
    s32c_parabLens_cut_and_cap_many (P.continuous.comp_continuousOn hf_cont)
      hρ0
      (fun a => (Metric.closedBall_subset_closedBall (hρlt a).le).trans (hrmax_int a))
      (fun a b hab => (hrmax_pw hab).mono
        (Metric.closedBall_subset_closedBall (hρlt a).le)
        (Metric.closedBall_subset_closedBall (hρlt b).le))
      D_patch hDp_bdry
  refine ⟨f', hf'_cont, ?_, ?_, ?_, N, D_mer, fun a => ⟨hDmer_avoid a, hDmer_shell a⟩, ?_⟩
  · intro p hpB
    rw [hf'_bdry p hpB]
    exact hP_out (f p) fun hmem =>
      Set.disjoint_left.mp hf_bdry_miss ⟨p, hpB, rfl⟩ (Set.image_mono hB_sub_Ntrim hmem)
  · rw [Set.disjoint_left]
    rintro y hyf' hK
    rcases hf'_sub hyf' with ⟨p, hpKrem, rfl⟩ | hmemD
    · rcases hK with hKa | hKM
      · rcases hP_img (f p) with hsame | hNt
        · dsimp only [Function.comp_apply] at hKa; rw [hsame] at hKa
          exact Set.disjoint_left.mp hf_avoid ⟨p, hpKrem.1, rfl⟩ hKa
        · exact Set.disjoint_left.mp hNtrim_avoid hNt hKa
      · refine hP_clear (f p) (fun θ φ v hcond hq hEq => ?_) hKM
        rcases hcond with hQlt | hvlt
        · exact hNoSeam p hpKrem.1 θ φ v hq hQlt hEq
        · exact hrlo_disj (θ, φ) hq v.1 hvlt (Or.inl ⟨p, hpKrem, hEq⟩)
    · rcases Set.mem_iUnion.mp hmemD with ⟨a, ha⟩
      exact Set.disjoint_left.mp (hDp_avoid a) ha hK
  · intro y hyf'
    rcases hf'_sub hyf' with ⟨p, hpKrem, rfl⟩ | hmemD
    · rcases hP_img (f p) with hsame | hNt
      · dsimp only [Function.comp_apply]; rw [hsame]; exact hf_shell ⟨p, hpKrem.1, rfl⟩
      · exact hNtrim_shell hNt
    · rcases Set.mem_iUnion.mp hmemD with ⟨a, ha⟩
      exact hDp_shell a ha
  · intro y hyf'
    rcases hf'_sub hyf' with ⟨p, hpKrem, rfl⟩ | hmemD
    · rcases hP_img (f p) with hsame | hNt
      · exact Or.inl (Or.inl ⟨p, hpKrem.1, hsame.symm⟩)
      · exact Or.inl (Or.inr hNt)
    · rcases Set.mem_iUnion.mp hmemD with ⟨a, ha⟩
      rcases hDp_img a ha with hNt | hDm
      · exact Or.inl (Or.inr hNt)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨a, hDm⟩)

end TrimmedTorusPushDown

/-! ## Section 2: Seam Local Differential Lemma & Dual Seam Clearance Theorems -/

section SeamClearance

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Smoothness of `r2bTorusQ` on the open unpack domain `r2bTorusUnpackDom`. -/
lemma s32c_contDiffOn_r2bTorusQ : ContDiffOn ℝ ∞ r2bTorusQ r2bTorusUnpackDom := by
  have hθ : ContDiffOn ℝ ∞ r2bTorusUnpackTheta r2bTorusUnpackDom :=
    ((ContDiffOn.norm ℝ (s := r2bTorusUnpackDom) euc4FstCLM.contDiff.contDiffOn fun _ hz => hz.1).inv
      fun z (hz : z ∈ r2bTorusUnpackDom) => norm_ne_zero_iff.mpr hz.1).smul
      euc4FstCLM.contDiff.contDiffOn
  have hφ : ContDiffOn ℝ ∞ r2bTorusUnpackPhi r2bTorusUnpackDom :=
    ((ContDiffOn.norm ℝ (s := r2bTorusUnpackDom) euc4SndCLM.contDiff.contDiffOn fun _ hz => hz.2).inv
      fun z (hz : z ∈ r2bTorusUnpackDom) => norm_ne_zero_iff.mpr hz.2).smul
      euc4SndCLM.contDiff.contDiffOn
  have hEq : r2bTorusQ = fun z : Euc4 =>
      inner ℝ (r2bTorusUnpackTheta z - torusBaseE0) (r2bTorusUnpackTheta z - torusBaseE0) +
      inner ℝ (r2bTorusUnpackPhi z - torusBaseE0) (r2bTorusUnpackPhi z - torusBaseE0) := by
    funext z; simp only [r2bTorusQ, real_inner_self_eq_norm_sq]
  rw [hEq]
  exact ((hθ.sub contDiffOn_const).inner ℝ (hθ.sub contDiffOn_const)).add
    ((hφ.sub contDiffOn_const).inner ℝ (hφ.sub contDiffOn_const))

/-- Smoothness of `z ↦ ‖r2bTorusUnpackV z‖^2` on `r2bTorusUnpackDom`. -/
lemma s32c_contDiffOn_r2bTorusVNormSq :
    ContDiffOn ℝ ∞ (fun z : Euc4 => ‖r2bTorusUnpackV z‖ ^ 2) r2bTorusUnpackDom := by
  have hEq : (fun z : Euc4 => ‖r2bTorusUnpackV z‖ ^ 2) = fun z =>
      inner ℝ (r2bTorusUnpackV z) (r2bTorusUnpackV z) := by
    funext z; rw [real_inner_self_eq_norm_sq]
  rw [hEq]
  exact contDiffOn_r2bTorusUnpackV.inner ℝ contDiffOn_r2bTorusUnpackV

/-- Derivative of `α ↦ rotAngle2D α u` at `0` is `(-u 1, u 0)`. -/
lemma s32c_hasDerivAt_rotAngle2D_zero (u : Euc 2) :
    HasDerivAt (fun α : ℝ => rotAngle2D α u) (WithLp.toLp 2 ![-u 1, u 0]) 0 := by
  have hpi : HasDerivAt (fun α : ℝ => fun i : Fin 2 =>
      ![Real.cos α * u 0 - Real.sin α * u 1, Real.sin α * u 0 + Real.cos α * u 1] i)
      (fun i : Fin 2 => ![-u 1, u 0] i) 0 := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · change HasDerivAt (fun α => Real.cos α * u 0 - Real.sin α * u 1) (-u 1) 0
      convert ((Real.hasDerivAt_cos 0).mul_const (u 0)).sub ((Real.hasDerivAt_sin 0).mul_const (u 1)) using 1
      simp
    · change HasDerivAt (fun α => Real.sin α * u 0 + Real.cos α * u 1) (u 0) 0
      convert ((Real.hasDerivAt_sin 0).mul_const (u 0)).add ((Real.hasDerivAt_cos 0).mul_const (u 1)) using 1
      simp
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 hpi).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun α => by ext i; fin_cases i <;> rfl)

/-- At every seam point `(θ_s, φ_s) ∈ torusPuncturedBdry` and `‖w‖ = 1`, `fderiv ℝ r2bTorusQ` is nonzero. -/
lemma s32c_fderiv_r2bTorusQ_ne_zero {θ_s φ_s w : BoundaryS1}
    (hbdry : (θ_s, φ_s) ∈ torusPuncturedBdry) :
    fderiv ℝ r2bTorusQ (torusThickMap θ_s.1 φ_s.1 w.1) ≠ 0 := by
  have hw1 : ‖w.1‖ = 1 := norm_eq_one_of_boundaryS1 w
  have hw0 : -4 < w.1 0 := by
    have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le w.1 (0 : Fin 2)).trans hw1.le); linarith
  have hw1' : -4 < w.1 1 := by
    have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le w.1 (1 : Fin 2)).trans hw1.le); linarith
  have hdom : torusThickMap θ_s.1 φ_s.1 w.1 ∈ r2bTorusUnpackDom :=
    (r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hw0 hw1').1
  have hQ_diff : DifferentiableAt ℝ r2bTorusQ (torusThickMap θ_s.1 φ_s.1 w.1) :=
    (s32c_contDiffOn_r2bTorusQ.contDiffAt (r2bTorusUnpackDom_isOpen.mem_nhds hdom)).differentiableAt (by simp)
  have hnorm_sq_unit : ∀ (u : BoundaryS1) (α : ℝ),
      ‖rotAngle2D α u.1 - torusBaseE0‖ ^ 2 = 2 - 2 * (Real.cos α * u.1 0 - Real.sin α * u.1 1) := fun u α => by
    have hu1 : ‖rotAngle2D α u.1‖ ^ 2 = 1 := by
      rw [norm_rotAngle2D, norm_eq_one_of_boundaryS1 u, one_pow]
    have he1 : ‖(torusBaseE0 : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [torusBaseE0]
    have hin : inner ℝ (rotAngle2D α u.1) torusBaseE0 = Real.cos α * u.1 0 - Real.sin α * u.1 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [rotAngle2D, torusBaseE0]
    have hns := norm_sub_sq_real (rotAngle2D α u.1) torusBaseE0
    linarith
  intro hzero
  have hd_θ : θ_s.1 1 = 0 := by
    let c : ℝ → Euc4 := fun α => torusThickMap (rotAngle2D α θ_s.1) φ_s.1 w.1
    have hc0 : c 0 = torusThickMap θ_s.1 φ_s.1 w.1 := by simp [c, rotAngle2D_zero]
    have hc_d : HasDerivAt c (euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * w.1 0) • WithLp.toLp 2 ![-θ_s.1 1, θ_s.1 0], 0)) 0 := by
      have h1 : HasDerivAt (fun α => (1 + (1 / 4 : ℝ) * w.1 0) • rotAngle2D α θ_s.1)
          ((1 + (1 / 4 : ℝ) * w.1 0) • WithLp.toLp 2 ![-θ_s.1 1, θ_s.1 0]) 0 :=
        (s32c_hasDerivAt_rotAngle2D_zero θ_s.1).const_smul (1 + (1 / 4 : ℝ) * w.1 0)
      exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 (h1.prodMk (hasDerivAt_const 0 _))
    have hcomp1 : HasDerivAt (r2bTorusQ ∘ c) 0 0 := by
      have hQ0 : HasFDerivAt r2bTorusQ (0 : Euc4 →L[ℝ] ℝ) (c 0) := by
        rw [hc0, ← hzero]; exact hQ_diff.hasFDerivAt
      simpa using hQ0.comp_hasDerivAt 0 hc_d
    have hEq_c : (r2bTorusQ ∘ c) = fun α =>
        (2 - 2 * (Real.cos α * θ_s.1 0 - Real.sin α * θ_s.1 1)) + ‖φ_s.1 - torusBaseE0‖ ^ 2 := by
      funext α
      have hU := r2bTorusUnpack_torusThickMap (θ := s32cRotS1 α θ_s) (φ := φ_s) hw0 hw1'
      change r2bTorusQ (torusThickMap (s32cRotS1 α θ_s).1 φ_s.1 w.1) = _
      unfold r2bTorusQ; rw [hU.2.2.1, hU.2.2.2]; exact congrArg (· + _) (hnorm_sq_unit θ_s α)
    have hcomp2 : HasDerivAt (r2bTorusQ ∘ c) (2 * θ_s.1 1) 0 := by
      rw [hEq_c]
      have h := ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub
        ((((Real.hasDerivAt_cos 0).mul_const (θ_s.1 0)).sub
          ((Real.hasDerivAt_sin 0).mul_const (θ_s.1 1))).const_mul (2 : ℝ))).add
        (hasDerivAt_const (0 : ℝ) (‖φ_s.1 - torusBaseE0‖ ^ 2))
      convert h using 1; simp
    linarith [hcomp1.unique hcomp2]
  have hd_φ : φ_s.1 1 = 0 := by
    let c : ℝ → Euc4 := fun α => torusThickMap θ_s.1 (rotAngle2D α φ_s.1) w.1
    have hc0 : c 0 = torusThickMap θ_s.1 φ_s.1 w.1 := by simp [c, rotAngle2D_zero]
    have hc_d : HasDerivAt c (euc2ProdToEuc4 (0, (1 + (1 / 4 : ℝ) * w.1 1) • WithLp.toLp 2 ![-φ_s.1 1, φ_s.1 0])) 0 := by
      have h1 : HasDerivAt (fun α => (1 + (1 / 4 : ℝ) * w.1 1) • rotAngle2D α φ_s.1)
          ((1 + (1 / 4 : ℝ) * w.1 1) • WithLp.toLp 2 ![-φ_s.1 1, φ_s.1 0]) 0 :=
        (s32c_hasDerivAt_rotAngle2D_zero φ_s.1).const_smul (1 + (1 / 4 : ℝ) * w.1 1)
      exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 _).prodMk h1)
    have hcomp1 : HasDerivAt (r2bTorusQ ∘ c) 0 0 := by
      have hQ0 : HasFDerivAt r2bTorusQ (0 : Euc4 →L[ℝ] ℝ) (c 0) := by
        rw [hc0, ← hzero]; exact hQ_diff.hasFDerivAt
      simpa using hQ0.comp_hasDerivAt 0 hc_d
    have hEq_c : (r2bTorusQ ∘ c) = fun α =>
        ‖θ_s.1 - torusBaseE0‖ ^ 2 + (2 - 2 * (Real.cos α * φ_s.1 0 - Real.sin α * φ_s.1 1)) := by
      funext α
      have hU := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := s32cRotS1 α φ_s) hw0 hw1'
      change r2bTorusQ (torusThickMap θ_s.1 (s32cRotS1 α φ_s).1 w.1) = _
      unfold r2bTorusQ; rw [hU.2.2.1, hU.2.2.2]; exact congrArg (_ + ·) (hnorm_sq_unit φ_s α)
    have hcomp2 : HasDerivAt (r2bTorusQ ∘ c) (2 * φ_s.1 1) 0 := by
      rw [hEq_c]
      have h := (hasDerivAt_const (0 : ℝ) (‖θ_s.1 - torusBaseE0‖ ^ 2)).add
        ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub
          ((((Real.hasDerivAt_cos 0).mul_const (φ_s.1 0)).sub
            ((Real.hasDerivAt_sin 0).mul_const (φ_s.1 1))).const_mul (2 : ℝ)))
      convert h using 1; simp
    linarith [hcomp1.unique hcomp2]
  have hθ0 : θ_s.1 0 = 1 ∨ θ_s.1 0 = -1 := by
    have h1 := congrArg (· ^ 2) (norm_eq_one_of_boundaryS1 θ_s)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simp only [Real.norm_eq_abs, sq_abs, hd_θ, one_pow] at h1
    exact sq_eq_one_iff.mp (by linarith)
  have hφ0 : φ_s.1 0 = 1 ∨ φ_s.1 0 = -1 := by
    have h1 := congrArg (· ^ 2) (norm_eq_one_of_boundaryS1 φ_s)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simp only [Real.norm_eq_abs, sq_abs, hd_φ, one_pow] at h1
    exact sq_eq_one_iff.mp (by linarith)
  have hQ_eq : ‖θ_s.1 - torusBaseE0‖ ^ 2 + ‖φ_s.1 - torusBaseE0‖ ^ 2 = 1 / 16 := hbdry
  have hθd : ‖θ_s.1 - torusBaseE0‖ ^ 2 = (θ_s.1 0 - 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusBaseE0, hd_θ]
  have hφd : ‖φ_s.1 - torusBaseE0‖ ^ 2 = (φ_s.1 0 - 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusBaseE0, hd_φ]
  rw [hθd, hφd] at hQ_eq
  rcases hθ0 with h1 | h1 <;> rcases hφ0 with h2 | h2 <;> rw [h1, h2] at hQ_eq <;> norm_num at hQ_eq

/-- Compactness of `modelPuncturedTorus4D`. -/
lemma s32c_isCompact_modelPuncturedTorus4D : IsCompact modelPuncturedTorus4D := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hQ_cpt : IsCompact torusPunctured2D :=
    (isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))).isCompact
  exact (hQ_cpt.prod isCompact_univ).image
    (s32c_torusThickMap_continuous.comp
      ((((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)))

private lemma s32c_norm_sq_euc2ProdToEuc4 (u v : Euc 2) :
    ‖euc2ProdToEuc4 (u, v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [euc2ProdToEuc4]; ring

private lemma s32c_norm_fst_le_euc2Prod (u v : Euc 2) : ‖u‖ ≤ ‖euc2ProdToEuc4 (u, v)‖ := by
  have h := s32c_norm_sq_euc2ProdToEuc4 u v
  nlinarith [norm_nonneg u, norm_nonneg v, norm_nonneg (euc2ProdToEuc4 (u, v))]

private lemma s32c_norm_snd_le_euc2Prod (u v : Euc 2) : ‖v‖ ≤ ‖euc2ProdToEuc4 (u, v)‖ := by
  have h := s32c_norm_sq_euc2ProdToEuc4 u v
  nlinarith [norm_nonneg u, norm_nonneg v, norm_nonneg (euc2ProdToEuc4 (u, v))]

private lemma s32c_norm_euc2Prod_zero_left (v : Euc 2) :
    ‖euc2ProdToEuc4 (0, v)‖ = ‖v‖ := by
  have h := s32c_norm_sq_euc2ProdToEuc4 0 v; simp only [norm_zero, zero_pow two_ne_zero, zero_add] at h
  nlinarith [norm_nonneg (euc2ProdToEuc4 (0, v)), norm_nonneg v]

private lemma s32c_norm_euc2Prod_zero_right (u : Euc 2) :
    ‖euc2ProdToEuc4 (u, 0)‖ = ‖u‖ := by
  have h := s32c_norm_sq_euc2ProdToEuc4 u 0; simp only [norm_zero, zero_pow two_ne_zero, add_zero] at h
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u, 0)), norm_nonneg u]

private lemma s32c_norm_euc2Prod_le_add (u v : Euc 2) :
    ‖euc2ProdToEuc4 (u, v)‖ ≤ ‖u‖ + ‖v‖ := by
  have h := s32c_norm_sq_euc2ProdToEuc4 u v
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u, v)), norm_nonneg u, norm_nonneg v]

set_option maxHeartbeats 800000 in
/-- **Factored Seam Local Transition & Differential Package (`s32c_seam_local_QF_NF_derivs`)**:
At ANY seam point `z_s, w₀ : BoundaryS1` (`u_s = u_c + δ_c • z_s`), constructs the local
smooth transition `τ = phG.symm ∘ e ∘ F` around `zF₀ = (u_s, w₀)` with `τ zF₀ = zG₀` and proves:
- `QF z = r2bTorusQ (τ z)` and `NF z = ‖r2bTorusUnpackV (τ z)‖^2` are `ContDiffAt ℝ ∞` at `zF₀`,
- `fderiv ℝ QF zF₀ (0, v) = 0`, `fderiv ℝ NF zF₀ (0, v) = 2⟪w₀, v⟫`,
- `fderiv ℝ QF zF₀ (z_s, 0) < 0` STRICTLY! -/
lemma s32c_seam_local_QF_NF_derivs
    {F G : Euc4 → M} {UF UG : Set Euc4}
    (hUF_open : IsOpen UF) (hUG_open : IsOpen UG)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hF_bij : ∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    (hG_dom : modelPuncturedTorus4D ⊆ UG)
    {r_G : ℝ} (hrG0 : 0 < r_G)
    (hrG_inj : Set.InjOn G (Metric.thickening r_G modelPuncturedTorus4D))
    (seamParam : BoundaryS1 ≃ₜ torusPuncturedBdry)
    {u_c : Euc 2} {δ_c : ℝ} (hδc0 : 0 < δ_c)
    (hseam_glue : ∀ (z : BoundaryS1) (v : Euc 2), ‖v‖ ≤ 1 →
      euc2ProdToEuc4 (u_c + δ_c • z.1, v) ∈ UF ∧
      F (euc2ProdToEuc4 (u_c + δ_c • z.1, v)) =
        G (torusThickMap (seamParam z).1.1.1 (seamParam z).1.2.1 v))
    (z_s w₀ : BoundaryS1) {t_max : ℝ} (htmax0 : 0 < t_max)
    (hbase_out : ∀ t : ℝ, 0 < t → t ≤ t_max → ∀ v : Euc 2, ‖v‖ < 1 →
      euc2ProdToEuc4 (u_c + (δ_c + t) • z_s.1, v) ∈ UF ∧
      F (euc2ProdToEuc4 (u_c + (δ_c + t) • z_s.1, v)) ∉ G '' modelPuncturedTorus4D) :
    let u_s : Euc 2 := u_c + δ_c • z_s.1
    let zF₀ : Euc4 := euc2ProdToEuc4 (u_s, w₀.1)
    let θ_s : BoundaryS1 := (seamParam z_s).1.1
    let φ_s : BoundaryS1 := (seamParam z_s).1.2
    let zG₀ : Euc4 := torusThickMap θ_s.1 φ_s.1 w₀.1
    let e := chartAt Euc4 (F zF₀)
    ∃ (phG : OpenPartialHomeomorph Euc4 Euc4) (U_G_good V_F : Set Euc4),
      let τ : Euc4 → Euc4 := fun z => phG.symm (e (F z))
      let QF : Euc4 → ℝ := fun z => r2bTorusQ (τ z)
      let NF : Euc4 → ℝ := fun z => ‖r2bTorusUnpackV (τ z)‖ ^ 2
      zG₀ ∈ phG.source ∧
      (∀ z ∈ phG.source, phG z = e (G z)) ∧
      IsOpen U_G_good ∧ zG₀ ∈ U_G_good ∧
      U_G_good ⊆ phG.source ∩ r2bTorusUnpackDom ∩ Metric.thickening r_G modelPuncturedTorus4D ∩ UG ∩ G ⁻¹' e.source ∧
      V_F ∈ 𝓝 zF₀ ∧
      (∀ z ∈ V_F, z ∈ UF ∧ τ z ∈ U_G_good ∧ G (τ z) = F z) ∧
      τ zF₀ = zG₀ ∧
      ContDiffAt ℝ ∞ QF zF₀ ∧ ContDiffAt ℝ ∞ NF zF₀ ∧
      (∀ v : Euc 2, fderiv ℝ QF zF₀ (euc2ProdToEuc4 (0, v)) = 0) ∧
      (∀ v : Euc 2, fderiv ℝ NF zF₀ (euc2ProdToEuc4 (0, v)) = 2 * inner ℝ w₀.1 v) ∧
      fderiv ℝ QF zF₀ (euc2ProdToEuc4 (z_s.1, 0)) < 0 := by
  let u_s : Euc 2 := u_c + δ_c • z_s.1
  let zF₀ : Euc4 := euc2ProdToEuc4 (u_s, w₀.1)
  let θ_s : BoundaryS1 := (seamParam z_s).1.1
  let φ_s : BoundaryS1 := (seamParam z_s).1.2
  have hbdry_s : (θ_s, φ_s) ∈ torusPuncturedBdry := (seamParam z_s).2
  let zG₀ : Euc4 := torusThickMap θ_s.1 φ_s.1 w₀.1
  have hw0_1 : ‖w₀.1‖ = 1 := norm_eq_one_of_boundaryS1 w₀
  have hzF₀_UF : zF₀ ∈ UF := (hseam_glue z_s w₀.1 hw0_1.le).1
  have hFG_eq : F zF₀ = G zG₀ := (hseam_glue z_s w₀.1 hw0_1.le).2
  have hzG₀_mod : zG₀ ∈ modelPuncturedTorus4D :=
    ⟨((θ_s, φ_s), ⟨w₀.1, mem_closedBall_zero_iff.mpr hw0_1.le⟩),
      ⟨show (1 / 16 : ℝ) ≤ _ from hbdry_s.ge, Set.mem_univ _⟩, rfl⟩
  have hzG₀_UG : zG₀ ∈ UG := hG_dom hzG₀_mod
  have hU0 := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s)
    (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le w₀.1 (0 : Fin 2)).trans hw0_1.le); linarith)
    (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le w₀.1 (1 : Fin 2)).trans hw0_1.le); linarith)
  have hzG₀_dom : zG₀ ∈ r2bTorusUnpackDom := hU0.1
  let e := chartAt Euc4 (F zF₀)
  have hFz_src : F zF₀ ∈ e.source := mem_chart_source Euc4 (F zF₀)
  have hGz_src : G zG₀ ∈ e.source := hFG_eq ▸ hFz_src
  have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (F zF₀))
  have hfF_cd : ContDiffAt ℝ ∞ (e ∘ F) zF₀ := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds hFz_src)).comp zF₀ (hF_cd.contMDiffAt (hUF_open.mem_nhds hzF₀_UF)))
  have hfG_cd : ContDiffAt ℝ ∞ (e ∘ G) zG₀ := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds hGz_src)).comp zG₀ (hG_cd.contMDiffAt (hUG_open.mem_nhds hzG₀_UG)))
  let LG : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ G) zG₀).toLinearMap
      (by dsimp only [e]; rw [hFG_eq]; exact hG_bij zG₀ hzG₀_UG)).toContinuousLinearEquiv
  have hLG_st : HasStrictFDerivAt (e ∘ G) (LG : Euc4 →L[ℝ] Euc4) zG₀ := by
    have : (LG : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ G) zG₀ := by ext v; rfl
    rw [this]; exact hfG_cd.hasStrictFDerivAt_fderiv (by simp)
  let phG := hfG_cd.toOpenPartialHomeomorph (e ∘ G) hLG_st.hasFDerivAt (by simp)
  have hzG_phG : zG₀ ∈ phG.source := hfG_cd.mem_toOpenPartialHomeomorph_source hLG_st.hasFDerivAt (by simp)
  have hphG_app : ∀ z ∈ phG.source, phG z = e (G z) := fun _ _ => rfl
  let τ : Euc4 → Euc4 := fun z => phG.symm (e (F z))
  have hτ0 : τ zF₀ = zG₀ := by dsimp only [τ]; rw [hFG_eq]; exact phG.left_inv hzG_phG
  have hphG_symm_cd : ContDiffAt ℝ ∞ phG.symm (e (F zF₀)) := by
    rw [hFG_eq]; exact hfG_cd.to_localInverse hLG_st.hasFDerivAt (by simp)
  have hτ_cd : ContDiffAt ℝ ∞ τ zF₀ := hphG_symm_cd.comp zF₀ hfF_cd
  -- Bijectivity of `fderiv ℝ τ zF₀` via `phG.symm ∘ (e ∘ G) = id` near `zG₀`!
  have hτ_bij : Function.Bijective (fderiv ℝ τ zF₀) := by
    have hcomp_id : (phG.symm ∘ (e ∘ G)) =ᶠ[𝓝 zG₀] id := by
      filter_upwards [phG.open_source.mem_nhds hzG_phG] with z hz
      exact phG.left_inv hz
    have hfd_id : (fderiv ℝ phG.symm (e (G zG₀))).comp (fderiv ℝ (e ∘ G) zG₀) = ContinuousLinearMap.id ℝ Euc4 := by
      have hdiff_symm : DifferentiableAt ℝ phG.symm ((e ∘ G) zG₀) := by
        change DifferentiableAt ℝ phG.symm (e (G zG₀)); rw [← hFG_eq]; exact hphG_symm_cd.differentiableAt (by simp)
      change (fderiv ℝ phG.symm ((e ∘ G) zG₀)).comp (fderiv ℝ (e ∘ G) zG₀) = _
      rw [← fderiv_comp zG₀ hdiff_symm (hfG_cd.differentiableAt (by simp)),
        hcomp_id.fderiv_eq, fderiv_id]
    have hsymm_surj : Function.Surjective (fderiv ℝ phG.symm (e (F zF₀))).toLinearMap := fun v => by
      refine ⟨fderiv ℝ (e ∘ G) zG₀ v, ?_⟩
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hfd_id
      simpa [hFG_eq] using h1
    have hsymm_bij : Function.Bijective (fderiv ℝ phG.symm (e (F zF₀))) :=
      ⟨LinearMap.injective_iff_surjective.mpr hsymm_surj, hsymm_surj⟩
    change Function.Bijective (fderiv ℝ (phG.symm ∘ (e ∘ F)) zF₀)
    rw [fderiv_comp zF₀ (hphG_symm_cd.differentiableAt (by simp)) (hfF_cd.differentiableAt (by simp))]
    exact hsymm_bij.comp (hF_bij zF₀ hzF₀_UF)
  let U_G_good : Set Euc4 :=
    (phG.source ∩ r2bTorusUnpackDom ∩ Metric.thickening r_G modelPuncturedTorus4D) ∩ (UG ∩ G ⁻¹' e.source)
  have hUGg_open : IsOpen U_G_good :=
    ((phG.open_source.inter r2bTorusUnpackDom_isOpen).inter Metric.isOpen_thickening).inter
      (hG_cd.continuousOn.isOpen_inter_preimage hUG_open e.open_source)
  have hzG₀_UGg : zG₀ ∈ U_G_good :=
    ⟨⟨⟨hzG_phG, hzG₀_dom⟩, Metric.self_subset_thickening hrG0 _ hzG₀_mod⟩, hzG₀_UG, hGz_src⟩
  let V_F : Set Euc4 := (UF ∩ F ⁻¹' e.source) ∩ ((e ∘ F) ⁻¹' phG.target) ∩ (τ ⁻¹' U_G_good)
  have hVF_nhds : V_F ∈ 𝓝 zF₀ :=
    Filter.inter_mem
      (Filter.inter_mem
        ((hF_cd.continuousOn.isOpen_inter_preimage hUF_open e.open_source).mem_nhds ⟨hzF₀_UF, hFz_src⟩)
        (hfF_cd.continuousAt.preimage_mem_nhds
          (phG.open_target.mem_nhds (by change e (F zF₀) ∈ phG.target; rw [hFG_eq]; exact phG.map_source hzG_phG))))
      (hτ_cd.continuousAt.preimage_mem_nhds (hUGg_open.mem_nhds (hτ0 ▸ hzG₀_UGg)))
  have hVF_props : ∀ z ∈ V_F, z ∈ UF ∧ τ z ∈ U_G_good ∧ G (τ z) = F z := fun z hz =>
    ⟨hz.1.1.1, hz.2, e.injOn hz.2.2.2 hz.1.1.2 (phG.right_inv hz.1.2)⟩
  let QF : Euc4 → ℝ := fun z => r2bTorusQ (τ z)
  let NF : Euc4 → ℝ := fun z => ‖r2bTorusUnpackV (τ z)‖ ^ 2
  have hQF_cd : ContDiffAt ℝ ∞ QF zF₀ :=
    (s32c_contDiffOn_r2bTorusQ.contDiffAt (r2bTorusUnpackDom_isOpen.mem_nhds (hτ0 ▸ hzG₀_dom))).comp zF₀ hτ_cd
  have hNF_cd : ContDiffAt ℝ ∞ NF zF₀ :=
    (s32c_contDiffOn_r2bTorusVNormSq.contDiffAt (r2bTorusUnpackDom_isOpen.mem_nhds (hτ0 ▸ hzG₀_dom))).comp zF₀ hτ_cd
  let LQ : Euc4 →L[ℝ] ℝ := fderiv ℝ QF zF₀
  let LN : Euc4 →L[ℝ] ℝ := fderiv ℝ NF zF₀
  -- Vertical derivatives via interior sequence `seq n = (1 - 1/(n+2)) • w₀`:
  let seq : ℕ → Euc 2 := fun n => (1 - 1 / (n + 2 : ℝ)) • w₀.1
  have hseq_lim : Tendsto seq atTop (𝓝 w₀.1) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n + 2 : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [seq] using h1.smul_const w₀.1
  have hev_VF : ∀ᶠ n in atTop, euc2ProdToEuc4 (u_s, seq n) ∈ V_F :=
    ((euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp
      hseq_lim) hVF_nhds
  have hseq_lt1 : ∀ n : ℕ, ‖seq n‖ < 1 := fun n => by
    dsimp only [seq]
    rw [norm_smul, Real.norm_of_nonneg (by have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
                                           rw [sub_nonneg, div_le_one this]; linarith [Nat.cast_nonneg (α := ℝ) n]),
      hw0_1, mul_one]; linarith [show (0 : ℝ) < 1 / (n + 2 : ℝ) by positivity]
  have hQF_vert : ∀ v : Euc 2, LQ (euc2ProdToEuc4 (0, v)) = 0 := by
    let g_v : Euc 2 → ℝ := fun x => QF (euc2ProdToEuc4 (u_s, x))
    have hgv_cd : ContDiffAt ℝ ∞ g_v w₀.1 :=
      hQF_cd.comp w₀.1 (euc2ProdToEuc4CLM.contDiff.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
    have hgv_fd : fderiv ℝ g_v w₀.1 = 0 := by
      refine tendsto_nhds_unique ((hgv_cd.fderiv_right (m := 1) (by simp)).continuousAt.tendsto.comp hseq_lim)
        (tendsto_const_nhds.congr' ?_)
      filter_upwards [hev_VF] with n hn
      have hns := hseq_lt1 n
      have hp := hVF_props _ hn
      have hT_mod : torusThickMap θ_s.1 φ_s.1 (seq n) ∈ modelPuncturedTorus4D :=
        ⟨((θ_s, φ_s), ⟨seq n, mem_closedBall_zero_iff.mpr hns.le⟩), ⟨show (1 / 16 : ℝ) ≤ _ from hbdry_s.ge, Set.mem_univ _⟩, rfl⟩
      have heq_τ := hrG_inj hp.2.1.1.2 (Metric.self_subset_thickening hrG0 _ hT_mod)
        (hp.2.2.trans (hseam_glue z_s (seq n) hns.le).2)
      have hG_nhds : (fun x => torusThickMap θ_s.1 φ_s.1 x) ⁻¹' phG.source ∈ 𝓝 (seq n) :=
        (contDiff_torusThickMap_v θ_s.1 φ_s.1).continuous.continuousAt.preimage_mem_nhds
          (phG.open_source.mem_nhds (heq_τ ▸ hp.2.1.1.1.1))
      have hev : g_v =ᶠ[𝓝 (seq n)] fun _ => (1 / 16 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hns), hG_nhds] with x hx1 hx2
        have hxle : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hx1).le
        have hτx : τ (euc2ProdToEuc4 (u_s, x)) = torusThickMap θ_s.1 φ_s.1 x := by
          dsimp only [τ]; rw [(hseam_glue z_s x hxle).2]; exact phG.left_inv hx2
        change r2bTorusQ (τ (euc2ProdToEuc4 (u_s, x))) = 1 / 16; rw [hτx]
        have hU := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s)
          (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le x (0 : Fin 2)).trans hxle); linarith)
          (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le x (1 : Fin 2)).trans hxle); linarith)
        unfold r2bTorusQ; rw [hU.2.2.1, hU.2.2.2]; exact hbdry_s
      change (0 : Euc 2 →L[ℝ] ℝ) = fderiv ℝ g_v (seq n)
      rw [hev.fderiv_eq]; exact (hasFDerivAt_const (1 / 16 : ℝ) (seq n)).fderiv.symm
    intro v
    have hcomp := fderiv_comp w₀.1 (hQF_cd.differentiableAt (by simp))
      (euc2ProdToEuc4CLM.hasFDerivAt.comp w₀.1 ((hasFDerivAt_const u_s w₀.1).prodMk (hasFDerivAt_id w₀.1))).differentiableAt
    have hfd_in := (euc2ProdToEuc4CLM.hasFDerivAt.comp w₀.1 ((hasFDerivAt_const u_s w₀.1).prodMk (hasFDerivAt_id w₀.1))).fderiv
    have h1 := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v) (hgv_fd.symm.trans (hcomp.trans (by rw [hfd_in])))
    simpa [LQ, zF₀, euc2ProdToEuc4CLM] using h1.symm
  have hNF_vert : ∀ v : Euc 2, LN (euc2ProdToEuc4 (0, v)) = 2 * inner ℝ w₀.1 v := by
    let g_v : Euc 2 → ℝ := fun x => NF (euc2ProdToEuc4 (u_s, x))
    have hgv_cd : ContDiffAt ℝ ∞ g_v w₀.1 :=
      hNF_cd.comp w₀.1 (euc2ProdToEuc4CLM.contDiff.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
    have hgv_fd : fderiv ℝ g_v w₀.1 = (2 : ℝ) • innerSL ℝ w₀.1 := by
      have hsq_lim : Tendsto (fun n : ℕ => (2 : ℝ) • innerSL ℝ (seq n)) atTop (𝓝 ((2 : ℝ) • innerSL ℝ w₀.1)) :=
        ((innerSL ℝ : Euc 2 →L[ℝ] Euc 2 →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp hseq_lim).const_smul (2 : ℝ)
      refine tendsto_nhds_unique ((hgv_cd.fderiv_right (m := 1) (by simp)).continuousAt.tendsto.comp hseq_lim)
        (hsq_lim.congr' ?_)
      filter_upwards [hev_VF] with n hn
      have hns := hseq_lt1 n
      have hp := hVF_props _ hn
      have hT_mod : torusThickMap θ_s.1 φ_s.1 (seq n) ∈ modelPuncturedTorus4D :=
        ⟨((θ_s, φ_s), ⟨seq n, mem_closedBall_zero_iff.mpr hns.le⟩), ⟨show (1 / 16 : ℝ) ≤ _ from hbdry_s.ge, Set.mem_univ _⟩, rfl⟩
      have heq_τ := hrG_inj hp.2.1.1.2 (Metric.self_subset_thickening hrG0 _ hT_mod)
        (hp.2.2.trans (hseam_glue z_s (seq n) hns.le).2)
      have hG_nhds : (fun x => torusThickMap θ_s.1 φ_s.1 x) ⁻¹' phG.source ∈ 𝓝 (seq n) :=
        (contDiff_torusThickMap_v θ_s.1 φ_s.1).continuous.continuousAt.preimage_mem_nhds
          (phG.open_source.mem_nhds (heq_τ ▸ hp.2.1.1.1.1))
      have hev : g_v =ᶠ[𝓝 (seq n)] fun x : Euc 2 => inner ℝ x x := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hns), hG_nhds] with x hx1 hx2
        have hxle : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hx1).le
        have hτx : τ (euc2ProdToEuc4 (u_s, x)) = torusThickMap θ_s.1 φ_s.1 x := by
          dsimp only [τ]; rw [(hseam_glue z_s x hxle).2]; exact phG.left_inv hx2
        change ‖r2bTorusUnpackV (τ (euc2ProdToEuc4 (u_s, x)))‖ ^ 2 = inner ℝ x x; rw [hτx]
        have hU := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s)
          (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le x (0 : Fin 2)).trans hxle); linarith)
          (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le x (1 : Fin 2)).trans hxle); linarith)
        rw [hU.2.1, real_inner_self_eq_norm_sq]
      change (2 : ℝ) • innerSL ℝ (seq n) = fderiv ℝ g_v (seq n)
      have hfd_sq : fderiv ℝ (fun x : Euc 2 => inner ℝ x x) (seq n) =
          (fderivInnerCLM ℝ (seq n, seq n)).comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (ContinuousLinearMap.id ℝ (Euc 2))) :=
        ((hasFDerivAt_id (seq n)).inner ℝ (hasFDerivAt_id (seq n))).fderiv
      rw [hev.fderiv_eq, hfd_sq]
      ext v; simp [two_mul, real_inner_comm]
    intro v
    have hcomp := fderiv_comp w₀.1 (hNF_cd.differentiableAt (by simp))
      (euc2ProdToEuc4CLM.hasFDerivAt.comp w₀.1 ((hasFDerivAt_const u_s w₀.1).prodMk (hasFDerivAt_id w₀.1))).differentiableAt
    have hfd_in := (euc2ProdToEuc4CLM.hasFDerivAt.comp w₀.1 ((hasFDerivAt_const u_s w₀.1).prodMk (hasFDerivAt_id w₀.1))).fderiv
    have h1 := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v) (hgv_fd.symm.trans (hcomp.trans (by rw [hfd_in])))
    simpa [LN, zF₀, euc2ProdToEuc4CLM] using h1.symm
  -- Tangential seam direction `z_perp = (-z_s 1, z_s 0)`: `LQ (z_perp, 0) = 0`!
  let z_perp : Euc 2 := WithLp.toLp 2 ![-z_s.1 1, z_s.1 0]
  have hQF_tang : LQ (euc2ProdToEuc4 (z_perp, 0)) = 0 := by
    let γ : ℝ → Euc4 := fun α => euc2ProdToEuc4 (u_c + δ_c • rotAngle2D α z_s.1, w₀.1)
    have hγ0 : γ 0 = zF₀ := by simp [γ, zF₀, u_s, rotAngle2D_zero]
    have hγ_d : HasDerivAt γ (euc2ProdToEuc4 (δ_c • z_perp, 0)) 0 := by
      have h1 : HasDerivAt (fun α => u_c + δ_c • rotAngle2D α z_s.1) (δ_c • z_perp) 0 := by
        simpa using ((s32c_hasDerivAt_rotAngle2D_zero z_s.1).const_smul δ_c).const_add u_c
      exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 (h1.prodMk (hasDerivAt_const 0 w₀.1))
    have hcomp : HasDerivAt (QF ∘ γ) (LQ (euc2ProdToEuc4 (δ_c • z_perp, 0))) 0 :=
      (show HasFDerivAt QF LQ (γ 0) by rw [hγ0]; exact (hQF_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt 0 hγ_d
    have hseam_cont : Continuous (fun α : ℝ =>
        torusThickMap (seamParam (s32cRotS1 α z_s)).1.1.1 (seamParam (s32cRotS1 α z_s)).1.2.1 w₀.1) := by
      have hsp : Continuous (fun α : ℝ => (seamParam (s32cRotS1 α z_s)).1) :=
        continuous_subtype_val.comp (seamParam.continuous.comp (s32cRotS1_continuous z_s))
      exact s32c_torusThickMap_continuous.comp
        ((((continuous_subtype_val.comp (continuous_fst.comp hsp)).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp hsp))).prodMk continuous_const))
    have h0_sp : torusThickMap (seamParam (s32cRotS1 0 z_s)).1.1.1 (seamParam (s32cRotS1 0 z_s)).1.2.1 w₀.1 = zG₀ := by
      have hs0 : s32cRotS1 0 z_s = z_s := Subtype.ext (rotAngle2D_zero z_s.1)
      rw [hs0]
    have hev_const : (QF ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 / 16 : ℝ) := by
      filter_upwards [hseam_cont.continuousAt.preimage_mem_nhds (phG.open_source.mem_nhds (h0_sp ▸ hzG_phG))] with α hα
      have hτa : τ (γ α) =
          torusThickMap (seamParam (s32cRotS1 α z_s)).1.1.1 (seamParam (s32cRotS1 α z_s)).1.2.1 w₀.1 := by
        dsimp only [τ, γ]
        change phG.symm (e (F (euc2ProdToEuc4 (u_c + δ_c • (s32cRotS1 α z_s).1, w₀.1)))) = _
        rw [(hseam_glue (s32cRotS1 α z_s) w₀.1 hw0_1.le).2]; exact phG.left_inv hα
      change r2bTorusQ (τ (γ α)) = 1 / 16; rw [hτa]
      have hU := r2bTorusUnpack_torusThickMap (θ := (seamParam (s32cRotS1 α z_s)).1.1)
        (φ := (seamParam (s32cRotS1 α z_s)).1.2)
        (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le w₀.1 (0 : Fin 2)).trans hw0_1.le); linarith)
        (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le w₀.1 (1 : Fin 2)).trans hw0_1.le); linarith)
      unfold r2bTorusQ; rw [hU.2.2.1, hU.2.2.2]; exact (seamParam (s32cRotS1 α z_s)).2
    have hEq0 : LQ (euc2ProdToEuc4 (δ_c • z_perp, 0)) = 0 :=
      hcomp.unique ((hasDerivAt_const (0 : ℝ) (1 / 16 : ℝ)).congr_of_eventuallyEq hev_const)
    have hsm : euc2ProdToEuc4 (δ_c • z_perp, (0 : Euc 2)) = δ_c • euc2ProdToEuc4 (z_perp, 0) := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [hsm, map_smul, smul_eq_mul] at hEq0
    exact (mul_eq_zero.mp hEq0).resolve_left hδc0.ne'
  have hLQ_zs_ne : LQ (euc2ProdToEuc4 (z_s.1, 0)) ≠ 0 := by
    intro h0
    have hLQ_zero : LQ = 0 := by
      ext v
      let p := euc4ToEuc2Prod v
      have hzsq : z_s.1 0 ^ 2 + z_s.1 1 ^ 2 = 1 := by
        have h := congrArg (· ^ 2) (norm_eq_one_of_boundaryS1 z_s)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      have hp1 : p.1 = inner ℝ p.1 z_s.1 • z_s.1 + inner ℝ p.1 z_perp • z_perp := by
        ext i; fin_cases i
        · change p.1 0 = (inner ℝ p.1 z_s.1 • z_s.1 + inner ℝ p.1 z_perp • z_perp) 0
          rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
            dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, star_trivial, z_perp,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          calc p.1 0 = p.1 0 * (z_s.1 0 ^ 2 + z_s.1 1 ^ 2) := by rw [hzsq, mul_one]
            _ = _ := by ring
        · change p.1 1 = (inner ℝ p.1 z_s.1 • z_s.1 + inner ℝ p.1 z_perp • z_perp) 1
          rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
            dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, star_trivial, z_perp,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          calc p.1 1 = p.1 1 * (z_s.1 0 ^ 2 + z_s.1 1 ^ 2) := by rw [hzsq, mul_one]
            _ = _ := by ring
      have hv_split : v = inner ℝ p.1 z_s.1 • euc2ProdToEuc4 (z_s.1, 0) +
          inner ℝ p.1 z_perp • euc2ProdToEuc4 (z_perp, 0) + euc2ProdToEuc4 (0, p.2) := by
        calc v = euc2ProdToEuc4 (p.1, p.2) := (euc2ProdToEuc4_euc4ToEuc2Prod v).symm
          _ = euc2ProdToEuc4 (p.1, 0) + euc2ProdToEuc4 (0, p.2) := by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
          _ = euc2ProdToEuc4 (inner ℝ p.1 z_s.1 • z_s.1 + inner ℝ p.1 z_perp • z_perp, 0) +
                euc2ProdToEuc4 (0, p.2) := by rw [← hp1]
          _ = _ := by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hv_split, map_add, map_add, map_smul, map_smul, h0, hQF_tang, hQF_vert p.2]; simp
    have hfdQ := fderiv_comp zF₀
      ((s32c_contDiffOn_r2bTorusQ.contDiffAt (r2bTorusUnpackDom_isOpen.mem_nhds (hτ0 ▸ hzG₀_dom))).differentiableAt (by simp))
      (hτ_cd.differentiableAt (by simp))
    refine s32c_fderiv_r2bTorusQ_ne_zero (w := w₀) hbdry_s ?_
    ext v; obtain ⟨u, rfl⟩ := hτ_bij.2 v
    have h2 := congrArg (fun L : Euc4 →L[ℝ] ℝ => L u) hfdQ
    change LQ u = fderiv ℝ r2bTorusQ (τ zF₀) (fderiv ℝ τ zF₀ u) at h2
    rw [hLQ_zero, hτ0] at h2; simpa using h2.symm
  -- Sign check: `LQ (z_s, 0) ≤ 0`!
  let b : ℝ := LN (euc2ProdToEuc4 (z_s.1, 0))
  have hLQ_zs_le : LQ (euc2ProdToEuc4 (z_s.1, 0)) ≤ 0 := by
    let c_in : ℝ := |b| + 1
    let γ_in : ℝ → Euc4 := fun t => euc2ProdToEuc4 (u_s + t • z_s.1, (1 - c_in * t) • w₀.1)
    have hγin_0 : γ_in 0 = zF₀ := by simp [γ_in, zF₀]
    have hγin_d : HasDerivAt γ_in (euc2ProdToEuc4 (z_s.1, (-c_in) • w₀.1)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => u_s + t • z_s.1) z_s.1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z_s.1).const_add u_s
      have h2 : HasDerivAt (fun t : ℝ => (1 - c_in * t) • w₀.1) ((-c_in) • w₀.1) 0 := by
        have hs : HasDerivAt (fun t : ℝ => 1 - c_in * t) (-c_in) 0 := by
          have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).const_mul c_in)
          rw [zero_sub, mul_one] at h; exact h
        exact hs.smul_const w₀.1
      exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 (h1.prodMk h2)
    have hsp : euc2ProdToEuc4 (z_s.1, (-c_in) • w₀.1) =
        euc2ProdToEuc4 (z_s.1, 0) + euc2ProdToEuc4 (0, (-c_in) • w₀.1) := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    have hdQ : HasDerivAt (QF ∘ γ_in) (LQ (euc2ProdToEuc4 (z_s.1, 0))) 0 := by
      have h := (show HasFDerivAt QF LQ (γ_in 0) by rw [hγin_0]; exact (hQF_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt 0 hγin_d
      rwa [hsp, map_add, hQF_vert, add_zero] at h
    have hdN : HasDerivAt (NF ∘ γ_in) (b - 2 * c_in) 0 := by
      have h := (show HasFDerivAt NF LN (γ_in 0) by rw [hγin_0]; exact (hNF_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt 0 hγin_d
      rw [hsp, map_add, hNF_vert, inner_smul_right, real_inner_self_eq_norm_sq, hw0_1] at h
      simpa [b, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using h
    have hN_neg : b - 2 * c_in < 0 := by dsimp only [c_in]; linarith [le_abs_self b, abs_nonneg b]
    have hN0 : (NF ∘ γ_in) 0 = 1 := by
      change ‖r2bTorusUnpackV (τ (γ_in 0))‖ ^ 2 = 1; rw [hγin_0, hτ0, hU0.2.1, hw0_1, one_pow]
    have hQ0 : (QF ∘ γ_in) 0 = 1 / 16 := by
      change r2bTorusQ (τ (γ_in 0)) = 1 / 16; rw [hγin_0, hτ0]; unfold r2bTorusQ; rw [hU0.2.2.1, hU0.2.2.2]; exact hbdry_s
    have hN_lt : ∀ᶠ t in 𝓝[>] (0 : ℝ), (NF ∘ γ_in) t < 1 := by
      filter_upwards [(tendsto_order.mp hdN.tendsto_slope_zero_right).2 0 hN_neg, self_mem_nhdsWithin] with t ht_sl ht0
      have ht_pos : 0 < t := ht0
      rw [zero_add, hN0, smul_eq_mul, inv_mul_eq_div, div_lt_iff₀ ht_pos, zero_mul] at ht_sl; linarith
    have hVF_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ_in t ∈ V_F :=
      nhdsWithin_le_nhds (hγin_d.continuousAt.preimage_mem_nhds (hγin_0 ▸ hVF_nhds))
    have hQ_lt : ∀ᶠ t in 𝓝[>] (0 : ℝ), (QF ∘ γ_in) t < 1 / 16 := by
      filter_upwards [hN_lt, hVF_ev, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (lt_min htmax0 (show 0 < 1 / (2 * c_in) by dsimp only [c_in]; positivity)))] with t hNt hVt ht0 ht_sm
      have ht_pos : 0 < t := ht0
      have ht_le : t ≤ t_max := (lt_of_lt_of_le ht_sm (min_le_left _ _)).le
      have hct : 0 < 1 - c_in * t := by
        have h1 : t < 1 / (2 * c_in) := lt_of_lt_of_le ht_sm (min_le_right _ _)
        have hc0 : 0 < c_in := by dsimp only [c_in]; positivity
        rw [lt_div_iff₀ (by positivity)] at h1; linarith
      have hv_lt1 : ‖(1 - c_in * t) • w₀.1‖ < 1 := by
        rw [norm_smul, Real.norm_of_nonneg hct.le, hw0_1, mul_one]
        have hc0 : 0 < c_in := by dsimp only [c_in]; positivity
        nlinarith
      have hout := (hbase_out t ht_pos ht_le ((1 - c_in * t) • w₀.1) hv_lt1).2
      have hu_eq : u_c + (δ_c + t) • z_s.1 = u_s + t • z_s.1 := by dsimp only [u_s]; module
      rw [hu_eq] at hout
      have hp := hVF_props (γ_in t) hVt
      by_contra hge; push Not at hge
      have hdom_t : τ (γ_in t) ∈ r2bTorusUnpackDom := hp.2.1.1.1.2
      have hθn : r2bTorusUnpackTheta (τ (γ_in t)) ∈ BoundaryS1 := by
        rw [BoundaryS1, mem_sphere_zero_iff_norm]; dsimp only [r2bTorusUnpackTheta]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hdom_t.1)]
      have hφn : r2bTorusUnpackPhi (τ (γ_in t)) ∈ BoundaryS1 := by
        rw [BoundaryS1, mem_sphere_zero_iff_norm]; dsimp only [r2bTorusUnpackPhi]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hdom_t.2)]
      have hvn : r2bTorusUnpackV (τ (γ_in t)) ∈ ClosedD2 := by
        rw [ClosedD2, mem_closedBall_zero_iff]; have : ‖r2bTorusUnpackV (τ (γ_in t))‖ ^ 2 < 1 := hNt
        nlinarith [norm_nonneg (r2bTorusUnpackV (τ (γ_in t)))]
      exact hout ⟨τ (γ_in t), ⟨((⟨_, hθn⟩, ⟨_, hφn⟩), ⟨_, hvn⟩), ⟨hge, Set.mem_univ _⟩, r2bTorusUnpack_reconstruct hdom_t⟩, hp.2.2⟩
    by_contra hpos; push Not at hpos
    obtain ⟨t, htQ, ht_sl, ht0⟩ := (hQ_lt.and (((tendsto_order.mp hdQ.tendsto_slope_zero_right).1 0 hpos).and self_mem_nhdsWithin)).exists
    have ht_pos : 0 < t := ht0
    rw [zero_add, hQ0, smul_eq_mul, inv_mul_eq_div, lt_div_iff₀ ht_pos, zero_mul] at ht_sl; linarith
  refine ⟨phG, U_G_good, V_F, hzG_phG, hphG_app, hUGg_open, hzG₀_UGg, ?_, hVF_nhds, hVF_props, hτ0,
    hQF_cd, hNF_cd, hQF_vert, hNF_vert, lt_of_le_of_ne hLQ_zs_le hLQ_zs_ne⟩
  rintro z ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩; exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩

set_option maxHeartbeats 800000 in
/-- **Universal Seam Radial-Strip Clearance (`s32c_seam_radial_strip_avoids_torus`)**. -/
theorem s32c_seam_radial_strip_avoids_torus
    {F G : Euc4 → M} {UF UG : Set Euc4}
    (hUF_open : IsOpen UF) (hUG_open : IsOpen UG)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hF_bij : ∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    (hG_dom : modelPuncturedTorus4D ⊆ UG)
    (hG_inj : Set.InjOn G modelPuncturedTorus4D)
    (seamParam : BoundaryS1 ≃ₜ torusPuncturedBdry)
    {u_c : Euc 2} {δ_c : ℝ} (hδc0 : 0 < δ_c)
    (hseam_glue : ∀ (z : BoundaryS1) (v : Euc 2), ‖v‖ ≤ 1 →
      euc2ProdToEuc4 (u_c + δ_c • z.1, v) ∈ UF ∧
      F (euc2ProdToEuc4 (u_c + δ_c • z.1, v)) =
        G (torusThickMap (seamParam z).1.1.1 (seamParam z).1.2.1 v))
    (z_s : BoundaryS1) {t_max : ℝ} (htmax0 : 0 < t_max)
    (hbase_out : ∀ t : ℝ, 0 < t → t ≤ t_max → ∀ v : Euc 2, ‖v‖ < 1 →
      euc2ProdToEuc4 (u_c + (δ_c + t) • z_s.1, v) ∈ UF ∧
      F (euc2ProdToEuc4 (u_c + (δ_c + t) • z_s.1, v)) ∉ G '' modelPuncturedTorus4D) :
    let u_s : Euc 2 := u_c + δ_c • z_s.1
    ∃ t₀ ε₀ : ℝ, 0 < t₀ ∧ t₀ ≤ t_max ∧ 0 < ε₀ ∧
      ∀ (t : ℝ), 0 ≤ t → t ≤ t₀ → ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ → ∀ (w : BoundaryS1),
        euc2ProdToEuc4 (u_s + t • z_s.1, (1 + ε) • w.1) ∈ UF ∧
        F (euc2ProdToEuc4 (u_s + t • z_s.1, (1 + ε) • w.1)) ∉ G '' modelPuncturedTorus4D := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let u_s : Euc 2 := u_c + δ_c • z_s.1
  let θ_s : BoundaryS1 := (seamParam z_s).1.1
  let φ_s : BoundaryS1 := (seamParam z_s).1.2
  have hbdry_s : (θ_s, φ_s) ∈ torusPuncturedBdry := (seamParam z_s).2
  obtain ⟨r_G, hrG0, hrG_sub, hrG_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUG_open s32c_isCompact_modelPuncturedTorus4D hG_dom hG_cd hG_bij hG_inj
  have hloc : ∀ w₀ : BoundaryS1,
      ∃ r_w t_w s_w : ℝ, 0 < r_w ∧ 0 < t_w ∧ t_w ≤ t_max ∧ 0 < s_w ∧
        ∀ (w : BoundaryS1), dist w w₀ < r_w →
          ∀ (t : ℝ), 0 ≤ t → t ≤ t_w → ∀ (s : ℝ), 0 < s → s ≤ s_w →
            euc2ProdToEuc4 (u_s + t • z_s.1, (1 + s) • w.1) ∈ UF ∧
            F (euc2ProdToEuc4 (u_s + t • z_s.1, (1 + s) • w.1)) ∉ G '' modelPuncturedTorus4D := by
    intro w₀
    have hw0_1 : ‖w₀.1‖ = 1 := norm_eq_one_of_boundaryS1 w₀
    let zF₀ : Euc4 := euc2ProdToEuc4 (u_s, w₀.1)
    let zG₀ : Euc4 := torusThickMap θ_s.1 φ_s.1 w₀.1
    have hFG_eq : F zF₀ = G zG₀ := (hseam_glue z_s w₀.1 hw0_1.le).2
    have hzG₀_mod : zG₀ ∈ modelPuncturedTorus4D :=
      ⟨((θ_s, φ_s), ⟨w₀.1, mem_closedBall_zero_iff.mpr hw0_1.le⟩), ⟨show (1 / 16 : ℝ) ≤ _ from hbdry_s.ge, Set.mem_univ _⟩, rfl⟩
    obtain ⟨phG, U_G_good, V_F, _, _, hUGg_open, hzG₀_UGg, hUGg_sub, hVF_nhds, hVF_props, hτ0,
      hQF_cd, hNF_cd, hQF_vert, hNF_vert, hLQ_neg⟩ :=
      s32c_seam_local_QF_NF_derivs hUF_open hUG_open hF_cd hG_cd hF_bij hG_bij hG_dom hrG0 hrG_inj
        seamParam hδc0 hseam_glue z_s w₀ htmax0 hbase_out
    let e := chartAt Euc4 (F zF₀)
    let τ : Euc4 → Euc4 := fun z => phG.symm (e (F z))
    let QF : Euc4 → ℝ := fun z => r2bTorusQ (τ z)
    let NF : Euc4 → ℝ := fun z => ‖r2bTorusUnpackV (τ z)‖ ^ 2
    let LQ : Euc4 →L[ℝ] ℝ := fderiv ℝ QF zF₀
    let LN : Euc4 →L[ℝ] ℝ := fderiv ℝ NF zF₀
    let a : ℝ := -(LQ (euc2ProdToEuc4 (z_s.1, 0)))
    let b : ℝ := LN (euc2ProdToEuc4 (z_s.1, 0))
    have ha0 : 0 < a := by dsimp only [a]; linarith
    -- Exclude far part of `modelPuncturedTorus4D`:
    obtain ⟨ρ_G, hρG0, hρG_sub⟩ := Metric.isOpen_iff.mp hUGg_open zG₀ hzG₀_UGg
    have hfar_cpt : IsCompact (G '' (modelPuncturedTorus4D \ Metric.ball zG₀ ρ_G)) :=
      (s32c_isCompact_modelPuncturedTorus4D.diff Metric.isOpen_ball).image_of_continuousOn
        (hG_cd.continuousOn.mono (sdiff_subset.trans hG_dom))
    have hFz₀_nfar : F zF₀ ∉ G '' (modelPuncturedTorus4D \ Metric.ball zG₀ ρ_G) := by
      rintro ⟨z, ⟨hzM, hzNB⟩, hEq⟩
      exact hzNB (hG_inj hzM hzG₀_mod (hEq.trans hFG_eq) ▸ Metric.mem_ball_self hρG0)
    have hV_tot_nhds : (V_F ∩ (UF ∩ F ⁻¹' (G '' (modelPuncturedTorus4D \ Metric.ball zG₀ ρ_G))ᶜ)) ∈ 𝓝 zF₀ :=
      Filter.inter_mem hVF_nhds
        ((hF_cd.continuousOn.isOpen_inter_preimage hUF_open hfar_cpt.isClosed.isOpen_compl).mem_nhds
          ⟨(hseam_glue z_s w₀.1 hw0_1.le).1, hFz₀_nfar⟩)
    let η_Q_err : ℝ := a / (2 * (|b| + 3))
    have hηQ_err0 : 0 < η_Q_err := by dsimp only [η_Q_err]; positivity
    have hQ_st := (Asymptotics.isLittleO_iff.mp (hQF_cd.hasStrictFDerivAt_fderiv (by simp)).isLittleO) hηQ_err0
    have hN_st := (Asymptotics.isLittleO_iff.mp (hNF_cd.hasStrictFDerivAt_fderiv (by simp)).isLittleO) (show (0 : ℝ) < 1 / 4 by norm_num)
    rw [Metric.eventually_nhds_iff] at hQ_st hN_st
    obtain ⟨r_Q, hrQ0, hrQ⟩ := hQ_st
    obtain ⟨r_N, hrN0, hrN⟩ := hN_st
    obtain ⟨r_VF, hrVF0, hrVF⟩ := Metric.mem_nhds_iff.mp hV_tot_nhds
    let r_tot : ℝ := min (min r_Q r_N) r_VF
    have hrtot0 : 0 < r_tot := lt_min (lt_min hrQ0 hrN0) hrVF0
    let r_w : ℝ := min (1 / 4) (r_tot / 4)
    let t_w : ℝ := min t_max (r_tot / 4)
    let s_w : ℝ := r_tot / 4
    refine ⟨r_w, t_w, s_w, lt_min (by norm_num) (by positivity),
      lt_min htmax0 (by positivity), min_le_left _ _, by positivity,
      fun w hww₀ t ht0 httw s hs0 hssw => ?_⟩
    have hw1 : ‖w.1‖ = 1 := norm_eq_one_of_boundaryS1 w
    let z₁ : Euc4 := euc2ProdToEuc4 (u_s + t • z_s.1, (1 + s) • w.1)
    let z₂ : Euc4 := euc2ProdToEuc4 (u_s, w.1)
    have hww₀_norm : ‖w.1 - w₀.1‖ < r_w := by simpa [Subtype.dist_eq, dist_eq_norm] using hww₀
    have hz₂_dist : dist z₂ zF₀ < r_tot := by
      rw [dist_eq_norm, show z₂ - zF₀ = euc2ProdToEuc4 (0, w.1 - w₀.1) by ext i; fin_cases i <;> simp [z₂, zF₀, euc2ProdToEuc4],
        s32c_norm_euc2Prod_zero_left]
      exact hww₀_norm.trans_le ((min_le_right _ _).trans (by linarith))
    have hz₁₂_eq : z₁ - z₂ = euc2ProdToEuc4 (t • z_s.1, s • w.1) := by
      ext i; fin_cases i <;> simp [z₁, z₂, euc2ProdToEuc4] <;> ring
    have hz₁₂_norm : ‖z₁ - z₂‖ ≤ t + s := by
      rw [hz₁₂_eq]
      calc ‖euc2ProdToEuc4 (t • z_s.1, s • w.1)‖
          ≤ ‖t • z_s.1‖ + ‖s • w.1‖ := s32c_norm_euc2Prod_le_add _ _
        _ = t + s := by
            rw [norm_smul, Real.norm_of_nonneg ht0, norm_eq_one_of_boundaryS1 z_s, mul_one,
              norm_smul, Real.norm_of_nonneg hs0.le, hw1, mul_one]
    have hz₁_dist : dist z₁ zF₀ < r_tot := by
      calc dist z₁ zF₀ ≤ dist z₁ z₂ + dist z₂ zF₀ := dist_triangle _ _ _
        _ ≤ (t + s) + ‖w.1 - w₀.1‖ := by
            rw [dist_eq_norm z₁ z₂]
            have h2 : dist z₂ zF₀ = ‖w.1 - w₀.1‖ := by
              rw [dist_eq_norm, show z₂ - zF₀ = euc2ProdToEuc4 (0, w.1 - w₀.1) by
                ext i; fin_cases i <;> simp [z₂, zF₀, euc2ProdToEuc4], s32c_norm_euc2Prod_zero_left]
            rw [h2]; linarith [hz₁₂_norm]
        _ < r_tot := by
            have h1 : t ≤ r_tot / 4 := httw.trans (min_le_right _ _)
            have h2 : ‖w.1 - w₀.1‖ < r_tot / 4 := hww₀_norm.trans_le (min_le_right _ _)
            have h3 : s ≤ r_tot / 4 := hssw
            linarith
    have hz₁_Vt := hrVF (hz₁_dist.trans_le (min_le_right _ _))
    have hz₂_Vt := hrVF (hz₂_dist.trans_le (min_le_right _ _))
    have hp₁ := hVF_props z₁ hz₁_Vt.1
    have hp₂ := hVF_props z₂ hz₂_Vt.1
    have hτz₂ : τ z₂ = torusThickMap θ_s.1 φ_s.1 w.1 := by
      have hM2 : torusThickMap θ_s.1 φ_s.1 w.1 ∈ modelPuncturedTorus4D :=
        ⟨((θ_s, φ_s), ⟨w.1, mem_closedBall_zero_iff.mpr hw1.le⟩), ⟨show (1 / 16 : ℝ) ≤ _ from hbdry_s.ge, Set.mem_univ _⟩, rfl⟩
      exact hrG_inj (hUGg_sub hp₂.2.1).1.1.2 (Metric.self_subset_thickening hrG0 _ hM2) (hp₂.2.2.trans (hseam_glue z_s w.1 hw1.le).2)
    have hU₂ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s)
      (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le w.1 (0 : Fin 2)).trans hw1.le); linarith)
      (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le w.1 (1 : Fin 2)).trans hw1.le); linarith)
    have hQF₂ : QF z₂ = 1 / 16 := by
      change r2bTorusQ (τ z₂) = 1 / 16; rw [hτz₂]; unfold r2bTorusQ; rw [hU₂.2.2.1, hU₂.2.2.2]; exact hbdry_s
    have hNF₂ : NF z₂ = 1 := by
      change ‖r2bTorusUnpackV (τ z₂)‖ ^ 2 = 1; rw [hτz₂, hU₂.2.1, hw1, one_pow]
    refine ⟨hp₁.1, fun hmem => ?_⟩
    rcases hmem with ⟨zM, hzM, hEq⟩
    have hzM_ball : zM ∈ Metric.ball zG₀ ρ_G := by
      by_contra hNB; exact hz₁_Vt.2.2 ⟨zM, ⟨hzM, hNB⟩, hEq⟩
    have hτ₁_mod : τ z₁ ∈ modelPuncturedTorus4D := by
      have hτ₁_eq : τ z₁ = zM :=
        hrG_inj (hUGg_sub hp₁.2.1).1.1.2 (Metric.self_subset_thickening hrG0 _ hzM) (hp₁.2.2.trans hEq.symm)
      rw [hτ₁_eq]; exact hzM
    have hτ₁_bounds : 1 / 16 ≤ QF z₁ ∧ NF z₁ ≤ 1 := by
      rcases hτ₁_mod with ⟨⟨⟨θ', φ'⟩, v'⟩, ⟨hq', _⟩, hEqM⟩
      have hv'1 : ‖v'.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v'.2
      have hU' := r2bTorusUnpack_torusThickMap (θ := θ') (φ := φ')
        (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le v'.1 (0 : Fin 2)).trans hv'1); linarith)
        (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le v'.1 (1 : Fin 2)).trans hv'1); linarith)
      exact ⟨by change 1 / 16 ≤ r2bTorusQ (τ z₁); rw [← hEqM]; unfold r2bTorusQ; rw [hU'.2.2.1, hU'.2.2.2]; exact hq',
        by change ‖r2bTorusUnpackV (τ z₁)‖ ^ 2 ≤ 1; rw [← hEqM, hU'.2.1]; nlinarith [norm_nonneg v'.1]⟩
    have hsp : z₁ - z₂ = t • euc2ProdToEuc4 (z_s.1, 0) + s • euc2ProdToEuc4 (0, w.1) := by
      rw [hz₁₂_eq]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    by_cases hcase : t ≤ s / (|b| + 2)
    · have hpairN : dist (z₁, z₂) (zF₀, zF₀) < r_N := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨hz₁_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _)),
               hz₂_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
      have hN_err := hrN hpairN
      dsimp only at hN_err
      have hLN_val : LN (z₁ - z₂) = b * t + 2 * s * inner ℝ w₀.1 w.1 := by
        rw [hsp, map_add, map_smul, map_smul, hNF_vert w.1, smul_eq_mul, smul_eq_mul]; dsimp only [b]; ring
      have hin_gt : (3 / 4 : ℝ) < inner ℝ w₀.1 w.1 := by
        have hns := norm_sub_sq_real w₀.1 w.1; rw [hw0_1, hw1] at hns
        have hlt : ‖w₀.1 - w.1‖ < 1 / 4 := by rw [norm_sub_rev]; exact hww₀_norm.trans_le (min_le_left _ _)
        nlinarith [norm_nonneg (w₀.1 - w.1)]
      have hbt : -((|b| / (|b| + 2)) * s) ≤ b * t := by
        have h1 : |b * t| ≤ |b| * (s / (|b| + 2)) := by
          rw [abs_mul, abs_of_nonneg ht0]; exact mul_le_mul_of_nonneg_left hcase (abs_nonneg b)
        linarith [(abs_le.mp h1).1, show |b| * (s / (|b| + 2)) = (|b| / (|b| + 2)) * s by ring]
      have hratio : |b| / (|b| + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      have ht_half : t ≤ s / 2 := hcase.trans (div_le_div_of_nonneg_left hs0.le (by norm_num) (by linarith [abs_nonneg b]))
      have hN_abs : |NF z₁ - 1 - (b * t + 2 * s * inner ℝ w₀.1 w.1)| ≤ (1 / 4 : ℝ) * (t + s) := by
        change ‖NF z₁ - NF z₂ - LN (z₁ - z₂)‖ ≤ (1 / 4 : ℝ) * ‖z₁ - z₂‖ at hN_err
        rw [hNF₂, hLN_val] at hN_err
        exact (Real.norm_eq_abs _ ▸ hN_err).trans (mul_le_mul_of_nonneg_left hz₁₂_norm (by norm_num : (0 : ℝ) ≤ 1 / 4))
      nlinarith [(abs_le.mp hN_abs).1, hτ₁_bounds.2, hin_gt, hbt, hratio, ht_half, hs0]
    · push Not at hcase
      have hpairQ : dist (z₁, z₂) (zF₀, zF₀) < r_Q := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨hz₁_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
               hz₂_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
      have hQ_err := hrQ hpairQ
      dsimp only at hQ_err
      have hLQ_val : LQ (z₁ - z₂) = -a * t := by
        rw [hsp, map_add, map_smul, map_smul, hQF_vert w.1, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
        dsimp only [a]; ring
      have ht_pos : 0 < t := lt_trans (div_pos hs0 (by positivity)) hcase
      have hs_lt : s < (|b| + 2) * t := by rw [mul_comm]; rwa [div_lt_iff₀ (by positivity)] at hcase
      have hQ_abs : |QF z₁ - 1 / 16 - (-a * t)| ≤ η_Q_err * (t + s) := by
        rw [← hQF₂, ← hLQ_val]
        exact (Real.norm_eq_abs _ ▸ hQ_err).trans (mul_le_mul_of_nonneg_left hz₁₂_norm hηQ_err0.le)
      have herr_lt : η_Q_err * (t + s) < (a / 2) * t := by
        calc η_Q_err * (t + s) < η_Q_err * ((|b| + 3) * t) := mul_lt_mul_of_pos_left (by linarith) hηQ_err0
          _ = (a / 2) * t := by dsimp only [η_Q_err]; field_simp [show (|b| + 3 : ℝ) ≠ 0 by positivity]
      nlinarith [(abs_le.mp hQ_abs).2, hτ₁_bounds.1, herr_lt, ha0, ht_pos]
  choose r_w t_w s_w hrw0 htw0 htw_le hsw0 hloc_prop using hloc
  obtain ⟨S_fin, hScov⟩ := isCompact_univ.elim_finite_subcover
    (fun w₀ : BoundaryS1 => Metric.ball w₀ (r_w w₀)) (fun _ => Metric.isOpen_ball)
    (fun w _ => Set.mem_iUnion.mpr ⟨w, Metric.mem_ball_self (hrw0 w)⟩)
  have hS_ne : S_fin.Nonempty := by
    by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
    have := hScov (Set.mem_univ s32cOrthoS1); simp [hE] at this
  let t₀ : ℝ := (S_fin.image t_w).min' (hS_ne.image t_w)
  let ε₀ : ℝ := (S_fin.image s_w).min' (hS_ne.image s_w)
  have ht₀0 : 0 < t₀ := by
    rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨w₀, _, rfl⟩; exact htw0 w₀
  have hε₀0 : 0 < ε₀ := by
    rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨w₀, _, rfl⟩; exact hsw0 w₀
  have ht₀_le : t₀ ≤ t_max := by
    obtain ⟨w₀, hw₀⟩ := hS_ne
    exact (Finset.min'_le _ _ (Finset.mem_image_of_mem t_w hw₀)).trans (htw_le w₀)
  refine ⟨t₀, ε₀, ht₀0, ht₀_le, hε₀0, fun t ht0 htt0 ε hε0 hεε0 w => ?_⟩
  rcases Set.mem_iUnion₂.mp (hScov (Set.mem_univ w)) with ⟨w₀, hw₀, hmem⟩
  exact hloc_prop w₀ w (Metric.mem_ball.mp hmem) t ht0
    (htt0.trans (Finset.min'_le _ _ (Finset.mem_image_of_mem t_w hw₀)))
    ε hε0 (hεε0.trans (Finset.min'_le _ _ (Finset.mem_image_of_mem s_w hw₀)))

set_option maxHeartbeats 800000 in
/-- Local point helper for `s32c_torus_normal_shell_avoids_base`. -/
private lemma s32c_torus_normal_shell_avoids_base_loc
    {F G : Euc4 → M} {UF UG : Set Euc4}
    (hUF_open : IsOpen UF) (hUG_open : IsOpen UG)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hF_bij : ∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    {A_closed : Set (Euc 2)} (hA_cpt : IsCompact A_closed)
    (hF_dom : euc2ProdToEuc4 '' (A_closed ×ˢ ClosedD2) ⊆ UF)
    (hF_inj : Set.InjOn F (euc2ProdToEuc4 '' (A_closed ×ˢ ClosedD2)))
    (hG_dom : modelPuncturedTorus4D ⊆ UG)
    (hG_inj : Set.InjOn G modelPuncturedTorus4D)
    (seamParam : BoundaryS1 ≃ₜ torusPuncturedBdry)
    {u_c : Euc 2} {δ_c : ℝ} (hδc0 : 0 < δ_c)
    (hA_out : ∀ u ∈ A_closed, δ_c ≤ ‖u - u_c‖)
    (hseam_in_A : ∀ z : BoundaryS1, u_c + δ_c • z.1 ∈ A_closed)
    (hseam_glue : ∀ (z : BoundaryS1) (v : Euc 2), ‖v‖ ≤ 1 →
      F (euc2ProdToEuc4 (u_c + δ_c • z.1, v)) =
        G (torusThickMap (seamParam z).1.1.1 (seamParam z).1.2.1 v))
    (hbase_inter : (F '' (euc2ProdToEuc4 '' (A_closed ×ˢ ClosedD2))) ∩ (G '' modelPuncturedTorus4D) ⊆
      F '' (euc2ProdToEuc4 '' ({u ∈ A_closed | ‖u - u_c‖ = δ_c} ×ˢ ClosedD2)))
    (hstrip_rad : ∀ z : BoundaryS1, ∃ t_max > 0, ∀ t : ℝ, 0 < t → t ≤ t_max →
      u_c + (δ_c + t) • z.1 ∈ A_closed)
    {r_G : ℝ} (hrG0 : 0 < r_G)
    (hrG_inj : Set.InjOn G (Metric.thickening r_G modelPuncturedTorus4D))
    (p₀ : (BoundaryS1 × BoundaryS1) × BoundaryS1) (hp₀ : p₀.1 ∈ torusPunctured2D) :
    ∃ r_p ε_p : ℝ, 0 < r_p ∧ 0 < ε_p ∧
      ∀ q : BoundaryS1 × BoundaryS1, q ∈ torusPunctured2D →
        ∀ w : BoundaryS1, dist (q, w) p₀ < r_p →
          ∀ ε : ℝ, 0 < ε → ε ≤ ε_p →
            torusThickMap q.1.1 q.2.1 ((1 + ε) • w.1) ∈ UG ∧
            G (torusThickMap q.1.1 q.2.1 ((1 + ε) • w.1)) ∉ F '' (euc2ProdToEuc4 '' (A_closed ×ˢ ClosedD2)) := by
  classical
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_closed ×ˢ ClosedD2)
  have hKret_cpt : IsCompact K_ret :=
    (hA_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hFKret_cl : IsClosed (F '' K_ret) :=
    (hKret_cpt.image_of_continuousOn (hF_cd.continuousOn.mono hF_dom)).isClosed
  have hseam_UF : ∀ (z : BoundaryS1) (v : Euc 2), ‖v‖ ≤ 1 →
      euc2ProdToEuc4 (u_c + δ_c • z.1, v) ∈ UF ∧
      F (euc2ProdToEuc4 (u_c + δ_c • z.1, v)) =
        G (torusThickMap (seamParam z).1.1.1 (seamParam z).1.2.1 v) := fun z v hv =>
    ⟨hF_dom ⟨(u_c + δ_c • z.1, v), ⟨hseam_in_A z, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩, hseam_glue z v hv⟩
  let mkT_s : ((BoundaryS1 × BoundaryS1) × BoundaryS1) × ℝ → Euc4 :=
    fun p => torusThickMap p.1.1.1.1 p.1.1.2.1 ((1 + p.2) • p.1.2.1)
  have hmkT_s_cont : Continuous mkT_s :=
    s32c_torusThickMap_continuous.comp
      ((((continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp continuous_fst)))).prodMk
        ((continuous_const.add continuous_snd).smul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))))
  rcases p₀ with ⟨⟨θ₀, φ₀⟩, w₀⟩
  suffices ∃ r_p ε_p : ℝ, 0 < r_p ∧ 0 < ε_p ∧
      ∀ q : BoundaryS1 × BoundaryS1, q ∈ torusPunctured2D →
        ∀ w : BoundaryS1, dist (q, w) ((θ₀, φ₀), w₀) < r_p →
          ∀ ε : ℝ, 0 < ε → ε ≤ ε_p →
            torusThickMap q.1.1 q.2.1 ((1 + ε) • w.1) ∈ UG ∧
            G (torusThickMap q.1.1 q.2.1 ((1 + ε) • w.1)) ∉ F '' K_ret from this
  · have hq₀ : (θ₀, φ₀) ∈ torusPunctured2D := hp₀
    have hw0_1 : ‖w₀.1‖ = 1 := norm_eq_one_of_boundaryS1 w₀
    let zG₀ : Euc4 := torusThickMap θ₀.1 φ₀.1 w₀.1
    have hzG₀_mod : zG₀ ∈ modelPuncturedTorus4D :=
      ⟨((θ₀, φ₀), ⟨w₀.1, mem_closedBall_zero_iff.mpr hw0_1.le⟩), ⟨hq₀, Set.mem_univ _⟩, rfl⟩
    by_cases hbdry : (θ₀, φ₀) ∈ torusPuncturedBdry
    · let z_s : BoundaryS1 := seamParam.symm ⟨(θ₀, φ₀), hbdry⟩
      have hsp_eq : (seamParam z_s).1 = (θ₀, φ₀) := congrArg Subtype.val (seamParam.apply_symm_apply _)
      let u_s : Euc 2 := u_c + δ_c • z_s.1
      let zF₀ : Euc4 := euc2ProdToEuc4 (u_s, w₀.1)
      have hzF₀_Kret : zF₀ ∈ K_ret := ⟨(u_s, w₀.1), ⟨hseam_in_A z_s, mem_closedBall_zero_iff.mpr hw0_1.le⟩, rfl⟩
      have hFG_eq : F zF₀ = G zG₀ := by
        have h := hseam_glue z_s w₀.1 hw0_1.le
        rw [show (seamParam z_s).1.1.1 = θ₀.1 from congrArg (fun p => p.1.1) hsp_eq,
            show (seamParam z_s).1.2.1 = φ₀.1 from congrArg (fun p => p.2.1) hsp_eq] at h
        exact h
      obtain ⟨t_max, htmax0, htmax_A⟩ := hstrip_rad z_s
      have hbase_out : ∀ t : ℝ, 0 < t → t ≤ t_max → ∀ v : Euc 2, ‖v‖ < 1 →
          euc2ProdToEuc4 (u_c + (δ_c + t) • z_s.1, v) ∈ UF ∧
          F (euc2ProdToEuc4 (u_c + (δ_c + t) • z_s.1, v)) ∉ G '' modelPuncturedTorus4D := fun t ht0 htt v hv => by
        have hzK : euc2ProdToEuc4 (u_c + (δ_c + t) • z_s.1, v) ∈ K_ret :=
          ⟨(u_c + (δ_c + t) • z_s.1, v), ⟨htmax_A t ht0 htt, mem_closedBall_zero_iff.mpr hv.le⟩, rfl⟩
        refine ⟨hF_dom hzK, fun hGmem => ?_⟩
        have hinter := hbase_inter ⟨⟨_, hzK, rfl⟩, hGmem⟩
        rcases hinter with ⟨_, ⟨⟨u', v'⟩, ⟨⟨hu'A, hu'eq⟩, hv'⟩, rfl⟩, hEq⟩
        have hzinj := hF_inj ⟨(u', v'), ⟨hu'A, hv'⟩, rfl⟩ hzK hEq
        have hu_eq : u' = u_c + (δ_c + t) • z_s.1 := by
          have := congrArg (fun q => (euc4ToEuc2Prod q).1) hzinj
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
        rw [hu_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 z_s, mul_one] at hu'eq
        linarith
      obtain ⟨phG, U_G_good, _, hzG_phG, hphG_app, hUGg_open, hzG₀_UGg, hUGg_sub, _, _, _,
        hQF_cd, _, _, _, hLQ_neg⟩ :=
        s32c_seam_local_QF_NF_derivs hUF_open hUG_open hF_cd hG_cd hF_bij hG_bij hG_dom hrG0 hrG_inj
          seamParam hδc0 hseam_UF z_s w₀ htmax0 hbase_out
      have hzG₀_eq : torusThickMap (seamParam z_s).1.1.1 (seamParam z_s).1.2.1 w₀.1 = zG₀ := by
        rw [show (seamParam z_s).1.1.1 = θ₀.1 from congrArg (fun p => p.1.1) hsp_eq,
            show (seamParam z_s).1.2.1 = φ₀.1 from congrArg (fun p => p.2.1) hsp_eq]
      rw [hzG₀_eq] at hzG_phG hzG₀_UGg
      let e := chartAt Euc4 (F zF₀)
      let τ : Euc4 → Euc4 := fun z => phG.symm (e (F z))
      let QF : Euc4 → ℝ := fun z => r2bTorusQ (τ z)
      let LQ : Euc4 →L[ℝ] ℝ := fderiv ℝ QF zF₀
      let a : ℝ := -(LQ (euc2ProdToEuc4 (z_s.1, 0)))
      have ha0 : 0 < a := by dsimp only [a]; linarith
      have hQ_st := (Asymptotics.isLittleO_iff.mp (hQF_cd.hasStrictFDerivAt_fderiv (by simp)).isLittleO) (show 0 < a / 4 by positivity)
      rw [Metric.eventually_nhds_iff] at hQ_st
      obtain ⟨r_Q, hrQ0, hrQ⟩ := hQ_st
      have hsp_cont : Continuous (fun p : BoundaryS1 × Euc 2 =>
          torusThickMap (seamParam p.1).1.1.1 (seamParam p.1).1.2.1 p.2) := by
        have h1 : Continuous (fun p : BoundaryS1 × Euc 2 => (seamParam p.1).1) :=
          continuous_subtype_val.comp (seamParam.continuous.comp continuous_fst)
        exact s32c_torusThickMap_continuous.comp
          ((((continuous_subtype_val.comp (continuous_fst.comp h1)).prodMk
            (continuous_subtype_val.comp (continuous_snd.comp h1))).prodMk continuous_snd))
      obtain ⟨r_sp, hrsp0, hrsp⟩ :=
        Metric.isOpen_iff.mp (phG.open_source.preimage hsp_cont) (z_s, w₀.1)
          (show torusThickMap (seamParam z_s).1.1.1 (seamParam z_s).1.2.1 w₀.1 ∈ phG.source by
            rw [hzG₀_eq]; exact hzG_phG)
      let r_F : ℝ := min (min (r_Q / 4) (r_sp / 2)) (min (r_sp * δ_c / 4) (a * δ_c / (16 * (‖LQ‖ + 1))))
      have hrF0 : 0 < r_F := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
      have hfar_cpt : IsCompact (F '' (K_ret \ Metric.ball zF₀ r_F)) :=
        (hKret_cpt.diff Metric.isOpen_ball).image_of_continuousOn (hF_cd.continuousOn.mono (sdiff_subset.trans hF_dom))
      have hGz₀_nfar : G zG₀ ∉ F '' (K_ret \ Metric.ball zF₀ r_F) := by
        rintro ⟨z, ⟨hzK, hzNB⟩, hEq⟩
        exact hzNB (hF_inj hzK hzF₀_Kret (hEq.trans hFG_eq.symm) ▸ Metric.mem_ball_self hrF0)
      let W_G : Set Euc4 := U_G_good ∩ (UG ∩ G ⁻¹' (F '' (K_ret \ Metric.ball zF₀ r_F))ᶜ)
      have hWG_open : IsOpen W_G :=
        hUGg_open.inter (hG_cd.continuousOn.isOpen_inter_preimage hUG_open hfar_cpt.isClosed.isOpen_compl)
      have hmkT0 : mkT_s (((θ₀, φ₀), w₀), 0) = zG₀ := by simp [mkT_s, zG₀]
      obtain ⟨r_tot, hrtot0, hrtot⟩ :=
        Metric.isOpen_iff.mp (hWG_open.preimage hmkT_s_cont) (((θ₀, φ₀), w₀), 0)
          (show mkT_s (((θ₀, φ₀), w₀), 0) ∈ W_G by rw [hmkT0]; exact ⟨hzG₀_UGg, hG_dom hzG₀_mod, hGz₀_nfar⟩)
      refine ⟨r_tot, min (r_tot / 2) (1 / 2), hrtot0, lt_min (half_pos hrtot0) (by norm_num),
        fun q hq w hdist ε hε0 hεle => ?_⟩
      have hε_lt : ε < r_tot := (hεle.trans (min_le_left _ _)).trans_lt (half_lt_self hrtot0)
      have hmem_WG : torusThickMap q.1.1 q.2.1 ((1 + ε) • w.1) ∈ W_G := by
        change mkT_s ((q, w), ε) ∈ W_G
        refine hrtot ?_
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨hdist, by simpa [Real.dist_eq, abs_of_pos hε0] using hε_lt⟩
      refine ⟨hmem_WG.2.1, fun hFK => ?_⟩
      rcases hFK with ⟨zF, hzFK, hEq⟩
      have hzF_ball : zF ∈ Metric.ball zF₀ r_F := by
        by_contra hNB; exact hmem_WG.2.2 ⟨zF, ⟨hzFK, hNB⟩, hEq⟩
      rcases hzFK with ⟨⟨u, v⟩, ⟨huA, hv1⟩, rfl⟩
      have hu_ge : δ_c ≤ ‖u - u_c‖ := hA_out u huA
      have hu_pos : 0 < ‖u - u_c‖ := lt_of_lt_of_le hδc0 hu_ge
      let z_dir : BoundaryS1 := ⟨‖u - u_c‖⁻¹ • (u - u_c), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']⟩
      let t : ℝ := ‖u - u_c‖ - δ_c
      have ht0 : 0 ≤ t := by dsimp only [t]; linarith
      let zF_seam : Euc4 := euc2ProdToEuc4 (u_c + δ_c • z_dir.1, v)
      have hd_rF : ‖u - u_s‖ < r_F ∧ ‖v - w₀.1‖ < r_F := by
        have hd : ‖euc2ProdToEuc4 (u, v) - zF₀‖ < r_F := by simpa [Metric.mem_ball, dist_eq_norm] using hzF_ball
        have hsub : euc2ProdToEuc4 (u, v) - zF₀ = euc2ProdToEuc4 (u - u_s, v - w₀.1) := by
          ext i; fin_cases i <;> simp [zF₀, euc2ProdToEuc4]
        rw [hsub] at hd
        exact ⟨(s32c_norm_fst_le_euc2Prod _ _).trans_lt hd, (s32c_norm_snd_le_euc2Prod _ _).trans_lt hd⟩
      have ht_le : t ≤ ‖u - u_s‖ := by
        have htri := norm_sub_norm_le (u - u_c) (u_s - u_c)
        have hus_d : ‖u_s - u_c‖ = δ_c := by
          dsimp only [u_s]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδc0.le, norm_eq_one_of_boundaryS1 z_s, mul_one]
        rw [show (u - u_c) - (u_s - u_c) = u - u_s by abel, hus_d] at htri; dsimp only [t]; linarith
      have hu_seam_dist : ‖(u_c + δ_c • z_dir.1) - u_s‖ < 2 * r_F := by
        have hu_eq : u = u_c + (δ_c + t) • z_dir.1 := by
          dsimp only [t, z_dir]; rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul, add_sub_cancel]
        have hnt : ‖u - (u_c + δ_c • z_dir.1)‖ = t := by
          rw [show u - (u_c + δ_c • z_dir.1) = t • z_dir.1 by rw [hu_eq]; module,
            norm_smul, Real.norm_of_nonneg ht0, norm_eq_one_of_boundaryS1 z_dir, mul_one]
        calc ‖(u_c + δ_c • z_dir.1) - u_s‖
            ≤ ‖(u_c + δ_c • z_dir.1) - u‖ + ‖u - u_s‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = t + ‖u - u_s‖ := by rw [norm_sub_rev, hnt]
          _ < 2 * r_F := by linarith [hd_rF.1]
      have hzdir_dist : ‖z_dir.1 - z_s.1‖ < 2 * r_F / δ_c := by
        have hsm : δ_c • (z_dir.1 - z_s.1) = (u_c + δ_c • z_dir.1) - u_s := by dsimp only [u_s]; module
        have h1 : δ_c * ‖z_dir.1 - z_s.1‖ < 2 * r_F := by
          have := congrArg norm hsm; rw [norm_smul, Real.norm_of_nonneg hδc0.le] at this; linarith
        rwa [lt_div_iff₀ hδc0, mul_comm]
      have hτ_val : τ (euc2ProdToEuc4 (u, v)) = torusThickMap q.1.1 q.2.1 ((1 + ε) • w.1) := by
        dsimp only [τ]; rw [hEq, ← hphG_app _ (hUGg_sub hmem_WG.1).1.1.1.1]
        exact phG.left_inv (hUGg_sub hmem_WG.1).1.1.1.1
      have hzseam_phG : torusThickMap (seamParam z_dir).1.1.1 (seamParam z_dir).1.2.1 v ∈ phG.source := by
        have hmem_sp : (z_dir, v) ∈ Metric.ball (z_s, w₀.1) r_sp := by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          have hrF_sp : r_F ≤ r_sp * δ_c / 4 := (min_le_right _ _).trans (min_le_left _ _)
          have hrF_sp2 : r_F ≤ r_sp / 2 := (min_le_left _ _).trans (min_le_right _ _)
          constructor
          · change dist z_dir.1 z_s.1 < r_sp; rw [dist_eq_norm]
            exact hzdir_dist.trans (by rw [div_lt_iff₀ hδc0]; nlinarith)
          · rw [dist_eq_norm]; linarith [hd_rF.2]
        exact hrsp hmem_sp
      have hτ_seam : τ zF_seam = torusThickMap (seamParam z_dir).1.1.1 (seamParam z_dir).1.2.1 v := by
        dsimp only [τ, zF_seam]; rw [hseam_glue z_dir v (mem_closedBall_zero_iff.mp hv1), ← hphG_app _ hzseam_phG]
        exact phG.left_inv hzseam_phG
      have hv1_le : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv1
      have hU_seam := r2bTorusUnpack_torusThickMap (θ := (seamParam z_dir).1.1) (φ := (seamParam z_dir).1.2)
        (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le v (0 : Fin 2)).trans hv1_le); linarith)
        (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le v (1 : Fin 2)).trans hv1_le); linarith)
      have hQF_seam : QF zF_seam = 1 / 16 := by
        change r2bTorusQ (τ zF_seam) = 1 / 16; rw [hτ_seam]; unfold r2bTorusQ
        rw [hU_seam.2.2.1, hU_seam.2.2.2]; exact (seamParam z_dir).2
      have hw1 : ‖w.1‖ = 1 := norm_eq_one_of_boundaryS1 w
      have hε_half : ε ≤ 1 / 2 := hεle.trans (min_le_right _ _)
      have hU_q := r2bTorusUnpack_torusThickMap (θ := q.1) (φ := q.2) (v := (1 + ε) • w.1)
        (by have h1 : |(1 + ε) * w.1 0| ≤ 1 + ε := by
              rw [abs_mul, abs_of_pos (by linarith)]
              have := (PiLp.norm_apply_le w.1 (0 : Fin 2)).trans hw1.le
              rw [Real.norm_eq_abs] at this; nlinarith
            change -4 < (1 + ε) * w.1 0; linarith [(abs_le.mp h1).1])
        (by have h1 : |(1 + ε) * w.1 1| ≤ 1 + ε := by
              rw [abs_mul, abs_of_pos (by linarith)]
              have := (PiLp.norm_apply_le w.1 (1 : Fin 2)).trans hw1.le
              rw [Real.norm_eq_abs] at this; nlinarith
            change -4 < (1 + ε) * w.1 1; linarith [(abs_le.mp h1).1])
      have hQF_val : QF (euc2ProdToEuc4 (u, v)) = ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 := by
        change r2bTorusQ (τ (euc2ProdToEuc4 (u, v))) = _; rw [hτ_val]; unfold r2bTorusQ
        rw [hU_q.2.2.1, hU_q.2.2.2]
      by_cases ht_zero : t = 0
      · have hu_eq : u = u_c + δ_c • z_dir.1 := by
          have : ‖u - u_c‖ = δ_c := by dsimp only [t] at ht_zero; linarith
          dsimp only [z_dir]; rw [this, smul_smul, mul_inv_cancel₀ hδc0.ne', one_smul, add_sub_cancel]
        have hV_eq := congrArg (fun z => r2bTorusUnpackV (τ z)) (show euc2ProdToEuc4 (u, v) = zF_seam by dsimp only [zF_seam]; rw [hu_eq])
        rw [hτ_val, hτ_seam, hU_q.2.1, hU_seam.2.1] at hV_eq
        have hn1 : ‖(1 + ε) • w.1‖ = 1 + ε := by rw [norm_smul, Real.norm_of_nonneg (by linarith), hw1, mul_one]
        rw [hV_eq] at hn1; linarith
      · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
        have hrF_rQ : r_F ≤ r_Q / 4 := (min_le_left _ _).trans (min_le_left _ _)
        have hzseam_dist : dist zF_seam zF₀ < r_Q := by
          rw [dist_eq_norm, show zF_seam - zF₀ = euc2ProdToEuc4 ((u_c + δ_c • z_dir.1) - u_s, v - w₀.1) by
            ext i; fin_cases i <;> simp [zF_seam, zF₀, euc2ProdToEuc4]]
          linarith [s32c_norm_euc2Prod_le_add ((u_c + δ_c • z_dir.1) - u_s) (v - w₀.1), hd_rF.2]
        have hpairQ2 : dist (euc2ProdToEuc4 (u, v), zF_seam) (zF₀, zF₀) < r_Q := by
          rw [Prod.dist_eq, max_lt_iff]; exact ⟨(Metric.mem_ball.mp hzF_ball).trans_le (by linarith), hzseam_dist⟩
        have hQ_err := hrQ hpairQ2
        dsimp only at hQ_err
        have hdiff_eq : euc2ProdToEuc4 (u, v) - zF_seam = t • euc2ProdToEuc4 (z_dir.1, 0) := by
          have hu_eq : u = u_c + (δ_c + t) • z_dir.1 := by
            dsimp only [t, z_dir]; rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul, add_sub_cancel]
          rw [hu_eq]; ext i; fin_cases i <;> simp [zF_seam, euc2ProdToEuc4] <;> ring
        have hdiff_norm : ‖euc2ProdToEuc4 (u, v) - zF_seam‖ = t := by
          rw [hdiff_eq, norm_smul, Real.norm_of_nonneg ht0, s32c_norm_euc2Prod_zero_right,
            norm_eq_one_of_boundaryS1 z_dir, mul_one]
        have hLQ_dir : LQ (euc2ProdToEuc4 (z_dir.1, 0)) ≤ -(3 / 4 : ℝ) * a := by
          have hsp : euc2ProdToEuc4 (z_dir.1, (0 : Euc 2)) =
              euc2ProdToEuc4 (z_s.1, 0) + euc2ProdToEuc4 (z_dir.1 - z_s.1, 0) := by
            ext i; fin_cases i <;> simp [euc2ProdToEuc4]
          rw [hsp, map_add]
          have hbd : |LQ (euc2ProdToEuc4 (z_dir.1 - z_s.1, 0))| ≤ ‖LQ‖ * ‖z_dir.1 - z_s.1‖ := by
            rw [← Real.norm_eq_abs]
            exact (LQ.le_opNorm _).trans (by rw [s32c_norm_euc2Prod_zero_right])
          have hrF_a : r_F ≤ a * δ_c / (16 * (‖LQ‖ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
          have hmul_le : ‖LQ‖ * ‖z_dir.1 - z_s.1‖ ≤ a / 4 := by
            have h1 : 2 * r_F / δ_c ≤ a / (8 * (‖LQ‖ + 1)) := by
              rw [div_le_div_iff₀ hδc0 (by positivity)]
              linarith [(le_div_iff₀ (by positivity)).mp hrF_a]
            have h3 := mul_le_mul_of_nonneg_left (hzdir_dist.le.trans h1) (norm_nonneg LQ)
            have h4 : ‖LQ‖ * (a / (8 * (‖LQ‖ + 1))) ≤ a / 4 := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [norm_nonneg LQ]
            exact h3.trans h4
          have hLQs : LQ (euc2ProdToEuc4 (z_s.1, 0)) = -a := by dsimp only [a]; ring
          linarith [(abs_le.mp hbd).2]
        have hQ_abs : |QF (euc2ProdToEuc4 (u, v)) - 1 / 16 - t * LQ (euc2ProdToEuc4 (z_dir.1, 0))| ≤ (a / 4) * t := by
          rw [← hQF_seam, ← smul_eq_mul, ← map_smul, ← hdiff_eq, ← hdiff_norm]
          exact Real.norm_eq_abs _ ▸ hQ_err
        have hQF_lt : QF (euc2ProdToEuc4 (u, v)) < 1 / 16 := by nlinarith [(abs_le.mp hQ_abs).2]
        have hQF_ge : 1 / 16 ≤ QF (euc2ProdToEuc4 (u, v)) := by rw [hQF_val]; exact hq
        linarith
    · -- Interior torus case `(θ₀, φ₀) ∉ torusPuncturedBdry`!
      have hGz₀_nF : G zG₀ ∉ F '' K_ret := by
        intro hmem
        have hinter := hbase_inter ⟨hmem, ⟨zG₀, hzG₀_mod, rfl⟩⟩
        rcases hinter with ⟨_, ⟨⟨u, v⟩, ⟨⟨huA, hueq⟩, hv1⟩, rfl⟩, hEq⟩
        let z_dir : BoundaryS1 := ⟨δ_c⁻¹ • (u - u_c), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδc0.le),
            hueq, inv_mul_cancel₀ hδc0.ne']⟩
        have hu_eq : u_c + δ_c • z_dir.1 = u := by
          dsimp only [z_dir]; rw [smul_smul, mul_inv_cancel₀ hδc0.ne', one_smul, add_sub_cancel]
        have hgl : F (euc2ProdToEuc4 (u, v)) =
            G (torusThickMap (seamParam z_dir).1.1.1 (seamParam z_dir).1.2.1 v) := by
          rw [← hu_eq]; exact hseam_glue z_dir v (mem_closedBall_zero_iff.mp hv1)
        have hT_mod : torusThickMap (seamParam z_dir).1.1.1 (seamParam z_dir).1.2.1 v ∈ modelPuncturedTorus4D :=
          ⟨((seamParam z_dir).1, ⟨v, hv1⟩), ⟨show (1 / 16 : ℝ) ≤ _ from (seamParam z_dir).2.ge, Set.mem_univ _⟩, rfl⟩
        have hz_eq := hG_inj hzG₀_mod hT_mod (hEq.symm.trans hgl)
        have hv1_le : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv1
        have hU1 := r2bTorusUnpack_torusThickMap (θ := θ₀) (φ := φ₀)
          (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le w₀.1 (0 : Fin 2)).trans hw0_1.le); linarith)
          (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le w₀.1 (1 : Fin 2)).trans hw0_1.le); linarith)
        have hU2 := r2bTorusUnpack_torusThickMap (θ := (seamParam z_dir).1.1) (φ := (seamParam z_dir).1.2)
          (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le v (0 : Fin 2)).trans hv1_le); linarith)
          (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le v (1 : Fin 2)).trans hv1_le); linarith)
        have hθ_eq : θ₀ = (seamParam z_dir).1.1 := Subtype.ext (by
          have := congrArg r2bTorusUnpackTheta hz_eq; rwa [hU1.2.2.1, hU2.2.2.1] at this)
        have hφ_eq : φ₀ = (seamParam z_dir).1.2 := Subtype.ext (by
          have := congrArg r2bTorusUnpackPhi hz_eq; rwa [hU1.2.2.2, hU2.2.2.2] at this)
        exact hbdry (by rw [hθ_eq, hφ_eq]; exact (seamParam z_dir).2)
      let W_G : Set Euc4 := UG ∩ G ⁻¹' (F '' K_ret)ᶜ
      have hWG_open : IsOpen W_G := hG_cd.continuousOn.isOpen_inter_preimage hUG_open hFKret_cl.isOpen_compl
      have hmkT0 : mkT_s (((θ₀, φ₀), w₀), 0) = zG₀ := by simp [mkT_s, zG₀]
      obtain ⟨r_tot, hrtot0, hrtot⟩ :=
        Metric.isOpen_iff.mp (hWG_open.preimage hmkT_s_cont) (((θ₀, φ₀), w₀), 0)
          (show mkT_s (((θ₀, φ₀), w₀), 0) ∈ W_G by rw [hmkT0]; exact ⟨hG_dom hzG₀_mod, hGz₀_nF⟩)
      refine ⟨r_tot, r_tot / 2, hrtot0, half_pos hrtot0, fun q _ w hdist ε hε0 hεle => ?_⟩
      change mkT_s ((q, w), ε) ∈ W_G
      refine hrtot ?_
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hdist, by simpa [Real.dist_eq, abs_of_pos hε0] using hεle.trans_lt (half_lt_self hrtot0)⟩

set_option maxHeartbeats 600000 in
/-- **Universal Torus Normal-Shell Base Clearance (`s32c_torus_normal_shell_avoids_base`)**:
Proves `∃ ε_nb > 0` such that for ALL `(θ, φ) ∈ torusPunctured2D`, ALL `w : BoundaryS1`, and ALL
`0 < ε ≤ ε_nb`, `G (torusThickMap θ φ ((1 + ε) • w)) ∉ F '' (euc2ProdToEuc4 '' (A_closed ×ˢ ClosedD2))`! -/
theorem s32c_torus_normal_shell_avoids_base
    {F G : Euc4 → M} {UF UG : Set Euc4}
    (hUF_open : IsOpen UF) (hUG_open : IsOpen UG)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hF_bij : ∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    {A_closed : Set (Euc 2)} (hA_cpt : IsCompact A_closed)
    (hF_dom : euc2ProdToEuc4 '' (A_closed ×ˢ ClosedD2) ⊆ UF)
    (hF_inj : Set.InjOn F (euc2ProdToEuc4 '' (A_closed ×ˢ ClosedD2)))
    (hG_dom : modelPuncturedTorus4D ⊆ UG)
    (hG_inj : Set.InjOn G modelPuncturedTorus4D)
    (seamParam : BoundaryS1 ≃ₜ torusPuncturedBdry)
    {u_c : Euc 2} {δ_c : ℝ} (hδc0 : 0 < δ_c)
    (hA_out : ∀ u ∈ A_closed, δ_c ≤ ‖u - u_c‖)
    (hseam_in_A : ∀ z : BoundaryS1, u_c + δ_c • z.1 ∈ A_closed)
    (hseam_glue : ∀ (z : BoundaryS1) (v : Euc 2), ‖v‖ ≤ 1 →
      F (euc2ProdToEuc4 (u_c + δ_c • z.1, v)) =
        G (torusThickMap (seamParam z).1.1.1 (seamParam z).1.2.1 v))
    (hbase_inter : (F '' (euc2ProdToEuc4 '' (A_closed ×ˢ ClosedD2))) ∩ (G '' modelPuncturedTorus4D) ⊆
      F '' (euc2ProdToEuc4 '' ({u ∈ A_closed | ‖u - u_c‖ = δ_c} ×ˢ ClosedD2)))
    (hstrip_rad : ∀ z : BoundaryS1, ∃ t_max > 0, ∀ t : ℝ, 0 < t → t ≤ t_max →
      u_c + (δ_c + t) • z.1 ∈ A_closed) :
    ∃ ε_nb : ℝ, 0 < ε_nb ∧
      ∀ (q : BoundaryS1 × BoundaryS1), q ∈ torusPunctured2D →
        ∀ (w : BoundaryS1) (ε : ℝ), 0 < ε → ε ≤ ε_nb →
          torusThickMap q.1.1 q.2.1 ((1 + ε) • w.1) ∈ UG ∧
          G (torusThickMap q.1.1 q.2.1 ((1 + ε) • w.1)) ∉ F '' (euc2ProdToEuc4 '' (A_closed ×ˢ ClosedD2)) := by
  classical
  obtain ⟨r_G, hrG0, _, hrG_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUG_open s32c_isCompact_modelPuncturedTorus4D hG_dom hG_cd hG_bij hG_inj
  let S_euc : Set ((Euc 2 × Euc 2) × Euc 2) :=
    {p | ‖p.1.1‖ = 1 ∧ ‖p.1.2‖ = 1 ∧ ‖p.2‖ = 1 ∧
      (1 / 16 : ℝ) ≤ ‖p.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2 - torusBaseE0‖ ^ 2}
  have hSeuc_cpt : IsCompact S_euc := by
    have hbox : IsCompact (((Metric.closedBall (0 : Euc 2) 1) ×ˢ (Metric.closedBall (0 : Euc 2) 1)) ×ˢ
        (Metric.closedBall (0 : Euc 2) 1)) :=
      ((isCompact_closedBall (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) 1)).prod
        (isCompact_closedBall (0 : Euc 2) 1)
    have hcl : IsClosed S_euc :=
      ((isClosed_eq (continuous_fst.comp continuous_fst).norm continuous_const).inter
        ((isClosed_eq (continuous_snd.comp continuous_fst).norm continuous_const).inter
          ((isClosed_eq continuous_snd.norm continuous_const).inter
            (isClosed_le continuous_const
              ((((continuous_fst.comp continuous_fst).sub continuous_const).norm.pow 2).add
                (((continuous_snd.comp continuous_fst).sub continuous_const).norm.pow 2))))))
    exact hbox.of_isClosed_subset hcl fun p hp =>
      ⟨⟨mem_closedBall_zero_iff.mpr hp.1.le, mem_closedBall_zero_iff.mpr hp.2.1.le⟩,
       mem_closedBall_zero_iff.mpr hp.2.2.1.le⟩
  have hloc_euc : ∀ p₀ : (Euc 2 × Euc 2) × Euc 2,
      ∃ r_p ε_p : ℝ, 0 < r_p ∧ 0 < ε_p ∧
        ∀ (q : BoundaryS1 × BoundaryS1), q ∈ torusPunctured2D →
          ∀ (w : BoundaryS1), dist ((q.1.1, q.2.1), w.1) p₀ < r_p →
            ∀ (ε : ℝ), 0 < ε → ε ≤ ε_p →
              torusThickMap q.1.1 q.2.1 ((1 + ε) • w.1) ∈ UG ∧
              G (torusThickMap q.1.1 q.2.1 ((1 + ε) • w.1)) ∉ F '' (euc2ProdToEuc4 '' (A_closed ×ˢ ClosedD2)) := by
    intro p₀
    by_cases hp₀ : p₀ ∈ S_euc
    · let q₀ : BoundaryS1 × BoundaryS1 :=
        (⟨p₀.1.1, mem_sphere_zero_iff_norm.mpr hp₀.1⟩, ⟨p₀.1.2, mem_sphere_zero_iff_norm.mpr hp₀.2.1⟩)
      let w₀ : BoundaryS1 := ⟨p₀.2, mem_sphere_zero_iff_norm.mpr hp₀.2.2.1⟩
      obtain ⟨r_p, ε_p, hrp0, hεp0, hprop⟩ :=
        s32c_torus_normal_shell_avoids_base_loc hUF_open hUG_open hF_cd hG_cd hF_bij hG_bij
          hA_cpt hF_dom hF_inj hG_dom hG_inj seamParam hδc0 hA_out hseam_in_A hseam_glue
          hbase_inter hstrip_rad hrG0 hrG_inj (q₀, w₀) hp₀.2.2.2
      exact ⟨r_p, ε_p, hrp0, hεp0, fun q hq w hdist ε hε0 hεle =>
        hprop q hq w (by simpa [q₀, w₀, Prod.dist_eq, Subtype.dist_eq] using hdist) ε hε0 hεle⟩
    · obtain ⟨r_out, hrout0, hrout⟩ := Metric.isOpen_iff.mp hSeuc_cpt.isClosed.isOpen_compl p₀ hp₀
      exact ⟨r_out, 1, hrout0, zero_lt_one, fun q hq w hdist => absurd
        ⟨norm_eq_one_of_boundaryS1 q.1, norm_eq_one_of_boundaryS1 q.2, norm_eq_one_of_boundaryS1 w, hq⟩
        (hrout (Metric.mem_ball.mpr hdist))⟩
  choose r_p ε_p hrp0 hεp0 hloc_p using hloc_euc
  obtain ⟨S_fin, hScov⟩ := hSeuc_cpt.elim_finite_subcover
    (fun p₀ => Metric.ball p₀ (r_p p₀)) (fun _ => Metric.isOpen_ball)
    (fun p _ => Set.mem_iUnion.mpr ⟨p, Metric.mem_ball_self (hrp0 p)⟩)
  have hS_ne : S_fin.Nonempty := by
    by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
    have hmem : ((s32cOrthoS1.1, s32cOrthoS1.1), s32cOrthoS1.1) ∈ S_euc :=
      ⟨norm_eq_one_of_boundaryS1 _, norm_eq_one_of_boundaryS1 _, norm_eq_one_of_boundaryS1 _,
       s32c_ortho_mem_torusPunctured2D_left s32cOrthoS1⟩
    have := hScov hmem; simp [hE] at this
  obtain ⟨p_min, _, hp_min⟩ := S_fin.exists_min_image ε_p hS_ne
  refine ⟨ε_p p_min, hεp0 p_min, fun q hq w ε hε0 hεle => ?_⟩
  have hmem : ((q.1.1, q.2.1), w.1) ∈ S_euc :=
    ⟨norm_eq_one_of_boundaryS1 q.1, norm_eq_one_of_boundaryS1 q.2, norm_eq_one_of_boundaryS1 w, hq⟩
  rcases Set.mem_iUnion₂.mp (hScov hmem) with ⟨p₀, hp₀, hball⟩
  exact hloc_p p₀ q hq w (Metric.mem_ball.mp hball) ε hε0 (hεle.trans (hp_min p₀ hp₀))

end SeamClearance

#print axioms s32c_trimmed_torus_transverse_pushdown_cap
#print axioms s32c_seam_local_QF_NF_derivs
#print axioms s32c_seam_radial_strip_avoids_torus
#print axioms s32c_torus_normal_shell_avoids_base

end Poincare4DModern.Core
