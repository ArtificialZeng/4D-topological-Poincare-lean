import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusGeom2B_03_WideShellTubing4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusClose3_04A_CapMoveAndPushOff

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Genuine 4D Geometric Producer — Module 04: BKKPR Prop. 16.2 Steps 2 & 3 4D Engines
(`BKKPR15_16Stage4_SwarmTorusGeom2B_04_Round1CassonStep2`)

Genuine 4D geometric topology engines for BKKPR Proposition 16.2 Steps 2 and 3 (pp. 233–236),
composing our hot compiled 4D Whitney, tubing, cap-move, and arc-routing infrastructure with ZERO
opaque stacking:

1. **`swarm_geom2B_tube_whitney_off_target_4d`** (Step 2A — Filled Whitney Disc Multi-Hit Tubing):
   Composes `close3_tube_whitney_disc_along_charts` (`Close3_03B`) + `close3_tubed_core_avoids_target`
   (`Close3_03B`) + `modelFramedTube4D_core_avoids_axis` to tube a filled framed Whitney disc `W`
   into dual spheres `g j` (e.g. Stage-1 first spheres) so that its spliced core avoids BOTH target
   Stage-1 surfaces `S_avoid` AND any compact external obstacle `S_ext ⊆ ⋂ j, C_avoid j` avoided by
   the guiding sheets.
2. **`swarm_geom2B_cancel_cap_pair_4d`** (Step 2B — Framed Two-Scale Whitney Move + Smooth Cap Patch):
   Composes `whitney_move_twoScale_core_full_guides_with_homotopy_4d` (`Stage3TwoScaleMoveFullGuides4D`)
   + `close3_replaceCapByMovedPatch4D` (`Close3_04A`) directly on a `SmoothCap4D b_A`, proving full
   4D Jacobian regularity of the reparametrized cap chart `f_B = A₀.disc.extMap ∘ (φ_A × id)` via the
   chain rule, cancelling `{x_+, x_-}` across `parabSheetF`, preserving `{1/2 ≤ ‖p.1‖}` verbatim, and
   transferring algebraic balance and triple-point-freeness directly onto the updated cap `A₀'`.
3. **`geom2B_exists_local_pullback_germ` & `swarm_geom2B_wideShellRoute_of_guideChart_4d`**
   (Step 3 — 4D IFT Transverse Guide-Strip Route Constructor):
   Uses `HasStrictFDerivAt.localInverse` + `tube4d_transverse_fst_block_bij` (`SwarmTorusTube4D_ArcRouting`)
   + `torusChordMap_bijective_fderiv` (`Close3_01_NeckGlue`) at BOTH ends (`C` and `swarmLiftParTorus`)
   to construct a literal `SwarmGeom2BTransversePunctureRoute Qv hLift C` directly from any smooth
   regular injective 4D guide-strip chart `E` meeting `C` and the fresh parallel torus transversely!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Step2A_WhitneyTubing

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
/-- **BKKPR Prop. 16.2 Step 2A (`swarm_geom2B_tube_whitney_off_target_4d`)**:
Tubes a filled framed Whitney disc `W` along `n` transverse hits `p_hit j` against target surfaces
`S_avoid` into dual spheres `g j` (e.g. first spheres from `swarm_oblig2B_exists_stage1_exactClear_and_firstSpheres`),
certifying simultaneously:
- Smooth regular spliced Whitney immersion `Ψ_new` on `thickening r_W_new parabLens4D` agreeing with
  `W.Ψ_W` on `thickening r_top_new parabLensBdry4D`,
- Full 2D core disjointness from ANY compact external obstacle `S_ext` avoided by `W.wCore`,
  `C_avoid j`, and `g j.core` (zero pipe-axis assumption needed on `S_ext`!), AND
- Full 2D core disjointness from `S_avoid` on ALL of `parabLens2D` when pipe walls stay off `S_avoid`. -/
theorem swarm_geom2B_tube_whitney_off_target_4d
    (orient : SmoothOrientation4D M)
    {r : M → HalfLine} {δ_W : ControlRadius} {K_obs K_fill : Set M} (hK_sub : K_obs ⊆ K_fill)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    (n : ℕ) (p_hit : Fin n → Euc 2)
    (hp_int : ∀ j : Fin n, p_hit j ∈ parabLensInt2D) (hp_inj : Function.Injective p_hit)
    {b_F : Fin n → FramedDiskBoundary M K_obs} (F : ∀ j : Fin n, CInfFramedDisc (b_F j))
    (hF_bij : ∀ j (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((F j).extMap (handleToEuc4 p)) ∘ (F j).extMap) (handleToEuc4 p)))
    (g : Fin n → CInfFramedSphere M K_obs)
    (hg_bij : ∀ j (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((g j).framing (y, v)) ∘ sphereLocalFramedMap4D (g j) y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    (x_start x_end : Fin n → Euc 2)
    (hx_start : ∀ j, x_start j ∈ OpenD2) (hx_end : ∀ j, x_end j ∈ OpenD2) (hx_ne : ∀ j, x_start j ≠ x_end j)
    (Z : Fin n → Set (Euc 2)) (hZ_fin : ∀ j, (Z j).Finite)
    (hx_start_Z : ∀ j, x_start j ∉ Z j) (hx_end_Z : ∀ j, x_end j ∉ Z j)
    (hWF_eq : ∀ j, W.wCore (p_hit j) = discCoreMap4D (F j) (x_start j))
    (hWF_transv : ∀ j, IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (F j)) (p_hit j) (x_start j))
    (u_g : Fin n → SphereS2)
    (hgF_eq : ∀ j, (g j).core (u_g j) = discCoreMap4D (F j) (x_end j))
    (hgF_transv : ∀ j, manifoldTransverseSign4D orient (discCoreMap4D (F j))
      (sphereLocalCoreMap4D (g j) (u_g j)) (x_end j) (sphereLocalCoord4D (u_g j)) ≠ 0)
    (hF_arc_inj : ∀ j (x₁ x₂ : Euc 2), x₁ ∈ OpenD2 \ Z j → x₂ ∈ OpenD2 \ Z j →
      discCoreMap4D (F j) x₁ = discCoreMap4D (F j) x₂ → x₁ = x₂)
    (C_avoid : Fin n → Set M) (hC_cpt : ∀ j, IsCompact (C_avoid j))
    (hC_disj : ∀ j, Disjoint (discCoreMap4D (F j) '' (OpenD2 \ Z j)) (C_avoid j))
    (r_tube_max : Fin n → ℝ) (hr_tube_max : ∀ j, 0 < r_tube_max j)
    (S_ext : Set M)
    (hW_ext : ∀ p ∈ parabLens2D, W.wCore p ∉ S_ext)
    (hC_ext : ∀ j, S_ext ⊆ C_avoid j)
    (hg_ext : ∀ j (u : SphereS2), (g j).core u ∉ S_ext) :
    ∃ (r_W_new r_top_new : ℝ) (Ψ_new : Euc4 → M)
      (K_arc : Fin n → Set (Euc 2)) (r_out : Fin n → ℝ),
      0 < r_W_new ∧ r_W_new ≤ W.r_W ∧
      0 < r_top_new ∧ r_top_new ≤ r_W_new ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_new (Metric.thickening r_W_new parabLens4D) ∧
      (∀ z ∈ Metric.thickening r_W_new parabLens4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ_new z) ∘ Ψ_new) z)) ∧
      (∀ z ∈ Metric.thickening r_top_new parabLensBdry4D, Ψ_new z = W.Ψ_W z) ∧
      (∀ p ∈ parabLens2D, Ψ_new (swarmW04LensLift p) ∉ S_ext) ∧
      (∀ j, IsCompact (K_arc j) ∧ K_arc j ⊆ OpenD2 \ Z j ∧ 0 < r_out j ∧ r_out j ≤ min 1 (r_tube_max j)) ∧
      Ψ_new '' Metric.thickening r_W_new parabLens4D ⊆
        W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∪
          ⋃ j : Fin n, ((F j).extMap '' (euc2ProdToEuc4 '' (K_arc j ×ˢ Metric.ball (0 : Euc 2) (r_out j))) ∪
            Set.range (g j).framing) := by
  obtain ⟨r_W_new, r_top_new, r_e, Ψ_new, b_aux, D₀, D_all, g_m, D, y, ρ_cap, r_out, K_arc,
    hrWn0, hrWn_le, hrtn0, hrtn_le, hre0, hre_le, hΨ_sm, hΨ_bij, hΨ_bdry, hD0, hDall_core,
    hD₀_eq, hy_props, hdisj_cap, hΨ_in, hΨ_out, hDn_out, hgm_props, hSteps, hKarc_props, hΨ_rng⟩ :=
    close3_tube_whitney_disc_along_charts orient hK_sub hρc0 hρc1 hΦ_sm hΦ_inj W n p_hit hp_int hp_inj
      F hF_bij g hg_bij x_start x_end hx_start hx_end hx_ne Z hZ_fin hx_start_Z hx_end_Z
      hWF_eq hWF_transv u_g hgF_eq hgF_transv hF_arc_inj C_avoid hC_cpt hC_disj r_tube_max hr_tube_max
  have hre4 : r_e ≤ 1 / 4 := hre_le.trans (min_le_right _ _)
  have hAvoid_ext : ∀ p ∈ parabLens2D, Ψ_new (swarmW04LensLift p) ∉ S_ext := by
    have hSteps' : ∀ (m : ℕ) (hm : m < n),
        ∃ Tm : SmoothPipeTubingData (D m) (g_m ⟨m, hm⟩),
          Tm.x₀ = y ⟨m, hm⟩ ∧ Tm.ρ₀ < ρ_cap ⟨m, hm⟩ ∧ Tm.u₀ = u_g ⟨m, hm⟩ ∧
          (∀ p : StandardHandle, Tm.ρ₀ ≤ ‖(p.1 : Euc 2) - Tm.x₀‖ → (D (m + 1)).framing p = (D m).framing p) ∧
          (∀ p : StandardHandle, 1 / 2 * Tm.ρ₀ < ‖(p.1 : Euc 2) - Tm.x₀‖ → ‖(p.1 : Euc 2) - Tm.x₀‖ < Tm.ρ₀ →
            (D (m + 1)).framing p = Tm.pipeChart.scaledEmbed (modelFramedTube4D Tm.η
              (euc2ProdToEuc4 (Tm.ρ₀⁻¹ • ((p.1 : Euc 2) - Tm.x₀), (p.2 : Euc 2))))) ∧
          (∀ p : StandardHandle, ‖(p.1 : Euc 2) - Tm.x₀‖ ≤ 1 / 2 * Tm.ρ₀ →
            (D (m + 1)).framing p =
              (g_m ⟨m, hm⟩).extMap (sphereReflectTo Tm.u₀ (sphereS2HemisphereMinus
                ((2 * Tm.latR)⁻¹ • (Tm.ρ₀⁻¹ • ((p.1 : Euc 2) - Tm.x₀)))),
                WithLp.toLp 2 ![-(p.2 : Euc 2) 0, (p.2 : Euc 2) 1])) := fun m hm => by
      obtain ⟨Tm, h1, h2, h3, -, -, -, h4, h5, h6⟩ := hSteps m hm
      exact ⟨Tm, h1, h2, h3, h4, h5, h6⟩
    -- Notice: for `m < n`, EVERY `Tm` from `hSteps` satisfies `Disjoint Tm.pipeChart.imgBall (C_avoid ⟨m, hm⟩)`.
    -- Better: check `Ψ_new` directly via `close3_tubed_core_avoids_target` by matching each `m`!
    -- Wait: `hPipe_axis` quantifies over arbitrary `Tm`; instead prove directly via `hΨ_rng`?
    -- Wait: `Ψ_new` core avoids `S_ext` directly from `hSteps` since `modelFramedTube4D ... ∈ closedBall 0 2`!
    intro p hp hS
    by_cases hpb : p ∈ parabLensBdry2D
    · rw [hΨ_bdry _ (Metric.self_subset_thickening hrtn0 _ ⟨rfl, rfl, hpb.1, hpb.2⟩)] at hS
      exact hW_ext p hp hS
    · have hp_int' : p ∈ parabLensInt2D := by
        have h1 : p 0 ^ 2 - 1 < p 1 := lt_of_le_of_ne hp.2.1 fun heq => hpb ⟨hp.1, Or.inl heq.symm⟩
        have h2 : p 1 < 1 - p 0 ^ 2 := lt_of_le_of_ne hp.2.2 fun heq => hpb ⟨hp.1, Or.inr heq⟩
        have h0sq : p 0 ^ 2 < 1 := by linarith
        exact ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, h1, h2⟩
      by_cases hpin : p ∈ swarmW04GCoreParam r_e '' OpenD2
      · rcases hpin with ⟨u, hu, rfl⟩
        rw [hΨ_in u hu] at hS
        let u0 : StandardHandle := (⟨u, Metric.ball_subset_closedBall hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        by_cases hfar : ∀ j : Fin n, ρ_cap j ≤ ‖u - y j‖
        · change (D n).framing u0 ∈ S_ext at hS
          rw [hDn_out u0 hfar, hD₀_eq u0] at hS
          change W.Ψ_W (swarmW04GHandleMap r_e (euc2ProdToEuc4 (u, 0))) ∈ S_ext at hS
          rw [swarmW04G_handleMap_core (mem_closedBall_zero_iff.mp (Metric.ball_subset_closedBall hu))] at hS
          exact hW_ext _ hp hS
        · push Not at hfar
          obtain ⟨j₀, hj₀⟩ := hfar
          have hother : ∀ (k : ℕ) (hk : k < n), k ≠ j₀.1 → ρ_cap ⟨k, hk⟩ ≤ ‖u - y ⟨k, hk⟩‖ := fun k hk hne => by
            by_contra hlt; push Not at hlt
            exact Set.disjoint_left.mp (hdisj_cap (fun h => hne (congrArg Fin.val h)))
              (Metric.mem_closedBall.mpr hlt.le) (Metric.mem_closedBall.mpr hj₀.le)
          have hstay : ∀ k : ℕ, k ≤ n → j₀.1 < k → (D k).framing u0 = (D (j₀.1 + 1)).framing u0 := by
            intro k hkn hjk; induction k with
            | zero => omega
            | succ k ih =>
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjk) with hlt | heq
              · obtain ⟨Tm, hTx, hTρ, -, -, -, -, hTout, -, -⟩ := hSteps k (Nat.lt_of_succ_le hkn)
                rw [hTout u0 (by rw [hTx]; exact hTρ.le.trans (hother k _ (by omega))), ih (Nat.le_of_succ_le hkn) hlt]
              · subst heq; rfl
          have hpre : ∀ k : ℕ, k ≤ j₀.1 → (D k).framing u0 = D₀.framing u0 := by
            intro k hkj; induction k with
            | zero => rw [hD0]; exact congrFun (congrArg DFunLike.coe hDall_core) u0.1
            | succ k ih =>
              obtain ⟨Tm, hTx, hTρ, -, -, -, -, hTout, -, -⟩ := hSteps k (lt_of_lt_of_le (Nat.lt_of_succ_le hkj) j₀.2.le)
              rw [hTout u0 (by rw [hTx]; exact hTρ.le.trans (hother k _ (by omega))), ih (Nat.le_of_succ_le hkj)]
          obtain ⟨Tm, hTx, -, -, -, -, hTdisjC, hTout, hTmid, hTin⟩ := hSteps j₀.1 j₀.2
          change (D n).framing u0 ∈ S_ext at hS
          rw [hstay n le_rfl j₀.2] at hS
          by_cases h1 : Tm.ρ₀ ≤ ‖u - Tm.x₀‖
          · rw [hTout u0 h1, hpre j₀.1 le_rfl, hD₀_eq u0] at hS
            change W.Ψ_W (swarmW04GHandleMap r_e (euc2ProdToEuc4 (u, 0))) ∈ S_ext at hS
            rw [swarmW04G_handleMap_core (mem_closedBall_zero_iff.mp (Metric.ball_subset_closedBall hu))] at hS
            exact hW_ext _ hp hS
          · push Not at h1
            by_cases h2 : 1 / 2 * Tm.ρ₀ < ‖u - Tm.x₀‖
            · rw [hTmid u0 h2 h1] at hS
              have hax := modelFramedTube4D_core_avoids_axis Tm.η (x := Tm.ρ₀⁻¹ • (u - Tm.x₀))
                (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos Tm.ρ₀_pos, inv_mul_eq_div,
                      le_div_iff₀ Tm.ρ₀_pos]; linarith)
                (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos Tm.ρ₀_pos, inv_mul_eq_div,
                      div_le_one Tm.ρ₀_pos]; exact h1.le)
              have hmem : Tm.pipeChart.scaledEmbed (modelFramedTube4D Tm.η
                  (euc2ProdToEuc4 (Tm.ρ₀⁻¹ • (u - Tm.x₀), 0))) ∈ Tm.pipeChart.imgBall :=
                Tm.pipeChart.scaledEmbed_subset_imgBall (R := 2) Tm.pipe_scale.le ⟨_, hax.2.2, rfl⟩
              exact Set.disjoint_left.mp hTdisjC hmem (hC_ext j₀ hS)
            · push Not at h2
              rw [hTin u0 h2] at hS
              have h0v : (WithLp.toLp 2 ![-(u0.2 : Euc 2) 0, (u0.2 : Euc 2) 1] : Euc 2) = 0 := by
                ext i; fin_cases i <;> simp [u0]
              let spt : SphereS2 := ⟨swarmW04CSpherePt Tm u, swarmW04C_spherePt_mem Tm u⟩
              have hcore : (g_m j₀).extMap (sphereReflectTo Tm.u₀ (sphereS2HemisphereMinus
                  ((2 * Tm.latR)⁻¹ • (Tm.ρ₀⁻¹ • (u - Tm.x₀)))),
                  WithLp.toLp 2 ![-(u0.2 : Euc 2) 0, (u0.2 : Euc 2) 1]) = (g_m j₀).core spt := by
                rw [h0v]; exact (g_m j₀).extMap_eq spt ⟨0, mem_closedBall_self zero_le_one⟩
              rw [hcore] at hS
              have hmem_g : (g_m j₀).core spt ∈ Set.range (g j₀).core := by
                rw [← (hgm_props j₀).1]; exact ⟨spt, rfl⟩
              rcases hmem_g with ⟨v, hv⟩
              exact hg_ext j₀ v (hv.symm ▸ hS)
      · rw [hΨ_out p hp_int' hpin] at hS; exact hW_ext p hp hS
  exact ⟨r_W_new, r_top_new, Ψ_new, K_arc, r_out, hrWn0, hrWn_le, hrtn0, hrtn_le.trans (min_le_left _ _),
    hΨ_sm, hΨ_bij, hΨ_bdry, hAvoid_ext, hKarc_props, hΨ_rng⟩

end Step2A_WhitneyTubing

section Step2B_CapPairCancellation

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma geom2B_isAlgebraicallyBalanced_congr {α : Type*} {S₁ S₂ : Set α} {sgn₁ sgn₂ : α → ℤ}
    (hS : S₁ = S₂) (hsgn : ∀ x ∈ S₁, sgn₁ x = sgn₂ x) (h : IsAlgebraicallyBalanced S₂ sgn₂) :
    IsAlgebraicallyBalanced S₁ sgn₁ := by
  subst hS
  rcases h with ⟨hfin, hpm, ⟨e⟩⟩
  refine ⟨hfin, fun x hx => by rw [hsgn x hx]; exact hpm x hx, ⟨?_⟩⟩
  refine {
    toFun := fun x => ⟨(e ⟨x.1, x.2.1, by rw [← hsgn x.1 x.2.1]; exact x.2.2⟩).1,
      (e ⟨x.1, x.2.1, by rw [← hsgn x.1 x.2.1]; exact x.2.2⟩).2.1,
      by rw [hsgn _ (e _).2.1]; exact (e _).2.2⟩
    invFun := fun y => ⟨(e.symm ⟨y.1, y.2.1, by rw [← hsgn y.1 y.2.1]; exact y.2.2⟩).1,
      (e.symm ⟨y.1, y.2.1, by rw [← hsgn y.1 y.2.1]; exact y.2.2⟩).2.1,
      by rw [hsgn _ (e.symm _).2.1]; exact (e.symm _).2.2⟩
    left_inv := fun x => Subtype.ext (by
      dsimp only; exact congrArg Subtype.val (e.symm_apply_apply ⟨x.1, x.2.1, by rw [← hsgn x.1 x.2.1]; exact x.2.2⟩))
    right_inv := fun y => Subtype.ext (by
      dsimp only; exact congrArg Subtype.val (e.apply_symm_apply ⟨y.1, y.2.1, by rw [← hsgn y.1 y.2.1]; exact y.2.2⟩)) }

omit [SecondCountableTopology M] in
private lemma geom2B_manifoldTransverseSign4D_congr
    (orient : SmoothOrientation4D M) {α₁ α₂ β₁ β₂ : Euc 2 → M} {x y : Euc 2}
    (hα : α₁ =ᶠ[𝓝 x] α₂) (hβ : β₁ =ᶠ[𝓝 y] β₂) :
    manifoldTransverseSign4D orient α₁ β₁ x y = manifoldTransverseSign4D orient α₂ β₂ x y := by
  unfold manifoldTransverseSign4D
  have hax : α₁ x = α₂ x := hα.self_of_nhds
  rw [hax]
  unfold transverseSign transverseDiffMap
  dsimp only
  rw [(hα.fun_comp (chartAt Euc4 (α₂ x))).fderiv_eq, (hβ.fun_comp (chartAt Euc4 (α₂ x))).fderiv_eq]

omit [SecondCountableTopology M] in
set_option maxHeartbeats 800000 in
/-- **BKKPR Prop. 16.2 Step 2B (`swarm_geom2B_cancel_cap_pair_4d`)**:
Executes the genuine 4D framed two-scale Whitney move of cap `A₀ : SmoothCap4D b_A` across a clean
tubed Whitney disc `S0 : CleanWhitneyState` (`whitney_move_twoScale_core_full_guides_with_homotopy_4d`)
and splices the moved framed patch straight back into `A₀` via `close3_replaceCapByMovedPatch4D`,
producing an updated `A₀' : SmoothCap4D b_A` that:
1. Preserves the outer half-collar `{1/2 ≤ ‖p.1‖}` **verbatim** (`A₀'.disc.framing p = A₀.disc.framing p`),
2. Leaves `A₀.disc.core` untouched outside `φ_A '' P_G ⊆ ball 0 a` (`a < 1/2`),
3. Stays inside `Set.range A₀.disc.framing ∪ S0.img_sub`,
4. **Cancels `{x_+, x_-}`**: avoids `Φ_col (parabSheetF q)` on the cancellation strip around `B₀`,
5. Avoids `K_disj` on `P_G`,
6. Preserves **`IsAlgebraicallyBalanced`** on every external surface `extSurf j` and on self-intersections
   inside `P_G`! -/
theorem swarm_geom2B_cancel_cap_pair_4d
    (orient : SmoothOrientation4D M)
    {K_obs K_disj : Set M} (hKdisj_cl : IsClosed K_disj)
    {b_A : FramedDiskBoundary M K_obs} (A₀ : SmoothCap4D b_A)
    (φ_A : Euc 2 ≃ₜ Euc 2) (hφA_cd : ContDiff ℝ ∞ φ_A) (hφA_inv : ContDiff ℝ ∞ φ_A.symm)
    {a t_00 s_00 : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) (ht00 : 0 < t_00) (hs00 : 1 < s_00)
    (hPG0_ball : φ_A '' {p : Euc 2 | |p 0| ≤ t_00 ∧ |p 1| ≤ s_00} ⊆ Metric.ball (0 : Euc 2) a)
    {m_tw : ℤ} {ρ_c r_W0 r_top0 : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4) (hrtop0_lt : r_top0 < ρ_c / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    {N_ext : ℕ} {extSurf : Fin N_ext → Euc 2 → M} (hext_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (extSurf j))
    {extDom : Fin N_ext → Set (Euc 2)} (hext_cpt : ∀ j, IsCompact (extDom j))
    (S0 : CleanWhitneyState m_tw r_W0 r_top0 Φ_col K_disj extSurf extDom)
    (hSimg_disjK : Disjoint S0.img_sub K_obs)
    (hSimg_disjBdy : Disjoint S0.img_sub (Set.range b_A.map))
    {A_F A_G : Set (Euc 2)} (hAF : IsCompact A_F) (hAG : IsCompact A_G)
    (hAFdom : Set.MapsTo parabSheetF A_F (Metric.thickening ρ_c parabLensBdry4D))
    (hAGdom : Set.MapsTo parabSheetG A_G (Metric.thickening ρ_c parabLensBdry4D))
    (hAFclear : ∀ p ∈ parabLensInt2D, ∀ q ∈ A_F, S0.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ≠ Φ_col (parabSheetF q))
    (hAGclear : ∀ p ∈ parabLensInt2D, ∀ q ∈ A_G, S0.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ≠ Φ_col (parabSheetG q))
    (hA_match_G : ∀ t s : ℝ, |t| ≤ t_00 → |s| ≤ s_00 →
      discCoreMap4D A₀.disc (φ_A (WithLp.toLp 2 ![t, s])) = Φ_col (parabSheetG (WithLp.toLp 2 ![t, s]))) :
    ∃ (t_0 s_0 r_F_cancel : ℝ) (A₀' : SmoothCap4D b_A),
      0 < t_0 ∧ t_0 ≤ t_00 ∧ 1 < s_0 ∧ s_0 ≤ s_00 ∧ 0 < r_F_cancel ∧ r_F_cancel ≤ r_top0 ∧
      (∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → A₀'.disc.framing p = A₀.disc.framing p) ∧
      (∀ x : ClosedD2, (x : Euc 2) ∉ φ_A '' {p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0} →
        A₀'.disc.core x = A₀.disc.core x) ∧
      Set.range A₀'.disc.framing ⊆ Set.range A₀.disc.framing ∪ S0.img_sub ∧
      (∀ p : Euc 2, |p 0| ≤ t_0 → |p 1| ≤ s_0 →
        discCoreMap4D A₀'.disc (φ_A p) ∉ K_disj ∧
        (∀ q ∈ A_F, discCoreMap4D A₀'.disc (φ_A p) ≠ Φ_col (parabSheetF q)) ∧
        (∀ q : Euc 2, |q 0| ≤ 1 + r_F_cancel / 8 → |q 1| ≤ r_F_cancel / 8 →
          discCoreMap4D A₀'.disc (φ_A p) ≠ Φ_col (parabSheetF q))) ∧
      (∀ j : Fin N_ext,
        IsAlgebraicallyBalanced
          {py : Euc 2 × Euc 2 | (|py.1 0| ≤ t_0 ∧ |py.1 1| ≤ s_0) ∧ py.2 ∈ extDom j ∧
            discCoreMap4D A₀'.disc (φ_A py.1) = extSurf j py.2}
          (fun py => manifoldTransverseSign4D orient (fun p => discCoreMap4D A₀'.disc (φ_A p)) (extSurf j) py.1 py.2)) ∧
      IsAlgebraicallyBalanced
        {pq : Euc 2 × Euc 2 | (|pq.1 0| ≤ t_0 ∧ |pq.1 1| ≤ s_0) ∧ (|pq.2 0| ≤ t_0 ∧ |pq.2 1| ≤ s_0) ∧
          pq.1 ≠ pq.2 ∧ discCoreMap4D A₀'.disc (φ_A pq.1) = discCoreMap4D A₀'.disc (φ_A pq.2)}
        (fun pq => manifoldTransverseSign4D orient (fun p => discCoreMap4D A₀'.disc (φ_A p))
          (fun p => discCoreMap4D A₀'.disc (φ_A p)) pq.1 pq.2) := by
  let ψ_4d : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (φ_A (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let ψ_inv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (φ_A.symm (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hψ_cd : ContDiff ℝ ∞ ψ_4d :=
    euc2ProdToEuc4CLM.contDiff.comp ((hφA_cd.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have hψinv_cd : ContDiff ℝ ∞ ψ_inv :=
    euc2ProdToEuc4CLM.contDiff.comp ((hφA_inv.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have hψ_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ ψ_4d z) := fun z => by
    have hli : ψ_inv ∘ ψ_4d = id := by
      funext w; dsimp only [Function.comp_apply, id_eq, ψ_inv, ψ_4d]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, φ_A.symm_apply_apply, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hcomp := fderiv_comp (g := ψ_inv) (f := ψ_4d) z
      (hψinv_cd.differentiable (by simp) _) (hψ_cd.differentiable (by simp) _)
    rw [hli, fderiv_id] at hcomp
    have hinj : Function.Injective (fderiv ℝ ψ_4d z) := fun v₁ v₂ hv => by
      have h1 : fderiv ℝ ψ_inv (ψ_4d z) (fderiv ℝ ψ_4d z v₁) = v₁ := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp.symm
      have h2 : fderiv ℝ ψ_inv (ψ_4d z) (fderiv ℝ ψ_4d z v₂) = v₂ := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp.symm
      rw [← h1, hv, h2]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let U_B : Set Euc4 := {z : Euc4 | ‖φ_A (euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}
  have hUB_open : IsOpen U_B :=
    (isOpen_lt (φ_A.continuous.comp euc4FstCLM.continuous).norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  let f_B : Euc4 → M := fun z => A₀.disc.extMap (ψ_4d z)
  have hfB_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_B U_B :=
    (A₀.disc.contMDiff_extMap.comp hψ_cd.contMDiff).contMDiffOn
  have hfB_bij : ∀ z ∈ U_B, Function.Bijective (fderiv ℝ (chartAt Euc4 (f_B z) ∘ f_B) z) := fun z hz => by
    let p : StandardHandle :=
      (⟨φ_A (euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.1.le⟩,
       ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.le⟩)
    have hA_at : DifferentiableAt ℝ (chartAt Euc4 (A₀.disc.extMap (ψ_4d z)) ∘ A₀.disc.extMap) (ψ_4d z) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
          (mem_chart_source Euc4 _)).comp (ψ_4d z) A₀.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hcomp : fderiv ℝ (chartAt Euc4 (f_B z) ∘ f_B) z =
        (fderiv ℝ (chartAt Euc4 (A₀.disc.extMap (ψ_4d z)) ∘ A₀.disc.extMap) (ψ_4d z)).comp (fderiv ℝ ψ_4d z) :=
      fderiv_comp z hA_at (hψ_cd.differentiable (by simp) z)
    rw [hcomp, ContinuousLinearMap.coe_comp]
    exact (A₀.bij_fderiv p).comp (hψ_bij z)
  have hPG0_sub_UB : {z : Euc4 | |z 0| ≤ t_00 ∧ |z 1| ≤ s_00 ∧ z 2 = 0 ∧ z 3 = 0} ⊆ U_B := by
    intro z ⟨h0, h1, h2, h3⟩
    have hfst : |(euc4ToEuc2Prod z).1 0| ≤ t_00 ∧ |(euc4ToEuc2Prod z).1 1| ≤ s_00 := ⟨h0, h1⟩
    have hsnd : (euc4ToEuc2Prod z).2 = 0 := by ext i; fin_cases i <;> simp [euc4ToEuc2Prod, h2, h3]
    refine ⟨(mem_ball_zero_iff.mp (hPG0_ball ⟨(euc4ToEuc2Prod z).1, hfst, rfl⟩)).trans (by linarith), ?_⟩
    rw [hsnd, norm_zero]; exact zero_lt_one
  have hfB_core : ∀ t s : ℝ, |t| ≤ t_00 → |s| ≤ s_00 →
      f_B (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]) = Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])) := fun t s ht hs => by
    have h1 : (euc4ToEuc2Prod (WithLp.toLp 2 ![t, s, (0 : ℝ), 0])).1 = WithLp.toLp 2 ![t, s] := by
      ext i; fin_cases i <;> rfl
    have h2 : (euc4ToEuc2Prod (WithLp.toLp 2 ![t, s, (0 : ℝ), 0])).2 = 0 := by
      ext i; fin_cases i <;> rfl
    have h_eq : f_B (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]) = discCoreMap4D A₀.disc (φ_A (WithLp.toLp 2 ![t, s])) := by
      dsimp only [f_B, ψ_4d, discCoreMap4D]; rw [h1, h2]
    exact h_eq.trans (hA_match_G t s ht hs)
  obtain ⟨t_0, s_0, η, U_P, U_col, f_moved, ht0, ht0_le, hs0, hs0_le, hη0, hη1,
    hUP_open, hPG_UP, hUcol_open, hbdy_Ucol, hfmv_sm, hfmv_bij, hfmv_col, -, hfmv_img,
    hKdisj, hAF_avoid, -, ⟨r_F_cancel, hrFc0, hrFc_le, hF_cancel⟩,
    hBal_ext, hBal_self, -, -, -, hInt_ext, hInt_self⟩ :=
    whitney_move_twoScale_core_full_guides_with_homotopy_4d orient hρc0 hρc1 hrtop0_lt
      hΦ_sm hΦ_inj hΦ_bij hKdisj_cl hext_sm hext_cpt S0 hAF hAG hAFdom hAGdom hAFclear hAGclear
      ht00 hs00 hUB_open hfB_sm hfB_bij hPG0_sub_UB hfB_core
  have hPG_ball : φ_A '' {p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0} ⊆ Metric.ball (0 : Euc 2) a :=
    (Set.image_mono (show {p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0} ⊆ {p : Euc 2 | |p 0| ≤ t_00 ∧ |p 1| ≤ s_00} from
      fun _ hp => ⟨hp.1.trans ht0_le, hp.2.trans hs0_le⟩)).trans hPG0_ball
  have hfmv_col' : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_P ∩ U_col →
      f_moved z = A₀.disc.extMap (euc2ProdToEuc4
        (φ_A (euc4ToEuc2Prod z).1, η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2)) := fun z hz => by
    rw [hfmv_col z hz]; dsimp only [f_B, ψ_4d]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  obtain ⟨A₀', hA'_half, hA'_in, hA'_out, hA'_rng, -, hA'_germ⟩ :=
    close3_replaceCapByMovedPatch4D A₀ φ_A hφA_cd hφA_inv ha0 ha1 hη0 hη1 hUP_open hPG_UP hUcol_open hbdy_Ucol
      hPG_ball hSimg_disjK hSimg_disjBdy hfmv_sm hfmv_col' hfmv_bij hfmv_img
  have hcore_eq : ∀ p : Euc 2, |p 0| ≤ t_0 → |p 1| ≤ s_0 →
      discCoreMap4D A₀'.disc (φ_A p) = f_moved (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0]) := fun p hp0 hp1 => by
    let u_p : ClosedD2 := ⟨φ_A p, Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith : a ≤ 1) (hPG_ball ⟨p, ⟨hp0, hp1⟩, rfl⟩))⟩
    have h1 := hA'_in p ⟨hp0, hp1⟩ ⟨0, mem_closedBall_self zero_le_one⟩
    have h2 : A₀'.disc.framing (u_p, ⟨0, mem_closedBall_self zero_le_one⟩) = discCoreMap4D A₀'.disc (φ_A p) := by
      rw [← A₀'.disc.extMap_eq]; rfl
    have h3 : euc2ProdToEuc4 (p, (0 : Euc 2)) = WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0] := by
      ext i; fin_cases i <;> rfl
    rw [← h2, h1, h3]
  have hgerm_eq : ∀ p : Euc 2, |p 0| < t_0 → |p 1| < s_0 →
      (fun u : Euc 2 => discCoreMap4D A₀'.disc (φ_A u)) =ᶠ[𝓝 p]
        (fun u : Euc 2 => f_moved (WithLp.toLp 2 ![u 0, u 1, (0 : ℝ), 0])) := fun p hp0 hp1 => by
    have hEv := (hφA_cd.continuous.continuousAt (x := p)).eventually (hA'_germ p hp0 hp1)
    exact hEv.mono fun u hu => by
      change discCoreMap4D A₀'.disc (φ_A u) = f_moved (euc2ProdToEuc4 (φ_A.symm (φ_A u), 0)) at hu
      rw [φ_A.symm_apply_apply] at hu
      have h3 : euc2ProdToEuc4 (u, (0 : Euc 2)) = WithLp.toLp 2 ![u 0, u 1, (0 : ℝ), 0] := by
        ext i; fin_cases i <;> rfl
      rwa [h3] at hu
  refine ⟨t_0, s_0, r_F_cancel, A₀', ht0, ht0_le, hs0, hs0_le, hrFc0, hrFc_le,
    hA'_half, hA'_out, hA'_rng, ?_, ?_, ?_⟩
  · intro p hp0 hp1
    rw [hcore_eq p hp0 hp1]
    exact ⟨hKdisj p ⟨hp0, hp1⟩, fun q hq => hAF_avoid p ⟨hp0, hp1⟩ q hq,
      fun q hq0 hq1 => hF_cancel p ⟨hp0, hp1⟩ q hq0 hq1⟩
  · intro j
    refine geom2B_isAlgebraicallyBalanced_congr ?_ ?_ (hBal_ext j)
    · ext ⟨p, y⟩; constructor <;> rintro ⟨hp, hy, hEq⟩
      · exact ⟨hp, hy, (hcore_eq p hp.1 hp.2).symm.trans hEq⟩
      · exact ⟨hp, hy, (hcore_eq p hp.1 hp.2).trans hEq⟩
    · rintro ⟨p, y⟩ ⟨hp, hy, hEq⟩
      have hint := hInt_ext j p hp y hy ((hcore_eq p hp.1 hp.2).symm.trans hEq)
      exact geom2B_manifoldTransverseSign4D_congr orient (hgerm_eq p hint.1 hint.2.1) Filter.EventuallyEq.rfl
  · refine geom2B_isAlgebraicallyBalanced_congr ?_ ?_ hBal_self
    · ext ⟨p, q⟩; constructor <;> rintro ⟨hp, hq, hne, hEq⟩
      · exact ⟨hp, hq, hne, (hcore_eq p hp.1 hp.2).symm.trans (hEq.trans (hcore_eq q hq.1 hq.2))⟩
      · exact ⟨hp, hq, hne, (hcore_eq p hp.1 hp.2).trans (hEq.trans (hcore_eq q hq.1 hq.2).symm)⟩
    · rintro ⟨p, q⟩ ⟨hp, hq, hne, hEq⟩
      have hint := hInt_self p hp q hq hne ((hcore_eq p hp.1 hp.2).symm.trans (hEq.trans (hcore_eq q hq.1 hq.2)))
      exact geom2B_manifoldTransverseSign4D_congr orient (hgerm_eq p hint.1.1 hint.1.2) (hgerm_eq q hint.2.1 hint.2.2)

end Step2B_CapPairCancellation

section Step3_TransverseRouteBuilder

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma geom2B_axis_clear_of_fst_bij
    {H : Euc4 → Euc4} (hH_cd : ContDiffAt ℝ ∞ H 0) (hH0 : H 0 = 0)
    (hA_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H 0).comp
      (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))))) :
    ∃ r_ax > 0, ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_ax →
      (euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, 0)))).1 ≠ 0 := by
  let ι₁ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
  let A : Euc 2 →L[ℝ] Euc 2 := euc4FstCLM.comp ((fderiv ℝ H 0).comp ι₁)
  let Aeq : Euc 2 ≃L[ℝ] Euc 2 :=
    ContinuousLinearEquiv.ofBijective A
      (LinearMap.ker_eq_bot.mpr hA_bij.1) (LinearMap.range_eq_top.mpr hA_bij.2)
  let g : Euc 2 → Euc 2 := fun u => euc4FstCLM (H (ι₁ u))
  have hg_fd : HasFDerivAt g A 0 := by
    have h1 : HasFDerivAt H (fderiv ℝ H 0) (ι₁ 0) := by
      rw [map_zero]; exact (hH_cd.differentiableAt (by simp)).hasFDerivAt
    exact euc4FstCLM.hasFDerivAt.comp 0 (h1.comp 0 ι₁.hasFDerivAt)
  let c : ℝ := (2 * (‖Aeq.symm.toContinuousLinearMap‖ + 1))⁻¹
  have hc_pos : 0 < c := by positivity
  obtain ⟨r_ax, hr_ax, hsub⟩ := Metric.mem_nhds_iff.mp (hg_fd.isLittleO.bound hc_pos)
  refine ⟨r_ax, hr_ax, fun u hu0 hult hzero => ?_⟩
  have hgu : g u = 0 := hzero
  have hg0 : g 0 = 0 := by dsimp only [g]; rw [map_zero, hH0, map_zero]
  have hbd : ‖A u‖ ≤ c * ‖u‖ := by
    have h : ‖g u - g 0 - A (u - 0)‖ ≤ c * ‖u - 0‖ :=
      hsub (show u ∈ Metric.ball (0 : Euc 2) r_ax by rwa [mem_ball_zero_iff])
    simpa only [hgu, hg0, sub_zero, zero_sub, norm_neg] using h
  have hu_le : ‖u‖ ≤ ‖Aeq.symm.toContinuousLinearMap‖ * ‖A u‖ := by
    conv_lhs => rw [← Aeq.symm_apply_apply u]
    exact ContinuousLinearMap.le_opNorm Aeq.symm.toContinuousLinearMap (A u)
  have hmul : ‖Aeq.symm.toContinuousLinearMap‖ * c < 1 := by
    dsimp only [c]; rw [mul_inv_lt_iff₀ (by linarith [norm_nonneg Aeq.symm.toContinuousLinearMap])]
    linarith [norm_nonneg Aeq.symm.toContinuousLinearMap]
  nlinarith [mul_le_mul_of_nonneg_left hbd (norm_nonneg Aeq.symm.toContinuousLinearMap)]

private lemma geom2B_symm_contDiffAt_of_rightInv {f : Euc4 → Euc4} {W_f : Set Euc4}
    (hWf : IsOpen W_f) (hf : ContDiffOn ℝ ∞ f W_f)
    {φ : OpenPartialHomeomorph Euc4 Euc4} (hφ_fn : ∀ x ∈ φ.source, φ x = f x)
    {y₀ : Euc4} (hy₀ : y₀ ∈ φ.target) (hx₀_Wf : φ.symm y₀ ∈ W_f)
    (hbij : Function.Bijective (fderiv ℝ f (φ.symm y₀))) :
    ContDiffAt ℝ ∞ φ.symm y₀ := by
  have hfx : ContDiffAt ℝ ∞ f (φ.symm y₀) := hf.contDiffAt (hWf.mem_nhds hx₀_Wf)
  let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ f (φ.symm y₀))
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have hfd : HasFDerivAt f (L : Euc4 →L[ℝ] Euc4) (φ.symm y₀) := (hfx.differentiableAt (by simp)).hasFDerivAt
  let ψ := hfx.toOpenPartialHomeomorph f hfd (by simp)
  have hx_ψ : φ.symm y₀ ∈ ψ.source := hfx.mem_toOpenPartialHomeomorph_source hfd (by simp)
  have hψ_cd : ContDiffAt ℝ ∞ ψ.symm y₀ := by
    have heq : ψ (φ.symm y₀) = y₀ := by
      change f (φ.symm y₀) = y₀; rw [← hφ_fn _ (φ.map_target hy₀)]; exact φ.right_inv hy₀
    rw [← heq]; exact hfx.to_localInverse hfd (by simp)
  have hev : φ.symm =ᶠ[𝓝 y₀] ψ.symm := by
    have h1 : φ.target ∈ 𝓝 y₀ := φ.open_target.mem_nhds hy₀
    have h2 : φ.symm ⁻¹' ψ.source ∈ 𝓝 y₀ :=
      (φ.continuousOn_symm.continuousAt h1).preimage_mem_nhds (ψ.open_source.mem_nhds hx_ψ)
    filter_upwards [h1, h2] with y hy1 hy2
    have hy_eq : ψ (φ.symm y) = y := by
      change f (φ.symm y) = y; rw [← hφ_fn _ (φ.map_target hy1)]; exact φ.right_inv hy1
    calc φ.symm y = ψ.symm (ψ (φ.symm y)) := (ψ.left_inv hy2).symm
      _ = ψ.symm y := congrArg ψ.symm hy_eq
  exact hψ_cd.congr_of_eventuallyEq hev

omit [SecondCountableTopology M] in
/-- **4D Inverse Function Theorem Transverse Pullback Germ (`geom2B_exists_local_pullback_germ`)**:
Given a smooth regular 4D guide chart `Ψ` on open `U_Ψ` meeting a smooth regular 4D sheet chart `G`
(smooth on open `U_G ∋ 0`) transversely at `Ψ (0, s₀) = G 0`, constructs via
`ContDiffAt.toOpenPartialHomeomorph` + `tube4d_transverse_fst_block_bij` a local `C^∞` transition
map `H` on `ball 0 r_H` with bijective total derivative, bijective top-left 2×2 block, and
automatic axis-escape `H (u, 0).1 ≠ 0`! -/
theorem geom2B_exists_local_pullback_germ
    {Ψ G : Euc4 → M} {U_Ψ U_G : Set Euc4} {s₀ : Euc 2}
    (hUΨ_open : IsOpen U_Ψ) (hz₀_mem : euc2ProdToEuc4 (0, s₀) ∈ U_Ψ)
    (hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_Ψ)
    (hΨ_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ (euc2ProdToEuc4 (0, s₀))) ∘ Ψ)
      (euc2ProdToEuc4 (0, s₀))))
    (hUG_open : IsOpen U_G) (h0_UG : (0 : Euc4) ∈ U_G)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G U_G)
    (hG_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (G 0) ∘ G) 0))
    (hhit : Ψ (euc2ProdToEuc4 (0, s₀)) = G 0)
    (htr : IsManifoldTransverseAt 4
      (fun s : Euc 2 => Ψ (euc2ProdToEuc4 (0, s)))
      (fun u : Euc 2 => G (euc2ProdToEuc4 (u, 0))) s₀ 0) :
    ∃ (r_H : ℝ) (H : Euc4 → Euc4),
      0 < r_H ∧ ContDiffOn ℝ ∞ H (Metric.ball (0 : Euc4) r_H) ∧ H 0 = 0 ∧
      Function.Bijective (fderiv ℝ H 0) ∧
      Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H 0).comp (euc2ProdToEuc4CLM.comp
        ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))) ∧
      (∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H → (euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, 0)))).1 ≠ 0) ∧
      (∀ w ∈ Metric.ball (0 : Euc4) r_H,
        euc2ProdToEuc4 (0, s₀) + H w ∈ U_Ψ ∧ Ψ (euc2ProdToEuc4 (0, s₀) + H w) = G w) := by
  let z₀ : Euc4 := euc2ProdToEuc4 (0, s₀)
  let e := chartAt Euc4 (Ψ z₀)
  have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (Ψ z₀))
  let W_Ψ : Set Euc4 := (fun x : Euc4 => z₀ + x) ⁻¹' (U_Ψ ∩ Ψ ⁻¹' e.source)
  have hUΨe_open : IsOpen (U_Ψ ∩ Ψ ⁻¹' e.source) := hΨ_cd.continuousOn.isOpen_inter_preimage hUΨ_open e.open_source
  have hWΨ_open : IsOpen W_Ψ := hUΨe_open.preimage (continuous_const.add continuous_id)
  have h0_WΨ : (0 : Euc4) ∈ W_Ψ := by
    change z₀ + 0 ∈ U_Ψ ∩ Ψ ⁻¹' e.source; rw [add_zero]; exact ⟨hz₀_mem, mem_chart_source Euc4 (Ψ z₀)⟩
  let fΨ : Euc4 → Euc4 := fun x => e (Ψ (z₀ + x))
  let fG : Euc4 → Euc4 := fun w => e (G w)
  have hfΨ_on : ContDiffOn ℝ ∞ fΨ W_Ψ := contMDiffOn_iff_contDiffOn.mp <|
    (he_on.comp (hΨ_cd.mono inter_subset_left) inter_subset_right).comp
      (contDiff_const.add contDiff_id).contMDiff.contMDiffOn (fun _ hx => hx)
  have hfΨ_cd : ContDiffAt ℝ ∞ fΨ 0 := hfΨ_on.contDiffAt (hWΨ_open.mem_nhds h0_WΨ)
  have hΨ_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ z₀ := hΨ_cd.contMDiffAt (hUΨ_open.mem_nhds hz₀_mem)
  have hG_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G 0 := hG_cd.contMDiffAt (hUG_open.mem_nhds h0_UG)
  have hfΨ_fd : fderiv ℝ fΨ 0 = fderiv ℝ (e ∘ Ψ) z₀ := by
    have hΨe_diff : DifferentiableAt ℝ (e ∘ Ψ) (z₀ + 0) := by
      rw [add_zero]; exact (contMDiffAt_iff_contDiffAt.mp
        ((he_on.contMDiffAt (e.open_source.mem_nhds (mem_chart_source Euc4 (Ψ z₀)))).comp z₀ hΨ_at)).differentiableAt (by simp)
    have hadd : HasFDerivAt (fun x : Euc4 => z₀ + x) (ContinuousLinearMap.id ℝ Euc4) 0 :=
      (hasFDerivAt_const z₀ (0 : Euc4)).add (hasFDerivAt_id (0 : Euc4)) |>.congr_fderiv (zero_add _)
    have hc := fderiv_comp (g := e ∘ Ψ) (f := fun x => z₀ + x) 0 hΨe_diff hadd.differentiableAt
    rw [add_zero, hadd.fderiv, ContinuousLinearMap.comp_id] at hc; exact hc
  let L_Ψ : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ fΨ 0)
    (LinearMap.ker_eq_bot.mpr (hfΨ_fd ▸ hΨ_bij).1) (LinearMap.range_eq_top.mpr (hfΨ_fd ▸ hΨ_bij).2)
  have hfd_Ψ : HasFDerivAt fΨ (L_Ψ : Euc4 →L[ℝ] Euc4) 0 := (hfΨ_cd.differentiableAt (by simp)).hasFDerivAt
  let φ : OpenPartialHomeomorph Euc4 Euc4 := hfΨ_cd.toOpenPartialHomeomorph fΨ hfd_Ψ (by simp)
  have h0_φ : (0 : Euc4) ∈ φ.source := hfΨ_cd.mem_toOpenPartialHomeomorph_source hfd_Ψ (by simp)
  have hφ0_eq : φ 0 = fG 0 := by change e (Ψ (z₀ + 0)) = e (G 0); rw [add_zero, hhit]
  let W_G : Set Euc4 := U_G ∩ G ⁻¹' e.source
  have hWG_open : IsOpen W_G := hG_cd.continuousOn.isOpen_inter_preimage hUG_open e.open_source
  have h0_WG : (0 : Euc4) ∈ W_G := ⟨h0_UG, by change G 0 ∈ e.source; rw [← hhit]; exact mem_chart_source Euc4 (Ψ z₀)⟩
  have hfG_on : ContDiffOn ℝ ∞ fG W_G :=
    contMDiffOn_iff_contDiffOn.mp (he_on.comp (hG_cd.mono inter_subset_left) inter_subset_right)
  have hfd_cont : ContinuousAt (fderiv ℝ fΨ) 0 :=
    (hfΨ_on.continuousOn_fderiv_of_isOpen hWΨ_open (by simp)).continuousAt (hWΨ_open.mem_nhds h0_WΨ)
  let cInv : ℝ := ‖(L_Ψ.symm : Euc4 →L[ℝ] Euc4)‖ + 1
  have hcInv_pos : 0 < cInv := by positivity
  let W_b : Set Euc4 := W_Ψ ∩ φ.source ∩ {x | ‖fderiv ℝ fΨ x - fderiv ℝ fΨ 0‖ < cInv⁻¹}
  have hWb_mem : W_b ∈ 𝓝 (0 : Euc4) :=
    Filter.inter_mem (Filter.inter_mem (hWΨ_open.mem_nhds h0_WΨ) (φ.open_source.mem_nhds h0_φ))
      ((hfd_cont.sub continuousAt_const).norm.preimage_mem_nhds (Iio_mem_nhds (by simpa using inv_pos.mpr hcInv_pos)))
  obtain ⟨W_bo, hWbo_sub, hWbo_open, h0_Wbo⟩ := _root_.mem_nhds_iff.mp hWb_mem
  have hWbo_bij : ∀ x ∈ W_bo, Function.Bijective (fderiv ℝ fΨ x) := fun x hx => by
    have hlt : ‖fderiv ℝ fΨ x - fderiv ℝ fΨ 0‖ < cInv⁻¹ := (hWbo_sub hx).2
    have hinj : Function.Injective (fderiv ℝ fΨ x) := by
      rw [injective_iff_map_eq_zero]; intro v hv; by_contra hv0
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have h1 : v = L_Ψ.symm ((fderiv ℝ fΨ 0 - fderiv ℝ fΨ x) v) := by
        simp only [sub_apply, hv, sub_zero]; exact (L_Ψ.symm_apply_apply v).symm
      have h2 : ‖v‖ ≤ ‖(L_Ψ.symm : Euc4 →L[ℝ] Euc4)‖ * ‖fderiv ℝ fΨ x - fderiv ℝ fΨ 0‖ * ‖v‖ := by
        calc ‖v‖ = ‖L_Ψ.symm ((fderiv ℝ fΨ 0 - fderiv ℝ fΨ x) v)‖ := congrArg norm h1
          _ ≤ ‖(L_Ψ.symm : Euc4 →L[ℝ] Euc4)‖ * ‖(fderiv ℝ fΨ 0 - fderiv ℝ fΨ x) v‖ := (L_Ψ.symm : Euc4 →L[ℝ] Euc4).le_opNorm _
          _ ≤ ‖(L_Ψ.symm : Euc4 →L[ℝ] Euc4)‖ * (‖fderiv ℝ fΨ 0 - fderiv ℝ fΨ x‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left ((fderiv ℝ fΨ 0 - fderiv ℝ fΨ x).le_opNorm v) (norm_nonneg _)
          _ = ‖(L_Ψ.symm : Euc4 →L[ℝ] Euc4)‖ * ‖fderiv ℝ fΨ x - fderiv ℝ fΨ 0‖ * ‖v‖ := by rw [norm_sub_rev, mul_assoc]
      have h3 : ‖(L_Ψ.symm : Euc4 →L[ℝ] Euc4)‖ * ‖fderiv ℝ fΨ x - fderiv ℝ fΨ 0‖ < 1 := by
        calc ‖(L_Ψ.symm : Euc4 →L[ℝ] Euc4)‖ * ‖fderiv ℝ fΨ x - fderiv ℝ fΨ 0‖
            ≤ ‖(L_Ψ.symm : Euc4 →L[ℝ] Euc4)‖ * cInv⁻¹ := mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _)
          _ < cInv * cInv⁻¹ := mul_lt_mul_of_pos_right (by dsimp only [cInv]; linarith) (inv_pos.mpr hcInv_pos)
          _ = 1 := mul_inv_cancel₀ hcInv_pos.ne'
      nlinarith
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let H : Euc4 → Euc4 := fun w => φ.symm (fG w)
  have hH0 : H 0 = 0 := by dsimp only [H]; rw [← hφ0_eq]; exact φ.left_inv h0_φ
  let W_dom : Set Euc4 := W_G ∩ fG ⁻¹' φ.target
  have hWdom_open : IsOpen W_dom := hfG_on.continuousOn.isOpen_inter_preimage hWG_open φ.open_target
  have h0_Wdom : (0 : Euc4) ∈ W_dom := ⟨h0_WG, by change fG 0 ∈ φ.target; rw [← hφ0_eq]; exact φ.map_source h0_φ⟩
  have hH_cont_dom : ContinuousOn H W_dom :=
    φ.continuousOn_symm.comp (hfG_on.continuousOn.mono inter_subset_left) inter_subset_right
  let W_open : Set Euc4 := W_dom ∩ H ⁻¹' W_bo
  have hWopen_open : IsOpen W_open := hH_cont_dom.isOpen_inter_preimage hWdom_open hWbo_open
  have h0_Wopen : (0 : Euc4) ∈ W_open := ⟨h0_Wdom, by change H 0 ∈ W_bo; rwa [hH0]⟩
  have hH_on : ContDiffOn ℝ ∞ H W_open := fun w hw =>
    ((geom2B_symm_contDiffAt_of_rightInv hWΨ_open hfΨ_on (fun _ _ => rfl) hw.1.2
      (hWbo_sub hw.2).1.1 (hWbo_bij (H w) hw.2)).comp w
      (hfG_on.contDiffAt (hWG_open.mem_nhds hw.1.1))).contDiffWithinAt
  have hH_cd : ContDiffAt ℝ ∞ H 0 := hH_on.contDiffAt (hWopen_open.mem_nhds h0_Wopen)
  have hH_eq_on : ∀ w ∈ W_open, z₀ + H w ∈ U_Ψ ∧ Ψ (z₀ + H w) = G w := fun w hw => by
    have hHw_WΨ : H w ∈ W_Ψ := (hWbo_sub hw.2).1.1
    have hfeq : e (Ψ (z₀ + H w)) = e (G w) := by
      change fΨ (φ.symm (fG w)) = fG w; exact φ.right_inv hw.1.2
    exact ⟨hHw_WΨ.1, e.injOn hHw_WΨ.2 hw.1.1.2 hfeq⟩
  have hH_bij : Function.Bijective (fderiv ℝ H 0) := by
    have hGe_bij : Function.Bijective (fderiv ℝ fG 0) := by dsimp only [fG, e]; rw [hhit]; exact hG_bij
    have hev : fG =ᶠ[𝓝 (0 : Euc4)] fun w => fΨ (H w) :=
      Filter.Eventually.mono (hWopen_open.mem_nhds h0_Wopen) fun w hw => by dsimp only [fG, fΨ]; rw [(hH_eq_on w hw).2]
    have hfd_eq : fderiv ℝ fG 0 = (fderiv ℝ fΨ 0).comp (fderiv ℝ H 0) := by
      rw [hev.fderiv_eq]
      have hΨd : DifferentiableAt ℝ fΨ (H 0) := by rw [hH0]; exact hfΨ_cd.differentiableAt (by simp)
      have hc := fderiv_comp (g := fΨ) (f := H) 0 hΨd (hH_cd.differentiableAt (by simp))
      rw [hH0] at hc; exact hc
    have hinj : Function.Injective (fderiv ℝ H 0) := fun v₁ v₂ hv =>
      hGe_bij.1 (by rw [hfd_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hv])
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hA_bij := tube4d_transverse_fst_block_bij hΨ_at hΨ_bij hG_at hG_bij hH_cd hH0
    (Filter.Eventually.mono (hWopen_open.mem_nhds h0_Wopen) fun w hw => (hH_eq_on w hw).2) htr
  obtain ⟨r_ax, hr_ax, hax⟩ := geom2B_axis_clear_of_fst_bij hH_cd hH0 hA_bij
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hWopen_open 0 h0_Wopen
  refine ⟨min r₁ r_ax, H, lt_min hr₁ hr_ax,
    hH_on.mono ((Metric.ball_subset_ball (min_le_left _ _)).trans hr₁_sub),
    hH0, hH_bij, hA_bij,
    fun u hu0 hult => hax u hu0 (lt_of_lt_of_le hult (min_le_right _ _)),
    fun w hw => hH_eq_on w (hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hw))⟩

/-- **BKKPR Prop. 16.2 Step 3 (`swarm_geom2B_wideShellRoute_of_guideChart_4d`)**:
Constructs a literal `SwarmGeom2BTransversePunctureRoute Qv hLift C` directly from ANY smooth regular
injective 4D guide-strip chart `E` meeting `C` transversely at `E 0 = C.disc.core u_s` and a fresh
lifted parallel Clifford torus `T_par` transversely at `E (0, (L, 0)) = T_par.torusMap (torusChordMap 0)`,
automatically generating `(r_H, H_start, H_end)` and ALL 16 pullback-germ / 2×2-block / axis-escape
fields via our 4D Inverse Function Theorem (`geom2B_exists_local_pullback_germ`)! -/
theorem swarm_geom2B_wideShellRoute_of_guideChart_4d
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} (C : SmoothCap4D b)
    (l_t : Qv.Q.S.κ) (α ρ_par : ℝ) (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ_par) (hρ : ρ_par ≤ α / 8)
    (U_E : Set Euc4) (E : Euc4 → M)
    (hUE_open : IsOpen U_E) (hE_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E U_E)
    (hE_bij : ∀ p ∈ U_E, Function.Bijective (fderiv ℝ (chartAt Euc4 (E p) ∘ E) p))
    (hE_inj : Set.InjOn E U_E)
    (L R_cap ε_cap r_start_max ρ_max_in : ℝ)
    (hL : 0 < L) (hRcap : 0 < R_cap) (hεcap : 0 < ε_cap) (hrs_max : 0 < r_start_max) (hρ_max_in : 0 < ρ_max_in)
    (hBox_sub : close3GuideBox L R_cap ε_cap ⊆ U_E)
    (u_s : Euc 2) (hu_s_open : ‖u_s‖ < 1)
    (hHit_start : E 0 = discCoreMap4D C.disc u_s)
    (hTr_start : IsManifoldTransverseAt 4
      (fun s : Euc 2 => E (euc2ProdToEuc4 (0, s)))
      (fun u : Euc 2 => discCoreMap4D C.disc (u_s + u)) 0 0)
    (hHit_end : E (euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0])) =
      (swarmLiftParTorus Qv hLift l_t false
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap (torusChordMap 0))
    (hTr_end : IsManifoldTransverseAt 4
      (fun s : Euc 2 => E (euc2ProdToEuc4 (0, s)))
      (fun u : Euc 2 => (swarmLiftParTorus Qv hLift l_t false
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap
          (torusChordMap (euc2ProdToEuc4 (u, 0))))
      (WithLp.toLp 2 ![L, 0]) 0)
    (hBox_disj_far : ∀ r_far > 0, Disjoint (E '' close3GuideBox L R_cap ε_cap)
      ((swarmLiftParTorus Qv hLift l_t false
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
          (swarmFullThickTorus4D \ close3ChordBall r_far)))
    (hHollowBox_disj_core_far : ∀ r_far > 0,
      Disjoint (C.disc.core '' {u : ClosedD2 | r_far ≤ ‖(u : Euc 2) - u_s‖})
        (E '' close3HollowGuideBox L R_cap ε_cap))
    (hTorus_disj_core : Disjoint (Set.range C.disc.core)
      ((swarmLiftParTorus Qv hLift l_t false
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
          swarmFullThickTorus4D)) :
    ∃ R : SwarmGeom2BTransversePunctureRoute Qv hLift C,
      R.l_t = l_t ∧ R.α = α ∧ R.ρ_par = ρ_par ∧ R.E = E ∧ R.L = L ∧
      R.R_cap = R_cap ∧ R.ε_cap = ε_cap ∧ R.u_s = u_s ∧ R.r_start_max = r_start_max := by
  have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
  have hρ32 : ρ_par ≤ 1 / 32 := by linarith
  let T_par := swarmLiftParTorus Qv hLift l_t false hα16 hρ0 hρ32
  have h0_mem : euc2ProdToEuc4 (0, (0 : Euc 2)) ∈ U_E := hBox_sub <| by
    refine ⟨?_, ?_, ?_⟩
    · simp [euc4ToEuc2Prod_euc2ProdToEuc4, hRcap.le]
    · simp [euc4ToEuc2Prod_euc2ProdToEuc4]; constructor <;> linarith
    · simp [euc4ToEuc2Prod_euc2ProdToEuc4, hεcap.le]
  have hL_mem : euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) ∈ U_E := hBox_sub <| by
    refine ⟨?_, ?_, ?_⟩
    · simp [euc4ToEuc2Prod_euc2ProdToEuc4, hRcap.le]
    · simp [euc4ToEuc2Prod_euc2ProdToEuc4]; constructor <;> linarith
    · simp [euc4ToEuc2Prod_euc2ProdToEuc4, hεcap.le]
  -- Start pullback germ `H_start` at `s₀ = 0`!
  let shiftS : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (u_s + (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
  let G_start : Euc4 → M := fun w => C.disc.extMap (shiftS w)
  have hshiftS_eq : shiftS = fun w => euc2ProdToEuc4 (u_s, 0) + w := funext fun w => by
    ext i; fin_cases i <;> simp [shiftS, euc2ProdToEuc4, euc4ToEuc2Prod]
  have hshiftS_cd : ContDiff ℝ ∞ shiftS := by rw [hshiftS_eq]; exact contDiff_const.add contDiff_id
  have hGs_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_start Set.univ :=
    (C.disc.contMDiff_extMap.comp hshiftS_cd.contMDiff).contMDiffOn
  have hGs_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (G_start 0) ∘ G_start) 0) := by
    let p₀ : StandardHandle := (⟨u_s, mem_closedBall_zero_iff.mpr hu_s_open.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have h0 : shiftS 0 = handleToEuc4 p₀ := by rw [hshiftS_eq]; simp [p₀, handleToEuc4]
    have hfd_shift : HasFDerivAt shiftS (ContinuousLinearMap.id ℝ Euc4) 0 := by
      rw [hshiftS_eq]
      exact (hasFDerivAt_const (euc2ProdToEuc4 (u_s, 0)) (0 : Euc4)).add (hasFDerivAt_id (0 : Euc4)) |>.congr_fderiv (zero_add _)
    have hC_diff : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (shiftS 0)) ∘ C.disc.extMap) (shiftS 0) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
          (mem_chart_source Euc4 _)).comp (shiftS 0) C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hc := fderiv_comp (g := chartAt Euc4 (G_start 0) ∘ C.disc.extMap) (f := shiftS) 0 hC_diff hfd_shift.differentiableAt
    rw [hfd_shift.fderiv, ContinuousLinearMap.comp_id] at hc
    have hGs0 : G_start 0 = C.disc.extMap (handleToEuc4 p₀) := by dsimp only [G_start]; rw [h0]
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (G_start 0) ∘ C.disc.extMap) ∘ shiftS) 0)
    rw [hc, h0, hGs0]; exact C.bij_fderiv p₀
  have hHit_s' : E (euc2ProdToEuc4 (0, (0 : Euc 2))) = G_start 0 := by
    have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by ext i; fin_cases i <;> rfl
    rw [h00, hHit_start]; dsimp only [G_start, discCoreMap4D]; rw [hshiftS_eq]; simp
  obtain ⟨r_Hs, H_start, hrHs0, hHs_cd, hHs0, hHs_bij, hAs_bij, hHs_ax, hHs_lift⟩ :=
    geom2B_exists_local_pullback_germ hUE_open h0_mem hE_cd (hE_bij _ h0_mem) isOpen_univ trivial hGs_cd hGs_bij hHit_s'
      (by convert hTr_start using 2; dsimp only [G_start, shiftS, discCoreMap4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4])
  -- End pullback germ `H_end` at `s₀ = (L, 0)` (incorporating `tgReflX2D false` cleanly)!
  let refl4 : Euc4 → Euc4 := fun w => euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, tgReflX2D false (euc4ToEuc2Prod w).2)
  have hrefl4_inv : ∀ w : Euc4, refl4 (refl4 w) = w := fun w => by
    ext i; fin_cases i <;> simp [refl4, euc2ProdToEuc4, euc4ToEuc2Prod, tgReflX2D]
  have hrefl4_0 : refl4 0 = 0 := by ext i; fin_cases i <;> simp [refl4, euc2ProdToEuc4, euc4ToEuc2Prod, tgReflX2D]
  have hrefl4_cd : ContDiff ℝ ∞ refl4 := by
    have htg : ContDiff ℝ ∞ (tgReflX2D false) := by
      have hpi : ContDiff ℝ ∞ (fun v : Euc 2 => fun i : Fin 2 => ![-v 0, v 1] i) := contDiff_pi.mpr fun i => by
        fin_cases i
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).neg
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp hpi
    exact euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (htg.comp euc4SndCLM.contDiff))
  have hrefl4_bij : Function.Bijective (fderiv ℝ refl4 0) := by
    have hcomp := fderiv_comp (g := refl4) (f := refl4) 0
      (hrefl4_cd.differentiable (by simp) _) (hrefl4_cd.differentiable (by simp) _)
    rw [show refl4 ∘ refl4 = id from funext hrefl4_inv, fderiv_id, hrefl4_0] at hcomp
    have hinj : Function.Injective (fderiv ℝ refl4 0) := fun v₁ v₂ hv => by
      have h1 : fderiv ℝ refl4 0 (fderiv ℝ refl4 0 v₁) = v₁ := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp.symm
      have h2 : fderiv ℝ refl4 0 (fderiv ℝ refl4 0 v₂) = v₂ := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp.symm
      rw [← h1, hv, h2]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let G_end : Euc4 → M := fun w => T_par.torusMap (torusChordMap (refl4 w))
  let U_Ge : Set Euc4 := refl4 ⁻¹' ({z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 2} ∩ torusChordMap ⁻¹' T_par.torusOpenDom)
  have hchord0_dom : torusChordMap 0 ∈ T_par.torusOpenDom :=
    T_par.htor_dom_full (by
      have h00 : (0 : Euc4) = euc2ProdToEuc4 (0, 0) := by ext i; fin_cases i <;> rfl
      rw [h00]; exact torusChordMap_mem_swarmFullThickTorus4D (by simp) (by simp))
  have hB2_open : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 2} :=
    isOpen_lt euc4FstCLM.continuous.norm continuous_const
  have h0_B2 : (0 : Euc4) ∈ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 2} := by
    change ‖(euc4ToEuc2Prod (0 : Euc4)).1‖ < 2
    rw [show (euc4ToEuc2Prod (0 : Euc4)).1 = 0 from by ext i; fin_cases i <;> rfl, norm_zero]; norm_num
  have hUGe_open : IsOpen U_Ge :=
    (contDiffOn_torusChordMap_ball.continuousOn.isOpen_inter_preimage hB2_open T_par.htor_open).preimage
      hrefl4_cd.continuous
  have h0_UGe : (0 : Euc4) ∈ U_Ge :=
    show refl4 0 ∈ ({z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 2} ∩ torusChordMap ⁻¹' T_par.torusOpenDom) by
      rw [hrefl4_0]; exact ⟨h0_B2, hchord0_dom⟩
  have hGe_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_end U_Ge :=
    (T_par.htor_cd.comp (contDiffOn_torusChordMap_ball.mono inter_subset_left).contMDiffOn inter_subset_right).comp
      hrefl4_cd.contMDiff.contMDiffOn (fun _ hw => hw)
  have hGe_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (G_end 0) ∘ G_end) 0) := by
    have hchord_cd0 : ContDiffAt ℝ ∞ torusChordMap 0 := contDiffOn_torusChordMap_ball.contDiffAt (hB2_open.mem_nhds h0_B2)
    have hT_diff : DifferentiableAt ℝ (chartAt Euc4 (T_par.torusMap (torusChordMap 0)) ∘ T_par.torusMap) (torusChordMap 0) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
          (mem_chart_source Euc4 _)).comp (torusChordMap 0)
            (T_par.htor_cd.contMDiffAt (T_par.htor_open.mem_nhds hchord0_dom)))).differentiableAt (by simp)
    have hc1 := fderiv_comp (g := chartAt Euc4 (T_par.torusMap (torusChordMap 0)) ∘ T_par.torusMap)
      (f := torusChordMap) 0 hT_diff (hchord_cd0.differentiableAt (by simp))
    have hc2 := fderiv_comp (g := (chartAt Euc4 (T_par.torusMap (torusChordMap 0)) ∘ T_par.torusMap) ∘ torusChordMap)
      (f := refl4) 0 (by rw [hrefl4_0]; exact hT_diff.comp 0 (hchord_cd0.differentiableAt (by simp)))
      (hrefl4_cd.differentiable (by simp) 0)
    rw [hrefl4_0, hc1] at hc2
    have hcb : Function.Bijective (fderiv ℝ torusChordMap 0) := by
      have h00 : (0 : Euc4) = euc2ProdToEuc4 (0, 0) := by ext i; fin_cases i <;> rfl
      rw [h00]; exact torusChordMap_bijective_fderiv (by simp) (by simp) (by simp)
    change Function.Bijective (fderiv ℝ (((chartAt Euc4 (G_end 0) ∘ T_par.torusMap) ∘ torusChordMap) ∘ refl4) 0)
    have hG0 : G_end 0 = T_par.torusMap (torusChordMap 0) := by dsimp only [G_end]; rw [hrefl4_0]
    rw [hG0, hc2, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
    exact ((T_par.htor_bij _ hchord0_dom).comp hcb).comp hrefl4_bij
  have hHit_e' : E (euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0])) = G_end 0 := by
    dsimp only [G_end]; rw [hrefl4_0]; exact hHit_end
  have hTr_e' : IsManifoldTransverseAt 4 (fun s : Euc 2 => E (euc2ProdToEuc4 (0, s)))
      (fun u : Euc 2 => G_end (euc2ProdToEuc4 (u, 0))) (WithLp.toLp 2 ![L, 0]) 0 := by
    convert hTr_end using 2
    dsimp only [G_end, refl4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have htg0 : tgReflX2D false 0 = 0 := by ext i; fin_cases i <;> simp [tgReflX2D]
    rw [htg0]
  obtain ⟨r_He, H_end, hrHe0, hHe_cd, hHe0, hHe_bij, hAe_bij, hHe_ax, hHe_lift⟩ :=
    geom2B_exists_local_pullback_germ hUE_open hL_mem hE_cd (hE_bij _ hL_mem) hUGe_open h0_UGe hGe_cd hGe_bij hHit_e' hTr_e'
  let r_H : ℝ := min (min r_Hs r_He) (min (1 / 8) (1 - ‖u_s‖))
  have hrH0 : 0 < r_H := lt_min (lt_min hrHs0 hrHe0) (lt_min (by norm_num) (by linarith))
  have hrH_lt : r_H < 1 / 4 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have hrH_s : r_H ≤ r_Hs := (min_le_left _ _).trans (min_le_left _ _)
  have hrH_e : r_H ≤ r_He := (min_le_left _ _).trans (min_le_right _ _)
  have hus_rH : ‖u_s‖ + r_H / 2 < 1 := by
    have hle : r_H ≤ 1 - ‖u_s‖ := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  refine ⟨{
    l_t := l_t, α := α, ρ_par := ρ_par, hα0 := hα0, hα := hα, hρ0 := hρ0, hρ := hρ
    U_E := U_E, E := E, hUE_open := hUE_open, hE_cd := hE_cd, hE_bij := hE_bij, hE_inj := hE_inj
    L := L, R_cap := R_cap, ε_cap := ε_cap, r_H := r_H, r_start_max := r_start_max, ρ_max_in := ρ_max_in
    hL := hL, hRcap := hRcap, hεcap := hεcap, hrH0 := hrH0, hrH_lt := hrH_lt, hrs_max := hrs_max, hρ_max_in := hρ_max_in
    hBox_sub := hBox_sub, u_s := u_s, hu_s_rH := hus_rH
    H_start := H_start, H_end := H_end
    hHs_cd := hHs_cd.mono (Metric.ball_subset_ball hrH_s)
    hHs0 := hHs0, hHs_bij := hHs_bij, hAs_bij := hAs_bij
    hHs_axis := fun u hu0 hult => hHs_ax u hu0 (lt_of_lt_of_le hult hrH_s)
    hHs_sub := fun z hz => by
      have h := (hHs_lift z (Metric.ball_subset_ball hrH_s hz)).1
      rwa [show euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 from by ext i; fin_cases i <;> rfl, zero_add] at h
    hHs_eq := fun u v huv => by
      have h := (hHs_lift _ (Metric.ball_subset_ball hrH_s huv)).2
      rw [show euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 from by ext i; fin_cases i <;> rfl, zero_add] at h
      simpa [G_start, shiftS, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    hHe_cd := hHe_cd.mono (Metric.ball_subset_ball hrH_e)
    hHe0 := hHe0, hHe_bij := hHe_bij, hAe_bij := hAe_bij
    hHe_axis := fun u hu0 hult => hHe_ax u hu0 (lt_of_lt_of_le hult hrH_e)
    hHe_sub := fun z hz => (hHe_lift z (Metric.ball_subset_ball hrH_e hz)).1
    hHe_eq := fun u v huv => by
      have h := (hHe_lift _ (Metric.ball_subset_ball hrH_e huv)).2
      simpa [G_end, refl4, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    hBox_disj_far := hBox_disj_far (r_H / 2) (by linarith)
    hHollowBox_disj_core_far := hHollowBox_disj_core_far (r_H / 2) (by linarith)
    hTorus_disj_core := hTorus_disj_core },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Step3_TransverseRouteBuilder

#print axioms swarm_geom2B_tube_whitney_off_target_4d
#print axioms swarm_geom2B_cancel_cap_pair_4d
#print axioms geom2B_exists_local_pullback_germ
#print axioms swarm_geom2B_wideShellRoute_of_guideChart_4d

end Poincare4DModern.Core
