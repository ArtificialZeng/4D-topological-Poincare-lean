import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney10B1_SubdiscPipeAndPush4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_ThinFToSeal_SphereReparam4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_ThinFToSeal_SphereAbsorb4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #41 — Clean Guiding-Arc and Disc-Avoiding Pipe Tubing (`SwarmWhitney12_ThinFToSeal_CleanPipe4D`)

Upgrades `swarmW07_exists_pipeData_along_arc` and `swarmW10_exists_pipeData_avoiding_discs`
with the four tube-core cleanliness & dual-sphere reflection properties needed for meridian cap
transversality and Clause-6 filling transfer:
1. `g_m.core y = g.core (swarmW12SphereFlipHomeo u_g flip_b y)` (via `swarmW12_sphere_absorb_and_match_all_w`),
2. Injectivity of the pipe tube core on `1 / 2 * T.ρ₀ ≤ ‖x - y_D‖ < T.ρ₀`,
3. Global disjointness of the pipe tube core from `D.core` on `T.ρ₀ ≤ ‖x₂ - y_D‖`,
4. Global disjointness of the pipe tube core from the inner dual-sphere cap on `‖x₂ - y_D‖ < 1 / 2 * T.ρ₀`.

Exports:
- `swarmW12_exists_clean_pipeData_along_arc`
- `swarmW12_exists_clean_pipeData_avoiding_discs`
-/

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

section CleanPipe

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma swarmW12p_isCompact_rect2D (a b c : ℝ) :
    IsCompact {u : Euc 2 | u 0 ∈ Set.Icc a b ∧ |u 1| ≤ c} := by
  have hEq : {u : Euc 2 | u 0 ∈ Set.Icc a b ∧ |u 1| ≤ c} = (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
      (Set.pi Set.univ fun i : Fin 2 => if i = 0 then Set.Icc a b else Set.Icc (-c) c) := by
    ext u; constructor
    · intro hu; refine ⟨fun i => u i, fun i _ => ?_, by ext i; rfl⟩
      fin_cases i
      · simpa using hu.1
      · simpa [abs_le] using hu.2
    · rintro ⟨f, hf, rfl⟩
      exact ⟨by simpa using hf 0 trivial, by simpa [abs_le] using hf 1 trivial⟩
  rw [hEq]
  refine (isCompact_univ_pi fun i => ?_).image (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
  fin_cases i <;> exact isCompact_Icc

private lemma swarmW12p_isOpen_pipeBox (a b r : ℝ) :
    IsOpen {z : Euc4 | -a < z 0 ∧ z 0 < 1 + a ∧ |z 1| < b ∧ ‖(euc4ToEuc2Prod z).2‖ < r} :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
    ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous continuous_const).inter
    ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs) continuous_const).inter
    (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const)))

private lemma swarmW12p_manifoldTransverseSign4D_congr_nhds
    (orient : SmoothOrientation4D M)
    {α₁ α₂ β₁ β₂ : Euc 2 → M} {x y : Euc 2}
    (hα : α₁ =ᶠ[𝓝 x] α₂) (hβ : β₁ =ᶠ[𝓝 y] β₂) :
    manifoldTransverseSign4D orient α₁ β₁ x y = manifoldTransverseSign4D orient α₂ β₂ x y := by
  unfold manifoldTransverseSign4D
  have hx : α₁ x = α₂ x := hα.eq_of_nhds
  rw [hx]
  unfold transverseSign
  have hfd1 : fderiv ℝ (chartAt Euc4 (α₂ x) ∘ α₁) x = fderiv ℝ (chartAt Euc4 (α₂ x) ∘ α₂) x :=
    (hα.fun_comp (chartAt Euc4 (α₂ x))).fderiv_eq
  have hfd2 : fderiv ℝ (chartAt Euc4 (α₂ x) ∘ β₁) y = fderiv ℝ (chartAt Euc4 (α₂ x) ∘ β₂) y :=
    (hβ.fun_comp (chartAt Euc4 (α₂ x))).fderiv_eq
  simp only [transverseDiffMap, hfd1, hfd2]
  rfl

private lemma swarmW12p_exists_gl2PosPath_single {a b c d : ℝ} (hdet : 0 < a * d - b * c) :
    ∃ P : ℝ → Euc 2 → Euc 2,
      ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => P p.1 p.2) ∧
      (∀ t, ∃ L : Euc 2 →L[ℝ] Euc 2, ∀ v, P t v = L v) ∧
      (∀ t ≤ 0, ∀ v, P t v = v) ∧
      (∀ t ≥ 1, ∀ v, P t v = WithLp.toLp 2 ![a * v 0 + b * v 1, c * v 0 + d * v 1]) ∧
      (∀ t, Function.Bijective (P t)) :=
  ⟨gl2PosPath a b c d, gl2PosPath_contDiff a b c d, gl2PosPath_linear a b c d,
    fun _ ht v => gl2PosPath_zero_of_nonpos a b c d ht v,
    fun _ ht v => gl2PosPath_one_of_one_le hdet ht v,
    gl2PosPath_bijective hdet⟩

private lemma swarmW12p_exists_gl2PosPath_between
    {L₀ L₁ : Euc 2 →L[ℝ] Euc 2} {a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ : ℝ}
    (hdet₀ : 0 < a₀ * d₀ - b₀ * c₀) (hdet₁ : 0 < a₁ * d₁ - b₁ * c₁)
    (hL₀ : ∀ v, L₀ v = WithLp.toLp 2 ![a₀ * v 0 + b₀ * v 1, c₀ * v 0 + d₀ * v 1])
    (hL₁ : ∀ v, L₁ v = WithLp.toLp 2 ![a₁ * v 0 + b₁ * v 1, c₁ * v 0 + d₁ * v 1]) :
    ∃ P_b : ℝ → Euc 2 → Euc 2,
      ContDiff ℝ ∞ (fun q : ℝ × Euc 2 => P_b q.1 q.2) ∧
      (∀ t, ∃ L : Euc 2 →L[ℝ] Euc 2, ∀ v, P_b t v = L v) ∧
      (∀ t ≤ 0, ∀ v, P_b t v = L₀ v) ∧
      (∀ t ≥ 1, ∀ v, P_b t v = L₁ v) ∧
      (∀ t, Function.Bijective (P_b t)) := by
  obtain ⟨P₀, hP₀_cd, hP₀_lin, hP₀_0, hP₀_1, hP₀_bij⟩ := swarmW12p_exists_gl2PosPath_single hdet₀
  obtain ⟨P₁, hP₁_cd, hP₁_lin, hP₁_0, hP₁_1, hP₁_bij⟩ := swarmW12p_exists_gl2PosPath_single hdet₁
  refine ⟨fun t v => P₀ (1 - 2 * t) (P₁ (2 * t - 1) v), ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ (fun q : ℝ × Euc 2 => 1 - 2 * q.1) := contDiff_const.sub (contDiff_const.mul contDiff_fst)
    have h2 : ContDiff ℝ ∞ (fun q : ℝ × Euc 2 => 2 * q.1 - 1) := (contDiff_const.mul contDiff_fst).sub contDiff_const
    exact hP₀_cd.comp (h1.prodMk (hP₁_cd.comp (h2.prodMk contDiff_snd)))
  · intro t
    obtain ⟨L0, hL0⟩ := hP₀_lin (1 - 2 * t)
    obtain ⟨L1, hL1⟩ := hP₁_lin (2 * t - 1)
    exact ⟨L0.comp L1, fun v => by dsimp only; rw [hL1, hL0]; rfl⟩
  · intro t ht v
    dsimp only; rw [hP₁_0 (2 * t - 1) (by linarith only [ht]), hP₀_1 (1 - 2 * t) (by linarith only [ht]), hL₀ v]
  · intro t ht v
    dsimp only; rw [hP₁_1 (2 * t - 1) (by linarith only [ht]), hP₀_0 (1 - 2 * t) (by linarith only [ht]), hL₁ v]
  · intro t
    exact (hP₀_bij (1 - 2 * t)).comp (hP₁_bij (2 * t - 1))

set_option maxHeartbeats 2400000 in
/-- **Clean Guiding-Arc `SmoothPipeTubingData` Builder**:
Extends `swarmW07_exists_pipeData_along_arc` with the orthogonal-reflection core formula
`g_m.core y = g.core (swarmW12SphereFlipHomeo u_g flip_b y)` and global tube-core cleanliness
(injectivity on the tube annulus, disjointness from outer `D.core`, and disjointness from the
inner dual-sphere cap) under `hD_only` and `hg_only`. -/
theorem swarmW12_exists_clean_pipeData_along_arc
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_F b_D : FramedDiskBoundary M K}
    (F : CInfFramedDisc b_F)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p)))
    (D : CInfFramedDisc b_D)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (g : CInfFramedSphere M K)
    (hg_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (y, v)) ∘ sphereLocalFramedMap4D g y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    {x_start x_end : Euc 2} (hx_start : x_start ∈ OpenD2) (hx_end : x_end ∈ OpenD2) (hx_ne : x_start ≠ x_end)
    {Z : Set (Euc 2)} (hZ_fin : Z.Finite) (hx_start_Z : x_start ∉ Z) (hx_end_Z : x_end ∉ Z)
    {y_D : Euc 2} (hy_D : y_D ∈ OpenD2)
    (hDF_eq : discCoreMap4D D y_D = discCoreMap4D F x_start)
    (hDF_transv : manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D F) y_D x_start ≠ 0)
    (u_g : SphereS2)
    (hgF_eq : g.core u_g = discCoreMap4D F x_end)
    (hgF_transv : manifoldTransverseSign4D orient (discCoreMap4D F) (sphereLocalCoreMap4D g u_g) x_end (sphereLocalCoord4D u_g) ≠ 0)
    (hF_arc_inj : ∀ x₁ x₂ : Euc 2, x₁ ∈ OpenD2 \ Z → x₂ ∈ OpenD2 \ Z → discCoreMap4D F x₁ = discCoreMap4D F x₂ → x₁ = x₂)
    (hD_only : ∀ x : ClosedD2, D.core x ∈ discCoreMap4D F '' (OpenD2 \ Z) → x.1 = y_D)
    (hg_only : ∀ w : SphereS2, g.core w ∈ discCoreMap4D F '' (OpenD2 \ Z) → w = u_g)
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid) (hC_disj : Disjoint (discCoreMap4D F '' (OpenD2 \ Z)) C_avoid)
    {r_tube_max ρ_cap : ℝ} (hr_tube_max : 0 < r_tube_max) (hρ_cap : 0 < ρ_cap) :
    ∃ (D_m : CInfFramedDisc b_D) (g_m : CInfFramedSphere M K) (T : SmoothPipeTubingData D_m g_m)
      (r_supp r_out : ℝ) (K_arc : Set (Euc 2)) (flip_b : Bool),
      T.x₀ = y_D ∧ T.ρ₀ < r_supp ∧ r_supp < ρ_cap ∧ T.u₀ = u_g ∧ T.latR = T.ρ₀ / 4 ∧
      T.η ≤ swarmW04CEtaTube ∧
      D_m.core = D.core ∧
      Set.range D_m.framing ⊆ Set.range D.framing ∧
      D_m.framing '' handleInterior ⊆ D.framing '' handleInterior ∧
      (∀ x w : Euc 2, r_supp ≤ ‖x - y_D‖ →
        D_m.extMap (euc2ProdToEuc4 (x, w)) = D.extMap (euc2ProdToEuc4 (x, swarmW07SqWide w))) ∧
      (∀ p : StandardHandle, r_supp ≤ ‖(p.1 : Euc 2) - y_D‖ → D_m.framing p = D.framing p) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_m.extMap (handleToEuc4 p)) ∘ D_m.extMap) (handleToEuc4 p))) ∧
      Set.range g_m.core = Set.range g.core ∧
      (∀ y : SphereS2, ∃ y' : SphereS2, (y' = u_g ↔ y = u_g) ∧ g_m.core y = g.core y') ∧
      Set.range g_m.framing ⊆ Set.range g.framing ∧
      (∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g_m.framing (y, v)) ∘ sphereLocalFramedMap4D g_m y)
          (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))) ∧
      IsCompact K_arc ∧ K_arc ⊆ OpenD2 \ Z ∧ x_start ∈ K_arc ∧ x_end ∈ K_arc ∧
      0 < r_out ∧ r_out ≤ min 1 r_tube_max ∧
      T.pipeChart.imgBall ⊆ F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out)) ∧
      Disjoint (F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out))) C_avoid ∧
      ((∀ x₁ ∈ OpenD2 \ Z, ∀ x₂ : ClosedD2, F.core x₂ = discCoreMap4D F x₁ → x₂.1 = x₁) →
        Set.range F.core ∩ T.pipeChart.scaledEmbed '' Metric.closedBall (0 : Euc4) 2 ⊆
          T.pipeChart.scaledEmbed '' (PlaneA ∩ Metric.closedBall (0 : Euc4) 2)) ∧
      (∀ y : SphereS2, g_m.core y = g.core (swarmW12SphereFlipHomeo u_g flip_b y)) ∧
      Set.InjOn
        (fun x : ClosedD2 =>
          T.pipeChart.scaledEmbed (modelFramedTube4D T.η
            (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((x : Euc 2) - y_D), 0))))
        {x : ClosedD2 | 1 / 2 * T.ρ₀ ≤ ‖(x : Euc 2) - y_D‖ ∧ ‖(x : Euc 2) - y_D‖ < T.ρ₀} ∧
      (∀ x₁ x₂ : ClosedD2,
        1 / 2 * T.ρ₀ ≤ ‖(x₁ : Euc 2) - y_D‖ → ‖(x₁ : Euc 2) - y_D‖ < T.ρ₀ →
        T.ρ₀ ≤ ‖(x₂ : Euc 2) - y_D‖ →
        T.pipeChart.scaledEmbed (modelFramedTube4D T.η
          (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((x₁ : Euc 2) - y_D), 0))) ≠ D.core x₂) ∧
      (∀ x₁ x₂ : ClosedD2,
        1 / 2 * T.ρ₀ ≤ ‖(x₁ : Euc 2) - y_D‖ → ‖(x₁ : Euc 2) - y_D‖ < T.ρ₀ →
        ‖(x₂ : Euc 2) - y_D‖ < 1 / 2 * T.ρ₀ →
        T.pipeChart.scaledEmbed (modelFramedTube4D T.η
          (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((x₁ : Euc 2) - y_D), 0))) ≠
          g_m.core ⟨swarmW04CSpherePt T (x₂ : Euc 2),
            sphereReflectTo_mem_sphere T.u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩) := by
  -- Step 1: Guiding arc `Φ_arc` on `F`
  obtain ⟨Φ_arc, Φ_arc_inv, δ_s_raw, r_t_raw, hδ_s_raw, hr_t_raw, hΦa_cd, hΦainv_cd, hΦa_linv, hΦa_rinv, hΦa_0, hΦa_1, hΦa_rect_raw⟩ :=
    exists_poly_guiding_arc_in_openD2 hx_start hx_end hx_ne hZ_fin hx_start_Z hx_end_Z
  set δ_s : ℝ := δ_s_raw / 2
  set r_t : ℝ := r_t_raw / 2
  have hδ_s : 0 < δ_s := by positivity
  have hr_t : 0 < r_t := by positivity
  have hδ_half : δ_s = δ_s_raw / 2 := rfl
  have hr_half : r_t = r_t_raw / 2 := rfl
  have hΦa_rect : ∀ u : Euc 2, u 0 ∈ Set.Icc (-δ_s) (1 + δ_s) → |u 1| ≤ r_t → Φ_arc u ∈ OpenD2 ∧ Φ_arc u ∉ Z :=
    fun u hu0 hu1 => hΦa_rect_raw u ⟨by linarith only [hu0.1, hδ_half, hδ_s_raw], by linarith only [hu0.2, hδ_half, hδ_s_raw]⟩ (by linarith only [hu1, hr_half, hr_t_raw])
  have hΦa_bij : ∀ u : Euc 2, Function.Bijective (fderiv ℝ Φ_arc u) := fun u => by
    have hcomp : Φ_arc_inv ∘ Φ_arc = id := funext hΦa_linv
    have hc := fderiv_comp u (hΦainv_cd.differentiable (by simp) _) (hΦa_cd.differentiable (by simp) _)
    rw [hcomp, fderiv_id] at hc
    have hinj : Function.Injective (fderiv ℝ Φ_arc u).toLinearMap := fun v₁ v₂ hv => by
      have h1 := congrArg (fun f : Euc 2 →L[ℝ] Euc 2 => f v₁) hc
      have h2 := congrArg (fun f : Euc 2 →L[ℝ] Euc 2 => f v₂) hc
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      have hv' : fderiv ℝ Φ_arc u v₁ = fderiv ℝ Φ_arc u v₂ := hv
      rw [h1, h2, hv']
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  -- Step 2: Local chart `e_D` of `D.extMap` around `(y_D, 0)`
  obtain ⟨r_D, e_D, hr_D_pos, _, h2rD_open, heD_max, heD_tgt, heD_src, heD_inv⟩ :=
    disc_local_core_chart_4d D hD_bij hy_D
  -- Step 3: Pick `flip_t` so `D_v (e_D (F.core (Φ_arc (flip_t v)))).2 |_0` has `det > 0`
  have h0_euc2 : (WithLp.toLp 2 ![(0 : ℝ), 0] : Euc 2) = 0 := by ext i; fin_cases i <;> rfl
  have hΦa_0' : Φ_arc 0 = x_start := by rw [← h0_euc2]; exact hΦa_0
  have hF_core_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D F) :=
    F.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hD_core_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D) :=
    D.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hFD_tr_arc : manifoldTransverseSign4D orient (discCoreMap4D F ∘ Φ_arc) (discCoreMap4D D) 0 y_D ≠ 0 := by
    have hF_diff : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D F x_start) ∘ discCoreMap4D F) x_start := by
      let c := chartAt Euc4 (discCoreMap4D F x_start)
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))).comp x_start hF_core_sm.contMDiffAt)).differentiableAt (by simp)
    have hcomp := manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D F) (β := discCoreMap4D D)
      (h := Φ_arc) (x := 0) (y := y_D) (hΦa_0' ▸ hF_diff) (hΦa_cd.differentiable (by simp) 0)
      (det_ne_zero_of_bijective_euc2 (hΦa_bij 0))
    rw [hcomp, hΦa_0', manifoldTransverseSign4D_swap orient hDF_eq]
    intro h0; apply hDF_transv
    rcases mul_eq_zero.mp h0 with h1 | h2
    · split_ifs at h1; all_goals norm_num at h1
    · exact h2
  have hFa_mem_eD : discCoreMap4D F (Φ_arc 0) ∈ e_D.source := by
    rw [hΦa_0', ← hDF_eq, heD_src, heD_tgt]
    exact ⟨euc2ProdToEuc4 (y_D, 0), ⟨(y_D, 0), ⟨Metric.mem_ball_self hr_D_pos, Metric.mem_ball_self hr_D_pos⟩, rfl⟩, rfl⟩
  have hD_horiz_eD : ∀ᶠ a in 𝓝 y_D, e_D (discCoreMap4D D a) = euc2ProdToEuc4 (a, 0) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_D_pos)] with a ha
    exact (heD_inv a 0 (by rwa [Metric.mem_ball, dist_eq_norm] at ha) (by simpa using hr_D_pos)).2
  have hFa_eD_cd : ContDiffAt ℝ ∞ (e_D ∘ (discCoreMap4D F ∘ Φ_arc)) 0 :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas heD_max).contMDiffAt (e_D.open_source.mem_nhds hFa_mem_eD)).comp 0
        (hF_core_sm.comp hΦa_cd.contMDiff).contMDiffAt
  have hL_D_bij : Function.Bijective (fderiv ℝ (fun v : Euc 2 => (euc4ToEuc2Prod (e_D (discCoreMap4D F (Φ_arc v)))).2) 0) :=
    transverse_chart_normal_fderiv_bijective orient e_D heD_max
      (by rw [hΦa_0']; exact hDF_eq.symm) hFa_mem_eD hD_horiz_eD hFa_eD_cd
      (hF_core_sm.continuous.comp hΦa_cd.continuous).continuousAt hD_core_sm.continuous.continuousAt hFD_tr_arc
  obtain ⟨flip_t, a_D, b_D, c_D, d_D, hdet_D, hLD_mat⟩ := exists_flip_pos_det_2d _ hL_D_bij
  let Φ_fl : Euc 2 → Euc 2 := Φ_arc ∘ flipEuc2 flip_t
  let Φ_fl_inv : Euc 2 → Euc 2 := flipEuc2 flip_t ∘ Φ_arc_inv
  have hΦfl_cd : ContDiff ℝ ∞ Φ_fl := hΦa_cd.comp (flipEuc2_contDiff flip_t)
  have hΦfl_linv : ∀ u, Φ_fl_inv (Φ_fl u) = u := fun u => by
    dsimp only [Φ_fl, Φ_fl_inv, Function.comp_apply]; rw [hΦa_linv, flipEuc2_involutive]
  have hΦfl_bij : ∀ u, Function.Bijective (fderiv ℝ Φ_fl u) := fun u => by
    have hc := fderiv_comp u (hΦa_cd.differentiable (by simp) _) ((flipEuc2_contDiff flip_t).differentiable (by simp) _)
    rw [hc, show fderiv ℝ (flipEuc2 flip_t) u = (flipEuc2CLE flip_t : Euc 2 →L[ℝ] Euc 2) from
      (flipEuc2CLE flip_t).hasFDerivAt.fderiv]
    exact (hΦa_bij _).comp (flipEuc2CLE flip_t).bijective
  have hΦfl_0 : Φ_fl 0 = x_start := by dsimp only [Φ_fl, Function.comp_apply]; rw [flipEuc2_zero, hΦa_0']
  have hΦfl_1 : Φ_fl (WithLp.toLp 2 ![1, 0]) = x_end := by
    dsimp only [Φ_fl, Function.comp_apply]; rw [flipEuc2_e0]; exact hΦa_1
  have hΦfl_rect : ∀ u : Euc 2, u 0 ∈ Set.Icc (-δ_s) (1 + δ_s) → |u 1| ≤ r_t → Φ_fl u ∈ OpenD2 ∧ Φ_fl u ∉ Z :=
    fun u hu0 hu1 => hΦa_rect (flipEuc2 flip_t u) (by rwa [flipEuc2_apply0]) (by rwa [flipEuc2_abs1])
  -- Step 4: Build `e_box_raw`, pick `flip_F` for `α₀`, build `Ξ₀_fl` & `e_box`, pick `flip_b` for `α₁`
  let R_arc : Set (Euc 2) := {u : Euc 2 | u 0 ∈ Set.Icc (-δ_s) (1 + δ_s) ∧ |u 1| ≤ r_t}
  let K_arc : Set (Euc 2) := Φ_fl '' R_arc
  let R_outer : Set (Euc 2) := {u : Euc 2 | u 0 ∈ Set.Icc (-δ_s_raw) (1 + δ_s_raw) ∧ |u 1| ≤ r_t_raw}
  let K_outer : Set (Euc 2) := Φ_fl '' R_outer
  have hK_outer_cpt : IsCompact K_outer := (swarmW12p_isCompact_rect2D _ _ _).image hΦfl_cd.continuous
  have hK_outer_sub : K_outer ⊆ OpenD2 \ Z := by
    rintro _ ⟨u, hu, rfl⟩
    exact hΦa_rect_raw (flipEuc2 flip_t u) (by rw [flipEuc2_apply0]; exact hu.1) (by rw [flipEuc2_abs1]; exact hu.2)
  have hK_arc_cpt : IsCompact K_arc := (swarmW12p_isCompact_rect2D _ _ _).image hΦfl_cd.continuous
  have hK_arc_sub_outer : K_arc ⊆ K_outer := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, ⟨⟨by linarith only [hu.1.1, hδ_half, hδ_s_raw], by linarith only [hu.1.2, hδ_half, hδ_s_raw]⟩, by linarith only [hu.2, hr_half, hr_t_raw]⟩, rfl⟩
  have hK_arc_sub : K_arc ⊆ OpenD2 \ Z := hK_arc_sub_outer.trans hK_outer_sub
  obtain ⟨r_v0_raw, hr_v0_raw_pos, hr_v0_raw_le_half, hr_v0_outer_inj_raw⟩ :=
    disc_extMap_injOn_compact_core_nbhd F hK_outer_cpt (fun x hx => (hK_outer_sub hx).1)
      (fun x₁ hx₁ x₂ hx₂ hEq => hF_arc_inj x₁ x₂ (hK_outer_sub hx₁) (hK_outer_sub hx₂) hEq)
  have hr_v0_outer_inj : Set.InjOn (fun p : Euc 2 × Euc 2 => F.extMap (euc2ProdToEuc4 p)) (K_outer ×ˢ Metric.ball (0 : Euc 2) r_v0_raw) :=
    fun p₁ hp₁ p₂ hp₂ hEq => by
      have h := hr_v0_outer_inj_raw p₁.1 hp₁.1 p₂.1 hp₂.1 p₁.2 p₂.2
        (mem_ball_zero_iff.mp hp₁.2) (mem_ball_zero_iff.mp hp₂.2) hEq
      exact Prod.ext h.1 h.2
  have hr_v0_inj : Set.InjOn (fun p : Euc 2 × Euc 2 => F.extMap (euc2ProdToEuc4 p)) (K_arc ×ˢ Metric.ball (0 : Euc 2) r_v0_raw) :=
    hr_v0_outer_inj.mono (Set.prod_mono_left hK_arc_sub_outer)
  set r_v0 : ℝ := min r_v0_raw r_tube_max
  have hr_v0_pos : 0 < r_v0 := lt_min hr_v0_raw_pos hr_tube_max
  have hr_v0_lt1 : r_v0 < 1 := lt_of_le_of_lt ((min_le_left _ _).trans hr_v0_raw_le_half) (by norm_num)
  let U_box_euc4 : Set Euc4 := {z : Euc4 | -δ_s < z 0 ∧ z 0 < 1 + δ_s ∧ |z 1| < r_t ∧ ‖(euc4ToEuc2Prod z).2‖ < r_v0}
  have hU_box_open : IsOpen U_box_euc4 := swarmW12p_isOpen_pipeBox δ_s r_t r_v0
  have hbuild_box : ∀ fb : Bool,
      let Ξ : Euc4 → M := fun z => F.extMap (euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 fb (euc4ToEuc2Prod z).2))
      ∃ e : OpenPartialHomeomorph M Euc4,
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M ∧
        e.source = Ξ '' U_box_euc4 ∧ e.target = U_box_euc4 ∧
        (∀ z ∈ U_box_euc4, e.symm z = Ξ z) ∧ (∀ z ∈ U_box_euc4, e (Ξ z) = z) := by
    intro fb Ξ
    let T_box : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 fb (euc4ToEuc2Prod z).2)
    have hT_cd : ContDiff ℝ ∞ T_box :=
      euc4ProdCLE.symm.contDiff.comp
        ((hΦfl_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
          ((flipEuc2_contDiff fb).comp (contDiff_snd.comp euc4ProdCLE.contDiff)))
    have hΞ_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ξ := F.contMDiff_extMap.comp hT_cd.contMDiff
    have hΞ_inj : Set.InjOn Ξ U_box_euc4 := by
      intro z₁ hz₁ z₂ hz₂ hEq
      have h1_mem : (Φ_fl (euc4ToEuc2Prod z₁).1, flipEuc2 fb (euc4ToEuc2Prod z₁).2) ∈ K_arc ×ˢ Metric.ball (0 : Euc 2) r_v0_raw :=
        ⟨⟨(euc4ToEuc2Prod z₁).1, ⟨⟨hz₁.1.le, hz₁.2.1.le⟩, hz₁.2.2.1.le⟩, rfl⟩,
          by rw [mem_ball_zero_iff, flipEuc2_norm]; exact hz₁.2.2.2.trans_le (min_le_left _ _)⟩
      have h2_mem : (Φ_fl (euc4ToEuc2Prod z₂).1, flipEuc2 fb (euc4ToEuc2Prod z₂).2) ∈ K_arc ×ˢ Metric.ball (0 : Euc 2) r_v0_raw :=
        ⟨⟨(euc4ToEuc2Prod z₂).1, ⟨⟨hz₂.1.le, hz₂.2.1.le⟩, hz₂.2.2.1.le⟩, rfl⟩,
          by rw [mem_ball_zero_iff, flipEuc2_norm]; exact hz₂.2.2.2.trans_le (min_le_left _ _)⟩
      have hp_eq := hr_v0_inj h1_mem h2_mem hEq
      have ha_eq : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
        have := congrArg Φ_fl_inv (congrArg Prod.fst hp_eq); rwa [hΦfl_linv, hΦfl_linv] at this
      have hb_eq : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by
        have := congrArg (flipEuc2 fb) (congrArg Prod.snd hp_eq); rwa [flipEuc2_involutive, flipEuc2_involutive] at this
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
      exact congrArg euc2ProdToEuc4 (Prod.ext ha_eq hb_eq)
    have hΞ_bij : ∀ z ∈ U_box_euc4, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ξ z) ∘ Ξ) z) := by
      intro z hz
      have h1_open : Φ_fl (euc4ToEuc2Prod z).1 ∈ OpenD2 := (hΦfl_rect _ ⟨hz.1.le, hz.2.1.le⟩ hz.2.2.1.le).1
      have h2_cl : flipEuc2 fb (euc4ToEuc2Prod z).2 ∈ ClosedD2 := by
        rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact (hz.2.2.2.trans hr_v0_lt1).le
      let q : StandardHandle := (⟨Φ_fl (euc4ToEuc2Prod z).1, Metric.ball_subset_closedBall h1_open⟩, ⟨flipEuc2 fb (euc4ToEuc2Prod z).2, h2_cl⟩)
      have hTz : T_box z = handleToEuc4 q := rfl
      let c := chartAt Euc4 (Ξ z)
      have hF_diff : DifferentiableAt ℝ (c ∘ F.extMap) (T_box z) :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (c.open_source.mem_nhds (mem_chart_source _ _))).comp (T_box z) F.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      have hchain : fderiv ℝ (c ∘ Ξ) z = (fderiv ℝ (c ∘ F.extMap) (T_box z)).comp (fderiv ℝ T_box z) :=
        fderiv_comp z hF_diff (hT_cd.differentiable (by simp) z)
      rw [hchain]
      have hT_hfd : HasFDerivAt T_box
          ((euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
            (((fderiv ℝ Φ_fl (euc4ToEuc2Prod z).1).prodMap (flipEuc2CLE fb : Euc 2 →L[ℝ] Euc 2)).comp
              (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2)))) z := by
        have hd1 : HasFDerivAt (Φ_fl ∘ Prod.fst)
            ((fderiv ℝ Φ_fl (euc4ToEuc2Prod z).1).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))) (euc4ToEuc2Prod z) :=
          (hΦfl_cd.differentiable (by simp) _).hasFDerivAt.comp (euc4ToEuc2Prod z) hasFDerivAt_fst
        have hd2 : HasFDerivAt ((flipEuc2CLE fb : Euc 2 → Euc 2) ∘ Prod.snd)
            ((flipEuc2CLE fb : Euc 2 →L[ℝ] Euc 2).comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))) (euc4ToEuc2Prod z) :=
          (flipEuc2CLE fb).hasFDerivAt.comp (euc4ToEuc2Prod z) hasFDerivAt_snd
        exact euc4ProdCLE.symm.hasFDerivAt.comp z ((hd1.prodMk hd2).comp z euc4ProdCLE.hasFDerivAt)
      have hT_bij : Function.Bijective (fderiv ℝ T_box z) := by
        rw [hT_hfd.fderiv]
        exact euc4ProdCLE.symm.bijective.comp (((hΦfl_bij _).prodMap (flipEuc2CLE fb).bijective).comp euc4ProdCLE.bijective)
      exact (by rw [hTz]; exact hF_bij q : Function.Bijective (fderiv ℝ (c ∘ F.extMap) (T_box z))).comp hT_bij
    exact openPartialHomeomorph_of_injOn_bijective_fderiv hU_box_open hΞ_sm.contMDiffOn hΞ_inj hΞ_bij
  obtain ⟨e_box_raw, hebr_max, hebr_src, _, _, hebr_left⟩ := hbuild_box false
  have h0_in_box : (0 : Euc4) ∈ U_box_euc4 := by
    refine ⟨by change -δ_s < 0; linarith, by change (0 : ℝ) < 1 + δ_s; linarith, by change |(0 : ℝ)| < r_t; simpa, ?_⟩
    have h02 : (euc4ToEuc2Prod (0 : Euc4)).2 = 0 := by ext i; fin_cases i <;> rfl
    rw [h02, norm_zero]; exact hr_v0_pos
  have h1_in_box : euc2ProdToEuc4 (WithLp.toLp 2 ![1, 0], 0) ∈ U_box_euc4 := by
    refine ⟨by change -δ_s < 1; linarith, by change (1 : ℝ) < 1 + δ_s; linarith, by change |(0 : ℝ)| < r_t; simpa, ?_⟩
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact hr_v0_pos
  have hDF_tr_fl : manifoldTransverseSign4D orient (fun w : Euc 2 => discCoreMap4D D (y_D + w)) (discCoreMap4D F ∘ Φ_fl) 0 0 ≠ 0 := by
    have hD_diff : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D y_D) ∘ discCoreMap4D D) y_D := by
      let c := chartAt Euc4 (discCoreMap4D D y_D)
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))).comp y_D hD_core_sm.contMDiffAt)).differentiableAt (by simp)
    have hF_diff : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D F x_start) ∘ discCoreMap4D F) x_start := by
      let c := chartAt Euc4 (discCoreMap4D F x_start)
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))).comp x_start hF_core_sm.contMDiffAt)).differentiableAt (by simp)
    have htr1 : manifoldTransverseSign4D orient (discCoreMap4D F ∘ Φ_fl) (discCoreMap4D D) 0 y_D ≠ 0 := by
      have hc := manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D F) (β := discCoreMap4D D)
        (h := Φ_fl) (x := 0) (y := y_D) (hΦfl_0 ▸ hF_diff) (hΦfl_cd.differentiable (by simp) 0)
        (det_ne_zero_of_bijective_euc2 (hΦfl_bij 0))
      rw [hc, hΦfl_0, manifoldTransverseSign4D_swap orient hDF_eq]
      intro h0; apply hDF_transv
      rcases mul_eq_zero.mp h0 with h1 | h2
      · split_ifs at h1; all_goals norm_num at h1
      · exact h2
    have hshift_fd : fderiv ℝ (fun w : Euc 2 => y_D + w) 0 = ContinuousLinearMap.id ℝ (Euc 2) :=
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : Euc 2)).const_add y_D).fderiv
    have hshift_det : LinearMap.det (fderiv ℝ (fun w : Euc 2 => y_D + w) 0).toLinearMap ≠ 0 := by rw [hshift_fd]; simp
    have htr2 := manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D D) (β := discCoreMap4D F ∘ Φ_fl)
      (h := fun w => y_D + w) (x := 0) (y := 0) (by simpa using hD_diff)
      ((differentiableAt_const y_D).fun_add differentiableAt_id) hshift_det
    change manifoldTransverseSign4D orient (discCoreMap4D D ∘ fun w => y_D + w) (discCoreMap4D F ∘ Φ_fl) 0 0 ≠ 0
    rw [htr2, add_zero, manifoldTransverseSign4D_swap orient (by change discCoreMap4D F (Φ_fl 0) = discCoreMap4D D y_D; rw [hΦfl_0]; exact hDF_eq.symm)]
    intro h0; apply htr1
    rcases mul_eq_zero.mp h0 with h1 | h2
    · split_ifs at h1; all_goals norm_num at h1
    · exact h2
  have hD0_mem_ebr : discCoreMap4D D (y_D + 0) ∈ e_box_raw.source := by
    rw [add_zero, hDF_eq, hebr_src]
    refine ⟨0, h0_in_box, ?_⟩
    have h0p : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by apply Prod.ext <;> (ext i; fin_cases i <;> rfl)
    dsimp only [discCoreMap4D]; rw [h0p, hΦfl_0]; rfl
  have hF_horiz_ebr : ∀ᶠ a in 𝓝 (0 : Euc 2), e_box_raw (discCoreMap4D F (Φ_fl a)) = euc2ProdToEuc4 (a, 0) := by
    have hO : IsOpen {a : Euc 2 | -δ_s < a 0 ∧ a 0 < 1 + δ_s ∧ |a 1| < r_t} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).inter
        (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs) continuous_const))
    filter_upwards [hO.mem_nhds ⟨by change -δ_s < 0; linarith, by change (0 : ℝ) < 1 + δ_s; linarith, by change |(0 : ℝ)| < r_t; simpa⟩] with a ha
    have hmem : euc2ProdToEuc4 (a, 0) ∈ U_box_euc4 :=
      ⟨ha.1, ha.2.1, ha.2.2, by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact hr_v0_pos⟩
    simpa [discCoreMap4D, euc4ToEuc2Prod_euc2ProdToEuc4, flipEuc2] using hebr_left (euc2ProdToEuc4 (a, 0)) hmem
  have hD0_ebr_cd : ContDiffAt ℝ ∞ (e_box_raw ∘ fun w : Euc 2 => discCoreMap4D D (y_D + w)) 0 :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas hebr_max).contMDiffAt (e_box_raw.open_source.mem_nhds hD0_mem_ebr)).comp 0
        (hD_core_sm.comp (contDiff_const.add contDiff_id).contMDiff).contMDiffAt
  have hL0_bij : Function.Bijective (fderiv ℝ (fun w : Euc 2 => (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D (y_D + w)))).2) 0) :=
    transverse_chart_normal_fderiv_bijective orient e_box_raw hebr_max
      (by rw [add_zero, hΦfl_0]; exact hDF_eq) hD0_mem_ebr hF_horiz_ebr hD0_ebr_cd
      (hD_core_sm.continuous.comp (continuous_const.add continuous_id)).continuousAt
      (hF_core_sm.continuous.comp hΦfl_cd.continuous).continuousAt hDF_tr_fl
  obtain ⟨flip_F, a₀, b₀, c₀, d₀, hdet₀, hL0_mat⟩ := exists_flip_pos_det_2d_left _ hL0_bij
  let Ξ₀_fl : Euc4 → M := fun z => F.extMap (euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 flip_F (euc4ToEuc2Prod z).2))
  obtain ⟨e_box, heb_max, heb_src, heb_tgt, heb_symm, heb_left⟩ := hbuild_box flip_F
  have heb_symm' : ∀ z ∈ U_box_euc4, e_box.symm z = Ξ₀_fl z := heb_symm
  have heb_left' : ∀ z ∈ U_box_euc4, e_box (Ξ₀_fl z) = z := heb_left
  have heb_eq_raw : ∀ m ∈ e_box_raw.source,
      e_box m = euc2ProdToEuc4 ((euc4ToEuc2Prod (e_box_raw m)).1, flipEuc2 flip_F (euc4ToEuc2Prod (e_box_raw m)).2) := by
    intro m hm; rw [hebr_src] at hm; rcases hm with ⟨z, hz, rfl⟩
    rw [hebr_left z hz]
    set z' := euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, flipEuc2 flip_F (euc4ToEuc2Prod z).2)
    have hz'_in : z' ∈ U_box_euc4 := ⟨hz.1, hz.2.1, hz.2.2.1, by dsimp only [z']; rw [euc4ToEuc2Prod_euc2ProdToEuc4, flipEuc2_norm]; exact hz.2.2.2⟩
    have hΞ_eq : F.extMap (euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 false (euc4ToEuc2Prod z).2)) = Ξ₀_fl z' := by
      dsimp only [Ξ₀_fl, z']; rw [euc4ToEuc2Prod_euc2ProdToEuc4, flipEuc2_involutive]; rfl
    change e_box (F.extMap (euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 false (euc4ToEuc2Prod z).2))) = z'
    rw [hΞ_eq]; exact heb_left' z' hz'_in
  let α₀ : Euc 2 → Euc 2 × Euc 2 := fun w => euc4ToEuc2Prod (e_box (discCoreMap4D D (y_D + w)))
  have hα₀_0 : α₀ 0 = (0, 0) := by
    dsimp only [α₀]; rw [add_zero, hDF_eq]
    have h0eq : discCoreMap4D F x_start = Ξ₀_fl 0 := by
      dsimp only [Ξ₀_fl, discCoreMap4D]
      have h0p : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by apply Prod.ext <;> (ext i; fin_cases i <;> rfl)
      rw [h0p, hΦfl_0, flipEuc2_zero]
    rw [h0eq, heb_left 0 h0_in_box]; apply Prod.ext <;> (ext i; fin_cases i <;> rfl)
  have hDα₀ : ∀ v : Euc 2, fderiv ℝ (fun w => (α₀ w).2) 0 v = WithLp.toLp 2 ![a₀ * v 0 + b₀ * v 1, c₀ * v 0 + d₀ * v 1] := by
    have hev : (fun w => (α₀ w).2) =ᶠ[𝓝 0] (flipEuc2CLE flip_F : Euc 2 → Euc 2) ∘
        (fun w => (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D (y_D + w)))).2) := by
      filter_upwards [(hD_core_sm.continuous.comp (continuous_const.add continuous_id)).continuousAt.eventually
        (e_box_raw.open_source.mem_nhds hD0_mem_ebr)] with w hw
      have hw' : discCoreMap4D D (y_D + w) ∈ e_box_raw.source := hw
      change (euc4ToEuc2Prod (e_box (discCoreMap4D D (y_D + w)))).2 =
        flipEuc2 flip_F (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D (y_D + w)))).2
      rw [heb_eq_raw _ hw', euc4ToEuc2Prod_euc2ProdToEuc4]
    have hdiff : DifferentiableAt ℝ (fun w : Euc 2 => (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D (y_D + w)))).2) 0 :=
      ((contDiff_snd.comp euc4ProdCLE.contDiff).contDiffAt.comp 0 hD0_ebr_cd).differentiableAt (by simp)
    rw [hev.fderiv_eq, fderiv_comp 0 (flipEuc2CLE flip_F).differentiableAt hdiff, (flipEuc2CLE flip_F).hasFDerivAt.fderiv]
    intro v; exact hL0_mat v
  -- Step 4b: At `s = 1` (on `g`), pick `flip_b` so `α₁` has `det(D_q (α₁ q).2 |_0) > 0`
  let ψ_g0 : Euc 2 → M := fun q => g.extMap (sphereReflectTo u_g (sphereS2HemispherePlus q), 0)
  have hψ_g0_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ ψ_g0 :=
    g.contMDiff_extMap.comp (((contDiff_sphereReflectTo u_g).comp contDiff_sphereS2HemispherePlus).prodMk contDiff_const).contMDiff
  have hψ_g0_0 : ψ_g0 0 = discCoreMap4D F x_end := by
    dsimp only [ψ_g0]
    have hnp : sphereS2HemispherePlus (0 : Euc 2) = northPoleS2.1 := by
      ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
    rw [hnp, sphereReflectTo_northPole u_g, g.extMap_eq u_g ⟨0, mem_closedBall_self zero_le_one⟩]; exact hgF_eq
  have hgF_tr_raw : manifoldTransverseSign4D orient ψ_g0 (discCoreMap4D F ∘ Φ_fl) 0 (WithLp.toLp 2 ![1, 0]) ≠ 0 := by
    obtain ⟨hh0_x, hh0_cd, hh0_bij, hh0_ev⟩ := sphereHemispherePlus_bijective_coord u_g false 0
    have hy0_eq : (⟨sphereReflectTo u_g (sphereS2HemispherePlus (flipEuc2 false 0)),
        sphereReflectTo_mem_sphere u_g (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = u_g := by
      apply Subtype.ext
      have hnp : sphereS2HemispherePlus (0 : Euc 2) = northPoleS2.1 := by
        ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
      change sphereReflectTo u_g (sphereS2HemispherePlus 0) = u_g.1
      rw [hnp, sphereReflectTo_northPole u_g]
    have hy0_val : sphereReflectTo u_g (sphereS2HemispherePlus 0) = u_g.1 := congrArg Subtype.val hy0_eq
    let h0 : Euc 2 → Euc 2 := fun u =>
      if 0 ≤ u_g.1 2 then
        WithLp.toLp 2 ![sphereReflectTo u_g (sphereS2HemispherePlus u) 0 / (1 + sphereReflectTo u_g (sphereS2HemispherePlus u) 2),
          sphereReflectTo u_g (sphereS2HemispherePlus u) 1 / (1 + sphereReflectTo u_g (sphereS2HemispherePlus u) 2)]
      else
        WithLp.toLp 2 ![sphereReflectTo u_g (sphereS2HemispherePlus u) 0 / (1 - sphereReflectTo u_g (sphereS2HemispherePlus u) 2),
          -(sphereReflectTo u_g (sphereS2HemispherePlus u) 1 / (1 - sphereReflectTo u_g (sphereS2HemispherePlus u) 2))]
    have hh0_x' : h0 0 = sphereLocalCoord4D u_g := by simpa [h0, hy0_eq, hy0_val, flipEuc2] using hh0_x
    have hh0_cd' : ContDiffAt ℝ ∞ h0 0 := by simpa [h0, hy0_eq, hy0_val, flipEuc2] using hh0_cd
    have hh0_bij' : Function.Bijective (fderiv ℝ h0 0) := by simpa [h0, hy0_eq, hy0_val, flipEuc2] using hh0_bij
    have hev_g : ψ_g0 =ᶠ[𝓝 0] sphereLocalCoreMap4D g u_g ∘ h0 := by
      have hh0_ev' : ∀ᶠ u in 𝓝 0, sphereLocalParam4D u_g (h0 u) = sphereReflectTo u_g (sphereS2HemispherePlus u) := by
        simpa [h0, hy0_eq, hy0_val, flipEuc2] using hh0_ev
      filter_upwards [hh0_ev'] with u hu
      dsimp only [ψ_g0, Function.comp_apply, sphereLocalCoreMap4D]; rw [hu]
    rw [swarmW12p_manifoldTransverseSign4D_congr_nhds orient hev_g Filter.EventuallyEq.rfl]
    have hg_loc_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalCoreMap4D g u_g) :=
      g.contMDiff_extMap.comp ((swarmW12_contDiff_sphereLocalParam4D u_g).prodMk contDiff_const).contMDiff
    have hg_diff : DifferentiableAt ℝ (chartAt Euc4 (sphereLocalCoreMap4D g u_g (h0 0)) ∘ sphereLocalCoreMap4D g u_g) (h0 0) := by
      let c := chartAt Euc4 (sphereLocalCoreMap4D g u_g (h0 0))
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))).comp (h0 0) hg_loc_sm.contMDiffAt)).differentiableAt (by simp)
    rw [manifoldTransverseSign4D_comp_diffeo_left orient hg_diff (hh0_cd'.differentiableAt (by simp))
      (det_ne_zero_of_bijective_euc2 hh0_bij'), hh0_x']
    have hEq_pt : (discCoreMap4D F ∘ Φ_fl) (WithLp.toLp 2 ![1, 0]) = sphereLocalCoreMap4D g u_g (sphereLocalCoord4D u_g) := by
      have h1 : ψ_g0 0 = sphereLocalCoreMap4D g u_g (h0 0) := hev_g.self_of_nhds
      rw [hh0_x'] at h1; rw [← h1, hψ_g0_0]; dsimp only [Function.comp_apply]; rw [hΦfl_1]
    rw [manifoldTransverseSign4D_swap orient hEq_pt]
    have hF_diff : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D F x_end) ∘ discCoreMap4D F) x_end := by
      let c := chartAt Euc4 (discCoreMap4D F x_end)
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))).comp x_end hF_core_sm.contMDiffAt)).differentiableAt (by simp)
    rw [manifoldTransverseSign4D_comp_diffeo_left orient (hΦfl_1 ▸ hF_diff) (hΦfl_cd.differentiable (by simp) _)
      (det_ne_zero_of_bijective_euc2 (hΦfl_bij _)), hΦfl_1]
    intro h0; apply hgF_transv
    rcases mul_eq_zero.mp h0 with h1 | h2
    · split_ifs at h1; all_goals norm_num at h1
    · rcases mul_eq_zero.mp h2 with h3 | h4
      · split_ifs at h3; all_goals norm_num at h3
      · exact h4
  have hg0_mem_eb : ψ_g0 0 ∈ e_box.source := by
    rw [hψ_g0_0, heb_src]
    refine ⟨euc2ProdToEuc4 (WithLp.toLp 2 ![1, 0], 0), h1_in_box, ?_⟩
    dsimp only [Ξ₀_fl, discCoreMap4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hΦfl_1, flipEuc2_zero]
  have hF_horiz_eb1 : ∀ᶠ a in 𝓝 (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2),
      e_box (discCoreMap4D F (Φ_fl a)) = euc2ProdToEuc4 (a, 0) := by
    have hO : IsOpen {a : Euc 2 | -δ_s < a 0 ∧ a 0 < 1 + δ_s ∧ |a 1| < r_t} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).inter
        (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs) continuous_const))
    filter_upwards [hO.mem_nhds ⟨by change -δ_s < 1; linarith, by change (1 : ℝ) < 1 + δ_s; linarith, by change |(0 : ℝ)| < r_t; simpa⟩] with a ha
    have hmem : euc2ProdToEuc4 (a, 0) ∈ U_box_euc4 :=
      ⟨ha.1, ha.2.1, ha.2.2, by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact hr_v0_pos⟩
    simpa [Ξ₀_fl, discCoreMap4D, euc4ToEuc2Prod_euc2ProdToEuc4, flipEuc2_zero] using heb_left (euc2ProdToEuc4 (a, 0)) hmem
  have hg0_eb_cd : ContDiffAt ℝ ∞ (e_box ∘ ψ_g0) 0 :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas heb_max).contMDiffAt (e_box.open_source.mem_nhds hg0_mem_eb)).comp 0 hψ_g0_sm.contMDiffAt
  have hL1_bij : Function.Bijective (fderiv ℝ (fun q : Euc 2 => (euc4ToEuc2Prod (e_box (ψ_g0 q))).2) 0) :=
    transverse_chart_normal_fderiv_bijective orient e_box heb_max
      (by rw [hψ_g0_0]; dsimp only [Function.comp_apply]; rw [hΦfl_1]) hg0_mem_eb hF_horiz_eb1 hg0_eb_cd
      hψ_g0_sm.continuous.continuousAt (hF_core_sm.continuous.comp hΦfl_cd.continuous).continuousAt hgF_tr_raw
  obtain ⟨flip_b, a₁, b₁, c₁, d₁, hdet₁, hL1_mat⟩ := exists_flip_pos_det_2d _ hL1_bij
  let α₁ : Euc 2 → Euc 2 × Euc 2 := fun q => euc4ToEuc2Prod (e_box (ψ_g0 (flipEuc2 flip_b q)))
  have hα₁_0 : α₁ 0 = (WithLp.toLp 2 ![1, 0], 0) := by
    dsimp only [α₁]; rw [flipEuc2_zero, hψ_g0_0]
    have h1eq : discCoreMap4D F x_end = Ξ₀_fl (euc2ProdToEuc4 (WithLp.toLp 2 ![1, 0], 0)) := by
      dsimp only [Ξ₀_fl, discCoreMap4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hΦfl_1, flipEuc2_zero]
    rw [h1eq, heb_left _ h1_in_box, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hDα₁ : ∀ v : Euc 2, fderiv ℝ (fun q => (α₁ q).2) 0 v = WithLp.toLp 2 ![a₁ * v 0 + b₁ * v 1, c₁ * v 0 + d₁ * v 1] := by
    have hdiff : DifferentiableAt ℝ (fun q : Euc 2 => (euc4ToEuc2Prod (e_box (ψ_g0 q))).2) 0 :=
      ((contDiff_snd.comp euc4ProdCLE.contDiff).contDiffAt.comp 0 hg0_eb_cd).differentiableAt (by simp)
    have hcomp : (fun q => (α₁ q).2) = (fun q => (euc4ToEuc2Prod (e_box (ψ_g0 q))).2) ∘ (flipEuc2CLE flip_b : Euc 2 → Euc 2) := rfl
    rw [hcomp, fderiv_comp 0 (by simpa [flipEuc2CLE, flipEuc2_zero] using hdiff) (flipEuc2CLE flip_b).differentiableAt,
      (flipEuc2CLE flip_b).hasFDerivAt.fderiv]
    intro v; simpa [flipEuc2CLE, flipEuc2_zero] using hL1_mat v
  -- Step 5: Straighten both transverse slices `α₀, α₁`
  have hD0_mem_eb : discCoreMap4D D (y_D + 0) ∈ e_box.source := by
    rw [add_zero, hDF_eq, heb_src]; refine ⟨0, h0_in_box, ?_⟩
    dsimp only [Ξ₀_fl, discCoreMap4D]
    have h0p : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by apply Prod.ext <;> (ext i; fin_cases i <;> rfl)
    rw [h0p, hΦfl_0, flipEuc2_zero]
  obtain ⟨r_α, hr_α_pos, hr_α_sub⟩ := Metric.mem_nhds_iff.mp <|
    ((e_box.open_source.preimage (hD_core_sm.continuous.comp (continuous_const.add continuous_id))).inter
      (e_box.open_source.preimage (hψ_g0_sm.continuous.comp (flipEuc2_contDiff flip_b).continuous))).mem_nhds
      ⟨hD0_mem_eb, by simpa [flipEuc2_zero] using hg0_mem_eb⟩
  have hα₀_cd : ContDiffOn ℝ ∞ α₀ (Metric.ball 0 r_α) :=
    euc4ProdCLE.contDiff.comp_contDiffOn <| contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_of_mem_maximalAtlas heb_max).comp
        (hD_core_sm.comp (contDiff_const.add contDiff_id).contMDiff).contMDiffOn (fun w hw => (hr_α_sub hw).1)
  have hα₁_cd : ContDiffOn ℝ ∞ α₁ (Metric.ball 0 r_α) :=
    euc4ProdCLE.contDiff.comp_contDiffOn <| contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_of_mem_maximalAtlas heb_max).comp
        (hψ_g0_sm.comp (flipEuc2_contDiff flip_b).contMDiff).contMDiffOn (fun q hq => (hr_α_sub hq).2)
  obtain ⟨P_b, hPb_cd, hPb_lin, hPb_zero, hPb_one, hPb_bij⟩ := swarmW12p_exists_gl2PosPath_between hdet₀ hdet₁ hDα₀ hDα₁
  obtain ⟨ρ_str, c_low, C_high, S_str, hρ_str_pos, h2ρ_str_α, hc_low_pos, hc_le_C,
      hS_cd, hS_core, hS_0, hS_1, hS_in_box, hS_inj, hS_bij, hS_ann⟩ :=
    straighten_two_transverse_slices_4d hδ_s hr_t hr_v0_pos hr_α_pos α₀ α₁ hα₀_cd hα₁_cd hα₀_0 hα₁_0
      P_b hPb_cd hPb_lin hPb_zero hPb_one hPb_bij
  let U_str : Set (Euc 2 × Euc 2) := {q | -δ_s / 2 < q.1 0 ∧ q.1 0 < 1 + δ_s / 2 ∧ |q.1 1| < r_t / 2 ∧ ‖q.2‖ < 2 * ρ_str}
  have hU_str_open : IsOpen U_str :=
    (isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst)).inter
      ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_fst).abs) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)))
  let Ξ_str : Euc 2 × Euc 2 → M := fun q => Ξ₀_fl (euc2ProdToEuc4 (S_str q))
  have hΞ_str_sm : ContMDiffOn (𝓘(ℝ, Euc 2 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ Ξ_str U_str := by
    have hΞ0_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ξ₀_fl :=
      F.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp
        ((hΦfl_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
          ((flipEuc2_contDiff flip_F).comp (contDiff_snd.comp euc4ProdCLE.contDiff)))).contMDiff
    exact hΞ0_sm.comp_contMDiffOn (euc4ProdCLE.symm.contDiff.comp_contDiffOn hS_cd).contMDiffOn
  have hΞ_str_core : ∀ a : Euc 2, Ξ_str (a, 0) = discCoreMap4D F (Φ_fl a) := fun a => by
    dsimp only [Ξ_str, Ξ₀_fl, discCoreMap4D]; rw [hS_core a, euc4ToEuc2Prod_euc2ProdToEuc4, flipEuc2_zero]
  have hΞ_str_0 : ∀ b : Euc 2, ‖b‖ < r_α → Ξ_str (0, b) = discCoreMap4D D (y_D + b) := fun b hb => by
    dsimp only [Ξ_str]; rw [hS_0 b]
    have hmem : discCoreMap4D D (y_D + b) ∈ e_box.source := (hr_α_sub (mem_ball_zero_iff.mpr hb)).1
    have hmem_tgt : e_box (discCoreMap4D D (y_D + b)) ∈ U_box_euc4 := heb_tgt ▸ e_box.map_source hmem
    dsimp only [α₀]; rw [euc2ProdToEuc4_euc4ToEuc2Prod, ← heb_symm' _ hmem_tgt, e_box.left_inv hmem]
  have hΞ_str_1 : ∀ b : Euc 2, ‖b‖ < r_α → Ξ_str (WithLp.toLp 2 ![1, 0], b) = ψ_g0 (flipEuc2 flip_b b) := fun b hb => by
    dsimp only [Ξ_str]; rw [hS_1 b]
    have hmem : ψ_g0 (flipEuc2 flip_b b) ∈ e_box.source := (hr_α_sub (mem_ball_zero_iff.mpr hb)).2
    have hmem_tgt : e_box (ψ_g0 (flipEuc2 flip_b b)) ∈ U_box_euc4 := heb_tgt ▸ e_box.map_source hmem
    dsimp only [α₁]; rw [euc2ProdToEuc4_euc4ToEuc2Prod, ← heb_symm' _ hmem_tgt, e_box.left_inv hmem]
  -- Step 6: Align `D` locally inside `R_D ≤ ρ_cap`
  let H_D : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun q => euc4ToEuc2Prod (e_D (Ξ_str (q.2, q.1 - y_D)))
  have hHD_open : IsOpen {q : Euc 2 × Euc 2 | (q.2, q.1 - y_D) ∈ U_str ∧ Ξ_str (q.2, q.1 - y_D) ∈ e_D.source} := by
    have hswap : Continuous (fun q : Euc 2 × Euc 2 => (q.2, q.1 - y_D)) := continuous_snd.prodMk (continuous_fst.sub continuous_const)
    exact (hΞ_str_sm.continuousOn.comp hswap.continuousOn (fun _ h => h)).isOpen_inter_preimage (hU_str_open.preimage hswap) e_D.open_source
  have hHD_mem0 : (y_D, (0 : Euc 2)) ∈ {q : Euc 2 × Euc 2 | (q.2, q.1 - y_D) ∈ U_str ∧ Ξ_str (q.2, q.1 - y_D) ∈ e_D.source} := by
    refine ⟨⟨by change -δ_s / 2 < 0; linarith, by change (0 : ℝ) < 1 + δ_s / 2; linarith,
      by change |(0 : ℝ)| < r_t / 2; simpa, by rw [sub_self, norm_zero]; positivity⟩, ?_⟩
    rw [sub_self, hΞ_str_core 0, hΦfl_0, ← hDF_eq, heD_src, heD_tgt]
    exact ⟨euc2ProdToEuc4 (y_D, 0), ⟨(y_D, 0), ⟨Metric.mem_ball_self hr_D_pos, Metric.mem_ball_self hr_D_pos⟩, rfl⟩, rfl⟩
  obtain ⟨ε_HD, hε_HD_pos, hε_HD_sub⟩ := Metric.mem_nhds_iff.mp (hHD_open.mem_nhds hHD_mem0)
  set R_D : ℝ := min (min (r_D / 4) (ρ_str / 2)) (min (ε_HD / 4) ρ_cap)
  have hR_D_pos : 0 < R_D := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) hρ_cap)
  have hRD_le_rD : R_D ≤ r_D / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hRD_le_str : R_D ≤ ρ_str / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hRD_le_ε : R_D ≤ ε_HD / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hRD_le_cap : R_D ≤ ρ_cap := (min_le_right _ _).trans (min_le_right _ _)
  have hHD_ball_sub : Metric.ball y_D (2 * R_D) ×ˢ Metric.ball (0 : Euc 2) (2 * R_D) ⊆
      {q : Euc 2 × Euc 2 | (q.2, q.1 - y_D) ∈ U_str ∧ Ξ_str (q.2, q.1 - y_D) ∈ e_D.source} := fun q hq => by
    apply hε_HD_sub; rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by linarith [Metric.mem_ball.mp hq.1], by linarith [Metric.mem_ball.mp hq.2]⟩
  have hHD_cd : ContDiffOn ℝ ∞ H_D (Metric.ball y_D (2 * R_D) ×ˢ Metric.ball (0 : Euc 2) (2 * R_D)) :=
    euc4ProdCLE.contDiff.comp_contDiffOn <| contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_of_mem_maximalAtlas heD_max).comp
        (hΞ_str_sm.comp (contDiff_snd.prodMk (contDiff_fst.sub contDiff_const)).contMDiff.contMDiffOn (fun q hq => (hHD_ball_sub hq).1))
        (fun q hq => (hHD_ball_sub hq).2)
  have hHD_core : ∀ x ∈ Metric.ball y_D (2 * R_D), H_D (x, 0) = (x, 0) := fun x hx => by
    have h1 : ‖x - y_D‖ < 2 * R_D := by rwa [Metric.mem_ball, dist_eq_norm] at hx
    dsimp only [H_D]; rw [hΞ_str_0 (x - y_D) (by linarith), add_sub_cancel]
    dsimp only [discCoreMap4D]
    rw [(heD_inv x 0 (by linarith) (by rw [norm_zero]; exact hr_D_pos)).2, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hHD_lin : ∀ v : Euc 2, fderiv ℝ (fun w : Euc 2 => (H_D (y_D, w)).2) 0 v =
      WithLp.toLp 2 ![a_D * v 0 + b_D * v 1, c_D * v 0 + d_D * v 1] := by
    have hEq_fn : (fun w : Euc 2 => (H_D (y_D, w)).2) =
        (fun w : Euc 2 => (euc4ToEuc2Prod (e_D (discCoreMap4D F (Φ_arc w)))).2) ∘ (flipEuc2CLE flip_t : Euc 2 → Euc 2) := by
      funext w; dsimp only [H_D, Function.comp_apply, flipEuc2CLE]; rw [sub_self, hΞ_str_core w]; rfl
    have hdiff : DifferentiableAt ℝ (fun w : Euc 2 => (euc4ToEuc2Prod (e_D (discCoreMap4D F (Φ_arc w)))).2) 0 :=
      ((contDiff_snd.comp euc4ProdCLE.contDiff).contDiffAt.comp 0 hFa_eD_cd).differentiableAt (by simp)
    rw [hEq_fn, fderiv_comp 0 (by simpa [flipEuc2CLE, flipEuc2_zero] using hdiff) (flipEuc2CLE flip_t).differentiableAt,
      (flipEuc2CLE flip_t).hasFDerivAt.fderiv]
    intro v; simpa [flipEuc2CLE, flipEuc2_zero] using hLD_mat v
  have hRD_open : Metric.ball y_D R_D ⊆ OpenD2 := (Metric.ball_subset_ball (by linarith)).trans h2rD_open
  obtain ⟨ρ_D, σ_D, hρD_pos, hρD_lt, hσD_pos, _, hσD_rw, halign_D⟩ :=
    align_disc_framing_locally D hD_bij y_D hR_D_pos hR_D_pos hRD_open H_D hHD_cd hHD_core hdet_D hHD_lin
  -- Step 7: Align `g` locally around `u_g`
  obtain ⟨r_g, e_g, hr_g_pos, _, heg_max, heg_tgt, heg_src, heg_inv⟩ :=
    sphere_local_plus_chart_4d g hg_bij u_g flip_b
  let ψ_gb : Euc 2 → M := fun q => g.extMap (sphereReflectTo u_g (sphereS2HemispherePlus (flipEuc2 flip_b q)), 0)
  have hgF_tr_fl_b : manifoldTransverseSign4D orient (fun v : Euc 2 => discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + v))) ψ_gb 0 0 ≠ 0 := by
    have hψ_diff : DifferentiableAt ℝ (chartAt Euc4 (ψ_g0 0) ∘ ψ_g0) 0 := by
      let c := chartAt Euc4 (ψ_g0 0)
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))).comp 0 hψ_g0_sm.contMDiffAt)).differentiableAt (by simp)
    have h1 : manifoldTransverseSign4D orient ψ_gb (discCoreMap4D F ∘ Φ_fl) 0 (WithLp.toLp 2 ![1, 0]) ≠ 0 := by
      change manifoldTransverseSign4D orient (ψ_g0 ∘ (flipEuc2CLE flip_b : Euc 2 → Euc 2)) (discCoreMap4D F ∘ Φ_fl) 0 (WithLp.toLp 2 ![1, 0]) ≠ 0
      rw [manifoldTransverseSign4D_comp_diffeo_left orient (by simpa [flipEuc2CLE, flipEuc2_zero] using hψ_diff)
        (flipEuc2CLE flip_b).differentiableAt (by rw [(flipEuc2CLE flip_b).hasFDerivAt.fderiv]; exact det_ne_zero_of_bijective_euc2 (flipEuc2CLE flip_b).bijective)]
      intro h0; apply hgF_tr_raw
      rcases mul_eq_zero.mp h0 with h1' | h2'
      · split_ifs at h1'; all_goals norm_num at h1'
      · simpa [flipEuc2CLE, flipEuc2_zero] using h2'
    have h2 : manifoldTransverseSign4D orient (discCoreMap4D F ∘ Φ_fl) ψ_gb (WithLp.toLp 2 ![1, 0]) 0 ≠ 0 := by
      rw [manifoldTransverseSign4D_swap orient (by dsimp only [ψ_gb, Function.comp_apply]; rw [flipEuc2_zero, hΦfl_1]; exact hψ_g0_0)]; exact h1
    have hFfl_diff : DifferentiableAt ℝ (chartAt Euc4 ((discCoreMap4D F ∘ Φ_fl) (WithLp.toLp 2 ![1, 0])) ∘ (discCoreMap4D F ∘ Φ_fl)) (WithLp.toLp 2 ![1, 0]) := by
      let c := chartAt Euc4 ((discCoreMap4D F ∘ Φ_fl) (WithLp.toLp 2 ![1, 0]))
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))).comp (WithLp.toLp 2 ![1, 0]) (hF_core_sm.comp hΦfl_cd.contMDiff).contMDiffAt)).differentiableAt (by simp)
    have hsh_fd : fderiv ℝ (fun v : Euc 2 => (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) + v) 0 = ContinuousLinearMap.id ℝ (Euc 2) :=
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : Euc 2)).const_add _).fderiv
    change manifoldTransverseSign4D orient ((discCoreMap4D F ∘ Φ_fl) ∘ fun v => (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) + v) ψ_gb 0 0 ≠ 0
    have htr_sh := manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D F ∘ Φ_fl) (β := ψ_gb)
      (h := fun v => (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) + v) (x := 0) (y := 0) (by simpa using hFfl_diff)
      ((differentiableAt_const _).fun_add differentiableAt_id) (by rw [hsh_fd]; simp)
    rw [htr_sh]
    intro h0; apply h2
    rcases mul_eq_zero.mp h0 with h1' | h2'
    · split_ifs at h1'; all_goals norm_num at h1'
    · simpa using h2'
  have hF1_mem_eg : discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + 0)) ∈ e_g.source := by
    rw [add_zero, hΦfl_1, ← hψ_g0_0, heg_src, heg_tgt]
    refine ⟨euc2ProdToEuc4 (0, 0), ⟨(0, 0), ⟨Metric.mem_ball_self hr_g_pos, Metric.mem_ball_self hr_g_pos⟩, rfl⟩, ?_⟩
    dsimp only [ψ_g0]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, flipEuc2_zero]
  have hg_horiz_eg : ∀ᶠ q in 𝓝 (0 : Euc 2), e_g (ψ_gb q) = euc2ProdToEuc4 (q, 0) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_g_pos)] with q hq
    simpa [ψ_gb, euc4ToEuc2Prod_euc2ProdToEuc4] using (heg_inv q 0 (mem_ball_zero_iff.mp hq) (by simpa using hr_g_pos)).2
  have hF1_eg_cd : ContDiffAt ℝ ∞ (e_g ∘ fun v : Euc 2 => discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + v))) 0 :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas heg_max).contMDiffAt (e_g.open_source.mem_nhds hF1_mem_eg)).comp 0
        ((hF_core_sm.comp hΦfl_cd.contMDiff).comp (contDiff_const.add contDiff_id).contMDiff).contMDiffAt
  have hLg_bij : Function.Bijective (fderiv ℝ (fun v : Euc 2 => (euc4ToEuc2Prod (e_g (discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + v))))).2) 0) :=
    transverse_chart_normal_fderiv_bijective orient e_g heg_max
      (by rw [add_zero, hΦfl_1]; dsimp only [ψ_gb]; rw [flipEuc2_zero]; exact hψ_g0_0.symm)
      hF1_mem_eg hg_horiz_eg hF1_eg_cd
      ((hF_core_sm.continuous.comp hΦfl_cd.continuous).comp (continuous_const.add continuous_id)).continuousAt
      (hψ_g0_sm.continuous.comp (flipEuc2_contDiff flip_b).continuous).continuousAt hgF_tr_fl_b
  obtain ⟨flip_g, a_g, b_g, c_g, d_g, hdet_g, hLg_mat⟩ := exists_flip_pos_det_2d _ hLg_bij
  let ε_g : ℝ := if flip_g then -1 else 1
  have hε_g : ε_g = 1 ∨ ε_g = -1 := by cases flip_g <;> simp [ε_g]
  have h1_plus_fl : ∀ v : Euc 2, WithLp.toLp 2 ![1 + v 0, ε_g * v 1] = WithLp.toLp 2 ![1, 0] + flipEuc2 flip_g v := fun v => by
    cases flip_g <;> (ext i; fin_cases i <;> simp [ε_g, flipEuc2])
  let f_g : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun p => (WithLp.toLp 2 ![1 + p.2 0, ε_g * p.2 1], p.1)
  have hfg_cd : ContDiff ℝ ∞ f_g := by
    have heq : f_g = fun p => (WithLp.toLp 2 ![1, 0] + flipEuc2 flip_g p.2, p.1) := by funext p; dsimp only [f_g]; rw [h1_plus_fl]
    rw [heq]; exact (contDiff_const.add ((flipEuc2_contDiff flip_g).comp contDiff_snd)).prodMk contDiff_fst
  let H_g : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun p => euc4ToEuc2Prod (e_g (Ξ_str (f_g p)))
  have hHg_open : IsOpen {p : Euc 2 × Euc 2 | f_g p ∈ U_str ∧ Ξ_str (f_g p) ∈ e_g.source} :=
    (hΞ_str_sm.continuousOn.comp hfg_cd.continuous.continuousOn (fun _ h => h)).isOpen_inter_preimage
      (hU_str_open.preimage hfg_cd.continuous) e_g.open_source
  have hHg_mem0 : ((0 : Euc 2), (0 : Euc 2)) ∈ {p : Euc 2 × Euc 2 | f_g p ∈ U_str ∧ Ξ_str (f_g p) ∈ e_g.source} := by
    have h10 : f_g (0, 0) = (WithLp.toLp 2 ![1, 0], 0) := by apply Prod.ext; (ext i; fin_cases i <;> simp [f_g]); rfl
    show f_g (0, 0) ∈ U_str ∧ Ξ_str (f_g (0, 0)) ∈ e_g.source
    rw [h10]
    refine ⟨⟨by change -δ_s / 2 < 1; linarith, by change (1 : ℝ) < 1 + δ_s / 2; linarith,
      by change |(0 : ℝ)| < r_t / 2; simpa, by rw [norm_zero]; positivity⟩, ?_⟩
    rw [hΞ_str_core]; simpa [add_zero] using hF1_mem_eg
  obtain ⟨ε_Hg, hε_Hg_pos, hε_Hg_sub⟩ := Metric.mem_nhds_iff.mp (hHg_open.mem_nhds hHg_mem0)
  set R_g : ℝ := min (min (r_g / 4) (ρ_str / 2)) (min (1 / 4) (ε_Hg / 4))
  have hR_g_pos : 0 < R_g := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by norm_num) (by positivity))
  have hR_g_le : R_g ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hHg_ball_sub : Metric.ball (0 : Euc 2) (2 * R_g) ×ˢ Metric.ball (0 : Euc 2) (2 * R_g) ⊆
      {p : Euc 2 × Euc 2 | f_g p ∈ U_str ∧ Ξ_str (f_g p) ∈ e_g.source} := fun p hp => by
    apply hε_Hg_sub; rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have hR_ε : R_g ≤ ε_Hg / 4 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [Metric.mem_ball.mp hp.1], by linarith [Metric.mem_ball.mp hp.2]⟩
  have hHg_cd : ContDiffOn ℝ ∞ H_g (Metric.ball (0 : Euc 2) (2 * R_g) ×ˢ Metric.ball (0 : Euc 2) (2 * R_g)) :=
    euc4ProdCLE.contDiff.comp_contDiffOn <| contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_of_mem_maximalAtlas heg_max).comp
        (hΞ_str_sm.comp hfg_cd.contMDiff.contMDiffOn (fun p hp => (hHg_ball_sub hp).1))
        (fun p hp => (hHg_ball_sub hp).2)
  have hHg_core : ∀ q ∈ Metric.ball (0 : Euc 2) (2 * R_g), H_g (q, 0) = (q, 0) := fun q hq => by
    have h1 : ‖q‖ < 2 * R_g := mem_ball_zero_iff.mp hq
    have hRg_str : R_g ≤ ρ_str / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hRg_rg : R_g ≤ r_g / 4 := (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [H_g, f_g]
    have h10 : (WithLp.toLp 2 ![1 + (0 : Euc 2) 0, ε_g * (0 : Euc 2) 1] : Euc 2) = WithLp.toLp 2 ![1, 0] := by ext i; fin_cases i <;> simp
    rw [h10, hΞ_str_1 q (by linarith)]
    simpa [ψ_g0, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg euc4ToEuc2Prod (heg_inv q 0 (by linarith) (by rw [norm_zero]; exact hr_g_pos)).2
  have hHg_lin : ∀ v : Euc 2, fderiv ℝ (fun w : Euc 2 => (H_g (0, w)).2) 0 v =
      WithLp.toLp 2 ![a_g * v 0 + b_g * v 1, c_g * v 0 + d_g * v 1] := by
    have hEq_fn : (fun w : Euc 2 => (H_g (0, w)).2) =
        (fun v : Euc 2 => (euc4ToEuc2Prod (e_g (discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + v))))).2) ∘ (flipEuc2CLE flip_g : Euc 2 → Euc 2) := by
      funext w
      change (euc4ToEuc2Prod (e_g (Ξ_str (WithLp.toLp 2 ![1 + w 0, ε_g * w 1], 0)))).2 =
        (euc4ToEuc2Prod (e_g (discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + flipEuc2 flip_g w))))).2
      rw [h1_plus_fl, hΞ_str_core]
    have hdiff : DifferentiableAt ℝ (fun v : Euc 2 => (euc4ToEuc2Prod (e_g (discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + v))))).2) 0 :=
      ((contDiff_snd.comp euc4ProdCLE.contDiff).contDiffAt.comp 0 hF1_eg_cd).differentiableAt (by simp)
    rw [hEq_fn, fderiv_comp 0 (by simpa [flipEuc2CLE, flipEuc2_zero] using hdiff) (flipEuc2CLE flip_g).differentiableAt,
      (flipEuc2CLE flip_g).hasFDerivAt.fderiv]
    intro v; simpa [flipEuc2CLE, flipEuc2_zero] using hLg_mat v
  obtain ⟨ρ_g, σ_g, hρg_pos, hρg_lt, hσg_pos, _, hσg_rw, halign_g⟩ :=
    align_sphere_framing_locally g hg_bij u_g flip_b hR_g_pos hR_g_le hR_g_pos H_g hHg_cd hHg_core hdet_g hHg_lin
  -- Step 8: Separation radii + choose `ρ₀ ≤ min (ρ_D / 2) (ρ_g / 2)` and `η ≤ swarmW04CEtaTube`!
  obtain ⟨r_sep_C, hr_sep_C_pos, hr_sep_C_disj⟩ :=
    disc_extMap_disjoint_compact_of_core_disjoint F hK_arc_cpt hC_cpt (hC_disj.mono_left (Set.image_mono hK_arc_sub))
  let U_outer_open : Set (Euc 2) :=
    Φ_fl_inv ⁻¹' {u : Euc 2 | -δ_s_raw < u 0 ∧ u 0 < 1 + δ_s_raw ∧ |u 1| < r_t_raw}
  have hU_outer_open : IsOpen U_outer_open :=
    ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).inter
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs) continuous_const))).preimage
        ((flipEuc2_contDiff flip_t).continuous.comp hΦainv_cd.continuous)
  have hK_arc_sub_Uouter : K_arc ⊆ U_outer_open := by
    rintro _ ⟨u, hu, rfl⟩
    show -δ_s_raw < (Φ_fl_inv (Φ_fl u)) 0 ∧ (Φ_fl_inv (Φ_fl u)) 0 < 1 + δ_s_raw ∧ |(Φ_fl_inv (Φ_fl u)) 1| < r_t_raw
    rw [hΦfl_linv]
    exact ⟨by linarith only [hu.1.1, hδ_half, hδ_s_raw], by linarith only [hu.1.2, hδ_half, hδ_s_raw], by linarith only [hu.2, hr_half, hr_t_raw]⟩
  have hUouter_sub_Kouter : U_outer_open ⊆ K_outer := fun x hx => by
    refine ⟨Φ_fl_inv x, ⟨⟨hx.1.le, hx.2.1.le⟩, hx.2.2.le⟩, ?_⟩
    dsimp only [Φ_fl, Φ_fl_inv, Function.comp_apply]; rw [flipEuc2_involutive, hΦa_rinv]
  let S_F_far_all : Set M := F.core '' {x : ClosedD2 | x.1 ∉ U_outer_open}
  have hSF_all_cpt : IsCompact S_F_far_all :=
    ((isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
      (hU_outer_open.isClosed_compl.preimage continuous_subtype_val) (Set.subset_univ _)).image F.core.continuous
  obtain ⟨r_sep_Fall, hr_sep_Fall_pos, hr_sep_Fall_disj⟩ :
      ∃ r_sep_Fall : ℝ, 0 < r_sep_Fall ∧
        ((∀ x₁ ∈ OpenD2 \ Z, ∀ x₂ : ClosedD2, F.core x₂ = discCoreMap4D F x₁ → x₂.1 = x₁) →
          Disjoint (F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_sep_Fall))) S_F_far_all) := by
    by_cases hall : ∀ x₁ ∈ OpenD2 \ Z, ∀ x₂ : ClosedD2, F.core x₂ = discCoreMap4D F x₁ → x₂.1 = x₁
    · have hdisj : Disjoint (discCoreMap4D F '' K_arc) S_F_far_all := by
        rw [Set.disjoint_left]; rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
        exact hx₂ ((hall x₁ (hK_arc_sub hx₁) x₂ hEq).symm ▸ hK_arc_sub_Uouter hx₁)
      obtain ⟨r, hr, hd⟩ := disc_extMap_disjoint_compact_of_core_disjoint F hK_arc_cpt hSF_all_cpt hdisj
      exact ⟨r, hr, fun _ => hd⟩
    · exact ⟨1, zero_lt_one, fun h => False.elim (hall h)⟩
  let S_D_far : Set M := D.core '' {x : ClosedD2 | 2 * ρ_str ≤ ‖(x : Euc 2) - y_D‖}
  have hSD_cpt : IsCompact S_D_far :=
    ((isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
      (isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm))
      (Set.subset_univ _)).image D.core.continuous
  have hSD_disj : Disjoint (discCoreMap4D F '' K_arc) S_D_far := by
    rw [Set.disjoint_left]; rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    have hy := hD_only x₂ ⟨x₁, hK_arc_sub hx₁, hEq.symm⟩
    have h0 : ‖(x₂ : Euc 2) - y_D‖ = 0 := by rw [hy, sub_self, norm_zero]
    have hx2_ge : 2 * ρ_str ≤ ‖(x₂ : Euc 2) - y_D‖ := hx₂
    linarith only [hx2_ge, h0, hρ_str_pos]
  obtain ⟨r_sep_D, hr_sep_D_pos, hr_sep_D_disj⟩ :=
    disc_extMap_disjoint_compact_of_core_disjoint F hK_arc_cpt hSD_cpt hSD_disj
  set c_g_cut : ℝ := (1 - (min (1 / 2) ρ_str) ^ 2) / (1 + (min (1 / 2) ρ_str) ^ 2)
  let S_g_far : Set M := g.core '' {w : SphereS2 | (sphereReflectTo u_g w.1) 2 ≤ c_g_cut}
  have hSg_cpt : IsCompact S_g_far :=
    ((isCompact_univ : IsCompact (Set.univ : Set SphereS2)).of_isClosed_subset
      (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        ((contDiff_sphereReflectTo u_g).continuous.comp continuous_subtype_val)) continuous_const)
      (Set.subset_univ _)).image g.core.continuous
  have hSg_disj : Disjoint (discCoreMap4D F '' K_arc) S_g_far := by
    rw [Set.disjoint_left]; rintro _ ⟨x₁, hx₁, rfl⟩ ⟨w, hw, hEq⟩
    have hwu : w = u_g := hg_only w ⟨x₁, hK_arc_sub hx₁, hEq.symm⟩
    have h1 : (sphereReflectTo u_g w.1) 2 = 1 := by
      rw [hwu]
      have hu1 : sphereReflectTo u_g u_g.1 = northPoleS2.1 := by
        have := sphereReflectTo_northPole u_g
        have h2 := congrArg (sphereReflectTo u_g) this
        rw [sphereReflectTo_involutive] at h2; exact h2.symm
      rw [hu1]; rfl
    have hm_pos : 0 < min (1 / 2) ρ_str := lt_min (by norm_num) hρ_str_pos
    have hclt : c_g_cut < 1 := by
      dsimp only [c_g_cut]; rw [div_lt_one (by positivity)]; nlinarith only [hm_pos]
    have hw_le : (sphereReflectTo u_g w.1) 2 ≤ c_g_cut := hw
    linarith only [h1, hclt, hw_le]
  obtain ⟨r_sep_g, hr_sep_g_pos, hr_sep_g_disj⟩ :=
    disc_extMap_disjoint_compact_of_core_disjoint F hK_arc_cpt hSg_cpt hSg_disj
  have hC_pos : 0 < C_high := lt_of_lt_of_le hc_low_pos hc_le_C
  set r_sep_all : ℝ := min (min r_tube_max r_v0_raw) (min (min r_sep_C r_sep_Fall) (min r_sep_D r_sep_g))
  have hr_sep_all_pos : 0 < r_sep_all :=
    lt_min (lt_min hr_tube_max hr_v0_raw_pos) (lt_min (lt_min hr_sep_C_pos hr_sep_Fall_pos) (lt_min hr_sep_D_pos hr_sep_g_pos))
  set ρ₀ : ℝ := min (min (ρ_D / 2) (ρ_g / 2)) (min (min (1 / 2) ρ_str) (min (r_sep_all / (2 * C_high)) (min (1 / (2 * C_high)) (r_D / 2))))
  have hρ₀_pos : 0 < ρ₀ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (lt_min (by norm_num) hρ_str_pos) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hρ₀_le_D2 : ρ₀ ≤ ρ_D / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ₀_le_g2 : ρ₀ ≤ ρ_g / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ₀_le_half : ρ₀ ≤ 1 / 2 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hρ₀_le_str : ρ₀ ≤ ρ_str := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hρ₀_le_sep : ρ₀ ≤ r_sep_all / (2 * C_high) := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρ₀_le_one : ρ₀ ≤ 1 / (2 * C_high) := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρ₀_le_rD : ρ₀ ≤ r_D / 2 := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  set η : ℝ := min (min σ_D σ_g) (min swarmW04CEtaTube (min (δ_s / 16) (r_t / 16)))
  have hη_pos : 0 < η := lt_min (lt_min hσD_pos hσg_pos) (lt_min swarmW04C_etaTube_pos (lt_min (by positivity) (by positivity)))
  have hη_le_σD : η ≤ σ_D := (min_le_left _ _).trans (min_le_left _ _)
  have hη_le_σg : η ≤ σ_g := (min_le_left _ _).trans (min_le_right _ _)
  have hη_le_t : η ≤ swarmW04CEtaTube := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_s : η ≤ δ_s / 16 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hη_le_rt : η ≤ r_t / 16 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨D_al, hDal_core, hDal_bij, hDal_out, hDal_in, hDal_rng, hDal_int⟩ := halign_D η hη_pos hη_le_σD
  obtain ⟨g_al, hgal_core, hgal_bij, hgal_in, hgal_rng⟩ := halign_g η hη_pos hη_le_σg
  -- Step 9: Build `Φ_pipe`, promote to `pipeChart : SmoothChart4D M K` (`e.target = Set.univ`) via Section 1!
  let Φ_pipe : Euc4 → M := fun y => Ξ_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)
  let U_pipe : Set Euc4 := {y : Euc4 | -(δ_s / 2) < y 0 ∧ y 0 < 1 + δ_s / 2 ∧ |y 1| < r_t / 2 ∧ ‖(euc4ToEuc2Prod y).2‖ < 3 / 2}
  have hpipe_to_str : ∀ y ∈ U_pipe, ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2) ∈ U_str := fun y hy => by
    refine ⟨by change -δ_s / 2 < y 0; linarith only [hy.1], hy.2.1, hy.2.2.1, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos]; nlinarith only [hy.2.2.2, hρ₀_le_str, hρ₀_pos]
  have hΦ_pipe_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_pipe U_pipe :=
    hΞ_str_sm.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
      ((contDiff_snd.comp euc4ProdCLE.contDiff).const_smul ρ₀)).contMDiff.contMDiffOn hpipe_to_str
  have hΦ_pipe_inj : Set.InjOn Φ_pipe U_pipe := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have hq1 := hpipe_to_str y₁ hy₁; have hq2 := hpipe_to_str y₂ hy₂
    have hs1 : euc2ProdToEuc4 (S_str ((euc4ToEuc2Prod y₁).1, ρ₀ • (euc4ToEuc2Prod y₁).2)) ∈ U_box_euc4 := by
      have hb := hS_in_box _ hq1; exact ⟨hb.1, hb.2.1, hb.2.2.1, by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hb.2.2.2⟩
    have hs2 : euc2ProdToEuc4 (S_str ((euc4ToEuc2Prod y₂).1, ρ₀ • (euc4ToEuc2Prod y₂).2)) ∈ U_box_euc4 := by
      have hb := hS_in_box _ hq2; exact ⟨hb.1, hb.2.1, hb.2.2.1, by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hb.2.2.2⟩
    have hS_eq : S_str ((euc4ToEuc2Prod y₁).1, ρ₀ • (euc4ToEuc2Prod y₁).2) = S_str ((euc4ToEuc2Prod y₂).1, ρ₀ • (euc4ToEuc2Prod y₂).2) := by
      have h1 := congrArg (fun m => euc4ToEuc2Prod (e_box m)) hEq
      change euc4ToEuc2Prod (e_box (Ξ₀_fl (euc2ProdToEuc4 (S_str _)))) = euc4ToEuc2Prod (e_box (Ξ₀_fl (euc2ProdToEuc4 (S_str _)))) at h1
      rw [heb_left' _ hs1, heb_left' _ hs2, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1; exact h1
    have hp_eq := hS_inj hq1 hq2 hS_eq
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod y₁, ← euc2ProdToEuc4_euc4ToEuc2Prod y₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext (Prod.mk.inj hp_eq).1 (smul_right_injective (Euc 2) hρ₀_pos.ne' (Prod.mk.inj hp_eq).2))
  have hΦ_pipe_bij : ∀ y, -(δ_s / 2) < y 0 → y 0 < 1 + δ_s / 2 → |y 1| < r_t / 2 → ‖(euc4ToEuc2Prod y).2‖ < 3 / 2 →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_pipe y) ∘ Φ_pipe) y) := by
    intro y h1 h2 h3 h4
    have hq := hpipe_to_str y ⟨h1, h2, h3, h4⟩; have hb := hS_in_box _ hq
    set s := S_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)
    have h1_open : Φ_fl s.1 ∈ OpenD2 := (hΦfl_rect s.1 ⟨hb.1.le, hb.2.1.le⟩ hb.2.2.1.le).1
    have h2_cl : flipEuc2 flip_F s.2 ∈ ClosedD2 := by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact (hb.2.2.2.trans hr_v0_lt1).le
    let p_sh : StandardHandle := (⟨Φ_fl s.1, Metric.ball_subset_closedBall h1_open⟩, ⟨flipEuc2 flip_F s.2, h2_cl⟩)
    let L_scale : Euc4 →L[ℝ] (Euc 2 × Euc 2) :=
      ((ContinuousLinearMap.id ℝ (Euc 2)).prodMap (ρ₀ • ContinuousLinearMap.id ℝ (Euc 2))).comp (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2))
    let T_fl : Euc 2 × Euc 2 → Euc4 := fun q => euc2ProdToEuc4 (Φ_fl q.1, flipEuc2 flip_F q.2)
    have hLsc_bij : Function.Bijective L_scale :=
      (Function.bijective_id.prodMap ⟨fun v₁ v₂ h => smul_right_injective (Euc 2) hρ₀_pos.ne' h,
        fun w => ⟨ρ₀⁻¹ • w, by simp [smul_smul, mul_inv_cancel₀ hρ₀_pos.ne']⟩⟩).comp euc4ProdCLE.bijective
    have hTfl_hfd : HasFDerivAt T_fl ((euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
        ((fderiv ℝ Φ_fl s.1).prodMap (flipEuc2CLE flip_F : Euc 2 →L[ℝ] Euc 2))) s :=
      euc4ProdCLE.symm.hasFDerivAt.comp s
        (((hΦfl_cd.differentiable (by simp) _).hasFDerivAt.comp s hasFDerivAt_fst).prodMk
          ((flipEuc2CLE flip_F).hasFDerivAt.comp s hasFDerivAt_snd))
    let c := chartAt Euc4 (Φ_pipe y)
    have hval_s : F.extMap (T_fl s) = Φ_pipe y := by dsimp only [Φ_pipe, Ξ_str, Ξ₀_fl, T_fl, s]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hF_diff : DifferentiableAt ℝ (c ∘ F.extMap) (T_fl s) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (hval_s ▸ mem_chart_source _ _))).comp (T_fl s) F.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hS_at : DifferentiableAt ℝ S_str (L_scale y) := (hS_cd.contDiffAt (hU_str_open.mem_nhds hq)).differentiableAt (by simp)
    have hcomp_eq : c ∘ Φ_pipe = (((c ∘ F.extMap) ∘ T_fl) ∘ S_str) ∘ L_scale := by
      funext z
      change c (Ξ_str ((euc4ToEuc2Prod z).1, ρ₀ • (euc4ToEuc2Prod z).2)) =
        c (F.extMap (T_fl (S_str ((euc4ToEuc2Prod z).1, ρ₀ • (euc4ToEuc2Prod z).2))))
      dsimp only [Ξ_str, Ξ₀_fl, T_fl]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have htot := ((hF_diff.hasFDerivAt.comp s hTfl_hfd).comp (L_scale y) hS_at.hasFDerivAt).comp y L_scale.hasFDerivAt
    rw [hcomp_eq, htot.fderiv]
    have hF_bij_s : Function.Bijective (fderiv ℝ (c ∘ F.extMap) (T_fl s)) := by
      have hTs_eq : T_fl s = handleToEuc4 p_sh := rfl
      have hc_eq : c = chartAt Euc4 (F.extMap (handleToEuc4 p_sh)) := by rw [← hTs_eq, hval_s]
      rw [hTs_eq, hc_eq]; exact hF_bij p_sh
    have hTfl_bij : Function.Bijective ((euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
        ((fderiv ℝ Φ_fl s.1).prodMap (flipEuc2CLE flip_F : Euc 2 →L[ℝ] Euc 2))) :=
      euc4ProdCLE.symm.bijective.comp ((hΦfl_bij s.1).prodMap (flipEuc2CLE flip_F).bijective)
    exact hF_bij_s.comp (hTfl_bij.comp ((hS_bij _ hq).comp hLsc_bij))
  have hΦ_pipe_avoid : ∀ y, -(δ_s / 2) < y 0 → y 0 < 1 + δ_s / 2 → |y 1| < r_t / 2 → ‖(euc4ToEuc2Prod y).2‖ < 3 / 2 →
      Φ_pipe y ∉ K := fun y h1 h2 h3 h4 => by
    have hb := hS_in_box _ (hpipe_to_str y ⟨h1, h2, h3, h4⟩)
    set s := S_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)
    let p_sh : StandardHandle :=
      (⟨Φ_fl s.1, Metric.ball_subset_closedBall (hΦfl_rect s.1 ⟨hb.1.le, hb.2.1.le⟩ hb.2.2.1.le).1⟩,
       ⟨flipEuc2 flip_F s.2, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact (hb.2.2.2.trans hr_v0_lt1).le⟩)
    exact Set.disjoint_left.mp F.disjoint_K ⟨p_sh, (F.extMap_eq p_sh).symm.trans (by
      dsimp only [Φ_pipe, Ξ_str, Ξ₀_fl, p_sh, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4])⟩
  obtain ⟨pipeChart, hInv, hpc_ctr, hpc_sc, hpc_rad, hpc_tgt, hpc_img, hpc_inv, hpc_id⟩ :=
    swarmW07_pipeChart_of_openBox (a := δ_s / 2) (b := r_t / 2) (by positivity) (by positivity)
      Φ_pipe hΦ_pipe_sm hΦ_pipe_inj hΦ_pipe_bij hΦ_pipe_avoid
  -- Step 10: Bounded-`w` matching of `D_al` and `g_al` against `pipeChart.scaledEmbed`, then promote to all-`w`!
  have hmatch_D_bd : ∀ x w : Euc 2, ‖x - y_D‖ < (6 / 5 : ℝ) * ρ₀ → ‖w‖ ^ 2 ≤ 2 →
      D_al.extMap (euc2ProdToEuc4 (x, w)) = pipeChart.scaledEmbed (euc2ProdToEuc4 (η • w, ρ₀⁻¹ • (x - y_D))) := by
    intro x w hx hw
    have hxD : ‖x - y_D‖ ≤ ρ_D := by linarith only [hx, hρ₀_le_D2, hρ₀_pos]
    rw [hDal_in x w hxD hw]
    have hxw_in : (x, η • w) ∈ Metric.ball y_D (2 * R_D) ×ˢ Metric.ball (0 : Euc 2) (2 * R_D) := by
      refine ⟨by rw [Metric.mem_ball, dist_eq_norm]; linarith only [hxD, hρD_lt, hR_D_pos], ?_⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
      have hw_lt2 : ‖w‖ < 2 := by nlinarith only [hw, norm_nonneg w]
      have h1 : η * ‖w‖ < σ_D * 2 := by nlinarith only [hη_le_σD, hw_lt2, hη_pos, norm_nonneg w]
      linarith only [h1, hσD_rw, hR_D_pos]
    have hsrc : Ξ_str (η • w, x - y_D) ∈ e_D.source := (hHD_ball_sub hxw_in).2
    have htgt : e_D (Ξ_str (η • w, x - y_D)) ∈ e_D.target := e_D.map_source hsrc
    rw [heD_tgt] at htgt
    rcases htgt with ⟨⟨x', w'⟩, ⟨hx', hw'⟩, hEq⟩
    dsimp only [H_D]; rw [← hEq, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hinv := (heD_inv x' w' (by rwa [Metric.mem_ball, dist_eq_norm] at hx') (mem_ball_zero_iff.mp hw')).1
    rw [← hinv, hEq, e_D.left_inv hsrc]
    have hΦ_eq : Ξ_str (η • w, x - y_D) = Φ_pipe (euc2ProdToEuc4 (η • w, ρ₀⁻¹ • (x - y_D))) := by
      dsimp only [Φ_pipe]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hρ₀_pos.ne', one_smul]
    rw [hΦ_eq]
    symm
    have hw_le32 : ‖w‖ ≤ 3 / 2 := by nlinarith only [hw, norm_nonneg w]
    have hw0 : |w 0| ≤ 3 / 2 := (Real.norm_eq_abs (w 0) ▸ (PiLp.norm_apply_le w (0 : Fin 2))).trans hw_le32
    have hw1 : |w 1| ≤ 3 / 2 := (Real.norm_eq_abs (w 1) ▸ (PiLp.norm_apply_le w (1 : Fin 2))).trans hw_le32
    have hηw0 : |η * w 0| ≤ δ_s / 4 := by
      rw [abs_mul, abs_of_pos hη_pos]; nlinarith only [hη_le_s, hw0, hη_pos, hδ_s]
    have hηw1 : |η * w 1| ≤ r_t / 4 := by
      rw [abs_mul, abs_of_pos hη_pos]; nlinarith only [hη_le_rt, hw1, hη_pos, hr_t]
    refine hpc_id _ ?_ ?_ ?_ ?_
    · change -((δ_s / 2) / 2) ≤ (η • w) 0; simp only [PiLp.smul_apply, smul_eq_mul]; linarith only [(abs_le.mp hηw0).1]
    · change (η • w) 0 ≤ 1 + (δ_s / 2) / 2; simp only [PiLp.smul_apply, smul_eq_mul]; linarith only [(abs_le.mp hηw0).2]
    · change |(η • w) 1| ≤ (r_t / 2) / 2; simp only [PiLp.smul_apply, smul_eq_mul]; linarith only [hηw1]
    · rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos,
        inv_mul_eq_div, div_le_iff₀ hρ₀_pos]; linarith only [hx, hρ₀_pos]
  have hmatch_g_bd : ∀ q w' : Euc 2, ‖q‖ < (6 / 5 : ℝ) * ρ₀ → ‖w'‖ ^ 2 ≤ 2 →
      g_al.extMap (sphereReflectTo u_g (sphereS2HemispherePlus (flipEuc2 flip_b q)), w') =
        pipeChart.scaledEmbed (euc2ProdToEuc4 (WithLp.toLp 2 ![1 + η * w' 0, ε_g * η * w' 1], ρ₀⁻¹ • q)) := by
    intro q w' hq hw'
    have hqg : ‖q‖ ≤ ρ_g := by linarith only [hq, hρ₀_le_g2, hρ₀_pos]
    rw [hgal_in q w' hqg hw']
    have hqw_in : (q, η • w') ∈ Metric.ball (0 : Euc 2) (2 * R_g) ×ˢ Metric.ball (0 : Euc 2) (2 * R_g) := by
      refine ⟨by rw [mem_ball_zero_iff]; linarith only [hqg, hρg_lt, hR_g_pos], ?_⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
      have hw'_lt2 : ‖w'‖ < 2 := by nlinarith only [hw', norm_nonneg w']
      have h1 : η * ‖w'‖ < σ_g * 2 := by nlinarith only [hη_le_σg, hw'_lt2, hη_pos, norm_nonneg w']
      linarith only [h1, hσg_rw, hR_g_pos]
    have hsrc : Ξ_str (WithLp.toLp 2 ![1 + (η • w') 0, ε_g * (η • w') 1], q) ∈ e_g.source := (hHg_ball_sub hqw_in).2
    have htgt : e_g (Ξ_str (WithLp.toLp 2 ![1 + (η • w') 0, ε_g * (η • w') 1], q)) ∈ e_g.target := e_g.map_source hsrc
    rw [heg_tgt] at htgt
    rcases htgt with ⟨⟨q', v'⟩, ⟨hq', hv'⟩, hEq⟩
    dsimp only [H_g, f_g]; rw [← hEq, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hinv := (heg_inv q' v' (mem_ball_zero_iff.mp hq') (mem_ball_zero_iff.mp hv')).1
    have hinv' : g.extMap (sphereReflectTo u_g (sphereS2HemispherePlus (flipEuc2 flip_b q')), v') =
        e_g.symm (euc2ProdToEuc4 (q', v')) := by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hinv.symm
    rw [hinv', hEq, e_g.left_inv hsrc]
    have hΦ_eq : Ξ_str (WithLp.toLp 2 ![1 + (η • w') 0, ε_g * (η • w') 1], q) =
        Φ_pipe (euc2ProdToEuc4 (WithLp.toLp 2 ![1 + η * w' 0, ε_g * η * w' 1], ρ₀⁻¹ • q)) := by
      dsimp only [Φ_pipe]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hρ₀_pos.ne', one_smul]
      congr 1; apply Prod.ext
      · ext i; fin_cases i <;> simp [mul_assoc]
      · rfl
    rw [hΦ_eq]
    symm
    have hw'_le32 : ‖w'‖ ≤ 3 / 2 := by nlinarith only [hw', norm_nonneg w']
    have hw0 : |w' 0| ≤ 3 / 2 := (Real.norm_eq_abs (w' 0) ▸ (PiLp.norm_apply_le w' (0 : Fin 2))).trans hw'_le32
    have hw1 : |w' 1| ≤ 3 / 2 := (Real.norm_eq_abs (w' 1) ▸ (PiLp.norm_apply_le w' (1 : Fin 2))).trans hw'_le32
    have hηw0 : |η * w' 0| ≤ δ_s / 4 := by rw [abs_mul, abs_of_pos hη_pos]; nlinarith only [hη_le_s, hw0, hη_pos, hδ_s]
    have hηw1 : |ε_g * η * w' 1| ≤ r_t / 4 := by
      have hεabs : |ε_g| = 1 := by rcases hε_g with h1 | h1 <;> (rw [h1]; norm_num)
      rw [abs_mul, abs_mul, hεabs, one_mul, abs_of_pos hη_pos]; nlinarith only [hη_le_rt, hw1, hη_pos, hr_t]
    refine hpc_id _ ?_ ?_ ?_ ?_
    · change -((δ_s / 2) / 2) ≤ 1 + η * w' 0; linarith only [(abs_le.mp hηw0).1]
    · change 1 + η * w' 0 ≤ 1 + (δ_s / 2) / 2; linarith only [(abs_le.mp hηw0).2]
    · change |ε_g * η * w' 1| ≤ (r_t / 2) / 2; linarith only [hηw1]
    · rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos,
        inv_mul_eq_div, div_le_iff₀ hρ₀_pos]; linarith only [hq, hρ₀_pos]
  obtain ⟨D_m, hDm_fr, hDm_core, _, hDm_bij, hDm_match, hDm_out⟩ :=
    swarmW07_disc_match_all_w D_al hDal_bij pipeChart hpc_tgt hpc_ctr hpc_sc hρ₀_pos hmatch_D_bd
  obtain ⟨g_m, hgm_core_flip, hgm_core, hgm_rng, hgm_pt, hgm_bij, hgm_match, hgm_loc⟩ :=
    swarmW12_sphere_absorb_and_match_all_w g_al hgal_bij pipeChart hpc_tgt hpc_ctr hpc_sc
      u_g flip_b ε_g hε_g hρ₀_pos hρ₀_le_half hmatch_g_bd
  have hgm_flip_eq : ∀ y : SphereS2, g_m.core y = g.core (swarmW12SphereFlipHomeo u_g flip_b y) := fun y => by
    rw [hgm_core_flip y, hgal_core]; rfl
  -- Step 11: Assemble literal `SmoothPipeTubingData D_m g_m` and check all range/avoidance bounds!
  have hcl_open : Metric.closedBall y_D ρ₀ ⊆ OpenD2 := fun x hx =>
    h2rD_open (by rw [Metric.mem_ball]; linarith only [Metric.mem_closedBall.mp hx, hρ₀_le_rD, hr_D_pos])
  let T : SmoothPipeTubingData D_m g_m := {
    x₀ := y_D
    ρ₀ := ρ₀
    ρ₀_pos := hρ₀_pos
    ball_in_open := hcl_open
    u₀ := u_g
    latR := ρ₀ / 4
    latR_pos := by positivity
    η := η
    η_pos := hη_pos
    η_small := hη_le_t.trans (swarmW04C_etaTube_le.trans (by norm_num))
    pipeChart := pipeChart
    pipe_scale := by rw [hpc_sc, hpc_rad]; norm_num
    match_disc := fun x w _ hhi => hDm_match x w hhi
    match_dual := fun x w hlo hhi => hgm_match y_D x w hlo hhi
    dual_loc_inj := hgm_loc }
  set r_out : ℝ := (3 / 2) * C_high * ρ₀
  have hr_out_pos : 0 < r_out := by positivity
  have hr_out_lt_sep : r_out < r_sep_all := by
    have h1 : ρ₀ * (2 * C_high) ≤ r_sep_all := (le_div_iff₀ (by positivity : 0 < 2 * C_high)).mp hρ₀_le_sep
    dsimp only [r_out]; nlinarith only [h1, hC_pos, hρ₀_pos]
  have hr_out_le : r_out ≤ min 1 r_tube_max := by
    refine le_min ?_ (hr_out_lt_sep.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h1 : ρ₀ * (2 * C_high) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 2 * C_high)).mp hρ₀_le_one
    dsimp only [r_out]; nlinarith only [h1, hC_pos, hρ₀_pos]
  have hUtube_sub : Φ_pipe '' U_pipe ⊆ F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out)) := by
    rintro _ ⟨y, hy, rfl⟩
    have hq := hpipe_to_str y hy; have hb := hS_in_box _ hq; have hann := hS_ann _ hq
    set s := S_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)
    refine ⟨euc2ProdToEuc4 (Φ_fl s.1, flipEuc2 flip_F s.2),
      ⟨(Φ_fl s.1, flipEuc2 flip_F s.2),
        ⟨⟨s.1, ⟨⟨hb.1.le, hb.2.1.le⟩, hb.2.2.1.le⟩, rfl⟩, ?_⟩, rfl⟩, ?_⟩
    · rw [mem_ball_zero_iff, flipEuc2_norm]
      have hn : ‖ρ₀ • (euc4ToEuc2Prod y).2‖ < (3 / 2) * ρ₀ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos]; nlinarith only [hy.2.2.2, hρ₀_pos]
      dsimp only [r_out]; nlinarith only [hann.2, hn, hC_pos]
    · dsimp only [Φ_pipe, Ξ_str, Ξ₀_fl, s]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hΞ_str_inj : Set.InjOn Ξ_str U_str := fun q₁ hq₁ q₂ hq₂ hEq => by
    have hs1 : euc2ProdToEuc4 (S_str q₁) ∈ U_box_euc4 := by
      have hb := hS_in_box _ hq₁; exact ⟨hb.1, hb.2.1, hb.2.2.1, by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hb.2.2.2⟩
    have hs2 : euc2ProdToEuc4 (S_str q₂) ∈ U_box_euc4 := by
      have hb := hS_in_box _ hq₂; exact ⟨hb.1, hb.2.1, hb.2.2.1, by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hb.2.2.2⟩
    have hS_eq : S_str q₁ = S_str q₂ := by
      have h1 := congrArg (fun m => euc4ToEuc2Prod (e_box m)) hEq
      change euc4ToEuc2Prod (e_box (Ξ₀_fl (euc2ProdToEuc4 (S_str q₁)))) =
        euc4ToEuc2Prod (e_box (Ξ₀_fl (euc2ProdToEuc4 (S_str q₂)))) at h1
      rw [heb_left' _ hs1, heb_left' _ hs2, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
      exact h1
    exact hS_inj hq₁ hq₂ hS_eq
  have htube_eq_Φ : ∀ u : Euc 2, 1 / 2 ≤ ‖u‖ → ‖u‖ ≤ 1 →
      modelFramedTube4D η (euc2ProdToEuc4 (u, 0)) ∈ U_pipe ∧
      pipeChart.scaledEmbed (modelFramedTube4D η (euc2ProdToEuc4 (u, 0))) =
        Φ_pipe (modelFramedTube4D η (euc2ProdToEuc4 (u, 0))) := by
    intro u hu1 hu2
    set y := modelFramedTube4D η (euc2ProdToEuc4 (u, 0))
    have hη_8 : η ≤ 1 / 8 := hη_le_t.trans (swarmW04C_etaTube_le.trans (by norm_num))
    have hm := modelFramedTube4D_mem_pipeBox (δ_s := δ_s / 4) (r_t := r_t / 4)
      hη_pos hη_8 (by linarith only [hη_le_s, hδ_s]) (by linarith only [hη_le_rt, hr_t])
      hu1 hu2 (by simp : ‖(0 : Euc 2)‖ ^ 2 ≤ 2)
    have hyU : y ∈ U_pipe :=
      ⟨by linarith only [hm.1, hδ_s], by linarith only [hm.2.1, hδ_s],
       by linarith only [hm.2.2.1, hr_t], hm.2.2.2.2⟩
    have hy2_le : ‖(euc4ToEuc2Prod y).2‖ ≤ 5 / 4 := by
      have hvec : (euc4ToEuc2Prod y).2 = (tubeProfileR ‖u‖ / ‖u‖) • u := by
        simp [y, modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hu_pos : 0 < ‖u‖ := by linarith only [hu1]
      have hR_pos : 0 < tubeProfileR ‖u‖ := by linarith only [tubeProfileR_ge_half hu1 hu2]
      rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR_pos hu_pos),
        div_mul_cancel₀ _ hu_pos.ne']
      linarith only [tubeProfileR_le_one hu1 hu2]
    exact ⟨hyU, hpc_id y (by linarith only [hm.1, hδ_s]) (by linarith only [hm.2.1, hδ_s])
      (by linarith only [hm.2.2.1, hr_t]) hy2_le⟩
  refine ⟨D_m, g_m, T, 5 * ρ_D, r_out, K_arc, flip_b,
    rfl, by linarith only [hρ₀_le_D2, hρD_pos], by linarith only [hρD_lt, hRD_le_cap, hR_D_pos], rfl, rfl, hη_le_t,
    hDm_core.trans hDal_core, by rw [hDm_fr]; exact hDal_rng, by rw [hDm_fr]; exact hDal_int,
    ?_, ?_, hDm_bij,
    hgm_core.trans (congrArg (fun f : C(SphereS2, M) => Set.range f) hgal_core),
    fun y => by
      obtain ⟨y', v', hy', hv', hfr⟩ := hgm_pt y ⟨0, mem_closedBall_self zero_le_one⟩
      have hv0 : v' = ⟨0, mem_closedBall_self zero_le_one⟩ := hv' rfl
      refine ⟨y', hy', ?_⟩
      change g_m.framing (y, ⟨0, mem_closedBall_self zero_le_one⟩) = g.core y'
      rw [hfr, hv0]
      exact congrArg (fun f : C(SphereS2, M) => f y') hgal_core,
    hgm_rng.subset.trans hgal_rng, hgm_bij,
    hK_arc_cpt, hK_arc_sub,
    ⟨0, ⟨⟨by change -δ_s ≤ (0 : Euc 2) 0; simp only [PiLp.zero_apply]; linarith only [hδ_s],
          by change (0 : Euc 2) 0 ≤ 1 + δ_s; simp only [PiLp.zero_apply]; linarith only [hδ_s]⟩, by simp [hr_t.le]⟩, hΦfl_0⟩,
    ⟨WithLp.toLp 2 ![1, 0], ⟨⟨by change -δ_s ≤ 1; linarith only [hδ_s], by change (1 : ℝ) ≤ 1 + δ_s; linarith only [hδ_s]⟩,
      by change |(0 : ℝ)| ≤ r_t; simpa using hr_t.le⟩, hΦfl_1⟩,
    hr_out_pos, hr_out_le,
    hpc_img.trans hUtube_sub,
    hr_sep_C_disj.mono_left (Set.image_mono (Set.image_mono (Set.prod_mono_right
      (Metric.ball_subset_ball (hr_out_lt_sep.le.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))))))),
    ?_, hgm_flip_eq, ?_, ?_, ?_⟩
  · intro x w hx
    rw [hDm_out x w (by linarith only [hx, hρ₀_le_D2, hρD_pos]), hDal_out x (swarmW07SqWide w) hx]
  · intro p hp
    rw [hDm_fr, ← D_al.extMap_eq p, ← D.extMap_eq p]
    exact hDal_out p.1.1 p.2.1 hp
  · -- PlaneA isolation of `F.core`:
    intro hall m ⟨⟨x₂, hx₂⟩, ⟨z, hz, hzm⟩⟩
    obtain ⟨hy_U, hsc_eq, hPA_iff⟩ := hpc_inv z
    rw [hsc_eq] at hzm
    refine ⟨z, ⟨?_, hz⟩, hsc_eq.symm ▸ hzm⟩
    rw [← hPA_iff]
    have hq := hpipe_to_str (hInv z) hy_U; have hb := hS_in_box _ hq; have hann := hS_ann _ hq
    set s := S_str ((euc4ToEuc2Prod (hInv z)).1, ρ₀ • (euc4ToEuc2Prod (hInv z)).2)
    have h1_mem : (Φ_fl s.1, flipEuc2 flip_F s.2) ∈ K_outer ×ˢ Metric.ball (0 : Euc 2) r_v0_raw := by
      refine ⟨hK_arc_sub_outer ⟨s.1, ⟨⟨hb.1.le, hb.2.1.le⟩, hb.2.2.1.le⟩, rfl⟩, ?_⟩
      rw [mem_ball_zero_iff, flipEuc2_norm]
      have hn : ‖ρ₀ • (euc4ToEuc2Prod (hInv z)).2‖ < (3 / 2) * ρ₀ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos]; nlinarith only [hy_U.2.2.2, hρ₀_pos]
      have hs_lt : ‖s.2‖ < r_out := by dsimp only [r_out]; nlinarith only [hann.2, hn, hC_pos]
      exact hs_lt.trans (hr_out_lt_sep.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have hx2_in : x₂.1 ∈ U_outer_open := by
      by_contra hnot
      have hm_tube : m ∈ F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_sep_Fall)) := by
        have hm1 : m ∈ Φ_pipe '' U_pipe := ⟨hInv z, hy_U, hzm⟩
        exact Set.image_mono (Set.image_mono (Set.prod_mono_right
          (Metric.ball_subset_ball (hr_out_lt_sep.le.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)))))) (hUtube_sub hm1)
      exact Set.disjoint_left.mp (hr_sep_Fall_disj hall) hm_tube ⟨x₂, hnot, hx₂⟩
    have h2_mem : (x₂.1, (0 : Euc 2)) ∈ K_outer ×ˢ Metric.ball (0 : Euc 2) r_v0_raw :=
      ⟨hUouter_sub_Kouter hx2_in, Metric.mem_ball_self hr_v0_raw_pos⟩
    have hEq_F : F.extMap (euc2ProdToEuc4 (Φ_fl s.1, flipEuc2 flip_F s.2)) = F.extMap (euc2ProdToEuc4 (x₂.1, 0)) := by
      have hL : Φ_pipe (hInv z) = F.extMap (euc2ProdToEuc4 (Φ_fl s.1, flipEuc2 flip_F s.2)) := by
        dsimp only [Φ_pipe, Ξ_str, Ξ₀_fl, s]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [← hL, hzm, ← hx₂]
      exact (F.extMap_eq (x₂, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    have hs2_zero : s.2 = 0 := by
      have hfl := (Prod.mk.inj (hr_v0_outer_inj h1_mem h2_mem hEq_F)).2
      have := congrArg (flipEuc2 flip_F) hfl
      rwa [flipEuc2_involutive, flipEuc2_zero] at this
    have hq2_zero : ‖ρ₀ • (euc4ToEuc2Prod (hInv z)).2‖ = 0 := by
      have hle : c_low * ‖ρ₀ • (euc4ToEuc2Prod (hInv z)).2‖ ≤ 0 := by simpa [s, hs2_zero] using hann.1
      nlinarith only [hle, hc_low_pos, norm_nonneg (ρ₀ • (euc4ToEuc2Prod (hInv z)).2)]
    have hv_zero : (euc4ToEuc2Prod (hInv z)).2 = 0 :=
      smul_right_injective (Euc 2) hρ₀_pos.ne' ((norm_eq_zero.mp hq2_zero).trans (smul_zero _).symm)
    exact ⟨by simpa [euc4ToEuc2Prod] using congrArg (fun v : Euc 2 => v 0) hv_zero,
      by simpa [euc4ToEuc2Prod] using congrArg (fun v : Euc 2 => v 1) hv_zero⟩

  · -- Injectivity of the pipe tube core on `1 / 2 * ρ₀ ≤ ‖x - y_D‖ < ρ₀`
    intro x₁ hx₁ x₂ hx₂ hEq
    set u₁ : Euc 2 := ρ₀⁻¹ • ((x₁ : Euc 2) - y_D)
    set u₂ : Euc 2 := ρ₀⁻¹ • ((x₂ : Euc 2) - y_D)
    have hu₁_norm : ‖u₁‖ = ρ₀⁻¹ * ‖(x₁ : Euc 2) - y_D‖ := by
      dsimp only [u₁]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos]
    have hu₂_norm : ‖u₂‖ = ρ₀⁻¹ * ‖(x₂ : Euc 2) - y_D‖ := by
      dsimp only [u₂]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos]
    have hu₁_Icc : ‖u₁‖ ∈ Set.Icc (1 / 2 : ℝ) 1 :=
      ⟨by rw [hu₁_norm, inv_mul_eq_div, le_div_iff₀ hρ₀_pos]; linarith only [hx₁.1],
       by rw [hu₁_norm, inv_mul_eq_div, div_le_one hρ₀_pos]; linarith only [hx₁.2]⟩
    have hu₂_Icc : ‖u₂‖ ∈ Set.Icc (1 / 2 : ℝ) 1 :=
      ⟨by rw [hu₂_norm, inv_mul_eq_div, le_div_iff₀ hρ₀_pos]; linarith only [hx₂.1],
       by rw [hu₂_norm, inv_mul_eq_div, div_le_one hρ₀_pos]; linarith only [hx₂.2]⟩
    obtain ⟨hy₁_U, hΦ₁⟩ := htube_eq_Φ u₁ hu₁_Icc.1 hu₁_Icc.2
    obtain ⟨hy₂_U, hΦ₂⟩ := htube_eq_Φ u₂ hu₂_Icc.1 hu₂_Icc.2
    change pipeChart.scaledEmbed (modelFramedTube4D η (euc2ProdToEuc4 (u₁, 0))) =
      pipeChart.scaledEmbed (modelFramedTube4D η (euc2ProdToEuc4 (u₂, 0))) at hEq
    rw [hΦ₁, hΦ₂] at hEq
    have hmt_eq : modelFramedTube4D η (euc2ProdToEuc4 (u₁, 0)) = modelFramedTube4D η (euc2ProdToEuc4 (u₂, 0)) :=
      hΦ_pipe_inj hy₁_U hy₂_U hEq
    have hS_eq : tubeProfileS ‖u₁‖ = tubeProfileS ‖u₂‖ := by
      have h0 := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1 0) hmt_eq
      simpa [modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4] using h0
    have hvec_eq : (tubeProfileR ‖u₁‖ / ‖u₁‖) • u₁ = (tubeProfileR ‖u₂‖ / ‖u₂‖) • u₂ := by
      have h2 := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).2) hmt_eq
      simpa [modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4] using h2
    have hR1_pos : 0 < tubeProfileR ‖u₁‖ := by linarith only [tubeProfileR_ge_half hu₁_Icc.1 hu₁_Icc.2]
    have hR2_pos : 0 < tubeProfileR ‖u₂‖ := by linarith only [tubeProfileR_ge_half hu₂_Icc.1 hu₂_Icc.2]
    have hu1_pos : 0 < ‖u₁‖ := by linarith only [hu₁_Icc.1]
    have hu2_pos : 0 < ‖u₂‖ := by linarith only [hu₂_Icc.1]
    have hR_eq : tubeProfileR ‖u₁‖ = tubeProfileR ‖u₂‖ := by
      have hn := congrArg norm hvec_eq
      simp only [norm_smul, Real.norm_eq_abs] at hn
      rw [abs_of_pos (div_pos hR1_pos hu1_pos), abs_of_pos (div_pos hR2_pos hu2_pos),
        div_mul_cancel₀ _ hu1_pos.ne', div_mul_cancel₀ _ hu2_pos.ne'] at hn
      exact hn
    have hnorm_eq : ‖u₁‖ = ‖u₂‖ := tubeProfile_injOn hu₁_Icc hu₂_Icc (Prod.ext hS_eq hR_eq)
    have hu_eq : u₁ = u₂ := by
      rw [hR_eq, hnorm_eq] at hvec_eq
      exact smul_right_injective (Euc 2) (div_pos hR2_pos hu2_pos).ne' hvec_eq
    apply Subtype.ext
    have hsub := smul_right_injective (Euc 2) (inv_ne_zero hρ₀_pos.ne') hu_eq
    exact sub_left_inj.mp hsub
  · -- Global disjointness of tube core from `D.core x₂` for all `ρ₀ ≤ ‖x₂ - y_D‖`
    intro x₁ x₂ hx₁_lo hx₁_hi hx₂_lo hEq
    set u₁ : Euc 2 := ρ₀⁻¹ • ((x₁ : Euc 2) - y_D)
    have hu₁_norm : ‖u₁‖ = ρ₀⁻¹ * ‖(x₁ : Euc 2) - y_D‖ := by
      dsimp only [u₁]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos]
    have hu₁_Icc : ‖u₁‖ ∈ Set.Icc (1 / 2 : ℝ) 1 :=
      ⟨by rw [hu₁_norm, inv_mul_eq_div, le_div_iff₀ hρ₀_pos]; linarith only [hx₁_lo],
       by rw [hu₁_norm, inv_mul_eq_div, div_le_one hρ₀_pos]; linarith only [hx₁_hi]⟩
    obtain ⟨hy₁_U, hΦ₁⟩ := htube_eq_Φ u₁ hu₁_Icc.1 hu₁_Icc.2
    change pipeChart.scaledEmbed (modelFramedTube4D η (euc2ProdToEuc4 (u₁, 0))) = D.core x₂ at hEq
    rw [hΦ₁] at hEq
    by_cases hnear : ‖(x₂ : Euc 2) - y_D‖ < 2 * ρ_str
    · set y₁ := modelFramedTube4D η (euc2ProdToEuc4 (u₁, 0))
      have hq1_in : ((euc4ToEuc2Prod y₁).1, ρ₀ • (euc4ToEuc2Prod y₁).2) ∈ U_str :=
        hpipe_to_str y₁ hy₁_U
      have hq2_in : ((0 : Euc 2), (x₂ : Euc 2) - y_D) ∈ U_str :=
        ⟨by change -δ_s / 2 < 0; linarith only [hδ_s], by change (0 : ℝ) < 1 + δ_s / 2; linarith only [hδ_s],
         by change |(0 : ℝ)| < r_t / 2; simpa using hr_t, hnear⟩
      have hD2_eq : D.core x₂ = Ξ_str (0, (x₂ : Euc 2) - y_D) := by
        rw [hΞ_str_0 _ (hnear.trans h2ρ_str_α), add_sub_cancel]
        exact (D.extMap_eq (x₂, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      rw [hD2_eq] at hEq
      have hpair := hΞ_str_inj hq1_in hq2_in hEq
      have hS0 : tubeProfileS ‖u₁‖ = 0 := by
        have h0 := congrArg (fun v : Euc 2 => v 0) (Prod.mk.inj hpair).1
        simpa [y₁, modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4] using h0
      have hu₁_ge15 : 15 / 16 ≤ ‖u₁‖ := by
        by_contra hlt; push Not at hlt
        have h1 : Real.smoothTransition ((8 / 3 : ℝ) * (‖u₁‖ - 9 / 16)) < 1 := by
          by_cases h9 : ‖u₁‖ ≤ 9 / 16
          · rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h9])]; norm_num
          · push Not at h9
            have hst : StrictMonoOn Real.smoothTransition (Set.Icc 0 1) := by
              refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (Real.smoothTransition.contDiff (n := 1)).continuous.continuousOn fun t ht => ?_
              rw [interior_Icc] at ht; exact deriv_smoothTransition_pos ht.1 ht.2
            have hlt' := hst ⟨by linarith only [h9], by linarith only [hlt]⟩ ⟨zero_le_one, le_rfl⟩
              (by linarith only [hlt] : (8 / 3 : ℝ) * (‖u₁‖ - 9 / 16) < 1)
            rwa [Real.smoothTransition.one_of_one_le le_rfl] at hlt'
        unfold tubeProfileS at hS0; linarith only [h1, hS0]
      have hR_eq : tubeProfileR ‖u₁‖ = ‖u₁‖ := tubeProfileR_on_right hu₁_ge15
      have hvec_eq : (x₁ : Euc 2) - y_D = (x₂ : Euc 2) - y_D := by
        have h2 := (Prod.mk.inj hpair).2
        simp only [y₁, modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, mul_zero, zero_mul, add_zero] at h2
        rw [hR_eq, div_self (by linarith only [hu₁_Icc.1]), one_smul] at h2
        dsimp only [u₁] at h2; rwa [smul_smul, mul_inv_cancel₀ hρ₀_pos.ne', one_smul] at h2
      rw [hvec_eq] at hx₁_hi; linarith only [hx₁_hi, hx₂_lo]
    · push Not at hnear
      have hm_out : D.core x₂ ∈ F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_sep_D)) := by
        have hsub_D : r_out ≤ r_sep_D :=
          hr_out_lt_sep.le.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
        exact Set.image_mono (Set.image_mono (Set.prod_mono_right (Metric.ball_subset_ball hsub_D)))
          (hUtube_sub ⟨modelFramedTube4D η (euc2ProdToEuc4 (u₁, 0)), hy₁_U, hEq⟩)
      exact Set.disjoint_left.mp hr_sep_D_disj hm_out ⟨x₂, hnear, rfl⟩
  · -- Global disjointness of tube core from inner dual cap `‖x₂ - y_D‖ < 1 / 2 * ρ₀`
    intro x₁ x₂ hx₁_lo hx₁_hi hx₂_lt hEq
    set u₁ : Euc 2 := ρ₀⁻¹ • ((x₁ : Euc 2) - y_D)
    have hu₁_norm : ‖u₁‖ = ρ₀⁻¹ * ‖(x₁ : Euc 2) - y_D‖ := by
      dsimp only [u₁]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos]
    have hu₁_Icc : ‖u₁‖ ∈ Set.Icc (1 / 2 : ℝ) 1 :=
      ⟨by rw [hu₁_norm, inv_mul_eq_div, le_div_iff₀ hρ₀_pos]; linarith only [hx₁_lo],
       by rw [hu₁_norm, inv_mul_eq_div, div_le_one hρ₀_pos]; linarith only [hx₁_hi]⟩
    obtain ⟨hy₁_U, hΦ₁⟩ := htube_eq_Φ u₁ hu₁_Icc.1 hu₁_Icc.2
    set v₂ : Euc 2 := flipEuc2 flip_b ((2 * (ρ₀ / 4))⁻¹ • (ρ₀⁻¹ • ((x₂ : Euc 2) - y_D)))
    let w₂ : SphereS2 := ⟨sphereReflectTo u_g (sphereS2HemisphereMinus v₂),
      sphereReflectTo_mem_sphere u_g (sphereS2HemisphereMinus_mem_sphere _)⟩
    have hgm_w2 : g_m.core ⟨swarmW04CSpherePt T (x₂ : Euc 2),
        sphereReflectTo_mem_sphere T.u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩ = g.core w₂ := by
      rw [hgm_flip_eq]
      congr 1; apply Subtype.ext
      exact swarmW12SphereFlipCLM_minus u_g flip_b ((2 * (ρ₀ / 4))⁻¹ • (ρ₀⁻¹ • ((x₂ : Euc 2) - y_D)))
    rw [hgm_w2] at hEq
    change pipeChart.scaledEmbed (modelFramedTube4D η (euc2ProdToEuc4 (u₁, 0))) = g.core w₂ at hEq
    rw [hΦ₁] at hEq
    have hv₂_lt : ‖v₂‖ < 1 / ρ₀ := by
      dsimp only [v₂]
      rw [flipEuc2_norm, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_inv, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * (ρ₀ / 4)), abs_of_pos hρ₀_pos]
      have h1 : (2 * (ρ₀ / 4))⁻¹ * (ρ₀⁻¹ * ‖(x₂ : Euc 2) - y_D‖) = 2 * ‖(x₂ : Euc 2) - y_D‖ / ρ₀ ^ 2 := by
        field_simp [hρ₀_pos.ne']; ring
      rw [h1, div_lt_div_iff₀ (by positivity) hρ₀_pos]
      nlinarith only [hx₂_lt, hρ₀_pos]
    have hw₂_z : (sphereReflectTo u_g w₂.1) 2 = (‖v₂‖ ^ 2 - 1) / (‖v₂‖ ^ 2 + 1) := by
      have hr : sphereReflectTo u_g w₂.1 = sphereS2HemisphereMinus v₂ := sphereReflectTo_involutive u_g _
      rw [hr]
      have hv_sq : v₂ 0 ^ 2 + v₂ 1 ^ 2 = ‖v₂‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      change (v₂ 0 ^ 2 + v₂ 1 ^ 2 - 1) / stereoDenom v₂ = (‖v₂‖ ^ 2 - 1) / (‖v₂‖ ^ 2 + 1)
      unfold stereoDenom; rw [add_assoc, hv_sq]; ring_nf
    by_cases hfar : (sphereReflectTo u_g w₂.1) 2 ≤ c_g_cut
    · have hm_out : g.core w₂ ∈ F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_sep_g)) := by
        have hsub_g : r_out ≤ r_sep_g :=
          hr_out_lt_sep.le.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
        exact Set.image_mono (Set.image_mono (Set.prod_mono_right (Metric.ball_subset_ball hsub_g)))
          (hUtube_sub ⟨modelFramedTube4D η (euc2ProdToEuc4 (u₁, 0)), hy₁_U, hEq⟩)
      exact Set.disjoint_left.mp hr_sep_g_disj hm_out ⟨w₂, hfar, rfl⟩
    · push Not at hfar
      have hm_pos : 0 < min (1 / 2) ρ_str := lt_min (by norm_num) hρ_str_pos
      have hm_le_half : min (1 / 2) ρ_str ≤ 1 / 2 := min_le_left _ _
      have hcut_pos : 0 < c_g_cut := by
        dsimp only [c_g_cut]; rw [div_pos_iff_of_pos_right (by positivity)]; nlinarith only [hm_pos, hm_le_half]
      have hv₂_gt1 : 1 < ‖v₂‖ := by
        rw [hw₂_z] at hfar
        have hgt0 : 0 < (‖v₂‖ ^ 2 - 1) / (‖v₂‖ ^ 2 + 1) := hcut_pos.trans hfar
        rw [div_pos_iff_of_pos_right (by positivity)] at hgt0
        nlinarith only [hgt0, norm_nonneg v₂]
      have hv₂_ne : v₂ ≠ 0 := norm_pos_iff.mp (by linarith only [hv₂_gt1])
      set q : Euc 2 := flipEuc2 flip_b ((‖v₂‖ ^ 2)⁻¹ • v₂)
      have hq_norm : ‖q‖ = ‖v₂‖⁻¹ := by
        dsimp only [q]
        rw [flipEuc2_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : 0 < ‖v₂‖ ^ 2)]
        have hvpos : 0 < ‖v₂‖ := by linarith only [hv₂_gt1]
        field_simp [hvpos.ne']
      have hq_gt_ρ₀ : ρ₀ < ‖q‖ := by
        rw [hq_norm, ← one_div, lt_div_iff₀ (by linarith only [hv₂_gt1])]
        have h1 := (lt_div_iff₀ hρ₀_pos).mp hv₂_lt; linarith only [h1]
      have hq_lt_2str : ‖q‖ < 2 * ρ_str := by
        rw [hw₂_z] at hfar
        have h1 : (1 - (min (1 / 2) ρ_str) ^ 2) * (‖v₂‖ ^ 2 + 1) < (‖v₂‖ ^ 2 - 1) * (1 + (min (1 / 2) ρ_str) ^ 2) := by
          dsimp only [c_g_cut] at hfar; rwa [div_lt_div_iff₀ (by positivity) (by positivity)] at hfar
        have h2 : 1 < (min (1 / 2) ρ_str) ^ 2 * ‖v₂‖ ^ 2 := by nlinarith only [h1]
        have h3 : 1 < min (1 / 2) ρ_str * ‖v₂‖ := by
          have hsq : (min (1 / 2) ρ_str * ‖v₂‖) ^ 2 = min (1 / 2) ρ_str ^ 2 * ‖v₂‖ ^ 2 := by ring
          have hprod_pos : 0 < min (1 / 2) ρ_str * ‖v₂‖ := mul_pos hm_pos (by linarith only [hv₂_gt1])
          nlinarith only [h2, hsq, hprod_pos]
        have h4 : ‖q‖ < min (1 / 2) ρ_str := by
          rw [hq_norm, inv_lt_iff_one_lt_mul₀ (by linarith only [hv₂_gt1])]; linarith only [h3]
        have hm_le_str : min (1 / 2) ρ_str ≤ ρ_str := min_le_right _ _
        linarith only [h4, hm_le_str, hρ_str_pos]
      have hw₂_eq_plus : w₂.1 = sphereReflectTo u_g (sphereS2HemispherePlus (flipEuc2 flip_b q)) := by
        change sphereReflectTo u_g (sphereS2HemisphereMinus v₂) = _
        congr 1; dsimp only [q]; rw [flipEuc2_involutive]
        have h1 := sphereS2HemisphereMinus_eq_plus_inv false (latR := 1 / 2) (by norm_num) hv₂_ne
        dsimp only [flipEuc2] at h1
        have h2 : (2 * (1 / 2 : ℝ))⁻¹ • v₂ = v₂ := by norm_num
        have h3 : (4 * (1 / 2 : ℝ)) • (((1 / (2 * ‖v₂‖ ^ 2)) : ℝ) • v₂) = (‖v₂‖ ^ 2)⁻¹ • v₂ := by
          rw [smul_smul]; congr 1; field_simp [(norm_pos_iff.mpr hv₂_ne).ne']; ring
        rw [h2, h3] at h1; exact h1
      set y₁ := modelFramedTube4D η (euc2ProdToEuc4 (u₁, 0))
      have hq1_in : ((euc4ToEuc2Prod y₁).1, ρ₀ • (euc4ToEuc2Prod y₁).2) ∈ U_str :=
        hpipe_to_str y₁ hy₁_U
      have hq2_in : (WithLp.toLp 2 ![1, 0], q) ∈ U_str :=
        ⟨by change -δ_s / 2 < 1; linarith only [hδ_s], by change (1 : ℝ) < 1 + δ_s / 2; linarith only [hδ_s],
         by change |(0 : ℝ)| < r_t / 2; simpa using hr_t, hq_lt_2str⟩
      have hg2_eq : g.core w₂ = Ξ_str (WithLp.toLp 2 ![1, 0], q) := by
        rw [hΞ_str_1 q (hq_lt_2str.trans h2ρ_str_α)]
        dsimp only [ψ_g0]; rw [← hw₂_eq_plus]; exact (g.extMap_eq w₂ ⟨0, mem_closedBall_self zero_le_one⟩).symm
      rw [hg2_eq] at hEq
      have hpair := hΞ_str_inj hq1_in hq2_in hEq
      have hS1 : tubeProfileS ‖u₁‖ = 1 := by
        have h0 := congrArg (fun v : Euc 2 => v 0) (Prod.mk.inj hpair).1
        simpa [y₁, modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4] using h0
      have hu₁_le9 : ‖u₁‖ ≤ 9 / 16 := by
        by_contra hgt; push Not at hgt
        have h1 : 0 < Real.smoothTransition ((8 / 3 : ℝ) * (‖u₁‖ - 9 / 16)) := by
          by_cases h15 : 15 / 16 ≤ ‖u₁‖
          · rw [Real.smoothTransition.one_of_one_le (by linarith only [h15])]; norm_num
          · push Not at h15
            have hst : StrictMonoOn Real.smoothTransition (Set.Icc 0 1) := by
              refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (Real.smoothTransition.contDiff (n := 1)).continuous.continuousOn fun t ht => ?_
              rw [interior_Icc] at ht; exact deriv_smoothTransition_pos ht.1 ht.2
            have hgt' := hst ⟨le_rfl, zero_le_one⟩ ⟨by linarith only [hgt], by linarith only [h15]⟩
              (by linarith only [hgt] : (0 : ℝ) < (8 / 3 : ℝ) * (‖u₁‖ - 9 / 16))
            rwa [Real.smoothTransition.zero_of_nonpos le_rfl] at hgt'
        unfold tubeProfileS at hS1; linarith only [h1, hS1]
      have hR_eq : tubeProfileR ‖u₁‖ = 1 / (2 * ‖u₁‖) := tubeProfileR_on_left hu₁_le9
      have hnorm_q : ‖q‖ = ρ₀ / (2 * ‖u₁‖) := by
        have h2 := congrArg norm (Prod.mk.inj hpair).2
        simp only [y₁, modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, mul_zero, zero_mul, add_zero] at h2
        have hu1_pos : 0 < ‖u₁‖ := by linarith only [hu₁_Icc.1]
        rw [hR_eq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρ₀_pos,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * ‖u₁‖) / ‖u₁‖), div_mul_cancel₀ _ hu1_pos.ne'] at h2
        rw [← h2]; ring
      have hle_ρ₀ : ρ₀ / (2 * ‖u₁‖) ≤ ρ₀ := by
        rw [div_le_iff₀ (by linarith only [hu₁_Icc.1])]; nlinarith only [hu₁_Icc.1, hρ₀_pos]
      linarith only [hq_gt_ρ₀, hnorm_q, hle_ρ₀]

private lemma swarmW12p_bij_fderiv_of_homeo {Ψ : Euc 2 ≃ₜ Euc 2}
    (hΨ_cd : ContDiff ℝ ∞ Ψ) (hΨinv_cd : ContDiff ℝ ∞ Ψ.symm) (u : Euc 2) :
    Function.Bijective (fderiv ℝ Ψ u) := by
  have hcomp : (Ψ.symm : Euc 2 → Euc 2) ∘ (Ψ : Euc 2 → Euc 2) = id := funext Ψ.symm_apply_apply
  have hc := fderiv_comp u (hΨinv_cd.differentiable (by simp) _) (hΨ_cd.differentiable (by simp) _)
  rw [hcomp, fderiv_id] at hc
  have hinj : Function.Injective (fderiv ℝ Ψ u).toLinearMap := fun v₁ v₂ hv => by
    have h1 := congrArg (fun f : Euc 2 →L[ℝ] Euc 2 => f v₁) hc
    have h2 := congrArg (fun f : Euc 2 →L[ℝ] Euc 2 => f v₂) hc
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    have hv' : fderiv ℝ Ψ u v₁ = fderiv ℝ Ψ u v₂ := hv
    rw [h1, h2, hv']
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private lemma swarmW12p_bij_fderiv_euc4_of_inv {S4 S4_inv : Euc4 → Euc4}
    (hcd : ContDiff ℝ ∞ S4) (hinv_cd : ContDiff ℝ ∞ S4_inv)
    (hlinv : ∀ z, S4_inv (S4 z) = z) (z : Euc4) :
    Function.Bijective (fderiv ℝ S4 z) := by
  have hc := fderiv_comp z (hinv_cd.differentiable (by simp) _) (hcd.differentiable (by simp) _)
  rw [show S4_inv ∘ S4 = id from funext hlinv, fderiv_id] at hc
  have hinj : Function.Injective (fderiv ℝ S4 z).toLinearMap := fun v₁ v₂ hv => by
    have h1 := congrArg (fun f : Euc4 →L[ℝ] Euc4 => f v₁) hc
    have h2 := congrArg (fun f : Euc4 →L[ℝ] Euc4 => f v₂) hc
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    have hv' : fderiv ℝ S4 z v₁ = fderiv ℝ S4 z v₂ := hv
    rw [h1, h2, hv']
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

set_option maxHeartbeats 1200000 in
/-- **Clean Disc-Avoiding Sub-Disc `SmoothPipeTubingData` Builder**:
Extends `swarmW10_exists_pipeData_avoiding_discs` using `swarmW12_exists_clean_pipeData_along_arc`
to propagate `flip_b`, the reflection formula for `g_m.core`, and global tube-core cleanliness. -/
theorem swarmW12_exists_clean_pipeData_avoiding_discs
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_F b_D : FramedDiskBoundary M K}
    (F : CInfFramedDisc b_F)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p)))
    (D : CInfFramedDisc b_D)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (g : CInfFramedSphere M K)
    (hg_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (y, v)) ∘ sphereLocalFramedMap4D g y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    {x_start x_end : Euc 2} (hx_start : x_start ∈ OpenD2) (hx_end : x_end ∈ OpenD2) (hx_ne : x_start ≠ x_end)
    {Z P_extra : Set (Euc 2)} (hZ_fin : Z.Finite) (hP_fin : P_extra.Finite)
    (hx_start_Z : x_start ∉ Z) (hx_end_Z : x_end ∉ Z)
    (hx_start_P : x_start ∉ P_extra) (hx_end_P : x_end ∉ P_extra)
    {N : ℕ} (D_obs : Fin N → EmbeddedDisc2D)
    (hD_sub : ∀ r, (D_obs r).disc ⊆ OpenD2)
    (hD_pw : Pairwise fun r₁ r₂ => Disjoint (D_obs r₁).disc (D_obs r₂).disc)
    (hD_ends : ∀ r, x_start ∉ (D_obs r).disc ∧ x_end ∉ (D_obs r).disc)
    {y_D : Euc 2} (hy_D : y_D ∈ OpenD2)
    (hDF_eq : discCoreMap4D D y_D = discCoreMap4D F x_start)
    (hDF_transv : manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D F) y_D x_start ≠ 0)
    (u_g : SphereS2)
    (hgF_eq : g.core u_g = discCoreMap4D F x_end)
    (hgF_transv : manifoldTransverseSign4D orient (discCoreMap4D F) (sphereLocalCoreMap4D g u_g) x_end (sphereLocalCoord4D u_g) ≠ 0)
    (hF_no_dp : ∀ x₁ ∈ OpenD2 \ Z, ∀ x₂ : ClosedD2, F.core x₂ = discCoreMap4D F x₁ → x₂.1 = x₁)
    (hD_only : ∀ x : ClosedD2, D.core x ∈ discCoreMap4D F '' (OpenD2 \ (Z ∪ ⋃ r : Fin N, (D_obs r).disc)) → x.1 = y_D)
    (hg_only : ∀ w : SphereS2, g.core w ∈ discCoreMap4D F '' (OpenD2 \ (Z ∪ ⋃ r : Fin N, (D_obs r).disc)) → w = u_g)
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid)
    (hC_disj : Disjoint (discCoreMap4D F '' (OpenD2 \ (Z ∪ ⋃ r : Fin N, (D_obs r).disc))) C_avoid)
    {r_tube_max ρ_cap : ℝ} (hr_tube_max : 0 < r_tube_max) (hρ_cap : 0 < ρ_cap) :
    ∃ (D_m : CInfFramedDisc b_D) (g_m : CInfFramedSphere M K) (T : SmoothPipeTubingData D_m g_m)
      (r_supp r_out : ℝ) (K_arc : Set (Euc 2)) (E_arc : EmbeddedDisc2D) (flip_b : Bool),
      T.x₀ = y_D ∧ T.ρ₀ < r_supp ∧ r_supp < ρ_cap ∧ T.u₀ = u_g ∧ T.latR = T.ρ₀ / 4 ∧
      T.η ≤ swarmW04CEtaTube ∧
      D_m.core = D.core ∧
      Set.range D_m.framing ⊆ Set.range D.framing ∧
      D_m.framing '' handleInterior ⊆ D.framing '' handleInterior ∧
      (∀ x w : Euc 2, r_supp ≤ ‖x - y_D‖ →
        D_m.extMap (euc2ProdToEuc4 (x, w)) = D.extMap (euc2ProdToEuc4 (x, swarmW07SqWide w))) ∧
      (∀ p : StandardHandle, r_supp ≤ ‖(p.1 : Euc 2) - y_D‖ → D_m.framing p = D.framing p) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_m.extMap (handleToEuc4 p)) ∘ D_m.extMap) (handleToEuc4 p))) ∧
      Set.range g_m.core = Set.range g.core ∧
      (∀ y : SphereS2, ∃ y' : SphereS2, (y' = u_g ↔ y = u_g) ∧ g_m.core y = g.core y') ∧
      Set.range g_m.framing ⊆ Set.range g.framing ∧
      (∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g_m.framing (y, v)) ∘ sphereLocalFramedMap4D g_m y)
          (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))) ∧
      IsCompact K_arc ∧ K_arc ⊆ E_arc.disc ∧
      E_arc.disc ⊆ OpenD2 ∧ Disjoint E_arc.disc Z ∧ Disjoint E_arc.disc P_extra ∧
      (∀ r : Fin N, Disjoint E_arc.disc (D_obs r).disc) ∧
      x_start ∈ K_arc ∧ x_end ∈ K_arc ∧
      0 < r_out ∧ r_out ≤ min 1 r_tube_max ∧
      T.pipeChart.imgBall ⊆ F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out)) ∧
      Disjoint (F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out))) C_avoid ∧
      Set.range F.core ∩ T.pipeChart.scaledEmbed '' Metric.closedBall (0 : Euc4) 2 ⊆
        T.pipeChart.scaledEmbed '' (PlaneA ∩ Metric.closedBall (0 : Euc4) 2) ∧
      (∀ y : SphereS2, g_m.core y = g.core (swarmW12SphereFlipHomeo u_g flip_b y)) ∧
      Set.InjOn
        (fun x : ClosedD2 =>
          T.pipeChart.scaledEmbed (modelFramedTube4D T.η
            (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((x : Euc 2) - y_D), 0))))
        {x : ClosedD2 | 1 / 2 * T.ρ₀ ≤ ‖(x : Euc 2) - y_D‖ ∧ ‖(x : Euc 2) - y_D‖ < T.ρ₀} ∧
      (∀ x₁ x₂ : ClosedD2,
        1 / 2 * T.ρ₀ ≤ ‖(x₁ : Euc 2) - y_D‖ → ‖(x₁ : Euc 2) - y_D‖ < T.ρ₀ →
        T.ρ₀ ≤ ‖(x₂ : Euc 2) - y_D‖ →
        T.pipeChart.scaledEmbed (modelFramedTube4D T.η
          (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((x₁ : Euc 2) - y_D), 0))) ≠ D.core x₂) ∧
      (∀ x₁ x₂ : ClosedD2,
        1 / 2 * T.ρ₀ ≤ ‖(x₁ : Euc 2) - y_D‖ → ‖(x₁ : Euc 2) - y_D‖ < T.ρ₀ →
        ‖(x₂ : Euc 2) - y_D‖ < 1 / 2 * T.ρ₀ →
        T.pipeChart.scaledEmbed (modelFramedTube4D T.η
          (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((x₁ : Euc 2) - y_D), 0))) ≠
          g_m.core ⟨swarmW04CSpherePt T (x₂ : Euc 2),
            sphereReflectTo_mem_sphere T.u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩) := by
  classical
  let Z_eff : Set (Euc 2) := (Z ∪ P_extra) \ ⋃ r : Fin N, (D_obs r).disc
  have hZeff_fin : Z_eff.Finite := (hZ_fin.union hP_fin).subset sdiff_subset
  have hZeff_disj : ∀ r, Disjoint (D_obs r).disc Z_eff := fun r =>
    Set.disjoint_left.mpr fun _ hx hz => hz.2 (mem_iUnion.mpr ⟨r, hx⟩)
  obtain ⟨Ψ, y_arc, δ, hδ_pos, hΨ_cd, hΨinv_cd, _, hΨ_a, hΨ_b, hΨ_rect⟩ :=
    exists_arc_avoiding_disjoint_closedDiscs_openD2 x_start x_end hx_ne hx_start hx_end
      hZeff_fin (fun h => h.1.elim hx_start_Z hx_start_P) (fun h => h.1.elim hx_end_Z hx_end_P)
      D_obs hD_sub hD_pw hD_ends hZeff_disj
  let a_ell : ℝ := 1 / 4 + δ / 2
  let b_ell : ℝ := δ / 2
  have ha_pos : 0 < a_ell := by positivity
  have hb_pos : 0 < b_ell := by positivity
  let c_ell : Euc 2 := WithLp.toLp 2 ![0, y_arc]
  let E_arc : EmbeddedDisc2D := EmbeddedDisc2D.ofGlobalDiffeoEllipse Ψ hΨ_cd hΨinv_cd c_ell ha_pos hb_pos
  have hE_safe : ∀ u : Euc 2, u ∈ ClosedD2 →
      E_arc.φ u ∈ OpenD2 ∧ E_arc.φ u ∉ Z ∧ E_arc.φ u ∉ P_extra ∧ ∀ r : Fin N, E_arc.φ u ∉ (D_obs r).disc := by
    intro u hu
    have hu0 : |u 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans (mem_closedBall_zero_iff.mp hu)
    have hu1 : |u 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans (mem_closedBall_zero_iff.mp hu)
    let v : Euc 2 := c_ell + WithLp.toLp 2 ![a_ell * u 0, b_ell * u 1]
    have hv0 : |v 0| ≤ 1 / 4 + δ := by
      have : v 0 = a_ell * u 0 := by simp [v, c_ell]
      rw [this, abs_mul, abs_of_pos ha_pos]; dsimp only [a_ell]; nlinarith
    have hv1 : |v 1 - y_arc| ≤ δ := by
      have : v 1 - y_arc = b_ell * u 1 := by simp [v, c_ell]
      rw [this, abs_mul, abs_of_pos hb_pos]; dsimp only [b_ell]; nlinarith
    obtain ⟨hO, hZeff, hD⟩ := hΨ_rect v hv0 hv1
    refine ⟨hO, ?_, ?_, hD⟩
    · intro hZ'; exact hZeff ⟨Or.inl hZ', fun huD => by rcases mem_iUnion.mp huD with ⟨r, hr⟩; exact hD r hr⟩
    · intro hP'; exact hZeff ⟨Or.inr hP', fun huD => by rcases mem_iUnion.mp huD with ⟨r, hr⟩; exact hD r hr⟩
  have hE_open : E_arc.disc ⊆ OpenD2 := by rintro _ ⟨u, hu, rfl⟩; exact (hE_safe u hu).1
  have hE_disj_Z : Disjoint E_arc.disc Z := Set.disjoint_left.mpr (by rintro _ ⟨u, hu, rfl⟩; exact (hE_safe u hu).2.1)
  have hE_disj_P : Disjoint E_arc.disc P_extra := Set.disjoint_left.mpr (by rintro _ ⟨u, hu, rfl⟩; exact (hE_safe u hu).2.2.1)
  have hE_disj_D : ∀ r, Disjoint E_arc.disc (D_obs r).disc := fun r =>
    Set.disjoint_left.mpr (by rintro _ ⟨u, hu, rfl⟩; exact (hE_safe u hu).2.2.2 r)
  -- Global smooth diffeomorphism `Φ_sub := E_arc.φ`
  let L_fwd : Euc 2 → Euc 2 := fun u => c_ell + WithLp.toLp 2 ![a_ell * u 0, b_ell * u 1]
  let L_inv : Euc 2 → Euc 2 := fun v => WithLp.toLp 2 ![(v - c_ell) 0 / a_ell, (v - c_ell) 1 / b_ell]
  have hLf_cd : ContDiff ℝ ∞ L_fwd :=
    contDiff_const.add ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j => by
      fin_cases j
      · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))
  have hLi_cd : ContDiff ℝ ∞ L_inv :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j => by
      fin_cases j
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (contDiff_id.sub contDiff_const)).div_const a_ell
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (contDiff_id.sub contDiff_const)).div_const b_ell)
  have hL_linv : ∀ u, L_inv (L_fwd u) = u := fun u => by
    ext j; fin_cases j
    · change ((c_ell + WithLp.toLp 2 ![a_ell * u 0, b_ell * u 1] - c_ell) 0) / a_ell = u 0
      rw [add_sub_cancel_left]; exact mul_div_cancel_left₀ _ ha_pos.ne'
    · change ((c_ell + WithLp.toLp 2 ![a_ell * u 0, b_ell * u 1] - c_ell) 1) / b_ell = u 1
      rw [add_sub_cancel_left]; exact mul_div_cancel_left₀ _ hb_pos.ne'
  have hL_rinv : ∀ v, L_fwd (L_inv v) = v := fun v => by
    ext j; fin_cases j
    · change c_ell 0 + a_ell * ((v - c_ell) 0 / a_ell) = v 0
      rw [mul_div_cancel₀ _ ha_pos.ne']; simp [PiLp.sub_apply]
    · change c_ell 1 + b_ell * ((v - c_ell) 1 / b_ell) = v 1
      rw [mul_div_cancel₀ _ hb_pos.ne']; simp [PiLp.sub_apply]
  let Φ_sub : Euc 2 ≃ₜ Euc 2 :=
    { toFun := fun u => Ψ (L_fwd u)
      invFun := fun y => L_inv (Ψ.symm y)
      left_inv := fun u => by dsimp only; rw [Ψ.symm_apply_apply, hL_linv]
      right_inv := fun y => by dsimp only; rw [hL_rinv, Ψ.apply_symm_apply]
      continuous_toFun := hΨ_cd.continuous.comp hLf_cd.continuous
      continuous_invFun := hLi_cd.continuous.comp hΨinv_cd.continuous }
  have hΦ_cd : ContDiff ℝ ∞ Φ_sub := hΨ_cd.comp hLf_cd
  have hΦinv_cd : ContDiff ℝ ∞ Φ_sub.symm := hLi_cd.comp hΨinv_cd
  have hΦ_eq_E : ∀ u, Φ_sub u = E_arc.φ u := fun _ => rfl
  -- Choose `ε_emb ∈ (0, 1]` so `F.framing` is globally injective on `E_arc.disc × closedBall 0 ε_emb`
  let C_sub : Set ClosedD2 := {x : ClosedD2 | x.1 ∈ E_arc.disc}
  have hC_cpt' : IsCompact C_sub := by
    have hE_cpt : IsCompact E_arc.disc := (isCompact_closedBall _ _).image hΦ_cd.continuous
    have : C_sub = Subtype.val ⁻¹' E_arc.disc := rfl
    exact Topology.IsClosedEmbedding.subtypeVal (isClosed_closedBall (x := (0 : Euc 2)) (ε := 1))
      |>.isCompact_preimage hE_cpt
  have hC_inj : Set.InjOn F.core C_sub := fun x₁ hx₁ x₂ hx₂ hEq => by
    apply Subtype.ext
    have h1 : x₁.1 ∈ OpenD2 \ Z := ⟨hE_open hx₁, Set.disjoint_left.mp hE_disj_Z hx₁⟩
    exact (hF_no_dp x₁.1 h1 x₂ (hEq.symm.trans (discCoreMap4D_eq_core F x₁).symm)).symm
  obtain ⟨ε_emb, hεe_pos, hεe_le1, hεe_inj⟩ :=
    swarmW10_disc_framing_injOn_compact_of_core_inj F hC_cpt' hC_inj
  -- Build smooth framed sub-disc `F_sub` on `ClosedD2` via `(u, w) ↦ F.extMap (Φ_sub u, ε_emb • w)`
  let hΦ_D2 : ∀ u : ClosedD2, Φ_sub u.1 ∈ ClosedD2 := fun u =>
    Metric.ball_subset_closedBall (hE_open ⟨u.1, u.2, rfl⟩)
  let hw_D2 : ∀ w : ClosedD2, ε_emb • w.1 ∈ ClosedD2 := fun w => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hεe_pos.le]
    nlinarith [norm_le_one_of_closedD2 w]
  let liftH : StandardHandle → StandardHandle := fun p => (⟨Φ_sub p.1.1, hΦ_D2 p.1⟩, ⟨ε_emb • p.2.1, hw_D2 p.2⟩)
  have hliftH_cont : Continuous liftH :=
    ((hΦ_cd.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      (((continuous_subtype_val.comp continuous_snd).const_smul ε_emb).subtype_mk _)
  have hliftH_inj : Function.Injective liftH := fun p₁ p₂ hEq =>
    Prod.ext (Subtype.ext (Φ_sub.injective (congrArg (fun q : StandardHandle => q.1.1) hEq)))
      (Subtype.ext (smul_right_injective (Euc 2) hεe_pos.ne' (congrArg (fun q : StandardHandle => q.2.1) hEq)))
  have hF_lift_inj : Function.Injective (fun p : StandardHandle => F.framing (liftH p)) := fun p₁ p₂ hEq =>
    hliftH_inj (hεe_inj (liftH p₁) (liftH p₂) ⟨p₁.1.1, p₁.1.2, rfl⟩ ⟨p₂.1.1, p₂.1.2, rfl⟩
      (by change ‖ε_emb • p₁.2.1‖ ≤ ε_emb; rw [norm_smul, Real.norm_of_nonneg hεe_pos.le]; nlinarith [norm_le_one_of_closedD2 p₁.2])
      (by change ‖ε_emb • p₂.2.1‖ ≤ ε_emb; rw [norm_smul, Real.norm_of_nonneg hεe_pos.le]; nlinarith [norm_le_one_of_closedD2 p₂.2])
      hEq)
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  let b_sub : FramedDiskBoundary M K := {
    map := fun p => F.framing (liftH p.1)
    isEmbedding :=
      ((F.framing.continuous.comp (hliftH_cont.comp continuous_subtype_val)).isClosedEmbedding
        fun p₁ p₂ h => Subtype.ext (hF_lift_inj h)).isEmbedding
    disjoint_obstacle := F.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨liftH p.1, rfl⟩) }
  let S4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Φ_sub (euc4ToEuc2Prod z).1, ε_emb • (euc4ToEuc2Prod z).2)
  let S4_inv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Φ_sub.symm (euc4ToEuc2Prod z).1, ε_emb⁻¹ • (euc4ToEuc2Prod z).2)
  have hS4_cd : ContDiff ℝ ∞ S4 :=
    euc4ProdCLE.symm.contDiff.comp ((hΦ_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
      ((contDiff_const (c := ε_emb)).smul (contDiff_snd.comp euc4ProdCLE.contDiff)))
  have hS4inv_cd : ContDiff ℝ ∞ S4_inv :=
    euc4ProdCLE.symm.contDiff.comp ((hΦinv_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
      ((contDiff_const (c := ε_emb⁻¹)).smul (contDiff_snd.comp euc4ProdCLE.contDiff)))
  have hS4_linv : ∀ z, S4_inv (S4 z) = z := fun z => by
    dsimp only [S4, S4_inv]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
    rw [Φ_sub.symm_apply_apply, smul_smul, inv_mul_cancel₀ hεe_pos.ne', one_smul, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
  let F_sub : CInfFramedDisc b_sub := {
    framing := F.framing.comp ⟨liftH, hliftH_cont⟩
    agrees_boundary := fun _ => rfl
    disjoint_K := F.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨liftH p, rfl⟩)
    locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun p₁ _ p₂ _ h => hF_lift_inj h⟩
    extMap := F.extMap ∘ S4
    contMDiff_extMap := F.contMDiff_extMap.comp hS4_cd.contMDiff
    extMap_eq := fun p => by
      change F.extMap (S4 (handleToEuc4 p)) = F.framing (liftH p)
      have hS4p : S4 (handleToEuc4 p) = handleToEuc4 (liftH p) := by
        dsimp only [S4, liftH, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hS4p]; exact F.extMap_eq (liftH p) }
  have hFsub_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_sub.extMap (handleToEuc4 p)) ∘ F_sub.extMap) (handleToEuc4 p)) := fun p => by
    have hS4p : S4 (handleToEuc4 p) = handleToEuc4 (liftH p) := by
      dsimp only [S4, liftH, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact swarmW04D_bij_comp F.contMDiff_extMap.contMDiffAt
      (by rw [hS4p]; exact hF_bij (liftH p))
      (hS4_cd.differentiable (by simp) _)
      (swarmW12p_bij_fderiv_euc4_of_inv hS4_cd hS4inv_cd hS4_linv _)
  have hFsub_core_eq : discCoreMap4D F_sub = discCoreMap4D F ∘ Φ_sub := by
    funext u; change F.extMap (S4 (euc2ProdToEuc4 (u, 0))) = F.extMap (euc2ProdToEuc4 (Φ_sub u, 0))
    dsimp only [S4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp
  let xs' : Euc 2 := WithLp.toLp 2 ![-(1 / 4 : ℝ) / a_ell, 0]
  let xe' : Euc 2 := WithLp.toLp 2 ![(1 / 4 : ℝ) / a_ell, 0]
  have hxs'_open : xs' ∈ OpenD2 := by
    rw [OpenD2, mem_ball_zero_iff]
    have hsq : ‖xs'‖ ^ 2 = ((1 / 4 : ℝ) / a_ell) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖-(1 / 4 : ℝ) / a_ell‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = _
      rw [norm_zero, zero_pow two_ne_zero, add_zero, neg_div, norm_neg, Real.norm_eq_abs, sq_abs]
    have hlt : (1 / 4 : ℝ) / a_ell < 1 := by rw [div_lt_one ha_pos]; dsimp only [a_ell]; linarith
    have hnn : 0 ≤ (1 / 4 : ℝ) / a_ell := by positivity
    nlinarith [norm_nonneg xs']
  have hxe'_open : xe' ∈ OpenD2 := by
    rw [OpenD2, mem_ball_zero_iff]
    have hsq : ‖xe'‖ ^ 2 = ((1 / 4 : ℝ) / a_ell) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖(1 / 4 : ℝ) / a_ell‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = _
      rw [norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, sq_abs]
    have hlt : (1 / 4 : ℝ) / a_ell < 1 := by rw [div_lt_one ha_pos]; dsimp only [a_ell]; linarith
    have hnn : 0 ≤ (1 / 4 : ℝ) / a_ell := by positivity
    nlinarith [norm_nonneg xe']
  have hxse'_ne : xs' ≠ xe' := fun h => by
    have h0 : -(1 / 4 : ℝ) / a_ell = (1 / 4 : ℝ) / a_ell := congrArg (fun v : Euc 2 => v 0) h
    have : -(1 / 4 : ℝ) = 1 / 4 := by field_simp [ha_pos.ne'] at h0; linarith
    norm_num at this
  have hΦ_xs' : Φ_sub xs' = x_start := by
    change Ψ (L_fwd xs') = x_start
    have : L_fwd xs' = WithLp.toLp 2 ![-(1 / 4 : ℝ), y_arc] := by
      ext j; fin_cases j
      · change 0 + a_ell * (-(1 / 4 : ℝ) / a_ell) = -(1 / 4 : ℝ); rw [zero_add, mul_div_cancel₀ _ ha_pos.ne']
      · change y_arc + b_ell * 0 = y_arc; ring
    rw [this, hΨ_a]
  have hΦ_xe' : Φ_sub xe' = x_end := by
    change Ψ (L_fwd xe') = x_end
    have : L_fwd xe' = WithLp.toLp 2 ![(1 / 4 : ℝ), y_arc] := by
      ext j; fin_cases j
      · change 0 + a_ell * ((1 / 4 : ℝ) / a_ell) = 1 / 4; rw [zero_add, mul_div_cancel₀ _ ha_pos.ne']
      · change y_arc + b_ell * 0 = y_arc; ring
    rw [this, hΨ_b]
  have hDF'_eq : discCoreMap4D D y_D = discCoreMap4D F_sub xs' := by
    rw [hFsub_core_eq, Function.comp_apply, hΦ_xs']; exact hDF_eq
  have hgF'_eq : g.core u_g = discCoreMap4D F_sub xe' := by
    rw [hFsub_core_eq, Function.comp_apply, hΦ_xe']; exact hgF_eq
  have hF_diff : ∀ x, DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D F x) ∘ discCoreMap4D F) x := fun x => by
    have hcmd := (contMDiffAt_iff.mp ((swarmW03_contMDiff_discCoreMap4D F).contMDiffAt (x := x))).2
    exact (hcmd.contDiffAt (by simp [modelWithCornersSelf_coe])).differentiableAt (by simp)
  have hDF'_tr : manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D F_sub) y_D xs' ≠ 0 := by
    rw [← manifoldTransverseSign4D_swap orient hDF'_eq, hFsub_core_eq,
      manifoldTransverseSign4D_comp_diffeo_left orient
        (by rw [hΦ_xs']; exact hF_diff x_start) (hΦ_cd.differentiable (by simp) xs')
        (det_ne_zero_of_bijective_euc2 (swarmW12p_bij_fderiv_of_homeo hΦ_cd hΦinv_cd xs')),
      hΦ_xs', manifoldTransverseSign4D_swap orient hDF_eq]
    exact mul_ne_zero (by split_ifs <;> norm_num) hDF_transv
  have hgF'_tr : manifoldTransverseSign4D orient (discCoreMap4D F_sub) (sphereLocalCoreMap4D g u_g)
      xe' (sphereLocalCoord4D u_g) ≠ 0 := by
    rw [hFsub_core_eq,
      manifoldTransverseSign4D_comp_diffeo_left orient
        (by rw [hΦ_xe']; exact hF_diff x_end) (hΦ_cd.differentiable (by simp) xe')
        (det_ne_zero_of_bijective_euc2 (swarmW12p_bij_fderiv_of_homeo hΦ_cd hΦinv_cd xe')),
      hΦ_xe']
    exact mul_ne_zero (by split_ifs <;> norm_num) hgF_transv
  -- Add `F.core '' (ClosedD2 \ Φ_sub '' OpenD2)` to `C_avoid` so `F.core` meets the pipe chart ONLY in `F_sub.core`!
  let F_out : Set M := F.core '' {x : ClosedD2 | x.1 ∉ Φ_sub '' OpenD2}
  have hFout_cpt : IsCompact F_out :=
    (((Φ_sub.isOpenMap OpenD2 Metric.isOpen_ball).isClosed_compl.preimage continuous_subtype_val).isCompact).image
      F.core.continuous
  let C_ext : Set M := C_avoid ∪ F_out
  have hCext_cpt : IsCompact C_ext := hC_cpt.union hFout_cpt
  have hCext_disj : Disjoint (discCoreMap4D F_sub '' (OpenD2 \ (∅ : Set (Euc 2)))) C_ext := by
    rw [sdiff_empty, Set.disjoint_union_right]
    refine ⟨?_, ?_⟩
    · refine hC_disj.mono_left ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [hFsub_core_eq, Function.comp_apply]
      have hs := hE_safe u (Metric.ball_subset_closedBall hu)
      refine ⟨Φ_sub u, ⟨hs.1, fun hbad => hbad.elim hs.2.1 (fun hU => by
        rcases mem_iUnion.mp hU with ⟨r, hr⟩; exact hs.2.2.2 r hr)⟩, rfl⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ ⟨x, hx_out, hxEq⟩
      rw [hFsub_core_eq, Function.comp_apply] at hxEq
      have hs := hE_safe u (Metric.ball_subset_closedBall hu)
      have hxeq := hF_no_dp (Φ_sub u) ⟨hs.1, hs.2.1⟩ x hxEq
      exact hx_out (hxeq ▸ ⟨u, hu, rfl⟩)
  have hFsub_inj : ∀ x₁ x₂ : Euc 2, x₁ ∈ OpenD2 \ (∅ : Set (Euc 2)) → x₂ ∈ OpenD2 \ (∅ : Set (Euc 2)) →
      discCoreMap4D F_sub x₁ = discCoreMap4D F_sub x₂ → x₁ = x₂ := fun x₁ x₂ hx₁ hx₂ hEq => by
    rw [hFsub_core_eq, Function.comp_apply, Function.comp_apply] at hEq
    have hs₁ := hE_safe x₁ (Metric.ball_subset_closedBall hx₁.1)
    have h2_cl : Φ_sub x₂ ∈ ClosedD2 := Metric.ball_subset_closedBall (hE_safe x₂ (Metric.ball_subset_closedBall hx₂.1)).1
    have h2 := hF_no_dp (Φ_sub x₁) ⟨hs₁.1, hs₁.2.1⟩ ⟨Φ_sub x₂, h2_cl⟩
      ((discCoreMap4D_eq_core F ⟨Φ_sub x₂, h2_cl⟩).symm.trans hEq.symm)
    exact Φ_sub.injective h2.symm
  have hFsub_no_dp : ∀ x₁ ∈ OpenD2 \ (∅ : Set (Euc 2)), ∀ x₂ : ClosedD2,
      F_sub.core x₂ = discCoreMap4D F_sub x₁ → x₂.1 = x₁ := fun x₁ hx₁ x₂ hEq => by
    rw [hFsub_core_eq, Function.comp_apply] at hEq
    have hs₁ := hE_safe x₁ (Metric.ball_subset_closedBall hx₁.1)
    have hx₂_eq : F.core ⟨Φ_sub x₂.1, hΦ_D2 x₂⟩ = F_sub.core x₂ := by
      change F.framing (⟨Φ_sub x₂.1, _⟩, ⟨0, _⟩) = F.framing (⟨Φ_sub x₂.1, _⟩, ⟨ε_emb • (0 : Euc 2), _⟩)
      congr 1; exact Prod.ext rfl (Subtype.ext (smul_zero _).symm)
    exact Φ_sub.injective (hF_no_dp (Φ_sub x₁) ⟨hs₁.1, hs₁.2.1⟩ ⟨Φ_sub x₂.1, hΦ_D2 x₂⟩ (hx₂_eq.trans hEq))
  have hrmax_pos : 0 < r_tube_max / ε_emb := div_pos hr_tube_max hεe_pos
  have hDsub_only : ∀ x : ClosedD2, D.core x ∈ discCoreMap4D F_sub '' (OpenD2 \ (∅ : Set (Euc 2))) → x.1 = y_D := by
    rintro x ⟨u, hu, huEq⟩
    rw [hFsub_core_eq, Function.comp_apply] at huEq
    have hs := hE_safe u (Metric.ball_subset_closedBall hu.1)
    exact hD_only x ⟨Φ_sub u, ⟨hs.1, fun hbad => hbad.elim hs.2.1 (fun hU => by
      rcases mem_iUnion.mp hU with ⟨r, hr⟩; exact hs.2.2.2 r hr)⟩, huEq⟩
  have hgsub_only : ∀ w : SphereS2, g.core w ∈ discCoreMap4D F_sub '' (OpenD2 \ (∅ : Set (Euc 2))) → w = u_g := by
    rintro w ⟨u, hu, huEq⟩
    rw [hFsub_core_eq, Function.comp_apply] at huEq
    have hs := hE_safe u (Metric.ball_subset_closedBall hu.1)
    exact hg_only w ⟨Φ_sub u, ⟨hs.1, fun hbad => hbad.elim hs.2.1 (fun hU => by
      rcases mem_iUnion.mp hU with ⟨r, hr⟩; exact hs.2.2.2 r hr)⟩, huEq⟩
  obtain ⟨D_m, g_m, T, r_supp, r_out', K_arc', flip_b, hTx, hTρ, hr_cap, hTu, hTlat, hTη,
    hDm_core, hDm_rng, hDm_int, hDm_ext, hDm_out, hDm_bij,
    hgm_core, hgm_pole, hgm_rng, hgm_bij,
    hK'_cpt, hK'_sub, hxs'_K, hxe'_K, hro'_pos, hro'_le, hImg_sub', hCext_disj', hPA',
    hgm_flip, htube_inj, hD_tube_disj, hg_tube_disj⟩ :=
    swarmW12_exists_clean_pipeData_along_arc orient F_sub hFsub_bij D hD_bij g hg_bij
      hxs'_open hxe'_open hxse'_ne Set.finite_empty (notMem_empty _) (notMem_empty _)
      hy_D hDF'_eq hDF'_tr u_g hgF'_eq hgF'_tr hFsub_inj hDsub_only hgsub_only
      hCext_cpt hCext_disj hrmax_pos hρ_cap
  let K_arc : Set (Euc 2) := Φ_sub '' K_arc'
  let r_out : ℝ := ε_emb * r_out'
  have hro_pos : 0 < r_out := mul_pos hεe_pos hro'_pos
  have hro_le : r_out ≤ min 1 r_tube_max := le_min
    ((mul_le_mul hεe_le1 (hro'_le.trans (min_le_left _ _)) hro'_pos.le zero_le_one).trans_eq (one_mul 1))
    ((mul_le_mul_of_nonneg_left (hro'_le.trans (min_le_right _ _)) hεe_pos.le).trans
      (by rw [mul_div_cancel₀ _ hεe_pos.ne']))
  have hTube_eq : F_sub.extMap '' (euc2ProdToEuc4 '' (K_arc' ×ˢ Metric.ball (0 : Euc 2) r_out')) =
      F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out)) := by
    ext y; constructor
    · rintro ⟨_, ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩, rfl⟩
      refine ⟨euc2ProdToEuc4 (Φ_sub u, ε_emb • w), ⟨(Φ_sub u, ε_emb • w), ⟨⟨u, hu, rfl⟩, ?_⟩, rfl⟩, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hεe_pos.le]
        exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) hεe_pos
      · change _ = F.extMap (S4 (euc2ProdToEuc4 (u, w)))
        dsimp only [S4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    · rintro ⟨_, ⟨⟨_, w⟩, ⟨⟨u, hu, rfl⟩, hw⟩, rfl⟩, rfl⟩
      refine ⟨euc2ProdToEuc4 (u, ε_emb⁻¹ • w), ⟨(u, ε_emb⁻¹ • w), ⟨hu, ?_⟩, rfl⟩, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hεe_pos.le)]
        have hw' := mem_ball_zero_iff.mp hw
        calc ε_emb⁻¹ * ‖w‖ < ε_emb⁻¹ * (ε_emb * r_out') := mul_lt_mul_of_pos_left hw' (inv_pos.mpr hεe_pos)
          _ = r_out' := by rw [← mul_assoc, inv_mul_cancel₀ hεe_pos.ne', one_mul]
      · change F.extMap (S4 (euc2ProdToEuc4 (u, ε_emb⁻¹ • w))) = _
        dsimp only [S4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
        rw [smul_smul, mul_inv_cancel₀ hεe_pos.ne', one_smul]
  have hImg_sub : T.pipeChart.imgBall ⊆ F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out)) := by
    rw [← hTube_eq]; exact hImg_sub'
  have hC_disj'' : Disjoint (F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out))) C_avoid := by
    rw [← hTube_eq]; exact hCext_disj'.mono_right Set.subset_union_left
  have hPA : Set.range F.core ∩ T.pipeChart.scaledEmbed '' Metric.closedBall (0 : Euc4) 2 ⊆
      T.pipeChart.scaledEmbed '' (PlaneA ∩ Metric.closedBall (0 : Euc4) 2) := by
    rintro y ⟨⟨x, rfl⟩, hy_ball⟩
    have hx_in : x.1 ∈ Φ_sub '' OpenD2 := by
      by_contra hnot
      have hy_img : F.core x ∈ T.pipeChart.imgBall :=
        T.pipeChart.scaledEmbed_subset_imgBall T.pipe_scale.le hy_ball
      exact Set.disjoint_left.mp (hCext_disj'.mono_right Set.subset_union_right)
        (hImg_sub' hy_img) ⟨x, hnot, rfl⟩
    obtain ⟨u, hu, hux⟩ := hx_in
    have hu_cl : u ∈ ClosedD2 := Metric.ball_subset_closedBall hu
    have hcore_eq : F_sub.core ⟨u, hu_cl⟩ = F.core x := by
      change F.framing (⟨Φ_sub u, _⟩, ⟨ε_emb • (0 : Euc 2), _⟩) = F.framing (x, ⟨0, _⟩)
      congr 1; exact Prod.ext (Subtype.ext hux) (Subtype.ext (smul_zero _))
    exact hPA' hFsub_no_dp ⟨⟨⟨u, hu_cl⟩, hcore_eq⟩, hy_ball⟩
  exact ⟨D_m, g_m, T, r_supp, r_out, K_arc, E_arc, flip_b,
    hTx, hTρ, hr_cap, hTu, hTlat, hTη,
    hDm_core, hDm_rng, hDm_int, hDm_ext, hDm_out, hDm_bij,
    hgm_core, hgm_pole, hgm_rng, hgm_bij,
    hK'_cpt.image hΦ_cd.continuous,
    Set.image_mono (fun u hu => Metric.ball_subset_closedBall (hK'_sub hu).1),
    hE_open, hE_disj_Z, hE_disj_P, hE_disj_D,
    ⟨xs', hxs'_K, hΦ_xs'⟩, ⟨xe', hxe'_K, hΦ_xe'⟩,
    hro_pos, hro_le, hImg_sub, hC_disj'', hPA,
    hgm_flip, htube_inj, hD_tube_disj, hg_tube_disj⟩

end CleanPipe

end Poincare4DModern.Core
