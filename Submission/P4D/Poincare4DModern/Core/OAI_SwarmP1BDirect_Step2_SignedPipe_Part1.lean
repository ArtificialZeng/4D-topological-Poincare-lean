import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_ThinFToSeal_CleanPipe4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ExteriorSphere4D

set_option maxSynthPendingDepth 3

noncomputable section

/-!
# Pillar 1B Direct V2 Step 2 — Module 4A-2c1: Signed Pipe Tubing Setup (`OAI_SwarmP1BDirect_Step2_SignedPipe_Part1`)
Steps 1–7 of `swarmW12_exists_clean_pipeData_along_arc` + exact `flip_b` orientation identity.
-/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace
section SignedPipeSetup

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Pole-only orientation factor relating `ψ_g0 (q) = g.extMap (sphereReflectTo u_g (sphereS2HemispherePlus q), 0)`
to `sphereLocalCoreMap4D g u_g` at `sphereLocalCoord4D u_g`. Depends ONLY on `u_g`, NOT on `g` or `F`! -/
theorem p1bStep2_spherePlus_sign_const
    (orient : SmoothOrientation4D M) (u_g : SphereS2) :
    ∃ σ_p : ℤ, (σ_p = 1 ∨ σ_p = -1) ∧
      ∀ {K : Set M} {b_F : FramedDiskBoundary M K} (F : CInfFramedDisc b_F)
        (g : CInfFramedSphere M K) {x_end : Euc 2},
        g.core u_g = discCoreMap4D F x_end →
        manifoldTransverseSign4D orient (discCoreMap4D F)
          (fun q => g.extMap (sphereReflectTo u_g (sphereS2HemispherePlus q), 0)) x_end 0 =
          σ_p * manifoldTransverseSign4D orient (discCoreMap4D F) (sphereLocalCoreMap4D g u_g)
            x_end (sphereLocalCoord4D u_g) := by
  obtain ⟨hh0_x, hh0_cd, hh0_bij, hh0_ev⟩ := sphereHemispherePlus_bijective_coord u_g false 0
  have hnp : sphereS2HemispherePlus (0 : Euc 2) = northPoleS2.1 := by
    ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
  have hy0_eq : (⟨sphereReflectTo u_g (sphereS2HemispherePlus (flipEuc2 false 0)),
      sphereReflectTo_mem_sphere u_g (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = u_g := by
    apply Subtype.ext; change sphereReflectTo u_g (sphereS2HemispherePlus 0) = u_g.1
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
  have hh0_ev' : ∀ᶠ u in 𝓝 (0 : Euc 2), sphereLocalParam4D u_g (h0 u) = sphereReflectTo u_g (sphereS2HemispherePlus u) := by
    simpa [h0, hy0_eq, hy0_val, flipEuc2] using hh0_ev
  let σ_p : ℤ := if 0 < LinearMap.det (fderiv ℝ h0 0).toLinearMap then 1 else -1
  refine ⟨σ_p, by dsimp [σ_p]; split_ifs <;> simp, fun {K b_F} F g {x_end} hgF_eq => ?_⟩
  let ψ_g0 : Euc 2 → M := fun q => g.extMap (sphereReflectTo u_g (sphereS2HemispherePlus q), 0)
  have hψ0 : ψ_g0 0 = discCoreMap4D F x_end := by
    dsimp only [ψ_g0]; rw [hnp, sphereReflectTo_northPole u_g, g.extMap_eq u_g ⟨0, mem_closedBall_self zero_le_one⟩]; exact hgF_eq
  have hev_g : ψ_g0 =ᶠ[𝓝 (0 : Euc 2)] sphereLocalCoreMap4D g u_g ∘ h0 := by
    filter_upwards [hh0_ev'] with u hu; dsimp only [ψ_g0, Function.comp_apply, sphereLocalCoreMap4D]; rw [hu]
  rw [← manifoldTransverseSign4D_swap orient hψ0.symm]
  have hcongr : manifoldTransverseSign4D orient ψ_g0 (discCoreMap4D F) 0 x_end =
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D g u_g ∘ h0) (discCoreMap4D F) 0 x_end := by
    unfold manifoldTransverseSign4D; rw [hev_g.eq_of_nhds]
    unfold transverseSign transverseDiffMap; dsimp only
    have hf1 : fderiv ℝ (⇑(chartAt Euc4 ((sphereLocalCoreMap4D g u_g ∘ h0) 0)) ∘ ψ_g0) 0 =
        fderiv ℝ (⇑(chartAt Euc4 ((sphereLocalCoreMap4D g u_g ∘ h0) 0)) ∘ (sphereLocalCoreMap4D g u_g ∘ h0)) 0 :=
      (hev_g.fun_comp _).fderiv_eq
    rw [hf1]
  have hg_loc_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalCoreMap4D g u_g) :=
    g.contMDiff_extMap.comp ((swarmW12_contDiff_sphereLocalParam4D u_g).prodMk contDiff_const).contMDiff
  have hg_diff : DifferentiableAt ℝ (chartAt Euc4 (sphereLocalCoreMap4D g u_g (h0 0)) ∘ sphereLocalCoreMap4D g u_g) (h0 0) := by
    let c := chartAt Euc4 (sphereLocalCoreMap4D g u_g (h0 0))
    exact (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source _ _))).comp (h0 0) hg_loc_sm.contMDiffAt)).differentiableAt (by simp)
  rw [hcongr, manifoldTransverseSign4D_comp_diffeo_left orient hg_diff (hh0_cd'.differentiableAt (by simp))
    (det_ne_zero_of_bijective_euc2 hh0_bij'), hh0_x']
  have hEq_pt : discCoreMap4D F x_end = sphereLocalCoreMap4D g u_g (sphereLocalCoord4D u_g) := by
    have h1 : ψ_g0 0 = sphereLocalCoreMap4D g u_g (h0 0) := hev_g.self_of_nhds
    rw [hh0_x'] at h1; exact hψ0.symm.trans h1
  rw [manifoldTransverseSign4D_swap orient hEq_pt]

private lemma sp1_isCompact_rect2D (a b c : ℝ) :
    IsCompact {u : Euc 2 | u 0 ∈ Set.Icc a b ∧ |u 1| ≤ c} := by
  have hEq : {u : Euc 2 | u 0 ∈ Set.Icc a b ∧ |u 1| ≤ c} = (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
      (Set.pi Set.univ fun i : Fin 2 => if i = 0 then Set.Icc a b else Set.Icc (-c) c) := by
    ext u; constructor
    · intro hu; refine ⟨fun i => u i, fun i _ => ?_, by ext i; rfl⟩
      fin_cases i <;> [simpa using hu.1; simpa [abs_le] using hu.2]
    · rintro ⟨f, hf, rfl⟩; exact ⟨by simpa using hf 0 trivial, by simpa [abs_le] using hf 1 trivial⟩
  rw [hEq]
  exact (isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc).image
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous

private lemma sp1_isOpen_pipeBox (a b r : ℝ) :
    IsOpen {z : Euc4 | -a < z 0 ∧ z 0 < 1 + a ∧ |z 1| < b ∧ ‖(euc4ToEuc2Prod z).2‖ < r} :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
    ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous continuous_const).inter
    ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs) continuous_const).inter
    (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const)))

/-- Bundled Steps 1–7 data for `p1bStep2_exists_signed_clean_pipeData_along_arc`, carrying the
explicit orientation-sign identity `flip_b_sign`. -/
structure P1BStep2SignedPipeSetup
    (orient : SmoothOrientation4D M) {K : Set M} {b_F b_D : FramedDiskBoundary M K}
    (F : CInfFramedDisc b_F) (D : CInfFramedDisc b_D) (g : CInfFramedSphere M K)
    (x_start x_end y_D : Euc 2) (Z : Set (Euc 2)) (u_g : SphereS2) (r_tube_max ρ_cap : ℝ) where
  δ_s : ℝ
  r_t : ℝ
  δ_s_raw : ℝ
  r_t_raw : ℝ
  hδ_s : 0 < δ_s
  hr_t : 0 < r_t
  hδ_half : δ_s = δ_s_raw / 2
  hr_half : r_t = r_t_raw / 2
  flip_t : Bool
  flip_F : Bool
  flip_b : Bool
  ε_g : ℝ
  hε_g : ε_g = 1 ∨ ε_g = -1
  Φ_fl : Euc 2 → Euc 2
  Φ_fl_inv : Euc 2 → Euc 2
  hΦfl_cd : ContDiff ℝ ∞ Φ_fl
  hΦfl_inv_cd : ContDiff ℝ ∞ Φ_fl_inv
  hΦfl_linv : ∀ u, Φ_fl_inv (Φ_fl u) = u
  hΦfl_rinv : ∀ x, Φ_fl (Φ_fl_inv x) = x
  hΦfl_bij : ∀ u, Function.Bijective (fderiv ℝ Φ_fl u)
  hΦfl_0 : Φ_fl 0 = x_start
  hΦfl_1 : Φ_fl (WithLp.toLp 2 ![1, 0]) = x_end
  hΦfl_rect_raw : ∀ u : Euc 2, u 0 ∈ Set.Icc (-δ_s_raw) (1 + δ_s_raw) → |u 1| ≤ r_t_raw → Φ_fl u ∈ OpenD2 ∧ Φ_fl u ∉ Z
  r_v0_raw : ℝ
  r_v0 : ℝ
  hr_v0_raw_pos : 0 < r_v0_raw
  hr_v0_pos : 0 < r_v0
  hr_v0_lt1 : r_v0 < 1
  hr_v0_le_raw : r_v0 ≤ r_v0_raw
  hr_v0_outer_inj : Set.InjOn (fun p : Euc 2 × Euc 2 => F.extMap (euc2ProdToEuc4 p))
    ((Φ_fl '' {u : Euc 2 | u 0 ∈ Set.Icc (-δ_s_raw) (1 + δ_s_raw) ∧ |u 1| ≤ r_t_raw}) ×ˢ Metric.ball (0 : Euc 2) r_v0_raw)
  e_box : OpenPartialHomeomorph M Euc4
  heb_left : ∀ z, -δ_s < z 0 → z 0 < 1 + δ_s → |z 1| < r_t → ‖(euc4ToEuc2Prod z).2‖ < r_v0 →
    e_box (F.extMap (euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 flip_F (euc4ToEuc2Prod z).2))) = z
  ρ_str : ℝ
  c_low : ℝ
  C_high : ℝ
  r_α : ℝ
  hρ_str_pos : 0 < ρ_str
  h2ρ_str_α : 2 * ρ_str < r_α
  hc_low_pos : 0 < c_low
  hc_le_C : c_low ≤ C_high
  S_str : Euc 2 × Euc 2 → Euc 2 × Euc 2
  hS_cd : ContDiffOn ℝ ∞ S_str {q | -δ_s / 2 < q.1 0 ∧ q.1 0 < 1 + δ_s / 2 ∧ |q.1 1| < r_t / 2 ∧ ‖q.2‖ < 2 * ρ_str}
  hS_in_box : ∀ q, -δ_s / 2 < q.1 0 → q.1 0 < 1 + δ_s / 2 → |q.1 1| < r_t / 2 → ‖q.2‖ < 2 * ρ_str →
    -δ_s < (S_str q).1 0 ∧ (S_str q).1 0 < 1 + δ_s ∧ |(S_str q).1 1| < r_t ∧ ‖(S_str q).2‖ < r_v0
  hS_inj : Set.InjOn S_str {q | -δ_s / 2 < q.1 0 ∧ q.1 0 < 1 + δ_s / 2 ∧ |q.1 1| < r_t / 2 ∧ ‖q.2‖ < 2 * ρ_str}
  hS_bij : ∀ q, -δ_s / 2 < q.1 0 → q.1 0 < 1 + δ_s / 2 → |q.1 1| < r_t / 2 → ‖q.2‖ < 2 * ρ_str →
    Function.Bijective (fderiv ℝ S_str q)
  hS_ann : ∀ q, -δ_s / 2 < q.1 0 → q.1 0 < 1 + δ_s / 2 → |q.1 1| < r_t / 2 → ‖q.2‖ < 2 * ρ_str →
    c_low * ‖q.2‖ ≤ ‖(S_str q).2‖ ∧ ‖(S_str q).2‖ ≤ C_high * ‖q.2‖
  hΞ_str_0 : ∀ b : Euc 2, ‖b‖ < r_α →
    F.extMap (euc2ProdToEuc4 (Φ_fl (S_str (0, b)).1, flipEuc2 flip_F (S_str (0, b)).2)) = discCoreMap4D D (y_D + b)
  hΞ_str_1 : ∀ b : Euc 2, ‖b‖ < r_α →
    F.extMap (euc2ProdToEuc4 (Φ_fl (S_str (WithLp.toLp 2 ![1, 0], b)).1, flipEuc2 flip_F (S_str (WithLp.toLp 2 ![1, 0], b)).2)) =
      g.extMap (sphereReflectTo u_g (sphereS2HemispherePlus (flipEuc2 flip_b b)), 0)
  r_D : ℝ
  R_D : ℝ
  ρ_D : ℝ
  σ_D : ℝ
  hr_D_pos : 0 < r_D
  h2rD_open : Metric.ball y_D (2 * r_D) ⊆ OpenD2
  hR_D_pos : 0 < R_D
  hRD_le_cap : R_D ≤ ρ_cap
  hρD_pos : 0 < ρ_D
  hρD_lt : 5 * ρ_D < R_D
  hσD_pos : 0 < σ_D
  halign_D : ∀ η, 0 < η → η ≤ σ_D → ∃ D_al : CInfFramedDisc b_D,
    D_al.core = D.core ∧
    (∀ p : StandardHandle, Function.Bijective (fderiv ℝ (chartAt Euc4 (D_al.extMap (handleToEuc4 p)) ∘ D_al.extMap) (handleToEuc4 p))) ∧
    (∀ x w : Euc 2, 5 * ρ_D ≤ ‖x - y_D‖ → D_al.extMap (euc2ProdToEuc4 (x, w)) = D.extMap (euc2ProdToEuc4 (x, w))) ∧
    (∀ x w : Euc 2, ‖x - y_D‖ ≤ ρ_D → ‖w‖ ^ 2 ≤ 2 →
      D_al.extMap (euc2ProdToEuc4 (x, w)) =
        F.extMap (euc2ProdToEuc4 (Φ_fl (S_str (η • w, x - y_D)).1, flipEuc2 flip_F (S_str (η • w, x - y_D)).2))) ∧
    Set.range D_al.framing ⊆ Set.range D.framing ∧
    D_al.framing '' handleInterior ⊆ D.framing '' handleInterior
  ρ_g : ℝ
  σ_g : ℝ
  hρg_pos : 0 < ρ_g
  hσg_pos : 0 < σ_g
  halign_g : ∀ η, 0 < η → η ≤ σ_g → ∃ g_al : CInfFramedSphere M K,
    g_al.core = g.core ∧
    (∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g_al.framing (y, v)) ∘ sphereLocalFramedMap4D g_al y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))) ∧
    (∀ q w' : Euc 2, ‖q‖ ≤ ρ_g → ‖w'‖ ^ 2 ≤ 2 →
      g_al.extMap (sphereReflectTo u_g (sphereS2HemispherePlus (flipEuc2 flip_b q)), w') =
        F.extMap (euc2ProdToEuc4
          (Φ_fl (S_str (WithLp.toLp 2 ![1 + η * w' 0, ε_g * η * w' 1], q)).1,
           flipEuc2 flip_F (S_str (WithLp.toLp 2 ![1 + η * w' 0, ε_g * η * w' 1], q)).2))) ∧
    Set.range g_al.framing ⊆ Set.range g.framing
  flip_b_sign : (if flip_b then (-1 : ℤ) else 1) =
    manifoldTransverseSign4D orient (discCoreMap4D F) (discCoreMap4D D) x_start y_D *
      manifoldTransverseSign4D orient (discCoreMap4D F)
        (fun q => g.extMap (sphereReflectTo u_g (sphereS2HemispherePlus q), 0)) x_end 0

set_option maxHeartbeats 2400000 in
/-- Constructs `P1BStep2SignedPipeSetup` (Steps 1–7 + exact `flip_b_sign`). -/
theorem p1bStep2_build_signedPipeSetup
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
    {r_tube_max ρ_cap : ℝ} (hr_tube_max : 0 < r_tube_max) (hρ_cap : 0 < ρ_cap) :
    Nonempty (P1BStep2SignedPipeSetup orient F D g x_start x_end y_D Z u_g r_tube_max ρ_cap) := by
  classical
  -- Step 1: Guiding arc `Φ_arc` on `F`
  obtain ⟨Φ_arc, Φ_arc_inv, δ_s_raw, r_t_raw, hδ_s_raw, hr_t_raw, hΦa_cd, hΦainv_cd, hΦa_linv, hΦa_rinv, hΦa_0, hΦa_1, hΦa_rect_raw⟩ :=
    exists_poly_guiding_arc_in_openD2 hx_start hx_end hx_ne hZ_fin hx_start_Z hx_end_Z
  set δ_s : ℝ := δ_s_raw / 2; set r_t : ℝ := r_t_raw / 2
  have hδ_half : δ_s = δ_s_raw / 2 := rfl
  have hr_half : r_t = r_t_raw / 2 := rfl
  have hδ_s : 0 < δ_s := by positivity
  have hr_t : 0 < r_t := by positivity
  have hΦa_rect : ∀ u : Euc 2, u 0 ∈ Set.Icc (-δ_s) (1 + δ_s) → |u 1| ≤ r_t → Φ_arc u ∈ OpenD2 ∧ Φ_arc u ∉ Z :=
    fun u hu0 hu1 => hΦa_rect_raw u ⟨by linarith only [hu0.1, hδ_half, hδ_s_raw], by linarith only [hu0.2, hδ_half, hδ_s_raw]⟩ (by linarith only [hu1, hr_half, hr_t_raw])
  have hΦa_bij : ∀ u : Euc 2, Function.Bijective (fderiv ℝ Φ_arc u) := fun u => by
    have hc := fderiv_comp u (hΦainv_cd.differentiable (by simp) _) (hΦa_cd.differentiable (by simp) _)
    rw [show Φ_arc_inv ∘ Φ_arc = id from funext hΦa_linv, fderiv_id] at hc
    have hinj : Function.Injective (fderiv ℝ Φ_arc u).toLinearMap := fun v₁ v₂ hv => by
      have h1 := congrArg (fun f : Euc 2 →L[ℝ] Euc 2 => f v₁) hc
      have h2 := congrArg (fun f : Euc 2 →L[ℝ] Euc 2 => f v₂) hc
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      have hv' : fderiv ℝ Φ_arc u v₁ = fderiv ℝ Φ_arc u v₂ := hv; rw [h1, h2, hv']
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  -- Step 2–3: Local chart `e_D`, `flip_t`, `Φ_fl`
  obtain ⟨r_D, e_D, hr_D_pos, _, h2rD_open, heD_max, heD_tgt, heD_src, heD_inv⟩ :=
    disc_local_core_chart_4d D hD_bij hy_D
  have h0_euc2 : (WithLp.toLp 2 ![(0 : ℝ), 0] : Euc 2) = 0 := by ext i; fin_cases i <;> rfl
  have hΦa_0' : Φ_arc 0 = x_start := by rw [← h0_euc2]; exact hΦa_0
  have hF_core_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D F) :=
    F.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hD_core_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D) :=
    D.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hF_diff_at : ∀ x : Euc 2, DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D F x) ∘ discCoreMap4D F) x := fun x => by
    let c := chartAt Euc4 (discCoreMap4D F x)
    exact (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      (c.open_source.mem_nhds (mem_chart_source _ _))).comp x hF_core_sm.contMDiffAt)).differentiableAt (by simp)
  have hD_diff_at : ∀ x : Euc 2, DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D x) ∘ discCoreMap4D D) x := fun x => by
    let c := chartAt Euc4 (discCoreMap4D D x)
    exact (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      (c.open_source.mem_nhds (mem_chart_source _ _))).comp x hD_core_sm.contMDiffAt)).differentiableAt (by simp)
  have hFD_tr_arc : manifoldTransverseSign4D orient (discCoreMap4D F ∘ Φ_arc) (discCoreMap4D D) 0 y_D ≠ 0 := by
    rw [manifoldTransverseSign4D_comp_diffeo_left orient (hΦa_0' ▸ hF_diff_at x_start) (hΦa_cd.differentiable (by simp) 0)
      (det_ne_zero_of_bijective_euc2 (hΦa_bij 0)), hΦa_0', manifoldTransverseSign4D_swap orient hDF_eq]
    intro h0; apply hDF_transv; rcases mul_eq_zero.mp h0 with h1 | h2
    · split_ifs at h1; all_goals norm_num at h1
    · exact h2
  have hFa_mem_eD : discCoreMap4D F (Φ_arc 0) ∈ e_D.source := by
    rw [hΦa_0', ← hDF_eq, heD_src, heD_tgt]
    exact ⟨euc2ProdToEuc4 (y_D, 0), ⟨(y_D, 0), ⟨Metric.mem_ball_self hr_D_pos, Metric.mem_ball_self hr_D_pos⟩, rfl⟩, rfl⟩
  have hD_horiz_eD : ∀ᶠ a in 𝓝 y_D, e_D (discCoreMap4D D a) = euc2ProdToEuc4 (a, 0) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_D_pos)] with a ha
    exact (heD_inv a 0 (by rwa [Metric.mem_ball, dist_eq_norm] at ha) (by simpa using hr_D_pos)).2
  have hFa_eD_cd : ContDiffAt ℝ ∞ (e_D ∘ (discCoreMap4D F ∘ Φ_arc)) 0 :=
    contMDiffAt_iff_contDiffAt.mp <| ((contMDiffOn_of_mem_maximalAtlas heD_max).contMDiffAt
      (e_D.open_source.mem_nhds hFa_mem_eD)).comp 0 (hF_core_sm.comp hΦa_cd.contMDiff).contMDiffAt
  have hL_D_bij : Function.Bijective (fderiv ℝ (fun v : Euc 2 => (euc4ToEuc2Prod (e_D (discCoreMap4D F (Φ_arc v)))).2) 0) :=
    transverse_chart_normal_fderiv_bijective orient e_D heD_max
      (by rw [hΦa_0']; exact hDF_eq.symm) hFa_mem_eD hD_horiz_eD hFa_eD_cd
      (hF_core_sm.continuous.comp hΦa_cd.continuous).continuousAt hD_core_sm.continuous.continuousAt hFD_tr_arc
  obtain ⟨flip_t, a_D, b_D, c_D, d_D, hdet_D, hLD_mat⟩ := exists_flip_pos_det_2d _ hL_D_bij
  let Φ_fl : Euc 2 → Euc 2 := Φ_arc ∘ flipEuc2 flip_t
  let Φ_fl_inv : Euc 2 → Euc 2 := flipEuc2 flip_t ∘ Φ_arc_inv
  have hΦfl_cd : ContDiff ℝ ∞ Φ_fl := hΦa_cd.comp (flipEuc2_contDiff flip_t)
  have hΦfl_inv_cd : ContDiff ℝ ∞ Φ_fl_inv := (flipEuc2_contDiff flip_t).comp hΦainv_cd
  have hΦfl_linv : ∀ u, Φ_fl_inv (Φ_fl u) = u := fun u => by dsimp only [Φ_fl, Φ_fl_inv, Function.comp_apply]; rw [hΦa_linv, flipEuc2_involutive]
  have hΦfl_rinv : ∀ x, Φ_fl (Φ_fl_inv x) = x := fun x => by dsimp only [Φ_fl, Φ_fl_inv, Function.comp_apply]; rw [flipEuc2_involutive, hΦa_rinv]
  have hΦfl_bij : ∀ u, Function.Bijective (fderiv ℝ Φ_fl u) := fun u => by
    rw [fderiv_comp u (hΦa_cd.differentiable (by simp) _) ((flipEuc2_contDiff flip_t).differentiable (by simp) _),
      show fderiv ℝ (flipEuc2 flip_t) u = (flipEuc2CLE flip_t : Euc 2 →L[ℝ] Euc 2) from (flipEuc2CLE flip_t).hasFDerivAt.fderiv]
    exact (hΦa_bij _).comp (flipEuc2CLE flip_t).bijective
  have hΦfl_0 : Φ_fl 0 = x_start := by dsimp only [Φ_fl, Function.comp_apply]; rw [flipEuc2_zero, hΦa_0']
  have hΦfl_1 : Φ_fl (WithLp.toLp 2 ![1, 0]) = x_end := by dsimp only [Φ_fl, Function.comp_apply]; rw [flipEuc2_e0]; exact hΦa_1
  have hΦfl_rect_raw : ∀ u : Euc 2, u 0 ∈ Set.Icc (-δ_s_raw) (1 + δ_s_raw) → |u 1| ≤ r_t_raw → Φ_fl u ∈ OpenD2 ∧ Φ_fl u ∉ Z :=
    fun u hu0 hu1 => hΦa_rect_raw (flipEuc2 flip_t u) (by rwa [flipEuc2_apply0]) (by rwa [flipEuc2_abs1])
  have hΦfl_rect : ∀ u : Euc 2, u 0 ∈ Set.Icc (-δ_s) (1 + δ_s) → |u 1| ≤ r_t → Φ_fl u ∈ OpenD2 ∧ Φ_fl u ∉ Z :=
    fun u hu0 hu1 => hΦa_rect (flipEuc2 flip_t u) (by rwa [flipEuc2_apply0]) (by rwa [flipEuc2_abs1])
  let K_outer : Set (Euc 2) := Φ_fl '' {u : Euc 2 | u 0 ∈ Set.Icc (-δ_s_raw) (1 + δ_s_raw) ∧ |u 1| ≤ r_t_raw}
  let K_arc : Set (Euc 2) := Φ_fl '' {u : Euc 2 | u 0 ∈ Set.Icc (-δ_s) (1 + δ_s) ∧ |u 1| ≤ r_t}
  have hK_outer_cpt : IsCompact K_outer := (sp1_isCompact_rect2D _ _ _).image hΦfl_cd.continuous
  have hK_outer_sub : K_outer ⊆ OpenD2 \ Z := by rintro _ ⟨u, hu, rfl⟩; exact hΦfl_rect_raw u hu.1 hu.2
  have hK_arc_sub_outer : K_arc ⊆ K_outer := by
    rintro _ ⟨u, hu, rfl⟩; exact ⟨u, ⟨⟨by linarith only [hu.1.1, hδ_half, hδ_s_raw], by linarith only [hu.1.2, hδ_half, hδ_s_raw]⟩, by linarith only [hu.2, hr_half, hr_t_raw]⟩, rfl⟩
  obtain ⟨r_v0_raw, hr_v0_raw_pos, hr_v0_raw_le_half, hr_v0_outer_inj_raw⟩ :=
    disc_extMap_injOn_compact_core_nbhd F hK_outer_cpt (fun x hx => (hK_outer_sub hx).1)
      (fun x₁ hx₁ x₂ hx₂ hEq => hF_arc_inj x₁ x₂ (hK_outer_sub hx₁) (hK_outer_sub hx₂) hEq)
  have hr_v0_outer_inj : Set.InjOn (fun p : Euc 2 × Euc 2 => F.extMap (euc2ProdToEuc4 p)) (K_outer ×ˢ Metric.ball (0 : Euc 2) r_v0_raw) :=
    fun p₁ hp₁ p₂ hp₂ hEq => by
      have h := hr_v0_outer_inj_raw p₁.1 hp₁.1 p₂.1 hp₂.1 p₁.2 p₂.2 (mem_ball_zero_iff.mp hp₁.2) (mem_ball_zero_iff.mp hp₂.2) hEq
      exact Prod.ext h.1 h.2
  have hr_v0_inj := hr_v0_outer_inj.mono (Set.prod_mono_left hK_arc_sub_outer)
  set r_v0 : ℝ := min r_v0_raw r_tube_max
  have hr_v0_pos : 0 < r_v0 := lt_min hr_v0_raw_pos hr_tube_max
  have hr_v0_lt1 : r_v0 < 1 := lt_of_le_of_lt ((min_le_left _ _).trans hr_v0_raw_le_half) (by norm_num)
  let U_box_euc4 : Set Euc4 := {z : Euc4 | -δ_s < z 0 ∧ z 0 < 1 + δ_s ∧ |z 1| < r_t ∧ ‖(euc4ToEuc2Prod z).2‖ < r_v0}
  have hU_box_open : IsOpen U_box_euc4 := sp1_isOpen_pipeBox δ_s r_t r_v0
  have hU_box_conv : Convex ℝ U_box_euc4 := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    have hlt : ∀ x y t : ℝ, x < t → y < t → a * x + b * y < t := fun x y t hx hy => by
      have h1 : a * x + b * y < a * t + b * t := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith
        · nlinarith
      rwa [← add_mul, hab, one_mul] at h1
    refine ⟨by have := hlt (-z₁ 0) (-z₂ 0) δ_s (by linarith [hz₁.1]) (by linarith [hz₂.1]); change -δ_s < a * z₁ 0 + b * z₂ 0; linarith,
      hlt _ _ _ hz₁.2.1 hz₂.2.1, ?_, ?_⟩
    · change |a * z₁ 1 + b * z₂ 1| < r_t
      calc |a * z₁ 1 + b * z₂ 1| ≤ |a * z₁ 1| + |b * z₂ 1| := abs_add_le _ _
        _ = a * |z₁ 1| + b * |z₂ 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < r_t := hlt _ _ _ hz₁.2.2.1 hz₂.2.2.1
    · change ‖(euc4ToEuc2Prod (a • z₁ + b • z₂)).2‖ < r_v0
      rw [show (euc4ToEuc2Prod (a • z₁ + b • z₂)).2 = a • (euc4ToEuc2Prod z₁).2 + b • (euc4ToEuc2Prod z₂).2 from by ext i; fin_cases i <;> rfl]
      calc ‖a • (euc4ToEuc2Prod z₁).2 + b • (euc4ToEuc2Prod z₂).2‖
          ≤ ‖a • (euc4ToEuc2Prod z₁).2‖ + ‖b • (euc4ToEuc2Prod z₂).2‖ := norm_add_le _ _
        _ = a * ‖(euc4ToEuc2Prod z₁).2‖ + b * ‖(euc4ToEuc2Prod z₂).2‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ < r_v0 := hlt _ _ _ hz₁.2.2.2 hz₂.2.2.2
  have hbuild_box : ∀ fb : Bool,
      let Ξ : Euc4 → M := fun z => F.extMap (euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 fb (euc4ToEuc2Prod z).2))
      ∃ e : OpenPartialHomeomorph M Euc4,
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M ∧
        e.source = Ξ '' U_box_euc4 ∧ e.target = U_box_euc4 ∧
        (∀ z ∈ U_box_euc4, e.symm z = Ξ z) ∧ (∀ z ∈ U_box_euc4, e (Ξ z) = z) := by
    intro fb Ξ
    let T_box : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 fb (euc4ToEuc2Prod z).2)
    have hT_cd : ContDiff ℝ ∞ T_box := euc4ProdCLE.symm.contDiff.comp
      ((hΦfl_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk ((flipEuc2_contDiff fb).comp (contDiff_snd.comp euc4ProdCLE.contDiff)))
    have hΞ_inj : Set.InjOn Ξ U_box_euc4 := fun z₁ hz₁ z₂ hz₂ hEq => by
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
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]; exact congrArg euc2ProdToEuc4 (Prod.ext ha_eq hb_eq)
    have hΞ_bij : ∀ z ∈ U_box_euc4, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ξ z) ∘ Ξ) z) := fun z hz => by
      let q : StandardHandle := (⟨Φ_fl (euc4ToEuc2Prod z).1, Metric.ball_subset_closedBall (hΦfl_rect _ ⟨hz.1.le, hz.2.1.le⟩ hz.2.2.1.le).1⟩,
        ⟨flipEuc2 fb (euc4ToEuc2Prod z).2, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact (hz.2.2.2.trans hr_v0_lt1).le⟩)
      let c := chartAt Euc4 (Ξ z)
      have hF_diff : DifferentiableAt ℝ (c ∘ F.extMap) (T_box z) :=
        (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))).comp (T_box z) F.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      change Function.Bijective (fderiv ℝ ((c ∘ F.extMap) ∘ T_box) z)
      rw [fderiv_comp z hF_diff (hT_cd.differentiable (by simp) z)]
      have hT_hfd : HasFDerivAt T_box ((euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
          (((fderiv ℝ Φ_fl (euc4ToEuc2Prod z).1).prodMap (flipEuc2CLE fb : Euc 2 →L[ℝ] Euc 2)).comp
            (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2)))) z :=
        euc4ProdCLE.symm.hasFDerivAt.comp z ((((hΦfl_cd.differentiable (by simp) _).hasFDerivAt.comp _ hasFDerivAt_fst).prodMk
          ((flipEuc2CLE fb).hasFDerivAt.comp _ hasFDerivAt_snd)).comp z euc4ProdCLE.hasFDerivAt)
      have hT_bij : Function.Bijective (fderiv ℝ T_box z) := by
        rw [hT_hfd.fderiv]; exact euc4ProdCLE.symm.bijective.comp (((hΦfl_bij _).prodMap (flipEuc2CLE fb).bijective).comp euc4ProdCLE.bijective)
      have hFq : Function.Bijective (fderiv ℝ (c ∘ F.extMap) (T_box z)) := hF_bij q
      exact hFq.comp hT_bij
    exact openPartialHomeomorph_of_injOn_bijective_fderiv hU_box_open (F.contMDiff_extMap.comp hT_cd.contMDiff).contMDiffOn hΞ_inj hΞ_bij
  obtain ⟨e_box_raw, hebr_max, hebr_src, _, _, hebr_left⟩ := hbuild_box false
  have h0_in_box : (0 : Euc4) ∈ U_box_euc4 :=
    ⟨by change -δ_s < 0; linarith, by change (0 : ℝ) < 1 + δ_s; linarith, by change |(0 : ℝ)| < r_t; simpa,
      by have h02 : (euc4ToEuc2Prod (0 : Euc4)).2 = 0 := by ext i; fin_cases i <;> rfl
         rw [h02, norm_zero]; exact hr_v0_pos⟩
  have h1_in_box : euc2ProdToEuc4 (WithLp.toLp 2 ![1, 0], 0) ∈ U_box_euc4 :=
    ⟨by change -δ_s < 1; linarith, by change (1 : ℝ) < 1 + δ_s; linarith, by change |(0 : ℝ)| < r_t; simpa,
      by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact hr_v0_pos⟩
  have hDF_tr_fl : manifoldTransverseSign4D orient (fun w : Euc 2 => discCoreMap4D D (y_D + w)) (discCoreMap4D F ∘ Φ_fl) 0 0 ≠ 0 := by
    have htr1 : manifoldTransverseSign4D orient (discCoreMap4D F ∘ Φ_fl) (discCoreMap4D D) 0 y_D ≠ 0 := by
      rw [manifoldTransverseSign4D_comp_diffeo_left orient (hΦfl_0 ▸ hF_diff_at x_start) (hΦfl_cd.differentiable (by simp) 0)
        (det_ne_zero_of_bijective_euc2 (hΦfl_bij 0)), hΦfl_0, manifoldTransverseSign4D_swap orient hDF_eq]
      intro h0; apply hDF_transv; rcases mul_eq_zero.mp h0 with h1 | h2
      · split_ifs at h1; all_goals norm_num at h1
      · exact h2
    have hshift_fd : fderiv ℝ (fun w : Euc 2 => y_D + w) 0 = ContinuousLinearMap.id ℝ (Euc 2) :=
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : Euc 2)).const_add y_D).fderiv
    change manifoldTransverseSign4D orient (discCoreMap4D D ∘ fun w => y_D + w) (discCoreMap4D F ∘ Φ_fl) 0 0 ≠ 0
    rw [manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D D) (β := discCoreMap4D F ∘ Φ_fl)
      (h := fun w => y_D + w) (x := 0) (y := 0) (by rw [add_zero]; exact hD_diff_at y_D)
      ((differentiableAt_const y_D).fun_add differentiableAt_id) (by rw [hshift_fd]; simp), add_zero,
      manifoldTransverseSign4D_swap orient (by change discCoreMap4D F (Φ_fl 0) = discCoreMap4D D y_D; rw [hΦfl_0]; exact hDF_eq.symm)]
    intro h0; apply htr1; rcases mul_eq_zero.mp h0 with h1 | h2
    · split_ifs at h1; all_goals norm_num at h1
    · exact h2
  have hD0_mem_ebr : discCoreMap4D D (y_D + 0) ∈ e_box_raw.source := by
    rw [add_zero, hDF_eq, hebr_src]; refine ⟨0, h0_in_box, ?_⟩
    have h0p : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by apply Prod.ext <;> (ext i; fin_cases i <;> rfl)
    dsimp only [discCoreMap4D]; rw [h0p, hΦfl_0]; rfl
  have hF_horiz_ebr_at : ∀ a₀ : Euc 2, -δ_s < a₀ 0 → a₀ 0 < 1 + δ_s → |a₀ 1| < r_t →
      ∀ᶠ a in 𝓝 a₀, e_box_raw (discCoreMap4D F (Φ_fl a)) = euc2ProdToEuc4 (a, 0) := fun a₀ h1 h2 h3 => by
    have hO : IsOpen {a : Euc 2 | -δ_s < a 0 ∧ a 0 < 1 + δ_s ∧ |a 1| < r_t} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).inter
        (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs) continuous_const))
    filter_upwards [hO.mem_nhds ⟨h1, h2, h3⟩] with a ha
    have hmem : euc2ProdToEuc4 (a, 0) ∈ U_box_euc4 :=
      ⟨ha.1, ha.2.1, ha.2.2, by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact hr_v0_pos⟩
    simpa [discCoreMap4D, euc4ToEuc2Prod_euc2ProdToEuc4, flipEuc2] using hebr_left (euc2ProdToEuc4 (a, 0)) hmem
  have hF_horiz_ebr0 := hF_horiz_ebr_at 0 (by change -δ_s < 0; linarith) (by change (0 : ℝ) < 1 + δ_s; linarith) (by change |(0 : ℝ)| < r_t; simpa)
  have hF_horiz_ebr1 := hF_horiz_ebr_at (WithLp.toLp 2 ![1, 0]) (by change -δ_s < 1; linarith) (by change (1 : ℝ) < 1 + δ_s; linarith) (by change |(0 : ℝ)| < r_t; simpa)
  have hD0_ebr_cd : ContDiffAt ℝ ∞ (e_box_raw ∘ fun w : Euc 2 => discCoreMap4D D (y_D + w)) 0 :=
    contMDiffAt_iff_contDiffAt.mp <| ((contMDiffOn_of_mem_maximalAtlas hebr_max).contMDiffAt
      (e_box_raw.open_source.mem_nhds hD0_mem_ebr)).comp 0 (hD_core_sm.comp (contDiff_const.add contDiff_id).contMDiff).contMDiffAt
  have hL0_bij : Function.Bijective (fderiv ℝ (fun w : Euc 2 => (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D (y_D + w)))).2) 0) :=
    transverse_chart_normal_fderiv_bijective orient e_box_raw hebr_max
      (by rw [add_zero, hΦfl_0]; exact hDF_eq) hD0_mem_ebr hF_horiz_ebr0 hD0_ebr_cd
      (hD_core_sm.continuous.comp (continuous_const.add continuous_id)).continuousAt
      (hF_core_sm.continuous.comp hΦfl_cd.continuous).continuousAt hDF_tr_fl
  obtain ⟨flip_F, a₀, b₀, c₀, d₀, hdet₀, hL0_mat⟩ := exists_flip_pos_det_2d_left _ hL0_bij
  let Ξ₀_fl : Euc4 → M := fun z => F.extMap (euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 flip_F (euc4ToEuc2Prod z).2))
  obtain ⟨e_box, heb_max, heb_src, heb_tgt, heb_symm, heb_left⟩ := hbuild_box flip_F
  have heb_eq_raw : ∀ m ∈ e_box_raw.source,
      e_box m = euc2ProdToEuc4 ((euc4ToEuc2Prod (e_box_raw m)).1, flipEuc2 flip_F (euc4ToEuc2Prod (e_box_raw m)).2) := by
    intro m hm; rw [hebr_src] at hm; rcases hm with ⟨z, hz, rfl⟩; rw [hebr_left z hz]
    set z' := euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, flipEuc2 flip_F (euc4ToEuc2Prod z).2)
    have hz'_in : z' ∈ U_box_euc4 := ⟨hz.1, hz.2.1, hz.2.2.1, by dsimp only [z']; rw [euc4ToEuc2Prod_euc2ProdToEuc4, flipEuc2_norm]; exact hz.2.2.2⟩
    have hΞ_eq : F.extMap (euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 false (euc4ToEuc2Prod z).2)) = Ξ₀_fl z' := by
      dsimp only [Ξ₀_fl, z']; rw [euc4ToEuc2Prod_euc2ProdToEuc4, flipEuc2_involutive]; rfl
    change e_box (F.extMap (euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 false (euc4ToEuc2Prod z).2))) = z'
    rw [hΞ_eq]; exact heb_left z' hz'_in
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
    exact hL0_mat
  -- Step 4b: At `s = 1` (on `g`), pick `flip_b` AND prove `hflip_b_sign`!
  let ψ_g0 : Euc 2 → M := fun q => g.extMap (sphereReflectTo u_g (sphereS2HemispherePlus q), 0)
  have hψ_g0_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ ψ_g0 :=
    g.contMDiff_extMap.comp (((contDiff_sphereReflectTo u_g).comp contDiff_sphereS2HemispherePlus).prodMk contDiff_const).contMDiff
  have hψ_g0_0 : ψ_g0 0 = discCoreMap4D F x_end := by
    dsimp only [ψ_g0]
    have hnp : sphereS2HemispherePlus (0 : Euc 2) = northPoleS2.1 := by
      ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
    rw [hnp, sphereReflectTo_northPole u_g, g.extMap_eq u_g ⟨0, mem_closedBall_self zero_le_one⟩]; exact hgF_eq
  obtain ⟨σ_p, hσp_pm, hσp_eq⟩ := p1bStep2_spherePlus_sign_const orient u_g
  have hψF_tr : manifoldTransverseSign4D orient (discCoreMap4D F) ψ_g0 x_end 0 ≠ 0 := by
    rw [hσp_eq F g hgF_eq]; exact mul_ne_zero (by rcases hσp_pm with rfl | rfl <;> decide) hgF_transv
  have hgF_tr_raw : manifoldTransverseSign4D orient ψ_g0 (discCoreMap4D F ∘ Φ_fl) 0 (WithLp.toLp 2 ![1, 0]) ≠ 0 := by
    rw [manifoldTransverseSign4D_swap orient (by change discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0])) = ψ_g0 0; rw [hΦfl_1, hψ_g0_0]),
      manifoldTransverseSign4D_comp_diffeo_left orient (hΦfl_1 ▸ hF_diff_at x_end) (hΦfl_cd.differentiable (by simp) _)
        (det_ne_zero_of_bijective_euc2 (hΦfl_bij _)), hΦfl_1]
    intro h0; apply hψF_tr; rcases mul_eq_zero.mp h0 with h1 | h2
    · split_ifs at h1; all_goals norm_num at h1
    · exact h2
  have hg0_mem_eb : ψ_g0 0 ∈ e_box.source := by
    rw [hψ_g0_0, heb_src]; refine ⟨euc2ProdToEuc4 (WithLp.toLp 2 ![1, 0], 0), h1_in_box, ?_⟩
    dsimp only [Ξ₀_fl, discCoreMap4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hΦfl_1, flipEuc2_zero]
  have hg0_mem_ebr : ψ_g0 0 ∈ e_box_raw.source := by
    rw [hψ_g0_0, hebr_src]; refine ⟨euc2ProdToEuc4 (WithLp.toLp 2 ![1, 0], 0), h1_in_box, ?_⟩
    dsimp only [discCoreMap4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hΦfl_1, flipEuc2_zero]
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
    contMDiffAt_iff_contDiffAt.mp <| ((contMDiffOn_of_mem_maximalAtlas heb_max).contMDiffAt
      (e_box.open_source.mem_nhds hg0_mem_eb)).comp 0 hψ_g0_sm.contMDiffAt
  have hg0_ebr_cd : ContDiffAt ℝ ∞ (e_box_raw ∘ ψ_g0) 0 :=
    contMDiffAt_iff_contDiffAt.mp <| ((contMDiffOn_of_mem_maximalAtlas hebr_max).contMDiffAt
      (e_box_raw.open_source.mem_nhds hg0_mem_ebr)).comp 0 hψ_g0_sm.contMDiffAt
  have hL1_bij : Function.Bijective (fderiv ℝ (fun q : Euc 2 => (euc4ToEuc2Prod (e_box (ψ_g0 q))).2) 0) :=
    transverse_chart_normal_fderiv_bijective orient e_box heb_max
      (by rw [hψ_g0_0]; dsimp only [Function.comp_apply]; rw [hΦfl_1]) hg0_mem_eb hF_horiz_eb1 hg0_eb_cd
      hψ_g0_sm.continuous.continuousAt (hF_core_sm.continuous.comp hΦfl_cd.continuous).continuousAt hgF_tr_raw
  obtain ⟨flip_b, a₁, b₁, c₁, d₁, hdet₁, hL1_mat⟩ := exists_flip_pos_det_2d _ hL1_bij
  -- Exact orientation-sign identity for `flip_b`:
  have hflip_b_sign : (if flip_b then (-1 : ℤ) else 1) =
      manifoldTransverseSign4D orient (discCoreMap4D F) (discCoreMap4D D) x_start y_D *
        manifoldTransverseSign4D orient (discCoreMap4D F) ψ_g0 x_end 0 := by
    set L0_raw := fderiv ℝ (fun w : Euc 2 => (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D (y_D + w)))).2) 0
    set L1_raw := fderiv ℝ (fun q : Euc 2 => (euc4ToEuc2Prod (e_box_raw (ψ_g0 q))).2) 0
    have hL1_eb_eq : fderiv ℝ (fun q : Euc 2 => (euc4ToEuc2Prod (e_box (ψ_g0 q))).2) 0 =
        (flipEuc2CLE flip_F : Euc 2 →L[ℝ] Euc 2).comp L1_raw := by
      have hev : (fun q => (euc4ToEuc2Prod (e_box (ψ_g0 q))).2) =ᶠ[𝓝 0]
          (flipEuc2CLE flip_F : Euc 2 → Euc 2) ∘ (fun q => (euc4ToEuc2Prod (e_box_raw (ψ_g0 q))).2) := by
        filter_upwards [hψ_g0_sm.continuous.continuousAt.eventually (e_box_raw.open_source.mem_nhds hg0_mem_ebr)] with q hq
        change (euc4ToEuc2Prod (e_box (ψ_g0 q))).2 = flipEuc2 flip_F (euc4ToEuc2Prod (e_box_raw (ψ_g0 q))).2
        rw [heb_eq_raw _ hq, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hdiff : DifferentiableAt ℝ (fun q : Euc 2 => (euc4ToEuc2Prod (e_box_raw (ψ_g0 q))).2) 0 :=
        ((contDiff_snd.comp euc4ProdCLE.contDiff).contDiffAt.comp 0 hg0_ebr_cd).differentiableAt (by simp)
      rw [hev.fderiv_eq, fderiv_comp 0 (flipEuc2CLE flip_F).differentiableAt hdiff, (flipEuc2CLE flip_F).hasFDerivAt.fderiv]
    have hdet_mat : ∀ (L : Euc 2 →L[ℝ] Euc 2) (a b c d : ℝ),
        (∀ v, L v = WithLp.toLp 2 ![a * v 0 + b * v 1, c * v 0 + d * v 1]) →
        LinearMap.det L.toLinearMap = a * d - b * c := fun L a b c d hL => by
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
      have he0 : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0 : Euc 2) = WithLp.toLp 2 ![(1 : ℝ), 0] := by ext i; fin_cases i <;> simp
      have he1 : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 : Euc 2) = WithLp.toLp 2 ![(0 : ℝ), 1] := by ext i; fin_cases i <;> simp
      simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, he0, he1, hL,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add]
    have hdet_fl : ∀ fb : Bool, LinearMap.det (flipEuc2CLE fb : Euc 2 →L[ℝ] Euc 2).toLinearMap = if fb then -1 else 1 := fun fb => by
      rw [hdet_mat _ 1 0 0 (if fb then -1 else 1) (fun v => by cases fb <;> (ext i; fin_cases i <;> simp [flipEuc2CLE, flipEuc2]))]; ring
    have hpos0 : 0 < (if flip_F then (-1 : ℝ) else 1) * LinearMap.det L0_raw.toLinearMap := by
      have h1 := hdet_mat ((flipEuc2CLE flip_F : Euc 2 →L[ℝ] Euc 2).comp L0_raw) a₀ b₀ c₀ d₀ hL0_mat
      change LinearMap.det ((flipEuc2CLE flip_F : Euc 2 →L[ℝ] Euc 2).toLinearMap.comp L0_raw.toLinearMap) = _ at h1
      rw [LinearMap.det_comp, hdet_fl] at h1; linarith
    have hpos1 : 0 < (if flip_F then (-1 : ℝ) else 1) * LinearMap.det L1_raw.toLinearMap * (if flip_b then (-1 : ℝ) else 1) := by
      have h1 := hdet_mat (((flipEuc2CLE flip_F : Euc 2 →L[ℝ] Euc 2).comp L1_raw).comp (flipEuc2CLE flip_b : Euc 2 →L[ℝ] Euc 2)) a₁ b₁ c₁ d₁
        (fun v => by rw [← hL1_eb_eq]; exact hL1_mat v)
      change LinearMap.det (((flipEuc2CLE flip_F : Euc 2 →L[ℝ] Euc 2).toLinearMap.comp L1_raw.toLinearMap).comp
        (flipEuc2CLE flip_b : Euc 2 →L[ℝ] Euc 2).toLinearMap) = _ at h1
      rw [LinearMap.det_comp, LinearMap.det_comp, hdet_fl, hdet_fl] at h1; linarith
    have hebr_conn : IsPreconnected e_box_raw.source := by
      rw [hebr_src]
      have hcont : Continuous (fun z : Euc4 => F.extMap (euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 false (euc4ToEuc2Prod z).2))) :=
        F.contMDiff_extMap.continuous.comp (euc4ProdCLE.symm.continuous.comp
          ((hΦfl_cd.continuous.comp euc4FstCLM.continuous).prodMk ((flipEuc2_contDiff false).continuous.comp euc4SndCLM.continuous)))
      exact hU_box_conv.isPreconnected.image _ hcont.continuousOn
    have hcs_eq : orient.chartSign e_box_raw (discCoreMap4D F x_start) =
        orient.chartSign e_box_raw (discCoreMap4D F x_end) :=
      extSphere_chartSign_const_of_isPreconnected orient hebr_max hebr_conn subset_rfl
        (by rw [← hDF_eq]; simpa using hD0_mem_ebr) (by rw [← hψ_g0_0]; exact hg0_mem_ebr)
    have hcs_pm := orient.chartSign_eq_pm_one e_box_raw hebr_max (discCoreMap4D F x_start)
      (by rw [← hDF_eq]; simpa using hD0_mem_ebr)
    have hΦfl_same_sign : (0 < LinearMap.det (fderiv ℝ Φ_fl 0).toLinearMap ↔
        0 < LinearMap.det (fderiv ℝ Φ_fl (WithLp.toLp 2 ![1, 0])).toLinearMap) := by
      let gf : ℝ → ℝ := fun t => LinearMap.det (fderiv ℝ Φ_fl (t • WithLp.toLp 2 ![1, 0])).toLinearMap
      have hgf_cont : Continuous gf := by
        have hfd_cont : Continuous (fun t : ℝ => fderiv ℝ Φ_fl (t • WithLp.toLp 2 ![1, 0])) :=
          (hΦfl_cd.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)
        have hdet_eq : gf = fun t =>
            (fderiv ℝ Φ_fl (t • WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![1, 0]) 0) *
            (fderiv ℝ Φ_fl (t • WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![0, 1]) 1) -
            (fderiv ℝ Φ_fl (t • WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![0, 1]) 0) *
            (fderiv ℝ Φ_fl (t • WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![1, 0]) 1) := by
          funext t; dsimp only [gf]
          rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
          have he0 : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0 : Euc 2) = WithLp.toLp 2 ![(1 : ℝ), 0] := by ext i; fin_cases i <;> simp
          have he1 : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 : Euc 2) = WithLp.toLp 2 ![(0 : ℝ), 1] := by ext i; fin_cases i <;> simp
          simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, he0, he1,
            OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
        rw [hdet_eq]
        have hev : ∀ (v : Euc 2) (i : Fin 2), Continuous (fun t : ℝ => (fderiv ℝ Φ_fl (t • WithLp.toLp 2 ![1, 0]) v) i) := fun v i =>
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp ((ContinuousLinearMap.apply ℝ (Euc 2) v).continuous.comp hfd_cont)
        exact ((hev _ 0).mul (hev _ 1)).sub ((hev _ 0).mul (hev _ 1))
      have hgf_ne : ∀ t : ℝ, gf t ≠ 0 := fun t => det_ne_zero_of_bijective_euc2 (hΦfl_bij _)
      have hgf0 : gf 0 = LinearMap.det (fderiv ℝ Φ_fl 0).toLinearMap := by simp [gf]
      have hgf1 : gf 1 = LinearMap.det (fderiv ℝ Φ_fl (WithLp.toLp 2 ![1, 0])).toLinearMap := by simp [gf]
      rw [← hgf0, ← hgf1]
      constructor
      · intro h0; by_contra h1
        obtain ⟨t, _, ht⟩ := intermediate_value_Icc' zero_le_one hgf_cont.continuousOn ⟨(lt_of_le_of_ne (not_lt.mp h1) (hgf_ne 1)).le, h0.le⟩
        exact hgf_ne t ht
      · intro h1; by_contra h0
        obtain ⟨t, _, ht⟩ := intermediate_value_Icc zero_le_one hgf_cont.continuousOn ⟨(lt_of_le_of_ne (not_lt.mp h0) (hgf_ne 0)).le, h1.le⟩
        exact hgf_ne t ht
    have hs0_chart := manifoldTransverseSign4D_horiz_eq_det_snd orient hebr_max
      (hF_core_sm.comp hΦfl_cd.contMDiff).contMDiffAt
      (hD_core_sm.comp (contDiff_const.add contDiff_id).contMDiff).contMDiffAt
      (show (discCoreMap4D F ∘ Φ_fl) 0 = discCoreMap4D D (y_D + 0) by dsimp only [Function.comp_apply]; rw [hΦfl_0, add_zero]; exact hDF_eq.symm)
      (by dsimp only [Function.comp_apply]; rw [hΦfl_0, ← hDF_eq]; simpa using hD0_mem_ebr) hF_horiz_ebr0
    have hs1_chart := manifoldTransverseSign4D_horiz_eq_det_snd orient hebr_max
      (hF_core_sm.comp hΦfl_cd.contMDiff).contMDiffAt hψ_g0_sm.contMDiffAt
      (show (discCoreMap4D F ∘ Φ_fl) (WithLp.toLp 2 ![1, 0]) = ψ_g0 0 by dsimp only [Function.comp_apply]; rw [hΦfl_1]; exact hψ_g0_0.symm)
      (by dsimp only [Function.comp_apply]; rw [hΦfl_1, ← hψ_g0_0]; exact hg0_mem_ebr) hF_horiz_ebr1
    have hs0_lhs : manifoldTransverseSign4D orient (discCoreMap4D F ∘ Φ_fl) (fun w => discCoreMap4D D (y_D + w)) 0 0 =
        (if 0 < LinearMap.det (fderiv ℝ Φ_fl 0).toLinearMap then 1 else -1) *
          manifoldTransverseSign4D orient (discCoreMap4D F) (discCoreMap4D D) x_start y_D := by
      have hshift_fd : fderiv ℝ (fun w : Euc 2 => y_D + w) 0 = ContinuousLinearMap.id ℝ (Euc 2) :=
        ((hasFDerivAt_id (𝕜 := ℝ) (0 : Euc 2)).const_add y_D).fderiv
      have hshift_det : LinearMap.det (fderiv ℝ (fun w : Euc 2 => y_D + w) 0).toLinearMap = 1 := by rw [hshift_fd]; simp
      rw [manifoldTransverseSign4D_swap orient (α := fun w => discCoreMap4D D (y_D + w)) (β := discCoreMap4D F ∘ Φ_fl)
        (by dsimp only [Function.comp_apply]; rw [hΦfl_0, add_zero]; exact hDF_eq)]
      change manifoldTransverseSign4D orient (discCoreMap4D D ∘ fun w => y_D + w) (discCoreMap4D F ∘ Φ_fl) 0 0 = _
      rw [manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D D) (β := discCoreMap4D F ∘ Φ_fl)
        (h := fun w => y_D + w) (x := 0) (y := 0) (by rw [add_zero]; exact hD_diff_at y_D)
        ((differentiableAt_const y_D).fun_add differentiableAt_id) (by rw [hshift_det]; norm_num),
        hshift_det, add_zero, ite_eq_left zero_lt_one, one_mul,
        manifoldTransverseSign4D_swap orient (α := discCoreMap4D F ∘ Φ_fl) (β := discCoreMap4D D)
          (by dsimp only [Function.comp_apply]; rw [hΦfl_0]; exact hDF_eq.symm),
        manifoldTransverseSign4D_comp_diffeo_left orient (hΦfl_0 ▸ hF_diff_at x_start) (hΦfl_cd.differentiable (by simp) 0)
          (det_ne_zero_of_bijective_euc2 (hΦfl_bij 0)), hΦfl_0]
    have hs1_lhs : manifoldTransverseSign4D orient (discCoreMap4D F ∘ Φ_fl) ψ_g0 (WithLp.toLp 2 ![1, 0]) 0 =
        (if 0 < LinearMap.det (fderiv ℝ Φ_fl (WithLp.toLp 2 ![1, 0])).toLinearMap then 1 else -1) *
          manifoldTransverseSign4D orient (discCoreMap4D F) ψ_g0 x_end 0 := by
      rw [manifoldTransverseSign4D_comp_diffeo_left orient (hΦfl_1 ▸ hF_diff_at x_end) (hΦfl_cd.differentiable (by simp) _)
        (det_ne_zero_of_bijective_euc2 (hΦfl_bij _)), hΦfl_1]
    change manifoldTransverseSign4D orient (discCoreMap4D F ∘ Φ_fl) (fun w => discCoreMap4D D (y_D + w)) 0 0 = _ at hs0_chart
    rw [hs0_lhs] at hs0_chart; rw [hs1_lhs] at hs1_chart
    rw [show (discCoreMap4D F ∘ Φ_fl) 0 = discCoreMap4D F x_start by dsimp only [Function.comp_apply]; rw [hΦfl_0]] at hs0_chart
    rw [show (discCoreMap4D F ∘ Φ_fl) (WithLp.toLp 2 ![1, 0]) = discCoreMap4D F x_end by dsimp only [Function.comp_apply]; rw [hΦfl_1], ← hcs_eq] at hs1_chart
    have hd0_sgn : (if 0 < LinearMap.det L0_raw.toLinearMap then (1 : ℤ) else
        if LinearMap.det L0_raw.toLinearMap < 0 then -1 else 0) = if flip_F then -1 else 1 := by
      cases flip_F <;> simp only [ite_true, ite_false, Bool.false_eq_true, one_mul, neg_one_mul] at hpos0 ⊢ <;> split_ifs <;> linarith
    have hd1_sgn : (if 0 < LinearMap.det L1_raw.toLinearMap then (1 : ℤ) else
        if LinearMap.det L1_raw.toLinearMap < 0 then -1 else 0) = (if flip_F then -1 else 1) * (if flip_b then -1 else 1) := by
      cases flip_F <;> cases flip_b <;>
        simp only [ite_true, ite_false, Bool.false_eq_true, one_mul, mul_one, neg_one_mul, mul_neg_one] at hpos1 ⊢ <;> split_ifs <;> linarith
    dsimp only [Function.comp_apply, id_eq] at hs0_chart hs1_chart
    change _ = orient.chartSign e_box_raw (discCoreMap4D F x_start) *
      (if 0 < LinearMap.det L0_raw.toLinearMap then 1 else if LinearMap.det L0_raw.toLinearMap < 0 then -1 else 0) at hs0_chart
    change _ = orient.chartSign e_box_raw (discCoreMap4D F x_start) *
      (if 0 < LinearMap.det L1_raw.toLinearMap then 1 else if LinearMap.det L1_raw.toLinearMap < 0 then -1 else 0) at hs1_chart
    rw [hd0_sgn] at hs0_chart; rw [hd1_sgn] at hs1_chart
    have hsf_eq : (if 0 < LinearMap.det (fderiv ℝ Φ_fl (WithLp.toLp 2 ![1, 0])).toLinearMap then (1 : ℤ) else -1) =
        (if 0 < LinearMap.det (fderiv ℝ Φ_fl 0).toLinearMap then (1 : ℤ) else -1) := by
      by_cases hφ : 0 < LinearMap.det (fderiv ℝ Φ_fl 0).toLinearMap
      · simp [hφ, hΦfl_same_sign.mp hφ]
      · simp [hφ, mt hΦfl_same_sign.mpr hφ]
    rw [hsf_eq] at hs1_chart
    have hprod := congrArg₂ (· * ·) hs0_chart hs1_chart
    cases flip_F <;> cases flip_b <;> rcases hcs_pm with hcs | hcs <;>
      by_cases hφ : 0 < LinearMap.det (fderiv ℝ Φ_fl 0).toLinearMap <;>
      simp only [hcs, hφ, ite_true, ite_false, Bool.false_eq_true, one_mul, mul_one, neg_one_mul, mul_neg_one] at hprod ⊢ <;> linarith
  -- Step 5: Straighten both transverse slices `α₀, α₁`
  let α₁ : Euc 2 → Euc 2 × Euc 2 := fun q => euc4ToEuc2Prod (e_box (ψ_g0 (flipEuc2 flip_b q)))
  have hα₁_0 : α₁ 0 = (WithLp.toLp 2 ![1, 0], 0) := by
    dsimp only [α₁]; rw [flipEuc2_zero, hψ_g0_0]
    have h1eq : discCoreMap4D F x_end = Ξ₀_fl (euc2ProdToEuc4 (WithLp.toLp 2 ![1, 0], 0)) := by
      dsimp only [Ξ₀_fl, discCoreMap4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hΦfl_1, flipEuc2_zero]
    rw [h1eq, heb_left _ h1_in_box, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hDα₁ : ∀ v : Euc 2, fderiv ℝ (fun q => (α₁ q).2) 0 v = WithLp.toLp 2 ![a₁ * v 0 + b₁ * v 1, c₁ * v 0 + d₁ * v 1] := by
    have hdiff : DifferentiableAt ℝ (fun q : Euc 2 => (euc4ToEuc2Prod (e_box (ψ_g0 q))).2) 0 :=
      ((contDiff_snd.comp euc4ProdCLE.contDiff).contDiffAt.comp 0 hg0_eb_cd).differentiableAt (by simp)
    rw [show (fun q => (α₁ q).2) = (fun q => (euc4ToEuc2Prod (e_box (ψ_g0 q))).2) ∘ (flipEuc2CLE flip_b : Euc 2 → Euc 2) from rfl,
      fderiv_comp 0 (by simpa [flipEuc2CLE, flipEuc2_zero] using hdiff) (flipEuc2CLE flip_b).differentiableAt,
      (flipEuc2CLE flip_b).hasFDerivAt.fderiv]
    intro v; simpa [flipEuc2CLE, flipEuc2_zero] using hL1_mat v
  have hD0_mem_eb : discCoreMap4D D (y_D + 0) ∈ e_box.source := by
    rw [add_zero, hDF_eq, heb_src]; refine ⟨0, h0_in_box, ?_⟩
    have h0p : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by apply Prod.ext <;> (ext i; fin_cases i <;> rfl)
    dsimp only [Ξ₀_fl, discCoreMap4D]; rw [h0p, hΦfl_0, flipEuc2_zero]
  obtain ⟨r_α, hr_α_pos, hr_α_sub⟩ := Metric.mem_nhds_iff.mp <|
    ((e_box.open_source.preimage (hD_core_sm.continuous.comp (continuous_const.add continuous_id))).inter
      (e_box.open_source.preimage (hψ_g0_sm.continuous.comp (flipEuc2_contDiff flip_b).continuous))).mem_nhds
      ⟨hD0_mem_eb, by simpa [flipEuc2_zero] using hg0_mem_eb⟩
  have hα₀_cd : ContDiffOn ℝ ∞ α₀ (Metric.ball 0 r_α) :=
    euc4ProdCLE.contDiff.comp_contDiffOn <| contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_of_mem_maximalAtlas heb_max).comp (hD_core_sm.comp (contDiff_const.add contDiff_id).contMDiff).contMDiffOn (fun _ hw => (hr_α_sub hw).1)
  have hα₁_cd : ContDiffOn ℝ ∞ α₁ (Metric.ball 0 r_α) :=
    euc4ProdCLE.contDiff.comp_contDiffOn <| contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_of_mem_maximalAtlas heb_max).comp (hψ_g0_sm.comp (flipEuc2_contDiff flip_b).contMDiff).contMDiffOn (fun _ hq => (hr_α_sub hq).2)
  obtain ⟨P_b, hPb_cd, hPb_lin, hPb_zero, hPb_one, hPb_bij⟩ := extSphere_gl2PosPath_between hdet₀ hdet₁ hDα₀ hDα₁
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
  have hΞ_str_sm : ContMDiffOn (𝓘(ℝ, Euc 2 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ Ξ_str U_str :=
    (F.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp ((hΦfl_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
      ((flipEuc2_contDiff flip_F).comp (contDiff_snd.comp euc4ProdCLE.contDiff)))).contMDiff).comp_contMDiffOn
      (euc4ProdCLE.symm.contDiff.comp_contDiffOn hS_cd).contMDiffOn
  have hΞ_str_core (a : Euc 2) : Ξ_str (a, 0) = discCoreMap4D F (Φ_fl a) := by
    dsimp only [Ξ_str, Ξ₀_fl, discCoreMap4D]; rw [hS_core a, euc4ToEuc2Prod_euc2ProdToEuc4, flipEuc2_zero]
  have heb_symm' : ∀ z ∈ U_box_euc4, e_box.symm z = Ξ₀_fl z := heb_symm
  have hΞ_str_0 (b : Euc 2) (hb : ‖b‖ < r_α) : Ξ_str (0, b) = discCoreMap4D D (y_D + b) := by
    dsimp only [Ξ_str]; rw [hS_0 b]
    have hmem : discCoreMap4D D (y_D + b) ∈ e_box.source := (hr_α_sub (mem_ball_zero_iff.mpr hb)).1
    dsimp only [α₀]; rw [euc2ProdToEuc4_euc4ToEuc2Prod, ← heb_symm' _ (heb_tgt ▸ e_box.map_source hmem), e_box.left_inv hmem]
  have hΞ_str_1 (b : Euc 2) (hb : ‖b‖ < r_α) : Ξ_str (WithLp.toLp 2 ![1, 0], b) = ψ_g0 (flipEuc2 flip_b b) := by
    dsimp only [Ξ_str]; rw [hS_1 b]
    have hmem : ψ_g0 (flipEuc2 flip_b b) ∈ e_box.source := (hr_α_sub (mem_ball_zero_iff.mpr hb)).2
    dsimp only [α₁]; rw [euc2ProdToEuc4_euc4ToEuc2Prod, ← heb_symm' _ (heb_tgt ▸ e_box.map_source hmem), e_box.left_inv hmem]
  -- Step 6: Align `D` locally inside `R_D ≤ ρ_cap`
  let H_D : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun q => euc4ToEuc2Prod (e_D (Ξ_str (q.2, q.1 - y_D)))
  have hHD_open : IsOpen {q : Euc 2 × Euc 2 | (q.2, q.1 - y_D) ∈ U_str ∧ Ξ_str (q.2, q.1 - y_D) ∈ e_D.source} :=
    (hΞ_str_sm.continuousOn.comp (continuous_snd.prodMk (continuous_fst.sub continuous_const)).continuousOn (fun _ h => h)).isOpen_inter_preimage
      (hU_str_open.preimage (continuous_snd.prodMk (continuous_fst.sub continuous_const))) e_D.open_source
  have hHD_mem0 : (y_D, (0 : Euc 2)) ∈ {q : Euc 2 × Euc 2 | (q.2, q.1 - y_D) ∈ U_str ∧ Ξ_str (q.2, q.1 - y_D) ∈ e_D.source} :=
    ⟨⟨by change -δ_s / 2 < 0; linarith, by change (0 : ℝ) < 1 + δ_s / 2; linarith, by change |(0 : ℝ)| < r_t / 2; simpa, by rw [sub_self, norm_zero]; positivity⟩,
     by rw [sub_self, hΞ_str_core 0, hΦfl_0, ← hDF_eq, heD_src, heD_tgt]
        exact ⟨euc2ProdToEuc4 (y_D, 0), ⟨(y_D, 0), ⟨Metric.mem_ball_self hr_D_pos, Metric.mem_ball_self hr_D_pos⟩, rfl⟩, rfl⟩⟩
  obtain ⟨ε_HD, hε_HD_pos, hε_HD_sub⟩ := Metric.mem_nhds_iff.mp (hHD_open.mem_nhds hHD_mem0)
  set R_D : ℝ := min (min (r_D / 4) (ρ_str / 2)) (min (ε_HD / 4) ρ_cap)
  have hR_D_pos : 0 < R_D := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) hρ_cap)
  have hHD_ball_sub : Metric.ball y_D (2 * R_D) ×ˢ Metric.ball (0 : Euc 2) (2 * R_D) ⊆
      {q : Euc 2 × Euc 2 | (q.2, q.1 - y_D) ∈ U_str ∧ Ξ_str (q.2, q.1 - y_D) ∈ e_D.source} := fun q hq => by
    apply hε_HD_sub; rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have hRD_ε : R_D ≤ ε_HD / 4 := (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨by linarith [Metric.mem_ball.mp hq.1], by linarith [Metric.mem_ball.mp hq.2]⟩
  have hHD_cd : ContDiffOn ℝ ∞ H_D (Metric.ball y_D (2 * R_D) ×ˢ Metric.ball (0 : Euc 2) (2 * R_D)) :=
    euc4ProdCLE.contDiff.comp_contDiffOn <| contMDiffOn_iff_contDiffOn.mp <| (contMDiffOn_of_mem_maximalAtlas heD_max).comp
      (hΞ_str_sm.comp (contDiff_snd.prodMk (contDiff_fst.sub contDiff_const)).contMDiff.contMDiffOn (fun _ hq => (hHD_ball_sub hq).1))
      (fun _ hq => (hHD_ball_sub hq).2)
  have hHD_core : ∀ x ∈ Metric.ball y_D (2 * R_D), H_D (x, 0) = (x, 0) := fun x hx => by
    have h1 : ‖x - y_D‖ < 2 * R_D := by rwa [Metric.mem_ball, dist_eq_norm] at hx
    have hRD_rD : R_D ≤ r_D / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hRD_str : R_D ≤ ρ_str / 2 := (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [H_D]; rw [hΞ_str_0 (x - y_D) (by linarith), add_sub_cancel]
    dsimp only [discCoreMap4D]; rw [(heD_inv x 0 (by linarith) (by simpa using hr_D_pos)).2, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hHD_lin : ∀ v : Euc 2, fderiv ℝ (fun w : Euc 2 => (H_D (y_D, w)).2) 0 v = WithLp.toLp 2 ![a_D * v 0 + b_D * v 1, c_D * v 0 + d_D * v 1] := by
    have hEq_fn : (fun w : Euc 2 => (H_D (y_D, w)).2) =
        (fun w : Euc 2 => (euc4ToEuc2Prod (e_D (discCoreMap4D F (Φ_arc w)))).2) ∘ (flipEuc2CLE flip_t : Euc 2 → Euc 2) := by
      funext w; dsimp only [H_D, Function.comp_apply, flipEuc2CLE]; rw [sub_self, hΞ_str_core w]; rfl
    have hdiff : DifferentiableAt ℝ (fun w : Euc 2 => (euc4ToEuc2Prod (e_D (discCoreMap4D F (Φ_arc w)))).2) 0 :=
      ((contDiff_snd.comp euc4ProdCLE.contDiff).contDiffAt.comp 0 hFa_eD_cd).differentiableAt (by simp)
    rw [hEq_fn, fderiv_comp 0 (by simpa [flipEuc2CLE, flipEuc2_zero] using hdiff) (flipEuc2CLE flip_t).differentiableAt,
      (flipEuc2CLE flip_t).hasFDerivAt.fderiv]
    intro v; simpa [flipEuc2CLE, flipEuc2_zero] using hLD_mat v
  have hRD_open : Metric.ball y_D R_D ⊆ OpenD2 := by
    have hRD_rD : R_D ≤ r_D / 4 := (min_le_left _ _).trans (min_le_left _ _)
    exact (Metric.ball_subset_ball (by linarith)).trans h2rD_open
  obtain ⟨ρ_D, σ_D, hρD_pos, hρD_lt, hσD_pos, _, hσD_rw, halign_D_raw⟩ :=
    align_disc_framing_locally D hD_bij y_D hR_D_pos hR_D_pos hRD_open H_D hHD_cd hHD_core hdet_D hHD_lin
  -- Step 7: Align `g` locally around `u_g`
  obtain ⟨r_g, e_g, hr_g_pos, _, heg_max, heg_tgt, heg_src, heg_inv⟩ :=
    sphere_local_plus_chart_4d g hg_bij u_g flip_b
  let ψ_gb : Euc 2 → M := fun q => g.extMap (sphereReflectTo u_g (sphereS2HemispherePlus (flipEuc2 flip_b q)), 0)
  have hgF_tr_fl_b : manifoldTransverseSign4D orient (fun v : Euc 2 => discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + v))) ψ_gb 0 0 ≠ 0 := by
    have hψ_diff : DifferentiableAt ℝ (chartAt Euc4 (ψ_g0 0) ∘ ψ_g0) 0 := by
      let c := chartAt Euc4 (ψ_g0 0)
      exact (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source _ _))).comp 0 hψ_g0_sm.contMDiffAt)).differentiableAt (by simp)
    have h1 : manifoldTransverseSign4D orient ψ_gb (discCoreMap4D F ∘ Φ_fl) 0 (WithLp.toLp 2 ![1, 0]) ≠ 0 := by
      change manifoldTransverseSign4D orient (ψ_g0 ∘ (flipEuc2CLE flip_b : Euc 2 → Euc 2)) (discCoreMap4D F ∘ Φ_fl) 0 (WithLp.toLp 2 ![1, 0]) ≠ 0
      rw [manifoldTransverseSign4D_comp_diffeo_left orient (by simpa [flipEuc2CLE, flipEuc2_zero] using hψ_diff)
        (flipEuc2CLE flip_b).differentiableAt (by rw [(flipEuc2CLE flip_b).hasFDerivAt.fderiv]; exact det_ne_zero_of_bijective_euc2 (flipEuc2CLE flip_b).bijective)]
      intro h0; apply hgF_tr_raw; rcases mul_eq_zero.mp h0 with h1' | h2'
      · split_ifs at h1'; all_goals norm_num at h1'
      · simpa [flipEuc2CLE, flipEuc2_zero] using h2'
    have h2 : manifoldTransverseSign4D orient (discCoreMap4D F ∘ Φ_fl) ψ_gb (WithLp.toLp 2 ![1, 0]) 0 ≠ 0 := by
      rw [manifoldTransverseSign4D_swap orient (by dsimp only [ψ_gb, Function.comp_apply]; rw [flipEuc2_zero, hΦfl_1]; exact hψ_g0_0)]; exact h1
    have hFfl_diff : DifferentiableAt ℝ (chartAt Euc4 ((discCoreMap4D F ∘ Φ_fl) (WithLp.toLp 2 ![1, 0])) ∘ (discCoreMap4D F ∘ Φ_fl)) (WithLp.toLp 2 ![1, 0]) := by
      let c := chartAt Euc4 ((discCoreMap4D F ∘ Φ_fl) (WithLp.toLp 2 ![1, 0]))
      exact (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source _ _))).comp (WithLp.toLp 2 ![1, 0]) (hF_core_sm.comp hΦfl_cd.contMDiff).contMDiffAt)).differentiableAt (by simp)
    have hsh_fd : fderiv ℝ (fun v : Euc 2 => (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) + v) 0 = ContinuousLinearMap.id ℝ (Euc 2) :=
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : Euc 2)).const_add _).fderiv
    change manifoldTransverseSign4D orient ((discCoreMap4D F ∘ Φ_fl) ∘ fun v => (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) + v) ψ_gb 0 0 ≠ 0
    rw [manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D F ∘ Φ_fl) (β := ψ_gb)
      (h := fun v => (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) + v) (x := 0) (y := 0) (by rw [add_zero]; exact hFfl_diff)
      ((differentiableAt_const _).fun_add differentiableAt_id) (by rw [hsh_fd]; simp)]
    intro h0; apply h2; rcases mul_eq_zero.mp h0 with h1' | h2'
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
    contMDiffAt_iff_contDiffAt.mp <| ((contMDiffOn_of_mem_maximalAtlas heg_max).contMDiffAt
      (e_g.open_source.mem_nhds hF1_mem_eg)).comp 0 ((hF_core_sm.comp hΦfl_cd.contMDiff).comp (contDiff_const.add contDiff_id).contMDiff).contMDiffAt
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
    rw [show f_g = fun p => (WithLp.toLp 2 ![1, 0] + flipEuc2 flip_g p.2, p.1) from funext fun p => by dsimp only [f_g]; rw [h1_plus_fl]]
    exact (contDiff_const.add ((flipEuc2_contDiff flip_g).comp contDiff_snd)).prodMk contDiff_fst
  let H_g : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun p => euc4ToEuc2Prod (e_g (Ξ_str (f_g p)))
  have hHg_open : IsOpen {p : Euc 2 × Euc 2 | f_g p ∈ U_str ∧ Ξ_str (f_g p) ∈ e_g.source} :=
    (hΞ_str_sm.continuousOn.comp hfg_cd.continuous.continuousOn (fun _ h => h)).isOpen_inter_preimage (hU_str_open.preimage hfg_cd.continuous) e_g.open_source
  have hHg_mem0 : ((0 : Euc 2), (0 : Euc 2)) ∈ {p : Euc 2 × Euc 2 | f_g p ∈ U_str ∧ Ξ_str (f_g p) ∈ e_g.source} := by
    have h10 : f_g (0, 0) = (WithLp.toLp 2 ![1, 0], 0) := Prod.ext (by ext i; fin_cases i <;> simp [f_g]) rfl
    show f_g (0, 0) ∈ U_str ∧ Ξ_str (f_g (0, 0)) ∈ e_g.source; rw [h10]
    exact ⟨⟨by change -δ_s / 2 < 1; linarith, by change (1 : ℝ) < 1 + δ_s / 2; linarith, by change |(0 : ℝ)| < r_t / 2; simpa, by rw [norm_zero]; positivity⟩,
      by rw [hΞ_str_core]; simpa [add_zero] using hF1_mem_eg⟩
  obtain ⟨ε_Hg, hε_Hg_pos, hε_Hg_sub⟩ := Metric.mem_nhds_iff.mp (hHg_open.mem_nhds hHg_mem0)
  set R_g : ℝ := min (min (r_g / 4) (ρ_str / 2)) (min (1 / 4) (ε_Hg / 4))
  have hR_g_pos : 0 < R_g := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by norm_num) (by positivity))
  have hHg_ball_sub : Metric.ball (0 : Euc 2) (2 * R_g) ×ˢ Metric.ball (0 : Euc 2) (2 * R_g) ⊆
      {p : Euc 2 × Euc 2 | f_g p ∈ U_str ∧ Ξ_str (f_g p) ∈ e_g.source} := fun p hp => by
    apply hε_Hg_sub; rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have hR_ε : R_g ≤ ε_Hg / 4 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [Metric.mem_ball.mp hp.1], by linarith [Metric.mem_ball.mp hp.2]⟩
  have hHg_cd : ContDiffOn ℝ ∞ H_g (Metric.ball (0 : Euc 2) (2 * R_g) ×ˢ Metric.ball (0 : Euc 2) (2 * R_g)) :=
    euc4ProdCLE.contDiff.comp_contDiffOn <| contMDiffOn_iff_contDiffOn.mp <| (contMDiffOn_of_mem_maximalAtlas heg_max).comp
      (hΞ_str_sm.comp hfg_cd.contMDiff.contMDiffOn (fun _ hp => (hHg_ball_sub hp).1)) (fun _ hp => (hHg_ball_sub hp).2)
  have hHg_core : ∀ q ∈ Metric.ball (0 : Euc 2) (2 * R_g), H_g (q, 0) = (q, 0) := fun q hq => by
    have h1 : ‖q‖ < 2 * R_g := mem_ball_zero_iff.mp hq
    have hRg_str : R_g ≤ ρ_str / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hRg_rg : R_g ≤ r_g / 4 := (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [H_g, f_g]
    have h10 : (WithLp.toLp 2 ![1 + (0 : Euc 2) 0, ε_g * (0 : Euc 2) 1] : Euc 2) = WithLp.toLp 2 ![1, 0] := by ext i; fin_cases i <;> simp
    rw [h10, hΞ_str_1 q (by linarith)]
    simpa [ψ_g0, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg euc4ToEuc2Prod (heg_inv q 0 (by linarith) (by simpa using hr_g_pos)).2
  have hHg_lin : ∀ v : Euc 2, fderiv ℝ (fun w : Euc 2 => (H_g (0, w)).2) 0 v = WithLp.toLp 2 ![a_g * v 0 + b_g * v 1, c_g * v 0 + d_g * v 1] := by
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
  obtain ⟨ρ_g, σ_g, hρg_pos, hρg_lt, hσg_pos, _, hσg_rw, halign_g_raw⟩ :=
    align_sphere_framing_locally g hg_bij u_g flip_b hR_g_pos ((min_le_right _ _).trans (min_le_left _ _)) hR_g_pos H_g hHg_cd hHg_core hdet_g hHg_lin
  -- Wrap `halign_D` and `halign_g` cleanly so `e_D` and `e_g` never leak into `P1BStep2SignedPipeSetup`!
  refine ⟨⟨δ_s, r_t, δ_s_raw, r_t_raw, hδ_s, hr_t, rfl, rfl, flip_t, flip_F, flip_b, ε_g, hε_g,
    Φ_fl, Φ_fl_inv, hΦfl_cd, hΦfl_inv_cd, hΦfl_linv, hΦfl_rinv, hΦfl_bij, hΦfl_0, hΦfl_1, hΦfl_rect_raw,
    r_v0_raw, r_v0, hr_v0_raw_pos, hr_v0_pos, hr_v0_lt1, min_le_left _ _, hr_v0_outer_inj,
    e_box, fun z h1 h2 h3 h4 => heb_left z ⟨h1, h2, h3, h4⟩,
    ρ_str, c_low, C_high, r_α, hρ_str_pos, h2ρ_str_α, hc_low_pos, hc_le_C,
    S_str, hS_cd, fun q h1 h2 h3 h4 => hS_in_box q ⟨h1, h2, h3, h4⟩, hS_inj,
    fun q h1 h2 h3 h4 => hS_bij q ⟨h1, h2, h3, h4⟩, fun q h1 h2 h3 h4 => hS_ann q ⟨h1, h2, h3, h4⟩,
    fun b hb => by simpa [Ξ_str, Ξ₀_fl, euc4ToEuc2Prod_euc2ProdToEuc4] using hΞ_str_0 b hb,
    fun b hb => by simpa [Ξ_str, Ξ₀_fl, euc4ToEuc2Prod_euc2ProdToEuc4] using hΞ_str_1 b hb,
    r_D, R_D, ρ_D, σ_D, hr_D_pos, h2rD_open, hR_D_pos, (min_le_right _ _).trans (min_le_right _ _),
    hρD_pos, by linarith, hσD_pos, fun η hη_pos hη_le => ?_, ρ_g, σ_g, hρg_pos, hσg_pos, fun η hη_pos hη_le => ?_, hflip_b_sign⟩⟩
  · obtain ⟨D_al, hc, hb, ho, hi, hr, hint⟩ := halign_D_raw η hη_pos hη_le
    refine ⟨D_al, hc, hb, ho, fun x w hx hw => ?_, hr, hint⟩
    rw [hi x w hx hw]
    have hxw_in : (x, η • w) ∈ Metric.ball y_D (2 * R_D) ×ˢ Metric.ball (0 : Euc 2) (2 * R_D) :=
      ⟨by rw [Metric.mem_ball, dist_eq_norm]; linarith,
       by rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hη_pos.le]; nlinarith [norm_nonneg w]⟩
    have hsrc := (hHD_ball_sub hxw_in).2
    have htgt := e_D.map_source hsrc; rw [heD_tgt] at htgt
    rcases htgt with ⟨⟨x', w'⟩, ⟨hx', hw'⟩, hEq⟩
    dsimp only [H_D]; rw [← hEq, euc4ToEuc2Prod_euc2ProdToEuc4,
      ← (heD_inv x' w' (by rwa [Metric.mem_ball, dist_eq_norm] at hx') (mem_ball_zero_iff.mp hw')).1, hEq, e_D.left_inv hsrc]
    dsimp only [Ξ_str, Ξ₀_fl]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  · obtain ⟨g_al, hc, hb, hi, hr⟩ := halign_g_raw η hη_pos hη_le
    refine ⟨g_al, hc, hb, fun q w' hq hw' => ?_, hr⟩
    rw [hi q w' hq hw']
    have hqw_in : (q, η • w') ∈ Metric.ball (0 : Euc 2) (2 * R_g) ×ˢ Metric.ball (0 : Euc 2) (2 * R_g) :=
      ⟨by rw [mem_ball_zero_iff]; linarith,
       by rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hη_pos.le]; nlinarith [norm_nonneg w']⟩
    have hsrc := (hHg_ball_sub hqw_in).2
    have htgt := e_g.map_source hsrc; rw [heg_tgt] at htgt
    rcases htgt with ⟨⟨q', v'⟩, ⟨hq', hv'⟩, hEq⟩
    dsimp only [H_g, f_g]; rw [← hEq, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hinv' : g.extMap (sphereReflectTo u_g (sphereS2HemispherePlus (flipEuc2 flip_b q')), v') =
        e_g.symm (euc2ProdToEuc4 (q', v')) := by
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using (heg_inv q' v' (mem_ball_zero_iff.mp hq') (mem_ball_zero_iff.mp hv')).1.symm
    rw [hinv', hEq, e_g.left_inv hsrc]
    have hEq2 : (WithLp.toLp 2 ![1 + (η • w') 0, ε_g * (η • w') 1] : Euc 2) = WithLp.toLp 2 ![1 + η * w' 0, ε_g * η * w' 1] := by
      ext i; fin_cases i <;> simp [mul_assoc]
    dsimp only [Ξ_str, Ξ₀_fl, f_g]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hEq2]
end SignedPipeSetup
end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.p1bStep2_spherePlus_sign_const
#print axioms Poincare4DModern.Core.p1bStep2_build_signedPipeSetup
