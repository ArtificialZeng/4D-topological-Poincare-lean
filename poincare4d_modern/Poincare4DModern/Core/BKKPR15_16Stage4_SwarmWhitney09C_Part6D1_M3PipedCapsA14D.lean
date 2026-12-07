import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalA1_02_M3BridgeA14D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5Seal_03B2b_BodyDiscCore4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3_04A_FillUpgrade4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3_04B2a_ConfinedPipeStep4D

/-!
# AGY #20 v5 — Frontier #2 Final M3 Part 1: Amendment-A1 Voronoi Arc Plan, Confined Piping & Whitney Clearance (`Part6D1_M3PipedCapsA14D`)

Builds the complete Amendment-A1 M3.1 + M3.2 geometric piping engine on `m2 : SwarmV5FinalM2_A1 fb pre`:
1. Inner-cap orientation-sign factor (`swarmW09C_inner_cap_transverseSign_factor_at`) and general-scale
   stereographic inverse/seam-proximity bounds (`swarmW09CInnerCapInv`, `_seam_dist_lt_gen`).
2. Sub-disc-confined single clean pipe step (`swarmW09C_confined_pipe_step`): thins `D` inside
   `ball y_D r_loc` (`r_loc < r_loc_max`), restricts to `D_loc` on `closedBall y_D r_1`, runs
   `swarmW12_exists_clean_pipeData_along_arc` inside `r_tube_max` with seam bound `4 / (c_in * ρ₀) < δ_ρ`,
   and glues back keeping all modified framing inside `(D.framing '' {q | ‖q.1 - y_D‖ < r_loc}) ∪
   pipeImg ∪ Set.range g.framing`.
3. Global Voronoi-separated arc & constant-pushoff plan (`SwarmW09CM3GlobalArcPlanA1` +
   `swarmW09C_exists_global_arc_plan_A1`) for arbitrary positive `ε_tol, δ_pole : κ → ℝ`, reusing
   `swarmV5Seal_exists_body_embeddedDisc_core` and `swarmV5Seal_voronoi_open_sep`.
4. Per-cap segment-dodging confined piping + central normal-fiber thinning (`SwarmW09CM3PipedCapsA1`
   + `swarmW09C_exists_piped_caps_A1`) delivering full `D_cap_inner_sub`, `whitney_clear`,
   `seam_small`, and exact 3-zone core & `discCoreMap4D` descriptions.

All declarations depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Inner-Cap Orientation Sign, General-Scale Inverse & Confined Clean Pipe Step -/

section ConfinedPipingA1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
lemma swarmW09C_transverse_precomp_left
    (orient : SmoothOrientation4D M) {α β : Euc 2 → M}
    (hα_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α)
    (ψ : Euc 2 ≃ₜ Euc 2) (hψ_cd : ContDiff ℝ ∞ ψ) (hψinv_cd : ContDiff ℝ ∞ ψ.symm)
    (x y : Euc 2) (hEq : α (ψ x) = β y)
    (htr : IsManifoldTransverseAt 4 α β (ψ x) y) :
    manifoldTransverseSign4D orient (α ∘ ψ) β x y ≠ 0 := by
  have hsgn : manifoldTransverseSign4D orient α β (ψ x) y ≠ 0 :=
    (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mpr htr
  have hψ_diff : DifferentiableAt ℝ ψ x := hψ_cd.differentiable (by simp) x
  have hψinv_diff : DifferentiableAt ℝ ψ.symm (ψ x) := hψinv_cd.differentiable (by simp) (ψ x)
  have hL : (fderiv ℝ ψ.symm (ψ x)).comp (fderiv ℝ ψ x) = ContinuousLinearMap.id ℝ (Euc 2) := by
    have h := (hψinv_diff.hasFDerivAt.comp x hψ_diff.hasFDerivAt).fderiv
    have hid : ψ.symm ∘ ψ = id := funext ψ.left_inv
    rw [hid, fderiv_id] at h; exact h.symm
  have hinj : Function.Injective (fderiv ℝ ψ x) := fun u v huv => by
    have := congrArg (fderiv ℝ ψ.symm (ψ x)) huv
    simpa only [← ContinuousLinearMap.comp_apply, hL, ContinuousLinearMap.id_apply] using this
  have hbij : Function.Bijective (fderiv ℝ ψ x) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hdet_ne : LinearMap.det (fderiv ℝ ψ x).toLinearMap ≠ 0 :=
    det_ne_zero_of_bijective_euc2 hbij
  have hα_diff : DifferentiableAt ℝ (chartAt Euc4 (α (ψ x)) ∘ α) (ψ x) := by
    have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (α (ψ x))) (α (ψ x)) :=
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        ((chartAt Euc4 (α (ψ x))).open_source.mem_nhds (mem_chart_source _ _))
    exact (contMDiffAt_iff_contDiffAt.mp (hch.comp _ hα_sm.contMDiffAt)).differentiableAt (by simp)
  rw [manifoldTransverseSign4D_comp_diffeo_left orient hα_diff hψ_diff hdet_ne]
  exact mul_ne_zero (by split_ifs <;> decide) hsgn

omit [SecondCountableTopology M] in
/-- Translated constant orientation-sign factor for an inner dual-sphere cap parametrization
centered at `y_D : Euc 2` with general scale `c > 0`. -/
theorem swarmW09C_inner_cap_transverseSign_factor_at
    (orient : SmoothOrientation4D M) (u₀ : SphereS2) (flip_b : Bool) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ∀ (G : CInfFramedSphere M K) (v y_D : Euc 2) {c : ℝ}, 0 < c →
        ∀ (fMap β : Euc 2 → M) (x y : Euc 2),
        (∀ᶠ z in 𝓝 x, fMap z =
          G.extMap ((swarmW12SphereFlipHomeo u₀ flip_b
            (swarmW10StereoAtInv u₀ (c • (z - y_D)))).1, v)) →
        let p : SphereS2 :=
          swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • (x - y_D)))
        manifoldTransverseSign4D orient fMap β x y =
          σ * manifoldTransverseSign4D orient
            (fun u : Euc 2 => G.extMap (sphereLocalParam4D p u, v)) β
            (sphereLocalCoord4D p) y := by
  obtain ⟨σ, hσ, hspec⟩ := swarmW12_inner_cap_transverseSign_factor (M := M) (K := K) orient u₀ flip_b
  refine ⟨σ, hσ, fun G v y_D c hc fMap β x y hev => ?_⟩
  let f₀ : Euc 2 → M := fun w => fMap (w + y_D)
  let tr : Euc 2 → Euc 2 := fun z => z - y_D
  have hcomp : fMap = f₀ ∘ tr := by funext z; simp [f₀, tr]
  have hev₀ : ∀ᶠ w in 𝓝 (x - y_D), f₀ w =
      G.extMap ((swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • w))).1, v) := by
    have hcont : ContinuousAt (fun w : Euc 2 => w + y_D) (x - y_D) :=
      (continuous_id.add continuous_const).continuousAt
    have h1 : ∀ᶠ w in 𝓝 (x - y_D), fMap (w + y_D) =
        G.extMap ((swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • ((w + y_D) - y_D)))).1, v) :=
      hcont.tendsto.eventually (by rwa [sub_add_cancel])
    filter_upwards [h1] with w hw
    simpa [f₀, add_sub_cancel_right] using hw
  let rhs : Euc 2 → M := fun w =>
    G.extMap ((swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • w))).1, v)
  have hrhs_cd : ContDiff ℝ ∞ (fun w : Euc 2 =>
      (swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • w))).1) := by
    have heq : (fun w : Euc 2 =>
        (swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • w))).1) =
        fun w : Euc 2 => sphereReflectTo u₀ (sphereS2HemisphereMinus (flipEuc2 flip_b (c • w))) := by
      funext w; rw [swarmW12_sphereFlipHomeo_stereoAtInv]; rfl
    rw [heq]
    exact (contDiff_sphereReflectTo u₀).comp
      (contDiff_sphereS2HemisphereMinus.comp ((flipEuc2_contDiff flip_b).comp
        (contDiff_id.const_smul c)))
  have hrhs_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ rhs :=
    G.contMDiff_extMap.comp (hrhs_cd.prodMk contDiff_const).contMDiff
  have hf₀_diff : DifferentiableAt ℝ (chartAt Euc4 (f₀ (x - y_D)) ∘ f₀) (x - y_D) := by
    have heq_pt : f₀ (x - y_D) = rhs (x - y_D) := hev₀.self_of_nhds
    let ch := chartAt Euc4 (rhs (x - y_D))
    have hch_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (ch ∘ rhs) (x - y_D) :=
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (ch.open_source.mem_nhds (mem_chart_source _ _))).comp (x - y_D) hrhs_sm.contMDiffAt
    have hev_eq : (ch ∘ f₀) =ᶠ[𝓝 (x - y_D)] (ch ∘ rhs) := by
      filter_upwards [hev₀] with w hw; exact congrArg ch hw
    rw [heq_pt]
    exact ((contMDiffAt_iff_contDiffAt.mp hch_sm).differentiableAt (by simp)).congr_of_eventuallyEq hev_eq
  have htr_hfd : HasFDerivAt tr (ContinuousLinearMap.id ℝ (Euc 2)) x := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const (𝕜 := ℝ) y_D x)
    rwa [sub_zero] at h
  have hdet : LinearMap.det (fderiv ℝ tr x).toLinearMap = 1 := by rw [htr_hfd.fderiv]; simp
  have hcomp_sign := manifoldTransverseSign4D_comp_diffeo_left orient (α := f₀) (h := tr) (β := β)
    (x := x) (y := y) hf₀_diff htr_hfd.differentiableAt (by rw [hdet]; norm_num)
  rw [hcomp, hcomp_sign]
  simp only [hdet, zero_lt_one, ↓reduceIte, one_mul, tr]
  exact hspec G v hc f₀ β (x - y_D) y hev₀

/-- General-scale inverse of `v ↦ swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • v))`. -/
def swarmW09CInnerCapInv (u₀ : SphereS2) (flip_b : Bool) (c : ℝ) (y : SphereS2) : Euc 2 :=
  c⁻¹ • flipEuc2 flip_b (swarmW10StereoAt u₀ y)

lemma swarmW09C_innerCap_right_inv_gen (u₀ : SphereS2) (flip_b : Bool) {c : ℝ} (hc : 0 < c)
    {y : SphereS2} (hy : y ≠ u₀) :
    swarmW12SphereFlipHomeo u₀ flip_b
      (swarmW10StereoAtInv u₀ (c • swarmW09CInnerCapInv u₀ flip_b c y)) = y := by
  rw [swarmW12_sphereFlipHomeo_stereoAtInv]
  dsimp only [swarmW09CInnerCapInv]
  rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul, flipEuc2_involutive]
  exact swarmW10_stereoAt_right_inv u₀ hy

lemma swarmW09C_innerCap_left_inv_gen (u₀ : SphereS2) (flip_b : Bool) {c : ℝ} (hc : 0 < c)
    (v : Euc 2) :
    swarmW09CInnerCapInv u₀ flip_b c
      (swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • v))) = v := by
  rw [swarmW12_sphereFlipHomeo_stereoAtInv]
  dsimp only [swarmW09CInnerCapInv]
  rw [swarmW10_stereoAt_left_inv, flipEuc2_involutive, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

lemma swarmW09C_innerCapInv_norm_lt_gen {u₀ : SphereS2} {flip_b : Bool} {c ρ₀ δ_pole : ℝ}
    (hc : 0 < c) (hρ₀ : 0 < ρ₀) (hδ : 0 < δ_pole) (hsmall : 4 / (c * ρ₀) < δ_pole)
    {y : SphereS2} (hy : δ_pole ≤ dist y u₀) :
    ‖swarmW09CInnerCapInv u₀ flip_b c y‖ < 1 / 2 * ρ₀ := by
  dsimp only [swarmW09CInnerCapInv]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), flipEuc2_norm]
  have hst : ‖swarmW10StereoAt u₀ y‖ ≤ 2 / δ_pole := swarmW12_stereoAt_norm_le_of_dist_ge hδ hy
  have hlt : 2 / δ_pole < c * (1 / 2 * ρ₀) := by
    rw [div_lt_iff₀ hδ]
    have h4 : 4 < δ_pole * (c * ρ₀) := (div_lt_iff₀ (mul_pos hc hρ₀)).mp hsmall
    linarith
  calc c⁻¹ * ‖swarmW10StereoAt u₀ y‖
      ≤ c⁻¹ * (2 / δ_pole) := mul_le_mul_of_nonneg_left hst (inv_nonneg.mpr hc.le)
    _ < c⁻¹ * (c * (1 / 2 * ρ₀)) := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hc)
    _ = 1 / 2 * ρ₀ := by field_simp [hc.ne']

lemma swarmW09C_innerCap_seam_dist_lt_gen {u₀ : SphereS2} {flip_b : Bool} {c ρ₀ δ_pole : ℝ}
    (hc : 0 < c) (hρ₀ : 0 < ρ₀) (hδ : 0 < δ_pole) (hsmall : 4 / (c * ρ₀) < δ_pole)
    {v : Euc 2} (hv : ‖v‖ = 1 / 2 * ρ₀) :
    dist (swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • v))) u₀ < δ_pole := by
  by_contra hge; push Not at hge
  have hlt := swarmW09C_innerCapInv_norm_lt_gen (flip_b := flip_b) hc hρ₀ hδ hsmall hge
  rw [swarmW09C_innerCap_left_inv_gen u₀ flip_b hc v, hv] at hlt
  exact lt_irrefl _ hlt

end ConfinedPipingA1

/-! ## Section 2: Global Voronoi-Separated Arc & Pushoff Plan on `SwarmV5FinalM2_A1` -/

section GlobalArcPlanA1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-- The finite set of all transverse intersections between meridian caps `U_{k,b}` and `m2.W' l`. -/
def swarmW09CM3HitsOnW'A1
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l : fb.B.S3.S.κ) :
    Set ((fb.B.S3.S.κ × Bool) × (ClosedD2 × ClosedD2)) :=
  {h | swarmV5FinalUCore fb h.1.1 h.1.2 h.2.1 = (m2.W' l).core h.2.2}

/-- The finite set of all transverse hits on a fixed meridian cap `(k, b)`. -/
def swarmW09CM3HitsOnUA1
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (k : fb.B.S3.S.κ) (b : Bool) :
    Set (fb.B.S3.S.κ × (ClosedD2 × ClosedD2)) :=
  {h | swarmV5FinalUCore fb k b h.2.1 = (m2.W' h.1).core h.2.2}

abbrev swarmW09CM3HitUToW'A1
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {k : fb.B.S3.S.κ} {b : Bool}
    (h : swarmW09CM3HitsOnUA1 m2 k b) : swarmW09CM3HitsOnW'A1 m2 h.1.1 :=
  ⟨((k, b), h.1.2), h.2⟩

private lemma p6d1_bW_subset_collar
    (fb : SwarmV5FinalBase η_fill P A) (l : fb.B.S3.S.κ) :
    Set.range (fb.B.S3.S.b_W l).map ⊆ Set.range (fb.B.S3.S.outerCollar l).collarMap := by
  rintro _ ⟨q, rfl⟩
  have hq1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  have hnh : ‖(1 / 2 : ℝ) • (q.1.1 : Euc 2)‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hq1, mul_one]
  let p : outerCollarAnnulus :=
    ⟨(⟨(1 / 2 : ℝ) • (q.1.1 : Euc 2), mem_closedBall_zero_iff.mpr (by linarith)⟩, q.1.2),
      show (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • (q.1.1 : Euc 2)‖ by linarith⟩
  refine ⟨p, ?_⟩
  rw [fb.B.S3.inner_match l p (by change ‖(1 / 2 : ℝ) • (q.1.1 : Euc 2)‖ ≤ 1 / 2; linarith)]
  have hprep : preparedInnerHandle p (by change ‖(1 / 2 : ℝ) • (q.1.1 : Euc 2)‖ ≤ 1 / 2; linarith) = q.1 := by
    apply Prod.ext
    · apply Subtype.ext; change (2 : ℝ) • ((1 / 2 : ℝ) • (q.1.1 : Euc 2)) = q.1.1
      rw [smul_smul]; norm_num
    · rfl
  rw [hprep]
  exact (fb.B.S3.S.whitney l).agrees_boundary q

/-- Lift `(m2.sym l).sphere` from obstacle `K` to `stage3WhitneyObstacle P fb.B.S3.S.F'`. -/
def swarmW09CM3SymObsA1
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l : fb.B.S3.S.κ) :
    CInfFramedSphere M (stage3WhitneyObstacle P fb.B.S3.S.F') :=
  { (m2.sym l).sphere with disjoint_K := swarmV5FinalM3_A1_sym_avoid_obs m2 l }

/-- **Global Voronoi-Separated Arc & Constant-Pushoff Plan** on `SwarmV5FinalM2_A1`. -/
structure SwarmW09CM3GlobalArcPlanA1
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre)
    (ε_tol δ_pole : fb.B.S3.S.κ → ℝ) where
  vOff : ∀ l, swarmW09CM3HitsOnW'A1 m2 l → ClosedD2
  vOff_ne_zero : ∀ l h, (vOff l h).1 ≠ 0
  vOff_lt : ∀ l h, ‖(vOff l h).1‖ < min (ε_tol l) (1 / 4)
  vOff_inj : ∀ l, Function.Injective (vOff l)
  ρPush : ∀ l, swarmW09CM3HitsOnW'A1 m2 l → ℝ
  ρPush_pos : ∀ l h, 0 < ρPush l h
  ρPush_sum : ∀ l h, ‖(vOff l h).1‖ + ρPush l h ≤ 1
  xe : ∀ l, swarmW09CM3HitsOnW'A1 m2 l → ClosedD2
  u_g : ∀ l, swarmW09CM3HitsOnW'A1 m2 l → SphereS2
  gHit_eq : ∀ l h, (m2.W' l).core (xe l h) =
    (m2.sym l).sphere.parallelPushoff (vOff l h) (u_g l h)
  u_g_close : ∀ l h, dist (u_g l h) symHitPole < δ_pole l
  gHit_transv : ∀ l h, manifoldTransverseSign4D P.orient (discCoreMap4D (m2.W' l))
    (fun u : Euc 2 => (m2.sym l).sphere.extMap (sphereLocalParam4D (u_g l h) u, (vOff l h).1))
    (xe l h).1 (sphereLocalCoord4D (u_g l h)) ≠ 0
  gHit_uniq : ∀ l h (x : ClosedD2) (u : SphereS2),
    (m2.W' l).core x = (m2.sym l).sphere.parallelPushoff (vOff l h) u →
    x = xe l h ∧ u = u_g l h
  Φ : ∀ l, swarmW09CM3HitsOnW'A1 m2 l → (Euc 2 ≃ₜ Euc 2)
  Φ_cd : ∀ l h, ContDiff ℝ ∞ (Φ l h) ∧ ContDiff ℝ ∞ (Φ l h).symm
  xs_arc : ∀ l, swarmW09CM3HitsOnW'A1 m2 l → Euc 2
  xe_arc : ∀ l, swarmW09CM3HitsOnW'A1 m2 l → Euc 2
  arc_pts_open : ∀ l h, xs_arc l h ∈ OpenD2 ∧ xe_arc l h ∈ OpenD2 ∧ xs_arc l h ≠ xe_arc l h
  Φ_xs : ∀ l h, Φ l h (xs_arc l h) = h.1.2.2.1
  Φ_xe : ∀ l h, Φ l h (xe_arc l h) = (xe l h).1
  Φ_sub_band : ∀ l h, Φ l h '' ClosedD2 ⊆ Metric.ball (0 : Euc 2) (7 / 16)
  Φ_avoid_dp : ∀ l h, Disjoint (Φ l h '' ClosedD2) (swarmV5FinalM3W'DPSet_A1 m2 l)
  Φ_avoid_bodyPunc : ∀ l h (m : fb.B.S3.S.κ),
    Disjoint (discCoreMap4D (m2.W' l) '' (Φ l h '' ClosedD2))
      ((fb.B.S3.pkg.lift m).model.toThickened.thickening ∪
        Set.range (fb.B.S3.pkg.lift m).punctureCap.disc.framing)
  Φ_avoid_collar : ∀ l h (m : fb.B.S3.S.κ),
    Disjoint (discCoreMap4D (m2.W' l) '' (Φ l h '' ClosedD2))
      (Set.range (fb.B.S3.S.outerCollar m).collarMap)
  Φ_avoid_outer_meridian : ∀ l h (m : fb.B.S3.S.κ) (b' : Bool),
    Disjoint (discCoreMap4D (m2.W' l) '' (Φ l h '' ClosedD2))
      (fb.B.S3.pkg.rawMeridianFraming m b' '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  Φ_avoid_foreign_W' : ∀ l h (m : fb.B.S3.S.κ), m ≠ l →
    Disjoint (discCoreMap4D (m2.W' l) '' (Φ l h '' ClosedD2)) (Set.range (m2.W' m).core)
  Φ_avoid_foreign_sym : ∀ l h (m : fb.B.S3.S.κ), m ≠ l →
    Disjoint (discCoreMap4D (m2.W' l) '' (Φ l h '' ClosedD2))
      (Set.range (m2.sym m).sphere.framing)
  Φ_pw : ∀ l, Pairwise (fun h₁ h₂ => Disjoint (Φ l h₁ '' ClosedD2) (Φ l h₂ '' ClosedD2))
  Φ_only_U : ∀ l h (k : fb.B.S3.S.κ) (b : Bool) (x : ClosedD2),
    swarmV5FinalUCore fb k b x ∈ discCoreMap4D (m2.W' l) '' (Φ l h '' ClosedD2) →
    k = h.1.1.1 ∧ b = h.1.1.2 ∧ x = h.1.2.1
  Φ_only_g : ∀ l h h' (w : SphereS2),
    (m2.sym l).sphere.parallelPushoff (vOff l h') w ∈
      discCoreMap4D (m2.W' l) '' (Φ l h '' ClosedD2) →
    h' = h ∧ w = u_g l h
  V_open : ∀ l, swarmW09CM3HitsOnW'A1 m2 l → Set M
  V_isOpen : ∀ l h, IsOpen (V_open l h)
  V_contains : ∀ l h, discCoreMap4D (m2.W' l) '' (Φ l h '' ClosedD2) ⊆ V_open l h
  V_pw : Pairwise (fun (p q : Σ l, swarmW09CM3HitsOnW'A1 m2 l) =>
    Disjoint (V_open p.1 p.2) (V_open q.1 q.2))
  r_tube : ∀ l, swarmW09CM3HitsOnW'A1 m2 l → ℝ
  r_tube_pos : ∀ l h, 0 < r_tube l h
  r_tube_sub_V : ∀ l h,
    (m2.W' l).extMap '' (euc2ProdToEuc4 '' ((Φ l h '' ClosedD2) ×ˢ Metric.ball (0 : Euc 2) (r_tube l h))) ⊆
      V_open l h

abbrev SwarmW09CM3GlobalArcPlanA1.gSphere
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {ε_tol δ_pole : fb.B.S3.S.κ → ℝ}
    (plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 ε_tol δ_pole)
    (l : fb.B.S3.S.κ) (h : swarmW09CM3HitsOnW'A1 m2 l) :
    CInfFramedSphere M (stage3WhitneyObstacle P fb.B.S3.S.F') :=
  swarmW12ConstPushoffSphere (swarmW09CM3SymObsA1 m2 l)
    (plan.vOff l h) (plan.ρPush_pos l h) (plan.ρPush_sum l h)

lemma SwarmW09CM3GlobalArcPlanA1.gSphere_core
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {ε_tol δ_pole : fb.B.S3.S.κ → ℝ}
    (plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 ε_tol δ_pole)
    (l : fb.B.S3.S.κ) (h : swarmW09CM3HitsOnW'A1 m2 l) (y : SphereS2) :
    (plan.gSphere l h).core y = (m2.sym l).sphere.parallelPushoff (plan.vOff l h) y :=
  swarmW12ConstPushoffSphere_core _ _ _ _ y

lemma SwarmW09CM3GlobalArcPlanA1.gSphere_bij
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {ε_tol δ_pole : fb.B.S3.S.κ → ℝ}
    (plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 ε_tol δ_pole)
    (l : fb.B.S3.S.κ) (h : swarmW09CM3HitsOnW'A1 m2 l) (y : SphereS2) (w : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((plan.gSphere l h).framing (y, w)) ∘
        sphereLocalFramedMap4D (plan.gSphere l h) y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, w.1))) :=
  swarmW12ConstPushoffSphere_bij (swarmW09CM3SymObsA1 m2 l) (m2.sym l).regular
    (plan.vOff l h) (plan.ρPush_pos l h) (plan.ρPush_sum l h) y w

lemma SwarmW09CM3GlobalArcPlanA1.gSphere_range_subset
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {ε_tol δ_pole : fb.B.S3.S.κ → ℝ}
    (plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 ε_tol δ_pole)
    (l : fb.B.S3.S.κ) (h : swarmW09CM3HitsOnW'A1 m2 l) :
    Set.range (plan.gSphere l h).framing ⊆ Set.range (m2.sym l).sphere.framing :=
  swarmW12ConstPushoffSphere_range_subset _ _ _ _

lemma SwarmW09CM3GlobalArcPlanA1.gHit_transv_gSphere
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {ε_tol δ_pole : fb.B.S3.S.κ → ℝ}
    (plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 ε_tol δ_pole)
    (l : fb.B.S3.S.κ) (h : swarmW09CM3HitsOnW'A1 m2 l) :
    manifoldTransverseSign4D P.orient (discCoreMap4D (m2.W' l))
      (sphereLocalCoreMap4D (plan.gSphere l h) (plan.u_g l h))
      (plan.xe l h).1 (sphereLocalCoord4D (plan.u_g l h)) ≠ 0 := by
  rw [swarmW12ConstPushoffSphere_localCoreMap]; exact plan.gHit_transv l h

private theorem p6d1_exists_local_arc_plan_A1
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre)
    (l : fb.B.S3.S.κ) {ε_t δ_p : ℝ} (hε_t : 0 < ε_t) (hδ_p : 0 < δ_p) :
    ∃ (vOff : swarmW09CM3HitsOnW'A1 m2 l → ClosedD2)
      (ρPush : swarmW09CM3HitsOnW'A1 m2 l → ℝ)
      (xe : swarmW09CM3HitsOnW'A1 m2 l → ClosedD2)
      (u_g : swarmW09CM3HitsOnW'A1 m2 l → SphereS2)
      (Φ : swarmW09CM3HitsOnW'A1 m2 l → (Euc 2 ≃ₜ Euc 2))
      (xs_arc xe_arc : swarmW09CM3HitsOnW'A1 m2 l → Euc 2),
      (∀ h, (vOff h).1 ≠ 0) ∧
      (∀ h, ‖(vOff h).1‖ < min ε_t (1 / 4)) ∧
      Function.Injective vOff ∧
      (∀ h, 0 < ρPush h) ∧
      (∀ h, ‖(vOff h).1‖ + ρPush h ≤ 1) ∧
      (∀ h, (m2.W' l).core (xe h) = (m2.sym l).sphere.parallelPushoff (vOff h) (u_g h)) ∧
      (∀ h, dist (u_g h) symHitPole < δ_p) ∧
      (∀ h, manifoldTransverseSign4D P.orient (discCoreMap4D (m2.W' l))
        (fun u : Euc 2 => (m2.sym l).sphere.extMap (sphereLocalParam4D (u_g h) u, (vOff h).1))
        (xe h).1 (sphereLocalCoord4D (u_g h)) ≠ 0) ∧
      (∀ h (x : ClosedD2) (u : SphereS2),
        (m2.W' l).core x = (m2.sym l).sphere.parallelPushoff (vOff h) u →
        x = xe h ∧ u = u_g h) ∧
      (∀ h, ContDiff ℝ ∞ (Φ h) ∧ ContDiff ℝ ∞ (Φ h).symm) ∧
      (∀ h, xs_arc h ∈ OpenD2 ∧ xe_arc h ∈ OpenD2 ∧ xs_arc h ≠ xe_arc h) ∧
      (∀ h, Φ h (xs_arc h) = h.1.2.2.1 ∧ Φ h (xe_arc h) = (xe h).1) ∧
      (∀ h, Φ h '' ClosedD2 ⊆ Metric.ball (0 : Euc 2) (7 / 16)) ∧
      (∀ h, Disjoint (Φ h '' ClosedD2) (swarmV5FinalM3W'DPSet_A1 m2 l)) ∧
      (∀ h (m : fb.B.S3.S.κ),
        Disjoint (discCoreMap4D (m2.W' l) '' (Φ h '' ClosedD2))
          ((fb.B.S3.pkg.lift m).model.toThickened.thickening ∪
            Set.range (fb.B.S3.pkg.lift m).punctureCap.disc.framing)) ∧
      Pairwise (fun h₁ h₂ => Disjoint (Φ h₁ '' ClosedD2) (Φ h₂ '' ClosedD2)) := by
  classical
  have hH_fin : (swarmW09CM3HitsOnW'A1 m2 l).Finite := swarmV5FinalM3_A1_hits_on_W'_finite m2 l
  let _ : Fintype (swarmW09CM3HitsOnW'A1 m2 l) := hH_fin.fintype
  let mW : ℕ := Fintype.card (swarmW09CM3HitsOnW'A1 m2 l)
  let eH : Fin mW ≃ swarmW09CM3HitsOnW'A1 m2 l := (Fintype.equivFin _).symm
  obtain ⟨x_sym', hxsym_eq, hxsym_lt, hxsym_tr, hxsym_uniq, hxsym_ndp⟩ :=
    swarmV5FinalM3_A1_W'_xsym_props m2 l
  obtain ⟨D_body, hDb_sub, hDb_cov, hDb_avoid, hDb_chart⟩ :=
    swarmV5Seal_exists_body_embeddedDisc_core fb pre m2.toM2Core l hxsym_eq
  let Z := swarmV5FinalM3W'DPSet_A1 m2 l
  have hZ_fin : Z.Finite := swarmV5FinalM3_A1_W'_dp_finite m2 l
  let _ : Fintype Z := hZ_fin.fintype
  let a : Fin mW → Euc 2 := fun i => (eH i).1.2.2.1
  have ha_mem : ∀ i, a i ∈ Metric.ball (0 : Euc 2) (7 / 16) ∧ a i ∉ Z ∧ a i ∉ D_body.disc := by
    intro i
    have hHit : swarmV5FinalUCore fb (eH i).1.1.1 (eH i).1.1.2 (eH i).1.2.1 =
        (m2.W' l).core (eH i).1.2.2 := (eH i).2
    refine ⟨mem_ball_zero_iff.mpr (by
      have := m2.cap_whitney_hit_lt_band _ _ _ _ _ hHit; rwa [fb.bandStart_eq l] at this), ?_, ?_⟩
    · rintro ⟨hy, m, z, hne, hW⟩
      have heq : (⟨a i, hy⟩ : ClosedD2) = (eH i).1.2.2 := Subtype.ext rfl
      rw [heq] at hne hW
      exact m2.cap_avoid_W'_dp (eH i).1.1.1 (eH i).1.1.2 (eH i).1.2.1 l m (eH i).1.2.2 z hne hW hHit
    · intro hDb
      obtain ⟨hWeq, hW4⟩ := hDb_chart (eH i).1.2.2 hDb
      have hUmem : (fb.B.S3.S.whitney l).core (eH i).1.2.2 ∈
          Set.range (if (eH i).1.1.2 then (fb.U.meridianB_tubed (eH i).1.1.1).framing
            else (fb.U.meridianA_tubed (eH i).1.1.1).framing) := by
        refine ⟨((eH i).1.2.1, ⟨0, mem_closedBall_self zero_le_one⟩), ?_⟩
        cases hb : (eH i).1.1.2
        · simp only [Bool.false_eq_true, ↓reduceIte]
          change (fb.U.meridianA_tubed (eH i).1.1.1).core (eH i).1.2.1 = _
          simpa [swarmV5FinalUCore, hb] using hHit.trans hWeq
        · simp only [↓reduceIte]
          change (fb.U.meridianB_tubed (eH i).1.1.1).core (eH i).1.2.1 = _
          simpa [swarmV5FinalUCore, hb] using hHit.trans hWeq
      exact Set.disjoint_left.mp (fb.U_avoid_whitney_in_chart (eH i).1.1.1 l (eH i).1.1.2)
        hUmem ⟨⟨(eH i).1.2.2, rfl⟩, hW4⟩
  have ha_inj : Function.Injective a := fun i j hij => by
    apply eH.injective; apply Subtype.ext
    have hy : (eH i).1.2.2 = (eH j).1.2.2 := Subtype.ext hij
    have hUU : swarmV5FinalUCore fb (eH i).1.1.1 (eH i).1.1.2 (eH i).1.2.1 =
        swarmV5FinalUCore fb (eH j).1.1.1 (eH j).1.1.2 (eH j).1.2.1 :=
      (eH i).2.trans (hy ▸ (eH j).2.symm)
    have hkbx : ((eH i).1.1.1, (eH i).1.1.2, (eH i).1.2.1) =
        ((eH j).1.1.1, (eH j).1.1.2, (eH j).1.2.1) := by
      by_contra hne
      have hseg := swarmV5FinalM3_U_dp_mem_segSet fb hne hUU
      exact m2.W'_avoid_U_segs (eH i).1.1.1 l (eH i).1.1.2 (eH i).1.2.1 hseg ⟨(eH i).1.2.2, (eH i).2.symm⟩
    have hk : (eH i).1.1.1 = (eH j).1.1.1 := (Prod.mk.inj hkbx).1
    have hb : (eH i).1.1.2 = (eH j).1.1.2 := (Prod.mk.inj (Prod.mk.inj hkbx).2).1
    have hx : (eH i).1.2.1 = (eH j).1.2.1 := (Prod.mk.inj (Prod.mk.inj hkbx).2).2
    exact Prod.ext (Prod.ext hk hb) (Prod.ext hx hy)
  have ha_ne_sym : ∀ i, a i ≠ x_sym'.1 := fun i h => by
    have hy : (eH i).1.2.2 = x_sym' := Subtype.ext h
    exact pre.U_cap_avoid_sym_q (eH i).1.1.1 l (eH i).1.1.2 (eH i).1.2.1
      ((eH i).2.trans (hy ▸ hxsym_eq))
  have hxsym_notZ : x_sym'.1 ∉ Z := by
    rintro ⟨hy, m, z, hne, hW⟩
    have heq : (⟨x_sym'.1, hy⟩ : ClosedD2) = x_sym' := Subtype.ext rfl
    rw [heq] at hne hW
    exact hxsym_ndp m z (Ne.symm hne) hW.symm
  obtain ⟨δ_inj, ε_inj, hδinj_pos, hεinj_pos, _, hinj_sym⟩ :=
    sphere_framing_uniform_local_inj (m2.sym l).sphere
  have hDb_cl : IsClosed D_body.disc :=
    ((isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
      (D_body.cd_φ.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num)))).isClosed
  have hd_Db : 0 < Metric.infDist x_sym'.1 D_body.disc :=
    (hDb_cl.notMem_iff_infDist_pos ⟨D_body.φ 0, 0, mem_closedBall_self zero_le_one, rfl⟩).mp hDb_avoid
  let base_δ : ℝ := min (min (7 / 16 - ‖x_sym'.1‖) (Metric.infDist x_sym'.1 D_body.disc)) (min δ_p (δ_inj / 2))
  have hbase_pos : 0 < base_δ :=
    lt_min (lt_min (by linarith) hd_Db) (lt_min hδ_p (half_pos hδinj_pos))
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le_b, hδ₁_le_Z⟩ := swarmV5Seal_finset_fold_min_pos base_δ
    (fun z : Z => dist x_sym'.1 z.1) hbase_pos
    (fun z => dist_pos.mpr fun h => hxsym_notZ (h ▸ z.2))
  obtain ⟨δ_pt, hδpt_pos, hδpt_le_1, hδpt_le_a⟩ := swarmV5Seal_finset_fold_min_pos δ₁
    (fun i : Fin mW => dist x_sym'.1 (a i)) hδ₁_pos
    (fun i => dist_pos.mpr (Ne.symm (ha_ne_sym i)))
  have hdiag : (m2.W' l).core x_sym' = (m2.sym l).sphere.core symHitPole :=
    hxsym_eq.trans (m2.sym l).hit_eq.symm
  obtain ⟨ε_st, hεst_pos, _, hst_spec⟩ :=
    swarmW12_disc_sphere_constPushoff_unique_near P.orient (m2.W' l) (swarmW09CM3SymObsA1 m2 l)
      (m2.sym l).regular
      ((m2.sym_avoid_collar l l).mono_right (p6d1_bW_subset_collar fb l))
      hdiag (fun x u h => (hxsym_uniq u x h.symm).symm) hxsym_tr hδpt_pos
  let r_v : ℝ := min (min ε_t (1 / 4)) (min ε_st ε_inj)
  have hrv_pos : 0 < r_v := lt_min (lt_min hε_t (by norm_num)) (lt_min hεst_pos hεinj_pos)
  let e0 : Euc 2 := WithLp.toLp 2 ![1, 0]
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e0]
  let sc : Fin mW → ℝ := fun i => ((i.1 : ℝ) + 1) / ((mW : ℝ) + 2) * r_v
  have hsc_pos : ∀ i, 0 < sc i := fun i => by dsimp only [sc]; positivity
  have hsc_lt : ∀ i, sc i < r_v := fun i => by
    dsimp only [sc]
    have hden : (0 : ℝ) < (mW : ℝ) + 2 := by positivity
    have hlt1 : ((i.1 : ℝ) + 1) / ((mW : ℝ) + 2) < 1 := by
      rw [div_lt_one hden]; exact_mod_cast (show i.1 + 1 < mW + 2 by omega)
    nlinarith
  have hsc_inj : Function.Injective sc := fun i j hij => by
    dsimp only [sc] at hij
    have hden : ((mW : ℝ) + 2) ≠ 0 := by positivity
    have h1 := mul_right_cancel₀ hrv_pos.ne' hij
    have h2 : (i.1 : ℝ) + 1 = (j.1 : ℝ) + 1 := (div_left_inj' hden).mp h1
    exact Fin.ext (by exact_mod_cast (by linarith : (i.1 : ℝ) = (j.1 : ℝ)))
  let vFin : Fin mW → ClosedD2 := fun i =>
    ⟨sc i • e0, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (hsc_pos i).le, he0_norm, mul_one]
      exact (hsc_lt i).le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (by norm_num))))⟩
  have hv_norm : ∀ i, ‖(vFin i).1‖ = sc i := fun i => by
    change ‖sc i • e0‖ = sc i
    rw [norm_smul, Real.norm_of_nonneg (hsc_pos i).le, he0_norm, mul_one]
  have hv_st : ∀ i, ‖(vFin i).1‖ < ε_st := fun i => by
    rw [hv_norm]; exact (hsc_lt i).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hv_inj_b : ∀ i, ‖(vFin i).1‖ < ε_inj := fun i => by
    rw [hv_norm]; exact (hsc_lt i).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  choose xeF ugF hHitF hdxF hduF htrF huniqF using fun i => hst_spec (vFin i) (hv_st i)
  let b : Fin mW → Euc 2 := fun i => (xeF i).1
  have hdx_pt : ∀ i, dist (b i) x_sym'.1 < δ_pt := fun i => by
    simpa [b, Subtype.dist_eq] using hdxF i
  have hb_mem : ∀ i, b i ∈ Metric.ball (0 : Euc 2) (7 / 16) ∧ b i ∉ Z ∧ b i ∉ D_body.disc := by
    intro i
    have hd_b := (hdx_pt i).trans_le (hδpt_le_1.trans hδ₁_le_b)
    refine ⟨mem_ball_zero_iff.mpr ?_, ?_, ?_⟩
    · have htri : ‖b i‖ ≤ ‖x_sym'.1‖ + dist (b i) x_sym'.1 := by
        rw [dist_eq_norm]; have := norm_add_le x_sym'.1 (b i - x_sym'.1); simpa using this
      have := hd_b.trans_le ((min_le_left _ _).trans (min_le_left _ _)); linarith
    · intro hmem
      have h1 := hδ₁_le_Z ⟨b i, hmem⟩
      have h2 := (hdx_pt i).trans_le hδpt_le_1
      rw [dist_comm] at h2; linarith
    · intro hmem
      have h1 : Metric.infDist x_sym'.1 D_body.disc ≤ dist x_sym'.1 (b i) :=
        Metric.infDist_le_dist_of_mem hmem
      have h2 := hd_b.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      rw [dist_comm] at h2; linarith
  have hb_inj : Function.Injective b := fun i j hij => by
    have hxe_eq : xeF i = xeF j := Subtype.ext hij
    have hfr : (m2.sym l).sphere.framing (ugF i, vFin i) =
        (m2.sym l).sphere.framing (ugF j, vFin j) :=
      (hHitF i).symm.trans (hxe_eq ▸ hHitF j)
    have hdu_i : dist (ugF i) symHitPole < δ_inj / 2 :=
      (hduF i).trans_le (hδpt_le_1.trans (hδ₁_le_b.trans ((min_le_right _ _).trans (min_le_right _ _))))
    have hdu_j : dist (ugF j) symHitPole < δ_inj / 2 :=
      (hduF j).trans_le (hδpt_le_1.trans (hδ₁_le_b.trans ((min_le_right _ _).trans (min_le_right _ _))))
    have hdu_ij : dist (ugF i) (ugF j) < δ_inj :=
      (dist_triangle (ugF i) symHitPole (ugF j)).trans_lt (by rw [dist_comm symHitPole]; linarith)
    by_contra hne
    have hv_ne : (vFin i).1 ≠ (vFin j).1 := fun he => by
      have := congrArg norm he; rw [hv_norm i, hv_norm j] at this; exact hne (hsc_inj this)
    have hext : (m2.sym l).sphere.extMap ((ugF i).1, (vFin i).1) =
        (m2.sym l).sphere.extMap ((ugF j).1, (vFin j).1) := by
      rw [(m2.sym l).sphere.extMap_eq, (m2.sym l).sphere.extMap_eq]; exact hfr
    exact hinj_sym (ugF i) (ugF j) (vFin i).1 (vFin j).1 hdu_ij
      (hv_inj_b i) (hv_inj_b j) (Or.inr hv_ne) hext
  have hab_disj : ∀ i j, a i ≠ b j := fun i j h => by
    have h1 := hδpt_le_a i
    have h2 := hdx_pt j
    rw [← h, dist_comm] at h2; linarith
  obtain ⟨ΦF, xsF, xeAF, hΦ_cd, hpts, hΦ_end, hΦ_ball, hΦ_Z, hΦ_Db, hΦ_pw⟩ :=
    swarmV5Seal_exists_disjoint_arc_ellipses (by norm_num : (0 : ℝ) < 7 / 16)
      hZ_fin D_body hDb_sub mW a b ha_mem hb_mem ha_inj hb_inj hab_disj
  let vOff := fun h => vFin (eH.symm h)
  let ρPush : swarmW09CM3HitsOnW'A1 m2 l → ℝ := fun _ => 1 / 2
  refine ⟨vOff, ρPush, fun h => xeF (eH.symm h), fun h => ugF (eH.symm h),
    fun h => ΦF (eH.symm h), fun h => xsF (eH.symm h), fun h => xeAF (eH.symm h),
    ?_, ?_, ?_, fun _ => by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h h0
    have := hv_norm (eH.symm h); rw [h0, norm_zero] at this; linarith [hsc_pos (eH.symm h)]
  · intro h; dsimp only [vOff]; rw [hv_norm]
    exact (hsc_lt _).trans_le (min_le_left _ _)
  · intro h₁ h₂ heq
    have := congrArg (fun v : ClosedD2 => ‖v.1‖) heq
    dsimp only [vOff] at this; rw [hv_norm, hv_norm] at this
    exact eH.symm.injective (hsc_inj this)
  · intro h; dsimp only [vOff, ρPush]; rw [hv_norm]
    have := (hsc_lt (eH.symm h)).le.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
  · intro h; exact hHitF (eH.symm h)
  · intro h
    exact (hduF (eH.symm h)).trans_le
      (hδpt_le_1.trans (hδ₁_le_b.trans ((min_le_right _ _).trans (min_le_left _ _))))
  · intro h; exact htrF (eH.symm h)
  · intro h; exact huniqF (eH.symm h)
  · intro h; exact hΦ_cd (eH.symm h)
  · intro h; exact hpts (eH.symm h)
  · intro h
    have ⟨h1, h2⟩ := hΦ_end (eH.symm h)
    exact ⟨by simpa [a] using h1, h2⟩
  · intro h; exact hΦ_ball (eH.symm h)
  · intro h; exact hΦ_Z (eH.symm h)
  · intro h m; rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hbp
    have hu_lt : ‖u‖ < 7 / 16 := mem_ball_zero_iff.mp (hΦ_ball (eH.symm h) hu)
    let x : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩
    have hcore : discCoreMap4D (m2.W' l) u = (m2.W' l).core x := discCoreMap4D_eq_core (m2.W' l) x
    rw [hcore] at hbp
    by_cases hml : m = l
    · subst hml
      exact Set.disjoint_left.mp (hΦ_Db (eH.symm h)) hu (hDb_cov x hu_lt hbp)
    · exact Set.disjoint_left.mp (m2.hW'_foreign_bodyPunc m l hml) ⟨x, rfl⟩ hbp
  · intro h₁ h₂ hne; exact hΦ_pw (fun he => hne (eH.symm.injective he))

/-- **Global Voronoi-Separated Arc & Pushoff Plan Existence on `SwarmV5FinalM2_A1`**. -/
theorem swarmW09C_exists_global_arc_plan_A1
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre)
    (ε_tol δ_pole : fb.B.S3.S.κ → ℝ)
    (hε_tol : ∀ l, 0 < ε_tol l) (hδ_pole : ∀ l, 0 < δ_pole l) :
    Nonempty (SwarmW09CM3GlobalArcPlanA1 fb pre m2 ε_tol δ_pole) := by
  classical
  choose vOff ρPush xe u_g Φ xs_arc xe_arc
    hv_ne hv_lt hv_inj hρ_pos hρ_sum hg_eq hug_cl hg_tr hg_uniq
    hΦ_cd hpts hΦ_end hΦ_ball hΦ_Z hΦ_bp hΦ_pw
    using fun l => p6d1_exists_local_arc_plan_A1 fb pre m2 l (hε_tol l) (hδ_pole l)
  have hdisc_sub_core : ∀ l h,
      discCoreMap4D (m2.W' l) '' (Φ l h '' ClosedD2) ⊆ Set.range (m2.W' l).core := by
    rintro l h _ ⟨u, hu, rfl⟩
    have hu_lt := mem_ball_zero_iff.mp (hΦ_ball l h hu)
    let x : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩
    exact ⟨x, (discCoreMap4D_eq_core (m2.W' l) x).symm⟩
  have hΦ_collar : ∀ l h m, Disjoint (discCoreMap4D (m2.W' l) '' (Φ l h '' ClosedD2))
      (Set.range (fb.B.S3.S.outerCollar m).collarMap) := by
    intro l h m; rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hcol
    have hu_lt : ‖u‖ < 7 / 16 := mem_ball_zero_iff.mp (hΦ_ball l h hu)
    let x : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩
    rw [discCoreMap4D_eq_core (m2.W' l) x] at hcol
    exact swarmV5FinalM3_A1_W'_int_avoid_all_collars m2 l m x hu_lt hcol
  have hΦ_forW : ∀ l h m, m ≠ l →
      Disjoint (discCoreMap4D (m2.W' l) '' (Φ l h '' ClosedD2)) (Set.range (m2.W' m).core) := by
    intro l h m hml; rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨z, hz⟩
    have hu_lt : ‖u‖ < 7 / 16 := mem_ball_zero_iff.mp (hΦ_ball l h hu)
    have hu_d2 : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by linarith)
    rw [discCoreMap4D_eq_core (m2.W' l) ⟨u, hu_d2⟩] at hz
    exact Set.disjoint_left.mp (hΦ_Z l h) hu
      ⟨hu_d2, m, z, fun he => hml (congrArg Prod.fst he).symm, hz.symm⟩
  let α := Σ l : fb.B.S3.S.κ, swarmW09CM3HitsOnW'A1 m2 l
  let A_set : α → Set M := fun p => discCoreMap4D (m2.W' p.1) '' (Φ p.1 p.2 '' ClosedD2)
  have hsmW : ∀ l, Continuous (discCoreMap4D (m2.W' l)) := fun l =>
    ((m2.W' l).contMDiff_extMap.comp
      (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff).continuous
  have hA_ne : ∀ p : α, (A_set p).Nonempty := fun p =>
    ⟨_, ⟨Φ p.1 p.2 0, ⟨0, mem_closedBall_self zero_le_one, rfl⟩, rfl⟩⟩
  have hA_cpt : ∀ p : α, IsCompact (A_set p) := fun p =>
    ((isCompact_closedBall (0 : Euc 2) 1).image (hΦ_cd p.1 p.2).1.continuous).image (hsmW p.1)
  have hA_lf : LocallyFinite A_set := fun x => by
    obtain ⟨U, hU, hfin⟩ := m2.hW'_lf x
    refine ⟨U, hU, ?_⟩
    refine (hfin.biUnion fun l _ =>
      (let _ : Fintype (swarmW09CM3HitsOnW'A1 m2 l) := (swarmV5FinalM3_A1_hits_on_W'_finite m2 l).fintype
       Set.finite_univ.image (fun h : swarmW09CM3HitsOnW'A1 m2 l => (⟨l, h⟩ : α)))).subset ?_
    rintro ⟨l, h⟩ ⟨q, hqA, hqU⟩
    refine mem_iUnion₂.mpr ⟨l, ⟨q, (m2.W' l).range_core_subset (hdisc_sub_core l h hqA), hqU⟩,
      ⟨h, mem_univ h, rfl⟩⟩
  have hA_pw : Pairwise (fun p q : α => Disjoint (A_set p) (A_set q)) := by
    rintro ⟨l₁, h₁⟩ ⟨l₂, h₂⟩ hne
    by_cases hl : l₁ = l₂
    · subst hl
      have hh : h₁ ≠ h₂ := fun he => hne (by subst he; rfl)
      rw [Set.disjoint_left]; rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hEq⟩
      have hd1 : u₁ ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
        have := mem_ball_zero_iff.mp (hΦ_ball l₁ h₁ hu₁); linarith)
      have hd2 : u₂ ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
        have := mem_ball_zero_iff.mp (hΦ_ball l₁ h₂ hu₂); linarith)
      have hu_ne : u₁ ≠ u₂ := fun he =>
        Set.disjoint_left.mp (hΦ_pw l₁ hh) hu₁ (he ▸ hu₂)
      rw [discCoreMap4D_eq_core (m2.W' l₁) ⟨u₁, hd1⟩,
          discCoreMap4D_eq_core (m2.W' l₁) ⟨u₂, hd2⟩] at hEq
      exact Set.disjoint_left.mp (hΦ_Z l₁ h₁) hu₁
        ⟨hd1, l₁, ⟨u₂, hd2⟩, fun he => hu_ne (congrArg (fun t => t.2.1) he), hEq.symm⟩
    · exact (hΦ_forW l₁ h₁ l₂ (Ne.symm hl)).mono_right (hdisc_sub_core l₂ h₂)
  obtain ⟨V, hV_open, hV_sub, hV_pw⟩ :=
    swarmV5Seal_voronoi_open_sep A_set hA_ne hA_cpt hA_lf hA_pw
  have hr_ex : ∀ p : α, ∃ r_t : ℝ, 0 < r_t ∧
      (m2.W' p.1).extMap '' (euc2ProdToEuc4 '' ((Φ p.1 p.2 '' ClosedD2) ×ˢ Metric.ball (0 : Euc 2) r_t)) ⊆
        V p := fun p => by
    let fE : Euc 2 × Euc 2 → M := fun q => (m2.W' p.1).extMap (euc2ProdToEuc4 q)
    have hfE_cont : Continuous fE :=
      ((m2.W' p.1).contMDiff_extMap.comp contDiff_euc2ProdToEuc4.contMDiff).continuous
    have hK_cpt : IsCompact (Φ p.1 p.2 '' ClosedD2) :=
      (isCompact_closedBall (0 : Euc 2) 1).image (hΦ_cd p.1 p.2).1.continuous
    obtain ⟨_, W, _, hWo, hKsub, h0W, hKW⟩ := generalized_tube_lemma
      hK_cpt (isCompact_singleton (x := (0 : Euc 2)))
      ((hV_open p).preimage hfE_cont)
      (by rintro ⟨u, v⟩ ⟨hu, hv⟩; cases mem_singleton_iff.mp hv; exact hV_sub p ⟨u, hu, rfl⟩)
    obtain ⟨r_t, hrt_pos, hrt_sub⟩ := Metric.mem_nhds_iff.mp (hWo.mem_nhds (h0W rfl))
    refine ⟨r_t, hrt_pos, ?_⟩
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
    exact hKW ⟨hKsub hu, hrt_sub hv⟩
  choose r_t hrt_pos hrt_sub using hr_ex
  refine ⟨{
    vOff := vOff, vOff_ne_zero := hv_ne, vOff_lt := hv_lt, vOff_inj := hv_inj,
    ρPush := ρPush, ρPush_pos := hρ_pos, ρPush_sum := hρ_sum,
    xe := xe, u_g := u_g, gHit_eq := hg_eq, u_g_close := hug_cl,
    gHit_transv := hg_tr, gHit_uniq := hg_uniq,
    Φ := Φ, Φ_cd := hΦ_cd, xs_arc := xs_arc, xe_arc := xe_arc,
    arc_pts_open := hpts, Φ_xs := fun l h => (hΦ_end l h).1, Φ_xe := fun l h => (hΦ_end l h).2,
    Φ_sub_band := hΦ_ball, Φ_avoid_dp := hΦ_Z, Φ_avoid_bodyPunc := hΦ_bp,
    Φ_avoid_collar := hΦ_collar,
    Φ_avoid_outer_meridian := fun l h m b' =>
      (m2.hW'_outer_meridian_disj m l b').mono_left (hdisc_sub_core l h),
    Φ_avoid_foreign_W' := hΦ_forW,
    Φ_avoid_foreign_sym := fun l h m hml =>
      (m2.sym_off_diag m l hml).symm.mono_left (hdisc_sub_core l h),
    Φ_pw := hΦ_pw,
    Φ_only_U := fun l h k b x ⟨u, hu, hEq⟩ => by
      have hd : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
        have := mem_ball_zero_iff.mp (hΦ_ball l h hu); linarith)
      let z : ClosedD2 := ⟨u, hd⟩
      have hHit : swarmV5FinalUCore fb k b x = (m2.W' l).core z :=
        hEq.symm.trans (discCoreMap4D_eq_core (m2.W' l) z)
      let h' : swarmW09CM3HitsOnW'A1 m2 l := ⟨((k, b), (x, z)), hHit⟩
      have hu' : u ∈ Φ l h' '' ClosedD2 :=
        ⟨xs_arc l h', Metric.ball_subset_closedBall (hpts l h').1, (hΦ_end l h').1⟩
      have hheq : h' = h := by
        by_contra hne; exact Set.disjoint_left.mp (hΦ_pw l hne) hu' hu
      have hval := congrArg Subtype.val hheq
      exact ⟨congrArg (fun t => t.1.1) hval, congrArg (fun t => t.1.2) hval,
        congrArg (fun t => t.2.1) hval⟩,
    Φ_only_g := fun l h h' w ⟨u, hu, hEq⟩ => by
      have hd : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
        have := mem_ball_zero_iff.mp (hΦ_ball l h hu); linarith)
      let z : ClosedD2 := ⟨u, hd⟩
      have hHit : (m2.W' l).core z = (m2.sym l).sphere.parallelPushoff (vOff l h') w :=
        (discCoreMap4D_eq_core (m2.W' l) z).symm.trans hEq
      obtain ⟨hz, hw⟩ := hg_uniq l h' z w hHit
      have hu' : u ∈ Φ l h' '' ClosedD2 :=
        ⟨xe_arc l h', Metric.ball_subset_closedBall (hpts l h').2.1,
          (hΦ_end l h').2.trans (congrArg Subtype.val hz.symm)⟩
      have hheq : h' = h := by
        by_contra hne; exact Set.disjoint_left.mp (hΦ_pw l hne) hu' hu
      subst hheq; exact ⟨rfl, hw⟩,
    V_open := fun l h => V ⟨l, h⟩, V_isOpen := fun l h => hV_open ⟨l, h⟩,
    V_contains := fun l h => hV_sub ⟨l, h⟩, V_pw := hV_pw,
    r_tube := fun l h => r_t ⟨l, h⟩, r_tube_pos := fun l h => hrt_pos ⟨l, h⟩,
    r_tube_sub_V := fun l h => hrt_sub ⟨l, h⟩
  }⟩

end GlobalArcPlanA1

/-! ## Section 3: Per-Cap Segment-Dodged Confined Piping & Central Thinning on `SwarmV5FinalM2_A1` -/

section CapPipingA1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

abbrev swarmW09CCapBdyObs (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool) :
    FramedDiskBoundary M (stage3WhitneyObstacle P fb.B.S3.S.F') :=
  if b then
    (fb.B.S3.pkg.lift k).model.toThickened.basisB
      ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm)
  else
    (fb.B.S3.pkg.lift k).model.toThickened.basisA
      ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm)

abbrev swarmW09CCapBdy (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool) :
    FramedDiskBoundary M K :=
  if b then
    preparedWeakenBoundary
      ((fb.B.S3.pkg.lift k).model.toThickened.basisB
        ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S)
  else
    preparedWeakenBoundary
      ((fb.B.S3.pkg.lift k).model.toThickened.basisA
        ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S)

private def p6d1StrengthenDisc {K' : Set M} {b_D : FramedDiskBoundary M K'} {hsub : K ⊆ K'}
    (D : CInfFramedDisc (preparedWeakenBoundary b_D hsub))
    (hClear : Disjoint (Set.range D.framing) K') :
    CInfFramedDisc b_D where
  framing := D.framing
  agrees_boundary := D.agrees_boundary
  disjoint_K := hClear
  locally_injective := D.locally_injective
  extMap := D.extMap
  contMDiff_extMap := D.contMDiff_extMap
  extMap_eq := D.extMap_eq

private def p6d1WeakenDisc {K' : Set M} {b_D : FramedDiskBoundary M K'} (hsub : K ⊆ K')
    (D : CInfFramedDisc b_D) :
    CInfFramedDisc (preparedWeakenBoundary b_D hsub) where
  framing := D.framing
  agrees_boundary := D.agrees_boundary
  disjoint_K := D.disjoint_K.mono_right hsub
  locally_injective := D.locally_injective
  extMap := D.extMap
  contMDiff_extMap := D.contMDiff_extMap
  extMap_eq := D.extMap_eq

def swarmW09CUDisc (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool) :
    CInfFramedDisc (swarmW09CCapBdyObs fb k b) :=
  match b with
  | false => p6d1StrengthenDisc (fb.U.meridianA_tubed k) (fb.U.meridianA_tubed_clear k)
  | true => p6d1StrengthenDisc (fb.U.meridianB_tubed k) (fb.U.meridianB_tubed_clear k)

lemma swarmW09CUDisc_core (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool) :
    (swarmW09CUDisc fb k b).core = swarmV5FinalUCore fb k b := by cases b <;> rfl

lemma swarmW09CUDisc_framing (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool)
    (p : StandardHandle) :
    (swarmW09CUDisc fb k b).framing p =
      (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) p := by
  cases b <;> rfl

lemma swarmW09CUDisc_discCoreMap (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool) :
    discCoreMap4D (swarmW09CUDisc fb k b) =
      if b then discCoreMap4D (fb.U.meridianB_tubed k) else discCoreMap4D (fb.U.meridianA_tubed k) := by
  cases b <;> rfl

lemma swarmW09CUDisc_bij (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool)
    (p : StandardHandle) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((swarmW09CUDisc fb k b).extMap (handleToEuc4 p)) ∘
        (swarmW09CUDisc fb k b).extMap) (handleToEuc4 p)) := by
  cases b; exact fb.U.meridianA_tubed_bij k p; exact fb.U.meridianB_tubed_bij k p

/-- Inner-`ball 0 (1/2)` smooth segment-dodging diffeomorphisms and per-hit excision radius caps. -/
structure SwarmW09CM3CapDodgeA1
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre) where
  ψ : fb.B.S3.S.κ → Bool → (Euc 2 ≃ₜ Euc 2)
  ψ_cd : ∀ k b, ContDiff ℝ ∞ (ψ k b) ∧ ContDiff ℝ ∞ (ψ k b).symm
  ψ_fix_outer : ∀ k b (u : Euc 2), (1 / 2 : ℝ) ≤ ‖u‖ → ψ k b u = u ∧ (ψ k b).symm u = u
  ρ_cap_max : fb.B.S3.S.κ → Bool → ClosedD2 → ℝ
  ρ_cap_max_pos : ∀ k b x, 0 < ρ_cap_max k b x

lemma SwarmW09CM3CapDodgeA1.maps_closedD2
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} (dodge : SwarmW09CM3CapDodgeA1 fb pre m2)
    (k : fb.B.S3.S.κ) (b : Bool) (u : ClosedD2) :
    dodge.ψ k b u.1 ∈ ClosedD2 := by
  rw [mem_closedBall_zero_iff]; by_contra hgt; push Not at hgt
  have hge : (1 / 2 : ℝ) ≤ ‖dodge.ψ k b u.1‖ := by linarith
  have hb := (dodge.ψ_fix_outer k b (dodge.ψ k b u.1) hge).2
  rw [(dodge.ψ k b).symm_apply_apply] at hb
  have hu := norm_le_one_of_closedD2 u; rw [hb] at hu; linarith

lemma SwarmW09CM3CapDodgeA1.norm_lt_half_iff
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} (dodge : SwarmW09CM3CapDodgeA1 fb pre m2)
    (k : fb.B.S3.S.κ) (b : Bool) (u : Euc 2) :
    ‖dodge.ψ k b u‖ < 1 / 2 ↔ ‖u‖ < 1 / 2 := by
  constructor
  · intro hlt; by_contra hge; push Not at hge
    rw [(dodge.ψ_fix_outer k b u hge).1] at hlt; linarith
  · intro hlt; by_contra hge; push Not at hge
    have hb := (dodge.ψ_fix_outer k b (dodge.ψ k b u) hge).2
    rw [(dodge.ψ k b).symm_apply_apply] at hb; rw [← hb] at hge; linarith

/-- Complete 3-zone output of confined per-cap piping + central fiber thinning on `SwarmV5FinalM2_A1`. -/
structure SwarmW09CM3PipedCapsA1
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre)
    {ε_tol δ_pole : fb.B.S3.S.κ → ℝ}
    (plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 ε_tol δ_pole)
    (dodge : SwarmW09CM3CapDodgeA1 fb pre m2)
    (δ_seam : fb.B.S3.S.κ → ℝ) where
  D_cap : ∀ k b, CInfFramedDisc (swarmW09CCapBdy fb k b)
  D_cap_bij : ∀ k b (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((D_cap k b).extMap (handleToEuc4 p)) ∘ (D_cap k b).extMap)
      (handleToEuc4 p))
  ρ_exc : ∀ k b, swarmW09CM3HitsOnUA1 m2 k b → ℝ
  c_in : ∀ k b, swarmW09CM3HitsOnUA1 m2 k b → ℝ
  ρ_exc_pos : ∀ k b (h : swarmW09CM3HitsOnUA1 m2 k b), 0 < ρ_exc k b h
  c_in_pos : ∀ k b (h : swarmW09CM3HitsOnUA1 m2 k b), 0 < c_in k b h
  ρ_exc_lt_max : ∀ k b (h : swarmW09CM3HitsOnUA1 m2 k b), ρ_exc k b h < dodge.ρ_cap_max k b h.1.2.1
  seam_small : ∀ k b (h : swarmW09CM3HitsOnUA1 m2 k b), 4 / (c_in k b h * ρ_exc k b h) < δ_seam h.1.1
  ρ_exc_in_half : ∀ k b (h : swarmW09CM3HitsOnUA1 m2 k b),
    Metric.closedBall ((dodge.ψ k b).symm h.1.2.1.1) (ρ_exc k b h) ⊆ Metric.ball (0 : Euc 2) (1 / 2)
  ρ_exc_pw : ∀ k b, Pairwise (fun h₁ h₂ : swarmW09CM3HitsOnUA1 m2 k b =>
    Disjoint
      (Metric.closedBall ((dodge.ψ k b).symm h₁.1.2.1.1) (ρ_exc k b h₁))
      (Metric.closedBall ((dodge.ψ k b).symm h₂.1.2.1.1) (ρ_exc k b h₂)))
  flip_b : ∀ k b, swarmW09CM3HitsOnUA1 m2 k b → Bool
  imgBall : ∀ k b, swarmW09CM3HitsOnUA1 m2 k b → Set M
  imgBall_sub_V : ∀ k b h, imgBall k b h ⊆ plan.V_open h.1.1 (swarmW09CM3HitUToW'A1 h)
  imgBall_sub_W' : ∀ k b h, imgBall k b h ⊆ Set.range (m2.W' h.1.1).framing
  imgBall_avoid_bodyPunc : ∀ k b h m, Disjoint (imgBall k b h)
    ((fb.B.S3.pkg.lift m).model.toThickened.thickening ∪
      Set.range (fb.B.S3.pkg.lift m).punctureCap.disc.framing)
  imgBall_avoid_collar : ∀ k b h m, Disjoint (imgBall k b h)
    (Set.range (fb.B.S3.S.outerCollar m).collarMap)
  imgBall_avoid_outer_meridian : ∀ k b h m c, Disjoint (imgBall k b h)
    (fb.B.S3.pkg.rawMeridianFraming m c '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  imgBall_avoid_foreign_W' : ∀ k b h m, m ≠ h.1.1 →
    Disjoint (imgBall k b h) (Set.range (m2.W' m).core)
  imgBall_avoid_foreign_sym : ∀ k b h m, m ≠ h.1.1 →
    Disjoint (imgBall k b h) (Set.range (m2.sym m).sphere.framing)
  imgBall_avoid_other_g : ∀ k b h (h' : swarmW09CM3HitsOnW'A1 m2 h.1.1),
    h' ≠ swarmW09CM3HitUToW'A1 h →
    Disjoint (imgBall k b h) (Set.range (plan.gSphere h.1.1 h').core)
  imgBall_avoid_other_U : ∀ k b h k' b', (k', b') ≠ (k, b) →
    Disjoint (imgBall k b h) (Set.range (swarmV5FinalUCore fb k' b'))
  outer_eq : ∀ k b (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (D_cap k b).framing p = (swarmW09CUDisc fb k b).framing p
  inner_sub : ∀ k b (p : StandardHandle), ‖(p.1 : Euc 2)‖ < 1 / 2 →
    (D_cap k b).framing p ∈
      ((swarmW09CUDisc fb k b).framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ < 1 / 2}) ∪
      (⋃ h, imgBall k b h) ∪ (⋃ h : swarmW09CM3HitsOnUA1 m2 k b, Set.range (m2.sym h.1.1).sphere.framing)
  whitney_clear : ∀ k b,
    Disjoint (Set.range (D_cap k b).framing) (⋃ l, Set.range (m2.W' l).core)
  core_outer : ∀ k b (x : ClosedD2),
    (∀ h : swarmW09CM3HitsOnUA1 m2 k b, ρ_exc k b h ≤ ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖) →
    (D_cap k b).core x = swarmV5FinalUCore fb k b ⟨dodge.ψ k b x.1, dodge.maps_closedD2 k b x⟩
  coreMap_outer_ev : ∀ k b (x : ClosedD2), ‖x.1‖ < 1 →
    (∀ h : swarmW09CM3HitsOnUA1 m2 k b, ρ_exc k b h < ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖) →
    discCoreMap4D (D_cap k b) =ᶠ[𝓝 x.1] fun z => discCoreMap4D (swarmW09CUDisc fb k b) (dodge.ψ k b z)
  core_tube_mem : ∀ k b (h : swarmW09CM3HitsOnUA1 m2 k b) (x : ClosedD2),
    1 / 2 * ρ_exc k b h ≤ ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖ →
    ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖ < ρ_exc k b h →
    (D_cap k b).core x ∈ imgBall k b h
  core_tube_inj : ∀ k b (h : swarmW09CM3HitsOnUA1 m2 k b),
    Set.InjOn (D_cap k b).core
      {x : ClosedD2 | 1 / 2 * ρ_exc k b h ≤ ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖ ∧
        ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖ < ρ_exc k b h}
  core_tube_disj_own_outer : ∀ k b (h : swarmW09CM3HitsOnUA1 m2 k b) (x₁ x₂ : ClosedD2),
    1 / 2 * ρ_exc k b h ≤ ‖x₁.1 - (dodge.ψ k b).symm h.1.2.1.1‖ →
    ‖x₁.1 - (dodge.ψ k b).symm h.1.2.1.1‖ < ρ_exc k b h →
    (∀ h' : swarmW09CM3HitsOnUA1 m2 k b, ρ_exc k b h' ≤ ‖x₂.1 - (dodge.ψ k b).symm h'.1.2.1.1‖) →
    (D_cap k b).core x₁ ≠ (D_cap k b).core x₂
  core_tube_disj_own_inner : ∀ k b (h : swarmW09CM3HitsOnUA1 m2 k b) (x₁ x₂ : ClosedD2),
    1 / 2 * ρ_exc k b h ≤ ‖x₁.1 - (dodge.ψ k b).symm h.1.2.1.1‖ →
    ‖x₁.1 - (dodge.ψ k b).symm h.1.2.1.1‖ < ρ_exc k b h →
    ‖x₂.1 - (dodge.ψ k b).symm h.1.2.1.1‖ < 1 / 2 * ρ_exc k b h →
    (D_cap k b).core x₁ ≠ (D_cap k b).core x₂
  core_inner : ∀ k b (h : swarmW09CM3HitsOnUA1 m2 k b) (x : ClosedD2),
    ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖ ≤ 1 / 2 * ρ_exc k b h →
    (D_cap k b).core x = (m2.sym h.1.1).sphere.parallelPushoff
      (plan.vOff h.1.1 (swarmW09CM3HitUToW'A1 h))
      (swarmW12SphereFlipHomeo (plan.u_g h.1.1 (swarmW09CM3HitUToW'A1 h)) (flip_b k b h)
        (swarmW10StereoAtInv (plan.u_g h.1.1 (swarmW09CM3HitUToW'A1 h))
          (c_in k b h • (x.1 - (dodge.ψ k b).symm h.1.2.1.1))))
  coreMap_inner_ev : ∀ k b (h : swarmW09CM3HitsOnUA1 m2 k b) (x : ClosedD2),
    ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖ < 1 / 2 * ρ_exc k b h →
    discCoreMap4D (D_cap k b) =ᶠ[𝓝 x.1] fun z : Euc 2 =>
      (m2.sym h.1.1).sphere.extMap
        ((swarmW12SphereFlipHomeo (plan.u_g h.1.1 (swarmW09CM3HitUToW'A1 h)) (flip_b k b h)
          (swarmW10StereoAtInv (plan.u_g h.1.1 (swarmW09CM3HitUToW'A1 h))
            (c_in k b h • (z - (dodge.ψ k b).symm h.1.2.1.1)))).1,
         (plan.vOff h.1.1 (swarmW09CM3HitUToW'A1 h)).1)

private lemma p6d1_exists_C_avoid_A1
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {ε_tol δ_pole : fb.B.S3.S.κ → ℝ}
    (plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 ε_tol δ_pole)
    (k : fb.B.S3.S.κ) (b : Bool) (h : swarmW09CM3HitsOnUA1 m2 k b) :
    let l := h.1.1
    let hW := swarmW09CM3HitUToW'A1 h
    ∃ C_avoid : Set M, IsCompact C_avoid ∧
      Disjoint (discCoreMap4D (m2.W' l) '' (plan.Φ l hW '' OpenD2)) C_avoid ∧
      (∀ B ⊆ Set.range (m2.W' l).framing, Disjoint B C_avoid →
        (∀ m, Disjoint B ((fb.B.S3.pkg.lift m).model.toThickened.thickening ∪
          Set.range (fb.B.S3.pkg.lift m).punctureCap.disc.framing)) ∧
        (∀ m, Disjoint B (Set.range (fb.B.S3.S.outerCollar m).collarMap)) ∧
        (∀ m c, Disjoint B (fb.B.S3.pkg.rawMeridianFraming m c ''
          {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})) ∧
        (∀ m, m ≠ l → Disjoint B (Set.range (m2.W' m).core)) ∧
        (∀ m, m ≠ l → Disjoint B (Set.range (m2.sym m).sphere.framing)) ∧
        (∀ h' : swarmW09CM3HitsOnW'A1 m2 l, h' ≠ hW →
          Disjoint B (Set.range (plan.gSphere l h').core)) ∧
        (∀ k' b', (k', b') ≠ (k, b) → Disjoint B (Set.range (swarmV5FinalUCore fb k' b')))) := by
  classical
  intro l hW
  let S_bp : Set M := ⋃ m, (fb.B.S3.pkg.lift m).model.toThickened.thickening ∪
    Set.range (fb.B.S3.pkg.lift m).punctureCap.disc.framing
  let S_col : Set M := ⋃ m, Set.range (fb.B.S3.S.outerCollar m).collarMap
  let S_om : Set M := ⋃ m, (fb.B.S3.pkg.rawMeridianFraming m false ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∪
    (fb.B.S3.pkg.rawMeridianFraming m true ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  let S_fW : Set M := ⋃ m : {m // m ≠ l}, Set.range (m2.W' m.1).core
  let S_fS : Set M := ⋃ m : {m // m ≠ l}, Set.range (m2.sym m.1).sphere.framing
  let S_og : Set M := ⋃ h' : {h' : swarmW09CM3HitsOnW'A1 m2 l // h' ≠ hW},
    Set.range (plan.gSphere l h'.1).core
  let S_oU : Set M := ⋃ k' : fb.B.S3.S.κ,
    (if (k', false) ≠ (k, b) then Set.range (swarmV5FinalUCore fb k' false) else ∅) ∪
    (if (k', true) ≠ (k, b) then Set.range (swarmV5FinalUCore fb k' true) else ∅)
  have hS_bp : IsClosed S_bp :=
    (fb.B.S3.pkg.CC.locally_finite.subset fb.B.S3.pkg.body_and_puncture_subset_imgBall).isClosed_iUnion
      fun m => ((fb.B.S3.pkg.lift m).model.toThickened.isCompact_thickening.union
        (isCompact_range (fb.B.S3.pkg.lift m).punctureCap.disc.framing.continuous)).isClosed
  have hS_col : IsClosed S_col := by
    have hAnnulus : IsCompact (outerCollarAnnulus : Set StandardHandle) :=
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
    let _ : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnnulus
    exact fb.B.S3.S.outerCollar_lf.isClosed_iUnion fun m =>
      (isCompact_range (fb.B.S3.S.outerCollar m).isEmbedding.continuous).isClosed
  have hS_om : IsClosed S_om := by
    have hlf : LocallyFinite (fun m =>
        (fb.B.S3.pkg.rawMeridianFraming m false '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∪
        (fb.B.S3.pkg.rawMeridianFraming m true '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})) :=
      fb.B.S3.pkg.CC.locally_finite.subset fun m => Set.union_subset
        ((Set.image_subset_range _ _).trans (fb.B.S3.pkg.rawMeridianFraming_subset_imgBall m false))
        ((Set.image_subset_range _ _).trans (fb.B.S3.pkg.rawMeridianFraming_subset_imgBall m true))
    have hcpt_half : IsCompact {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} :=
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
    exact hlf.isClosed_iUnion fun m =>
      ((hcpt_half.image (fb.B.S3.pkg.rawMeridianFraming m false).continuous).union
       (hcpt_half.image (fb.B.S3.pkg.rawMeridianFraming m true).continuous)).isClosed
  have hS_fW : IsClosed S_fW :=
    (m2.hW'_lf.comp_injective Subtype.val_injective).subset (fun m => (m2.W' m.1).range_core_subset)
      |>.isClosed_iUnion fun m => (isCompact_range (m2.W' m.1).core.continuous).isClosed
  have hS_fS : IsClosed S_fS :=
    ((swarmV5FinalM3_A1_sym_lf m2).comp_injective Subtype.val_injective).isClosed_iUnion fun m =>
      (isCompact_range (m2.sym m.1).sphere.framing.continuous).isClosed
  have hS_og : IsClosed S_og := by
    let _ : Fintype (swarmW09CM3HitsOnW'A1 m2 l) := (swarmV5FinalM3_A1_hits_on_W'_finite m2 l).fintype
    exact isClosed_iUnion_of_finite fun h' =>
      (isCompact_range (plan.gSphere l h'.1).core.continuous).isClosed
  have hS_oU : IsClosed S_oU := by
    have hlf : LocallyFinite (fun k' =>
        (if (k', false) ≠ (k, b) then Set.range (swarmV5FinalUCore fb k' false) else ∅) ∪
        (if (k', true) ≠ (k, b) then Set.range (swarmV5FinalUCore fb k' true) else ∅)) :=
      fb.U.transverse_lf.subset fun k' => Set.union_subset
        (by split_ifs
            · exact (fb.U.meridianA_tubed k').range_core_subset.trans
                (Set.subset_union_right.trans Set.subset_union_left)
            · exact Set.empty_subset _)
        (by split_ifs
            · exact (fb.U.meridianB_tubed k').range_core_subset.trans Set.subset_union_right
            · exact Set.empty_subset _)
    exact hlf.isClosed_iUnion fun k' => IsClosed.union
      (by split_ifs; exact (isCompact_range (swarmV5FinalUCore fb k' false).continuous).isClosed; exact isClosed_empty)
      (by split_ifs; exact (isCompact_range (swarmV5FinalUCore fb k' true).continuous).isClosed; exact isClosed_empty)
  let S_all : Set M := S_bp ∪ S_col ∪ S_om ∪ S_fW ∪ S_fS ∪ S_og ∪ S_oU
  have hS_cl : IsClosed S_all :=
    (((((hS_bp.union hS_col).union hS_om).union hS_fW).union hS_fS).union hS_og).union hS_oU
  have hsub_cl : discCoreMap4D (m2.W' l) '' (plan.Φ l hW '' OpenD2) ⊆
      discCoreMap4D (m2.W' l) '' (plan.Φ l hW '' ClosedD2) :=
    Set.image_mono (Set.image_mono Metric.ball_subset_closedBall)
  refine ⟨Set.range (m2.W' l).framing ∩ S_all,
    (isCompact_range (m2.W' l).framing.continuous).inter_right hS_cl, ?_, ?_⟩
  · refine Disjoint.mono hsub_cl Set.inter_subset_right ?_
    rw [Set.disjoint_left]; intro q hq
    rintro ((((((hm | hm) | hm) | hm) | hm) | hm) | hm)
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hm; exact Set.disjoint_left.mp (plan.Φ_avoid_bodyPunc l hW m) hq hm
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hm; exact Set.disjoint_left.mp (plan.Φ_avoid_collar l hW m) hq hm
    · obtain ⟨m, hm | hm⟩ := mem_iUnion.mp hm
      · exact Set.disjoint_left.mp (plan.Φ_avoid_outer_meridian l hW m false) hq hm
      · exact Set.disjoint_left.mp (plan.Φ_avoid_outer_meridian l hW m true) hq hm
    · obtain ⟨⟨m, hml⟩, hm⟩ := mem_iUnion.mp hm
      exact Set.disjoint_left.mp (plan.Φ_avoid_foreign_W' l hW m hml) hq hm
    · obtain ⟨⟨m, hml⟩, hm⟩ := mem_iUnion.mp hm
      exact Set.disjoint_left.mp (plan.Φ_avoid_foreign_sym l hW m hml) hq hm
    · obtain ⟨⟨h', hh'⟩, w, rfl⟩ := mem_iUnion.mp hm
      rw [plan.gSphere_core] at hq; exact hh' (plan.Φ_only_g l hW h' w hq).1
    · obtain ⟨k', hm | hm⟩ := mem_iUnion.mp hm
      · split_ifs at hm with hne
        · obtain ⟨x, rfl⟩ := hm; obtain ⟨rfl, rfl, _⟩ := plan.Φ_only_U l hW k' false x hq; exact hne rfl
        · exact hm.elim
      · split_ifs at hm with hne
        · obtain ⟨x, rfl⟩ := hm; obtain ⟨rfl, rfl, _⟩ := plan.Φ_only_U l hW k' true x hq; exact hne rfl
        · exact hm.elim
  · intro B hBW hdisj
    have hBS : Disjoint B S_all := Set.disjoint_left.mpr fun q hqB hqS =>
      Set.disjoint_left.mp hdisj hqB ⟨hBW hqB, hqS⟩
    refine ⟨
      fun m => hBS.mono_right (fun q hq => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨m, hq⟩))))))),
      fun m => hBS.mono_right (fun q hq => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, hq⟩))))))),
      fun m c => hBS.mono_right (fun q hq => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, by cases c; exact Or.inl hq; exact Or.inr hq⟩)))))),
      fun m hml => hBS.mono_right (fun q hq => Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨m, hml⟩, hq⟩))))),
      fun m hml => hBS.mono_right (fun q hq => Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨m, hml⟩, hq⟩)))),
      fun h' hh' => hBS.mono_right (fun q hq => Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨h', hh'⟩, hq⟩))),
      fun k' b' hne => hBS.mono_right (fun q hq => Or.inr (mem_iUnion.mpr ⟨k', by
        cases b'
        · exact Or.inl (by simp [hne, hq])
        · exact Or.inr (by simp [hne, hq])⟩))⟩

set_option maxHeartbeats 3200000 in
private theorem p6d1_pipe_single_cap_A1
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre)
    {ε_tol δ_pole : fb.B.S3.S.κ → ℝ}
    (plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 ε_tol δ_pole)
    (dodge : SwarmW09CM3CapDodgeA1 fb pre m2)
    (δ_seam : fb.B.S3.S.κ → ℝ) (hδ_seam : ∀ l, 0 < δ_seam l)
    (k : fb.B.S3.S.κ) (b : Bool) :
    ∃ (D_cap : CInfFramedDisc (swarmW09CCapBdy fb k b))
      (ρ_exc : swarmW09CM3HitsOnUA1 m2 k b → ℝ)
      (c_in : swarmW09CM3HitsOnUA1 m2 k b → ℝ)
      (flip_b : swarmW09CM3HitsOnUA1 m2 k b → Bool)
      (imgBall : swarmW09CM3HitsOnUA1 m2 k b → Set M),
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_cap.extMap (handleToEuc4 p)) ∘ D_cap.extMap) (handleToEuc4 p))) ∧
      (∀ h : swarmW09CM3HitsOnUA1 m2 k b, 0 < ρ_exc h) ∧
      (∀ h : swarmW09CM3HitsOnUA1 m2 k b, 0 < c_in h) ∧
      (∀ h : swarmW09CM3HitsOnUA1 m2 k b, ρ_exc h < dodge.ρ_cap_max k b h.1.2.1) ∧
      (∀ h : swarmW09CM3HitsOnUA1 m2 k b, 4 / (c_in h * ρ_exc h) < δ_seam h.1.1) ∧
      (∀ h : swarmW09CM3HitsOnUA1 m2 k b, Metric.closedBall ((dodge.ψ k b).symm h.1.2.1.1) (ρ_exc h) ⊆ Metric.ball (0 : Euc 2) (1 / 2)) ∧
      Pairwise (fun h₁ h₂ : swarmW09CM3HitsOnUA1 m2 k b =>
        Disjoint (Metric.closedBall ((dodge.ψ k b).symm h₁.1.2.1.1) (ρ_exc h₁))
                 (Metric.closedBall ((dodge.ψ k b).symm h₂.1.2.1.1) (ρ_exc h₂))) ∧
      (∀ h, imgBall h ⊆ plan.V_open h.1.1 (swarmW09CM3HitUToW'A1 h)) ∧
      (∀ h, imgBall h ⊆ Set.range (m2.W' h.1.1).framing) ∧
      (∀ h m, Disjoint (imgBall h) ((fb.B.S3.pkg.lift m).model.toThickened.thickening ∪
        Set.range (fb.B.S3.pkg.lift m).punctureCap.disc.framing)) ∧
      (∀ h m, Disjoint (imgBall h) (Set.range (fb.B.S3.S.outerCollar m).collarMap)) ∧
      (∀ h m c, Disjoint (imgBall h) (fb.B.S3.pkg.rawMeridianFraming m c ''
        {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})) ∧
      (∀ h m, m ≠ h.1.1 → Disjoint (imgBall h) (Set.range (m2.W' m).core)) ∧
      (∀ h m, m ≠ h.1.1 → Disjoint (imgBall h) (Set.range (m2.sym m).sphere.framing)) ∧
      (∀ h (h' : swarmW09CM3HitsOnW'A1 m2 h.1.1), h' ≠ swarmW09CM3HitUToW'A1 h →
        Disjoint (imgBall h) (Set.range (plan.gSphere h.1.1 h').core)) ∧
      (∀ h k' b', (k', b') ≠ (k, b) → Disjoint (imgBall h) (Set.range (swarmV5FinalUCore fb k' b'))) ∧
      (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        D_cap.framing p = (swarmW09CUDisc fb k b).framing p) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ < 1 / 2 →
        D_cap.framing p ∈
          ((swarmW09CUDisc fb k b).framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ < 1 / 2}) ∪
          (⋃ h, imgBall h) ∪ (⋃ h : swarmW09CM3HitsOnUA1 m2 k b, Set.range (m2.sym h.1.1).sphere.framing)) ∧
      Disjoint (Set.range D_cap.framing) (⋃ l, Set.range (m2.W' l).core) ∧
      (∀ x : ClosedD2, (∀ h, ρ_exc h ≤ ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖) →
        D_cap.core x = swarmV5FinalUCore fb k b ⟨dodge.ψ k b x.1, dodge.maps_closedD2 k b x⟩) ∧
      (∀ x : ClosedD2, ‖x.1‖ < 1 → (∀ h, ρ_exc h < ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖) →
        discCoreMap4D D_cap =ᶠ[𝓝 x.1] fun z => discCoreMap4D (swarmW09CUDisc fb k b) (dodge.ψ k b z)) ∧
      (∀ h (x : ClosedD2),
        1 / 2 * ρ_exc h ≤ ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖ →
        ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖ < ρ_exc h → D_cap.core x ∈ imgBall h) ∧
      (∀ h, Set.InjOn D_cap.core {x : ClosedD2 |
        1 / 2 * ρ_exc h ≤ ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖ ∧
        ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖ < ρ_exc h}) ∧
      (∀ h (x₁ x₂ : ClosedD2),
        1 / 2 * ρ_exc h ≤ ‖x₁.1 - (dodge.ψ k b).symm h.1.2.1.1‖ →
        ‖x₁.1 - (dodge.ψ k b).symm h.1.2.1.1‖ < ρ_exc h →
        (∀ h', ρ_exc h' ≤ ‖x₂.1 - (dodge.ψ k b).symm h'.1.2.1.1‖) → D_cap.core x₁ ≠ D_cap.core x₂) ∧
      (∀ h (x₁ x₂ : ClosedD2),
        1 / 2 * ρ_exc h ≤ ‖x₁.1 - (dodge.ψ k b).symm h.1.2.1.1‖ →
        ‖x₁.1 - (dodge.ψ k b).symm h.1.2.1.1‖ < ρ_exc h →
        ‖x₂.1 - (dodge.ψ k b).symm h.1.2.1.1‖ < 1 / 2 * ρ_exc h → D_cap.core x₁ ≠ D_cap.core x₂) ∧
      (∀ h (x : ClosedD2), ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖ ≤ 1 / 2 * ρ_exc h →
        D_cap.core x = (m2.sym h.1.1).sphere.parallelPushoff
          (plan.vOff h.1.1 (swarmW09CM3HitUToW'A1 h))
          (swarmW12SphereFlipHomeo (plan.u_g h.1.1 (swarmW09CM3HitUToW'A1 h)) (flip_b h)
            (swarmW10StereoAtInv (plan.u_g h.1.1 (swarmW09CM3HitUToW'A1 h))
              (c_in h • (x.1 - (dodge.ψ k b).symm h.1.2.1.1))))) ∧
      (∀ h (x : ClosedD2), ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖ < 1 / 2 * ρ_exc h →
        discCoreMap4D D_cap =ᶠ[𝓝 x.1] fun z : Euc 2 =>
          (m2.sym h.1.1).sphere.extMap
            ((swarmW12SphereFlipHomeo (plan.u_g h.1.1 (swarmW09CM3HitUToW'A1 h)) (flip_b h)
              (swarmW10StereoAtInv (plan.u_g h.1.1 (swarmW09CM3HitUToW'A1 h))
                (c_in h • (z - (dodge.ψ k b).symm h.1.2.1.1)))).1,
             (plan.vOff h.1.1 (swarmW09CM3HitUToW'A1 h)).1)) := by
  classical
  let U_kb := swarmW09CUDisc fb k b
  let ψ := dodge.ψ k b
  let D₀ : CInfFramedDisc (swarmW09CCapBdyObs fb k b) :=
    swarmW10_disc_precomp_diffeo U_kb ψ (dodge.ψ_cd k b).1 (dodge.ψ_cd k b).2
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (dodge.ψ_fix_outer k b)
  have hD₀_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D₀.extMap (handleToEuc4 p)) ∘ D₀.extMap) (handleToEuc4 p)) :=
    swarmW10_disc_precomp_diffeo_bij U_kb (swarmW09CUDisc_bij fb k b) ψ
      (dodge.ψ_cd k b).1 (dodge.ψ_cd k b).2 (by norm_num) (dodge.ψ_fix_outer k b)
  have hD₀_coreMap : discCoreMap4D D₀ = fun z => discCoreMap4D U_kb (ψ z) := by
    funext z; change U_kb.extMap (euc2ProdToEuc4 (ψ (euc4ToEuc2Prod (euc2ProdToEuc4 (z, 0))).1,
      (euc4ToEuc2Prod (euc2ProdToEuc4 (z, 0))).2)) = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
  have hD₀_core : ∀ x : ClosedD2, D₀.core x =
      swarmV5FinalUCore fb k b ⟨ψ x.1, dodge.maps_closedD2 k b x⟩ := fun x => by
    rw [← swarmW09CUDisc_core fb k b]; rfl
  have hD₀_outer : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      D₀.framing p = U_kb.framing p := fun p hp => by
    change U_kb.framing (⟨ψ p.1.1, _⟩, p.2) = U_kb.framing p
    congr 1; exact Prod.ext (Subtype.ext (dodge.ψ_fix_outer k b p.1.1 hp).1) rfl
  have hD₀_inner : ∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ < 1 / 2 →
      D₀.framing p ∈ U_kb.framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ < 1 / 2} := fun p hp =>
    ⟨(⟨ψ p.1.1, dodge.maps_closedD2 k b p.1⟩, p.2),
      (dodge.norm_lt_half_iff k b p.1.1).mpr hp, rfl⟩
  let H := swarmW09CM3HitsOnUA1 m2 k b
  have hH_fin : H.Finite := swarmV5FinalM3_A1_hits_on_U_finite m2 k b
  let _ : Fintype H := hH_fin.fintype
  let r_n : ℕ := Fintype.card H
  let eU : Fin r_n ≃ H := (Fintype.equivFin H).symm
  let ctr : Fin r_n → Euc 2 := fun s => ψ.symm (eU s).1.2.1.1
  have hctr_lt : ∀ s, ‖ctr s‖ < 1 / 2 := fun s => by
    rw [← dodge.norm_lt_half_iff k b (ctr s), show ψ (ctr s) = (eU s).1.2.1.1 from ψ.apply_symm_apply _]
    exact m2.cap_whitney_hit_lt_half k (eU s).1.1 b (eU s).1.2.1 (eU s).1.2.2 (eU s).2
  have hctr_inj : Function.Injective ctr := fun s₁ s₂ hs => by
    apply eU.injective; apply Subtype.ext
    have hx : (eU s₁).1.2.1 = (eU s₂).1.2.1 := Subtype.ext (ψ.symm.injective hs)
    have hWW : (m2.W' (eU s₁).1.1).core (eU s₁).1.2.2 = (m2.W' (eU s₂).1.1).core (eU s₂).1.2.2 :=
      (eU s₁).2.symm.trans (hx ▸ (eU s₂).2)
    have hly : ((eU s₁).1.1, (eU s₁).1.2.2) = ((eU s₂).1.1, (eU s₂).1.2.2) := by
      by_contra hne
      exact m2.cap_avoid_W'_dp k b (eU s₁).1.2.1 (eU s₁).1.1 (eU s₂).1.1
        (eU s₁).1.2.2 (eU s₂).1.2.2 hne hWW (eU s₁).2
    exact Prod.ext (Prod.mk.inj hly).1 (Prod.ext hx (Prod.mk.inj hly).2)
  have hbud_ex : ∀ s : Fin r_n, ∃ ρ : ℝ, 0 < ρ ∧ ρ < dodge.ρ_cap_max k b (eU s).1.2.1 ∧
      Metric.closedBall (ctr s) ρ ⊆ Metric.ball (0 : Euc 2) (1 / 2) ∧
      ‖ctr s‖ + ρ < 1 / 2 ∧
      ∀ t : Fin r_n, t ≠ s → ρ < dist (ctr s) (ctr t) / 3 := fun s => by
    let init := min ((1 / 2 - ‖ctr s‖) / 2) (dodge.ρ_cap_max k b (eU s).1.2.1 / 2)
    have hinit : 0 < init := lt_min (by linarith [hctr_lt s]) (half_pos (dodge.ρ_cap_max_pos k b _))
    obtain ⟨m, hm_pos, hm_le, hm_all⟩ := swarmV5Seal_finset_fold_min_pos init
      (fun t : {t : Fin r_n // t ≠ s} => dist (ctr s) (ctr t.1) / 4) hinit
      (fun t => by have := dist_pos.mpr (fun h => t.2 (hctr_inj h).symm); linarith)
    have hm_half : ‖ctr s‖ + m < 1 / 2 := by
      have h2 : m ≤ (1 / 2 - ‖ctr s‖) / 2 := hm_le.trans (min_le_left _ _)
      linarith [hctr_lt s]
    refine ⟨m, hm_pos, lt_of_le_of_lt (hm_le.trans (min_le_right _ _)) (half_lt_self (dodge.ρ_cap_max_pos k b _)),
      fun u hu => mem_ball_zero_iff.mpr (by
        have h1 : ‖u - ctr s‖ ≤ m := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
        have h3 : ‖u‖ ≤ ‖ctr s‖ + ‖u - ctr s‖ := by simpa using norm_add_le (ctr s) (u - ctr s)
        linarith),
      hm_half,
      fun t hts => lt_of_le_of_lt (hm_all ⟨t, hts⟩) (by
        have := dist_pos.mpr (fun h => hts (hctr_inj h).symm); linarith)⟩
  choose ρ_bud hρb_pos hρb_max hρb_half hρb_sum hρb_sep using hbud_ex
  have hρb_pw : Pairwise (fun s₁ s₂ =>
      Disjoint (Metric.closedBall (ctr s₁) (ρ_bud s₁)) (Metric.closedBall (ctr s₂) (ρ_bud s₂))) := by
    intro s₁ s₂ hne; rw [Set.disjoint_left]; intro u hu1 hu2
    have d1 : dist u (ctr s₁) ≤ ρ_bud s₁ := Metric.mem_closedBall.mp hu1
    have d2 : dist u (ctr s₂) ≤ ρ_bud s₂ := Metric.mem_closedBall.mp hu2
    have h1 := hρb_sep s₁ s₂ hne.symm
    have h2 := hρb_sep s₂ s₁ hne
    rw [dist_comm (ctr s₂) (ctr s₁)] at h2
    have htri := dist_triangle (ctr s₁) u (ctr s₂)
    rw [dist_comm (ctr s₁) u] at htri; linarith [dist_nonneg (x := ctr s₁) (y := ctr s₂)]
  let Inv : ∀ n : ℕ, n ≤ r_n → Prop := fun n _ =>
    ∃ (D : CInfFramedDisc (swarmW09CCapBdyObs fb k b))
      (ρ_s : ∀ s : Fin r_n, s.1 < n → ℝ)
      (c_s : ∀ s : Fin r_n, s.1 < n → ℝ)
      (fl_s : ∀ s : Fin r_n, s.1 < n → Bool)
      (ib_s : ∀ s : Fin r_n, s.1 < n → Set M),
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p))) ∧
      (∀ s hs, 0 < ρ_s s hs ∧ ρ_s s hs < ρ_bud s) ∧
      (∀ s hs, 0 < c_s s hs ∧ 4 / (c_s s hs * ρ_s s hs) < δ_seam (eU s).1.1) ∧
      (∀ s hs, ib_s s hs ⊆ plan.V_open (eU s).1.1 (swarmW09CM3HitUToW'A1 (eU s))) ∧
      (∀ s hs, ib_s s hs ⊆ Set.range (m2.W' (eU s).1.1).framing) ∧
      (∀ s hs m, Disjoint (ib_s s hs) ((fb.B.S3.pkg.lift m).model.toThickened.thickening ∪
        Set.range (fb.B.S3.pkg.lift m).punctureCap.disc.framing)) ∧
      (∀ s hs m, Disjoint (ib_s s hs) (Set.range (fb.B.S3.S.outerCollar m).collarMap)) ∧
      (∀ s hs m c, Disjoint (ib_s s hs) (fb.B.S3.pkg.rawMeridianFraming m c ''
        {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})) ∧
      (∀ s hs m, m ≠ (eU s).1.1 → Disjoint (ib_s s hs) (Set.range (m2.W' m).core)) ∧
      (∀ s hs m, m ≠ (eU s).1.1 → Disjoint (ib_s s hs) (Set.range (m2.sym m).sphere.framing)) ∧
      (∀ s hs h', h' ≠ swarmW09CM3HitUToW'A1 (eU s) →
        Disjoint (ib_s s hs) (Set.range (plan.gSphere (eU s).1.1 h').core)) ∧
      (∀ s hs k' b', (k', b') ≠ (k, b) →
        Disjoint (ib_s s hs) (Set.range (swarmV5FinalUCore fb k' b'))) ∧
      (∀ p : StandardHandle, (∀ s (_ : s.1 < n), ρ_bud s ≤ ‖p.1.1 - ctr s‖) →
        D.framing p = D₀.framing p) ∧
      (∀ p : StandardHandle, ‖p.1.1‖ < 1 / 2 →
        D.framing p ∈ (U_kb.framing '' {q : StandardHandle | ‖q.1.1‖ < 1 / 2}) ∪
          (⋃ (s : Fin r_n) (hs : s.1 < n), ib_s s hs) ∪
          (⋃ (s : Fin r_n) (_ : s.1 < n), Set.range (m2.sym (eU s).1.1).sphere.framing)) ∧
      (∀ x : ClosedD2, (∀ s hs, ρ_s s hs ≤ ‖x.1 - ctr s‖) → D.core x = D₀.core x) ∧
      (∀ x : ClosedD2, ‖x.1‖ < 1 → (∀ s hs, ρ_s s hs < ‖x.1 - ctr s‖) →
        discCoreMap4D D =ᶠ[𝓝 x.1] discCoreMap4D D₀) ∧
      (∀ s hs (x : ClosedD2), 1 / 2 * ρ_s s hs ≤ ‖x.1 - ctr s‖ → ‖x.1 - ctr s‖ < ρ_s s hs →
        D.core x ∈ ib_s s hs ∧ D.core x ∉ Set.range (m2.W' (eU s).1.1).core) ∧
      (∀ s hs, Set.InjOn D.core {x : ClosedD2 |
        1 / 2 * ρ_s s hs ≤ ‖x.1 - ctr s‖ ∧ ‖x.1 - ctr s‖ < ρ_s s hs}) ∧
      (∀ s hs (x₁ x₂ : ClosedD2), 1 / 2 * ρ_s s hs ≤ ‖x₁.1 - ctr s‖ → ‖x₁.1 - ctr s‖ < ρ_s s hs →
        (∀ t ht, ρ_s t ht ≤ ‖x₂.1 - ctr t‖) → D.core x₁ ≠ D.core x₂) ∧
      (∀ s hs (x₁ x₂ : ClosedD2), 1 / 2 * ρ_s s hs ≤ ‖x₁.1 - ctr s‖ → ‖x₁.1 - ctr s‖ < ρ_s s hs →
        ‖x₂.1 - ctr s‖ < 1 / 2 * ρ_s s hs → D.core x₁ ≠ D.core x₂) ∧
      (∀ s hs (x : ClosedD2), ‖x.1 - ctr s‖ ≤ 1 / 2 * ρ_s s hs →
        D.core x = (plan.gSphere (eU s).1.1 (swarmW09CM3HitUToW'A1 (eU s))).core
          (swarmW12SphereFlipHomeo (plan.u_g (eU s).1.1 (swarmW09CM3HitUToW'A1 (eU s))) (fl_s s hs)
            (swarmW10StereoAtInv (plan.u_g (eU s).1.1 (swarmW09CM3HitUToW'A1 (eU s)))
              (c_s s hs • (x.1 - ctr s))))) ∧
      (∀ s hs (x : ClosedD2), ‖x.1 - ctr s‖ < 1 / 2 * ρ_s s hs →
        discCoreMap4D D =ᶠ[𝓝 x.1] fun z : Euc 2 =>
          (plan.gSphere (eU s).1.1 (swarmW09CM3HitUToW'A1 (eU s))).core
            (swarmW12SphereFlipHomeo (plan.u_g (eU s).1.1 (swarmW09CM3HitUToW'A1 (eU s))) (fl_s s hs)
              (swarmW10StereoAtInv (plan.u_g (eU s).1.1 (swarmW09CM3HitUToW'A1 (eU s)))
                (c_s s hs • (z - ctr s)))))
  have hInv : ∀ n (hn : n ≤ r_n), Inv n hn := by
    intro n; induction n with
    | zero =>
      intro _
      refine ⟨D₀, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim,
        fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim, hD₀_bij,
        fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim,
        fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim,
        fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim,
        fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim,
        fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim,
        fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl,
        fun p hp => Or.inl (Or.inl (hD₀_inner p hp)),
        fun _ _ => rfl, fun _ _ _ => Filter.EventuallyEq.rfl,
        fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim,
        fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim,
        fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      intro hn
      obtain ⟨D, ρ_s, c_s, fl_s, ib_s, hDbij, hρb, hcs, hibV, hibW, hibBP, hibCol, hibOM, hibFW,
        hibFS, hibOG, hibOU, hDout, hDin, hDco, hDcmev, hDtm, hDtinj, hDtou, hDtin,
        hDci, hDciev⟩ := ih (Nat.le_of_succ_le hn)
      let cur : Fin r_n := ⟨n, hn⟩
      let hc := eU cur
      let l := hc.1.1
      let hW := swarmW09CM3HitUToW'A1 hc
      let g := plan.gSphere l hW
      have hcur_out : ∀ s (hs : s.1 < n), ρ_bud s < ‖ctr cur - ctr s‖ := fun s hs => by
        have hne : cur ≠ s := fun h => by have := congrArg Fin.val h; dsimp only [cur] at this; omega
        have hsep := hρb_sep s cur hne
        rw [dist_comm, dist_eq_norm] at hsep
        have hpos : 0 < dist (ctr s) (ctr cur) := dist_pos.mpr (fun h => hne (hctr_inj h).symm)
        rw [dist_comm, dist_eq_norm] at hpos; linarith
      let y_cur : ClosedD2 := ⟨ctr cur, mem_closedBall_zero_iff.mpr (by linarith [hctr_lt cur])⟩
      have hcur_ev : discCoreMap4D D =ᶠ[𝓝 (ctr cur)] discCoreMap4D D₀ :=
        hDcmev y_cur (by linarith [hctr_lt cur])
          (fun s hs => (hρb s hs).2.trans (hcur_out s hs))
      have hDF_eq : D.core y_cur = discCoreMap4D (m2.W' l) (plan.Φ l hW (plan.xs_arc l hW)) := by
        rw [← discCoreMap4D_eq_core D y_cur, hcur_ev.eq_of_nhds, hD₀_coreMap]; dsimp only
        rw [plan.Φ_xs, show ψ (ctr cur) = hc.1.2.1.1 from ψ.apply_symm_apply _,
          discCoreMap4D_eq_core U_kb hc.1.2.1, swarmW09CUDisc_core,
          discCoreMap4D_eq_core (m2.W' l) hc.1.2.2]
        exact hc.2
      have hU_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D U_kb) :=
        U_kb.contMDiff_extMap.comp
          (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
      have hDF_tr : manifoldTransverseSign4D P.orient (discCoreMap4D D) (discCoreMap4D (m2.W' l))
          y_cur.1 (plan.Φ l hW (plan.xs_arc l hW)) ≠ 0 := by
        rw [swarmV5FinalM3_sign_congr_nhds P.orient hcur_ev Filter.EventuallyEq.rfl, hD₀_coreMap, plan.Φ_xs]
        refine swarmW09C_transverse_precomp_left P.orient hU_sm ψ
          (dodge.ψ_cd k b).1 (dodge.ψ_cd k b).2 (ctr cur) hc.1.2.2.1 ?_ ?_
        · rw [show ψ (ctr cur) = hc.1.2.1.1 from ψ.apply_symm_apply _,
            discCoreMap4D_eq_core U_kb hc.1.2.1, swarmW09CUDisc_core,
            discCoreMap4D_eq_core (m2.W' l) hc.1.2.2]; exact hc.2
        · rw [show ψ (ctr cur) = hc.1.2.1.1 from ψ.apply_symm_apply _, swarmW09CUDisc_discCoreMap]
          exact m2.cap_whitney_transverse k l b hc.1.2.1 hc.1.2.2
      have hD_only : ∀ x : ClosedD2, D.core x ∈ discCoreMap4D (m2.W' l) '' (plan.Φ l hW '' OpenD2) →
          x = y_cur := fun x hx => Subtype.ext <| by
        have hx_cl : D.core x ∈ discCoreMap4D (m2.W' l) '' (plan.Φ l hW '' ClosedD2) :=
          Set.image_mono (Set.image_mono Metric.ball_subset_closedBall) hx
        by_cases hall : ∀ s hs, ρ_s s hs ≤ ‖x.1 - ctr s‖
        · rw [hDco x hall, hD₀_core] at hx_cl
          have hxeq := (plan.Φ_only_U l hW k b _ hx_cl).2.2
          have hval : ψ x.1 = hc.1.2.1.1 := congrArg Subtype.val hxeq
          calc x.1 = ψ.symm (ψ x.1) := (ψ.symm_apply_apply x.1).symm
            _ = ctr cur := congrArg ψ.symm hval
        · push Not at hall; obtain ⟨s, hs, hlt⟩ := hall
          have hne_s : s ≠ cur := fun h => by have := congrArg Fin.val h; dsimp only [cur] at this; omega
          have hne_idx : (⟨(eU s).1.1, swarmW09CM3HitUToW'A1 (eU s)⟩ :
              Σ m, swarmW09CM3HitsOnW'A1 m2 m) ≠ ⟨l, hW⟩ := fun he => by
            have he_val : ∀ (a b' : swarmW09CM3HitsOnUA1 m2 k b),
                (⟨a.1.1, swarmW09CM3HitUToW'A1 a⟩ : Σ m, swarmW09CM3HitsOnW'A1 m2 m) =
                ⟨b'.1.1, swarmW09CM3HitUToW'A1 b'⟩ → a = b' := by
              rintro ⟨⟨m1, x1, y1⟩, h1⟩ ⟨⟨m2', x2, y2⟩, h2⟩ heq
              have hm : m1 = m2' := congrArg Sigma.fst heq
              subst hm
              have hval : (swarmW09CM3HitUToW'A1 ⟨(m1, x1, y1), h1⟩).1 =
                  (swarmW09CM3HitUToW'A1 ⟨(m1, x2, y2), h2⟩).1 :=
                congrArg Subtype.val (eq_of_heq (Sigma.mk.inj heq).2)
              have hx : x1 = x2 := congrArg (fun t => t.2.1) hval
              have hy : y1 = y2 := congrArg (fun t => t.2.2) hval
              subst hx; subst hy; rfl
            exact hne_s (eU.injective (he_val (eU s) hc he))
          by_cases ht : 1 / 2 * ρ_s s hs ≤ ‖x.1 - ctr s‖
          · exact (Set.disjoint_left.mp (plan.V_pw hne_idx)
              (hibV s hs (hDtm s hs x ht hlt).1) (plan.V_contains l hW hx_cl)).elim
          · push Not at ht
            rw [hDci s hs x ht.le, plan.gSphere_core] at hx_cl
            by_cases hll : (eU s).1.1 = l
            · have heq : (⟨(eU s).1.1, swarmW09CM3HitUToW'A1 (eU s)⟩ :
                  Σ m, swarmW09CM3HitsOnW'A1 m2 m) = ⟨l, hW⟩ := by
                have hgen : ∀ (l' : fb.B.S3.S.κ) (hW' : swarmW09CM3HitsOnW'A1 m2 l')
                    (hm : (eU s).1.1 = l')
                    (hx' : (m2.sym (eU s).1.1).sphere.parallelPushoff
                      (plan.vOff (eU s).1.1 (swarmW09CM3HitUToW'A1 (eU s)))
                      (swarmW12SphereFlipHomeo (plan.u_g (eU s).1.1 (swarmW09CM3HitUToW'A1 (eU s)))
                        (fl_s s hs) (swarmW10StereoAtInv
                          (plan.u_g (eU s).1.1 (swarmW09CM3HitUToW'A1 (eU s)))
                          (c_s s hs • (x.1 - ctr s)))) ∈
                      discCoreMap4D (m2.W' l') '' (plan.Φ l' hW' '' ClosedD2)),
                    (⟨(eU s).1.1, swarmW09CM3HitUToW'A1 (eU s)⟩ :
                      Σ m, swarmW09CM3HitsOnW'A1 m2 m) = ⟨l', hW'⟩ := by
                  rintro _ hW' rfl hx'
                  have := (plan.Φ_only_g _ hW' (swarmW09CM3HitUToW'A1 (eU s)) _ hx').1
                  exact Sigma.ext rfl (heq_of_eq this)
                exact hgen l hW hll hx_cl
              exact (hne_idx heq).elim
            · exact (Set.disjoint_left.mp (plan.Φ_avoid_foreign_sym l hW (eU s).1.1 hll) hx_cl
                ⟨_, rfl⟩).elim
      have hg_only : ∀ w : SphereS2, g.core w ∈ discCoreMap4D (m2.W' l) '' (plan.Φ l hW '' OpenD2) →
          w = plan.u_g l hW := fun w hw => by
        rw [plan.gSphere_core] at hw
        exact (plan.Φ_only_g l hW hW w (Set.image_mono (Set.image_mono Metric.ball_subset_closedBall) hw)).2
      obtain ⟨C_av, hCav_cpt, hCav_disj, hCav_spec⟩ := p6d1_exists_C_avoid_A1 plan k b hc
      obtain ⟨D_new, ρ_cur, c_cur, fl, pipeImg,
        hρ_cur_pos, hρ_lt_bud, hc_cur_pos, hc_small2,
        hDn_bij, hImg_tube, hImg_W', hImg_Cav, hDn_out, hDn_in, hDn_co, hDn_cmev,
        hDn_tmem, hDn_tinj, hDn_tdisj, hDn_ci, hDn_ciev⟩ :=
        swarmV5FinalM3_confined_pipe_step P.orient (m2.W' l) (m2.hW'_bij l) D hDbij
          g (plan.gSphere_bij l hW) (plan.Φ l hW) (plan.Φ_cd l hW).1 (plan.Φ_cd l hW).2
          ((plan.Φ_sub_band l hW).trans (Metric.ball_subset_ball (by norm_num)))
          (fun x₁ hx₁ x₂ hx₂ => by
            have hd : x₁ ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
              have := mem_ball_zero_iff.mp (plan.Φ_sub_band l hW hx₁); linarith)
            by_contra hne
            exact Set.disjoint_left.mp (plan.Φ_avoid_dp l hW) hx₁
              ⟨hd, l, x₂, fun h => hne (congrArg (fun t => t.2.1) h).symm,
                (discCoreMap4D_eq_core (m2.W' l) ⟨x₁, hd⟩).symm.trans hx₂.symm⟩)
          (plan.arc_pts_open l hW).1 (plan.arc_pts_open l hW).2.1 (plan.arc_pts_open l hW).2.2
          (mem_ball_zero_iff.mpr (by linarith [hctr_lt cur]))
          ((discCoreMap4D_eq_core D y_cur).trans hDF_eq) hDF_tr (plan.u_g l hW)
          (by rw [plan.gSphere_core, plan.Φ_xe, discCoreMap4D_eq_core (m2.W' l)]; exact (plan.gHit_eq l hW).symm)
          (by rw [plan.Φ_xe]; exact plan.gHit_transv_gSphere l hW)
          (fun x hx => congrArg Subtype.val (hD_only x hx)) hg_only hCav_cpt hCav_disj
          (plan.r_tube_pos l hW) (hρb_pos cur) (half_pos (hδ_seam l))
          ((hρb_half cur).trans (Metric.ball_subset_ball (by norm_num)))
      have hc_small : 4 / (c_cur * ρ_cur) < δ_seam l := by
        rw [show (4 : ℝ) / (c_cur * ρ_cur) = 2 * (2 / (c_cur * ρ_cur)) by ring]; linarith
      have hImg_V : pipeImg ⊆ plan.V_open l hW :=
        hImg_tube.trans ((Set.image_mono (Set.image_mono (Set.prod_mono Subset.rfl
          (Metric.ball_subset_ball (min_le_right _ _))))).trans (plan.r_tube_sub_V l hW))
      obtain ⟨hBP, hCol, hOM, hFW, hFS, hOG, hOU⟩ := hCav_spec pipeImg hImg_W' hImg_Cav
      have hdisj_prev : ∀ s (hs : s.1 < n) (u : Euc 2),
          ‖u - ctr s‖ ≤ ρ_bud s → ρ_bud cur < ‖u - ctr cur‖ := fun s hs u hu => by
        have hne : s ≠ cur := fun h => by have := congrArg Fin.val h; dsimp only [cur] at this; omega
        by_contra hle; push Not at hle
        have h1 : u ∈ Metric.closedBall (ctr s) (ρ_bud s) :=
          Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hu)
        have h2 : u ∈ Metric.closedBall (ctr cur) (ρ_bud cur) :=
          Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hle)
        exact Set.disjoint_left.mp (hρb_pw hne) h1 h2
      let ρ' : ∀ s : Fin r_n, s.1 < n + 1 → ℝ := fun s hs =>
        if hlt : s.1 < n then ρ_s s hlt else ρ_cur
      let c' : ∀ s : Fin r_n, s.1 < n + 1 → ℝ := fun s hs =>
        if hlt : s.1 < n then c_s s hlt else c_cur
      let fl' : ∀ s : Fin r_n, s.1 < n + 1 → Bool := fun s hs =>
        if hlt : s.1 < n then fl_s s hlt else fl
      let ib' : ∀ s : Fin r_n, s.1 < n + 1 → Set M := fun s hs =>
        if hlt : s.1 < n then ib_s s hlt else pipeImg
      have hcur_eq : ∀ (s : Fin r_n) (hs : s.1 < n + 1), ¬ s.1 < n → s = cur := fun s hs h =>
        Fin.ext (by dsimp only [cur]; omega)
      refine ⟨D_new, ρ', c', fl', ib', hDn_bij, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro s hs; dsimp only [ρ']; split_ifs with hlt
        · exact hρb s hlt
        · rw [hcur_eq s hs hlt]; exact ⟨hρ_cur_pos, hρ_lt_bud⟩
      · intro s hs; dsimp only [c', ρ']; split_ifs with hlt
        · exact hcs s hlt
        · rw [hcur_eq s hs hlt]; exact ⟨hc_cur_pos, hc_small⟩
      · intro s hs; dsimp only [ib']; split_ifs with hlt
        · exact hibV s hlt
        · rw [hcur_eq s hs hlt]; exact hImg_V
      · intro s hs; dsimp only [ib']; split_ifs with hlt
        · exact hibW s hlt
        · rw [hcur_eq s hs hlt]; exact hImg_W'
      · intro s hs m; dsimp only [ib']; split_ifs with hlt
        · exact hibBP s hlt m
        · exact hBP m
      · intro s hs m; dsimp only [ib']; split_ifs with hlt
        · exact hibCol s hlt m
        · exact hCol m
      · intro s hs m c; dsimp only [ib']; split_ifs with hlt
        · exact hibOM s hlt m c
        · exact hOM m c
      · intro s hs m hm; dsimp only [ib']; split_ifs with hlt
        · exact hibFW s hlt m hm
        · rw [hcur_eq s hs hlt] at hm; exact hFW m hm
      · intro s hs m hm; dsimp only [ib']; split_ifs with hlt
        · exact hibFS s hlt m hm
        · rw [hcur_eq s hs hlt] at hm; exact hFS m hm
      · intro s hs h' hh'; dsimp only [ib']; split_ifs with hlt
        · exact hibOG s hlt h' hh'
        · obtain rfl := hcur_eq s hs hlt; exact hOG h' hh'
      · intro s hs k' b' hne; dsimp only [ib']; split_ifs with hlt
        · exact hibOU s hlt k' b' hne
        · exact hOU k' b' hne
      · intro p hp
        rw [hDn_out p (hp cur (Nat.lt_succ_self n))]
        exact hDout p (fun s hs => hp s (Nat.lt_succ_of_lt hs))
      · intro p hp
        by_cases hpc : ρ_bud cur ≤ ‖p.1.1 - ctr cur‖
        · rw [hDn_out p hpc]
          rcases hDin p hp with (hu | hi) | hs
          · exact Or.inl (Or.inl hu)
          · rcases mem_iUnion₂.mp hi with ⟨s, hs, hmem⟩
            exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨s, Nat.lt_succ_of_lt hs, by simp [ib', hs, hmem]⟩))
          · rcases mem_iUnion₂.mp hs with ⟨s, hs, hmem⟩
            exact Or.inr (mem_iUnion₂.mpr ⟨s, Nat.lt_succ_of_lt hs, hmem⟩)
        · push Not at hpc
          rcases hDn_in p hpc with (⟨q, hq, hqEq⟩ | hImem) | hgmem
          · have hq_half : ‖q.1.1‖ < 1 / 2 :=
              mem_ball_zero_iff.mp (hρb_half cur (Metric.mem_closedBall.mpr (by
                rw [dist_eq_norm]; exact hq.le)))
            rw [← hqEq]
            rcases hDin q hq_half with (hu | hi) | hs
            · exact Or.inl (Or.inl hu)
            · rcases mem_iUnion₂.mp hi with ⟨s, hs, hmem⟩
              exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨s, Nat.lt_succ_of_lt hs, by simp [ib', hs, hmem]⟩))
            · rcases mem_iUnion₂.mp hs with ⟨s, hs, hmem⟩
              exact Or.inr (mem_iUnion₂.mpr ⟨s, Nat.lt_succ_of_lt hs, hmem⟩)
          · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨cur, Nat.lt_succ_self n, by
              have hnot : ¬ cur.1 < n := Nat.lt_irrefl n
              simp [ib', hnot, hImem]⟩))
          · exact Or.inr (mem_iUnion₂.mpr ⟨cur, Nat.lt_succ_self n,
              plan.gSphere_range_subset l hW hgmem⟩)
      · intro x hx
        have hxc : ρ_cur ≤ ‖x.1 - ctr cur‖ := by
          have := hx cur (Nat.lt_succ_self n); simpa [ρ', cur] using this
        rw [hDn_co x hxc]
        exact hDco x (fun s hs => by have := hx s (Nat.lt_succ_of_lt hs); simpa [ρ', hs] using this)
      · intro x hx1 hx
        have hxc : ρ_cur < ‖x.1 - ctr cur‖ := by
          have := hx cur (Nat.lt_succ_self n); simpa [ρ', cur] using this
        exact (hDn_cmev x hx1 hxc).trans
          (hDcmev x hx1 (fun s hs => by have := hx s (Nat.lt_succ_of_lt hs); simpa [ρ', hs] using this))
      · intro s hs x hlo hhi; dsimp only [ρ', ib'] at hlo hhi ⊢; split_ifs at hlo hhi ⊢ with hlt
        · have hxout : ρ_cur ≤ ‖x.1 - ctr cur‖ := hρ_lt_bud.le.trans
            (hdisj_prev s hlt x.1 (hhi.le.trans (hρb s hlt).2.le)).le
          rw [hDn_co x hxout]; exact hDtm s hlt x hlo hhi
        · obtain rfl := hcur_eq s hs hlt; exact hDn_tmem x hlo hhi
      · intro s hs; dsimp only [ρ']; split_ifs with hlt
        · intro x₁ hx₁ x₂ hx₂ hEq
          have ho1 : ρ_cur ≤ ‖x₁.1 - ctr cur‖ := hρ_lt_bud.le.trans
            (hdisj_prev s hlt x₁.1 (hx₁.2.le.trans (hρb s hlt).2.le)).le
          have ho2 : ρ_cur ≤ ‖x₂.1 - ctr cur‖ := hρ_lt_bud.le.trans
            (hdisj_prev s hlt x₂.1 (hx₂.2.le.trans (hρb s hlt).2.le)).le
          rw [hDn_co x₁ ho1, hDn_co x₂ ho2] at hEq
          exact hDtinj s hlt hx₁ hx₂ hEq
        · obtain rfl := hcur_eq s hs hlt; exact hDn_tinj
      · intro s hs x₁ x₂ hlo hhi hx₂; dsimp only [ρ'] at hlo hhi
        have hx2c : ρ_cur ≤ ‖x₂.1 - ctr cur‖ := by
          have := hx₂ cur (Nat.lt_succ_self n); simpa [ρ', cur] using this
        split_ifs at hlo hhi with hlt
        · have ho1 : ρ_cur ≤ ‖x₁.1 - ctr cur‖ := hρ_lt_bud.le.trans
            (hdisj_prev s hlt x₁.1 (hhi.le.trans (hρb s hlt).2.le)).le
          rw [hDn_co x₁ ho1, hDn_co x₂ hx2c]
          exact hDtou s hlt x₁ x₂ hlo hhi (fun t ht => by
            have := hx₂ t (Nat.lt_succ_of_lt ht); simpa [ρ', ht] using this)
        · obtain rfl := hcur_eq s hs hlt
          exact hDn_tdisj x₁ x₂ hlo hhi (Or.inl hx2c)
      · intro s hs x₁ x₂ hlo hhi hx₂; dsimp only [ρ'] at hlo hhi hx₂
        split_ifs at hlo hhi hx₂ with hlt
        · have ho1 : ρ_cur ≤ ‖x₁.1 - ctr cur‖ := hρ_lt_bud.le.trans
            (hdisj_prev s hlt x₁.1 (hhi.le.trans (hρb s hlt).2.le)).le
          have ho2 : ρ_cur ≤ ‖x₂.1 - ctr cur‖ := hρ_lt_bud.le.trans
            (hdisj_prev s hlt x₂.1 (by linarith [(hρb s hlt).1, (hρb s hlt).2])).le
          rw [hDn_co x₁ ho1, hDn_co x₂ ho2]
          exact hDtin s hlt x₁ x₂ hlo hhi hx₂
        · obtain rfl := hcur_eq s hs hlt
          exact hDn_tdisj x₁ x₂ hlo hhi (Or.inr hx₂)
      · intro s hs x hx; dsimp only [ρ', fl', c'] at hx ⊢; split_ifs at hx ⊢ with hlt
        · have ho : ρ_cur ≤ ‖x.1 - ctr cur‖ := hρ_lt_bud.le.trans
            (hdisj_prev s hlt x.1 (by linarith [(hρb s hlt).1, (hρb s hlt).2])).le
          rw [hDn_co x ho]; exact hDci s hlt x hx
        · obtain rfl := hcur_eq s hs hlt; exact hDn_ci x hx
      · intro s hs x hx; dsimp only [ρ', fl', c'] at hx ⊢; split_ifs at hx ⊢ with hlt
        · have ho : ρ_cur < ‖x.1 - ctr cur‖ := hρ_lt_bud.trans
            (hdisj_prev s hlt x.1 (by linarith [(hρb s hlt).1, (hρb s hlt).2]))
          have hx1 : ‖x.1‖ < 1 := by
            have hm := mem_ball_zero_iff.mp (hρb_half s (Metric.mem_closedBall.mpr (by
              rw [dist_eq_norm]; linarith [(hρb s hlt).1, (hρb s hlt).2])))
            linarith
          exact (hDn_cmev x hx1 ho).trans (hDciev s hlt x hx)
        · obtain rfl := hcur_eq s hs hlt; exact hDn_ciev x hx
  obtain ⟨D_p, ρ_s, c_s, fl_s, ib_s, hDpbij, hρb, hcs, hibV, hibW, hibBP, hibCol, hibOM, hibFW,
    hibFS, hibOG, hibOU, hDpout, hDpin, hDpco, hDpcmev, hDptm, hDptinj, hDptou, hDptin,
    hDpci, hDpciev⟩ := hInv r_n le_rfl
  let W_cl : Set M := ⋃ l, Set.range (m2.W' l).core
  have hW_cl : IsClosed W_cl :=
    (m2.hW'_lf.subset fun l => (m2.W' l).range_core_subset).isClosed_iUnion fun l =>
      (isCompact_range (m2.W' l).core.continuous).isClosed
  have hDp_outer_half : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖p.1.1‖ →
      D_p.framing p = U_kb.framing p := fun p hp => by
    rw [hDpout p (fun s _ => by
      by_contra hlt; push Not at hlt
      have hm := mem_ball_zero_iff.mp (hρb_half s (Metric.mem_closedBall.mpr (by
        rw [dist_eq_norm]; exact hlt.le)))
      linarith)]
    exact hD₀_outer p hp
  have hCore_disj : Disjoint (Set.range D_p.core) W_cl := by
    rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hw
    obtain ⟨m, y, hy⟩ := mem_iUnion.mp hw
    by_cases hall : ∀ s : Fin r_n, ρ_s s s.2 ≤ ‖x.1 - ctr s‖
    · rw [hDpco x (fun s _ => hall s), hD₀_core] at hy
      let h : H := ⟨(m, ⟨ψ x.1, dodge.maps_closedD2 k b x⟩, y), hy.symm⟩
      let s := eU.symm h
      have hxs : x.1 = ctr s := by
        dsimp only [ctr, s]; rw [eU.apply_symm_apply]; exact (ψ.symm_apply_apply x.1).symm
      have := hall s; rw [hxs, sub_self, norm_zero] at this; linarith [(hρb s s.2).1]
    · push Not at hall; obtain ⟨s, hlt⟩ := hall
      by_cases ht : 1 / 2 * ρ_s s s.2 ≤ ‖x.1 - ctr s‖
      · by_cases hms : m = (eU s).1.1
        · subst hms; exact (hDptm s s.2 x ht hlt).2 ⟨y, hy⟩
        · exact Set.disjoint_left.mp (hibFW s s.2 m hms) (hDptm s s.2 x ht hlt).1 ⟨y, hy⟩
      · push Not at ht
        rw [hDpci s s.2 x ht.le, plan.gSphere_core] at hy
        by_cases hms : m = (eU s).1.1
        · subst hms
          have hu := (plan.gHit_uniq _ (swarmW09CM3HitUToW'A1 (eU s)) y _ hy).2
          have hne : swarmW12SphereFlipHomeo (plan.u_g _ (swarmW09CM3HitUToW'A1 (eU s))) (fl_s s s.2)
              (swarmW10StereoAtInv (plan.u_g _ (swarmW09CM3HitUToW'A1 (eU s)))
                (c_s s s.2 • (x.1 - ctr s))) ≠
              plan.u_g _ (swarmW09CM3HitUToW'A1 (eU s)) := by
            rw [swarmW12_sphereFlipHomeo_stereoAtInv]
            exact swarmW10_stereoAtInv_ne _ _
          exact hne hu
        · exact Set.disjoint_left.mp (m2.sym_off_diag (eU s).1.1 m (Ne.symm hms))
            ⟨_, rfl⟩ ⟨y, hy⟩
  have hHalf_clear : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖p.1.1‖ → D_p.framing p ∉ W_cl := by
    intro p hp hw; rw [hDp_outer_half p hp, swarmW09CUDisc_framing] at hw
    obtain ⟨m, y, hy⟩ := mem_iUnion.mp hw
    have hraw : (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) p =
        fb.B.S3.pkg.rawMeridianFraming k b p := by
      cases b; exact fb.U.meridianA_tubed_outer_eq k p hp; exact fb.U.meridianB_tubed_outer_eq k p hp
    exact Set.disjoint_left.mp (m2.hW'_outer_meridian_disj k m b) ⟨y, rfl⟩ ⟨p, hp, hraw.symm.trans hy.symm⟩
  have hKhalf_cpt : IsCompact {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖p.1.1‖} :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  obtain ⟨δ_r, hδr_pos, hδr_sub⟩ :=
    hKhalf_cpt.exists_thickening_subset_open (hW_cl.isOpen_compl.preimage D_p.framing.continuous)
      (fun p hp => hHalf_clear p hp)
  let R_in : ℝ := max (1 / 4) (1 / 2 - δ_r / 2)
  have hRin_pos : 0 < R_in := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hRin_lt : R_in < 1 / 2 := max_lt (by norm_num) (by linarith)
  have hOuter_Rin : ∀ p : StandardHandle, R_in ≤ ‖p.1.1‖ → D_p.framing p ∉ W_cl := fun p hp => by
    by_cases hhalf : (1 / 2 : ℝ) ≤ ‖p.1.1‖
    · exact hHalf_clear p hhalf
    · push Not at hhalf
      have hpos : 0 < ‖p.1.1‖ := lt_of_lt_of_le hRin_pos hp
      let q1 : ClosedD2 := ⟨((1 / 2) / ‖p.1.1‖) • p.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']; norm_num)⟩
      have hq1_n : ‖q1.1‖ = 1 / 2 := by
        change ‖((1 / 2) / ‖p.1.1‖) • p.1.1‖ = 1 / 2
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']
      refine hδr_sub (Metric.mem_thickening_iff.mpr ⟨(q1, p.2), by simp [hq1_n], ?_⟩)
      rw [Prod.dist_eq, dist_self]
      refine max_lt ?_ hδr_pos
      change dist p.1.1 (((1 / 2) / ‖p.1.1‖) • p.1.1) < δ_r
      rw [dist_eq_norm, show p.1.1 - ((1 / 2) / ‖p.1.1‖) • p.1.1 =
          (1 - (1 / 2) / ‖p.1.1‖) • p.1.1 by module,
        norm_smul, Real.norm_eq_abs, abs_of_nonpos (by
          rw [sub_nonpos, one_le_div hpos]; exact hhalf.le)]
      have hcalc : -(1 - 1 / 2 / ‖p.1.1‖) * ‖p.1.1‖ = 1 / 2 - ‖p.1.1‖ := by field_simp [hpos.ne']; ring
      rw [hcalc]; linarith [le_max_right (1 / 4 : ℝ) (1 / 2 - δ_r / 2)]
  obtain ⟨D_cap_obs, hDc_core, hDc_cmap, hDc_pt, _, hDc_out, hDc_wcl, hDc_bij⟩ :=
    swarmV5Seal_central_thin_avoid_closed D_p hDpbij hRin_pos hRin_lt (by norm_num)
      hW_cl hCore_disj hOuter_Rin
  let D_cap : CInfFramedDisc (swarmW09CCapBdy fb k b) := by
    cases b
    · exact p6d1WeakenDisc (swarmW05_K_subset_obstacle fb.B.S3.S) D_cap_obs
    · exact p6d1WeakenDisc (swarmW05_K_subset_obstacle fb.B.S3.S) D_cap_obs
  have hDcap_eq_fr : D_cap.framing = D_cap_obs.framing := by cases b <;> rfl
  have hDcap_eq_core : D_cap.core = D_cap_obs.core := by cases b <;> rfl
  have hDcap_eq_ext : D_cap.extMap = D_cap_obs.extMap := by cases b <;> rfl
  have hDcap_eq_cmap : discCoreMap4D D_cap = discCoreMap4D D_cap_obs := by cases b <;> rfl
  rw [← hDcap_eq_core] at hDc_core
  rw [← hDcap_eq_cmap] at hDc_cmap
  have hDc_pt' : ∀ p : StandardHandle, ∃ w' : ClosedD2, D_cap.framing p = D_p.framing (p.1, w') := by
    rw [hDcap_eq_fr]; exact hDc_pt
  have hDc_out' : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖p.1.1‖ → D_cap.framing p = D_p.framing p := by
    rw [hDcap_eq_fr]; exact hDc_out
  have hDc_wcl' : Disjoint (Set.range D_cap.framing) W_cl := by rw [hDcap_eq_fr]; exact hDc_wcl
  have hDc_bij' : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D_cap.extMap (handleToEuc4 p)) ∘ D_cap.extMap) (handleToEuc4 p)) := by
    rw [hDcap_eq_ext]; exact hDc_bij
  let ρ_f : Fin r_n → ℝ := fun s => ρ_s s s.2
  let c_f : Fin r_n → ℝ := fun s => c_s s s.2
  let fl_f : Fin r_n → Bool := fun s => fl_s s s.2
  let ib_f : Fin r_n → Set M := fun s => ib_s s s.2
  refine ⟨D_cap, fun h => ρ_f (eU.symm h), fun h => c_f (eU.symm h),
    fun h => fl_f (eU.symm h), fun h => ib_f (eU.symm h), hDc_bij',
    fun h => (hρb _ _).1, fun h => (hcs _ _).1,
    fun h => (hρb _ _).2.trans (by simpa using hρb_max (eU.symm h)),
    fun h => by simpa [c_f, ρ_f] using (hcs (eU.symm h) (eU.symm h).2).2,
    fun h => (Metric.closedBall_subset_closedBall (hρb _ _).2.le).trans (by
      simpa [ctr] using hρb_half (eU.symm h)),
    fun h₁ h₂ hne => (hρb_pw (fun he => hne (eU.symm.injective he))).mono
      (by simpa [ctr] using Metric.closedBall_subset_closedBall (hρb (eU.symm h₁) _).2.le)
      (by simpa [ctr] using Metric.closedBall_subset_closedBall (hρb (eU.symm h₂) _).2.le),
    fun h => by obtain ⟨s, rfl⟩ := eU.surjective h; dsimp only; rw [eU.symm_apply_apply]; exact hibV s s.2,
    fun h => by obtain ⟨s, rfl⟩ := eU.surjective h; dsimp only; rw [eU.symm_apply_apply]; exact hibW s s.2,
    fun h m => hibBP (eU.symm h) (eU.symm h).2 m,
    fun h m => hibCol (eU.symm h) (eU.symm h).2 m,
    fun h m c => hibOM (eU.symm h) (eU.symm h).2 m c,
    fun h m hm => hibFW (eU.symm h) (eU.symm h).2 m (by simpa using hm),
    fun h m hm => hibFS (eU.symm h) (eU.symm h).2 m (by simpa using hm),
    fun h h' hh' => by
      obtain ⟨s, rfl⟩ := eU.surjective h
      dsimp only; rw [eU.symm_apply_apply]; exact hibOG s s.2 h' hh',
    fun h k' b' hne => hibOU (eU.symm h) (eU.symm h).2 k' b' hne,
    fun p hp => (hDc_out' p hp).trans (hDp_outer_half p hp),
    fun p hp => by
      obtain ⟨w', hw'⟩ := hDc_pt' p; rw [hw']
      rcases hDpin (p.1, w') hp with (hu | hi) | hs
      · exact Or.inl (Or.inl hu)
      · rcases mem_iUnion₂.mp hi with ⟨s, _, hmem⟩
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨eU s, by rw [eU.symm_apply_apply]; exact hmem⟩))
      · rcases mem_iUnion₂.mp hs with ⟨s, _, hmem⟩
        exact Or.inr (mem_iUnion.mpr ⟨eU s, hmem⟩),
    hDc_wcl',
    fun x hx => by
      rw [hDc_core, hDpco x (fun s _ => by simpa [ctr, ρ_f] using hx (eU s)), hD₀_core],
    fun x hx1 hx => by
      rw [hDc_cmap, ← hD₀_coreMap]
      exact hDpcmev x hx1 (fun s _ => by simpa [ctr, ρ_f] using hx (eU s)),
    fun h x hlo hhi => by
      rw [hDc_core]; exact (hDptm (eU.symm h) (eU.symm h).2 x (by simpa [ctr, ρ_f] using hlo)
        (by simpa [ctr, ρ_f] using hhi)).1,
    fun h x₁ hx₁ x₂ hx₂ hEq => by
      rw [hDc_core] at hEq
      exact hDptinj (eU.symm h) (eU.symm h).2
        ⟨by simpa [ctr, ρ_f] using hx₁.1, by simpa [ctr, ρ_f] using hx₁.2⟩
        ⟨by simpa [ctr, ρ_f] using hx₂.1, by simpa [ctr, ρ_f] using hx₂.2⟩ hEq,
    fun h x₁ x₂ hlo hhi hx₂ => by
      rw [hDc_core]
      exact hDptou (eU.symm h) (eU.symm h).2 x₁ x₂ (by simpa [ctr, ρ_f] using hlo)
        (by simpa [ctr, ρ_f] using hhi) (fun t _ => by simpa [ctr, ρ_f] using hx₂ (eU t)),
    fun h x₁ x₂ hlo hhi hx₂ => by
      rw [hDc_core]
      exact hDptin (eU.symm h) (eU.symm h).2 x₁ x₂ (by simpa [ctr, ρ_f] using hlo)
        (by simpa [ctr, ρ_f] using hhi) (by simpa [ctr, ρ_f] using hx₂),
    fun h x hx => by
      obtain ⟨s, rfl⟩ := eU.surjective h
      rw [hDc_core]
      have hx' : ‖x.1 - ctr s‖ ≤ 1 / 2 * ρ_s s s.2 := by simpa [ctr, ρ_f] using hx
      have := hDpci s s.2 x hx'
      rw [plan.gSphere_core] at this
      simpa [ctr, c_f, fl_f] using this,
    fun h x hx => by
      obtain ⟨s, rfl⟩ := eU.surjective h
      rw [hDc_cmap]
      have hx' : ‖x.1 - ctr s‖ < 1 / 2 * ρ_s s s.2 := by simpa [ctr, ρ_f] using hx
      have := hDpciev s s.2 x hx'
      refine this.trans (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [plan.gSphere_core]
      change (m2.sym (eU s).1.1).sphere.framing _ = _
      rw [← (m2.sym (eU s).1.1).sphere.extMap_eq]
      simp [ctr, c_f, fl_f, ψ]⟩

/-- **Global Confined Piped Caps Existence on `SwarmV5FinalM2_A1`**. -/
theorem swarmW09C_exists_piped_caps_A1
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre)
    {ε_tol δ_pole : fb.B.S3.S.κ → ℝ}
    (plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 ε_tol δ_pole)
    (dodge : SwarmW09CM3CapDodgeA1 fb pre m2)
    (δ_seam : fb.B.S3.S.κ → ℝ) (hδ_seam : ∀ l, 0 < δ_seam l) :
    Nonempty (SwarmW09CM3PipedCapsA1 fb pre m2 plan dodge δ_seam) := by
  classical
  choose D_cap ρ_exc c_in flip_b imgBall
    hbij hρp hcp hρm hsm hρh hρpw hibV hibW hibBP hibCol hibOM hibFW hibFS hibOG hibOU
    hout hin hwcl hco hcmev htm htinj htou htin hci hciev
    using fun k b => p6d1_pipe_single_cap_A1 fb pre m2 plan dodge δ_seam hδ_seam k b
  exact ⟨{
    D_cap := D_cap, D_cap_bij := hbij, ρ_exc := ρ_exc, c_in := c_in,
    ρ_exc_pos := hρp, c_in_pos := hcp, ρ_exc_lt_max := hρm, seam_small := hsm,
    ρ_exc_in_half := hρh, ρ_exc_pw := hρpw, flip_b := flip_b, imgBall := imgBall,
    imgBall_sub_V := hibV, imgBall_sub_W' := hibW, imgBall_avoid_bodyPunc := hibBP,
    imgBall_avoid_collar := hibCol, imgBall_avoid_outer_meridian := hibOM,
    imgBall_avoid_foreign_W' := hibFW, imgBall_avoid_foreign_sym := hibFS,
    imgBall_avoid_other_g := hibOG, imgBall_avoid_other_U := hibOU,
    outer_eq := hout, inner_sub := hin, whitney_clear := hwcl,
    core_outer := hco, coreMap_outer_ev := hcmev, core_tube_mem := htm,
    core_tube_inj := htinj, core_tube_disj_own_outer := htou,
    core_tube_disj_own_inner := htin, core_inner := hci, coreMap_inner_ev := hciev
  }⟩

end CapPipingA1

#print axioms swarmW09C_exists_global_arc_plan_A1
#print axioms swarmW09C_exists_piped_caps_A1

end Poincare4DModern.Core
