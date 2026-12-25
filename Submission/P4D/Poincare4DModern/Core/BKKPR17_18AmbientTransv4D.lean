import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushDownAndTube4D
import Submission.P4D.Poincare4DModern.DiffTop.KupkaSmaleTransversality5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Ch. 17: Ambient `SmoothDiffeo4D` Transversality, Local Fiber Straightening & Arc Sliding
(`BKKPR17_18AmbientTransv4D`)

Provides the four clean smooth 4-manifold diffeomorphism primitives powering BKKPR Lemma 12.11 /
Ch. 17 push-offs off symmetrically contracted surface stages and push-downs along caps/stages:

1. **`SmoothDiffeo4D.ofOpenEmb`, `exists_openEmb_boxShiftDiffeo`, & `exists_openEmb_radialShiftDiffeo`**:
   Lifts any compactly supported `C^∞` diffeomorphism of `Euc4`, any 4D box shift, and any
   radial-normal-fiber shift (`‖w‖ ≤ r_in` rigid, `‖w‖ ≥ r_out` fixed, for ANY `0 < r_in < r_out`)
   along any smooth open embedding `(W, F, inv)` directly to a global `SmoothDiffeo4D M`.
2. **`exists_ambient_transverse_diffeo_2_4`**:
   Wraps `KupkaSmaleTransversality5D.exists_transverse_diffeo_on_manifold` with finite-point
   avoidance (`ambientBumpShift4D` + `exists_c1_margin_transverse_compact` + lower-to-higher Sard)
   to produce a global `SmoothDiffeo4D M` supported in a compact subset of `Ω` making a finite
   family of smooth 2D discs manifold-transverse to target smooth 2D discs and disjoint from
   finitely many double points.
3. **`exists_local_fiber_straighten_diffeo`**:
   Straightens a smooth 2D sheet transversely meeting `u ↦ F (u, 0)` at `F (u₀, 0)` into the
   exact flat normal fiber `{(u₀, w) | ‖w‖ ≤ r_w}` via a local `w`-preserving `C^∞` shear.
4. **`exists_2d_quad_arc_avoiding_fin` & `exists_flat_fiber_arc_slide_diffeo`**:
   Constructs an explicit embedded quadratic arc `γ` in `OpenD2` from `u₀` to `u_end ∈ S¹` avoiding
   any finite set `F`, and slides the flat fiber `{(u₀, w) | ‖w‖ ≤ r_in}` rigidly along `γ` onto
   `{(u_end, w) | ‖w‖ ≤ r_in}` while fixing the normal coordinate `w` identically!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Part 1 — Open-Embedding Diffeomorphism Lift, Box Shifts & Radial-Normal Shifts -/

section OpenEmbDiffeoLift

/-- **Lift Compactly-Supported Euclidean `C^∞` Diffeomorphism Along Any Smooth Open Embedding**:
Given an open set `W ⊆ Euc4`, `F : Euc4 → M` with smooth inverse `inv : M → Euc4` on `F '' W`,
compact `K_g ⊆ W`, and a global `C^∞` diffeomorphism `(g, g_inv)` of `Euc4` equal to `id` outside
`K_g`, produces a genuine global `SmoothDiffeo4D M` agreeing with `F ∘ g ∘ inv` on `F '' W` and
fixing `(F '' K_g)ᶜ` pointwise! -/
def SmoothDiffeo4D.ofOpenEmb
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {W K_g : Set Euc4} {F : Euc4 → M} {inv : M → Euc4}
    (hW_open : IsOpen W) (hKg_cpt : IsCompact K_g) (hKg_sub : K_g ⊆ W)
    (hFW_open : IsOpen (F '' W))
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W)
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W))
    (hleft : ∀ z ∈ W, inv (F z) = z)
    (hright : ∀ y ∈ F '' W, F (inv y) = y)
    (g g_inv : Euc4 → Euc4)
    (hg_cd : ContDiff ℝ ∞ g) (hginv_cd : ContDiff ℝ ∞ g_inv)
    (hg_left : ∀ z, g_inv (g z) = z) (hg_right : ∀ z, g (g_inv z) = z)
    (hg_id : ∀ z, z ∉ K_g → g z = z) :
    { φ : SmoothDiffeo4D M //
      (∀ z ∈ W, φ (F z) = F (g z)) ∧
      (∀ x ∈ F '' W, φ x = F (g (inv x))) ∧
      (∀ x ∉ F '' K_g, φ x = x) } := by
  classical
  have hginv_id : ∀ z, z ∉ K_g → g_inv z = z := fun z hz => by
    have h1 := congrArg g_inv (hg_id z hz)
    rw [hg_left] at h1; exact h1.symm
  have hg_maps_W : ∀ z ∈ W, g z ∈ W := fun z hz => by
    by_cases hk : z ∈ K_g
    · by_contra hnot
      have h1 := hg_id (g z) (fun h => hnot (hKg_sub h))
      have h2 := congrArg g_inv h1
      rw [hg_left, hg_left] at h2
      exact hnot (by rw [h2]; exact hz)
    · rw [hg_id z hk]; exact hz
  have hginv_maps_W : ∀ z ∈ W, g_inv z ∈ W := fun z hz => by
    by_cases hk : z ∈ K_g
    · by_contra hnot
      have h1 := hginv_id (g_inv z) (fun h => hnot (hKg_sub h))
      have h2 := congrArg g h1
      rw [hg_right, hg_right] at h2
      exact hnot (by rw [h2]; exact hz)
    · rw [hginv_id z hk]; exact hz
  let fwd : M → M := fun x => if x ∈ F '' W then F (g (inv x)) else x
  let bwd : M → M := fun x => if x ∈ F '' W then F (g_inv (inv x)) else x
  have hFKg_closed : IsClosed (F '' K_g) :=
    (hKg_cpt.image_of_continuousOn (hF_cd.continuousOn.mono hKg_sub)).isClosed
  have hfwd_out : ∀ x ∉ F '' K_g, fwd x = x := fun x hx => by
    dsimp only [fwd]
    split_ifs with hFW
    · have hnotK : inv x ∉ K_g := fun hK => hx ⟨inv x, hK, hright x hFW⟩
      rw [hg_id _ hnotK, hright x hFW]
    · rfl
  have hbwd_out : ∀ x ∉ F '' K_g, bwd x = x := fun x hx => by
    dsimp only [bwd]
    split_ifs with hFW
    · have hnotK : inv x ∉ K_g := fun hK => hx ⟨inv x, hK, hright x hFW⟩
      rw [hginv_id _ hnotK, hright x hFW]
    · rfl
  have hfwd_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ fwd := by
    intro x
    by_cases hx : x ∈ F '' W
    · have hinvW : inv x ∈ W := by rcases hx with ⟨z, hz, rfl⟩; rwa [hleft z hz]
      have hev : fwd =ᶠ[𝓝 x] fun y => F (g (inv y)) :=
        Filter.eventually_of_mem (hFW_open.mem_nhds hx) fun y hy => if_pos hy
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv x :=
        hinv_cd.contMDiffAt (hFW_open.mem_nhds hx)
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ g (inv x) := hg_cd.contMDiff.contMDiffAt
      have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F (g (inv x)) :=
        hF_cd.contMDiffAt (hW_open.mem_nhds (hg_maps_W _ hinvW))
      exact (h3.comp x (h2.comp x h1)).congr_of_eventuallyEq hev
    · have hnotK : x ∉ F '' K_g := fun h => hx (Set.image_mono hKg_sub h)
      have hev : fwd =ᶠ[𝓝 x] id :=
        Filter.eventually_of_mem (hFKg_closed.isOpen_compl.mem_nhds hnotK) fun y hy => hfwd_out y hy
      exact contMDiffAt_id.congr_of_eventuallyEq hev
  have hbwd_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ bwd := by
    intro x
    by_cases hx : x ∈ F '' W
    · have hinvW : inv x ∈ W := by rcases hx with ⟨z, hz, rfl⟩; rwa [hleft z hz]
      have hev : bwd =ᶠ[𝓝 x] fun y => F (g_inv (inv y)) :=
        Filter.eventually_of_mem (hFW_open.mem_nhds hx) fun y hy => if_pos hy
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv x :=
        hinv_cd.contMDiffAt (hFW_open.mem_nhds hx)
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ g_inv (inv x) := hginv_cd.contMDiff.contMDiffAt
      have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F (g_inv (inv x)) :=
        hF_cd.contMDiffAt (hW_open.mem_nhds (hginv_maps_W _ hinvW))
      exact (h3.comp x (h2.comp x h1)).congr_of_eventuallyEq hev
    · have hnotK : x ∉ F '' K_g := fun h => hx (Set.image_mono hKg_sub h)
      have hev : bwd =ᶠ[𝓝 x] id :=
        Filter.eventually_of_mem (hFKg_closed.isOpen_compl.mem_nhds hnotK) fun y hy => hbwd_out y hy
      exact contMDiffAt_id.congr_of_eventuallyEq hev
  have hleft_M : Function.LeftInverse bwd fwd := fun x => by
    dsimp only [fwd, bwd]
    by_cases hx : x ∈ F '' W
    · have hinvW : inv x ∈ W := by rcases hx with ⟨z, hz, rfl⟩; rwa [hleft z hz]
      have hgx : F (g (inv x)) ∈ F '' W := ⟨g (inv x), hg_maps_W _ hinvW, rfl⟩
      rw [if_pos hx, if_pos hgx, hleft _ (hg_maps_W _ hinvW), hg_left, hright x hx]
    · rw [if_neg hx, if_neg hx]
  have hright_M : Function.RightInverse bwd fwd := fun x => by
    dsimp only [fwd, bwd]
    by_cases hx : x ∈ F '' W
    · have hinvW : inv x ∈ W := by rcases hx with ⟨z, hz, rfl⟩; rwa [hleft z hz]
      have hgx : F (g_inv (inv x)) ∈ F '' W := ⟨g_inv (inv x), hginv_maps_W _ hinvW, rfl⟩
      rw [if_pos hx, if_pos hgx, hleft _ (hginv_maps_W _ hinvW), hg_right, hright x hx]
    · rw [if_neg hx, if_neg hx]
  let φ : SmoothDiffeo4D M :=
    { toHomeomorph :=
        { toFun := fwd
          invFun := bwd
          left_inv := hleft_M
          right_inv := hright_M
          continuous_toFun := hfwd_cd.continuous
          continuous_invFun := hbwd_cd.continuous }
      contMDiff_fwd := hfwd_cd
      contMDiff_bwd := hbwd_cd }
  exact ⟨φ,
    fun z hz => by
      change fwd (F z) = F (g z); dsimp only [fwd]
      rw [if_pos ⟨z, hz, rfl⟩, hleft z hz],
    fun x hx => by change fwd x = F (g (inv x)); dsimp only [fwd]; simp only [hx, ↓reduceIte],
    fun x hx => hfwd_out x hx⟩

/-- Helper: obtain a global `C^∞` inverse from any bijective `ContDiff ℝ ∞` map `g : Euc4 → Euc4`
with everywhere bijective Fréchet derivative. -/
lemma exists_global_contDiff_inv_euc4 {g : Euc4 → Euc4}
    (hg_cd : ContDiff ℝ ∞ g) (hg_bij : Function.Bijective g)
    (hg_fd : ∀ z : Euc4, Function.Bijective (fderiv ℝ g z)) :
    ∃ g_inv : Euc4 → Euc4,
      ContDiff ℝ ∞ g_inv ∧ (∀ z, g_inv (g z) = z) ∧ (∀ z, g (g_inv z) = z) := by
  let e := Equiv.ofBijective g hg_bij
  refine ⟨e.symm, ?_, e.left_inv, e.right_inv⟩
  rw [contDiff_iff_contDiffAt]
  intro y
  let x := e.symm y
  have hxy : g x = y := e.apply_symm_apply y
  let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ g x)
    (LinearMap.ker_eq_bot.mpr (hg_fd x).1) (LinearMap.range_eq_top.mpr (hg_fd x).2)
  have hsf : HasStrictFDerivAt g (L : Euc4 →L[ℝ] Euc4) x :=
    hg_cd.contDiffAt.hasStrictFDerivAt_fderiv (by simp)
  let loc := hsf.toOpenPartialHomeomorph g
  have hx_src : x ∈ loc.source := hsf.mem_toOpenPartialHomeomorph_source
  have hy_tgt : y ∈ loc.target := hxy ▸ loc.mapsTo hx_src
  have hcd_loc : ContDiffAt ℝ ∞ loc.symm y :=
    hxy ▸ hg_cd.contDiffAt.to_localInverse hsf.hasFDerivAt (by simp)
  have hev : (e.symm : Euc4 → Euc4) =ᶠ[𝓝 y] loc.symm := by
    filter_upwards [loc.open_target.mem_nhds hy_tgt] with w hw
    exact hg_bij.1 ((e.apply_symm_apply w).trans (loc.right_inv hw).symm)
  exact hcd_loc.congr_of_eventuallyEq hev

/-- Elementary radial-normal shift on `Euc4`: shifts coordinate `0` by
`c * smoothBoxBump1D a b (z 0) * smoothBoxBump1D (-r_s) r_s (z 1) * Real.smoothTransition ((r_out^2 - (z 2^2 + z 3^2)) / (r_out^2 - r_in^2))`,
fixing coordinates `1, 2, 3` identically! -/
def radialShift4D (a b r_s r_in r_out c : ℝ) (z : Euc4) : Euc4 :=
  let χ_w : ℝ := Real.smoothTransition ((r_out ^ 2 - (z 2 ^ 2 + z 3 ^ 2)) / (r_out ^ 2 - r_in ^ 2))
  let δ : ℝ := c * smoothBoxBump1D a b (z 0) * smoothBoxBump1D (-r_s) r_s (z 1) * χ_w
  WithLp.toLp 2 ![z 0 + δ, z 1, z 2, z 3]

lemma contDiff_radialShift4D (a b r_s r_in r_out c : ℝ) :
    ContDiff ℝ ∞ (radialShift4D a b r_s r_in r_out c) := by
  have h0 : ContDiff ℝ ∞ (fun z : Euc4 => z 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
  have h1 : ContDiff ℝ ∞ (fun z : Euc4 => z 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
  have h2 : ContDiff ℝ ∞ (fun z : Euc4 => z 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
  have h3 : ContDiff ℝ ∞ (fun z : Euc4 => z 3) := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  have hχ : ContDiff ℝ ∞ (fun z : Euc4 =>
      Real.smoothTransition ((r_out ^ 2 - (z 2 ^ 2 + z 3 ^ 2)) / (r_out ^ 2 - r_in ^ 2))) :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub ((h2.pow 2).add (h3.pow 2))).div_const _)
  have hδ : ContDiff ℝ ∞ (fun z : Euc4 =>
      c * smoothBoxBump1D a b (z 0) * smoothBoxBump1D (-r_s) r_s (z 1) *
        Real.smoothTransition ((r_out ^ 2 - (z 2 ^ 2 + z 3 ^ 2)) / (r_out ^ 2 - r_in ^ 2))) :=
    ((contDiff_const.mul ((contDiff_smoothBoxBump1D a b).comp h0)).mul
      ((contDiff_smoothBoxBump1D (-r_s) r_s).comp h1)).mul hχ
  have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun i : Fin 4 =>
      ![z 0 + c * smoothBoxBump1D a b (z 0) * smoothBoxBump1D (-r_s) r_s (z 1) *
          Real.smoothTransition ((r_out ^ 2 - (z 2 ^ 2 + z 3 ^ 2)) / (r_out ^ 2 - r_in ^ 2)),
        z 1, z 2, z 3] i) := by
    refine contDiff_pi.mpr fun i => ?_; fin_cases i
    · exact h0.add hδ
    · exact h1
    · exact h2
    · exact h3
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

lemma radialShift4D_eq_id_outside {a b r_s r_in r_out c : ℝ}
    (hab : a < b) (hrs : 0 < r_s) (hrin : 0 ≤ r_in) (hrio : r_in < r_out) {z : Euc4}
    (hz : z ∉ {w : Euc4 | w 0 ∈ Set.Ioo a b ∧ w 1 ∈ Set.Ioo (-r_s) r_s ∧
      ‖(euc4ToEuc2Prod w).2‖ < r_out}) :
    radialShift4D a b r_s r_in r_out c z = z := by
  have hδ0 : c * smoothBoxBump1D a b (z 0) * smoothBoxBump1D (-r_s) r_s (z 1) *
      Real.smoothTransition ((r_out ^ 2 - (z 2 ^ 2 + z 3 ^ 2)) / (r_out ^ 2 - r_in ^ 2)) = 0 := by
    by_cases h0 : z 0 ∈ Set.Ioo a b
    · by_cases h1 : z 1 ∈ Set.Ioo (-r_s) r_s
      · have hw : r_out ≤ ‖(euc4ToEuc2Prod z).2‖ := not_lt.mp fun hlt => hz ⟨h0, h1, hlt⟩
        have hsq : r_out ^ 2 ≤ z 2 ^ 2 + z 3 ^ 2 := by
          have h1' : ‖(euc4ToEuc2Prod z).2‖ ^ 2 = z 2 ^ 2 + z 3 ^ 2 := by
            rw [euc2_norm_sq_expand]; simp [euc4ToEuc2Prod]
          nlinarith only [hw, h1', hrin, hrio]
        have hden : 0 < r_out ^ 2 - r_in ^ 2 := by nlinarith only [hrin, hrio]
        have hnp : (r_out ^ 2 - (z 2 ^ 2 + z 3 ^ 2)) / (r_out ^ 2 - r_in ^ 2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith only [hsq]) hden.le
        rw [Real.smoothTransition.zero_of_nonpos hnp, mul_zero]
      · rw [smoothBoxBump1D_eq_zero_of_not_mem (by linarith only [hrs]) h1]; ring
    · rw [smoothBoxBump1D_eq_zero_of_not_mem hab h0]; ring
  ext i; fin_cases i
  · change z 0 + _ = z 0; rw [hδ0, add_zero]
  · rfl
  · rfl
  · rfl

lemma radialShift4D_eq_add_on_core {a b r_s r_in r_out c : ℝ}
    (hab : a < b) (hrs : 0 < r_s) (hrin : 0 ≤ r_in) (hrio : r_in < r_out) {z : Euc4}
    (h0l : a + (b - a) / 3 ≤ z 0) (h0u : z 0 ≤ b - (b - a) / 3)
    (h1 : |z 1| ≤ r_s / 3) (hw : ‖(euc4ToEuc2Prod z).2‖ ≤ r_in) :
    radialShift4D a b r_s r_in r_out c z = WithLp.toLp 2 ![z 0 + c, z 1, z 2, z 3] := by
  have hb0 : smoothBoxBump1D a b (z 0) = 1 := smoothBoxBump1D_eq_one_of_mem hab h0l h0u
  have hb1 : smoothBoxBump1D (-r_s) r_s (z 1) = 1 :=
    smoothBoxBump1D_eq_one_of_mem (by linarith only [hrs])
      (by linarith only [(abs_le.mp h1).1, hrs]) (by linarith only [(abs_le.mp h1).2, hrs])
  have hχ : Real.smoothTransition ((r_out ^ 2 - (z 2 ^ 2 + z 3 ^ 2)) / (r_out ^ 2 - r_in ^ 2)) = 1 := by
    have hsq : z 2 ^ 2 + z 3 ^ 2 ≤ r_in ^ 2 := by
      have h1' : ‖(euc4ToEuc2Prod z).2‖ ^ 2 = z 2 ^ 2 + z 3 ^ 2 := by
        rw [euc2_norm_sq_expand]; simp [euc4ToEuc2Prod]
      nlinarith only [hw, h1', norm_nonneg (euc4ToEuc2Prod z).2, hrin]
    have hden : 0 < r_out ^ 2 - r_in ^ 2 := by nlinarith only [hrin, hrio]
    exact Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr (by linarith only [hsq]))
  unfold radialShift4D; rw [hb0, hb1, hχ]; simp

lemma radialShift4D_is_diffeo {a b r_s r_in r_out c Cb : ℝ}
    (hab : a < b) (hrs : 0 < r_s) (hrin : 0 ≤ r_in) (hrio : r_in < r_out)
    (hCb : ∀ t : ℝ, |deriv (smoothBoxBump1D a b) t| ≤ Cb)
    (hcC : |c| * Cb ≤ 1 / 2) :
    Function.Bijective (radialShift4D a b r_s r_in r_out c) ∧
    ∀ z : Euc4, Function.Bijective (fderiv ℝ (radialShift4D a b r_s r_in r_out c) z) := by
  let fac : ℝ → ℝ → ℝ → ℝ := fun y₁ y₂ y₃ =>
    c * smoothBoxBump1D (-r_s) r_s y₁ *
      Real.smoothTransition ((r_out ^ 2 - (y₂ ^ 2 + y₃ ^ 2)) / (r_out ^ 2 - r_in ^ 2))
  have hfac_abs : ∀ y₁ y₂ y₃ : ℝ, |fac y₁ y₂ y₃| ≤ |c| := fun y₁ y₂ y₃ => by
    dsimp only [fac]
    have hb := smoothBoxBump1D_bounds (-r_s) r_s y₁
    have hχ0 := Real.smoothTransition.nonneg ((r_out ^ 2 - (y₂ ^ 2 + y₃ ^ 2)) / (r_out ^ 2 - r_in ^ 2))
    have hχ1 := Real.smoothTransition.le_one ((r_out ^ 2 - (y₂ ^ 2 + y₃ ^ 2)) / (r_out ^ 2 - r_in ^ 2))
    rw [abs_mul, abs_mul, abs_of_nonneg hb.1, abs_of_nonneg hχ0]
    calc |c| * smoothBoxBump1D (-r_s) r_s y₁ *
          Real.smoothTransition ((r_out ^ 2 - (y₂ ^ 2 + y₃ ^ 2)) / (r_out ^ 2 - r_in ^ 2))
        ≤ |c| * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hb.2 (abs_nonneg c)) hχ1 hχ0 (by positivity)
      _ = |c| := by ring
  have h1d_deriv : ∀ (y₁ y₂ y₃ t : ℝ),
      HasDerivAt (fun s : ℝ => s + fac y₁ y₂ y₃ * smoothBoxBump1D a b s)
        (1 + fac y₁ y₂ y₃ * deriv (smoothBoxBump1D a b) t) t ∧
      (1 / 2 : ℝ) ≤ 1 + fac y₁ y₂ y₃ * deriv (smoothBoxBump1D a b) t := fun y₁ y₂ y₃ t => by
    have hd := ((contDiff_smoothBoxBump1D a b).differentiable (by simp) t).hasDerivAt
    refine ⟨(hasDerivAt_id t).add (hd.const_mul (fac y₁ y₂ y₃)), ?_⟩
    have hprod : |fac y₁ y₂ y₃ * deriv (smoothBoxBump1D a b) t| ≤ 1 / 2 := by
      rw [abs_mul]
      calc |fac y₁ y₂ y₃| * |deriv (smoothBoxBump1D a b) t| ≤ |c| * Cb :=
            mul_le_mul (hfac_abs y₁ y₂ y₃) (hCb t) (abs_nonneg _) (abs_nonneg c)
        _ ≤ 1 / 2 := hcC
    linarith only [(abs_le.mp hprod).1]
  have h1d_sm : ∀ y₁ y₂ y₃ : ℝ, StrictMono (fun s : ℝ => s + fac y₁ y₂ y₃ * smoothBoxBump1D a b s) :=
    fun y₁ y₂ y₃ => strictMono_of_deriv_pos fun t => by
      have h := h1d_deriv y₁ y₂ y₃ t; rw [h.1.deriv]; linarith only [h.2]
  have h1d_surj : ∀ y₁ y₂ y₃ : ℝ, Function.Surjective (fun s : ℝ => s + fac y₁ y₂ y₃ * smoothBoxBump1D a b s) := by
    intro y₁ y₂ y₃ target
    let φ : ℝ → ℝ := fun s => s + fac y₁ y₂ y₃ * smoothBoxBump1D a b s
    have hcont : Continuous φ := continuous_id.add (continuous_const.mul (contDiff_smoothBoxBump1D a b).continuous)
    have hbound : ∀ s, |φ s - s| ≤ |c| := fun s => by
      dsimp only [φ]; rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (smoothBoxBump1D_bounds a b s).1]
      nlinarith only [hfac_abs y₁ y₂ y₃, abs_nonneg c, (smoothBoxBump1D_bounds a b s).1, (smoothBoxBump1D_bounds a b s).2]
    let lo : ℝ := target - |c| - 1
    let hi : ℝ := target + |c| + 1
    have hlo : φ lo ≤ target := by linarith only [(abs_le.mp (hbound lo)).2]
    have hhi : target ≤ φ hi := by linarith only [(abs_le.mp (hbound hi)).1]
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (show lo ≤ hi by dsimp [lo, hi]; linarith [abs_nonneg c])
      hcont.continuousOn ⟨hlo, hhi⟩
    exact ⟨s, hs⟩
  have hbij : Function.Bijective (radialShift4D a b r_s r_in r_out c) := by
    constructor
    · intro z₁ z₂ hEq
      have h1 : z₁ 1 = z₂ 1 := by simpa [radialShift4D] using congrArg (fun w : Euc4 => w 1) hEq
      have h2 : z₁ 2 = z₂ 2 := by simpa [radialShift4D] using congrArg (fun w : Euc4 => w 2) hEq
      have h3 : z₁ 3 = z₂ 3 := by simpa [radialShift4D] using congrArg (fun w : Euc4 => w 3) hEq
      have h0 := congrArg (fun w : Euc4 => w 0) hEq
      change z₁ 0 + c * smoothBoxBump1D a b (z₁ 0) * smoothBoxBump1D (-r_s) r_s (z₁ 1) * _ =
        z₂ 0 + c * smoothBoxBump1D a b (z₂ 0) * smoothBoxBump1D (-r_s) r_s (z₂ 1) * _ at h0
      rw [h1, h2, h3] at h0
      have h0' : z₁ 0 + fac (z₂ 1) (z₂ 2) (z₂ 3) * smoothBoxBump1D a b (z₁ 0) =
          z₂ 0 + fac (z₂ 1) (z₂ 2) (z₂ 3) * smoothBoxBump1D a b (z₂ 0) := by
        dsimp only [fac]; linarith only [h0]
      have hz0 := (h1d_sm (z₂ 1) (z₂ 2) (z₂ 3)).injective h0'
      ext i; fin_cases i <;> assumption
    · intro y
      obtain ⟨s, hs⟩ := h1d_surj (y 1) (y 2) (y 3) (y 0)
      refine ⟨WithLp.toLp 2 ![s, y 1, y 2, y 3], ?_⟩
      ext i; fin_cases i
      · change (radialShift4D a b r_s r_in r_out c (WithLp.toLp 2 ![s, y 1, y 2, y 3])) 0 = y 0
        dsimp only [radialShift4D, fac] at hs ⊢
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        rw [← hs]; ring
      · rfl
      · rfl
      · rfl
  refine ⟨hbij, fun z => ?_⟩
  have hinj : Function.Injective (fderiv ℝ (radialShift4D a b r_s r_in r_out c) z) := by
    rw [injective_iff_map_eq_zero]
    intro ξ hξ
    have hdiff := (contDiff_radialShift4D a b r_s r_in r_out c).differentiable (by simp) z
    have hcoord : ∀ k : Fin 4, (fderiv ℝ (radialShift4D a b r_s r_in r_out c) z ξ) k = 0 := fun k => by
      rw [hξ]; rfl
    have hproj_eq : ∀ k : Fin 4, (k = 1 ∨ k = 2 ∨ k = 3) → ξ k = 0 := fun k hk => by
      have h1 : (EuclideanSpace.proj (𝕜 := ℝ) k) ∘ (radialShift4D a b r_s r_in r_out c) =
          (EuclideanSpace.proj (𝕜 := ℝ) k) := by
        ext w; rcases hk with rfl | rfl | rfl <;> rfl
      have hfd := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z hdiff.hasFDerivAt
      rw [h1] at hfd
      have huniq := hfd.unique (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
      have hev := congrArg (fun L : Euc4 →L[ℝ] ℝ => L ξ) huniq
      simpa [hξ] using hev.symm
    have hξ1 : ξ 1 = 0 := hproj_eq 1 (Or.inl rfl)
    have hξ2 : ξ 2 = 0 := hproj_eq 2 (Or.inr (Or.inl rfl))
    have hξ3 : ξ 3 = 0 := hproj_eq 3 (Or.inr (Or.inr rfl))
    let line : ℝ → Euc4 := fun s => WithLp.toLp 2 ![z 0 + s, z 1, z 2, z 3]
    have hline_0 : line 0 = z := by ext i; fin_cases i <;> simp [line]
    have hline_deriv : HasDerivAt line (WithLp.toLp 2 ![1, (0 : ℝ), 0, 0]) 0 := by
      have hpi : HasDerivAt (fun s : ℝ => fun i : Fin 4 => ![z 0 + s, z 1, z 2, z 3] i)
          (fun i : Fin 4 => ![1, (0 : ℝ), 0, 0] i) 0 := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · exact ((hasDerivAt_const (0 : ℝ) (z 0)).add (hasDerivAt_id (0 : ℝ))).congr_deriv (by simp)
        · exact hasDerivAt_const (0 : ℝ) (z 1)
        · exact hasDerivAt_const (0 : ℝ) (z 2)
        · exact hasDerivAt_const (0 : ℝ) (z 3)
      exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpi
    have hcomp_fd : HasFDerivAt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) ∘ radialShift4D a b r_s r_in r_out c)
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).comp (fderiv ℝ (radialShift4D a b r_s r_in r_out c) z)) (line 0) := by
      rw [hline_0]; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp z hdiff.hasFDerivAt
    have hcomp_d := hcomp_fd.comp_hasDerivAt (0 : ℝ) hline_deriv
    have hval_eq : (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) ∘ radialShift4D a b r_s r_in r_out c) ∘ line) =
        fun s => (z 0 + s) + fac (z 1) (z 2) (z 3) * smoothBoxBump1D a b (z 0 + s) := by
      ext s
      change (z 0 + s) + c * smoothBoxBump1D a b (z 0 + s) * smoothBoxBump1D (-r_s) r_s (z 1) *
          Real.smoothTransition ((r_out ^ 2 - (z 2 ^ 2 + z 3 ^ 2)) / (r_out ^ 2 - r_in ^ 2)) =
        (z 0 + s) + (c * smoothBoxBump1D (-r_s) r_s (z 1) *
          Real.smoothTransition ((r_out ^ 2 - (z 2 ^ 2 + z 3 ^ 2)) / (r_out ^ 2 - r_in ^ 2))) *
          smoothBoxBump1D a b (z 0 + s)
      ring
    have hz0_add : HasDerivAt (fun s : ℝ => z 0 + s) 1 0 :=
      ((hasDerivAt_const (0 : ℝ) (z 0)).add (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
    have hderiv_s : HasDerivAt (fun s : ℝ => (z 0 + s) + fac (z 1) (z 2) (z 3) * smoothBoxBump1D a b (z 0 + s))
        (1 + fac (z 1) (z 2) (z 3) * deriv (smoothBoxBump1D a b) (z 0)) 0 := by
      have h1 := (h1d_deriv (z 1) (z 2) (z 3) (z 0)).1
      rw [← add_zero (z 0)] at h1
      have hc := (h1.comp (0 : ℝ) hz0_add).congr_deriv (by rw [add_zero, mul_one])
      exact hc
    rw [hval_eq] at hcomp_d
    have huniq := hcomp_d.unique hderiv_s
    have hξ_eq : ξ = ξ 0 • WithLp.toLp 2 ![1, (0 : ℝ), 0, 0] := by
      ext i; fin_cases i <;> simp [hξ1, hξ2, hξ3]
    have h0' : ξ 0 * (1 + fac (z 1) (z 2) (z 3) * deriv (smoothBoxBump1D a b) (z 0)) = 0 := by
      have h1 := hcoord 0
      rw [hξ_eq, map_smul, PiLp.smul_apply, smul_eq_mul] at h1
      change ξ 0 * (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).comp
        (fderiv ℝ (radialShift4D a b r_s r_in r_out c) z)) (WithLp.toLp 2 ![1, (0 : ℝ), 0, 0])) = 0 at h1
      rwa [huniq] at h1
    have hpos := (h1d_deriv (z 1) (z 2) (z 3) (z 0)).2
    have hξ0 : ξ 0 = 0 := (mul_eq_zero.mp h0').resolve_right (by linarith only [hpos])
    ext i; fin_cases i <;> assumption
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Open-Embedding Radial-Normal Coordinate-0 Shift (`exists_openEmb_radialShiftDiffeo`)**:
Given ANY smooth open embedding `(W, F, inv)` containing `[a, b] × [-r_s, r_s] × closedBall 0 r_out`
(`0 < r_in < r_out`), constructs a global `SmoothDiffeo4D M` that:
1. Fixes everything outside `F '' {z | z 0 ∈ (a, b) ∧ z 1 ∈ (-r_s, r_s) ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out}`,
2. Preserves coordinates `1, 2, 3` **IDENTICALLY** on `W`,
3. Shifts `(a₀, y₁, w₀, w₁) ↦ (b₀, y₁, w₀, w₁)` rigidly whenever `a₀, b₀ ∈ [a+(b-a)/3, b-(b-a)/3]`,
   `|y₁| ≤ r_s / 3`, and `‖(w₀, w₁)‖ ≤ r_in`! -/
theorem exists_openEmb_radialShiftDiffeo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {W : Set Euc4} {F : Euc4 → M} {inv : M → Euc4}
    (hW_open : IsOpen W) (hFW_open : IsOpen (F '' W))
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W)
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W))
    (hleft : ∀ z ∈ W, inv (F z) = z)
    (hright : ∀ y ∈ F '' W, F (inv y) = y)
    {a b r_s r_in r_out a₀ b₀ : ℝ}
    (hab : a < b) (hrs : 0 < r_s) (hrin : 0 < r_in) (hrio : r_in < r_out)
    (hbox_sub : {z : Euc4 | z 0 ∈ Set.Icc a b ∧ z 1 ∈ Set.Icc (-r_s) r_s ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ r_out} ⊆ W)
    (ha₀l : a + (b - a) / 3 ≤ a₀) (ha₀u : a₀ ≤ b - (b - a) / 3)
    (hb₀l : a + (b - a) / 3 ≤ b₀) (hb₀u : b₀ ≤ b - (b - a) / 3) :
    ∃ φ : SmoothDiffeo4D M,
      (∀ x : M, x ∉ F '' {z : Euc4 | z 0 ∈ Set.Ioo a b ∧ z 1 ∈ Set.Ioo (-r_s) r_s ∧
          ‖(euc4ToEuc2Prod z).2‖ < r_out} → φ x = x) ∧
      (∀ z ∈ W, ∃ z' ∈ W, φ (F z) = F z' ∧ z' 1 = z 1 ∧ z' 2 = z 2 ∧ z' 3 = z 3) ∧
      (∀ (y₁ : ℝ) (w : Euc2), |y₁| ≤ r_s / 3 → ‖w‖ ≤ r_in →
        φ (F (WithLp.toLp 2 ![a₀, y₁, w 0, w 1])) =
          F (WithLp.toLp 2 ![b₀, y₁, w 0, w 1])) := by
  obtain ⟨Cb, hCb0, hCb⟩ := smoothBoxBump1D_deriv_bound hab
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |b₀ - a₀| * Cb)
  let N' : ℕ := N + 1
  have hN'_pos : (0 : ℝ) < (N' : ℝ) := by positivity
  let c : ℝ := (b₀ - a₀) / (N' : ℝ)
  have hcC : |c| * Cb ≤ 1 / 2 := by
    dsimp only [c]; rw [abs_div, abs_of_pos hN'_pos]
    have hN1 : 2 * |b₀ - a₀| * Cb < (N' : ℝ) := by
      have : (N : ℝ) < (N' : ℝ) := by exact_mod_cast Nat.lt_succ_self N
      linarith only [hN, this]
    rw [div_mul_eq_mul_div, div_le_iff₀ hN'_pos]; linarith only [hN1]
  have hstep := radialShift4D_is_diffeo (r_s := r_s) (r_in := r_in) (r_out := r_out) hab hrs hrin.le hrio hCb hcC
  obtain ⟨g_inv, hginv_cd, hg_left, hg_right⟩ :=
    exists_global_contDiff_inv_euc4 (contDiff_radialShift4D a b r_s r_in r_out c) hstep.1 hstep.2
  let K_box : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc a b ∧ z 1 ∈ Set.Icc (-r_s) r_s ∧
    ‖(euc4ToEuc2Prod z).2‖ ≤ r_out}
  let boxOpen : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Ioo a b ∧ z 1 ∈ Set.Ioo (-r_s) r_s ∧
    ‖(euc4ToEuc2Prod z).2‖ < r_out}
  have hKbox_cpt : IsCompact K_box := by
    let S_prod : Set (Euc2 × Euc2) :=
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm '' Set.pi Set.univ (fun i : Fin 2 =>
        match i with | ⟨0, _⟩ => Set.Icc a b | ⟨1, _⟩ => Set.Icc (-r_s) r_s)) ×ˢ
      Metric.closedBall (0 : Euc2) r_out
    have hEq : K_box = euc2ProdToEuc4 '' S_prod := by
      ext z; constructor
      · rintro ⟨h0, h1, hw⟩
        refine ⟨euc4ToEuc2Prod z, ⟨⟨fun i => (euc4ToEuc2Prod z).1 i, fun i _ => ?_, by ext i; rfl⟩,
          mem_closedBall_zero_iff.mpr hw⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
        fin_cases i
        · exact h0
        · exact h1
      · rintro ⟨⟨u, w⟩, ⟨⟨v, hv, rfl⟩, hw⟩, rfl⟩
        exact ⟨hv 0 (mem_univ _), hv 1 (mem_univ _), by
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp hw⟩
    rw [hEq]
    have h1 : IsCompact ((EuclideanSpace.equiv (Fin 2) ℝ).symm '' Set.pi Set.univ (fun i : Fin 2 =>
        match i with | ⟨0, _⟩ => Set.Icc a b | ⟨1, _⟩ => Set.Icc (-r_s) r_s)) :=
      (isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc).image
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
    exact (h1.prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous
  have hg_id : ∀ z, z ∉ K_box → radialShift4D a b r_s r_in r_out c z = z := fun z hz =>
    radialShift4D_eq_id_outside hab hrs hrin.le hrio fun h =>
      hz ⟨Set.Ioo_subset_Icc_self h.1, Set.Ioo_subset_Icc_self h.2.1, h.2.2.le⟩
  obtain ⟨φ₁, hφ₁_F, _, hφ₁_out⟩ := SmoothDiffeo4D.ofOpenEmb hW_open hKbox_cpt hbox_sub
    hFW_open hF_cd hinv_cd hleft hright (radialShift4D a b r_s r_in r_out c) g_inv
    (contDiff_radialShift4D a b r_s r_in r_out c) hginv_cd hg_left hg_right hg_id
  have hφ₁_fix_open : ∀ x : M, x ∉ F '' boxOpen → φ₁ x = x := fun x hx => by
    by_cases hFW : x ∈ F '' W
    · rcases hFW with ⟨z, hz, rfl⟩
      rw [hφ₁_F z hz, radialShift4D_eq_id_outside hab hrs hrin.le hrio (fun h => hx ⟨z, h, rfl⟩)]
    · exact hφ₁_out x (fun h => hFW (Set.image_mono hbox_sub h))
  have hg_W : ∀ z ∈ W, radialShift4D a b r_s r_in r_out c z ∈ W := fun z hz => by
    by_cases hK : z ∈ K_box
    · by_contra hnot
      have h1 := hg_id _ (fun h => hnot (hbox_sub h))
      have h2 := congrArg g_inv h1
      rw [hg_left, hg_left] at h2
      exact hnot (by rw [h2]; exact hz)
    · rw [hg_id z hK]; exact hz
  refine ⟨φ₁.iterate N', fun x hx => SmoothDiffeo4D.iterate_eq_self φ₁ (hφ₁_fix_open x hx) N', ?_, ?_⟩
  · intro z hz
    have hiter : ∀ k : ℕ, ∃ z' ∈ W, (φ₁.iterate k) (F z) = F z' ∧ z' 1 = z 1 ∧ z' 2 = z 2 ∧ z' 3 = z 3 := by
      intro k; induction k with
      | zero => exact ⟨z, hz, rfl, rfl, rfl, rfl⟩
      | succ m ih =>
        rcases ih with ⟨zm, hzmW, hEq, h1, h2, h3⟩
        refine ⟨radialShift4D a b r_s r_in r_out c zm, hg_W zm hzmW, ?_, h1, h2, h3⟩
        rw [SmoothDiffeo4D.iterate_succ_apply, hEq, hφ₁_F zm hzmW]
    exact hiter N'
  · intro y₁ w hy₁ hw
    have hstep_k : ∀ k : ℕ, k ≤ N' →
        (φ₁.iterate k) (F (WithLp.toLp 2 ![a₀, y₁, w 0, w 1])) =
          F (WithLp.toLp 2 ![a₀ + (k : ℝ) * c, y₁, w 0, w 1]) := by
      intro k; induction k with
      | zero => intro _; simp [SmoothDiffeo4D.iterate_zero_apply]
      | succ m ih =>
        intro hm
        rw [SmoothDiffeo4D.iterate_succ_apply, ih (Nat.le_of_succ_le hm)]
        let t_m : ℝ := a₀ + (m : ℝ) * c
        have hm_le : (m : ℝ) ≤ (N' : ℝ) := by exact_mod_cast Nat.le_of_succ_le hm
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hfrac_nn : 0 ≤ (m : ℝ) / (N' : ℝ) := div_nonneg hm_nn hN'_pos.le
        have hfrac_le : (m : ℝ) / (N' : ℝ) ≤ 1 := (div_le_one hN'_pos).mpr hm_le
        have htm_conv : t_m = (1 - (m : ℝ) / (N' : ℝ)) * a₀ + ((m : ℝ) / (N' : ℝ)) * b₀ := by
          dsimp only [t_m, c]; field_simp [hN'_pos.ne']; ring
        have htm_lo : a + (b - a) / 3 ≤ t_m := by rw [htm_conv]; nlinarith only [ha₀l, hb₀l, hfrac_nn, hfrac_le]
        have htm_hi : t_m ≤ b - (b - a) / 3 := by rw [htm_conv]; nlinarith only [ha₀u, hb₀u, hfrac_nn, hfrac_le]
        let z_m : Euc4 := WithLp.toLp 2 ![t_m, y₁, w 0, w 1]
        have hzm_w : (euc4ToEuc2Prod z_m).2 = w := by ext i; fin_cases i <;> rfl
        have hzmW : z_m ∈ W := hbox_sub ⟨⟨by change a ≤ t_m; linarith only [htm_lo, hab],
          by change t_m ≤ b; linarith only [htm_hi, hab]⟩,
          ⟨by change -r_s ≤ y₁; linarith only [(abs_le.mp hy₁).1, hrs],
           by change y₁ ≤ r_s; linarith only [(abs_le.mp hy₁).2, hrs]⟩,
          by rw [hzm_w]; linarith only [hw, hrio]⟩
        rw [hφ₁_F z_m hzmW, radialShift4D_eq_add_on_core hab hrs hrin.le hrio htm_lo htm_hi hy₁ (by rw [hzm_w]; exact hw)]
        congr 1; ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, z_m, t_m, Nat.cast_succ]; ring
        · rfl
        · rfl
        · rfl
    have hfin := hstep_k N' le_rfl
    have hval : a₀ + (N' : ℝ) * c = b₀ := by dsimp only [c]; field_simp [hN'_pos.ne']; ring
    rwa [hval] at hfin

end OpenEmbDiffeoLift

/-! ## Part 2 — Ambient `SmoothDiffeo4D` Transversality + Finite Point Avoidance -/

section AmbientTransversality2_4

private lemma exists_diffeo_avoid_single_point_2_4
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {A B : ℕ}
    {α : Fin A → Euc2 → M} {KA UA : Fin A → Set (Euc2)}
    (hKA_cpt : ∀ i, IsCompact (KA i)) (hUA_open : ∀ i, IsOpen (UA i)) (hKA_sub : ∀ i, KA i ⊆ UA i)
    (hα_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (α i) (UA i))
    {β : Fin B → Euc2 → M} {KB UB : Fin B → Set (Euc2)}
    (hKB_cpt : ∀ j, IsCompact (KB j)) (hUB_open : ∀ j, IsOpen (UB j)) (hKB_sub : ∀ j, KB j ⊆ UB j)
    (hβ_sm : ∀ j, ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (β j) (UB j))
    (htr : ∀ (i : Fin A) (j : Fin B), ∀ x ∈ KA i, ∀ y ∈ KB j, IsManifoldTransverseAt 4 (α i) (β j) x y)
    {S_prev : Set M} (hS_fin : S_prev.Finite)
    (havoid_prev : ∀ (i : Fin A), ∀ x ∈ KA i, α i x ∉ S_prev)
    {Ω : Set M} (hΩ_open : IsOpen Ω) {p : M} (hpΩ : p ∈ Ω) :
    ∃ (K_supp : Set M) (φ : SmoothDiffeo4D M),
      IsCompact K_supp ∧ K_supp ⊆ Ω ∧
      (∀ x ∉ K_supp, φ x = x) ∧
      (∀ (i : Fin A) (j : Fin B), ∀ x ∈ KA i, ∀ y ∈ KB j, IsManifoldTransverseAt 4 (φ ∘ α i) (β j) x y) ∧
      (∀ (i : Fin A), ∀ x ∈ KA i, φ (α i x) ∉ S_prev) ∧
      (∀ (i : Fin A), ∀ x ∈ KA i, φ (α i x) ≠ p) := by
  classical
  let e := chartAt Euc4 p
  have he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas p
  have hp_src : p ∈ e.source := mem_chart_source Euc4 p
  let u₀ : Euc4 := e p
  have hO_tgt : IsOpen (e.target ∩ e.symm ⁻¹' Ω) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hΩ_open
  have hu₀_O : u₀ ∈ e.target ∩ e.symm ⁻¹' Ω :=
    ⟨e.map_source hp_src, by simpa [u₀, e.left_inv hp_src] using hpΩ⟩
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp hO_tgt u₀ hu₀_O
  let r : ℝ := r₂ / 3
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hcb2_sub : Metric.closedBall u₀ (2 * r) ⊆ e.target ∩ e.symm ⁻¹' Ω :=
    (Metric.closedBall_subset_ball (by dsimp [r]; linarith)).trans hr₂_sub
  let C_ch : SmoothChart4D M (∅ : Set M) :=
    { e := e
      e_mem_atlas := he_max
      center := u₀
      radius := 2 * r
      radius_pos := by positivity
      scale := 1
      scale_pos := zero_lt_one
      closedBall_subset_target := fun z hz => (hcb2_sub hz).1
      disjoint_K := disjoint_empty _ }
  obtain ⟨δ_v, hδv_pos, hδv_diffeo⟩ := ambientBumpShift4D_is_diffeo u₀ hr_pos
  have hbb_cd := contDiff_boxBump4D u₀ r
  obtain ⟨B_b, hB_b⟩ := (isCompact_closedBall u₀ r).exists_bound_of_continuousOn
    (hbb_cd.continuous_fderiv (by simp)).continuousOn
  let M_b : ℝ := max 1 B_b
  have hMb_pos : 0 < M_b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbb_fd_le : ∀ z : Euc4, ‖fderiv ℝ (boxBump4D u₀ r) z‖ ≤ M_b := fun z => by
    by_cases hz : z ∈ Metric.closedBall u₀ r
    · exact (hB_b z hz).trans (le_max_right _ _)
    · have hev : boxBump4D u₀ r =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz) fun w hw =>
          boxBump4D_eq_zero_of_not_mem_ball hr_pos fun hb => hw (Metric.ball_subset_closedBall hb)
      rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ)]; simp [hMb_pos.le]
  have hbb_le1 : ∀ z : Euc4, |boxBump4D u₀ r z| ≤ 1 := fun z => by
    unfold boxBump4D
    have b0 := smoothBoxBump1D_bounds (u₀ 0 - r / 2) (u₀ 0 + r / 2) (z 0)
    have b1 := smoothBoxBump1D_bounds (u₀ 1 - r / 2) (u₀ 1 + r / 2) (z 1)
    have b2 := smoothBoxBump1D_bounds (u₀ 2 - r / 2) (u₀ 2 + r / 2) (z 2)
    have b3 := smoothBoxBump1D_bounds (u₀ 3 - r / 2) (u₀ 3 + r / 2) (z 3)
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg b0.1 b1.1) b2.1) b3.1)]
    have h01 : smoothBoxBump1D (u₀ 0 - r / 2) (u₀ 0 + r / 2) (z 0) *
        smoothBoxBump1D (u₀ 1 - r / 2) (u₀ 1 + r / 2) (z 1) ≤ 1 := by
      nlinarith only [b0.1, b0.2, b1.1, b1.2]
    have h012 : smoothBoxBump1D (u₀ 0 - r / 2) (u₀ 0 + r / 2) (z 0) *
        smoothBoxBump1D (u₀ 1 - r / 2) (u₀ 1 + r / 2) (z 1) *
        smoothBoxBump1D (u₀ 2 - r / 2) (u₀ 2 + r / 2) (z 2) ≤ 1 := by
      nlinarith only [h01, mul_nonneg b0.1 b1.1, b2.1, b2.2]
    nlinarith only [h012, mul_nonneg (mul_nonneg b0.1 b1.1) b2.1, b3.1, b3.2]
  let K_supp : Set M := e.symm '' Metric.closedBall u₀ r
  have hKsupp_cpt : IsCompact K_supp :=
    (isCompact_closedBall u₀ r).image_of_continuousOn
      (e.continuousOn_symm.mono fun z hz => (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) hz)).1)
  have hKsupp_sub : K_supp ⊆ Ω := fun _ ⟨z, hz, hEq⟩ =>
    hEq ▸ (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) hz)).2
  let K32 : Set M := e.symm '' Metric.closedBall u₀ (3 * r / 2)
  have hK32_cpt : IsCompact K32 :=
    (isCompact_closedBall u₀ (3 * r / 2)).image_of_continuousOn
      (e.continuousOn_symm.mono fun z hz => (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) hz)).1)
  -- Margin `δ_prev > 0` keeping `φ_v (α i x) ∉ S_prev`.
  obtain ⟨δ_prev, hδprev_pos, hδprev_ok⟩ : ∃ δ_prev > 0, ∀ v : Euc4, ‖v‖ < δ_prev →
      ∀ (i : Fin A), ∀ x ∈ KA i,
        α i x ∈ e.symm '' Metric.ball u₀ r →
        e.symm (ambientBumpShift4D u₀ r v (e (α i x))) ∉ S_prev := by
    let S_in : Set Euc4 := e '' (S_prev ∩ K32)
    have hSin_closed : IsClosed S_in := ((hS_fin.subset inter_subset_left).image e).isClosed
    let A_in : Set Euc4 := ⋃ i : Fin A, e '' (α i '' KA i ∩ K_supp)
    have hAin_cpt : IsCompact A_in := by
      refine isCompact_iUnion fun i => ?_
      have hc : IsCompact (α i '' KA i ∩ K_supp) :=
        ((hKA_cpt i).image_of_continuousOn ((hα_sm i).continuousOn.mono (hKA_sub i))).inter_right hKsupp_cpt.isClosed
      exact hc.image_of_continuousOn (e.continuousOn.mono fun y hy => by
        rcases hy.2 with ⟨z, hz, rfl⟩
        exact e.map_target (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) hz)).1)
    have hdisj : A_in ⊆ S_inᶜ := by
      rintro _ hmem ⟨q, ⟨hqS, hqK⟩, hEq⟩
      rcases mem_iUnion.mp hmem with ⟨i, y, ⟨⟨x, hxK, rfl⟩, hyK⟩, hyEq⟩
      have hy_src : α i x ∈ e.source := by
        rcases hyK with ⟨z, hz, hzEq⟩; rw [← hzEq]
        exact e.map_target (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) hz)).1
      have hq_src : q ∈ e.source := by
        rcases hqK with ⟨z, hz, hzEq⟩; rw [← hzEq]
        exact e.map_target (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) hz)).1
      have hαq : α i x = q := e.injOn hy_src hq_src (hyEq.trans hEq.symm)
      exact havoid_prev i x hxK (hαq.symm ▸ hqS)
    obtain ⟨δ, hδ0, hδ_sub⟩ := hAin_cpt.exists_thickening_subset_open hSin_closed.isOpen_compl hdisj
    refine ⟨min δ (r / 4), lt_min hδ0 (by positivity), fun v hv i x hxK hxball hmemS => ?_⟩
    rcases hxball with ⟨z, hz, hzEq⟩
    have hz_tgt : z ∈ e.target := (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hz))).1
    have hze : e (α i x) = z := by rw [← hzEq, e.right_inv hz_tgt]
    have hdist_v : dist (ambientBumpShift4D u₀ r v z) z < min δ (r / 4) := by
      rw [dist_eq_norm]; unfold ambientBumpShift4D; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      calc |boxBump4D u₀ r z| * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (hbb_le1 z) (norm_nonneg v)
        _ < min δ (r / 4) := by linarith only [hv]
    have hshift_32 : ambientBumpShift4D u₀ r v z ∈ Metric.closedBall u₀ (3 * r / 2) := by
      rw [Metric.mem_closedBall]
      have h1 : dist z u₀ < r := Metric.mem_ball.mp hz
      have h2 : dist (ambientBumpShift4D u₀ r v z) z < r / 4 := lt_of_lt_of_le hdist_v (min_le_right _ _)
      linarith [dist_triangle (ambientBumpShift4D u₀ r v z) z u₀]
    have hsh_tgt : ambientBumpShift4D u₀ r v z ∈ e.target :=
      (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) hshift_32)).1
    rw [hze] at hmemS
    exact hδ_sub (Metric.mem_thickening_iff.mpr ⟨z, mem_iUnion.mpr ⟨i, α i x, ⟨⟨x, hxK, rfl⟩, ⟨z, Metric.ball_subset_closedBall hz, hzEq⟩⟩, hze⟩,
      lt_of_lt_of_le hdist_v (min_le_left _ _)⟩)
      ⟨e.symm (ambientBumpShift4D u₀ r v z), ⟨hmemS, ⟨_, hshift_32, rfl⟩⟩, e.right_inv hsh_tgt⟩
  -- Margin `δ_tr > 0` preserving `IsManifoldTransverseAt 4` for ALL `(i, j)`.
  have hδ_pair : ∀ (i : Fin A) (j : Fin B), ∃ δ_ij > 0, ∀ v : Euc4, ‖v‖ < δ_ij →
      ∀ (φ : SmoothDiffeo4D M),
        (∀ y ∈ C_ch.imgOpenBall, φ y = e.symm (ambientBumpShift4D u₀ r v (e y))) →
        (∀ y ∉ e.symm '' Metric.ball u₀ r, φ y = y) →
        ∀ x ∈ KA i, ∀ y ∈ KB j, IsManifoldTransverseAt 4 (φ ∘ α i) (β j) x y := fun i j => by
    let U₁ : Set (Euc2) := UA i ∩ α i ⁻¹' (e.source ∩ e ⁻¹' Metric.ball u₀ (2 * r))
    let K₁ : Set (Euc2) := KA i ∩ α i ⁻¹' K32
    let U₂ : Set (Euc2) := UB j ∩ β j ⁻¹' (e.source ∩ e ⁻¹' Metric.ball u₀ (2 * r))
    let K₂ : Set (Euc2) := KB j ∩ β j ⁻¹' K32
    have hU₁ : IsOpen U₁ := (hα_sm i).continuousOn.isOpen_inter_preimage (hUA_open i)
      (e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball)
    have hU₂ : IsOpen U₂ := (hβ_sm j).continuousOn.isOpen_inter_preimage (hUB_open j)
      (e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball)
    have hK₁_cl : IsClosed K₁ :=
      ((hα_sm i).continuousOn.mono (hKA_sub i)).preimage_isClosed_of_isClosed (hKA_cpt i).isClosed hK32_cpt.isClosed
    have hK₂_cl : IsClosed K₂ :=
      ((hβ_sm j).continuousOn.mono (hKB_sub j)).preimage_isClosed_of_isClosed (hKB_cpt j).isClosed hK32_cpt.isClosed
    have hK₁ : IsCompact K₁ := (hKA_cpt i).of_isClosed_subset hK₁_cl (fun _ h => h.1)
    have hK₂ : IsCompact K₂ := (hKB_cpt j).of_isClosed_subset hK₂_cl (fun _ h => h.1)
    have hKU₁ : K₁ ⊆ U₁ := fun x ⟨hxK, hx32⟩ => by
      rcases hx32 with ⟨z, hz, hzEq⟩
      have hzt : z ∈ e.target := (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) hz)).1
      refine ⟨hKA_sub i hxK, hzEq ▸ e.map_target hzt, ?_⟩
      rw [mem_preimage, ← hzEq, e.right_inv hzt]
      exact Metric.closedBall_subset_ball (by linarith) hz
    have hKU₂ : K₂ ⊆ U₂ := fun y ⟨hyK, hy32⟩ => by
      rcases hy32 with ⟨z, hz, hzEq⟩
      have hzt : z ∈ e.target := (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) hz)).1
      refine ⟨hKB_sub j hyK, hzEq ▸ e.map_target hzt, ?_⟩
      rw [mem_preimage, ← hzEq, e.right_inv hzt]
      exact Metric.closedBall_subset_ball (by linarith) hz
    have hf₁_cd : ContDiffOn ℝ ∞ (e ∘ α i) U₁ := by
      have hmd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (e ∘ α i) U₁ :=
        (contMDiffOn_of_mem_maximalAtlas he_max).comp ((hα_sm i).mono inter_subset_left) fun x hx => hx.2.1
      exact contMDiffOn_iff_contDiffOn.mp hmd
    have hf₂_cd : ContDiffOn ℝ ∞ (e ∘ β j) U₂ := by
      have hmd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (e ∘ β j) U₂ :=
        (contMDiffOn_of_mem_maximalAtlas he_max).comp ((hβ_sm j).mono inter_subset_left) fun y hy => hy.2.1
      exact contMDiffOn_iff_contDiffOn.mp hmd
    have htr_chart : ∀ x ∈ K₁, ∀ y ∈ K₂, IsTransverseAt (e ∘ α i) (e ∘ β j) x y := fun x hx y hy =>
      (isManifoldTransverseAt_iff_chart
        ((hα_sm i).contMDiffAt ((hUA_open i).mem_nhds (hKA_sub i hx.1)))
        ((hβ_sm j).contMDiffAt ((hUB_open j).mem_nhds (hKB_sub j hy.1)))
        he_max (hKU₁ hx).2.1 (hKU₂ hy).2.1).mp (htr i j x hx.1 y hy.1)
    obtain ⟨η, hη0, hη_ok⟩ := exists_c1_margin_transverse_compact (by omega : 2 + 2 = 4)
      hU₁ hK₁ hKU₁ hU₂ hK₂ hKU₂ (hf₁_cd.of_le (by simp)) (hf₂_cd.of_le (by simp)) htr_chart
    obtain ⟨M_α0, hMα0⟩ := hK₁.exists_bound_of_continuousOn
      ((hf₁_cd.continuousOn_fderiv_of_isOpen hU₁ (by simp)).mono hKU₁)
    let M_α : ℝ := max 1 M_α0
    have hMα_pos : 0 < M_α := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let δ_ij : ℝ := min (r / 4) (min η (η / (2 * M_b * M_α)))
    have hδij_pos : 0 < δ_ij := lt_min (by positivity) (lt_min hη0 (by positivity))
    refine ⟨δ_ij, hδij_pos, fun v hv φ hφ_on hφ_out x hxK y hyK => ?_⟩
    by_cases hx32 : α i x ∈ K32
    · by_cases hy32 : β j y ∈ K32
      · have hx1 : x ∈ K₁ := ⟨hxK, hx32⟩
        have hy2 : y ∈ K₂ := ⟨hyK, hy32⟩
        have hφ_cd_at : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (φ ∘ α i) x :=
          φ.contMDiff_fwd.contMDiffAt.comp x ((hα_sm i).contMDiffAt ((hUA_open i).mem_nhds (hKA_sub i hxK)))
        have hβ_cd_at : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (β j) y :=
          (hβ_sm j).contMDiffAt ((hUB_open j).mem_nhds (hKB_sub j hyK))
        have hφα_src : φ (α i x) ∈ e.source := by
          rcases hx32 with ⟨z, hz, hzEq⟩
          have hzt : z ∈ e.target := (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) hz)).1
          have hz_open : α i x ∈ C_ch.imgOpenBall := ⟨z, Metric.closedBall_subset_ball (by linarith) hz, hzEq⟩
          rw [hφ_on _ hz_open, ← hzEq, e.right_inv hzt]
          have hsh : ambientBumpShift4D u₀ r v z ∈ Metric.closedBall u₀ (2 * r) := by
            rw [Metric.mem_closedBall]
            have h1 : dist z u₀ ≤ 3 * r / 2 := Metric.mem_closedBall.mp hz
            have h2 : dist (ambientBumpShift4D u₀ r v z) z ≤ ‖v‖ := by
              rw [dist_eq_norm]; unfold ambientBumpShift4D; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
              exact mul_le_of_le_one_left (norm_nonneg v) (hbb_le1 z)
            have hv4 : ‖v‖ < r / 4 := lt_of_lt_of_le hv (min_le_left _ _)
            linarith [dist_triangle (ambientBumpShift4D u₀ r v z) z u₀]
          exact e.map_target (hcb2_sub hsh).1
        rw [isManifoldTransverseAt_iff_chart hφ_cd_at hβ_cd_at he_max hφα_src (hKU₂ hy2).2.1]
        refine hη_ok (e ∘ (φ ∘ α i)) (fun x' hx' => ?_) x hx1 y hy2
        have hx'U : x' ∈ U₁ := hKU₁ hx'
        have hev : (e ∘ (φ ∘ α i)) =ᶠ[𝓝 x'] (ambientBumpShift4D u₀ r v) ∘ (e ∘ α i) := by
          let W_x : Set (Euc2) := U₁ ∩ (e ∘ α i) ⁻¹' Metric.ball u₀ (7 * r / 4)
          have hWx_open : IsOpen W_x := (hf₁_cd.continuousOn.isOpen_inter_preimage hU₁ Metric.isOpen_ball)
          have hx'Wx : x' ∈ W_x := by
            refine ⟨hx'U, ?_⟩
            rcases hx'.2 with ⟨z, hz, hzEq⟩
            have hzt : z ∈ e.target := (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) hz)).1
            change e (α i x') ∈ Metric.ball u₀ (7 * r / 4)
            rw [← hzEq, e.right_inv hzt]; exact Metric.closedBall_subset_ball (by linarith) hz
          filter_upwards [hWx_open.mem_nhds hx'Wx] with z hz
          have hz_open : α i z ∈ C_ch.imgOpenBall := by
            refine ⟨e (α i z), Metric.ball_subset_ball (by linarith) hz.2, e.left_inv hz.1.2.1⟩
          have hsh_2r : ambientBumpShift4D u₀ r v (e (α i z)) ∈ Metric.closedBall u₀ (2 * r) := by
            rw [Metric.mem_closedBall]
            have h1 : dist (e (α i z)) u₀ < 7 * r / 4 := Metric.mem_ball.mp hz.2
            have h2 : dist (ambientBumpShift4D u₀ r v (e (α i z))) (e (α i z)) ≤ ‖v‖ := by
              rw [dist_eq_norm]; unfold ambientBumpShift4D; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
              exact mul_le_of_le_one_left (norm_nonneg v) (hbb_le1 _)
            have hv4 : ‖v‖ < r / 4 := lt_of_lt_of_le hv (min_le_left _ _)
            linarith [dist_triangle (ambientBumpShift4D u₀ r v (e (α i z))) (e (α i z)) u₀]
          change e (φ (α i z)) = ambientBumpShift4D u₀ r v (e (α i z))
          rw [hφ_on _ hz_open, e.right_inv (hcb2_sub hsh_2r).1]
        constructor
        · rw [hev.eq_of_nhds]; change ‖ambientBumpShift4D u₀ r v (e (α i x')) - e (α i x')‖ < η
          unfold ambientBumpShift4D; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
          have hvη : ‖v‖ < η := lt_of_lt_of_le hv ((min_le_right _ _).trans (min_le_left _ _))
          calc |boxBump4D u₀ r (e (α i x'))| * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (hbb_le1 _) (norm_nonneg v)
            _ < η := by linarith only [hvη]
        · rw [hev.fderiv_eq]
          have hd1 : DifferentiableAt ℝ (e ∘ α i) x' :=
            (hf₁_cd.contDiffAt (hU₁.mem_nhds hx'U)).differentiableAt (by simp)
          have hd2 : HasFDerivAt (ambientBumpShift4D u₀ r v)
              (ContinuousLinearMap.id ℝ Euc4 + (fderiv ℝ (boxBump4D u₀ r) (e (α i x'))).smulRight v) (e (α i x')) :=
            (hasFDerivAt_id _).add ((hbb_cd.differentiable (by simp) _).hasFDerivAt.smul_const v)
          rw [fderiv_comp x' hd2.differentiableAt hd1]
          dsimp only [Function.comp_apply]
          rw [hd2.fderiv, ContinuousLinearMap.add_comp, ContinuousLinearMap.id_comp, add_sub_cancel_left]
          have hnorm_sm : ‖(fderiv ℝ (boxBump4D u₀ r) (e (α i x'))).smulRight v‖ ≤ M_b * ‖v‖ := by
            rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
            intro ξ
            change ‖(fderiv ℝ (boxBump4D u₀ r) (e (α i x')) ξ) • v‖ ≤ M_b * ‖v‖ * ‖ξ‖
            rw [norm_smul, Real.norm_eq_abs]
            have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (boxBump4D u₀ r) (e (α i x'))) ξ
            rw [Real.norm_eq_abs] at h1
            have h2 := mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right (hbb_fd_le _) (norm_nonneg ξ))) (norm_nonneg v)
            linarith only [h2]
          have hnorm_f : ‖fderiv ℝ (e ∘ α i) x'‖ ≤ M_α := (hMα0 x' hx').trans (le_max_right _ _)
          have hv_m : ‖v‖ < η / (2 * M_b * M_α) := lt_of_lt_of_le hv ((min_le_right _ _).trans (min_le_right _ _))
          have hprod_lt : (M_b * ‖v‖) * M_α < η := by
            have h1 : M_b * ‖v‖ * M_α < M_b * (η / (2 * M_b * M_α)) * M_α := by
              have hpos : 0 < M_b * M_α := by positivity
              nlinarith only [hv_m, hpos]
            have h2 : M_b * (η / (2 * M_b * M_α)) * M_α = η / 2 := by
              field_simp [hMb_pos.ne', hMα_pos.ne']
            linarith only [h1, h2, hη0]
          calc ‖((fderiv ℝ (boxBump4D u₀ r) (e (α i x'))).smulRight v).comp (fderiv ℝ (e ∘ α i) x')‖
              ≤ ‖(fderiv ℝ (boxBump4D u₀ r) (e (α i x'))).smulRight v‖ * ‖fderiv ℝ (e ∘ α i) x'‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (M_b * ‖v‖) * M_α := mul_le_mul hnorm_sm hnorm_f (norm_nonneg _) (by positivity)
            _ < η := hprod_lt
      · -- `α i x ∈ K32` and `β j y ∉ K32`: impossible for `φ (α i x) = β j y`!
        intro hEq
        dsimp only [Function.comp_apply] at hEq
        by_cases hball : α i x ∈ e.symm '' Metric.ball u₀ r
        · rcases hball with ⟨z, hz, hzEq⟩
          have hzt : z ∈ e.target := (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hz))).1
          have hz_open : α i x ∈ C_ch.imgOpenBall := ⟨z, Metric.ball_subset_ball (by linarith) hz, hzEq⟩
          rw [hφ_on _ hz_open, ← hzEq, e.right_inv hzt] at hEq
          have hsh : ambientBumpShift4D u₀ r v z ∈ Metric.closedBall u₀ (3 * r / 2) := by
            rw [Metric.mem_closedBall]
            have h1 : dist z u₀ < r := Metric.mem_ball.mp hz
            have h2 : dist (ambientBumpShift4D u₀ r v z) z ≤ ‖v‖ := by
              rw [dist_eq_norm]; unfold ambientBumpShift4D; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
              exact mul_le_of_le_one_left (norm_nonneg v) (hbb_le1 z)
            have hv4 : ‖v‖ < r / 4 := lt_of_lt_of_le hv (min_le_left _ _)
            linarith [dist_triangle (ambientBumpShift4D u₀ r v z) z u₀]
          exact False.elim (hy32 (hEq ▸ ⟨_, hsh, rfl⟩))
        · rw [hφ_out _ hball] at hEq; exact False.elim (hy32 (hEq ▸ hx32))
    · -- `α i x ∉ K32`: `φ = id` on an open neighborhood of `α i x`!
      have hev_φ : φ =ᶠ[𝓝 (α i x)] id :=
        Filter.eventually_of_mem (hK32_cpt.isClosed.isOpen_compl.mem_nhds hx32) fun y hy =>
          hφ_out y fun hb => hy (Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))) hb)
      have hev_α : (φ ∘ α i) =ᶠ[𝓝 x] α i :=
        (((hα_sm i).continuousOn.continuousAt ((hUA_open i).mem_nhds (hKA_sub i hxK))).eventually hev_φ)
      have hEq_x : φ (α i x) = α i x := hev_α.eq_of_nhds
      intro hxy
      change LinearMap.range (fderiv ℝ (chartAt Euc4 (φ (α i x)) ∘ (φ ∘ α i)) x).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (chartAt Euc4 (φ (α i x)) ∘ β j) y).toLinearMap = ⊤
      have hfd_eq : fderiv ℝ (chartAt Euc4 (φ (α i x)) ∘ (φ ∘ α i)) x =
          fderiv ℝ (chartAt Euc4 (α i x) ∘ α i) x := by
        rw [hEq_x]
        exact (hev_α.fun_comp (chartAt Euc4 (α i x))).fderiv_eq
      rw [hfd_eq, hEq_x]
      exact htr i j x hxK y hyK (hEq_x ▸ hxy)
  choose δ_ij hδij_pos hδij_ok using hδ_pair
  let S_pair : Finset (Fin A × Fin B) := Finset.univ
  let δ_tr : ℝ := if hne : S_pair.Nonempty then (S_pair.image fun ab => δ_ij ab.1 ab.2).min' (hne.image _) else 1
  have hδtr_pos : 0 < δ_tr := by
    dsimp only [δ_tr]; split_ifs with hne
    · rw [Finset.lt_min'_iff]; intro s hs
      rcases Finset.mem_image.mp hs with ⟨ab, -, rfl⟩; exact hδij_pos ab.1 ab.2
    · exact zero_lt_one
  have hδtr_le : ∀ i j, δ_tr ≤ δ_ij i j := fun i j => by
    dsimp only [δ_tr]
    have hne : S_pair.Nonempty := ⟨(i, j), Finset.mem_univ _⟩
    simp only [hne, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  let δ_tot : ℝ := min δ_v (min (r / 12) (min δ_prev δ_tr))
  have hδtot_pos : 0 < δ_tot := lt_min hδv_pos (lt_min (by positivity) (lt_min hδprev_pos hδtr_pos))
  -- Forbidden parameter values `Bad_p ⊆ Euc4` (measure zero by lower-to-higher Sard `2 < 4`!).
  let U_i : Fin A → Set (Euc2) := fun i => UA i ∩ α i ⁻¹' e.source
  let F_i : Fin A → Euc2 → Euc4 := fun i x => u₀ - e (α i x)
  have hBad_zero : volume (⋃ i : Fin A, F_i i '' U_i i) = 0 := by
    refine measure_iUnion_null fun i => volume_image_eq_zero_of_lt (by omega : 2 < 4) ?_
    have hUopen : IsOpen (U_i i) := (hα_sm i).continuousOn.isOpen_inter_preimage (hUA_open i) e.open_source
    have hmd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (e ∘ α i) (U_i i) :=
      (contMDiffOn_of_mem_maximalAtlas he_max).comp ((hα_sm i).mono inter_subset_left) fun x hx => hx.2
    exact (contDiffOn_const.sub (contMDiffOn_iff_contDiffOn.mp hmd)).differentiableOn (by simp)
  have hball_pos : 0 < volume (Metric.ball (0 : Euc4) δ_tot) :=
    Metric.isOpen_ball.measure_pos (volume : Measure Euc4) ⟨0, Metric.mem_ball_self hδtot_pos⟩
  have hne_good : (Metric.ball (0 : Euc4) δ_tot \ ⋃ i : Fin A, F_i i '' U_i i).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : Metric.ball (0 : Euc4) δ_tot ⊆ ⋃ i : Fin A, F_i i '' U_i i := Set.sdiff_eq_empty.mp hemp
    have hle : volume (Metric.ball (0 : Euc4) δ_tot) ≤ volume (⋃ i : Fin A, F_i i '' U_i i) := measure_mono hsub
    rw [hBad_zero] at hle; exact absurd (lt_of_lt_of_le hball_pos hle) (lt_irrefl 0)
  obtain ⟨v, hv_ball, hv_not_bad⟩ := hne_good
  have hv_norm : ‖v‖ < δ_tot := by simpa [Metric.mem_ball, dist_zero_right] using hv_ball
  have hv_dv : ‖v‖ < δ_v := lt_of_lt_of_le hv_norm (min_le_left _ _)
  have hv_r12 : ‖v‖ < r / 12 := lt_of_lt_of_le hv_norm ((min_le_right _ _).trans (min_le_left _ _))
  have hv_prev : ‖v‖ < δ_prev := lt_of_lt_of_le hv_norm ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hv_tr : ‖v‖ < δ_tr := lt_of_lt_of_le hv_norm ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hvd := hδv_diffeo v hv_dv
  obtain ⟨φ, hφ_on, hφ_out⟩ := SmoothDiffeo4D.ofChartDiffeo C_ch hr_pos (show r < 2 * r by linarith)
    (ambientBumpShift4D u₀ r v) (contDiff_ambientBumpShift4D u₀ r v) hvd.1 hvd.2
    (fun z hz => ambientBumpShift4D_eq_id_outside hr_pos v hz)
  refine ⟨K_supp, φ, hKsupp_cpt, hKsupp_sub,
    fun x hx => hφ_out x (fun hb => hx (Set.image_mono Metric.ball_subset_closedBall hb)),
    fun i j x hxK y hyK => hδij_ok i j v (lt_of_lt_of_le hv_tr (hδtr_le i j)) φ hφ_on hφ_out x hxK y hyK,
    fun i x hxK => ?_, fun i x hxK hEq => ?_⟩
  · by_cases hb : α i x ∈ e.symm '' Metric.ball u₀ r
    · have hopen : α i x ∈ C_ch.imgOpenBall := Set.image_mono (Metric.ball_subset_ball (by linarith)) hb
      rw [hφ_on _ hopen]; exact hδprev_ok v hv_prev i x hxK hb
    · rw [hφ_out _ hb]; exact havoid_prev i x hxK
  · by_cases hb : α i x ∈ e.symm '' Metric.ball u₀ r
    · rcases hb with ⟨z, hz, hzEq⟩
      have hzt : z ∈ e.target := (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hz))).1
      have hopen : α i x ∈ C_ch.imgOpenBall := ⟨z, Metric.ball_subset_ball (by linarith) hz, hzEq⟩
      rw [hφ_on _ hopen, ← hzEq, e.right_inv hzt] at hEq
      have hsh_2r : ambientBumpShift4D u₀ r v z ∈ Metric.closedBall u₀ (2 * r) := by
        rw [Metric.mem_closedBall]
        have h1 : dist z u₀ < r := Metric.mem_ball.mp hz
        have h2 : dist (ambientBumpShift4D u₀ r v z) z ≤ ‖v‖ := by
          rw [dist_eq_norm]; unfold ambientBumpShift4D; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg v) (hbb_le1 z)
        linarith [dist_triangle (ambientBumpShift4D u₀ r v z) z u₀, hv_r12]
      have hzeq := congrArg e hEq
      rw [e.right_inv (hcb2_sub hsh_2r).1] at hzeq
      change ambientBumpShift4D u₀ r v z = u₀ at hzeq
      have hdist_u0 : ‖z - u₀‖ < r / 12 := by
        have h1 : z - u₀ = -(boxBump4D u₀ r z • v) := by
          unfold ambientBumpShift4D at hzeq
          exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, hzeq, sub_self])
        rw [h1, norm_neg, norm_smul, Real.norm_eq_abs]
        calc |boxBump4D u₀ r z| * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (hbb_le1 z) (norm_nonneg v)
          _ < r / 12 := by linarith only [hv_r12]
      have hcore : boxBump4D u₀ r z = 1 := boxBump4D_eq_one_on_core hr_pos fun k => by
        have hk := PiLp.norm_apply_le (z - u₀) k; rw [Real.norm_eq_abs, PiLp.sub_apply] at hk
        linarith only [hk, hdist_u0, hr_pos]
      unfold ambientBumpShift4D at hzeq; rw [hcore, one_smul] at hzeq
      have hv_eq : v = u₀ - e (α i x) := by
        rw [← hzEq, e.right_inv hzt]; exact eq_sub_of_add_eq' hzeq
      exact hv_not_bad (mem_iUnion.mpr ⟨i, x, ⟨hKA_sub i hxK,
        show α i x ∈ e.source by rw [← hzEq]; exact e.map_target hzt⟩, hv_eq.symm⟩)
    · rw [hφ_out _ hb] at hEq
      exact hb ⟨u₀, Metric.mem_ball_self hr_pos, by rw [hEq]; exact e.left_inv hp_src⟩

/-- **Ambient `SmoothDiffeo4D` Transversality + Finite-Point Avoidance (`exists_ambient_transverse_diffeo_2_4`)**:
Given finite families of smooth 2D sheets `α i` (on compact `KA i ⊆ UA i`) and `β j` (on compact
`KB j ⊆ UB j`), a finite set of points `P_pts ⊆ Ω`, and an open set `Ω ⊇ ⋃ j, β j '' KB j`,
produces a compactly supported global `SmoothDiffeo4D M` `Φ` (`K_supp ⊆ Ω`) such that:
1. Every `Φ ∘ α i` is manifold-transverse (`IsManifoldTransverseAt 4`) to every `β j` on `KA i × KB j`,
2. Every `Φ (α i x)` (`x ∈ KA i`) avoids `P_pts`! -/
theorem exists_ambient_transverse_diffeo_2_4
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {A B : ℕ}
    {α : Fin A → Euc2 → M} {KA UA : Fin A → Set (Euc2)}
    (hKA_cpt : ∀ i, IsCompact (KA i)) (hUA_open : ∀ i, IsOpen (UA i)) (hKA_sub : ∀ i, KA i ⊆ UA i)
    (hα_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (α i) (UA i))
    {β : Fin B → Euc2 → M} {KB UB : Fin B → Set (Euc2)}
    (hKB_cpt : ∀ j, IsCompact (KB j)) (hUB_open : ∀ j, IsOpen (UB j)) (hKB_sub : ∀ j, KB j ⊆ UB j)
    (hβ_sm : ∀ j, ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (β j) (UB j))
    {P_pts : Set M} (hP_fin : P_pts.Finite)
    {Ω : Set M} (hΩ_open : IsOpen Ω)
    (hKB_Ω : ∀ j, β j '' KB j ⊆ Ω) (hP_Ω : P_pts ⊆ Ω) :
    ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M),
      IsCompact K_supp ∧ K_supp ⊆ Ω ∧
      (∀ x ∉ K_supp, Φ x = x) ∧
      (∀ (i : Fin A) (j : Fin B), ∀ x ∈ KA i, ∀ y ∈ KB j, IsManifoldTransverseAt 4 (Φ ∘ α i) (β j) x y) ∧
      (∀ (i : Fin A), ∀ x ∈ KA i, Φ (α i x) ∉ P_pts) := by
  classical
  obtain ⟨K₀, H₀, _, hK₀_cpt, hK₀_sub, hH₀_fwd, hH₀_bwd, hH₀_fix, _, _, _, _, htr₀⟩ :=
    exists_transverse_diffeo_on_manifold (by omega : 2 + 2 = 4)
      hKA_cpt hUA_open hKA_sub hα_sm hKB_cpt hUB_open hKB_sub hβ_sm hΩ_open hKB_Ω
  let Φ₀ : SmoothDiffeo4D M := ⟨H₀, hH₀_fwd, hH₀_bwd⟩
  have hind : ∀ (S : Finset M), (↑S : Set M) ⊆ Ω →
      ∃ (K_s : Set M) (Ψ : SmoothDiffeo4D M),
        IsCompact K_s ∧ K_s ⊆ Ω ∧
        (∀ x ∉ K_s, Ψ x = x) ∧
        (∀ (i : Fin A) (j : Fin B), ∀ x ∈ KA i, ∀ y ∈ KB j, IsManifoldTransverseAt 4 (Ψ ∘ (Φ₀ ∘ α i)) (β j) x y) ∧
        (∀ (i : Fin A), ∀ x ∈ KA i, Ψ (Φ₀ (α i x)) ∉ (↑S : Set M)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨∅, SmoothDiffeo4D.refl M, isCompact_empty, empty_subset _, fun _ _ => rfl, htr₀, fun _ _ _ => by simp⟩
    | @insert p s hps ih =>
      intro hpsΩ
      have hsΩ : (↑s : Set M) ⊆ Ω := fun q hq => hpsΩ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hq))
      have hpΩ : p ∈ Ω := hpsΩ (Finset.mem_coe.mpr (Finset.mem_insert_self p s))
      obtain ⟨K_s, Ψ_s, hKs_cpt, hKs_sub, hΨs_fix, htr_s, hav_s⟩ := ih hsΩ
      have hα_s : ∀ i, ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (Ψ_s ∘ (Φ₀ ∘ α i)) (UA i) := fun i =>
        Ψ_s.contMDiff_fwd.comp_contMDiffOn (Φ₀.contMDiff_fwd.comp_contMDiffOn (hα_sm i))
      obtain ⟨K_p, φ_p, hKp_cpt, hKp_sub, hφp_fix, htr_p, hav_s', hav_p⟩ :=
        exists_diffeo_avoid_single_point_2_4 hKA_cpt hUA_open hKA_sub hα_s
          hKB_cpt hUB_open hKB_sub hβ_sm htr_s s.finite_toSet hav_s hΩ_open hpΩ
      refine ⟨K_s ∪ K_p, Ψ_s.trans φ_p, hKs_cpt.union hKp_cpt, union_subset hKs_sub hKp_sub,
        fun x hx => by
          have h1 : Ψ_s x = x := hΨs_fix x (fun h => hx (Or.inl h))
          have h2 : φ_p x = x := hφp_fix x (fun h => hx (Or.inr h))
          change φ_p (Ψ_s x) = x; rw [h1, h2],
        htr_p, fun i x hxK hmem => ?_⟩
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hmem) with rfl | hms
      · exact hav_p i x hxK rfl
      · exact hav_s' i x hxK hms
  obtain ⟨K_s, Ψ, hKs_cpt, hKs_sub, hΨ_fix, htr_fin, hav_fin⟩ :=
    hind hP_fin.toFinset (by simpa [Set.Finite.coe_toFinset] using hP_Ω)
  refine ⟨K₀ ∪ K_s, Φ₀.trans Ψ, hK₀_cpt.union hKs_cpt, union_subset hK₀_sub hKs_sub,
    fun x hx => by
      have h1 : Φ₀ x = x := hH₀_fix x (fun h => hx (Or.inl h))
      have h2 : Ψ x = x := hΨ_fix x (fun h => hx (Or.inr h))
      change Ψ (Φ₀ x) = x; rw [h1, h2],
    htr_fin, fun i x hxK hp => hav_fin i x hxK (by
      rw [Set.Finite.coe_toFinset]; exact hp)⟩

end AmbientTransversality2_4

/-! ## Part 3 — Local Transverse Fiber Straightening (`exists_local_fiber_straighten_diffeo`) -/

section LocalFiberStraightening

/-- Compactly supported 2D box bump equal to `1` on `|u i - c i| ≤ r / 6` and `0` outside `ball c r`. -/
def boxBump2D (c : Euc2) (r : ℝ) (u : Euc2) : ℝ :=
  smoothBoxBump1D (c 0 - r / 2) (c 0 + r / 2) (u 0) *
  smoothBoxBump1D (c 1 - r / 2) (c 1 + r / 2) (u 1)

lemma contDiff_boxBump2D (c : Euc2) (r : ℝ) : ContDiff ℝ ∞ (boxBump2D c r) :=
  ((contDiff_smoothBoxBump1D _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
    ((contDiff_smoothBoxBump1D _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

lemma boxBump2D_bounds (c : Euc2) (r : ℝ) (u : Euc2) : 0 ≤ boxBump2D c r u ∧ boxBump2D c r u ≤ 1 := by
  unfold boxBump2D
  have b0 := smoothBoxBump1D_bounds (c 0 - r / 2) (c 0 + r / 2) (u 0)
  have b1 := smoothBoxBump1D_bounds (c 1 - r / 2) (c 1 + r / 2) (u 1)
  exact ⟨mul_nonneg b0.1 b1.1, by nlinarith only [b0.1, b0.2, b1.1, b1.2]⟩

lemma boxBump2D_eq_one_on_core {c : Euc2} {r : ℝ} (hr : 0 < r) {u : Euc2}
    (hu : ‖u - c‖ ≤ r / 6) : boxBump2D c r u = 1 := by
  have hc : ∀ i : Fin 2, |u i - c i| ≤ r / 6 := fun i => by
    have h := PiLp.norm_apply_le (u - c) i; rw [Real.norm_eq_abs] at h; exact h.trans hu
  unfold boxBump2D
  have h0 : smoothBoxBump1D (c 0 - r / 2) (c 0 + r / 2) (u 0) = 1 :=
    smoothBoxBump1D_eq_one_of_mem (by linarith only [hr])
      (by linarith only [(abs_le.mp (hc 0)).1, hr]) (by linarith only [(abs_le.mp (hc 0)).2, hr])
  have h1 : smoothBoxBump1D (c 1 - r / 2) (c 1 + r / 2) (u 1) = 1 :=
    smoothBoxBump1D_eq_one_of_mem (by linarith only [hr])
      (by linarith only [(abs_le.mp (hc 1)).1, hr]) (by linarith only [(abs_le.mp (hc 1)).2, hr])
  rw [h0, h1, mul_one]

lemma boxBump2D_eq_zero_outside {c : Euc2} {r : ℝ} (hr : 0 < r) {u : Euc2}
    (hu : u ∉ Metric.ball c (3 * r / 4)) : boxBump2D c r u = 0 := by
  have hnot : ¬ (u 0 ∈ Set.Ioo (c 0 - r / 2) (c 0 + r / 2) ∧ u 1 ∈ Set.Ioo (c 1 - r / 2) (c 1 + r / 2)) := by
    rintro ⟨h0, h1⟩; apply hu
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖u - c‖ ^ 2 < (3 * r / 4) ^ 2 := by
      rw [euc2_norm_sq_expand]
      change (u 0 - c 0) ^ 2 + (u 1 - c 1) ^ 2 < (3 * r / 4) ^ 2
      nlinarith only [h0.1, h0.2, h1.1, h1.2, hr]
    nlinarith only [hsq, norm_nonneg (u - c), hr]
  unfold boxBump2D
  by_cases h0 : u 0 ∈ Set.Ioo (c 0 - r / 2) (c 0 + r / 2)
  · rw [smoothBoxBump1D_eq_zero_of_not_mem (by linarith only [hr]) (fun h1 => hnot ⟨h0, h1⟩), mul_zero]
  · rw [smoothBoxBump1D_eq_zero_of_not_mem (by linarith only [hr]) h0, zero_mul]

set_option maxHeartbeats 800000 in
/-- **Local Transverse Fiber Straightening (`exists_local_fiber_straighten_diffeo`)**:
Given a smooth open embedding `(W, F, inv)` around `(u₀, 0)` and a smooth 2D sheet `α : Euc2 → M`
transversely intersecting `u ↦ F (u, 0)` at `α x₀ = F (u₀, 0)`, constructs a tiny local
`w`-preserving `SmoothDiffeo4D M` `Φ` (fixing everything outside `F '' ball (u₀, 0) r_max`)
such that inside a small neighborhood `Metric.ball x₀ δ_x` of `x₀`:
- For every `w ∈ closedBall 0 r_w`, `∃ x ∈ Metric.ball x₀ δ_x, Φ (α x) = F (u₀, w)`, AND
- For every `x ∈ Metric.ball x₀ δ_x`, whenever `Φ (α x) = F (u, w)` with `‖w‖ ≤ r_w`, **`u = u₀`**! -/
theorem exists_local_fiber_straighten_diffeo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {W : Set Euc4} {F : Euc4 → M} {inv : M → Euc4}
    (hW_open : IsOpen W) (hFW_open : IsOpen (F '' W))
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W)
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W))
    (hleft : ∀ z ∈ W, inv (F z) = z)
    (hright : ∀ y ∈ F '' W, F (inv y) = y)
    {u₀ : Euc2} {r_max : ℝ} (hrmax_pos : 0 < r_max)
    (hball_W : Metric.closedBall (euc2ProdToEuc4 (u₀, 0)) r_max ⊆ W)
    {U_α : Set (Euc2)} (hUα_open : IsOpen U_α) {α : Euc2 → M}
    (hα_cd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ α U_α)
    {x₀ : Euc2} (hx₀U : x₀ ∈ U_α)
    (hα_hit : α x₀ = F (euc2ProdToEuc4 (u₀, 0)))
    (htr : IsManifoldTransverseAt 4 α (fun u : Euc2 => F (euc2ProdToEuc4 (u, 0))) x₀ u₀) :
    ∃ (δ_x r_w : ℝ) (Φ : SmoothDiffeo4D M),
      0 < δ_x ∧ 0 < r_w ∧ Metric.ball x₀ δ_x ⊆ U_α ∧
      (∀ y ∉ F '' Metric.ball (euc2ProdToEuc4 (u₀, 0)) r_max, Φ y = y) ∧
      (∀ z ∈ W, ∃ z' ∈ W, Φ (F z) = F z' ∧ (euc4ToEuc2Prod z').2 = (euc4ToEuc2Prod z).2) ∧
      (∀ w : Euc2, ‖w‖ ≤ r_w → ∃ x ∈ Metric.ball x₀ δ_x, Φ (α x) = F (euc2ProdToEuc4 (u₀, w))) ∧
      (∀ x ∈ Metric.ball x₀ δ_x, ∀ z ∈ W, Φ (α x) = F z →
        ‖(euc4ToEuc2Prod z).2‖ ≤ r_w → (euc4ToEuc2Prod z).1 = u₀) := by
  classical
  have hz₀_W : euc2ProdToEuc4 (u₀, 0) ∈ W := hball_W (Metric.mem_closedBall_self hrmax_pos.le)
  let U_in : Set (Euc2) := U_α ∩ α ⁻¹' (F '' W)
  have hUin_open : IsOpen U_in := hα_cd.continuousOn.isOpen_inter_preimage hUα_open hFW_open
  have hx₀_in : x₀ ∈ U_in := ⟨hx₀U, show α x₀ ∈ F '' W by rw [hα_hit]; exact ⟨_, hz₀_W, rfl⟩⟩
  let q_α : Euc2 → Euc4 := inv ∘ α
  have hqα_cd : ContDiffOn ℝ ∞ q_α U_in := by
    have hmd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ q_α U_in :=
      hinv_cd.comp (hα_cd.mono inter_subset_left) fun x hx => hx.2
    exact contMDiffOn_iff_contDiffOn.mp hmd
  -- Show `h(x) := (euc4ToEuc2Prod (inv (α x))).2` has bijective Fréchet derivative at `x₀`!
  let h : Euc2 → Euc2 := fun x => (euc4ToEuc2Prod (q_α x)).2
  have hh_cd : ContDiffOn ℝ ∞ h U_in := euc4SndCLM.contDiff.comp_contDiffOn hqα_cd
  have hh_x₀ : h x₀ = 0 := by
    change (euc4ToEuc2Prod (inv (α x₀))).2 = 0
    rw [hα_hit, hleft _ hz₀_W, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hh_bij : Function.Bijective (fderiv ℝ h x₀) := by
    -- Pull transversality into `W` via `inv ∘ F = id`!
    let e₀ := chartAt Euc4 (α x₀)
    have htr0 : LinearMap.range (fderiv ℝ (e₀ ∘ α) x₀).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (e₀ ∘ fun u : Euc2 => F (euc2ProdToEuc4 (u, 0))) u₀).toLinearMap = ⊤ :=
      htr hα_hit
    have hF_diff : DifferentiableAt ℝ (e₀ ∘ F) (euc2ProdToEuc4 (u₀, 0)) := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e₀ ∘ F) (euc2ProdToEuc4 (u₀, 0)) :=
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e₀.open_source.mem_nhds (hα_hit ▸ mem_chart_source Euc4 _))).comp _ (hF_cd.contMDiffAt (hW_open.mem_nhds hz₀_W))
      exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
    have hinv_diff : DifferentiableAt ℝ (inv ∘ e₀.symm) (e₀ (α x₀)) := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (inv ∘ e₀.symm) (e₀ (α x₀)) :=
        (hinv_cd.contMDiffAt (hFW_open.mem_nhds (by rw [e₀.left_inv (mem_chart_source Euc4 _), hα_hit]; exact ⟨_, hz₀_W, rfl⟩))).comp _
          ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e₀.open_target.mem_nhds (e₀.map_source (mem_chart_source Euc4 _))))
      exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
    let L_inv : Euc4 →L[ℝ] Euc4 := fderiv ℝ (inv ∘ e₀.symm) (e₀ (α x₀))
    have hL_surj : Function.Surjective L_inv := by
      have hev : (inv ∘ e₀.symm) ∘ (e₀ ∘ F) =ᶠ[𝓝 (euc2ProdToEuc4 (u₀, 0))] id := by
        have hopen : IsOpen (W ∩ F ⁻¹' e₀.source) :=
          hF_cd.continuousOn.isOpen_inter_preimage hW_open e₀.open_source
        filter_upwards [hopen.mem_nhds ⟨hz₀_W, show F (euc2ProdToEuc4 (u₀, 0)) ∈ e₀.source by
          rw [← hα_hit]; exact mem_chart_source Euc4 _⟩] with z hz
        simp only [Function.comp_apply, id_eq]; rw [e₀.left_inv hz.2, hleft z hz.1]
      have h1 : HasFDerivAt (inv ∘ e₀.symm) L_inv ((e₀ ∘ F) (euc2ProdToEuc4 (u₀, 0))) := by
        dsimp only [Function.comp_apply]; rw [← hα_hit]; exact hinv_diff.hasFDerivAt
      have hc := (h1.comp (euc2ProdToEuc4 (u₀, 0)) hF_diff.hasFDerivAt).congr_of_eventuallyEq hev.symm
      have hcomp_id := hc.unique (hasFDerivAt_id _)
      intro w; exact ⟨fderiv ℝ (e₀ ∘ F) (euc2ProdToEuc4 (u₀, 0)) w, by
        simpa using DFunLike.congr_fun hcomp_id w⟩
    have hfd_q : fderiv ℝ q_α x₀ = L_inv.comp (fderiv ℝ (e₀ ∘ α) x₀) := by
      have hev : q_α =ᶠ[𝓝 x₀] (inv ∘ e₀.symm) ∘ (e₀ ∘ α) := by
        have hopen : IsOpen (U_α ∩ α ⁻¹' e₀.source) :=
          hα_cd.continuousOn.isOpen_inter_preimage hUα_open e₀.open_source
        filter_upwards [hopen.mem_nhds ⟨hx₀U, mem_chart_source Euc4 _⟩] with x hx
        simp only [q_α, Function.comp_apply]; rw [e₀.left_inv hx.2]
      have hα_d : DifferentiableAt ℝ (e₀ ∘ α) x₀ := by
        have hmd : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (e₀ ∘ α) x₀ :=
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e₀.open_source.mem_nhds (mem_chart_source Euc4 _))).comp x₀ (hα_cd.contMDiffAt (hUα_open.mem_nhds hx₀U))
        exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
      exact (hinv_diff.hasFDerivAt.comp x₀ hα_d.hasFDerivAt).congr_of_eventuallyEq hev |>.fderiv
    have hi0_d : DifferentiableAt ℝ (fun u : Euc2 => euc2ProdToEuc4 (u, 0)) u₀ :=
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by simp : (∞ : WithTop ℕ∞) ≠ 0) u₀
    have hfd_F0 : fderiv ℝ (fun u : Euc2 => euc2ProdToEuc4 (u, 0)) u₀ =
        L_inv.comp (fderiv ℝ (e₀ ∘ fun u : Euc2 => F (euc2ProdToEuc4 (u, 0))) u₀) := by
      have hev : (fun u : Euc2 => euc2ProdToEuc4 (u, 0)) =ᶠ[𝓝 u₀]
          (inv ∘ e₀.symm) ∘ (e₀ ∘ fun u : Euc2 => F (euc2ProdToEuc4 (u, 0))) := by
        let i0 : Euc2 → Euc4 := fun u => euc2ProdToEuc4 (u, 0)
        have hi0_cont : Continuous i0 := euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)
        have hopen : IsOpen (i0 ⁻¹' (W ∩ F ⁻¹' e₀.source)) :=
          (hF_cd.continuousOn.isOpen_inter_preimage hW_open e₀.open_source).preimage hi0_cont
        filter_upwards [hopen.mem_nhds ⟨hz₀_W, show F (euc2ProdToEuc4 (u₀, 0)) ∈ e₀.source by
          rw [← hα_hit]; exact mem_chart_source Euc4 _⟩] with u hu
        simp only [Function.comp_apply]; rw [e₀.left_inv hu.2, hleft _ hu.1]
      have hF0_d : DifferentiableAt ℝ ((e₀ ∘ F) ∘ fun u : Euc2 => euc2ProdToEuc4 (u, 0)) u₀ :=
        hF_diff.comp u₀ hi0_d
      have hinv_u : HasFDerivAt (inv ∘ e₀.symm) L_inv ((e₀ ∘ fun u : Euc2 => F (euc2ProdToEuc4 (u, 0))) u₀) := by
        dsimp only [Function.comp_apply]; rw [← hα_hit]; exact hinv_diff.hasFDerivAt
      exact (hinv_u.comp u₀ hF0_d.hasFDerivAt).congr_of_eventuallyEq hev |>.fderiv
    have hsurj : Function.Surjective (fderiv ℝ h x₀) := fun w => by
      obtain ⟨y, hy⟩ := hL_surj (euc2ProdToEuc4 (0, w))
      have hy_mem : y ∈ LinearMap.range (fderiv ℝ (e₀ ∘ α) x₀).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (e₀ ∘ fun u : Euc2 => F (euc2ProdToEuc4 (u, 0))) u₀).toLinearMap := by
        rw [htr0]; trivial
      rcases Submodule.mem_sup.mp hy_mem with ⟨_, ⟨ξ₁, rfl⟩, _, ⟨ξ₂, rfl⟩, rfl⟩
      refine ⟨ξ₁, ?_⟩
      change L_inv (fderiv ℝ (e₀ ∘ α) x₀ ξ₁ +
        fderiv ℝ (e₀ ∘ fun u : Euc2 => F (euc2ProdToEuc4 (u, 0))) u₀ ξ₂) = euc2ProdToEuc4 (0, w) at hy
      have hsum : euc2ProdToEuc4 (0, w) = fderiv ℝ q_α x₀ ξ₁ +
          fderiv ℝ (fun u : Euc2 => euc2ProdToEuc4 (u, 0)) u₀ ξ₂ := by
        rw [hfd_q, hfd_F0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add, hy]
      have hzero2 : euc4SndCLM (fderiv ℝ (fun u : Euc2 => euc2ProdToEuc4 (u, 0)) u₀ ξ₂) = 0 := by
        have h1 : euc4SndCLM ∘ (fun u : Euc2 => euc2ProdToEuc4 (u, 0)) = fun _ => (0 : Euc2) := by
          ext u i; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
        have hd := euc4SndCLM.hasFDerivAt.comp u₀ hi0_d.hasFDerivAt
        rw [h1] at hd
        have huniq := hd.unique (hasFDerivAt_const (0 : Euc2) u₀)
        simpa using DFunLike.congr_fun huniq ξ₂
      have hfd_h : fderiv ℝ h x₀ = euc4SndCLM.comp (fderiv ℝ q_α x₀) :=
        (euc4SndCLM.hasFDerivAt.comp x₀ ((hqα_cd.contDiffAt (hUin_open.mem_nhds hx₀_in)).differentiableAt (by simp)).hasFDerivAt).fderiv
      have happ := congrArg euc4SndCLM hsum
      rw [map_add, hzero2, add_zero] at happ
      change euc4SndCLM (euc2ProdToEuc4 (0, w)) = _ at happ
      rw [show euc4SndCLM (euc2ProdToEuc4 (0, w)) = w by simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]] at happ
      rw [hfd_h, ContinuousLinearMap.comp_apply]; exact happ.symm
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
  -- Apply IFT (`HasStrictFDerivAt.toOpenPartialHomeomorph`) to `h` at `x₀`!
  let Lh : Euc2 ≃L[ℝ] Euc2 := ContinuousLinearEquiv.ofBijective (fderiv ℝ h x₀)
    (LinearMap.ker_eq_bot.mpr hh_bij.1) (LinearMap.range_eq_top.mpr hh_bij.2)
  have hsf_h : HasStrictFDerivAt h (Lh : Euc2 →L[ℝ] Euc2) x₀ :=
    (hh_cd.contDiffAt (hUin_open.mem_nhds hx₀_in)).hasStrictFDerivAt_fderiv (by simp)
  let loc := hsf_h.toOpenPartialHomeomorph h
  have hx₀_src : x₀ ∈ loc.source := hsf_h.mem_toOpenPartialHomeomorph_source
  have h0_tgt : (0 : Euc2) ∈ loc.target := hh_x₀ ▸ loc.mapsTo hx₀_src
  -- Shrink `loc.source ∩ U_in` to an open neighborhood where `det (fderiv ℝ h x) ≠ 0`,
  -- so `loc.symm` is `ContDiffOn ℝ ∞` on an open ball around `0`!
  have hdet_h_open : IsOpen (U_in ∩ {x : Euc2 | LinearMap.det (fderiv ℝ h x).toLinearMap ≠ 0}) := by
    have hfd_c : ContinuousOn (fderiv ℝ h) U_in := hh_cd.continuousOn_fderiv_of_isOpen hUin_open (by simp)
    have hmat : Continuous (fun L : Euc2 →L[ℝ] Euc2 =>
        Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L.toLinearMap)) := by
      refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
      have heval : Continuous (fun L : Euc2 →L[ℝ] Euc2 =>
          (L ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis j)) i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ContinuousLinearMap.apply ℝ Euc2 _).continuous
      simpa [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr] using heval
    have hdet_c : ContinuousOn (fun x => LinearMap.det (fderiv ℝ h x).toLinearMap) U_in := by
      have hEq : (fun x => LinearMap.det (fderiv ℝ h x).toLinearMap) =
          (fun L : Euc2 →L[ℝ] Euc2 =>
            Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
              (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L.toLinearMap)) ∘ (fderiv ℝ h) := by
        ext x; exact (LinearMap.det_toMatrix _ _).symm
      rw [hEq]; exact hmat.comp_continuousOn hfd_c
    exact hdet_c.isOpen_inter_preimage hUin_open isOpen_ne
  have hsrc_in : IsOpen (loc.source ∩ (U_in ∩ {x : Euc2 | LinearMap.det (fderiv ℝ h x).toLinearMap ≠ 0})) :=
    loc.open_source.inter hdet_h_open
  obtain ⟨δ_x0, hδx0_pos, hδx0_sub_det⟩ := Metric.isOpen_iff.mp hsrc_in x₀
    ⟨hx₀_src, hx₀_in, (det_ne_zero_iff_bijective (fderiv ℝ h x₀)).mpr hh_bij⟩
  have hδx0_sub : Metric.ball x₀ δ_x0 ⊆ loc.source ∩ U_in :=
    hδx0_sub_det.trans fun _ hx => ⟨hx.1, hx.2.1⟩
  let V_tgt : Set Euc2 := loc.target ∩ loc.symm ⁻¹' Metric.ball x₀ δ_x0
  have hVtgt_open : IsOpen V_tgt := loc.continuousOn_symm.isOpen_inter_preimage loc.open_target Metric.isOpen_ball
  have h0_Vtgt : (0 : Euc2) ∈ V_tgt := ⟨h0_tgt, by
    change loc.symm 0 ∈ Metric.ball x₀ δ_x0
    rw [← hh_x₀]; change loc.symm (loc x₀) ∈ Metric.ball x₀ δ_x0
    rw [loc.left_inv hx₀_src]; exact Metric.mem_ball_self hδx0_pos⟩
  obtain ⟨r_w1, hrw1_pos, hrw1_sub_v⟩ := Metric.isOpen_iff.mp hVtgt_open 0 h0_Vtgt
  have hrw1_sub : Metric.ball (0 : Euc2) r_w1 ⊆ V_tgt ∩ V_tgt := fun w hw => ⟨hrw1_sub_v hw, hrw1_sub_v hw⟩
  have hloc_cd_V : ContDiffOn ℝ ∞ loc.symm V_tgt := by
    intro w hw
    let x := loc.symm w
    have hx_det := hδx0_sub_det hw.2
    have hx_bij : Function.Bijective (fderiv ℝ h x) := (det_ne_zero_iff_bijective (fderiv ℝ h x)).mp hx_det.2.2
    let Lx : Euc2 ≃L[ℝ] Euc2 := ContinuousLinearEquiv.ofBijective (fderiv ℝ h x)
      (LinearMap.ker_eq_bot.mpr hx_bij.1) (LinearMap.range_eq_top.mpr hx_bij.2)
    have hsf_x : HasStrictFDerivAt h (Lx : Euc2 →L[ℝ] Euc2) x :=
      (hh_cd.contDiffAt (hUin_open.mem_nhds hx_det.2.1)).hasStrictFDerivAt_fderiv (by simp)
    let loc_x := hsf_x.toOpenPartialHomeomorph h
    have hx_src_x : x ∈ loc_x.source := hsf_x.mem_toOpenPartialHomeomorph_source
    have hxw : h x = w := loc.right_inv hw.1
    have hw_tgt_x : w ∈ loc_x.target := hxw ▸ loc_x.mapsTo hx_src_x
    have hcd_x : ContDiffAt ℝ ∞ loc_x.symm w :=
      hxw ▸ (hh_cd.contDiffAt (hUin_open.mem_nhds hx_det.2.1)).to_localInverse hsf_x.hasFDerivAt (by simp)
    have hev : (loc.symm : Euc2 → Euc2) =ᶠ[𝓝 w] loc_x.symm := by
      have hopen : IsOpen (loc.target ∩ loc_x.target ∩ loc_x.symm ⁻¹' loc.source) :=
        (loc_x.continuousOn_symm.mono inter_subset_right).isOpen_inter_preimage
          (loc.open_target.inter loc_x.open_target) loc.open_source
      have hw_in : w ∈ loc.target ∩ loc_x.target ∩ loc_x.symm ⁻¹' loc.source :=
        ⟨⟨hw.1, hw_tgt_x⟩, by
          change loc_x.symm w ∈ loc.source
          rw [← hxw]; change loc_x.symm (loc_x x) ∈ loc.source
          rw [loc_x.left_inv hx_src_x]; exact hx_det.1⟩
      have hl : (loc : Euc2 → Euc2) = h := hsf_h.toOpenPartialHomeomorph_coe
      have hl_x : (loc_x : Euc2 → Euc2) = h := hsf_x.toOpenPartialHomeomorph_coe
      filter_upwards [hopen.mem_nhds hw_in] with z hz
      exact loc.injOn (loc.map_target hz.1.1) hz.2 ((loc.right_inv hz.1.1).trans
        ((loc_x.right_inv hz.1.2).symm.trans ((congrFun hl_x _).trans (congrFun hl _).symm)))
    exact (hcd_x.congr_of_eventuallyEq hev).contDiffWithinAt
  -- Define `g(w) := (euc4ToEuc2Prod (q_α (loc.symm w))).1`, `ContDiffOn ℝ ∞ g (ball 0 r_w1)` with `g 0 = u₀`!
  let g : Euc2 → Euc2 := fun w => (euc4ToEuc2Prod (q_α (loc.symm w))).1
  have hg_cd1 : ContDiffOn ℝ ∞ g (Metric.ball 0 r_w1) :=
    euc4FstCLM.contDiff.comp_contDiffOn
      (hqα_cd.comp (hloc_cd_V.mono hrw1_sub_v) fun w hw => (hδx0_sub (hrw1_sub_v hw).2).2)
  have hg0 : g 0 = u₀ := by
    change (euc4ToEuc2Prod (inv (α (loc.symm 0)))).1 = u₀
    have hl0 : loc.symm 0 = x₀ := by rw [← hh_x₀]; exact loc.left_inv hx₀_src
    rw [hl0, hα_hit, hleft _ hz₀_W, euc4ToEuc2Prod_euc2ProdToEuc4]
  -- Choose `r_u = r_max / 4`, compute derivative bound `M_u` of `boxBump2D u₀ r_u`, then shrink `r_w_box`!
  let r_u : ℝ := r_max / 4
  have hru_pos : 0 < r_u := by dsimp [r_u]; positivity
  obtain ⟨B_u, hBu⟩ := (isCompact_closedBall u₀ r_u).exists_bound_of_continuousOn
    ((contDiff_boxBump2D u₀ r_u).continuous_fderiv (by simp)).continuousOn
  let M_u : ℝ := max 1 B_u
  have hMu_pos : 0 < M_u := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbu_fd : ∀ u : Euc2, ‖fderiv ℝ (boxBump2D u₀ r_u) u‖ ≤ M_u := fun u => by
    by_cases hu : u ∈ Metric.closedBall u₀ r_u
    · exact (hBu u hu).trans (le_max_right _ _)
    · have hev : boxBump2D u₀ r_u =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hu) fun z hz =>
          boxBump2D_eq_zero_outside hru_pos fun hb =>
            hz (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hb))
      rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ)]; simp [hMu_pos.le]
  let ε_g : ℝ := min (r_u / 12) (1 / (4 * M_u))
  have hεg_pos : 0 < ε_g := lt_min (by positivity) (by positivity)
  have hg_cont0 : ContinuousAt g 0 :=
    hg_cd1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrw1_pos))
  obtain ⟨δ_g, hδg_pos, hδg⟩ := Metric.continuousAt_iff.mp hg_cont0 ε_g hεg_pos
  let r_w_box : ℝ := min (r_w1 / 2) (min (δ_g / 2) (r_max / 4))
  have hrwbox_pos : 0 < r_w_box := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hrwbox_lt1 : r_w_box < r_w1 := by have := min_le_left (r_w1 / 2) (min (δ_g / 2) (r_max / 4)); linarith only [this, hrw1_pos]
  have hrwbox_ltg : r_w_box < δ_g := by
    have hle : r_w_box ≤ δ_g / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [hle, hδg_pos]
  have hrwbox_lemax : r_w_box ≤ r_max / 4 := (min_le_right _ _).trans (min_le_right _ _)
  -- Global smooth shear `S(u, w) = (u - boxBump2D u₀ r_u u • g_ext w, w)`!
  let g_ext : Euc2 → Euc2 := fun w =>
    if w ∈ Metric.ball (0 : Euc2) r_w_box then boxBump2D 0 r_w_box w • (g w - u₀) else 0
  have hgext_cd : ContDiff ℝ ∞ g_ext := by
    rw [contDiff_iff_contDiffAt]; intro w
    by_cases hw : w ∈ Metric.ball (0 : Euc2) r_w_box
    · have hev : g_ext =ᶠ[𝓝 w] fun z => boxBump2D 0 r_w_box z • (g z - u₀) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) fun z hz => if_pos hz
      have h1 : ContDiffAt ℝ ∞ (fun z => boxBump2D 0 r_w_box z • (g z - u₀)) w :=
        (contDiff_boxBump2D 0 r_w_box).contDiffAt.smul
          ((hg_cd1.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hrwbox_lt1.le hw))).sub contDiffAt_const)
      exact h1.congr_of_eventuallyEq hev
    · have hnot34 : w ∉ Metric.closedBall (0 : Euc2) (7 * r_w_box / 8) := fun h =>
        hw (Metric.closedBall_subset_ball (by linarith only [hrwbox_pos]) h)
      have hev : g_ext =ᶠ[𝓝 w] fun _ => (0 : Euc2) :=
        Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot34) fun z hz => by
          dsimp only [g_ext]; split_ifs with hzb
          · rw [boxBump2D_eq_zero_outside hrwbox_pos (fun hb => hz (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hrwbox_pos]) hb))), zero_smul]
          · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hgext_le : ∀ w : Euc2, ‖g_ext w‖ ≤ ε_g := fun w => by
    dsimp only [g_ext]; split_ifs with hw
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (boxBump2D_bounds 0 r_w_box w).1]
      have hgw : ‖g w - u₀‖ < ε_g := by
        have h := hδg (show dist w 0 < δ_g by rw [dist_zero_right]; exact lt_trans (mem_ball_zero_iff.mp hw) hrwbox_ltg)
        rwa [hg0, dist_eq_norm] at h
      exact (mul_le_of_le_one_left (norm_nonneg _) (boxBump2D_bounds 0 r_w_box w).2).trans hgw.le
    · rw [norm_zero]; exact hεg_pos.le
  let S : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - boxBump2D u₀ r_u (euc4ToEuc2Prod z).1 • g_ext (euc4ToEuc2Prod z).2,
      (euc4ToEuc2Prod z).2)
  have hS_cd : ContDiff ℝ ∞ S :=
    euc2ProdToEuc4CLM.contDiff.comp
      ((euc4FstCLM.contDiff.sub (((contDiff_boxBump2D u₀ r_u).comp euc4FstCLM.contDiff).smul
        (hgext_cd.comp euc4SndCLM.contDiff))).prodMk euc4SndCLM.contDiff)
  have hlip_u : ∀ (w u₁ u₂ : Euc2),
      ‖boxBump2D u₀ r_u u₁ • g_ext w - boxBump2D u₀ r_u u₂ • g_ext w‖ ≤ (1 / 4 : ℝ) * ‖u₁ - u₂‖ := fun w u₁ u₂ => by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := boxBump2D u₀ r_u) (s := Set.univ) (C := M_u)
      (fun u _ => (contDiff_boxBump2D u₀ r_u).differentiable (by simp) u) (fun u _ => hbu_fd u)
      convex_univ (mem_univ u₂) (mem_univ u₁)
    rw [Real.norm_eq_abs] at hmv
    have hε4 : ε_g ≤ 1 / (4 * M_u) := min_le_right _ _
    have h1 : |boxBump2D u₀ r_u u₁ - boxBump2D u₀ r_u u₂| * ‖g_ext w‖ ≤ (M_u * ‖u₁ - u₂‖) * (1 / (4 * M_u)) :=
      mul_le_mul hmv ((hgext_le w).trans hε4) (norm_nonneg _) (by positivity)
    have h2 : (M_u * ‖u₁ - u₂‖) * (1 / (4 * M_u)) = (1 / 4 : ℝ) * ‖u₁ - u₂‖ := by field_simp [hMu_pos.ne']
    linarith only [h1, h2]
  have hS_bij : Function.Bijective S := by
    constructor
    · intro z₁ z₂ hEq
      have hpr := congrArg euc4ToEuc2Prod hEq
      simp only [S, euc4ToEuc2Prod_euc2ProdToEuc4] at hpr
      have hwEq : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := (Prod.mk.inj hpr).2
      have huEq := (Prod.mk.inj hpr).1
      rw [hwEq] at huEq
      have hsub : (euc4ToEuc2Prod z₁).1 - (euc4ToEuc2Prod z₂).1 =
          boxBump2D u₀ r_u (euc4ToEuc2Prod z₁).1 • g_ext (euc4ToEuc2Prod z₂).2 -
          boxBump2D u₀ r_u (euc4ToEuc2Prod z₂).1 • g_ext (euc4ToEuc2Prod z₂).2 :=
        sub_eq_sub_iff_sub_eq_sub.mp huEq
      have hn : ‖(euc4ToEuc2Prod z₁).1 - (euc4ToEuc2Prod z₂).1‖ ≤ (1 / 4 : ℝ) * ‖(euc4ToEuc2Prod z₁).1 - (euc4ToEuc2Prod z₂).1‖ := by
        conv_lhs => rw [hsub]
        exact hlip_u _ _ _
      have hu12 : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 :=
        sub_eq_zero.mp (norm_eq_zero.mp (by linarith only [hn, norm_nonneg ((euc4ToEuc2Prod z₁).1 - (euc4ToEuc2Prod z₂).1)]))
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext hu12 hwEq]
    · intro y
      let yu := (euc4ToEuc2Prod y).1
      let yw := (euc4ToEuc2Prod y).2
      let T : Euc2 → Euc2 := fun u => yu + boxBump2D u₀ r_u u • g_ext yw
      have hT : ContractingWith (⟨1 / 4, by norm_num⟩ : NNReal) T := by
        refine ⟨by change (1 / 4 : ℝ) < 1; norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ => ?_⟩
        change dist (yu + boxBump2D u₀ r_u u₁ • g_ext yw) (yu + boxBump2D u₀ r_u u₂ • g_ext yw) ≤ (1 / 4 : ℝ) * dist u₁ u₂
        rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub]
        exact hlip_u yw u₁ u₂
      obtain ⟨u, hu_fix, -, -⟩ := hT.exists_fixedPoint 0 (by simp)
      refine ⟨euc2ProdToEuc4 (u, yw), ?_⟩
      dsimp only [S]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h1 : u - boxBump2D u₀ r_u u • g_ext yw = yu := by
        have h : yu + boxBump2D u₀ r_u u • g_ext yw = u := hu_fix
        exact sub_eq_of_eq_add h.symm
      rw [h1]; exact euc2ProdToEuc4_euc4ToEuc2Prod y
  have hS_fd : ∀ z : Euc4, Function.Bijective (fderiv ℝ S z) := fun z => by
    have hinj : Function.Injective (fderiv ℝ S z) := by
      rw [injective_iff_map_eq_zero]; intro ξ hξ
      have hdiff := hS_cd.differentiable (by simp) z
      have h2_eq : euc4SndCLM ∘ S = euc4SndCLM := by ext w i; simp [S, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hξ2 : (euc4ToEuc2Prod ξ).2 = 0 := by
        have hfd := euc4SndCLM.hasFDerivAt.comp z hdiff.hasFDerivAt
        rw [h2_eq] at hfd
        have huniq := hfd.unique euc4SndCLM.hasFDerivAt
        have h0 : euc4SndCLM ξ = 0 := by simpa [hξ] using (DFunLike.congr_fun huniq ξ).symm
        exact h0
      let u := (euc4ToEuc2Prod z).1
      let w := (euc4ToEuc2Prod z).2
      let ξ₁ := (euc4ToEuc2Prod ξ).1
      have hξ_eq : ξ = euc2ProdToEuc4 (ξ₁, 0) := by
        conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod ξ]
        congr 1; exact Prod.ext rfl hξ2
      let slice : Euc2 → Euc2 := fun u' => u' - boxBump2D u₀ r_u u' • g_ext w
      have hsl_fd : HasFDerivAt slice
          (ContinuousLinearMap.id ℝ Euc2 - (fderiv ℝ (boxBump2D u₀ r_u) u).smulRight (g_ext w)) u :=
        (hasFDerivAt_id u).sub (((contDiff_boxBump2D u₀ r_u).differentiable (by simp) u).hasFDerivAt.smul_const (g_ext w))
      let emb : Euc2 → Euc4 := fun u' => euc2ProdToEuc4 (u', w)
      have hemb_d : HasFDerivAt emb (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2)) u := by
        have h1 : HasFDerivAt (fun u' : Euc2 => (u', w)) (ContinuousLinearMap.inl ℝ Euc2 Euc2) u :=
          (hasFDerivAt_id u).prodMk (hasFDerivAt_const w u)
        exact euc2ProdToEuc4CLM.hasFDerivAt.comp u h1
      have hcomp_eq : (euc4FstCLM ∘ S) ∘ emb = slice := by
        ext u' i; simp [S, emb, slice, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hemb_u : emb u = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      have hcomp_d := ((euc4FstCLM.hasFDerivAt (x := S (emb u))).comp (emb u)
        (by rw [hemb_u]; exact hdiff.hasFDerivAt)).comp u hemb_d
      rw [hcomp_eq] at hcomp_d
      have huniq := hcomp_d.unique hsl_fd
      have h0 : ξ₁ - (fderiv ℝ (boxBump2D u₀ r_u) u ξ₁) • g_ext w = 0 := by
        have h := DFunLike.congr_fun huniq ξ₁
        have harg : (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2)) ξ₁ = ξ := by
          rw [hξ_eq]; rfl
        simpa [harg, hξ] using h.symm
      have hn : ‖ξ₁‖ ≤ (1 / 4 : ℝ) * ‖ξ₁‖ := by
        have h1 : ξ₁ = (fderiv ℝ (boxBump2D u₀ r_u) u ξ₁) • g_ext w := sub_eq_zero.mp h0
        have hle_op : |fderiv ℝ (boxBump2D u₀ r_u) u ξ₁| ≤ M_u * ‖ξ₁‖ := by
          have hop : |fderiv ℝ (boxBump2D u₀ r_u) u ξ₁| ≤ ‖fderiv ℝ (boxBump2D u₀ r_u) u‖ * ‖ξ₁‖ := by
            simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ (boxBump2D u₀ r_u) u) ξ₁
          exact hop.trans (mul_le_mul_of_nonneg_right (hbu_fd u) (norm_nonneg ξ₁))
        calc ‖ξ₁‖ = ‖(fderiv ℝ (boxBump2D u₀ r_u) u ξ₁) • g_ext w‖ := by conv_lhs => rw [h1]
          _ = |fderiv ℝ (boxBump2D u₀ r_u) u ξ₁| * ‖g_ext w‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ (M_u * ‖ξ₁‖) * (1 / (4 * M_u)) :=
            mul_le_mul hle_op ((hgext_le w).trans (min_le_right _ _)) (norm_nonneg _) (by positivity)
          _ = (1 / 4 : ℝ) * ‖ξ₁‖ := by field_simp [hMu_pos.ne']
      have hξ₁0 : ξ₁ = 0 := norm_eq_zero.mp (by linarith only [hn, norm_nonneg ξ₁])
      rw [hξ_eq, hξ₁0]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  obtain ⟨S_inv, hSinv_cd, hS_left, hS_right⟩ := exists_global_contDiff_inv_euc4 hS_cd hS_bij hS_fd
  let K_S : Set Euc4 := Metric.closedBall (euc2ProdToEuc4 (u₀, 0)) (3 * r_max / 4)
  have hKS_sub_ball : K_S ⊆ Metric.ball (euc2ProdToEuc4 (u₀, 0)) r_max :=
    Metric.closedBall_subset_ball (by linarith only [hrmax_pos])
  have hS_id : ∀ z, z ∉ K_S → S z = z := fun z hz => by
    have hnot : ¬ (‖(euc4ToEuc2Prod z).1 - u₀‖ < 3 * r_u / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < r_w_box) := by
      rintro ⟨hu, hw⟩; apply hz
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsq : ‖z - euc2ProdToEuc4 (u₀, 0)‖ ^ 2 = ‖(euc4ToEuc2Prod z).1 - u₀‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand, euc2_norm_sq_expand]
        simp [euc4ToEuc2Prod, euc2ProdToEuc4]; ring
      have hle : ‖(euc4ToEuc2Prod z).1 - u₀‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 ≤ (3 * r_max / 4) ^ 2 := by
        dsimp only [r_u] at hu
        nlinarith only [hu, hw, hrwbox_lemax, hrmax_pos, norm_nonneg ((euc4ToEuc2Prod z).1 - u₀), norm_nonneg (euc4ToEuc2Prod z).2]
      nlinarith only [hsq, hle, norm_nonneg (z - euc2ProdToEuc4 (u₀, 0)), hrmax_pos]
    dsimp only [S]
    by_cases hw : ‖(euc4ToEuc2Prod z).2‖ < r_w_box
    · have hu : (euc4ToEuc2Prod z).1 ∉ Metric.ball u₀ (3 * r_u / 4) := fun hb =>
        hnot ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hb, hw⟩
      rw [boxBump2D_eq_zero_outside hru_pos hu, zero_smul, sub_zero, euc2ProdToEuc4_euc4ToEuc2Prod]
    · have hge0 : g_ext (euc4ToEuc2Prod z).2 = 0 := if_neg (by simpa [mem_ball_zero_iff] using hw)
      rw [hge0, smul_zero, sub_zero, euc2ProdToEuc4_euc4ToEuc2Prod]
  obtain ⟨Φ, hΦ_F, _, hΦ_out⟩ := SmoothDiffeo4D.ofOpenEmb hW_open (isCompact_closedBall _ _)
    (hKS_sub_ball.trans (Metric.ball_subset_closedBall.trans hball_W))
    hFW_open hF_cd hinv_cd hleft hright S S_inv hS_cd hSinv_cd hS_left hS_right hS_id
  have hS_W : ∀ z ∈ W, S z ∈ W := fun z hz => by
    by_cases hK : z ∈ K_S
    · by_contra hnot
      have h1 := hS_id (S z) (fun h => hnot (hball_W (Metric.ball_subset_closedBall (hKS_sub_ball h))))
      have h2 := congrArg S_inv h1; rw [hS_left, hS_left] at h2; exact hnot (by rw [h2]; exact hz)
    · rw [hS_id z hK]; exact hz
  let r_w : ℝ := r_w_box / 6
  have hrw_pos : 0 < r_w := by dsimp [r_w]; positivity
  refine ⟨δ_x0, r_w, Φ, hδx0_pos, hrw_pos, hδx0_sub.trans (inter_subset_right.trans inter_subset_left),
    fun y hy => hΦ_out y (fun h => hy (Set.image_mono hKS_sub_ball h)),
    fun z hz => ⟨S z, hS_W z hz, hΦ_F z hz, by simp [S, euc4ToEuc2Prod_euc2ProdToEuc4]⟩, ?_, ?_⟩
  · -- Surjectivity onto `{(u₀, w) | ‖w‖ ≤ r_w}`!
    intro w hw
    have hw_lt : w ∈ Metric.ball (0 : Euc2) r_w_box := mem_ball_zero_iff.mpr (by dsimp [r_w] at hw; linarith only [hw, hrwbox_pos])
    have hw1 : w ∈ Metric.ball (0 : Euc2) r_w1 := Metric.ball_subset_ball hrwbox_lt1.le hw_lt
    let x := loc.symm w
    have hx_ball : x ∈ Metric.ball x₀ δ_x0 := (hrw1_sub hw1).1.2
    have hx_in : x ∈ U_in := (hδx0_sub hx_ball).2
    have hhw : h x = w := loc.right_inv (hrw1_sub hw1).1.1
    have hq_eq : q_α x = euc2ProdToEuc4 (g w, w) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (q_α x)]
      exact congrArg euc2ProdToEuc4 (Prod.ext rfl hhw)
    have hqW : q_α x ∈ W := by rcases hx_in.2 with ⟨z, hz, hzEq⟩; change inv (α x) ∈ W; rw [← hzEq, hleft z hz]; exact hz
    have hαx : α x = F (q_α x) := (hright (α x) hx_in.2).symm
    have hgw_le : ‖g w - u₀‖ ≤ r_u / 6 := by
      have h1 := hδg (show dist w 0 < δ_g by rw [dist_zero_right]; exact lt_trans (mem_ball_zero_iff.mp hw_lt) hrwbox_ltg)
      rw [hg0, dist_eq_norm] at h1
      have h2 : ε_g ≤ r_u / 12 := min_le_left _ _
      linarith only [h1, h2, hru_pos]
    have hbw1 : boxBump2D 0 r_w_box w = 1 := boxBump2D_eq_one_on_core hrwbox_pos (by simpa [sub_zero] using hw)
    have hbu1 : boxBump2D u₀ r_u (g w) = 1 := boxBump2D_eq_one_on_core hru_pos hgw_le
    refine ⟨x, hx_ball, ?_⟩
    rw [hαx, hΦ_F _ hqW, hq_eq]
    congr 1; dsimp only [S]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hge : g_ext w = g w - u₀ := by dsimp only [g_ext]; rw [if_pos hw_lt, hbw1, one_smul]
    rw [hbu1, one_smul, hge, sub_sub_cancel]
  · -- Converse: any `x ∈ ball x₀ δ_x0` landing in `F z` with `‖z.2‖ ≤ r_w` has `z.1 = u₀`!
    intro x hx_ball z hzW hEq hz2
    have hx_in : x ∈ U_in := (hδx0_sub hx_ball).2
    have hqW : q_α x ∈ W := by rcases hx_in.2 with ⟨z', hz', hz'Eq⟩; change inv (α x) ∈ W; rw [← hz'Eq, hleft z' hz']; exact hz'
    have hαx : α x = F (q_α x) := (hright (α x) hx_in.2).symm
    rw [hαx, hΦ_F _ hqW] at hEq
    have hSz : S (q_α x) = z := by
      have h1 := congrArg inv hEq
      rwa [hleft _ (hS_W _ hqW), hleft z hzW] at h1
    let w : Euc2 := (euc4ToEuc2Prod z).2
    have hhw : h x = w := by
      change (euc4ToEuc2Prod (q_α x)).2 = (euc4ToEuc2Prod z).2
      rw [← hSz]; simp [S, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hx_loc : x ∈ loc.source := (hδx0_sub hx_ball).1
    have hloc_x : loc.symm w = x := by rw [← hhw]; exact loc.left_inv hx_loc
    have hq1_eq : (euc4ToEuc2Prod (q_α x)).1 = g w := by dsimp only [g]; rw [hloc_x]
    have hw_lt : w ∈ Metric.ball (0 : Euc2) r_w_box := mem_ball_zero_iff.mpr (by dsimp [r_w] at hz2; linarith only [hz2, hrwbox_pos])
    have hgw_le : ‖g w - u₀‖ ≤ r_u / 6 := by
      have h1 := hδg (show dist w 0 < δ_g by rw [dist_zero_right]; exact lt_trans (mem_ball_zero_iff.mp hw_lt) hrwbox_ltg)
      rw [hg0, dist_eq_norm] at h1
      have h2 : ε_g ≤ r_u / 12 := min_le_left _ _
      linarith only [h1, h2, hru_pos]
    have hbw1 : boxBump2D 0 r_w_box w = 1 := boxBump2D_eq_one_on_core hrwbox_pos (by simpa [sub_zero] using hz2)
    have hbu1 : boxBump2D u₀ r_u (g w) = 1 := boxBump2D_eq_one_on_core hru_pos hgw_le
    rw [← hSz]; simp only [S, euc4ToEuc2Prod_euc2ProdToEuc4, hq1_eq]
    have hq2_eq : (euc4ToEuc2Prod (q_α x)).2 = w := hhw
    rw [hq2_eq, hbu1, one_smul]
    have hge : g_ext w = g w - u₀ := by dsimp only [g_ext]; rw [if_pos hw_lt, hbw1, one_smul]
    rw [hge, sub_sub_cancel]

end LocalFiberStraightening

/-! ## Part 4 — Explicit 2D Quadratic Arc Avoiding Finite Points & Flat Fiber Arc Slide -/

section FlatFiberArcSlide

/-- 90-degree counterclockwise rotation on `Euc2`. -/
def rot90Euc2 (v : Euc2) : Euc2 := WithLp.toLp 2 ![-v 1, v 0]

lemma contDiff_rot90Euc2 : ContDiff ℝ ∞ rot90Euc2 := by
  have hpi : ContDiff ℝ ∞ (fun v : Euc2 => fun i : Fin 2 => ![-v 1, v 0] i) := by
    refine contDiff_pi.mpr fun i => ?_; fin_cases i
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).neg
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

lemma norm_rot90Euc2 (v : Euc2) : ‖rot90Euc2 v‖ = ‖v‖ := by
  have hsq : ‖rot90Euc2 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [euc2_norm_sq_expand, euc2_norm_sq_expand]; simp [rot90Euc2]; ring
  nlinarith only [hsq, norm_nonneg (rot90Euc2 v), norm_nonneg v]

/-- **Explicit Embedded Quadratic Arc in `OpenD2` Avoiding Any Finite Set (`exists_2d_quad_arc_avoiding_fin`)**:
Given `u₀ ∈ OpenD2`, `u_end ∈ BoundaryS1`, and a finite set `F ⊂ Euc2` with `u₀ ∉ F` and `u_end ∉ F`,
constructs a `C^∞` globally injective arc `γ : ℝ → Euc2` with `γ 0 = u₀`, `γ 1 = u_end`,
`deriv γ t ≠ 0` everywhere, `γ t ∈ OpenD2` for `t ∈ [0, 1)`, `‖γ t‖ > 1` for `t ∈ (1, 1 + δ]`,
and `γ '' Set.Icc 0 1` completely disjoint from `F`! -/
theorem exists_2d_quad_arc_avoiding_fin
    {u₀ u_end : Euc2} (hu₀ : ‖u₀‖ < 1) (hu_end : ‖u_end‖ = 1)
    {F : Set Euc2} (hF_fin : F.Finite) (hu₀F : u₀ ∉ F) (hu_endF : u_end ∉ F) :
    ∃ (γ : ℝ → Euc2) (δ_ex : ℝ),
      0 < δ_ex ∧
      ContDiff ℝ ∞ γ ∧
      γ 0 = u₀ ∧ γ 1 = u_end ∧
      Function.Injective γ ∧
      (∀ t : ℝ, deriv γ t ≠ 0) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, ‖γ t‖ < 1) ∧
      (∀ t ∈ Set.Ioc (1 : ℝ) (1 + δ_ex), 1 < ‖γ t‖) ∧
      Disjoint (γ '' Set.Icc (0 : ℝ) 1) F := by
  let d : Euc2 := u_end - u₀
  have hd_pos : 0 < ‖d‖ := by
    have h := norm_sub_norm_le u_end u₀; rw [hu_end] at h; linarith only [h, hu₀]
  let n : Euc2 := rot90Euc2 d
  have hn_norm : ‖n‖ = ‖d‖ := norm_rot90Euc2 d
  have hdn0 : d 0 * n 0 + d 1 * n 1 = 0 := by simp [n, rot90Euc2]; ring
  have hd_sq : d 0 ^ 2 + d 1 ^ 2 = ‖d‖ ^ 2 := (euc2_norm_sq_expand d).symm
  have hn_sq : n 0 ^ 2 + n 1 ^ 2 = ‖d‖ ^ 2 := by rw [← euc2_norm_sq_expand, hn_norm]
  let γ_s : ℝ → ℝ → Euc2 := fun s t => (1 - t) • u₀ + t • u_end + (s * t * (1 - t)) • n
  have hdot_d : ∀ s t : ℝ, (γ_s s t - u₀) 0 * d 0 + (γ_s s t - u₀) 1 * d 1 = t * ‖d‖ ^ 2 := fun s t => by
    have h0 : (γ_s s t - u₀) 0 = t * d 0 + (s * t * (1 - t)) * n 0 := by simp [γ_s, d]; ring
    have h1 : (γ_s s t - u₀) 1 = t * d 1 + (s * t * (1 - t)) * n 1 := by simp [γ_s, d]; ring
    rw [h0, h1]
    calc (t * d 0 + s * t * (1 - t) * n 0) * d 0 + (t * d 1 + s * t * (1 - t) * n 1) * d 1
        = t * (d 0 ^ 2 + d 1 ^ 2) + s * t * (1 - t) * (d 0 * n 0 + d 1 * n 1) := by ring
      _ = t * ‖d‖ ^ 2 := by rw [hd_sq, hdn0]; ring
  have hdot_n : ∀ s t : ℝ, (γ_s s t - u₀) 0 * n 0 + (γ_s s t - u₀) 1 * n 1 = s * t * (1 - t) * ‖d‖ ^ 2 := fun s t => by
    have h0 : (γ_s s t - u₀) 0 = t * d 0 + (s * t * (1 - t)) * n 0 := by simp [γ_s, d]; ring
    have h1 : (γ_s s t - u₀) 1 = t * d 1 + (s * t * (1 - t)) * n 1 := by simp [γ_s, d]; ring
    rw [h0, h1]
    calc (t * d 0 + s * t * (1 - t) * n 0) * n 0 + (t * d 1 + s * t * (1 - t) * n 1) * n 1
        = t * (d 0 * n 0 + d 1 * n 1) + s * t * (1 - t) * (n 0 ^ 2 + n 1 ^ 2) := by ring
      _ = s * t * (1 - t) * ‖d‖ ^ 2 := by rw [hdn0, hn_sq]; ring
  -- Bound `s_max > 0` keeping `‖γ_s s t‖ < 1` on `[0, 1)` AND `1 < ‖γ_s s t‖` on `(1, 1 + δ_ex]`!
  have hdot_u0_end : u₀ 0 * u_end 0 + u₀ 1 * u_end 1 ≤ ‖u₀‖ := by
    have hcs := abs_real_inner_le_norm u₀ u_end
    rw [hu_end, mul_one] at hcs
    have hEq : @inner ℝ Euc2 _ u₀ u_end = u₀ 0 * u_end 0 + u₀ 1 * u_end 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]
    rw [hEq] at hcs; exact (abs_le.mp hcs).2
  let c₀ : ℝ := min (1 - ‖u₀‖ ^ 2) (2 * (1 - ‖u₀‖))
  have hc₀_pos : 0 < c₀ := lt_min (by nlinarith only [hu₀, norm_nonneg u₀]) (by linarith only [hu₀])
  let s_max : ℝ := min 1 (c₀ / (4 * ‖d‖ + 4 * ‖d‖ ^ 2))
  have hsmax_pos : 0 < s_max := lt_min zero_lt_one (div_pos hc₀_pos (by positivity))
  -- For each `p ∈ F`, at most ONE `s ∈ ℝ` has `∃ t ∈ [0, 1], γ_s s t = p`!
  let badS : Set ℝ := (fun p : Euc2 =>
    let t := ((p - u₀) 0 * d 0 + (p - u₀) 1 * d 1) / ‖d‖ ^ 2
    ((p - u₀) 0 * n 0 + (p - u₀) 1 * n 1) / (t * (1 - t) * ‖d‖ ^ 2)) '' F
  have hbadS_fin : badS.Finite := hF_fin.image _
  have hIoo_inf : (Set.Ioo (-s_max) s_max).Infinite := Set.Ioo_infinite (by linarith only [hsmax_pos])
  obtain ⟨s, hs_mem, hs_not_bad⟩ := (hIoo_inf.sdiff hbadS_fin).nonempty
  have hs_abs : |s| < s_max := abs_lt.mpr hs_mem
  have hs_le1 : |s| ≤ 1 := (hs_abs.le).trans (min_le_left _ _)
  have hs_bound : |s| * (2 * ‖d‖ + ‖d‖ ^ 2) < c₀ / 2 := by
    have h1 : |s| < c₀ / (4 * ‖d‖ + 4 * ‖d‖ ^ 2) := lt_of_lt_of_le hs_abs (min_le_right _ _)
    have hden : 0 < 4 * ‖d‖ + 4 * ‖d‖ ^ 2 := by positivity
    have h2 : |s| * (4 * ‖d‖ + 4 * ‖d‖ ^ 2) < c₀ := (lt_div_iff₀ hden).mp h1
    nlinarith only [h2, abs_nonneg s, hd_pos]
  have hγ_cd : ContDiff ℝ ∞ (γ_s s) :=
    (((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)).add
      (((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)).smul contDiff_const)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt (γ_s s) (d + (s * (1 - 2 * t)) • n) t := fun t => by
    have h1 : HasDerivAt (fun τ : ℝ => (1 - τ) • u₀) ((-1 : ℝ) • u₀) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const u₀ |>.congr_deriv (by simp)
    have h2 : HasDerivAt (fun τ : ℝ => τ • u_end) ((1 : ℝ) • u_end) t := (hasDerivAt_id t).smul_const u_end
    have h3 : HasDerivAt (fun τ : ℝ => (s * τ * (1 - τ)) • n) ((s * (1 - 2 * t)) • n) t := by
      have ha : HasDerivAt (fun τ : ℝ => s * τ * (1 - τ)) (s * (1 - 2 * t)) t := by
        have hp := ((hasDerivAt_id t).const_mul s).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
        exact hp.congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
      exact ha.smul_const n
    exact ((h1.add h2).add h3).congr_deriv (by ext i; simp [d]; ring)
  have hγ_inj : Function.Injective (γ_s s) := fun t₁ t₂ hEq => by
    have h1 := hdot_d s t₁; have h2 := hdot_d s t₂
    rw [hEq] at h1
    have h3 : t₁ * ‖d‖ ^ 2 = t₂ * ‖d‖ ^ 2 := h1.symm.trans h2
    exact mul_right_cancel₀ (by positivity : ‖d‖ ^ 2 ≠ 0) h3
  have hγ_imm : ∀ t : ℝ, deriv (γ_s s) t ≠ 0 := fun t h0 => by
    rw [(hγ_deriv t).deriv] at h0
    have hd_val : (d + (s * (1 - 2 * t)) • n) 0 * d 0 + (d + (s * (1 - 2 * t)) • n) 1 * d 1 = ‖d‖ ^ 2 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc (d 0 + s * (1 - 2 * t) * n 0) * d 0 + (d 1 + s * (1 - 2 * t) * n 1) * d 1
          = (d 0 ^ 2 + d 1 ^ 2) + s * (1 - 2 * t) * (d 0 * n 0 + d 1 * n 1) := by ring
        _ = ‖d‖ ^ 2 := by rw [hd_sq, hdn0]; ring
    rw [h0] at hd_val; simp at hd_val
    have : ‖d‖ = 0 := by nlinarith only [hd_val, hd_pos]
    linarith only [this, hd_pos]
  -- Derivative of `‖γ_s s t‖²` at `t = 1` is strictly positive, so `1 < ‖γ_s s t‖` on `(1, 1 + δ_ex]`!
  have hnorm_deriv1 : 0 < deriv (fun t => ‖γ_s s t‖ ^ 2) 1 := by
    have hsq_eq : (fun t => ‖γ_s s t‖ ^ 2) = fun t => (γ_s s t 0) ^ 2 + (γ_s s t 1) ^ 2 := by
      ext t; exact euc2_norm_sq_expand _
    have h0d : HasDerivAt (fun t => γ_s s t 0) ((d + (s * (1 - 2 * (1 : ℝ))) • n) 0) 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 1 (hγ_deriv 1)
    have h1d : HasDerivAt (fun t => γ_s s t 1) ((d + (s * (1 - 2 * (1 : ℝ))) • n) 1) 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 1 (hγ_deriv 1)
    have hgd : HasDerivAt (fun t => ‖γ_s s t‖ ^ 2)
        (2 * (γ_s s 1 0) * (d + (s * (1 - 2 * 1)) • n) 0 + 2 * (γ_s s 1 1) * (d + (s * (1 - 2 * 1)) • n) 1) 1 := by
      rw [hsq_eq]
      exact ((h0d.pow 2).add (h1d.pow 2)).congr_deriv (by ring)
    rw [hgd.deriv]
    have hγ1 : γ_s s 1 = u_end := by simp [γ_s]
    rw [hγ1]
    have hval : 2 * u_end 0 * (d + (s * (1 - 2 * 1)) • n) 0 + 2 * u_end 1 * (d + (s * (1 - 2 * 1)) • n) 1 =
        2 * (1 - (u₀ 0 * u_end 0 + u₀ 1 * u_end 1)) - 2 * s * (u_end 0 * n 0 + u_end 1 * n 1) := by
      have hu1 : u_end 0 ^ 2 + u_end 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hu_end]; norm_num
      simp only [d, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linarith only [hu1]
    rw [hval]
    have hcs_n : |u_end 0 * n 0 + u_end 1 * n 1| ≤ ‖d‖ := by
      have h := abs_real_inner_le_norm u_end n
      rw [hu_end, one_mul, hn_norm] at h
      have hEq : @inner ℝ Euc2 _ u_end n = u_end 0 * n 0 + u_end 1 * n 1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]
      rwa [hEq] at h
    have hcs_s : |2 * s * (u_end 0 * n 0 + u_end 1 * n 1)| ≤ 2 * |s| * ‖d‖ := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith only [hcs_n, abs_nonneg s]
    have hc₀_le2 : c₀ ≤ 2 * (1 - ‖u₀‖) := min_le_right _ _
    nlinarith only [hdot_u0_end, (abs_le.mp hcs_s).2, hs_bound, hc₀_le2, abs_nonneg s, hd_pos]
  have hcont_d : Continuous (deriv (fun t => ‖γ_s s t‖ ^ 2)) := by
    have hcd_sq : ContDiff ℝ ∞ (fun t => ‖γ_s s t‖ ^ 2) := by
      have hEq : (fun t => ‖γ_s s t‖ ^ 2) = fun t => (γ_s s t 0) ^ 2 + (γ_s s t 1) ^ 2 := by ext t; exact euc2_norm_sq_expand _
      rw [hEq]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hγ_cd).pow 2).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hγ_cd).pow 2)
    exact (hcd_sq.continuous_deriv (by simp))
  obtain ⟨δ_ex, hδex_pos, hδex_pos_d⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont_d) 1 hnorm_deriv1
  refine ⟨γ_s s, δ_ex / 2, by positivity, hγ_cd, by simp [γ_s], by simp [γ_s], hγ_inj, hγ_imm, ?_, ?_, ?_⟩
  · intro t ⟨ht0, ht1⟩
    have h1mt : 0 < 1 - t := by linarith only [ht1]
    have hline_sq : ‖(1 - t) • u₀ + t • u_end‖ ^ 2 ≤ 1 - c₀ * (1 - t) := by
      rw [euc2_norm_sq_expand]
      have hu0_sq : u₀ 0 ^ 2 + u₀ 1 ^ 2 = ‖u₀‖ ^ 2 := (euc2_norm_sq_expand u₀).symm
      have hu1_sq : u_end 0 ^ 2 + u_end 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hu_end]; norm_num
      have hexp : ((1 - t) * u₀ 0 + t * u_end 0) ^ 2 + ((1 - t) * u₀ 1 + t * u_end 1) ^ 2 =
          (1 - t) ^ 2 * (u₀ 0 ^ 2 + u₀ 1 ^ 2) + 2 * t * (1 - t) * (u₀ 0 * u_end 0 + u₀ 1 * u_end 1) +
            t ^ 2 * (u_end 0 ^ 2 + u_end 1 ^ 2) := by ring
      change ((1 - t) * u₀ 0 + t * u_end 0) ^ 2 + ((1 - t) * u₀ 1 + t * u_end 1) ^ 2 ≤ 1 - c₀ * (1 - t)
      rw [hexp, hu0_sq, hu1_sq]
      have hc1 : c₀ ≤ 1 - ‖u₀‖ ^ 2 := min_le_left _ _
      have hc2 : c₀ ≤ 2 * (1 - ‖u₀‖) := min_le_right _ _
      have hmul1 : (1 - t) ^ 2 * ‖u₀‖ ^ 2 ≤ (1 - t) ^ 2 * (1 - c₀) := by
        nlinarith only [hc1, sq_nonneg (1 - t)]
      have hmul2 : 2 * t * (1 - t) * (u₀ 0 * u_end 0 + u₀ 1 * u_end 1) ≤ t * (1 - t) * (2 - c₀) := by
        have ht1m : 0 ≤ t * (1 - t) := mul_nonneg ht0 h1mt.le
        nlinarith only [hdot_u0_end, hc2, ht1m]
      nlinarith only [hmul1, hmul2]
    have hline_norm : ‖(1 - t) • u₀ + t • u_end‖ ≤ 1 := by
      nlinarith only [hline_sq, hc₀_pos, h1mt, norm_nonneg ((1 - t) • u₀ + t • u_end)]
    have htri := norm_add_le ((1 - t) • u₀ + t • u_end) ((s * t * (1 - t)) • n)
    have hns : ‖(s * t * (1 - t)) • n‖ = |s| * t * (1 - t) * ‖d‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_pos h1mt, hn_norm]
    have hsq_lt : ‖γ_s s t‖ ^ 2 < 1 := by
      calc ‖γ_s s t‖ ^ 2 ≤ (‖(1 - t) • u₀ + t • u_end‖ + ‖(s * t * (1 - t)) • n‖) ^ 2 := by
            nlinarith only [htri, norm_nonneg (γ_s s t), norm_nonneg ((1 - t) • u₀ + t • u_end), norm_nonneg ((s * t * (1 - t)) • n)]
        _ = ‖(1 - t) • u₀ + t • u_end‖ ^ 2 + 2 * ‖(1 - t) • u₀ + t • u_end‖ * (|s| * t * (1 - t) * ‖d‖) +
            (|s| * t * (1 - t) * ‖d‖) ^ 2 := by rw [hns]; ring
        _ ≤ (1 - c₀ * (1 - t)) + 2 * 1 * (|s| * 1 * (1 - t) * ‖d‖) + (|s| * 1 * (1 - t) * ‖d‖ ^ 2) := by
            have ha1 : 2 * ‖(1 - t) • u₀ + t • u_end‖ * (|s| * t * (1 - t) * ‖d‖) ≤
                2 * 1 * (|s| * 1 * (1 - t) * ‖d‖) := by
              have hfac_nn : 0 ≤ |s| * (1 - t) * ‖d‖ := by positivity
              have ht_le : |s| * t * (1 - t) * ‖d‖ ≤ |s| * 1 * (1 - t) * ‖d‖ := by
                nlinarith only [ht1, hfac_nn]
              nlinarith only [hline_norm, ht_le, hfac_nn, ht0, norm_nonneg ((1 - t) • u₀ + t • u_end)]
            have ha2 : (|s| * t * (1 - t) * ‖d‖) ^ 2 ≤ |s| * 1 * (1 - t) * ‖d‖ ^ 2 := by
              have hle : |s| ^ 2 * t ^ 2 * (1 - t) ^ 2 ≤ |s| * (1 - t) := by
                have h1 : |s| ^ 2 ≤ |s| := by nlinarith only [abs_nonneg s, hs_le1]
                have h2 : t ^ 2 ≤ 1 := by nlinarith only [ht0, ht1]
                have h3 : (1 - t) ^ 2 ≤ 1 - t := by nlinarith only [ht0, h1mt]
                calc |s| ^ 2 * t ^ 2 * (1 - t) ^ 2
                    ≤ |s| * 1 * (1 - t) := mul_le_mul (mul_le_mul h1 h2 (sq_nonneg t) (abs_nonneg s)) h3 (sq_nonneg (1 - t)) (by positivity)
                  _ = |s| * (1 - t) := by ring
              nlinarith only [hle, sq_nonneg ‖d‖]
            linarith only [hline_sq, ha1, ha2]
        _ < 1 := by nlinarith only [hs_bound, h1mt, hc₀_pos]
    nlinarith only [hsq_lt, norm_nonneg (γ_s s t)]
  · intro t ⟨ht1, htd⟩
    have hsm : StrictMonoOn (fun τ => ‖γ_s s τ‖ ^ 2) (Set.Icc 1 (1 + δ_ex / 2)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
      · exact (hγ_cd.continuous.norm.pow 2).continuousOn
      · intro τ hτ
        rw [interior_Icc] at hτ
        have hτb : τ ∈ Metric.ball (1 : ℝ) δ_ex := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith only [hτ.1])]
          linarith only [hτ.2, hδex_pos]
        exact hδex_pos_d hτb
    have h1 : ‖γ_s s 1‖ ^ 2 < ‖γ_s s t‖ ^ 2 := hsm ⟨le_rfl, by linarith only [hδex_pos]⟩ ⟨ht1.le, htd⟩ ht1
    have hγ1 : ‖γ_s s 1‖ ^ 2 = 1 := by simp [γ_s, hu_end]
    rw [hγ1] at h1
    nlinarith only [h1, norm_nonneg (γ_s s t)]
  · rw [Set.disjoint_left]; rintro p ⟨t, ⟨ht0, ht1⟩, rfl⟩ hpF
    have hne0 : t ≠ 0 := fun h => hu₀F (by simpa [γ_s, h] using hpF)
    have hne1 : t ≠ 1 := fun h => hu_endF (by simpa [γ_s, h] using hpF)
    have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm hne0)
    have h1mt : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 hne1)
    have ht_eq : ((γ_s s t - u₀) 0 * d 0 + (γ_s s t - u₀) 1 * d 1) / ‖d‖ ^ 2 = t := by
      rw [hdot_d s t]; field_simp [hd_pos.ne']
    have hs_eq : ((γ_s s t - u₀) 0 * n 0 + (γ_s s t - u₀) 1 * n 1) / (t * (1 - t) * ‖d‖ ^ 2) = s := by
      rw [hdot_n s t]; field_simp [ht_pos.ne', h1mt.ne', hd_pos.ne']
    exact hs_not_bad ⟨γ_s s t, hpF, by dsimp only; rw [ht_eq, hs_eq]⟩

/-- **Flat Fiber Arc Slide (`exists_flat_fiber_arc_slide_diffeo`)**:
Given a smooth open embedding `(W, F, inv)`, an embedded smooth 2D arc `γ : ℝ → Euc2` with
`γ 0 = u₀`, `γ 1 = u_end`, `γ([0, 1]) × closedBall 0 r_out ⊆ W`, `0 < r_in < r_out`, and an
open neighborhood `U_arc ⊇ γ '' Set.Icc 0 1`, constructs a global `SmoothDiffeo4D M` `Φ` that:
1. Fixes everything outside `F '' {z | (euc4ToEuc2Prod z).1 ∈ U_arc ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out}`,
2. Preserves the normal coordinate `w` **IDENTICALLY** on `W`,
3. Slides the flat fiber `F (u₀, w)` rigidly onto `F (u_end, w)` for ALL `‖w‖ ≤ r_in`! -/
theorem exists_flat_fiber_arc_slide_diffeo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {W : Set Euc4} {F : Euc4 → M} {inv : M → Euc4}
    (hW_open : IsOpen W) (hFW_open : IsOpen (F '' W))
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W)
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W))
    (hleft : ∀ z ∈ W, inv (F z) = z)
    (hright : ∀ y ∈ F '' W, F (inv y) = y)
    {γ : ℝ → Euc2} (hγ_cd : ContDiff ℝ ∞ γ) (hγ_inj : Function.Injective γ)
    (hγ_imm : ∀ t : ℝ, deriv γ t ≠ 0)
    {r_in r_out : ℝ} (hrin : 0 < r_in) (hrio : r_in < r_out)
    (hγW : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w : Euc2, ‖w‖ ≤ r_out → euc2ProdToEuc4 (γ t, w) ∈ W)
    {U_arc : Set Euc2} (hUarc_open : IsOpen U_arc) (hγU : γ '' Set.Icc (0 : ℝ) 1 ⊆ U_arc) :
    ∃ Φ : SmoothDiffeo4D M,
      (∀ x : M, x ∉ F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out} → Φ x = x) ∧
      (∀ z ∈ W, ∃ z' ∈ W, Φ (F z) = F z' ∧ (euc4ToEuc2Prod z').2 = (euc4ToEuc2Prod z).2) ∧
      (∀ w : Euc2, ‖w‖ ≤ r_in → Φ (F (euc2ProdToEuc4 (γ 0, w))) = F (euc2ProdToEuc4 (γ 1, w))) := by
  classical
  let frenet : Euc4 → Euc4 := fun q =>
    euc2ProdToEuc4 (γ (q 0) + (q 1) • rot90Euc2 (deriv γ (q 0)), (euc4ToEuc2Prod q).2)
  have hdγ : ContDiff ℝ ∞ (deriv γ) :=
    contDiff_infty.mpr fun n => (contDiff_succ_iff_deriv.mp (contDiff_infty.mp hγ_cd (n + 1))).2.2
  have hfrenet_cd : ContDiff ℝ ∞ frenet := by
    have h0 : ContDiff ℝ ∞ (fun q : Euc4 => q 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    have h1 : ContDiff ℝ ∞ (fun q : Euc4 => q 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
    exact euc2ProdToEuc4CLM.contDiff.comp
      (((hγ_cd.comp h0).add (h1.smul (contDiff_rot90Euc2.comp (hdγ.comp h0)))).prodMk euc4SndCLM.contDiff)
  have hfrenet_bij0 : ∀ q : Euc4, q 1 = 0 → Function.Bijective (fderiv ℝ frenet q) := fun q hq1 => by
    have hinj : Function.Injective (fderiv ℝ frenet q) := by
      rw [injective_iff_map_eq_zero]; intro ξ hξ
      have hdiff := hfrenet_cd.differentiable (by simp) q
      have h2_eq : euc4SndCLM ∘ frenet = euc4SndCLM := by ext z i; simp [frenet, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hξ2 : (euc4ToEuc2Prod ξ).2 = 0 := by
        have hfd := euc4SndCLM.hasFDerivAt.comp q hdiff.hasFDerivAt
        rw [h2_eq] at hfd
        have h0 : euc4SndCLM ξ = 0 := by
          simpa [hξ] using (DFunLike.congr_fun (hfd.unique euc4SndCLM.hasFDerivAt) ξ).symm
        exact h0
      -- Compute `fderiv` of `q ↦ γ (q 0) + q 1 • rot90Euc2 (deriv γ (q 0))` at `q 1 = 0`:
      -- `ξ ↦ ξ 0 • deriv γ (q 0) + ξ 1 • rot90Euc2 (deriv γ (q 0))`!
      have hd1 : HasFDerivAt (fun z : Euc4 => γ (z 0))
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight (deriv γ (q 0))) q :=
        ((hγ_cd.differentiable (by simp) (q 0)).hasDerivAt.hasFDerivAt.comp q
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt).congr_fderiv (by ext ζ; simp)
      have hd2 : HasFDerivAt (fun z : Euc4 => (z 1) • rot90Euc2 (deriv γ (z 0)))
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight (rot90Euc2 (deriv γ (q 0)))) q := by
        have hsm := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt (x := q)).smul
          ((contDiff_rot90Euc2.comp hdγ).differentiable (by simp) (q 0) |>.hasFDerivAt.comp q
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt)
        exact hsm.congr_fderiv (by ext ζ; simp [hq1])
      have hfst_d := euc4FstCLM.hasFDerivAt.comp q hdiff.hasFDerivAt
      have hfst_eq : euc4FstCLM ∘ frenet = fun z => γ (z 0) + (z 1) • rot90Euc2 (deriv γ (z 0)) := by
        ext z i; simp [frenet, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hfst_eq] at hfst_d
      have huniq := hfst_d.unique (hd1.add hd2)
      have hcomb : ξ 0 • deriv γ (q 0) + ξ 1 • rot90Euc2 (deriv γ (q 0)) = 0 := by
        simpa [hξ] using (DFunLike.congr_fun huniq ξ).symm
      let v := deriv γ (q 0)
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (hγ_imm (q 0))
      have hv_sq : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := (euc2_norm_sq_expand v).symm
      have h0 : ξ 0 * v 0 - ξ 1 * v 1 = 0 := by
        have h := congrArg (fun x : Euc2 => x 0) hcomb; simp [rot90Euc2] at h; linarith only [h]
      have h1 : ξ 0 * v 1 + ξ 1 * v 0 = 0 := by
        have h := congrArg (fun x : Euc2 => x 1) hcomb; simp [rot90Euc2] at h; linarith only [h]
      have hξ0 : ξ 0 = 0 := by
        have h : ξ 0 * (v 0 ^ 2 + v 1 ^ 2) = 0 := by linear_combination v 0 * h0 + v 1 * h1
        rw [hv_sq] at h; exact (mul_eq_zero.mp h).resolve_right (by positivity)
      have hξ1 : ξ 1 = 0 := by
        have h : ξ 1 * (v 0 ^ 2 + v 1 ^ 2) = 0 := by linear_combination -v 1 * h0 + v 0 * h1
        rw [hv_sq] at h; exact (mul_eq_zero.mp h).resolve_right (by positivity)
      have hξ2_0 : ξ 2 = 0 := by simpa [euc4ToEuc2Prod] using congrArg (fun x : Euc2 => x 0) hξ2
      have hξ3_0 : ξ 3 = 0 := by simpa [euc4ToEuc2Prod] using congrArg (fun x : Euc2 => x 1) hξ2
      ext i; fin_cases i <;> assumption
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Open neighborhood `U_frenet` of `K_core := [0, 1] × {0} × closedBall 0 r_out` where `frenet` is a local diffeo into `W ∩ U_arc × univ`!
  let K_core : Set Euc4 := {q : Euc4 | q 0 ∈ Set.Icc 0 1 ∧ q 1 = 0 ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ r_out}
  have hKcore_cpt : IsCompact K_core := by
    let S_p : Set (Euc2 × Euc2) :=
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm '' Set.pi Set.univ (fun i : Fin 2 =>
        match i with | ⟨0, _⟩ => Set.Icc (0 : ℝ) 1 | ⟨1, _⟩ => ({0} : Set ℝ))) ×ˢ Metric.closedBall (0 : Euc2) r_out
    have hEq : K_core = euc2ProdToEuc4 '' S_p := by
      ext q; constructor
      · rintro ⟨h0, h1, hw⟩
        refine ⟨euc4ToEuc2Prod q, ⟨⟨fun i => (euc4ToEuc2Prod q).1 i, fun i _ => ?_, by ext i; rfl⟩,
          mem_closedBall_zero_iff.mpr hw⟩, euc2ProdToEuc4_euc4ToEuc2Prod q⟩
        fin_cases i
        · exact h0
        · exact h1
      · rintro ⟨⟨u, w⟩, ⟨⟨v, hv, rfl⟩, hw⟩, rfl⟩
        exact ⟨hv 0 (mem_univ _), hv 1 (mem_univ _), by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp hw⟩
    rw [hEq]
    exact (((isCompact_univ_pi fun i => by fin_cases i; exact isCompact_Icc; exact isCompact_singleton).image
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous).prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous
  let U_fr : Set Euc4 := frenet ⁻¹' (W ∩ euc4FstCLM ⁻¹' U_arc) ∩
    {q : Euc4 | LinearMap.det (fderiv ℝ frenet q).toLinearMap ≠ 0}
  have hUfr_open : IsOpen U_fr := by
    have h1 : IsOpen (frenet ⁻¹' (W ∩ euc4FstCLM ⁻¹' U_arc)) :=
      (hW_open.inter (hUarc_open.preimage euc4FstCLM.continuous)).preimage hfrenet_cd.continuous
    have h2 : IsOpen {q : Euc4 | LinearMap.det (fderiv ℝ frenet q).toLinearMap ≠ 0} := by
      have hdet_cont : Continuous (fun q : Euc4 => LinearMap.det (fderiv ℝ frenet q).toLinearMap) := by
        have hEq : (fun q : Euc4 => LinearMap.det (fderiv ℝ frenet q).toLinearMap) =
            fun q => (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
              (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (fderiv ℝ frenet q).toLinearMap).det := by
          ext q; exact (LinearMap.det_toMatrix _ _).symm
        rw [hEq]
        refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
        have hcomp : Continuous (fun q : Euc4 => (fderiv ℝ frenet q ((EuclideanSpace.basisFun (Fin 4) ℝ) j)) i) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
            ((hfrenet_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
        simpa [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr] using hcomp
      exact isOpen_ne_fun hdet_cont continuous_const
    exact h1.inter h2
  have hKcore_sub_Ufr : K_core ⊆ U_fr := fun q ⟨h0, h1, hw⟩ => by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hf : frenet q = euc2ProdToEuc4 (γ (q 0), (euc4ToEuc2Prod q).2) := by
        simp [frenet, h1]
      rw [hf]; exact hγW (q 0) h0 _ hw
    · change (euc4ToEuc2Prod (frenet q)).1 ∈ U_arc
      simp only [frenet, euc4ToEuc2Prod_euc2ProdToEuc4, h1, zero_smul, add_zero]
      exact hγU ⟨q 0, h0, rfl⟩
    · exact (det_ne_zero_iff_bijective (fderiv ℝ frenet q)).mpr (hfrenet_bij0 q h1)
  let G_arc : Euc4 → M := F ∘ frenet
  have hGarc_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_arc U_fr :=
    hF_cd.comp hfrenet_cd.contMDiff.contMDiffOn fun q hq => hq.1.1
  have hGarc_bij : ∀ q ∈ U_fr, Function.Bijective (fderiv ℝ (chartAt Euc4 (G_arc q) ∘ G_arc) q) := fun q hq => by
    have hfd_F : Function.Bijective (fderiv ℝ (chartAt Euc4 (G_arc q) ∘ F) (frenet q)) := by
      have hmd1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (G_arc q) ∘ F) (frenet q) :=
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ (hF_cd.contMDiffAt (hW_open.mem_nhds hq.1.1))
      have hmd2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (inv ∘ (chartAt Euc4 (G_arc q)).symm) (chartAt Euc4 (G_arc q) (G_arc q)) :=
        (hinv_cd.contMDiffAt (hFW_open.mem_nhds (by
          rw [(chartAt Euc4 _).left_inv (mem_chart_source Euc4 _)]; exact ⟨frenet q, hq.1.1, rfl⟩))).comp _
          ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            ((chartAt Euc4 _).open_target.mem_nhds ((chartAt Euc4 _).map_source (mem_chart_source Euc4 _))))
      have hev : (inv ∘ (chartAt Euc4 (G_arc q)).symm) ∘ (chartAt Euc4 (G_arc q) ∘ F) =ᶠ[𝓝 (frenet q)] id := by
        have hopen : IsOpen (W ∩ F ⁻¹' (chartAt Euc4 (G_arc q)).source) :=
          hF_cd.continuousOn.isOpen_inter_preimage hW_open (chartAt Euc4 _).open_source
        filter_upwards [hopen.mem_nhds ⟨hq.1.1, mem_chart_source Euc4 _⟩] with z hz
        simp only [Function.comp_apply, id_eq]; rw [(chartAt Euc4 _).left_inv hz.2, hleft z hz.1]
      have hd1 := (contMDiffAt_iff_contDiffAt.mp hmd1).differentiableAt (by simp)
      have hd2 := (contMDiffAt_iff_contDiffAt.mp hmd2).differentiableAt (by simp)
      have hcomp := (hd2.hasFDerivAt.comp (frenet q) hd1.hasFDerivAt).congr_of_eventuallyEq hev.symm
      have hid := hcomp.unique (hasFDerivAt_id _)
      have hinj : Function.Injective (fderiv ℝ (chartAt Euc4 (G_arc q) ∘ F) (frenet q)) := fun a b hab => by
        have ha := DFunLike.congr_fun hid a; have hb := DFunLike.congr_fun hid b
        have hcomp_eq : (fderiv ℝ (inv ∘ (chartAt Euc4 (G_arc q)).symm) (chartAt Euc4 (G_arc q) (G_arc q)) ∘SL
            fderiv ℝ (chartAt Euc4 (G_arc q) ∘ F) (frenet q)) a =
          (fderiv ℝ (inv ∘ (chartAt Euc4 (G_arc q)).symm) (chartAt Euc4 (G_arc q) (G_arc q)) ∘SL
            fderiv ℝ (chartAt Euc4 (G_arc q) ∘ F) (frenet q)) b := by
          simp only [ContinuousLinearMap.comp_apply, hab]
        exact ha.symm.trans (hcomp_eq.trans hb)
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hfd_fr : Function.Bijective (fderiv ℝ frenet q) := (det_ne_zero_iff_bijective (fderiv ℝ frenet q)).mp hq.2
    have hmd1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (G_arc q) ∘ F) (frenet q) :=
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ (hF_cd.contMDiffAt (hW_open.mem_nhds hq.1.1))
    have hd1 := (contMDiffAt_iff_contDiffAt.mp hmd1).differentiableAt (by simp)
    have hd2 := hfrenet_cd.differentiable (by simp) q
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (G_arc q) ∘ F) ∘ frenet) q)
    rw [fderiv_comp q hd1 hd2]
    exact hfd_F.comp hfd_fr
  have hGarc_inj : Set.InjOn G_arc K_core := by
    intro q₁ hq₁ q₂ hq₂ hEq
    have h1 := congrArg inv hEq
    dsimp only [G_arc, Function.comp_apply] at h1
    rw [hleft _ (hKcore_sub_Ufr hq₁).1.1, hleft _ (hKcore_sub_Ufr hq₂).1.1] at h1
    have hpr := congrArg euc4ToEuc2Prod h1
    simp only [frenet, euc4ToEuc2Prod_euc2ProdToEuc4, hq₁.2.1, hq₂.2.1, zero_smul, add_zero] at hpr
    have ht : q₁ 0 = q₂ 0 := hγ_inj (Prod.mk.inj hpr).1
    have hw : (euc4ToEuc2Prod q₁).2 = (euc4ToEuc2Prod q₂).2 := (Prod.mk.inj hpr).2
    ext i; fin_cases i
    · exact ht
    · change q₁ 1 = q₂ 1; rw [hq₁.2.1, hq₂.2.1]
    · simpa [euc4ToEuc2Prod] using congrArg (fun x : Euc2 => x 0) hw
    · simpa [euc4ToEuc2Prod] using congrArg (fun x : Euc2 => x 1) hw
  obtain ⟨W_arc, inv_arc, hWarc_open, hKcore_Warc, hWarc_Ufr, _, hGA_open, hinv_arc_cd, hleft_arc, hright_arc⟩ :=
    exists_open_diffeo_of_compact_injOn hUfr_open hKcore_cpt hKcore_sub_Ufr hGarc_cd hGarc_bij hGarc_inj
  obtain ⟨δ, hδ0, hδ_sub⟩ := hKcore_cpt.exists_thickening_subset_open hWarc_open hKcore_Warc
  let δ_box : ℝ := δ / 4
  have hδbox_pos : 0 < δ_box := by dsimp [δ_box]; positivity
  have hbox_in_Warc : ∀ q : Euc4, q 0 ∈ Set.Icc (-δ_box) (1 + δ_box) → q 1 ∈ Set.Icc (-δ_box) δ_box →
      ‖(euc4ToEuc2Prod q).2‖ ≤ r_out → q ∈ W_arc := fun q h0 h1 hw => by
    let t_cl : ℝ := max 0 (min 1 (q 0))
    have htcl_mem : t_cl ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    let q_cl : Euc4 := WithLp.toLp 2 ![t_cl, 0, q 2, q 3]
    have hqcl_K : q_cl ∈ K_core := ⟨htcl_mem, rfl, by simpa [q_cl, euc4ToEuc2Prod] using hw⟩
    refine hδ_sub (Metric.mem_thickening_iff.mpr ⟨q_cl, hqcl_K, ?_⟩)
    rw [dist_eq_norm]
    have hdt : |q 0 - t_cl| ≤ δ_box := by
      dsimp only [t_cl]
      by_cases hlt0 : q 0 < 0
      · rw [min_eq_right (by linarith only [hlt0]), max_eq_left hlt0.le, sub_zero, abs_of_neg hlt0]
        linarith only [h0.1]
      · by_cases hgt1 : 1 < q 0
        · rw [min_eq_left hgt1.le, max_eq_right zero_le_one, abs_of_pos (by linarith only [hgt1])]
          linarith only [h0.2]
        · push Not at hlt0 hgt1
          rw [min_eq_right hgt1, max_eq_right hlt0, sub_self, abs_zero]; exact hδbox_pos.le
    have hsq : ‖q - q_cl‖ ^ 2 < δ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have h1a : |q 1| ≤ δ_box := abs_le.mpr h1
      dsimp only [δ_box] at hdt h1a
      have hdt2 : (q 0 - t_cl) ^ 2 ≤ (δ / 4) ^ 2 := by
        rw [← sq_abs]; nlinarith only [hdt, abs_nonneg (q 0 - t_cl)]
      have h1a2 : q 1 ^ 2 ≤ (δ / 4) ^ 2 := by
        rw [← sq_abs]; nlinarith only [h1a, abs_nonneg (q 1)]
      simp [q_cl, Real.norm_eq_abs]
      nlinarith only [hdt2, h1a2, hδ0]
    nlinarith only [hsq, norm_nonneg (q - q_cl), hδ0]
  -- Partition `[0, 1]` into `K_hops` small steps `≤ δ_box / 2` and compose `exists_openEmb_radialShiftDiffeo`!
  obtain ⟨K_raw, hKraw⟩ := exists_nat_gt (2 / δ_box)
  let K : ℕ := K_raw + 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hstep_le : (1 : ℝ) / (K : ℝ) ≤ δ_box / 2 := by
    have hK1 : 2 / δ_box < (K : ℝ) := lt_of_lt_of_le hKraw (by exact_mod_cast Nat.le_succ K_raw)
    rw [div_le_div_iff₀ hK_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : 2 < (K : ℝ) * δ_box := (div_lt_iff₀ hδbox_pos).mp hK1
    linarith only [h2]
  have hhop : ∀ k : ℕ, k < K → ∃ ψ : SmoothDiffeo4D M,
      (∀ x : M, x ∉ F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out} → ψ x = x) ∧
      (∀ z ∈ W, ∃ z' ∈ W, ψ (F z) = F z' ∧ (euc4ToEuc2Prod z').2 = (euc4ToEuc2Prod z).2) ∧
      (∀ w : Euc2, ‖w‖ ≤ r_in →
        ψ (F (euc2ProdToEuc4 (γ ((k : ℝ) / (K : ℝ)), w))) =
          F (euc2ProdToEuc4 (γ (((k + 1 : ℕ) : ℝ) / (K : ℝ)), w))) := fun k hk => by
    let a₀ : ℝ := (k : ℝ) / (K : ℝ)
    let b₀ : ℝ := ((k + 1 : ℕ) : ℝ) / (K : ℝ)
    let a : ℝ := a₀ - 1 / (K : ℝ)
    let b : ℝ := b₀ + 1 / (K : ℝ)
    have ha0_nn : 0 ≤ a₀ := by dsimp [a₀]; positivity
    have hb0_le1 : b₀ ≤ 1 := by
      dsimp only [b₀]; rw [div_le_one hK_pos]; exact_mod_cast Nat.succ_le_of_lt hk
    have hba : b - a = 3 / (K : ℝ) := by dsimp only [a, b, a₀, b₀]; push_cast; field_simp [hK_pos.ne']; ring
    have hab : a < b := by linarith only [hba, show (0 : ℝ) < 3 / (K : ℝ) by positivity]
    have hsub_Warc : {q : Euc4 | q 0 ∈ Set.Icc a b ∧ q 1 ∈ Set.Icc (-δ_box) δ_box ∧
        ‖(euc4ToEuc2Prod q).2‖ ≤ r_out} ⊆ W_arc := fun q ⟨h0, h1, hw⟩ =>
      hbox_in_Warc q ⟨by dsimp only [a] at h0; linarith only [h0.1, ha0_nn, hstep_le, hδbox_pos],
        by dsimp only [b] at h0; linarith only [h0.2, hb0_le1, hstep_le, hδbox_pos]⟩ h1 hw
    have ha0_le_b0 : a₀ ≤ b₀ := by
      dsimp only [a₀, b₀]; gcongr; exact_mod_cast Nat.le_succ k
    have h33 : 3 / (K : ℝ) / 3 = 1 / (K : ℝ) := by ring
    obtain ⟨ψ, hψ_out, hψ_pres, hψ_shift⟩ := exists_openEmb_radialShiftDiffeo
      (a₀ := a₀) (b₀ := b₀) hWarc_open hGA_open
      (hGarc_cd.mono hWarc_Ufr) hinv_arc_cd hleft_arc hright_arc hab hδbox_pos hrin hrio hsub_Warc
      (by rw [hba, h33]; dsimp only [a]; linarith)
      (by rw [hba, h33]; dsimp only [b]; linarith only [ha0_le_b0])
      (by rw [hba, h33]; dsimp only [a]; linarith only [ha0_le_b0])
      (by rw [hba, h33]; dsimp only [b]; linarith)
    refine ⟨ψ, fun x hx => hψ_out x fun ⟨q, hq, hqEq⟩ => ?_, fun z hz => ?_, fun w hw => ?_⟩
    · have hqWarc : q ∈ W_arc := hsub_Warc ⟨Set.Ioo_subset_Icc_self hq.1, Set.Ioo_subset_Icc_self hq.2.1, hq.2.2.le⟩
      have hqUfr := hWarc_Ufr hqWarc
      exact hx ⟨frenet q, ⟨hqUfr.1.1, hqUfr.1.2, by simpa [frenet, euc4ToEuc2Prod_euc2ProdToEuc4] using hq.2.2⟩, hqEq⟩
    · by_cases hGA : F z ∈ G_arc '' W_arc
      · rcases hGA with ⟨q, hqWarc, hqEq⟩
        obtain ⟨q', hq'Warc, hψq, _, h2, h3⟩ := hψ_pres q hqWarc
        have hfz_eq : frenet q = z := by
          have h := congrArg inv hqEq
          dsimp only [G_arc, Function.comp_apply] at h
          rwa [hleft _ (hWarc_Ufr hqWarc).1.1, hleft z hz] at h
        refine ⟨frenet q', (hWarc_Ufr hq'Warc).1.1, hqEq ▸ hψq, ?_⟩
        rw [← hfz_eq]
        dsimp only [frenet]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        ext i; fin_cases i
        · simpa [euc4ToEuc2Prod] using h2
        · simpa [euc4ToEuc2Prod] using h3
      · refine ⟨z, hz, hψ_out (F z) fun ⟨q, hq, hqEq⟩ => hGA ⟨q, hsub_Warc ⟨Set.Ioo_subset_Icc_self hq.1,
          Set.Ioo_subset_Icc_self hq.2.1, hq.2.2.le⟩, hqEq⟩, rfl⟩
    · have h := hψ_shift 0 w (by simp; positivity) hw
      simpa [G_arc, frenet, a₀, b₀, euc4ToEuc2Prod, euc2ProdToEuc4] using h
  -- Compose all `K` hops inductively!
  have hcomp : ∀ n : ℕ, n ≤ K → ∃ Φ : SmoothDiffeo4D M,
      (∀ x : M, x ∉ F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out} → Φ x = x) ∧
      (∀ z ∈ W, ∃ z' ∈ W, Φ (F z) = F z' ∧ (euc4ToEuc2Prod z').2 = (euc4ToEuc2Prod z).2) ∧
      (∀ w : Euc2, ‖w‖ ≤ r_in →
        Φ (F (euc2ProdToEuc4 (γ 0, w))) = F (euc2ProdToEuc4 (γ ((n : ℝ) / (K : ℝ)), w))) := by
    intro n; induction n with
    | zero =>
      intro _; refine ⟨SmoothDiffeo4D.refl M, fun _ _ => rfl, fun z hz => ⟨z, hz, rfl, rfl⟩, fun w _ => by simp [SmoothDiffeo4D.refl]⟩
    | succ m ih =>
      intro hm
      obtain ⟨Φm, hΦm_out, hΦm_pres, hΦm_shift⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨ψ, hψ_out, hψ_pres, hψ_shift⟩ := hhop m (Nat.lt_of_succ_le hm)
      refine ⟨Φm.trans ψ, fun x hx => by change ψ (Φm x) = x; rw [hΦm_out x hx, hψ_out x hx],
        fun z hz => by
          obtain ⟨z₁, hz₁W, h1, hw1⟩ := hΦm_pres z hz
          obtain ⟨z₂, hz₂W, h2, hw2⟩ := hψ_pres z₁ hz₁W
          exact ⟨z₂, hz₂W, by change ψ (Φm (F z)) = F z₂; rw [h1, h2], hw2.trans hw1⟩,
        fun w hw => by
          change ψ (Φm (F (euc2ProdToEuc4 (γ 0, w)))) = _
          rw [hΦm_shift w hw, hψ_shift w hw]⟩
  obtain ⟨Φ, hΦ_out, hΦ_pres, hΦ_shift⟩ := hcomp K le_rfl
  exact ⟨Φ, hΦ_out, hΦ_pres, fun w hw => by simpa [div_self hK_pos.ne'] using hΦ_shift w hw⟩

end FlatFiberArcSlide

end Poincare4DModern.Core
