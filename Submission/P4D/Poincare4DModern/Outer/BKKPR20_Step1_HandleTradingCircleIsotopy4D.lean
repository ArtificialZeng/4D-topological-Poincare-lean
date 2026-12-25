import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.DiffTop.GuidingArcChart4D
import Submission.P4D.Poincare4DModern.DiffTop.MilnorCollarTwist5D
import Submission.P4D.Poincare4DModern.DiffTop.SardTransversality
import Submission.P4D.Poincare4DModern.DiffTop.Smooth4DApproximation

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Controlled 5D Handle Trading — 4D Smooth Circle Isotopy Avoiding 1D Obstacles & 5D Collar-Twist Lifting

This helper module provides the 4-manifold circle isotopy engine for Stage 2 (`1 → 3`) and
Stage 3 (`4 → 2`):

1. **Part 1 — Isotopy Extension Theorem for Smooth Embedded Circles (`exists_isotopy_extension_circle_4d`)**:
   Given a `C^∞` isotopy of smooth embedded circles `H : ℝ → ℝ → M4` inside an open subset `U \ Z`
   of a smooth Hausdorff 4-manifold `M4` (constant for `t ≤ 1/8` and `t ≥ 7/8`, `2π`-periodic in `θ`),
   constructs a compactly supported `C^∞` time-dependent vector field `V` on `ℝ × M4` supported in
   `[1/16, 15/16] × K_V` (`K_V ⊆ U \ Z` compact) matching `∂_t H(t, θ)` identically along the trace!

2. **Part 2 — Homotopy ⇒ Smooth Isotopy Avoiding 1D Obstacles in 4-Manifolds (`exists_smooth_circle_isotopy_avoiding_1d_4d`)**:
   Since `dim(I × S¹) = 2`, `dim(I × S¹ × S¹) = 3 < 4`, and `dim((I × S¹) × Z) = 2 + 1 = 3 < 4`,
   upgrades any continuous homotopy in open `U ⊆ M4` between two smooth embedded circles
   `γ₀, γ₁ : S¹ ↪ U \ Z` to a `C^∞` isotopy of smooth embeddings completely inside `U \ Z` via
   `Smooth4DApproximation.exists_rel_smooth_approx_manifold` + finite-box Sard perturbation!

3. **Part 3 — 5D Regular-Band Collar-Twist Lifting (`exists_collar_twist_of_level_isotopy_5d` and
   `exists_simultaneous_collar_twist_of_level_isotopies_5d`)**:
   Lifts any compactly supported 4D time-dependent vector field (and any pairwise-disjoint locally
   finite family of them) on a regular level `M_c` into a 5D collar twist `X_tw` on `[s₀, s₁]`
   preserving `X_tw.lieDeriv F = X.lieDeriv F` identically everywhere!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Euc 5

/-! ## Part 1 — Isotopy Extension Theorem for Smooth Embedded Circles in 4-Manifolds -/

section Part1IsotopyExtension4D

private lemma cast_tangent_zero {M4 : Type*} [TopologicalSpace M4] [ChartedSpace Euc4 M4]
    {x y : M4} (h : y = x) :
    (h ▸ (0 : TangentSpace (𝓘(ℝ, Euc4)) y)) = (0 : TangentSpace (𝓘(ℝ, Euc4)) x) := by
  subst h; rfl

private lemma cast_tangent_smul {M4 : Type*} [TopologicalSpace M4] [ChartedSpace Euc4 M4]
    {x y : M4} (h : y = x) (c : ℝ) (v : TangentSpace (𝓘(ℝ, Euc4)) y) :
    (h ▸ (c • v)) = c • (h ▸ v) := by
  subst h; rfl

private lemma chartVec_cast_tangent {M4 : Type*} [TopologicalSpace M4] [ChartedSpace Euc4 M4]
    (e : OpenPartialHomeomorph M4 Euc4) {x y : M4} (h : y = x)
    (v : TangentSpace (𝓘(ℝ, Euc4)) y) :
    (tangentSpaceCastModel (𝓘(ℝ, Euc4)) (e x))
      (mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) e x (h ▸ v)) =
    (tangentSpaceCastModel (𝓘(ℝ, Euc4)) (e y))
      (mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) e y v) := by
  subst h; rfl

private lemma mfderiv_euc4_eq_fderiv (g : Euc4 → Euc4) (x : Euc4) (hg : DifferentiableAt ℝ g x) :
    mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) g x = fderiv ℝ g x := by
  have hm : MDifferentiableAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) g x := hg.mdifferentiableAt
  ext v
  change (mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) g x v : Euc4) = fderiv ℝ g x v
  simp [mfderiv, hm, writtenInExtChartAt, extChartAt, fderivWithin_univ, tangentSpaceCastModel]
  rfl

/-- Local IFT straightening of a `C^∞` 1-parameter family of immersions `H : ℝ → ℝ → M4` around
`(t₀, θ₀)`: produces an open neighborhood `O ⊆ ℝ × M4` of `(t₀, H t₀ θ₀)` and a `C^∞` projection
`p_θ : ℝ × M4 → ℝ` such that `p_θ (t, H t θ) = θ` for all `(t, θ)` near `(t₀, θ₀)`! -/
private lemma exists_local_circle_retraction_4d
    {M4 : Type*} [TopologicalSpace M4] [T2Space M4]
    [ChartedSpace Euc4 M4] [IsManifold (𝓘(ℝ, Euc4)) ∞ M4]
    {H : ℝ → ℝ → M4}
    (hH_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, Euc4)) ∞ (Function.uncurry H))
    {t₀ θ₀ : ℝ}
    (himm : ∀ (e : OpenPartialHomeomorph M4 Euc4),
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 → H t₀ θ₀ ∈ e.source →
      deriv (fun s => e (H t₀ s)) θ₀ ≠ 0) :
    ∃ (O : Set (ℝ × M4)) (δ_t δ_θ : ℝ) (p_θ : ℝ × M4 → ℝ)
      (e : OpenPartialHomeomorph M4 Euc4),
      IsOpen O ∧ (t₀, H t₀ θ₀) ∈ O ∧ 0 < δ_t ∧ 0 < δ_θ ∧
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 ∧
      (∀ q ∈ O, q.2 ∈ e.source) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc4))) 𝓘(ℝ, ℝ) ∞ p_θ O ∧
      (∀ t θ, |t - t₀| < δ_t → |θ - θ₀| < δ_θ → (t, H t θ) ∈ O ∧ p_θ (t, H t θ) = θ) := by
  classical
  let e := chartAt Euc4 (H t₀ θ₀)
  have he_ma : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 :=
    IsManifold.chart_mem_maximalAtlas (H t₀ θ₀)
  have hx₀_src : H t₀ θ₀ ∈ e.source := mem_chart_source Euc4 (H t₀ θ₀)
  let y₀ : Euc4 := e (H t₀ θ₀)
  have hy₀_tgt : y₀ ∈ e.target := e.map_source hx₀_src
  have hne0 : deriv (fun s => e (H t₀ s)) θ₀ ≠ 0 := himm e he_ma hx₀_src
  -- Pick a coordinate `j₀ : Fin 4` where `(deriv (fun s => e (H t₀ s)) θ₀) j₀ ≠ 0`!
  have hj₀_ex : ∃ j₀ : Fin 4, deriv (fun s => e (H t₀ s)) θ₀ j₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne0 (by ext i; exact hall i)
  obtain ⟨j₀, hj₀_ne⟩ := hj₀_ex
  let h_euc : ℝ × ℝ → Euc4 := fun q => e (H q.1 q.2)
  let U_H : Set (ℝ × ℝ) := (Function.uncurry H) ⁻¹' e.source
  have hUH_open : IsOpen U_H := e.open_source.preimage hH_sm.continuous
  have hheuc_at : ∀ u ∈ U_H, ContDiffAt ℝ ∞ h_euc u := fun u hu => by
    have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (H u.1 u.2) :=
      (contMDiffOn_of_mem_maximalAtlas he_ma).contMDiffAt (e.open_source.mem_nhds hu)
    have hid : ContMDiffAt (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ id u :=
      (contDiffAt_fst.contMDiffAt).prodMk (contDiffAt_snd.contMDiffAt)
    exact contMDiffAt_iff_contDiffAt.mp (he_at.comp u ((hH_sm u).comp u hid))
  have hheuc_on : ContDiffOn ℝ ∞ h_euc U_H := fun u hu => (hheuc_at u hu).contDiffWithinAt
  let e_j₀ : Euc4 := EuclideanSpace.single j₀ (1 : ℝ)
  let proj_j₀ : Euc4 →L[ℝ] ℝ := EuclideanSpace.proj j₀
  let perpProj : Euc4 →L[ℝ] Euc4 := ContinuousLinearMap.id ℝ Euc4 - proj_j₀.smulRight e_j₀
  let argMap : ℝ × Euc4 → ℝ × ℝ := fun q => (q.1, θ₀ + proj_j₀ q.2)
  have harg_sm : ContDiff ℝ ∞ argMap :=
    contDiff_fst.prodMk (contDiff_const.add (proj_j₀.contDiff.comp contDiff_snd))
  let Φ : ℝ × Euc4 → ℝ × Euc4 := fun q => (q.1, h_euc (argMap q) + perpProj q.2)
  let W_Φ : Set (ℝ × Euc4) :=
    argMap ⁻¹' U_H ∩ {q : ℝ × Euc4 | (fderiv ℝ h_euc (argMap q) (0, 1)) j₀ ≠ 0}
  have hWΦ_open : IsOpen W_Φ := by
    have hfd_cont : ContinuousOn (fun u : ℝ × ℝ => (fderiv ℝ h_euc u (0, 1)) j₀) U_H :=
      proj_j₀.continuous.comp_continuousOn
        (((hheuc_on.continuousOn_fderiv_of_isOpen hUH_open (by simp)).clm_apply continuousOn_const))
    have hcomp_cont : ContinuousOn (fun q : ℝ × Euc4 => (fderiv ℝ h_euc (argMap q) (0, 1)) j₀)
        (argMap ⁻¹' U_H) :=
      hfd_cont.comp harg_sm.continuous.continuousOn (fun _ hq => hq)
    exact hcomp_cont.isOpen_inter_preimage (hUH_open.preimage harg_sm.continuous) isOpen_ne
  have harg0 : argMap (t₀, (0 : Euc4)) = (t₀, θ₀) := by simp [argMap, proj_j₀]
  have hsing_self : e_j₀ j₀ = 1 := by simp [e_j₀, EuclideanSpace.single]
  have hq₀_WΦ : (t₀, (0 : Euc4)) ∈ W_Φ := by
    refine ⟨by change H t₀ (θ₀ + proj_j₀ 0) ∈ e.source; simpa [proj_j₀] using hx₀_src, ?_⟩
    change (fderiv ℝ h_euc (argMap (t₀, 0)) (0, 1)) j₀ ≠ 0
    rw [harg0]
    have h1 := ((hheuc_at (t₀, θ₀) hx₀_src).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ₀
      ((hasDerivAt_const θ₀ t₀).prodMk (hasDerivAt_id' θ₀))
    have hdh : fderiv ℝ h_euc (t₀, θ₀) (0, 1) = deriv (fun s => e (H t₀ s)) θ₀ := h1.deriv.symm
    rw [hdh]; exact hj₀_ne
  have hΦ_at : ∀ q ∈ W_Φ, ContDiffAt ℝ ∞ Φ q ∧
      ∃ L : (ℝ × Euc4) ≃L[ℝ] (ℝ × Euc4), HasFDerivAt Φ L.toContinuousLinearMap q := by
    intro q hq
    have hu_in : argMap q ∈ U_H := hq.1
    have hheuc_q : ContDiffAt ℝ ∞ h_euc (argMap q) := hheuc_at (argMap q) hu_in
    have hΦ_q : ContDiffAt ℝ ∞ Φ q :=
      contDiffAt_fst.prodMk ((hheuc_q.comp q harg_sm.contDiffAt).add
        (perpProj.contDiff.contDiffAt.comp q contDiffAt_snd))
    let v_θ : Euc4 := fderiv ℝ h_euc (argMap q) (0, 1)
    let v_t : Euc4 := fderiv ℝ h_euc (argMap q) (1, 0)
    have hvθ_ne : v_θ j₀ ≠ 0 := hq.2
    let L_z : Euc4 →L[ℝ] Euc4 := proj_j₀.smulRight v_θ + perpProj
    let dΦ_lin : ℝ × Euc4 →L[ℝ] ℝ × Euc4 :=
      (ContinuousLinearMap.fst ℝ ℝ Euc4).prod
        ((ContinuousLinearMap.fst ℝ ℝ Euc4).smulRight v_t + L_z.comp (ContinuousLinearMap.snd ℝ ℝ Euc4))
    have hΦ_fd : HasFDerivAt Φ dΦ_lin q := by
      have harg_fd : HasFDerivAt argMap
          ((ContinuousLinearMap.fst ℝ ℝ Euc4).prod (proj_j₀.comp (ContinuousLinearMap.snd ℝ ℝ Euc4))) q :=
        hasFDerivAt_fst.prodMk ((hasFDerivAt_const θ₀ q).add
          (proj_j₀.hasFDerivAt.comp q hasFDerivAt_snd) |>.congr_fderiv (by simp))
      have hh_fd : HasFDerivAt (fun z : ℝ × Euc4 => h_euc (argMap z))
          ((fderiv ℝ h_euc (argMap q)).comp
            ((ContinuousLinearMap.fst ℝ ℝ Euc4).prod (proj_j₀.comp (ContinuousLinearMap.snd ℝ ℝ Euc4)))) q :=
        (hheuc_q.differentiableAt (by simp)).hasFDerivAt.comp q harg_fd
      have hsum_fd := hh_fd.add (perpProj.hasFDerivAt.comp q hasFDerivAt_snd)
      refine hasFDerivAt_fst.prodMk (hsum_fd.congr_fderiv ?_)
      refine ContinuousLinearMap.ext fun ⟨dt, dz⟩ => ?_
      change fderiv ℝ h_euc (argMap q) (dt, proj_j₀ dz) + perpProj dz =
        dt • v_t + (proj_j₀ dz • v_θ + perpProj dz)
      have hsplit : (dt, proj_j₀ dz) = dt • (1, 0) + (proj_j₀ dz) • (0, 1) := by ext <;> simp
      rw [hsplit, map_add, map_smul, map_smul]; exact add_assoc _ _ _
    let L_z_inv : Euc4 →L[ℝ] Euc4 :=
      ((v_θ j₀)⁻¹ • proj_j₀).smulRight e_j₀ +
        (ContinuousLinearMap.id ℝ Euc4 - ((v_θ j₀)⁻¹ • proj_j₀).smulRight v_θ)
    have hLz_left : L_z_inv.comp L_z = ContinuousLinearMap.id ℝ Euc4 := by
      refine ContinuousLinearMap.ext fun w => ?_
      ext i
      have hLz_j0 : (L_z w) j₀ = w j₀ * v_θ j₀ := by
        change (w j₀ • v_θ + (w - w j₀ • e_j₀)) j₀ = w j₀ * v_θ j₀
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hsing_self]
        ring
      change ((v_θ j₀)⁻¹ * (L_z w) j₀) • e_j₀ i + ((L_z w) i - ((v_θ j₀)⁻¹ * (L_z w) j₀) • v_θ i) = w i
      rw [hLz_j0]
      have h2 : (v_θ j₀)⁻¹ * (w j₀ * v_θ j₀) = w j₀ := by field_simp [hvθ_ne]
      rw [h2]
      change w j₀ * e_j₀ i + (w j₀ * v_θ i + (w i - w j₀ * e_j₀ i) - w j₀ * v_θ i) = w i
      ring
    have hLz_right : L_z.comp L_z_inv = ContinuousLinearMap.id ℝ Euc4 := by
      refine ContinuousLinearMap.ext fun w => ?_
      ext i
      have hLinv_j0 : (L_z_inv w) j₀ = (v_θ j₀)⁻¹ * w j₀ := by
        change (((v_θ j₀)⁻¹ * w j₀) • e_j₀ + (w - ((v_θ j₀)⁻¹ * w j₀) • v_θ)) j₀ = (v_θ j₀)⁻¹ * w j₀
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hsing_self]
        field_simp [hvθ_ne]; ring
      change (L_z_inv w) j₀ * v_θ i + ((L_z_inv w) i - (L_z_inv w) j₀ * e_j₀ i) = w i
      rw [hLinv_j0]
      change (v_θ j₀)⁻¹ * w j₀ * v_θ i +
        (((v_θ j₀)⁻¹ * w j₀ * e_j₀ i + (w i - (v_θ j₀)⁻¹ * w j₀ * v_θ i)) - (v_θ j₀)⁻¹ * w j₀ * e_j₀ i) = w i
      ring
    let dΦ_inv : ℝ × Euc4 →L[ℝ] ℝ × Euc4 :=
      (ContinuousLinearMap.fst ℝ ℝ Euc4).prod
        (L_z_inv.comp (ContinuousLinearMap.snd ℝ ℝ Euc4 - (ContinuousLinearMap.fst ℝ ℝ Euc4).smulRight v_t))
    let dΦ_eq : (ℝ × Euc4) ≃L[ℝ] (ℝ × Euc4) :=
      { toLinearMap := dΦ_lin.toLinearMap
        invFun := dΦ_inv
        left_inv := fun ⟨dt, dz⟩ => by
          apply Prod.ext
          · rfl
          · change L_z_inv (dt • v_t + L_z dz - dt • v_t) = dz
            have hsub : dt • v_t + L_z dz - dt • v_t = L_z dz := by abel
            rw [hsub]; exact congrArg (fun T => T dz) hLz_left
        right_inv := fun ⟨dt, dz⟩ => by
          apply Prod.ext
          · rfl
          · change dt • v_t + L_z (L_z_inv (dz - dt • v_t)) = dz
            have h1 := congrArg (fun T => T (dz - dt • v_t)) hLz_right
            change L_z (L_z_inv (dz - dt • v_t)) = dz - dt • v_t at h1
            rw [h1]; abel
        continuous_toFun := dΦ_lin.continuous
        continuous_invFun := dΦ_inv.continuous }
    exact ⟨hΦ_q, dΦ_eq, hΦ_fd⟩
  obtain ⟨hΦ_sm, dΦ_equiv, hΦ_fderiv⟩ := hΦ_at (t₀, 0) hq₀_WΦ
  have hΦ_strict : HasStrictFDerivAt Φ dΦ_equiv.toContinuousLinearMap (t₀, 0) :=
    hΦ_sm.hasStrictFDerivAt' hΦ_fderiv (by simp)
  let ψ := hΦ_strict.toOpenPartialHomeomorph Φ
  have hψ_src : (t₀, (0 : Euc4)) ∈ ψ.source := hΦ_strict.mem_toOpenPartialHomeomorph_source
  have hψ_val : ψ (t₀, (0 : Euc4)) = (t₀, y₀) := by
    change (t₀, h_euc (argMap (t₀, (0 : Euc4))) + perpProj 0) = (t₀, y₀)
    simp [argMap, proj_j₀, h_euc, y₀]
  have hψ_tgt : (t₀, y₀) ∈ ψ.target := hψ_val ▸ ψ.map_source hψ_src
  let W_tgt : Set (ℝ × Euc4) := (ψ.target ∩ ψ.symm ⁻¹' W_Φ) ∩ (Set.univ ×ˢ e.target)
  have hWtgt_open : IsOpen W_tgt :=
    (ψ.continuousOn_symm.isOpen_inter_preimage ψ.open_target hWΦ_open).inter (isOpen_univ.prod e.open_target)
  have hpt_Wtgt : (t₀, y₀) ∈ W_tgt :=
    ⟨⟨hψ_tgt, by change ψ.symm (t₀, y₀) ∈ W_Φ; rw [← hψ_val, ψ.left_inv hψ_src]; exact hq₀_WΦ⟩,
      Set.mem_univ t₀, hy₀_tgt⟩
  have hψs_sm_on : ∀ z ∈ W_tgt, ContDiffAt ℝ ∞ ψ.symm z := by
    intro z hz
    obtain ⟨hΦp_sm, L_p, hL_p⟩ := hΦ_at (ψ.symm z) hz.1.2
    have hstrict_p : HasStrictFDerivAt Φ L_p.toContinuousLinearMap (ψ.symm z) :=
      hΦp_sm.hasStrictFDerivAt' hL_p (by simp)
    have hloc_sm : ContDiffAt ℝ ∞ (hΦp_sm.localInverse hL_p (by simp)) (Φ (ψ.symm z)) :=
      hΦp_sm.to_localInverse hL_p (by simp)
    have hΦz : Φ (ψ.symm z) = z := ψ.right_inv hz.1.1
    rw [hΦz] at hloc_sm
    have hev_left : ∀ᶠ w in 𝓝 (ψ.symm z), hΦp_sm.localInverse hL_p (by simp) (Φ w) = w :=
      hstrict_p.eventually_left_inverse
    have hcont_symm : ContinuousAt ψ.symm z := ψ.continuousOn_symm.continuousAt (ψ.open_target.mem_nhds hz.1.1)
    have hev_eq : ψ.symm =ᶠ[𝓝 z] hΦp_sm.localInverse hL_p (by simp) := by
      filter_upwards [hcont_symm.eventually hev_left, ψ.open_target.mem_nhds hz.1.1] with z' hz'1 hz'2
      have hΦz' : Φ (ψ.symm z') = z' := ψ.right_inv hz'2
      rw [hΦz'] at hz'1
      exact hz'1.symm
    exact hloc_sm.congr_of_eventuallyEq hev_eq
  obtain ⟨r_src, hr_src_pos, hball_src⟩ := Metric.isOpen_iff.mp ψ.open_source (t₀, (0 : Euc4)) hψ_src
  obtain ⟨r_tgt, hr_tgt_pos, hball_tgt⟩ := Metric.isOpen_iff.mp hWtgt_open (t₀, y₀) hpt_Wtgt
  let O : Set (ℝ × M4) := {q : ℝ × M4 | q.2 ∈ e.source ∧ (q.1, e q.2) ∈ Metric.ball (t₀, y₀) r_tgt}
  have hO_open : IsOpen O := by
    have hEq : O = (Set.univ ×ˢ e.source) ∩ (fun q : ℝ × M4 => (q.1, e q.2)) ⁻¹' Metric.ball (t₀, y₀) r_tgt := by
      ext q; simp [O]
    rw [hEq]
    have hcont : ContinuousOn (fun q : ℝ × M4 => (q.1, e q.2)) (Set.univ ×ˢ e.source) :=
      continuousOn_fst.prodMk (e.continuousOn.comp continuousOn_snd fun _ hq => (by exact hq.2))
    exact hcont.isOpen_inter_preimage (isOpen_univ.prod e.open_source) Metric.isOpen_ball
  have hpt_O : (t₀, H t₀ θ₀) ∈ O := ⟨hx₀_src, Metric.mem_ball_self hr_tgt_pos⟩
  let p_θ : ℝ × M4 → ℝ := fun q => θ₀ + (ψ.symm (q.1, e q.2)).2 j₀
  have hpθ_sm : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc4))) 𝓘(ℝ, ℝ) ∞ p_θ O := by
    intro q hq
    have hball_q : (q.1, e q.2) ∈ Metric.ball (t₀, y₀) r_tgt := hq.2
    have hψ_at : ContDiffAt ℝ ∞ (fun z : ℝ × Euc4 => θ₀ + proj_j₀ (ψ.symm z).2) (q.1, e q.2) :=
      contDiffAt_const.add
        ((proj_j₀.contDiff.contDiffAt.comp _ contDiffAt_snd).comp (q.1, e q.2) (hψs_sm_on _ (hball_tgt hball_q)))
    have hmap_at : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc4))) (𝓘(ℝ, ℝ × Euc4)) ∞
        (fun z : ℝ × M4 => (z.1, e z.2)) q :=
      contMDiffAt_fst.prodMk_space
        (((contMDiffOn_of_mem_maximalAtlas he_ma).contMDiffAt (e.open_source.mem_nhds hq.1)).comp q contMDiffAt_snd)
    exact (hψ_at.contMDiffAt.comp q hmap_at).contMDiffWithinAt
  -- Pick `δ_t, δ_θ > 0` small enough so `|t - t₀| < δ_t ∧ |θ - θ₀| < δ_θ ⇒ (t, H t θ) ∈ O` AND
  -- `(t, (θ - θ₀) • e_{j₀}) ∈ ψ.source`!
  have hH_cont : Continuous (fun q : ℝ × ℝ => (q.1, H q.1 q.2)) :=
    continuous_fst.prodMk hH_sm.continuous
  obtain ⟨r_H, hr_H_pos, hr_H_sub⟩ := Metric.isOpen_iff.mp (hO_open.preimage hH_cont) (t₀, θ₀) hpt_O
  let δ_t : ℝ := min r_H r_src
  let δ_θ : ℝ := min r_H r_src
  have hδt_pos : 0 < δ_t := lt_min hr_H_pos hr_src_pos
  have hδθ_pos : 0 < δ_θ := lt_min hr_H_pos hr_src_pos
  refine ⟨O, δ_t, δ_θ, p_θ, e, hO_open, hpt_O, hδt_pos, hδθ_pos, he_ma, fun _ hq => hq.1, hpθ_sm, ?_⟩
  intro t θ ht hθ
  have hmem_O : (t, H t θ) ∈ O := hr_H_sub (show (t, θ) ∈ Metric.ball (t₀, θ₀) r_H by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Real.dist_eq] using lt_of_lt_of_le ht (min_le_left _ _),
           by simpa [Real.dist_eq] using lt_of_lt_of_le hθ (min_le_left _ _)⟩)
  refine ⟨hmem_O, ?_⟩
  let z : Euc4 := (θ - θ₀) • e_j₀
  have hej_norm : ‖e_j₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 4, ‖e_j₀ i‖ ^ 2 = 1 := by
      have hite : ∀ i : Fin 4, ‖e_j₀ i‖ ^ 2 = if i = j₀ then (1 : ℝ) else 0 := fun i => by
        by_cases h : i = j₀
        · subst h; simp [e_j₀, EuclideanSpace.single]
        · simp [e_j₀, EuclideanSpace.single, h]
      rw [Finset.sum_congr rfl fun i _ => hite i]
      simp
    rw [hsum, Real.sqrt_one]
  have hz_norm : ‖z‖ = |θ - θ₀| := by
    dsimp only [z]; rw [norm_smul, Real.norm_eq_abs, hej_norm, mul_one]
  have hmem_src : (t, z) ∈ ψ.source := hball_src (by
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, hz_norm, max_lt_iff]
    exact ⟨by simpa [Real.dist_eq] using lt_of_lt_of_le ht (min_le_right _ _),
           lt_of_lt_of_le hθ (min_le_right _ _)⟩)
  have hΦ_z : ψ (t, z) = (t, e (H t θ)) := by
    change (t, h_euc (t, θ₀ + z j₀) + perpProj z) = (t, e (H t θ))
    have hzj0 : z j₀ = θ - θ₀ := by simp [z, e_j₀, EuclideanSpace.single]
    have hperp0 : perpProj z = 0 := by
      ext i; simp [perpProj, proj_j₀, z, e_j₀, EuclideanSpace.single]
    rw [hzj0, add_sub_cancel, hperp0, add_zero]
  have hleft := ψ.left_inv hmem_src
  rw [hΦ_z] at hleft
  dsimp only [p_θ]
  rw [hleft]; simp [z, e_j₀, EuclideanSpace.single]

/-- **Isotopy Extension Theorem for Smooth Embedded Circles in 4-Manifolds (`exists_isotopy_extension_circle_4d`)**:
Given a smooth T2 4-manifold `M4`, open `U ⊆ M4`, closed `Z ⊆ M4`, and a `C^∞` `2π`-periodic
isotopy of smooth embedded circles `H : ℝ → ℝ → M4` inside `U \ Z` (constant for `t ≤ 1/8` and
`t ≥ 7/8`), constructs a compact `K_V ⊆ U \ Z` and a `C^∞` time-dependent vector field
`V : ℝ → SmoothVectorField 4 M4` (smooth jointly in `(t, x)`) vanishing outside
`(1/16, 15/16) × K_V` and matching `∂_t H(t, θ)` along `H(t, θ)`! -/
theorem exists_isotopy_extension_circle_4d
    {M4 : Type*} [TopologicalSpace M4] [T2Space M4]
    [ChartedSpace Euc4 M4] [IsManifold (𝓘(ℝ, Euc4)) ∞ M4]
    {U Z : Set M4} (hU_open : IsOpen U) (hZ_closed : IsClosed Z)
    {H : ℝ → ℝ → M4}
    (hH_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, Euc4)) ∞ (Function.uncurry H))
    (hH_per : ∀ t θ, H t (θ + 2 * Real.pi) = H t θ)
    (hH_const0 : ∀ t, t ≤ 1 / 8 → ∀ θ, H t θ = H 0 θ)
    (hH_const1 : ∀ t, 7 / 8 ≤ t → ∀ θ, H t θ = H 1 θ)
    (hH_UZ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, H t θ ∈ U \ Z)
    (hH_inj : ∀ t ∈ Set.Icc (0 : ℝ) 1, Set.InjOn (H t) (Set.Ico 0 (2 * Real.pi)))
    (hH_imm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, ∀ (e : OpenPartialHomeomorph M4 Euc4),
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 → H t θ ∈ e.source →
      deriv (fun s => e (H t s)) θ ≠ 0) :
    ∃ (K_V : Set M4) (V : ℝ → SmoothVectorField 4 M4),
      IsCompact K_V ∧ K_V ⊆ U \ Z ∧
      (∀ (e : OpenPartialHomeomorph M4 Euc4), e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 →
        ContDiffOn ℝ ∞ (fun q : ℝ × Euc4 => chartVec e (V q.1).toFun q.2) (Set.univ ×ˢ e.target)) ∧
      (∀ t x, t ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16 : ℝ) → (V t).toFun x = 0) ∧
      (∀ t x, x ∉ K_V → (V t).toFun x = 0) ∧
      (∀ t θ, ∀ (e : OpenPartialHomeomorph M4 Euc4),
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 → H t θ ∈ e.source →
        HasDerivAt (fun s => e (H s θ)) (chartVec e (V t).toFun (e (H t θ))) t) := by
  classical
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  -- Periodicity helper: every `θ : ℝ` shifts by `k * (2π)` into `[0, 2π)`.
  have hH_shift : ∀ (t θ : ℝ) (k : ℤ), H t (θ + k * (2 * Real.pi)) = H t θ := by
    intro t θ k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : θ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (θ + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [h1, hH_per, ih]
    | pred n ih =>
      have h1 := hH_per t (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
      have h2 : θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
          θ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [h2] at h1
      rw [← h1, ih]
  -- Compact trace `Γ := {(t, H t θ) | t ∈ [0, 1], θ ∈ [0, 2π]} ⊆ ℝ × (U \ Z)`!
  let Γ : Set (ℝ × M4) := (fun p : ℝ × ℝ => (p.1, H p.1 p.2)) '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 (2 * Real.pi))
  have hΓ_cpt : IsCompact Γ :=
    (isCompact_Icc.prod isCompact_Icc).image (continuous_fst.prodMk hH_sm.continuous)
  have hH_mem_Γ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, (t, H t θ) ∈ Γ := by
    intro t ht θ
    let k : ℤ := ⌊θ / (2 * Real.pi)⌋
    let θ' : ℝ := θ - k * (2 * Real.pi)
    have hθ'_lo : 0 ≤ θ' := by
      dsimp only [θ', k]
      have h1 : (⌊θ / (2 * Real.pi)⌋ : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
      have h2 := (le_div_iff₀ h2pi_pos).mp h1
      linarith
    have hθ'_hi : θ' ≤ 2 * Real.pi := by
      dsimp only [θ', k]
      have h1 : θ / (2 * Real.pi) < (⌊θ / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have h2 := (div_lt_iff₀ h2pi_pos).mp h1
      linarith
    have hEq : H t θ' = H t θ := by
      have := hH_shift t θ (-k)
      simpa [θ', sub_eq_add_neg] using this
    exact ⟨(t, θ'), ⟨ht, hθ'_lo, hθ'_hi⟩, by simp [hEq]⟩
  -- For each `(t₀, θ₀) ∈ [0, 1] × [0, 2π]`, build an open neighborhood `W ⊆ ℝ × (U \ Z)` with compact closure
  -- inside `ℝ × (U \ Z)` and a `C^∞` local vector field `V_loc` matching `∂_t H` at EVERY `(t, H t θ) ∈ W`!
  have hloc : ∀ p : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      ∃ (W : Set (ℝ × M4)) (K_W : Set M4) (V_loc : ℝ × M4 → Euc4)
        (e : OpenPartialHomeomorph M4 Euc4),
        IsOpen W ∧ (p.1.1, H p.1.1 p.1.2) ∈ W ∧
        IsCompact K_W ∧ K_W ⊆ U \ Z ∧
        (∀ q ∈ W, q.2 ∈ K_W ∧ q.2 ∈ e.source) ∧
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc4))) (𝓘(ℝ, Euc4)) ∞ V_loc W ∧
        (∀ t θ, t ∈ Set.Icc (0 : ℝ) 1 → (t, H t θ) ∈ W →
          V_loc (t, H t θ) = deriv (fun s => e (H s θ)) t) := by
    rintro ⟨⟨t₀, θ₀⟩, ht₀, hθ₀⟩
    obtain ⟨O, δ_t, δ_θ, p_θ, e, hO_open, hpt_O, hδt_pos, hδθ_pos, he_ma, hO_src, hpθ_sm, hpθ_eq⟩ :=
      exists_local_circle_retraction_4d hH_sm (hH_imm t₀ ht₀ θ₀)
    -- Shrink `δ_θ` to `< π` so `H t₀` separates `θ₀` from the compact exterior `[θ₀ + δ_θ/2, θ₀ + 2π - δ_θ/2]`!
    let δ₁ : ℝ := min δ_θ (Real.pi / 2)
    have hδ1_pos : 0 < δ₁ := lt_min hδθ_pos (by positivity)
    let K_ext : Set ℝ := Set.Icc (θ₀ + δ₁ / 2) (θ₀ + 2 * Real.pi - δ₁ / 2)
    have hKext_cpt : IsCompact K_ext := isCompact_Icc
    have hdisj_t0 : H t₀ θ₀ ∉ H t₀ '' K_ext := by
      rintro ⟨θ', hθ', heq⟩
      -- Shift both `θ₀` and `θ'` into `[0, 2π)` and apply `hH_inj t₀ ht₀`:
      let k₀ : ℤ := ⌊θ₀ / (2 * Real.pi)⌋
      let k' : ℤ := ⌊θ' / (2 * Real.pi)⌋
      let a₀ : ℝ := θ₀ - k₀ * (2 * Real.pi)
      let a' : ℝ := θ' - k' * (2 * Real.pi)
      have ha0_in : a₀ ∈ Set.Ico 0 (2 * Real.pi) :=
        ⟨by have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ₀ / (2 * Real.pi))); dsimp [a₀, k₀]; linarith,
         by have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ₀ / (2 * Real.pi))); dsimp [a₀, k₀]; linarith⟩
      have ha'_in : a' ∈ Set.Ico 0 (2 * Real.pi) :=
        ⟨by have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ' / (2 * Real.pi))); dsimp [a', k']; linarith,
         by have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ' / (2 * Real.pi))); dsimp [a', k']; linarith⟩
      have heq_a : H t₀ a' = H t₀ a₀ := by
        have h1 : H t₀ a' = H t₀ θ' := by simpa [a', sub_eq_add_neg] using hH_shift t₀ θ' (-k')
        have h2 : H t₀ a₀ = H t₀ θ₀ := by simpa [a₀, sub_eq_add_neg] using hH_shift t₀ θ₀ (-k₀)
        rw [h1, h2, heq]
      have ha_eq : a' = a₀ := hH_inj t₀ ht₀ ha'_in ha0_in heq_a
      have hdiff : θ' - θ₀ = ((k' - k₀ : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp [a', a₀] at ha_eq; push_cast; linarith
      have hgt0 : 0 < θ' - θ₀ := by linarith [hθ'.1]
      have hlt2pi : θ' - θ₀ < 2 * Real.pi := by linarith [hθ'.2]
      have hk_gt0 : (0 : ℤ) < k' - k₀ := by
        by_contra hle; push Not at hle
        have : ((k' - k₀ : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hle
        nlinarith [hdiff]
      have hk_ge1 : (1 : ℤ) ≤ k' - k₀ := hk_gt0
      have : (2 * Real.pi : ℝ) ≤ θ' - θ₀ := by
        rw [hdiff]; have : (1 : ℝ) ≤ ((k' - k₀ : ℤ) : ℝ) := by exact_mod_cast hk_ge1
        nlinarith
      linarith
    -- Compact set `Γ_ext := {(t, H t θ) | t ∈ [0, 1], θ ∈ K_ext}` is closed and misses `(t₀, H t₀ θ₀)`!
    let Γ_ext : Set (ℝ × M4) := (fun q : ℝ × ℝ => (q.1, H q.1 q.2)) '' (Set.Icc (0 : ℝ) 1 ×ˢ K_ext)
    have hΓext_closed : IsClosed Γ_ext :=
      ((isCompact_Icc.prod hKext_cpt).image (continuous_fst.prodMk hH_sm.continuous)).isClosed
    have hpt_not_ext : (t₀, H t₀ θ₀) ∉ Γ_ext := by
      rintro ⟨⟨t, θ'⟩, ⟨_, hθ'⟩, heq⟩
      have ht_eq : t = t₀ := congrArg Prod.fst heq
      subst ht_eq
      exact hdisj_t0 ⟨θ', hθ', congrArg Prod.snd heq⟩
    -- Pick a compact ball `K_W := e.symm '' closedBall (e (H t₀ θ₀)) r_W ⊆ U \ Z` inside `e.source`!
    have hx₀_UZ : H t₀ θ₀ ∈ U \ Z := hH_UZ t₀ ht₀ θ₀
    have hUZ_open : IsOpen (U \ Z) := hU_open.sdiff hZ_closed
    have hopen_tgt : IsOpen (e.target ∩ e.symm ⁻¹' (U \ Z)) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target hUZ_open
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hopen_tgt (e (H t₀ θ₀))
      ⟨e.map_source (hO_src _ hpt_O), by
        change e.symm (e (H t₀ θ₀)) ∈ U \ Z
        rwa [e.left_inv (hO_src _ hpt_O)]⟩
    let K_W : Set M4 := e.symm '' Metric.closedBall (e (H t₀ θ₀)) (r₀ / 2)
    have hKW_cpt : IsCompact K_W :=
      (isCompact_closedBall _ _).image_of_continuousOn
        (e.continuousOn_symm.mono fun y hy => (hr₀_sub (Metric.closedBall_subset_ball (half_lt_self hr₀_pos) hy)).1)
    have hKW_UZ : K_W ⊆ U \ Z := by
      rintro _ ⟨y, hy, rfl⟩; exact (hr₀_sub (Metric.closedBall_subset_ball (half_lt_self hr₀_pos) hy)).2
    let B_W : Set M4 := e.symm '' Metric.ball (e (H t₀ θ₀)) (r₀ / 2)
    have hBW_open : IsOpen B_W := by
      have hEq : B_W = e.source ∩ e ⁻¹' Metric.ball (e (H t₀ θ₀)) (r₀ / 2) := by
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩
          have hyt := (hr₀_sub (Metric.ball_subset_ball (half_lt_self hr₀_pos).le hy)).1
          exact ⟨e.map_target hyt, by simpa [e.right_inv hyt] using hy⟩
        · rintro ⟨hxs, hy⟩; exact ⟨e x, hy, e.left_inv hxs⟩
      rw [hEq]; exact e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    let W : Set (ℝ × M4) := O ∩ Γ_extᶜ ∩ (Set.Ioo (t₀ - δ_t) (t₀ + δ_t) ×ˢ B_W)
    have hW_open : IsOpen W :=
      (hO_open.inter hΓext_closed.isOpen_compl).inter (isOpen_Ioo.prod hBW_open)
    have hpt_W : (t₀, H t₀ θ₀) ∈ W :=
      ⟨⟨hpt_O, hpt_not_ext⟩, ⟨by linarith, by linarith⟩,
        ⟨e (H t₀ θ₀), Metric.mem_ball_self (half_pos hr₀_pos), e.left_inv (hO_src _ hpt_O)⟩⟩
    -- Local chart velocity `V_loc q := deriv (fun s => e (H s (p_θ q))) q.1`!
    -- Rewrite using `fderiv ℝ (fun p : ℝ × ℝ => e (H p.1 p.2)) (q.1, p_θ q) (1, 0)` so smoothness is 1 line!
    let h_euc : ℝ × ℝ → Euc4 := fun p => e (H p.1 p.2)
    let V_loc : ℝ × M4 → Euc4 := fun q => fderiv ℝ h_euc (q.1, p_θ q) (1, 0)
    -- Shrink `W` slightly so `(q.1, p_θ q) ∈ h_euc_smooth_open` (where `H (q.1, p_θ q) ∈ e.source`)!
    have hdom_open : IsOpen ((Function.uncurry H) ⁻¹' e.source) := e.open_source.preimage hH_sm.continuous
    have hpθ_dom : (t₀, p_θ (t₀, H t₀ θ₀)) ∈ (Function.uncurry H) ⁻¹' e.source := by
      rw [(hpθ_eq t₀ θ₀ (by simp [hδt_pos]) (by simp [hδθ_pos])).2]
      exact hO_src _ hpt_O
    have hmap_cont : ContinuousOn (fun q : ℝ × M4 => (q.1, p_θ q)) W :=
      continuousOn_fst.prodMk (hpθ_sm.continuousOn.mono (by exact fun _ hq => hq.1.1))
    let W' : Set (ℝ × M4) := W ∩ (fun q : ℝ × M4 => (q.1, p_θ q)) ⁻¹' ((Function.uncurry H) ⁻¹' e.source)
    have hW'_open : IsOpen W' := hmap_cont.isOpen_inter_preimage hW_open hdom_open
    have hpt_W' : (t₀, H t₀ θ₀) ∈ W' := ⟨hpt_W, hpθ_dom⟩
    have hVloc_sm : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc4))) (𝓘(ℝ, Euc4)) ∞ V_loc W' := by
      intro q hq
      have hheuc_at : ContDiffAt ℝ ∞ h_euc (q.1, p_θ q) := by
        have hid : ContMDiffAt (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ id (q.1, p_θ q) :=
          (contDiffAt_fst.contMDiffAt).prodMk (contDiffAt_snd.contMDiffAt)
        have h1 : ContMDiffAt (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, Euc4)) ∞ h_euc (q.1, p_θ q) :=
          ((contMDiffOn_of_mem_maximalAtlas he_ma).contMDiffAt (e.open_source.mem_nhds hq.2)).comp
            (q.1, p_θ q) ((hH_sm (q.1, p_θ q)).comp (q.1, p_θ q) hid)
        exact contMDiffAt_iff_contDiffAt.mp h1
      have hfd_at : ContDiffAt ℝ ∞ (fun u : ℝ × ℝ => fderiv ℝ h_euc u (1, 0)) (q.1, p_θ q) :=
        ((hheuc_at.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffAt_const)
      have hp_at : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc4))) (𝓘(ℝ, ℝ × ℝ)) ∞
          (fun z : ℝ × M4 => (z.1, p_θ z)) q :=
        contMDiffAt_fst.prodMk_space (hpθ_sm.contMDiffAt (hO_open.mem_nhds hq.1.1.1))
      exact (hfd_at.contMDiffAt.comp q hp_at).contMDiffWithinAt
    refine ⟨W', K_W, V_loc, e, hW'_open, hpt_W', hKW_cpt, hKW_UZ,
      fun q hq => ⟨Set.image_mono Metric.ball_subset_closedBall hq.1.2.2, hO_src q hq.1.1.1⟩,
      he_ma, hVloc_sm, ?_⟩
    intro t θ ht hmem
    -- Shift `θ` by `k * 2π` into `[θ₀ - δ₁ / 2, θ₀ + 2π - δ₁ / 2)`!
    let k : ℤ := ⌊(θ - (θ₀ - δ₁ / 2)) / (2 * Real.pi)⌋
    let θ' : ℝ := θ - k * (2 * Real.pi)
    have hθ'_lo : θ₀ - δ₁ / 2 ≤ θ' := by
      have h1 := (le_div_iff₀ h2pi_pos).mp (Int.floor_le ((θ - (θ₀ - δ₁ / 2)) / (2 * Real.pi)))
      dsimp [θ', k]; linarith
    have hθ'_hi : θ' < θ₀ + 2 * Real.pi - δ₁ / 2 := by
      have h1 := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one ((θ - (θ₀ - δ₁ / 2)) / (2 * Real.pi)))
      dsimp [θ', k]; linarith
    have hH_eq : ∀ s : ℝ, H s θ' = H s θ := fun s => by
      simpa [θ', sub_eq_add_neg] using hH_shift s θ (-k)
    have hθ'_lt_mid : θ' < θ₀ + δ₁ / 2 := by
      by_contra hge; push Not at hge
      exact hmem.1.1.2 ⟨(t, θ'), ⟨ht, hge, hθ'_hi.le⟩, by simp [hH_eq t]⟩
    have hθ'_dist : |θ' - θ₀| < δ_θ := by
      rw [abs_lt]
      have h1 : δ₁ ≤ δ_θ := min_le_left _ _
      exact ⟨by linarith, by linarith⟩
    have ht_dist : |t - t₀| < δ_t := by
      rw [abs_lt]; exact ⟨by linarith [hmem.1.2.1.1], by linarith [hmem.1.2.1.2]⟩
    have hpθ_val : p_θ (t, H t θ) = θ' := by
      rw [← hH_eq t]; exact (hpθ_eq t θ' ht_dist hθ'_dist).2
    dsimp only [V_loc]
    rw [hpθ_val]
    have hheuc_at : ContDiffAt ℝ ∞ h_euc (t, θ') := by
      have hsrc' : H t θ' ∈ e.source := by rw [hH_eq t]; exact hO_src _ hmem.1.1.1
      have hid : ContMDiffAt (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ id (t, θ') :=
        (contDiffAt_fst.contMDiffAt).prodMk (contDiffAt_snd.contMDiffAt)
      have h1 : ContMDiffAt (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, Euc4)) ∞ h_euc (t, θ') :=
        ((contMDiffOn_of_mem_maximalAtlas he_ma).contMDiffAt (e.open_source.mem_nhds hsrc')).comp
          (t, θ') ((hH_sm (t, θ')).comp (t, θ') hid)
      exact contMDiffAt_iff_contDiffAt.mp h1
    have hhd := (hheuc_at.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t θ'))
    have hfun_eq : (fun s => e (H s θ)) = (fun s => h_euc (s, θ')) := funext fun s => by simp [h_euc, hH_eq s]
    rw [hfun_eq]
    exact hhd.deriv.symm
  -- Extract a finite subcover of compact `Γ`!
  choose W_pt KW_pt Vloc_pt e_pt hW_open hW_mem hKW_cpt hKW_UZ hW_in he_ma hVloc_sm hVloc_eq using hloc
  obtain ⟨S_fin, hS_cov⟩ := hΓ_cpt.elim_finite_subcover
    (fun p : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) => W_pt p)
    (fun p => hW_open p)
    (fun q hq => by
      rcases hq with ⟨p, hp, rfl⟩
      exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hW_mem ⟨p, hp⟩⟩)
  -- Shrink each `W_pt p` to open `W0 p` with compact closure `K0 p ⊆ W_pt p` covering `Γ`?
  -- Even simpler: around every `q ∈ Γ`, pick one `p ∈ S_fin` with `q ∈ W_pt p` and a compact-closure
  -- open neighborhood `U_q` inside `W_pt p` (via `LocallyCompactSpace (ℝ × M4)`)!
  have hshrink : ∀ q : Γ, ∃ (p : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)),
      p ∈ S_fin ∧ ∃ (b : ℝ × M4 → ℝ),
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc4))) 𝓘(ℝ, ℝ) ∞ b ∧
        (∀ z, b z ∈ Set.Icc (0 : ℝ) 1) ∧
        b q.1 = 1 ∧
        IsCompact (tsupport b) ∧
        tsupport b ⊆ W_pt p := by
    intro q
    obtain ⟨p, hpS, hqW⟩ := Set.mem_iUnion₂.mp (hS_cov q.2)
    -- Build a smooth bump around `q.1` supported in `W_pt p` using a chart on `ℝ × M4`!
    let e := e_pt p
    have hq_src : q.1.2 ∈ e.source := (hW_in p q.1 hqW).2
    let open_euc : Set (ℝ × Euc4) :=
      (Set.univ ×ˢ e.target) ∩ (fun z : ℝ × Euc4 => (z.1, e.symm z.2)) ⁻¹' W_pt p
    have hopen_euc : IsOpen open_euc :=
      (continuousOn_fst.prodMk (e.continuousOn_symm.comp continuousOn_snd fun _ hz => (by exact hz.2))).isOpen_inter_preimage
        (isOpen_univ.prod e.open_target) (hW_open p)
    have hpt_euc : (q.1.1, e q.1.2) ∈ open_euc :=
      ⟨⟨Set.mem_univ _, e.map_source hq_src⟩, by simpa [e.left_inv hq_src] using hqW⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_euc (q.1.1, e q.1.2) hpt_euc
    let b_euc : ℝ × Euc4 → ℝ := fun z =>
      1 - Real.smoothTransition (((z.1 - q.1.1) ^ 2 + ‖z.2 - e q.1.2‖ ^ 2 - (r / 4) ^ 2) / ((r / 2) ^ 2 - (r / 4) ^ 2))
    have hbeuc_sm : ContDiff ℝ ∞ b_euc := by
      unfold b_euc
      have h1 : ContDiff ℝ ∞ (fun z : ℝ × Euc4 => (z.1 - q.1.1) ^ 2) := (contDiff_fst.sub contDiff_const).pow 2
      have h2 : ContDiff ℝ ∞ (fun z : ℝ × Euc4 => ‖z.2 - e q.1.2‖ ^ 2) :=
        ((contDiff_snd.sub contDiff_const).norm_sq ℝ)
      exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (((h1.add h2).sub contDiff_const).div_const _))
    let K_b : Set (ℝ × M4) := (fun z : ℝ × Euc4 => (z.1, e.symm z.2)) '' Metric.closedBall (q.1.1, e q.1.2) (r / 2)
    have hKb_cpt : IsCompact K_b :=
      (isCompact_closedBall _ _).image_of_continuousOn
        (continuousOn_fst.prodMk (e.continuousOn_symm.comp continuousOn_snd fun _ hz =>
          (hr_sub (Metric.closedBall_subset_ball (half_lt_self hr_pos) hz)).1.2))
    have hKb_sub : K_b ⊆ W_pt p := by
      rintro _ ⟨z, hz, rfl⟩; exact (hr_sub (Metric.closedBall_subset_ball (half_lt_self hr_pos) hz)).2
    let b : ℝ × M4 → ℝ := fun z => if z.2 ∈ e.source then b_euc (z.1, e z.2) else 0
    have hb_out : ∀ z ∉ K_b, b z = 0 := fun z hz => by
      dsimp only [b]
      split_ifs with hsrc
      · have hgt : r / 2 < dist (z.1, e z.2) (q.1.1, e q.1.2) := by
          by_contra hle; push Not at hle
          exact hz ⟨(z.1, e z.2), hle, by simp [e.left_inv hsrc]⟩
        have hsq_ge : (r / 2) ^ 2 ≤ (z.1 - q.1.1) ^ 2 + ‖e z.2 - e q.1.2‖ ^ 2 := by
          rw [Prod.dist_eq] at hgt
          rcases lt_max_iff.mp hgt with h1 | h2
          · rw [Real.dist_eq] at h1
            have : (r / 2) ^ 2 ≤ (z.1 - q.1.1) ^ 2 := by rw [← sq_abs (z.1 - q.1.1)]; nlinarith [abs_nonneg (z.1 - q.1.1)]
            nlinarith [sq_nonneg ‖e z.2 - e q.1.2‖]
          · rw [dist_eq_norm] at h2
            have : (r / 2) ^ 2 ≤ ‖e z.2 - e q.1.2‖ ^ 2 := by nlinarith [norm_nonneg (e z.2 - e q.1.2)]
            nlinarith [sq_nonneg (z.1 - q.1.1)]
        have hden : 0 < (r / 2) ^ 2 - (r / 4) ^ 2 := by nlinarith
        dsimp only [b_euc]
        rw [Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr (by linarith)), sub_self]
      · rfl
    have hb_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc4))) 𝓘(ℝ, ℝ) ∞ b := by
      intro z
      by_cases hzK : z ∈ K_b
      · have hsrc : z.2 ∈ e.source := (hW_in p z (hKb_sub hzK)).2
        have hev : b =ᶠ[𝓝 z] fun u => b_euc (u.1, e u.2) :=
          Filter.eventually_of_mem ((isOpen_univ.prod e.open_source).mem_nhds ⟨Set.mem_univ _, hsrc⟩)
            fun u hu => by dsimp only [b]; simp only [hu.2, ↓reduceIte]
        have he_at : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc4))) (𝓘(ℝ, ℝ × Euc4)) ∞
            (fun u : ℝ × M4 => (u.1, e u.2)) z :=
          contMDiffAt_fst.prodMk_space
            (((contMDiffOn_of_mem_maximalAtlas (he_ma p)).contMDiffAt (e.open_source.mem_nhds hsrc)).comp z contMDiffAt_snd)
        exact (hbeuc_sm.contDiffAt.contMDiffAt.comp z he_at).congr_of_eventuallyEq hev
      · exact contMDiffAt_const.congr_of_eventuallyEq
          (Filter.eventually_of_mem (hKb_cpt.isClosed.isOpen_compl.mem_nhds hzK) hb_out)
    have hts_sub : tsupport b ⊆ K_b := closure_minimal (fun z hz => by by_contra h; exact hz (hb_out z h)) hKb_cpt.isClosed
    refine ⟨p, hpS, b, hb_sm, fun z => ?_, ?_, hKb_cpt.of_isClosed_subset (isClosed_tsupport b) hts_sub,
      hts_sub.trans hKb_sub⟩
    · dsimp only [b]; split_ifs
      · dsimp only [b_euc]
        let u_val : ℝ := ((z.1 - q.1.1) ^ 2 + ‖e z.2 - e q.1.2‖ ^ 2 - (r / 4) ^ 2) / ((r / 2) ^ 2 - (r / 4) ^ 2)
        exact ⟨by linarith [Real.smoothTransition.le_one u_val], by linarith [Real.smoothTransition.nonneg u_val]⟩
      · exact ⟨le_rfl, zero_le_one⟩
    · dsimp only [b]; simp only [hq_src, ↓reduceIte]; dsimp only [b_euc]
      have hden : 0 < (r / 2) ^ 2 - (r / 4) ^ 2 := by nlinarith
      rw [sub_self, zero_pow two_ne_zero, sub_self, norm_zero, zero_pow two_ne_zero, add_zero,
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden.le), sub_zero]
  choose p_q hp_q b_q hb_sm hb_Icc hb_one hb_cpt hb_sub using hshrink
  -- Extract a finite subcover of `Γ` by `{z | 0 < b_q q z}`!
  obtain ⟨Q_fin, hQ_cov⟩ := hΓ_cpt.elim_finite_subcover
    (fun q : Γ => {z : ℝ × M4 | 0 < b_q q z})
    (fun q => isOpen_lt continuous_const (hb_sm q).continuous)
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, by dsimp; rw [hb_one ⟨z, hz⟩]; norm_num⟩)
  let B_sum : ℝ × M4 → ℝ := fun z => ∑ q ∈ Q_fin, b_q q z
  have hBsum_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc4))) 𝓘(ℝ, ℝ) ∞ B_sum :=
    ContMDiff.sum fun q _ => hb_sm q
  have hBsum_pos_Γ : ∀ z ∈ Γ, 0 < B_sum z := fun z hz => by
    obtain ⟨q, hqQ, hpos⟩ := Set.mem_iUnion₂.mp (hQ_cov hz)
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun r _ => (hb_Icc r z).1) hqQ)
  -- Build a `C^∞` bump `b_Γ` on `ℝ × M4` equal to `1` on `Γ` and supported inside `{z | 0 < B_sum z}`!
  let O_pos : Set (ℝ × M4) := {z : ℝ × M4 | 0 < B_sum z}
  have hOpos_open : IsOpen O_pos := isOpen_lt continuous_const hBsum_sm.continuous
  -- Note: `b_Γ := Real.smoothTransition (B_sum z / m_Γ)` where `m_Γ := min_{Γ} B_sum > 0`!
  -- OH!! GENIUS!! ZERO extra bump construction needed!
  -- `B_sum` IS ALREADY supported inside `⋃ q ∈ Q_fin, tsupport (b_q q)` (compact!), and on `Γ`, `B_sum ≥ m_Γ > 0`!
  -- So `ψ_Γ z := Real.smoothTransition (2 * B_sum z / m_Γ - 1 / 2)` equals `1` on `Γ` (where `2 B_sum / m_Γ - 1/2 ≥ 3/2 ≥ 1`)
  -- and equals `0` whenever `B_sum z ≤ m_Γ / 4` (so `B_sum z ≥ m_Γ / 4 > 0` on ALL of `tsupport ψ_Γ`!!)!
  have hmΓ_ex : ∃ m_Γ : ℝ, 0 < m_Γ ∧ ∀ z ∈ Γ, m_Γ ≤ B_sum z := by
    by_cases hne : Γ.Nonempty
    · obtain ⟨z_min, hz_min, hle⟩ := hΓ_cpt.exists_isMinOn hne hBsum_sm.continuous.continuousOn
      exact ⟨B_sum z_min, hBsum_pos_Γ z_min hz_min, fun z hz => hle hz⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun z hz => by simp [hne] at hz⟩
  obtain ⟨m_Γ, hmΓ_pos, hmΓ_le⟩ := hmΓ_ex
  -- Temporal cutoff `χ_t : ℝ → ℝ` equal to `1` on `[1/8, 7/8]` and `0` outside `(1/16, 15/16)`!
  let χ_t : ℝ → ℝ := fun t =>
    Real.smoothTransition (16 * t - 1) * (1 - Real.smoothTransition (16 * t - 14))
  have hχt_sm : ContDiff ℝ ∞ χ_t :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have hχt_one : ∀ t ∈ Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ), χ_t t = 1 := fun t ht => by
    dsimp only [χ_t]
    rw [Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
      Real.smoothTransition.zero_of_nonpos (by linarith [ht.2]), sub_zero, mul_one]
  have hχt_zero : ∀ t, t ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16 : ℝ) → χ_t t = 0 := fun t ht => by
    dsimp only [χ_t]
    by_cases h1 : t ≤ 1 / 16
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    · have h2 : 15 / 16 ≤ t := by by_contra hlt; push Not at hlt; exact ht ⟨not_le.mp h1, hlt⟩
      rw [Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 16 * t - 14), sub_self, mul_zero]
  let ψ_Γ : ℝ × M4 → ℝ := fun z => Real.smoothTransition (2 * B_sum z / m_Γ - 1 / 2)
  have hψΓ_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc4))) 𝓘(ℝ, ℝ) ∞ ψ_Γ :=
    Real.smoothTransition.contDiff.contMDiff.comp
      (((contMDiff_const.mul hBsum_sm).div_const m_Γ).sub contMDiff_const)
  -- Weight `w_q q z := χ_t z.1 * (if B_sum z ≤ m_Γ / 8 then 0 else ψ_Γ z * b_q q z / B_sum z)`!
  let w_q : Γ → ℝ × M4 → ℝ := fun q z =>
    χ_t z.1 * (if B_sum z ≤ m_Γ / 8 then 0 else ψ_Γ z * b_q q z / B_sum z)
  have hwq_sm : ∀ q : Γ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc4))) 𝓘(ℝ, ℝ) ∞ (w_q q) := fun q => by
    intro z
    refine ((hχt_sm.contMDiff.comp contMDiff_fst) z).mul ?_
    by_cases hpos : m_Γ / 8 < B_sum z
    · have hev : (fun u => if B_sum u ≤ m_Γ / 8 then 0 else ψ_Γ u * b_q q u / B_sum u) =ᶠ[𝓝 z]
          fun u => ψ_Γ u * b_q q u / B_sum u :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const hBsum_sm.continuous).mem_nhds hpos)
          fun u hu => by
            change m_Γ / 8 < B_sum u at hu
            dsimp only; simp only [not_le.mpr hu, ↓reduceIte]
      have hinv : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc4))) 𝓘(ℝ, ℝ) ∞ (fun u => (B_sum u)⁻¹) z :=
        (contDiffAt_inv ℝ (by linarith : B_sum z ≠ 0)).contMDiffAt.comp z (hBsum_sm z)
      have hmul : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc4))) 𝓘(ℝ, ℝ) ∞
          (fun u => (ψ_Γ u * b_q q u) * (B_sum u)⁻¹) z :=
        ((hψΓ_sm z).mul (hb_sm q z)).mul hinv
      have hdiv : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc4))) 𝓘(ℝ, ℝ) ∞
          (fun u => ψ_Γ u * b_q q u / B_sum u) z := by
        simpa only [div_eq_mul_inv] using hmul
      exact hdiv.congr_of_eventuallyEq hev
    · have hlt : B_sum z < m_Γ / 4 := by linarith
      have hev : (fun u => if B_sum u ≤ m_Γ / 8 then 0 else ψ_Γ u * b_q q u / B_sum u) =ᶠ[𝓝 z]
          fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem ((isOpen_lt hBsum_sm.continuous continuous_const).mem_nhds hlt)
          fun u hu => by
            dsimp only
            split_ifs
            · rfl
            · have hψ0 : ψ_Γ u = 0 := by
                change B_sum u < m_Γ / 4 at hu
                dsimp only [ψ_Γ]
                have hdiv : 2 * B_sum u / m_Γ < 1 / 2 := by rw [div_lt_iff₀ hmΓ_pos]; linarith
                exact Real.smoothTransition.zero_of_nonpos (by linarith)
              rw [hψ0, zero_mul, zero_div]
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  -- For each `q ∈ Q_fin`, push `w_q q * Vloc_pt (p_q q)` onto `TangentSpace` via `e_pt (p_q q).symm`!
  let term_raw : Γ → ℝ → ∀ x : M4, TangentSpace (𝓘(ℝ, Euc4)) x := fun q t x =>
    if hx : (t, x) ∈ W_pt (p_q q) then
      have hx_src : x ∈ (e_pt (p_q q)).source := (hW_in (p_q q) (t, x) hx).2
      ((e_pt (p_q q)).left_inv hx_src) ▸
        (w_q q (t, x) • mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) (e_pt (p_q q)).symm
          ((e_pt (p_q q)) x) (Vloc_pt (p_q q) (t, x)))
    else 0
  let V_raw : ℝ → ∀ x : M4, TangentSpace (𝓘(ℝ, Euc4)) x := fun t x =>
    ∑ q ∈ Q_fin, term_raw q t x
  -- Compact spatial support `K_V := ⋃ q ∈ Q_fin, KW_pt (p_q q) ⊆ U \ Z`!
  let K_V : Set M4 := ⋃ q ∈ Q_fin, KW_pt (p_q q)
  have hKV_cpt : IsCompact K_V := Q_fin.isCompact_biUnion fun q _ => hKW_cpt (p_q q)
  have hKV_UZ : K_V ⊆ U \ Z := Set.iUnion₂_subset fun q _ => hKW_UZ (p_q q)
  -- Helper: `term_raw q t x = 0` whenever `(t, x) ∉ tsupport (b_q q)`!
  have hterm_zero_out : ∀ q t x, (t, x) ∉ tsupport (b_q q) → term_raw q t x = 0 := fun q t x hnt => by
    dsimp only [term_raw]
    split_ifs with hx
    · have hb0 : b_q q (t, x) = 0 := image_eq_zero_of_notMem_tsupport hnt
      have hw0 : w_q q (t, x) = 0 := by dsimp only [w_q]; split_ifs <;> simp [hb0]
      rw [hw0, zero_smul, cast_tangent_zero]
    · rfl
  -- Joint smoothness of `chartVec e (term_raw q t) y` in `(t, y)` for ANY maximal-atlas chart `e`!
  have hterm_chart_sm : ∀ (q : Γ) (e : OpenPartialHomeomorph M4 Euc4),
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 →
      ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => chartVec e (term_raw q p.1) p.2) (Set.univ ×ˢ e.target) := by
    intro q e he_ma_e p hp
    refine ContDiffAt.contDiffWithinAt ?_
    let x := e.symm p.2
    by_cases hts : (p.1, x) ∈ tsupport (b_q q)
    · have hW : (p.1, x) ∈ W_pt (p_q q) := hb_sub q hts
      let eq := e_pt (p_q q)
      have hopen : IsOpen ((Set.univ ×ˢ e.target) ∩
          (fun z : ℝ × Euc4 => (z.1, e.symm z.2)) ⁻¹' W_pt (p_q q)) :=
        (continuousOn_fst.prodMk (e.continuousOn_symm.comp continuousOn_snd fun _ hz => (by exact hz.2))).isOpen_inter_preimage
          (isOpen_univ.prod e.open_target) (hW_open (p_q q))
      have hmem_o : p ∈ (Set.univ ×ˢ e.target) ∩
          (fun z : ℝ × Euc4 => (z.1, e.symm z.2)) ⁻¹' W_pt (p_q q) := ⟨hp, hW⟩
      -- On this open set, `chartVec e (term_raw q z.1) z.2 = w_q q (z.1, e.symm z.2) • fderiv ℝ (e ∘ eq.symm) (eq (e.symm z.2)) (Vloc_pt (p_q q) (z.1, e.symm z.2))`!
      have hev : (fun z : ℝ × Euc4 => chartVec e (term_raw q z.1) z.2) =ᶠ[𝓝 p]
          fun z => w_q q (z.1, e.symm z.2) •
            fderiv ℝ (e ∘ eq.symm) (eq (e.symm z.2)) (Vloc_pt (p_q q) (z.1, e.symm z.2)) := by
        filter_upwards [hopen.mem_nhds hmem_o] with z hz
        have hzW : (z.1, e.symm z.2) ∈ W_pt (p_q q) := hz.2
        have hz_eqsrc : e.symm z.2 ∈ eq.source := (hW_in (p_q q) _ hzW).2
        have hz_esrc : e.symm z.2 ∈ e.source := e.map_target hz.1.2
        have hleft : eq.symm (eq (e.symm z.2)) = e.symm z.2 := eq.left_inv hz_eqsrc
        dsimp only [chartVec, term_raw]
        simp only [hzW, ↓reduceDIte]
        rw [chartVec_cast_tangent e (eq.left_inv hz_eqsrc), map_smul, map_smul]
        congr 1
        have he_d : MDifferentiableAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) e (eq.symm (eq (e.symm z.2))) := by
          rw [hleft]; exact ((contMDiffOn_of_mem_maximalAtlas he_ma_e).contMDiffAt (e.open_source.mem_nhds hz_esrc)).mdifferentiableAt (by simp)
        have heqs_d : MDifferentiableAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) eq.symm (eq (e.symm z.2)) :=
          ((contMDiffOn_symm_of_mem_maximalAtlas (he_ma (p_q q))).contMDiffAt
            (eq.open_target.mem_nhds (eq.map_source hz_eqsrc))).mdifferentiableAt (by simp)
        have hcomp := mfderiv_comp (eq (e.symm z.2)) he_d heqs_d
        have htr_d : DifferentiableAt ℝ (e ∘ eq.symm) (eq (e.symm z.2)) :=
          (he_d.comp (eq (e.symm z.2)) heqs_d).differentiableAt
        have hmf : mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) (e ∘ eq.symm) (eq (e.symm z.2)) =
            fderiv ℝ (e ∘ eq.symm) (eq (e.symm z.2)) :=
          mfderiv_euc4_eq_fderiv (e ∘ eq.symm) (eq (e.symm z.2)) htr_d
        have h1 := congrArg (fun L => L (Vloc_pt (p_q q) (z.1, e.symm z.2))) (hcomp.symm.trans hmf)
        exact h1
      have hes_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm p.2 :=
        (contMDiffOn_symm_of_mem_maximalAtlas he_ma_e).contMDiffAt (e.open_target.mem_nhds hp.2)
      have hfst_p : ContMDiffAt (𝓘(ℝ, ℝ × Euc4)) 𝓘(ℝ, ℝ) ∞ Prod.fst p := contDiffAt_fst.contMDiffAt
      have hsnd_p : ContMDiffAt (𝓘(ℝ, ℝ × Euc4)) (𝓘(ℝ, Euc4)) ∞ Prod.snd p := contDiffAt_snd.contMDiffAt
      have hmap_at : ContMDiffAt (𝓘(ℝ, ℝ × Euc4)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc4))) ∞
          (fun z : ℝ × Euc4 => (z.1, e.symm z.2)) p :=
        hfst_p.prodMk (hes_at.comp p hsnd_p)
      have hw_cd : ContDiffAt ℝ ∞ (fun z : ℝ × Euc4 => w_q q (z.1, e.symm z.2)) p :=
        contMDiffAt_iff_contDiffAt.mp ((hwq_sm q (p.1, x)).comp p hmap_at)
      have hV_cd : ContDiffAt ℝ ∞ (fun z : ℝ × Euc4 => Vloc_pt (p_q q) (z.1, e.symm z.2)) p :=
        contMDiffAt_iff_contDiffAt.mp ((hVloc_sm (p_q q) |>.contMDiffAt ((hW_open (p_q q)).mem_nhds hW)).comp p hmap_at)
      have htr_at : ContDiffAt ℝ ∞ (e ∘ eq.symm) (eq x) := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ eq.symm) (eq x) :=
          ((contMDiffOn_of_mem_maximalAtlas he_ma_e).contMDiffAt
            (e.open_source.mem_nhds (by rw [eq.left_inv (hW_in (p_q q) _ hW).2]; exact e.map_target hp.2))).comp
            (eq x) ((contMDiffOn_symm_of_mem_maximalAtlas (he_ma (p_q q))).contMDiffAt
              (eq.open_target.mem_nhds (eq.map_source (hW_in (p_q q) _ hW).2)))
        exact contMDiffAt_iff_contDiffAt.mp h1
      have hfd_cd : ContDiffAt ℝ ∞ (fun u : Euc4 => fderiv ℝ (e ∘ eq.symm) u) (eq x) :=
        htr_at.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
      have heq_x_cd : ContDiffAt ℝ ∞ (fun z : ℝ × Euc4 => eq (e.symm z.2)) p :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (he_ma (p_q q))).contMDiffAt
            (eq.open_source.mem_nhds (hW_in (p_q q) _ hW).2)).comp p (hes_at.comp p hsnd_p))
      have hclm_cd : ContDiffAt ℝ ∞ (fun z : ℝ × Euc4 =>
          fderiv ℝ (e ∘ eq.symm) (eq (e.symm z.2)) (Vloc_pt (p_q q) (z.1, e.symm z.2))) p :=
        (hfd_cd.comp p heq_x_cd).clm_apply hV_cd
      exact (hw_cd.smul hclm_cd).congr_of_eventuallyEq hev
    · have hopen : IsOpen ((Set.univ ×ˢ e.target) ∩
          (fun z : ℝ × Euc4 => (z.1, e.symm z.2)) ⁻¹' (tsupport (b_q q))ᶜ) :=
        (continuousOn_fst.prodMk (e.continuousOn_symm.comp continuousOn_snd fun _ hz => (by exact hz.2))).isOpen_inter_preimage
          (isOpen_univ.prod e.open_target) (isClosed_tsupport _).isOpen_compl
      have hev : (fun z : ℝ × Euc4 => chartVec e (term_raw q z.1) z.2) =ᶠ[𝓝 p] fun _ => (0 : Euc4) :=
        Filter.eventually_of_mem (hopen.mem_nhds ⟨hp, hts⟩) fun z hz => by
          dsimp only [chartVec]; rw [hterm_zero_out q z.1 (e.symm z.2) hz.2, map_zero, map_zero]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hV_chart_sm : ∀ (e : OpenPartialHomeomorph M4 Euc4),
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 →
      ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => chartVec e (V_raw p.1) p.2) (Set.univ ×ˢ e.target) := by
    intro e he_ma_e
    have hsum_eq : (fun p : ℝ × Euc4 => chartVec e (V_raw p.1) p.2) =
        fun p => ∑ q ∈ Q_fin, chartVec e (term_raw q p.1) p.2 := funext fun p => by
      dsimp only [chartVec, V_raw]; rw [map_sum, map_sum]
    rw [hsum_eq]
    exact ContDiffOn.sum fun q _ => hterm_chart_sm q e he_ma_e
  let V : ℝ → SmoothVectorField 4 M4 := fun t =>
    ⟨V_raw t, fun e he_ma_e =>
      (hV_chart_sm e he_ma_e).comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy => ⟨Set.mem_univ t, hy⟩⟩
  refine ⟨K_V, V, hKV_cpt, hKV_UZ, hV_chart_sm, ?_, ?_, ?_⟩
  · intro t x ht
    change ∑ q ∈ Q_fin, term_raw q t x = 0
    refine Finset.sum_eq_zero fun q _ => ?_
    dsimp only [term_raw]; split_ifs with hx
    · have hw0 : w_q q (t, x) = 0 := by dsimp only [w_q]; rw [hχt_zero t ht, zero_mul]
      rw [hw0, zero_smul, cast_tangent_zero]
    · rfl
  · intro t x hx
    change ∑ q ∈ Q_fin, term_raw q t x = 0
    refine Finset.sum_eq_zero fun q hq => ?_
    apply hterm_zero_out q t x
    intro hts
    have hKW : x ∈ KW_pt (p_q q) := (hW_in (p_q q) (t, x) (hb_sub q hts)).1
    exact hx (Set.mem_iUnion₂.mpr ⟨q, hq, hKW⟩)
  · intro t θ e he_ma_e hsrc
    have hcomp_sm : ContDiffAt ℝ ∞ (fun s => e (H s θ)) t := by
      have h1 : ContMDiffAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ (fun s => e (H s θ)) t :=
        ((contMDiffOn_of_mem_maximalAtlas he_ma_e).contMDiffAt (e.open_source.mem_nhds hsrc)).comp t
          (hH_sm.comp (contMDiff_id.prodMk contMDiff_const) t)
      exact contMDiffAt_iff_contDiffAt.mp h1
    have hhd : HasDerivAt (fun s => e (H s θ)) (deriv (fun s => e (H s θ)) t) t :=
      (hcomp_sm.differentiableAt (by simp)).hasDerivAt
    -- Show `chartVec e (V t).toFun (e (H t θ)) = deriv (fun s => e (H s θ)) t`!
    suffices hEq : chartVec e (V t).toFun (e (H t θ)) = deriv (fun s => e (H s θ)) t by
      rwa [hEq]
    by_cases ht_lo : t < 1 / 8
    · have hconst : (fun s => e (H s θ)) =ᶠ[𝓝 t] fun _ => e (H 0 θ) :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds ht_lo) fun s hs => by
          dsimp only; rw [hH_const0 s (Set.mem_Iio.mp hs).le θ]
      rw [hconst.deriv_eq, deriv_const]
      by_cases ht16 : t ≤ 1 / 16
      · dsimp only [chartVec, V]; rw [e.left_inv hsrc]
        have hV0 : V_raw t (H t θ) = 0 := Finset.sum_eq_zero fun q _ => by
          dsimp only [term_raw]; split_ifs with hxW
          · have hw0 : w_q q (t, H t θ) = 0 := by
              dsimp only [w_q]; rw [hχt_zero t (fun h => by linarith [h.1]), zero_mul]
            rw [hw0, zero_smul, cast_tangent_zero]
          · rfl
        rw [hV0, map_zero, map_zero]
      · have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        dsimp only [chartVec, V]; rw [e.left_inv hsrc]
        have hV0 : V_raw t (H t θ) = 0 := Finset.sum_eq_zero fun q _ => by
          dsimp only [term_raw]; split_ifs with hxW
          · have hvl0 : Vloc_pt (p_q q) (t, H t θ) = 0 := by
              rw [hVloc_eq (p_q q) t θ ht01 hxW]
              have hc : (fun s => (e_pt (p_q q)) (H s θ)) =ᶠ[𝓝 t] fun _ => (e_pt (p_q q)) (H 0 θ) :=
                Filter.eventually_of_mem (isOpen_Iio.mem_nhds ht_lo) fun s hs => by
                  dsimp only; rw [hH_const0 s (Set.mem_Iio.mp hs).le θ]
              rw [hc.deriv_eq, deriv_const]
            rw [hvl0]
            have hm0 : (mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) (e_pt (p_q q)).symm ((e_pt (p_q q)) (H t θ))) (0 : Euc4) = 0 :=
              map_zero _
            rw [hm0, smul_zero, cast_tangent_zero]
          · rfl
        rw [hV0, map_zero, map_zero]
    · by_cases ht_hi : 7 / 8 < t
      · have hconst : (fun s => e (H s θ)) =ᶠ[𝓝 t] fun _ => e (H 1 θ) :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht_hi) fun s hs => by
            dsimp only; rw [hH_const1 s (Set.mem_Ioi.mp hs).le θ]
        rw [hconst.deriv_eq, deriv_const]
        by_cases ht15 : 15 / 16 ≤ t
        · dsimp only [chartVec, V]; rw [e.left_inv hsrc]
          have hV0 : V_raw t (H t θ) = 0 := Finset.sum_eq_zero fun q _ => by
            dsimp only [term_raw]; split_ifs with hxW
            · have hw0 : w_q q (t, H t θ) = 0 := by
                dsimp only [w_q]; rw [hχt_zero t (fun h => by linarith [h.2]), zero_mul]
              rw [hw0, zero_smul, cast_tangent_zero]
            · rfl
          rw [hV0, map_zero, map_zero]
        · have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          dsimp only [chartVec, V]; rw [e.left_inv hsrc]
          have hV0 : V_raw t (H t θ) = 0 := Finset.sum_eq_zero fun q _ => by
            dsimp only [term_raw]; split_ifs with hxW
            · have hvl0 : Vloc_pt (p_q q) (t, H t θ) = 0 := by
                rw [hVloc_eq (p_q q) t θ ht01 hxW]
                have hc : (fun s => (e_pt (p_q q)) (H s θ)) =ᶠ[𝓝 t] fun _ => (e_pt (p_q q)) (H 1 θ) :=
                  Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht_hi) fun s hs => by
                    dsimp only; rw [hH_const1 s (Set.mem_Ioi.mp hs).le θ]
                rw [hc.deriv_eq, deriv_const]
              rw [hvl0]
              have hm0 : (mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) (e_pt (p_q q)).symm ((e_pt (p_q q)) (H t θ))) (0 : Euc4) = 0 :=
                map_zero _
              rw [hm0, smul_zero, cast_tangent_zero]
            · rfl
          rw [hV0, map_zero, map_zero]
      · -- Main regime: `t ∈ [1/8, 7/8] ⊆ [0, 1]`, so `(t, H t θ) ∈ Γ`, `χ_t t = 1`, `ψ_Γ = 1`, `∑ w_q = 1`!
        have ht_mid : t ∈ Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ) := ⟨not_lt.mp ht_lo, not_lt.mp ht_hi⟩
        have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht_mid.1], by linarith [ht_mid.2]⟩
        have hmem_Γ : (t, H t θ) ∈ Γ := hH_mem_Γ t ht01 θ
        have hB_ge : m_Γ ≤ B_sum (t, H t θ) := hmΓ_le _ hmem_Γ
        have hB_pos : 0 < B_sum (t, H t θ) := lt_of_lt_of_le hmΓ_pos hB_ge
        have hψ1 : ψ_Γ (t, H t θ) = 1 := by
          dsimp only [ψ_Γ]
          have hge1 : 1 ≤ 2 * B_sum (t, H t θ) / m_Γ - 1 / 2 := by
            have h1 : 1 ≤ B_sum (t, H t θ) / m_Γ := (one_le_div hmΓ_pos).mpr hB_ge
            have h2 : 2 * B_sum (t, H t θ) / m_Γ = 2 * (B_sum (t, H t θ) / m_Γ) := mul_div_assoc 2 _ _
            linarith
          exact Real.smoothTransition.one_of_one_le hge1
        have hw_val : ∀ q, w_q q (t, H t θ) = b_q q (t, H t θ) / B_sum (t, H t θ) := fun q => by
          dsimp only [w_q]
          have hnotle : ¬ B_sum (t, H t θ) ≤ m_Γ / 8 := by linarith
          rw [hχt_one t ht_mid, one_mul]; simp only [hnotle, ↓reduceIte, hψ1, one_mul]
        have hsum_w : ∑ q ∈ Q_fin, w_q q (t, H t θ) = 1 := by
          simp_rw [hw_val, ← Finset.sum_div]
          exact div_self hB_pos.ne'
        -- For every `q ∈ Q_fin`, `chartVec e (term_raw q t) (e (H t θ)) = w_q q (t, H t θ) • deriv (e ∘ H · θ) t`!
        have hterm_eq : ∀ q ∈ Q_fin,
            chartVec e (term_raw q t) (e (H t θ)) = w_q q (t, H t θ) • deriv (fun s => e (H s θ)) t := by
          intro q _
          by_cases hts : (t, H t θ) ∈ tsupport (b_q q)
          · have hxW : (t, H t θ) ∈ W_pt (p_q q) := hb_sub q hts
            let eq := e_pt (p_q q)
            have hq_src : H t θ ∈ eq.source := (hW_in (p_q q) _ hxW).2
            have hleft : eq.symm (eq (H t θ)) = H t θ := eq.left_inv hq_src
            dsimp only [chartVec, term_raw]
            rw [e.left_inv hsrc]
            simp only [hxW, ↓reduceDIte]
            rw [chartVec_cast_tangent e (eq.left_inv hq_src), map_smul, map_smul]
            congr 1
            rw [hVloc_eq (p_q q) t θ ht01 hxW]
            -- Chain rule: `mfderiv e (H t θ) (mfderiv eq.symm (eq (H t θ)) (deriv (eq ∘ H · θ) t)) = deriv (e ∘ H · θ) t`!
            have he_d : MDifferentiableAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) e (eq.symm (eq (H t θ))) := by
              rw [hleft]; exact ((contMDiffOn_of_mem_maximalAtlas he_ma_e).contMDiffAt (e.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
            have heqs_d : MDifferentiableAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) eq.symm (eq (H t θ)) :=
              ((contMDiffOn_symm_of_mem_maximalAtlas (he_ma (p_q q))).contMDiffAt
                (eq.open_target.mem_nhds (eq.map_source hq_src))).mdifferentiableAt (by simp)
            have hcomp := mfderiv_comp (eq (H t θ)) he_d heqs_d
            have htr_d : DifferentiableAt ℝ (e ∘ eq.symm) (eq (H t θ)) :=
              (he_d.comp (eq (H t θ)) heqs_d).differentiableAt
            have hmf : mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) (e ∘ eq.symm) (eq (H t θ)) =
                fderiv ℝ (e ∘ eq.symm) (eq (H t θ)) :=
              mfderiv_euc4_eq_fderiv (e ∘ eq.symm) (eq (H t θ)) htr_d
            have h1 : (tangentSpaceCastModel (𝓘(ℝ, Euc4)) (e (eq.symm (eq (H t θ)))))
                (mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) e (eq.symm (eq (H t θ)))
                  (mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) eq.symm (eq (H t θ)) (deriv (fun s => eq (H s θ)) t))) =
                fderiv ℝ (e ∘ eq.symm) (eq (H t θ)) (deriv (fun s => eq (H s θ)) t) :=
              congrArg (fun L => L (deriv (fun s => eq (H s θ)) t)) (hcomp.symm.trans hmf)
            dsimp only [eq] at h1
            exact h1.trans (by
              have hq_cd : ContDiffAt ℝ ∞ (fun s => (e_pt (p_q q)) (H s θ)) t := by
                have hcd : ContMDiffAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ (fun s => (e_pt (p_q q)) (H s θ)) t :=
                  ((contMDiffOn_of_mem_maximalAtlas (he_ma (p_q q))).contMDiffAt (eq.open_source.mem_nhds hq_src)).comp t
                    (hH_sm.comp (contMDiff_id.prodMk contMDiff_const) t)
                exact contMDiffAt_iff_contDiffAt.mp hcd
              have hchain := htr_d.hasFDerivAt.comp_hasDerivAt t (hq_cd.differentiableAt (by simp)).hasDerivAt
              have hev_c : (e ∘ (e_pt (p_q q)).symm) ∘ (fun s => (e_pt (p_q q)) (H s θ)) =ᶠ[𝓝 t] fun s => e (H s θ) := by
                filter_upwards [(hH_sm.comp (contMDiff_id.prodMk contMDiff_const)).continuous.continuousAt.preimage_mem_nhds
                  (eq.open_source.mem_nhds hq_src)] with s hs
                change H s θ ∈ (e_pt (p_q q)).source at hs
                change e ((e_pt (p_q q)).symm ((e_pt (p_q q)) (H s θ))) = e (H s θ)
                rw [(e_pt (p_q q)).left_inv hs]
              exact (hchain.congr_of_eventuallyEq hev_c.symm).deriv.symm)
          · have hb0 : b_q q (t, H t θ) = 0 := image_eq_zero_of_notMem_tsupport hts
            have hw0 : w_q q (t, H t θ) = 0 := by rw [hw_val, hb0, zero_div]
            rw [hw0, zero_smul]
            dsimp only [chartVec]; rw [e.left_inv hsrc, hterm_zero_out q t (H t θ) hts, map_zero, map_zero]
        have hsum_cv : chartVec e (V t).toFun (e (H t θ)) =
            ∑ q ∈ Q_fin, chartVec e (term_raw q t) (e (H t θ)) := by
          dsimp only [chartVec, V, V_raw]; rw [map_sum, map_sum]
        rw [hsum_cv]
        calc ∑ q ∈ Q_fin, chartVec e (term_raw q t) (e (H t θ))
            = ∑ q ∈ Q_fin, w_q q (t, H t θ) • deriv (fun s => e (H s θ)) t := Finset.sum_congr rfl hterm_eq
          _ = (∑ q ∈ Q_fin, w_q q (t, H t θ)) • deriv (fun s => e (H s θ)) t := (Finset.sum_smul).symm
          _ = deriv (fun s => e (H s θ)) t := by rw [hsum_w, one_smul]

end Part1IsotopyExtension4D

end Poincare4DModern.Outer
