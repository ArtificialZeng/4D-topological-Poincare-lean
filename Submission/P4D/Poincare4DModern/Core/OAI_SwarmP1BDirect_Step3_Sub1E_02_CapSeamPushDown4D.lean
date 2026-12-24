import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_01_ChainAndGenPos4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_PushDownTower4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Sub1E Part 2: Outlet-Disk Crossing Push-Down to Stage 3
(`OAI_SwarmP1BDirect_Step3_Sub1E_02_CapSeamPushDown4D`)

Pushes transverse simple crossings between a generic `SmoothCap4D` `C` and an external
`SwarmLevel4OutletDisk` `G` (attached at an untwisted `.second` outlet `o₆` of a Stage-6
`.partiallyCapped` surface `r₆` inside a 6-level OAI tower `T6`) off `range G.core` onto
`r₆.surface` and recursively down `dec.h₂ i₁ i₂` onto `(dec.r₃ i₁ i₂).surface`, using:
- `p1bStep3_exists_parabola_arc_in_ball` (quadratic embedded arc in `ball 0 R` avoiding any finite set),
- `p1bStep3_seamChart_near_I_outletDisk` (90°-rotated untwisted seam chart at `z_seam = I` for `G`),
- `p1bStep2_slide_cap_along_arc_in_flatChart` (`Step2_FramedSurfaceSlide4D`),
- `p1bStep2_flat_seam_pushOff_model` (`Step2_PushDownModel4D`),
- `p1bStep2_seamChart_parentParam_to_torus` (`Step2_PushDownSeamChart4D`),
- `p1bStep2_pushDown_tower_to_root` (`Step2_PushDownTower4D`, Claude-gated L94).

Preserves `P1BStep2GenericCap`, exact `discSelfInterSignSum`, exact `𝓝ˢ attachingCircle` collar germ,
`Ω_roomᶜ`, `Z_prot`, and an open neighborhood of any protected finite set `X_forbid`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section ParabolaArc

private lemma euc2_sq_norm_eq (v : Euc2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- **Elementary Smooth Embedded Arc in `ball (0 : Euc2) R` Avoiding Any Finite Set**:
Uses a quadratic parabola `γ t = (1 - t) • u₀ + t • u₁ + (c * t * (1 - t)) • v_perp`. -/
theorem p1bStep3_exists_parabola_arc_in_ball {R : ℝ} {u₀ u₁ : Euc2}
    (hu₀ : u₀ ∈ ball (0 : Euc2) R) (hu₁ : u₁ ∈ ball (0 : Euc2) R) (hne : u₀ ≠ u₁)
    {F : Set Euc2} (hF : F.Finite) (hu₀F : u₀ ∉ F) (hu₁F : u₁ ∉ F) :
    ∃ γ : ℝ → Euc2,
      ContDiff ℝ ∞ γ ∧
      Injective γ ∧
      (∀ t : ℝ, deriv γ t ≠ 0) ∧
      γ 0 = u₀ ∧
      γ 1 = u₁ ∧
      γ '' Icc (0 : ℝ) 1 ⊆ ball (0 : Euc2) R ∧
      Disjoint (γ '' Icc (0 : ℝ) 1) F := by
  let d : Euc2 := u₁ - u₀
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne.symm
  have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
  let vp : Euc2 := WithLp.toLp 2 ![-(d 1), d 0]
  have hdot_d_vp : d 0 * vp 0 + d 1 * vp 1 = 0 := by simp [vp]; ring
  have hvp_sq : vp 0 ^ 2 + vp 1 ^ 2 = ‖d‖ ^ 2 := by
    rw [euc2_sq_norm_eq d]; simp [vp]; ring
  have hvp_norm : ‖vp‖ = ‖d‖ := by
    have h1 : ‖vp‖ ^ 2 = ‖d‖ ^ 2 := (euc2_sq_norm_eq vp).trans hvp_sq
    nlinarith [norm_nonneg vp, norm_nonneg d]
  have hd_norm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  have hm_lt : max ‖u₀‖ ‖u₁‖ < R := max_lt (mem_ball_zero_iff.mp hu₀) (mem_ball_zero_iff.mp hu₁)
  let c_max : ℝ := (R - max ‖u₀‖ ‖u₁‖) / ‖d‖
  have hcmax_pos : 0 < c_max := div_pos (by linarith) hd_norm_pos
  let badC : Euc2 → ℝ := fun x =>
    let t := ((x 0 - u₀ 0) * d 0 + (x 1 - u₀ 1) * d 1) / (‖d‖ ^ 2)
    ((x 0 - u₀ 0) * vp 0 + (x 1 - u₀ 1) * vp 1) / (t * (1 - t) * ‖d‖ ^ 2)
  have hinf : (Ioo (0 : ℝ) c_max \ badC '' F).Infinite :=
    (Ioo_infinite hcmax_pos).sdiff (hF.image badC)
  obtain ⟨c, hc_mem, hc_nbad⟩ := hinf.nonempty
  let γ : ℝ → Euc2 := fun t => (1 - t) • u₀ + t • u₁ + (c * t * (1 - t)) • vp
  have hγ_cd : ContDiff ℝ ∞ γ :=
    (((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)).add
      (((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)).smul contDiff_const)
  have hproj_d : ∀ t : ℝ, (γ t 0 - u₀ 0) * d 0 + (γ t 1 - u₀ 1) * d 1 = t * ‖d‖ ^ 2 := fun t => by
    have h0 : γ t 0 - u₀ 0 = t * d 0 + c * t * (1 - t) * vp 0 := by
      simp [γ, d]; ring
    have h1 : γ t 1 - u₀ 1 = t * d 1 + c * t * (1 - t) * vp 1 := by
      simp [γ, d]; ring
    rw [h0, h1, euc2_sq_norm_eq d]
    linear_combination (c * t * (1 - t)) * hdot_d_vp
  have hproj_vp : ∀ t : ℝ,
      (γ t 0 - u₀ 0) * vp 0 + (γ t 1 - u₀ 1) * vp 1 = c * t * (1 - t) * ‖d‖ ^ 2 := fun t => by
    have h0 : γ t 0 - u₀ 0 = t * d 0 + c * t * (1 - t) * vp 0 := by
      simp [γ, d]; ring
    have h1 : γ t 1 - u₀ 1 = t * d 1 + c * t * (1 - t) * vp 1 := by
      simp [γ, d]; ring
    rw [h0, h1]
    linear_combination t * hdot_d_vp + (c * t * (1 - t)) * hvp_sq
  have hγ_inj : Injective γ := fun t₁ t₂ hEq => by
    have h1 := hproj_d t₁; rw [hEq, hproj_d t₂] at h1
    exact mul_right_cancel₀ hd_pos.ne' h1.symm
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (d + (c * (1 - 2 * t)) • vp) t := fun t => by
    have hb : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1 : ℝ) t := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id t).neg.const_add (1 : ℝ)
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) • u₀) ((-1 : ℝ) • u₀) t :=
      hb.smul_const u₀
    have h2 : HasDerivAt (fun s : ℝ => s • u₁) ((1 : ℝ) • u₁) t :=
      (hasDerivAt_id t).smul_const u₁
    have h3s : HasDerivAt (fun s : ℝ => c * s * (1 - s)) (c * (1 - 2 * t)) t := by
      have ha : HasDerivAt (fun s : ℝ => c * s) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      convert ha.mul hb using 1; ring
    have h3 := h3s.smul_const vp
    convert (h1.add h2).add h3 using 1
    ext i; simp [d]; ring
  have hγ_imm : ∀ t : ℝ, deriv γ t ≠ 0 := fun t h0 => by
    rw [(hγ_deriv t).deriv] at h0
    have hdot0 : (d + (c * (1 - 2 * t)) • vp) 0 * d 0 +
        (d + (c * (1 - 2 * t)) • vp) 1 * d 1 = 0 := by rw [h0]; simp
    have hdot1 : (d + (c * (1 - 2 * t)) • vp) 0 * d 0 +
        (d + (c * (1 - 2 * t)) • vp) 1 * d 1 = ‖d‖ ^ 2 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euc2_sq_norm_eq d]
      linear_combination (c * (1 - 2 * t)) * hdot_d_vp
    linarith
  refine ⟨γ, hγ_cd, hγ_inj, hγ_imm, by simp [γ], by simp [γ], ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    rw [mem_ball_zero_iff]
    have hlin : ‖(1 - t) • u₀ + t • u₁‖ ≤ max ‖u₀‖ ‖u₁‖ := by
      calc ‖(1 - t) • u₀ + t • u₁‖
          ≤ ‖(1 - t) • u₀‖ + ‖t • u₁‖ := norm_add_le _ _
        _ = (1 - t) * ‖u₀‖ + t * ‖u₁‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
              Real.norm_of_nonneg ht.1]
        _ ≤ (1 - t) * max ‖u₀‖ ‖u₁‖ + t * max ‖u₀‖ ‖u₁‖ := by
            nlinarith [ht.1, ht.2, le_max_left ‖u₀‖ ‖u₁‖, le_max_right ‖u₀‖ ‖u₁‖]
        _ = max ‖u₀‖ ‖u₁‖ := by ring
    have htprod : 0 ≤ t * (1 - t) ∧ t * (1 - t) ≤ 1 :=
      ⟨mul_nonneg ht.1 (by linarith [ht.2]), by nlinarith [ht.1, ht.2]⟩
    have hquad : ‖(c * t * (1 - t)) • vp‖ < R - max ‖u₀‖ ‖u₁‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by nlinarith [hc_mem.1, htprod.1]), hvp_norm]
      have hcd : c * ‖d‖ < R - max ‖u₀‖ ‖u₁‖ := by
        have := hc_mem.2; dsimp [c_max] at this; rwa [lt_div_iff₀ hd_norm_pos] at this
      calc c * t * (1 - t) * ‖d‖ = (t * (1 - t)) * (c * ‖d‖) := by ring
        _ ≤ 1 * (c * ‖d‖) := mul_le_mul_of_nonneg_right htprod.2 (mul_nonneg hc_mem.1.le hd_norm_pos.le)
        _ < R - max ‖u₀‖ ‖u₁‖ := by linarith
    calc ‖γ t‖ ≤ ‖(1 - t) • u₀ + t • u₁‖ + ‖(c * t * (1 - t)) • vp‖ := norm_add_le _ _
      _ < max ‖u₀‖ ‖u₁‖ + (R - max ‖u₀‖ ‖u₁‖) := add_lt_add_of_le_of_lt hlin hquad
      _ = R := by ring
  · rw [Set.disjoint_left]; rintro x ⟨t, _, rfl⟩ hxF
    have ht0 : t ≠ 0 := fun h => hu₀F (by simpa [γ, h] using hxF)
    have ht1 : t ≠ 1 := fun h => hu₁F (by simpa [γ, h] using hxF)
    have hteq : ((γ t 0 - u₀ 0) * d 0 + (γ t 1 - u₀ 1) * d 1) / (‖d‖ ^ 2) = t := by
      rw [hproj_d t, mul_div_cancel_right₀ _ hd_pos.ne']
    have hceq : badC (γ t) = c := by
      dsimp only [badC]; rw [hteq, hproj_vp t]
      have hden : t * (1 - t) * ‖d‖ ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero ht0 (sub_ne_zero.mpr ht1.symm)) hd_pos.ne'
      field_simp [hden]
    exact hc_nbad ⟨γ t, hxF, hceq⟩

end ParabolaArc

section OutletDiskSeamPush

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
set_option maxHeartbeats 1200000 in
/-- **Untwisted Seam Chart at `z_seam = I` for an External `SwarmLevel4OutletDisk`**:
For `parent : FramedSurface`, untwisted outlet `o` (`parent.outletRotation o = 1`), and
`G : SwarmLevel4OutletDisk orient K_obs (parent.outgoingBoundary o) Φ_emb D_o U_mod`, builds
`(W_s, p1bStep2_seamChartMap parent Φ_emb o, inv_s, δ_s)` characterizing BOTH `Φ_emb '' parent.image`
AND `range G.disc.disc.core` in a ball around `![1, 0, 0, 0]`, with exact slice agreement
`F_s z = G.disc.disc.extMap ![-z 1, z 0, z 2, z 3]`! -/
theorem p1bStep3_seamChart_near_I_outletDisk
    {orient : SmoothOrientation4D M} {K_obs : Set M}
    (parent : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hPar_sub : parent.image ⊆ W_amb)
    (o : parent.Outlet) (hrot : parent.outletRotation o = 1)
    {D_o : ambientSelfMap} {U_mod : Set complexTwoSpace}
    (G : SwarmLevel4OutletDisk orient K_obs (parent.outgoingBoundary o) Φ_emb D_o U_mod) :
    let F_s := p1bStep2_seamChartMap parent Φ_emb o
    ∃ (W_s : Set Euc4) (inv_s : M → Euc4) (δ_s : ℝ),
      0 < δ_s ∧ δ_s < 1 / 4 ∧ IsOpen W_s ∧ IsOpen (F_s '' W_s) ∧
      closedBall (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]) δ_s ⊆ W_s ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_s W_s ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_s (F_s '' W_s) ∧
      (∀ z ∈ W_s, inv_s (F_s z) = z) ∧
      (∀ y ∈ F_s '' W_s, F_s (inv_s y) = y) ∧
      F_s (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]) =
        Φ_emb (parent.parametrization (parent.sites.generatingCircle o.1.1 o.2 p1bStep2_unitI)) ∧
      (∀ z ∈ W_s, F_s z ∈ Φ_emb '' parent.image ↔ z 0 ^ 2 + z 1 ^ 2 = 1 ∧ z 3 = 0) ∧
      (∀ z ∈ W_s, F_s z ∈ range G.disc.disc.core ↔ z 0 ^ 2 + z 1 ^ 2 ≤ 1 ∧ z 2 = 0 ∧ z 3 = 0) ∧
      (∀ z ∈ W_s, F_s z = G.disc.disc.extMap (WithLp.toLp 2 ![-z 1, z 0, z 2, z 3])) := by
  intro F_s
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let p := o.1.1; have hp : p ∈ parent.sites.sites := o.1.2; let r := o.2
  let ψ := p1bStep2_seamMapOAI parent o
  let rotI : complexTwoSpace ≃L[ℝ] complexTwoSpace :=
    ContinuousLinearEquiv.ofBijective
      (ContinuousLinearMap.prodMap ((ContinuousLinearMap.mul ℝ ℂ) Complex.I) (ContinuousLinearMap.id ℝ ℂ))
      (LinearMap.ker_eq_bot.mpr fun a b h =>
        Prod.ext (mul_left_cancel₀ Complex.I_ne_zero (by simpa using congrArg Prod.fst h))
          (by simpa using congrArg Prod.snd h))
      (LinearMap.range_eq_top.mpr fun y => ⟨(-Complex.I * y.1, y.2), Prod.ext (by
        change Complex.I * (-Complex.I * y.1) = y.1; ring_nf; simp) rfl⟩)
  have hrotI_10 : rotI (1, 0) = circleInPlane p1bStep2_unitI :=
    Prod.ext (by simp [rotI, p1bStep2_unitI, circleInPlane]) rfl
  have hcoord_10 : r.outletCoordinates (rotI (1, 0)) = (r.coordinateCircle p1bStep2_unitI, 0) := by
    rw [hrotI_10]; exact r.outletCoordinates_coordinateCircle p1bStep2_unitI
  have hloc_ψ : LocalDiffeoAt ψ ((1 : ℂ), (0 : ℂ)) := by
    have h1 : LocalDiffeoAt (rotI : complexTwoSpace → complexTwoSpace) (1, 0) := LocalDiffeoAt.lin rotI _
    have h2 : LocalDiffeoAt r.outletCoordinates (rotI (1, 0)) :=
      hrotI_10 ▸ r.localDiffeoAt_outletCoordinates p1bStep2_unitI
    have h3 : LocalDiffeoAt (Prod.map (parent.sites.torusInclusion p) id) (r.outletCoordinates (rotI (1, 0))) := by
      rw [hcoord_10]
      exact LocalDiffeoAt.prodMap ((parent.sites.diffeoOn_torusInclusion hp).localDiffeoAt _
        (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes r p1bStep2_unitI))))
        (InverseGerms.identity _).localDiffeoAt
    have h4 : LocalDiffeoAt parent.chart
        (Prod.map (parent.sites.torusInclusion p) id (r.outletCoordinates (rotI (1, 0)))) := by
      rw [hcoord_10]
      exact parent.diffeoOn.localDiffeoAt _
        ⟨(parent.sites.axisCircles_subset_interior (parent.sites.generatingCircle_axisCircles hp r p1bStep2_unitI)).1, rfl⟩
    exact ((h1.join h2).join h3).join h4
  obtain ⟨U₀, hU₀_open, h10_U₀, hU₀_diffeo⟩ :=
    (⟨fun _ hx => (mem_singleton_iff.mp hx).symm ▸ hloc_ψ, injOn_singleton _ _⟩ :
      DiffeoOn ψ {((1 : ℂ), (0 : ℂ))}).extends_to_open isCompact_singleton
  have h10_mem : ((1 : ℂ), (0 : ℂ)) ∈ U₀ := h10_U₀ rfl
  obtain ⟨O_p, hOp_open, hZp_Op, hOp_diffeo, hOp_W⟩ :=
    p1bStep2_framedSurface_openTubular parent hW_open hPar_sub
  let mapP : complexTwoSpace → parent.sites.ambientSurface × ℂ := fun ξ =>
    (parent.sites.torusInclusion p (r.outletCoordinates (Complex.I * ξ.1, ξ.2)).1,
      (r.outletCoordinates (Complex.I * ξ.1, ξ.2)).2)
  have hmapP_10 : mapP (1, 0) = (parent.sites.generatingCircle p r p1bStep2_unitI, 0) := by
    change Prod.map (parent.sites.torusInclusion p) id (r.outletCoordinates (rotI (1, 0))) = _
    rw [hcoord_10]; rfl
  have hO_tor_open : IsOpen ((diskInTorus '' closedDisk 1)ᶜ : Set twoTorus) :=
    ((isCompact_closedDisk (1 : ℝ)).image continuous_diskInTorus).isClosed.isOpen_compl
  have hO_tor_sub_pt : ((diskInTorus '' closedDisk 1)ᶜ : Set twoTorus) ⊆ puncturedTorus := fun t ht => by
    rw [← puncturedTorus_square]
    obtain ⟨w, hw_sq, rfl⟩ : ∃ w ∈ square, torusParam w = t := by
      obtain ⟨s, hs, hcs⟩ := circleParam_Ico 0 t.1
      obtain ⟨u, hu, hcu⟩ := circleParam_Ico 0 t.2
      exact ⟨toComplex s u, ⟨⟨by simpa using hs.1, by simp only [toComplex_re]; linarith [hs.2]⟩,
        ⟨by simpa using hu.1, by simp only [toComplex_im]; linarith [hu.2]⟩⟩, Prod.ext hcs hcu⟩
    refine ⟨w, ⟨hw_sq, fun hopen => ht ?_⟩, rfl⟩
    obtain ⟨q, hq, hqw⟩ := hopen
    exact ⟨q, closedDisk_mem.mpr (mem_ball_zero_iff.mp hq).le, congrArg torusParam hqw⟩
  have hcoord_in_Otor : (r.outletCoordinates (Complex.I * 1, 0)).1 ∈ (diskInTorus '' closedDisk 1)ᶜ := by
    have h1 : (r.outletCoordinates (Complex.I * 1, 0)).1 = r.coordinateCircle p1bStep2_unitI := by
      change (r.outletCoordinates (rotI (1, 0))).1 = _; rw [hcoord_10]
    rw [h1]; rintro ⟨q, hq, hEq⟩
    have hav := diskInTorus_avoids_axes ((closedDisk_mem.mp hq).trans (by norm_num))
    rcases coordinateCircle_axes r p1bStep2_unitI with h | h
    · exact hav.1 ((congrArg Prod.fst hEq).trans h)
    · exact hav.2 ((congrArg Prod.snd hEq).trans h)
  have hmapP_cont_at : ContinuousAt mapP (1, 0) := by
    have ha : LocalDiffeoAt (rotI : complexTwoSpace → complexTwoSpace) (1, 0) := LocalDiffeoAt.lin rotI _
    have hb : LocalDiffeoAt r.outletCoordinates (rotI (1, 0)) :=
      hrotI_10 ▸ r.localDiffeoAt_outletCoordinates p1bStep2_unitI
    have hc : LocalDiffeoAt (Prod.map (parent.sites.torusInclusion p) id) (r.outletCoordinates (rotI (1, 0))) := by
      rw [hcoord_10]
      exact LocalDiffeoAt.prodMap ((parent.sites.diffeoOn_torusInclusion hp).localDiffeoAt _
        (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes r p1bStep2_unitI))))
        (InverseGerms.identity _).localDiffeoAt
    exact ((ha.join hb).join hc).smoothAt.continuousAt
  have hcoord_cont_at :
      ContinuousAt (fun ξ : complexTwoSpace => (r.outletCoordinates (Complex.I * ξ.1, ξ.2)).1) (1, 0) :=
    continuous_fst.continuousAt.comp
      ((hrotI_10 ▸ r.localDiffeoAt_outletCoordinates p1bStep2_unitI).smoothAt.continuousAt.comp
        rotI.continuous.continuousAt)
  have hcol_ev : ∀ᶠ ξ in 𝓝 ((1 : ℂ), (0 : ℂ)),
      Φ_emb (ψ ξ) = G.disc.disc.extMap (complexTwoToEuc4CLE_A8 (rotI ξ)) := by
    have h1 := mem_nhdsSet_iff_forall.mp G.collar _ (circleInPlane_attachingCircle p1bStep2_unitI)
    have h2 : ∀ᶠ ξ in 𝓝 ((1 : ℂ), (0 : ℂ)),
        Φ_emb ((parent.outgoingBoundary o).chart (rotI ξ)) =
          G.disc.disc.extMap (complexTwoToEuc4CLE_A8 (rotI ξ)) :=
      rotI.continuous.continuousAt.eventually (hrotI_10.symm ▸ h1)
    filter_upwards [h2] with ξ hEq
    have hch : (parent.outgoingBoundary o).chart (rotI ξ) = ψ ξ := by
      change parent.chart (parent.sites.outletChart p r (parent.outletRotation o) (rotI ξ)) = _
      rw [hrot]
      dsimp only [ψ, p1bStep2_seamMapOAI, HandleSites.outletChart, Function.comp_apply, rotateNormal]
      congr 1
      have harg : ((rotI ξ).1,
          planeRotation ((1 : unitCircle → unitCircle) (radialDirection (rotI ξ).1)) (rotI ξ).2) =
          (Complex.I * ξ.1, ξ.2) :=
        Prod.ext rfl (by change ((1 : unitCircle).val : ℂ) * ξ.2 = ξ.2; simp)
      change (parent.sites.torusInclusion p (r.outletCoordinates _).1, (r.outletCoordinates _).2) = _
      rw [harg]
    rwa [hch] at hEq
  have hall_ev : ∀ᶠ ξ in 𝓝 ((1 : ℂ), (0 : ℂ)),
      ξ ∈ U₀ ∧ mapP ξ ∈ O_p ∧
      (r.outletCoordinates (Complex.I * ξ.1, ξ.2)).1 ∈ (diskInTorus '' closedDisk 1)ᶜ ∧
      Φ_emb (ψ ξ) = G.disc.disc.extMap (complexTwoToEuc4CLE_A8 (rotI ξ)) := by
    filter_upwards [hU₀_open.mem_nhds h10_mem,
      hmapP_cont_at.preimage_mem_nhds (hOp_open.mem_nhds (hmapP_10.symm ▸ hZp_Op
        ⟨(parent.sites.axisCircles_subset_interior (parent.sites.generatingCircle_axisCircles hp r p1bStep2_unitI)).1, rfl⟩)),
      hcoord_cont_at.preimage_mem_nhds (hO_tor_open.mem_nhds hcoord_in_Otor),
      hcol_ev] with ξ h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨U_c, hUc_sub, hUc_open, h10_Uc⟩ := _root_.mem_nhds_iff.mp hall_ev
  have hUc_diffeo : DiffeoOn ψ U_c := hU₀_diffeo.mono fun ξ hξ => (hUc_sub hξ).1
  have hUc_W : ψ '' U_c ⊆ W_amb := by
    rintro _ ⟨ξ, hξ, rfl⟩; exact hOp_W (mem_image_of_mem _ (hUc_sub hξ).2.1)
  let e10 : Euc2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have he10_c : complexToEuc2CLE_A8.symm e10 = (1 : ℂ) := by apply Complex.ext <;> rfl
  obtain ⟨W_s0, inv_s, r_n, hrn_pos, hWs0_o, hFWs0_o, hFs_cd, hinvs_cd, hleft, hright, hWs0_Uc, hBox⟩ :=
    p1bStep2_openDiffeo_of_OAI_diffeoOn hW_open hΦ_cd hΦ_inj hΦ_reg hUc_open hUc_diffeo hUc_W
      (isCompact_singleton (x := e10)) (fun u hu => by rw [mem_singleton_iff.mp hu, he10_c]; exact h10_Uc)
  let z10 : Euc4 := WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]
  have h10_Ws0 : z10 ∈ W_s0 := by
    have h := hBox e10 rfl 0 (by simpa using hrn_pos)
    convert h using 1; ext i; fin_cases i <;> rfl
  have hrot_euc : ∀ z : Euc4,
      complexTwoToEuc4CLE_A8 (rotI (complexTwoToEuc4CLE_A8.symm z)) =
        WithLp.toLp 2 ![-z 1, z 0, z 2, z 3] := fun z => by
    have hc := p1bStep2_c2e4_symm_coords z
    ext i; fin_cases i
    · change (Complex.I * (complexTwoToEuc4CLE_A8.symm z).1).re = -z 1
      rw [hc.1]; simp [toComplex]
    · change (Complex.I * (complexTwoToEuc4CLE_A8.symm z).1).im = z 0
      rw [hc.1]; simp [toComplex]
    · change (complexTwoToEuc4CLE_A8.symm z).2.re = z 2
      rw [hc.2]; simp [toComplex]
    · change (complexTwoToEuc4CLE_A8.symm z).2.im = z 3
      rw [hc.2]; simp [toComplex]
  have hFs_ext : ∀ z ∈ W_s0, F_s z = G.disc.disc.extMap (WithLp.toLp 2 ![-z 1, z 0, z 2, z 3]) :=
    fun z hz => ((hUc_sub (hWs0_Uc z hz)).2.2.2).trans (by rw [hrot_euc z])
  obtain ⟨δ₀, hδ₀_pos, hBδ₀⟩ := Metric.isOpen_iff.mp hWs0_o z10 h10_Ws0
  -- Exclude the compact far part of `G.core` (`‖u - (0,1)‖ ≥ δ₀`) using `G.dp_open`!
  let uI : ClosedD2 := ⟨WithLp.toLp 2 ![(0 : ℝ), 1], by
    rw [mem_closedBall_zero_iff]; rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]⟩
  have huI_norm : ‖(uI : Euc2)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [uI, Fin.sum_univ_two]
  have hFs_10_core : F_s z10 = G.disc.disc.core uI := by
    rw [hFs_ext z10 h10_Ws0]
    have harg : (WithLp.toLp 2 ![-z10 1, z10 0, z10 2, z10 3] : Euc4) =
        handleToEuc4 (uI, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      ext i; fin_cases i <;> simp [z10, uI, handleToEuc4, euc2ProdToEuc4]
    rw [harg, G.disc.disc.extMap_eq]; rfl
  let K_far : Set ClosedD2 := {u : ClosedD2 | δ₀ ≤ dist u.1 uI.1}
  have hKfar_cpt : IsCompact K_far :=
    (isClosed_le continuous_const ((continuous_subtype_val.dist continuous_const))).isCompact
  have hGfar_cl : IsClosed (G.disc.disc.core '' K_far) :=
    (hKfar_cpt.image G.disc.disc.core.continuous).isClosed
  have h10_nfar : F_s z10 ∉ G.disc.disc.core '' K_far := by
    rintro ⟨u, hu_far, huEq⟩
    have hne : u.1 ≠ uI.1 := fun h => by
      have : δ₀ ≤ 0 := by simpa [K_far, h] using hu_far
      linarith
    have hcore_eq : discCoreMap4D G.disc.disc u.1 = discCoreMap4D G.disc.disc uI.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core, huEq, hFs_10_core]
    have hlt := (G.dp_open u.1 u.2 uI.1 uI.2 hne hcore_eq).2
    linarith [huI_norm]
  let W_s : Set Euc4 := W_s0 ∩ F_s ⁻¹' (G.disc.disc.core '' K_far)ᶜ
  have hWs_o : IsOpen W_s := hFs_cd.continuousOn.isOpen_inter_preimage hWs0_o hGfar_cl.isOpen_compl
  have hWs_sub : W_s ⊆ W_s0 := inter_subset_left
  have h10_Ws : z10 ∈ W_s := ⟨h10_Ws0, h10_nfar⟩
  have hFWs_eq : F_s '' W_s = (F_s '' W_s0) ∩ (G.disc.disc.core '' K_far)ᶜ := by
    ext y; constructor
    · rintro ⟨z, ⟨hz0, hzn⟩, rfl⟩; exact ⟨⟨z, hz0, rfl⟩, hzn⟩
    · rintro ⟨⟨z, hz0, rfl⟩, hzn⟩; exact ⟨z, ⟨hz0, hzn⟩, rfl⟩
  have hFWs_o : IsOpen (F_s '' W_s) := hFWs_eq ▸ hFWs0_o.inter hGfar_cl.isOpen_compl
  obtain ⟨δ₁, hδ₁_pos, hBδ₁⟩ := Metric.isOpen_iff.mp hWs_o z10 h10_Ws
  let δ_s : ℝ := min (δ₁ / 2) (1 / 8)
  have hδs_pos : 0 < δ_s := lt_min (half_pos hδ₁_pos) (by norm_num)
  have hδs_lt : δ_s < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hcl_sub : closedBall z10 δ_s ⊆ W_s :=
    (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁_pos))).trans hBδ₁
  refine ⟨W_s, inv_s, δ_s, hδs_pos, hδs_lt, hWs_o, hFWs_o, hcl_sub,
    hFs_cd.mono hWs_sub, hinvs_cd.mono (image_mono hWs_sub),
    fun z hz => hleft z (hWs_sub hz), fun y hy => hright y (image_mono hWs_sub hy), ?_, ?_, ?_,
    fun z hz => hFs_ext z (hWs_sub hz)⟩
  · change Φ_emb (ψ (complexTwoToEuc4CLE_A8.symm z10)) = _
    have hsymm : complexTwoToEuc4CLE_A8.symm z10 = ((1 : ℂ), 0) := by
      have h := p1bStep2_c2e4_symm_coords z10
      exact Prod.ext (h.1.trans (by apply Complex.ext <;> simp [z10, toComplex]))
        (h.2.trans (by apply Complex.ext <;> simp [z10, toComplex]))
    rw [hsymm]; change Φ_emb (parent.chart (mapP (1, 0))) = _; rw [hmapP_10]; rfl
  · intro z hz
    have hξ := hUc_sub (hWs0_Uc z (hWs_sub hz))
    let ξ := complexTwoToEuc4CLE_A8.symm z
    have hc := p1bStep2_c2e4_symm_coords z
    have hnorm_u : ‖Complex.I * ξ.1‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
      rw [norm_mul, Complex.norm_I, one_mul, hc.1, Complex.sq_norm, Complex.normSq_apply]
      simp [toComplex]; ring
    have hW1 : ψ ξ ∈ W_amb := hUc_W ⟨ξ, hWs0_Uc z (hWs_sub hz), rfl⟩
    change Φ_emb (ψ ξ) ∈ Φ_emb '' parent.image ↔ z 0 ^ 2 + z 1 ^ 2 = 1 ∧ z 3 = 0
    rw [hΦ_inj.mem_image_iff hPar_sub hW1, parent.image_eq]
    change parent.chart (mapP ξ) ∈ parent.chart '' parent.sites.zeroSection ↔ _
    rw [hOp_diffeo.injOn.mem_image_iff hZp_Op hξ.2.1]
    have hsurf : (mapP ξ).1 ∈ parent.sites.surface :=
      parent.sites.torus_mem_surface hp _ (hO_tor_sub_pt hξ.2.2.1)
    constructor
    · intro hm
      have hre : r.signedDistance (1 - ‖Complex.I * ξ.1‖) = 0 := congrArg Complex.re hm.2
      have him : ξ.2.im = 0 := congrArg Complex.im hm.2
      have h1u : ‖Complex.I * ξ.1‖ = 1 := by
        have hsd := r.injective_signedDistance (hre.trans r.signedDistance_zero.symm); linarith
      exact ⟨by rw [← hnorm_u, h1u]; ring, by rw [hc.2] at him; simpa [toComplex] using him⟩
    · rintro ⟨hsq, hz3⟩
      have h1u : ‖Complex.I * ξ.1‖ = 1 := by
        nlinarith [hnorm_u.trans hsq, norm_nonneg (Complex.I * ξ.1)]
      refine ⟨hsurf, Complex.ext ?_ ?_⟩
      · change r.signedDistance (1 - ‖Complex.I * ξ.1‖) = 0; rw [h1u, sub_self, r.signedDistance_zero]
      · change ξ.2.im = 0; rw [hc.2]; exact hz3
  · intro z hz
    constructor
    · rintro ⟨u, huEq⟩
      have hlt : dist u.1 uI.1 < δ₀ := by
        by_contra hge; exact hz.2 ⟨u, not_lt.mp hge, huEq⟩
      let zu : Euc4 := WithLp.toLp 2 ![u.1 1, -u.1 0, 0, 0]
      have hzu_dist : dist zu z10 = dist u.1 uI.1 := by
        rw [dist_eq_norm, dist_eq_norm]
        have hsq : ‖zu - z10‖ ^ 2 = ‖u.1 - uI.1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp [zu, z10, uI, Fin.sum_univ_four, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; ring
        nlinarith [norm_nonneg (zu - z10), norm_nonneg (u.1 - uI.1)]
      have hzu_Ws0 : zu ∈ W_s0 := hBδ₀ (by rw [mem_ball, hzu_dist]; exact hlt)
      have hzu_eq : F_s zu = G.disc.disc.core u := by
        rw [hFs_ext zu hzu_Ws0]
        have harg : (WithLp.toLp 2 ![-zu 1, zu 0, zu 2, zu 3] : Euc4) =
            handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
          ext i; fin_cases i <;> simp [zu, handleToEuc4, euc2ProdToEuc4]
        rw [harg, G.disc.disc.extMap_eq]; rfl
      have hzz : z = zu := by
        rw [← hleft z (hWs_sub hz), ← hleft zu hzu_Ws0]
        exact congrArg inv_s (huEq.symm.trans hzu_eq.symm)
      rw [hzz]
      have hnorm_u : ‖u.1‖ ^ 2 ≤ 1 := by
        have := mem_closedBall_zero_iff.mp u.2; nlinarith [norm_nonneg u.1]
      rw [euc2_sq_norm_eq] at hnorm_u
      exact ⟨by simp only [zu, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith, rfl, rfl⟩
    · rintro ⟨hsq, hz2, hz3⟩
      let u : ClosedD2 := ⟨WithLp.toLp 2 ![-z 1, z 0], by
        rw [mem_closedBall_zero_iff]
        have : ‖(WithLp.toLp 2 ![-z 1, z 0] : Euc2)‖ ^ 2 ≤ 1 := by
          rw [euc2_sq_norm_eq]; simp; linarith
        nlinarith [norm_nonneg (WithLp.toLp 2 ![-z 1, z 0] : Euc2)]⟩
      refine ⟨u, ?_⟩
      rw [hFs_ext z (hWs_sub hz)]
      have harg : (WithLp.toLp 2 ![-z 1, z 0, z 2, z 3] : Euc4) =
          handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
        ext i; fin_cases i <;> simp [u, hz2, hz3, handleToEuc4, euc2ProdToEuc4]
      rw [harg, G.disc.disc.extMap_eq]; rfl

set_option maxHeartbeats 1600000 in
/-- **Single Crossing Push-Off from an External `SwarmLevel4OutletDisk` to its Stage-6 Surface**:
Slides `(y₀, u₀)` along a quadratic parabola in `OpenD2` avoiding `selfDP(G)` and all finite hits of
`G` with `closure Z_prot ∪ X_forbid ∪ (range C.core \ {p})`, then pushes across the 90°-rotated seam
at `z_seam = I` onto `parent.surface` as two opposite-sign transverse simple torus crossings! -/
theorem p1bStep3_pushOff_outletDisk_to_stage6_single
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (parent : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hPar_sub : parent.image ⊆ W_amb)
    (o : parent.Outlet) (hrot : parent.outletRotation o = 1)
    {D_o : ambientSelfMap} {U_mod : Set complexTwoSpace}
    (G : SwarmLevel4OutletDisk orient K_obs (parent.outgoingBoundary o) Φ_emb D_o U_mod)
    (hG_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ G.disc.disc.core p.1 = G.disc.disc.core p.2}.Finite)
    (hG_open_par : ∀ u : Euc2, ‖u‖ < 1 →
      G.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ Φ_emb '' parent.image)
    {Ω_room Z_prot O_bdy X_forbid : Set M}
    (hΩ_open : IsOpen Ω_room) (hG_Ω : range G.disc.disc.core ⊆ Ω_room)
    (hO_open : IsOpen O_bdy) (hO_bdy : range b.map ⊆ O_bdy)
    (hO_Z : O_bdy ⊆ Z_prot) (hK_Z : K_obs ⊆ Z_prot)
    (hX_fin : X_forbid.Finite)
    (hGZ_fin : {u : ClosedD2 | G.disc.disc.core u ∈ closure Z_prot}.Finite)
    (hqSeam_nclZ : Φ_emb (parent.parametrization (parent.sites.generatingCircle o.1.1 o.2 p1bStep2_unitI)) ∉ closure Z_prot)
    (hqSeam_nC : Φ_emb (parent.parametrization (parent.sites.generatingCircle o.1.1 o.2 p1bStep2_unitI)) ∉ range C.disc.core)
    (hqSeam_nX : Φ_emb (parent.parametrization (parent.sites.generatingCircle o.1.1 o.2 p1bStep2_unitI)) ∉ X_forbid)
    {y₀ u₀ : ClosedD2} (hy₀_open : y₀.1 ∈ OpenD2) (hu₀_open : u₀.1 ∈ OpenD2)
    (hy₀_eq : C.disc.core y₀ = G.disc.disc.core u₀)
    (hy₀_uniq : ∀ v : ClosedD2, C.disc.core v = C.disc.core y₀ → v = y₀)
    (hu₀_uniq : ∀ w : ClosedD2, G.disc.disc.core w = G.disc.disc.core u₀ → w = u₀)
    (hu₀_nclZ : G.disc.disc.core u₀ ∉ closure Z_prot)
    (hy₀_sign : manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D G.disc.disc) y₀.1 u₀.1 ≠ 0)
    (hOther_X : (range C.disc.core ∩ range G.disc.disc.core) \ {C.disc.core y₀} ⊆ X_forbid)
    (hp_nX : C.disc.core y₀ ∉ X_forbid)
    (hGen : P1BStep2GenericCap orient C) :
    ∃ (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b) (O_X : Set M)
      (y_pos y_neg : ClosedD2) (x_pos x_neg : parent.sites.ambientSurface),
      IsOpen O_X ∧ X_forbid ⊆ O_X ∧
      (∀ x ∉ Ω_room, Φ x = x) ∧
      (∀ x ∈ Z_prot, Φ x = x) ∧
      (∀ x ∈ O_X, Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ Ω_room ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      range C'.disc.core ∩ range G.disc.disc.core =
        (range C.disc.core ∩ range G.disc.disc.core) \ {C.disc.core y₀} ∧
      y_pos.1 ∈ OpenD2 ∧ y_neg.1 ∈ OpenD2 ∧ y_pos ≠ y_neg ∧
      x_pos ∈ parent.sites.regularInterior ∧ x_neg ∈ parent.sites.regularInterior ∧
      C'.disc.core y_pos = Φ_emb (parent.parametrization x_pos) ∧
      C'.disc.core y_neg = Φ_emb (parent.parametrization x_neg) ∧
      C'.disc.core y_pos ≠ C'.disc.core y_neg ∧
      C'.disc.core y_pos ∉ range C.disc.core ∩ Φ_emb '' parent.image ∧
      C'.disc.core y_neg ∉ range C.disc.core ∩ Φ_emb '' parent.image ∧
      (∀ v : ClosedD2, C'.disc.core v = C'.disc.core y_pos → v = y_pos) ∧
      (∀ v : ClosedD2, C'.disc.core v = C'.disc.core y_neg → v = y_neg) ∧
      range C'.disc.core ∩ Φ_emb '' parent.image =
        (range C.disc.core ∩ Φ_emb '' parent.image) ∪ {C'.disc.core y_pos, C'.disc.core y_neg} ∧
      p1bStep2_surfaceOrientedSign4D orient parent Φ_emb (discCoreMap4D C'.disc) y_pos.1 x_pos ≠ 0 ∧
      p1bStep2_surfaceOrientedSign4D orient parent Φ_emb (discCoreMap4D C'.disc) y_neg.1 x_neg =
        - p1bStep2_surfaceOrientedSign4D orient parent Φ_emb (discCoreMap4D C'.disc) y_pos.1 x_pos := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨W_s, inv_s, δ_s, hδs_pos, _, hWs_o, hFWs_o, hcl_Ws, hFs_cd, hinvs_cd, hleft, hright,
      hFs_10, hPar_iff, hG_iff, hFs_ext⟩ :=
    p1bStep3_seamChart_near_I_outletDisk parent hW_open hΦ_cd hΦ_inj hΦ_reg hPar_sub o hrot G
  set F_s := p1bStep2_seamChartMap parent Φ_emb o
  let z10 : Euc4 := WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]
  let q_seam : M := Φ_emb (parent.parametrization (parent.sites.generatingCircle o.1.1 o.2 p1bStep2_unitI))
  have hqSeam_in_G : q_seam ∈ range G.disc.disc.core := by
    rw [show q_seam = F_s z10 from hFs_10.symm, hG_iff z10 (hcl_Ws (mem_closedBall_self hδs_pos.le))]
    exact ⟨by simp [z10], rfl, rfl⟩
  have hC_cpt : IsCompact (range C.disc.core) := isCompact_range C.disc.core.continuous
  let O_seam : Set M := Ω_room ∩ (closure Z_prot)ᶜ ∩ X_forbidᶜ ∩ (range C.disc.core)ᶜ
  have hOseam_open : IsOpen O_seam :=
    ((hΩ_open.inter isClosed_closure.isOpen_compl).inter hX_fin.isClosed.isOpen_compl).inter
      hC_cpt.isClosed.isOpen_compl
  have hU0 : IsOpen (W_s ∩ F_s ⁻¹' O_seam) :=
    hFs_cd.continuousOn.isOpen_inter_preimage hWs_o hOseam_open
  obtain ⟨δ_raw, hδraw_pos, hBδraw⟩ := Metric.isOpen_iff.mp hU0 z10
    ⟨hcl_Ws (mem_closedBall_self hδs_pos.le),
      by rw [mem_preimage, hFs_10]; exact ⟨⟨⟨hG_Ω hqSeam_in_G, hqSeam_nclZ⟩, hqSeam_nX⟩, hqSeam_nC⟩⟩
  let δ₀ : ℝ := min (δ_raw / 2) (δ_s / 2)
  have hδ0_pos : 0 < δ₀ := lt_min (half_pos hδraw_pos) (half_pos hδs_pos)
  have hcl_δ0_O : ∀ z ∈ closedBall z10 δ₀, z ∈ W_s ∧ F_s z ∈ O_seam := fun z hz =>
    hBδraw (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδraw_pos)) hz)
  have hu0_lt1 : ‖u₀.1‖ < 1 := mem_ball_zero_iff.mp hu₀_open
  let selfDP : Set (ClosedD2 × ClosedD2) :=
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ G.disc.disc.core p.1 = G.disc.disc.core p.2}
  let badDP : Set Euc2 := Subtype.val '' (Prod.fst '' selfDP)
  have hbadDP_fin : badDP.Finite := (hG_fin.image Prod.fst).image Subtype.val
  have hu0_nbadDP : u₀.1 ∉ badDP := by
    rintro ⟨u, ⟨⟨v₁, v₂⟩, ⟨hne, hEq⟩, rfl⟩, hu⟩
    have hv1 : v₁ = u₀ := Subtype.ext hu
    subst hv1
    exact hne (hu₀_uniq v₂ hEq.symm).symm
  have hpre_fin : ∀ {S : Set M}, S.Finite → {u : ClosedD2 | G.disc.disc.core u ∈ S}.Finite := by
    intro S hS
    have hsub : {u : ClosedD2 | G.disc.disc.core u ∈ S} ⊆
        (⋃ y ∈ S, if h : ∃ u : ClosedD2, G.disc.disc.core u = y then {h.choose} else ∅) ∪
          Prod.fst '' selfDP := by
      intro u hu
      by_cases hdp : u ∈ Prod.fst '' selfDP
      · exact Or.inr hdp
      · left; refine mem_biUnion hu ?_
        have hex : ∃ v : ClosedD2, G.disc.disc.core v = G.disc.disc.core u := ⟨u, rfl⟩
        rw [dite_eq_left hex, mem_singleton_iff]
        by_contra hne
        exact hdp ⟨(u, hex.choose), ⟨hne, hex.choose_spec.symm⟩, rfl⟩
    refine ((hS.biUnion fun y _ => ?_).union (hG_fin.image Prod.fst)).subset hsub
    split_ifs <;> simp
  have hGX_fin : {u : ClosedD2 | G.disc.disc.core u ∈ X_forbid}.Finite := hpre_fin hX_fin
  let ε_max : ℝ := min (min (δ₀ / 240) (1 / 200)) ((1 - ‖u₀.1‖) / 4)
  have hεmax_pos : 0 < ε_max := lt_min (lt_min (by positivity) (by norm_num)) (by linarith)
  let badEps : Set ℝ := (fun u : Euc2 => 1 - u 1) '' badDP
  have hε_inf : (Ioo (0 : ℝ) ε_max \ badEps).Infinite :=
    (Ioo_infinite hεmax_pos).sdiff (hbadDP_fin.image _)
  obtain ⟨ε, hε_mem, hε_nbad⟩ := hε_inf.nonempty
  have hε_pos : 0 < ε := hε_mem.1
  have hε_lt_max : ε < ε_max := hε_mem.2
  have hε_lt : ε < 1 / 100 :=
    lt_trans hε_lt_max (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num))
  have h60ε_lt : 60 * ε < δ₀ / 2 := by
    have : ε < δ₀ / 240 := lt_of_lt_of_le hε_lt_max ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have hu0_lt_R : ‖u₀.1‖ < 1 - 3 * ε / 4 := by
    have : ε < (1 - ‖u₀.1‖) / 4 := lt_of_lt_of_le hε_lt_max (min_le_right _ _)
    linarith
  let R_arc : ℝ := 1 - 3 * ε / 4
  let u_s : Euc2 := WithLp.toLp 2 ![(0 : ℝ), 1 - ε]
  have hus_nbadDP : u_s ∉ badDP := fun h =>
    hε_nbad ⟨u_s, h, by change 1 - (1 - ε) = ε; ring⟩
  have hus_norm : ‖u_s‖ = 1 - ε := by
    rw [EuclideanSpace.norm_eq]
    simp only [u_s, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_pow two_ne_zero, zero_add, Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_sq (by linarith)
  have hus_in_ball : u_s ∈ ball (0 : Euc2) R_arc := by
    rw [mem_ball_zero_iff, hus_norm]; dsimp [R_arc]; linarith
  have hus_lt1 : ‖u_s‖ < 1 := by rw [hus_norm]; linarith
  let us_cl : ClosedD2 := ⟨u_s, mem_closedBall_zero_iff.mpr hus_lt1.le⟩
  let z_eps : Euc4 := WithLp.toLp 2 ![1 - ε, 0, 0, 0]
  have hSeg_cl : ∀ x ∈ Icc (1 - 60 * ε) (1 + 60 * ε),
      (WithLp.toLp 2 ![x, (0 : ℝ), 0, 0] : Euc4) ∈ closedBall z10 δ₀ := fun x hx => by
    rw [mem_closedBall, dist_eq_norm]
    have hsq : ‖(WithLp.toLp 2 ![x, (0 : ℝ), 0, 0] : Euc4) - z10‖ ^ 2 = (x - 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [z10]
    have hab : |x - 1| ≤ 60 * ε := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hsq2 : (x - 1) ^ 2 ≤ (60 * ε) ^ 2 := by rw [← sq_abs]; nlinarith [hab, abs_nonneg (x - 1)]
    nlinarith [hsq, hsq2, h60ε_lt, hε_pos, norm_nonneg ((WithLp.toLp 2 ![x, (0 : ℝ), 0, 0] : Euc4) - z10)]
  have hzeps_cb : z_eps ∈ closedBall z10 δ₀ :=
    hSeg_cl (1 - ε) ⟨by linarith, by linarith⟩
  have hq_eq : G.disc.disc.core us_cl = F_s z_eps := by
    rw [hFs_ext z_eps (hcl_δ0_O z_eps hzeps_cb).1]
    have harg : (WithLp.toLp 2 ![-z_eps 1, z_eps 0, z_eps 2, z_eps 3] : Euc4) =
        handleToEuc4 (us_cl, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      ext i; fin_cases i <;> simp [z_eps, us_cl, u_s, handleToEuc4, euc2ProdToEuc4]
    rw [harg, G.disc.disc.extMap_eq]; rfl
  have hne_u : u₀.1 ≠ u_s := by
    intro hEq
    have h1 : C.disc.core y₀ = F_s z_eps := by
      rw [hy₀_eq, show u₀ = us_cl from Subtype.ext hEq, hq_eq]
    exact (hcl_δ0_O z_eps hzeps_cb).2.2 ⟨y₀, h1⟩
  -- Compact barrier `K_ext ∪ Φ_emb '' parent.image` protecting `z 0 ≥ 1 - ε/2` and `parent`!
  let t_rim : ℝ := 1 - ε / 2
  let K_box_ext : Set Euc4 := closedBall z10 δ₀ ∩ {z : Euc4 | t_rim ≤ z 0}
  have hKbox_cpt : IsCompact K_box_ext :=
    (isCompact_closedBall z10 δ₀).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous)
  let K_ext : Set M := F_s '' K_box_ext
  have hKext_cpt : IsCompact K_ext := hKbox_cpt.image_of_continuousOn
    (hFs_cd.continuousOn.mono fun z hz => (hcl_δ0_O z hz.1).1)
  have hKext_disj_C : Disjoint K_ext (range C.disc.core) := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hC; exact (hcl_δ0_O z hz.1).2.2 hC
  have hPar_cpt : IsCompact (Φ_emb '' parent.image) :=
    parent.isCompact_image.image_of_continuousOn (hΦ_cd.continuousOn.mono hPar_sub)
  -- `K_ext` cannot meet `G.core u` when `‖u‖ < R_arc` and `u ∉ badDP`!
  have hKext_disj_arcBall : ∀ u : ClosedD2, ‖u.1‖ < R_arc → u.1 ∉ badDP →
      G.disc.disc.core u ∉ K_ext := by
    intro u hu hu_nbad ⟨z, ⟨hzcb, hzt⟩, hzEq⟩
    have hzW := (hcl_δ0_O z hzcb).1
    have ⟨hsq, hz2, hz3⟩ := (hG_iff z hzW).mp ⟨u, hzEq.symm⟩
    let uz : ClosedD2 := ⟨WithLp.toLp 2 ![-z 1, z 0], by
      rw [mem_closedBall_zero_iff]
      have : ‖(WithLp.toLp 2 ![-z 1, z 0] : Euc2)‖ ^ 2 ≤ 1 := by rw [euc2_sq_norm_eq]; simp; linarith
      nlinarith [norm_nonneg (WithLp.toLp 2 ![-z 1, z 0] : Euc2)]⟩
    have huz_eq : G.disc.disc.core uz = F_s z := by
      rw [hFs_ext z hzW]
      have harg : (WithLp.toLp 2 ![-z 1, z 0, z 2, z 3] : Euc4) =
          handleToEuc4 (uz, ⟨0, mem_closedBall_self zero_le_one⟩) := by
        ext i; fin_cases i <;> simp [uz, hz2, hz3, handleToEuc4, euc2ProdToEuc4]
      rw [harg, G.disc.disc.extMap_eq]; rfl
    have huz_norm : t_rim ≤ ‖uz.1‖ := by
      have hzt' : t_rim ≤ z 0 := hzt
      have h1 : t_rim ^ 2 ≤ ‖uz.1‖ ^ 2 := by
        rw [euc2_sq_norm_eq]; change t_rim ^ 2 ≤ (-z 1) ^ 2 + (z 0) ^ 2
        nlinarith [sq_nonneg (z 1), hzt', show (0 : ℝ) < t_rim by dsimp [t_rim]; linarith]
      nlinarith [norm_nonneg uz.1, show (0 : ℝ) < t_rim by dsimp [t_rim]; linarith]
    have hneq : u ≠ uz := fun h => by rw [h] at hu; dsimp [R_arc, t_rim] at hu huz_norm; linarith
    exact hu_nbad ⟨u, ⟨(u, uz), ⟨hneq, hzEq.symm.trans huz_eq.symm⟩, rfl⟩, rfl⟩
  -- Build smooth embedded parabola `γ` from `u₀.1` to `u_s` inside `ball 0 R_arc` avoiding `F_bad`!
  let F_bad : Set Euc2 :=
    badDP ∪ (Subtype.val '' {u : ClosedD2 | G.disc.disc.core u ∈ closure Z_prot}) ∪
      (Subtype.val '' {u : ClosedD2 | G.disc.disc.core u ∈ X_forbid})
  have hFbad_fin : F_bad.Finite :=
    (hbadDP_fin.union (hGZ_fin.image Subtype.val)).union (hGX_fin.image Subtype.val)
  have hu0_nF : u₀.1 ∉ F_bad := by
    rintro ((h | ⟨v, hv, hvu⟩) | ⟨v, hv, hvu⟩)
    · exact hu0_nbadDP h
    · exact hu₀_nclZ (Subtype.ext hvu ▸ hv)
    · exact hp_nX (hy₀_eq ▸ (Subtype.ext hvu ▸ hv))
  have hus_nF : u_s ∉ F_bad := by
    rintro ((h | ⟨v, hv, hvu⟩) | ⟨v, hv, hvu⟩)
    · exact hus_nbadDP h
    · have : v = us_cl := Subtype.ext hvu
      change G.disc.disc.core v ∈ closure Z_prot at hv
      rw [this, hq_eq] at hv; exact (hcl_δ0_O z_eps hzeps_cb).2.1.1.2 hv
    · have : v = us_cl := Subtype.ext hvu
      change G.disc.disc.core v ∈ X_forbid at hv
      rw [this, hq_eq] at hv; exact (hcl_δ0_O z_eps hzeps_cb).2.1.2 hv
  obtain ⟨γ, hγ_cd, hγ_inj, hγ_imm, hγ0, hγ1, hγ_ball, hγ_disj⟩ :=
    p1bStep3_exists_parabola_arc_in_ball (mem_ball_zero_iff.mpr hu0_lt_R) hus_in_ball hne_u
      hFbad_fin hu0_nF hus_nF
  -- Build local flat chart `(W_g, G.disc.disc.extMap, inv_g)` along compact `Γ := γ '' [0, 1]`.
  let Γ : Set Euc2 := γ '' Icc (0 : ℝ) 1
  have hΓ_cpt : IsCompact Γ := isCompact_Icc.image hγ_cd.continuous
  have hΓ_lt1 : ∀ u ∈ Γ, ‖u‖ < 1 := fun u hu =>
    lt_trans (mem_ball_zero_iff.mp (hγ_ball hu)) (by linarith)
  have hΓ_nbadDP : ∀ u ∈ Γ, u ∉ badDP := fun u hu h =>
    Set.disjoint_left.mp hγ_disj hu (Or.inl (Or.inl h))
  let K_arc : Set Euc4 := euc2ProdToEuc4 '' (Γ ×ˢ {(0 : Euc2)})
  have hKarc_cpt : IsCompact K_arc :=
    (hΓ_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hG_ext_core (u : Euc2) (hu : ‖u‖ ≤ 1) :
      G.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) =
        G.disc.disc.core ⟨u, mem_closedBall_zero_iff.mpr hu⟩ :=
    G.disc.disc.extMap_eq (⟨u, mem_closedBall_zero_iff.mpr hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hKarc_inj : InjOn G.disc.disc.extMap K_arc := by
    rintro _ ⟨⟨u, w₁⟩, ⟨hu, hw₁⟩, rfl⟩ _ ⟨⟨v, w₂⟩, ⟨hv, hw₂⟩, rfl⟩ hEq
    have hw1 : w₁ = 0 := hw₁; have hw2 : w₂ = 0 := hw₂; subst hw1; subst hw2
    have hu1 := (hΓ_lt1 u hu).le; have hv1 := (hΓ_lt1 v hv).le
    rw [hG_ext_core u hu1, hG_ext_core v hv1] at hEq
    have huv : (⟨u, mem_closedBall_zero_iff.mpr hu1⟩ : ClosedD2) =
        ⟨v, mem_closedBall_zero_iff.mpr hv1⟩ := by
      by_contra hne
      exact hΓ_nbadDP u hu ⟨⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨(_, _), ⟨hne, hEq⟩, rfl⟩, rfl⟩
    congr 1; exact Prod.ext (congrArg Subtype.val huv) rfl
  have hKarc_bij : ∀ z ∈ K_arc,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (G.disc.disc.extMap z) ∘ G.disc.disc.extMap) z) := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact G.disc.bij_fderiv (⟨u, mem_closedBall_zero_iff.mpr (hΓ_lt1 u hu).le⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩)
  obtain ⟨U_reg, hUreg_o, hKarc_Ureg, _, hUreg_bij⟩ :=
    exists_open_bij_fderiv_of_compact_l4 isOpen_univ (subset_univ _)
      G.disc.disc.contMDiff_extMap.contMDiffOn hKarc_bij
  obtain ⟨W_g0, inv_g, hWg0_o, hKarc_Wg0, _, hInj_g0, hFWg0_o, hinvg_cd, hleft_g0, hright_g0⟩ :=
    exists_open_diffeo_of_compact_injOn hUreg_o hKarc_cpt hKarc_Ureg
      G.disc.disc.contMDiff_extMap.contMDiffOn hUreg_bij hKarc_inj
  obtain ⟨r₀, hr0_pos, hr0_sub⟩ := hKarc_cpt.exists_thickening_subset_open hWg0_o hKarc_Wg0
  let U_dom0 : Set Euc2 := ball (0 : Euc2) 1 ∩ thickening (r₀ / 2) Γ
  have hUdom0_o : IsOpen U_dom0 := isOpen_ball.inter isOpen_thickening
  have hΓ_Udom0 : Γ ⊆ U_dom0 := fun u hu =>
    ⟨mem_ball_zero_iff.mpr (hΓ_lt1 u hu), self_subset_thickening (half_pos hr0_pos) Γ hu⟩
  have hBox_g0 : ∀ u ∈ U_dom0, ∀ w : Euc2, ‖w‖ < r₀ / 2 → euc2ProdToEuc4 (u, w) ∈ W_g0 := by
    intro u hu w hw
    obtain ⟨v, hvΓ, hvu⟩ := mem_thickening_iff.mp hu.2
    refine hr0_sub (mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (v, 0), ⟨(v, 0), ⟨hvΓ, rfl⟩, rfl⟩, ?_⟩)
    have hsub : euc2ProdToEuc4 (u, w) - euc2ProdToEuc4 (v, 0) = euc2ProdToEuc4 (u - v, w) := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [dist_eq_norm, hsub]
    have hsq : ‖euc2ProdToEuc4 (u - v, w)‖ ^ 2 = ‖u - v‖ ^ 2 + ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [euc2ProdToEuc4, Fin.sum_univ_four, Fin.sum_univ_two]; ring
    have h1 : ‖u - v‖ < r₀ / 2 := by rwa [← dist_eq_norm]
    have h2 : ‖euc2ProdToEuc4 (u - v, w)‖ ^ 2 < r₀ ^ 2 := by
      rw [hsq]; nlinarith [norm_nonneg (u - v), norm_nonneg w, h1, hw]
    nlinarith [norm_nonneg (euc2ProdToEuc4 (u - v, w)), hr0_pos]
  let K_rem : Set ClosedD2 := {u : ClosedD2 | u.1 ∉ U_dom0}
  have hKrem_cl : IsClosed (G.disc.disc.core '' K_rem) :=
    ((hUdom0_o.isClosed_compl.preimage continuous_subtype_val).isCompact.image
      G.disc.disc.core.continuous).isClosed
  let W_g : Set Euc4 := W_g0 ∩ G.disc.disc.extMap ⁻¹' (G.disc.disc.core '' K_rem)ᶜ
  have hWg_o : IsOpen W_g :=
    hWg0_o.inter (hKrem_cl.isOpen_compl.preimage G.disc.disc.contMDiff_extMap.continuous)
  have hWg_sub : W_g ⊆ W_g0 := inter_subset_left
  have hKarc_Wg : K_arc ⊆ W_g := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    refine ⟨hKarc_Wg0 ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨v, hvrem, hvEq⟩
    have hu1 := (hΓ_lt1 u hu).le
    rw [hG_ext_core u hu1] at hvEq
    have hne : (⟨u, mem_closedBall_zero_iff.mpr hu1⟩ : ClosedD2) ≠ v := fun h =>
      hvrem (by simpa [← h] using hΓ_Udom0 hu)
    exact hΓ_nbadDP u hu ⟨⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨(_, v), ⟨hne, hvEq.symm⟩, rfl⟩, rfl⟩
  have hFWg_eq : G.disc.disc.extMap '' W_g =
      (G.disc.disc.extMap '' W_g0) ∩ (G.disc.disc.core '' K_rem)ᶜ := by
    ext y; constructor
    · rintro ⟨z, ⟨hz0, hzn⟩, rfl⟩; exact ⟨⟨z, hz0, rfl⟩, hzn⟩
    · rintro ⟨⟨z, hz0, rfl⟩, hzn⟩; exact ⟨z, ⟨hz0, hzn⟩, rfl⟩
  have hFWg_o : IsOpen (G.disc.disc.extMap '' W_g) := hFWg_eq ▸ hFWg0_o.inter hKrem_cl.isOpen_compl
  obtain ⟨r₁, hr1_pos, hr1_sub⟩ := hKarc_cpt.exists_thickening_subset_open hWg_o hKarc_Wg
  let U_dom : Set Euc2 := U_dom0 ∩ thickening (r₁ / 2) Γ
  have hUdom_o : IsOpen U_dom := hUdom0_o.inter isOpen_thickening
  have hBox_g : ∀ u ∈ U_dom, ∀ w : Euc2, ‖w‖ < r₁ / 2 → euc2ProdToEuc4 (u, w) ∈ W_g := by
    intro u hu w hw
    obtain ⟨v, hvΓ, hvu⟩ := mem_thickening_iff.mp hu.2
    refine hr1_sub (mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (v, 0), ⟨(v, 0), ⟨hvΓ, rfl⟩, rfl⟩, ?_⟩)
    have hsub : euc2ProdToEuc4 (u, w) - euc2ProdToEuc4 (v, 0) = euc2ProdToEuc4 (u - v, w) := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [dist_eq_norm, hsub]
    have hsq : ‖euc2ProdToEuc4 (u - v, w)‖ ^ 2 = ‖u - v‖ ^ 2 + ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [euc2ProdToEuc4, Fin.sum_univ_four, Fin.sum_univ_two]; ring
    have h1 : ‖u - v‖ < r₁ / 2 := by rwa [← dist_eq_norm]
    have h2 : ‖euc2ProdToEuc4 (u - v, w)‖ ^ 2 < r₁ ^ 2 := by
      rw [hsq]; nlinarith [norm_nonneg (u - v), norm_nonneg w, h1, hw]
    nlinarith [norm_nonneg (euc2ProdToEuc4 (u - v, w)), hr1_pos]
  have hFg_zero : ∀ z ∈ W_g, G.disc.disc.extMap z ∈ range G.disc.disc.core →
      (euc4ToEuc2Prod z).2 = 0 := by
    intro z hz ⟨v, hvEq⟩
    have hv_in : v.1 ∈ U_dom0 := by by_contra hnot; exact hz.2 ⟨v, hnot, hvEq⟩
    have hv_W0 : euc2ProdToEuc4 (v.1, 0) ∈ W_g0 := hBox_g0 v.1 hv_in 0 (by simpa using half_pos hr0_pos)
    have hEq_z : G.disc.disc.extMap z = G.disc.disc.extMap (euc2ProdToEuc4 (v.1, 0)) := by
      rw [hG_ext_core v.1 (mem_closedBall_zero_iff.mp v.2)]; exact hvEq.symm
    have hzv : z = euc2ProdToEuc4 (v.1, 0) := hInj_g0 (hWg_sub hz) hv_W0 hEq_z
    rw [hzv, euc4ToEuc2Prod_euc2ProdToEuc4]
  -- Slide `y₀` along `γ` fixing `Z_slide := Z_prot ∪ K_ext ∪ Φ_emb '' parent.image` and `O_X1 ⊇ X_forbid`!
  let Z_slide : Set M := Z_prot ∪ K_ext ∪ Φ_emb '' parent.image
  have hγ0_pt : G.disc.disc.extMap (euc2ProdToEuc4 (γ 0, 0)) = C.disc.core y₀ := by
    rw [hγ0, hG_ext_core u₀.1 hu0_lt1.le, hy₀_eq]
  have hγ1_pt : G.disc.disc.extMap (euc2ProdToEuc4 (γ 1, 0)) = F_s z_eps := by
    rw [hγ1, hG_ext_core u_s hus_lt1.le, hq_eq]
  obtain ⟨Φ₁, C₁, O_X1, hOX1_o, hX_OX1, hΦ₁_out, hΦ₁_Zs, hΦ₁_OX1, hΦ₁p, hFr₁, hFr₁_s,
      hCo₁, hCo₁_pt, hHit₁, hdp₁, htr₁, hnt₁, hsi₁, hgerm₁, hsign₁⟩ :=
    p1bStep2_slide_cap_along_arc_in_flatChart orient C (half_pos hr1_pos) hWg_o hFWg_o
      G.disc.disc.contMDiff_extMap.contMDiffOn (hinvg_cd.mono (image_mono hWg_sub))
      (fun z hz => hleft_g0 z (hWg_sub hz)) (fun y hy => hright_g0 y (image_mono hWg_sub hy))
      hγ_cd hγ_inj hγ_imm hUdom_o
      (fun u hu => ⟨hΓ_Udom0 hu, self_subset_thickening (half_pos hr1_pos) Γ hu⟩)
      hBox_g hΩ_open hO_open hO_bdy
      (hO_Z.trans (subset_union_left.trans subset_union_left) : O_bdy ⊆ Z_slide)
      (hK_Z.trans (subset_union_left.trans subset_union_left) : K_obs ⊆ Z_slide)
      hX_fin (by rwa [hγ0_pt])
      (fun u hu => by
        rw [hG_ext_core u (mem_ball_zero_iff.mp hu.1.1).le]; exact mem_range_self _)
      hFg_zero
      (fun t ht => by
        have hlt := hΓ_lt1 (γ t) ⟨t, ht, rfl⟩
        rw [hG_ext_core (γ t) hlt.le]; exact hG_Ω (mem_range_self _))
      (fun t ht => by
        have hmemΓ : γ t ∈ Γ := ⟨t, ht, rfl⟩
        have hltR : ‖γ t‖ < R_arc := mem_ball_zero_iff.mp (hγ_ball hmemΓ)
        have hlt1 : ‖γ t‖ < 1 := hΓ_lt1 (γ t) hmemΓ
        dsimp only [Z_slide]
        rw [closure_union, closure_union, hKext_cpt.isClosed.closure_eq, hPar_cpt.isClosed.closure_eq]
        rintro ((hZ | hK) | hP)
        · rw [hG_ext_core (γ t) hlt1.le] at hZ
          exact Set.disjoint_left.mp hγ_disj hmemΓ (Or.inl (Or.inr ⟨_, hZ, rfl⟩))
        · rw [hG_ext_core (γ t) hlt1.le] at hK
          exact hKext_disj_arcBall ⟨γ t, mem_closedBall_zero_iff.mpr hlt1.le⟩ hltR
            (hΓ_nbadDP (γ t) hmemΓ) hK
        · exact hG_open_par (γ t) hlt1 hP)
      (fun t ht hX => by
        have hmemΓ : γ t ∈ Γ := ⟨t, ht, rfl⟩
        have hlt1 : ‖γ t‖ < 1 := hΓ_lt1 (γ t) hmemΓ
        rw [hG_ext_core (γ t) hlt1.le] at hX
        exact Set.disjoint_left.mp hγ_disj hmemΓ (Or.inr ⟨_, hX, rfl⟩))
      (by rw [hγ0_pt]; exact ⟨mem_range_self y₀, hy₀_eq ▸ mem_range_self u₀⟩)
      hGen.dp_open hGen.transverse hGen.no_triple
  rw [hγ0_pt, hγ1_pt] at hΦ₁p hHit₁
  have hC₁_y0 : C₁.disc.core y₀ = F_s z_eps := by
    rw [← discCoreMap4D_eq_core C₁.disc y₀, hCo₁_pt, discCoreMap4D_eq_core C.disc y₀, hΦ₁p]
  have hC₁_uniq : ∀ v : ClosedD2, C₁.disc.core v = C₁.disc.core y₀ → v = y₀ := fun v hv => by
    have h1 : Φ₁ (C.disc.core v) = Φ₁ (C.disc.core y₀) := by
      rw [← discCoreMap4D_eq_core C.disc v, ← discCoreMap4D_eq_core C.disc y₀, ← hCo₁_pt, ← hCo₁_pt,
        discCoreMap4D_eq_core C₁.disc v, discCoreMap4D_eq_core C₁.disc y₀, hv]
    exact hy₀_uniq v (Φ₁.injective h1)
  have hSeg_core : ∀ x ∈ Icc (1 - 60 * ε) (1 + 60 * ε),
      F_s (WithLp.toLp 2 ![x, 0, 0, 0]) ∈ range C₁.disc.core → x = 1 - ε := fun x hx hm => by
    by_cases hge : t_rim ≤ x
    · exfalso
      have hK : F_s (WithLp.toLp 2 ![x, 0, 0, 0]) ∈ K_ext :=
        ⟨WithLp.toLp 2 ![x, 0, 0, 0], ⟨hSeg_cl x hx, hge⟩, rfl⟩
      rw [hCo₁] at hm; rcases hm with ⟨y, hyC, hEq⟩
      have hfix : Φ₁ (F_s (WithLp.toLp 2 ![x, 0, 0, 0])) = F_s (WithLp.toLp 2 ![x, 0, 0, 0]) :=
        hΦ₁_Zs _ (Or.inl (Or.inr hK))
      exact Set.disjoint_left.mp hKext_disj_C hK ((Φ₁.injective (hEq.trans hfix.symm)) ▸ hyC)
    · push Not at hge
      have hgm : F_s (WithLp.toLp 2 ![x, 0, 0, 0]) ∈ range G.disc.disc.core := by
        rw [hG_iff _ (hcl_δ0_O _ (hSeg_cl x hx)).1]
        have hx0 : 0 ≤ x := by linarith [hx.1, hε_lt]
        have hx1 : x ≤ 1 := by dsimp [t_rim] at hge; linarith
        exact ⟨by change x ^ 2 + 0 ^ 2 ≤ 1; nlinarith, rfl, rfl⟩
      have hmem : F_s (WithLp.toLp 2 ![x, 0, 0, 0]) ∈ range C₁.disc.core ∩ range G.disc.disc.core :=
        ⟨hm, hgm⟩
      rw [hHit₁] at hmem
      rcases hmem with ⟨⟨hC, _⟩, _⟩ | hEq
      · exact ((hcl_δ0_O _ (hSeg_cl x hx)).2.2 hC).elim
      · exact congrArg (fun q : Euc4 => q 0) ((hleft _ (hcl_δ0_O _ (hSeg_cl x hx)).1).symm.trans
          ((congrArg inv_s hEq).trans (hleft _ (hcl_δ0_O _ hzeps_cb).1)))
  have hC₁_sign : manifoldTransverseSign4D orient (discCoreMap4D C₁.disc)
      (fun u => F_s (euc2ProdToEuc4 (u, 0))) y₀.1 (WithLp.toLp 2 ![1 - ε, 0]) ≠ 0 := by
    let rot90 : Euc2 → Euc2 := fun u => WithLp.toLp 2 ![-u 1, u 0]
    have hrot_at : rot90 (WithLp.toLp 2 ![1 - ε, 0]) = u_s := by
      ext i; fin_cases i <;> simp [rot90, u_s]
    have hev_slice : (fun u => F_s (euc2ProdToEuc4 (u, 0))) =ᶠ[𝓝 (WithLp.toLp 2 ![1 - ε, 0])]
        (discCoreMap4D G.disc.disc ∘ rot90) := by
      have hO : IsOpen ((fun u : Euc2 => euc2ProdToEuc4 (u, 0)) ⁻¹' W_s) :=
        hWs_o.preimage (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
      have h0 : (WithLp.toLp 2 ![1 - ε, (0 : ℝ)] : Euc2) ∈
          (fun u : Euc2 => euc2ProdToEuc4 (u, 0)) ⁻¹' W_s := by
        have hEq : euc2ProdToEuc4 (WithLp.toLp 2 ![1 - ε, 0], 0) = z_eps := by
          ext i; fin_cases i <;> rfl
        show euc2ProdToEuc4 (WithLp.toLp 2 ![1 - ε, 0], 0) ∈ W_s
        rw [hEq]; exact (hcl_δ0_O z_eps hzeps_cb).1
      filter_upwards [hO.mem_nhds h0] with u hu
      rw [hFs_ext _ hu]
      change G.disc.disc.extMap _ = G.disc.disc.extMap (euc2ProdToEuc4 (rot90 u, 0))
      congr 1
    have hG_at : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D G.disc.disc) u_s :=
      G.disc.disc.contMDiff_extMap.contMDiffAt.comp u_s
        (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp _ (contDiffAt_id.prodMk contDiffAt_const)).contMDiffAt
    have hG_diff : DifferentiableAt ℝ
        (chartAt Euc4 (discCoreMap4D G.disc.disc (rot90 (WithLp.toLp 2 ![1 - ε, 0]))) ∘
          discCoreMap4D G.disc.disc) (rot90 (WithLp.toLp 2 ![1 - ε, 0])) := by
      rw [hrot_at]
      exact (contMDiffAt_iff_contDiffAt.mp ((contMDiffOn_chart.contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ hG_at)).differentiableAt (by simp)
    have hrot_fd : HasFDerivAt rot90
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i : Fin 2 =>
            match i with
            | ⟨0, _⟩ => -(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
            | ⟨1, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) (WithLp.toLp 2 ![1 - ε, 0]) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp _
        (hasFDerivAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.neg
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have hdet_rot : LinearMap.det (fderiv ℝ rot90 (WithLp.toLp 2 ![1 - ε, 0])).toLinearMap = 1 := by
      let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two, hrot_fd.fderiv]
      have hE (L : Euc2 →ₗ[ℝ] Euc2) (i j : Fin 2) : LinearMap.toMatrix b2 b2 L i j = (L (b2 j)) i := by
        rw [LinearMap.toMatrix_apply]; simp [b2]
      simp [hE, b2, EuclideanSpace.basisFun_apply]
    have hEq_s : discCoreMap4D C₁.disc y₀.1 = F_s (euc2ProdToEuc4 (WithLp.toLp 2 ![1 - ε, 0], 0)) := by
      rw [discCoreMap4D_eq_core C₁.disc y₀, hC₁_y0]; rfl
    have hEq_p : discCoreMap4D C₁.disc y₀.1 = discCoreMap4D G.disc.disc u_s := by
      rw [hEq_s, hev_slice.eq_of_nhds, Function.comp_apply, hrot_at]
    rw [← manifoldTransverseSign4D_swap orient hEq_s,
      p1bStep2_manifoldTransverseSign4D_congr_nhds orient hev_slice EventuallyEq.rfl,
      manifoldTransverseSign4D_comp_diffeo_left orient hG_diff hrot_fd.differentiableAt (by rw [hdet_rot]; norm_num),
      hdet_rot, hrot_at, manifoldTransverseSign4D_swap orient hEq_p]
    have hs := hsign₁ y₀.1 y₀.2 (by rw [discCoreMap4D_eq_core C.disc y₀, hγ0_pt])
    rw [hγ1, hγ0] at hs
    simp only [zero_lt_one, ↓reduceIte, one_mul]
    have hs' : manifoldTransverseSign4D orient (discCoreMap4D C₁.disc) (discCoreMap4D G.disc.disc) y₀.1 u_s =
        manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D G.disc.disc) y₀.1 u₀.1 := hs
    rw [hs']; exact hy₀_sign
  -- Push across the 90°-rotated seam onto `parent.surface`!
  obtain ⟨Φ₂, C₂, O_X2, y_pos, y_neg, θ_pos, θ_neg, w_pos, w_neg,
      hOX2_o, hX_OX2, hΦ₂_out, hΦ₂_Z, hΦ₂_OX2, hFr₂, hFr₂_s, hCo₂, hCo₂_pt,
      hdp₂, htr₂, hnt₂, hsi₂, hgerm₂, hChild₂, hypos_o, hyneg_o, hy_ne,
      hθpos_lt, hθneg_lt, hwpos_pos, hwpos_lt, hwneg_gt, hwneg_neg,
      hypos_par, hyneg_par, hq_ne, hqp_nC₁, hqn_nC₁, huniq_pos, huniq_neg, hParent₂,
      hsgn_pos_ne, hsgn_neg_eq⟩ :=
    p1bStep2_flat_seam_pushOff_model orient C₁ hWs_o hFWs_o hFs_cd hinvs_cd hleft hright
      hε_pos hε_lt (by norm_num : (0 : ℝ) < 1 / 16) hΩ_open hO_open hO_bdy hO_Z hK_Z hX_fin
      hG_iff hPar_iff hy₀_open hC₁_y0 hC₁_uniq hC₁_sign
      (fun x hx => (hcl_δ0_O _ (hSeg_cl x hx)).1)
      (fun x hx => (hcl_δ0_O _ (hSeg_cl x hx)).2.1.1.1)
      (fun x hx => (hcl_δ0_O _ (hSeg_cl x hx)).2.1.1.2)
      (fun x hx => (hcl_δ0_O _ (hSeg_cl x hx)).2.1.2)
      hSeg_core hdp₁ htr₁ hnt₁
  have hPar_C1_eq : range C₁.disc.core ∩ Φ_emb '' parent.image =
      range C.disc.core ∩ Φ_emb '' parent.image := by
    rw [hCo₁]; ext y; constructor
    · rintro ⟨⟨a, haC, rfl⟩, hyP⟩
      have hfix := hΦ₁_Zs (Φ₁ a) (Or.inr hyP)
      exact ⟨Φ₁.injective hfix.symm ▸ haC, hyP⟩
    · rintro ⟨hyC, hyP⟩; exact ⟨⟨y, hyC, hΦ₁_Zs y (Or.inr hyP)⟩, hyP⟩
  have hTor_pos := p1bStep2_seamChart_parentParam_to_torus orient parent hW_open hΦ_cd hΦ_inj hΦ_reg hPar_sub o
    (α := discCoreMap4D C₂.disc) (u₀ := y_pos.1) hθpos_lt hwpos_pos.ne'
    (by rw [abs_of_pos hwpos_pos]; exact hwpos_lt)
    (by rw [discCoreMap4D_eq_core C₂.disc y_pos]; exact hypos_par)
  dsimp only at hTor_pos
  simp only [hwpos_pos, ↓reduceIte] at hTor_pos
  have hTor_neg := p1bStep2_seamChart_parentParam_to_torus orient parent hW_open hΦ_cd hΦ_inj hΦ_reg hPar_sub o
    (α := discCoreMap4D C₂.disc) (u₀ := y_neg.1) hθneg_lt hwneg_neg.ne
    (by rw [abs_of_neg hwneg_neg]; linarith only [hwneg_gt])
    (by rw [discCoreMap4D_eq_core C₂.disc y_neg]; exact hyneg_par)
  dsimp only at hTor_neg
  simp only [not_lt.mpr hwneg_neg.le, ↓reduceIte] at hTor_neg
  let s_p : ℝ := 1 / 4 + θ_pos / (2 * π)
  let w_p : ℂ := match o.2 with | .first => toComplex s_p w_pos | .second => toComplex w_pos s_p
  let s_n : ℝ := 1 / 4 + θ_neg / (2 * π)
  let w_n : ℂ := match o.2 with | .first => toComplex s_n (w_neg + 1) | .second => toComplex (w_neg + 1) s_n
  have hdp_fin₂ : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C₂.disc.core p.1 = C₂.disc.core p.2}.Finite := by
    refine hGen.dp_fin.subset fun p ⟨hne, hEq⟩ => ⟨hne, ?_⟩
    have hpt (u : ClosedD2) : C₂.disc.core u = Φ₂ (Φ₁ (C.disc.core u)) := by
      rw [← discCoreMap4D_eq_core C₂.disc u, hCo₂_pt u.1, hCo₁_pt u.1, discCoreMap4D_eq_core C.disc u]
    rw [hpt p.1, hpt p.2] at hEq
    exact Φ₁.injective (Φ₂.injective hEq)
  refine ⟨Φ₁.trans Φ₂, C₂, O_X1 ∩ O_X2, y_pos, y_neg,
    parent.sites.torusInclusion o.1.1 (torusParam w_p),
    parent.sites.torusInclusion o.1.1 (torusParam w_n),
    hOX1_o.inter hOX2_o, subset_inter hX_OX1 hX_OX2,
    fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_out x hx, hΦ₂_out x hx],
    fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_Zs x (Or.inl (Or.inl hx)), hΦ₂_Z x hx],
    fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_OX1 x hx.1, hΦ₂_OX2 x hx.2],
    by rw [hFr₂, hFr₁, ← image_comp]; rfl,
    hFr₂_s.trans (union_subset hFr₁_s subset_union_right),
    by rw [hCo₂, hCo₁, ← image_comp]; rfl,
    fun u => by change discCoreMap4D C₂.disc u = Φ₂ (Φ₁ (discCoreMap4D C.disc u)); rw [hCo₂_pt u, hCo₁_pt u],
    ⟨hdp₂, htr₂, hnt₂, hdp_fin₂⟩, hsi₂.trans hsi₁, hgerm₂.trans hgerm₁, ?_,
    hypos_o, hyneg_o, hy_ne, hTor_pos.2.1, hTor_neg.2.1,
    hypos_par.trans hTor_pos.2.2.1.symm, hyneg_par.trans hTor_neg.2.2.1.symm, hq_ne,
    hPar_C1_eq ▸ hqp_nC₁, hPar_C1_eq ▸ hqn_nC₁, huniq_pos, huniq_neg, hPar_C1_eq ▸ hParent₂, ?_, ?_⟩
  · rw [hChild₂, hHit₁]
    ext y; simp only [Set.mem_sdiff, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨(⟨hy, hnp⟩ | rfl), hne⟩
      · exact ⟨hy, hnp⟩
      · exact (hne rfl).elim
    · rintro ⟨hy, hnp⟩
      refine ⟨Or.inl ⟨hy, hnp⟩, fun hEq => ?_⟩
      exact (hcl_δ0_O z_eps hzeps_cb).2.2 (hEq ▸ hy.1)
  · cases h2 : o.2
    · dsimp only [w_p, s_p]; simp only [h2] at hTor_pos ⊢; rw [hTor_pos.2.2.2]
      exact mul_ne_zero (by norm_num) hsgn_pos_ne
    · dsimp only [w_p, s_p]; simp only [h2] at hTor_pos ⊢; rw [hTor_pos.2.2.2]
      exact mul_ne_zero (by norm_num) hsgn_pos_ne
  · cases h2 : o.2
    · dsimp only [w_n, s_n, w_p, s_p]; simp only [h2] at hTor_pos hTor_neg ⊢
      rw [hTor_neg.2.2.2, hTor_pos.2.2.2, hsgn_neg_eq]; ring
    · dsimp only [w_n, s_n, w_p, s_p]; simp only [h2] at hTor_pos hTor_neg ⊢
      rw [hTor_neg.2.2.2, hTor_pos.2.2.2, hsgn_neg_eq]; ring

end OutletDiskSeamPush

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_exists_parabola_arc_in_ball
#print axioms Poincare4DModern.Core.p1bStep3_seamChart_near_I_outletDisk
#print axioms Poincare4DModern.Core.p1bStep3_pushOff_outletDisk_to_stage6_single
