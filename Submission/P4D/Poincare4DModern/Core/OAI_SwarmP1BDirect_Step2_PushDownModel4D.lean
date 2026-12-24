import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_PushDownHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 4B-1b: Flat Seam Push-Off Model (`OAI_SwarmP1BDirect_Step2_PushDownModel4D`)

Proves `p1bStep2_flat_seam_pushOff_model`: in any 4D coordinate chart `(W, F, inv)` where
`S_child = {x² + y² ≤ 1, w = 0}` and `S_parent = {x² + y² = 1, w₁ = 0}`, pushes a single
transverse simple crossing `p = F ![1 - ε, 0, 0, 0]` of a generic cap `C` off `S_child` across
`{x² + y² = 1}` via one `radialShift4D` shear, creating **EXACTLY TWO** simple transverse crossings
`q_+, q_-` on `S_parent` (`w_+ ∈ (0, r_lim)`, `w_- ∈ (-r_lim, 0)`, `|θ_±| < π/8`) with **EXACT
OPPOSITE** nonzero `manifoldTransverseSign4D` against `(θ, t) ↦ F ![cos θ, sin θ, t, 0]`, while
preserving `dp_open`, `transverse`, `no_triple`, `discSelfInterSignSum`, collar germ, `Z_prot`,
and an open neighborhood of finite `X_forbid`!

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

section FlatSeamPushOff

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 2400000 in
/-- **Flat Seam Push-Off Model (`p1bStep2_flat_seam_pushOff_model`)**. -/
theorem p1bStep2_flat_seam_pushOff_model
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    {W : Set Euc4} {F : Euc4 → M} {inv : M → Euc4}
    (hW_open : IsOpen W) (hFW_open : IsOpen (F '' W))
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W)
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W))
    (hleft : ∀ z ∈ W, inv (F z) = z)
    (hright : ∀ y ∈ F '' W, F (inv y) = y)
    {ε r_lim : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / 100) (hrlim_pos : 0 < r_lim)
    {S_child S_parent Ω_room Z_prot O_bdy X_forbid : Set M}
    (hΩ_open : IsOpen Ω_room) (hO_open : IsOpen O_bdy) (hO_bdy : range b.map ⊆ O_bdy)
    (hO_Z : O_bdy ⊆ Z_prot) (hK_Z : K_obs ⊆ Z_prot)
    (hX_fin : X_forbid.Finite)
    (hChild_iff : ∀ z ∈ W, F z ∈ S_child ↔ z 0 ^ 2 + z 1 ^ 2 ≤ 1 ∧ z 2 = 0 ∧ z 3 = 0)
    (hParent_iff : ∀ z ∈ W, F z ∈ S_parent ↔ z 0 ^ 2 + z 1 ^ 2 = 1 ∧ z 3 = 0)
    {y₀ : ClosedD2} (hy₀_open : y₀.1 ∈ OpenD2)
    (hy₀_eq : C.disc.core y₀ = F (WithLp.toLp 2 ![1 - ε, 0, 0, 0]))
    (hy₀_uniq : ∀ v : ClosedD2, C.disc.core v = C.disc.core y₀ → v = y₀)
    (hy₀_sign : manifoldTransverseSign4D orient (discCoreMap4D C.disc)
      (fun u => F (euc2ProdToEuc4 (u, 0))) y₀.1 (WithLp.toLp 2 ![1 - ε, 0]) ≠ 0)
    (hSeg_W : ∀ x ∈ Icc (1 - 60 * ε) (1 + 60 * ε), (WithLp.toLp 2 ![x, 0, 0, 0] : Euc4) ∈ W)
    (hSeg_Ω : ∀ x ∈ Icc (1 - 60 * ε) (1 + 60 * ε), F (WithLp.toLp 2 ![x, 0, 0, 0]) ∈ Ω_room)
    (hSeg_Z : ∀ x ∈ Icc (1 - 60 * ε) (1 + 60 * ε), F (WithLp.toLp 2 ![x, 0, 0, 0]) ∉ closure Z_prot)
    (hSeg_X : ∀ x ∈ Icc (1 - 60 * ε) (1 + 60 * ε), F (WithLp.toLp 2 ![x, 0, 0, 0]) ∉ X_forbid)
    (hSeg_core : ∀ x ∈ Icc (1 - 60 * ε) (1 + 60 * ε),
      F (WithLp.toLp 2 ![x, 0, 0, 0]) ∈ range C.disc.core → x = 1 - ε)
    (h_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v)
    (h_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w) :
    let p_pt := F (WithLp.toLp 2 ![1 - ε, 0, 0, 0])
    let parentParam : Euc2 → M := fun u => F (WithLp.toLp 2 ![Real.cos (u 0), Real.sin (u 0), u 1, 0])
    ∃ (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b) (O_X : Set M)
      (y_pos y_neg : ClosedD2) (θ_pos θ_neg w_pos w_neg : ℝ),
      IsOpen O_X ∧ X_forbid ⊆ O_X ∧
      (∀ x ∉ Ω_room, Φ x = x) ∧
      (∀ x ∈ Z_prot, Φ x = x) ∧
      (∀ x ∈ O_X, Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ Ω_room ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      range C'.disc.core ∩ S_child = (range C.disc.core ∩ S_child) \ {p_pt} ∧
      y_pos.1 ∈ OpenD2 ∧ y_neg.1 ∈ OpenD2 ∧ y_pos ≠ y_neg ∧
      |θ_pos| < π / 8 ∧ |θ_neg| < π / 8 ∧
      0 < w_pos ∧ w_pos < r_lim ∧ -r_lim < w_neg ∧ w_neg < 0 ∧
      C'.disc.core y_pos = parentParam (WithLp.toLp 2 ![θ_pos, w_pos]) ∧
      C'.disc.core y_neg = parentParam (WithLp.toLp 2 ![θ_neg, w_neg]) ∧
      C'.disc.core y_pos ≠ C'.disc.core y_neg ∧
      C'.disc.core y_pos ∉ range C.disc.core ∩ S_parent ∧
      C'.disc.core y_neg ∉ range C.disc.core ∩ S_parent ∧
      (∀ v : ClosedD2, C'.disc.core v = C'.disc.core y_pos → v = y_pos) ∧
      (∀ v : ClosedD2, C'.disc.core v = C'.disc.core y_neg → v = y_neg) ∧
      range C'.disc.core ∩ S_parent =
        (range C.disc.core ∩ S_parent) ∪ {C'.disc.core y_pos, C'.disc.core y_neg} ∧
      manifoldTransverseSign4D orient (discCoreMap4D C'.disc) parentParam y_pos.1
        (WithLp.toLp 2 ![θ_pos, w_pos]) ≠ 0 ∧
      manifoldTransverseSign4D orient (discCoreMap4D C'.disc) parentParam y_neg.1
        (WithLp.toLp 2 ![θ_neg, w_neg]) =
        - manifoldTransverseSign4D orient (discCoreMap4D C'.disc) parentParam y_pos.1
            (WithLp.toLp 2 ![θ_pos, w_pos]) := by
  intro p_pt parentParam
  -- Step 1: Compact horizontal segment `L_x` and open neighborhood `O_X ⊇ X_forbid`.
  let a_x : ℝ := 1 - 60 * ε
  let b_x : ℝ := 1 + 60 * ε
  have hab_x : a_x < b_x := by dsimp [a_x, b_x]; linarith
  let segMap : ℝ → Euc4 := fun x => WithLp.toLp 2 ![x, 0, 0, 0]
  have hsegMap_cont : Continuous segMap := by
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i; exact continuous_id; exact continuous_const; exact continuous_const; exact continuous_const
  let L_x : Set Euc4 := segMap '' Icc a_x b_x
  have hLx_cpt : IsCompact L_x := isCompact_Icc.image hsegMap_cont
  have hLx_W : L_x ⊆ W := by rintro _ ⟨x, hx, rfl⟩; exact hSeg_W x hx
  have hFLx_cpt : IsCompact (F '' L_x) := hLx_cpt.image_of_continuousOn (hF_cd.continuousOn.mono hLx_W)
  have hFLx_disj_X : Disjoint (F '' L_x) X_forbid := by
    rw [disjoint_left]; rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ hX; exact hSeg_X x hx hX
  obtain ⟨O_X, hOX_open, hX_OX, hFLx_disj_clOX⟩ :=
    p1bStep2_exists_open_nhd_closure_disjoint hX_fin hFLx_cpt hFLx_disj_X
  -- Step 2: Local `w`-graph representation of `z_c := inv ∘ discCoreMap4D C.disc` near `y₀`.
  let z_c : Euc2 → Euc4 := fun u => inv (discCoreMap4D C.disc u)
  have hz0_pt : segMap (1 - ε) ∈ W := hSeg_W (1 - ε) ⟨by linarith, by linarith⟩
  have hcore_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C.disc) :=
    C.disc.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hcore_y0 : discCoreMap4D C.disc y₀.1 = p_pt := by rw [discCoreMap4D_eq_core C.disc y₀, hy₀_eq]
  have hp_FW : p_pt ∈ F '' W := ⟨segMap (1 - ε), hz0_pt, rfl⟩
  let U_zc : Set Euc2 := OpenD2 ∩ discCoreMap4D C.disc ⁻¹' (F '' W)
  have hUzc_open : IsOpen U_zc := isOpen_ball.inter (hFW_open.preimage hcore_cd.continuous)
  have hy0_Uzc : y₀.1 ∈ U_zc := ⟨hy₀_open, show discCoreMap4D C.disc y₀.1 ∈ F '' W by rw [hcore_y0]; exact hp_FW⟩
  have hzc_on : ContDiffOn ℝ ∞ z_c U_zc := fun u hu =>
    (contMDiffAt_iff_contDiffAt.mp
      ((hinv_cd.contMDiffAt (hFW_open.mem_nhds hu.2)).comp u hcore_cd.contMDiffAt)).contDiffWithinAt
  have hzc_cd : ContDiffAt ℝ ∞ z_c y₀.1 := hzc_on.contDiffAt (hUzc_open.mem_nhds hy0_Uzc)
  have hzc_y0 : z_c y₀.1 = segMap (1 - ε) := by dsimp [z_c]; rw [hcore_y0]; exact hleft _ hz0_pt
  have hF_bij : ∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) := fun z hz => by
    let e := chartAt Euc4 (F z)
    have h1 : ContDiffAt ℝ ∞ (e ∘ F) z := contMDiffAt_iff_contDiffAt.mp
      ((contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds (mem_chart_source Euc4 (F z)))).comp z
        (hF_cd.contMDiffAt (hW_open.mem_nhds hz)))
    have hinv_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (e.symm (e (F z))) := by
      rw [e.left_inv (mem_chart_source Euc4 (F z))]
      exact hinv_cd.contMDiffAt (hFW_open.mem_nhds ⟨z, hz, rfl⟩)
    have h2 : ContDiffAt ℝ ∞ (inv ∘ e.symm) (e (F z)) := contMDiffAt_iff_contDiffAt.mp
      (hinv_at.comp (e (F z)) (contMDiffOn_chart_symm.contMDiffAt
        (e.open_target.mem_nhds (e.map_source (mem_chart_source Euc4 (F z))))))
    have hev : (inv ∘ e.symm) ∘ (e ∘ F) =ᶠ[𝓝 z] id := by
      have hU : IsOpen (W ∩ F ⁻¹' e.source) := hF_cd.continuousOn.isOpen_inter_preimage hW_open e.open_source
      filter_upwards [hU.mem_nhds ⟨hz, mem_chart_source Euc4 (F z)⟩] with t ht
      change inv (e.symm (e (F t))) = t; rw [e.left_inv ht.2, hleft t ht.1]
    have hcomp := ((h2.differentiableAt (by simp)).hasFDerivAt.comp z
      (h1.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hev.symm
    have hprod : (fderiv ℝ (inv ∘ e.symm) (e (F z))).comp (fderiv ℝ (e ∘ F) z) =
        ContinuousLinearMap.id ℝ Euc4 := hcomp.fderiv.symm.trans (hasFDerivAt_id z).fderiv
    have hinj : Injective (fderiv ℝ (e ∘ F) z) := fun v₁ v₂ hEq => by
      have h := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hprod
      have h' := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hprod
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h h'
      rw [← h, hEq, h']
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hdet_w_ne : LinearMap.det (fderiv ℝ (fun u => (euc4ToEuc2Prod (z_c u)).2) y₀.1).toLinearMap ≠ 0 := by
    let β₀ : Euc2 → Euc4 := fun u => euc2ProdToEuc4 (u, 0)
    have hFα : (F ∘ z_c) =ᶠ[𝓝 y₀.1] discCoreMap4D C.disc :=
      Filter.eventually_of_mem (hUzc_open.mem_nhds hy0_Uzc) fun u hu => hright _ hu.2
    have hEq_z : z_c y₀.1 = β₀ (WithLp.toLp 2 ![1 - ε, 0]) := by rw [hzc_y0]; ext i; fin_cases i <;> rfl
    have hsign_eq : manifoldTransverseSign4D orient (F ∘ z_c) (F ∘ β₀) y₀.1 (WithLp.toLp 2 ![1 - ε, 0]) =
        manifoldTransverseSign4D orient (discCoreMap4D C.disc) (fun u => F (euc2ProdToEuc4 (u, 0)))
          y₀.1 (WithLp.toLp 2 ![1 - ε, 0]) :=
      p1bStep2_manifoldTransverseSign4D_congr_nhds orient hFα EventuallyEq.rfl
    have htr_ne : transverseSign (show 2 + 2 = 4 by norm_num) z_c β₀ y₀.1 (WithLp.toLp 2 ![1 - ε, 0]) ≠ 0 := by
      intro h0
      have hβ_da : DifferentiableAt ℝ β₀ (WithLp.toLp 2 ![1 - ε, 0]) :=
        (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _
      have hfac := p1bStep2_manifoldTransverseSign4D_comp_emb orient hW_open hF_cd
        (hzc_cd.differentiableAt (by simp)) hβ_da hEq_z (hzc_y0 ▸ hz0_pt) (hF_bij _ (hzc_y0 ▸ hz0_pt))
      rw [hsign_eq, h0, mul_zero] at hfac
      exact hy₀_sign hfac
    have hdet4_ne : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) z_c β₀ y₀.1
        (WithLp.toLp 2 ![1 - ε, 0])).toLinearMap ≠ 0 := fun h0 => htr_ne (by simp [transverseSign, h0])
    intro hdet2_zero
    have hker_nt : ∃ v : Euc2, v ≠ 0 ∧ fderiv ℝ (fun u => (euc4ToEuc2Prod (z_c u)).2) y₀.1 v = 0 := by
      by_contra hno; push Not at hno
      have hinj : Injective (fderiv ℝ (fun u => (euc4ToEuc2Prod (z_c u)).2) y₀.1).toLinearMap := by
        rw [injective_iff_map_eq_zero]; intro v hv; by_contra hne; exact hno v hne hv
      exact p1bStep2_det_ne_zero_of_bijective ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩ hdet2_zero
    obtain ⟨v, hv_ne, hv_ker⟩ := hker_nt
    let v1 : Euc2 := -(euc4ToEuc2Prod (fderiv ℝ z_c y₀.1 v)).1
    let ξ : Euc4 := inlEuc (show 2 + 2 = 4 by norm_num) v + inrEuc (show 2 + 2 = 4 by norm_num) v1
    have hpl : projLeft (show 2 + 2 = 4 by norm_num) ξ = v := by
      simp [ξ, projLeft_inlEuc, projLeft_inrEuc]
    have hpr : projRight (show 2 + 2 = 4 by norm_num) ξ = v1 := by
      simp [ξ, projRight_inlEuc, projRight_inrEuc]
    have hξ_ne : ξ ≠ 0 := fun h0 => hv_ne (by rw [← hpl, h0, map_zero])
    have hβ_lin : fderiv ℝ β₀ (WithLp.toLp 2 ![1 - ε, 0]) =
        euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2) :=
      (euc2ProdToEuc4CLM.hasFDerivAt.comp _ ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))).fderiv
    have hmap0 : transverseDiffMap (show 2 + 2 = 4 by norm_num) z_c β₀ y₀.1 (WithLp.toLp 2 ![1 - ε, 0]) ξ = 0 := by
      change fderiv ℝ z_c y₀.1 (projLeft _ ξ) + fderiv ℝ β₀ _ (projRight _ ξ) = 0
      rw [hpl, hpr, hβ_lin]
      have hw0 : (euc4ToEuc2Prod (fderiv ℝ z_c y₀.1 v)).2 = 0 := by
        have hcomp : fderiv ℝ (fun u => (euc4ToEuc2Prod (z_c u)).2) y₀.1 =
            euc4SndCLM.comp (fderiv ℝ z_c y₀.1) :=
          (euc4SndCLM.hasFDerivAt.comp y₀.1 (hzc_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
        change (euc4SndCLM.comp (fderiv ℝ z_c y₀.1)) v = 0; rwa [← hcomp]
      ext i; fin_cases i
      · change (fderiv ℝ z_c y₀.1 v) 0 + (-(fderiv ℝ z_c y₀.1 v) 0) = 0; ring
      · change (fderiv ℝ z_c y₀.1 v) 1 + (-(fderiv ℝ z_c y₀.1 v) 1) = 0; ring
      · have h2 := congrArg (fun q : Euc2 => q 0) hw0
        simpa [euc4ToEuc2Prod, euc2ProdToEuc4CLM, euc2ProdToEuc4] using h2
      · have h3 := congrArg (fun q : Euc2 => q 1) hw0
        simpa [euc4ToEuc2Prod, euc2ProdToEuc4CLM, euc2ProdToEuc4] using h3
    -- `transverseDiffMap` has nontrivial kernel `ξ ≠ 0`, so `M.adjugate * M = M.det • 1` forces `det = 0`!
    let T4 := (transverseDiffMap (show 2 + 2 = 4 by norm_num) z_c β₀ y₀.1 (WithLp.toLp 2 ![1 - ε, 0])).toLinearMap
    let b4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let M4 := LinearMap.toMatrix b4 b4 T4
    have hmul0 : M4.mulVec (b4.repr ξ) = 0 := by
      have h1 := LinearMap.toMatrix_mulVec_repr b4 b4 T4 ξ
      change M4.mulVec (b4.repr ξ) = (b4.repr (T4 ξ) : Fin 4 → ℝ) at h1
      rw [h1, show T4 ξ = 0 from hmap0, map_zero]; rfl
    have hdet0 : M4.det • (b4.repr ξ : Fin 4 → ℝ) = 0 := by
      calc M4.det • (b4.repr ξ : Fin 4 → ℝ) = (M4.det • (1 : Matrix (Fin 4) (Fin 4) ℝ)).mulVec (b4.repr ξ) := by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = (M4.adjugate * M4).mulVec (b4.repr ξ) := by rw [Matrix.adjugate_mul]
        _ = M4.adjugate.mulVec (M4.mulVec (b4.repr ξ)) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hmul0, Matrix.mulVec_zero]
    have hrepr_ne : (b4.repr ξ : Fin 4 → ℝ) ≠ 0 := fun h0 =>
      hξ_ne (b4.repr.injective (Finsupp.ext fun i => congrFun h0 i))
    have hMdet0 : M4.det = 0 := (smul_eq_zero.mp hdet0).resolve_right hrepr_ne
    rw [← LinearMap.det_toMatrix b4] at hdet4_ne
    exact hdet4_ne hMdet0
  obtain ⟨ρ_u, r_max, h_inv, hρu_pos, hrmax_pos, hBρu_Uzc, hh_cd, hh0, hh_in, hh_left, hh_det⟩ :=
    p1bStep2_local_w_graph hUzc_open hy0_Uzc hzc_on (by rw [hzc_y0]; ext i; fin_cases i <;> rfl) hdet_w_ne
  -- Step 3: Compactness away from `ball y₀.1 ρ_u` gives uniform tube thickness `δ_tube > 0` around `L_x`!
  let K_far : Set Euc2 := ClosedD2 \ ball y₀.1 ρ_u
  have hKfar_cpt : IsCompact K_far := (isCompact_closedBall (0 : Euc2) 1).diff isOpen_ball
  have hCfar_cpt : IsCompact (discCoreMap4D C.disc '' K_far) := hKfar_cpt.image hcore_cd.continuous
  have hFLx_disj_Cfar : Disjoint (F '' L_x) (discCoreMap4D C.disc '' K_far) := by
    rw [disjoint_left]
    rintro y ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨u, hu, hCu⟩
    have hmem : F (segMap x) ∈ range C.disc.core := ⟨⟨u, hu.1⟩, (discCoreMap4D_eq_core C.disc ⟨u, hu.1⟩).symm.trans hCu⟩
    have hx_eq : x = 1 - ε := hSeg_core x hx hmem
    have hv_eq : (⟨u, hu.1⟩ : ClosedD2) = y₀ := hy₀_uniq ⟨u, hu.1⟩
      ((discCoreMap4D_eq_core C.disc ⟨u, hu.1⟩).symm.trans (hCu.trans (by rw [hx_eq, hy₀_eq])))
    exact hu.2 (by rw [show u = y₀.1 from congrArg Subtype.val hv_eq]; exact mem_ball_self hρu_pos)
  let G_amb : Set M := F '' W ∩ Ω_room ∩ (closure Z_prot)ᶜ ∩ (closure O_X)ᶜ ∩ (discCoreMap4D C.disc '' K_far)ᶜ
  have hGamb_open : IsOpen G_amb :=
    (((hFW_open.inter hΩ_open).inter isClosed_closure.isOpen_compl).inter
      isClosed_closure.isOpen_compl).inter hCfar_cpt.isClosed.isOpen_compl
  let U_tube : Set Euc4 := W ∩ F ⁻¹' G_amb
  have hUtube_open : IsOpen U_tube := hF_cd.continuousOn.isOpen_inter_preimage hW_open hGamb_open
  have hLx_Utube : L_x ⊆ U_tube := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hSeg_W x hx, ⟨⟨⟨⟨⟨segMap x, hSeg_W x hx, rfl⟩, hSeg_Ω x hx⟩, hSeg_Z x hx⟩, ?_⟩, ?_⟩⟩
    · exact fun hcl => disjoint_left.mp hFLx_disj_clOX ⟨segMap x, ⟨x, hx, rfl⟩, rfl⟩ hcl
    · exact fun hcf => disjoint_left.mp hFLx_disj_Cfar ⟨segMap x, ⟨x, hx, rfl⟩, rfl⟩ hcf
  obtain ⟨δ_tube, hδt_pos, hδt_sub⟩ := hLx_cpt.exists_thickening_subset_open hUtube_open hLx_Utube
  -- Step 4: Graph functions `X, Y` on `ball 0 r_max`, `M_xy`, and exact root analysis via `p1bStep2_seamPush_root_analysis`!
  let X : Euc2 → ℝ := fun v => (z_c (h_inv v)) 0
  let Y : Euc2 → ℝ := fun v => (z_c (h_inv v)) 1
  have hXY_cd : ContDiffOn ℝ ∞ (fun v => z_c (h_inv v)) (ball (0 : Euc2) r_max) :=
    hzc_on.comp hh_cd fun v hv => hBρu_Uzc (hh_in v hv).1
  have hX_cd : ContDiffOn ℝ ∞ X (ball 0 r_max) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp_contDiffOn hXY_cd
  have hY_cd : ContDiffOn ℝ ∞ Y (ball 0 r_max) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.comp_contDiffOn hXY_cd
  have hX0 : X 0 = 1 - ε := by dsimp [X]; rw [hh0, hzc_y0]; rfl
  have hY0 : Y 0 = 0 := by dsimp [Y]; rw [hh0, hzc_y0]; rfl
  have hDX_cont : ContinuousOn (fun v => ‖fderiv ℝ X v‖) (closedBall (0 : Euc2) (r_max / 2)) :=
    (((hX_cd.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn (by simp)).congr fun v hv =>
      (fderivWithin_of_isOpen isOpen_ball hv).symm).mono (Metric.closedBall_subset_ball (half_lt_self hrmax_pos))).norm
  have hDY_cont : ContinuousOn (fun v => ‖fderiv ℝ Y v‖) (closedBall (0 : Euc2) (r_max / 2)) :=
    (((hY_cd.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn (by simp)).congr fun v hv =>
      (fderivWithin_of_isOpen isOpen_ball hv).symm).mono (Metric.closedBall_subset_ball (half_lt_self hrmax_pos))).norm
  obtain ⟨BX, hBX⟩ := (isCompact_closedBall (0 : Euc2) (r_max / 2)).exists_bound_of_continuousOn hDX_cont
  obtain ⟨BY, hBY⟩ := (isCompact_closedBall (0 : Euc2) (r_max / 2)).exists_bound_of_continuousOn hDY_cont
  let M_xy : ℝ := max 1 (max BX BY)
  have hMxy_pos : 0 < M_xy := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let r_s : ℝ := min (δ_tube / 4) (ε / 2)
  have hrs_pos : 0 < r_s := lt_min (by positivity) (by positivity)
  have hrs_le_dt : r_s ≤ δ_tube / 4 := min_le_left _ _
  obtain ⟨r_out, w_pos, w_neg, θ_pos, θ_neg, hrout_pos, hrout_le_rm2, hrout_le_dt, hrout_le_rlim, _,
      hXY_close, hwpos_pos, hwpos_lt, hwneg_gt, hwneg_neg, hθpos_lt, hθneg_lt,
      hcos_pos, hsin_pos, hcos_neg, hsin_neg, hg_root_iff, hdg_pos_neg, hdg_neg_pos⟩ :=
    p1bStep2_seamPush_root_analysis hε_pos hε_lt hrmax_pos hMxy_pos hrlim_pos hrs_pos hδt_pos
      hX_cd hY_cd hX0 hY0
      (fun v hv => by have h := hBX v hv; rw [Real.norm_of_nonneg (norm_nonneg _)] at h; exact h.trans ((le_max_left _ _).trans (le_max_right _ _)))
      (fun v hv => by have h := hBY v hv; rw [Real.norm_of_nonneg (norm_nonneg _)] at h; exact h.trans ((le_max_right _ _).trans (le_max_right _ _)))
  let r_in : ℝ := r_out / 2
  have hrin_pos : 0 < r_in := half_pos hrout_pos
  have hrio : r_in < r_out := half_lt_self hrout_pos
  have hden_pos : 0 < r_out ^ 2 - r_in ^ 2 := by dsimp [r_in]; nlinarith only [hrout_pos]
  let xTil : Euc2 → ℝ := fun v => X v + 2 * ε *
    Real.smoothTransition ((r_out ^ 2 - (v 0 ^ 2 + v 1 ^ 2)) / (r_out ^ 2 - r_in ^ 2))
  let e0 : Euc2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have hnorm_t0 (t : ℝ) : ‖(WithLp.toLp 2 ![t, (0 : ℝ)] : Euc2)‖ = |t| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.sqrt_sq_eq_abs]
  -- Step 5: Build the single-step `radialShift4D` diffeomorphism `Φ` and transport `C`!
  let K_box : Set Euc4 := {z : Euc4 | z 0 ∈ Icc a_x b_x ∧ z 1 ∈ Icc (-r_s) r_s ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_out}
  let B_box : Set Euc4 := {z : Euc4 | z 0 ∈ Ioo a_x b_x ∧ z 1 ∈ Ioo (-r_s) r_s ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out}
  have hKbox_Utube : K_box ⊆ U_tube := fun z ⟨h0, h1, hw⟩ => by
    refine hδt_sub (Metric.mem_thickening_iff.mpr ⟨segMap (z 0), ⟨z 0, h0, rfl⟩, ?_⟩)
    rw [dist_eq_norm]
    have hsq : ‖z - segMap (z 0)‖ ^ 2 < δ_tube ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have h23 : z 2 ^ 2 + z 3 ^ 2 = ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by rw [euc2_norm_sq_expand]; simp [euc4ToEuc2Prod]
      have hy2 : z 1 ^ 2 ≤ (δ_tube / 4) ^ 2 := by
        have ha : |z 1| ≤ δ_tube / 4 := (abs_le.mpr h1).trans hrs_le_dt
        rw [← sq_abs]; nlinarith only [ha, abs_nonneg (z 1)]
      have hw2 : z 2 ^ 2 + z 3 ^ 2 ≤ (δ_tube / 4) ^ 2 := by
        rw [h23]; nlinarith only [hw, hrout_le_dt, norm_nonneg (euc4ToEuc2Prod z).2]
      simp only [PiLp.sub_apply, segMap, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        sub_self, sub_zero, Real.norm_eq_abs, sq_abs]
      nlinarith only [hy2, hw2, hδt_pos]
    nlinarith only [hsq, norm_nonneg (z - segMap (z 0)), hδt_pos]
  have hKbox_W : K_box ⊆ W := hKbox_Utube.trans inter_subset_left
  have hKbox_cpt : IsCompact K_box := by
    let S_prod : Set (Euc2 × Euc2) :=
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm '' Set.pi Set.univ (fun i : Fin 2 =>
        match i with | ⟨0, _⟩ => Icc a_x b_x | ⟨1, _⟩ => Icc (-r_s) r_s)) ×ˢ closedBall (0 : Euc2) r_out
    have hEq : K_box = euc2ProdToEuc4 '' S_prod := by
      ext z; constructor
      · rintro ⟨h0, h1, hw⟩
        refine ⟨euc4ToEuc2Prod z, ⟨⟨fun i => (euc4ToEuc2Prod z).1 i, fun i _ => ?_, by ext i; rfl⟩,
          mem_closedBall_zero_iff.mpr hw⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
        fin_cases i; exact h0; exact h1
      · rintro ⟨⟨u, w⟩, ⟨⟨v, hv, rfl⟩, hw⟩, rfl⟩
        exact ⟨hv 0 (mem_univ _), hv 1 (mem_univ _), by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp hw⟩
    rw [hEq]
    exact (((isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous).prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous
  let ψ : Euc4 → Euc4 := radialShift4D a_x b_x r_s r_in r_out (2 * ε)
  have hψ_diffeo : Function.Bijective ψ ∧ ∀ z : Euc4, Function.Bijective (fderiv ℝ ψ z) := by
    refine radialShift4D_is_diffeo hab_x hrs_pos hrin_pos.le hrio
      (Cb := 30 / (b_x - a_x)) (fun t => p1bStep2_smoothBoxBump1D_deriv_le hab_x t) ?_
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * ε), show b_x - a_x = 120 * ε by dsimp [a_x, b_x]; ring]
    have hEq : 2 * ε * (30 / (120 * ε)) = 1 / 2 := by field_simp [hε_pos.ne']; ring
    linarith only [hEq]
  obtain ⟨ψ_inv, hψinv_cd, hψ_left, hψ_right⟩ :=
    exists_global_contDiff_inv_euc4 (contDiff_radialShift4D a_x b_x r_s r_in r_out (2 * ε))
      hψ_diffeo.1 hψ_diffeo.2
  have hψ_id_K : ∀ z, z ∉ K_box → ψ z = z := fun z hz =>
    radialShift4D_eq_id_outside hab_x hrs_pos hrin_pos.le hrio fun h =>
      hz ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2.1, h.2.2.le⟩
  obtain ⟨Φ, hΦ_F, _, hΦ_out_K⟩ := SmoothDiffeo4D.ofOpenEmb hW_open hKbox_cpt hKbox_W
    hFW_open hF_cd hinv_cd hleft hright ψ ψ_inv
    (contDiff_radialShift4D a_x b_x r_s r_in r_out (2 * ε)) hψinv_cd hψ_left hψ_right hψ_id_K
  have hΦ_fix_B : ∀ x : M, x ∉ F '' B_box → Φ x = x := fun x hx => by
    by_cases hFW : x ∈ F '' W
    · rcases hFW with ⟨z, hz, rfl⟩
      rw [hΦ_F z hz]; dsimp only [ψ]
      rw [radialShift4D_eq_id_outside hab_x hrs_pos hrin_pos.le hrio (fun h => hx ⟨z, h, rfl⟩)]
    · exact hΦ_out_K x (fun h => hFW (image_mono hKbox_W h))
  have hFB_sub_G : F '' B_box ⊆ G_amb := by
    rintro _ ⟨z, hz, rfl⟩; exact (hKbox_Utube ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2.1, hz.2.2.le⟩).2
  have hΦ_out_Ω : ∀ x ∉ Ω_room, Φ x = x := fun x hx => hΦ_fix_B x fun hB => hx (hFB_sub_G hB).1.1.1.2
  have hΦ_Z : ∀ x ∈ Z_prot, Φ x = x := fun x hx => hΦ_fix_B x fun hB => (hFB_sub_G hB).1.1.2 (subset_closure hx)
  have hΦ_OX : ∀ x ∈ O_X, Φ x = x := fun x hx => hΦ_fix_B x fun hB => (hFB_sub_G hB).1.2 (subset_closure hx)
  have hΦ_K : Disjoint (Φ '' range C.disc.framing) K_obs := by
    rw [disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hK
    have hyK : y ∈ K_obs := by rwa [Φ.injective (hΦ_Z (Φ y) (hK_Z hK))] at hK
    exact disjoint_left.mp C.disc.disjoint_K hy hyK
  have hΦ_bdy : ∀ p : attachingRegion, Φ (b.map p) = b.map p := fun p =>
    hΦ_Z (b.map p) (hO_Z (hO_bdy (mem_range_self p)))
  let C' := C.mapDiffeoRel Φ hΦ_K hΦ_bdy
  obtain ⟨hdp', htr', hnt', hsi', hgerm'⟩ :=
    l4Disk_mapDiffeoRel_preserves_invariants_of_openId orient C Φ hΦ_K hΦ_bdy hO_open hO_bdy
      (fun x hx => hΦ_Z x (hO_Z hx)) h_dp_open h_tr h_no_triple
  have hIm' := C.mapDiffeoRel_image_eq Φ hΦ_K hΦ_bdy
  have hΦ_B_iff : ∀ y : M, Φ y ∈ F '' B_box ↔ y ∈ F '' B_box := fun y => by
    constructor
    · intro h; by_contra hny; exact hny (by rwa [hΦ_fix_B y hny] at h)
    · intro hy; rcases hy with ⟨z, hz, rfl⟩
      have hzW : z ∈ W := hKbox_W ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2.1, hz.2.2.le⟩
      rw [hΦ_F z hzW]
      refine ⟨ψ z, ?_, rfl⟩
      by_contra hψz
      have h1 : ψ (ψ z) = ψ z := radialShift4D_eq_id_outside hab_x hrs_pos hrin_pos.le hrio hψz
      exact hψz (by rw [hψ_diffeo.1.1 h1]; exact hz)
  have hFr_sub : range C'.disc.framing ⊆ range C.disc.framing ∪ Ω_room := by
    rw [hIm'.1]; rintro _ ⟨y, hy, rfl⟩
    by_cases hB : y ∈ F '' B_box
    · right; exact (hFB_sub_G ((hΦ_B_iff y).mpr hB)).1.1.1.2
    · left; rwa [hΦ_fix_B y hB]
  -- Step 6: Exact `B_box` correspondence for `C` and `C'`!
  have hsnd_toLp (a b : ℝ) (v : Euc2) :
      (euc4ToEuc2Prod (WithLp.toLp 2 ![a, b, v 0, v 1])).2 = v := by ext i; fin_cases i <;> rfl
  have hα_in_B : ∀ v : Euc2, ‖v‖ < r_out → (WithLp.toLp 2 ![xTil v, Y v, v 0, v 1] : Euc4) ∈ B_box := fun v hv => by
    have hcl := hXY_close v (mem_closedBall_zero_iff.mpr hv.le)
    have hXc := abs_lt.mp hcl.1
    have hYc := abs_le.mp hcl.2.2
    have hφ0 := Real.smoothTransition.nonneg ((r_out ^ 2 - (v 0 ^ 2 + v 1 ^ 2)) / (r_out ^ 2 - r_in ^ 2))
    have hφ1 := Real.smoothTransition.le_one ((r_out ^ 2 - (v 0 ^ 2 + v 1 ^ 2)) / (r_out ^ 2 - r_in ^ 2))
    refine ⟨⟨by change a_x < xTil v; dsimp [xTil, a_x]; nlinarith only [hXc.1, hφ0, hε_pos],
      by change xTil v < b_x; dsimp [xTil, b_x]; nlinarith only [hXc.2, hφ1, hε_pos]⟩,
      ⟨by change -r_s < Y v; linarith only [hYc.1, hrs_pos], by change Y v < r_s; linarith only [hYc.2, hrs_pos]⟩,
      by rw [hsnd_toLp]; exact hv⟩
  have hXY_in_B : ∀ v : Euc2, ‖v‖ < r_out → (WithLp.toLp 2 ![X v, Y v, v 0, v 1] : Euc4) ∈ B_box := fun v hv => by
    have hcl := hXY_close v (mem_closedBall_zero_iff.mpr hv.le)
    have hXc := abs_lt.mp hcl.1
    have hYc := abs_le.mp hcl.2.2
    refine ⟨⟨by change a_x < X v; dsimp [a_x]; linarith only [hXc.1, hε_pos],
      by change X v < b_x; dsimp [b_x]; linarith only [hXc.2, hε_pos]⟩,
      ⟨by change -r_s < Y v; linarith only [hYc.1, hrs_pos], by change Y v < r_s; linarith only [hYc.2, hrs_pos]⟩,
      by rw [hsnd_toLp]; exact hv⟩
  have hBbox_W : B_box ⊆ W := fun z hz => hKbox_W ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2.1, hz.2.2.le⟩
  have hcore_in_B : ∀ u : ClosedD2, C.disc.core u ∈ F '' B_box →
      ∃ v : Euc2, ‖v‖ < r_out ∧ u.1 = h_inv v ∧
        C.disc.core u = F (WithLp.toLp 2 ![X v, Y v, v 0, v 1]) ∧
        C'.disc.core u = F (WithLp.toLp 2 ![xTil v, Y v, v 0, v 1]) := fun u huB => by
    have hu_in_ball : u.1 ∈ ball y₀.1 ρ_u := by
      by_contra hnot
      exact (hFB_sub_G huB).2 ⟨u.1, ⟨u.2, hnot⟩, discCoreMap4D_eq_core C.disc u⟩
    rcases huB with ⟨z, hzB, hzEq⟩
    have hzW : z ∈ W := hBbox_W hzB
    have hzc_eq : z_c u.1 = z := by dsimp [z_c]; rw [discCoreMap4D_eq_core C.disc u, ← hzEq, hleft z hzW]
    let v : Euc2 := (euc4ToEuc2Prod z).2
    have hv_lt : ‖v‖ < r_out := hzB.2.2
    have hv_lt_rmax : ‖(euc4ToEuc2Prod (z_c u.1)).2‖ < r_max := by
      rw [hzc_eq]; exact lt_of_lt_of_le hv_lt (hrout_le_rm2.trans (half_le_self hrmax_pos.le))
    have hu_eq : u.1 = h_inv v := by have h1 := hh_left u.1 hu_in_ball hv_lt_rmax; rw [hzc_eq] at h1; exact h1.symm
    have hz_repr : z = WithLp.toLp 2 ![X v, Y v, v 0, v 1] := by
      ext i; fin_cases i
      · dsimp [X]; rw [← hu_eq, hzc_eq]
      · dsimp [Y]; rw [← hu_eq, hzc_eq]
      · rfl
      · rfl
    have hcl := hXY_close v (mem_closedBall_zero_iff.mpr hv_lt.le)
    have hX_1 : smoothBoxBump1D a_x b_x (X v) = 1 :=
      smoothBoxBump1D_eq_one_of_mem hab_x (by dsimp [a_x, b_x]; linarith [(abs_lt.mp hcl.1).1])
        (by dsimp [a_x, b_x]; linarith [(abs_lt.mp hcl.1).2])
    have hY_1 : smoothBoxBump1D (-r_s) r_s (Y v) = 1 :=
      smoothBoxBump1D_eq_one_of_mem (by linarith) (by linarith [(abs_le.mp hcl.2.2).1]) (by linarith [(abs_le.mp hcl.2.2).2])
    refine ⟨v, hv_lt, hu_eq, by rw [← hzEq, hz_repr], ?_⟩
    change Φ (C.disc.core u) = _
    rw [← hzEq, hΦ_F z hzW, hz_repr]
    congr 1; unfold ψ radialShift4D
    simp only [xTil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, hX_1, hY_1, mul_one]
  have hv_to_B : ∀ v : Euc2, ‖v‖ < r_out →
      ∃ u : ClosedD2, u.1 = h_inv v ∧ u.1 ∈ OpenD2 ∧ C.disc.core u ∈ F '' B_box ∧
        C'.disc.core u = F (WithLp.toLp 2 ![xTil v, Y v, v 0, v 1]) := fun v hv => by
    have hv_rmax : v ∈ ball (0 : Euc2) r_max := mem_ball_zero_iff.mpr
      (lt_of_lt_of_le hv (hrout_le_rm2.trans (half_le_self hrmax_pos.le)))
    have hh_Uzc := hBρu_Uzc (hh_in v hv_rmax).1
    let u : ClosedD2 := ⟨h_inv v, Metric.ball_subset_closedBall hh_Uzc.1⟩
    have hzv_eq : z_c (h_inv v) = WithLp.toLp 2 ![X v, Y v, v 0, v 1] := by
      have hwv := (hh_in v hv_rmax).2
      ext i; fin_cases i
      · rfl
      · rfl
      · exact congrArg (fun q : Euc2 => q 0) hwv
      · exact congrArg (fun q : Euc2 => q 1) hwv
    have hcl := hXY_close v (mem_closedBall_zero_iff.mpr hv.le)
    have hzB : z_c (h_inv v) ∈ B_box := by rw [hzv_eq]; exact hXY_in_B v hv
    have hu_core : C.disc.core u = F (z_c (h_inv v)) := by
      rw [← discCoreMap4D_eq_core C.disc u]; exact (hright _ hh_Uzc.2).symm
    have hX_1 : smoothBoxBump1D a_x b_x (X v) = 1 :=
      smoothBoxBump1D_eq_one_of_mem hab_x (by dsimp [a_x, b_x]; linarith [(abs_lt.mp hcl.1).1])
        (by dsimp [a_x, b_x]; linarith [(abs_lt.mp hcl.1).2])
    have hY_1 : smoothBoxBump1D (-r_s) r_s (Y v) = 1 :=
      smoothBoxBump1D_eq_one_of_mem (by linarith) (by linarith [(abs_le.mp hcl.2.2).1]) (by linarith [(abs_le.mp hcl.2.2).2])
    refine ⟨u, rfl, hh_Uzc.1, ⟨z_c (h_inv v), hzB, hu_core.symm⟩, ?_⟩
    change Φ (C.disc.core u) = _
    rw [hu_core, hΦ_F _ (hBbox_W hzB), hzv_eq]
    congr 1; unfold ψ radialShift4D
    simp only [xTil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, hX_1, hY_1, mul_one]
  -- Step 7: Construct `y_pos, y_neg`, verify `S_child` & `S_parent` intersections!
  let v_pos : Euc2 := WithLp.toLp 2 ![w_pos, 0]
  let v_neg : Euc2 := WithLp.toLp 2 ![w_neg, 0]
  have hwpos_abs : |w_pos| < r_out := by rw [abs_of_pos hwpos_pos]; exact hwpos_lt
  have hwneg_abs : |w_neg| < r_out := by rw [abs_of_neg hwneg_neg]; linarith only [hwneg_gt]
  obtain ⟨y_pos, hypos_h, hypos_open, hypos_inB, hypos_C'⟩ := hv_to_B v_pos (by rw [hnorm_t0]; exact hwpos_abs)
  obtain ⟨y_neg, hyneg_h, hyneg_open, hyneg_inB, hyneg_C'⟩ := hv_to_B v_neg (by rw [hnorm_t0]; exact hwneg_abs)
  have hzp_eq : (WithLp.toLp 2 ![xTil v_pos, Y v_pos, v_pos 0, v_pos 1] : Euc4) =
      WithLp.toLp 2 ![Real.cos θ_pos, Real.sin θ_pos, w_pos, 0] := by
    ext i; fin_cases i; exact hcos_pos.symm; exact hsin_pos.symm; rfl; rfl
  have hzn_eq : (WithLp.toLp 2 ![xTil v_neg, Y v_neg, v_neg 0, v_neg 1] : Euc4) =
      WithLp.toLp 2 ![Real.cos θ_neg, Real.sin θ_neg, w_neg, 0] := by
    ext i; fin_cases i; exact hcos_neg.symm; exact hsin_neg.symm; rfl; rfl
  have hypos_eq_par : C'.disc.core y_pos = parentParam (WithLp.toLp 2 ![θ_pos, w_pos]) := by
    rw [hypos_C', hzp_eq]; rfl
  have hyneg_eq_par : C'.disc.core y_neg = parentParam (WithLp.toLp 2 ![θ_neg, w_neg]) := by
    rw [hyneg_C', hzn_eq]; rfl
  have hq_in_B_pos : C'.disc.core y_pos ∈ F '' B_box := (hΦ_B_iff _).mpr hypos_inB
  have hq_in_B_neg : C'.disc.core y_neg ∈ F '' B_box := (hΦ_B_iff _).mpr hyneg_inB
  have hzp_W : (WithLp.toLp 2 ![Real.cos θ_pos, Real.sin θ_pos, w_pos, 0] : Euc4) ∈ W :=
    hzp_eq ▸ hBbox_W (hα_in_B v_pos (by rw [hnorm_t0]; exact hwpos_abs))
  have hzn_W : (WithLp.toLp 2 ![Real.cos θ_neg, Real.sin θ_neg, w_neg, 0] : Euc4) ∈ W :=
    hzn_eq ▸ hBbox_W (hα_in_B v_neg (by rw [hnorm_t0]; exact hwneg_abs))
  have hq_ne : C'.disc.core y_pos ≠ C'.disc.core y_neg := fun hEq => by
    rw [hypos_eq_par, hyneg_eq_par] at hEq
    have hinv := congrArg (fun q : Euc4 => q 2) ((hleft _ hzp_W).symm.trans ((congrArg inv hEq).trans (hleft _ hzn_W)))
    change w_pos = w_neg at hinv; linarith only [hinv, hwpos_pos, hwneg_neg]
  have hy_ne : y_pos ≠ y_neg := fun h => hq_ne (congrArg C'.disc.core h)
  have hC_disj_parent_B : ∀ y ∈ range C.disc.core ∩ S_parent, y ∉ F '' B_box := by
    rintro y ⟨⟨u, rfl⟩, hyP⟩ huB
    obtain ⟨v, hv_lt, _, hCu, _⟩ := hcore_in_B u huB
    have hcl := hXY_close v (mem_closedBall_zero_iff.mpr hv_lt.le)
    have hP := (hParent_iff _ (hBbox_W (hXY_in_B v hv_lt))).mp (hCu ▸ hyP)
    change X v ^ 2 + Y v ^ 2 = 1 ∧ v 1 = 0 at hP
    nlinarith only [hP.1, (abs_lt.mp hcl.1).1, (abs_lt.mp hcl.1).2, (abs_lt.mp hcl.2.1).1, (abs_lt.mp hcl.2.1).2, hε_pos, hε_lt]
  have hChild_eq : range C'.disc.core ∩ S_child = (range C.disc.core ∩ S_child) \ {p_pt} := by
    ext y; constructor
    · rintro ⟨⟨u, rfl⟩, hyC⟩
      by_cases huB : C.disc.core u ∈ F '' B_box
      · exfalso
        obtain ⟨v, hv_lt, _, _, hC'u⟩ := hcore_in_B u huB
        have hCh := (hChild_iff _ (hBbox_W (hα_in_B v hv_lt))).mp (hC'u ▸ hyC)
        change xTil v ^ 2 + Y v ^ 2 ≤ 1 ∧ v 0 = 0 ∧ v 1 = 0 at hCh
        have hv0 : v = 0 := by ext i; fin_cases i; exact hCh.2.1; exact hCh.2.2
        have hgt : 1 < xTil v := by
          rw [hv0]; dsimp only [xTil]; rw [hX0]
          have h1 : Real.smoothTransition ((r_out ^ 2 - (0 ^ 2 + 0 ^ 2)) / (r_out ^ 2 - r_in ^ 2)) = 1 :=
            Real.smoothTransition.one_of_one_le ((one_le_div hden_pos).mpr (by nlinarith only [hrin_pos]))
          simp only [PiLp.zero_apply, h1, mul_one]; linarith only [hε_pos]
        nlinarith only [hCh.1, hgt, sq_nonneg (Y v)]
      · have hfix : C'.disc.core u = C.disc.core u := hΦ_fix_B _ huB
        refine ⟨⟨⟨u, hfix.symm⟩, hyC⟩, fun hEq => huB ?_⟩
        rw [← hfix, hEq]
        refine ⟨segMap (1 - ε), ⟨⟨by change a_x < 1 - ε; dsimp [a_x]; linarith only [hε_pos],
          by change 1 - ε < b_x; dsimp [b_x]; linarith only [hε_pos]⟩,
          ⟨by change -r_s < 0; linarith only [hrs_pos], by change (0 : ℝ) < r_s; linarith only [hrs_pos]⟩, ?_⟩, rfl⟩
        have h0s : (euc4ToEuc2Prod (segMap (1 - ε))).2 = 0 := by ext i; fin_cases i <;> rfl
        rw [h0s, norm_zero]; exact hrout_pos
    · rintro ⟨⟨⟨u, rfl⟩, hyC⟩, hne⟩
      have huB : C.disc.core u ∉ F '' B_box := fun hB => by
        obtain ⟨v, hv_lt, _, hCu, _⟩ := hcore_in_B u hB
        have hCh := (hChild_iff _ (hBbox_W (hXY_in_B v hv_lt))).mp (hCu ▸ hyC)
        change X v ^ 2 + Y v ^ 2 ≤ 1 ∧ v 0 = 0 ∧ v 1 = 0 at hCh
        have hv0 : v = 0 := by ext i; fin_cases i; exact hCh.2.1; exact hCh.2.2
        apply hne; rw [hCu, hv0, hX0, hY0]; rfl
      exact ⟨⟨u, hΦ_fix_B _ huB⟩, hyC⟩
  have hParent_pre : ∀ u : ClosedD2, C'.disc.core u ∈ F '' B_box → C'.disc.core u ∈ S_parent →
      u = y_pos ∨ u = y_neg := fun u huB' huP => by
    obtain ⟨v, hv_lt, hu_h, _, hC'u⟩ := hcore_in_B u ((hΦ_B_iff _).mp huB')
    have hP := (hParent_iff _ (hBbox_W (hα_in_B v hv_lt))).mp (hC'u ▸ huP)
    change xTil v ^ 2 + Y v ^ 2 = 1 ∧ v 1 = 0 at hP
    have hv_eq : v = WithLp.toLp 2 ![v 0, 0] := by ext i; fin_cases i; rfl; exact hP.2
    have hv0_abs : |v 0| < r_out := by rw [← hnorm_t0, ← hv_eq]; exact hv_lt
    have hg0 : (xTil (WithLp.toLp 2 ![v 0, 0])) ^ 2 + (Y (WithLp.toLp 2 ![v 0, 0])) ^ 2 - 1 = 0 := by
      rw [← hv_eq]; linarith only [hP.1]
    rcases (hg_root_iff (v 0) hv0_abs).mp hg0 with hwp | hwn
    · left; exact Subtype.ext (by rw [hu_h, hv_eq, hwp, hypos_h])
    · right; exact Subtype.ext (by rw [hu_h, hv_eq, hwn, hyneg_h])
  have hParent_eq : range C'.disc.core ∩ S_parent =
      (range C.disc.core ∩ S_parent) ∪ {C'.disc.core y_pos, C'.disc.core y_neg} := by
    ext y; constructor
    · rintro ⟨⟨u, rfl⟩, hyP⟩
      by_cases huB' : C'.disc.core u ∈ F '' B_box
      · right; rcases hParent_pre u huB' hyP with rfl | rfl <;> simp
      · left
        have hfix : C'.disc.core u = C.disc.core u := hΦ_fix_B _ fun h => huB' ((hΦ_B_iff _).mpr h)
        exact ⟨⟨u, hfix.symm⟩, hyP⟩
    · rintro (⟨⟨u, rfl⟩, hyP⟩ | rfl | rfl)
      · exact ⟨⟨u, hΦ_fix_B _ (hC_disj_parent_B _ ⟨⟨u, rfl⟩, hyP⟩)⟩, hyP⟩
      · exact ⟨⟨y_pos, rfl⟩, hypos_eq_par ▸ (hParent_iff _ hzp_W).mpr ⟨by simp [Real.cos_sq_add_sin_sq], rfl⟩⟩
      · exact ⟨⟨y_neg, rfl⟩, hyneg_eq_par ▸ (hParent_iff _ hzn_W).mpr ⟨by simp [Real.cos_sq_add_sin_sq], rfl⟩⟩
  have huniq_pos : ∀ v : ClosedD2, C'.disc.core v = C'.disc.core y_pos → v = y_pos := fun v hv => by
    have hvP : C'.disc.core v ∈ S_parent := by
      have : C'.disc.core y_pos ∈ range C'.disc.core ∩ S_parent := by rw [hParent_eq]; exact Or.inr (Or.inl rfl)
      exact hv.symm ▸ this.2
    rcases hParent_pre v (hv.symm ▸ hq_in_B_pos) hvP with rfl | rfl
    · rfl
    · exact (hq_ne hv.symm).elim
  have huniq_neg : ∀ v : ClosedD2, C'.disc.core v = C'.disc.core y_neg → v = y_neg := fun v hv => by
    have hvP : C'.disc.core v ∈ S_parent := by
      have : C'.disc.core y_neg ∈ range C'.disc.core ∩ S_parent := by rw [hParent_eq]; exact Or.inr (Or.inr rfl)
      exact hv.symm ▸ this.2
    rcases hParent_pre v (hv.symm ▸ hq_in_B_neg) hvP with rfl | rfl
    · exact (hq_ne hv).elim
    · rfl
  -- Step 8: Exact opposite `manifoldTransverseSign4D` at `y_pos` and `y_neg`!
  let α₀ : Euc2 → Euc4 := fun v => WithLp.toLp 2 ![xTil v, Y v, v 0, v 1]
  let β₀ : Euc2 → Euc4 := fun u => WithLp.toLp 2 ![Real.cos (u 0), Real.sin (u 0), u 1, 0]
  have hsign_at : ∀ (w θ : ℝ) (y : ClosedD2),
      |w| < r_out → y.1 = h_inv (WithLp.toLp 2 ![w, 0]) →
      Real.cos θ = xTil (WithLp.toLp 2 ![w, 0]) → Real.sin θ = Y (WithLp.toLp 2 ![w, 0]) →
      manifoldTransverseSign4D orient (discCoreMap4D C'.disc) parentParam y.1 (WithLp.toLp 2 ![θ, w]) =
        (if 0 < LinearMap.det (fderiv ℝ h_inv (WithLp.toLp 2 ![w, 0])).toLinearMap then (1 : ℤ) else -1) *
          (immersionOrientSign orient F (α₀ (WithLp.toLp 2 ![w, 0])) *
            (if 0 < (xTil (WithLp.toLp 2 ![w, 0]) * fderiv ℝ xTil (WithLp.toLp 2 ![w, 0]) e0 +
                Y (WithLp.toLp 2 ![w, 0]) * fderiv ℝ Y (WithLp.toLp 2 ![w, 0]) e0) then 1
             else if (xTil (WithLp.toLp 2 ![w, 0]) * fderiv ℝ xTil (WithLp.toLp 2 ![w, 0]) e0 +
                Y (WithLp.toLp 2 ![w, 0]) * fderiv ℝ Y (WithLp.toLp 2 ![w, 0]) e0) < 0 then -1 else 0)) := by
    intro w θ y hw hy_h hcos hsin
    let v : Euc2 := WithLp.toLp 2 ![w, 0]
    let d_val : ℝ := xTil v * fderiv ℝ xTil v e0 + Y v * fderiv ℝ Y v e0
    change manifoldTransverseSign4D orient (discCoreMap4D C'.disc) parentParam y.1 (WithLp.toLp 2 ![θ, w]) =
      (if 0 < LinearMap.det (fderiv ℝ h_inv v).toLinearMap then (1 : ℤ) else -1) *
        (immersionOrientSign orient F (α₀ v) * (if 0 < d_val then 1 else if d_val < 0 then -1 else 0))
    have hv_ball : v ∈ ball (0 : Euc2) r_out := mem_ball_zero_iff.mpr (by rw [hnorm_t0]; exact hw)
    have hv_rmax : v ∈ ball (0 : Euc2) r_max :=
      Metric.ball_subset_ball (hrout_le_rm2.trans (half_le_self hrmax_pos.le)) hv_ball
    have hcomp_ev : (discCoreMap4D C'.disc ∘ h_inv) =ᶠ[𝓝 v] (F ∘ α₀) := by
      filter_upwards [isOpen_ball.mem_nhds hv_ball] with q hq
      obtain ⟨u, hu_h, _, _, hC'u⟩ := hv_to_B q (mem_ball_zero_iff.mp hq)
      change discCoreMap4D C'.disc (h_inv q) = F (α₀ q)
      rw [← hu_h, discCoreMap4D_eq_core C'.disc u, hC'u]
    have hC'_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C'.disc) :=
      C'.disc.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    have hC'_diff : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D C'.disc (h_inv v)) ∘ discCoreMap4D C'.disc) (h_inv v) :=
      (contMDiffAt_iff_contDiffAt.mp ((contMDiffOn_chart.contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (h_inv v) hC'_cd.contMDiffAt)).differentiableAt (by simp)
    have hh_da : DifferentiableAt ℝ h_inv v := (hh_cd.contDiffAt (isOpen_ball.mem_nhds hv_rmax)).differentiableAt (by simp)
    have h1 := manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D C'.disc)
      (β := parentParam) (h := h_inv) (x := v) (y := WithLp.toLp 2 ![θ, w]) hC'_diff hh_da (hh_det v hv_rmax)
    rw [← hy_h, p1bStep2_manifoldTransverseSign4D_congr_nhds orient hcomp_ev EventuallyEq.rfl] at h1
    have hX_da : DifferentiableAt ℝ X v := (hX_cd.contDiffAt (isOpen_ball.mem_nhds hv_rmax)).differentiableAt (by simp)
    have hY_da : DifferentiableAt ℝ Y v := (hY_cd.contDiffAt (isOpen_ball.mem_nhds hv_rmax)).differentiableAt (by simp)
    have hxTil_da : DifferentiableAt ℝ xTil v := by
      have hsq_cd : ContDiff ℝ ∞ (fun q : Euc2 => (r_out ^ 2 - (q 0 ^ 2 + q 1 ^ 2)) / (r_out ^ 2 - r_in ^ 2)) :=
        (contDiff_const.sub ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).pow 2).add
          (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).pow 2))).div_const _
      exact hX_da.add ((Real.smoothTransition.contDiff.comp hsq_cd).differentiable (by simp) v |>.const_mul (2 * ε))
    have hα₀_da : DifferentiableAt ℝ α₀ v := by
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.differentiableAt.comp v ?_
      rw [differentiableAt_pi]; intro i; fin_cases i
      · exact hxTil_da
      · exact hY_da
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
    have hβ₀_da : DifferentiableAt ℝ β₀ (WithLp.toLp 2 ![θ, w]) := by
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.differentiableAt.comp _ ?_
      rw [differentiableAt_pi]; intro i; fin_cases i
      · exact (Real.differentiable_cos _).comp _ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
      · exact (Real.differentiable_sin _).comp _ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
      · exact differentiableAt_const (0 : ℝ)
    have hEq_αβ : α₀ v = β₀ (WithLp.toLp 2 ![θ, w]) := by ext i; fin_cases i; exact hcos.symm; exact hsin.symm; rfl; rfl
    have hα₀_vW : α₀ v ∈ W := hBbox_W (hα_in_B v (by rw [hnorm_t0]; exact hw))
    have hfac := p1bStep2_manifoldTransverseSign4D_comp_emb orient hW_open hF_cd
      hα₀_da hβ₀_da hEq_αβ hα₀_vW (hF_bij _ hα₀_vW)
    have hdet4 := p1bStep2_graph_cylinder_transverseDet (t₀ := w) hxTil_da hY_da hcos.symm hsin.symm
    change manifoldTransverseSign4D orient (F ∘ α₀) (F ∘ β₀) v (WithLp.toLp 2 ![θ, w]) = _ at h1
    rw [hfac, show transverseSign (show 2 + 2 = 4 by norm_num) α₀ β₀ v (WithLp.toLp 2 ![θ, w]) =
      (if 0 < d_val then 1 else if d_val < 0 then -1 else 0) by unfold transverseSign; rw [hdet4]] at h1
    set s_h : ℤ := if 0 < LinearMap.det (fderiv ℝ h_inv v).toLinearMap then 1 else -1
    have hs_sq : s_h * s_h = 1 := by dsimp [s_h]; split_ifs <;> norm_num
    calc manifoldTransverseSign4D orient (discCoreMap4D C'.disc) parentParam y.1 (WithLp.toLp 2 ![θ, w])
        = s_h * (s_h * manifoldTransverseSign4D orient (discCoreMap4D C'.disc) parentParam y.1 (WithLp.toLp 2 ![θ, w])) := by
          rw [← mul_assoc, hs_sq, one_mul]
      _ = s_h * (immersionOrientSign orient F (α₀ v) * (if 0 < d_val then 1 else if d_val < 0 then -1 else 0)) := by
          rw [← h1]
  have hsh_eq : (if 0 < LinearMap.det (fderiv ℝ h_inv v_neg).toLinearMap then (1 : ℤ) else -1) =
      (if 0 < LinearMap.det (fderiv ℝ h_inv v_pos).toLinearMap then 1 else -1) := by
    let seg_v : ℝ → Euc2 := fun t => (1 - t) • v_pos + t • v_neg
    have hseg_in : ∀ t ∈ Icc (0 : ℝ) 1, seg_v t ∈ ball (0 : Euc2) r_max := fun t ht =>
      (convex_ball (0 : Euc2) r_max)
        (mem_ball_zero_iff.mpr (by rw [hnorm_t0]; exact lt_of_lt_of_le hwpos_abs (hrout_le_rm2.trans (half_le_self hrmax_pos.le))))
        (mem_ball_zero_iff.mpr (by rw [hnorm_t0]; exact lt_of_lt_of_le hwneg_abs (hrout_le_rm2.trans (half_le_self hrmax_pos.le))))
        (sub_nonneg.mpr ht.2) ht.1 (by ring)
    let d_h : ℝ → ℝ := fun t => LinearMap.det (fderiv ℝ h_inv (seg_v t)).toLinearMap
    have hdh_cont : ContinuousOn d_h (Icc (0 : ℝ) 1) := by
      let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      have hfd_cont : ContinuousOn (fderiv ℝ h_inv) (ball (0 : Euc2) r_max) :=
        (hh_cd.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn (by simp)).congr fun v hv =>
          (fderivWithin_of_isOpen isOpen_ball hv).symm
      have hcomp := hfd_cont.comp (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)).continuousOn hseg_in
      have hproj (i j : Fin 2) : ContinuousOn (fun t => (fderiv ℝ h_inv (seg_v t) (b2 j)) i) (Icc (0 : ℝ) 1) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ContinuousLinearMap.apply ℝ Euc2 (b2 j)).continuous).comp_continuousOn hcomp
      exact (((hproj 0 0).mul (hproj 1 1)).sub ((hproj 0 1).mul (hproj 1 0))).congr fun t _ => by
        dsimp only [d_h]; rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two]
        have hE (i j : Fin 2) : LinearMap.toMatrix b2 b2 (fderiv ℝ h_inv (seg_v t)).toLinearMap i j =
            (fderiv ℝ h_inv (seg_v t) (b2 j)) i := by rw [LinearMap.toMatrix_apply]; simp [b2]
        simp [hE]
    have h0 : d_h 0 = LinearMap.det (fderiv ℝ h_inv v_pos).toLinearMap := by simp [d_h, seg_v]
    have h1 : d_h 1 = LinearMap.det (fderiv ℝ h_inv v_neg).toLinearMap := by simp [d_h, seg_v]
    rcases lt_or_gt_of_ne (hh_det _ (hseg_in 0 ⟨le_rfl, zero_le_one⟩)) with hneg0 | hpos0
    · change d_h 0 < 0 at hneg0
      have hneg1 : d_h 1 < 0 := by
        by_contra hge; push Not at hge
        obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc zero_le_one hdh_cont
          (show (0 : ℝ) ∈ Icc (d_h 0) (d_h 1) from ⟨hneg0.le, hge⟩)
        exact hh_det _ (hseg_in t ht) ht0
      rw [h0] at hneg0; rw [h1] at hneg1; simp [not_lt.mpr hneg0.le, not_lt.mpr hneg1.le]
    · change 0 < d_h 0 at hpos0
      have hpos1 : 0 < d_h 1 := by
        by_contra hle; push Not at hle
        obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' zero_le_one hdh_cont
          (show (0 : ℝ) ∈ Icc (d_h 1) (d_h 0) from ⟨hle, hpos0.le⟩)
        exact hh_det _ (hseg_in t ht) ht0
      rw [h0] at hpos0; rw [h1] at hpos1; simp [hpos0, hpos1]
  have hBbox_open : IsOpen B_box := by
    have hEq : B_box =
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) ⁻¹' Ioo a_x b_x ∩
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) ⁻¹' Ioo (-r_s) r_s) ∩
        {z : Euc4 | ‖euc4SndCLM z‖ < r_out} := by
      ext z; simp only [B_box, mem_inter_iff, mem_preimage, mem_ofPred_eq]
      change (z 0 ∈ Ioo a_x b_x ∧ z 1 ∈ Ioo (-r_s) r_s ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out) ↔
        (z 0 ∈ Ioo a_x b_x ∧ z 1 ∈ Ioo (-r_s) r_s) ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out
      tauto
    rw [hEq]
    exact ((isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous)).inter
      (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
  have hBbox_conn : IsPreconnected B_box := Convex.isPreconnected fun z₁ hz₁ z₂ hz₂ a b ha hb hab => by
    have hconv_lt : ∀ {u₁ u₂ c : ℝ}, u₁ < c → u₂ < c → a * u₁ + b * u₂ < c := fun {u₁ u₂ c} h1 h2 => by
      have hsum : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      by_cases ha0 : a = 0
      · subst ha0; have hb1 : b = 1 := by linarith only [hab]
        subst hb1; linarith only [h2]
      · have h1' := mul_lt_mul_of_pos_left h1 (lt_of_le_of_ne ha (Ne.symm ha0))
        have h2' := mul_le_mul_of_nonneg_left h2.le hb
        linarith only [h1', h2', hsum]
    have hconv_gt : ∀ {u₁ u₂ c : ℝ}, c < u₁ → c < u₂ → c < a * u₁ + b * u₂ := fun {u₁ u₂ c} h1 h2 => by
      have h := hconv_lt (neg_lt_neg h1) (neg_lt_neg h2); linarith only [h]
    refine ⟨⟨by change a_x < a * z₁ 0 + b * z₂ 0; exact hconv_gt hz₁.1.1 hz₂.1.1,
      by change a * z₁ 0 + b * z₂ 0 < b_x; exact hconv_lt hz₁.1.2 hz₂.1.2⟩,
      ⟨by change -r_s < a * z₁ 1 + b * z₂ 1; exact hconv_gt hz₁.2.1.1 hz₂.2.1.1,
        by change a * z₁ 1 + b * z₂ 1 < r_s; exact hconv_lt hz₁.2.1.2 hz₂.2.1.2⟩, ?_⟩
    have hlin : (euc4ToEuc2Prod (a • z₁ + b • z₂)).2 = a • (euc4ToEuc2Prod z₁).2 + b • (euc4ToEuc2Prod z₂).2 := by
      change euc4SndCLM (a • z₁ + b • z₂) = a • euc4SndCLM z₁ + b • euc4SndCLM z₂; simp
    rw [hlin]
    have htri := norm_add_le (a • (euc4ToEuc2Prod z₁).2) (b • (euc4ToEuc2Prod z₂).2)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at htri
    exact lt_of_le_of_lt htri (hconv_lt hz₁.2.2 hz₂.2.2)
  have hF_or_eq : immersionOrientSign orient F (α₀ v_neg) = immersionOrientSign orient F (α₀ v_pos) := by
    have hlc := immersionOrientSign_locallyConstant orient hBbox_open (hF_cd.mono hBbox_W) (fun z hz => hF_bij z (hBbox_W hz))
    have : PreconnectedSpace B_box := isPreconnected_iff_preconnectedSpace.mp hBbox_conn
    exact hlc.apply_eq_of_isPreconnected isPreconnected_univ
      (mem_univ ⟨α₀ v_neg, hα_in_B v_neg (by rw [hnorm_t0]; exact hwneg_abs)⟩)
      (mem_univ ⟨α₀ v_pos, hα_in_B v_pos (by rw [hnorm_t0]; exact hwpos_abs)⟩)
  have hF_or_ne : immersionOrientSign orient F (α₀ v_pos) ≠ 0 := by
    unfold immersionOrientSign
    have hpm := orient.chartSign_eq_pm_one (chartAt Euc4 (F (α₀ v_pos))) (IsManifold.chart_mem_maximalAtlas _)
      (F (α₀ v_pos)) (mem_chart_source Euc4 _)
    have h1 : orient.chartSign (chartAt Euc4 (F (α₀ v_pos))) (F (α₀ v_pos)) ≠ 0 := by rcases hpm with h | h <;> simp [h]
    exact mul_ne_zero h1 (by split_ifs <;> norm_num)
  have hsgn_pos := hsign_at w_pos θ_pos y_pos hwpos_abs hypos_h hcos_pos hsin_pos
  have hsgn_neg := hsign_at w_neg θ_neg y_neg hwneg_abs hyneg_h hcos_neg hsin_neg
  rw [ite_eq_right (not_lt.mpr hdg_pos_neg.le), ite_eq_left hdg_pos_neg] at hsgn_pos
  rw [ite_eq_left hdg_neg_pos] at hsgn_neg
  refine ⟨Φ, C', O_X, y_pos, y_neg, θ_pos, θ_neg, w_pos, w_neg,
    hOX_open, hX_OX, hΦ_out_Ω, hΦ_Z, hΦ_OX, hIm'.1, hFr_sub, hIm'.2, fun _ => rfl,
    hdp', htr', hnt', hsi', hgerm', hChild_eq,
    hypos_open, hyneg_open, hy_ne, hθpos_lt, hθneg_lt,
    hwpos_pos, lt_of_lt_of_le hwpos_lt (hrout_le_rlim.trans (half_le_self hrlim_pos.le)),
    lt_of_le_of_lt (neg_le_neg (hrout_le_rlim.trans (half_le_self hrlim_pos.le))) hwneg_gt, hwneg_neg,
    hypos_eq_par, hyneg_eq_par, hq_ne,
    fun h => hC_disj_parent_B _ h hq_in_B_pos,
    fun h => hC_disj_parent_B _ h hq_in_B_neg,
    huniq_pos, huniq_neg, hParent_eq, ?_, ?_⟩
  · rw [hsgn_pos]
    exact mul_ne_zero (by split_ifs <;> norm_num) (mul_ne_zero hF_or_ne (by norm_num))
  · rw [hsgn_neg, hsgn_pos, hsh_eq, hF_or_eq]; ring

end FlatSeamPushOff

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_flat_seam_pushOff_model
