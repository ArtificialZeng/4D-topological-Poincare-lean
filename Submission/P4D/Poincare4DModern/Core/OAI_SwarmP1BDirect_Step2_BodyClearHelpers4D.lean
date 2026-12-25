import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_Sub2Reduction4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_CollarPush4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2B — Module 4C-5a: Body-Clearance Helpers (`OAI_SwarmP1BDirect_Step2_BodyClearHelpers4D`)

Modular reusable lemmas supporting `OAI_SwarmP1BDirect_Step2_BodyClear4D` (`Sub2B_1_BodyClear`):
1. `p1bStep2_eliminate_triples_rel_collar`: removes self-triple points from an initial generic cap
   (`mE = 0` in `p1bStep2_disc_eliminate_bad_self_dp_rel_collar` + half-fiber scaling).
2. `p1bStep2_annular_box_of_collarGerm`: extracts `{d' < ‖u‖ < R'}` preserving two-sided
   `collar_match` and `collar_reg` across `=ᶠ[𝓝ˢ attachingCircle]`.
3. `p1bStep2_thin_full_framing_into_open`: uniform normal-fiber thinning `scaleV4D ρ` putting ALL
   of `range framing` into any open `Ω_open ⊇ range core`.
4. `p1bStep2_U_disj_foreign_baseCarrier`: `Disjoint (H5.U l) (R6 m).extra.T6.baseCarrier` for `l ≠ m`.
5. `p1bStep2_stage1_avoid_C_avoid`: compactness, `D.Q.dual l` clearance (via
   `audit_p1bStep2_extra_dual_L_clear`), and inner Stage-1 clearance for `C_avoid`.
6. `p1bStep2_terminal_disj_attaching` & `p1bStep2_sixLevel_terminal_disj_stage1`: every terminal
   boundary of a 6-level admissible tower lies inside some higher child `(h₁ i₀).support` and is
   disjoint from `r₁.surface.image` and `range (D.Q.dual k).framing`.
7. `p1bStep2_exists_open_compactClosure_of_compact`: local compactness of 4-manifolds yields an
   open neighborhood with compact closure inside any open neighborhood of a compact set.
8. `p1bStep2_collar_raw_in_open`: shrinks `(d, R)` around `1` so `raw` stays inside an open
   neighborhood of `raw '' S¹`, and avoids `(R6 k).extra.T6.baseCarrier` on `{d < ‖u‖ < 1}`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

open private cinfFramedDisc_of_global_smooth_l4 from Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D

/-! ## Section 1 — Generic Cap Maintenance Helpers -/

section CapHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Eliminate all self-triple points of a self-transverse, boundary-clear, finite-DP `SmoothCap4D`
relative to an outer collar, shrinking `range framing` inside `range C.disc.framing`. -/
theorem p1bStep2_eliminate_triples_rel_collar
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    {raw : Euc2 → M} {d₀ R₀ : ℝ}
    (hd₀_lt1 : d₀ < 1) (_hR₀_gt1 : 1 < R₀)
    (hCol_match : ∀ u : Euc2, d₀ < ‖u‖ → ‖u‖ < R₀ → C.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw u)
    (hCol_reg : ∀ u : Euc2, d₀ < ‖u‖ → ‖u‖ < R₀ →
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (C.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C.disc.extMap)
          (euc2ProdToEuc4 (u, 0))))
    (h_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v)
    (h_dp_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Finite) :
    ∃ (b' : FramedDiskBoundary M K_obs) (C' : SmoothCap4D b') (d₁ : ℝ),
      d₀ < d₁ ∧ d₁ < 1 ∧
      range C'.disc.framing ⊆ range C.disc.framing ∧
      (∀ u : Euc2, d₁ < ‖u‖ → ‖u‖ < R₀ → C'.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw u) ∧
      (∀ u : Euc2, d₁ < ‖u‖ → ‖u‖ < R₀ →
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 (C'.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C'.disc.extMap)
            (euc2ProdToEuc4 (u, 0)))) ∧
      P1BStep2GenericCap orient C' := by
  classical
  have hC_int_bdy : Disjoint (C.disc.framing '' handleInterior) (range b.map) :=
    C.open_disj_bdy.mono_left (image_mono (by exact fun _ hp => hp.1))
  have hC_dpOpen : ∀ x y : ClosedD2, x ≠ y → C.disc.core x = C.disc.core y →
      ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1 := fun x y hne hEq =>
    h_dp_open x.1 x.2 y.1 y.2 (fun h => hne (Subtype.ext h))
      (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq)
  have hC_self : ∀ x y : ClosedD2, x ≠ y → C.disc.core x = C.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) x.1 y.1 ≠ 0 := by
    intro x y hne hEq
    have hEq1 : discCoreMap4D C.disc x.1 = discCoreMap4D C.disc y.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq1).mpr
      (h_tr x.1 x.2 y.1 y.2 (fun h => hne (Subtype.ext h)) hEq1)
  obtain ⟨D', d₁, hd₁_gt, hd₁_lt1, hD'_fix, hD'_sub, hD'_intSub, hD'_bij, hD'_open,
      ⟨e_self, he_self⟩, _, hD'_nt, _⟩ :=
    p1bStep2_disc_eliminate_bad_self_dp_rel_collar orient
      (mE := 0) (bE := Fin.elim0) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
      C.disc C.bij_fderiv hC_int_bdy (fun j => Fin.elim0 j)
      hC_dpOpen hC_self (fun j => Fin.elim0 j) hd₀_lt1
  let halfH (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨(1 / 2 : ℝ) • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
  have hhalf_eq (p : StandardHandle) : scaleV4D (1 / 2 : ℝ) (handleToEuc4 p) = handleToEuc4 (halfH p) := by
    unfold scaleV4D handleToEuc4 halfH; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  let E_half : Euc4 → M := D'.extMap ∘ scaleV4D (1 / 2 : ℝ)
  have hEh_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_half :=
    D'.contMDiff_extMap.comp (contDiff_scaleV4D _).contMDiff
  have hEh_fr (p : StandardHandle) : E_half (handleToEuc4 p) = D'.framing (halfH p) := by
    change D'.extMap (scaleV4D (1 / 2 : ℝ) (handleToEuc4 p)) = _; rw [hhalf_eq p, D'.extMap_eq]
  have hEh_sub : E_half '' (handleToEuc4 '' (Set.univ : Set StandardHandle)) ⊆ range D'.framing := by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact ⟨halfH p, (hEh_fr p).symm⟩
  have hEh_bij_gen (z : Euc4) (h : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D'.extMap (scaleV4D (1 / 2 : ℝ) z)) ∘ D'.extMap)
        (scaleV4D (1 / 2 : ℝ) z))) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_half z) ∘ E_half) z) := by
    have hE_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (D'.extMap (scaleV4D (1 / 2 : ℝ) z)) ∘ D'.extMap) (scaleV4D (1 / 2 : ℝ) z) :=
      (contMDiffOn_chart.contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        D'.contMDiff_extMap.contMDiffAt
    have hch := ((contMDiffAt_iff_contDiffAt.mp hE_at).differentiableAt (by simp)).hasFDerivAt.comp
      z ((contDiff_scaleV4D (1 / 2 : ℝ)).differentiable (by simp) z).hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (D'.extMap (scaleV4D (1 / 2 : ℝ) z)) ∘
      D'.extMap) ∘ scaleV4D (1 / 2 : ℝ)) z)
    rw [hch.fderiv]; exact h.comp (scaleV4D_bijective_fderiv (by norm_num) z)
  have hEh_bij (p : StandardHandle) :=
    hEh_bij_gen (handleToEuc4 p) (by rw [hhalf_eq]; exact hD'_bij (halfH p))
  have hBh_inj : Injective (fun p : attachingRegion => E_half (handleToEuc4 p.1)) := fun p q hEq => by
    have h1 : b.map ⟨halfH p.1, p.2⟩ = b.map ⟨halfH q.1, q.2⟩ := by
      rw [← D'.agrees_boundary, ← D'.agrees_boundary, ← hEh_fr, ← hEh_fr]; exact hEq
    have h2 : halfH p.1 = halfH q.1 := congrArg Subtype.val (b.isEmbedding.injective h1)
    have hp1 : p.1.1 = q.1.1 := by simpa [halfH] using congrArg Prod.fst h2
    have hp2 : (1 / 2 : ℝ) • p.1.2.1 = (1 / 2 : ℝ) • q.1.2.1 := by
      simpa [halfH] using congrArg (fun x : StandardHandle => x.2.1) h2
    exact Subtype.ext (Prod.ext hp1
      (Subtype.ext (smul_right_injective Euc2 (by norm_num : (1 / 2 : ℝ) ≠ 0) hp2)))
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  let b_fin : FramedDiskBoundary M K_obs :=
    { map := fun p => E_half (handleToEuc4 p.1)
      isEmbedding := ((hEh_cd.continuous.comp
        (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding hBh_inj).isEmbedding
      disjoint_obstacle := (D'.disjoint_K.mono_left hEh_sub).mono_left (by
        rintro _ ⟨p, rfl⟩; exact ⟨handleToEuc4 p.1, ⟨p.1, mem_univ _, rfl⟩, rfl⟩) }
  have hbfin_sub : range b_fin.map ⊆ range b.map := by
    rintro _ ⟨p, rfl⟩
    exact ⟨⟨halfH p.1, p.2⟩, (D'.agrees_boundary ⟨halfH p.1, p.2⟩).symm.trans (hEh_fr p.1).symm⟩
  let D_fin : CInfFramedDisc b_fin :=
    cinfFramedDisc_of_global_smooth_l4 b_fin E_half hEh_cd (fun _ => rfl)
      (D'.disjoint_K.mono_left hEh_sub) hEh_bij
  have hDfin_sub_D' : range D_fin.framing ⊆ range D'.framing := by
    rintro _ ⟨p, rfl⟩; exact ⟨halfH p, (hEh_fr p).symm⟩
  have hDfin_coreD (u : Euc2) : discCoreMap4D D_fin u = discCoreMap4D D' u := by
    change D'.extMap (scaleV4D (1 / 2 : ℝ) (euc2ProdToEuc4 (u, 0))) = _
    congr 1; unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
  have hDfin_core (u : ClosedD2) : D_fin.core u = D'.core u := by
    rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, hDfin_coreD]
  have hDfin_openBdy : Disjoint (D_fin.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (range b_fin.map) := by
    rw [disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hbf
    have hmem_int : halfH p ∈ handleInterior := ⟨hp, by
      rw [OpenD2, mem_ball_zero_iff]
      change ‖(1 / 2 : ℝ) • p.2.1‖ < 1
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith [mem_closedBall_zero_iff.mp p.2.2]⟩
    exact disjoint_left.mp (hC_int_bdy.mono_left hD'_intSub)
      ⟨halfH p, hmem_int, (hEh_fr p).symm⟩ (hbfin_sub hbf)
  let C' : SmoothCap4D b_fin := ⟨D_fin, hEh_bij, hDfin_openBdy⟩
  have hC'_dpFin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.core p.1 = C'.disc.core p.2}.Finite := by
    have : Finite {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2} :=
      h_dp_fin.to_subtype
    have : Finite {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2} :=
      Finite.of_equiv _ e_self
    exact (Set.toFinite {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2}).subset
      fun p ⟨hne, hEq⟩ => ⟨hne, by rwa [← hDfin_core p.1, ← hDfin_core p.2]⟩
  have hC'_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v := by
    intro u hu v hv hne hEq
    have hEqD : discCoreMap4D D_fin = discCoreMap4D D' := funext hDfin_coreD
    rw [show discCoreMap4D C'.disc = discCoreMap4D D' from hEqD] at hEq ⊢
    let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2} :=
      ⟨(⟨u, hu⟩, ⟨v, hv⟩), fun h => hne (congrArg Subtype.val h),
        by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq⟩
    let p₀ := e_self.symm q
    have hsgn := he_self p₀; rw [Equiv.apply_symm_apply] at hsgn
    have hne0 : manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') u v ≠ 0 := by
      change manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') q.1.1.1 q.1.2.1 ≠ 0
      rw [hsgn]; exact hC_self p₀.1.1 p₀.1.2 p₀.2.1 p₀.2.2
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp hne0
  have hO_fix : IsOpen {z : Euc4 | d₁ < ‖(euc4ToEuc2Prod z).1‖} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm
  refine ⟨b_fin, C', d₁, hd₁_gt, hd₁_lt1, hDfin_sub_D'.trans hD'_sub,
    fun u hu1 hu2 => ?_, fun u hu1 hu2 => ?_,
    ⟨fun u hu v hv hne hEq => hD'_open ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Subtype.val h))
        (by rw [← hDfin_core, ← hDfin_core, ← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq),
     hC'_tr,
     fun u hu v hv w hw h12 h13 => by
       by_contra hnot; push Not at hnot
       exact hD'_nt ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩
         (fun h => hnot.1 (congrArg Subtype.val h)) (fun h => hnot.2.1 (congrArg Subtype.val h))
         (fun h => hnot.2.2 (congrArg Subtype.val h))
         (by rw [← hDfin_core, ← hDfin_core, ← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact h12)
         (by rw [← hDfin_core, ← hDfin_core, ← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact h13),
     hC'_dpFin⟩⟩
  · change discCoreMap4D D_fin u = raw u
    rw [hDfin_coreD u]
    change D'.extMap (euc2ProdToEuc4 (u, 0)) = raw u
    rw [hD'_fix (euc2ProdToEuc4 (u, 0)) (by simpa using hu1)]
    exact hCol_match u (hd₁_gt.trans hu1) hu2
  · refine hEh_bij_gen (euc2ProdToEuc4 (u, 0)) ?_
    have h0 : scaleV4D (1 / 2 : ℝ) (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
      unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
    rw [h0]
    have hev : D'.extMap =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))] C.disc.extMap :=
      Filter.eventually_of_mem (hO_fix.mem_nhds (by simpa using hu1)) fun z hz => hD'_fix z hz
    have hev2 : chartAt Euc4 (D'.extMap (euc2ProdToEuc4 (u, 0))) ∘ D'.extMap =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))]
        chartAt Euc4 (C.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C.disc.extMap := by
      rw [hev.eq_of_nhds]; exact hev.fun_comp _
    rw [hev2.fderiv_eq]; exact hCol_reg u (hd₁_gt.trans hu1) hu2

/-- Transfer two-sided `collar_match` and `collar_reg` across `=ᶠ[𝓝ˢ attachingCircle]`. -/
theorem p1bStep2_annular_box_of_collarGerm
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (C C' : SmoothCap4D b)
    {raw : Euc2 → M} {d₀ R₀ : ℝ} (hd₀_lt1 : d₀ < 1) (hR₀_gt1 : 1 < R₀)
    (hCol_match : ∀ u : Euc2, d₀ < ‖u‖ → ‖u‖ < R₀ → C.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw u)
    (hCol_reg : ∀ u : Euc2, d₀ < ‖u‖ → ‖u‖ < R₀ →
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (C.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C.disc.extMap)
          (euc2ProdToEuc4 (u, 0))))
    (hGerm : (C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
      (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) :
    ∃ d₁ R₁ : ℝ, d₀ < d₁ ∧ d₁ < 1 ∧ 1 < R₁ ∧ R₁ < R₀ ∧
      (∀ u : Euc2, d₁ < ‖u‖ → ‖u‖ < R₁ → C'.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw u) ∧
      (∀ u : Euc2, d₁ < ‖u‖ → ‖u‖ < R₁ →
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 (C'.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C'.disc.extMap)
            (euc2ProdToEuc4 (u, 0)))) := by
  obtain ⟨q, s, hq0, _, hs0, _, hbox⟩ := exists_annular_box_of_eventuallyEq_attachingCircle_ST hGerm
  let δ : ℝ := min (q / 2) (min ((1 - d₀) / 2) ((R₀ - 1) / 2))
  have hδ0 : 0 < δ := lt_min (half_pos hq0) (lt_min (by linarith) (by linarith))
  have hδq : δ < q := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hq0)
  have hδd : δ < 1 - d₀ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hδR : δ < R₀ - 1 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  let U_box : Set Euc4 := {z : Euc4 | 1 - q < ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ < 1 + q ∧ ‖(euc4ToEuc2Prod z).2‖ < s}
  have hUbox_o : IsOpen U_box :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
      ((isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const))
  have hEq_box : ∀ z ∈ U_box, C'.disc.extMap z = C.disc.extMap z := by
    intro z hz
    have hz_eq : z = complexTwoToEuc4CLE_A8 (complexTwoToEuc4CLE_A8.symm z) :=
      (complexTwoToEuc4CLE_A8.apply_symm_apply z).symm
    rw [hz_eq]
    exact hbox (complexTwoToEuc4CLE_A8.symm z)
      (by simpa [complexTwoToEuc4CLE_A8_symm_apply, complexToEuc2CLE_A8_symm_norm] using hz.1)
      (by simpa [complexTwoToEuc4CLE_A8_symm_apply, complexToEuc2CLE_A8_symm_norm] using hz.2.1)
      (by simpa [complexTwoToEuc4CLE_A8_symm_apply, complexToEuc2CLE_A8_symm_norm] using hz.2.2)
  refine ⟨1 - δ, 1 + δ, by linarith, by linarith, by linarith, by linarith,
    fun u hu1 hu2 => ?_, fun u hu1 hu2 => ?_⟩
  · have hu_in : euc2ProdToEuc4 (u, 0) ∈ U_box := by
      refine ⟨by simpa using (by linarith : 1 - q < ‖u‖),
        by simpa using (by linarith : ‖u‖ < 1 + q), by simpa using hs0⟩
    rw [hEq_box _ hu_in]
    exact hCol_match u (by linarith) (by linarith)
  · have hu_in : euc2ProdToEuc4 (u, 0) ∈ U_box := by
      refine ⟨by simpa using (by linarith : 1 - q < ‖u‖),
        by simpa using (by linarith : ‖u‖ < 1 + q), by simpa using hs0⟩
    have hev : C'.disc.extMap =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))] C.disc.extMap :=
      Filter.eventually_of_mem (hUbox_o.mem_nhds hu_in) hEq_box
    have hev2 : chartAt Euc4 (C'.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C'.disc.extMap =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))]
        chartAt Euc4 (C.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C.disc.extMap := by
      rw [hev.eq_of_nhds]; exact hev.fun_comp _
    rw [hev2.fderiv_eq]; exact hCol_reg u (by linarith) (by linarith)

/-- Uniform normal-fiber thinning `scaleV4D ρ` putting ALL of `range C'.disc.framing` inside any
open neighborhood `Ω_open ⊇ range C.disc.core`, preserving `extMap (u, 0)`, `collar_reg`,
`range framing ⊆ range C.disc.framing`, `P1BStep2GenericCap`, and `discSelfInterSignSum`. -/
theorem p1bStep2_thin_full_framing_into_open
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    {Ω_open : Set M} (hΩ_open : IsOpen Ω_open)
    (hCore_sub : range C.disc.core ⊆ Ω_open)
    (hGen : P1BStep2GenericCap orient C) :
    ∃ (ρ : ℝ) (b' : FramedDiskBoundary M K_obs) (C' : SmoothCap4D b'),
      0 < ρ ∧ ρ ≤ 1 ∧
      C'.disc.extMap = C.disc.extMap ∘ scaleV4D ρ ∧
      (∀ u : Euc2, C'.disc.extMap (euc2ProdToEuc4 (u, 0)) = C.disc.extMap (euc2ProdToEuc4 (u, 0))) ∧
      (∀ u : Euc2,
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 (C.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C.disc.extMap)
            (euc2ProdToEuc4 (u, 0))) →
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 (C'.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C'.disc.extMap)
            (euc2ProdToEuc4 (u, 0)))) ∧
      range C'.disc.framing ⊆ range C.disc.framing ∧
      range C'.disc.framing ⊆ Ω_open ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc := by
  let K_d2 : Set Euc4 := euc2ProdToEuc4 '' (ClosedD2 ×ˢ {(0 : Euc2)})
  have hKd2_cpt : IsCompact K_d2 :=
    ((isCompact_closedBall (0 : Euc2) 1).prod isCompact_singleton).image continuous_euc2ProdToEuc4
  have hKd2_sub : K_d2 ⊆ C.disc.extMap ⁻¹' Ω_open := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    change discCoreMap4D C.disc u ∈ Ω_open
    rw [discCoreMap4D_eq_core C.disc ⟨u, hu⟩]
    exact hCore_sub (mem_range_self _)
  obtain ⟨η, hη_pos, hη_sub⟩ :=
    hKd2_cpt.exists_thickening_subset_open (hΩ_open.preimage C.disc.contMDiff_extMap.continuous) hKd2_sub
  let ρ : ℝ := min 1 (η / 2)
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (half_pos hη_pos)
  have hρ_le1 : ρ ≤ 1 := min_le_left _ _
  have hρ_ltη : ρ < η := (min_le_right _ _).trans_lt (half_lt_self hη_pos)
  let Eρ : Euc4 → M := C.disc.extMap ∘ scaleV4D ρ
  have hEρ_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Eρ :=
    C.disc.contMDiff_extMap.comp (contDiff_scaleV4D ρ).contMDiff
  have hscale0 (u : Euc2) : scaleV4D ρ (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
    unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
  let shrinkH (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨ρ • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
  have hsh_eq (p : StandardHandle) : scaleV4D ρ (handleToEuc4 p) = handleToEuc4 (shrinkH p) := by
    unfold scaleV4D handleToEuc4 shrinkH; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hEρ_fr (p : StandardHandle) : Eρ (handleToEuc4 p) = C.disc.framing (shrinkH p) := by
    change C.disc.extMap (scaleV4D ρ (handleToEuc4 p)) = _; rw [hsh_eq, C.disc.extMap_eq]
  have hEρ_sub : Eρ '' (handleToEuc4 '' (Set.univ : Set StandardHandle)) ⊆ range C.disc.framing := by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact ⟨shrinkH p, (hEρ_fr p).symm⟩
  have hEρ_bij_gen (z : Euc4) (h : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (C.disc.extMap (scaleV4D ρ z)) ∘ C.disc.extMap) (scaleV4D ρ z))) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Eρ z) ∘ Eρ) z) := by
    have hE_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (C.disc.extMap (scaleV4D ρ z)) ∘ C.disc.extMap) (scaleV4D ρ z) :=
      (contMDiffOn_chart.contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        C.disc.contMDiff_extMap.contMDiffAt
    have hch := ((contMDiffAt_iff_contDiffAt.mp hE_at).differentiableAt (by simp)).hasFDerivAt.comp
      z ((contDiff_scaleV4D ρ).differentiable (by simp) z).hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C.disc.extMap (scaleV4D ρ z)) ∘
      C.disc.extMap) ∘ scaleV4D ρ) z)
    rw [hch.fderiv]; exact h.comp (scaleV4D_bijective_fderiv hρ_pos.ne' z)
  have hEρ_bij (p : StandardHandle) :=
    hEρ_bij_gen (handleToEuc4 p) (by rw [hsh_eq]; exact C.bij_fderiv (shrinkH p))
  have hBdy_inj : Injective (fun p : attachingRegion => Eρ (handleToEuc4 p.1)) := fun p q hEq => by
    have h1 : b.map ⟨shrinkH p.1, p.2⟩ = b.map ⟨shrinkH q.1, q.2⟩ := by
      rw [← C.disc.agrees_boundary, ← C.disc.agrees_boundary, ← hEρ_fr, ← hEρ_fr]; exact hEq
    have h2 : shrinkH p.1 = shrinkH q.1 := congrArg Subtype.val (b.isEmbedding.injective h1)
    have hp1 : p.1.1 = q.1.1 := by simpa [shrinkH] using congrArg Prod.fst h2
    have hp2 : ρ • p.1.2.1 = ρ • q.1.2.1 := by
      simpa [shrinkH] using congrArg (fun x : StandardHandle => x.2.1) h2
    exact Subtype.ext (Prod.ext hp1 (Subtype.ext (smul_right_injective Euc2 hρ_pos.ne' hp2)))
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  let b' : FramedDiskBoundary M K_obs :=
    { map := fun p => Eρ (handleToEuc4 p.1)
      isEmbedding := ((hEρ_cd.continuous.comp
        (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding hBdy_inj).isEmbedding
      disjoint_obstacle := (C.disc.disjoint_K.mono_left hEρ_sub).mono_left (by
        rintro _ ⟨p, rfl⟩; exact ⟨handleToEuc4 p.1, ⟨p.1, mem_univ _, rfl⟩, rfl⟩) }
  let D' : CInfFramedDisc b' :=
    cinfFramedDisc_of_global_smooth_l4 b' Eρ hEρ_cd (fun _ => rfl)
      (C.disc.disjoint_K.mono_left hEρ_sub) hEρ_bij
  have hOpen : Disjoint (D'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b'.map) := by
    rw [disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    have h1 : D'.framing p ∈ C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
      ⟨shrinkH p, hp, (hEρ_fr p).symm⟩
    have h2 : D'.framing p ∈ range b.map :=
      ⟨⟨shrinkH q.1, q.2⟩,
        (C.disc.agrees_boundary ⟨shrinkH q.1, q.2⟩).symm.trans ((hEρ_fr q.1).symm.trans hq)⟩
    exact disjoint_left.mp C.open_disj_bdy h1 h2
  let C' : SmoothCap4D b' := ⟨D', hEρ_bij, hOpen⟩
  have hCoreEq : ∀ u ∈ ClosedD2, discCoreMap4D C'.disc u = discCoreMap4D C.disc u := fun u _ =>
    congrArg C.disc.extMap (hscale0 u)
  obtain ⟨hdp', htr', hnt', hsi'⟩ :=
    l4Disk_preserve_dp_invariants_of_eqCore orient C C' hCoreEq hGen.dp_open hGen.transverse hGen.no_triple
  have hCoreEq_pt (u : ClosedD2) : C'.disc.core u = C.disc.core u := by
    rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hCoreEq u.1 u.2
  refine ⟨ρ, b', C', hρ_pos, hρ_le1, rfl, fun u => congrArg C.disc.extMap (hscale0 u),
    fun u hu => hEρ_bij_gen (euc2ProdToEuc4 (u, 0)) (by rwa [hscale0 u]),
    by rintro _ ⟨p, rfl⟩; exact ⟨shrinkH p, (hEρ_fr p).symm⟩,
    ?_, ⟨hdp', htr', hnt', hGen.dp_fin.subset fun p ⟨hne, hEq⟩ =>
      ⟨hne, by rwa [← hCoreEq_pt p.1, ← hCoreEq_pt p.2]⟩⟩, hsi'⟩
  rintro _ ⟨p, rfl⟩
  change C.disc.extMap (scaleV4D ρ (handleToEuc4 p)) ∈ Ω_open
  apply hη_sub
  refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
    ⟨(p.1.1, 0), ⟨p.1.2, rfl⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm]; unfold scaleV4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have h := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ • p.2.1) p.1.1 0
  rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρ_pos.le] at h
  nlinarith [mem_closedBall_zero_iff.mp p.2.2]

omit [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Local compactness of a 4-manifold: any compact `A ⊆ W` (`W` open) has an open neighborhood `V`
with `A ⊆ V`, `closure V ⊆ W`, and `IsCompact (closure V)`. -/
theorem p1bStep2_exists_open_compactClosure_of_compact
    {A W : Set M} (hA_cpt : IsCompact A) (hW_open : IsOpen W) (hAW : A ⊆ W) :
    ∃ V : Set M, IsOpen V ∧ A ⊆ V ∧ closure V ⊆ W ∧ IsCompact (closure V) := by
  have hpt : ∀ x ∈ A, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ closure V ⊆ W ∧ IsCompact (closure V) := by
    intro x hx
    let e := chartAt Euc4 x
    let T_open : Set Euc4 := e.target ∩ e.symm ⁻¹' W
    have hTo : IsOpen T_open :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target hW_open
    have hxT : e x ∈ T_open := ⟨e.map_source (mem_chart_source Euc4 x), by
      change e.symm (e x) ∈ W; rw [e.left_inv (mem_chart_source Euc4 x)]; exact hAW hx⟩
    obtain ⟨δ, hδ0, hδ_sub⟩ := Metric.isOpen_iff.mp hTo (e x) hxT
    have hcl_sub : Metric.closedBall (e x) (δ / 2) ⊆ T_open :=
      (Metric.closedBall_subset_ball (half_lt_self hδ0)).trans hδ_sub
    let V : Set M := e.source ∩ e ⁻¹' Metric.ball (e x) (δ / 2)
    have hVo : IsOpen V := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hxV : x ∈ V := ⟨mem_chart_source Euc4 x, Metric.mem_ball_self (half_pos hδ0)⟩
    let Kx : Set M := e.symm '' Metric.closedBall (e x) (δ / 2)
    have hKx_cpt : IsCompact Kx :=
      (isCompact_closedBall (e x) (δ / 2)).image_of_continuousOn
        (e.continuousOn_symm.mono (hcl_sub.trans inter_subset_left))
    have hVK : V ⊆ Kx := fun y hy =>
      ⟨e y, Metric.ball_subset_closedBall hy.2, e.left_inv hy.1⟩
    have hclV_K : closure V ⊆ Kx := closure_minimal hVK hKx_cpt.isClosed
    have hKW : Kx ⊆ W := by
      rintro _ ⟨z, hz, rfl⟩; exact (hcl_sub hz).2
    exact ⟨V, hVo, hxV, hclV_K.trans hKW, hKx_cpt.of_isClosed_subset isClosed_closure hclV_K⟩
  choose V hVo hxV hclW hclCpt using fun x : A => hpt x.1 x.2
  obtain ⟨s, hs⟩ := hA_cpt.elim_finite_subcover (fun x : A => V x) hVo
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  have hKcl_cpt : IsCompact (⋃ a ∈ s, closure (V a)) :=
    s.finite_toSet.isCompact_biUnion fun a _ => hclCpt a
  have hSub_cl : closure (⋃ a ∈ s, V a) ⊆ ⋃ a ∈ s, closure (V a) :=
    closure_minimal (iUnion₂_mono fun _ _ => subset_closure) hKcl_cpt.isClosed
  refine ⟨⋃ a ∈ s, V a, isOpen_biUnion fun a _ => hVo a, hs,
    hSub_cl.trans (iUnion₂_subset fun a _ => hclW a),
    hKcl_cpt.of_isClosed_subset isClosed_closure hSub_cl⟩

end CapHelpers

/-! ## Section 2 — Tower & Six-Level Disjointness Helpers -/

section TowerDisjointness

/-- Every terminal boundary of an admissible non-terminal tower is disjoint from its inlet. -/
lemma p1bStep2_terminal_disj_attaching {m : StageType} (r : TowerStage m) (h : r.Outlet → Tower)
    (hAdm : (Tower.attach r h).Admissible) (t : (Tower.attach r h).Terminal) :
    Disjoint ((Tower.attach r h).terminalBoundary t).support
      (Tower.attach r h).attachingBoundary.support :=
  (hAdm.internal t.1).mono_left ((h t.1).outlet_subset t.2)

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

/-- `H5.U l` is disjoint from every foreign `(R6 m).extra.T6.baseCarrier` (`l ≠ m`). -/
lemma p1bStep2_U_disj_foreign_baseCarrier
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    (R6 : ∀ j, P1BDirectRerootedSixLevelRim D H5 j) {l m : OG.κ} (hlm : l ≠ m) :
    Disjoint (H5.U l) (R6 m).extra.T6.baseCarrier := by
  refine disjoint_union_right.mpr ⟨?_, ?_⟩
  · exact (H5.U_pw hlm).mono_right
      ((image_mono (R6 m).extra.T6.base_sub).trans (R6 m).extra.T6.image_sub)
  · rw [disjoint_left]; intro x hxU hxC
    have hxSt : x ∈ (D.G_W m).stage1.toThickened.thickening := (R6 m).extra.T6.collar_sub_stage1 hxC
    have hxNotB : x ∉ range (OG.b_W m).map := fun hb =>
      H5.U_sub_ext l hxU (p1bStep2_bW_sub_obstacleWExt m hb)
    exact disjoint_left.mp (H5.U_pw hlm) hxU
      (H5.carrier_sdiff_sub m ⟨Or.inl (Or.inl (Or.inl (H5.stage1_eq m ▸ hxSt))), hxNotB⟩)

/-- Every 6-level tower decomposes as `Tower.attach r₁ h₁` with `r₁ : TowerStage .uncapped`
and every child `h₁ i` having 5 levels (in particular non-terminal). -/
lemma p1bStep2_sixLevel_attach
    {D : P1BDirectPreparedData ε P OG} {U : OG.κ → Set M} {l : OG.κ}
    (T6 : P1BDirectRerootedSixLevel D U l) :
    ∃ (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower),
      T6.tower = Tower.attach r₁ h₁ ∧
      ∀ i : r₁.Outlet, (h₁ i).HasLevels
        [.uncapped, .uncapped, .uncapped, .uncapped, .partiallyCapped] := by
  have hLvl := T6.levels
  cases hT : T6.tower with
  | terminal _ => rw [hT] at hLvl; simp [p1bSixLevelBodyPattern] at hLvl
  | @attach τ r₁ h₁ =>
    cases τ with
    | partiallyCapped => rw [hT] at hLvl; simp [p1bSixLevelBodyPattern] at hLvl
    | uncapped =>
      rw [hT] at hLvl
      rcases hLvl with ⟨rest, hEq, hkids⟩
      have hrest : rest = [.uncapped, .uncapped, .uncapped, .uncapped, .partiallyCapped] := by
        simpa [p1bSixLevelBodyPattern] using hEq.symm
      exact ⟨r₁, h₁, rfl, hrest ▸ hkids⟩

/-- Every terminal boundary of a 6-level `P1BDirectRerootedSixLevelExtra` lies inside some higher
child `(h₁ i₀).support`, is disjoint from `r₁.surface.image`, and misses `range (D.Q.dual k).framing`. -/
lemma p1bStep2_sixLevel_terminal_disj_stage1_dual
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {k : OG.κ} (E : P1BDirectRerootedSixLevelExtra D H5 k)
    {r₁ : TowerStage .uncapped} {h₁ : r₁.Outlet → Tower}
    (hT : E.T6.tower = Tower.attach r₁ h₁)
    (hkids : ∀ i : r₁.Outlet, (h₁ i).HasLevels
      [.uncapped, .uncapped, .uncapped, .uncapped, .partiallyCapped])
    (t : E.T6.tower.Terminal) :
    (∃ i₀ : r₁.Outlet, (E.T6.tower.terminalBoundary t).support ⊆ (h₁ i₀).support) ∧
    Disjoint (E.T6.Φ '' (E.T6.tower.terminalBoundary t).support) (E.T6.Φ '' r₁.surface.image) ∧
    Disjoint (E.T6.Φ '' (E.T6.tower.terminalBoundary t).support) (range (D.Q.dual k).framing) := by
  let t' : (Tower.attach r₁ h₁).Terminal := p1bStep2_castTerminal hT t
  have hbd_eq : E.T6.tower.terminalBoundary t = (h₁ t'.1).terminalBoundary t'.2 :=
    (p1bStep2_castTerminal_boundary hT t).symm
  have hsub_hi : (E.T6.tower.terminalBoundary t).support ⊆ (h₁ t'.1).support := by
    rw [hbd_eq]; exact (h₁ t'.1).outlet_subset t'.2
  have hAdm : (Tower.attach r₁ h₁).Admissible := hT ▸ E.T6.admissible
  have hdisj_r1_model : Disjoint ((E.T6.tower.terminalBoundary t).support) r₁.surface.image := by
    rw [disjoint_left]; intro z hzt hzr1
    have hct : z ∈ (h₁ t'.1).attachingBoundary.support :=
      hAdm.contact t'.1 ▸ ⟨r₁.body hzr1, hsub_hi hzt⟩
    have hkl := hkids t'.1
    cases hh : h₁ t'.1 with
    | terminal _ => rw [hh] at hkl; simp at hkl
    | @attach τ₂ r₂ h₂ =>
      have hAdm2 : (Tower.attach r₂ h₂).Admissible := hh ▸ hAdm.1 t'.1
      have hzt2 : z ∈ ((Tower.attach r₂ h₂).terminalBoundary (p1bStep2_castTerminal hh t'.2)).support := by
        rw [p1bStep2_castTerminal_boundary hh t'.2, ← hbd_eq]; exact hzt
      have hct2 : z ∈ (Tower.attach r₂ h₂).attachingBoundary.support := by
        rw [← hh]; exact hct
      exact disjoint_left.mp (p1bStep2_terminal_disj_attaching r₂ h₂ hAdm2 _) hzt2 hct2
  refine ⟨⟨t'.1, hsub_hi⟩, ?_, ?_⟩
  · rw [disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have hW1 : z₁ ∈ E.T6.W := E.T6.base_sub (Or.inl (E.T6.tower.outlet_subset t hz₁))
    have hW2 : z₂ ∈ E.T6.W := E.T6.base_sub (Or.inl (by
      rw [hT]; exact (r₁.body.trans (Tower.stage h₁)) hz₂))
    exact disjoint_left.mp hdisj_r1_model hz₁ ((E.T6.injective hW1 hW2 hEq.symm) ▸ hz₂)
  · exact (E.dual_higher_clear r₁ h₁ hT t'.1).symm.mono_left (image_mono hsub_hi)

/-- Compactness, `D.Q.dual l` clearance, and inner Stage-1 clearance for the standard Stage-1
protected set `C_extra ∪ (range collarMap ∪ Φ '' L) ∪ ⋃ i, Φ '' (h₁ i).support`. -/
lemma p1bStep2_stage1_avoid_C_avoid
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {l : OG.κ} (ER : P1BDirectRerootedSixLevelRim D H5 l)
    {r₁ : TowerStage .uncapped} {h₁ : r₁.Outlet → Tower}
    (hT : ER.extra.T6.tower = Tower.attach r₁ h₁)
    {C_extra : Set M} (hCe_cpt : IsCompact C_extra)
    (hCe_dual : Disjoint (range (D.Q.dual l).framing) C_extra)
    (hCe_r1 : Disjoint C_extra (ER.extra.T6.Φ '' r₁.surface.image)) :
    let C_avoid := C_extra ∪ (range ER.extra.T6.collar.collarMap ∪ ER.extra.T6.Φ '' ER.extra.T6.L) ∪
      ⋃ i : r₁.Outlet, ER.extra.T6.Φ '' (h₁ i).support
    IsCompact C_avoid ∧
    Disjoint (range (D.Q.dual l).framing) C_avoid ∧
    Disjoint C_avoid
      (ER.extra.T6.Φ '' r₁.surface.image \
        (range ER.extra.T6.collar.collarMap ∪ ER.extra.T6.Φ '' ER.extra.T6.L ∪
          ER.extra.T6.Φ '' (r₁.surface.parametrization '' r₁.surface.sites.axisCircles))) := by
  let E := ER.extra
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  have hCol_cpt : IsCompact (range E.T6.collar.collarMap ∪ E.T6.Φ '' E.T6.L) :=
    (isCompact_range E.T6.collar.isEmbedding.continuous).union
      (E.T6.compactL.image_of_continuousOn
        (E.T6.smooth.continuousOn.mono (subset_union_right.trans E.T6.base_sub)))
  have hKids_cpt : IsCompact (⋃ i : r₁.Outlet, E.T6.Φ '' (h₁ i).support) :=
    isCompact_iUnion fun i => (h₁ i).compact_support.image_of_continuousOn
      (E.T6.smooth.continuousOn.mono
        (((Tower.child_subset h₁ i).trans (hT ▸ Subset.rfl)).trans
          (subset_union_left.trans E.T6.base_sub)))
  refine ⟨(hCe_cpt.union hCol_cpt).union hKids_cpt, ?_, ?_⟩
  · rw [disjoint_union_right, disjoint_union_right, disjoint_union_right, disjoint_iUnion_right]
    exact ⟨⟨hCe_dual, E.dual_collar_clear, audit_p1bStep2_extra_dual_L_clear E⟩,
      E.dual_higher_clear r₁ h₁ hT⟩
  · have hAdm : (Tower.attach r₁ h₁).Admissible := hT ▸ E.T6.admissible
    rw [disjoint_union_left, disjoint_union_left, disjoint_iUnion_left]
    refine ⟨⟨hCe_r1.mono_right sdiff_subset,
      disjoint_left.mpr fun _ hx hmem => hmem.2 (Or.inl hx)⟩, fun i => ?_⟩
    rw [disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨⟨z₂, hz₂, hEq⟩, hnot⟩
    have hW1 : z₁ ∈ E.T6.W := E.T6.base_sub (Or.inl (by
      rw [hT]; exact Tower.child_subset h₁ i hz₁))
    have hW2 : z₂ ∈ E.T6.W := E.T6.base_sub (Or.inl (by
      rw [hT]; exact (r₁.body.trans (Tower.stage h₁)) hz₂))
    have hzEq : z₁ = z₂ := E.T6.injective hW1 hW2 hEq.symm
    subst hzEq
    have hct : z₁ ∈ (h₁ i).attachingBoundary.support :=
      hAdm.contact i ▸ ⟨r₁.body hz₂, hz₁⟩
    rw [(hAdm.entry i).framedCircle_image_eq] at hct
    apply hnot; right
    change E.T6.Φ z₁ ∈ E.T6.Φ '' (r₁.surface.parametrization '' r₁.surface.sites.axisCircles)
    refine ⟨z₁, ?_, rfl⟩
    change z₁ ∈ (r₁.surface.outgoingBoundary i.1).support at hct
    rw [(r₁.surface.outgoingBoundary i.1).image_eq_range_circle] at hct
    obtain ⟨u, rfl⟩ := hct
    rw [r₁.surface.circle_outgoingBoundary i.1]
    exact ⟨r₁.surface.sites.generatingCircle i.1.1.1 i.1.2 u,
      mem_iUnion₂.mpr ⟨i.1.1.1, i.1.1.2, i.1.2.coordinateCircle u, coordinateCircle_axes i.1.2 u, rfl⟩, rfl⟩

/-- Shrink `d` close to `1` so the raw terminal collar avoids `E.T6.baseCarrier` on `{d < ‖u‖ < 1}`
and maps inside any open `O` containing the terminal boundary circle `Φ '' bc.support`. -/
theorem p1bStep2_collar_raw_clean_near_circle
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {k : OG.κ} (E : P1BDirectRerootedSixLevelExtra D H5 k)
    (t : E.T6.tower.Terminal)
    {O : Set M} (hO_open : IsOpen O)
    (hO_sub : E.T6.Φ '' (E.T6.tower.terminalBoundary t).support ⊆ O)
    {d₀ R₀ : ℝ} (hd₀_lt1 : d₀ < 1) (hR₀_gt1 : 1 < R₀)
    (hRaw_cont : ContinuousOn
      (fun u : Euc2 => (E.T6.Φ ∘ (E.T6.tower.terminalBoundary t).chart ∘
        complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0)))
      {u : Euc2 | d₀ < ‖u‖ ∧ ‖u‖ < R₀}) :
    ∃ d₁ R₁ : ℝ, d₀ < d₁ ∧ d₁ < 1 ∧ 1 < R₁ ∧ R₁ < R₀ ∧
      (∀ u : Euc2, d₁ < ‖u‖ → ‖u‖ < R₁ →
        (E.T6.Φ ∘ (E.T6.tower.terminalBoundary t).chart ∘
          complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0)) ∈ O) ∧
      (∀ u : Euc2, d₁ < ‖u‖ → ‖u‖ < 1 →
        (E.T6.Φ ∘ (E.T6.tower.terminalBoundary t).chart ∘
          complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0)) ∉ E.T6.baseCarrier) := by
  let bc := E.T6.tower.terminalBoundary t
  let raw : Euc2 → M := fun u => (E.T6.Φ ∘ bc.chart ∘ complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0))
  have hCol_cpt : IsCompact (range E.T6.collar.collarMap) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
        IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
    exact isCompact_range E.T6.collar.isEmbedding.continuous
  have hbc_disj_col : Disjoint (E.T6.Φ '' bc.support) (range E.T6.collar.collarMap) := by
    have h1 : Disjoint (E.T6.Φ '' bc.support)
        ((D.G_W k).stage1.baseMap '' (handleToEuc4 ''
          (puncturedDiscBase (D.G_W k).stage1.toThickened.genus (D.G_W k).stage1.genus_pos ∩
            {p : StandardHandle | 1 / 2 - 2 * E.δ_push ≤ ‖(D.Q.diskReparam k).symm p.1.1‖}))) := by
      have hsub : bc.support ⊆ (E.stage6 (p1bStep2_terminalStage6Site E t).1).interiorSupport := by
        change (E.T6.tower.terminalBoundary t).support ⊆ _
        rw [p1bStep2_terminalBoundary_eq_stage6_outgoing E t]
        exact (E.stage6 (p1bStep2_terminalStage6Site E t).1).tips
          ⟨((p1bStep2_terminalStage6Site E t).2, .second), Or.inr rfl⟩
      exact (E.stage6_int_disj_annulus (p1bStep2_terminalStage6Site E t).1).mono_left (image_mono hsub)
    refine h1.mono_right (subset_union_left.trans (E.collar_L_sub_pushBox.trans ?_))
    rintro _ ⟨_, ⟨⟨w, v⟩, ⟨hlo, hhi, hv⟩, rfl⟩, rfl⟩
    have hw1 : ‖w‖ ≤ 1 := by
      have hm : w ∈ D.Q.diskReparam k '' ClosedD2 :=
        ⟨(D.Q.diskReparam k).symm w, mem_closedBall_zero_iff.mpr hhi,
          (D.Q.diskReparam k).apply_symm_apply w⟩
      rw [D.Q.diskReparam_closed k] at hm; exact mem_closedBall_zero_iff.mp hm
    have hw_pd : ∀ j : Fin (D.G_W k).stage1.toThickened.genus,
        punctureRadius (D.G_W k).stage1.toThickened.genus ≤
          ‖w - punctureCenter (D.G_W k).stage1.toThickened.genus j‖ := fun j => by
      by_contra hlt; push Not at hlt
      have h2 := E.hδ_push_punc j ((D.Q.diskReparam k).symm w)
        (by rw [(D.Q.diskReparam k).apply_symm_apply]; exact hlt.le)
      linarith [E.hδ_push_pos]
    exact ⟨handleToEuc4 (⟨w, mem_closedBall_zero_iff.mpr hw1⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩),
      ⟨(⟨w, mem_closedBall_zero_iff.mpr hw1⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩),
        ⟨hw_pd, by dsimp; linarith [E.hδ_push_pos]⟩, rfl⟩, rfl⟩
  let O' : Set M := O ∩ (range E.T6.collar.collarMap)ᶜ
  have hO'_open : IsOpen O' := hO_open.inter hCol_cpt.isClosed.isOpen_compl
  let Ann0 : Set Euc2 := {u : Euc2 | d₀ < ‖u‖ ∧ ‖u‖ < R₀}
  have hAnn0_o : IsOpen Ann0 :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hS1_sub : Metric.sphere (0 : Euc2) 1 ⊆ Ann0 ∩ raw ⁻¹' O' := by
    intro u hu
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hmem_bc : bc.chart (complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u, 0))) ∈ bc.support :=
      ⟨_, attachingCircle_iff.mpr ⟨by simp [complexTwoToEuc4CLE_A8_symm_apply,
        complexToEuc2CLE_A8_symm_norm, hu1], by simp [complexTwoToEuc4CLE_A8_symm_apply]⟩, rfl⟩
    exact ⟨⟨by linarith, by linarith⟩, hO_sub ⟨_, hmem_bc, rfl⟩,
      fun hc => disjoint_left.mp hbc_disj_col ⟨_, hmem_bc, rfl⟩ hc⟩
  obtain ⟨δ₁, hδ₁0, hδ₁_sub⟩ := (isCompact_sphere (0 : Euc2) 1).exists_thickening_subset_open
    (hRaw_cont.isOpen_inter_preimage hAnn0_o hO'_open) hS1_sub
  -- Also shrink so `bc.chart = D_o t` and `bc.chart ∈ E.T6.W` near `attachingCircle`!
  obtain ⟨H, hHo, hHcont, hHd⟩ := bc.diffeoOn.extends_to_open isCompact_attachingCircle
  have hNearW : (fun z : complexTwoSpace => z ∈ H ∩ bc.chart ⁻¹' E.T6.W) =ᶠ[𝓝ˢ attachingCircle]
      (fun _ => True) := by
    filter_upwards [(hHd.cont.isOpen_inter_preimage hHo E.T6.openW).mem_nhdsSet.mpr (fun z hz =>
      ⟨hHcont hz, E.T6.base_sub (Or.inl (E.T6.tower.outlet_subset t ⟨z, hz, rfl⟩))⟩)] with z hz
    exact propext ⟨fun _ => trivial, fun _ => hz⟩
  obtain ⟨q₁, _, hq₁0, _, hs₁0, _, hboxW⟩ := exists_annular_box_of_eventuallyEq_attachingCircle_ST hNearW
  obtain ⟨q₂, _, hq₂0, _, hs₂0, _, hboxG⟩ :=
    exists_annular_box_of_eventuallyEq_attachingCircle_ST (E.T6.D_germ t)
  let δ : ℝ := min (δ₁ / 2) (min (q₁ / 2) (min (q₂ / 2) (min ((1 - d₀) / 2) ((R₀ - 1) / 2))))
  have hδ0 : 0 < δ := lt_min (half_pos hδ₁0) (lt_min (half_pos hq₁0)
    (lt_min (half_pos hq₂0) (lt_min (by linarith) (by linarith))))
  have hδ_lt1 : δ < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁0)
  have hδ_q1 : δ < q₁ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hq₁0)
  have hδ_q2 : δ < q₂ := lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (half_lt_self hq₂0)
  have hδ_d : δ < 1 - d₀ := lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) (by linarith)
  have hδ_R : δ < R₀ - 1 := lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) (by linarith)
  have hu_O' : ∀ u : Euc2, 1 - δ < ‖u‖ → ‖u‖ < 1 + δ → raw u ∈ O' := fun u hu1 hu2 => by
    have hun : ‖u‖ ≠ 0 := by linarith
    let u0 : Euc2 := ‖u‖⁻¹ • u
    have hu0_mem : u0 ∈ Metric.sphere (0 : Euc2) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg u),
        inv_mul_cancel₀ hun]
    have hdist : dist u u0 < δ₁ := by
      rw [dist_eq_norm]
      have hsub : u - u0 = (1 - ‖u‖⁻¹) • u := by rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, show |1 - ‖u‖⁻¹| * ‖u‖ = |‖u‖ - 1| by
        rw [← abs_of_pos (show 0 < ‖u‖ by linarith), ← abs_mul]
        congr 1; field_simp [hun]; rw [abs_of_pos (show 0 < ‖u‖ by linarith)]; ring]
      exact (abs_lt.mpr ⟨by linarith, by linarith⟩).trans hδ_lt1
    exact (hδ₁_sub (Metric.mem_thickening_iff.mpr ⟨u0, hu0_mem, hdist⟩)).2
  refine ⟨1 - δ, 1 + δ, by linarith, by linarith, by linarith, by linarith,
    fun u hu1 hu2 => (hu_O' u hu1 hu2).1, fun u hu1 hu2 hbase => ?_⟩
  rcases hbase with ⟨y, hy, hEqy⟩ | hcol
  · let z : complexTwoSpace := (complexToEuc2CLE_A8.symm u, 0)
    have hz_eq : complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u, 0)) = z := by
      simp [z, complexTwoToEuc4CLE_A8_symm_apply]
    have hz1 : ‖z.1‖ = ‖u‖ := complexToEuc2CLE_A8_symm_norm u
    have hzW : bc.chart z ∈ E.T6.W :=
      ((hboxW z (by rw [hz1]; linarith) (by rw [hz1]; linarith) (by simpa [z] using hs₁0)).mpr trivial).2
    have hD_eq : E.T6.D_o t z = bc.chart z :=
      hboxG z (by rw [hz1]; linarith) (by rw [hz1]; linarith) (by simpa [z] using hs₂0)
    have hyz : bc.chart z = y :=
      E.T6.injective hzW (E.T6.base_sub hy) (by simpa [raw, hz_eq] using hEqy.symm)
    have hinU : E.T6.D_o t z ∈ E.T6.U_mod t :=
      E.T6.model_disk t ⟨z, ⟨mem_ball_zero_iff.mpr (hz1.trans_lt hu2), rfl⟩, rfl⟩
    exact disjoint_left.mp (E.T6.model_avoid t) hinU (hD_eq.trans hyz ▸ hy)
  · exact (hu_O' u hu1 (by linarith)).2 hcol

end TowerDisjointness

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_eliminate_triples_rel_collar
#print axioms Poincare4DModern.Core.p1bStep2_annular_box_of_collarGerm
#print axioms Poincare4DModern.Core.p1bStep2_thin_full_framing_into_open
#print axioms Poincare4DModern.Core.p1bStep2_stage1_avoid_C_avoid
#print axioms Poincare4DModern.Core.p1bStep2_collar_raw_clean_near_circle
