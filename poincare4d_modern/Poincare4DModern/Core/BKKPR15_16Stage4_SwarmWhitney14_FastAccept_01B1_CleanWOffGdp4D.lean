import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney14_FastAccept_01A_SymShieldAndGenericTools4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part1C_RibbonPushoffAndFill4D

/-!
# SwarmWhitney14 FastAccept 01B1: Global Diffeomorphism Gluing & Clearing `W_l` off `Z_G_dp`

Provides:
1. Reusable global `C^∞` diffeomorphism tools (used by both `01B1` and `02_RibbonPushoffWhitney4D`):
   - `swarmW14_euc4_move_point_in_ball`: compactly supported `Euc4` diffeomorphism inside `ball c r`
     mapping `p ↦ q` for any `p, q ∈ ball c (r / 4)`.
   - `swarmW14_chart_lift_diffeo`: conjugates a `closedBall c r`-supported `Euc4` diffeomorphism
     into a global `C^∞` diffeomorphism `M ≃ₜ M`.
   - `swarmW14_glue_disjoint_diffeos`: glues a locally finite pairwise-disjoint family of
     closed-supported `C^∞` diffeomorphisms into a single global `C^∞` diffeomorphism `M ≃ₜ M`.
   - `swarmW14_isManifoldTransverseAt_comp_diffeo`: transports 4D transversality through any global
     `C^∞` diffeomorphism `Ψ : M ≃ₜ M`.
   - `swarmW14_diffeo_comp_disc`: pushes a `CInfFramedDisc b` forward by a global `C^∞`
     diffeomorphism fixing `Set.range b.map` and `K`.
   - `swarmW14_transport_fineStage3Bundle`: transports an entire `SwarmW14FineStage3Bundle` by any
     global `C^∞` diffeomorphism fixing `stage3WhitneyObstacle`, `outerCollar`, `slipChart`, and
     the `{7/16 ≤ ‖p.1‖}` bands while preserving `p1aFineStage3Radius`.
2. `swarmW14_exists_fineStage3Bundle_avoid_Gdp`: pushes `B.S3.S.whitney` off every double point
   and cross-intersection of `A.G` (`swarmW14GDoublePoints A`), ensuring that all small parallel
   push-offs of `A.G` automatically have zero triple points with `W_l`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Global `C^∞` Diffeomorphism Tools & Disc/Bundle Transport -/

section GlobalDiffeoTools

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Compactly supported `C^∞` diffeomorphism of `Euc4` supported in `closedBall c r` mapping
`p ↦ q` whenever `p, q ∈ Metric.ball c (r / 4)` (via 4 coordinate slides from `exists_euc4_boxSlide`). -/
theorem swarmW14_euc4_move_point_in_ball (c p q : Euc4) {rad : ℝ} (hrad : 0 < rad)
    (hp : p ∈ Metric.ball c (rad / 4)) (hq : q ∈ Metric.ball c (rad / 4)) :
    ∃ Φ : Euc4 ≃ₜ Euc4,
      ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
      Φ p = q ∧
      ∀ z : Euc4, z ∉ Metric.closedBall c rad → Φ z = z ∧ Φ.symm z = z := by
  let lo : Fin 4 → ℝ := fun j => c j - rad / 2
  let ilo : Fin 4 → ℝ := fun j => c j - rad / 4
  let ihi : Fin 4 → ℝ := fun j => c j + rad / 4
  let hi : Fin 4 → ℝ := fun j => c j + rad / 2
  have hlo : ∀ j, lo j < ilo j := fun j => by dsimp only [lo, ilo]; linarith
  have hmid : ∀ j, ilo j ≤ ihi j := fun j => by dsimp only [ilo, ihi]; linarith
  have hhi : ∀ j, ihi j < hi j := fun j => by dsimp only [ihi, hi]; linarith
  have hcoord : ∀ x : Euc4, x ∈ Metric.ball c (rad / 4) → ∀ j : Fin 4, ilo j ≤ x j ∧ x j ≤ ihi j := by
    intro x hx j
    have h1 : |x j - c j| ≤ rad / 4 := by
      have h2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x - c) j).trans (dist_eq_norm x c ▸ (Metric.mem_ball.mp hx).le)
      simpa [PiLp.sub_apply] using h2
    have h3 := abs_le.mp h1
    dsimp only [ilo, ihi]; constructor <;> linarith
  have hbox_out : ∀ z : Euc4, z ∉ Metric.closedBall c rad → ∃ j : Fin 4, z j ≤ lo j ∨ hi j ≤ z j := by
    intro z hz
    by_contra hall; push Not at hall
    apply hz; rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖z - c‖ ^ 2 ≤ rad ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have hj : ∀ j : Fin 4, ‖(z - c) j‖ ^ 2 ≤ (rad / 2) ^ 2 := fun j => by
        rw [Real.norm_eq_abs, sq_abs]
        have h1 : c j - rad / 2 < z j := (hall j).1
        have h2 : z j < c j + rad / 2 := (hall j).2
        have ha : |z j - c j| ≤ rad / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        simpa [PiLp.sub_apply] using sq_le_sq_of_abs_le ha
      linarith [hj 0, hj 1, hj 2, hj 3]
    nlinarith [norm_nonneg (z - c)]
  have hp_box := hcoord p hp
  have hq_box := hcoord q hq
  have hstep : ∀ i : Fin 4, ∃ Φ : Euc4 ≃ₜ Euc4,
      ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
      (∀ z j, j ≠ i → Φ z j = z j ∧ Φ.symm z j = z j) ∧
      (∀ z : Euc4, (∀ j ≠ i, ilo j ≤ z j ∧ z j ≤ ihi j) → z i = p i → Φ z i = q i) ∧
      (∀ z : Euc4, z ∉ Metric.closedBall c rad → Φ z = z ∧ Φ.symm z = z) := fun i => by
    obtain ⟨Φ, hcd, hscd, hoth, hmv, _, hout⟩ :=
      exists_euc4_boxSlide i lo ilo ihi hi hlo hmid hhi (hp_box i) (hq_box i)
    exact ⟨Φ, hcd, hscd, hoth, hmv, fun z hz => hout z (hbox_out z hz)⟩
  choose Φ hcd hscd hoth hmv hout using hstep
  let Ψ : Euc4 ≃ₜ Euc4 := ((Φ 0).trans (Φ 1)).trans ((Φ 2).trans (Φ 3))
  have hΨ_cd : ContDiff ℝ ∞ Ψ := ((hcd 3).comp (hcd 2)).comp ((hcd 1).comp (hcd 0))
  have hΨ_scd : ContDiff ℝ ∞ Ψ.symm := ((hscd 0).comp (hscd 1)).comp ((hscd 2).comp (hscd 3))
  let p1 : Euc4 := Φ 0 p
  let p2 : Euc4 := Φ 1 p1
  let p3 : Euc4 := Φ 2 p2
  let p4 : Euc4 := Φ 3 p3
  have hp1_c : p1 0 = q 0 ∧ p1 1 = p 1 ∧ p1 2 = p 2 ∧ p1 3 = p 3 :=
    ⟨hmv 0 p (fun j _ => hp_box j) rfl, (hoth 0 p 1 (by decide)).1,
     (hoth 0 p 2 (by decide)).1, (hoth 0 p 3 (by decide)).1⟩
  have hp1_box : ∀ j : Fin 4, ilo j ≤ p1 j ∧ p1 j ≤ ihi j := fun j => by
    fin_cases j
    · change ilo 0 ≤ p1 0 ∧ p1 0 ≤ ihi 0; rw [hp1_c.1]; exact hq_box 0
    · change ilo 1 ≤ p1 1 ∧ p1 1 ≤ ihi 1; rw [hp1_c.2.1]; exact hp_box 1
    · change ilo 2 ≤ p1 2 ∧ p1 2 ≤ ihi 2; rw [hp1_c.2.2.1]; exact hp_box 2
    · change ilo 3 ≤ p1 3 ∧ p1 3 ≤ ihi 3; rw [hp1_c.2.2.2]; exact hp_box 3
  have hp2_c : p2 0 = q 0 ∧ p2 1 = q 1 ∧ p2 2 = p 2 ∧ p2 3 = p 3 :=
    ⟨(hoth 1 p1 0 (by decide)).1.trans hp1_c.1, hmv 1 p1 (fun j _ => hp1_box j) hp1_c.2.1,
     (hoth 1 p1 2 (by decide)).1.trans hp1_c.2.2.1, (hoth 1 p1 3 (by decide)).1.trans hp1_c.2.2.2⟩
  have hp2_box : ∀ j : Fin 4, ilo j ≤ p2 j ∧ p2 j ≤ ihi j := fun j => by
    fin_cases j
    · change ilo 0 ≤ p2 0 ∧ p2 0 ≤ ihi 0; rw [hp2_c.1]; exact hq_box 0
    · change ilo 1 ≤ p2 1 ∧ p2 1 ≤ ihi 1; rw [hp2_c.2.1]; exact hq_box 1
    · change ilo 2 ≤ p2 2 ∧ p2 2 ≤ ihi 2; rw [hp2_c.2.2.1]; exact hp_box 2
    · change ilo 3 ≤ p2 3 ∧ p2 3 ≤ ihi 3; rw [hp2_c.2.2.2]; exact hp_box 3
  have hp3_c : p3 0 = q 0 ∧ p3 1 = q 1 ∧ p3 2 = q 2 ∧ p3 3 = p 3 :=
    ⟨(hoth 2 p2 0 (by decide)).1.trans hp2_c.1, (hoth 2 p2 1 (by decide)).1.trans hp2_c.2.1,
     hmv 2 p2 (fun j _ => hp2_box j) hp2_c.2.2.1, (hoth 2 p2 3 (by decide)).1.trans hp2_c.2.2.2⟩
  have hp3_box : ∀ j : Fin 4, ilo j ≤ p3 j ∧ p3 j ≤ ihi j := fun j => by
    fin_cases j
    · change ilo 0 ≤ p3 0 ∧ p3 0 ≤ ihi 0; rw [hp3_c.1]; exact hq_box 0
    · change ilo 1 ≤ p3 1 ∧ p3 1 ≤ ihi 1; rw [hp3_c.2.1]; exact hq_box 1
    · change ilo 2 ≤ p3 2 ∧ p3 2 ≤ ihi 2; rw [hp3_c.2.2.1]; exact hq_box 2
    · change ilo 3 ≤ p3 3 ∧ p3 3 ≤ ihi 3; rw [hp3_c.2.2.2]; exact hp_box 3
  have hp4_eq : p4 = q := by
    ext j; fin_cases j
    · exact (hoth 3 p3 0 (by decide)).1.trans hp3_c.1
    · exact (hoth 3 p3 1 (by decide)).1.trans hp3_c.2.1
    · exact (hoth 3 p3 2 (by decide)).1.trans hp3_c.2.2.1
    · exact hmv 3 p3 (fun j _ => hp3_box j) hp3_c.2.2.2
  refine ⟨Ψ, hΨ_cd, hΨ_scd, hp4_eq, fun z hz => ?_⟩
  constructor
  · change Φ 3 (Φ 2 (Φ 1 (Φ 0 z))) = z
    rw [(hout 0 z hz).1, (hout 1 z hz).1, (hout 2 z hz).1, (hout 3 z hz).1]
  · change (Φ 0).symm ((Φ 1).symm ((Φ 2).symm ((Φ 3).symm z))) = z
    rw [(hout 3 z hz).2, (hout 2 z hz).2, (hout 1 z hz).2, (hout 0 z hz).2]

omit [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Euc4) ∞ M] in
/-- Conjugates a `closedBall c rad`-supported `Euc4` diffeomorphism into a global `C^∞`
diffeomorphism `Φ : M ≃ₜ M` supported on `e.symm '' closedBall c rad ⊆ e.symm '' ball c r_out`. -/
theorem swarmW14_chart_lift_diffeo
    (e : OpenPartialHomeomorph M Euc4) (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {c : Euc4} {rad r_out : ℝ} (_hrad : 0 < rad) (hr_lt : rad < r_out)
    (hball : Metric.ball c r_out ⊆ e.target)
    (Φ_euc : Euc4 ≃ₜ Euc4)
    (hcd : ContDiff ℝ ∞ Φ_euc) (hscd : ContDiff ℝ ∞ Φ_euc.symm)
    (hsupp : ∀ z : Euc4, z ∉ Metric.closedBall c rad → Φ_euc z = z ∧ Φ_euc.symm z = z) :
    ∃ Φ : M ≃ₜ M,
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ.symm ∧
      (∀ z ∈ Metric.ball c r_out,
        Φ (e.symm z) = e.symm (Φ_euc z) ∧ Φ.symm (e.symm z) = e.symm (Φ_euc.symm z)) ∧
      (∀ m : M, m ∉ e.symm '' Metric.closedBall c rad → Φ m = m ∧ Φ.symm m = m) := by
  classical
  have hcl_sub_b : Metric.closedBall c rad ⊆ Metric.ball c r_out := Metric.closedBall_subset_ball hr_lt
  have hcl_sub_t : Metric.closedBall c rad ⊆ e.target := hcl_sub_b.trans hball
  have hΦ_pres_cl : ∀ z : Euc4, Φ_euc z ∈ Metric.closedBall c rad ↔ z ∈ Metric.closedBall c rad := by
    intro z; constructor
    · intro h; by_contra hnot; rw [(hsupp z hnot).1] at h; exact hnot h
    · intro h; by_contra hnot
      have h1 := (hsupp (Φ_euc z) hnot).2
      rw [Φ_euc.symm_apply_apply] at h1; exact hnot (h1 ▸ h)
  have hΦs_pres_cl : ∀ z : Euc4, Φ_euc.symm z ∈ Metric.closedBall c rad ↔ z ∈ Metric.closedBall c rad := by
    intro z; simpa using (hΦ_pres_cl (Φ_euc.symm z)).symm
  have hΦ_pres_b : ∀ z ∈ Metric.ball c r_out, Φ_euc z ∈ Metric.ball c r_out ∧ Φ_euc.symm z ∈ Metric.ball c r_out := by
    intro z hz
    constructor
    · by_cases hcl : z ∈ Metric.closedBall c rad
      · exact hcl_sub_b ((hΦ_pres_cl z).mpr hcl)
      · rwa [(hsupp z hcl).1]
    · by_cases hcl : z ∈ Metric.closedBall c rad
      · exact hcl_sub_b ((hΦs_pres_cl z).mpr hcl)
      · rwa [(hsupp z hcl).2]
  let U : Set M := e.symm '' Metric.ball c r_out
  let K_c : Set M := e.symm '' Metric.closedBall c rad
  have hU_eq : U = e.source ∩ e ⁻¹' Metric.ball c r_out := by
    ext m; constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e.map_target (hball hz), by change e (e.symm z) ∈ Metric.ball c r_out; rwa [e.right_inv (hball hz)]⟩
    · rintro ⟨hms, hmb⟩; exact ⟨e m, hmb, e.left_inv hms⟩
  have hU_open : IsOpen U := by
    rw [hU_eq]; exact e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hK_cl : IsClosed K_c :=
    ((isCompact_closedBall c rad).image_of_continuousOn (e.continuousOn_symm.mono hcl_sub_t)).isClosed
  have hK_sub_U : K_c ⊆ U := Set.image_mono hcl_sub_b
  let f : M → M := fun m => if m ∈ U then e.symm (Φ_euc (e m)) else m
  let g : M → M := fun m => if m ∈ U then e.symm (Φ_euc.symm (e m)) else m
  have hf_out : ∀ m, m ∉ K_c → f m = m := fun m hm => by
    dsimp only [f]; split_ifs with hU
    · rw [hU_eq] at hU
      have hnot : e m ∉ Metric.closedBall c rad := fun hcl => hm ⟨e m, hcl, e.left_inv hU.1⟩
      rw [(hsupp (e m) hnot).1, e.left_inv hU.1]
    · rfl
  have hg_out : ∀ m, m ∉ K_c → g m = m := fun m hm => by
    dsimp only [g]; split_ifs with hU
    · rw [hU_eq] at hU
      have hnot : e m ∉ Metric.closedBall c rad := fun hcl => hm ⟨e m, hcl, e.left_inv hU.1⟩
      rw [(hsupp (e m) hnot).2, e.left_inv hU.1]
    · rfl
  have hf_U : ∀ z ∈ Metric.ball c r_out, f (e.symm z) = e.symm (Φ_euc z) := fun z hz => by
    have hm : e.symm z ∈ U := ⟨z, hz, rfl⟩
    simp [f, hm, e.right_inv (hball hz)]
  have hg_U : ∀ z ∈ Metric.ball c r_out, g (e.symm z) = e.symm (Φ_euc.symm z) := fun z hz => by
    have hm : e.symm z ∈ U := ⟨z, hz, rfl⟩
    simp [g, hm, e.right_inv (hball hz)]
  have hleft : LeftInverse g f := fun m => by
    by_cases hU : m ∈ U
    · obtain ⟨z, hz, rfl⟩ := hU
      rw [hf_U z hz, hg_U _ (hΦ_pres_b z hz).1, Φ_euc.symm_apply_apply]
    · have hK : m ∉ K_c := fun h => hU (hK_sub_U h)
      rw [hf_out m hK, hg_out m hK]
  have hright : RightInverse g f := fun m => by
    by_cases hU : m ∈ U
    · obtain ⟨z, hz, rfl⟩ := hU
      rw [hg_U z hz, hf_U _ (hΦ_pres_b z hz).2, Φ_euc.apply_symm_apply]
    · have hK : m ∉ K_c := fun h => hU (hK_sub_U h)
      rw [hg_out m hK, hf_out m hK]
  have hf_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f := by
    intro m
    by_cases hU : m ∈ U
    · have hU' := hU_eq ▸ hU
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun x => e.symm (Φ_euc (e x))) m := by
        have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e m :=
          (contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hU'.1)
        have hes_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm (Φ_euc (e m)) :=
          (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
            (e.open_target.mem_nhds (hball (hΦ_pres_b (e m) hU'.2).1))
        exact hes_at.comp m (hcd.contMDiff.contMDiffAt.comp m he_at)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hU_open.mem_nhds hU] with x hx; simp [f, hx]
    · have hK : m ∉ K_c := fun h => hU (hK_sub_U h)
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hK_cl.isOpen_compl.mem_nhds hK] with x hx; exact hf_out x hx
  have hg_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ g := by
    intro m
    by_cases hU : m ∈ U
    · have hU' := hU_eq ▸ hU
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun x => e.symm (Φ_euc.symm (e x))) m := by
        have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e m :=
          (contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hU'.1)
        have hes_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm (Φ_euc.symm (e m)) :=
          (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
            (e.open_target.mem_nhds (hball (hΦ_pres_b (e m) hU'.2).2))
        exact hes_at.comp m (hscd.contMDiff.contMDiffAt.comp m he_at)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hU_open.mem_nhds hU] with x hx; simp [g, hx]
    · have hK : m ∉ K_c := fun h => hU (hK_sub_U h)
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hK_cl.isOpen_compl.mem_nhds hK] with x hx; exact hg_out x hx
  let Φ : M ≃ₜ M := {
    toFun := f
    invFun := g
    left_inv := hleft
    right_inv := hright
    continuous_toFun := hf_sm.continuous
    continuous_invFun := hg_sm.continuous
  }
  exact ⟨Φ, hf_sm, hg_sm, fun z hz => ⟨hf_U z hz, hg_U z hz⟩, fun m hm => ⟨hf_out m hm, hg_out m hm⟩⟩

omit [SecondCountableTopology M] [MetricSpace M] in
/-- Glues any locally finite pairwise-disjoint family of closed-supported `C^∞` diffeomorphisms
`Φ : α → (M ≃ₜ M)` (`K_s a ⊆ U a`, `IsClosed (K_s a)`, `IsOpen (U a)`, `Pairwise (Disjoint on U)`,
`LocallyFinite U`) into a single global `C^∞` diffeomorphism `Ψ : M ≃ₜ M`! -/
theorem swarmW14_glue_disjoint_diffeos
    [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {α : Type*} (U K_s : α → Set M) (Φ : α → (M ≃ₜ M))
    (hU_open : ∀ a, IsOpen (U a))
    (hK_cl : ∀ a, IsClosed (K_s a))
    (hK_sub : ∀ a, K_s a ⊆ U a)
    (hU_pw : Pairwise (Disjoint on U))
    (hU_lf : LocallyFinite U)
    (hΦ_cd : ∀ a, ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ a))
    (hΦ_scd : ∀ a, ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ a).symm)
    (hΦ_supp : ∀ a m, m ∉ K_s a → Φ a m = m ∧ (Φ a).symm m = m) :
    ∃ Ψ : M ≃ₜ M,
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ.symm ∧
      (∀ a m, m ∈ U a → Ψ m = Φ a m ∧ Ψ.symm m = (Φ a).symm m) ∧
      (∀ m, (∀ a, m ∉ K_s a) → Ψ m = m ∧ Ψ.symm m = m) := by
  classical
  have hΦ_pres_U : ∀ a m, m ∈ U a → Φ a m ∈ U a ∧ (Φ a).symm m ∈ U a := fun a m hm => by
    constructor
    · by_contra hnot
      have h1 := (hΦ_supp a (Φ a m) (fun h => hnot (hK_sub a h))).2
      rw [(Φ a).symm_apply_apply] at h1; exact hnot (h1 ▸ hm)
    · by_contra hnot
      have h1 := (hΦ_supp a ((Φ a).symm m) (fun h => hnot (hK_sub a h))).1
      rw [(Φ a).apply_symm_apply] at h1; exact hnot (h1 ▸ hm)
  let f : M → M := fun m => if h : ∃ a, m ∈ U a then Φ h.choose m else m
  let g : M → M := fun m => if h : ∃ a, m ∈ U a then (Φ h.choose).symm m else m
  have hf_on_U : ∀ a m, m ∈ U a → f m = Φ a m := fun a m hm => by
    have h : ∃ b, m ∈ U b := ⟨a, hm⟩
    have heq : h.choose = a := by
      by_contra hne; exact Set.disjoint_left.mp (hU_pw hne) h.choose_spec hm
    simp [f, h, heq]
  have hg_on_U : ∀ a m, m ∈ U a → g m = (Φ a).symm m := fun a m hm => by
    have h : ∃ b, m ∈ U b := ⟨a, hm⟩
    have heq : h.choose = a := by
      by_contra hne; exact Set.disjoint_left.mp (hU_pw hne) h.choose_spec hm
    simp [g, h, heq]
  have hf_out : ∀ m, (∀ a, m ∉ K_s a) → f m = m := fun m hm => by
    dsimp only [f]; split_ifs with h
    · exact (hΦ_supp h.choose m (hm h.choose)).1
    · rfl
  have hg_out : ∀ m, (∀ a, m ∉ K_s a) → g m = m := fun m hm => by
    dsimp only [g]; split_ifs with h
    · exact (hΦ_supp h.choose m (hm h.choose)).2
    · rfl
  have hleft : LeftInverse g f := fun m => by
    by_cases h : ∃ a, m ∈ U a
    · obtain ⟨a, ha⟩ := h
      rw [hf_on_U a m ha, hg_on_U a _ (hΦ_pres_U a m ha).1, (Φ a).symm_apply_apply]
    · push Not at h
      have hK : ∀ a, m ∉ K_s a := fun a hk => h a (hK_sub a hk)
      rw [hf_out m hK, hg_out m hK]
  have hright : RightInverse g f := fun m => by
    by_cases h : ∃ a, m ∈ U a
    · obtain ⟨a, ha⟩ := h
      rw [hg_on_U a m ha, hf_on_U a _ (hΦ_pres_U a m ha).2, (Φ a).apply_symm_apply]
    · push Not at h
      have hK : ∀ a, m ∉ K_s a := fun a hk => h a (hK_sub a hk)
      rw [hg_out m hK, hf_out m hK]
  have hK_union_cl : IsClosed (⋃ a, K_s a) := (hU_lf.subset hK_sub).isClosed_iUnion hK_cl
  have hf_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f := fun m => by
    by_cases h : ∃ a, m ∈ U a
    · obtain ⟨a, ha⟩ := h
      refine (hΦ_cd a).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(hU_open a).mem_nhds ha] with x hx; exact hf_on_U a x hx
    · push Not at h
      have hK : m ∉ ⋃ a, K_s a := by
        intro hm; obtain ⟨a, ha⟩ := mem_iUnion.mp hm; exact h a (hK_sub a ha)
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hK_union_cl.isOpen_compl.mem_nhds hK] with x hx
      exact hf_out x fun a ha => hx (mem_iUnion.mpr ⟨a, ha⟩)
  have hg_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ g := fun m => by
    by_cases h : ∃ a, m ∈ U a
    · obtain ⟨a, ha⟩ := h
      refine (hΦ_scd a).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(hU_open a).mem_nhds ha] with x hx; exact hg_on_U a x hx
    · push Not at h
      have hK : m ∉ ⋃ a, K_s a := by
        intro hm; obtain ⟨a, ha⟩ := mem_iUnion.mp hm; exact h a (hK_sub a ha)
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hK_union_cl.isOpen_compl.mem_nhds hK] with x hx
      exact hg_out x fun a ha => hx (mem_iUnion.mpr ⟨a, ha⟩)
  let Ψ : M ≃ₜ M := {
    toFun := f
    invFun := g
    left_inv := hleft
    right_inv := hright
    continuous_toFun := hf_sm.continuous
    continuous_invFun := hg_sm.continuous
  }
  exact ⟨Ψ, hf_sm, hg_sm, fun a m hm => ⟨hf_on_U a m hm, hg_on_U a m hm⟩,
    fun m hm => ⟨hf_out m hm, hg_out m hm⟩⟩

omit [SecondCountableTopology M] in
/-- Bijective `fderiv` of a global `C^∞` diffeomorphism `Ψ : M ≃ₜ M` in charts at every point. -/
lemma swarmW14_diffeo_fderiv_bij (Ψ : M ≃ₜ M)
    (hΨ : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ)
    (hΨs : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ.symm) (m : M) :
    let e₁ := chartAt Euc4 m
    let e₂ := chartAt Euc4 (Ψ m)
    Function.Bijective (fderiv ℝ (e₂ ∘ Ψ ∘ e₁.symm) (e₁ m)) := by
  intro e₁ e₂
  let F : Euc4 → Euc4 := e₂ ∘ Ψ ∘ e₁.symm
  let G : Euc4 → Euc4 := e₁ ∘ Ψ.symm ∘ e₂.symm
  have hms : m ∈ e₁.source := mem_chart_source Euc4 m
  have hΨs_m : Ψ m ∈ e₂.source := mem_chart_source Euc4 (Ψ m)
  have hF_cd : ContDiffAt ℝ ∞ F (e₁ m) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁.symm (e₁ m) :=
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e₁.open_target.mem_nhds (e₁.map_source hms))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ (e₁.symm (e₁ m)) := hΨ.contMDiffAt
    have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂ (Ψ (e₁.symm (e₁ m))) := by
      rw [e₁.left_inv hms]
      exact (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e₂.open_source.mem_nhds hΨs_m)
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp (e₁ m) (h2.comp (e₁ m) h1))
  have hG_cd : ContDiffAt ℝ ∞ G (e₂ (Ψ m)) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂.symm (e₂ (Ψ m)) :=
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e₂.open_target.mem_nhds (e₂.map_source hΨs_m))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ.symm (e₂.symm (e₂ (Ψ m))) := hΨs.contMDiffAt
    have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁ (Ψ.symm (e₂.symm (e₂ (Ψ m)))) := by
      rw [e₂.left_inv hΨs_m, Ψ.symm_apply_apply]
      exact (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e₁.open_source.mem_nhds hms)
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp (e₂ (Ψ m)) (h2.comp (e₂ (Ψ m)) h1))
  have hGF : G ∘ F =ᶠ[𝓝 (e₁ m)] id := by
    have hU : e₁.target ∩ e₁.symm ⁻¹' (e₁.source ∩ Ψ ⁻¹' e₂.source) ∈ 𝓝 (e₁ m) := by
      have hopen : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (e₁.source ∩ Ψ ⁻¹' e₂.source)) :=
        e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target
          (e₁.open_source.inter (e₂.open_source.preimage Ψ.continuous))
      refine hopen.mem_nhds ⟨e₁.map_source hms, ?_⟩
      change e₁.symm (e₁ m) ∈ e₁.source ∩ Ψ ⁻¹' e₂.source
      rw [e₁.left_inv hms]; exact ⟨hms, hΨs_m⟩
    filter_upwards [hU] with z ⟨hzt, hzs, hzΨ⟩
    change e₁ (Ψ.symm (e₂.symm (e₂ (Ψ (e₁.symm z))))) = z
    rw [e₂.left_inv hzΨ, Ψ.symm_apply_apply, e₁.right_inv hzt]
  have hF_pt : F (e₁ m) = e₂ (Ψ m) := by change e₂ (Ψ (e₁.symm (e₁ m))) = _; rw [e₁.left_inv hms]
  have h1 : fderiv ℝ (G ∘ F) (e₁ m) = (fderiv ℝ G (e₂ (Ψ m))).comp (fderiv ℝ F (e₁ m)) := by
    rw [fderiv_comp (e₁ m) (hF_pt.symm ▸ hG_cd.differentiableAt (by simp)) (hF_cd.differentiableAt (by simp)), hF_pt]
  have h2 : (fderiv ℝ G (e₂ (Ψ m))).comp (fderiv ℝ F (e₁ m)) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← h1, hGF.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ F (e₁ m)).toLinearMap := fun u v huv => by
    have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L u) h2
    have h' := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) h2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this h'
    rw [← this, ← h']; exact congrArg (fderiv ℝ G (e₂ (Ψ m))) huv
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

omit [SecondCountableTopology M] in
/-- Transversality `IsManifoldTransverseAt 4` is invariant under post-composition by any global
`C^∞` diffeomorphism `Ψ : M ≃ₜ M`. -/
lemma swarmW14_isManifoldTransverseAt_comp_diffeo (Ψ : M ≃ₜ M)
    (hΨ : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ)
    (hΨs : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ.symm)
    {f g : Euc 2 → M} {x y : Euc 2}
    (hf : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f x)
    (hg : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g y)
    (htr : IsManifoldTransverseAt 4 f g x y) :
    IsManifoldTransverseAt 4 (Ψ ∘ f) (Ψ ∘ g) x y := by
  intro hEq
  have hfg : f x = g y := Ψ.injective hEq
  have htop := htr hfg
  let m := f x
  let e₁ := chartAt Euc4 m
  let e₂ := chartAt Euc4 (Ψ m)
  have hms : m ∈ e₁.source := mem_chart_source Euc4 m
  have hF_bij := swarmW14_diffeo_fderiv_bij Ψ hΨ hΨs m
  have hF_cd : ContDiffAt ℝ ∞ (e₂ ∘ Ψ ∘ e₁.symm) (e₁ m) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁.symm (e₁ m) :=
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e₁.open_target.mem_nhds (e₁.map_source hms))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ (e₁.symm (e₁ m)) := hΨ.contMDiffAt
    have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂ (Ψ (e₁.symm (e₁ m))) := by
      rw [e₁.left_inv hms]
      exact (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e₂.open_source.mem_nhds (mem_chart_source Euc4 (Ψ m)))
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp (e₁ m) (h2.comp (e₁ m) h1))
  have hf_diff : DifferentiableAt ℝ (e₁ ∘ f) x :=
    (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      (e₁.open_source.mem_nhds hms)).comp x hf)).differentiableAt (by simp)
  have hg_diff : DifferentiableAt ℝ (e₁ ∘ g) y :=
    (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      (e₁.open_source.mem_nhds (hfg ▸ hms))).comp y hg)).differentiableAt (by simp)
  have hev_f : e₂ ∘ (Ψ ∘ f) =ᶠ[𝓝 x] (e₂ ∘ Ψ ∘ e₁.symm) ∘ (e₁ ∘ f) := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds (e₁.open_source.mem_nhds hms)] with u hu
    change e₂ (Ψ (f u)) = e₂ (Ψ (e₁.symm (e₁ (f u)))); rw [e₁.left_inv hu]
  have hev_g : e₂ ∘ (Ψ ∘ g) =ᶠ[𝓝 y] (e₂ ∘ Ψ ∘ e₁.symm) ∘ (e₁ ∘ g) := by
    filter_upwards [hg.continuousAt.preimage_mem_nhds (e₁.open_source.mem_nhds (hfg ▸ hms))] with u hu
    change e₂ (Ψ (g u)) = e₂ (Ψ (e₁.symm (e₁ (g u)))); rw [e₁.left_inv hu]
  have hfdf : fderiv ℝ (e₂ ∘ (Ψ ∘ f)) x = (fderiv ℝ (e₂ ∘ Ψ ∘ e₁.symm) (e₁ m)).comp (fderiv ℝ (e₁ ∘ f) x) := by
    rw [hev_f.fderiv_eq]
    exact fderiv_comp x (show DifferentiableAt ℝ (e₂ ∘ Ψ ∘ e₁.symm) ((e₁ ∘ f) x) from hF_cd.differentiableAt (by simp)) hf_diff
  have hfdg : fderiv ℝ (e₂ ∘ (Ψ ∘ g)) y = (fderiv ℝ (e₂ ∘ Ψ ∘ e₁.symm) (e₁ m)).comp (fderiv ℝ (e₁ ∘ g) y) := by
    rw [hev_g.fderiv_eq]
    have hdiff_g : DifferentiableAt ℝ (e₂ ∘ Ψ ∘ e₁.symm) ((e₁ ∘ g) y) := by
      change DifferentiableAt ℝ _ (e₁ (g y)); rw [← hfg]; exact hF_cd.differentiableAt (by simp)
    have h2 := fderiv_comp y hdiff_g hg_diff
    change fderiv ℝ ((e₂ ∘ Ψ ∘ e₁.symm) ∘ (e₁ ∘ g)) y =
      (fderiv ℝ (e₂ ∘ Ψ ∘ e₁.symm) (e₁ (g y))).comp (fderiv ℝ (e₁ ∘ g) y) at h2
    rwa [← hfg] at h2
  change LinearMap.range (fderiv ℝ (e₂ ∘ (Ψ ∘ f)) x).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e₂ ∘ (Ψ ∘ g)) y).toLinearMap = ⊤
  rw [hfdf, hfdg]
  change LinearMap.range ((fderiv ℝ (e₂ ∘ Ψ ∘ e₁.symm) (e₁ m)).toLinearMap.comp (fderiv ℝ (e₁ ∘ f) x).toLinearMap) ⊔
    LinearMap.range ((fderiv ℝ (e₂ ∘ Ψ ∘ e₁.symm) (e₁ m)).toLinearMap.comp (fderiv ℝ (e₁ ∘ g) y).toLinearMap) = ⊤
  rw [LinearMap.range_comp, LinearMap.range_comp, ← Submodule.map_sup, htop]
  exact Submodule.map_top _ |>.trans (LinearMap.range_eq_top.mpr hF_bij.2)

omit [SecondCountableTopology M] in
/-- Post-compose a `CInfFramedDisc b` with a global `C^∞` diffeomorphism `Ψ : M ≃ₜ M` fixing
`Set.range b.map` and `K`. -/
def swarmW14DiffeoCompDisc {K' : Set M} {b : FramedDiskBoundary M K'}
    (Ψ : M ≃ₜ M)
    (hΨ : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ)
    (hΨ_bdy : ∀ p : attachingRegion, Ψ (b.map p) = b.map p)
    (hΨ_K : ∀ m ∈ K', Ψ.symm m ∈ K')
    (D : CInfFramedDisc b) : CInfFramedDisc b where
  framing := ⟨fun p => Ψ (D.framing p), Ψ.continuous.comp D.framing.continuous⟩
  locally_injective p := by
    obtain ⟨U, hU, hinj⟩ := D.locally_injective p
    exact ⟨U, hU, fun a ha b hb hEq => hinj ha hb (Ψ.injective hEq)⟩
  agrees_boundary p := by
    change Ψ (D.framing p.1) = b.map p
    rw [D.agrees_boundary p, hΨ_bdy p]
  disjoint_K := Set.disjoint_left.mpr fun m hm hmK => by
    obtain ⟨p, rfl⟩ := hm
    have hp : Ψ.symm (Ψ (D.framing p)) ∈ K' := hΨ_K _ hmK
    rw [Ψ.symm_apply_apply] at hp
    exact Set.disjoint_left.mp D.disjoint_K ⟨p, rfl⟩ hp
  extMap z := Ψ (D.extMap z)
  contMDiff_extMap := hΨ.comp D.contMDiff_extMap
  extMap_eq p := by change Ψ (D.extMap (handleToEuc4 p)) = Ψ (D.framing p); rw [D.extMap_eq p]

omit [SecondCountableTopology M] in
lemma swarmW14DiffeoCompDisc_bij {K' : Set M} {b : FramedDiskBoundary M K'}
    (Ψ : M ≃ₜ M)
    (hΨ : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ)
    (hΨs : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ.symm)
    (hΨ_bdy : ∀ p : attachingRegion, Ψ (b.map p) = b.map p)
    (hΨ_K : ∀ m ∈ K', Ψ.symm m ∈ K')
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (p : StandardHandle) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((swarmW14DiffeoCompDisc Ψ hΨ hΨ_bdy hΨ_K D).extMap (handleToEuc4 p)) ∘
        (swarmW14DiffeoCompDisc Ψ hΨ hΨ_bdy hΨ_K D).extMap) (handleToEuc4 p)) := by
  let z₀ := handleToEuc4 p
  let m := D.extMap z₀
  let e₁ := chartAt Euc4 m
  let e₂ := chartAt Euc4 (Ψ m)
  have hms : m ∈ e₁.source := mem_chart_source Euc4 m
  have hF_bij := swarmW14_diffeo_fderiv_bij Ψ hΨ hΨs m
  have hF_cd : ContDiffAt ℝ ∞ (e₂ ∘ Ψ ∘ e₁.symm) (e₁ m) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁.symm (e₁ m) :=
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e₁.open_target.mem_nhds (e₁.map_source hms))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ (e₁.symm (e₁ m)) := hΨ.contMDiffAt
    have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂ (Ψ (e₁.symm (e₁ m))) := by
      rw [e₁.left_inv hms]
      exact (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e₂.open_source.mem_nhds (mem_chart_source Euc4 (Ψ m)))
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp (e₁ m) (h2.comp (e₁ m) h1))
  have hD_diff : DifferentiableAt ℝ (e₁ ∘ D.extMap) z₀ :=
    (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      (e₁.open_source.mem_nhds hms)).comp z₀ D.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
  have hev : e₂ ∘ (Ψ ∘ D.extMap) =ᶠ[𝓝 z₀] (e₂ ∘ Ψ ∘ e₁.symm) ∘ (e₁ ∘ D.extMap) := by
    filter_upwards [D.contMDiff_extMap.continuous.continuousAt.preimage_mem_nhds (e₁.open_source.mem_nhds hms)] with z hz
    change e₂ (Ψ (D.extMap z)) = e₂ (Ψ (e₁.symm (e₁ (D.extMap z)))); rw [e₁.left_inv hz]
  change Function.Bijective (fderiv ℝ (e₂ ∘ (Ψ ∘ D.extMap)) z₀)
  rw [hev.fderiv_eq, fderiv_comp z₀ (hF_cd.differentiableAt (by simp)) hD_diff]
  exact hF_bij.comp (hD_bij p)

/-- Transports an entire `SwarmW14FineStage3Bundle` through any global `C^∞` diffeomorphism
`Ψ : M ≃ₜ M` fixing `stage3WhitneyObstacle`, `outerCollar`, `slipChart`, and `{7/16 ≤ ‖p.1‖}`
while preserving `p1aFineStage3Radius` on every `W_k`. -/
def swarmW14TransportFineStage3Bundle
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A)
    (Ψ : M ≃ₜ M)
    (hΨ : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ)
    (hΨs : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ.symm)
    (hΨ_obs : ∀ m ∈ stage3WhitneyObstacle P B.S3.S.F', Ψ m = m ∧ Ψ.symm m = m)
    (hΨ_col : ∀ k, ∀ m ∈ Set.range (B.S3.S.outerCollar k).collarMap, Ψ m = m ∧ Ψ.symm m = m)
    (hΨ_slip : ∀ k, ∀ m ∈ (B.slipChart k).chart.imgBall, Ψ m = m ∧ Ψ.symm m = m)
    (hΨ_band : ∀ k (p : StandardHandle), (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      Ψ ((B.S3.S.whitney k).framing p) = (B.S3.S.whitney k).framing p)
    (hΨ_fine : ∀ k, HasControlDiameter r (p1aFineStage3Radius (stage4PieceRadius_A3 η_fill))
      (Ψ '' Set.range (B.S3.S.whitney k).framing)) :
    SwarmW14FineStage3Bundle η_fill P A :=
  let S := B.S3.S
  have hΨ_bW : ∀ k (p : attachingRegion), Ψ ((S.b_W k).map p) = (S.b_W k).map p := fun k p =>
    (hΨ_col k _ ⟨_, (S.outerCollar k).seam_eq p⟩).1
  have hΨ_obs_symm : ∀ m ∈ stage3WhitneyObstacle P S.F', Ψ.symm m ∈ stage3WhitneyObstacle P S.F' :=
    fun m hm => (hΨ_obs m hm).2.symm ▸ hm
  let W' : ∀ k : S.κ, CInfFramedDisc (S.b_W k) := fun k =>
    swarmW14DiffeoCompDisc Ψ hΨ (hΨ_bW k) hΨ_obs_symm (S.whitney k)
  have hW'_rng : ∀ k, Set.range (W' k).framing = Ψ '' Set.range (S.whitney k).framing := fun k => by
    ext m; constructor
    · rintro ⟨p, rfl⟩; exact ⟨_, ⟨p, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, rfl⟩
  have hW'_core_rng : ∀ k, Set.range (W' k).core = Ψ '' Set.range (S.whitney k).core := fun k => by
    ext m; constructor
    · rintro ⟨x, rfl⟩; exact ⟨_, ⟨x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
  have hW'_lf : LocallyFinite (fun k => Set.range (W' k).framing) := fun m => by
    obtain ⟨U, hU, hfin⟩ := S.whitney_lf (Ψ.symm m)
    refine ⟨Ψ.symm ⁻¹' U, Ψ.symm.continuous.continuousAt.preimage_mem_nhds hU, hfin.subset fun k hk => ?_⟩
    obtain ⟨y, hyW, hyU⟩ := hk
    dsimp only at hyW; rw [hW'_rng k] at hyW
    obtain ⟨z, hz, rfl⟩ := hyW
    exact ⟨z, hz, by simpa using hyU⟩
  have hW'_small : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (W' k).framing) := fun k =>
    hasControlDiameter_mono_radius (swarmW14_fine_le_self (stage4PieceRadius_A3 η_fill)) (hW'_rng k ▸ hΨ_fine k)
  have hW'_band : ∀ k (p : StandardHandle), (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (W' k).framing p = (S.whitney k).framing p := fun k p hp => hΨ_band k p hp
  have hΨ_cor : ∀ k, ∀ m ∈ (B.S3.pkg.CC.chart k).chart.imgBall, Ψ m = m ∧ Ψ.symm m = m := fun k m hm =>
    hΨ_slip k m (by
      rw [B.hslip_chart_eq k]; rw [B.hcorner_chart_eq k] at hm
      exact B.B0.corner_imgBall_sub_slip _ hm)
  have htr_clifford : ∀ (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
      (hΨ_C : ∀ m ∈ C.imgBall, Ψ m = m) (k : S.κ) (x : ClosedD2),
      IsManifoldTransverseAt 4 (discCoreMap4D (S.whitney k))
        (fun u : Euc 2 => C.scaledEmbed (DiffTop.cliffordParam 1 (u 0, u 1))) x.1 0 →
      IsManifoldTransverseAt 4 (discCoreMap4D (W' k))
        (fun u : Euc 2 => C.scaledEmbed (DiffTop.cliffordParam 1 (u 0, u 1))) x.1 0 := by
    intro C hR hΨ_C k x htr0
    let γ : Euc 2 → M := fun u => C.scaledEmbed (DiffTop.cliffordParam 1 (u 0, u 1))
    have hγ_cd : ContDiff ℝ ∞ (fun u : Euc 2 => DiffTop.cliffordParam 1 (u 0, u 1)) := by
      have heq : (fun u : Euc 2 => DiffTop.cliffordParam 1 (u 0, u 1)) =
          fun u => WithLp.toLp 2 (fun i : Fin 4 =>
            ![fun u : Euc 2 => Real.cos (u 0), fun u : Euc 2 => Real.sin (u 0),
              fun u : Euc 2 => Real.cos (u 1), fun u : Euc 2 => Real.sin (u 1)] i u) := by
        funext u; ext i; fin_cases i <;> simp [DiffTop.cliffordParam]
      rw [heq]
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      · exact Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have hγ_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ γ 0 :=
      ((OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on.contMDiffAt
        (Metric.isOpen_ball.mem_nhds (close2_cliffordTubularNhd_one_subset_ball4
          (by simp [DiffTop.cliffordTubularNhd, DiffTop.cliffordParam])))).comp 0 hγ_cd.contMDiff.contMDiffAt
    have htr1 := swarmW14_isManifoldTransverseAt_comp_diffeo Ψ hΨ hΨs
      (swarmW03_contMDiff_discCoreMap4D (S.whitney k)).contMDiffAt hγ_sm htr0
    have hev_γ : Ψ ∘ γ =ᶠ[𝓝 (0 : Euc 2)] γ := by
      filter_upwards [(Metric.isOpen_ball.preimage hγ_cd.continuous).mem_nhds
        (close2_cliffordTubularNhd_one_subset_ball4 (by simp [DiffTop.cliffordTubularNhd, DiffTop.cliffordParam]))] with u hu
      exact hΨ_C _ (C.scaledEmbed_subset_imgBall hR.le ⟨_, Metric.ball_subset_closedBall hu, rfl⟩)
    intro hEq_u
    have hγ0_img : γ 0 ∈ C.imgBall :=
      C.scaledEmbed_subset_imgBall hR.le ⟨_, Metric.ball_subset_closedBall
        (close2_cliffordTubularNhd_one_subset_ball4 (by simp [DiffTop.cliffordTubularNhd, DiffTop.cliffordParam])), rfl⟩
    have h1 := htr1 (show (Ψ ∘ discCoreMap4D (S.whitney k)) x.1 = (Ψ ∘ γ) 0 by
      change Ψ (discCoreMap4D (S.whitney k) x.1) = Ψ (γ 0)
      rw [hΨ_C _ hγ0_img]; exact hEq_u)
    have hfd_eq : fderiv ℝ (chartAt Euc4 ((Ψ ∘ discCoreMap4D (S.whitney k)) x.1) ∘ γ) 0 =
        fderiv ℝ (chartAt Euc4 ((Ψ ∘ discCoreMap4D (S.whitney k)) x.1) ∘ (Ψ ∘ γ)) 0 :=
      (hev_γ.symm.fun_comp (chartAt Euc4 ((Ψ ∘ discCoreMap4D (S.whitney k)) x.1))).fderiv_eq
    change LinearMap.range (fderiv ℝ (chartAt Euc4 ((Ψ ∘ discCoreMap4D (S.whitney k)) x.1) ∘
        (Ψ ∘ discCoreMap4D (S.whitney k))) x.1).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (chartAt Euc4 ((Ψ ∘ discCoreMap4D (S.whitney k)) x.1) ∘ γ) 0).toLinearMap = ⊤
    rw [hfd_eq]; exact h1
  let S' : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill) :=
    { S with
      whitney := W'
      whitney_small := hW'_small
      whitney_lf := hW'_lf
      whitney_bij_fderiv := fun k =>
        swarmW14DiffeoCompDisc_bij Ψ hΨ hΨs (hΨ_bW k) hΨ_obs_symm (S.whitney k) (S.whitney_bij_fderiv k)
      whitney_finite_dp := fun k => (S.whitney_finite_dp k).subset fun p hp => ⟨hp.1, Ψ.injective hp.2⟩
      whitney_dp_open := fun k x y hne hEq => S.whitney_dp_open k x y hne (Ψ.injective hEq) }
  let CC' : SwarmW07CleanCornerChart S' (stage4PieceRadius_A3 η_fill) B.S3.cornerSide := {
    chart := B.S3.pkg.CC.chart
    clean := B.S3.pkg.CC.clean
    planeA := B.S3.pkg.CC.planeA
    planeB := B.S3.pkg.CC.planeB
    avoids_K_bdy := B.S3.pkg.CC.avoids_K_bdy
    no_other_dp := B.S3.pkg.CC.no_other_dp
    avoids_G := B.S3.pkg.CC.avoids_G
    pairwise_disjoint := B.S3.pkg.CC.pairwise_disjoint
    locally_finite := B.S3.pkg.CC.locally_finite
  }
  have hbody_img : ∀ k : S.κ, (B.S3.pkg.lift k).model.toThickened.thickening ⊆ (B.S3.pkg.CC.chart k).chart.imgBall := fun k =>
    (B.S3.pkg.lift k).body_in_ball2.trans
      ((Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)))).trans
        ((B.S3.pkg.CC.chart k).chart.scaledEmbed_subset_imgBall (B.S3.pkg.CC.chart k).scale_four.le))
  have hpunc_img : ∀ k : S.κ, Set.range (B.S3.pkg.lift k).punctureCap.disc.framing ⊆ (B.S3.pkg.CC.chart k).chart.imgBall := fun k =>
    (B.S3.pkg.lift k).puncture_in_ball2.trans
      ((Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)))).trans
        ((B.S3.pkg.CC.chart k).chart.scaledEmbed_subset_imgBall (B.S3.pkg.CC.chart k).scale_four.le))
  have hq_img : ∀ k : S.κ, B.S3.pkg.q k ∈ (B.S3.pkg.CC.chart k).chart.imgBall := fun k => by
    rw [B.S3.pkg.q_eq k]
    exact (B.S3.pkg.CC.chart k).chart.scaledEmbed_subset_imgBall (B.S3.pkg.CC.chart k).scale_four.le
      ⟨_, Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4
        (by simp [DiffTop.cliffordTubularNhd, DiffTop.cliffordParam])), rfl⟩
  let pkg' : SwarmW07CliffordPackage S' B.S3.cornerSide := {
    CC := CC'
    clifford := B.S3.pkg.clifford
    clifford_torus := B.S3.pkg.clifford_torus
    clifford_tubNhd := B.S3.pkg.clifford_tubNhd
    clifford_capA := B.S3.pkg.clifford_capA
    clifford_capB := B.S3.pkg.clifford_capB
    lift := B.S3.pkg.lift
    lift_eq_canonical := B.S3.pkg.lift_eq_canonical
    q := B.S3.pkg.q
    q_eq := B.S3.pkg.q_eq
    q_core := fun k => by
      obtain ⟨x, hx⟩ := B.S3.pkg.q_core k
      exact ⟨x, by change Ψ ((S.whitney k).core x) = B.S3.pkg.q k; rw [hx, (hΨ_cor k _ (hq_img k)).1]⟩
    q_clean := fun k l hkl => by
      rintro ⟨x, hx⟩
      change Ψ ((S.whitney l).core x) = B.S3.pkg.q k at hx
      rw [← (hΨ_cor k _ (hq_img k)).1] at hx
      exact B.S3.pkg.q_clean k l hkl ⟨x, Ψ.injective hx⟩
    body_hit := fun k => by
      have h0 := B.S3.pkg.body_hit k
      ext m; constructor
      · rintro ⟨hm_c, ⟨x, hx⟩⟩
        have hm_i : m ∈ (B.S3.pkg.CC.chart k).chart.imgBall :=
          hbody_img k ((B.S3.pkg.lift k).model.toThickened.coreSurface_subset hm_c)
        change Ψ ((S.whitney k).core x) = m at hx
        rw [← (hΨ_cor k m hm_i).1] at hx
        exact h0.subset ⟨hm_c, ⟨x, Ψ.injective hx⟩⟩
      · intro hm
        obtain ⟨hm_c, ⟨x, hx⟩⟩ := h0.superset hm
        have hm_i : m ∈ (B.S3.pkg.CC.chart k).chart.imgBall :=
          hbody_img k ((B.S3.pkg.lift k).model.toThickened.coreSurface_subset hm_c)
        exact ⟨hm_c, ⟨x, by change Ψ ((S.whitney k).core x) = m; rw [hx, (hΨ_cor k m hm_i).1]⟩⟩
    body_off_diag := fun k l hkl => by
      rw [Set.disjoint_left]; intro m hm ⟨x, hx⟩
      have hm_i : m ∈ (B.S3.pkg.CC.chart k).chart.imgBall :=
        hbody_img k ((B.S3.pkg.lift k).model.toThickened.coreSurface_subset hm)
      change Ψ ((S.whitney l).core x) = m at hx
      rw [← (hΨ_cor k m hm_i).1] at hx
      exact Set.disjoint_left.mp (B.S3.pkg.body_off_diag k l hkl) hm ⟨x, Ψ.injective hx⟩
    body_foreign_whitney_clear := fun k l hkl => by
      rw [Set.disjoint_left]; intro m hm ⟨x, hx⟩
      change Ψ ((S.whitney l).core x) = m at hx
      rw [← (hΨ_cor k m (hbody_img k hm)).1] at hx
      exact Set.disjoint_left.mp (B.S3.pkg.body_foreign_whitney_clear k l hkl) hm ⟨x, Ψ.injective hx⟩
    body_own_whitney_model := fun k => by
      rintro m ⟨⟨x, hx⟩, hmBP⟩
      have hm_i : m ∈ (B.S3.pkg.CC.chart k).chart.imgBall :=
        hmBP.elim (fun h => hbody_img k h) (fun h => hpunc_img k h)
      change Ψ ((S.whitney k).core x) = m at hx
      rw [← (hΨ_cor k m hm_i).1] at hx
      exact B.S3.pkg.body_own_whitney_model k ⟨⟨x, Ψ.injective hx⟩, hmBP⟩
    body_transverse := fun k => by
      obtain ⟨x, hx, hq, htr0⟩ := B.S3.pkg.body_transverse k
      exact ⟨x, by change Ψ ((S.whitney k).core x) = B.S3.pkg.q k; rw [hx, (hΨ_cor k _ (hq_img k)).1],
        hq, htr_clifford (B.S3.pkg.CC.chart k).chart (B.S3.pkg.CC.chart k).scale_four
          (fun m hm => (hΨ_cor k m hm).1) k x htr0⟩
    body_pw := B.S3.pkg.body_pw
    puncture_avoids_whitney := fun k => by
      rw [Set.disjoint_iUnion_right]; intro l
      rw [Set.disjoint_left]; intro m hm ⟨x, hx⟩
      change Ψ ((S.whitney l).core x) = m at hx
      rw [← (hΨ_cor k m (hpunc_img k hm)).1] at hx
      exact Set.disjoint_left.mp (B.S3.pkg.puncture_avoids_whitney k) hm (mem_iUnion.mpr ⟨l, x, Ψ.injective hx⟩)
    puncture_foreign_clear := B.S3.pkg.puncture_foreign_clear
    body_collar_clear := B.S3.pkg.body_collar_clear
    puncture_collar_clear := B.S3.pkg.puncture_collar_clear
    meridianA_unique_hit := B.S3.pkg.meridianA_unique_hit
    meridianB_unique_hit := B.S3.pkg.meridianB_unique_hit
  }
  let pushTubes' : S'.Stage3FramingPushoutTubes := {
    tube := fun i => {
      base := (B.S3.pushTubes.tube i).base
      base_open := (B.S3.pushTubes.tube i).base_open
      base_subset := (B.S3.pushTubes.tube i).base_subset
      radius := (B.S3.pushTubes.tube i).radius
      radius_gt_one := (B.S3.pushTubes.tube i).radius_gt_one
      map := (B.S3.pushTubes.tube i).map
      isOpenEmbedding := (B.S3.pushTubes.tube i).isOpenEmbedding
      extends_framing := (B.S3.pushTubes.tube i).extends_framing
      fixed_on_axis := (B.S3.pushTubes.tube i).fixed_on_axis
      small := (B.S3.pushTubes.tube i).small
    }
    pairwise_disjoint := B.S3.pushTubes.pairwise_disjoint
    covers := B.S3.pushTubes.covers
    avoids_inner_half := B.S3.pushTubes.avoids_inner_half
  }
  let charts' : S'.OuterCollarMatchesTwistedModel := {
    moving_sheet := B.S3.charts.moving_sheet
    moving_frontier := B.S3.charts.moving_frontier
    collisions_covered := B.S3.charts.collisions_covered
    stationary_sheet := B.S3.charts.stationary_sheet
    stationary_injective := B.S3.charts.stationary_injective
  }
  let S3' : SwarmW09Stage3Package η_fill P := {
    S := S'
    pushTubes := pushTubes'
    charts := charts'
    excision := B.S3.excision
    collarDomain := B.S3.collarDomain
    collarExt := B.S3.collarExt
    collarDomain_open := B.S3.collarDomain_open
    collarDomain_contains := B.S3.collarDomain_contains
    collarExt_smooth := B.S3.collarExt_smooth
    collarExt_regular := B.S3.collarExt_regular
    collarExt_eq := B.S3.collarExt_eq
    inner_match := fun k p hp => by
      rw [B.S3.inner_match k p hp]
      exact (hW'_band k (preparedInnerHandle p hp) (by
        change (7 / 16 : ℝ) ≤ ‖(2 : ℝ) • (p.1.1 : Euc 2)‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hp' : (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := p.2; linarith)).symm
    central_core_clear := fun k x hx hmem => by
      obtain ⟨p, hp, hEq⟩ := hmem
      have hEq' : Ψ ((S.whitney k).core x) = (S.outerCollar k).collarMap p := hEq.symm
      rw [← (hΨ_col k _ ⟨p, rfl⟩).1] at hEq'
      exact B.S3.central_core_clear k x hx ⟨p, hp, (Ψ.injective hEq').symm⟩
    foreign_core_clear := fun k l hkl => by
      rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ ⟨p, hp⟩
      have hp' : Ψ ((S.whitney k).core x) = (S.outerCollar l).collarMap p := hp.symm
      rw [← (hΨ_col l _ ⟨p, rfl⟩).1] at hp'
      exact Set.disjoint_left.mp (B.S3.foreign_core_clear k l hkl) ⟨x, rfl⟩ ⟨p, (Ψ.injective hp').symm⟩
    bandStart := B.S3.bandStart
    bandStart_pos := B.S3.bandStart_pos
    bandStart_lt_half := B.S3.bandStart_lt_half
    band_regular_injective := fun k p q hp hq hne0 hEq =>
      B.S3.band_regular_injective k p q hp hq hne0 (Ψ.injective hEq)
    band_own_clear := fun k p hpb hp1 hmem => by
      obtain ⟨q, hq, hEq⟩ := hmem
      change (S.outerCollar k).collarMap q = Ψ ((S.whitney k).framing p) at hEq
      rw [← (hΨ_col k _ ⟨q, rfl⟩).1] at hEq
      exact B.S3.band_own_clear k p hpb hp1 ⟨q, hq, Ψ.injective hEq⟩
    band_foreign_clear := fun k l hkl p hpb hmem => by
      obtain ⟨q, hEq⟩ := hmem
      change (S.outerCollar l).collarMap q = Ψ ((S.whitney k).framing p) at hEq
      rw [← (hΨ_col l _ ⟨q, rfl⟩).1] at hEq
      exact B.S3.band_foreign_clear k l hkl p hpb ⟨q, Ψ.injective hEq⟩
    whitney_transverse := fun k l x y hne =>
      swarmW14_isManifoldTransverseAt_comp_diffeo Ψ hΨ hΨs
        (swarmW03_contMDiff_discCoreMap4D (S.whitney k)).contMDiffAt
        (swarmW03_contMDiff_discCoreMap4D (S.whitney l)).contMDiffAt
        (B.S3.whitney_transverse k l x y hne)
    whitney_no_triple := fun k l m x y z h1 h2 h3 hEq hEq2 =>
      B.S3.whitney_no_triple k l m x y z h1 h2 h3 (Ψ.injective hEq) (Ψ.injective hEq2)
    cornerSide := B.S3.cornerSide
    pkg := pkg'
    private_hit_room := fun k => by
      obtain ⟨x, hx, hx0, hxb, huniq⟩ := B.S3.private_hit_room k
      refine ⟨x, by change Ψ ((S.whitney k).core x) = B.S3.pkg.q k; rw [hx, (hΨ_cor k _ (hq_img k)).1],
        hx0, hxb, fun l y hy => ?_⟩
      apply huniq l y
      change Ψ ((S.whitney l).core y) = B.S3.pkg.q k at hy
      rw [← (hΨ_cor k _ (hq_img k)).1] at hy
      exact Ψ.injective hy
  }
  {
    B0 := B.B0
    S3 := S3'
    hκ_eq := B.hκ_eq
    hF'_core_eq := B.hF'_core_eq
    hF'_coreMap_eq := B.hF'_coreMap_eq
    hG'_eq := B.hG'_eq
    hObs_eq := B.hObs_eq
    hcol_eq := B.hcol_eq
    hpair_fst := B.hpair_fst
    hpair_snd := B.hpair_snd
    hW_band_eq := fun k p hp => (hW'_band k p hp).trans (B.hW_band_eq k p hp)
    hW_fine_small := fun k => hW'_rng k ▸ hΨ_fine k
    hZfill_disj_bodyObs := B.hZfill_disj_bodyObs
    hmerA_disj_W := fun k l => by
      rw [Set.disjoint_left]; intro m hm ⟨x, hx⟩
      have hm_img : m ∈ (B.S3.pkg.CC.chart k).chart.imgBall :=
        B.S3.pkg.rawMeridianFraming_subset_imgBall k false hm
      change Ψ ((S.whitney l).core x) = m at hx
      rw [← (hΨ_cor k m hm_img).1] at hx
      exact Set.disjoint_left.mp (B.hmerA_disj_W k l) hm ⟨x, Ψ.injective hx⟩
    hmerB_disj_W := fun k l => by
      rw [Set.disjoint_left]; intro m hm ⟨x, hx⟩
      have hm_img : m ∈ (B.S3.pkg.CC.chart k).chart.imgBall :=
        B.S3.pkg.rawMeridianFraming_subset_imgBall k true hm
      change Ψ ((S.whitney l).core x) = m at hx
      rw [← (hΨ_cor k m hm_img).1] at hx
      exact Set.disjoint_left.mp (B.hmerB_disj_W k l) hm ⟨x, Ψ.injective hx⟩
    hmerA_disj_col := B.hmerA_disj_col
    hmerB_disj_col := B.hmerB_disj_col
    slipChart := B.slipChart
    hslip_chart_eq := B.hslip_chart_eq
    hcorner_chart_eq := B.hcorner_chart_eq
    hcor_in_slip_small := B.hcor_in_slip_small
    hslip_clean := B.hslip_clean
    hslip_planeA := B.hslip_planeA
    hslip_planeB := B.hslip_planeB
    hslip_no_other_dp := B.hslip_no_other_dp
    hslip_avoids_K_bdy := B.hslip_avoids_K_bdy
    hslip_avoids_G := B.hslip_avoids_G
    hslip_avoids_Zfill := B.hslip_avoids_Zfill
    hslip_pw := B.hslip_pw
    hslip_lf := B.hslip_lf
    hslip_small := B.hslip_small
    hslip_QNF_tub := fun k => by
      have h0 := B.hslip_QNF_tub k
      ext m; constructor
      · rintro ⟨⟨x, hx⟩, hm_tub⟩
        have hm_img : m ∈ (B.slipChart k).chart.imgBall :=
          (B.slipChart k).chart.scaledEmbed_subset_imgBall (B.slipChart k).scale_four.le
            (Set.image_mono (close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall) hm_tub)
        change Ψ ((S.whitney k).core x) = m at hx
        rw [← (hΨ_slip k m hm_img).1] at hx
        exact h0.subset ⟨⟨x, Ψ.injective hx⟩, hm_tub⟩
      · intro hm
        obtain ⟨⟨x, hx⟩, hm_tub⟩ := h0.superset hm
        have hm_img : m ∈ (B.slipChart k).chart.imgBall :=
          (B.slipChart k).chart.scaledEmbed_subset_imgBall (B.slipChart k).scale_four.le
            (Set.image_mono (close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall) hm_tub)
        exact ⟨⟨x, by change Ψ ((S.whitney k).core x) = m; rw [hx, (hΨ_slip k m hm_img).1]⟩, hm_tub⟩
    hslip_for_W_disj := fun k l hkl => by
      rw [Set.disjoint_left]; intro m hm ⟨x, hx⟩
      change Ψ ((S.whitney l).core x) = m at hx
      rw [← (hΨ_slip k m hm).1] at hx
      exact Set.disjoint_left.mp (B.hslip_for_W_disj k l hkl) hm ⟨x, Ψ.injective hx⟩
    hslip_own_W_ball4 := fun k => by
      rintro m ⟨⟨x, hx⟩, hm4⟩
      have hm_img : m ∈ (B.slipChart k).chart.imgBall :=
        (B.slipChart k).chart.scaledEmbed_subset_imgBall (B.slipChart k).scale_four.le hm4
      change Ψ ((S.whitney k).core x) = m at hx
      rw [← (hΨ_slip k m hm_img).1] at hx
      exact B.hslip_own_W_ball4 k ⟨⟨x, Ψ.injective hx⟩, hm4⟩
    hslip_models_disj_col := B.hslip_models_disj_col
    hslip_symShield_disj_col := B.hslip_symShield_disj_col
    hslip_q_transverse := fun k => by
      obtain ⟨x, hx, hx0, hx716, htr0, huniq⟩ := B.hslip_q_transverse k
      have hq_s_img : (B.slipChart k).chart.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ∈
          (B.slipChart k).chart.imgBall :=
        (B.slipChart k).chart.scaledEmbed_subset_imgBall (B.slipChart k).scale_four.le
          ⟨_, Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4
            (by simp [DiffTop.cliffordTubularNhd, DiffTop.cliffordParam])), rfl⟩
      refine ⟨x, by change Ψ ((S.whitney k).core x) = _; rw [hx, (hΨ_slip k _ hq_s_img).1],
        hx0, hx716,
        htr_clifford (B.slipChart k).chart (B.slipChart k).scale_four (fun m hm => (hΨ_slip k m hm).1) k x htr0,
        fun l y hy => ?_⟩
      apply huniq l y
      change Ψ ((S.whitney l).core y) = _ at hy
      rw [← (hΨ_slip k _ hq_s_img).1] at hy; exact Ψ.injective hy
  }

end GlobalDiffeoTools

/-! ## Section 2: Clearing `W_l` off All Double Points & Cross-Intersections of `A.G` (`Z_G_dp`) -/

section CleanWhitneyOffGdp

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma swarmW14_type_cast_inj {α β : Type} (h : α = β) :
    Function.Injective (fun a : α => (h ▸ a : β)) := by
  cases h; exact Function.injective_id

private lemma swarmW14_cast_col_bwd_fwd {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {D₁ D₂ : Stage3DiscWhitneyArcs_A4 A} (hD : D₁ = D₂) (k : D₁.κ) :
    (hD ▸ (hD ▸ k : D₂.κ) : D₁.κ) = k := by
  cases hD; rfl

/-- The closed discrete set of all self-double-points and cross-intersections of `A.G`. -/
def swarmW14GDoublePoints
    {δ : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r δ K ι}
    {δ_c : ControlRadius} (A : Stage3CassonGeometricData P δ_c) : Set M :=
  {m : M | ∃ (a b : ι × SphereS2), a ≠ b ∧ (A.G a.1).core a.2 = (A.G b.1).core b.2 ∧ m = (A.G a.1).core a.2}

/-- Perturbs `B.S3.S.whitney` via a global `C^∞` diffeomorphism supported on tiny pairwise-disjoint
chart balls around `swarmW14GDoublePoints A` so that `⋃ l, Set.range (B'.S3.S.whitney l).core` is
100% disjoint from `swarmW14GDoublePoints A` while preserving EVERY field of `SwarmW14FineStage3Bundle`! -/
theorem swarmW14_exists_fineStage3Bundle_avoid_Gdp
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) :
    ∃ B' : SwarmW14FineStage3Bundle η_fill P A,
      B'.B0 = B.B0 ∧
      B'.S3.S.κ = B.S3.S.κ ∧
      Disjoint (⋃ l, Set.range (B'.S3.S.whitney l).core) (swarmW14GDoublePoints A) := by
  classical
  let S := B.S3.S
  let Z := swarmW14GDoublePoints A
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  -- 1. `Z` is locally finite (every point of `M` has an open neighborhood meeting `Z` in a finite set).
  have hG_ne_fin : ∀ i j : ι, i ≠ j →
      {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}.Finite := fun i j hij =>
    (swarmW10_twoSphere_constPushoff_stability_ne P.orient (A.G i) (A.G j) (fun y₁ y₂ hEq => by
      rcases (A.GG_ne_balanced i j hij).2.1 (y₁, y₂) hEq with h | h <;> simp [h]) zero_lt_one).1
  have hG_self_fin : ∀ i : ι,
      {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}.Finite := fun i =>
    (swarmW10_twoSphere_constPushoff_stability_same P.orient (A.G i) (fun y₁ y₂ hne hEq => by
      rcases (A.GG_self_balanced i).2.1 (y₁, y₂) ⟨hne, hEq⟩ with h | h <;> simp [h]) zero_lt_one).1
  have hZ_locfin : ∀ m : M, ∃ V : Set M, IsOpen V ∧ m ∈ V ∧ (Z ∩ V).Finite := fun m => by
    obtain ⟨V, hV_nhds, hI_fin⟩ := (A.FG_lf.subset fun i => Set.subset_union_right) m
    obtain ⟨U, hUV, hUo, hmU⟩ := _root_.mem_nhds_iff.mp hV_nhds
    let I_U : Set ι := {i : ι | (Set.range (A.G i).framing ∩ V).Nonempty}
    have hIU_fin : I_U.Finite := hI_fin
    have hsub : Z ∩ U ⊆ ⋃ i ∈ I_U, (⋃ j ∈ I_U,
        if hij : i = j then
          (fun p : SphereS2 × SphereS2 => (A.G i).core p.1) ''
            {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}
        else
          (fun p : SphereS2 × SphereS2 => (A.G i).core p.1) ''
            {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}) := by
      rintro x ⟨⟨⟨i, y₁⟩, ⟨j, y₂⟩, hne, hEq, rfl⟩, hxU⟩
      have hi : i ∈ I_U := ⟨(A.G i).core y₁, (A.G i).range_core_subset ⟨y₁, rfl⟩, hUV hxU⟩
      have hj : j ∈ I_U := ⟨(A.G j).core y₂, (A.G j).range_core_subset ⟨y₂, rfl⟩, hUV (hEq ▸ hxU)⟩
      refine mem_iUnion₂.mpr ⟨i, hi, mem_iUnion₂.mpr ⟨j, hj, ?_⟩⟩
      split_ifs with hij
      · subst hij
        exact ⟨(y₁, y₂), ⟨fun h => hne (Prod.ext rfl h), hEq⟩, rfl⟩
      · exact ⟨(y₁, y₂), hEq, rfl⟩
    refine ⟨U, hUo, hmU, (hIU_fin.biUnion fun i _ => hIU_fin.biUnion fun j _ => ?_).subset hsub⟩
    split_ifs with hij
    · exact (hG_self_fin i).image _
    · exact (hG_ne_fin i j hij).image _
  -- 2. Closed protected obstacle `E_prot` disjoint from `Z`.
  let E_obs : Set M := stage3WhitneyObstacle P S.F'
  let E_col : Set M := ⋃ k : S.κ, Set.range (S.outerCollar k).collarMap
  let E_slip : Set M := ⋃ k : S.κ, (B.slipChart k).chart.imgBall
  let E_band : Set M := ⋃ l : S.κ, (S.whitney l).framing '' {p : StandardHandle | (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖}
  let E_prot : Set M := E_obs ∪ E_col ∪ E_slip ∪ E_band
  have hE_obs_cl : IsClosed E_obs := by
    refine P.isClosed_K_union_bdy.union ?_
    exact (S.FG'_lf.subset fun i => (S.F' i).range_core_subset.trans Set.subset_union_left).isClosed_iUnion
      fun i => (isCompact_range (S.F' i).core.continuous).isClosed
  have hE_col_cl : IsClosed E_col := by
    have hlf : LocallyFinite (fun k : S.κ => Set.range (S.outerCollar k).collarMap) := by
      have h1 := (B.B0.col.outerCollar_lf).comp_injective (swarmW14_type_cast_inj B.hκ_eq)
      refine h1.subset fun k => ?_; rw [B.hcol_eq k]; exact subset_rfl
    exact hlf.isClosed_iUnion fun k => by
      have : CompactSpace outerCollarAnnulus :=
        isCompact_iff_compactSpace.mp
          ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact)
      exact (isCompact_range (S.outerCollar k).isEmbedding.continuous).isClosed
  have hE_slip_cl : IsClosed E_slip :=
    B.hslip_lf.isClosed_iUnion fun k =>
      ((isCompact_closedBall _ _).image_of_continuousOn
        ((B.slipChart k).chart.e.continuousOn_symm.mono (B.slipChart k).chart.closedBall_subset_target)).isClosed
  have hE_band_cl : IsClosed E_band :=
    (S.whitney_lf.subset fun l => Set.image_subset_range _ _).isClosed_iUnion fun l =>
      (((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact).image
        (S.whitney l).framing.continuous).isClosed
  have hE_prot_cl : IsClosed E_prot := ((hE_obs_cl.union hE_col_cl).union hE_slip_cl).union hE_band_cl
  have hZ_disj_prot : Disjoint Z E_prot := by
    rw [Set.disjoint_left]
    rintro m ⟨⟨i, y₁⟩, ⟨j, y₂⟩, hne, hEq, rfl⟩ hm
    rcases hm with ((hobs | hcol) | hslip) | hband
    · rcases hobs with (hK | hbdy) | hF
      · exact Set.disjoint_left.mp (A.G i).disjoint_K ((A.G i).range_core_subset ⟨y₁, rfl⟩) hK
      · obtain ⟨l, hl⟩ := mem_iUnion.mp hbdy
        exact Set.disjoint_left.mp (A.G_disj_bdy i l) ((A.G i).range_core_subset ⟨y₁, rfl⟩) hl
      · obtain ⟨l, x, hx⟩ := mem_iUnion.mp hF
        rw [B.hF'_core_eq l] at hx
        exact A.no_triple (Sum.inr (i, y₁)) (Sum.inr (j, y₂)) (Sum.inl (l, x))
          (fun h => hne (Sum.inr_injective h)) (by intro h; cases h) (by intro h; cases h) hEq hx.symm
    · obtain ⟨k, p, hp⟩ := mem_iUnion.mp hcol
      rw [B.hcol_eq k] at hp
      have hm_N : (A.G i).core y₁ ∈ B.B0.B11.F.N (B.B0.hcol_D ▸ (B.hκ_eq ▸ k)) := by
        rw [← hp, ← B.B0.hcol_N]
        have heq : B.B0.hcol_D ▸ (B.B0.hcol_D ▸ (B.hκ_eq ▸ k) : B.B0.B11.F.D.κ) = (B.hκ_eq ▸ k) :=
          swarmW14_cast_col_bwd_fwd B.B0.hcol_D (B.hκ_eq ▸ k)
        rw [heq]; exact B.B0.col.outerCollar_sub_N _ ⟨p, rfl⟩
      exact Set.disjoint_left.mp (B.B0.B11.F.N_avoid _) hm_N (Or.inr (mem_iUnion.mpr ⟨i, y₁, rfl⟩))
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hslip
      exact Set.disjoint_left.mp (B.hslip_avoids_G k i) hk (by rw [B.hG'_eq i]; exact ⟨y₁, rfl⟩)
    · obtain ⟨l, p, hp, hpEq⟩ := mem_iUnion.mp hband
      rw [B.hW_band_eq l p hp, B.B0.D₀_band_eq_collarExt _ p hp] at hpEq
      have hdom : euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1) ∈ close2CollarDomain := by
        have hp' : (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := hp
        refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith [norm_le_one_of_closedD2 p.1]
        · linarith [norm_le_one_of_closedD2 p.2]
      have hm_N : (A.G i).core y₁ ∈ B.B0.B11.F.N (B.B0.hcol_D ▸ (B.hκ_eq ▸ l)) := by
        rw [← hpEq, ← B.B0.hcol_N]
        exact interior_subset (B.B0.col.collarExt_sub_N _ ⟨_, hdom, rfl⟩)
      exact Set.disjoint_left.mp (B.B0.B11.F.N_avoid _) hm_N (Or.inr (mem_iUnion.mpr ⟨i, y₁, rfl⟩))
  -- 3. Control-diameter thickening margins `δ_W l` for every `W_l`.
  have hδW_ex : ∀ l : S.κ, ∃ δ > 0,
      HasControlDiameter r (p1aFineStage3Radius (stage4PieceRadius_A3 η_fill))
        (Metric.thickening δ (Set.range (S.whitney l).framing)) := fun l =>
    swarmW10_hasControlDiameter_thickening_of_compact P.continuous_r
      (isCompact_range (S.whitney l).framing.continuous) (B.hW_fine_small l)
  choose δ_W hδW_pos hδW_sm using hδW_ex
  -- 4. Index `P_hit := Z ∩ ⋃ l, Set.range (S.whitney l).core` and construct pairwise-disjoint chart diffeos!
  let P_hit : Set M := Z ∩ ⋃ l : S.κ, Set.range (S.whitney l).core
  have hP_cl_disc : ∀ p : P_hit, ∃ r_d > 0, ∀ q : P_hit, q ≠ p → r_d ≤ dist p.1 q.1 := fun p => by
    obtain ⟨V₀, hV₀_o, hpV₀, hZ_fin⟩ := hZ_locfin p.1
    have hV_o : IsOpen (V₀ ∩ ((Z ∩ V₀) \ {p.1})ᶜ) := hV₀_o.inter (hZ_fin.sdiff).isClosed.isOpen_compl
    have hpV : p.1 ∈ V₀ ∩ ((Z ∩ V₀) \ {p.1})ᶜ := ⟨hpV₀, fun h => h.2 rfl⟩
    obtain ⟨r_d, hrd_pos, hrd_sub⟩ := Metric.isOpen_iff.mp hV_o p.1 hpV
    refine ⟨r_d, hrd_pos, fun q hq => ?_⟩
    by_contra hlt; push Not at hlt
    have hqV := hrd_sub (Metric.mem_ball.mpr (dist_comm p.1 q.1 ▸ hlt))
    exact hqV.2 ⟨⟨q.2.1, hqV.1⟩, fun h => hq (Subtype.ext h)⟩
  choose r_d hrd_pos hrd_sep using hP_cl_disc
  have hEach : ∀ p : P_hit, ∃ (U K_c : Set M) (Φ : M ≃ₜ M),
      IsOpen U ∧ IsClosed K_c ∧ K_c ⊆ U ∧ p.1 ∈ U ∧
      U ⊆ Metric.ball p.1 (r_d p / 3) ∧
      Disjoint U E_prot ∧
      (∀ z ∈ Z, z ≠ p.1 → z ∉ U) ∧
      (∀ l : S.κ, (U ∩ Set.range (S.whitney l).framing).Nonempty →
        U ⊆ Metric.thickening (δ_W l) (Set.range (S.whitney l).framing)) ∧
      (∃ l₀ : S.κ, p.1 ∈ Set.range (S.whitney l₀).core ∧
        U ⊆ Metric.thickening (δ_W l₀) (Set.range (S.whitney l₀).framing)) ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ.symm ∧
      (∀ m, m ∉ K_c → Φ m = m ∧ Φ.symm m = m) ∧
      (∀ l : S.κ, Φ.symm p.1 ∉ Set.range (S.whitney l).core) := by
    intro p
    obtain ⟨V₀, hV₀_o, hpV₀, hZ_fin⟩ := hZ_locfin p.1
    let Z_oth : Set M := (Z ∩ V₀) \ {p.1}
    have hZ_oth_cl : IsClosed Z_oth := (hZ_fin.sdiff).isClosed
    have hVZ_o : IsOpen (V₀ ∩ Z_othᶜ) := hV₀_o.inter hZ_oth_cl.isOpen_compl
    have hpVZ : p.1 ∈ V₀ ∩ Z_othᶜ := ⟨hpV₀, fun h => h.2 rfl⟩
    obtain ⟨V_W, hVW_nhds, hL_fin⟩ := S.whitney_lf p.1
    obtain ⟨V_W0, hVW0_sub, hVW0_o, hpVW0⟩ := _root_.mem_nhds_iff.mp hVW_nhds
    let L_hit : Set S.κ := {l : S.κ | p.1 ∈ Set.range (S.whitney l).framing}
    have hL_hit_fin : L_hit.Finite := hL_fin.subset fun l hl => ⟨p.1, hl, hVW0_sub hpVW0⟩
    let L_miss : Set S.κ := {l : S.κ | p.1 ∉ Set.range (S.whitney l).framing}
    have hMiss_cl : IsClosed (⋃ l : L_miss, Set.range (S.whitney l.1).framing) :=
      (S.whitney_lf.comp_injective Subtype.val_injective).isClosed_iUnion
        fun l => (isCompact_range (S.whitney l.1).framing.continuous).isClosed
    have hp_notMiss : p.1 ∉ ⋃ l : L_miss, Set.range (S.whitney l.1).framing := by
      rintro h; obtain ⟨l, hl⟩ := mem_iUnion.mp h; exact l.2 hl
    have hThick_o : IsOpen (⋂ l : L_hit, Metric.thickening (δ_W l.1) (Set.range (S.whitney l.1).framing)) := by
      let _ : Fintype L_hit := hL_hit_fin.fintype
      exact isOpen_iInter_of_finite fun l => Metric.isOpen_thickening
    have hp_thick : p.1 ∈ ⋂ l : L_hit, Metric.thickening (δ_W l.1) (Set.range (S.whitney l.1).framing) :=
      mem_iInter.mpr fun l => Metric.self_subset_thickening (hδW_pos l.1) _ l.2
    let e := chartAt Euc4 p.1
    have hps : p.1 ∈ e.source := mem_chart_source Euc4 p.1
    have hpt : e p.1 ∈ e.target := e.map_source hps
    let W_safe : Set M := (V₀ ∩ Z_othᶜ) ∩ E_protᶜ ∩ (⋃ l : L_miss, Set.range (S.whitney l.1).framing)ᶜ ∩
      (⋂ l : L_hit, Metric.thickening (δ_W l.1) (Set.range (S.whitney l.1).framing)) ∩
      Metric.ball p.1 (r_d p / 3) ∩ e.source
    have hWs_o : IsOpen W_safe :=
      ((((hVZ_o.inter hE_prot_cl.isOpen_compl).inter hMiss_cl.isOpen_compl).inter hThick_o).inter
        Metric.isOpen_ball).inter e.open_source
    have hpWs : p.1 ∈ W_safe :=
      ⟨⟨⟨⟨⟨hpVZ, fun h => Set.disjoint_left.mp hZ_disj_prot p.2.1 h⟩, hp_notMiss⟩, hp_thick⟩,
        Metric.mem_ball_self (by linarith [hrd_pos p])⟩, hps⟩
    have hEuc_o : IsOpen (e.target ∩ e.symm ⁻¹' W_safe) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target hWs_o
    have hpEuc : e p.1 ∈ e.target ∩ e.symm ⁻¹' W_safe :=
      ⟨hpt, by change e.symm (e p.1) ∈ W_safe; rwa [e.left_inv hps]⟩
    obtain ⟨r_out, hrout_pos, hrout_sub⟩ := Metric.isOpen_iff.mp hEuc_o (e p.1) hpEuc
    let rad : ℝ := r_out / 2
    have hrad_pos : 0 < rad := half_pos hrout_pos
    have hrad_lt : rad < r_out := half_lt_self hrout_pos
    have hvol_zero : MeasureTheory.volume
        (⋃ l : L_hit, (e ∘ discCoreMap4D (S.whitney l.1)) ''
          (ClosedD2 ∩ discCoreMap4D (S.whitney l.1) ⁻¹' e.source)) = 0 := by
      let _ : Fintype L_hit := hL_hit_fin.fintype
      refine MeasureTheory.measure_iUnion_null fun l => ?_
      refine volume_image_eq_zero_of_lt (m := 2) (n := 4) (by omega) fun u hu => ?_
      have hcd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (e ∘ discCoreMap4D (S.whitney l.1)) u :=
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds hu.2)).comp u (swarmW03_contMDiff_discCoreMap4D (S.whitney l.1)).contMDiffAt
      exact ((contMDiffAt_iff_contDiffAt.mp hcd).differentiableAt (by simp)).differentiableWithinAt
    have hball_ne : MeasureTheory.volume (Metric.ball (e p.1) (rad / 4)) ≠ 0 :=
      Metric.isOpen_ball.measure_ne_zero MeasureTheory.volume (Metric.nonempty_ball.mpr (by positivity))
    obtain ⟨v_p, hv_ball, hv_notBad⟩ := Set.not_subset.mp fun hsub =>
      hball_ne (MeasureTheory.measure_mono_null hsub hvol_zero)
    obtain ⟨Φ_euc, hcd, hscd, hmove, hsupp⟩ :=
      swarmW14_euc4_move_point_in_ball (e p.1) v_p (e p.1) hrad_pos hv_ball (Metric.mem_ball_self (by positivity))
    obtain ⟨Φ, hΦ_cd, hΦ_scd, hΦ_U, hΦ_out⟩ :=
      swarmW14_chart_lift_diffeo e (IsManifold.chart_mem_maximalAtlas _) hrad_pos hrad_lt
        (fun z hz => (hrout_sub hz).1) Φ_euc hcd hscd hsupp
    let U : Set M := e.symm '' Metric.ball (e p.1) r_out
    let K_c : Set M := e.symm '' Metric.closedBall (e p.1) rad
    have hU_sub_Ws : U ⊆ W_safe := by rintro _ ⟨z, hz, rfl⟩; exact (hrout_sub hz).2
    have hU_open : IsOpen U := by
      have heq : U = e.source ∩ e ⁻¹' Metric.ball (e p.1) r_out := by
        ext m; constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨e.map_target (hrout_sub hz).1, by
            change e (e.symm z) ∈ Metric.ball (e p.1) r_out; rwa [e.right_inv (hrout_sub hz).1]⟩
        · rintro ⟨hms, hmb⟩; exact ⟨e m, hmb, e.left_inv hms⟩
      rw [heq]; exact e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hK_cl : IsClosed K_c :=
      ((isCompact_closedBall _ _).image_of_continuousOn
        (e.continuousOn_symm.mono ((Metric.closedBall_subset_ball hrad_lt).trans fun z hz => (hrout_sub hz).1))).isClosed
    obtain ⟨l₀, hl₀⟩ := mem_iUnion.mp p.2.2
    have hl₀_hit : l₀ ∈ L_hit := (S.whitney l₀).range_core_subset hl₀
    refine ⟨U, K_c, Φ, hU_open, hK_cl, Set.image_mono (Metric.closedBall_subset_ball hrad_lt),
      ⟨e p.1, Metric.mem_ball_self hrout_pos, e.left_inv hps⟩,
      fun y hy => (hU_sub_Ws hy).1.2,
      Set.disjoint_left.mpr fun m hm => (hU_sub_Ws hm).1.1.1.1.2,
      fun z hz hzp hzU => by
        have hzWs := (hU_sub_Ws hzU).1.1.1.1.1
        exact hzWs.2 ⟨⟨hz, hzWs.1⟩, hzp⟩,
      fun l ⟨m, hmU, hmW⟩ => by
        have hl_hit : l ∈ L_hit := by
          by_contra hnot
          exact (hU_sub_Ws hmU).1.1.1.2 (mem_iUnion.mpr ⟨⟨l, hnot⟩, hmW⟩)
        exact fun y hy => mem_iInter.mp (hU_sub_Ws hy).1.1.2 ⟨l, hl_hit⟩,
      ⟨l₀, hl₀, fun y hy => mem_iInter.mp (hU_sub_Ws hy).1.1.2 ⟨l₀, hl₀_hit⟩⟩,
      hΦ_cd, hΦ_scd, hΦ_out, fun l hmem => ?_⟩
    obtain ⟨x, hx⟩ := hmem
    have hΦs_p : Φ.symm p.1 = e.symm v_p := by
      have h1 := (hΦ_U (e p.1) (Metric.mem_ball_self hrout_pos)).2
      rw [e.left_inv hps, ← hmove, Φ_euc.symm_apply_apply] at h1
      exact h1
    rw [hΦs_p] at hx
    have hv_in_U : e.symm v_p ∈ U :=
      ⟨v_p, Metric.ball_subset_ball (by linarith) hv_ball, rfl⟩
    have hl_hit : l ∈ L_hit := by
      by_contra hnot
      exact (hU_sub_Ws hv_in_U).1.1.1.2
        (mem_iUnion.mpr ⟨⟨l, hnot⟩, (S.whitney l).range_core_subset ⟨x, hx⟩⟩)
    apply hv_notBad
    refine mem_iUnion.mpr ⟨⟨l, hl_hit⟩, x.1, ⟨x.2, ?_⟩, ?_⟩
    · change discCoreMap4D (S.whitney l) x.1 ∈ e.source
      rw [discCoreMap4D_eq_core, hx]; exact (hU_sub_Ws hv_in_U).2
    · change e (discCoreMap4D (S.whitney l) x.1) = v_p
      rw [discCoreMap4D_eq_core, hx]
      exact e.right_inv (hrout_sub (Metric.ball_subset_ball (by linarith) hv_ball)).1
  choose U K_c Φ hU_open hK_cl hK_sub hpU hU_ball hU_prot hU_disjZ hU_thick hU_l0 hΦ_cd hΦ_scd hΦ_out hΦ_miss using hEach
  choose l₀ hl₀_mem hl₀_sub using hU_l0
  have hU_pw : Pairwise (Disjoint on U) := fun p q hpq => by
    dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro x hxp hxq
    have h1 : dist x p.1 < r_d p / 3 := Metric.mem_ball.mp (hU_ball p hxp)
    have h2 : dist x q.1 < r_d q / 3 := Metric.mem_ball.mp (hU_ball q hxq)
    have hsep1 : r_d p ≤ dist p.1 q.1 := hrd_sep p q hpq.symm
    have hsep2 : r_d q ≤ dist q.1 p.1 := hrd_sep q p hpq
    rw [dist_comm q.1 p.1] at hsep2
    have htri := dist_triangle p.1 x q.1
    rw [dist_comm p.1 x] at htri
    have hnn : 0 ≤ dist p.1 q.1 := dist_nonneg
    linarith
  have hThick_lf : LocallyFinite (fun l : S.κ => Metric.thickening (δ_W l) (Set.range (S.whitney l).framing)) :=
    swarmW14_locallyFinite_of_hasControlDiameter_and_meet P.continuous_r P.proper_r S.whitney_lf
      (fun l => ⟨(S.whitney l).core ⟨0, mem_closedBall_self zero_le_one⟩,
        Metric.self_subset_thickening (hδW_pos l) _ ((S.whitney l).range_core_subset ⟨_, rfl⟩),
        (S.whitney l).range_core_subset ⟨_, rfl⟩⟩)
      hδW_sm
  have hFib_l0_fin : ∀ l : S.κ, {p : P_hit | l₀ p = l}.Finite := fun l => by
    have hW_cpt : IsCompact (Set.range (S.whitney l).core) := isCompact_range (S.whitney l).core.continuous
    choose V_m hVm_o hmVm hVm_fin using hZ_locfin
    obtain ⟨t, ht⟩ := hW_cpt.elim_finite_subcover V_m hVm_o (fun m _ => mem_iUnion.mpr ⟨m, hmVm m⟩)
    have hZW_fin : (Z ∩ Set.range (S.whitney l).core).Finite :=
      (t.finite_toSet.biUnion fun m _ => hVm_fin m).subset fun x ⟨hxZ, hxW⟩ => by
        obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.mp (ht hxW)
        exact mem_iUnion₂.mpr ⟨m, hm, hxZ, hxm⟩
    exact hZW_fin.preimage Subtype.val_injective.injOn |>.subset fun p hp =>
      ⟨p.2.1, hp ▸ hl₀_mem p⟩
  have hU_lf : LocallyFinite U :=
    (swarmW14_locallyFinite_reindex hThick_lf hFib_l0_fin).subset hl₀_sub
  obtain ⟨Ψ, hΨ_cd, hΨ_scd, hΨ_onU, hΨ_out⟩ :=
    swarmW14_glue_disjoint_diffeos U K_c Φ hU_open hK_cl hK_sub hU_pw hU_lf hΦ_cd hΦ_scd hΦ_out
  have hΨ_fix_prot : ∀ m ∈ E_prot, Ψ m = m ∧ Ψ.symm m = m := fun m hm =>
    hΨ_out m fun p hp => Set.disjoint_left.mp (hU_prot p) (hK_sub p hp) hm
  have hΨ_fine : ∀ l : S.κ, HasControlDiameter r (p1aFineStage3Radius (stage4PieceRadius_A3 η_fill))
      (Ψ '' Set.range (S.whitney l).framing) := fun l => by
    refine (hδW_sm l).mono ?_
    rintro _ ⟨m, hmW, rfl⟩
    by_cases h : ∃ p : P_hit, m ∈ U p
    · obtain ⟨p, hp⟩ := h
      rw [(hΨ_onU p m hp).1]
      have hΦm_U : Φ p m ∈ U p := by
        by_contra hnot
        have h1 := (hΦ_out p (Φ p m) (fun hk => hnot (hK_sub p hk))).2
        rw [(Φ p).symm_apply_apply] at h1; exact hnot (h1 ▸ hp)
      exact hU_thick p l ⟨m, hp, hmW⟩ hΦm_U
    · push Not at h
      rw [(hΨ_out m fun p hk => h p (hK_sub p hk)).1]
      exact Metric.self_subset_thickening (hδW_pos l) _ hmW
  let B' := swarmW14TransportFineStage3Bundle B Ψ hΨ_cd hΨ_scd
    (fun m hm => hΨ_fix_prot m (Or.inl (Or.inl (Or.inl hm))))
    (fun k m hm => hΨ_fix_prot m (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, hm⟩)))))
    (fun k m hm => hΨ_fix_prot m (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, hm⟩))))
    (fun k p hp => (hΨ_fix_prot _ (Or.inr (mem_iUnion.mpr ⟨k, p, hp, rfl⟩))).1)
    hΨ_fine
  refine ⟨B', rfl, rfl, ?_⟩
  rw [Set.disjoint_left]
  intro m hmW hmZ
  obtain ⟨l, x, hx⟩ := mem_iUnion.mp hmW
  change Ψ ((S.whitney l).core x) = m at hx
  have hsym : (S.whitney l).core x = Ψ.symm m := by rw [← hx, Ψ.symm_apply_apply]
  by_cases hmP : m ∈ P_hit
  · let p : P_hit := ⟨m, hmP⟩
    have h1 := (hΨ_onU p m (hpU p)).2
    rw [h1] at hsym
    exact hΦ_miss p l ⟨x, hsym⟩
  · have hm_notU : ∀ p : P_hit, m ∉ K_c p := fun p hk =>
      hU_disjZ p m hmZ (fun heq => hmP (heq ▸ p.2)) (hK_sub p hk)
    rw [(hΨ_out m hm_notU).2] at hsym
    exact hmP ⟨hmZ, mem_iUnion.mpr ⟨l, x, hsym⟩⟩

end CleanWhitneyOffGdp

end Poincare4DModern.Core
