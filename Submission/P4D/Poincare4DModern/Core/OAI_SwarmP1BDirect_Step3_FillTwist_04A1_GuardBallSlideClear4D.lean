import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A1_CapGenPosAndRegClear4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Guard-Ball `regularInterior` Surface-Hit Clearing (`FillTwist_04A1`)
(`OAI_SwarmP1BDirect_Step3_FillTwist_04A1_GuardBallSlideClear4D`)

Upgrades `Close3A_04A1.close3A_slide_and_clear_surface_hits_reg` to allow `closure Z_prot`
(in particular the protected Step 1 `P₂` slot `closure W_h ⊇ S₁.closedCarrier`) to intersect the
target surface `S` inside one designated planar guard ball `ball z_guard r_guard ⊆ ball 0 1 ∩
S.sites.remainingPlane (closedDisk 2)` disjoint from `DS.F_patch`:
1. **`p1bStep3_fillTwist_planarArc_avoiding_sites_and_varBalls`**: varying-radii `r_q : Fin N → ℝ`
   planar arc avoiding `C.sites` and pairwise-disjoint closed balls `closedBall (z_c q) (r_q q)`.
2. **`p1bStep3_fillTwist_slide_plane_avoiding_varBalls`**: varying-radii planar hit sliding.
3. **`p1bStep3_fillTwist_slide_and_clear_surface_hits_guardBall`**: slides all hits on `S` around
   `closedBall z_guard r_guard` and `closedBall (z_end q) r_z` onto `DS.F_patch` and surgerizes
   them off, preserving exact `b`, `P1BStep2GenericCap`, `discSelfInterSignSum`, collar germ, and
   `K_keep`-disjointness.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private ft02c2_rem34_sub_chart ft02c2_rem2_sub_rem34 ft02c2_isOpen_rem2
  ft02c2_rem2_disj_torus ft02c2_elim_slid_hits_on_patch from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_02C2_SurfaceClear4D

section GuardBallSlideClear

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Varying-Radii Planar Arc Avoiding Handle Sites and Closed Guard Balls -/

theorem p1bStep3_fillTwist_planarArc_avoiding_sites_and_varBalls
    (C : HandleSites) {N : ℕ} (z_c : Fin N → ℂ) (r_q : Fin N → ℝ)
    (hrq_pos : ∀ q, 0 < r_q q)
    (hB_sub : ∀ q : Fin N, closedBall (z_c q) (r_q q) ⊆ ball (0 : ℂ) 1 ∩ C.remainingPlane (closedDisk (3 / 4)))
    (hB_pw : Pairwise fun q₁ q₂ : Fin N => Disjoint (closedBall (z_c q₁) (r_q q₁)) (closedBall (z_c q₂) (r_q q₂)))
    {a b : ℂ} (hab : a ≠ b)
    (ha_ball : a ∈ ball (0 : ℂ) 1) (hb_ball : b ∈ ball (0 : ℂ) 1)
    (ha_rem : a ∈ C.remainingPlane (closedDisk (3 / 4)))
    (hb_rem : b ∈ C.remainingPlane (closedDisk (3 / 4)))
    (ha_nB : ∀ q : Fin N, a ∉ closedBall (z_c q) (r_q q))
    (hb_nB : ∀ q : Fin N, b ∉ closedBall (z_c q) (r_q q))
    {Z : Set ℂ} (hZ : Z.Finite) (haZ : a ∉ Z) (hbZ : b ∉ Z) :
    ∃ γ : ℝ → Euc2,
      ContDiff ℝ ∞ γ ∧ Injective γ ∧ (∀ t : ℝ, deriv γ t ≠ 0) ∧
      γ 0 = complexToEuc2CLE_A8 a ∧ γ 1 = complexToEuc2CLE_A8 b ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        complexToEuc2CLE_A8.symm (γ t) ∈ ball (0 : ℂ) 1 ∧
        complexToEuc2CLE_A8.symm (γ t) ∈ C.remainingPlane (closedDisk (3 / 4)) ∧
        (∀ q : Fin N, complexToEuc2CLE_A8.symm (γ t) ∉ closedBall (z_c q) (r_q q)) ∧
        complexToEuc2CLE_A8.symm (γ t) ∉ Z := by
  classical
  have : Fintype C.sites := C.finite.fintype
  let M_s : ℕ := Fintype.card C.sites
  let eSites : Fin M_s ≃ C.sites := (Fintype.equivFin C.sites).symm
  let D : Fin (M_s + N) → EmbeddedDisc2D := fun idx =>
    if h : idx.1 < M_s then
      EmbeddedDisc2D.ofRoundBall (complexToEuc2CLE_A8 (eSites ⟨idx.1, h⟩).1.center)
        (mul_pos (by norm_num : (0 : ℝ) < 3 / 4) (eSites ⟨idx.1, h⟩).1.radius_pos)
    else
      EmbeddedDisc2D.ofRoundBall (complexToEuc2CLE_A8 (z_c ⟨idx.1 - M_s, by omega⟩))
        (hrq_pos ⟨idx.1 - M_s, by omega⟩)
  have hBall_iff : ∀ (c : ℂ) {rad : ℝ} (hrad : 0 < rad) (u : Euc2),
      u ∈ (EmbeddedDisc2D.ofRoundBall (complexToEuc2CLE_A8 c) hrad).disc ↔
        complexToEuc2CLE_A8.symm u ∈ closedBall c rad := by
    intro c rad hrad u
    rw [mem_closedBall, dist_eq_norm]
    constructor
    · rintro ⟨v, hv, rfl⟩
      dsimp only [EmbeddedDisc2D.ofRoundBall]
      rw [map_add, map_smul, complexToEuc2CLE_A8.symm_apply_apply, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg hrad.le, complexToEuc2CLE_A8_symm_norm]
      nlinarith [mem_closedBall_zero_iff.mp hv]
    · intro hle
      let v : Euc2 := rad⁻¹ • (u - complexToEuc2CLE_A8 c)
      refine ⟨v, mem_closedBall_zero_iff.mpr ?_, ?_⟩
      · dsimp only [v]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrad.le), inv_mul_le_iff₀ hrad, mul_one]
        have h1 : ‖u - complexToEuc2CLE_A8 c‖ = ‖complexToEuc2CLE_A8.symm u - c‖ := by
          rw [← complexToEuc2CLE_A8_symm_norm, map_sub, complexToEuc2CLE_A8.symm_apply_apply]
        rwa [h1]
      · dsimp only [EmbeddedDisc2D.ofRoundBall, v]
        rw [smul_smul, mul_inv_cancel₀ hrad.ne', one_smul, add_sub_cancel]
  have hSite_iff : ∀ (r : Fin M_s) (u : Euc2),
      u ∈ (EmbeddedDisc2D.ofRoundBall (complexToEuc2CLE_A8 (eSites r).1.center)
          (mul_pos (by norm_num : (0 : ℝ) < 3 / 4) (eSites r).1.radius_pos)).disc ↔
        complexToEuc2CLE_A8.symm u ∈ (eSites r).1.parametrize '' closedDisk (3 / 4) := by
    intro r u
    rw [hBall_iff, ScaledDisk.mem_image_iff, closedDisk_mem, mem_closedBall, dist_eq_norm]
    let p := (eSites r).1
    have hinv : p.inverse.parametrize (complexToEuc2CLE_A8.symm u) =
        p.radius⁻¹ • (complexToEuc2CLE_A8.symm u - p.center) := by
      simp only [ScaledDisk.parametrize, ScaledDisk.inverse, smul_sub, neg_smul]; abel
    rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
      inv_mul_le_iff₀ p.radius_pos]
    constructor <;> intro h <;> linarith
  have hD_sub : ∀ idx : Fin (M_s + N), (D idx).disc ⊆ OpenD2 := fun idx u hu => by
    dsimp only [D] at hu
    split_ifs at hu with h
    · have hm := (hSite_iff ⟨idx.1, h⟩ u).mp hu
      have hdd : complexToEuc2CLE_A8.symm u ∈ (eSites ⟨idx.1, h⟩).1.doubleDisk :=
        ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr (by linarith [closedDisk_mem.mp (ScaledDisk.mem_image_iff.mp hm)]))
      have hlt := C.norm_lt_one_on_doubleDisk (eSites ⟨idx.1, h⟩).2 hdd
      rw [complexToEuc2CLE_A8_symm_norm] at hlt; exact mem_ball_zero_iff.mpr hlt
    · have hm := (hBall_iff _ (hrq_pos ⟨idx.1 - M_s, by omega⟩) u).mp hu
      have hlt := mem_ball_zero_iff.mp (hB_sub ⟨idx.1 - M_s, by omega⟩ hm).1
      rw [complexToEuc2CLE_A8_symm_norm] at hlt; exact mem_ball_zero_iff.mpr hlt
  have hD_pw : Pairwise fun i₁ i₂ : Fin (M_s + N) => Disjoint (D i₁).disc (D i₂).disc := by
    intro i₁ i₂ hne; rw [Set.disjoint_left]; intro u hu₁ hu₂
    dsimp only [D] at hu₁ hu₂
    by_cases h1 : i₁.1 < M_s <;> by_cases h2 : i₂.1 < M_s
    · rw [dite_eq_left h1] at hu₁; rw [dite_eq_left h2] at hu₂
      have hm1 := (hSite_iff ⟨i₁.1, h1⟩ u).mp hu₁
      have hm2 := (hSite_iff ⟨i₂.1, h2⟩ u).mp hu₂
      have hd1 : complexToEuc2CLE_A8.symm u ∈ (eSites ⟨i₁.1, h1⟩).1.doubleDisk :=
        ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr (by linarith [closedDisk_mem.mp (ScaledDisk.mem_image_iff.mp hm1)]))
      have hd2 : complexToEuc2CLE_A8.symm u ∈ (eSites ⟨i₂.1, h2⟩).1.doubleDisk :=
        ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr (by linarith [closedDisk_mem.mp (ScaledDisk.mem_image_iff.mp hm2)]))
      have heq := eSites.injective (Subtype.ext (C.doubleDisk_eq (eSites ⟨i₁.1, h1⟩).2 (eSites ⟨i₂.1, h2⟩).2 hd1 hd2))
      exact hne (Fin.ext (by simpa using congrArg Fin.val heq))
    · rw [dite_eq_left h1] at hu₁; rw [dite_eq_right h2] at hu₂
      have hm1 := (hSite_iff ⟨i₁.1, h1⟩ u).mp hu₁
      have hm2 := (hBall_iff _ (hrq_pos ⟨i₂.1 - M_s, by omega⟩) u).mp hu₂
      exact C.remainingPlane_iff.mp (hB_sub ⟨i₂.1 - M_s, by omega⟩ hm2).2
        (eSites ⟨i₁.1, h1⟩).1 (eSites ⟨i₁.1, h1⟩).2 (ScaledDisk.mem_image_iff.mp hm1)
    · rw [dite_eq_right h1] at hu₁; rw [dite_eq_left h2] at hu₂
      have hm1 := (hBall_iff _ (hrq_pos ⟨i₁.1 - M_s, by omega⟩) u).mp hu₁
      have hm2 := (hSite_iff ⟨i₂.1, h2⟩ u).mp hu₂
      exact C.remainingPlane_iff.mp (hB_sub ⟨i₁.1 - M_s, by omega⟩ hm1).2
        (eSites ⟨i₂.1, h2⟩).1 (eSites ⟨i₂.1, h2⟩).2 (ScaledDisk.mem_image_iff.mp hm2)
    · rw [dite_eq_right h1] at hu₁; rw [dite_eq_right h2] at hu₂
      have hm1 := (hBall_iff _ (hrq_pos ⟨i₁.1 - M_s, by omega⟩) u).mp hu₁
      have hm2 := (hBall_iff _ (hrq_pos ⟨i₂.1 - M_s, by omega⟩) u).mp hu₂
      have hne' : (⟨i₁.1 - M_s, by omega⟩ : Fin N) ≠ ⟨i₂.1 - M_s, by omega⟩ := fun h =>
        hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      exact Set.disjoint_left.mp (hB_pw hne') hm1 hm2
  have hD_ab : ∀ idx : Fin (M_s + N), complexToEuc2CLE_A8 a ∉ (D idx).disc ∧ complexToEuc2CLE_A8 b ∉ (D idx).disc := fun idx => by
    constructor <;> (intro hm; dsimp only [D] at hm; split_ifs at hm with h)
    · have h1 := (hSite_iff ⟨idx.1, h⟩ _).mp hm; rw [complexToEuc2CLE_A8.symm_apply_apply] at h1
      exact C.remainingPlane_iff.mp ha_rem (eSites ⟨idx.1, h⟩).1 (eSites ⟨idx.1, h⟩).2 (ScaledDisk.mem_image_iff.mp h1)
    · have h1 := (hBall_iff _ (hrq_pos ⟨idx.1 - M_s, by omega⟩) _).mp hm; rw [complexToEuc2CLE_A8.symm_apply_apply] at h1
      exact ha_nB ⟨idx.1 - M_s, by omega⟩ h1
    · have h1 := (hSite_iff ⟨idx.1, h⟩ _).mp hm; rw [complexToEuc2CLE_A8.symm_apply_apply] at h1
      exact C.remainingPlane_iff.mp hb_rem (eSites ⟨idx.1, h⟩).1 (eSites ⟨idx.1, h⟩).2 (ScaledDisk.mem_image_iff.mp h1)
    · have h1 := (hBall_iff _ (hrq_pos ⟨idx.1 - M_s, by omega⟩) _).mp hm; rw [complexToEuc2CLE_A8.symm_apply_apply] at h1
      exact hb_nB ⟨idx.1 - M_s, by omega⟩ h1
  let Z' : Set Euc2 := complexToEuc2CLE_A8 '' (Z \ ((⋃ p ∈ C.sites, p.parametrize '' closedDisk (3 / 4)) ∪
    ⋃ q : Fin N, closedBall (z_c q) (r_q q)))
  have hZ'_fin : Z'.Finite := (hZ.subset sdiff_subset).image _
  have hD_Z : ∀ idx : Fin (M_s + N), Disjoint (D idx).disc Z' := fun idx => by
    rw [Set.disjoint_left]; rintro u hu ⟨z, ⟨_, hz_out⟩, rfl⟩
    dsimp only [D] at hu; split_ifs at hu with h
    · have h1 := (hSite_iff ⟨idx.1, h⟩ _).mp hu; rw [complexToEuc2CLE_A8.symm_apply_apply] at h1
      exact hz_out (Or.inl (mem_iUnion₂.mpr ⟨(eSites ⟨idx.1, h⟩).1, (eSites ⟨idx.1, h⟩).2, h1⟩))
    · have h1 := (hBall_iff _ (hrq_pos ⟨idx.1 - M_s, by omega⟩) _).mp hu; rw [complexToEuc2CLE_A8.symm_apply_apply] at h1
      exact hz_out (Or.inr (mem_iUnion.mpr ⟨⟨idx.1 - M_s, by omega⟩, h1⟩))
  obtain ⟨Ψ, y_arc, δ, hδ_pos, hΨ_cd, hΨi_cd, _, hΨa, hΨb, hΨrect⟩ :=
    exists_arc_avoiding_disjoint_closedDiscs_openD2 (complexToEuc2CLE_A8 a) (complexToEuc2CLE_A8 b)
      (fun h => hab (complexToEuc2CLE_A8.injective h))
      (mem_ball_zero_iff.mpr (by rw [complexToEuc2CLE_A8_norm]; exact mem_ball_zero_iff.mp ha_ball))
      (mem_ball_zero_iff.mpr (by rw [complexToEuc2CLE_A8_norm]; exact mem_ball_zero_iff.mp hb_ball))
      hZ'_fin (fun ⟨z, ⟨hzZ, _⟩, he⟩ => haZ (complexToEuc2CLE_A8.injective he ▸ hzZ))
      (fun ⟨z, ⟨hzZ, _⟩, he⟩ => hbZ (complexToEuc2CLE_A8.injective he ▸ hzZ))
      D hD_sub hD_pw hD_ab hD_Z
  let line : ℝ → Euc2 := fun t => WithLp.toLp 2 ![-(1 / 4 : ℝ) + (1 / 2 : ℝ) * t, y_arc]
  have hline_cd : ContDiff ℝ ∞ line :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact contDiff_const.add (contDiff_const.mul contDiff_id)
      · exact contDiff_const)
  have hline_hd (t : ℝ) : HasDerivAt line (WithLp.toLp 2 ![(1 / 2 : ℝ), 0]) t := by
    have h1 : HasDerivAt (fun r : ℝ => ![-(1 / 4 : ℝ) + (1 / 2 : ℝ) * r, y_arc]) ![(1 / 2 : ℝ), 0] t := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · convert (hasDerivAt_const t (-(1 / 4 : ℝ))).add ((hasDerivAt_id t).const_mul (1 / 2 : ℝ)) using 1
        · funext r; rfl
        · simp
      · exact hasDerivAt_const t y_arc
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t h1
  let γ : ℝ → Euc2 := Ψ ∘ line
  have hΨ_bij (x : Euc2) : Function.Bijective (fderiv ℝ Ψ x) := by
    have hfd : (fderiv ℝ Ψ.symm (Ψ x)).comp (fderiv ℝ Ψ x) = ContinuousLinearMap.id ℝ Euc2 := by
      rw [← fderiv_comp x (hΨi_cd.differentiable (by simp) _) (hΨ_cd.differentiable (by simp) _),
        show (Ψ.symm : Euc2 → Euc2) ∘ Ψ = id from funext Ψ.symm_apply_apply, fderiv_id]
    have hi : Injective (fderiv ℝ Ψ x) := fun u v he => by
      have := congrArg (fun f : Euc2 →L[ℝ] Euc2 => f u) hfd
      have h2 := congrArg (fun f : Euc2 →L[ℝ] Euc2 => f v) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this h2
      rw [← this, ← h2, he]
    exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  refine ⟨γ, hΨ_cd.comp hline_cd, Ψ.injective.comp (fun t₁ t₂ h => by
    have h0 := congrArg (fun u : Euc2 => u 0) h; simp [line] at h0; linarith),
    fun t => by
      have hhd := (hΨ_cd.differentiable (by simp) (line t)).hasFDerivAt.comp_hasDerivAt t (hline_hd t)
      rw [hhd.deriv]; intro h0
      have hv0 : (WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc2) = 0 :=
        (hΨ_bij (line t)).1 (h0.trans (map_zero _).symm)
      have := congrArg (fun u : Euc2 => u 0) hv0; simp at this,
    by dsimp [γ, line]; convert hΨa using 2; ext i; fin_cases i <;> simp,
    by dsimp [γ, line]; convert hΨb using 2; ext i; fin_cases i <;> simp; norm_num,
    fun t ht => ?_⟩
  have hrect := hΨrect (line t)
    (by change |-(1 / 4 : ℝ) + 1 / 2 * t| ≤ 1 / 4 + δ; rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
    (by change |y_arc - y_arc| ≤ δ; simp [hδ_pos.le])
  have hball : complexToEuc2CLE_A8.symm (γ t) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, complexToEuc2CLE_A8_symm_norm]; exact mem_ball_zero_iff.mp hrect.1
  have hrem : complexToEuc2CLE_A8.symm (γ t) ∈ C.remainingPlane (closedDisk (3 / 4)) := by
    rw [C.remainingPlane_iff]; intro p hp hmem
    let r : Fin M_s := eSites.symm ⟨p, hp⟩
    let idx : Fin (M_s + N) := ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.le_add_right _ _)⟩
    have hnot := hrect.2.2 idx
    apply hnot; dsimp only [D]; rw [dite_eq_left r.2, hSite_iff r]
    have heq : (eSites r).1 = p := congrArg Subtype.val (eSites.apply_symm_apply ⟨p, hp⟩)
    rw [heq]; exact ScaledDisk.mem_image_iff.mpr hmem
  have hnB : ∀ q : Fin N, complexToEuc2CLE_A8.symm (γ t) ∉ closedBall (z_c q) (r_q q) := by
    intro q hm
    let idx : Fin (M_s + N) := ⟨M_s + q.1, by omega⟩
    have hnot := hrect.2.2 idx
    apply hnot; dsimp only [D]
    rw [dite_eq_right (by omega : ¬ M_s + q.1 < M_s), hBall_iff _ (hrq_pos ⟨M_s + q.1 - M_s, by omega⟩)]
    have hq : (⟨M_s + q.1 - M_s, by omega⟩ : Fin N) = q := Fin.ext (by simp)
    rwa [hq]
  refine ⟨hball, hrem, hnB, fun hZmem => hrect.2.1 ⟨complexToEuc2CLE_A8.symm (γ t), ⟨hZmem, ?_⟩,
    complexToEuc2CLE_A8.apply_symm_apply _⟩⟩
  rintro (h1 | h2)
  · rcases mem_iUnion₂.mp h1 with ⟨p, hp, hm⟩
    exact C.remainingPlane_iff.mp hrem p hp (ScaledDisk.mem_image_iff.mp hm)
  · rcases mem_iUnion.mp h2 with ⟨q, hq⟩
    exact hnB q hq

/-! ## Section 2 — Varying-Radii Planar Crossing Slide -/

theorem p1bStep3_fillTwist_slide_plane_avoiding_varBalls
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hImg_sub : S.image ⊆ W_amb)
    {N : ℕ} (z_c : Fin N → ℂ) (r_q : Fin N → ℝ) (hrq_pos : ∀ q, 0 < r_q q)
    (hB_sub : ∀ q : Fin N, closedBall (z_c q) (r_q q) ⊆ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4)))
    (hB_pw : Pairwise fun q₁ q₂ : Fin N => Disjoint (closedBall (z_c q₁) (r_q q₁)) (closedBall (z_c q₂) (r_q q₂)))
    {z₀ z₁ : ℂ}
    (hz₀_ball : z₀ ∈ ball (0 : ℂ) 1) (hz₁_ball : z₁ ∈ ball (0 : ℂ) 1)
    (hz₀_rem : z₀ ∈ S.sites.remainingPlane (closedDisk (3 / 4)))
    (hz₁_rem : z₁ ∈ S.sites.remainingPlane (closedDisk (3 / 4)))
    (hz₀_nB : ∀ q : Fin N, z₀ ∉ closedBall (z_c q) (r_q q))
    (hz₁_nB : ∀ q : Fin N, z₁ ∉ closedBall (z_c q) (r_q q))
    {Ω_room Z_prot O_bdy X_forbid : Set M}
    (hΩ_open : IsOpen Ω_room) (hImg_Ω : Φ_emb '' S.image ⊆ Ω_room)
    (hO_open : IsOpen O_bdy) (hO_bdy : range b.map ⊆ O_bdy)
    (hO_Z : O_bdy ⊆ Z_prot) (hK_Z : K_obs ⊆ Z_prot)
    (hX_fin : X_forbid.Finite)
    (hZ_disj_pl : Disjoint (closure Z_prot)
      (Φ_emb '' (S.parametrization '' (S.sites.planeInclusion ''
        ((ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4))) \
          ⋃ q : Fin N, closedBall (z_c q) (r_q q))))))
    (hp_mem : Φ_emb (S.parametrization (S.sites.planeInclusion z₀)) ∈
      range C.disc.core ∩ Φ_emb '' S.image)
    (hOther_X : (range C.disc.core ∩ Φ_emb '' S.image) \
      {Φ_emb (S.parametrization (S.sites.planeInclusion z₀))} ⊆ X_forbid)
    (hp_nX : Φ_emb (S.parametrization (S.sites.planeInclusion z₀)) ∉ X_forbid)
    (hq_nX : Φ_emb (S.parametrization (S.sites.planeInclusion z₁)) ∉ X_forbid)
    (hGen : P1BStep2GenericCap orient C) :
    let p_pt := Φ_emb (S.parametrization (S.sites.planeInclusion z₀))
    let q_pt := Φ_emb (S.parametrization (S.sites.planeInclusion z₁))
    ∃ (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b) (O_X : Set M),
      IsOpen O_X ∧ X_forbid ⊆ O_X ∧
      (∀ x ∉ Ω_room, Φ x = x) ∧
      (∀ x ∈ Z_prot, Φ x = x) ∧
      (∀ x ∈ O_X, Φ x = x) ∧
      Φ p_pt = q_pt ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ Ω_room ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      range C'.disc.core ∩ Φ_emb '' S.image = ((range C.disc.core ∩ Φ_emb '' S.image) \ {p_pt}) ∪ {q_pt} ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      (∀ u₀ ∈ ClosedD2, discCoreMap4D C.disc u₀ = p_pt →
        p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C'.disc) u₀ (S.sites.planeInclusion z₁) =
          p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C.disc) u₀ (S.sites.planeInclusion z₀)) := by
  classical
  intro p_pt q_pt
  by_cases hEqz : z₀ = z₁
  · subst hEqz
    refine ⟨SmoothDiffeo4D.refl M, C, univ, isOpen_univ, subset_univ _,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl,
      by change range C.disc.framing = id '' range C.disc.framing; simp, subset_union_left,
      by change range C.disc.core = id '' range C.disc.core; simp, fun _ => rfl,
      by ext y; simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]; constructor <;> intro h
         · by_cases hy : y = p_pt; exact Or.inr hy; exact Or.inl ⟨h, hy⟩
         · rcases h with ⟨h, _⟩ | rfl; exact h; exact hp_mem,
      hGen, rfl, EventuallyEq.rfl, fun _ _ _ => rfl⟩
  · let D_pl : Set ℂ := ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4))
    have hDpl_open : IsOpen D_pl := by
      have hr : IsOpen (S.sites.remainingPlane (closedDisk (3 / 4))) := by
        have heq : S.sites.remainingPlane (closedDisk (3 / 4)) =
            (⋃ p ∈ S.sites.sites, p.parametrize '' closedDisk (3 / 4))ᶜ := by
          ext z; simp only [HandleSites.remainingPlane, mem_compl_iff, mem_iUnion, exists_prop]
        rw [heq]
        exact (S.sites.finite.isCompact_biUnion fun p _ =>
          (isCompact_closedDisk (3 / 4 : ℝ)).image p.continuous_parametrize).isClosed.isOpen_compl
      exact isOpen_ball.inter hr
    let ψ_pl : ℂ → M := fun z => Φ_emb (S.parametrization (S.sites.planeInclusion z))
    have hψ_surf : ∀ z ∈ D_pl, S.sites.planeInclusion z ∈ S.sites.surface := fun z hz =>
      (S.sites.planeInclusion_mem_surface_iff (ft02c2_rem34_sub_chart S.sites hz.2)).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)
    have hψ_inj : InjOn ψ_pl D_pl := fun a ha b hb hEq => by
      have h1 := hΦ_inj (hImg_sub (mem_image_of_mem _ (hψ_surf a ha)))
        (hImg_sub (mem_image_of_mem _ (hψ_surf b hb))) hEq
      have h2 := S.embeddingOn_parametrization.injOn (hψ_surf a ha) (hψ_surf b hb) h1
      exact S.sites.diffeoOn_planeInclusion.injOn
        (ft02c2_rem34_sub_chart S.sites ha.2) (ft02c2_rem34_sub_chart S.sites hb.2) h2
    let Z_C : Set ℂ := D_pl ∩ ψ_pl ⁻¹' X_forbid
    have hZC_fin : Z_C.Finite :=
      Set.Finite.of_finite_image (hX_fin.subset (by rintro _ ⟨z, hz, rfl⟩; exact hz.2))
        (hψ_inj.mono inter_subset_left)
    obtain ⟨γ, hγ_cd, hγ_inj, hγ_imm, hγ0, hγ1, hγ_prop⟩ :=
      p1bStep3_fillTwist_planarArc_avoiding_sites_and_varBalls S.sites z_c r_q hrq_pos hB_sub hB_pw hEqz
        hz₀_ball hz₁_ball hz₀_rem hz₁_rem hz₀_nB hz₁_nB hZC_fin (fun h => hp_nX h.2) (fun h => hq_nX h.2)
    let U_pl_E : Set Euc2 := complexToEuc2CLE_A8.symm ⁻¹' D_pl
    have hUplE_open : IsOpen U_pl_E := hDpl_open.preimage complexToEuc2CLE_A8.symm.continuous
    let Γ : Set Euc2 := γ '' Icc (0 : ℝ) 1
    have hΓ_cpt : IsCompact Γ := isCompact_Icc.image hγ_cd.continuous
    have hΓ_U : Γ ⊆ U_pl_E := by
      rintro _ ⟨t, ht, rfl⟩; exact ⟨(hγ_prop t ht).1, (hγ_prop t ht).2.1⟩
    obtain ⟨ε_k, hεk_pos, hεk_sub⟩ := hΓ_cpt.exists_cthickening_subset_open hUplE_open hΓ_U
    let K_pl : Set Euc2 := cthickening ε_k Γ
    have hKpl_cpt : IsCompact K_pl :=
      isCompact_iff_isClosed_bounded.mpr ⟨isClosed_cthickening, hΓ_cpt.isBounded.cthickening⟩
    obtain ⟨W, inv, r_norm, hr_pos, hW_o, hFW_o, hF_cd, hinv_cd, hleft, hright, _, hF_zero, hBox⟩ :=
      p1bStep2_framedSurface_planeChart S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub hKpl_cpt
        (fun u hu => ft02c2_rem34_sub_chart S.sites (hεk_sub hu).2)
        (fun u hu => by
          have := mem_ball_zero_iff.mp (hεk_sub hu).1
          rw [complexToEuc2CLE_A8_symm_norm] at this; exact this.le)
    let U_dom : Set Euc2 := thickening ε_k Γ
    have hUdom_open : IsOpen U_dom := isOpen_thickening
    have hUdom_sub : U_dom ⊆ K_pl := thickening_subset_cthickening ε_k Γ
    have hF0_eq (u : Euc2) :
        p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0)) = ψ_pl (complexToEuc2CLE_A8.symm u) := by
      simp [p1bStep2_planeChartMap, ψ_pl, FramedSurface.parametrization,
        HandleSites.thickenedBase, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hp_eq : p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (γ 0, 0)) = p_pt := by
      rw [hF0_eq, hγ0, complexToEuc2CLE_A8.symm_apply_apply]
    have hq_eq : p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (γ 1, 0)) = q_pt := by
      rw [hF0_eq, hγ1, complexToEuc2CLE_A8.symm_apply_apply]
    obtain ⟨Φ, C', O_X, hOX_o, hX_OX, hΦ_out, hΦ_Z, hΦ_OX, hΦp, hFr_eq, hFr_sub, hCo_eq, hCo_pt, hHit,
        hdp, htr, hnt, hsi, hgerm, hsign⟩ :=
      p1bStep2_slide_cap_along_arc_in_flatChart orient C hr_pos hW_o hFW_o hF_cd hinv_cd hleft hright
        hγ_cd hγ_inj hγ_imm hUdom_open (self_subset_thickening hεk_pos Γ)
        (fun u hu w hw => hBox u (hUdom_sub hu) w hw)
        hΩ_open hO_open hO_bdy hO_Z hK_Z hX_fin (hp_eq.symm ▸ hOther_X)
        (fun u hu => by rw [hF0_eq]; exact mem_image_of_mem _ (mem_image_of_mem _ (hψ_surf _ (hεk_sub (hUdom_sub hu)))))
        (fun z hz hm => (hF_zero z hz hm).1)
        (fun t ht => hImg_Ω (by
          rw [hF0_eq]
          exact mem_image_of_mem _ (mem_image_of_mem _ (hψ_surf _ ⟨(hγ_prop t ht).1, (hγ_prop t ht).2.1⟩))))
        (fun t ht hcl => by
          rw [hF0_eq] at hcl
          have hgp := hγ_prop t ht
          refine disjoint_left.mp hZ_disj_pl hcl (mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ ?_)))
          refine ⟨⟨hgp.1, hgp.2.1⟩, fun hU => ?_⟩
          rcases mem_iUnion.mp hU with ⟨q, hq⟩
          exact hgp.2.2.1 q hq)
        (fun t ht hx => by
          rw [hF0_eq] at hx
          have hgp := hγ_prop t ht
          exact hgp.2.2.2 ⟨⟨hgp.1, hgp.2.1⟩, hx⟩)
        (hp_eq.symm ▸ hp_mem) hGen.dp_open hGen.transverse hGen.no_triple
    have hdp_fin' : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.core p.1 = C'.disc.core p.2}.Finite := by
      refine hGen.dp_fin.subset fun p ⟨hne, hEq⟩ => ⟨hne, ?_⟩
      have hpt (u : ClosedD2) : C'.disc.core u = Φ (C.disc.core u) := by
        rw [← discCoreMap4D_eq_core C'.disc u, hCo_pt u.1, discCoreMap4D_eq_core C.disc u]
      rw [hpt p.1, hpt p.2] at hEq; exact Φ.injective hEq
    refine ⟨Φ, C', O_X, hOX_o, hX_OX, hΦ_out, hΦ_Z, hΦ_OX,
      hp_eq ▸ hq_eq ▸ hΦp, hFr_eq, hFr_sub, hCo_eq, hCo_pt, hp_eq ▸ hq_eq ▸ hHit,
      ⟨hdp, htr, hnt, hdp_fin'⟩, hsi, hgerm, fun u₀ hu₀ hCu₀ => ?_⟩
    rw [p1bStep2_surfaceOrientedSign4D_plane orient S Φ_emb _ u₀ (ft02c2_rem34_sub_chart S.sites hz₁_rem),
      p1bStep2_surfaceOrientedSign4D_plane orient S Φ_emb _ u₀ (ft02c2_rem34_sub_chart S.sites hz₀_rem),
      ← hγ1, ← hγ0]
    exact hsign u₀ hu₀ (hCu₀.trans hp_eq.symm)

/-! ## Section 3 — Guard-Ball `regularInterior` Surface-Hit Clearing -/

set_option maxHeartbeats 1200000 in
/-- Upgrades `Close3A_04A1.close3A_slide_and_clear_surface_hits_reg` to allow `closure Z_prot`
to intersect `S` inside one planar guard ball `ball z_guard r_guard ⊆ ball 0 1 ∩
S.sites.remainingPlane (closedDisk 2)` disjoint from `DS.z_patch '' univ` and `hits_z`. -/
theorem p1bStep3_fillTwist_slide_and_clear_surface_hits_guardBall
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hImg_sub : S.image ⊆ W_amb)
    (hGen : P1BStep2GenericCap orient C)
    (hGood : P1BStep2GoodSurfaceHits orient C S Φ_emb)
    {z_guard : ℂ} {r_guard : ℝ} (hrg_pos : 0 < r_guard)
    (hBg_rem2 : closedBall z_guard r_guard ⊆ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2))
    (hBg_disj_C : Disjoint (Φ_emb '' (S.parametrization '' (S.sites.planeInclusion '' closedBall z_guard r_guard)))
      (range C.disc.core))
    {Ω_slide U_dual U_room Z_prot O_bdy K_keep K_dual_avoid : Set M}
    (hΩ_open : IsOpen Ω_slide) (hImg_Ω : Φ_emb '' S.image ⊆ Ω_slide)
    (hUroom_open : IsOpen U_room)
    (hC_open_U : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room)
    (hΩ_U : Ω_slide ⊆ U_room) (hUdual_U : U_dual ⊆ U_room)
    (hO_open : IsOpen O_bdy) (hO_bdy : range b.map ⊆ O_bdy)
    (hO_Z : O_bdy ⊆ Z_prot) (hK_Z : K_obs ⊆ Z_prot)
    (hZ_disj_reg : Disjoint (closure Z_prot)
      (Φ_emb '' (S.parametrization '' (S.sites.regularInterior \ S.sites.planeInclusion '' ball z_guard r_guard))))
    (hKkeep_cpt : IsCompact K_keep) (hKkeep_Z : K_keep ⊆ Z_prot)
    (hC_disj_Kkeep : Disjoint (range C.disc.core) K_keep)
    (hKkeep_dual : K_keep ∪ range b.map ⊆ K_dual_avoid)
    {N : ℕ} (hCard : hGood.1.toFinset.card ≤ N)
    (DS : P1BStep3SurfaceDualSpheres orient K_obs S Φ_emb U_dual K_dual_avoid N)
    (hDS_disj_Bg : ∀ x : ClosedD2, DS.z_patch x ∉ closedBall z_guard r_guard)
    (hC_disj_dual : ∀ q : Fin N, Disjoint (range C.disc.core)
      (range (DS.Δ0 q).disc.framing ∪ range (DS.M0 q).disc.framing ∪ DS.V_seam q)) :
    ∃ D_out : SmoothCap4D b,
      D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room ∧
      range D_out.disc.core ⊆ range C.disc.core ∪ Ω_slide ∪ U_dual ∧
      P1BStep2GenericCap orient D_out ∧
      discSelfInterSignSum orient D_out.disc = discSelfInterSignSum orient C.disc ∧
      ((D_out.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range D_out.disc.core) (Φ_emb '' S.image) ∧
      Disjoint (range D_out.disc.core) K_keep := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  by_cases hZero : hGood.1.toFinset.card = 0
  · refine ⟨C, hC_open_U, subset_union_left.trans subset_union_left, hGen, rfl, EventuallyEq.rfl, ?_, hC_disj_Kkeep⟩
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ huS
    exact absurd (Finset.card_eq_zero.mp hZero ▸ hGood.1.mem_toFinset.mpr huS) (Finset.notMem_empty u)
  -- Step A: Compact seams `K_V q ⊆ DS.V_seam q` and guard balls `closedBall (z_end q) r_z` disjoint from `closedBall z_guard r_guard`.
  have hKV_ex : ∀ q : Fin N, ∃ K_V : Set M, IsCompact K_V ∧ K_V ⊆ DS.V_seam q ∧
      range (DS.b_m q).map ⊆ interior K_V := by
    intro q
    have hpt : ∀ x ∈ range (DS.b_m q).map, ∃ Kx : Set M, IsCompact Kx ∧ x ∈ interior Kx ∧ Kx ⊆ DS.V_seam q := fun x hx =>
      exists_compact_subset (DS.V_seam_props q).1 ((DS.V_seam_props q).2.1 hx)
    choose Kx hKx_cpt hKx_int hKx_sub using hpt
    obtain ⟨F, hF_cov⟩ := (isCompact_range (DS.b_m q).isEmbedding.continuous).elim_finite_subcover
      (fun x : range (DS.b_m q).map => interior (Kx x.1 x.2)) (fun _ => isOpen_interior)
      (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hKx_int x hx⟩)
    refine ⟨⋃ x ∈ F, Kx x.1 x.2, F.isCompact_biUnion fun x _ => hKx_cpt x.1 x.2,
      iUnion₂_subset fun x _ => hKx_sub x.1 x.2, fun y hy => ?_⟩
    obtain ⟨x, hxF, hyx⟩ := mem_iUnion₂.mp (hF_cov hy)
    exact interior_mono (subset_biUnion_of_mem hxF) hyx
  choose K_V hKV_cpt hKV_sub hBm_intKV using hKV_ex
  let z_end : Fin N → ℂ := fun q => DS.z_patch ⟨DS.x_end q, ball_subset_closedBall (DS.x_end_open q)⟩
  have hzend_inj : Injective z_end := fun q₁ q₂ hEq => DS.x_end_inj (congrArg Subtype.val (DS.z_inj hEq))
  have hzend_in_rem2 : ∀ q : Fin N, z_end q ∈ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2) :=
    fun q => (DS.z_props _).1
  have hOpenD2_inf : (OpenD2 : Set Euc2).Infinite := by
    have hsub : (fun t : ℝ => WithLp.toLp 2 ![t, (0 : ℝ)]) '' Ioo (0 : ℝ) 1 ⊆ OpenD2 := by
      rintro _ ⟨t, ht, rfl⟩
      rw [mem_ball_zero_iff, EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq ht.1.le]
      exact ht.2
    exact ((Ioo_infinite zero_lt_one).image fun t₁ _ t₂ _ h => by
      simpa using congrArg (fun u : Euc2 => u 0) h).mono hsub
  obtain ⟨x_safe, hxsafe_open, hxsafe_nend⟩ := hOpenD2_inf.exists_notMem_finite (Set.finite_range DS.x_end)
  let z_safe : ℂ := DS.z_patch ⟨x_safe, ball_subset_closedBall hxsafe_open⟩
  have hzsafe_nend : ∀ q : Fin N, z_end q ≠ z_safe := fun q hEq =>
    hxsafe_nend ⟨q, congrArg Subtype.val (DS.z_inj hEq)⟩
  let hits_z : Set ℂ := {z ∈ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4)) |
      Φ_emb (S.parametrization (S.sites.planeInclusion z)) ∈ range C.disc.core}
  have hhitsz_fin : hits_z.Finite := by
    have hψ_inj : InjOn (fun z => Φ_emb (S.parametrization (S.sites.planeInclusion z)))
        (ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4))) := fun a ha b hb hEq => by
      have has := (S.sites.planeInclusion_mem_surface_iff (ft02c2_rem34_sub_chart S.sites ha.2)).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp ha.1).le)
      have hbs := (S.sites.planeInclusion_mem_surface_iff (ft02c2_rem34_sub_chart S.sites hb.2)).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hb.1).le)
      exact S.sites.diffeoOn_planeInclusion.injOn (ft02c2_rem34_sub_chart S.sites ha.2)
        (ft02c2_rem34_sub_chart S.sites hb.2)
        (S.embeddingOn_parametrization.injOn has hbs (hΦ_inj (hImg_sub (mem_image_of_mem _ has))
          (hImg_sub (mem_image_of_mem _ hbs)) hEq))
    refine Set.Finite.of_finite_image ((hGood.1.image C.disc.core).subset ?_) (hψ_inj.mono fun _ h => h.1)
    rintro _ ⟨z, ⟨hz1, ⟨u, hu⟩⟩, rfl⟩
    have has := (S.sites.planeInclusion_mem_surface_iff (ft02c2_rem34_sub_chart S.sites hz1.2)).mpr
      (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz1.1).le)
    have huS : C.disc.core u ∈ Φ_emb '' S.image := hu.symm ▸ mem_image_of_mem _ (mem_image_of_mem _ has)
    exact ⟨u, huS, hu⟩
  have hzend_nhit : ∀ q : Fin N, z_end q ∉ hits_z := fun q hmem => by
    let p0 : StandardHandle := (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    let xC : ClosedD2 := ⟨DS.x_end q, ball_subset_closedBall (DS.x_end_open q)⟩
    have hEq : Φ_emb (S.parametrization (S.sites.planeInclusion (z_end q))) = (DS.M0 q).disc.framing p0 := by
      rw [← (DS.z_props xC).2, ← discCoreMap4D_eq_core DS.F_patch xC, ← DS.M_hit_eq q]
      exact discCoreMap4D_eq_core (DS.M0 q).disc p0.1
    exact disjoint_left.mp (hC_disj_dual q) hmem.2 (Or.inl (Or.inr (hEq ▸ mem_range_self p0)))
  have hrz_ex : ∃ r_z : ℝ, 0 < r_z ∧
      (∀ q : Fin N, closedBall (z_end q) r_z ⊆ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2)) ∧
      (Pairwise fun q₁ q₂ : Fin N => Disjoint (closedBall (z_end q₁) r_z) (closedBall (z_end q₂) r_z)) ∧
      (∀ q : Fin N, Disjoint (closedBall (z_end q) r_z) (closedBall z_guard r_guard)) ∧
      (∀ q : Fin N, Disjoint (closedBall (z_end q) r_z) hits_z) ∧
      (∀ q : Fin N, z_safe ∉ closedBall (z_end q) r_z) := by
    have hopen_r2 : IsOpen (ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2)) :=
      isOpen_ball.inter (ft02c2_isOpen_rem2 S.sites)
    have hper : ∀ q : Fin N, ∃ rq : ℝ, 0 < rq ∧
        closedBall (z_end q) rq ⊆ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2) ∧
        Disjoint (closedBall (z_end q) rq) (closedBall z_guard r_guard) ∧
        Disjoint (closedBall (z_end q) rq) hits_z ∧
        z_safe ∉ closedBall (z_end q) rq ∧
        ∀ q' : Fin N, q' ≠ q → 2 * rq < dist (z_end q) (z_end q') := by
      intro q
      let K_forb : Set ℂ := hits_z ∪ {z_safe} ∪ closedBall z_guard r_guard ∪
        (fun q' : {q' : Fin N // q' ≠ q} => z_end q'.1) '' univ
      have hKf_cl : IsClosed K_forb := (((hhitsz_fin.union (finite_singleton _)).isClosed.union isClosed_closedBall).union
        ((Set.finite_univ.image _).isClosed))
      have hq_in : z_end q ∈ (ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2)) ∩ K_forbᶜ := by
        refine ⟨hzend_in_rem2 q, ?_⟩
        rintro (((hh | hs) | hbg) | ⟨⟨q', hne⟩, -, hEq⟩)
        · exact hzend_nhit q hh
        · exact hzsafe_nend q hs
        · exact hDS_disj_Bg ⟨DS.x_end q, ball_subset_closedBall (DS.x_end_open q)⟩ hbg
        · exact hne (hzend_inj hEq)
      obtain ⟨ε_q, hεq_pos, hBε⟩ := Metric.isOpen_iff.mp (hopen_r2.inter hKf_cl.isOpen_compl) (z_end q) hq_in
      refine ⟨ε_q / 4, by positivity,
        (closedBall_subset_ball (by linarith)).trans (hBε.trans inter_subset_left),
        disjoint_left.mpr fun z hz hbg => ((hBε (closedBall_subset_ball (by linarith) hz)).2 (Or.inl (Or.inr hbg))),
        disjoint_left.mpr fun z hz hhit => ((hBε (closedBall_subset_ball (by linarith) hz)).2 (Or.inl (Or.inl (Or.inl hhit)))),
        fun hs => (hBε (closedBall_subset_ball (by linarith) hs)).2 (Or.inl (Or.inl (Or.inr rfl))),
        fun q' hne => ?_⟩
      by_contra hle; push Not at hle
      have hmem : z_end q' ∈ ball (z_end q) ε_q := by rw [mem_ball, dist_comm]; linarith
      exact (hBε hmem).2 (Or.inr ⟨⟨q', hne⟩, trivial, rfl⟩)
    choose rq hrq_pos hrq_r2 hrq_bg hrq_hit hrq_safe hrq_sep using hper
    let rads : Finset ℝ := insert 1 (Finset.univ.image rq)
    let r_z : ℝ := rads.min' (Finset.insert_nonempty _ _)
    have hrz_pos : 0 < r_z := by
      rw [Finset.lt_min'_iff]; intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact zero_lt_one
      · rcases Finset.mem_image.mp hr' with ⟨q, _, rfl⟩; exact hrq_pos q
    have hrz_le (q : Fin N) : r_z ≤ rq q :=
      Finset.min'_le rads _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩))
    refine ⟨r_z, hrz_pos, fun q => (closedBall_subset_closedBall (hrz_le q)).trans (hrq_r2 q),
      fun q₁ q₂ hne => disjoint_left.mpr fun z hz1 hz2 => ?_,
      fun q => (hrq_bg q).mono_left (closedBall_subset_closedBall (hrz_le q)),
      fun q => (hrq_hit q).mono_left (closedBall_subset_closedBall (hrz_le q)),
      fun q h => hrq_safe q (closedBall_subset_closedBall (hrz_le q) h)⟩
    have hd : dist (z_end q₁) (z_end q₂) ≤ 2 * r_z := by
      calc dist (z_end q₁) (z_end q₂) ≤ dist (z_end q₁) z + dist z (z_end q₂) := dist_triangle _ _ _
        _ = dist z (z_end q₁) + dist z (z_end q₂) := by rw [dist_comm (z_end q₁) z]
        _ ≤ r_z + r_z := add_le_add (mem_closedBall.mp hz1) (mem_closedBall.mp hz2)
        _ = 2 * r_z := by ring
    linarith [hrq_sep q₁ q₂ hne.symm, hrz_le q₁]
  obtain ⟨r_z, hrz_pos, hB_rem2, hB_pw, hB_disj_Bg, hB_disj_hits, hB_nsafe⟩ := hrz_ex
  have hB_rem34 (q : Fin N) : closedBall (z_end q) r_z ⊆ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4)) :=
    (hB_rem2 q).trans (inter_subset_inter_right _ (ft02c2_rem2_sub_rem34 S.sites))
  have hBg_rem34 : closedBall z_guard r_guard ⊆ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4)) :=
    hBg_rem2.trans (inter_subset_inter_right _ (ft02c2_rem2_sub_rem34 S.sites))
  -- Combine `z_guard` (index 0) and `z_end q` (index q.succ) into a `Fin (N + 1)` varying-radius family!
  let z_all : Fin (N + 1) → ℂ := Fin.cases z_guard z_end
  let r_all : Fin (N + 1) → ℝ := Fin.cases r_guard (fun _ => r_z)
  have hrall_pos : ∀ i : Fin (N + 1), 0 < r_all i := Fin.cases hrg_pos (fun _ => hrz_pos)
  have hBall_rem2 : ∀ i : Fin (N + 1), closedBall (z_all i) (r_all i) ⊆ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2) :=
    Fin.cases hBg_rem2 hB_rem2
  have hBall_rem34 : ∀ i : Fin (N + 1), closedBall (z_all i) (r_all i) ⊆ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4)) :=
    Fin.cases hBg_rem34 hB_rem34
  have hBall_pw : Pairwise fun i₁ i₂ : Fin (N + 1) =>
      Disjoint (closedBall (z_all i₁) (r_all i₁)) (closedBall (z_all i₂) (r_all i₂)) := by
    intro i₁ i₂
    refine Fin.cases ?_ (fun q₁ => ?_) i₁
    · refine Fin.cases (fun h => (h rfl).elim) (fun q₂ _ => (hB_disj_Bg q₂).symm) i₂
    · refine Fin.cases (fun _ => hB_disj_Bg q₁) (fun q₂ h => hB_pw (fun hq => h (congrArg Fin.succ hq))) i₂
  -- Step A.3: Thin each `DS.M0 q` into guard balls `ball (z_end q) r_z`.
  have hM1_ex : ∀ q : Fin N, ∃ M1 : SmoothCap4D (DS.b_m q),
      range M1.disc.framing ⊆ range (DS.M0 q).disc.framing ∧
      M1.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (DS.M0 q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ u : ClosedD2, M1.disc.core u = (DS.M0 q).disc.core u) ∧
      (∀ u : Euc2, discCoreMap4D M1.disc u = discCoreMap4D (DS.M0 q).disc u) ∧
      Injective M1.disc.framing ∧
      (∀ p : StandardHandle, 2 / 3 ≤ ‖(p.1 : Euc2)‖ →
        M1.disc.framing p ∈ (DS.M0 q).disc.framing '' {p' : StandardHandle | 2 / 3 ≤ ‖(p'.1 : Euc2)‖}) ∧
      range M1.disc.framing ∩ Φ_emb '' S.image ⊆
        Φ_emb '' (S.parametrization '' (S.sites.planeInclusion '' ball (z_end q) r_z)) := by
    intro q
    let U_b : Set ℂ := ball (z_end q) r_z
    have hUb_sub_src : U_b ⊆ S.sites.planeChartSource := fun z hz =>
      ft02c2_rem34_sub_chart S.sites (hB_rem34 q (ball_subset_closedBall hz)).2
    have hUb_open_surf : IsOpen (S.sites.planeInclusion '' U_b) :=
      (S.sites.diffeoOn_planeInclusion.mono hUb_sub_src).image isOpen_ball
    let K_Srem : Set M := Φ_emb '' (S.parametrization '' (S.sites.surface \ S.sites.planeInclusion '' U_b))
    have hKSrem_cpt : IsCompact K_Srem :=
      ((S.sites.isCompact_surface.diff hUb_open_surf).image_of_continuousOn
        (S.continuousOn_parametrization.mono sdiff_subset)).image_of_continuousOn
        (hΦ_cd.continuousOn.mono ((image_mono sdiff_subset).trans hImg_sub))
    let V_g : Set M := K_Sremᶜ
    have hCore_Vg : range (DS.M0 q).disc.core ⊆ V_g := by
      rintro _ ⟨w, rfl⟩ ⟨_, ⟨a, ⟨ha_s, ha_nu⟩, rfl⟩, hEq⟩
      have hw0 : (w : Euc2) = 0 := DS.M_core_S_only q w (hEq ▸ mem_image_of_mem _ (mem_image_of_mem _ ha_s))
      let xC : ClosedD2 := ⟨DS.x_end q, ball_subset_closedBall (DS.x_end_open q)⟩
      have hM0_pt : (DS.M0 q).disc.core w = Φ_emb (S.parametrization (S.sites.planeInclusion (z_end q))) := by
        rw [← discCoreMap4D_eq_core (DS.M0 q).disc w, hw0, DS.M_hit_eq q,
          discCoreMap4D_eq_core DS.F_patch xC, (DS.z_props xC).2]
      have hz_s : S.sites.planeInclusion (z_end q) ∈ S.sites.surface :=
        (S.sites.planeInclusion_mem_surface_iff (hUb_sub_src (mem_ball_self hrz_pos))).mpr
          (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hB_rem2 q (mem_closedBall_self hrz_pos.le)).1).le)
      have ha_eq := S.embeddingOn_parametrization.injOn ha_s hz_s
        (hΦ_inj (hImg_sub (mem_image_of_mem _ ha_s)) (hImg_sub (mem_image_of_mem _ hz_s)) (hEq.trans hM0_pt))
      exact ha_nu ⟨z_end q, mem_ball_self hrz_pos, ha_eq.symm⟩
    have hBdy_Vg : range (DS.b_m q).map ⊆ V_g := fun y hy hK =>
      disjoint_left.mp (DS.Δ_V_disj_S q) (Or.inr ((DS.V_seam_props q).2.1 hy))
        (by rcases hK with ⟨_, ⟨a, ⟨ha_s, _⟩, rfl⟩, rfl⟩; exact mem_image_of_mem _ (mem_image_of_mem _ ha_s))
    obtain ⟨M1, hM1_Vg, hM1_sub, hM1_open, hM1_core, hM1_cm, hM1_inj, hM1_col⟩ :=
      p1bStep3_thinNormal_into_open_of_core_and_bdy (DS.M0 q) hKSrem_cpt.isClosed.isOpen_compl hCore_Vg hBdy_Vg
    refine ⟨M1, hM1_sub, hM1_open, hM1_core, hM1_cm, hM1_inj (DS.M0_inj q), hM1_col, ?_⟩
    rintro y ⟨hyM, ⟨_, ⟨a, ha_s, rfl⟩, rfl⟩⟩
    by_contra hnot
    refine hM1_Vg hyM ⟨_, ⟨a, ⟨ha_s, fun ⟨z, hz, hzEq⟩ => hnot ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, by rw [hzEq]⟩⟩, rfl⟩, rfl⟩
  choose M1 hM1_sub hM1_open hM1_core hM1_cm hM1_inj hM1_col hM1_S_loc using hM1_ex
  let K_dual : Set M := ⋃ q : Fin N, (range (DS.Δ0 q).disc.framing ∪ range (M1 q).disc.framing ∪ K_V q)
  have hKdual_cpt : IsCompact K_dual :=
    isCompact_iUnion fun q => ((isCompact_range (DS.Δ0 q).disc.framing.continuous).union
      (isCompact_range (M1 q).disc.framing.continuous)).union (hKV_cpt q)
  have hC_disj_Kdual : Disjoint (range C.disc.core) K_dual :=
    disjoint_iUnion_right.mpr fun q => (hC_disj_dual q).mono_right
      (union_subset (union_subset (subset_union_left.trans subset_union_left)
        ((hM1_sub q).trans (subset_union_right.trans subset_union_left)))
        ((hKV_sub q).trans subset_union_right))
  have hKdual_S_loc : K_dual ∩ Φ_emb '' S.image ⊆
      ⋃ q : Fin N, Φ_emb '' (S.parametrization '' (S.sites.planeInclusion '' ball (z_end q) r_z)) := by
    rintro y ⟨hyD, hyS⟩
    obtain ⟨q, hq⟩ := mem_iUnion.mp hyD
    rcases hq with (hΔ | hM) | hV
    · exact (disjoint_left.mp (DS.Δ_V_disj_S q) (Or.inl hΔ) hyS).elim
    · exact mem_iUnion.mpr ⟨q, hM1_S_loc q ⟨hM, hyS⟩⟩
    · exact (disjoint_left.mp (DS.Δ_V_disj_S q) (Or.inr (hKV_sub q hV)) hyS).elim
  -- Step B: Enumerate `n ≤ N` hits and choose target points `x_t i ∈ OpenD2` avoiding `z_all`.
  let n : ℕ := hGood.1.toFinset.card
  have hn_le : n ≤ N := hCard
  let eHits : Fin n ≃ hGood.1.toFinset := (Fintype.equivFinOfCardEq (by simp [n])).symm
  let y_hit : Fin n → ClosedD2 := fun i => (eHits i).1
  have hyhit_inj : Injective y_hit := fun i₁ i₂ hEq => eHits.injective (Subtype.ext hEq)
  have hyhit_mem : ∀ i : Fin n, C.disc.core (y_hit i) ∈ Φ_emb '' S.image := fun i =>
    hGood.1.mem_toFinset.mp (eHits i).2
  have hxt_ex : ∃ x_t : Fin n → ClosedD2,
      Injective x_t ∧
      (∀ i : Fin n, (x_t i : Euc2) ∈ OpenD2) ∧
      (∀ i : Fin n, ∀ q : Fin (N + 1), DS.z_patch (x_t i) ∉ closedBall (z_all q) (r_all q)) ∧
      (∀ i : Fin n, DS.F_patch.core (x_t i) ∉ range C.disc.core) := by
    let B_cl : Set ℂ := ⋃ q : Fin (N + 1), closedBall (z_all q) (r_all q)
    have hBcl_cl : IsClosed B_cl := isClosed_iUnion_of_finite fun _ => isClosed_closedBall
    have hxs_in : (⟨x_safe, ball_subset_closedBall hxsafe_open⟩ : ClosedD2) ∈
        {u : ClosedD2 | (u : Euc2) ∈ OpenD2} ∩ DS.z_patch ⁻¹' B_clᶜ := by
      refine ⟨hxsafe_open, fun h => ?_⟩
      rcases mem_iUnion.mp h with ⟨q, hq⟩
      refine Fin.cases ?_ (fun q' hq' => hB_nsafe q' hq') q hq
      exact hDS_disj_Bg ⟨x_safe, ball_subset_closedBall hxsafe_open⟩
    have hO_xs : IsOpen ({u : ClosedD2 | (u : Euc2) ∈ OpenD2} ∩ DS.z_patch ⁻¹' B_clᶜ) :=
      (isOpen_ball.preimage continuous_subtype_val).inter (hBcl_cl.isOpen_compl.preimage DS.z_cont)
    obtain ⟨δ_s, hδs_pos, hBδs⟩ := Metric.isOpen_iff.mp hO_xs ⟨x_safe, ball_subset_closedBall hxsafe_open⟩ hxs_in
    let S_pts : Set ClosedD2 := {u : ClosedD2 | dist u.1 x_safe < δ_s}
    have hSpts_inf : S_pts.Infinite := by
      let r_l : ℝ := min (δ_s / 2) ((1 - ‖x_safe‖) / 2)
      have hrl_pos : 0 < r_l := lt_min (by positivity) (by have := mem_ball_zero_iff.mp hxsafe_open; linarith)
      let g_l : Ioo (0 : ℝ) r_l → ClosedD2 := fun t => ⟨x_safe + t.1 • WithLp.toLp 2 ![(1 : ℝ), 0],
        mem_closedBall_zero_iff.mpr (by
          have hn1 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc2)‖ = 1 := by
            rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
          calc ‖x_safe + t.1 • WithLp.toLp 2 ![(1 : ℝ), 0]‖
              ≤ ‖x_safe‖ + t.1 * 1 := by
                simpa [norm_smul, Real.norm_of_nonneg t.2.1.le, hn1] using norm_add_le x_safe (t.1 • WithLp.toLp 2 ![(1 : ℝ), 0])
            _ ≤ 1 := by have := min_le_right (δ_s / 2) ((1 - ‖x_safe‖) / 2); linarith [t.2.2, mem_ball_zero_iff.mp hxsafe_open])⟩
      have hgl_inj : Injective g_l := fun a b hEq => Subtype.ext (by
        have h1 := congrArg (fun u : ClosedD2 => (u.1 - x_safe) 0) hEq; simpa [g_l] using h1)
      have hgl_sub : range g_l ⊆ S_pts := by
        rintro _ ⟨t, rfl⟩
        change dist (x_safe + t.1 • WithLp.toLp 2 ![(1 : ℝ), 0]) x_safe < δ_s
        have hn1 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc2)‖ = 1 := by
          rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1.le, hn1, mul_one]
        exact t.2.2.trans_le ((min_le_left _ _).trans (by linarith))
      have _ : Infinite (Ioo (0 : ℝ) r_l) := (Ioo_infinite hrl_pos).to_subtype
      exact (Set.infinite_range_of_injective hgl_inj).mono hgl_sub
    let Bad_u : Set ClosedD2 := DS.F_patch.core ⁻¹' (range C.disc.core ∩ Φ_emb '' S.image)
    have hBad_fin : Bad_u.Finite := by
      have hFc_inj : Injective DS.F_patch.core := fun a b hEq => (Prod.mk.inj (DS.F_inj hEq)).1
      exact (hGood.1.image C.disc.core |>.subset (by
        rintro _ ⟨⟨u, rfl⟩, huS⟩; exact ⟨u, huS, rfl⟩)).preimage hFc_inj.injOn
    obtain ⟨T_fin, hT_sub, hT_card⟩ := (hSpts_inf.sdiff hBad_fin).exists_subset_card_eq n
    let eT : Fin n ≃ T_fin := (Fintype.equivFinOfCardEq (by simp [hT_card])).symm
    refine ⟨fun i => (eT i).1, fun i₁ i₂ hEq => eT.injective (Subtype.ext hEq), ?_, ?_, ?_⟩
    · intro i; exact (hBδs (hT_sub (eT i).2).1).1
    · intro i q hmem; exact (hBδs (hT_sub (eT i).2).1).2 (mem_iUnion.mpr ⟨q, hmem⟩)
    · intro i hCmem
      have hSmem : DS.F_patch.core (eT i).1 ∈ Φ_emb '' S.image := by
        rw [(DS.z_props _).2]; have hz := (DS.z_props (eT i).1).1
        exact mem_image_of_mem _ (mem_image_of_mem _
          ((S.sites.planeInclusion_mem_surface_iff (ft02c2_rem34_sub_chart S.sites (ft02c2_rem2_sub_rem34 S.sites hz.2))).mpr
            (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)))
      exact (hT_sub (eT i).2).2 ⟨hCmem, hSmem⟩
  obtain ⟨x_t, hxt_inj, hxt_open, hxt_nB, hxt_nC⟩ := hxt_ex
  -- Step C: `Z_sl := Z_prot ∪ K_dual` disjointness on plane minus `z_all` and on all torus handles!
  let Z_sl : Set M := Z_prot ∪ K_dual
  have hZsl_disj_pl : Disjoint (closure Z_sl)
      (Φ_emb '' (S.parametrization '' (S.sites.planeInclusion ''
        ((ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4))) \
          ⋃ q : Fin (N + 1), closedBall (z_all q) (r_all q))))) := by
    rw [closure_union, hKdual_cpt.isClosed.closure_eq, disjoint_union_left]
    refine ⟨hZ_disj_reg.mono_right (by
      rintro _ ⟨_, ⟨_, ⟨z, ⟨hz, hznB⟩, rfl⟩, rfl⟩, rfl⟩
      have hsrc := ft02c2_rem34_sub_chart S.sites hz.2
      refine mem_image_of_mem _ (mem_image_of_mem _ ⟨⟨(S.sites.planeInclusion_mem_interior_iff hsrc).mpr
        (mem_ball_zero_iff.mp hz.1), S.sites.planeInclusion_not_mem_axisCircles hsrc⟩, ?_⟩)
      rintro ⟨z', hz'b, hz'eq⟩
      have hz'src := ft02c2_rem34_sub_chart S.sites (hBg_rem34 (ball_subset_closedBall hz'b)).2
      have hzz' := S.sites.diffeoOn_planeInclusion.injOn hz'src hsrc hz'eq
      exact hznB (mem_iUnion.mpr ⟨0, hzz' ▸ ball_subset_closedBall hz'b⟩)), ?_⟩
    rw [disjoint_left]; rintro y hyD ⟨_, ⟨_, ⟨z, ⟨hz, hznB⟩, rfl⟩, rfl⟩, rfl⟩
    have hyS : Φ_emb (S.parametrization (S.sites.planeInclusion z)) ∈ Φ_emb '' S.image :=
      mem_image_of_mem _ (mem_image_of_mem _
        ((S.sites.planeInclusion_mem_surface_iff (ft02c2_rem34_sub_chart S.sites hz.2)).mpr
          (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)))
    obtain ⟨q, _, ⟨_, ⟨z', hz'B, rfl⟩, rfl⟩, hEq⟩ := mem_iUnion.mp (hKdual_S_loc ⟨hyD, hyS⟩)
    have hz'_s := (S.sites.planeInclusion_mem_surface_iff
      (ft02c2_rem34_sub_chart S.sites (hB_rem34 q (ball_subset_closedBall hz'B)).2)).mpr
      (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hB_rem2 q (ball_subset_closedBall hz'B)).1).le)
    have hz_s := (S.sites.planeInclusion_mem_surface_iff (ft02c2_rem34_sub_chart S.sites hz.2)).mpr
      (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)
    have hzz' := S.sites.diffeoOn_planeInclusion.injOn
      (ft02c2_rem34_sub_chart S.sites (hB_rem34 q (ball_subset_closedBall hz'B)).2)
      (ft02c2_rem34_sub_chart S.sites hz.2)
      (S.embeddingOn_parametrization.injOn hz'_s hz_s
        (hΦ_inj (hImg_sub (mem_image_of_mem _ hz'_s)) (hImg_sub (mem_image_of_mem _ hz_s)) hEq))
    exact hznB (mem_iUnion.mpr ⟨q.succ, hzz' ▸ ball_subset_closedBall hz'B⟩)
  have hZsl_disj_tor : ∀ p ∈ S.sites.sites, Disjoint (closure Z_sl)
      (Φ_emb '' (S.parametrization '' (S.sites.torusInclusion p ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))) := by
    intro p hp
    rw [closure_union, hKdual_cpt.isClosed.closure_eq, disjoint_union_left]
    have hD_src : ∀ w ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2),
        torusParam w ∈ torusChartSource := fun w hw ⟨a, ha, hEq⟩ => hw.2 ⟨a, ha, torusParam_eq_of_interior
      (openUnitSquare_subset (punctureDisk_mem_openUnitSquare ((closedDisk_mem.mp ha).trans (by norm_num)))) hw.1 hEq⟩
    refine ⟨hZ_disj_reg.mono_right (by
      rintro _ ⟨_, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      have hax : torusParam w ∉ axes := by
        have hav := torusParam_avoids_axes hw.1; rintro (h1 | h2) <;> [exact hav.1 h1; exact hav.2 h2]
      refine mem_image_of_mem _ (mem_image_of_mem _ ⟨(S.sites.torusInclusion_regularInterior hp (hD_src w hw)).mpr hax, ?_⟩)
      rintro ⟨z', hz'b, hz'eq⟩
      exact ft02c2_rem2_disj_torus S.sites (hBg_rem2 (ball_subset_closedBall hz'b)).2 hp hw hz'eq), ?_⟩
    rw [disjoint_left]; rintro y hyD ⟨_, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    have hyS : Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam w))) ∈ Φ_emb '' S.image :=
      mem_image_of_mem _ (mem_image_of_mem _ (S.sites.torusInclusion_mem_surface hp (hD_src w hw)))
    obtain ⟨q, _, ⟨_, ⟨z', hz'B, rfl⟩, rfl⟩, hEq⟩ := mem_iUnion.mp (hKdual_S_loc ⟨hyD, hyS⟩)
    have hz'_r2 := (hB_rem2 q (ball_subset_closedBall hz'B))
    have hz'_s := (S.sites.planeInclusion_mem_surface_iff
      (ft02c2_rem34_sub_chart S.sites (ft02c2_rem2_sub_rem34 S.sites hz'_r2.2))).mpr
      (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz'_r2.1).le)
    have hwt_s := S.sites.torusInclusion_mem_surface hp (hD_src w hw)
    have h2 := S.embeddingOn_parametrization.injOn hz'_s hwt_s
      (hΦ_inj (hImg_sub (mem_image_of_mem _ hz'_s)) (hImg_sub (mem_image_of_mem _ hwt_s)) hEq)
    exact ft02c2_rem2_disj_torus S.sites hz'_r2.2 hp hw h2
  -- Step D: Slide all `n` hits onto `x_t i` on `DS.F_patch`.
  have hSlideLoop : ∀ k : ℕ, k ≤ n →
      ∃ (Φ_k : SmoothDiffeo4D M) (C_k : SmoothCap4D b),
        (∀ x ∉ Ω_slide, Φ_k x = x) ∧
        (∀ x ∈ Z_sl, Φ_k x = x) ∧
        range C_k.disc.framing = Φ_k '' range C.disc.framing ∧
        range C_k.disc.framing ⊆ range C.disc.framing ∪ Ω_slide ∧
        range C_k.disc.core = Φ_k '' range C.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C_k.disc u = Φ_k (discCoreMap4D C.disc u)) ∧
        P1BStep2GenericCap orient C_k ∧
        discSelfInterSignSum orient C_k.disc = discSelfInterSignSum orient C.disc ∧
        ((C_k.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        P1BStep2GoodSurfaceHits orient C_k S Φ_emb ∧
        {u : ClosedD2 | C_k.disc.core u ∈ Φ_emb '' S.image} = {u : ClosedD2 | C.disc.core u ∈ Φ_emb '' S.image} ∧
        (∀ i : Fin n, i.1 < k → C_k.disc.core (y_hit i) = DS.F_patch.core (x_t i)) ∧
        (∀ i : Fin n, k ≤ i.1 → C_k.disc.core (y_hit i) = C.disc.core (y_hit i)) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨SmoothDiffeo4D.refl M, C, fun _ _ => rfl, fun _ _ => rfl,
        by change range C.disc.framing = id '' range C.disc.framing; simp, subset_union_left,
        by change range C.disc.core = id '' range C.disc.core; simp, fun _ => rfl,
        hGen, rfl, EventuallyEq.rfl, hGood, rfl, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩
    | succ k ih =>
      intro hkle
      obtain ⟨Φ_k, C_k, hΦk_out, hΦk_Z, hFrk, hFrk_s, hCok, hCok_pt, hGenk, hsik, hgk, hGoodk, hSetk,
          hDonek, hRemk⟩ := ih (Nat.le_of_succ_le hkle)
      let idx : Fin n := ⟨k, hkle⟩
      have hC_idx_S : C_k.disc.core (y_hit idx) ∈ Φ_emb '' S.image := by
        rw [hRemk idx le_rfl]; exact hyhit_mem idx
      obtain ⟨hy_open, hy_uniq, x₀, hx₀_reg, hx₀_eq, hx₀_sign⟩ := hGoodk.2 (y_hit idx) hC_idx_S
      let q_tgt : M := DS.F_patch.core (x_t idx)
      let z_tgt : ℂ := DS.z_patch (x_t idx)
      have hqtgt_eq : q_tgt = Φ_emb (S.parametrization (S.sites.planeInclusion z_tgt)) := (DS.z_props (x_t idx)).2
      let X_forb : Set M := (range C_k.disc.core ∩ Φ_emb '' S.image) \ {C_k.disc.core (y_hit idx)}
      have hXf_fin : X_forb.Finite := (hGoodk.1.image C_k.disc.core |>.subset (by
        rintro _ ⟨⟨u, rfl⟩, huS⟩; exact ⟨u, huS, rfl⟩)).subset sdiff_subset
      have hp_nX : Φ_emb (S.parametrization x₀) ∉ X_forb := fun h => h.2 hx₀_eq
      have hq_nX : q_tgt ∉ X_forb := by
        rintro ⟨⟨⟨u, huEq⟩, huS⟩, _⟩
        have hu_mem : u ∈ hGood.1.toFinset := by
          rw [hGood.1.mem_toFinset]
          have h1 : u ∈ {v : ClosedD2 | C_k.disc.core v ∈ Φ_emb '' S.image} := by
            change C_k.disc.core u ∈ Φ_emb '' S.image; rw [huEq]; exact huS
          rwa [hSetk] at h1
        let j : Fin n := eHits.symm ⟨u, hu_mem⟩
        have hj_u : y_hit j = u := congrArg Subtype.val (eHits.apply_symm_apply ⟨u, hu_mem⟩)
        have hqt_u : C_k.disc.core (y_hit j) = q_tgt := hj_u ▸ huEq
        by_cases hjk : j.1 < k
        · rw [hDonek j hjk] at hqt_u
          have hxj : x_t j = x_t idx := (Prod.mk.inj (DS.F_inj hqt_u)).1
          exact (Nat.ne_of_lt hjk) (congrArg Fin.val (hxt_inj hxj))
        · rw [hRemk j (not_lt.mp hjk)] at hqt_u
          exact hxt_nC idx ⟨y_hit j, hqt_u⟩
      have hStep : ∃ (Φ_s : SmoothDiffeo4D M) (C_s : SmoothCap4D b) (O_X : Set M),
          IsOpen O_X ∧ X_forb ⊆ O_X ∧
          (∀ x ∉ Ω_slide, Φ_s x = x) ∧ (∀ x ∈ Z_sl, Φ_s x = x) ∧ (∀ x ∈ O_X, Φ_s x = x) ∧
          Φ_s (Φ_emb (S.parametrization x₀)) = q_tgt ∧
          range C_s.disc.framing = Φ_s '' range C_k.disc.framing ∧
          range C_s.disc.framing ⊆ range C_k.disc.framing ∪ Ω_slide ∧
          range C_s.disc.core = Φ_s '' range C_k.disc.core ∧
          (∀ u : Euc2, discCoreMap4D C_s.disc u = Φ_s (discCoreMap4D C_k.disc u)) ∧
          range C_s.disc.core ∩ Φ_emb '' S.image = ((range C_k.disc.core ∩ Φ_emb '' S.image) \ {Φ_emb (S.parametrization x₀)}) ∪ {q_tgt} ∧
          P1BStep2GenericCap orient C_s ∧
          discSelfInterSignSum orient C_s.disc = discSelfInterSignSum orient C_k.disc ∧
          ((C_s.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
            (C_k.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
          (∀ u₀ ∈ ClosedD2, discCoreMap4D C_k.disc u₀ = Φ_emb (S.parametrization x₀) →
            p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C_s.disc) u₀ (S.sites.planeInclusion z_tgt) =
              p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C_k.disc) u₀ x₀) := by
        by_cases hpl : ∃ z₀ ∈ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4)),
            S.sites.planeInclusion z₀ = x₀
        · obtain ⟨z₀, ⟨hz₀_b, hz₀_r⟩, rfl⟩ := hpl
          have hz₀_nB : ∀ q : Fin (N + 1), z₀ ∉ closedBall (z_all q) (r_all q) := fun q => by
            have h1 : Φ_emb (S.parametrization (S.sites.planeInclusion z₀)) = C.disc.core (y_hit idx) :=
              hx₀_eq.trans (hRemk idx le_rfl)
            refine Fin.cases ?_ (fun q' hm => ?_) q
            · intro hm
              exact disjoint_left.mp hBg_disj_C ⟨_, ⟨_, ⟨z₀, hm, rfl⟩, rfl⟩, rfl⟩ ⟨y_hit idx, h1.symm⟩
            · exact disjoint_left.mp (hB_disj_hits q') hm ⟨⟨hz₀_b, hz₀_r⟩, ⟨y_hit idx, h1.symm⟩⟩
          obtain ⟨Φ_s, C_s, O_X, hOX_o, hX_OX, hΦs_out, hΦs_Z, hΦs_OX, hΦsp, hFrs, hFrs_s, hCos, hCos_pt,
              hHits, hGens, hsis, hgs, hsgns⟩ :=
            p1bStep3_fillTwist_slide_plane_avoiding_varBalls orient C_k S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub
              z_all r_all hrall_pos hBall_rem34 hBall_pw hz₀_b (DS.z_props (x_t idx)).1.1 hz₀_r
              (ft02c2_rem2_sub_rem34 S.sites (DS.z_props (x_t idx)).1.2) hz₀_nB (hxt_nB idx)
              hΩ_open hImg_Ω hO_open hO_bdy (hO_Z.trans subset_union_left) (hK_Z.trans subset_union_left)
              hXf_fin hZsl_disj_pl (hx₀_eq ▸ ⟨mem_range_self _, hC_idx_S⟩)
              (hx₀_eq ▸ Subset.rfl) hp_nX (hqtgt_eq ▸ hq_nX) hGenk
          exact ⟨Φ_s, C_s, O_X, hOX_o, hX_OX, hΦs_out, hΦs_Z, hΦs_OX, hqtgt_eq.symm ▸ hΦsp,
            hFrs, hFrs_s, hCos, hCos_pt, hqtgt_eq.symm ▸ hHits, hGens, hsis, hgs, hsgns⟩
        · have htor : ∃ p ∈ S.sites.sites, ∃ w₀ ∈ openUnitSquare \ punctureDisk.openDisk,
              S.sites.torusInclusion p (torusParam w₀) = x₀ := by
            rcases S.sites.mem_surface_iff.mp hx₀_reg.1.1 with ⟨z, hz, rfl⟩ | ⟨p, hp, t, ht, rfl⟩
            · exfalso
              have hz_lt : ‖z‖ < 1 := (S.sites.planeInclusion_mem_interior_iff (S.sites.puncturedDisk_subset_chart hz)).mp hx₀_reg.1
              have hz_rem : z ∈ S.sites.remainingPlane (closedDisk (3 / 4)) := by
                rw [S.sites.remainingPlane_iff]; intro q hq hm
                linarith [S.sites.mem_puncturedPlane_iff.mp hz.2 q hq, closedDisk_mem.mp hm]
              exact hpl ⟨z, ⟨mem_ball_zero_iff.mpr hz_lt, hz_rem⟩, rfl⟩
            · have ht_nax : t ∉ axes :=
                (S.sites.torusInclusion_axisCircles hp (puncturedTorus_subset_chart ht)).not.mp hx₀_reg.2
              have ht_mem : t ∈ torusParam '' (openUnitSquare \ punctureDisk.openDisk) := by
                rw [puncturedTorus_openUnitSquare]; exact ⟨ht, ht_nax⟩
              obtain ⟨w₀, hw₀, rfl⟩ := ht_mem
              exact ⟨p, hp, w₀, hw₀, rfl⟩
          obtain ⟨p, hp, w₀, hw₀, rfl⟩ := htor
          have hOpenSq_conv : Convex ℝ openUnitSquare := by
            intro x hx y hy a b ha hb hab
            simp only [openUnitSquare, mem_ofPred_eq, mem_Ioo, Complex.add_re, Complex.add_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, add_zero] at hx hy ⊢
            refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
            · nlinarith [min_le_left x.re y.re, min_le_right x.re y.re, lt_min hx.1.1 hy.1.1]
            · nlinarith [le_max_left x.re y.re, le_max_right x.re y.re, max_lt hx.1.2 hy.1.2]
            · nlinarith [min_le_left x.im y.im, min_le_right x.im y.im, lt_min hx.2.1 hy.2.1]
            · nlinarith [le_max_left x.im y.im, le_max_right x.im y.im, max_lt hx.2.2 hy.2.2]
          have hSeam_sq : punctureDisk.parametrize '' unitCircleSet ⊆ openUnitSquare := by
            rintro _ ⟨θ, hθ, rfl⟩
            exact punctureDisk_mem_openUnitSquare ((mem_unitCircleSet.mp hθ).le.trans (by norm_num))
          have hpq_ne : Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam w₀))) ≠ q_tgt := fun hEq => by
            have h1 := hΦ_inj (hImg_sub (mem_image_of_mem _ hx₀_reg.1.1))
              (hImg_sub (mem_image_of_mem _ ((S.sites.planeInclusion_mem_surface_iff
                (ft02c2_rem34_sub_chart S.sites (ft02c2_rem2_sub_rem34 S.sites (DS.z_props (x_t idx)).1.2))).mpr
                (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (DS.z_props (x_t idx)).1.1).le))))
              (hEq.trans hqtgt_eq)
            have h2 := S.embeddingOn_parametrization.injOn hx₀_reg.1.1
              ((S.sites.planeInclusion_mem_surface_iff
                (ft02c2_rem34_sub_chart S.sites (ft02c2_rem2_sub_rem34 S.sites (DS.z_props (x_t idx)).1.2))).mpr
                (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (DS.z_props (x_t idx)).1.1).le)) h1
            have hw₀_nh : w₀ ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2) :=
              ⟨hw₀.1, fun ⟨a, ha, haEq⟩ => hw₀.2 ⟨a, mem_ball_zero_iff.mpr (by linarith [closedDisk_mem.mp ha]), haEq⟩⟩
            exact ft02c2_rem2_disj_torus S.sites (DS.z_props (x_t idx)).1.2 hp hw₀_nh h2.symm
          obtain ⟨θ₀, Φ₁, C₁, O_X1, hθ₀_unit, hmid_nX1, hOX1_o, hX1_OX1, hΦ₁_out, hΦ₁_Z, hΦ₁_OX1, hΦ₁p,
              hFr₁, hFr₁_s, hCo₁, hCo₁_pt, hHit₁, hdp₁, htr₁, hnt₁, hsi₁, hgerm₁, hsign₁⟩ :=
            p1bStep2_slide_torus_to_seam orient C_k S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub hp
              ((isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im))
              hOpenSq_conv Subset.rfl hSeam_sq hw₀.1 hw₀.2
              hΩ_open hImg_Ω hO_open hO_bdy (hO_Z.trans subset_union_left) (hK_Z.trans subset_union_left)
              (hXf_fin.union (finite_singleton q_tgt)) (hZsl_disj_tor p hp)
              (hx₀_eq ▸ ⟨mem_range_self _, hC_idx_S⟩) (hx₀_eq ▸ subset_union_left)
              (fun h => h.elim hp_nX hpq_ne) hGenk.dp_open hGenk.transverse hGenk.no_triple
          have hdp_fin₁ : {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ C₁.disc.core q.1 = C₁.disc.core q.2}.Finite := by
            refine hGenk.dp_fin.subset fun q ⟨hne, hEq⟩ => ⟨hne, ?_⟩
            have hpt (u : ClosedD2) : C₁.disc.core u = Φ₁ (C_k.disc.core u) := by
              rw [← discCoreMap4D_eq_core C₁.disc u, hCo₁_pt u.1, discCoreMap4D_eq_core C_k.disc u]
            rw [hpt q.1, hpt q.2] at hEq; exact Φ₁.injective hEq
          let z_mid : ℂ := p.parametrize θ₀
          have hzmid_b : z_mid ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr
            (S.sites.norm_parametrize_lt_one hp (openSeamAnnulus_closedSeamAnnulus (unitCircle_subset_openSeamAnnulus hθ₀_unit)))
          have hzmid_r : z_mid ∈ S.sites.remainingPlane (closedDisk (3 / 4)) := by
            have hpd := S.sites.circle_mem_puncturedDisk hp hθ₀_unit
            rw [S.sites.remainingPlane_iff]; intro q hq hm
            linarith [S.sites.mem_puncturedPlane_iff.mp hpd.2 q hq, closedDisk_mem.mp hm]
          have hzmid_nB : ∀ q : Fin (N + 1), z_mid ∉ closedBall (z_all q) (r_all q) := fun q hm => by
            have hr2 := (hBall_rem2 q hm).2
            exact S.sites.remainingPlane_iff.mp hr2 p hp (by
              rw [ScaledDisk.op_parametrize]; exact closedDisk_mem.mpr (by rw [mem_unitCircleSet.mp hθ₀_unit]; norm_num))
          let mid_pt : M := Φ_emb (S.parametrization (S.sites.planeInclusion z_mid))
          have hOther₁ : (range C₁.disc.core ∩ Φ_emb '' S.image) \ {mid_pt} ⊆ X_forb := by
            rw [hHit₁]; rintro y ⟨(hy | rfl), hne⟩
            · change y ∈ (range C_k.disc.core ∩ Φ_emb '' S.image) \ {C_k.disc.core (y_hit idx)}
              rw [← hx₀_eq]; exact hy
            · exact (hne rfl).elim
          obtain ⟨Φ₂, C₂, O_X2, hOX2_o, hX_OX2, hΦ₂_out, hΦ₂_Z, hΦ₂_OX2, hΦ₂p, hFr₂, hFr₂_s, hCo₂, hCo₂_pt,
              hHit₂, hGen₂, hsi₂, hgerm₂, hsign₂⟩ :=
            p1bStep3_fillTwist_slide_plane_avoiding_varBalls orient C₁ S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub
              z_all r_all hrall_pos hBall_rem34 hBall_pw hzmid_b (DS.z_props (x_t idx)).1.1 hzmid_r
              (ft02c2_rem2_sub_rem34 S.sites (DS.z_props (x_t idx)).1.2) hzmid_nB (hxt_nB idx)
              hΩ_open hImg_Ω hO_open hO_bdy (hO_Z.trans subset_union_left) (hK_Z.trans subset_union_left)
              hXf_fin hZsl_disj_pl (by rw [hHit₁]; exact Or.inr rfl) hOther₁
              (fun h => hmid_nX1 (Or.inl h)) (hqtgt_eq ▸ hq_nX) ⟨hdp₁, htr₁, hnt₁, hdp_fin₁⟩
          refine ⟨Φ₁.trans Φ₂, C₂, O_X1 ∩ O_X2, hOX1_o.inter hOX2_o,
            subset_inter (subset_union_left.trans hX1_OX1) hX_OX2,
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_out x hx, hΦ₂_out x hx],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_Z x hx, hΦ₂_Z x hx],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_OX1 x hx.1, hΦ₂_OX2 x hx.2],
            by change Φ₂ (Φ₁ _) = q_tgt; rw [hΦ₁p, hΦ₂p, hqtgt_eq],
            by rw [hFr₂, hFr₁, ← image_comp]; rfl,
            hFr₂_s.trans (union_subset hFr₁_s subset_union_right),
            by rw [hCo₂, hCo₁, ← image_comp]; rfl,
            fun u => by change discCoreMap4D C₂.disc u = Φ₂ (Φ₁ (discCoreMap4D C_k.disc u)); rw [hCo₂_pt u, hCo₁_pt u],
            ?_, hGen₂, hsi₂.trans hsi₁, hgerm₂.trans hgerm₁, fun u₀ hu₀ hCu₀ => ?_⟩
          · rw [hHit₂, hHit₁, ← hqtgt_eq]; ext y; simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
            constructor
            · rintro (⟨(⟨hy, hnp⟩ | rfl), hnm⟩ | rfl)
              · exact Or.inl ⟨hy, hnp⟩
              · exact (hnm rfl).elim
              · exact Or.inr rfl
            · rintro (⟨hy, hnp⟩ | rfl)
              · refine Or.inl ⟨Or.inl ⟨hy, hnp⟩, fun h => hmid_nX1 (Or.inl (by
                  change mid_pt ∈ (range C_k.disc.core ∩ Φ_emb '' S.image) \ {C_k.disc.core (y_hit idx)}
                  dsimp only [mid_pt]; rw [← hx₀_eq, ← h]; exact ⟨hy, hnp⟩))⟩
              · exact Or.inr rfl
          · have hC₁u₀ : discCoreMap4D C₁.disc u₀ = mid_pt := by rw [hCo₁_pt u₀, hCu₀, hΦ₁p]
            exact (hsign₂ u₀ hu₀ hC₁u₀).trans (hsign₁ u₀ hu₀ hCu₀)
      obtain ⟨Φ_s, C_s, O_X, hOX_o, hX_OX, hΦs_out, hΦs_Z, hΦs_OX, hΦsp, hFrs, hFrs_s, hCos, hCos_pt,
          hHits, hGens, hsis, hgs, hsgns⟩ := hStep
      have hCore_s (u : ClosedD2) : C_s.disc.core u = Φ_s (C_k.disc.core u) := by
        rw [← discCoreMap4D_eq_core C_s.disc u, hCos_pt u.1, discCoreMap4D_eq_core C_k.disc u]
      have hSet_s : {u : ClosedD2 | C_s.disc.core u ∈ Φ_emb '' S.image} =
          {u : ClosedD2 | C_k.disc.core u ∈ Φ_emb '' S.image} := by
        ext u; simp only [Set.mem_ofPred_eq]
        constructor
        · intro huS
          have hmem : C_s.disc.core u ∈ range C_s.disc.core ∩ Φ_emb '' S.image := ⟨mem_range_self u, huS⟩
          rw [hHits] at hmem
          rcases hmem with ⟨⟨hCk, hS⟩, hne⟩ | hEq
          · have hfix : Φ_s (C_s.disc.core u) = C_s.disc.core u :=
              hΦs_OX _ (hX_OX ⟨⟨hCk, hS⟩, hx₀_eq ▸ hne⟩)
            have hEq_u : C_k.disc.core u = C_s.disc.core u := Φ_s.injective ((hCore_s u).symm.trans hfix.symm)
            exact hEq_u.symm ▸ hS
          · have hEq_u : C_k.disc.core u = Φ_emb (S.parametrization x₀) :=
              Φ_s.injective ((hCore_s u).symm.trans (hEq.trans hΦsp.symm))
            exact hEq_u.symm ▸ (hx₀_eq ▸ hC_idx_S)
        · intro huS
          by_cases hu_eq : u = y_hit idx
          · subst hu_eq; rw [hCore_s, ← hx₀_eq, hΦsp, hqtgt_eq]
            have hz := (DS.z_props (x_t idx)).1
            exact mem_image_of_mem _ (mem_image_of_mem _
              ((S.sites.planeInclusion_mem_surface_iff (ft02c2_rem34_sub_chart S.sites (ft02c2_rem2_sub_rem34 S.sites hz.2))).mpr
                (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)))
          · have hne : C_k.disc.core u ≠ Φ_emb (S.parametrization x₀) :=
              fun h => hu_eq (hy_uniq u (h.trans hx₀_eq))
            have hfix := hΦs_OX _ (hX_OX ⟨⟨mem_range_self u, huS⟩, hx₀_eq ▸ hne⟩)
            rw [hCore_s, hfix]; exact huS
      have hGood_s : P1BStep2GoodSurfaceHits orient C_s S Φ_emb := by
        refine ⟨hSet_s.symm ▸ hGoodk.1, fun u huS => ?_⟩
        have huSk : C_k.disc.core u ∈ Φ_emb '' S.image := by
          change u ∈ {v : ClosedD2 | C_k.disc.core v ∈ Φ_emb '' S.image}; rw [← hSet_s]; exact huS
        obtain ⟨hu_open, hu_uniq, xu, hxu_reg, hxu_eq, hxu_sign⟩ := hGoodk.2 u huSk
        have hu_uniq_s : ∀ v : ClosedD2, C_s.disc.core v = C_s.disc.core u → v = u := fun v hv =>
          hu_uniq v (Φ_s.injective ((hCore_s v).symm.trans (hv.trans (hCore_s u))))
        by_cases hu_eq : u = y_hit idx
        · subst hu_eq
          have hz := (DS.z_props (x_t idx)).1
          have hz_src := ft02c2_rem34_sub_chart S.sites (ft02c2_rem2_sub_rem34 S.sites hz.2)
          have hz_reg : S.sites.planeInclusion z_tgt ∈ S.sites.regularInterior :=
            ⟨(S.sites.planeInclusion_mem_interior_iff hz_src).mpr (mem_ball_zero_iff.mp hz.1),
             S.sites.planeInclusion_not_mem_axisCircles hz_src⟩
          refine ⟨hu_open, hu_uniq_s, S.sites.planeInclusion z_tgt, hz_reg,
            hqtgt_eq.symm.trans (hΦsp.symm.trans (by rw [hx₀_eq, hCore_s])), ?_⟩
          have hs := hsgns (y_hit idx).1 (y_hit idx).2 (by rw [discCoreMap4D_eq_core C_k.disc, hx₀_eq])
          rw [hs]; exact hx₀_sign
        · have hne : C_k.disc.core u ≠ C_k.disc.core (y_hit idx) := fun h => hu_eq (hy_uniq u h)
          have hmemO : C_k.disc.core u ∈ O_X := hX_OX ⟨⟨mem_range_self u, huSk⟩, hne⟩
          have hfix : C_s.disc.core u = C_k.disc.core u := (hCore_s u).trans (hΦs_OX _ hmemO)
          have hev : discCoreMap4D C_s.disc =ᶠ[𝓝 u.1] discCoreMap4D C_k.disc := by
            have hcont : ContinuousAt (discCoreMap4D C_k.disc) u.1 :=
              (C_k.disc.contMDiff_extMap.continuous.comp
                (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))).continuousAt
            filter_upwards [hcont.eventually (hOX_o.mem_nhds (discCoreMap4D_eq_core C_k.disc u ▸ hmemO))] with v hv
            rw [hCos_pt v, hΦs_OX _ hv]
          refine ⟨hu_open, hu_uniq_s, xu, hxu_reg, hxu_eq.trans hfix.symm, ?_⟩
          rw [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient S Φ_emb _ hev]; exact hxu_sign
      refine ⟨Φ_k.trans Φ_s, C_s,
        fun x hx => by change Φ_s (Φ_k x) = x; rw [hΦk_out x hx, hΦs_out x hx],
        fun x hx => by change Φ_s (Φ_k x) = x; rw [hΦk_Z x hx, hΦs_Z x hx],
        by rw [hFrs, hFrk, ← image_comp]; rfl,
        hFrs_s.trans (union_subset hFrk_s subset_union_right),
        by rw [hCos, hCok, ← image_comp]; rfl,
        fun u => by change discCoreMap4D C_s.disc u = Φ_s (Φ_k (discCoreMap4D C.disc u)); rw [hCos_pt u, hCok_pt u],
        hGens, hsis.trans hsik, hgs.trans hgk, hGood_s, hSet_s.trans hSetk, ?_, ?_⟩
      · intro i hi
        by_cases hik : i.1 < k
        · have hne : C_k.disc.core (y_hit i) ≠ C_k.disc.core (y_hit idx) := fun h =>
            (Nat.ne_of_lt hik) (congrArg Fin.val (hyhit_inj (hy_uniq (y_hit i) h)))
          have hiS : C_k.disc.core (y_hit i) ∈ Φ_emb '' S.image := by
            change y_hit i ∈ {v : ClosedD2 | C_k.disc.core v ∈ Φ_emb '' S.image}; rw [hSetk]; exact hyhit_mem i
          rw [hCore_s, hΦs_OX _ (hX_OX ⟨⟨mem_range_self _, hiS⟩, hne⟩), hDonek i hik]
        · have hi_eq : i = idx := Fin.ext (show i.1 = k by omega)
          subst hi_eq; rw [hCore_s, ← hx₀_eq, hΦsp]
      · intro i hi
        have hne_i : i ≠ idx := fun h => by have hv := congrArg Fin.val h; dsimp [idx] at hv; omega
        have hne : C_k.disc.core (y_hit i) ≠ C_k.disc.core (y_hit idx) := fun h =>
          hne_i (hyhit_inj (hy_uniq (y_hit i) h))
        have hiS : C_k.disc.core (y_hit i) ∈ Φ_emb '' S.image := by
          change y_hit i ∈ {v : ClosedD2 | C_k.disc.core v ∈ Φ_emb '' S.image}; rw [hSetk]; exact hyhit_mem i
        rw [hCore_s, hΦs_OX _ (hX_OX ⟨⟨mem_range_self _, hiS⟩, hne⟩), hRemk i (Nat.le_of_succ_le hi)]
  obtain ⟨Φ_sl, C_sl, hΦsl_out, hΦsl_Z, hFrsl, _, hCosl, hCosl_pt, hGensl, hsisl, hgsl, hGoodsl,
      hSetsl, hDonesl, _⟩ := hSlideLoop n le_rfl
  have hCsl_open_U : C_sl.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases hΩ : C_sl.disc.framing p ∈ Ω_slide
    · exact hΩ_U hΩ
    · have hmem : C_sl.disc.framing p ∈ Φ_sl '' range C.disc.framing := hFrsl ▸ mem_range_self p
      obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hmem
      by_cases hqΩ : C.disc.framing q ∈ Ω_slide
      · have : Φ_sl (C.disc.framing q) ∈ Ω_slide := by
          by_contra hnot
          have h1 := Φ_sl.injective (hΦsl_out (Φ_sl (C.disc.framing q)) hnot)
          exact hnot (h1.symm ▸ hqΩ)
        exact (hΩ (hq ▸ this)).elim
      · have hfix' : C_sl.disc.framing p = C.disc.framing q := hq.symm.trans (hΦsl_out _ hqΩ)
        by_cases hqo : (q.1 : Euc2) ∈ OpenD2
        · rw [hfix']; exact hC_open_U ⟨q, hqo, rfl⟩
        · exfalso
          have hq1 : ‖(q.1 : Euc2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp fun h => hqo (mem_ball_zero_iff.mpr h))
          have hb : C.disc.framing q ∈ range b.map :=
            ⟨⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩, (C.disc.agrees_boundary ⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩).symm⟩
          exact disjoint_left.mp C_sl.open_disj_bdy ⟨p, hp, rfl⟩ (hfix'.symm ▸ hb)
  have hCsl_core_sub : range C_sl.disc.core ⊆ range C.disc.core ∪ Ω_slide := by
    rintro y ⟨u, rfl⟩
    have hpt : C_sl.disc.core u = Φ_sl (C.disc.core u) := by
      rw [← discCoreMap4D_eq_core C_sl.disc u, hCosl_pt u.1, discCoreMap4D_eq_core C.disc u]
    rw [hpt]
    by_cases hCu : C.disc.core u ∈ Ω_slide
    · right; by_contra hnot
      have h1 := Φ_sl.injective (hΦsl_out _ hnot)
      exact hnot (h1.symm ▸ hCu)
    · left; rw [hΦsl_out _ hCu]; exact mem_range_self u
  have hCsl_disj_Kkeep : Disjoint (range C_sl.disc.core) K_keep := by
    rw [hCosl, disjoint_left]; rintro _ ⟨y, hyC, rfl⟩ hyK
    have hfix := hΦsl_Z _ (Or.inl (hKkeep_Z hyK))
    exact disjoint_left.mp hC_disj_Kkeep hyC ((Φ_sl.injective hfix.symm) ▸ hyK)
  have hCsl_disj_Kdual : Disjoint (range C_sl.disc.core) K_dual := by
    rw [hCosl, disjoint_left]; rintro _ ⟨y, hyC, rfl⟩ hyD
    have hfix := hΦsl_Z _ (Or.inr hyD)
    exact disjoint_left.mp hC_disj_Kdual hyC ((Φ_sl.injective hfix.symm) ▸ hyD)
  have hCsl_hit_S : ∀ i : Fin n, C_sl.disc.core (y_hit i) ∈ Φ_emb '' S.image := fun i => by
    change y_hit i ∈ {u : ClosedD2 | C_sl.disc.core u ∈ Φ_emb '' S.image}; rw [hSetsl]; exact hyhit_mem i
  have hCsl_transv_F : ∀ i : Fin n,
      manifoldTransverseSign4D orient (discCoreMap4D C_sl.disc) (discCoreMap4D DS.F_patch)
        (y_hit i).1 (x_t i).1 ≠ 0 := by
    intro i
    obtain ⟨_, _, xi, hxi_reg, hxi_eq, hxi_sign⟩ := hGoodsl.2 (y_hit i) (hCsl_hit_S i)
    have hz := (DS.z_props (x_t i)).1
    have hz_src := ft02c2_rem34_sub_chart S.sites (ft02c2_rem2_sub_rem34 S.sites hz.2)
    have hz_s : S.sites.planeInclusion (DS.z_patch (x_t i)) ∈ S.sites.surface :=
      (S.sites.planeInclusion_mem_surface_iff hz_src).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)
    have hxi_eq_z : xi = S.sites.planeInclusion (DS.z_patch (x_t i)) :=
      S.embeddingOn_parametrization.injOn hxi_reg.1.1 hz_s
        (hΦ_inj (hImg_sub (mem_image_of_mem _ hxi_reg.1.1)) (hImg_sub (mem_image_of_mem _ hz_s))
          (hxi_eq.trans ((hDonesl i i.2).trans (DS.z_props (x_t i)).2)))
    rw [hxi_eq_z, p1bStep2_surfaceOrientedSign4D_plane orient S Φ_emb _ _ hz_src] at hxi_sign
    have hEq_pt : discCoreMap4D C_sl.disc (y_hit i).1 = discCoreMap4D DS.F_patch (x_t i).1 := by
      rw [discCoreMap4D_eq_core C_sl.disc, discCoreMap4D_eq_core DS.F_patch]; exact hDonesl i i.2
    exact DS.F_transv_of_plane (discCoreMap4D C_sl.disc) (y_hit i).1 (x_t i).1 (hxt_open i) hEq_pt hxi_sign
  obtain ⟨D_fin, hDf_U, hDf_sub, hDf_gen, hDf_si, hDf_germ, hDf_S, hDf_Kkeep⟩ :=
    ft02c2_elim_slid_hits_on_patch orient C_sl S hUroom_open hCsl_open_U hUdual_U hKkeep_cpt
      hCsl_disj_Kkeep hKkeep_dual hGensl hn_le DS K_V hKV_cpt hKV_sub hBm_intKV
      M1 hM1_sub hM1_open hM1_core hM1_cm hM1_inj hM1_col
      (fun q => hCsl_disj_Kdual.mono_right (subset_iUnion_of_subset q (union_subset
        (union_subset (by rintro _ ⟨u, rfl⟩; exact Or.inl (Or.inl (mem_range_self _)))
          (by rintro _ ⟨u, rfl⟩; exact Or.inl (Or.inr (mem_range_self _))))
        subset_union_right)))
      y_hit x_t hyhit_inj hxt_inj (fun i => (hGoodsl.2 (y_hit i) (hCsl_hit_S i)).1) hxt_open
      (fun i q hEq => hxt_nB i q.succ (by
        have h1 : x_t i = ⟨DS.x_end q, ball_subset_closedBall (DS.x_end_open q)⟩ := Subtype.ext hEq
        change DS.z_patch (x_t i) ∈ closedBall (z_end q) r_z
        rw [h1]; exact mem_closedBall_self hrz_pos.le))
      (fun i => hDonesl i i.2)
      (fun i => (hGoodsl.2 (y_hit i) (hCsl_hit_S i)).2.1)
      (fun u huS => by
        have hu_mem : u ∈ hGood.1.toFinset := by
          rw [hGood.1.mem_toFinset]
          change u ∈ {v : ClosedD2 | C.disc.core v ∈ Φ_emb '' S.image}; rw [← hSetsl]; exact huS
        exact ⟨eHits.symm ⟨u, hu_mem⟩, (congrArg Subtype.val (eHits.apply_symm_apply ⟨u, hu_mem⟩)).symm⟩)
      hCsl_transv_F
  exact ⟨D_fin, hDf_U, hDf_sub.trans (union_subset (hCsl_core_sub.trans subset_union_left) subset_union_right),
    hDf_gen, hDf_si.trans hsisl, hDf_germ.trans hgsl, hDf_S, hDf_Kkeep⟩

end GuardBallSlideClear

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_fillTwist_planarArc_avoiding_sites_and_varBalls
#print axioms Poincare4DModern.Core.p1bStep3_fillTwist_slide_plane_avoiding_varBalls
#print axioms Poincare4DModern.Core.p1bStep3_fillTwist_slide_and_clear_surface_hits_guardBall
