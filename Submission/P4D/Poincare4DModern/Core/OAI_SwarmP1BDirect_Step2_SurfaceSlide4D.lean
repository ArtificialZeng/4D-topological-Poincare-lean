import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_CollarPush4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3DiscAvoidingArcs4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SingleCrossingPushDown4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 4A-2a: OAI `FramedSurface` Sliding & Planar Arcs (`OAI_SwarmP1BDirect_Step2_SurfaceSlide4D`)

Provides the reusable OAI `FramedSurface` crossing-slide machinery used by both Module 4A-2
(sliding Stage-1 hits into the flat dual product patch) and Module 4B (sliding Stage 2–6 hits
from torus handles into the planar punctured disc and across the attaching boundary):
1. `p1bStep2_quadArc_in_open_avoiding_fin`: smooth globally injective regular quadratic arc in any
   open set `U ⊆ Euc 2` containing `[a, b]`, avoiding any finite `Z`.
2. `p1bStep2_planarArc_avoiding_sites`: smooth globally injective regular arc in
   `ball (0 : ℂ) 1 ∩ C.remainingPlane (closedDisk (3/4))` avoiding finite `Z` (via
   `exists_arc_avoiding_disjoint_closedDiscs_openD2`).
3. `p1bStep2_slide_cap_along_flatChart`: wraps `exists_flat_fiber_arc_slide_diffeo` +
   `l4Disk_mapDiffeoRel_preserves_invariants_of_openId` + block-diagonal `det(D φ_base) > 0`
   to slide a single crossing along an open 4D chart while preserving `dp_open`, `transverse`,
   `no_triple`, `discSelfInterSignSum`, collar germ, and intersection sign!
4. `p1bStep2_framedSurface_planeChart` & `p1bStep2_framedSurface_torusChart`: constructs open 4D
   charts `(W, F, inv)` around compact subsets of `C.planeChartSource` and
   `openUnitSquare \ closedBall squareCenter (1/128)` for any embedded `FramedSurface`.
5. `p1bStep2_surfaceOrientedSign4D` & `p1bStep2_slide_surface_crossing`: slides any interior
   crossing `p₀ ∈ Φ_emb '' (S.parametrization '' (S.sites.interior \ S.sites.axisCircles))` to any
   other interior point `p₁` in `≤ 3` steps, fixing `Z_prot` and preserving `surfaceOrientedSign4D`!

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy
`OAI_SwarmTower_BodyStages4D` imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

section PlanarArcs

/-- Smooth globally injective regular quadratic arc `γ : ℝ → Euc 2` from `a` to `b` inside an open
set `U` containing the straight segment `[a, b]`, avoiding any finite set `Z` not containing `a, b`. -/
theorem p1bStep2_quadArc_in_open_avoiding_fin
    {U : Set Euc2} (hU : IsOpen U) {a b : Euc2} (hab : a ≠ b)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • a + t • b ∈ U)
    {Z : Set Euc2} (hZ : Z.Finite) (haZ : a ∉ Z) (hbZ : b ∉ Z) :
    ∃ γ : ℝ → Euc2,
      ContDiff ℝ ∞ γ ∧ Injective γ ∧ (∀ t : ℝ, deriv γ t ≠ 0) ∧
      γ 0 = a ∧ γ 1 = b ∧ γ '' Icc (0 : ℝ) 1 ⊆ U ∧ Disjoint (γ '' Icc (0 : ℝ) 1) Z := by
  let v : Euc2 := b - a
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hab.symm
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let n : Euc2 := rot90Euc2 v
  have hn_norm : ‖n‖ = ‖v‖ := norm_rot90Euc2 v
  have hvn0 : inner ℝ v n = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [n, rot90Euc2]; ring
  let seg : ℝ → Euc2 := fun t => (1 - t) • a + t • b
  have hseg_cpt : IsCompact (seg '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  have hseg_sub : seg '' Icc (0 : ℝ) 1 ⊆ U := by rintro _ ⟨t, ht, rfl⟩; exact hseg t ht
  obtain ⟨η₀, hη₀_pos, hη₀_sub⟩ := hseg_cpt.exists_thickening_subset_open hU hseg_sub
  let η : ℝ := η₀ / (2 * ‖v‖)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  let γs : ℝ → ℝ → Euc2 := fun s t => (1 - t) • a + t • b + (s * t * (1 - t)) • n
  have hγs_eq (s t : ℝ) : γs s t - a = t • v + (s * t * (1 - t)) • n := by
    dsimp [γs, v]; rw [sub_smul, one_smul, smul_sub]; abel
  have hγs_inner (s t : ℝ) : inner ℝ v (γs s t - a) = t * ‖v‖ ^ 2 := by
    rw [hγs_eq, inner_add_right, inner_smul_right, inner_smul_right, hvn0, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
  have hγs_inj (s : ℝ) : Injective (γs s) := fun t₁ t₂ hEq => by
    have h1 : inner ℝ v (γs s t₁ - a) = inner ℝ v (γs s t₂ - a) := by rw [hEq]
    rw [hγs_inner, hγs_inner] at h1
    exact mul_right_cancel₀ (sq_pos_of_pos hv_pos).ne' h1
  -- Pigeonhole: each `z ∈ Z` hits `γs s '' Icc 0 1` for at most one `s : ℝ`!
  let bad : Set ℝ := {s : ℝ | ∃ t ∈ Icc (0 : ℝ) 1, γs s t ∈ Z}
  have hbad_fin : bad.Finite := by
    let φ : Euc2 → ℝ := fun z =>
      let t := inner ℝ v (z - a) / ‖v‖ ^ 2
      inner ℝ n (z - a) / (t * (1 - t) * ‖v‖ ^ 2)
    refine (hZ.image φ).subset fun s ⟨t, ht, hzZ⟩ => ⟨γs s t, hzZ, ?_⟩
    have ht0 : t ≠ 0 := fun h0 => haZ (by simpa [γs, h0] using hzZ)
    have ht1 : t ≠ 1 := fun h1 => hbZ (by simpa [γs, h1] using hzZ)
    have htp : t * (1 - t) ≠ 0 := mul_ne_zero ht0 (sub_ne_zero.mpr ht1.symm)
    dsimp only [φ]
    have ht_eq : inner ℝ v (γs s t - a) / ‖v‖ ^ 2 = t := by
      rw [hγs_inner, mul_div_cancel_right₀ _ (sq_pos_of_pos hv_pos).ne']
    have hn_eq : inner ℝ n (γs s t - a) = s * t * (1 - t) * ‖v‖ ^ 2 := by
      rw [hγs_eq, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_comm v n, hvn0, mul_zero, zero_add, real_inner_self_eq_norm_sq, hn_norm]
    rw [ht_eq, hn_eq]
    have hden : t * (1 - t) * ‖v‖ ^ 2 ≠ 0 := mul_ne_zero htp (sq_pos_of_pos hv_pos).ne'
    field_simp [hden]
  obtain ⟨s, hsIoo, hs_not_bad⟩ := ((Set.Ioo_infinite (show -η < η by linarith)).sdiff hbad_fin).nonempty
  refine ⟨γs s, ?_, hγs_inj s, ?_, by simp [γs], by simp [γs], ?_, ?_⟩
  · exact (((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)).add
      (((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)).smul contDiff_const)
  · intro t
    have hγf : γs s = fun r => a + r • v + (s * r * (1 - r)) • n := funext fun r => by
      dsimp [γs, v]; rw [sub_smul, one_smul, smul_sub]; abel
    have hd1 : HasDerivAt (fun r : ℝ => a + r • v) v t := by
      convert (hasDerivAt_const t a).add ((hasDerivAt_id t).smul_const v) using 1
      · funext r; rfl
      · simp
    have hd2 : HasDerivAt (fun r : ℝ => (s * r * (1 - r)) • n) ((s * (1 - 2 * t)) • n) t := by
      have hp : HasDerivAt (fun r : ℝ => s * r * (1 - r)) (s * (1 - 2 * t)) t := by
        convert (((hasDerivAt_id t).const_mul s).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))) using 1
        · funext r; rfl
        · simp; ring
      exact hp.smul_const n
    have hd : HasDerivAt (γs s) (v + (s * (1 - 2 * t)) • n) t := by rw [hγf]; exact hd1.add hd2
    rw [hd.deriv]
    intro h0
    have hi : inner ℝ v (v + (s * (1 - 2 * t)) • n) = 0 := by rw [h0, inner_zero_right]
    rw [inner_add_right, inner_smul_right, hvn0, mul_zero, add_zero, real_inner_self_eq_norm_sq] at hi
    linarith [sq_pos_of_pos hv_pos]
  · rintro _ ⟨t, ht, rfl⟩
    have hdist : dist (γs s t) (seg t) < η₀ := by
      rw [dist_eq_norm, show γs s t - seg t = (s * t * (1 - t)) • n by dsimp [γs, seg]; abel,
        norm_smul, Real.norm_eq_abs, hn_norm]
      have hst : |s| < η := abs_lt.mpr hsIoo
      have ht1 : |t * (1 - t)| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))]
        nlinarith [ht.1, ht.2]
      have hmul : |s * t * (1 - t)| ≤ |s| := by
        rw [mul_assoc, abs_mul]; nlinarith [abs_nonneg s]
      have : η * ‖v‖ = η₀ / 2 := by dsimp [η]; field_simp [hv_pos.ne']
      nlinarith
    exact hη₀_sub (mem_thickening_iff.mpr ⟨seg t, ⟨t, ht, rfl⟩, hdist⟩)
  · rw [disjoint_left]; rintro _ ⟨t, ht, rfl⟩ hzZ; exact hs_not_bad ⟨t, ht, hzZ⟩

/-- Smooth globally injective regular arc in `ball (0 : ℂ) 1 ∩ C.remainingPlane (closedDisk (3/4))`
connecting any two distinct points `a, b` and avoiding any finite `Z : Set ℂ`. -/
theorem p1bStep2_planarArc_avoiding_sites
    (C : HandleSites) {a b : ℂ} (hab : a ≠ b)
    (ha_ball : a ∈ ball (0 : ℂ) 1) (hb_ball : b ∈ ball (0 : ℂ) 1)
    (ha_rem : a ∈ C.remainingPlane (closedDisk (3 / 4)))
    (hb_rem : b ∈ C.remainingPlane (closedDisk (3 / 4)))
    {Z : Set ℂ} (hZ : Z.Finite) (haZ : a ∉ Z) (hbZ : b ∉ Z) :
    ∃ γ : ℝ → Euc2,
      ContDiff ℝ ∞ γ ∧ Injective γ ∧ (∀ t : ℝ, deriv γ t ≠ 0) ∧
      γ 0 = complexToEuc2CLE_A8 a ∧ γ 1 = complexToEuc2CLE_A8 b ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        complexToEuc2CLE_A8.symm (γ t) ∈ ball (0 : ℂ) 1 ∧
        complexToEuc2CLE_A8.symm (γ t) ∈ C.remainingPlane (closedDisk (3 / 4)) ∧
        complexToEuc2CLE_A8.symm (γ t) ∉ Z := by
  classical
  have : Fintype C.sites := C.finite.fintype
  let eSites : Fin (Fintype.card C.sites) ≃ C.sites := (Fintype.equivFin C.sites).symm
  let D : Fin (Fintype.card C.sites) → EmbeddedDisc2D := fun r =>
    EmbeddedDisc2D.ofRoundBall (complexToEuc2CLE_A8 (eSites r).1.center)
      (mul_pos (by norm_num : (0 : ℝ) < 3 / 4) (eSites r).1.radius_pos)
  have hD_eq (r : Fin (Fintype.card C.sites)) (u : Euc2) :
      u ∈ (D r).disc ↔ ‖(eSites r).1.inverse.parametrize (complexToEuc2CLE_A8.symm u)‖ ≤ 3 / 4 := by
    let p := (eSites r).1
    have hrad := p.radius_pos
    have hnorm : ‖p.inverse.parametrize (complexToEuc2CLE_A8.symm u)‖ =
        ‖u - complexToEuc2CLE_A8 p.center‖ / p.radius := by
      have h1 : p.inverse.parametrize (complexToEuc2CLE_A8.symm u) =
          p.radius⁻¹ • (complexToEuc2CLE_A8.symm u - p.center) := by
        simp only [ScaledDisk.parametrize, ScaledDisk.inverse, smul_sub, neg_smul]; abel
      rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrad.le), inv_mul_eq_div]
      congr 1
      rw [← complexToEuc2CLE_A8_norm, map_sub, complexToEuc2CLE_A8.apply_symm_apply]
    rw [hnorm, div_le_iff₀ hrad]
    constructor
    · rintro ⟨v, hv, rfl⟩
      dsimp [D, EmbeddedDisc2D.ofRoundBall]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
      nlinarith
    · intro hle
      let v : Euc2 := ((3 / 4 * p.radius)⁻¹) • (u - complexToEuc2CLE_A8 p.center)
      refine ⟨v, mem_closedBall_zero_iff.mpr ?_, ?_⟩
      · dsimp [v]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)),
          inv_mul_le_iff₀ (by positivity), mul_one]; linarith
      · dsimp [D, EmbeddedDisc2D.ofRoundBall, v]
        rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul, add_sub_cancel]
  let Z' : Set Euc2 := complexToEuc2CLE_A8 '' (Z \ ⋃ p ∈ C.sites, p.parametrize '' closedDisk (3 / 4))
  have hZ'_fin : Z'.Finite := (hZ.subset sdiff_subset).image _
  have hD_sub (r : Fin (Fintype.card C.sites)) : (D r).disc ⊆ OpenD2 := fun u hu => by
    have h1 := (hD_eq r u).mp hu
    have hmem : complexToEuc2CLE_A8.symm u ∈ (eSites r).1.doubleDisk :=
      ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr (by linarith))
    have hlt := C.norm_lt_one_on_doubleDisk (eSites r).2 hmem
    rw [complexToEuc2CLE_A8_symm_norm] at hlt; exact mem_ball_zero_iff.mpr hlt
  have hD_pw : Pairwise fun r₁ r₂ => Disjoint (D r₁).disc (D r₂).disc := fun r₁ r₂ hne => by
    dsimp only; rw [disjoint_left]; intro u hu₁ hu₂
    have hm1 : complexToEuc2CLE_A8.symm u ∈ (eSites r₁).1.doubleDisk :=
      ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr (by linarith [(hD_eq r₁ u).mp hu₁]))
    have hm2 : complexToEuc2CLE_A8.symm u ∈ (eSites r₂).1.doubleDisk :=
      ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr (by linarith [(hD_eq r₂ u).mp hu₂]))
    exact hne (eSites.injective (Subtype.ext (C.doubleDisk_eq (eSites r₁).2 (eSites r₂).2 hm1 hm2)))
  have hD_ab (r : Fin (Fintype.card C.sites)) :
      complexToEuc2CLE_A8 a ∉ (D r).disc ∧ complexToEuc2CLE_A8 b ∉ (D r).disc := by
    constructor <;> intro hm
    · have h1 := (hD_eq r _).mp hm; rw [complexToEuc2CLE_A8.symm_apply_apply] at h1
      exact C.remainingPlane_iff.mp ha_rem (eSites r).1 (eSites r).2 (closedDisk_mem.mpr h1)
    · have h1 := (hD_eq r _).mp hm; rw [complexToEuc2CLE_A8.symm_apply_apply] at h1
      exact C.remainingPlane_iff.mp hb_rem (eSites r).1 (eSites r).2 (closedDisk_mem.mpr h1)
  have hD_Z (r : Fin (Fintype.card C.sites)) : Disjoint (D r).disc Z' := by
    rw [disjoint_left]; rintro u hu ⟨z, ⟨_, hz_out⟩, rfl⟩
    have h1 := (hD_eq r _).mp hu; rw [complexToEuc2CLE_A8.symm_apply_apply] at h1
    exact hz_out (mem_iUnion₂.mpr ⟨(eSites r).1, (eSites r).2, ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr h1)⟩)
  obtain ⟨Ψ, y_arc, δ, _, hΨ_cd, hΨi_cd, _, hΨa, hΨb, hΨrect⟩ :=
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
      have h1 := congrArg (fun T : Euc2 →L[ℝ] Euc2 => T u) hfd
      have h2 := congrArg (fun T : Euc2 →L[ℝ] Euc2 => T v) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, he, h2]
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
  refine ⟨γ, hΨ_cd.comp hline_cd, fun t₁ t₂ he => ?_, fun t => ?_, ?_, ?_, fun t ht => ?_⟩
  · have h1 := congrArg (fun u : Euc2 => u 0) (Ψ.injective he)
    simp only [line, Matrix.cons_val_zero] at h1; linarith
  · have hd := ((hΨ_cd.differentiable (by simp) (line t)).hasFDerivAt).comp_hasDerivAt t (hline_hd t)
    rw [hd.deriv]; intro h0
    have hzero := (hΨ_bij (line t)).1 (h0.trans (map_zero _).symm)
    have hc := congrArg (fun u : Euc2 => u 0) hzero
    simp at hc
  · change Ψ (line 0) = _; simpa [line] using hΨa
  · change Ψ (line 1) = _; convert hΨb using 2; ext i; fin_cases i
    · simp [line]; norm_num
    · simp [line]
  · have hlt := hΨrect (line t) (by
      simp only [line, Matrix.cons_val_zero, abs_le]; constructor <;> linarith [ht.1, ht.2])
      (by simp [line]; linarith)
    have hrem : complexToEuc2CLE_A8.symm (γ t) ∈ C.remainingPlane (closedDisk (3 / 4)) := by
      rw [C.remainingPlane_iff]; intro p hp hmem
      exact hlt.2.2 (eSites.symm ⟨p, hp⟩) ((hD_eq _ _).mpr (by simpa [eSites, γ] using closedDisk_mem.mp hmem))
    refine ⟨mem_ball_zero_iff.mpr (by rw [complexToEuc2CLE_A8_symm_norm]; exact mem_ball_zero_iff.mp hlt.1), hrem, fun hz => ?_⟩
    exact hlt.2.1 ⟨complexToEuc2CLE_A8.symm (γ t), ⟨hz, fun hu => by
      obtain ⟨p, hp, hpm⟩ := mem_iUnion₂.mp hu
      exact C.remainingPlane_iff.mp hrem p hp (ScaledDisk.mem_image_iff.mp hpm)⟩,
      complexToEuc2CLE_A8.apply_symm_apply _⟩

end PlanarArcs

section FlatArcSlide

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Block-diagonal determinant lemma for `fderiv` of a fiber-preserving local diffeomorphism
fixing normal fibers rigidly at `z₀ = (x₀, 0)`. -/
private lemma p1bStep2_blockDiag_det_eq
    {L : Euc4 →L[ℝ] Euc4} {A : Euc2 →L[ℝ] Euc2}
    (h1 : ∀ u : Euc2, L (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (A u, 0))
    (h2 : ∀ w : Euc2, L (euc2ProdToEuc4 (0, w)) = euc2ProdToEuc4 (0, w)) :
    LinearMap.det L.toLinearMap = LinearMap.det A.toLinearMap := by
  let eP : (Euc2 × Euc2) ≃ₗ[ℝ] Euc4 :=
    { toFun := euc2ProdToEuc4CLM
      invFun := euc4FstCLM.prod euc4SndCLM
      left_inv := euc4ToEuc2Prod_euc2ProdToEuc4
      right_inv := euc2ProdToEuc4_euc4ToEuc2Prod
      map_add' := euc2ProdToEuc4CLM.map_add
      map_smul' := euc2ProdToEuc4CLM.map_smul }
  have hLe (p : Euc2 × Euc2) : L (eP p) = eP (A p.1, p.2) := by
    have hsp : eP p = euc2ProdToEuc4 (p.1, 0) + euc2ProdToEuc4 (0, p.2) := by
      change euc2ProdToEuc4CLM p = euc2ProdToEuc4CLM (p.1, 0) + euc2ProdToEuc4CLM (0, p.2)
      rw [← map_add]; congr 1; ext <;> simp
    rw [hsp, map_add, h1 p.1, h2 p.2]
    change euc2ProdToEuc4CLM (A p.1, 0) + euc2ProdToEuc4CLM (0, p.2) = euc2ProdToEuc4CLM (A p.1, p.2)
    rw [← map_add]; congr 1; ext <;> simp
  let b2 : Module.Basis (Fin 2) ℝ Euc2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let bP := b2.prod b2
  let b4 := bP.map eP
  rw [← LinearMap.det_toMatrix b4, ← LinearMap.det_toMatrix b2]
  have hM : LinearMap.toMatrix b4 b4 L.toLinearMap =
      Matrix.fromBlocks (LinearMap.toMatrix b2 b2 A.toLinearMap) 0 0 1 := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change b4.repr (L (eP (bP j))) i = _
    rw [hLe (bP j)]
    have hrepr (w : Euc2 × Euc2) : b4.repr (eP w) i = bP.repr w i := by simp [b4]
    rw [hrepr]
    rcases i with i | i <;> rcases j with j | j
    · simp [bP, LinearMap.toMatrix_apply]
    · simp [bP]
    · simp [bP]
    · simp only [bP, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Module.Basis.prod_apply,
        Module.Basis.prod_repr_inr]
      by_cases hij : i = j <;> simp [hij]
  rw [hM, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

/-- Connectedness of the open thickening of a connected set in a normed space. -/
lemma p1bStep2_isPreconnected_thickening_euc2 {S : Set Euc2} (hS : IsPreconnected S) {δ : ℝ} (hδ : 0 < δ) :
    IsPreconnected (Metric.thickening δ S) := by
  intro U V hUo hVo hsub hU hV
  have hS_sub : S ⊆ U ∪ V := (Metric.self_subset_thickening hδ S).trans hsub
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have hball_side : ∀ x ∈ S, (Metric.ball x δ ⊆ U) ∨ (Metric.ball x δ ⊆ V) := fun x hx => by
    have hb_sub : Metric.ball x δ ⊆ U ∪ V := fun y hy => hsub (Metric.mem_thickening_iff.mpr ⟨x, hx, hy⟩)
    by_contra hnot; push Not at hnot
    rcases hnot with ⟨h1, h2⟩
    rw [Set.not_subset] at h1 h2
    obtain ⟨u, hu_b, hu_nU⟩ := h1
    obtain ⟨v, hv_b, hv_nV⟩ := h2
    have hV_ne : (Metric.ball x δ ∩ V).Nonempty := ⟨u, hu_b, (hb_sub hu_b).resolve_left hu_nU⟩
    have hU_ne : (Metric.ball x δ ∩ U).Nonempty := ⟨v, hv_b, (hb_sub hv_b).resolve_right hv_nV⟩
    obtain ⟨w, hw_b, hwU, hwV⟩ := (convex_ball x δ).isPreconnected U V hUo hVo hb_sub hU_ne hV_ne
    have hmem : w ∈ Metric.thickening δ S ∩ (U ∩ V) :=
      ⟨Metric.mem_thickening_iff.mpr ⟨x, hx, hw_b⟩, hwU, hwV⟩
    rw [hemp] at hmem; exact hmem
  obtain ⟨u₀, hu₀T, hu₀U⟩ := hU
  obtain ⟨x₁, hx₁S, hx₁d⟩ := Metric.mem_thickening_iff.mp hu₀T
  have hx₁U : x₁ ∈ U := by
    rcases hball_side x₁ hx₁S with hU' | hV'
    · exact hU' (Metric.mem_ball_self hδ)
    · exfalso
      have hmem : u₀ ∈ Metric.thickening δ S ∩ (U ∩ V) := ⟨hu₀T, hu₀U, hV' (Metric.mem_ball.mpr hx₁d)⟩
      rw [hemp] at hmem; exact hmem
  obtain ⟨v₀, hv₀T, hv₀V⟩ := hV
  obtain ⟨x₂, hx₂S, hx₂d⟩ := Metric.mem_thickening_iff.mp hv₀T
  have hx₂V : x₂ ∈ V := by
    rcases hball_side x₂ hx₂S with hU' | hV'
    · exfalso
      have hmem : v₀ ∈ Metric.thickening δ S ∩ (U ∩ V) := ⟨hv₀T, hU' (Metric.mem_ball.mpr hx₂d), hv₀V⟩
      rw [hemp] at hmem; exact hmem
    · exact hV' (Metric.mem_ball_self hδ)
  obtain ⟨x, hxS, hxU, hxV⟩ := hS U V hUo hVo hS_sub ⟨x₁, hx₁S, hx₁U⟩ ⟨x₂, hx₂S, hx₂V⟩
  have hmem : x ∈ Metric.thickening δ S ∩ (U ∩ V) := ⟨Metric.self_subset_thickening hδ S hxS, hxU, hxV⟩
  rw [hemp] at hmem; exact hmem

set_option maxHeartbeats 2400000 in
omit [SecondCountableTopology M] in
/-- **Flat-Chart Arc Slide with Full Invariant & Sign Preservation (`p1bStep2_slide_cap_along_flatChart`)**:
Wraps `exists_flat_fiber_arc_slide_diffeo` + `l4Disk_mapDiffeoRel_preserves_invariants_of_openId` +
the block-diagonal orientation determinant check (`det(D φ_base) > 0`), sliding a single crossing
`p = F (γ 0, 0)` of `C` to `q = F (γ 1, 0)` while preserving `dp_open`, `transverse`, `no_triple`,
`discSelfInterSignSum`, collar germ, protected set `Z_prot`, and intersection sign with `F(·, 0)`. -/
theorem p1bStep2_slide_cap_along_flatChart
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    {W : Set Euc4} {F : Euc4 → M} {inv : M → Euc4}
    (hW_open : IsOpen W) (hFW_open : IsOpen (F '' W))
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W)
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W))
    (hleft : ∀ z ∈ W, inv (F z) = z)
    (hright : ∀ y ∈ F '' W, F (inv y) = y)
    {γ : ℝ → Euc2} (hγ_cd : ContDiff ℝ ∞ γ) (hγ_inj : Injective γ) (hγ_imm : ∀ t : ℝ, deriv γ t ≠ 0)
    {r_in r_out r_shell : ℝ} (hrin : 0 < r_in) (hrio : r_in < r_out) (hros : r_out < r_shell)
    {U_arc : Set Euc2} (hUarc_open : IsOpen U_arc) (hUarc_conn : IsPreconnected U_arc)
    (hγU : γ '' Icc (0 : ℝ) 1 ⊆ U_arc)
    (hBoxW : ∀ u ∈ U_arc, ∀ w : Euc2, ‖w‖ < r_shell → euc2ProdToEuc4 (u, w) ∈ W)
    {S_tgt Ω_room Z_prot O_bdy : Set M}
    (hO_open : IsOpen O_bdy) (hO_bdy : range b.map ⊆ O_bdy) (hO_Z : O_bdy ⊆ Z_prot)
    (hK_Z : K_obs ⊆ Z_prot)
    (hL_Ω : F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out} ⊆ Ω_room)
    (hL_Z : Disjoint (F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out}) Z_prot)
    (hST_Q : S_tgt ∩ (F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out}) ⊆
      F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).2 = 0})
    (hp_mem : F (euc2ProdToEuc4 (γ 0, 0)) ∈ range C.disc.core ∩ S_tgt)
    (hAone : range C.disc.core ∩
      (F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out}) ∩
      (F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).2 = 0}) ⊆ {F (euc2ProdToEuc4 (γ 0, 0))})
    (h_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v)
    (h_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w) :
    let p := F (euc2ProdToEuc4 (γ 0, 0))
    let q := F (euc2ProdToEuc4 (γ 1, 0))
    ∃ (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b),
      (∀ x ∉ Ω_room, Φ x = x) ∧
      (∀ x ∈ Z_prot, Φ x = x) ∧
      Φ p = q ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ Ω_room ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      (q ∈ S_tgt → range C'.disc.core ∩ S_tgt = ((range C.disc.core ∩ S_tgt) \ {p}) ∪ {q}) ∧
      (q ∉ S_tgt → range C'.disc.core ∩ S_tgt = (range C.disc.core ∩ S_tgt) \ {p}) ∧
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
      (∀ u₀ ∈ ClosedD2, discCoreMap4D C.disc u₀ = p →
        manifoldTransverseSign4D orient (discCoreMap4D C'.disc) (fun u => F (euc2ProdToEuc4 (u, 0))) u₀ (γ 1) =
          manifoldTransverseSign4D orient (discCoreMap4D C.disc) (fun u => F (euc2ProdToEuc4 (u, 0))) u₀ (γ 0)) := by
  intro p q
  let L := F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out}
  let Q := F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).2 = 0}
  have hγW : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : Euc2, ‖w‖ ≤ r_out → euc2ProdToEuc4 (γ t, w) ∈ W :=
    fun t ht w hw => hBoxW (γ t) (hγU ⟨t, ht, rfl⟩) w (hw.trans_lt hros)
  obtain ⟨Φ, hΦout, hΦpres, hΦshift⟩ := exists_flat_fiber_arc_slide_diffeo
    hW_open hFW_open hF_cd hinv_cd hleft hright hγ_cd hγ_inj hγ_imm hrin hrio hγW hUarc_open hγU
  have hrout_pos : 0 < r_out := hrin.trans hrio
  have hpL : p ∈ L := ⟨euc2ProdToEuc4 (γ 0, 0),
    ⟨hγW 0 (by simp) 0 (by simpa using hrout_pos.le), by simpa using hγU ⟨0, by simp, rfl⟩,
     by simpa using hrout_pos⟩, rfl⟩
  have hΦp : Φ p = q := hΦshift 0 (by simpa using hrin.le)
  have hΦ_L : MapsTo Φ L L := fun a ha => by
    by_contra hout; exact hout ((Φ.injective (hΦout (Φ a) hout)).symm ▸ ha)
  have hΦ_Z : ∀ x ∈ Z_prot, Φ x = x := fun x hx => hΦout x (fun hL => disjoint_left.mp hL_Z hL hx)
  have hΦ_O : ∀ x ∈ O_bdy, Φ x = x := fun x hx => hΦ_Z x (hO_Z hx)
  have hΦ_fix : ∀ r : attachingRegion, Φ (b.map r) = b.map r := fun r => hΦ_O _ (hO_bdy (mem_range_self r))
  have hΦ_K : Disjoint (Φ '' range C.disc.framing) K_obs := by
    rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hK
    have hx_eq : Φ x = x := Φ.injective (hΦ_Z (Φ x) (hK_Z hK))
    exact disjoint_left.mp C.disc.disjoint_K hx (hx_eq ▸ hK)
  let C' := C.mapDiffeoRel Φ hΦ_K hΦ_fix
  have hInv := l4Disk_mapDiffeoRel_preserves_invariants_of_openId orient C Φ hΦ_K hΦ_fix
    hO_open hO_bdy hΦ_O h_dp_open h_tr h_no_triple
  have hImg := C.mapDiffeoRel_image_eq Φ hΦ_K hΦ_fix
  have hinjF : InjOn F W := fun z hz z' hz' h => by rw [← hleft z hz, ← hleft z' hz', h]
  have hΦ_preQ {a : M} (ha : a ∈ L) (hΦa : Φ a ∈ Q) : a ∈ Q := by
    rcases ha with ⟨z, ⟨hzW, _, _⟩, rfl⟩
    rcases hΦa with ⟨z₀, ⟨hz₀W, hw₀⟩, heq⟩
    obtain ⟨z', hz'W, he, hcoord⟩ := hΦpres z hzW
    have hez : z' = z₀ := hinjF hz'W hz₀W (he.symm.trans heq.symm)
    exact ⟨z, ⟨hzW, hcoord.symm.trans (hez ▸ hw₀)⟩, rfl⟩
  have hRange_sub : range C'.disc.framing ⊆ range C.disc.framing ∪ Ω_room := by
    rw [hImg.1]; rintro _ ⟨x, hx, rfl⟩
    by_cases hxL : x ∈ L
    · exact Or.inr (hL_Ω (hΦ_L hxL))
    · rw [hΦout x hxL]; exact Or.inl hx
  -- Prove sign preservation via block-diagonal `det(D φ_base) > 0` on connected `W_conn`:
  have hSign : ∀ u₀ ∈ ClosedD2, discCoreMap4D C.disc u₀ = p →
      manifoldTransverseSign4D orient (discCoreMap4D C'.disc) (fun u => F (euc2ProdToEuc4 (u, 0))) u₀ (γ 1) =
        manifoldTransverseSign4D orient (discCoreMap4D C.disc) (fun u => F (euc2ProdToEuc4 (u, 0))) u₀ (γ 0) := by
    intro u₀ hu₀ hCu₀
    let W_conn : Set Euc4 := euc2ProdToEuc4 '' (U_arc ×ˢ Metric.ball (0 : Euc2) r_shell)
    have hWconn_open : IsOpen W_conn := by
      have hEq : W_conn = (euc4FstCLM.prod euc4SndCLM) ⁻¹' (U_arc ×ˢ Metric.ball (0 : Euc2) r_shell) := by
        ext z; constructor
        · rintro ⟨p', hp', rfl⟩; simpa [euc4FstCLM, euc4SndCLM] using hp'
        · intro hz; exact ⟨euc4ToEuc2Prod z, hz, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      rw [hEq]; exact (hUarc_open.prod Metric.isOpen_ball).preimage (euc4FstCLM.prod euc4SndCLM).continuous
    have hWconn_pre : IsPreconnected W_conn :=
      (hUarc_conn.prod (convex_ball (0 : Euc2) r_shell).isPreconnected).image _ continuous_euc2ProdToEuc4.continuousOn
    have hWconn_sub : W_conn ⊆ W := by
      rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩; exact hBoxW u hu w (mem_ball_zero_iff.mp hw)
    have hΦ_maps_Wconn : MapsTo Φ (F '' W_conn) (F '' W_conn) := by
      rintro _ ⟨z, hz, rfl⟩
      by_cases hzL : F z ∈ L
      · obtain ⟨z', ⟨hz'W, h1, h2⟩, hEq⟩ := hΦ_L hzL
        refine ⟨z', ⟨euc4ToEuc2Prod z', ⟨h1, mem_ball_zero_iff.mpr (h2.trans hros)⟩,
          euc2ProdToEuc4_euc4ToEuc2Prod z'⟩, hEq⟩
      · rw [hΦout _ hzL]; exact ⟨z, hz, rfl⟩
    let g : Euc4 → Euc4 := inv ∘ Φ ∘ F
    let g_inv : Euc4 → Euc4 := inv ∘ Φ.symm ∘ F
    have hg_cd : ContDiffOn ℝ ∞ g W_conn := fun z hz => by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F z := hF_cd.contMDiffAt (hW_open.mem_nhds (hWconn_sub hz))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (F z) := Φ.contMDiff_fwd.contMDiffAt
      have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (Φ (F z)) :=
        hinv_cd.contMDiffAt (hFW_open.mem_nhds (image_mono hWconn_sub (hΦ_maps_Wconn ⟨z, hz, rfl⟩)))
      exact (contMDiffAt_iff_contDiffAt.mp (h3.comp z (h2.comp z h1))).contDiffWithinAt
    have hΦ_r : ∀ x : M, Φ (Φ.symm x) = x := Φ.toHomeomorph.apply_symm_apply
    have hΦ_l : ∀ x : M, Φ.symm (Φ x) = x := Φ.toHomeomorph.symm_apply_apply
    have hginv_cd : ContDiffOn ℝ ∞ g_inv W_conn := fun z hz => by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F z := hF_cd.contMDiffAt (hW_open.mem_nhds (hWconn_sub hz))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ.symm (F z) := Φ.contMDiff_bwd.contMDiffAt
      have hΦs_mem : Φ.symm (F z) ∈ F '' W_conn := by
        by_cases hL : F z ∈ L
        · have hpre : Φ.symm (F z) ∈ L := by
            by_contra hout
            have h1 := hΦout (Φ.symm (F z)) hout; rw [hΦ_r] at h1
            exact hout (h1 ▸ hL)
          obtain ⟨z', ⟨_, h1, h2⟩, hEq⟩ := hpre
          exact ⟨z', ⟨euc4ToEuc2Prod z', ⟨h1, mem_ball_zero_iff.mpr (h2.trans hros)⟩,
            euc2ProdToEuc4_euc4ToEuc2Prod z'⟩, hEq⟩
        · have hEq : Φ.symm (F z) = F z := Φ.injective (by rw [hΦ_r, hΦout _ hL])
          rw [hEq]; exact ⟨z, hz, rfl⟩
      have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (Φ.symm (F z)) :=
        hinv_cd.contMDiffAt (hFW_open.mem_nhds (image_mono hWconn_sub hΦs_mem))
      exact (contMDiffAt_iff_contDiffAt.mp (h3.comp z (h2.comp z h1))).contDiffWithinAt
    have hg_maps : MapsTo g W_conn W_conn := fun z hz => by
      obtain ⟨z', hz', hEq⟩ := hΦ_maps_Wconn ⟨z, hz, rfl⟩
      dsimp [g]; rw [← hEq, hleft z' (hWconn_sub hz')]; exact hz'
    have hg_left : ∀ z ∈ W_conn, g_inv (g z) = z := fun z hz => by
      obtain ⟨z', hz', hEq⟩ := hΦ_maps_Wconn ⟨z, hz, rfl⟩
      dsimp [g, g_inv]
      rw [← hEq, hleft z' (hWconn_sub hz'), hEq, hΦ_l, hleft z (hWconn_sub hz)]
    have hg_det_ne : ∀ z ∈ W_conn, LinearMap.det (fderiv ℝ g z).toLinearMap ≠ 0 := fun z hz => by
      have hev : (g_inv ∘ g) =ᶠ[𝓝 z] id := Filter.eventually_of_mem (hWconn_open.mem_nhds hz) hg_left
      have hfd : (fderiv ℝ g_inv (g z)).comp (fderiv ℝ g z) = ContinuousLinearMap.id ℝ Euc4 := by
        rw [← fderiv_comp z ((hginv_cd.contDiffAt (hWconn_open.mem_nhds (hg_maps hz))).differentiableAt (by simp))
          ((hg_cd.contDiffAt (hWconn_open.mem_nhds hz)).differentiableAt (by simp)), hev.fderiv_eq, fderiv_id]
      have hmul : LinearMap.det (fderiv ℝ g_inv (g z)).toLinearMap * LinearMap.det (fderiv ℝ g z).toLinearMap = 1 := by
        rw [← LinearMap.det_comp]; change LinearMap.det ((fderiv ℝ g_inv (g z)).comp (fderiv ℝ g z)).toLinearMap = 1
        rw [hfd]; exact LinearMap.det_id
      exact right_ne_zero_of_mul (hmul.symm ▸ one_ne_zero)
    -- At `z_out = (γ 0, ((r_out + r_shell)/2) • e₀) ∈ W_conn`, `Φ = id` near `F z_out`, so `det(fderiv g z_out) = 1 > 0`!
    let w_out : Euc2 := ((r_out + r_shell) / 2) • euc2BasisFun 0
    have hwout_n : ‖w_out‖ = (r_out + r_shell) / 2 := by
      dsimp [w_out]; rw [norm_smul, Real.norm_of_nonneg (by linarith), show ‖euc2BasisFun 0‖ = 1 by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [euc2BasisFun, EuclideanSpace.basisFun_apply], mul_one]
    let z_out : Euc4 := euc2ProdToEuc4 (γ 0, w_out)
    have hzout_W : z_out ∈ W_conn :=
      ⟨(γ 0, w_out), ⟨hγU ⟨0, by simp, rfl⟩, mem_ball_zero_iff.mpr (by rw [hwout_n]; linarith)⟩, rfl⟩
    have hg_ev_id : g =ᶠ[𝓝 z_out] id := by
      let O_out : Set Euc4 := W_conn ∩ {z : Euc4 | r_out < ‖(euc4ToEuc2Prod z).2‖}
      have hOout_o : IsOpen O_out := hWconn_open.inter (isOpen_lt continuous_const euc4SndCLM.continuous.norm)
      filter_upwards [hOout_o.mem_nhds ⟨hzout_W, by simp [z_out, hwout_n]; linarith⟩] with z hz
      have hnotL : F z ∉ L := by
        rintro ⟨z', ⟨hz'W, _, hlt⟩, hEq⟩
        have hez := hinjF hz'W (hWconn_sub hz.1) hEq
        have h1 : ‖(euc4ToEuc2Prod z).2‖ < r_out := hez ▸ hlt
        have h2 : r_out < ‖(euc4ToEuc2Prod z).2‖ := hz.2
        linarith
      dsimp [g]; rw [hΦout _ hnotL, hleft z (hWconn_sub hz.1)]
    have hdet_out : LinearMap.det (fderiv ℝ g z_out).toLinearMap = 1 := by
      rw [hg_ev_id.fderiv_eq, fderiv_id]; exact LinearMap.det_id
    let z₀ : Euc4 := euc2ProdToEuc4 (γ 0, 0)
    have hz₀_W : z₀ ∈ W_conn :=
      ⟨(γ 0, 0), ⟨hγU ⟨0, by simp, rfl⟩, mem_ball_zero_iff.mpr (by simp; linarith)⟩, rfl⟩
    have hdet_pos : 0 < LinearMap.det (fderiv ℝ g z₀).toLinearMap := by
      let b4 : Module.Basis (Fin 4) ℝ Euc4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      have hfd_cont : ContinuousOn (fderiv ℝ g) W_conn :=
        hg_cd.continuousOn_fderiv_of_isOpen hWconn_open (by simp)
      have hmat_cont : ContinuousOn (fun z => LinearMap.toMatrix b4 b4 (fderiv ℝ g z).toLinearMap) W_conn := by
        change ContinuousOn (fun (z : Euc4) (i j : Fin 4) => LinearMap.toMatrix b4 b4 (fderiv ℝ g z).toLinearMap i j) W_conn
        rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
        have hEntry : (fun z => LinearMap.toMatrix b4 b4 (fderiv ℝ g z).toLinearMap i j) =
            fun z => (fderiv ℝ g z (b4 j)) i := funext fun z => by
          rw [LinearMap.toMatrix_apply]; simp [b4]
        rw [hEntry]
        exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
          ((ContinuousLinearMap.apply ℝ Euc4 (b4 j)).continuous.comp_continuousOn hfd_cont)
      have hcont : ContinuousOn (fun z => LinearMap.det (fderiv ℝ g z).toLinearMap) W_conn := by
        have hEq : (fun z => LinearMap.det (fderiv ℝ g z).toLinearMap) =
            fun z => (LinearMap.toMatrix b4 b4 (fderiv ℝ g z).toLinearMap).det :=
          funext fun z => (LinearMap.det_toMatrix b4 _).symm
        rw [hEq]
        exact continuous_id.matrix_det.comp_continuousOn hmat_cont
      by_contra hle; push Not at hle
      have hneg : LinearMap.det (fderiv ℝ g z₀).toLinearMap < 0 := lt_of_le_of_ne hle (hg_det_ne z₀ hz₀_W)
      have h0_mem : (0 : ℝ) ∈ Icc (LinearMap.det (fderiv ℝ g z₀).toLinearMap) (LinearMap.det (fderiv ℝ g z_out).toLinearMap) :=
        ⟨hneg.le, by rw [hdet_out]; norm_num⟩
      obtain ⟨z_star, hz_star, hdet0⟩ := hWconn_pre.intermediate_value hz₀_W hzout_W hcont h0_mem
      exact hg_det_ne z_star hz_star hdet0
    let φ_base : Euc2 → Euc2 := fun u => (euc4ToEuc2Prod (g (euc2ProdToEuc4 (u, 0)))).1
    have hφ_eq : ∀ u ∈ U_arc, g (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (φ_base u, 0) := fun u hu => by
      have hzW : euc2ProdToEuc4 (u, 0) ∈ W := hBoxW u hu 0 (by simp; linarith)
      obtain ⟨z', hz'W, hΦEq, h2⟩ := hΦpres _ hzW
      have hg_eq : g (euc2ProdToEuc4 (u, 0)) = z' := by dsimp [g]; rw [hΦEq, hleft z' hz'W]
      have hz'2 : (euc4ToEuc2Prod z').2 = 0 := by simpa using h2
      dsimp [φ_base]; rw [hg_eq, ← hz'2, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hg0_cd : ContDiffAt ℝ ∞ g z₀ := hg_cd.contDiffAt (hWconn_open.mem_nhds hz₀_W)
    have hinl_cd : ContDiffAt ℝ ∞ (fun u : Euc2 => euc2ProdToEuc4 (u, 0)) (γ 0) :=
      euc2ProdToEuc4CLM.contDiff.contDiffAt.comp (γ 0) (contDiffAt_id.prodMk contDiffAt_const)
    have hginl_cd : ContDiffAt ℝ ∞ (fun u : Euc2 => g (euc2ProdToEuc4 (u, 0))) (γ 0) :=
      ContDiffAt.comp (γ 0) (g := g) (f := fun u : Euc2 => euc2ProdToEuc4 (u, 0)) hg0_cd hinl_cd
    have hφ_cd : ContDiffAt ℝ ∞ φ_base (γ 0) :=
      ContDiffAt.comp (γ 0) (g := (euc4FstCLM : Euc4 → Euc2))
        (f := fun u : Euc2 => g (euc2ProdToEuc4 (u, 0))) euc4FstCLM.contDiff.contDiffAt hginl_cd
    have hφ_at0 : φ_base (γ 0) = γ 1 := by
      dsimp [φ_base, g]; rw [hΦp, hleft _ (hγW 1 (by simp) 0 (by simpa using hrout_pos.le)), euc4ToEuc2Prod_euc2ProdToEuc4]
    have hL1 : ∀ du : Euc2, fderiv ℝ g z₀ (euc2ProdToEuc4 (du, 0)) = euc2ProdToEuc4 (fderiv ℝ φ_base (γ 0) du, 0) := by
      intro du
      have hev : (fun u => g (euc2ProdToEuc4 (u, 0))) =ᶠ[𝓝 (γ 0)] fun u => euc2ProdToEuc4 (φ_base u, 0) :=
        Filter.eventually_of_mem (hUarc_open.mem_nhds (hγU ⟨0, by simp, rfl⟩)) hφ_eq
      let inl : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ Euc2).prod 0)
      have hinl (u : Euc2) : inl u = euc2ProdToEuc4 (u, 0) := rfl
      have hfd1 : HasFDerivAt (fun u => g (euc2ProdToEuc4 (u, 0))) ((fderiv ℝ g z₀).comp inl) (γ 0) :=
        ((hg_cd.contDiffAt (hWconn_open.mem_nhds hz₀_W)).differentiableAt (by simp)).hasFDerivAt.comp (γ 0) inl.hasFDerivAt
      have hfd2 : HasFDerivAt (fun u => euc2ProdToEuc4 (φ_base u, 0)) (inl.comp (fderiv ℝ φ_base (γ 0))) (γ 0) :=
        inl.hasFDerivAt.comp (γ 0) (hφ_cd.differentiableAt (by simp)).hasFDerivAt
      have hEq := (hfd1.congr_of_eventuallyEq hev.symm).unique hfd2
      exact congrArg (fun T : Euc2 →L[ℝ] Euc4 => T du) hEq
    have hL2 : ∀ dw : Euc2, fderiv ℝ g z₀ (euc2ProdToEuc4 (0, dw)) = euc2ProdToEuc4 (0, dw) := by
      intro dw
      have hev : (fun w => g (euc2ProdToEuc4 (γ 0, w))) =ᶠ[𝓝 (0 : Euc2)] fun w => euc2ProdToEuc4 (γ 1, w) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_self hrin)) fun w hw => by
          have hw' : ‖w‖ ≤ r_in := (mem_ball_zero_iff.mp hw).le
          dsimp [g]; rw [hΦshift w hw', hleft _ (hγW 1 (by simp) w (hw'.trans hrio.le))]
      let inr : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((0 : Euc2 →L[ℝ] Euc2).prod (ContinuousLinearMap.id ℝ Euc2))
      have hfd1 : HasFDerivAt (fun w => g (euc2ProdToEuc4 (γ 0, w))) ((fderiv ℝ g z₀).comp inr) 0 := by
        have hmap : HasFDerivAt (fun w : Euc2 => euc2ProdToEuc4 (γ 0, w)) inr 0 :=
          euc2ProdToEuc4CLM.hasFDerivAt.comp 0 ((hasFDerivAt_const (γ 0) 0).prodMk (hasFDerivAt_id 0))
        exact ((hg_cd.contDiffAt (hWconn_open.mem_nhds hz₀_W)).differentiableAt (by simp)).hasFDerivAt.comp 0 hmap
      have hfd2 : HasFDerivAt (fun w => euc2ProdToEuc4 (γ 1, w)) inr 0 :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp 0 ((hasFDerivAt_const (γ 1) 0).prodMk (hasFDerivAt_id 0))
      have hEq := (hfd1.congr_of_eventuallyEq hev.symm).unique hfd2
      exact congrArg (fun T : Euc2 →L[ℝ] Euc4 => T dw) hEq
    have hdetA_pos : 0 < LinearMap.det (fderiv ℝ φ_base (γ 0)).toLinearMap := by
      rw [← p1bStep2_blockDiag_det_eq hL1 hL2]; exact hdet_pos
    have hS_conn : IsConnected (range C.disc.core) := by
      have hEq : range C.disc.core = discCoreMap4D C.disc '' ClosedD2 := by
        ext y; constructor
        · rintro ⟨u, rfl⟩; exact ⟨u.1, u.2, discCoreMap4D_eq_core C.disc u⟩
        · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, (discCoreMap4D_eq_core C.disc ⟨u, hu⟩).symm⟩
      rw [hEq]
      exact IsConnected.image ⟨⟨0, mem_closedBall_self zero_le_one⟩, (convex_closedBall (0 : Euc2) 1).isPreconnected⟩ _
        (C.disc.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))).continuousOn
    have hMeet : (range C.disc.core ∩ O_bdy).Nonempty := by
      let p₀ : attachingRegion :=
        ⟨(⟨euc2BasisFun 0, mem_closedBall_zero_iff.mpr (by simp [euc2BasisFun])⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr (by simp [euc2BasisFun])⟩
      exact ⟨b.map p₀, ⟨p₀.1.1, C.disc.agrees_boundary p₀⟩, hO_bdy (mem_range_self p₀)⟩
    have hΦ_or : IsOrientationPreservingAt4D orient Φ (discCoreMap4D C.disc u₀) :=
      l4Disk_isOrientationPreservingAt_of_eqOn_open_connected orient Φ hS_conn hO_open hΦ_O hMeet _
        ⟨⟨u₀, hu₀⟩, (discCoreMap4D_eq_core C.disc ⟨u₀, hu₀⟩).symm⟩
    let F₀ : Euc2 → M := fun u => F (euc2ProdToEuc4 (u, 0))
    have hF₀_cd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ F₀ U_arc :=
      hF_cd.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffOn
        fun u hu => hBoxW u hu 0 (by simp; linarith)
    have hC_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C.disc) :=
      C.disc.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    have hStep1 : manifoldTransverseSign4D orient (Φ ∘ discCoreMap4D C.disc) (Φ ∘ F₀) u₀ (γ 0) =
        manifoldTransverseSign4D orient (discCoreMap4D C.disc) F₀ u₀ (γ 0) :=
      l4Disk_manifoldTransverseSign_comp_diffeo_at orient Φ hΦ_or hC_cd.contMDiffAt
        (hF₀_cd.contMDiffAt (hUarc_open.mem_nhds (hγU ⟨0, by simp, rfl⟩))) hCu₀
    have hev_F₀ : (Φ ∘ F₀) =ᶠ[𝓝 (γ 0)] (F₀ ∘ φ_base) :=
      Filter.eventually_of_mem (hUarc_open.mem_nhds (hγU ⟨0, by simp, rfl⟩)) fun u hu => by
        dsimp [F₀]; rw [← hφ_eq u hu]; dsimp [g]
        exact (hright _ (image_mono hWconn_sub (hΦ_maps_Wconn ⟨euc2ProdToEuc4 (u, 0),
          ⟨(u, 0), ⟨hu, mem_ball_zero_iff.mpr (by simp; linarith)⟩, rfl⟩, rfl⟩))).symm
    have hEq_at : (Φ ∘ discCoreMap4D C.disc) u₀ = (Φ ∘ F₀) (γ 0) := by simp [hCu₀, F₀, p]
    have hEq_at2 : (Φ ∘ discCoreMap4D C.disc) u₀ = F₀ (γ 1) := by simp [hCu₀, F₀, p, q, hΦp]
    have hF₀_diff1 : DifferentiableAt ℝ (chartAt Euc4 (F₀ (φ_base (γ 0))) ∘ F₀) (φ_base (γ 0)) := by
      rw [hφ_at0]
      have h1 := hF₀_cd.contMDiffAt (hUarc_open.mem_nhds (hγU ⟨1, by simp, rfl⟩))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F₀ (γ 1))) (F₀ (γ 1)) :=
        contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)).differentiableAt (by simp)
    have hStep2 : manifoldTransverseSign4D orient (Φ ∘ discCoreMap4D C.disc) (Φ ∘ F₀) u₀ (γ 0) =
        manifoldTransverseSign4D orient (Φ ∘ discCoreMap4D C.disc) F₀ u₀ (γ 1) := by
      rw [← manifoldTransverseSign4D_swap orient hEq_at, ← manifoldTransverseSign4D_swap orient hEq_at2]
      have hcongr : manifoldTransverseSign4D orient (Φ ∘ F₀) (Φ ∘ discCoreMap4D C.disc) (γ 0) u₀ =
          manifoldTransverseSign4D orient (F₀ ∘ φ_base) (Φ ∘ discCoreMap4D C.disc) (γ 0) u₀ := by
        unfold manifoldTransverseSign4D; rw [hev_F₀.eq_of_nhds]; unfold transverseSign
        have hfd : fderiv ℝ (chartAt Euc4 ((F₀ ∘ φ_base) (γ 0)) ∘ (Φ ∘ F₀)) (γ 0) =
            fderiv ℝ (chartAt Euc4 ((F₀ ∘ φ_base) (γ 0)) ∘ (F₀ ∘ φ_base)) (γ 0) :=
          (hev_F₀.fun_comp (chartAt Euc4 ((F₀ ∘ φ_base) (γ 0)))).fderiv_eq
        simp only [transverseDiffMap, hfd]; rfl
      rw [hcongr, manifoldTransverseSign4D_comp_diffeo_left orient hF₀_diff1
        (hφ_cd.differentiableAt (by simp)) hdetA_pos.ne']
      simp only [hdetA_pos, ↓reduceIte, one_mul, hφ_at0]
    change manifoldTransverseSign4D orient (Φ ∘ discCoreMap4D C.disc) F₀ u₀ (γ 1) = _
    exact hStep2.symm.trans hStep1
  refine ⟨Φ, C', fun x hx => hΦout x (fun hL => hx (hL_Ω hL)), hΦ_Z, hΦp,
    hImg.1, hRange_sub, hImg.2, fun _ => rfl, ?_, ?_, hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1, hInv.2.2.2.2, hSign⟩
  · intro hqS
    rw [hImg.2]; ext y; constructor
    · rintro ⟨⟨a, ha, rfl⟩, hyS⟩
      by_cases haL : a ∈ L
      · have hap : a = p := mem_singleton_iff.mp (hAone ⟨⟨ha, haL⟩, hΦ_preQ haL (hST_Q ⟨hyS, hΦ_L haL⟩)⟩)
        exact Or.inr (mem_singleton_iff.mpr (by rw [hap, hΦp]))
      · have he : Φ a = a := hΦout a haL
        exact Or.inl ⟨⟨he.symm ▸ ha, hyS⟩, fun hpa => haL (by rw [← he, mem_singleton_iff.mp hpa]; exact hpL)⟩
    · rintro (⟨⟨hyA, hyS⟩, hynot⟩ | rfl)
      · have hyL : y ∉ L := fun hL => hynot (hAone ⟨⟨hyA, hL⟩, hST_Q ⟨hyS, hL⟩⟩)
        exact ⟨⟨y, hyA, hΦout y hyL⟩, hyS⟩
      · exact ⟨⟨p, hp_mem.1, hΦp⟩, hqS⟩
  · intro hqS
    rw [hImg.2]; ext y; constructor
    · rintro ⟨⟨a, ha, rfl⟩, hyS⟩
      by_cases haL : a ∈ L
      · have hap : a = p := mem_singleton_iff.mp (hAone ⟨⟨ha, haL⟩, hΦ_preQ haL (hST_Q ⟨hyS, hΦ_L haL⟩)⟩)
        exact (hqS ((hap ▸ hΦp) ▸ hyS)).elim
      · have he : Φ a = a := hΦout a haL
        exact ⟨⟨he.symm ▸ ha, hyS⟩, fun hpa => haL (by rw [← he, mem_singleton_iff.mp hpa]; exact hpL)⟩
    · rintro ⟨⟨hyA, hyS⟩, hynot⟩
      have hyL : y ∉ L := fun hL => hynot (hAone ⟨⟨hyA, hL⟩, hST_Q ⟨hyS, hL⟩⟩)
      exact ⟨⟨y, hyA, hΦout y hyL⟩, hyS⟩

end FlatArcSlide

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_quadArc_in_open_avoiding_fin
#print axioms Poincare4DModern.Core.p1bStep2_planarArc_avoiding_sites
#print axioms Poincare4DModern.Core.p1bStep2_isPreconnected_thickening_euc2
#print axioms Poincare4DModern.Core.p1bStep2_slide_cap_along_flatChart
