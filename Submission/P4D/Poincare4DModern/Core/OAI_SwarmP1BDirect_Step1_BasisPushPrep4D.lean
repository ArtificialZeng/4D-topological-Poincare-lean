import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_FlatBaseTr4D
import Submission.P4D.Poincare4DModern.Core.OAIBasisFramedTransport4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 — Zero-Hop Push-Off From `step1_surfaceBasisCoreSet S_B`
(`OAI_SwarmP1BDirect_Step1_BasisPush4D`)

Given a surface stage `S_B : SmoothModelSurfaceStage4D b_B`, a finite family of smooth 2D maps
`α : Fin N → Euc2 → M` (e.g. `discCoreMap4D (C i).disc`), a finite point set `P_dp : Set M`, and
a closed protected set `Z_prot : Set M` disjoint from `⋃ l, S_B.torusMap l '' modelPuncturedTorus4DInt`
such that `A₀ := (⋃ i, α i '' ClosedD2) ∪ P_dp` avoids the `t = 1` attaching circles of `S_B`:
constructs a **SINGLE global `SmoothDiffeo4D M` `Φ`** supported strictly inside
`(⋃ l, S_B.torusMap l '' modelPuncturedTorus4DInt) \ Z_prot` (0-hop!) such that
`Φ '' A₀` is **100% DISJOINT** from `step1_surfaceBasisCoreSet S_B`!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators RealInnerProductSpace
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Basis-Chart Geometry & Bent Radial Exit Arcs -/

section BasisChartGeom

def step1_basisDom4D : Set Euc4 :=
  {z : Euc4 | 3 / 4 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}

lemma step1_isOpen_basisDom4D : IsOpen step1_basisDom4D :=
  (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
    ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const))

lemma step1_basisDom4D_sub_transportDom : step1_basisDom4D ⊆ basisFramedTransportDom := by
  intro z ⟨hlo, hhi, hw⟩
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · unfold basisFramedT; rw [abs_lt]; constructor <;> linarith
  · exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 0).trans_lt hw).trans (by norm_num)
  · exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 1).trans_lt hw).trans (by norm_num)

lemma step1_basisDom4D_absT_lt1 {z : Euc4} (hz : z ∈ step1_basisDom4D) : |basisFramedT z| < 1 := by
  unfold basisFramedT; rw [abs_lt]; constructor <;> linarith [hz.1, hz.2.1]

lemma step1_basisFramedTransport4D_mem_torusInt (side : Bool) {z : Euc4}
    (hz : z ∈ step1_basisDom4D) :
    basisFramedTransport4D side z ∈ modelPuncturedTorus4DInt := by
  have hdom := step1_basisDom4D_sub_transportDom hz
  have ht := step1_basisDom4D_absT_lt1 hz
  have hθ : ‖basisFramedTheta side z‖ = 1 := by
    cases side; exact basisFramedDirection_norm hdom; exact basisFramedCrossAngle_norm z
  have hφ : ‖basisFramedPhi side z‖ = 1 := by
    cases side; exact basisFramedCrossAngle_norm z; exact basisFramedDirection_norm hdom
  have hp : 1 ≤ ‖basisFramedCrossAngle z - torusBaseE0‖ := by
    have h := PiLp.norm_apply_le (basisFramedCrossAngle z - torusBaseE0) (0 : Fin 2)
    rw [Real.norm_eq_abs] at h
    have hcoord : (basisFramedCrossAngle z - torusBaseE0) 0 < -1 := by
      simp [torusBaseE0]; linarith [basisFramedCrossAngle_coord0_lt_zero hdom]
    exact (show 1 ≤ |(basisFramedCrossAngle z - torusBaseE0) 0| from by
      rw [abs_of_neg (by linarith)]; linarith).trans h
  have hdist : (1 / 16 : ℝ) < ‖basisFramedTheta side z - torusBaseE0‖ ^ 2 +
      ‖basisFramedPhi side z - torusBaseE0‖ ^ 2 := by
    cases side
    · change _ < ‖basisFramedDirection z - torusBaseE0‖ ^ 2 + ‖basisFramedCrossAngle z - torusBaseE0‖ ^ 2
      nlinarith [sq_nonneg ‖basisFramedDirection z - torusBaseE0‖]
    · change _ < ‖basisFramedCrossAngle z - torusBaseE0‖ ^ 2 + ‖basisFramedDirection z - torusBaseE0‖ ^ 2
      nlinarith [sq_nonneg ‖basisFramedDirection z - torusBaseE0‖]
  have hv_lt : ‖basisFramedV side z‖ < 1 := by
    unfold basisFramedV
    rw [norm_smul, Real.norm_eq_abs, basisFramedSign_abs, one_mul]
    have hsq := basisNormalRect_norm_sq (basisFramedT z) ((euc4ToEuc2Prod z).2 1)
    have ht2 : basisFramedT z ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (basisFramedT z)]
    have hc : 0 < Real.cos ((euc4ToEuc2Prod z).2 1 / 8) :=
      basisNormalRect_cos_pos (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 1).trans_lt hz.2.2).trans (by norm_num))
    have hlt : basisFramedT z ^ 2 * Real.cos ((euc4ToEuc2Prod z).2 1 / 8) ^ 2 < Real.cos ((euc4ToEuc2Prod z).2 1 / 8) ^ 2 :=
      mul_lt_of_lt_one_left (sq_pos_of_pos hc) ht2
    nlinarith [Real.cos_sq_add_sin_sq ((euc4ToEuc2Prod z).2 1 / 8), norm_nonneg (basisNormalRect (basisFramedT z) ((euc4ToEuc2Prod z).2 1))]
  exact ⟨((⟨basisFramedTheta side z, mem_sphere_zero_iff_norm.mpr hθ⟩,
      ⟨basisFramedPhi side z, mem_sphere_zero_iff_norm.mpr hφ⟩),
    ⟨basisFramedV side z, mem_closedBall_zero_iff.mpr hv_lt.le⟩),
      ⟨hdist, mem_ball_zero_iff.mpr hv_lt⟩, rfl⟩

lemma step1_basisFramedTransport4D_hit_core_iff
    {K : Set M} {b_B : FramedDiskBoundary M K}
    (S_B : SmoothModelSurfaceStage4D b_B) (l : Fin S_B.toThickened.genus) (side : Bool)
    {z : Euc4} (hz : z ∈ step1_basisDom4D) :
    S_B.torusMap l (basisFramedTransport4D side z) ∈ Set.range (basisCoreTransport S_B l side) ↔
      (euc4ToEuc2Prod z).2 = 0 ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 := by
  constructor
  · rintro ⟨p, hpEq⟩
    have hmem1 : basisFramedTransport4D side z ∈ modelPuncturedTorus4D :=
      basisFramedTransport4D_mem_torus side (step1_basisDom4D_sub_transportDom hz) (step1_basisDom4D_absT_lt1 hz).le
    have hEq := S_B.injOn_torus l (basisCoreModelPoint_mem side p) hmem1 hpEq
    let z_p : Euc4 := euc2ProdToEuc4 ((1 - (p.2 : ℝ) / 4) • p.1.1, 0)
    have hzp_dom : z_p ∈ basisFramedTransportDom := by
      have hn : ‖(euc4ToEuc2Prod z_p).1‖ = 1 - (p.2 : ℝ) / 4 := by
        dsimp [z_p]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith [p.2.2.2]), mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
      have ht : basisFramedT z_p = (p.2 : ℝ) := by unfold basisFramedT; rw [hn]; ring
      refine ⟨by linarith [p.2.2.2], ?_, ?_, ?_⟩
      · rw [ht, abs_lt]; constructor <;> linarith [p.2.2.1, p.2.2.2]
      · simp [z_p]
      · simp [z_p]
    have hzp_eq : basisFramedTransport4D side z_p = basisFramedTransport4D side z :=
      (basisFramedTransport_at_core side p).trans hEq
    have hzEq : z_p = z := basisFramedTransport4D_injOn side hzp_dom (step1_basisDom4D_sub_transportDom hz) hzp_eq
    rw [← hzEq]
    refine ⟨by simp [z_p], ?_⟩
    dsimp [z_p]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith [p.2.2.2]), mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
    linarith [p.2.2.1]
  · rintro ⟨hw0, hle1⟩
    have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    let dir : BoundaryS1 := ⟨‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne'])⟩
    let t : BasisCoreTime := ⟨basisFramedT z, ⟨by unfold basisFramedT; linarith, by unfold basisFramedT; linarith [hz.1]⟩⟩
    refine ⟨(dir, t), ?_⟩
    unfold basisCoreTransport
    rw [← basisFramedTransport_at_core side (dir, t)]
    congr 2
    have h1 : (1 - (t : ℝ) / 4) • dir.1 = (euc4ToEuc2Prod z).1 := by
      dsimp [dir, t, basisFramedT]
      rw [show (1 - 4 * (1 - ‖(euc4ToEuc2Prod z).1‖) / 4) = ‖(euc4ToEuc2Prod z).1‖ by ring,
        smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    rw [h1, ← hw0, euc2ProdToEuc4_euc4ToEuc2Prod]

lemma step1_basisFramedTransport4D_zero_ne_otherSide
    {K : Set M} {b_B : FramedDiskBoundary M K}
    (S_B : SmoothModelSurfaceStage4D b_B) (l : Fin S_B.toThickened.genus) (side : Bool)
    {u : Euc2} (hlo : 3 / 4 < ‖u‖) (hhi : ‖u‖ < 5 / 4) (hne : ‖u‖⁻¹ • u ≠ torusAntiE0) :
    S_B.torusMap l (basisFramedTransport4D side (euc2ProdToEuc4 (u, 0))) ∉
      Set.range (basisCoreTransport S_B l (!side)) := by
  rintro ⟨p, hpEq⟩
  let z : Euc4 := euc2ProdToEuc4 (u, 0)
  have hz : z ∈ step1_basisDom4D := ⟨by simpa [z] using hlo, by simpa [z] using hhi, by simp [z]⟩
  have hmem1 : basisFramedTransport4D side z ∈ modelPuncturedTorus4D :=
    basisFramedTransport4D_mem_torus side (step1_basisDom4D_sub_transportDom hz) (step1_basisDom4D_absT_lt1 hz).le
  have hEq := S_B.injOn_torus l (basisCoreModelPoint_mem (!side) p) hmem1 hpEq
  have hinv1 := basisCoreModelPoint_inv (!side) p
  have hinv2 := basisFramedTransport_inverseCoords side (step1_basisDom4D_sub_transportDom hz)
  have hdir : basisFramedDirection z = ‖u‖⁻¹ • u := by simp [basisFramedDirection, z]
  cases side
  · have hθ := congrArg torusThickInvTheta hEq
    rw [hinv1.1, hinv2.2.1] at hθ
    simp only [Bool.not_false, basisCoreAngles, basisCoreAntipode, basisFramedTheta, Bool.false_eq_true, ↓reduceIte, hdir] at hθ
    exact hne hθ.symm
  · have hφ := congrArg torusThickInvPhi hEq
    rw [hinv1.2.1, hinv2.2.2.1] at hφ
    simp only [Bool.not_true, basisCoreAngles, basisCoreAntipode, basisFramedPhi, ↓reduceIte, hdir] at hφ
    exact hne hφ.symm

lemma step1_exists_radial_basis_exit_arc
    {u₀ : Euc2} (hlo : 3 / 4 < ‖u₀‖) (hhi : ‖u₀‖ < 1) (hne : ‖u₀‖⁻¹ • u₀ ≠ torusAntiE0)
    {B : Set Euc2} (hB : B.Finite) (hu₀B : u₀ ∉ B) (hB_le1 : ∀ u ∈ B, ‖u‖ ≤ 1) :
    ∃ γ : ℝ → Euc2,
      ContDiff ℝ ∞ γ ∧
      Function.Injective γ ∧
      (∀ s, deriv γ s ≠ 0) ∧
      γ 0 = u₀ ∧
      ‖γ 1‖ = 17 / 16 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, 3 / 4 < ‖γ s‖ ∧ ‖γ s‖ < 5 / 4 ∧ ‖γ s‖⁻¹ • γ s ≠ torusAntiE0 ∧ γ s ∉ B) ∧
      ∃ t_bdy ∈ Set.Ioo (0 : ℝ) 1,
        (∀ s ∈ Set.Icc (0 : ℝ) t_bdy, ‖γ s‖ ≤ 1) ∧
        (∀ s ∈ Set.Ioc t_bdy 1, 1 < ‖γ s‖) := by
  let r₀ : ℝ := ‖u₀‖
  have hr₀_pos : 0 < r₀ := by linarith
  have hanti : ‖torusAntiE0‖ = 1 := by
    have : ‖torusAntiE0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusAntiE0]
    nlinarith [norm_nonneg torusAntiE0]
  have he_ex : ∃ e : Euc2, ‖e‖ = 1 ∧ r₀ • e = u₀ ∧ ⟪e, torusAntiE0⟫ < 1 := by
    let e0 : Euc2 := r₀⁻¹ • u₀
    have he0_norm : ‖e0‖ = 1 := by
      dsimp [e0]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, inv_mul_cancel₀ hr₀_pos.ne']
    have hre0 : r₀ • e0 = u₀ := by dsimp [e0]; rw [smul_smul, mul_inv_cancel₀ hr₀_pos.ne', one_smul]
    have hdot0 : ⟪e0, torusAntiE0⟫ < 1 := by
      have hnorm_sq : 0 < ‖e0 - torusAntiE0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      have hexp : ‖e0 - torusAntiE0‖ ^ 2 = ‖e0‖ ^ 2 - 2 * ⟪e0, torusAntiE0⟫ + ‖torusAntiE0‖ ^ 2 := norm_sub_sq_real e0 torusAntiE0
      rw [he0_norm, hanti] at hexp; linarith
    exact ⟨e0, he0_norm, hre0, hdot0⟩
  obtain ⟨e, he_norm, hre, hdot_lt⟩ := he_ex
  let ep : Euc2 := rotAngle2D (Real.pi / 2) e
  have hep_norm : ‖ep‖ = 1 := by dsimp [ep]; rw [norm_rotAngle2D, he_norm]
  have hinner_ep : ⟪e, ep⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [ep, rotAngle2D, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hinner_e : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm]; norm_num
  have hinner_ep_ep : ⟪ep, ep⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hep_norm]; norm_num
  let δ_c : ℝ := min (min (1 / 16) ((17 / 16 - r₀) / 4)) (1 - ⟪e, torusAntiE0⟫)
  have hδc_pos : 0 < δ_c := lt_min (lt_min (by norm_num) (by linarith)) (by linarith)
  let γc : ℝ → ℝ → Euc2 := fun c s => ((1 - s) * r₀ + s * (17 / 16 : ℝ)) • e + (c * s * (1 - s)) • ep
  have hsmul_in : ∀ (a : ℝ) (v w : Euc2), ⟪a • v, w⟫ = a * ⟪v, w⟫ := fun a v w => real_inner_smul_left v w a
  have hsmul_inR : ∀ (a : ℝ) (v w : Euc2), ⟪v, a • w⟫ = a * ⟪v, w⟫ := fun a v w => real_inner_smul_right v w a
  let BadC : Set ℝ := {c ∈ Set.Ioo (0 : ℝ) δ_c | ∃ s ∈ Set.Icc (0 : ℝ) 1, γc c s ∈ B}
  have hBadC_fin : BadC.Finite := by
    let φ : Euc2 → ℝ := fun u =>
      let s := (⟪u, e⟫ - r₀) / (17 / 16 - r₀)
      ⟪u, ep⟫ / (s * (1 - s))
    refine (hB.image φ).subset ?_
    rintro c ⟨⟨_, _⟩, s, hs, hγB⟩
    refine ⟨γc c s, hγB, ?_⟩
    have hlin : ⟪γc c s, e⟫ = (1 - s) * r₀ + s * (17 / 16 : ℝ) := by
      dsimp [γc]; rw [inner_add_left, hsmul_in, hsmul_in, hinner_e, real_inner_comm, hinner_ep]; ring
    have hperp : ⟪γc c s, ep⟫ = c * s * (1 - s) := by
      dsimp [γc]; rw [inner_add_left, hsmul_in, hsmul_in, hinner_ep, hinner_ep_ep]; ring
    have hs_eq : (⟪γc c s, e⟫ - r₀) / (17 / 16 - r₀) = s := by
      have hden : (17 / 16 : ℝ) - r₀ ≠ 0 := by linarith
      rw [hlin, div_eq_iff hden]; ring
    have hs0 : s ≠ 0 := by
      intro h0; subst h0
      have : γc c 0 = u₀ := by dsimp [γc]; simp [hre]
      exact hu₀B (this ▸ hγB)
    have hs1 : s ≠ 1 := by
      intro h1; subst h1
      have hn : ‖γc c 1‖ = 17 / 16 := by dsimp [γc]; simp [norm_smul, he_norm]
      have hle := hB_le1 _ hγB; rw [hn] at hle; norm_num at hle
    dsimp [φ]; rw [hs_eq, hperp]
    have hprod : s * (1 - s) ≠ 0 := mul_ne_zero hs0 (sub_ne_zero.mpr hs1.symm)
    field_simp [hprod]
  obtain ⟨c, hc_mem, hc_notBad⟩ := ((Set.Ioo_infinite hδc_pos).sdiff hBadC_fin).nonempty
  have hc0 : 0 < c := hc_mem.1
  have hc_lt1 : c < 1 / 16 := hc_mem.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hc_lt2 : c < (17 / 16 - r₀) / 4 := hc_mem.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hc_lt3 : c < 1 - ⟪e, torusAntiE0⟫ := hc_mem.2.trans_le (min_le_right _ _)
  let γ := γc c
  have hγ_cd : ContDiff ℝ ∞ γ := by
    have ha : ContDiff ℝ ∞ (fun s : ℝ => (1 - s) * r₀ + s * (17 / 16 : ℝ)) :=
      ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)
    have hb : ContDiff ℝ ∞ (fun s : ℝ => c * s * (1 - s)) :=
      (contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)
    exact (ha.smul contDiff_const).add (hb.smul contDiff_const)
  have hγ_dot_e : ∀ s : ℝ, ⟪γ s, e⟫ = (1 - s) * r₀ + s * (17 / 16 : ℝ) := fun s => by
    dsimp [γ, γc]; rw [inner_add_left, hsmul_in, hsmul_in, hinner_e, real_inner_comm, hinner_ep]; ring
  have hγ_norm_sq : ∀ s : ℝ, ‖γ s‖ ^ 2 = ((1 - s) * r₀ + s * (17 / 16 : ℝ)) ^ 2 + (c * s * (1 - s)) ^ 2 := fun s => by
    dsimp [γ, γc]; rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he_norm, hep_norm,
      mul_one, mul_one, sq_abs, sq_abs, hsmul_in, hsmul_inR, hinner_ep]; ring
  have hγ_inj : Function.Injective γ := fun s₁ s₂ hEq => by
    have h1 := congrArg (fun u => ⟪u, e⟫) hEq
    rw [hγ_dot_e, hγ_dot_e] at h1; nlinarith [hhi]
  have h1sub : ∀ s : ℝ, HasDerivAt (fun t : ℝ => 1 - t) (-1) s := fun s => by
    simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
  have hγ_imm : ∀ s : ℝ, deriv γ s ≠ 0 := fun s h0 => by
    have ha : HasDerivAt (fun t : ℝ => (1 - t) * r₀ + t * (17 / 16 : ℝ)) (17 / 16 - r₀) s :=
      (((h1sub s).mul_const r₀).add ((hasDerivAt_id s).mul_const (17 / 16 : ℝ))).congr_deriv (by ring)
    have hb : HasDerivAt (fun t : ℝ => c * t * (1 - t)) (c * (1 - 2 * s)) s := by
      have hc1 : HasDerivAt (fun t : ℝ => c * t) c s := by simpa using (hasDerivAt_id s).const_mul c
      exact (hc1.mul (h1sub s)).congr_deriv (by ring)
    have hd : HasDerivAt γ ((17 / 16 - r₀) • e + (c * (1 - 2 * s)) • ep) s :=
      (ha.smul_const e).add (hb.smul_const ep)
    rw [hd.deriv] at h0
    have hdot := congrArg (fun u => ⟪u, e⟫) h0
    rw [inner_add_left, hsmul_in, hsmul_in, hinner_e, real_inner_comm, hinner_ep, inner_zero_left] at hdot
    linarith
  have hγ0 : γ 0 = u₀ := by dsimp [γ, γc]; simp [hre]
  have hγ1 : ‖γ 1‖ = 17 / 16 := by dsimp [γ, γc]; simp [norm_smul, he_norm]
  have hγ_s_props : ∀ s ∈ Set.Icc (0 : ℝ) 1, 3 / 4 < ‖γ s‖ ∧ ‖γ s‖ < 5 / 4 ∧ ‖γ s‖⁻¹ • γ s ≠ torusAntiE0 ∧ γ s ∉ B := fun s hs => by
    have ha_ge : r₀ ≤ (1 - s) * r₀ + s * (17 / 16 : ℝ) := by nlinarith [hs.1, hs.2, hhi]
    have ha_le : (1 - s) * r₀ + s * (17 / 16 : ℝ) ≤ 17 / 16 := by nlinarith [hs.1, hs.2, hhi]
    have hb_le : |c * s * (1 - s)| ≤ c / 4 := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hc0.le hs.1) (by linarith [hs.2]))]
      nlinarith [sq_nonneg (s - 1 / 2), hc0]
    have hnsq := hγ_norm_sq s
    have hge_a : (1 - s) * r₀ + s * (17 / 16 : ℝ) ≤ ‖γ s‖ := by
      have : ((1 - s) * r₀ + s * (17 / 16 : ℝ)) ^ 2 ≤ ‖γ s‖ ^ 2 := by nlinarith [sq_nonneg (c * s * (1 - s))]
      nlinarith [norm_nonneg (γ s)]
    have hlo' : 3 / 4 < ‖γ s‖ := by linarith
    have hhi' : ‖γ s‖ < 5 / 4 := by
      have hb2 : (c * s * (1 - s)) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (c * s * (1 - s)), hb_le, hc_lt1]
      nlinarith [norm_nonneg (γ s)]
    have hne_anti : ‖γ s‖⁻¹ • γ s ≠ torusAntiE0 := fun hEq => by
      have hdot1 : ⟪‖γ s‖⁻¹ • γ s, torusAntiE0⟫ = 1 := by rw [hEq, real_inner_self_eq_norm_sq, hanti]; norm_num
      have hdot_le : ⟪γ s, torusAntiE0⟫ < ‖γ s‖ := by
        dsimp [γ, γc]; rw [inner_add_left, hsmul_in, hsmul_in]
        have hcs : |⟪ep, torusAntiE0⟫| ≤ 1 := by
          have := abs_real_inner_le_norm ep torusAntiE0; rw [hep_norm, hanti, mul_one] at this; exact this
        have hterm2 : (c * s * (1 - s)) * ⟪ep, torusAntiE0⟫ ≤ c / 4 := by
          have h1 : (c * s * (1 - s)) * ⟪ep, torusAntiE0⟫ ≤ |c * s * (1 - s)| * |⟪ep, torusAntiE0⟫| := by
            rw [← abs_mul]; exact le_abs_self _
          nlinarith only [abs_nonneg (c * s * (1 - s)), hb_le, hcs, hc0, h1]
        have hlt_a : ((1 - s) * r₀ + s * (17 / 16 : ℝ)) * (1 - ⟪e, torusAntiE0⟫) > c / 4 := by
          have h34 : 3 / 4 < (1 - s) * r₀ + s * (17 / 16 : ℝ) := by linarith [hlo, ha_ge]
          nlinarith only [h34, hc_lt3, hdot_lt, hc0]
        linarith only [hge_a, hterm2, hlt_a]
      rw [hsmul_in] at hdot1
      have hpos : 0 < ‖γ s‖ := by linarith
      have : ⟪γ s, torusAntiE0⟫ = ‖γ s‖ := by
        have := congrArg (‖γ s‖ * ·) hdot1
        simpa [← mul_assoc, mul_inv_cancel₀ hpos.ne'] using this
      linarith
    have hnotB : γ s ∉ B := fun hmem => hc_notBad ⟨hc_mem, s, hs, hmem⟩
    exact ⟨hlo', hhi', hne_anti, hnotB⟩
  -- Strict monotonicity of `s ↦ ‖γ s‖ ^ 2` on `[0, 1]` yields unique `t_bdy ∈ (0, 1)`!
  have hmono : StrictMonoOn (fun s : ℝ => ‖γ s‖ ^ 2) (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (hγ_cd.continuous.norm.pow 2).continuousOn fun s hs => ?_
    have hfd : HasDerivAt (fun t : ℝ => ‖γ t‖ ^ 2)
        (2 * ((1 - s) * r₀ + s * (17 / 16 : ℝ)) * (17 / 16 - r₀) + 2 * (c * s * (1 - s)) * (c * (1 - 2 * s))) s := by
      have heq : (fun t : ℝ => ‖γ t‖ ^ 2) = fun t => ((1 - t) * r₀ + t * (17 / 16 : ℝ)) ^ 2 + (c * t * (1 - t)) ^ 2 :=
        funext hγ_norm_sq
      rw [heq]
      have ha : HasDerivAt (fun t : ℝ => (1 - t) * r₀ + t * (17 / 16 : ℝ)) (17 / 16 - r₀) s :=
        (((h1sub s).mul_const r₀).add ((hasDerivAt_id s).mul_const (17 / 16 : ℝ))).congr_deriv (by ring)
      have hb : HasDerivAt (fun t : ℝ => c * t * (1 - t)) (c * (1 - 2 * s)) s := by
        have hc1 : HasDerivAt (fun t : ℝ => c * t) c s := by simpa using (hasDerivAt_id s).const_mul c
        exact (hc1.mul (h1sub s)).congr_deriv (by ring)
      exact ((ha.pow 2).add (hb.pow 2)).congr_deriv (by ring)
    rw [hfd.deriv]
    rw [interior_Icc] at hs
    have ha_ge : 3 / 4 < (1 - s) * r₀ + s * (17 / 16 : ℝ) := by nlinarith only [hs.1, hs.2, hlo, hhi]
    have hb_ge : 0 ≤ c * s * (1 - s) := mul_nonneg (mul_nonneg hc0.le hs.1.le) (by linarith [hs.2])
    have hb_le : c * s * (1 - s) ≤ c / 4 := by nlinarith only [sq_nonneg (s - 1 / 2), hc0]
    have hc1 : -c ≤ c * (1 - 2 * s) := by
      have h1 : -(1 : ℝ) ≤ 1 - 2 * s := by linarith [hs.2]
      nlinarith only [hc0, h1]
    have hbd : -(c ^ 2 / 4) ≤ (c * s * (1 - s)) * (c * (1 - 2 * s)) := by nlinarith only [hb_ge, hb_le, hc0, hc1]
    have hstep : c ^ 2 / 4 < (3 / 4) * (17 / 16 - r₀) := by nlinarith only [hc0, hc_lt1, hc_lt2, hhi]
    nlinarith only [ha_ge, hbd, hstep, hhi]
  have h1_mem : (1 : ℝ) ∈ (fun s : ℝ => ‖γ s‖ ^ 2) '' Set.Icc 0 1 := by
    refine intermediate_value_Icc zero_le_one (hγ_cd.continuous.norm.pow 2).continuousOn ⟨?_, ?_⟩
    · change ‖γ 0‖ ^ 2 ≤ 1; rw [hγ0]; nlinarith only [norm_nonneg u₀, hhi]
    · change 1 ≤ ‖γ 1‖ ^ 2; rw [hγ1]; norm_num
  rcases h1_mem with ⟨t_bdy, ht_mem, ht_eq⟩
  have ht0 : 0 < t_bdy := lt_of_le_of_ne ht_mem.1 fun h => by
    have h0 : ‖γ 0‖ ^ 2 = 1 := by simpa [← h] using ht_eq
    rw [hγ0] at h0; nlinarith only [norm_nonneg u₀, hhi, h0]
  have ht1 : t_bdy < 1 := lt_of_le_of_ne ht_mem.2 fun h => by
    have h1 : ‖γ 1‖ ^ 2 = 1 := by simpa [h] using ht_eq
    rw [hγ1] at h1; norm_num at h1
  refine ⟨γ, hγ_cd, hγ_inj, hγ_imm, hγ0, hγ1, hγ_s_props, t_bdy, ⟨ht0, ht1⟩, fun s hs => ?_, fun s hs => ?_⟩
  · have hle : ‖γ s‖ ^ 2 ≤ 1 := by
      rw [← ht_eq]; exact hmono.monotoneOn ⟨hs.1, hs.2.trans ht1.le⟩ ht_mem hs.2
    nlinarith only [norm_nonneg (γ s), hle]
  · have hlt : 1 < ‖γ s‖ ^ 2 := by
      rw [← ht_eq]; exact hmono ht_mem ⟨ht0.le.trans hs.1.le, hs.2⟩ hs.1
    nlinarith only [norm_nonneg (γ s), hlt]

end BasisChartGeom

/-! ## Section 2 — Single-Side Transversality & Crossing Push-Off -/

section SingleBasisSide

private lemma step1_basis_bump_shift_is_diffeo
    {χ : Euc4 → ℝ} {K_g : Set Euc4}
    (hχ_cd : ContDiff ℝ ∞ χ) (hKg_cpt : IsCompact K_g)
    (hχ_out : ∀ z, z ∉ K_g → χ z = 0) :
    ∃ δ_v : ℝ, 0 < δ_v ∧ ∀ v : Euc4, ‖v‖ < δ_v →
      ∃ g_inv : Euc4 → Euc4,
        ContDiff ℝ ∞ g_inv ∧
        (∀ z, g_inv (z + χ z • v) = z) ∧
        (∀ z, g_inv z + χ (g_inv z) • v = z) := by
  have hfd_cont : Continuous (fderiv ℝ χ) := hχ_cd.continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := hKg_cpt.exists_bound_of_continuousOn hfd_cont.continuousOn
  let M_b : ℝ := max 1 B
  have hMb_pos : 0 < M_b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hnorm_le : ∀ z : Euc4, ‖fderiv ℝ χ z‖ ≤ M_b := fun z => by
    by_cases hz : z ∈ K_g
    · exact (hB z hz).trans (le_max_right _ _)
    · have hev : χ =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hKg_cpt.isClosed.isOpen_compl.mem_nhds hz) fun w hw => hχ_out w hw
      rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ)]; simp [hMb_pos.le]
  refine ⟨1 / (2 * M_b), by positivity, fun v hv => ?_⟩
  let g : Euc4 → Euc4 := fun z => z + χ z • v
  have hg_cd : ContDiff ℝ ∞ g := contDiff_id.add (hχ_cd.smul contDiff_const)
  have hlip : ∀ z₁ z₂ : Euc4, ‖(χ z₁ • v) - (χ z₂ • v)‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := fun z₁ z₂ => by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := χ) (s := Set.univ) (C := M_b) (fun x _ => hχ_cd.differentiable (by simp) x)
      (fun x _ => hnorm_le x) convex_univ (mem_univ z₂) (mem_univ z₁)
    rw [Real.norm_eq_abs] at hmv
    have h1 : |χ z₁ - χ z₂| * ‖v‖ ≤ (M_b * ‖z₁ - z₂‖) * (1 / (2 * M_b)) :=
      mul_le_mul hmv hv.le (norm_nonneg v) (by positivity)
    have h2 : (M_b * ‖z₁ - z₂‖) * (1 / (2 * M_b)) = (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by field_simp [hMb_pos.ne']
    linarith only [h1, h2]
  have hinj : Function.Injective g := fun z₁ z₂ hEq => by
    have hsub : z₁ - z₂ = (χ z₂ • v) - (χ z₁ • v) :=
      sub_eq_sub_iff_add_eq_add.mpr (by simpa [g, add_comm] using hEq)
    have hn : ‖z₁ - z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
      calc ‖z₁ - z₂‖ = ‖(χ z₂ • v) - (χ z₁ • v)‖ := by rw [hsub]
        _ ≤ (1 / 2 : ℝ) * ‖z₂ - z₁‖ := hlip z₂ z₁
        _ = (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by rw [norm_sub_rev]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith only [hn, norm_nonneg (z₁ - z₂)]))
  have hsurj : Function.Surjective g := fun y => by
    let T : Euc4 → Euc4 := fun z => y - χ z • v
    have hT_contr : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) T :=
      ⟨show (1 / 2 : ℝ) < 1 by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ => by
        change dist (y - χ z₁ • v) (y - χ z₂ • v) ≤ (1 / 2 : ℝ) * dist z₁ z₂
        rw [dist_eq_norm, dist_eq_norm, show (y - χ z₁ • v) - (y - χ z₂ • v) = (χ z₂ • v) - (χ z₁ • v) by abel]
        exact (hlip z₂ z₁).trans (by rw [norm_sub_rev])⟩
    obtain ⟨z, hz_fix, -, -⟩ := hT_contr.exists_fixedPoint 0 (by simp)
    exact ⟨z, by have h2 := congrArg (fun w => w + χ z • v) hz_fix; simpa [T, g, sub_add_cancel] using h2.symm⟩
  have hfd : ∀ z : Euc4, Function.Bijective (fderiv ℝ g z) := fun z => by
    have hfd_inj : Function.Injective (fderiv ℝ g z) := by
      rw [injective_iff_map_eq_zero]; intro ξ hξ
      have hfd_eq : fderiv ℝ g z ξ = ξ + (fderiv ℝ χ z ξ) • v := by
        have h1 : HasFDerivAt (fun w => χ w • v) ((fderiv ℝ χ z).smulRight v) z :=
          (hχ_cd.differentiable (by simp) z).hasFDerivAt.smul_const v
        have h2 : HasFDerivAt g (ContinuousLinearMap.id ℝ Euc4 + (fderiv ℝ χ z).smulRight v) z :=
          (hasFDerivAt_id z).add h1
        rw [h2.fderiv]; rfl
      rw [hfd_eq] at hξ
      have hneg : ξ = -((fderiv ℝ χ z ξ) • v) := eq_neg_of_add_eq_zero_left hξ
      have hnorm_ξ : ‖ξ‖ ≤ (1 / 2 : ℝ) * ‖ξ‖ := by
        calc ‖ξ‖ = ‖(fderiv ℝ χ z ξ) • v‖ := by conv_lhs => rw [hneg]; exact norm_neg _
          _ = ‖fderiv ℝ χ z ξ‖ * ‖v‖ := norm_smul _ _
          _ ≤ (‖fderiv ℝ χ z‖ * ‖ξ‖) * (1 / (2 * M_b)) :=
            mul_le_mul (ContinuousLinearMap.le_opNorm _ _) hv.le (norm_nonneg v) (by positivity)
          _ ≤ (M_b * ‖ξ‖) * (1 / (2 * M_b)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hnorm_le z) (norm_nonneg ξ)) (by positivity)
          _ = (1 / 2 : ℝ) * ‖ξ‖ := by field_simp [hMb_pos.ne']
      exact norm_eq_zero.mp (by linarith only [hnorm_ξ, norm_nonneg ξ])
    exact ⟨hfd_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hfd_inj⟩
  exact exists_global_contDiff_inv_euc4 hg_cd ⟨hinj, hsurj⟩ hfd

private lemma step1_basis_transverse_const_left_ne
    {β : Euc2 → Euc4} {q : Euc4} {x y : Euc2}
    (htr : IsTransverseAt (fun _ : Euc2 => q) β x y) : q ≠ β y := by
  intro hEq; have htop := htr hEq; rw [fderiv_const_apply q] at htop
  have hrange : LinearMap.range (fderiv ℝ β y).toLinearMap = ⊤ := by simpa using htop
  have hle : Module.finrank ℝ Euc4 ≤ Module.finrank ℝ Euc2 := by
    rw [← finrank_top ℝ Euc4, ← hrange]; exact LinearMap.finrank_range_le (fderiv ℝ β y).toLinearMap
  simp [Euc4, Euc2] at hle

private lemma step1_basis_transverse_curve_ne
    {α β : Euc2 → Euc4} {x y : Euc2}
    (hβ_indep : ∀ t : ℝ, β (WithLp.toLp 2 ![y 0, t]) = β y)
    (hβ_diff : DifferentiableAt ℝ β y)
    (htr : IsTransverseAt α β x y) : α x ≠ β y := by
  intro hEq; have htop := htr hEq
  have hker : fderiv ℝ β y (WithLp.toLp 2 ![0, 1]) = 0 := by
    let e1 : Euc2 := WithLp.toLp 2 ![0, 1]
    let c : ℝ → Euc2 := fun t => y + t • e1
    have hc_deriv : HasDerivAt c e1 (0 : ℝ) := by simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const e1).const_add y
    have hc0 : c 0 = y := by simp [c]
    have hcomp : HasDerivAt (β ∘ c) (fderiv ℝ β y e1) 0 := by
      have hfd := hβ_diff.hasFDerivAt; rw [← hc0] at hfd; simpa [hc0] using hfd.comp_hasDerivAt 0 hc_deriv
    have hconst : β ∘ c = fun _ => β y := funext fun t => by
      have hct : c t = WithLp.toLp 2 ![y 0, y 1 + t] := by ext i; fin_cases i <;> simp [c, e1]
      change β (c t) = β y; rw [hct]; exact hβ_indep (y 1 + t)
    exact hcomp.unique (by rw [hconst]; exact hasDerivAt_const 0 (β y))
  have hne0 : (WithLp.toLp 2 ![0, 1] : Euc2) ≠ 0 := fun h => by
    have := congrArg (fun u : Euc2 => u 1) h; norm_num at this
  have hker_pos : 1 ≤ Module.finrank ℝ (LinearMap.ker (fderiv ℝ β y).toLinearMap) := by
    have hne_bot : LinearMap.ker (fderiv ℝ β y).toLinearMap ≠ ⊥ := fun h => by
      have hmem : (WithLp.toLp 2 ![0, 1] : Euc2) ∈ LinearMap.ker (fderiv ℝ β y).toLinearMap := LinearMap.mem_ker.mpr hker
      rw [h] at hmem; exact hne0 hmem
    exact Nat.pos_of_ne_zero fun h0 => hne_bot (Submodule.finrank_eq_zero.mp h0)
  have hrank_add := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ β y).toLinearMap
  have hfin2 : Module.finrank ℝ Euc2 = 2 := by simp [Euc2]
  have hfin4 : Module.finrank ℝ Euc4 = 4 := by simp [Euc4]
  let SA : Submodule ℝ Euc4 := LinearMap.range (fderiv ℝ α x).toLinearMap
  let SB : Submodule ℝ Euc4 := LinearMap.range (fderiv ℝ β y).toLinearMap
  have hrank_b : Module.finrank ℝ SB ≤ 1 := by change Module.finrank ℝ (LinearMap.range (fderiv ℝ β y).toLinearMap) ≤ 1; omega
  have hrank_a : Module.finrank ℝ SA ≤ 2 := by
    change Module.finrank ℝ (LinearMap.range (fderiv ℝ α x).toLinearMap) ≤ 2
    have h := LinearMap.finrank_range_le (fderiv ℝ α x).toLinearMap; omega
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq SA SB
  have hsup_top : SA ⊔ SB = ⊤ := htop
  rw [hsup_top, finrank_top] at hsup; omega

/-- Helper: single bumped translation inside `S_B.torusMap l '' modelPuncturedTorus4DInt \ Z_side`
making `Φ '' A₀` meet `Set.range (basisCoreTransport S_B l side)` in **finitely many** interior
points `3/4 < ‖u‖ < 1` with `‖u‖⁻¹ • u ≠ torusAntiE0`! -/
lemma step1_basis_single_transverse
    {K : Set M} {b_B : FramedDiskBoundary M K}
    (S_B : SmoothModelSurfaceStage4D b_B) (l : Fin S_B.toThickened.genus) (side : Bool)
    {N : ℕ} (α : Fin N → Euc2 → M) (hα_sm : ∀ i, ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (α i))
    (P_dp : Set M) (hPdp_fin : P_dp.Finite)
    (Z_side : Set M) (hZ_closed : IsClosed Z_side)
    (hA_disj_t1 : Disjoint ((⋃ i : Fin N, α i '' ClosedD2) ∪ P_dp)
      (basisCoreTransport S_B l side '' {p : BasisCoreAnnulus | (p.2 : ℝ) = 1}))
    (hHit_disj_Z : Disjoint (((⋃ i : Fin N, α i '' ClosedD2) ∪ P_dp) ∩ Set.range (basisCoreTransport S_B l side)) Z_side) :
    ∃ Φ : SmoothDiffeo4D M,
      (∀ x ∉ S_B.torusMap l '' modelPuncturedTorus4DInt, Φ x = x) ∧
      (∀ x ∈ Z_side, Φ x = x) ∧
      ((Φ '' ((⋃ i : Fin N, α i '' ClosedD2) ∪ P_dp)) ∩ Set.range (basisCoreTransport S_B l side)).Finite ∧
      (∀ y ∈ (Φ '' ((⋃ i : Fin N, α i '' ClosedD2) ∪ P_dp)) ∩ Set.range (basisCoreTransport S_B l side),
        ∃ u : Euc2, 3 / 4 < ‖u‖ ∧ ‖u‖ < 1 ∧ ‖u‖⁻¹ • u ≠ torusAntiE0 ∧
          y = S_B.torusMap l (basisFramedTransport4D side (euc2ProdToEuc4 (u, 0)))) := by
  classical
  let A₀ : Set M := (⋃ i : Fin N, α i '' ClosedD2) ∪ P_dp
  have hA₀_cpt : IsCompact A₀ :=
    (isCompact_iUnion fun i => (isCompact_closedBall (0 : Euc2) 1).image (hα_sm i).continuous).union hPdp_fin.isCompact
  let Ann : Set M := Set.range (basisCoreTransport S_B l side)
  have hAnn_cpt : IsCompact Ann := by
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have : CompactSpace BasisCoreTime := isCompact_iff_compactSpace.mp isCompact_Icc
    exact isCompact_range ((S_B.contMDiffOn_torusMap l).continuousOn.comp_continuous (basisCoreModelPoint_continuous side)
      fun p => S_B.torus_subset_dom l (basisCoreModelPoint_mem side p))
  let F_l : Euc4 → M := S_B.torusMap l ∘ basisFramedTransport4D side
  have hFl_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_l step1_basisDom4D :=
    (S_B.contMDiffOn_torusMap l).comp ((basisFramedTransport4D_contDiffOn side).mono step1_basisDom4D_sub_transportDom).contMDiffOn
      fun z hz => S_B.torus_subset_dom l (basisFramedTransport4D_mem_torus side (step1_basisDom4D_sub_transportDom hz) (step1_basisDom4D_absT_lt1 hz).le)
  have hFl_bij : ∀ z ∈ step1_basisDom4D, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_l z) ∘ F_l) z) := fun z hz => by
    have hdom := step1_basisDom4D_sub_transportDom hz
    have htor := S_B.torus_subset_dom l (basisFramedTransport4D_mem_torus side hdom (step1_basisDom4D_absT_lt1 hz).le)
    have hT_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_l z) ∘ S_B.torusMap l) (basisFramedTransport4D side z) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := F_l z)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (basisFramedTransport4D side z)
        ((S_B.contMDiffOn_torusMap l).contMDiffAt ((S_B.isOpen_torusOpenDom l).mem_nhds htor))
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_l z) ∘ S_B.torusMap l) ∘ basisFramedTransport4D side) z)
    rw [fderiv_comp z ((contMDiffAt_iff_contDiffAt.mp hT_cd).differentiableAt (by simp))
      ((basisFramedTransport4D_contDiffAt side hdom).differentiableAt (by simp))]
    exact (S_B.bij_fderiv_torusMap l _ htor).comp (basisFramedTransport4D_bijective_fderiv side hdom)
  have hFl_inj : Set.InjOn F_l step1_basisDom4D := fun z₁ hz₁ z₂ hz₂ hEq =>
    basisFramedTransport4D_injOn side (step1_basisDom4D_sub_transportDom hz₁) (step1_basisDom4D_sub_transportDom hz₂)
      (S_B.injOn_torus l
        (basisFramedTransport4D_mem_torus side (step1_basisDom4D_sub_transportDom hz₁) (step1_basisDom4D_absT_lt1 hz₁).le)
        (basisFramedTransport4D_mem_torus side (step1_basisDom4D_sub_transportDom hz₂) (step1_basisDom4D_absT_lt1 hz₂).le) hEq)
  let U_l : Set Euc4 := step1_basisDom4D ∩ F_l ⁻¹' Z_sideᶜ
  have hUl_open : IsOpen U_l := hFl_cd.continuousOn.isOpen_inter_preimage step1_isOpen_basisDom4D hZ_closed.isOpen_compl
  -- Compact preimage `K_hits` of `A₀ ∩ Ann` inside `U_l`!
  let K_hits : Set Euc4 := {z : Euc4 | z ∈ step1_basisDom4D ∧ (euc4ToEuc2Prod z).2 = 0 ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ F_l z ∈ A₀}
  have hKhits_sub : K_hits ⊆ U_l := fun z hz =>
    ⟨hz.1, fun hZ => Set.disjoint_left.mp hHit_disj_Z
      ⟨hz.2.2.2, (step1_basisFramedTransport4D_hit_core_iff S_B l side hz.1).mpr ⟨hz.2.1, hz.2.2.1⟩⟩ hZ⟩
  have hKhits_cpt : IsCompact K_hits := by
    -- Compactness via `basisCoreAnnulus`! Every `z ∈ K_hits` has `F_l z ∈ A₀ ∩ Ann`, which avoids `{t = 1}`!
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have : CompactSpace BasisCoreTime := isCompact_iff_compactSpace.mp isCompact_Icc
    let S_hit : Set BasisCoreAnnulus := (basisCoreTransport S_B l side) ⁻¹' A₀
    have hShit_cpt : IsCompact S_hit :=
      (hA₀_cpt.isClosed.preimage ((S_B.contMDiffOn_torusMap l).continuousOn.comp_continuous (basisCoreModelPoint_continuous side)
        fun p => S_B.torus_subset_dom l (basisCoreModelPoint_mem side p))).isCompact
    let g_pre : BasisCoreAnnulus → Euc4 := fun p => euc2ProdToEuc4 ((1 - (p.2 : ℝ) / 4) • p.1.1, 0)
    have hg_cont : Continuous g_pre :=
      euc2ProdToEuc4CLM.continuous.comp
        ((((continuous_const.sub ((continuous_subtype_val.comp continuous_snd).div_const 4)).smul
          (continuous_subtype_val.comp continuous_fst))).prodMk continuous_const)
    have hEq : K_hits = g_pre '' S_hit := by
      ext z; constructor
      · intro hz
        obtain ⟨p, hpEq⟩ := (step1_basisFramedTransport4D_hit_core_iff S_B l side hz.1).mpr ⟨hz.2.1, hz.2.2.1⟩
        have hz_eq : g_pre p = z := by
          have hp_dom : g_pre p ∈ basisFramedTransportDom := by
            have hn : ‖(euc4ToEuc2Prod (g_pre p)).1‖ = 1 - (p.2 : ℝ) / 4 := by
              dsimp [g_pre]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
                abs_of_pos (by linarith [p.2.2.2]), mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
            refine ⟨by linarith [p.2.2.2], by unfold basisFramedT; rw [hn, abs_lt]; constructor <;> linarith [p.2.2.1, p.2.2.2],
              by simp [g_pre], by simp [g_pre]⟩
          exact basisFramedTransport4D_injOn side hp_dom (step1_basisDom4D_sub_transportDom hz.1)
            ((basisFramedTransport_at_core side p).trans (S_B.injOn_torus l (basisCoreModelPoint_mem side p)
              (basisFramedTransport4D_mem_torus side (step1_basisDom4D_sub_transportDom hz.1) (step1_basisDom4D_absT_lt1 hz.1).le) hpEq))
        exact ⟨p, by change basisCoreTransport S_B l side p ∈ A₀; rw [hpEq]; exact hz.2.2.2, hz_eq⟩
      · rintro ⟨p, hpA, rfl⟩
        have hlt1 : (p.2 : ℝ) < 1 := lt_of_le_of_ne p.2.2.2 fun h1 =>
          Set.disjoint_left.mp hA_disj_t1 hpA ⟨p, h1, rfl⟩
        have hn : ‖(euc4ToEuc2Prod (g_pre p)).1‖ = 1 - (p.2 : ℝ) / 4 := by
          dsimp [g_pre]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by linarith [p.2.2.2]), mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
        have hdom : g_pre p ∈ step1_basisDom4D := ⟨by linarith, by linarith [p.2.2.1], by simp [g_pre]⟩
        refine ⟨hdom, by simp [g_pre], by linarith [p.2.2.1], ?_⟩
        change S_B.torusMap l (basisFramedTransport4D side (g_pre p)) ∈ A₀
        rw [basisFramedTransport_at_core side p]; exact hpA
    rw [hEq]; exact hShit_cpt.image hg_cont
  obtain ⟨W_l, inv_l, hWl_open, hKhits_Wl, hWl_Ul, _, hFWl_open, hinvl_cd, hleftl, hrightl⟩ :=
    exists_open_diffeo_of_compact_injOn hUl_open hKhits_cpt hKhits_sub
      (hFl_cd.mono inter_subset_left) (fun z hz => hFl_bij z hz.1)
      (Set.InjOn.mono (hKhits_sub.trans inter_subset_left) hFl_inj)
  have hCov : ∀ z : Euc4, ∃ r > 0, z ∈ K_hits → Metric.closedBall z r ⊆ W_l := fun z => by
    by_cases hz : z ∈ K_hits
    · obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp hWl_open z (hKhits_Wl hz)
      exact ⟨r / 2, half_pos hr0, fun _ => (Metric.closedBall_subset_ball (by linarith)).trans hr_sub⟩
    · exact ⟨1, zero_lt_one, fun h => absurd h hz⟩
  choose r_cov hr_cov_pos hr_cov_sub using hCov
  obtain ⟨s_fin, hs_mem, hs_cov⟩ := hKhits_cpt.elim_nhds_subcover (fun z : Euc4 => Metric.ball z (r_cov z / 6))
    (fun z _ => Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (div_pos (hr_cov_pos z) (by norm_num))))
  let χ : Euc4 → ℝ := fun z => 1 - ∏ k ∈ s_fin, (1 - boxBump4D k (r_cov k) z)
  have hχ_cd : ContDiff ℝ ∞ χ := by
    have hprod_cd : ∀ t : Finset Euc4, ContDiff ℝ ∞ (fun z => ∏ k ∈ t, (1 - boxBump4D k (r_cov k) z)) := fun t => by
      induction t using Finset.induction_on with
      | empty => simpa using (contDiff_const (c := (1 : ℝ)))
      | insert a s ha ih =>
        have heq : (fun z => ∏ k ∈ insert a s, (1 - boxBump4D k (r_cov k) z)) =
            fun z => (1 - boxBump4D a (r_cov a) z) * ∏ k ∈ s, (1 - boxBump4D k (r_cov k) z) :=
          funext fun z => Finset.prod_insert ha
        rw [heq]; exact (contDiff_const.sub (contDiff_boxBump4D a (r_cov a))).mul ih
    exact contDiff_const.sub (hprod_cd s_fin)
  let K_g : Set Euc4 := ⋃ k ∈ s_fin, Metric.closedBall k (r_cov k)
  have hKg_cpt : IsCompact K_g := s_fin.isCompact_biUnion fun k _ => isCompact_closedBall _ _
  have hKg_sub : K_g ⊆ W_l := iUnion₂_subset fun k hk => hr_cov_sub k (hs_mem k hk)
  have hχ_out : ∀ z, z ∉ K_g → χ z = 0 := fun z hz => by
    have hprod : ∏ k ∈ s_fin, (1 - boxBump4D k (r_cov k) z) = 1 :=
      Finset.prod_eq_one fun k hk => by
        rw [boxBump4D_eq_zero_of_not_mem_ball (hr_cov_pos k) fun hb =>
          hz (mem_biUnion hk (Metric.ball_subset_closedBall hb)), sub_zero]
    dsimp only [χ]; rw [hprod]; ring
  let B_core : Set Euc4 := ⋃ k ∈ s_fin, Metric.ball k (r_cov k / 6)
  have hBcore_open : IsOpen B_core := isOpen_biUnion fun k _ => Metric.isOpen_ball
  have hχ_one_core : ∀ z ∈ B_core, χ z = 1 := fun z hz => by
    rcases mem_iUnion₂.mp hz with ⟨k, hk, hzk⟩
    have hbox : boxBump4D k (r_cov k) z = 1 := boxBump4D_eq_one_on_core (hr_cov_pos k) fun i => by
      have hdist : ‖z - k‖ < r_cov k / 6 := by simpa [Metric.mem_ball, dist_eq_norm] using hzk
      have hcoord : |z i - k i| ≤ ‖z - k‖ := by simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (z - k) i
      linarith
    have hprod : ∏ j ∈ s_fin, (1 - boxBump4D j (r_cov j) z) = 0 := Finset.prod_eq_zero hk (by rw [hbox, sub_self])
    dsimp only [χ]; rw [hprod]; ring
  have hχ_bounds : ∀ z : Euc4, 0 ≤ χ z ∧ χ z ≤ 1 := fun z => by
    have hfactor : ∀ k ∈ s_fin, 0 ≤ 1 - boxBump4D k (r_cov k) z ∧ 1 - boxBump4D k (r_cov k) z ≤ 1 := fun k _ => by
      have hb0 : 0 ≤ boxBump4D k (r_cov k) z := by
        unfold boxBump4D
        exact mul_nonneg (mul_nonneg (mul_nonneg (smoothBoxBump1D_bounds _ _ _).1 (smoothBoxBump1D_bounds _ _ _).1)
          (smoothBoxBump1D_bounds _ _ _).1) (smoothBoxBump1D_bounds _ _ _).1
      have hb1 : boxBump4D k (r_cov k) z ≤ 1 := by
        unfold boxBump4D
        have h0 := smoothBoxBump1D_bounds (k 0 - r_cov k / 2) (k 0 + r_cov k / 2) (z 0)
        have h1 := smoothBoxBump1D_bounds (k 1 - r_cov k / 2) (k 1 + r_cov k / 2) (z 1)
        have h2 := smoothBoxBump1D_bounds (k 2 - r_cov k / 2) (k 2 + r_cov k / 2) (z 2)
        have h3 := smoothBoxBump1D_bounds (k 3 - r_cov k / 2) (k 3 + r_cov k / 2) (z 3)
        have hm01 : smoothBoxBump1D (k 0 - r_cov k / 2) (k 0 + r_cov k / 2) (z 0) *
            smoothBoxBump1D (k 1 - r_cov k / 2) (k 1 + r_cov k / 2) (z 1) ≤ 1 := by nlinarith
        have hm23 : smoothBoxBump1D (k 2 - r_cov k / 2) (k 2 + r_cov k / 2) (z 2) *
            smoothBoxBump1D (k 3 - r_cov k / 2) (k 3 + r_cov k / 2) (z 3) ≤ 1 := by nlinarith
        nlinarith [mul_nonneg h0.1 h1.1, mul_nonneg h2.1 h3.1]
      exact ⟨by linarith, by linarith⟩
    have hp01 : ∀ t : Finset Euc4, (∀ k ∈ t, 0 ≤ 1 - boxBump4D k (r_cov k) z ∧ 1 - boxBump4D k (r_cov k) z ≤ 1) →
        0 ≤ ∏ k ∈ t, (1 - boxBump4D k (r_cov k) z) ∧ ∏ k ∈ t, (1 - boxBump4D k (r_cov k) z) ≤ 1 := fun t => by
      induction t using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hf; rw [Finset.prod_insert ha]
        have ha' := hf a (Finset.mem_insert_self a s)
        have hs' := ih fun k hk => hf k (Finset.mem_insert_of_mem hk)
        exact ⟨mul_nonneg ha'.1 hs'.1, by nlinarith⟩
    have ⟨hp0, hp1⟩ := hp01 s_fin hfactor
    exact ⟨by dsimp [χ]; linarith, by dsimp [χ]; linarith⟩
  let K_trans : Set Euc4 := (K_g \ B_core) ∩ F_l ⁻¹' A₀
  have hKtrans_cpt : IsCompact K_trans :=
    (hKg_cpt.diff hBcore_open).of_isClosed_subset
      ((hFl_cd.continuousOn.mono ((sdiff_subset.trans hKg_sub).trans (hWl_Ul.trans inter_subset_left))).preimage_isClosed_of_isClosed
        (hKg_cpt.diff hBcore_open).isClosed hA₀_cpt.isClosed) inter_subset_left
  have hKtrans_sub : K_trans ⊆ W_l ∩ F_l ⁻¹' Annᶜ := fun z ⟨⟨hzKg, hznotB⟩, hzA⟩ =>
    ⟨hKg_sub hzKg, fun hzAnn => by
      obtain ⟨hw0, hle1⟩ := (step1_basisFramedTransport4D_hit_core_iff S_B l side (hWl_Ul (hKg_sub hzKg)).1).mp hzAnn
      exact hznotB (hs_cov ⟨(hWl_Ul (hKg_sub hzKg)).1, hw0, hle1, hzA⟩)⟩
  have hWl_noAnn_open : IsOpen (W_l ∩ F_l ⁻¹' Annᶜ) :=
    (hFl_cd.continuousOn.mono (hWl_Ul.trans inter_subset_left)).isOpen_inter_preimage hWl_open hAnn_cpt.isClosed.isOpen_compl
  obtain ⟨r_clear, hrclear_pos, hrclear_sub⟩ := hKtrans_cpt.exists_thickening_subset_open hWl_noAnn_open hKtrans_sub
  obtain ⟨δ_v, hδv_pos, hδv_diffeo⟩ := step1_basis_bump_shift_is_diffeo hχ_cd hKg_cpt hχ_out
  let ε_v : ℝ := min δ_v (r_clear / 2)
  have hεv_pos : 0 < ε_v := lt_min hδv_pos (half_pos hrclear_pos)
  -- Apply `exists_small_translation_transverse_fin` against 2D annulus, 1D circle `‖u‖ = 1`, and 1D negative x-axis!
  let P_dp_in : Set M := {p ∈ P_dp | p ∈ F_l '' W_l}
  have hPdpin_fin : P_dp_in.Finite := hPdp_fin.subset (by exact fun _ h => h.1)
  let _ : Fintype P_dp_in := hPdpin_fin.fintype
  let A_f := Fin N ⊕ P_dp_in
  let eAf := Fintype.equivFin A_f
  let U_ann2 : Set Euc2 := {u : Euc2 | 3 / 4 < ‖u‖ ∧ ‖u‖ < 5 / 4}
  have hUann2_open : IsOpen U_ann2 :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let f_circ : Euc2 → Euc4 := fun u => euc2ProdToEuc4 (rotAngle2D (u 0) torusBaseE0, 0)
  let f_ray : Euc2 → Euc4 := fun u => euc2ProdToEuc4 ((-(u 0)) • torusBaseE0, 0)
  have hf_circ_cd : ContDiff ℝ ∞ f_circ :=
    euc2ProdToEuc4CLM.contDiff.comp ((step1_contDiff_rotAngleBaseE0.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).prodMk contDiff_const)
  have hf_ray_cd : ContDiff ℝ ∞ f_ray :=
    euc2ProdToEuc4CLM.contDiff.comp ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.neg).smul contDiff_const).prodMk contDiff_const)
  let U₁ : Fin (Fintype.card A_f) → Set Euc2 := fun idx =>
    match eAf.symm idx with
    | Sum.inl i => (α i) ⁻¹' (F_l '' W_l)
    | Sum.inr _ => Set.univ
  let f₁ : Fin (Fintype.card A_f) → Euc2 → Euc4 := fun idx =>
    match eAf.symm idx with
    | Sum.inl i => inv_l ∘ α i
    | Sum.inr p => fun _ => inv_l p.1
  let U₂ : Fin 3 → Set Euc2 := ![U_ann2, Set.univ, Set.univ]
  let f₂ : Fin 3 → Euc2 → Euc4 := ![fun u => euc2ProdToEuc4 (u, 0), f_circ, f_ray]
  obtain ⟨v, hv_lt, hv_tr⟩ := exists_small_translation_transverse_fin (by omega : 2 + 2 = 4)
    (U₁ := U₁) (U₂ := U₂) (f₁ := f₁) (f₂ := f₂)
    (fun idx => by
      dsimp [U₁]; cases eAf.symm idx with
      | inl i => exact hFWl_open.preimage (hα_sm i).continuous
      | inr _ => exact isOpen_univ)
    (fun idx => by fin_cases idx; exact hUann2_open; exact isOpen_univ; exact isOpen_univ)
    (fun idx => by
      dsimp [U₁, f₁]; cases eAf.symm idx with
      | inl i =>
        have hcd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (inv_l ∘ α i) (α i ⁻¹' (F_l '' W_l)) :=
          hinvl_cd.comp (hα_sm i).contMDiffOn fun _ hx => hx
        exact (contMDiffOn_iff_contDiffOn.mp hcd).differentiableOn (by simp)
      | inr _ => exact differentiableOn_const _)
    (fun idx => by
      fin_cases idx
      · exact fun u _ => (euc2ProdToEuc4CLM.differentiableAt.comp u (differentiableAt_id.prodMk (differentiableAt_const (0 : Euc2)))).differentiableWithinAt
      · exact hf_circ_cd.differentiable (by simp) |>.differentiableOn
      · exact hf_ray_cd.differentiable (by simp) |>.differentiableOn)
    hεv_pos
  obtain ⟨g_inv, hginv_cd, hgl, hgr⟩ := hδv_diffeo v (hv_lt.trans_le (min_le_left _ _))
  let Φ_sub := SmoothDiffeo4D.ofOpenEmb hWl_open hKg_cpt hKg_sub hFWl_open
    (hFl_cd.mono (hWl_Ul.trans inter_subset_left)) hinvl_cd hleftl hrightl
    (fun z => z + χ z • v) g_inv (contDiff_id.add (hχ_cd.smul contDiff_const)) hginv_cd hgl hgr
    (fun z hz => by rw [hχ_out z hz, zero_smul, add_zero])
  let Φ : SmoothDiffeo4D M := Φ_sub.1
  have hFKg_int : F_l '' K_g ⊆ S_B.torusMap l '' modelPuncturedTorus4DInt := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨basisFramedTransport4D side z, step1_basisFramedTransport4D_mem_torusInt side (hWl_Ul (hKg_sub hz)).1, rfl⟩
  have hFKg_Z : Disjoint (F_l '' K_g) Z_side := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hZ; exact (hWl_Ul (hKg_sub hz)).2 hZ
  have hΦ_out : ∀ x ∉ F_l '' K_g, Φ x = x := Φ_sub.2.2.2
  have hHit : ∀ x ∈ A₀, Φ x ∈ Ann →
      ∃ z ∈ B_core, z ∈ W_l ∧ F_l z = x ∧ Φ x = F_l (z + v) ∧ z + v ∈ W_l ∧
        (euc4ToEuc2Prod (z + v)).2 = 0 ∧ 3 / 4 < ‖(euc4ToEuc2Prod (z + v)).1‖ ∧ ‖(euc4ToEuc2Prod (z + v)).1‖ ≤ 1 := fun x hxA hyAnn => by
    by_cases hxK : x ∈ F_l '' K_g
    · rcases hxK with ⟨z, hzKg, rfl⟩
      have hzW : z ∈ W_l := hKg_sub hzKg
      have hΦz : Φ (F_l z) = F_l (z + χ z • v) := Φ_sub.2.1 z hzW
      have hz_img_W : z + χ z • v ∈ W_l := by
        by_contra hnot
        have hnotK : z + χ z • v ∉ K_g := fun h => hnot (hKg_sub h)
        have h1 : (z + χ z • v) + χ (z + χ z • v) • v = z + χ z • v := by rw [hχ_out _ hnotK, zero_smul, add_zero]
        have h2 := congrArg g_inv h1; rw [hgl, hgl] at h2; exact hnot (h2.symm ▸ hzW)
      rw [hΦz] at hyAnn
      have hzB : z ∈ B_core := by
        by_contra hznotB
        have hmem_th : z + χ z • v ∈ Metric.thickening r_clear K_trans := by
          refine Metric.mem_thickening_iff.mpr ⟨z, ⟨⟨hzKg, hznotB⟩, hxA⟩, ?_⟩
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
          have hv_rc : ‖v‖ < r_clear / 2 := hv_lt.trans_le (min_le_right _ _)
          have hχ1 : |χ z| ≤ 1 := abs_le.mpr ⟨by linarith [(hχ_bounds z).1], (hχ_bounds z).2⟩
          nlinarith [norm_nonneg v, hrclear_pos]
        exact (hrclear_sub hmem_th).2 hyAnn
      have hχ1 : χ z = 1 := hχ_one_core z hzB
      rw [hχ1, one_smul] at hΦz hz_img_W hyAnn
      obtain ⟨hv0, hle1⟩ := (step1_basisFramedTransport4D_hit_core_iff S_B l side (hWl_Ul hz_img_W).1).mp hyAnn
      exact ⟨z, hzB, hzW, rfl, hΦz, hz_img_W, hv0, (hWl_Ul hz_img_W).1.1, hle1⟩
    · rw [hΦ_out x hxK] at hyAnn
      rcases hyAnn with ⟨p, hpEq⟩
      have hlt1 : (p.2 : ℝ) < 1 := lt_of_le_of_ne p.2.2.2 fun h1 => Set.disjoint_left.mp hA_disj_t1 hxA ⟨p, h1, hpEq⟩
      let z0 : Euc4 := euc2ProdToEuc4 ((1 - (p.2 : ℝ) / 4) • p.1.1, 0)
      have hn0 : ‖(euc4ToEuc2Prod z0).1‖ = 1 - (p.2 : ℝ) / 4 := by
        dsimp [z0]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith [p.2.2.2]), mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
      have hz0_eq : F_l z0 = x := by change S_B.torusMap l (basisFramedTransport4D side z0) = x; rw [basisFramedTransport_at_core side p]; exact hpEq
      have hz0_Kh : z0 ∈ K_hits := ⟨⟨by linarith, by linarith [p.2.2.1], by simp [z0]⟩, by simp [z0], by linarith [p.2.2.1], hz0_eq.symm ▸ hxA⟩
      have hz0_Kg : z0 ∈ K_g := by
        rcases mem_iUnion₂.mp (hs_cov hz0_Kh) with ⟨k, hk, hzk⟩
        exact mem_biUnion hk (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [hr_cov_pos k]) hzk))
      exact absurd ⟨z0, hz0_Kg, hz0_eq⟩ hxK
  -- No `p ∈ P_dp` maps into `Ann`!
  have hPdp_noHit : ∀ p ∈ P_dp, Φ p ∉ Ann := fun p hp hyAnn => by
    obtain ⟨z, _, hzW, hzEq, _, hzimgW, hv0, hlo, _⟩ := hHit p (Or.inr hp) hyAnn
    have hmem : p ∈ P_dp_in := ⟨hp, ⟨z, hzW, hzEq⟩⟩
    have htr := hv_tr (eAf (Sum.inr ⟨p, hmem⟩)) 0 0 (by simp [U₁]) (euc4ToEuc2Prod (z + v)).1 ⟨hlo, (hWl_Ul hzimgW).1.2.1⟩
    have htr' : IsTransverseAt (fun _ : Euc2 => inv_l p + v) (fun u => euc2ProdToEuc4 (u, 0)) 0 (euc4ToEuc2Prod (z + v)).1 := by
      simpa [f₁, f₂] using htr
    exact step1_basis_transverse_const_left_ne htr' (by rw [← hzEq, hleftl z hzW, ← hv0, euc2ProdToEuc4_euc4ToEuc2Prod])
  refine ⟨Φ, fun x hx => hΦ_out x fun h => hx (hFKg_int h), fun x hx => hΦ_out x fun h => Set.disjoint_left.mp hFKg_Z h hx, ?_, ?_⟩
  · -- Finiteness of `(Φ '' A₀) ∩ Ann`!
    let K_u2 : Set Euc2 := euc4FstCLM '' ((fun z => z + χ z • v) '' K_g)
    have hKu2_cpt : IsCompact K_u2 :=
      (hKg_cpt.image (continuous_id.add (hχ_cd.continuous.smul continuous_const))).image euc4FstCLM.continuous
    have hKu2_sub : K_u2 ⊆ U_ann2 := by
      rintro _ ⟨_, ⟨z, hzKg, rfl⟩, rfl⟩
      have hz_img_W : z + χ z • v ∈ W_l := by
        by_contra hnot
        have hnotK : z + χ z • v ∉ K_g := fun h => hnot (hKg_sub h)
        have h1 : (z + χ z • v) + χ (z + χ z • v) • v = z + χ z • v := by rw [hχ_out _ hnotK, zero_smul, add_zero]
        have h2 := congrArg g_inv h1; rw [hgl, hgl] at h2; exact hnot (h2.symm ▸ hKg_sub hzKg)
      exact ⟨(hWl_Ul hz_img_W).1.1, (hWl_Ul hz_img_W).1.2.1⟩
    have hFin_i : ∀ i : Fin N, (Φ '' (α i '' ClosedD2) ∩ Ann).Finite := fun i => by
      let K_x : Set Euc2 := ClosedD2 ∩ (α i) ⁻¹' (F_l '' K_g)
      have hKx_cpt : IsCompact K_x :=
        (isCompact_closedBall (0 : Euc2) 1).inter_right
          ((hKg_cpt.image_of_continuousOn (hFl_cd.continuousOn.mono (hKg_sub.trans (hWl_Ul.trans inter_subset_left)))).isClosed.preimage
            (hα_sm i).continuous)
      have hKx_sub : K_x ⊆ U₁ (eAf (Sum.inl i)) := fun x hx => by
        simp only [U₁, Equiv.symm_apply_apply]; exact image_mono hKg_sub hx.2
      have hU1_open : IsOpen (U₁ (eAf (Sum.inl i))) := by
        simp only [U₁, Equiv.symm_apply_apply]; exact hFWl_open.preimage (hα_sm i).continuous
      have hf1_cd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (fun x => inv_l (α i x) + v) (U₁ (eAf (Sum.inl i))) := by
        have h1 : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (inv_l ∘ α i) (U₁ (eAf (Sum.inl i))) :=
          hinvl_cd.comp (hα_sm i).contMDiffOn (fun _ hx => by simpa [U₁] using hx)
        exact ((contMDiffOn_iff_contDiffOn.mp h1).add contDiffOn_const).contMDiffOn
      have hf2_cd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (fun u : Euc2 => euc2ProdToEuc4 (u, 0)) U_ann2 :=
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffOn
      have hFin_p := finite_manifold_transverse_intersections (by omega : 2 + 2 = 4)
        hKx_cpt hU1_open hKx_sub hf1_cd hKu2_cpt hUann2_open hKu2_sub hf2_cd (fun x hx u hu hEq => by
          have htr := hv_tr (eAf (Sum.inl i)) 0 x (hKx_sub hx) u (by simpa [U₂] using hKu2_sub hu)
          have htr' : IsTransverseAt (fun y => inv_l (α i y) + v) (fun w => euc2ProdToEuc4 (w, 0)) x u := by
            simpa [f₁, f₂] using htr
          exact htr' hEq)
      refine (hFin_p.image (fun p => Φ (α i p.1))).subset ?_
      rintro y ⟨⟨_, ⟨x, hxD, rfl⟩, rfl⟩, hyAnn⟩
      obtain ⟨z, hzB, hzW, hzEq, _, _, hv0, _, _⟩ := hHit _ (Or.inl (mem_iUnion.mpr ⟨i, ⟨x, hxD, rfl⟩⟩)) hyAnn
      have hzKg : z ∈ K_g := by
        rcases mem_iUnion₂.mp hzB with ⟨k, hk, hzk⟩
        exact mem_biUnion hk (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [hr_cov_pos k]) hzk))
      refine ⟨(x, (euc4ToEuc2Prod (z + v)).1), ⟨⟨hxD, ⟨z, hzKg, hzEq⟩⟩,
        ⟨z + χ z • v, ⟨z, hzKg, rfl⟩, by rw [hχ_one_core z hzB, one_smul]; rfl⟩, ?_⟩, rfl⟩
      rw [← hzEq, hleftl z hzW, ← hv0, euc2ProdToEuc4_euc4ToEuc2Prod]
    refine (Set.finite_iUnion hFin_i).subset ?_
    rintro y ⟨⟨x, hxA, rfl⟩, hyAnn⟩
    rcases hxA with hxU | hxP
    · rcases mem_iUnion.mp hxU with ⟨i, hi⟩; exact mem_iUnion.mpr ⟨i, ⟨x, hi, rfl⟩, hyAnn⟩
    · exact absurd hyAnn (hPdp_noHit x hxP)
  · -- Every hit `y ∈ (Φ '' A₀) ∩ Ann` has `3/4 < ‖u‖ < 1` AND `‖u‖⁻¹ • u ≠ torusAntiE0`!
    rintro y ⟨⟨x, hxA, rfl⟩, hyAnn⟩
    rcases hxA with hxU | hxP
    · rcases mem_iUnion.mp hxU with ⟨i, ⟨t, htD, rfl⟩⟩
      obtain ⟨z, _, hzW, hzEq, hΦz, _, hv0, hlo, hle1⟩ := hHit _ (Or.inl (mem_iUnion.mpr ⟨i, ⟨t, htD, rfl⟩⟩)) hyAnn
      let u := (euc4ToEuc2Prod (z + v)).1
      have hzv : z + v = euc2ProdToEuc4 (u, 0) := by rw [← hv0, euc2ProdToEuc4_euc4ToEuc2Prod]
      have hlt1 : ‖u‖ < 1 := lt_of_le_of_ne hle1 fun h1 => by
        obtain ⟨a, _, ha⟩ := step1_torus_principal_angle ⟨u, mem_sphere_zero_iff_norm.mpr h1⟩
        have htr := hv_tr (eAf (Sum.inl i)) 1 t (by simpa [U₁] using ⟨z, hzW, hzEq⟩) (WithLp.toLp 2 ![a, 0]) trivial
        have htr' : IsTransverseAt (fun y => inv_l (α i y) + v) f_circ t (WithLp.toLp 2 ![a, 0]) := by simpa [f₁, f₂] using htr
        exact step1_basis_transverse_curve_ne (fun s => by simp [f_circ])
          (hf_circ_cd.differentiable (by simp) _) htr'
          (by rw [← hzEq, hleftl z hzW, hzv]; simp [f_circ, ha])
      have hne_anti : ‖u‖⁻¹ • u ≠ torusAntiE0 := fun hEq => by
        have hu_neg : u = (-(‖u‖)) • torusBaseE0 := by
          have hpos : 0 < ‖u‖ := by linarith
          have h1 := congrArg (‖u‖ • ·) hEq
          rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at h1
          ext j; have hj := congrArg (fun w : Euc2 => w j) h1
          fin_cases j <;> (simp [torusAntiE0, torusBaseE0] at hj ⊢; linarith)
        have htr := hv_tr (eAf (Sum.inl i)) 2 t (by simpa [U₁] using ⟨z, hzW, hzEq⟩) (WithLp.toLp 2 ![‖u‖, 0]) trivial
        have htr' : IsTransverseAt (fun y => inv_l (α i y) + v) f_ray t (WithLp.toLp 2 ![‖u‖, 0]) := by simpa [f₁, f₂] using htr
        exact step1_basis_transverse_curve_ne (fun s => by simp [f_ray])
          (hf_ray_cd.differentiable (by simp) _) htr'
          (by rw [← hzEq, hleftl z hzW, hzv]; dsimp only [f_ray]; simp [← hu_neg])
      exact ⟨u, hlo, hlt1, hne_anti, by rw [hΦz, hzv]; rfl⟩
    · exact absurd hyAnn (hPdp_noHit x hxP)


end SingleBasisSide

end Poincare4DModern.Core
