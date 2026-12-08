import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01C1_OuterBlendAndShellDisj4D

/-!
# Frontier #3 `Sub2.5` `ChildA` Taper — Module 04A: Full-Blend Own-Shell Disjointness for `childATap_Q_out`
(`BKKPR15_16Stage4_SwarmP1AF3_ChildATap_04A_QOutFullBlendShellDisj4D`)

Extends own-shell disjointness of `childATap_Q_out` from `{236/256 ≤ ‖u‖ < 1}` to the ENTIRE
outer zone `{29/32 ≤ ‖u‖ < 1, ‖y‖ ≤ 1}` (uniformly for all `0 < σ_tiny ≤ 1`) via the exact
outward-growth derivative bound on `φ(u) = ‖torusThickInvV (tr.H u)‖^2 - 1` from `tr.hRad_neg`:

1. `ChildATapRadGrowBounds tr` & `childATap_exists_radGrow_bounds`: pre-plan compact constants
   `(δ_rad, c_rad, L_rad)` depending ONLY on `tr` with `fderiv ℝ φ q (-θ, 0) ≥ c_rad > 0` and
   `‖fderiv ℝ φ q‖ ≤ L_rad` on `Metric.closedBall (θ, w) δ_rad`.
2. `childATap_04a_shell_normV_le_exact`: every point of `s2bShellPinched ... '' swarmFullThickTorus4D`
   satisfies `‖torusThickInvV w‖ ≤ 1 + ε_s + ε_t0`.
3. `childATap_Q_out_fullBlend_shell_disj`: for ALL `29/32 ≤ ‖fst z‖ < 1`, `‖snd z‖ ≤ 1`, and
   ALL `0 < σ_tiny ≤ 1`, `tr.H (childATap_Q_out ... z) ∉ s2bShellPinched ... '' swarmFullThickTorus4D`.
4. `childATap_Q_out_uniform_fst_le` & `childATap_Q_out_snd0_close_8tau`: `σ_tiny`-uniform radial
   ceiling `< 1` and `τ`-slab proximity `|(snd (Q_out z)) 0 - 8 * τ| ≤ cb.M_H * (ε_s + 4 * ε_t0) + 8 * ε_t1`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace Classical

section ChildATapRadGrowSec

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Pre-plan radial-growth bounds for `φ(u) := ‖torusThickInvV (tr.H u)‖^2 - 1` near
`S¹ × D²_{15/16}` in `tr.W_col`, depending ONLY on `tr`. -/
structure ChildATapRadGrowBounds
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB)) where
  δ_rad : ℝ
  c_rad : ℝ
  L_rad : ℝ
  hδ_pos : 0 < δ_rad
  hδ_le : δ_rad ≤ 1 / 8
  hc_pos : 0 < c_rad
  hL_ge1 : 1 ≤ L_rad
  hW_mem : ∀ {θ w : Euc 2} {q : Euc4}, ‖θ‖ = 1 → ‖w‖ ≤ 15 / 16 →
    q ∈ Metric.closedBall (euc2ProdToEuc4 (θ, w)) δ_rad → q ∈ tr.W_col
  hDeriv_ge : ∀ {θ w : Euc 2} {q : Euc4}, ‖θ‖ = 1 → ‖w‖ ≤ 15 / 16 →
    q ∈ Metric.closedBall (euc2ProdToEuc4 (θ, w)) δ_rad →
    c_rad ≤ fderiv ℝ (fun u => ‖torusThickInvV (tr.H u)‖ ^ 2 - 1) q (euc2ProdToEuc4 (-θ, 0))
  hDeriv_norm : ∀ {θ w : Euc 2} {q : Euc4}, ‖θ‖ = 1 → ‖w‖ ≤ 15 / 16 →
    q ∈ Metric.closedBall (euc2ProdToEuc4 (θ, w)) δ_rad →
    ‖fderiv ℝ (fun u => ‖torusThickInvV (tr.H u)‖ ^ 2 - 1) q‖ ≤ L_rad

private lemma childATap_04a_norm_euc2Prod_fst0 (u : Euc 2) :
    ‖euc2ProdToEuc4 (u, 0)‖ = ‖u‖ := by
  have hsq : ‖euc2ProdToEuc4 (u, 0)‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u, 0)), norm_nonneg u]

private lemma childATap_04a_norm_euc2Prod_le (a b : Euc 2) :
    ‖euc2ProdToEuc4 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  have hsq : ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [norm_nonneg (euc2ProdToEuc4 (a, b)), norm_nonneg a, norm_nonneg b]

private lemma childATap_04a_euc2Prod_neg_fst0 (u : Euc 2) :
    euc2ProdToEuc4 (-u, 0) = -euc2ProdToEuc4 (u, 0) := by
  ext i; fin_cases i <;> simp [euc2ProdToEuc4]

private lemma childATap_04a_euc2Prod_sub (p₁ p₂ : Euc 2 × Euc 2) :
    euc2ProdToEuc4 p₁ - euc2ProdToEuc4 p₂ = euc2ProdToEuc4 (p₁.1 - p₂.1, p₁.2 - p₂.2) := by
  ext i; fin_cases i <;> simp [euc2ProdToEuc4]

private lemma childATap_04a_euc2Prod_smul_fst0 (c : ℝ) (u : Euc 2) :
    euc2ProdToEuc4 (c • u, 0) = c • euc2ProdToEuc4 (u, 0) := by
  ext i; fin_cases i <;> simp [euc2ProdToEuc4]

omit [SecondCountableTopology M] in
/-- Unconditionally constructs `ChildATapRadGrowBounds tr` on compact `S¹ × D²_{15/16}` from `tr.hRad_neg`. -/
theorem childATap_exists_radGrow_bounds
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB)) :
    Nonempty (ChildATapRadGrowBounds tr) := by
  let φ : Euc4 → ℝ := fun u => ‖torusThickInvV (tr.H u)‖ ^ 2 - 1
  have hφ_cd : ContDiffOn ℝ ∞ φ tr.W_col :=
    (s2b_contDiff_norm_sq_euc2'.comp_contDiffOn
      (((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).comp
        tr.hH_cd fun _ hu => tr.hV_sub_dom (tr.hH_mapsTo hu))).sub contDiffOn_const
  have hDφ_cont : ContinuousOn (fderiv ℝ φ) tr.W_col :=
    hφ_cd.continuousOn_fderiv_of_isOpen tr.hW_open (by simp)
  let K_base : Set (Euc 2 × Euc 2) :=
    Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.closedBall (0 : Euc 2) (15 / 16)
  have hK_cpt : IsCompact K_base :=
    (isCompact_sphere (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) (15 / 16))
  have hK_ne : K_base.Nonempty :=
    ⟨(torusBaseE0, 0), mem_sphere_zero_iff_norm.mpr norm_torusBaseE0,
      mem_closedBall_zero_iff.mpr (by rw [norm_zero]; norm_num)⟩
  have hK_att : ∀ p ∈ K_base, euc2ProdToEuc4 p ∈ s2bAttachingCompact := fun p hp =>
    ⟨by rw [childATap_fst_euc2Prod_eq]; exact mem_sphere_zero_iff_norm.mp hp.1,
     by rw [childATap_snd_euc2Prod_eq]; exact (mem_closedBall_zero_iff.mp hp.2).trans (by norm_num)⟩
  have hK_W : ∀ p ∈ K_base, euc2ProdToEuc4 p ∈ tr.W_col := fun p hp => tr.hAtt_sub (hK_att p hp)
  have hDφK_cont : ContinuousOn (fun p : Euc 2 × Euc 2 => fderiv ℝ φ (euc2ProdToEuc4 p)) K_base :=
    hDφ_cont.comp contDiff_euc2ProdToEuc4.continuous.continuousOn hK_W
  let psi : Euc 2 × Euc 2 → ℝ := fun p => fderiv ℝ φ (euc2ProdToEuc4 p) (euc2ProdToEuc4 (-p.1, 0))
  have hpsi_cont : ContinuousOn psi K_base := by
    have hv_cont : Continuous (fun p : Euc 2 × Euc 2 => euc2ProdToEuc4 (-p.1, 0)) :=
      contDiff_euc2ProdToEuc4.continuous.comp (continuous_fst.neg.prodMk continuous_const)
    exact isBoundedBilinearMap_apply.continuous.comp_continuousOn (hDφK_cont.prodMk hv_cont.continuousOn)
  have hpsi_pos : ∀ p ∈ K_base, 0 < psi p := fun p hp => by
    have hrad := tr.hRad_neg (euc2ProdToEuc4 p) (hK_att p hp)
    have hfst : euc4FstCLM (euc2ProdToEuc4 p) = p.1 := childATap_fst_euc2Prod_eq p.1 p.2
    rw [hfst] at hrad
    change 0 < fderiv ℝ φ (euc2ProdToEuc4 p) (euc2ProdToEuc4 (-p.1, 0))
    rw [childATap_04a_euc2Prod_neg_fst0, map_neg]; linarith
  obtain ⟨p_min, hp_min, hMin⟩ := hK_cpt.exists_isMinOn hK_ne hpsi_cont
  let c0 : ℝ := psi p_min
  have hc0_pos : 0 < c0 := hpsi_pos p_min hp_min
  let c_rad : ℝ := c0 / 2
  have hc_rad0 : 0 < c_rad := half_pos hc0_pos
  obtain ⟨p_max, _, hMax⟩ := hK_cpt.exists_isMaxOn hK_ne hDφK_cont.norm
  let M0 : ℝ := ‖fderiv ℝ φ (euc2ProdToEuc4 p_max)‖
  let L_rad : ℝ := max 1 (M0 + 1)
  have hL_ge1 : 1 ≤ L_rad := le_max_left _ _
  have hL_pos : 0 < L_rad := by linarith
  have hLoc (p : Euc 2 × Euc 2) (hp : p ∈ K_base) :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧
        ∀ p' ∈ Metric.ball p δ, ∀ q ∈ Metric.closedBall (euc2ProdToEuc4 p') δ,
          q ∈ tr.W_col ∧ ‖fderiv ℝ φ q‖ ≤ L_rad ∧
          c_rad ≤ fderiv ℝ φ q (euc2ProdToEuc4 (-p'.1, 0)) := by
    obtain ⟨r1, hr1_0, hr1_sub⟩ := Metric.isOpen_iff.mp tr.hW_open (euc2ProdToEuc4 p) (hK_W p hp)
    have hD_at : ContinuousAt (fderiv ℝ φ) (euc2ProdToEuc4 p) :=
      hDφ_cont.continuousAt (tr.hW_open.mem_nhds (hK_W p hp))
    obtain ⟨r2, hr2_0, hr2_spec⟩ := Metric.continuousAt_iff.mp hD_at (min 1 (c_rad / 4))
      (lt_min zero_lt_one (by linarith))
    let r_use : ℝ := min r1 r2
    have hru_0 : 0 < r_use := lt_min hr1_0 hr2_0
    let δ : ℝ := min (1 / 8) (min (r_use / 4) (c_rad / (4 * L_rad)))
    have hδ0 : 0 < δ := lt_min (by norm_num) (lt_min (by linarith) (div_pos hc_rad0 (by positivity)))
    refine ⟨δ, hδ0, min_le_left _ _, fun p' hp' q hq => ?_⟩
    have hdp' : dist p' p < δ := Metric.mem_ball.mp hp'
    have hd1 : ‖p'.1 - p.1‖ < δ := by
      have h1 : dist p'.1 p.1 ≤ dist p' p := le_max_left _ _
      rw [dist_eq_norm] at h1; exact h1.trans_lt hdp'
    have hd2 : ‖p'.2 - p.2‖ < δ := by
      have h2 : dist p'.2 p.2 ≤ dist p' p := le_max_right _ _
      rw [dist_eq_norm] at h2; exact h2.trans_lt hdp'
    have hd_emb : dist (euc2ProdToEuc4 p') (euc2ProdToEuc4 p) < 2 * δ := by
      rw [dist_eq_norm, childATap_04a_euc2Prod_sub]
      exact (childATap_04a_norm_euc2Prod_le _ _).trans_lt (by linarith)
    have hdq : dist q (euc2ProdToEuc4 p) < r_use := by
      have htri := dist_triangle q (euc2ProdToEuc4 p') (euc2ProdToEuc4 p)
      have hqle : dist q (euc2ProdToEuc4 p') ≤ δ := Metric.mem_closedBall.mp hq
      have hδr : δ ≤ r_use / 4 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hqW : q ∈ tr.W_col := hr1_sub (hdq.trans_le (min_le_left _ _))
    have hDdiff : ‖fderiv ℝ φ q - fderiv ℝ φ (euc2ProdToEuc4 p)‖ < min 1 (c_rad / 4) := by
      simpa only [dist_eq_norm] using hr2_spec (hdq.trans_le (min_le_right _ _))
    have hDq_norm : ‖fderiv ℝ φ q‖ ≤ L_rad := by
      have htri : ‖fderiv ℝ φ q‖ ≤ ‖fderiv ℝ φ (euc2ProdToEuc4 p)‖ +
          ‖fderiv ℝ φ q - fderiv ℝ φ (euc2ProdToEuc4 p)‖ := by
        have := norm_add_le (fderiv ℝ φ (euc2ProdToEuc4 p)) (fderiv ℝ φ q - fderiv ℝ φ (euc2ProdToEuc4 p))
        rwa [add_sub_cancel] at this
      have hMp : ‖fderiv ℝ φ (euc2ProdToEuc4 p)‖ ≤ M0 := hMax hp
      have h1 : ‖fderiv ℝ φ q - fderiv ℝ φ (euc2ProdToEuc4 p)‖ < 1 := hDdiff.trans_le (min_le_left _ _)
      have hML : M0 + 1 ≤ L_rad := le_max_right _ _
      linarith
    refine ⟨hqW, hDq_norm, ?_⟩
    have hsplit : fderiv ℝ φ q (euc2ProdToEuc4 (-p'.1, 0)) =
        psi p + (fderiv ℝ φ q - fderiv ℝ φ (euc2ProdToEuc4 p)) (euc2ProdToEuc4 (-p.1, 0)) +
          fderiv ℝ φ q (euc2ProdToEuc4 (-(p'.1 - p.1), 0)) := by
      have hvec : euc2ProdToEuc4 (-p'.1, 0) =
          euc2ProdToEuc4 (-p.1, 0) + euc2ProdToEuc4 (-(p'.1 - p.1), 0) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4] <;> ring
      rw [hvec, map_add, sub_apply]; dsimp only [psi]; ring
    have hterm1 : 2 * c_rad ≤ psi p := by
      have h0 : c0 ≤ psi p := hMin hp
      dsimp only [c_rad]; linarith
    have hterm2 : |(fderiv ℝ φ q - fderiv ℝ φ (euc2ProdToEuc4 p)) (euc2ProdToEuc4 (-p.1, 0))| < c_rad / 4 := by
      have hle := ContinuousLinearMap.le_opNorm (fderiv ℝ φ q - fderiv ℝ φ (euc2ProdToEuc4 p))
        (euc2ProdToEuc4 (-p.1, 0))
      rw [Real.norm_eq_abs, childATap_04a_norm_euc2Prod_fst0, norm_neg,
        mem_sphere_zero_iff_norm.mp hp.1, mul_one] at hle
      exact hle.trans_lt (hDdiff.trans_le (min_le_right _ _))
    have hterm3 : |fderiv ℝ φ q (euc2ProdToEuc4 (-(p'.1 - p.1), 0))| ≤ c_rad / 4 := by
      have hle := ContinuousLinearMap.le_opNorm (fderiv ℝ φ q) (euc2ProdToEuc4 (-(p'.1 - p.1), 0))
      rw [Real.norm_eq_abs, childATap_04a_norm_euc2Prod_fst0, norm_neg] at hle
      have hδL : δ ≤ c_rad / (4 * L_rad) := (min_le_right _ _).trans (min_le_right _ _)
      have hLδ : L_rad * δ ≤ c_rad / 4 := by
        have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * L_rad)).mp hδL; linarith
      have h1 : ‖fderiv ℝ φ q‖ * ‖p'.1 - p.1‖ ≤ L_rad * δ :=
        mul_le_mul hDq_norm hd1.le (norm_nonneg _) hL_pos.le
      linarith
    linarith [hsplit, hterm1, (abs_lt.mp hterm2).1, (abs_le.mp hterm3).1]
  choose δ_f hδf0 hδf8 hδf_spec using fun p : K_base => hLoc p.1 p.2
  have hcov : K_base ⊆ ⋃ p : K_base, Metric.ball p.1 (δ_f p) := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδf0 ⟨x, hx⟩)⟩
  obtain ⟨s, hs⟩ := hK_cpt.elim_finite_subcover (fun p : K_base => Metric.ball p.1 (δ_f p))
    (fun _ => Metric.isOpen_ball) hcov
  have hs_ne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    obtain ⟨x, hx⟩ := hK_ne
    have := hs hx; simp [h] at this
  let δ_rad : ℝ := s.inf' hs_ne δ_f
  have hδrad0 : 0 < δ_rad := (Finset.lt_inf'_iff hs_ne).mpr fun p _ => hδf0 p
  have hδrad8 : δ_rad ≤ 1 / 8 := by
    obtain ⟨p, hp⟩ := hs_ne
    exact (Finset.inf'_le δ_f hp).trans (hδf8 p)
  have hAll {θ w : Euc 2} {q : Euc4} (hθ : ‖θ‖ = 1) (hw : ‖w‖ ≤ 15 / 16)
      (hq : q ∈ Metric.closedBall (euc2ProdToEuc4 (θ, w)) δ_rad) :
      q ∈ tr.W_col ∧ ‖fderiv ℝ φ q‖ ≤ L_rad ∧
      c_rad ≤ fderiv ℝ φ q (euc2ProdToEuc4 (-θ, 0)) := by
    have hmem : (θ, w) ∈ K_base := ⟨mem_sphere_zero_iff_norm.mpr hθ, mem_closedBall_zero_iff.mpr hw⟩
    obtain ⟨p, hps, hp_ball⟩ := mem_iUnion₂.mp (hs hmem)
    have hδle : δ_rad ≤ δ_f p := Finset.inf'_le δ_f hps
    exact hδf_spec p (θ, w) hp_ball q (Metric.closedBall_subset_closedBall hδle hq)
  exact ⟨{
    δ_rad := δ_rad, c_rad := c_rad, L_rad := L_rad
    hδ_pos := hδrad0, hδ_le := hδrad8, hc_pos := hc_rad0, hL_ge1 := hL_ge1
    hW_mem := fun hθ hw hq => (hAll hθ hw hq).1
    hDeriv_ge := fun hθ hw hq => (hAll hθ hw hq).2.2
    hDeriv_norm := fun hθ hw hq => (hAll hθ hw hq).2.1 }⟩

/-- Exact upper bound `‖torusThickInvV w‖ ≤ 1 + ε_s + ε_t0` for every point in `s2bShellPinched`. -/
lemma childATap_04a_shell_normV_le_exact
    (isB : Bool) {τ φ s ε_s ε_t0 ε_t1 : ℝ} (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    {w : Euc4} (hw : w ∈ s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D) :
    ‖torusThickInvV w‖ ≤ 1 + ε_s + ε_t0 := by
  rcases hw with ⟨_, ⟨θ_w, φ_w, v_w, hθw, hφw, hvw_n, rfl⟩, rfl⟩
  have hvw0 : |v_w 0| < 2 := ((childATap_abs_coord_le_norm v_w 0).trans hvw_n).trans_lt (by norm_num)
  have hvw1 : |v_w 1| < 2 := ((childATap_abs_coord_le_norm v_w 1).trans hvw_n).trans_lt (by norm_num)
  set wv := tgReflY2D (!sgn) v_w
  have hwv0_abs : |wv 0| ≤ 1 := by
    have : wv 0 = v_w 0 := rfl
    rw [this]; exact (childATap_abs_coord_le_norm v_w 0).trans hvw_n
  have hrad_sh := hp.rad_bounds (w0 := wv 0) (by linarith [(abs_le.mp hwv0_abs).1, (abs_le.mp hwv0_abs).2])
  unfold s2bShellPinched; rw [s2bPinchTorus_on_thick hvw1]
  have hφp : ‖s2bPinch2D φ_w‖ = 1 := by rw [norm_s2bPinch2D, hφw]
  have ha_n : ‖rotAngle2D (τ + ε_t1 * wv 1) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hb_n : ‖rotAngle2D φ (-θ_w)‖ = 1 := by rw [norm_rotAngle2D, norm_neg, hθw]
  have hc_n : ‖rotAngle2D s (s2bPinch2D φ_w)‖ = 1 := by rw [norm_rotAngle2D, hφp]
  have hnorm_eq : ‖torusThickInvV (if isB then s2bShellMidB τ φ s ε_s ε_t0 ε_t1 sgn
        (torusThickMap θ_w (s2bPinch2D φ_w) v_w)
      else s2bShellMidA τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap θ_w (s2bPinch2D φ_w) v_w))‖ =
      1 + ε_s + ε_t0 * wv 0 := by
    cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [s2bShellMidA_on_thick _ _ _ _ _ _ sgn hθw hφp hvw0 hvw1]
      set vs := (1 + ε_s + ε_t0 * wv 0) • rotAngle2D s (s2bPinch2D φ_w)
      have hvn : ‖vs‖ = 1 + ε_s + ε_t0 * wv 0 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hrad_sh.1]), hc_n, mul_one]
      obtain ⟨_, _, hV', _⟩ := torusThickInv_leftInverse_open ha_n hb_n
        (((childATap_abs_coord_le_norm vs 0).trans_eq hvn).trans_lt (by linarith [hrad_sh.2.2]))
        (((childATap_abs_coord_le_norm vs 1).trans_eq hvn).trans_lt (by linarith [hrad_sh.2.2]))
      rw [hV', hvn]
    · simp only [↓reduceIte]
      rw [s2bShellMidB_on_thick _ _ _ _ _ _ sgn hθw hφp hvw0 hvw1]
      set vs := (-(1 + ε_s + ε_t0 * wv 0)) • rotAngle2D s (s2bPinch2D φ_w)
      have hvn : ‖vs‖ = 1 + ε_s + ε_t0 * wv 0 := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith [hrad_sh.1]), hc_n, mul_one]
      obtain ⟨_, _, hV', _⟩ := torusThickInv_leftInverse_open hb_n ha_n
        (((childATap_abs_coord_le_norm vs 0).trans_eq hvn).trans_lt (by linarith [hrad_sh.2.2]))
        (((childATap_abs_coord_le_norm vs 1).trans_eq hvn).trans_lt (by linarith [hrad_sh.2.2]))
      rw [hV', hvn]
  change ‖torusThickInvV (if isB then s2bShellMidB τ φ s ε_s ε_t0 ε_t1 sgn
      (torusThickMap θ_w (s2bPinch2D φ_w) v_w)
    else s2bShellMidA τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap θ_w (s2bPinch2D φ_w) v_w))‖ ≤ _
  rw [hnorm_eq]; nlinarith [(abs_le.mp hwv0_abs).2, hp.hεt0_pos]

omit [SecondCountableTopology M] in
/-- **Full-Blend Own-Shell Disjointness (`childATap_Q_out_fullBlend_shell_disj`)**:
For EVERY `z` with `29/32 ≤ ‖fst z‖ < 1`, `‖snd z‖ ≤ 1`, and EVERY `0 < σ_tiny ≤ 1`,
`tr.H (childATap_Q_out ... z)` misses `s2bShellPinched ... '' swarmFullThickTorus4D`! -/
theorem childATap_Q_out_fullBlend_shell_disj
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    {tr : S2BCollarTransition G V_inj C_opp (!isB)}
    (cb : ChildATapCollarBounds tr)
    (rg : ChildATapRadGrowBounds tr)
    {τ φ s ε_s ε_t0 ε_t1 σ_tiny c_Lam : ℝ} {sgn : Bool}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    (hτ : |τ| ≤ 1 / 32) (hs : |s| ≤ 1 / 64)
    (hσ0 : 0 < σ_tiny) (hσ1 : σ_tiny ≤ 1)
    (hc0 : 0 < c_Lam) (hc_rad : c_Lam ≤ rg.δ_rad)
    (ht_δH : ε_s + 4 * ε_t0 ≤ cb.δ_H)
    (ht_rad : cb.M_H * (ε_s + 4 * ε_t0) ≤ rg.δ_rad)
    (ht_mono : rg.L_rad * (cb.M_H * (ε_s + 4 * ε_t0)) ≤ rg.c_rad * (c_Lam / 32))
    {z : Euc4} (hz1 : 29 / 32 ≤ ‖euc4FstCLM z‖) (hz2 : ‖euc4FstCLM z‖ < 1) (hz3 : ‖euc4SndCLM z‖ ≤ 1) :
    tr.H (childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam z) ∉
      s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D := by
  by_cases h236 : 236 / 256 ≤ ‖euc4FstCLM z‖
  · exact (childATap_Q_out_shell_disj cb hp hτ hs hσ0 hσ1 ht_δH h236 hz2 hz3).2.2.2
  · push Not at h236
    have hεt0_le : ε_t0 ≤ ε_s / 16 := hp.hεt0_le.trans hp.hεt1_le
    have hεt1_le : ε_t1 ≤ 1 / 1024 := by linarith [hp.hεt1_le, hp.hεs_le]
    set r := ‖euc4FstCLM z‖
    set θ' := childATap_unitDir φ (euc4FstCLM z)
    set ws := childATap_wShrink τ s ε_t1 sgn σ_tiny r (euc4SndCLM z)
    set tz := childATap_tProf ε_s ε_t0 r (euc4SndCLM z)
    set z₀ : Euc4 := euc2ProdToEuc4 (θ', ws)
    set hPt : Euc4 := childATap_H_entry tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny z
    set pPt : Euc4 := childATap_P_tiny τ φ s ε_t1 sgn σ_tiny c_Lam z
    have hθ' : ‖θ'‖ = 1 := norm_childATap_unitDir φ (norm_pos_iff.mp (by linarith))
    have hws : ‖ws‖ ≤ 15 / 16 :=
      (childATap_wShrink_norm_lt_13_16 hτ hs hp.hεt1_pos hεt1_le sgn hσ0 hσ1 r hz3).le.trans (by norm_num)
    have htb := childATap_tProf_bounds hp.hεs0 hp.hεt0_pos hεt0_le hz2.le (euc4SndCLM z)
    have ht0 : 0 ≤ tz := by linarith [hp.hεs0]
    have ht1 : tz ≤ cb.δ_H := htb.2.trans ht_δH
    have hH_dist : ‖hPt - z₀‖ ≤ cb.M_H * (ε_s + 4 * ε_t0) :=
      (cb.hDist_le hθ' hws ht0 ht1).trans (mul_le_mul_of_nonneg_left htb.2 (by linarith [cb.hM_ge1]))
    have hP_sub : pPt - z₀ = (c_Lam * (61 / 64 - r)) • euc2ProdToEuc4 (-θ', 0) := by
      dsimp only [pPt, z₀, childATap_P_tiny]
      rw [childATap_04a_euc2Prod_sub, sub_self, ← childATap_04a_euc2Prod_smul_fst0]
      congr 1; apply Prod.ext
      · rw [sub_smul, one_smul, sub_sub_cancel_left, smul_neg]
      · rfl
    have hP_dist : ‖pPt - z₀‖ ≤ rg.δ_rad := by
      rw [hP_sub, norm_smul, childATap_04a_norm_euc2Prod_fst0, norm_neg, hθ', mul_one,
        Real.norm_of_nonneg (by nlinarith)]
      nlinarith
    let γ : ℝ → Euc4 := fun β => (1 - β) • hPt + β • pPt
    have hγ_ball : ∀ β ∈ Set.Icc (0 : ℝ) 1, γ β ∈ Metric.closedBall z₀ rg.δ_rad := fun β hβ => by
      have hconv := convex_closedBall z₀ rg.δ_rad
      exact hconv (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hH_dist.trans ht_rad))
        (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hP_dist))
        (by linarith [hβ.2]) hβ.1 (by ring)
    let φ_fn : Euc4 → ℝ := fun u => ‖torusThickInvV (tr.H u)‖ ^ 2 - 1
    have hφ_cd : ContDiffOn ℝ ∞ φ_fn tr.W_col :=
      (s2b_contDiff_norm_sq_euc2'.comp_contDiffOn
        (((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).comp
          tr.hH_cd fun _ hu => tr.hV_sub_dom (tr.hH_mapsTo hu))).sub contDiffOn_const
    have hγ_deriv : ∀ β ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (φ_fn ∘ γ) (fderiv ℝ φ_fn (γ β) (pPt - hPt)) β := fun β hβ => by
      have hW : γ β ∈ tr.W_col := rg.hW_mem hθ' hws (hγ_ball β hβ)
      have hφ_d : DifferentiableAt ℝ φ_fn (γ β) :=
        (hφ_cd.contDiffAt (tr.hW_open.mem_nhds hW)).differentiableAt (by simp)
      have hg_d : HasDerivAt γ (pPt - hPt) β := by
        have h1 := ((hasDerivAt_const β (1 : ℝ)).sub (hasDerivAt_id β)).smul_const hPt
        have h2 := (hasDerivAt_id β).smul_const pPt
        have hval : (0 - 1 : ℝ) • hPt + (1 : ℝ) • pPt = pPt - hPt := by
          rw [zero_sub, neg_one_smul, one_smul, add_comm, sub_eq_add_neg]
        rw [← hval]
        exact h1.add h2
      exact hφ_d.hasFDerivAt.comp_hasDerivAt β hg_d
    have hMono : MonotoneOn (φ_fn ∘ γ) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
      · exact fun β hβ => (hγ_deriv β hβ).continuousAt.continuousWithinAt
      · exact fun β hβ => (hγ_deriv β (interior_subset hβ)).differentiableAt.differentiableWithinAt
      · intro β hβ
        have hβc : β ∈ Set.Icc (0 : ℝ) 1 := interior_subset hβ
        rw [(hγ_deriv β hβc).deriv]
        have hvec : pPt - hPt = (c_Lam * (61 / 64 - r)) • euc2ProdToEuc4 (-θ', 0) - (hPt - z₀) := by
          rw [← hP_sub]; abel
        rw [hvec, map_sub, map_smul, smul_eq_mul]
        have h1 : rg.c_rad ≤ fderiv ℝ φ_fn (γ β) (euc2ProdToEuc4 (-θ', 0)) :=
          rg.hDeriv_ge hθ' hws (hγ_ball β hβc)
        have h2 : c_Lam / 32 ≤ c_Lam * (61 / 64 - r) := by nlinarith
        have h3 : rg.c_rad * (c_Lam / 32) ≤ (c_Lam * (61 / 64 - r)) * fderiv ℝ φ_fn (γ β) (euc2ProdToEuc4 (-θ', 0)) :=
          by nlinarith [rg.hc_pos]
        have h4 : |fderiv ℝ φ_fn (γ β) (hPt - z₀)| ≤ rg.L_rad * (cb.M_H * (ε_s + 4 * ε_t0)) := by
          have hle := ContinuousLinearMap.le_opNorm (fderiv ℝ φ_fn (γ β)) (hPt - z₀)
          rw [Real.norm_eq_abs] at hle
          exact hle.trans (mul_le_mul (rg.hDeriv_norm hθ' hws (hγ_ball β hβc)) hH_dist (norm_nonneg _)
            (by linarith [rg.hL_ge1]))
        linarith [(abs_le.mp h4).2, ht_mono]
    have hβb := childATap_beta_bounds r
    have hφ_le : φ_fn hPt ≤ φ_fn (childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam z) := by
      have h0 : γ 0 = hPt := by simp [γ]
      have h1 : γ (childATap_beta r) = childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam z := rfl
      rw [← h0, ← h1]
      exact hMono ⟨le_rfl, zero_le_one⟩ ⟨hβb.1, hβb.2⟩ hβb.1
    have hV_hPt : ‖torusThickInvV (tr.H hPt)‖ = 1 + tz := by
      have hV : s2bCollarOutPt (!isB) θ' ws tz ∈ tr.V_col := cb.hV_mem hθ' hws ht0 ht1
      have hHq : tr.H hPt = s2bCollarOutPt (!isB) θ' ws tz := tr.hH_right _ hV
      rw [hHq]
      have h1t : 0 < 1 + tz := by linarith [hp.hεs0]
      have ht_half : tz < 1 / 2 := ht1.trans_lt (by linarith [cb.hδ_le])
      have ha_n : ‖rotAngle2D ((1 / 8 : ℝ) * ws 0) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
      cases isB
      · simp only [s2bCollarOutPt, Bool.not_false, ↓reduceIte]
        set vv := (1 + tz) • rotAngle2D ((1 / 8 : ℝ) * ws 1) torusAntiE0
        have hvn : ‖vv‖ = 1 + tz := by rw [norm_smul, Real.norm_of_nonneg h1t.le, norm_rotAngle2D, norm_torusAntiE0, mul_one]
        obtain ⟨_, _, hV', _⟩ := torusThickInv_leftInverse_open ha_n hθ'
          (((childATap_abs_coord_le_norm vv 0).trans_eq hvn).trans_lt (by linarith))
          (((childATap_abs_coord_le_norm vv 1).trans_eq hvn).trans_lt (by linarith))
        rw [hV', hvn]
      · simp only [s2bCollarOutPt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        set vv := (1 + tz) • rotAngle2D ((1 / 8 : ℝ) * ws 1) torusBaseE0
        have hvn : ‖vv‖ = 1 + tz := by rw [norm_smul, Real.norm_of_nonneg h1t.le, norm_rotAngle2D, norm_torusBaseE0, mul_one]
        obtain ⟨_, _, hV', _⟩ := torusThickInv_leftInverse_open hθ' ha_n
          (((childATap_abs_coord_le_norm vv 0).trans_eq hvn).trans_lt (by linarith))
          (((childATap_abs_coord_le_norm vv 1).trans_eq hvn).trans_lt (by linarith))
        rw [hV', hvn]
    have htz_gt : ε_s + 2 * ε_t0 < tz := childATap_tProf_gt_mid hp.hεt0_pos (by linarith) (euc4SndCLM z)
    intro hmem
    have hsh_le := childATap_04a_shell_normV_le_exact isB hp sgn hmem
    dsimp only [φ_fn] at hφ_le
    rw [hV_hPt] at hφ_le
    nlinarith [hp.hεs0, hp.hεt0_pos, norm_nonneg (torusThickInvV (tr.H (childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam z)))]

omit [SecondCountableTopology M] in
/-- `σ_tiny`-uniform radial ceiling `< 1` for `childATap_Q_out` on `{29/32 ≤ ‖fst z‖ ≤ 1, ‖snd z‖ ≤ 1}`. -/
lemma childATap_Q_out_uniform_fst_le
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    {tr : S2BCollarTransition G V_inj C_opp (!isB)}
    (cb : ChildATapCollarBounds tr)
    {τ φ s ε_s ε_t0 ε_t1 σ_tiny c_Lam r_near : ℝ} {sgn : Bool}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    (hτ : |τ| ≤ 1 / 32) (hs : |s| ≤ 1 / 64)
    (hσ0 : 0 < σ_tiny) (hσ1 : σ_tiny ≤ 1)
    (hc0 : 0 < c_Lam) (hc_half : c_Lam ≤ 1 / 2) (hc_rn : c_Lam ≤ 1 - r_near)
    (ht_δH : ε_s + 4 * ε_t0 ≤ cb.δ_H)
    (ht_cLam : cb.M_H * (ε_s + 4 * ε_t0) ≤ c_Lam / 64)
    {z : Euc4} (hz1 : 29 / 32 ≤ ‖euc4FstCLM z‖) (hz2 : ‖euc4FstCLM z‖ ≤ 1) (hz3 : ‖euc4SndCLM z‖ ≤ 1) :
    ‖euc4FstCLM (childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam z)‖ ≤
      max (1 - (cb.a_min / 2) * ((15 / 16 : ℝ) * ε_s)) (1 - c_Lam / 32) := by
  by_cases h236 : ‖euc4FstCLM z‖ ≤ 236 / 256
  · exact (childATap_Q_out_bounds (sgn := sgn) cb hp hτ hs hσ0 hσ1 hc0 hc_half hc_rn ht_δH ht_cLam hz1 hz2 hz3).2.2.1 h236
  · push Not at h236
    rw [childATap_Q_out_eq_H_entry tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam h236.le]
    have hεt0_le : ε_t0 ≤ ε_s / 16 := hp.hεt0_le.trans hp.hεt1_le
    have hεt1_le : ε_t1 ≤ 1 / 1024 := by linarith [hp.hεt1_le, hp.hεs_le]
    have hθ' : ‖childATap_unitDir φ (euc4FstCLM z)‖ = 1 :=
      norm_childATap_unitDir φ (norm_pos_iff.mp (by linarith))
    have hws : ‖childATap_wShrink τ s ε_t1 sgn σ_tiny ‖euc4FstCLM z‖ (euc4SndCLM z)‖ ≤ 15 / 16 :=
      (childATap_wShrink_norm_lt_13_16 hτ hs hp.hεt1_pos hεt1_le sgn hσ0 hσ1 _ hz3).le.trans (by norm_num)
    have htb := childATap_tProf_bounds hp.hεs0 hp.hεt0_pos hεt0_le hz2 (euc4SndCLM z)
    have h1 := cb.hFst_norm_le hθ' hws (by linarith [hp.hεs0]) (htb.2.trans ht_δH)
    have h2 : 1 - (cb.a_min / 2) * childATap_tProf ε_s ε_t0 ‖euc4FstCLM z‖ (euc4SndCLM z) ≤
        1 - (cb.a_min / 2) * ((15 / 16 : ℝ) * ε_s) := by nlinarith [cb.ha_pos, htb.1]
    exact (h1.trans h2).trans (le_max_left _ _)

omit [SecondCountableTopology M] in
/-- `σ_tiny`-uniform `τ`-slab proximity `|(snd (Q_out z)) 0 - 8 * τ| ≤ cb.M_H * (ε_s + 4 * ε_t0) + 8 * ε_t1`. -/
lemma childATap_Q_out_snd0_close_8tau
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    {tr : S2BCollarTransition G V_inj C_opp (!isB)}
    (cb : ChildATapCollarBounds tr)
    {τ φ s ε_s ε_t0 ε_t1 σ_tiny c_Lam r_near : ℝ} {sgn : Bool}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    (hτ : |τ| ≤ 1 / 32) (hs : |s| ≤ 1 / 64)
    (hσ0 : 0 < σ_tiny) (hσ1 : σ_tiny ≤ 1)
    (hc0 : 0 < c_Lam) (hc_half : c_Lam ≤ 1 / 2) (hc_rn : c_Lam ≤ 1 - r_near)
    (ht_δH : ε_s + 4 * ε_t0 ≤ cb.δ_H)
    (ht_cLam : cb.M_H * (ε_s + 4 * ε_t0) ≤ c_Lam / 64)
    {z : Euc4} (hz1 : 29 / 32 ≤ ‖euc4FstCLM z‖) (hz2 : ‖euc4FstCLM z‖ ≤ 1) (hz3 : ‖euc4SndCLM z‖ ≤ 1) :
    |(euc4SndCLM (childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam z)) 0 - 8 * τ| ≤
      cb.M_H * (ε_s + 4 * ε_t0) + 8 * ε_t1 := by
  set q := childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam z
  set ws := childATap_wShrink τ s ε_t1 sgn σ_tiny ‖euc4FstCLM z‖ (euc4SndCLM z)
  have hQb := childATap_Q_out_bounds (sgn := sgn) cb hp hτ hs hσ0 hσ1 hc0 hc_half hc_rn ht_δH ht_cLam hz1 hz2 hz3
  have h1 : |(euc4SndCLM q) 0 - ws 0| ≤ cb.M_H * (ε_s + 4 * ε_t0) :=
    (childATap_abs_coord_le_norm (euc4SndCLM q - ws) 0).trans hQb.2.2.2
  have h2 : |ws 0 - 8 * τ| ≤ 8 * ε_t1 := by
    dsimp only [ws, childATap_wShrink, childATap_wInOff]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    rw [add_sub_cancel_left, childA_wIn_apply0]
    have hσb := childATap_sigma_bounds hσ0 hσ1 ‖euc4FstCLM z‖
    have hsin : |if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
        else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)| ≤ 1 := by
      split_ifs <;> simpa [abs_neg] using Real.abs_sin_le_one _
    have h0 : 8 * (0 + ε_t1 * (if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
        else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1))) =
        (8 * ε_t1) * (if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
        else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)) := by ring
    rw [h0, abs_mul, abs_mul, abs_of_pos (lt_of_lt_of_le hσ0 hσb.1),
      abs_of_pos (by linarith [hp.hεt1_pos])]
    have hmul : (8 * ε_t1) * |if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
        else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)| ≤ 8 * ε_t1 := by
      nlinarith [hp.hεt1_pos]
    nlinarith [hσb.2, hp.hεt1_pos, abs_nonneg (if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
        else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1))]
  have htri : |(euc4SndCLM q) 0 - 8 * τ| ≤ |(euc4SndCLM q) 0 - ws 0| + |ws 0 - 8 * τ| := by
    have := abs_add_le ((euc4SndCLM q) 0 - ws 0) (ws 0 - 8 * τ)
    rwa [sub_add_sub_cancel] at this
  linarith

end ChildATapRadGrowSec

#print axioms Poincare4DModern.Core.childATap_exists_radGrow_bounds
#print axioms Poincare4DModern.Core.childATap_04a_shell_normV_le_exact
#print axioms Poincare4DModern.Core.childATap_Q_out_fullBlend_shell_disj
#print axioms Poincare4DModern.Core.childATap_Q_out_uniform_fst_le
#print axioms Poincare4DModern.Core.childATap_Q_out_snd0_close_8tau

end Poincare4DModern.Core
