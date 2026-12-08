import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09C_CloseChildAConcrete4D

/-! Two clearance bands for the R2B straightened longitude entry. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {T : Euc4 → M} {V : Set Euc4} {K : Set M} {b : FramedDiskBoundary M K}
  {C : SmoothCap4D b} {isB : Bool} {tr : S2BCollarTransition T V C (!isB)}
  {τ φ s e u v lo hi δ : ℝ} {sgn : Bool}

/-- The whole vertical coordinate of the projected entry stays within the
prescribed slab on the closed entry handle. -/
theorem cdxAstra25_entry_vertical_bound
    (B : R2BChildAEntryBundle (isB := isB) tr τ φ s e u v sgn lo hi ((δ - 8*v)/2))
    (hv : 0 < v) (hδ : 8*v < δ)
    {z : Euc4} (hlo : 29/32 ≤ ‖euc4FstCLM z‖) (hhi : ‖euc4FstCLM z‖ ≤ 1)
    (hy : ‖euc4SndCLM z‖ ≤ 1) :
    let Q := r2b_09b_straightEntryMap tr τ φ s e u v sgn B.c_Lam
    |(euc4SndCLM (Q z)) 0 - 8*τ| < δ := by
  let Q := r2b_09b_straightEntryMap tr τ φ s e u v sgn B.c_Lam
  let P := r2b_09b_prodEntryMap τ φ s v sgn B.c_Lam
  have hb := B.hQ_bounds z hlo hhi hy
  have hd : |(euc4SndCLM (Q z)) 0 - (euc4SndCLM (P z)) 0| < (δ - 8*v)/2 := by
    have he : (euc4SndCLM (Q z)) 0 - (euc4SndCLM (P z)) 0 =
        (euc4SndCLM (Q z - P z)) 0 := by rw [map_sub]; rfl
    rw [he]
    have hc := PiLp.norm_apply_le (euc4SndCLM (Q z - P z)) (0 : Fin 2)
    rw [Real.norm_eq_abs] at hc
    exact (hc.trans (norm_snd_euc4ToEuc2Prod_le _)).trans_lt hb.2.2.2.1
  have hPs : euc4SndCLM (P z) = childA_wIn τ s v sgn (euc4SndCLM z) := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hsin : |if !sgn then Real.sin ((1/8 : ℝ) * (euc4SndCLM z) 1)
      else -Real.sin ((1/8 : ℝ) * (euc4SndCLM z) 1)| ≤ 1 := by
    split_ifs <;> simpa only [abs_neg] using Real.abs_sin_le_one _
  have hprod : |(euc4SndCLM (P z)) 0 - 8*τ| ≤ 8*v := by
    rw [hPs,childA_wIn_apply0]
    let f := if !sgn then Real.sin ((1/8 : ℝ) * (euc4SndCLM z) 1)
      else -Real.sin ((1/8 : ℝ) * (euc4SndCLM z) 1)
    change |8 * (τ + v*f) - 8*τ| ≤ 8*v
    rw [show 8 * (τ + v*f) - 8*τ = 8*v*f by ring, abs_mul, abs_of_pos (by positivity : 0 < 8*v)]
    exact mul_le_of_le_one_right (by positivity) hsin
  have htri := abs_add_le ((euc4SndCLM (Q z)) 0 - (euc4SndCLM (P z)) 0)
    ((euc4SndCLM (P z)) 0 - 8*τ)
  rw [sub_add_sub_cancel] at htri
  exact lt_of_le_of_lt htri (by linarith)

theorem cdxAstra25_middle_entry_clear
    (B : R2BChildAEntryBundle (isB := isB) tr τ φ s e u v sgn lo hi ((δ - 8*v)/2))
    (hv : 0 < v) (hδ : 8*v < δ) (Z : Set M)
    (hMid : ∀ q : Euc4, lo < ‖euc4FstCLM q‖ → ‖euc4FstCLM q‖ ≤ 1 - B.c_Lam/64 →
      ‖euc4SndCLM q‖ < 15/16 → |(euc4SndCLM q) 0 - 8*τ| < δ → C.disc.extMap q ∉ Z)
    {z : Euc4} (hlo : 29/32 ≤ ‖euc4FstCLM z‖) (hhi : ‖euc4FstCLM z‖ ≤ 59/64)
    (hy : ‖euc4SndCLM z‖ ≤ 1) :
    C.disc.extMap (r2b_09b_straightEntryMap tr τ φ s e u v sgn B.c_Lam z) ∉ Z := by
  have h1 : ‖euc4FstCLM z‖ < 1 := by linarith
  have hb := B.hQ_bounds z hlo h1.le hy
  exact hMid _ hb.1 ((hb.2.2.2.2 h1).2 hhi) hb.2.2.1
    (cdxAstra25_entry_vertical_bound B hv hδ hlo h1.le hy)

/-- Once the radial factor is one, the original transition reads the exact
polar point and the radial gap follows from the scalar profile. -/
theorem cdxAstra25_outer_entry_gap
    (hp : S2BShellParams τ φ s e u v) {c : ℝ} {z : Euc4}
    (hr : 61/64 ≤ ‖euc4FstCLM z‖) (hr1 : ‖euc4FstCLM z‖ < 1)
    (hy : ‖euc4SndCLM z‖ ≤ 1)
    (hdom : childA_prePolar τ φ s e u v sgn z ∈ childA_polarOutDom)
    (hcol : childA_polarOut isB (childA_prePolar τ φ s e u v sgn z) ∈ tr.V_col) :
    let q := r2b_09b_straightEntryMap tr τ φ s e u v sgn c z
    1 + (15/16 : ℝ)*e < ‖torusThickInvV (tr.H q)‖ ∧
      ‖torusThickInvV (tr.H q)‖ < 1 + (25/16 : ℝ)*e := by
  dsimp only
  have he : r2b_09b_straightEntryMap tr τ φ s e u v sgn c z =
      tr.H_inv (childA_polarOut isB (childA_prePolar τ φ s e u v sgn z)) := by
    rw [r2b_09b_straightEntryMap_eq_entry _ _ _ _ _ _ _ _ _ (by linarith),
      childA_entryMap, childA_lam_eq_one hr, one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod _
  rw [he, tr.hH_right _ hcol, childA_polarOut_norm_torusThickInvV _ hdom]
  let t := childA_tProf e u ‖euc4FstCLM z‖ (euc4SndCLM z)
  have htb := childA_tProf_bounds hp.hεs0 hp.hεt0_pos (hp.hεt0_le.trans hp.hεt1_le) hr1.le (euc4SndCLM z)
  have hf : ‖euc4FstCLM (childA_prePolar τ φ s e u v sgn z)‖ = 1 + t := by
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    dsimp only [Prod.fst]
    have hpos : 0 < ‖euc4FstCLM z‖ := by linarith
    rw [norm_smul,Real.norm_of_nonneg (by linarith [htb.1,hp.hεs0]),norm_rotAngle2D,norm_neg,
      norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),inv_mul_cancel₀ hpos.ne',mul_one]
  have hy1 : |(euc4SndCLM z) 1| ≤ 1 := by
    have h := PiLp.norm_apply_le (euc4SndCLM z) (1 : Fin 2)
    rw [Real.norm_eq_abs] at h
    exact h.trans hy
  have hcos : 0 < Real.cos ((1/8 : ℝ) * (euc4SndCLM z) 1) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hy1).1, Real.two_le_pi],
      by linarith [(abs_le.mp hy1).2, Real.two_le_pi]⟩
  have ht0 := childA_tProf_gt_t0 (ε_s := e) hp.hεt0_pos hr1 (euc4SndCLM z)
  unfold childA_t0 at ht0
  rw [hf]
  dsimp only [t]
  constructor <;> nlinarith [hp.hεs0,hp.hεt0_le,hp.hεt1_le, mul_pos hp.hεt0_pos hcos,htb.2]

/-- The pre-plan margin is independent of the eventual entry bundle. With
the V1 radial-gap body clearance it covers the open outermost source band. -/
theorem cdxAstra25_exists_outer_entry_clear_threshold
    (tr : S2BCollarTransition T V C (!isB)) :
    ∃ a : ℝ, 0 < a ∧ ∀ {τ φ s e u v lo hi δ : ℝ} {sgn : Bool},
      S2BShellParams τ φ s e u v → |τ| ≤ 1/32 → |φ| ≤ 1/64 → |s| ≤ 1/64 → e + 3*u < a →
      ∀ (B : R2BChildAEntryBundle (isB := isB) tr τ φ s e u v sgn lo hi δ) (Z : Set M),
      (∀ q ∈ tr.W_col, lo < ‖euc4FstCLM q‖ → ‖euc4FstCLM q‖ < 1 → ‖euc4SndCLM q‖ < 15/16 →
        tr.H q ∉ s2bShellPinched isB τ φ s e u v sgn '' swarmFullThickTorus4D →
        1+(15/16:ℝ)*e < ‖torusThickInvV (tr.H q)‖ → ‖torusThickInvV (tr.H q)‖ < 1+(25/16:ℝ)*e →
        C.disc.extMap q ∉ Z) →
      ∀ z : Euc4, 61/64 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ < 1 → ‖euc4SndCLM z‖ ≤ 1 →
        C.disc.extMap (r2b_09b_straightEntryMap tr τ φ s e u v sgn B.c_Lam z) ∉ Z := by
  obtain ⟨c,_,hc,_,_,_,main⟩ := childA_exists_collar_entry_free_cLam tr
    (r_lo := 3/4) (by norm_num) (by norm_num)
  obtain ⟨a,ha,_,build⟩ := main hc le_rfl (zero_lt_one : (0:ℝ)<1)
  refine ⟨a,ha,?_⟩
  intro τ φ s e u v lo hi δ sgn hp hτ hφ hs hsmall B Z hGap z hr hr1 hy
  have hz : 29/32 ≤ ‖euc4FstCLM z‖ := by linarith
  have hpre := (build hp hτ hφ hs hsmall sgn).2.2.2.2.2.2 z ⟨hz,hr1.le,hy⟩
  have hb := B.hQ_bounds z hz hr1.le hy
  have hcol := ((hb.2.2.2.2 hr1).1 (by linarith))
  have hg := cdxAstra25_outer_entry_gap (tr := tr) (c := B.c_Lam) hp hr hr1 hy hpre.1 hpre.2.1
  exact hGap _ hcol.1 hb.1 hb.2.1 hb.2.2.1 hcol.2 hg.1 hg.2

#print axioms cdxAstra25_entry_vertical_bound
#print axioms cdxAstra25_middle_entry_clear
#print axioms cdxAstra25_outer_entry_gap
#print axioms cdxAstra25_exists_outer_entry_clear_threshold
end Poincare4DModern.Core
