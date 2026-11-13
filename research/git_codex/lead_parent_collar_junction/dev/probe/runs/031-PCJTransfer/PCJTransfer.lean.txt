import PCJConsequences

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

/-- Missing actual-map packet. This file is a bounded proof attempt, not accepted source. -/
theorem pcj_actual_packet (negative j : Bool) {ρ : ℝ} (hρ : ρ < 1 / 16) :
    ∃ η c p : ℝ, 0 < η ∧ η ≤ 1 / 32 ∧ 0 < c ∧ 0 < p ∧ p ≤ 1 ∧
      ∀ (δ : ℝ) (lam : ℝ → ℝ) (L κ : ℝ), 0 < δ → δ < ρ →
        IsProfile lam δ L κ → L ≤ c → κ ≤ c * η →
        ContDiffOn ℝ ∞ (jPolarR2 negative j lam η) (jBoxR2 j δ ρ η) ∧
        ∀ q ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im ≤ 0}, ∀ v,
          p / 16 * nsq v ≤ jPair p j (fderiv ℝ (jPolarR2 negative j lam η) q v) v := by
  obtain ⟨r, hr, hbox⟩ := exists_box negative j hρ
  let η := min (r / 4) pcjEta
  let c := pcjC
  have hη : 0 < η := lt_min (by positivity) pcj_constants.1
  have hη32 : η ≤ 1 / 32 := (min_le_right _ _).trans pcj_constants.2.1
  have hηr : 2 * η ≤ r := by have h := min_le_left (r / 4) pcjEta; dsimp [η]; linarith
  have hc : 0 < c := pcj_constants.2.2.2.1
  let a := 2 * jRL negative
  let C := 1 + (a + 2) * jB
  let p := 1 / (2 * C ^ 2)
  have ha : 1 / 2 ≤ a := by dsimp [a]; linarith [(jRL_bounds negative).1]
  have hC : 1 ≤ C := by dsimp [C]; nlinarith [jB_nonneg]
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := by dsimp [p]; apply (div_le_one (by positivity)).2; nlinarith
  refine ⟨η, c, p, hη, hη32, hc, hp0, hp1, ?_⟩
  intro δ lam L κ hδ hδρ hp hL hκ
  have hkη : κ ≤ η := by
    have hsmall : c ≤ 1 := by norm_num [c, pcjC]
    nlinarith
  have hgeom : ∀ q ∈ jBoxR2 j δ ρ η,
      pcjRegPoint lam q ∈ goodL negative ∧ q ∈ goodB j := by
    intro q hq
    have hreg := pcj_regPoint_mem hp hη hηr hkη hq
    have hqold : q ∈ jSrc ρ r j :=
      ⟨lt_of_lt_of_le hq.1 (by linarith), lt_of_lt_of_le hq.2.1 (by linarith), hq.2.2.1⟩
    exact ⟨(hbox _ hreg).1, (hbox _ hqold).2.1⟩
  have hs : ContDiffOn ℝ ∞ (jPolarR2 negative j lam η) (jBoxR2 j δ ρ η) := by
    intro q hq
    exact (pcj_cda_jPolarR2 negative j hη hδ hp (pcj_regDepth_pos hp hq)
      (hgeom q hq).1 (hgeom q hq).2).contDiffWithinAt
  refine ⟨hs, ?_⟩
  intro q hq v
  have hW := pcj_regDepth_pos hp hq.1
  let y := 2 * jSide j * (q.1.re - jTau j) / regDepth lam (-q.1.im) q.2
  -- The core ratio alone is not a valid global model across the cutoff strip.
  let t := 1 - jCut η (q.1.re - jTau j) *
    (1 - (-q.1.im) / regDepth lam (-q.1.im) q.2)
  have ht : 0 ≤ t ∧ t ≤ 1 := pcj_effective_ratio hp hq.1 hq.2
  have hcr : |pcjCr a y t| ≤ C := pcj_cr_bound ha (le_refl a) ht.1 ht.2 jB_nonneg (stD_le_jB y)
  have hm := pcj_model_coercive ha hC hp0 (le_refl p) hcr j v
  have hnorm := norm_sq_le_nsq v
  have he : |jPair p j
      (fderiv ℝ (jPolarR2 negative j lam η) q v - pcjModelD a j y t v) v| ≤ p / 8 * nsq v := by
    apply le_trans (abs_jPair_le hp0.le hp1 j _ v)
    rw [pcj_fderiv_blend negative j hη hδ hp hW (hgeom q hq.1).1 (hgeom q hq.1).2]
    have hzeta := pcj_lowering_zeta_bound hη hδ hp hW v.2
    have hfull := pcj_fderiv_lowering (j := j) hη hδ hp hW v
    obtain ⟨B, hB, hcut⟩ := pcj_cutoff_bound
    have hcost := pcj_cutoff_cost hp hη hB hκ j q v hq.2 (hcut η hη j q)
    have hreg := pcj_regPoint_mem hp hη hηr hkη hq.1
    have holdLocal := (hbox (pcjRegPoint lam q) hreg).2.2.1
    -- These are real primitive/lowering bounds, but not the missing regularized
    -- local-jet plus collar-difference Taylor estimate for this model.
    nlinarith [hnorm]
  rw [jPair_sub] at he
  have hel := neg_abs_le (jPair p j (fderiv ℝ (jPolarR2 negative j lam η) q v - pcjModelD a j y t v) v)
  rw [jPair_sub] at hel
  nlinarith [hm]

end Poincare4D.ParentCollarLead
