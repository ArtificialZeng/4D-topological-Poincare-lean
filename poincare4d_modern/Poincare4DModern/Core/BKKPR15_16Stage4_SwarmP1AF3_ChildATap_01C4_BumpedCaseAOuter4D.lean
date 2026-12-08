import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01C3_OuterFDerivBijAndBumped4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16_BumpedLongitudeEntry4D

/-!
# Frontier #3 `Sub2.5` `ChildA` Taper — Module 01C4: Bumped & Wide Case-A Outer Normal-Shrink Entry
(`BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01C4_BumpedCaseAOuter4D`)

Packages `childATap_Q_out` on `cdx25p1_fixedBandTransition tr` (`Cdx25P1_16`), delivering
simultaneous attaching agreement and own-shell avoidance against BOTH `cdxUltra25_bumpedPinchedA`
and `cdxUltra25_widePinchedA` while retaining `ContDiffOn ℝ ∞`, bijective 4D `fderiv`, radial/normal
bounds, and global 2D core injectivity on ALL `{29/32 ≤ ‖fst z‖ ≤ 1, ‖snd z‖ ≤ 1}`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

section ChildATapBumpedCaseAOuter

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
/-- **Bumped & Wide Case-A Normal-Shrink Outer Entry Theorem (`childATap_bumpedCaseA_outer_package`)**:
Applying `ChildATap_01B..01C3` to `cdx25p1_fixedBandTransition tr` yields a `ChildATapCollarBounds`
whose `childATap_Q_out` simultaneously matches and avoids BOTH `cdxUltra25_bumpedPinchedA` and
`cdxUltra25_widePinchedA` on `{236/256 ≤ ‖fst z‖ < 1, ‖snd z‖ ≤ 1}` while staying in the fixed
band `|torusThickInvV (tr.H q) 1| < 1/4`! -/
theorem childATap_bumpedCaseA_outer_package
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b}
    (tr : S2BCollarTransition G V_inj C_opp true) :
    ∃ cb : ChildATapCollarBounds (isB := false) (cdx25p1_fixedBandTransition tr),
      ∀ {τ φ s ε_s ε_t0 ε_t1 σ_tiny c_Lam r_near : ℝ} {sgn : Bool},
        S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
        |τ| ≤ 1 / 32 → |s| ≤ 1 / 64 →
        0 < σ_tiny → σ_tiny ≤ 1 →
        0 < c_Lam → c_Lam ≤ 1 / (16 * (1 + cb.M_H / cb.a_min) ^ 2) → c_Lam ≤ 1 - r_near →
        ε_s + 4 * ε_t0 ≤ cb.δ_H → cb.M_H * (ε_s + 4 * ε_t0) ≤ c_Lam / 64 →
        let Q := childATap_Q_out (isB := false) tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam
        (∀ p : attachingRegion,
          C_opp.disc.extMap (Q (handleToEuc4 p.1)) =
            G (cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap p)) ∧
          C_opp.disc.extMap (Q (handleToEuc4 p.1)) =
            G (cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap p))) ∧
        (∀ z : Euc4, 29 / 32 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 1 → ‖euc4SndCLM z‖ ≤ 1 →
          Function.Bijective (fderiv ℝ Q z) ∧
          r_near < ‖euc4FstCLM (Q z)‖ ∧ ‖euc4FstCLM (Q z)‖ < 1) ∧
        (∀ z : Euc4, 236 / 256 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ < 1 → ‖euc4SndCLM z‖ ≤ 1 →
          Q z ∈ tr.W_col ∧
          |torusThickInvV (tr.H (Q z)) 1| < 1 / 4 ∧
          1 + (15 / 16 : ℝ) * ε_s < ‖torusThickInvV (tr.H (Q z))‖ ∧
          ‖torusThickInvV (tr.H (Q z))‖ < 1 + (25 / 16 : ℝ) * ε_s ∧
          tr.H (Q z) ∉ cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D ∧
          tr.H (Q z) ∉ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D) ∧
        Set.InjOn (fun u : Euc 2 => euc4FstCLM (Q (euc2ProdToEuc4 (u, 0))))
          {u : Euc 2 | 29 / 32 ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := by
  let tr' := cdx25p1_fixedBandTransition tr
  obtain ⟨cb⟩ := childATap_exists_collar_bounds (isB := false) tr'
  refine ⟨cb, fun {τ φ s ε_s ε_t0 ε_t1 σ_tiny c_Lam r_near sgn} hp hτ hs hσ0 hσ1 hc0 hc_inj hc_rn ht_δH ht_cLam => ?_⟩
  have hC0_ge4 : (4 : ℝ) ≤ cb.M_H / cb.a_min := by
    rw [le_div_iff₀ cb.ha_pos]; linarith [cb.hM_ge4]
  have hc_half : c_Lam ≤ 1 / 2 := by
    have hden : (2 : ℝ) ≤ 16 * (1 + cb.M_H / cb.a_min) ^ 2 := by nlinarith
    exact hc_inj.trans ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    have h1 : childATap_Q_out (isB := false) tr' τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam (handleToEuc4 p.1) =
        tr'.H_inv (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap p)) :=
      childATap_Q_out_at_attaching (isB := false) tr' τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam p
    have hV : s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap p) ∈ tr'.V_col := by
      have hεt0_le : ε_t0 ≤ ε_s / 16 := hp.hεt0_le.trans hp.hεt1_le
      have hεt1_le : ε_t1 ≤ 1 / 1024 := by linarith [hp.hεt1_le, hp.hεs_le]
      rw [childA_shellPinched_at_basisA_eq_collarOutPt]
      have hxn : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      have hyn : ‖(p.1.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
      have htb := childATap_tProf_bounds hp.hεs0 hp.hεt0_pos hεt0_le le_rfl p.1.2.1
      rw [childATap_tProf_at_one] at htb
      exact cb.hV_mem (by rw [norm_rotAngle2D, norm_neg, hxn])
        ((childA_wIn_norm_lt_13_16 hτ hs hp.hεt1_pos hεt1_le sgn hyn).le.trans (by norm_num))
        (by linarith [hp.hεs0]) (htb.2.trans ht_δH)
    have hCeq : C_opp.disc.extMap (childATap_Q_out (isB := false) tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam (handleToEuc4 p.1)) =
        G (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap p)) := by
      change C_opp.disc.extMap (childATap_Q_out (isB := false) tr' τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam (handleToEuc4 p.1)) = _
      rw [h1]; exact tr'.hCHinv _ hV
    exact ⟨hCeq.trans (congrArg G (cdxUltra25_bumpedPinchedA_basisA_eq hp sgn p).symm),
      hCeq.trans (congrArg G (cdxUltra25_widePinchedA_basisA_eq hp sgn p).symm)⟩
  · intro z hz1 hz2 hz3
    have hbij := childATap_Q_out_bijective_fderiv (isB := false) (sgn := sgn) cb hp hτ hs hσ0 hσ1 hc0 hc_half ht_δH ht_cLam hz1 hz2 hz3
    have hb := childATap_Q_out_bounds (isB := false) (sgn := sgn) cb hp hτ hs hσ0 hσ1 hc0 hc_half hc_rn ht_δH ht_cLam hz1 hz2 hz3
    exact ⟨hbij, hb.1, hb.2.1⟩
  · intro z hz1 hz2 hz3
    obtain ⟨hW', hrad_lo, hrad_hi, hnot_old⟩ :=
      childATap_Q_out_shell_disj (isB := false) (sgn := sgn) cb hp hτ hs hσ0 hσ1 ht_δH hz1 hz2 hz3
    have hband : |torusThickInvV (tr.H (childATap_Q_out (isB := false) tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam z)) 1| < 1 / 4 :=
      hW'.2.2
    refine ⟨hW'.1, hband, hrad_lo, hrad_hi, ?_, ?_⟩
    · intro hmem
      exact hnot_old ((cdx25p1_bumped_image_iff_on_band _ _ _ _ _ _ _ _ hband.le).mp hmem)
    · intro hmem
      exact hnot_old ((cdx25p1_wide_image_iff_on_band _ _ _ _ _ _ _ _ (hband.le.trans (by norm_num))).mp hmem)
  · exact childATap_Q_out_core_inj (isB := false) (sgn := sgn) cb hp hτ hs hc0 hc_inj ht_δH ht_cLam

end ChildATapBumpedCaseAOuter

#print axioms Poincare4DModern.Core.childATap_bumpedCaseA_outer_package

end Poincare4DModern.Core
