import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_05A1_ChildACollarEntry4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellCaseALongitudeCollar4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_19_HighBandCoreClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact local ChildA entry for the angularly corrected Case-A shell.
The entry is chosen inside a fixed band of the ambient twist, not just
pointwise on the boundary. Thus the old immersion and shell-exit proof
survive both corrections, with explicit positive uniform margins. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Images of the two corrected shell maps agree exactly with the old
image on the common fixed band. The statement holds for any source
subset, including the full thick torus, with no smallness condition
on the shell parameters. -/
theorem cdx25p1_bumped_image_mem_iff_of_fixedBand
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool)
    (D : Set Euc4) (z : Euc4) (hz : |torusThickInvV z 1| ≤ 1 / 4) :
    (z ∈ cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn '' D ↔
      z ∈ s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn '' D) ∧
    (z ∈ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn '' D ↔
      z ∈ s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn '' D) := by
  have hb := cdxUltra25_angularTwist_eq_near_axis (Real.pi / 2 + 1 / 8) hz
  have hw := cdxUltra25_wideAngularTwist_eq_near_axis (Real.pi / 2 + 1 / 8)
    (hz.trans (by norm_num))
  constructor
  · constructor
    · rintro ⟨x, hx, heq⟩
      refine ⟨x, hx, (cdxUltra25_angularTwist_leftInverse (Real.pi / 2 + 1 / 8)).injective ?_⟩
      exact heq.trans hb.symm
    · rintro ⟨x, hx, heq⟩
      exact ⟨x, hx, (congrArg (cdxUltra25_angularTwist (Real.pi / 2 + 1 / 8)) heq).trans hb⟩
  · constructor
    · rintro ⟨x, hx, heq⟩
      refine ⟨x, hx, (cdxUltra25_wideAngularTwist_leftInverse (Real.pi / 2 + 1 / 8)).injective ?_⟩
      exact heq.trans hw.symm
    · rintro ⟨x, hx, heq⟩
      exact ⟨x, hx, (congrArg (cdxUltra25_wideAngularTwist (Real.pi / 2 + 1 / 8)) heq).trans hw⟩

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {T : Euc4 → M} {V_inj : Set Euc4}
  {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
  {C : SmoothCap4D b}

/-- The compact complete attaching region has a uniform neighborhood
on which both torus-coordinate twists are the identity. -/
theorem cdx25p1_exists_longitude_fixedBand_margin
    {isB : Bool} (tr : S2BCollarTransition T V_inj C isB) :
    ∃ d : ℝ, 0 < d ∧
      ∀ z ∈ Metric.thickening d s2bAttachingCompact,
        z ∈ tr.W_col ∧ |torusThickInvV (tr.H z) 1| < 1 / 4 := by
  let f : Euc4 → ℝ := fun z => |torusThickInvV (tr.H z) 1|
  have hV : ContDiffOn ℝ ∞ (fun z => torusThickInvV (tr.H z)) tr.W_col :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).comp
      tr.hH_cd (fun z hz => tr.hV_sub_dom (tr.hH_mapsTo hz))
  have hf : ContinuousOn f tr.W_col :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
      hV.continuousOn).abs
  let U := tr.W_col ∩ f ⁻¹' Set.Iio (1 / 4)
  have Uo : IsOpen U := hf.isOpen_inter_preimage tr.hW_open isOpen_Iio
  have hsub : s2bAttachingCompact ⊆ U := by
    intro z hz
    have hz' : ‖euc4FstCLM z‖ = 1 ∧ ‖euc4SndCLM z‖ ≤ 1 := hz
    let p : attachingRegion :=
      ⟨(⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr hz'.1.le⟩,
        ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz'.2⟩),
        mem_sphere_zero_iff_norm.mpr hz'.1⟩
    have hzp : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    refine ⟨tr.hAtt_sub hz, ?_⟩
    change |torusThickInvV (tr.H z) 1| < 1 / 4
    rw [← hzp, tr.hH_att]
    cases isB
    · exact (cdxUltra25_basisA_normal_small p).trans_lt (by norm_num)
    · exact (cdxUltra25_basisB_normal_small p).trans_lt (by norm_num)
  obtain ⟨d, hd, hdsub⟩ :=
    s2bAttachingCompact_isCompact.exists_thickening_subset_open Uo hsub
  exact ⟨d, hd, fun z hz => hdsub hz⟩

/-- Radial normalization puts any point sufficiently near the outer
disk boundary (with full closed normal disk) in the common fixed band.
This radius is chosen before the shell parameters. -/
theorem cdx25p1_exists_longitude_fixedBand_radius
    {isB : Bool} (tr : S2BCollarTransition T V_inj C isB)
    {r_lo : ℝ} (hr0 : 1 / 2 ≤ r_lo) (hr1 : r_lo < 1) :
    ∃ r' : ℝ, r_lo ≤ r' ∧ r' < 1 ∧
      ∀ z : Euc4, r' < ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 1 →
        ‖euc4SndCLM z‖ ≤ 1 →
        z ∈ tr.W_col ∧ |torusThickInvV (tr.H z) 1| < 1 / 4 := by
  obtain ⟨d, hd, hband⟩ := cdx25p1_exists_longitude_fixedBand_margin tr
  let r' : ℝ := max r_lo (1 - d / 2)
  refine ⟨r', le_max_left _ _, max_lt hr1 (by linarith), ?_⟩
  intro z hz0 hz1 hz2
  let u := euc4FstCLM z
  let v := euc4SndCLM z
  have hu0 : 0 < ‖u‖ := by
    have hr := hr0.trans (le_max_left r_lo (1 - d / 2))
    change r' < ‖u‖ at hz0
    linarith
  let q := euc2ProdToEuc4 (‖u‖⁻¹ • u, v)
  have hq : q ∈ s2bAttachingCompact := by
    change ‖(euc4ToEuc2Prod q).1‖ = 1 ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1
    dsimp only [q]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu0.le),
      inv_mul_cancel₀ hu0.ne']
    exact ⟨rfl, hz2⟩
  apply hband z
  refine Metric.mem_thickening_iff.mpr ⟨q, hq, ?_⟩
  rw [dist_eq_norm]
  have hzu : euc2ProdToEuc4 (u,v) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
  rw [← hzu]
  have hdist := norm_euc2ProdToEuc4_sub_le u v (‖u‖⁻¹ • u) v
  have hu : ‖u‖ ≤ 1 := hz1
  have hn : ‖u - ‖u‖⁻¹ • u‖ = 1 - ‖u‖ := by
    rw [show u - ‖u‖⁻¹ • u = (1 - ‖u‖⁻¹) • u by module,
      norm_smul, Real.norm_eq_abs, abs_of_nonpos (by
        exact sub_nonpos.mpr ((one_le_inv₀ hu0).mpr hu))]
    rw [neg_sub, sub_mul, inv_mul_cancel₀ hu0.ne', one_mul]
  rw [hn, sub_self, norm_zero, add_zero] at hdist
  have hr := (le_max_right r_lo (1 - d / 2)).trans_lt hz0
  change 1 - d / 2 < ‖u‖ at hr
  exact hdist.trans_lt (by linarith)

/-- A positive uniform shell-expansion threshold yielding a smooth
longitude entry into the generic opposite B cap. It agrees pointwise
with both corrected shells on the boundary, is a local immersion
throughout the full normal fiber, and exits both shell images strictly.
The conclusion is local to the actual selected target torus; foreign
bodies and the continuation into the cap center are separate obligations. -/
theorem cdx25p1_exists_bumped_longitude_entry
    (tr : S2BCollarTransition T V_inj C true)
    {r_lo : ℝ} (hr0 : 1 / 2 ≤ r_lo) (hr1 : r_lo < 1) :
    ∃ (d c : ℝ), 0 < d ∧ d < 1 / 8 ∧ 0 < c ∧ c ≤ 1 / 2 ∧
      ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ},
        S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
        |τ| ≤ 1 / 32 → |φ| ≤ 1 / 64 → |s| ≤ 1 / 64 →
        ε_s + 3 * ε_t0 < d → ∀ sgn : Bool,
          let E := childA_entryMap (isB := false) tr τ φ s ε_s ε_t0 ε_t1 sgn c
          let D : Set Euc4 :=
            {z | 29 / 32 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1}
          (∃ U : Set Euc4, IsOpen U ∧ D ⊆ U ∧ ContDiffOn ℝ ∞ E U) ∧
          (∀ q : attachingRegion,
            C.disc.extMap (E (handleToEuc4 q.1)) =
              T (cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap q)) ∧
            C.disc.extMap (E (handleToEuc4 q.1)) =
              T (cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap q))) ∧
          (∀ z ∈ D, Function.Bijective (fderiv ℝ E z)) ∧
          (∀ z ∈ D, E z ∈ tr.W_col ∧ r_lo < ‖euc4FstCLM (E z)‖ ∧
            ‖euc4FstCLM (E z)‖ < 1 ∧ ‖euc4SndCLM (E z)‖ < 15 / 16 ∧
            |torusThickInvV (tr.H (E z)) 1| < 1 / 4) ∧
          (∀ z ∈ D, ‖euc4FstCLM z‖ < 1 →
            tr.H (E z) ∉ cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D ∧
            tr.H (E z) ∉ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D) := by
  obtain ⟨r', hrr', hr'1, hband⟩ := cdx25p1_exists_longitude_fixedBand_radius tr hr0 hr1
  obtain ⟨d, c, hd0, hd8, hc0, hc2, hE⟩ :=
    childA_exists_collar_entry (isB := false) tr (hr0.trans hrr') hr'1
      (η_c1 := 1) zero_lt_one
  refine ⟨d, c, hd0, hd8, hc0, hc2, ?_⟩
  intro τ φ s ε_s ε_t0 ε_t1 hp hτ hφ hs he sgn
  obtain ⟨hReg, hbdy, hBij, hBounds, hExit, _⟩ := hE hp hτ hφ hs he sgn
  refine ⟨hReg, ?_, hBij, ?_, ?_⟩
  · intro q
    rw [cdxUltra25_bumpedPinchedA_basisA_eq hp sgn q, cdxUltra25_widePinchedA_basisA_eq hp sgn q]
    exact ⟨hbdy q, hbdy q⟩
  · intro z hz
    have h := hBounds z hz
    have hband' := hband _ h.2.1 h.2.2.1.le (h.2.2.2.le.trans (by norm_num))
    exact ⟨h.1, hrr'.trans_lt h.2.1, h.2.2.1, h.2.2.2, hband'.2⟩
  · intro z hz hz1
    have h := hBounds z hz
    have hband' := hband _ h.2.1 h.2.2.1.le (h.2.2.2.le.trans (by norm_num))
    have hi := cdx25p1_bumped_image_mem_iff_of_fixedBand τ φ s ε_s ε_t0 ε_t1 sgn
      swarmFullThickTorus4D _ hband'.2.le
    exact ⟨fun hb => hExit z hz hz1 (hi.1.mp hb), fun hb => hExit z hz hz1 (hi.2.mp hb)⟩

#print axioms cdx25p1_bumped_image_mem_iff_of_fixedBand
#print axioms cdx25p1_exists_longitude_fixedBand_margin
#print axioms cdx25p1_exists_longitude_fixedBand_radius
#print axioms cdx25p1_exists_bumped_longitude_entry
end Poincare4DModern.Core
