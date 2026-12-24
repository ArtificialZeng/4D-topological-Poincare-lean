import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25Seal_01_ConcreteSub25Assembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_05A1_ChildACollarEntry4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellCaseALongitudeCollar4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Case-A longitude entrance: restrict the actual collar transition to the
fixed band of the angular correction before choosing the shell parameters.
This keeps the original collar entry regular and transfers its exclusion
of the old shell to the corrected shell. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

lemma cdx25p1_basisB_fixedBand (p : attachingRegion) :
    |torusThickInvV (torusBasisBMap p) 1| < 1 / 4 := by
  let a := (1/8 : ℝ) * (p.1.2 : Euc 2) 1
  let b := (1/8 : ℝ) * (p.1.2 : Euc 2) 0
  let v := rotAngle2D a torusAntiE0
  have hv : ‖v‖ = 1 := by rw [show v = rotAngle2D a torusAntiE0 from rfl, norm_rotAngle2D, norm_torusAntiE0]
  have ha : |a| ≤ 1 / 8 := by
    dsimp only [a]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1/8)]
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 1).trans
      (mem_closedBall_zero_iff.mp p.1.2.2)
    linarith
  change |torusThickInvV (torusThickMap (rotAngle2D b torusAntiE0) p.1.1.1 v) 1| < _
  rw [(torusThickInv_leftInverse_open
    (by rw [norm_rotAngle2D, norm_torusAntiE0])
    (mem_sphere_zero_iff_norm.mp p.2)
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt (by rw [hv]; norm_num))
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt (by rw [hv]; norm_num))).2.2.1]
  change |(rotAngle2D a torusAntiE0) 1| < _
  rw [rotAngle2D_torusAntiE0]
  change |-Real.sin a| < _
  rw [abs_neg]
  exact (Real.abs_sin_le_abs.trans ha).trans_lt (by norm_num)

section Collar
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {T : Euc4 → M} {V : Set Euc4} {K_obs : Set M}
  {b : FramedDiskBoundary M K_obs} {C : SmoothCap4D b}

/-- Shrink both domains of the transition, retaining the entire attaching
region and the inverse, derivative and attachment identities. -/
def cdx25p1_fixedBandTransition
    (tr : S2BCollarTransition T V C true) : S2BCollarTransition T V C true := by
  let band : Set Euc4 := {z | |torusThickInvV z 1| < 1/4}
  have hcont : ContinuousOn (fun z : Euc4 => |torusThickInvV z 1|) torusThickOpenDom :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
      (((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn :
        ContinuousOn torusThickInvV torusThickOpenDom))).abs
  have hVopen : IsOpen (tr.V_col ∩ band) :=
    (hcont.mono tr.hV_sub_dom).isOpen_inter_preimage tr.hV_open isOpen_Iio
  have hWopen : IsOpen (tr.W_col ∩ tr.H ⁻¹' (tr.V_col ∩ band)) :=
    tr.hH_cd.continuousOn.isOpen_inter_preimage tr.hW_open hVopen
  have hAttBand (z : Euc4) (hz : z ∈ s2bAttachingCompact) : tr.H z ∈ band := by
    let p : attachingRegion := ⟨(⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr hz.1.le⟩,
      ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz.2⟩), mem_sphere_zero_iff_norm.mpr hz.1⟩
    have hEq : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    change |torusThickInvV (tr.H z) 1| < _
    rw [← hEq, tr.hH_att]
    exact cdx25p1_basisB_fixedBand p
  exact {
    W_col := tr.W_col ∩ tr.H ⁻¹' (tr.V_col ∩ band)
    V_col := tr.V_col ∩ band
    H := tr.H
    H_inv := tr.H_inv
    hW_open := hWopen
    hV_open := hVopen
    hAtt_sub := fun z hz => ⟨tr.hAtt_sub hz, tr.hH_mapsTo (tr.hAtt_sub hz), hAttBand z hz⟩
    hV_sub_inj := inter_subset_left.trans tr.hV_sub_inj
    hV_sub_dom := inter_subset_left.trans tr.hV_sub_dom
    hH_mapsTo := fun _ hz => hz.2
    hHinv_mapsTo := fun z hz => ⟨tr.hHinv_mapsTo hz.1, by
      change tr.H (tr.H_inv z) ∈ tr.V_col ∩ band
      rw [tr.hH_right z hz.1]; exact hz⟩
    hH_cd := tr.hH_cd.mono inter_subset_left
    hHinv_cd := tr.hHinv_cd.mono inter_subset_left
    hH_bij := fun z hz => tr.hH_bij z hz.1
    hHinv_bij := fun z hz => tr.hHinv_bij z hz.1
    hH_left := fun z hz => tr.hH_left z hz.1
    hH_right := fun z hz => tr.hH_right z hz.1
    hGH := fun z hz => tr.hGH z hz.1
    hCHinv := fun z hz => tr.hCHinv z hz.1
    hH_att := tr.hH_att
    hBdy_sub := fun p => ⟨tr.hBdy_sub p, cdx25p1_basisB_fixedBand p⟩
    hRad_neg := tr.hRad_neg
    hKer_vanish := tr.hKer_vanish }

end Collar

/-- Pointwise equality of membership in the two corrected shell images
on the full fixed band, not just equality of the prescribed seam. -/
theorem cdx25p1_bumped_image_iff_on_band
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (D : Set Euc4)
    {z : Euc4} (hz : |torusThickInvV z 1| ≤ 1/4) :
    (z ∈ cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn '' D ↔
      z ∈ s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn '' D) := by
  constructor
  · rintro ⟨w,hw,he⟩
    change cdxUltra25_angularTwist _ (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn w) = z at he
    refine ⟨w,hw,?_⟩
    apply (cdxUltra25_angularTwist_leftInverse (Real.pi/2+1/8)).injective
    exact he.trans (cdxUltra25_angularTwist_eq_near_axis _ hz).symm
  · rintro ⟨w,hw,he⟩
    refine ⟨w,hw,?_⟩
    change cdxUltra25_angularTwist _ (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn w) = z
    rw [he, cdxUltra25_angularTwist_eq_near_axis _ hz]

theorem cdx25p1_wide_image_iff_on_band
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (D : Set Euc4)
    {z : Euc4} (hz : |torusThickInvV z 1| ≤ 15/32) :
    (z ∈ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn '' D ↔
      z ∈ s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn '' D) := by
  constructor
  · rintro ⟨w,hw,he⟩
    change cdxUltra25_wideAngularTwist _ (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn w) = z at he
    refine ⟨w,hw,?_⟩
    apply (cdxUltra25_wideAngularTwist_leftInverse (Real.pi/2+1/8)).injective
    exact he.trans (cdxUltra25_wideAngularTwist_eq_near_axis _ hz).symm
  · rintro ⟨w,hw,he⟩
    refine ⟨w,hw,?_⟩
    change cdxUltra25_wideAngularTwist _ (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn w) = z
    rw [he, cdxUltra25_wideAngularTwist_eq_near_axis _ hz]

section Entry
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {T : Euc4 → M} {V : Set Euc4} {K_obs : Set M}
  {b : FramedDiskBoundary M K_obs} {C : SmoothCap4D b}

omit [SecondCountableTopology M] in
/-- Uniform entry annulus for the bumped and wide Case-A longitude.
The corrected shell does not require new derivatives or a new entry map;
the domain restriction makes the full entry lie in the fixed band. -/
theorem cdx25p1_exists_corrected_caseA_entry
    (tr : S2BCollarTransition T V C true)
    {r_lo : ℝ} (hrlo0 : 1/2 ≤ r_lo) (hrlo1 : r_lo < 1) :
    ∃ δ_entry c_Lam : ℝ, 0 < δ_entry ∧ δ_entry < 1/8 ∧ 0 < c_Lam ∧ c_Lam ≤ 1/2 ∧
      ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ},
        S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
        |τ| ≤ 1/32 → |φ| ≤ 1/64 → |s| ≤ 1/64 →
        ε_s + 3 * ε_t0 < δ_entry → ∀ sgn : Bool,
        let E := childA_entryMap (isB := false) tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam
        let K_ent : Set Euc4 :=
          {z | 29/32 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1}
        (∃ U : Set Euc4, IsOpen U ∧ K_ent ⊆ U ∧ ContDiffOn ℝ ∞ E U) ∧
        (∀ p : attachingRegion,
          C.disc.extMap (E (handleToEuc4 p.1)) =
            T (cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap p)) ∧
          C.disc.extMap (E (handleToEuc4 p.1)) =
            T (cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap p))) ∧
        (∀ z ∈ K_ent, Function.Bijective (fderiv ℝ E z)) ∧
        (∀ z ∈ K_ent, E z ∈ tr.W_col ∧
          r_lo < ‖euc4FstCLM (E z)‖ ∧ ‖euc4FstCLM (E z)‖ < 1 ∧
          ‖euc4SndCLM (E z)‖ < 15/16 ∧ |torusThickInvV (tr.H (E z)) 1| < 1/4) ∧
        (∀ z ∈ K_ent, ‖euc4FstCLM z‖ < 1 →
          tr.H (E z) ∉ cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D ∧
          tr.H (E z) ∉ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D) := by
  let tr' := cdx25p1_fixedBandTransition tr
  obtain ⟨δ, c, hδ, hδ8, hc, hc2, h⟩ :=
    childA_exists_collar_entry (isB := false) tr' hrlo0 hrlo1 (by norm_num : (0 : ℝ) < 1)
  refine ⟨δ,c,hδ,hδ8,hc,hc2,?_⟩
  intro τ φ s ε_s ε_t0 ε_t1 hp hτ hφ hs hsmall sgn
  obtain ⟨hSmooth,hBdy,hBij,hIn,hOut,_⟩ := h hp hτ hφ hs hsmall sgn
  refine ⟨hSmooth,?_,hBij,?_,?_⟩
  · intro p
    exact ⟨(hBdy p).trans (congrArg T (cdxUltra25_bumpedPinchedA_basisA_eq hp sgn p).symm),
      (hBdy p).trans (congrArg T (cdxUltra25_widePinchedA_basisA_eq hp sgn p).symm)⟩
  · intro z hz
    obtain ⟨hW,hr,h1,hn⟩ := hIn z hz
    exact ⟨hW.1,hr,h1,hn,hW.2.2⟩
  · intro z hz hz1
    have hn := (hIn z hz).1.2.2
    exact ⟨fun hmem => hOut z hz hz1
      ((cdx25p1_bumped_image_iff_on_band _ _ _ _ _ _ _ _ hn.le).mp hmem),
      fun hmem => hOut z hz hz1
      ((cdx25p1_wide_image_iff_on_band _ _ _ _ _ _ _ _ (hn.le.trans (by norm_num))).mp hmem)⟩

end Entry

#print axioms cdx25p1_basisB_fixedBand
#print axioms cdx25p1_fixedBandTransition
#print axioms cdx25p1_bumped_image_iff_on_band
#print axioms cdx25p1_wide_image_iff_on_band
#print axioms cdx25p1_exists_corrected_caseA_entry
end Poincare4DModern.Core
