import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_56C_ActualBFixedEnvelope4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_55A_LowSweepRegularity4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Positive normal thickness and regularity for the free puncture
after actual-B Sard translation. The full four-dimensional carrier,
not merely its two-dimensional central torus, lies in the same
controlled obstacle-free room. This still uses a freely chosen
puncture and does not assert the prescribed attaching seam. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

def cdxUltra25_freeThickModel (A : Set (BoundaryS1 × BoundaryS1)) : Set Euc4 :=
  (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
    torusThickMap p.1.1.1 p.1.2.1 p.2.1) '' (A ×ˢ Set.univ)

private theorem base_rot57 (w : Euc2) : cdxUltra25_rotByUnit torusBaseE0 w = w := by
  ext i; fin_cases i <;> simp [cdxUltra25_rotByUnit,torusBaseE0]

private theorem normal_zero57 (α : ℝ) (w : Euc2 × Euc2) :
    cdxUltra25_lowSweepNormal α torusBaseE0 torusBaseE0 (w,0) = cdxUltra25_lowSweep α w := by
  rw [cdxUltra25_lowSweepNormal_zero]
  unfold cdxUltra25_rotatedLowSweep
  rw [base_rot57,base_rot57]

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M}

/-- The actual corner-chart coordinate parametrization, with two
independent normal directions and chart translation. -/
def cdxUltra25_freeSweepCoord (C : SmoothChart4D M K) (α : ℝ) (v : Euc4) (t : ℝ)
    (z : Euc4) : Euc4 :=
  C.scaledAffine (cdxUltra25_lowSweepBodyMap α torusBaseE0 torusBaseE0 t z) + v

def cdxUltra25_freeSweepBody (C : SmoothChart4D M K) (α : ℝ) (v : Euc4) (t : ℝ)
    (z : Euc4) : M :=
  C.e.symm (cdxUltra25_freeSweepCoord C α v t z)

/-- Uniform shrinking works for ANY compact retained parameter domain,
including the freely selected stereographic puncture. The chart-coordinate
map is regular and the ambient map is smooth locally at every retained
point. -/
theorem cdxUltra25_exists_freeSweepBody_in_open
    (C : SmoothChart4D M K) (α : ℝ) (v : Euc4)
    (A : Set (BoundaryS1 × BoundaryS1)) (hA : IsCompact A)
    (U : Set M) (hU : IsOpen U)
    (hTarget : ∀ z ∈ cdxUltra25_lowSweepSet α, C.scaledAffine z+v ∈ C.e.target)
    (hCore : cdxUltra25_translatedLowSweepParam C α v '' A ⊆ U) :
    ∃ t : ℝ, 0 < t ∧ t < 1/8 ∧
      (cdxUltra25_freeSweepBody C α v t '' cdxUltra25_freeThickModel A) ⊆ U ∧
      InjOn (cdxUltra25_freeSweepBody C α v t) (cdxUltra25_freeThickModel A) ∧
      (∀ z ∈ cdxUltra25_freeThickModel A,
        ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞
          (cdxUltra25_freeSweepBody C α v t) z ∧
        Bijective (fderiv ℝ (cdxUltra25_freeSweepCoord C α v t) z)) := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let W := C.e.target ∩ C.e.symm ⁻¹' U
  have hW : IsOpen W := C.e.continuousOn_symm.isOpen_inter_preimage C.e.open_target hU
  let F : A × Euc2 → Euc4 := fun p =>
    C.scaledAffine (cdxUltra25_lowSweepNormal α torusBaseE0 torusBaseE0
      ((p.1.1.1.1,p.1.1.2.1),p.2)) + v
  have hp1 : Continuous (fun p : A × Euc2 => (p.1.1.1 : Euc2)) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))
  have hp2 : Continuous (fun p : A × Euc2 => (p.1.1.2 : Euc2)) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
  have hF : Continuous F := (C.scaledAffineHomeo.continuous.comp
      ((cdxUltra25_lowSweepNormal_contDiff α torusBaseE0 torusBaseE0).continuous.comp
        ((hp1.prodMk hp2).prodMk continuous_snd))).add continuous_const
  have hF0 (w : A) : F (w,0) ∉ Wᶜ := by
    change ¬ (C.scaledAffine (cdxUltra25_lowSweepNormal α torusBaseE0 torusBaseE0
      ((w.1.1.1,w.1.2.1),0)) + v ∉ W)
    rw [normal_zero57]
    exact not_not.mpr ⟨hTarget _ ⟨(w.1.1.1,w.1.2.1),⟨w.1.1.2,w.1.2.2⟩,rfl⟩,
      hCore ⟨w.1,w.2,rfl⟩⟩
  obtain ⟨δ,hδ,hSmall⟩ := swarmV5M2_compact_avoid_closed_of_c0_small hF hW.isClosed_compl hF0
  let t := min (δ/2) (1/16)
  have ht : 0 < t := lt_min (half_pos hδ) (by norm_num)
  have ht8 : t < 1/8 := (min_le_right _ _).trans_lt (by norm_num)
  have hSpec (z : Euc4) (hz : z ∈ cdxUltra25_freeThickModel A) :
      z ∈ torusThickOpenDom ∧ ‖t • torusThickInvV z‖ < 1/8 ∧
        cdxUltra25_freeSweepCoord C α v t z ∈ W := by
    obtain ⟨⟨w,n⟩,hw,rfl⟩ := hz
    have hp := mem_sphere_zero_iff_norm.mp w.1.2
    have hq := mem_sphere_zero_iff_norm.mp w.2.2
    have hn := mem_closedBall_zero_iff.mp n.2
    have htn : ‖t • (n:Euc2)‖ ≤ t := by
      rw [norm_smul,Real.norm_of_nonneg ht.le]
      exact mul_le_of_le_one_right ht.le hn
    refine ⟨torusThickMap_mem_openDom hp hq hn,?_,?_⟩
    · rw [(torusThickInv_leftInverse hp hq hn).2.2]
      exact htn.trans_lt ht8
    · have h := hSmall ⟨w,hw.1⟩ (t • n.1)
        (htn.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ)))
      change cdxUltra25_freeSweepCoord C α v t (torusThickMap w.1.1 w.2.1 n.1) ∈ W
      unfold cdxUltra25_freeSweepCoord
      rw [cdxUltra25_lowSweepBodyMap_at α torusBaseE0 torusBaseE0 t hp hq hn]
      exact not_not.mp h
  refine ⟨t,ht,ht8,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (hSpec z hz).2.2.2
  · intro z hz w hw h
    have hZ := hSpec z hz
    have hW' := hSpec w hw
    have he : cdxUltra25_freeSweepCoord C α v t z =
        cdxUltra25_freeSweepCoord C α v t w :=
      C.e.symm.injOn hZ.2.2.1 hW'.2.2.1 h
    have he' : cdxUltra25_lowSweepBodyMap α torusBaseE0 torusBaseE0 t z =
        cdxUltra25_lowSweepBodyMap α torusBaseE0 torusBaseE0 t w :=
      C.scaledAffineHomeo.injective (add_right_cancel he)
    rw [← cdxUltra25_lowSweepBodyInv_left α torusBaseE0 torusBaseE0 norm_torusBaseE0 norm_torusBaseE0
      ht.ne' hZ.1 hZ.2.1.le,
      ← cdxUltra25_lowSweepBodyInv_left α torusBaseE0 torusBaseE0 norm_torusBaseE0 norm_torusBaseE0
      ht.ne' hW'.1 hW'.2.1.le,he']
  · intro z hz
    have hZ := hSpec z hz
    have hFsm := (cdxUltra25_lowSweepBodyMap_smooth α torusBaseE0 torusBaseE0 t).contDiffAt
      (isOpen_torusThickOpenDom.mem_nhds hZ.1)
    have hReg := cdxUltra25_lowSweepBodyMap_bijective_fderiv α torusBaseE0 torusBaseE0
      norm_torusBaseE0 norm_torusBaseE0 ht.ne' hZ.1 hZ.2.1
    have hs : ContDiffAt ℝ ∞ (cdxUltra25_freeSweepCoord C α v t) z := by
      unfold cdxUltra25_freeSweepCoord SmoothChart4D.scaledAffine
      exact (contDiffAt_const.add (hFsm.const_smul C.scale)).add contDiffAt_const
    refine ⟨((contMDiffOn_symm_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt
      (C.e.open_target.mem_nhds hZ.2.2.1)).comp z hs.contMDiffAt,?_⟩
    have hd := hFsm.differentiableAt (by simp)
    unfold cdxUltra25_freeSweepCoord SmoothChart4D.scaledAffine
    rw [fderiv_add_const, fderiv_const_add]
    change Bijective (fderiv ℝ (C.scale • cdxUltra25_lowSweepBodyMap α torusBaseE0 torusBaseE0 t) z)
    rw [fderiv_const_smul hd]
    constructor
    · intro x y he
      apply hReg.1
      exact smul_right_injective _ C.scale_pos.ne' he
    · intro y
      obtain ⟨x,hx⟩ := hReg.2 (C.scale⁻¹ • y)
      refine ⟨x,?_⟩
      change C.scale • fderiv ℝ (cdxUltra25_lowSweepBodyMap α torusBaseE0 torusBaseE0 t) z x = y
      rw [hx,smul_smul,mul_inv_cancel₀ C.scale_pos.ne',one_smul]


section Actual

variable [SecondCountableTopology M] {r : M → HalfLine} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r
    (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- An actual regular full-thickness low sweep in the radius-four chart,
with one free round puncture, is disjoint from an arbitrary actual B
core and the common fixed obstacle envelope at every corner, with both
strict control budgets. This is not yet an attached branch. -/
theorem cdxUltra25_exists_actualB_regular_freeSweep
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (m : Qv.Q.S.κ) (α : ℝ)
    (C_B : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)))
    (Z : Set M) (hZ : IsClosed Z)
    (hClear : Disjoint ((Qv.Q.cornerChart m).chart.scaledEmbed '' cdxUltra25_lowSweepSet α) Z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v : Euc4, ‖v‖ < ε ∧ ∃ p q : BoundaryS1, ∃ R t : ℝ,
      0 < R ∧ 0 < t ∧ t < 1/8 ∧
      let C := (Qv.Q.cornerChart m).chart
      let A := Set.univ \ cdxUltra25_productStereo p q '' ball (0:Euc2) R
      let T := cdxUltra25_freeThickModel A
      let F := cdxUltra25_freeSweepBody C α v t
      let E := F '' T
      (({p} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {q})) ⊆ A ∧
      InjOn F T ∧
      (∀ z ∈ T, ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F z ∧
        Bijective (fderiv ℝ (cdxUltra25_freeSweepCoord C α v t) z)) ∧
      E ⊆ C.imgOpenBall ∧
      Disjoint E (Z ∪ Set.range C_B.disc.core) ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) E ∧
      HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) E ∧
      (∀ n, Disjoint E ((Qv.Q.cornerChart n).chart.scaledEmbed '' cdxUltra25_lowSweepFixedEnvelope)) := by
  obtain ⟨v,hv,p,q,R,δ,hR,hδ,hT,_,_,_,hSlices,hIn,hD,hBud1,hBud2,hAll⟩ :=
    cdxUltra25_exists_actualB_puncturedSweep_fixed_envelopes Qv hCorner_pw m α C_B Z hZ hClear ε hε
  let C := (Qv.Q.cornerChart m).chart
  let A := Set.univ \ cdxUltra25_productStereo p q '' ball (0:Euc2) R
  let U := Metric.thickening δ (cdxUltra25_translatedLowSweepParam C α v '' A)
  have hA : IsCompact A := cdxUltra25_productStereo_retained_compact p q R
  obtain ⟨t,ht,ht8,hSub,hI,hReg⟩ := cdxUltra25_exists_freeSweepBody_in_open C α v A hA U
    Metric.isOpen_thickening hT (Metric.self_subset_thickening hδ _)
  exact ⟨v,hv,p,q,R,t,hR,ht,ht8,hSlices,hI,hReg,hSub.trans hIn,
    hD.mono_left hSub,hBud1.mono hSub,hBud2.mono hSub,fun n => (hAll n).mono_left hSub⟩

end Actual

#print axioms cdxUltra25_exists_freeSweepBody_in_open
#print axioms cdxUltra25_exists_actualB_regular_freeSweep

end Poincare4DModern.Core
