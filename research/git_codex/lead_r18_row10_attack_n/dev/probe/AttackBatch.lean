import R10FFrameR45
import R10FJointR45
import R10FNonVacuityR45

set_option autoImplicit false
set_option maxRecDepth 4096

open Set Metric Topology Function Poincare4D
open scoped ContinuousMap

#print Poincare4D.FiniteOuterTorusTwist.outerTwist
#check @Poincare4D.CassonDesignRealization.ArbitraryTree.nodeBlock
#print Poincare4D.CassonDesignRealization.ArbitraryTree.nodeBlock
#check @Poincare4D.R10F.R42.stage_interior_normal_lt

namespace TestAttack

open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex)
open CoreCassonTarget (NoTerminalVertices rootKinks OpenAttachingRegion standardAttachingMap)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)
open ThreadingContract (OpenHandle OpenCollar)
open PlacementContractR3
open R10F.Corrected (FramedTower ClosedFrame MarkedStageChoice)
open R10F.Corrected.Model
open R10F.R41 R10F.R42 R10F.R43 R10F.R44 R10F.R45

-- TEST B: Pinched RepairedFramedTower with empty ClosedFrameLeafR45
def pinchFactor (Q : LevelTree) (r : ℝ) : ℝ :=
  (r - outerRadius (rootKinks Q) / 2) / (outerRadius (rootKinks Q) / 2)

def pinchCollar (Q : LevelTree) :
    C(OpenCollar Q (outerRadius (rootKinks Q) / 2),
      OpenCollar Q (outerRadius (rootKinks Q) / 2)) := by
  let R := outerRadius (rootKinks Q)
  have hR : 0 < R := outerRadius_pos _
  have hR2 : 0 < R / 2 := half_pos hR
  refine ⟨fun u => ⟨(u.val.1, ⟨((pinchFactor Q ‖u.val.1.val‖ : ℝ) : ℂ) * u.val.2.val, by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hgt : R / 2 < ‖u.val.1.val‖ := u.property
    have hle : ‖u.val.1.val‖ ≤ R := mem_closedBall_zero_iff.mp u.val.1.property
    have hpf_pos : 0 < pinchFactor Q ‖u.val.1.val‖ := by
      dsimp [pinchFactor]; exact div_pos (sub_pos.mpr hgt) hR2
    have hpf_le : pinchFactor Q ‖u.val.1.val‖ ≤ 1 := by
      dsimp [pinchFactor]; rw [div_le_one hR2]; linarith
    rw [abs_of_pos hpf_pos]
    have h2 : ‖u.val.2.val‖ < normalRadius := mem_ball_zero_iff.mp u.val.2.property
    nlinarith [norm_nonneg u.val.2.val]⟩), u.property⟩, ?_⟩
  have h1 : Continuous fun u : OpenCollar Q (R / 2) => u.val.1 :=
    continuous_fst.comp continuous_subtype_val
  have h2 : Continuous fun u : OpenCollar Q (R / 2) => u.val.2.val :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have hpf : Continuous fun u : OpenCollar Q (R / 2) => pinchFactor Q ‖u.val.1.val‖ := by
    unfold pinchFactor
    exact (((continuous_subtype_val.comp h1).norm.sub continuous_const).div_const _)
  exact (h1.prodMk (((Complex.continuous_ofReal.comp hpf).mul h2).subtype_mk _)).subtype_mk _

theorem pinchCollar_embedding (Q : LevelTree) : IsEmbedding (pinchCollar Q) := by
  let R := outerRadius (rootKinks Q)
  have hR2 : 0 < R / 2 := half_pos (outerRadius_pos _)
  let inv : OpenCollar Q (R / 2) → OpenHandle Q := fun w =>
    (w.val.1, ⟨((pinchFactor Q ‖w.val.1.val‖)⁻¹ : ℂ) * w.val.2.val, by
      -- Wait: inv doesn't map ALL of OpenCollar into OpenHandle, only into ℂ × ℂ!
      sorry⟩)
  sorry

-- Better: use ℂ × ℂ as codomain of left inverse!
theorem pinchCollar_embedding' (Q : LevelTree) : IsEmbedding (pinchCollar Q) := by
  let R := outerRadius (rootKinks Q)
  have hR2 : 0 < R / 2 := half_pos (outerRadius_pos _)
  let inv : OpenCollar Q (R / 2) → ℂ × ℂ := fun w =>
    (w.val.1.val, ((pinchFactor Q ‖w.val.1.val‖)⁻¹ : ℝ) * w.val.2.val)
  have hinv_cont : Continuous inv := by
    have h1 : Continuous fun w : OpenCollar Q (R / 2) => w.val.1.val :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have h2 : Continuous fun w : OpenCollar Q (R / 2) => w.val.2.val :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have hpf : Continuous fun w : OpenCollar Q (R / 2) => pinchFactor Q ‖w.val.1.val‖ := by
      unfold pinchFactor
      exact ((h1.norm.sub continuous_const).div_const _)
    have hne : ∀ w : OpenCollar Q (R / 2), pinchFactor Q ‖w.val.1.val‖ ≠ 0 := fun w => by
      dsimp [pinchFactor]
      exact (div_pos (sub_pos.mpr w.property) hR2).ne'
    exact h1.prodMk ((Complex.continuous_ofReal.comp (hpf.inv₀ hne)).mul h2)
  have hcomp : inv ∘ pinchCollar Q = fun u : OpenCollar Q (R / 2) => (u.val.1.val, u.val.2.val) := by
    funext u
    apply Prod.ext rfl
    change (((pinchFactor Q ‖u.val.1.val‖)⁻¹ : ℝ) : ℂ) *
      (((pinchFactor Q ‖u.val.1.val‖ : ℝ) : ℂ) * u.val.2.val) = u.val.2.val
    rw [← mul_assoc, ← Complex.ofReal_mul]
    have hne : pinchFactor Q ‖u.val.1.val‖ ≠ 0 := by
      dsimp [pinchFactor]; exact (div_pos (sub_pos.mpr u.property) hR2).ne'
    rw [inv_mul_cancel₀ hne, Complex.ofReal_one, one_mul]
  have hemb : IsEmbedding (fun u : OpenCollar Q (R / 2) => (u.val.1.val, u.val.2.val)) :=
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal
  exact IsEmbedding.of_comp (pinchCollar Q).continuous hinv_cont (hcomp ▸ hemb)

def pinchedRepairedFramedTower (Q : LevelTree) : RepairedFramedTower (Stage Q 5) Q := by
  let R := outerRadius (rootKinks Q)
  have hR : 0 < R := outerRadius_pos _
  let F₀ := frameOnCorrectedStage Q (R / 2) (half_pos hR) (half_lt_self hR)
  exact {
    base := {
      intoLevel := ContinuousMap.id _
      tower_embedding := IsClosedEmbedding.id
      cut := R / 2
      cut_pos := half_pos hR
      cut_lt := half_lt_self hR
      frame := F₀.frame.comp (pinchCollar Q)
      frame_embedding := F₀.frame_embedding.comp (pinchCollar_embedding' Q)
      frame_root := fun a x hx => by
        have hpx : pinchCollar Q x = x := by
          apply Subtype.ext; apply Prod.ext rfl; apply Subtype.ext
          have hn : ‖x.val.1.val‖ = R := by
            have hb : x.val.1.val = a.1.val := congrArg (fun z : OpenHandle Q => z.1.val) hx
            rw [hb, mem_sphere_zero_iff_norm.mp a.1.property]
          have hpf : pinchFactor Q ‖x.val.1.val‖ = 1 := by
            dsimp [pinchFactor]; rw [hn]; field_simp [(half_pos hR).ne']; ring
          change ((pinchFactor Q ‖x.val.1.val‖ : ℝ) : ℂ) * x.val.2.val = x.val.2.val
          rw [hpf, Complex.ofReal_one, one_mul]
        change F₀.frame (pinchCollar Q x) = F₀.intoLevel (rootOpen Q 5 a)
        rw [hpx]
        exact F₀.frame_root a x hx }
    frame_in_tower := fun y _ => ⟨y, rfl⟩ }

theorem pinched_closedFrame_empty (Q : LevelTree) :
    IsEmpty (ClosedFrameLeafR45 (pinchedRepairedFramedTower Q)) := by
  refine ⟨fun A => ?_⟩
  let R := outerRadius (rootKinks Q)
  have hR : 0 < R := outerRadius_pos _
  have hR2 : 0 < R / 2 := half_pos hR
  have hcut : A.closedCut < R / 2 := A.closedCut_lt
  have hnr : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
  let p0 : ClosedCollar Q A.closedCut :=
    ⟨(⟨(R / 2 : ℂ), mem_closedBall_zero_iff.mpr (by
        rw [Complex.norm_real, Real.norm_of_nonneg hR2.le]; linarith)⟩,
      ⟨0, mem_closedBall_self hnr.le⟩),
     by change A.closedCut ≤ ‖(R / 2 : ℂ)‖; rw [Complex.norm_real, Real.norm_of_nonneg hR2.le]; exact hcut.le⟩
  let p1 : ClosedCollar Q A.closedCut :=
    ⟨(⟨(R / 2 : ℂ), mem_closedBall_zero_iff.mpr (by
        rw [Complex.norm_real, Real.norm_of_nonneg hR2.le]; linarith)⟩,
      ⟨((normalRadius / 2 : ℝ) : ℂ), mem_closedBall_zero_iff.mpr (by
        rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hnr).le]; linarith)⟩),
     by change A.closedCut ≤ ‖(R / 2 : ℂ)‖; rw [Complex.norm_real, Real.norm_of_nonneg hR2.le]; exact hcut.le⟩
  have hpne : p0 ≠ p1 := by
    intro h
    have h2 := congrArg (fun z : ClosedCollar Q A.closedCut => z.val.2.val) h
    change (0 : ℂ) = ((normalRadius / 2 : ℝ) : ℂ) at h2
    exact (Complex.ofReal_ne_zero.mpr (half_pos hnr).ne') h2.symm
  let rseq (n : ℕ) : ℝ := R / 2 + (R / 2) / ((n : ℝ) + 2)
  have hr_gt (n : ℕ) : R / 2 < rseq n := by
    dsimp [rseq]; linarith [div_pos hR2 (show (0 : ℝ) < (n : ℝ) + 2 by positivity)]
  have hr_le (n : ℕ) : rseq n ≤ R := by
    dsimp [rseq]
    have h1 : (R / 2) / ((n : ℝ) + 2) ≤ R / 2 :=
      div_le_self hR2.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hr_pos (n : ℕ) : 0 < rseq n := hR2.trans (hr_gt n)
  let u (n : ℕ) : OpenCollar Q (R / 2) :=
    ⟨(⟨(rseq n : ℂ), mem_closedBall_zero_iff.mpr (by
        rw [Complex.norm_real, Real.norm_of_nonneg (hr_pos n).le]; exact hr_le n)⟩,
      ⟨0, mem_ball_self hnr⟩),
     by change R / 2 < ‖(rseq n : ℂ)‖; rw [Complex.norm_real, Real.norm_of_nonneg (hr_pos n).le]; exact hr_gt n⟩
  let v (n : ℕ) : OpenCollar Q (R / 2) :=
    ⟨(⟨(rseq n : ℂ), mem_closedBall_zero_iff.mpr (by
        rw [Complex.norm_real, Real.norm_of_nonneg (hr_pos n).le]; exact hr_le n)⟩,
      ⟨((normalRadius / 2 : ℝ) : ℂ), mem_ball_zero_iff.mpr (by
        rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hnr).le]; linarith)⟩),
     by change R / 2 < ‖(rseq n : ℂ)‖; rw [Complex.norm_real, Real.norm_of_nonneg (hr_pos n).le]; exact hr_gt n⟩
  have hr_tend : Filter.Tendsto rseq Filter.atTop (𝓝 (R / 2)) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (R / 2) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa [rseq] using tendsto_const_nhds.add h0
  have hu_tend : Filter.Tendsto (fun n => A.restrict (u n)) Filter.atTop (𝓝 p0) := by
    rw [tendsto_subtype_rng, Prod.tendsto_iff]
    constructor
    · rw [tendsto_subtype_rng]
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tend
    · exact tendsto_const_nhds
  have hv_tend : Filter.Tendsto (fun n => A.restrict (v n)) Filter.atTop (𝓝 p1) := by
    rw [tendsto_subtype_rng, Prod.tendsto_iff]
    constructor
    · rw [tendsto_subtype_rng]
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tend
    · exact tendsto_const_nhds
  have hMu : Filter.Tendsto (fun n => A.map (A.restrict (u n))) Filter.atTop (𝓝 (A.map p0)) :=
    A.map.continuous.continuousAt.tendsto.comp hu_tend
  have hMv : Filter.Tendsto (fun n => A.map (A.restrict (v n))) Filter.atTop (𝓝 (A.map p1)) :=
    A.map.continuous.continuousAt.tendsto.comp hv_tend
  let q0 : ClosedCollar Q ((R / 2) / 2) :=
    ⟨(⟨(R / 2 : ℂ), mem_closedBall_zero_iff.mpr (by
        rw [Complex.norm_real, Real.norm_of_nonneg hR2.le]; linarith)⟩,
      ⟨0, mem_closedBall_self hnr.le⟩),
     by change (R / 2) / 2 ≤ ‖(R / 2 : ℂ)‖; rw [Complex.norm_real, Real.norm_of_nonneg hR2.le]; linarith⟩
  have hpu_tend : Filter.Tendsto
      (fun n => collarRestriction Q ((R / 2) / 2) (R / 2) (half_lt_self hR2) (pinchCollar Q (u n)))
      Filter.atTop (𝓝 q0) := by
    rw [tendsto_subtype_rng, Prod.tendsto_iff]
    constructor
    · rw [tendsto_subtype_rng]
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tend
    · rw [tendsto_subtype_rng]
      simp [pinchCollar, collarRestriction, u, q0]
  have hpv_tend : Filter.Tendsto
      (fun n => collarRestriction Q ((R / 2) / 2) (R / 2) (half_lt_self hR2) (pinchCollar Q (v n)))
      Filter.atTop (𝓝 q0) := by
    rw [tendsto_subtype_rng, Prod.tendsto_iff]
    constructor
    · rw [tendsto_subtype_rng]
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tend
    · rw [tendsto_subtype_rng]
      have hpf0 : Filter.Tendsto (fun n => pinchFactor Q ‖(rseq n : ℂ)‖) Filter.atTop (𝓝 0) := by
        have : (fun n => pinchFactor Q ‖(rseq n : ℂ)‖) = fun n => (rseq n - R / 2) / (R / 2) := by
          funext n; dsimp [pinchFactor]; rw [Complex.norm_real, Real.norm_of_nonneg (hr_pos n).le]
        rw [this]
        have hsub : Filter.Tendsto (fun n => rseq n - R / 2) Filter.atTop (𝓝 (R / 2 - R / 2)) :=
          hr_tend.sub tendsto_const_nhds
        rw [sub_self] at hsub
        simpa using hsub.div_const (R / 2)
      have hmul : Filter.Tendsto
          (fun n => ((pinchFactor Q ‖(rseq n : ℂ)‖ : ℝ) : ℂ) * ((normalRadius / 2 : ℝ) : ℂ))
          Filter.atTop (𝓝 (((0 : ℝ) : ℂ) * ((normalRadius / 2 : ℝ) : ℂ))) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hpf0).mul tendsto_const_nhds
      simpa [pinchCollar, collarRestriction, v, q0] using hmul
  have hMu' : Filter.Tendsto (fun n => A.map (A.restrict (u n))) Filter.atTop
      (𝓝 (correctedAnnulus Q ((R / 2) / 2) (half_pos hR2) q0)) := by
    have heq : (fun n => A.map (A.restrict (u n))) =
        (fun n => correctedAnnulus Q ((R / 2) / 2) (half_pos hR2)
          (collarRestriction Q ((R / 2) / 2) (R / 2) (half_lt_self hR2) (pinchCollar Q (u n)))) := by
      funext n; exact A.frame_eq (u n)
    rw [heq]
    exact (correctedAnnulus Q ((R / 2) / 2) (half_pos hR2)).continuous.continuousAt.tendsto.comp hpu_tend
  have hMv' : Filter.Tendsto (fun n => A.map (A.restrict (v n))) Filter.atTop
      (𝓝 (correctedAnnulus Q ((R / 2) / 2) (half_pos hR2) q0)) := by
    have heq : (fun n => A.map (A.restrict (v n))) =
        (fun n => correctedAnnulus Q ((R / 2) / 2) (half_pos hR2)
          (collarRestriction Q ((R / 2) / 2) (R / 2) (half_lt_self hR2) (pinchCollar Q (v n)))) := by
      funext n; exact A.frame_eq (v n)
    rw [heq]
    exact (correctedAnnulus Q ((R / 2) / 2) (half_pos hR2)).continuous.continuousAt.tendsto.comp hpv_tend
  have heq0 : A.map p0 = correctedAnnulus Q ((R / 2) / 2) (half_pos hR2) q0 :=
    tendsto_nhds_unique hMu hMu'
  have heq1 : A.map p1 = correctedAnnulus Q ((R / 2) / 2) (half_pos hR2) q0 :=
    tendsto_nhds_unique hMv hMv'
  exact hpne (A.embedding.injective (heq0.trans heq1.symm))

end TestAttack
