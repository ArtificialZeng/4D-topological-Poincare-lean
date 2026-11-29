import R10FJointR45

/-!
# Independent Attack of R4.5: Refutation of Leaf `CF` (`Poincare4D.R10X`)

Constructs an explicit `RepairedFramedTower (Stage Q 5) Q` (`pinchedRepairedFramedTower Q`,
with `intoLevel = id` and `cut = outerRadius (rootKinks Q) / 2`) whose open collar
pinches the normal disk to `0` as `‖z.1‖ → cut⁺`, and proves that
`ClosedFrameLeafR45 (pinchedRepairedFramedTower Q)` is EMPTY for every `LevelTree` `Q`
(instantiated on `unary`, `unaryPos`, `binaryMixed`).
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.style.haveILetI false

namespace Poincare4D.R10X

open Set Metric Topology Function
open scoped ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (rootKinks)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)
open ThreadingContract (OpenHandle OpenCollar)
open PlacementContractR3 (Stage ClosedCollar collarRestriction)
open JointAssociation (unary)
open R10F.Corrected.Model (correctedAnnulus frameOnCorrectedStage)
open R10F.R44 (RepairedFramedTower)
open R10F.R45 (ClosedFrameLeafR45 unaryPos binaryMixed)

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
  let inv : OpenCollar Q (R / 2) → ℂ × ℂ := fun w =>
    (w.val.1.val, ((pinchFactor Q ‖w.val.1.val‖)⁻¹ : ℝ) * w.val.2.val)
  have hinv_cont : Continuous inv := by
    have h1 : Continuous fun w : OpenCollar Q (R / 2) => w.val.1.val :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have h2 : Continuous fun w : OpenCollar Q (R / 2) => w.val.2.val :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have hpf : Continuous fun w : OpenCollar Q (R / 2) => pinchFactor Q ‖w.val.1.val‖ := by
      unfold pinchFactor; exact ((h1.norm.sub continuous_const).div_const _)
    have hne : ∀ w : OpenCollar Q (R / 2), pinchFactor Q ‖w.val.1.val‖ ≠ 0 := fun w => by
      dsimp [pinchFactor]; exact (div_pos (sub_pos.mpr w.property) hR2).ne'
    exact h1.prodMk ((Complex.continuous_ofReal.comp (hpf.inv₀ hne)).mul h2)
  have hcomp : inv ∘ pinchCollar Q = fun u : OpenCollar Q (R / 2) => (u.val.1.val, u.val.2.val) := by
    funext u; apply Prod.ext
    · rfl
    · change (((pinchFactor Q ‖u.val.1.val‖)⁻¹ : ℝ) : ℂ) *
        (((pinchFactor Q ‖u.val.1.val‖ : ℝ) : ℂ) * u.val.2.val) = u.val.2.val
      rw [← mul_assoc, ← Complex.ofReal_mul]
      have hne : pinchFactor Q ‖u.val.1.val‖ ≠ 0 := by
        dsimp [pinchFactor]; exact (div_pos (sub_pos.mpr u.property) hR2).ne'
      rw [inv_mul_cancel₀ hne, Complex.ofReal_one, one_mul]
  exact IsEmbedding.of_comp (pinchCollar Q).continuous hinv_cont
    (hcomp ▸ ((IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal))

/-- Explicit `RepairedFramedTower (Stage Q 5) Q` with `intoLevel = id` whose open collar
pinches the normal disk to `0` as `‖z.1‖ → cut⁺`. -/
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
      frame_embedding := F₀.frame_embedding.comp (pinchCollar_embedding Q)
      frame_root := fun a x hx => by
        have hpx : pinchCollar Q x = x := by
          apply Subtype.ext; apply Prod.ext
          · rfl
          · apply Subtype.ext
            have hn : ‖x.val.1.val‖ = R := by
              have hb : x.val.1.val = a.1.val := congrArg (fun z : OpenHandle Q => z.1.val) hx
              rw [hb, mem_sphere_zero_iff_norm.mp a.1.property]
            have hpf : pinchFactor Q ‖x.val.1.val‖ = 1 := by
              rw [hn]; dsimp [pinchFactor, R]
              have hne : outerRadius (rootKinks Q) / 2 ≠ 0 := (half_pos hR).ne'
              have hsub : outerRadius (rootKinks Q) - outerRadius (rootKinks Q) / 2 =
                  outerRadius (rootKinks Q) / 2 := by ring
              rw [hsub, div_self hne]
            change ((pinchFactor Q ‖x.val.1.val‖ : ℝ) : ℂ) * x.val.2.val = x.val.2.val
            rw [hpf, Complex.ofReal_one, one_mul]
        change F₀.frame (pinchCollar Q x) = F₀.intoLevel (PlacementContractR3.rootOpen Q 5 a)
        rw [hpx]; exact F₀.frame_root a x hx }
    frame_in_tower := fun y _ => ⟨y, rfl⟩ }

/-- REFUTATION OF LEAF `CF`: `ClosedFrameLeafR45 (pinchedRepairedFramedTower Q)` is EMPTY
for every tree `Q`. -/
theorem cf_false_on_pinched (Q : LevelTree) :
    IsEmpty (ClosedFrameLeafR45 (pinchedRepairedFramedTower Q)) := by
  refine ⟨fun A => ?_⟩
  let R := outerRadius (rootKinks Q)
  have hR : 0 < R := outerRadius_pos _
  have hR2 : 0 < R / 2 := half_pos hR
  have hcut : A.closedCut < R / 2 := A.closedCut_lt
  have hnr : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
  let cR2 : ℂ := ((R / 2 : ℝ) : ℂ)
  have hcR2 : ‖cR2‖ = R / 2 := by
    dsimp [cR2]; rw [Complex.norm_real, Real.norm_of_nonneg hR2.le]
  let p0 : ClosedCollar Q A.closedCut :=
    ⟨(⟨cR2, mem_closedBall_zero_iff.mpr (by rw [hcR2]; linarith)⟩, ⟨0, mem_closedBall_self hnr.le⟩),
     by change A.closedCut ≤ ‖cR2‖; rw [hcR2]; exact hcut.le⟩
  let p1 : ClosedCollar Q A.closedCut :=
    ⟨(⟨cR2, mem_closedBall_zero_iff.mpr (by rw [hcR2]; linarith)⟩,
      ⟨((normalRadius / 2 : ℝ) : ℂ), mem_closedBall_zero_iff.mpr (by
        rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hnr).le]; linarith)⟩),
     by change A.closedCut ≤ ‖cR2‖; rw [hcR2]; exact hcut.le⟩
  have hpne : p0 ≠ p1 := fun h =>
    (Complex.ofReal_ne_zero.mpr (half_pos hnr).ne')
      (congrArg (fun z : ClosedCollar Q A.closedCut => z.val.2.val) h).symm
  let rseq (n : ℕ) : ℝ := R / 2 + (R / 2) / ((n : ℝ) + 2)
  have hr_gt (n : ℕ) : R / 2 < rseq n := by
    dsimp [rseq]; linarith [div_pos hR2 (show (0 : ℝ) < (n : ℝ) + 2 by positivity)]
  have hr_le (n : ℕ) : rseq n ≤ R := by
    dsimp [rseq]; linarith [div_le_self hR2.le (show (1 : ℝ) ≤ (n : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) n])]
  have hr_pos (n : ℕ) : 0 < rseq n := hR2.trans (hr_gt n)
  let u (n : ℕ) : OpenCollar Q (R / 2) :=
    ⟨(⟨(rseq n : ℂ), mem_closedBall_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_of_nonneg (hr_pos n).le]; exact hr_le n)⟩,
      ⟨0, mem_ball_self hnr⟩),
     by change R / 2 < ‖(rseq n : ℂ)‖; rw [Complex.norm_real, Real.norm_of_nonneg (hr_pos n).le]; exact hr_gt n⟩
  let v (n : ℕ) : OpenCollar Q (R / 2) :=
    ⟨(⟨(rseq n : ℂ), mem_closedBall_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_of_nonneg (hr_pos n).le]; exact hr_le n)⟩,
      ⟨((normalRadius / 2 : ℝ) : ℂ), mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hnr).le]; linarith)⟩),
     by change R / 2 < ‖(rseq n : ℂ)‖; rw [Complex.norm_real, Real.norm_of_nonneg (hr_pos n).le]; exact hr_gt n⟩
  have hr_tend : Filter.Tendsto rseq Filter.atTop (𝓝 (R / 2)) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (R / 2) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa [rseq] using tendsto_const_nhds.add h0
  have hcr_tend : Filter.Tendsto (fun n : ℕ => (rseq n : ℂ)) Filter.atTop (𝓝 cR2) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tend
  have hMu : Filter.Tendsto (fun n => A.map (A.restrict (u n))) Filter.atTop (𝓝 (A.map p0)) :=
    A.map.continuous.continuousAt.tendsto.comp
      (tendsto_subtype_rng.mpr (by rw [Prod.tendsto_iff]; exact ⟨tendsto_subtype_rng.mpr hcr_tend, tendsto_const_nhds⟩))
  have hMv : Filter.Tendsto (fun n => A.map (A.restrict (v n))) Filter.atTop (𝓝 (A.map p1)) :=
    A.map.continuous.continuousAt.tendsto.comp
      (tendsto_subtype_rng.mpr (by rw [Prod.tendsto_iff]; exact ⟨tendsto_subtype_rng.mpr hcr_tend, tendsto_const_nhds⟩))
  let q0 : ClosedCollar Q ((R / 2) / 2) :=
    ⟨(⟨cR2, mem_closedBall_zero_iff.mpr (by rw [hcR2]; linarith)⟩, ⟨0, mem_closedBall_self hnr.le⟩),
     by change (R / 2) / 2 ≤ ‖cR2‖; rw [hcR2]; linarith⟩
  have hpu_tend : Filter.Tendsto
      (fun n => collarRestriction Q ((R / 2) / 2) (R / 2) (half_lt_self hR2) (pinchCollar Q (u n)))
      Filter.atTop (𝓝 q0) := by
    rw [tendsto_subtype_rng, Prod.tendsto_iff]
    exact ⟨tendsto_subtype_rng.mpr hcr_tend, tendsto_subtype_rng.mpr (by simp [pinchCollar, collarRestriction, u, q0])⟩
  have hpv_tend : Filter.Tendsto
      (fun n => collarRestriction Q ((R / 2) / 2) (R / 2) (half_lt_self hR2) (pinchCollar Q (v n)))
      Filter.atTop (𝓝 q0) := by
    rw [tendsto_subtype_rng, Prod.tendsto_iff]
    refine ⟨tendsto_subtype_rng.mpr hcr_tend, tendsto_subtype_rng.mpr ?_⟩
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
    have heq : (fun n => A.map (A.restrict (u n))) = fun n =>
        correctedAnnulus Q ((R / 2) / 2) (half_pos hR2)
          (collarRestriction Q ((R / 2) / 2) (R / 2) (half_lt_self hR2) (pinchCollar Q (u n))) :=
      funext fun n => A.frame_eq (u n)
    rw [heq]; exact (correctedAnnulus Q ((R / 2) / 2) (half_pos hR2)).continuous.continuousAt.tendsto.comp hpu_tend
  have hMv' : Filter.Tendsto (fun n => A.map (A.restrict (v n))) Filter.atTop
      (𝓝 (correctedAnnulus Q ((R / 2) / 2) (half_pos hR2) q0)) := by
    have heq : (fun n => A.map (A.restrict (v n))) = fun n =>
        correctedAnnulus Q ((R / 2) / 2) (half_pos hR2)
          (collarRestriction Q ((R / 2) / 2) (R / 2) (half_lt_self hR2) (pinchCollar Q (v n))) :=
      funext fun n => A.frame_eq (v n)
    rw [heq]; exact (correctedAnnulus Q ((R / 2) / 2) (half_pos hR2)).continuous.continuousAt.tendsto.comp hpv_tend
  exact hpne (A.embedding.injective ((tendsto_nhds_unique hMu hMu').trans (tendsto_nhds_unique hMv hMv').symm))

theorem cf_false_unary : IsEmpty (ClosedFrameLeafR45 (pinchedRepairedFramedTower unary)) :=
  cf_false_on_pinched unary
theorem cf_false_unaryPos : IsEmpty (ClosedFrameLeafR45 (pinchedRepairedFramedTower unaryPos)) :=
  cf_false_on_pinched unaryPos
theorem cf_false_binaryMixed : IsEmpty (ClosedFrameLeafR45 (pinchedRepairedFramedTower binaryMixed)) :=
  cf_false_on_pinched binaryMixed

end Poincare4D.R10X
