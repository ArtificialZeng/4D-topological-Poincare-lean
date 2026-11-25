import R10FNonVacuityR45

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology Filter Function
open scoped ContinuousMap

namespace Poincare4D.R10X

open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices rootKinks OpenAttachingRegion standardAttachingMap)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius Plane)
open ThreadingContract (OpenHandle OpenCollar)
open PlacementContractR3 (Stage ClosedCollar)
open JointAssociation (unary)
open Poincare4D.R10F
open Poincare4D.R10F.R41
open Poincare4D.R10F.R44
open Poincare4D.R10F.R45

private theorem norm_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.ofReal x‖ = x := by
  rw [Complex.norm_real, Real.norm_of_nonneg hx]

/-- Radial normal-pinch factor `(‖z₁‖ - R/2) / (R/2)` on `OpenCollar Q (R/2)`,
vanishing as `‖z₁‖ → (R/2)⁺` and equal to `1` on the root sphere `‖z₁‖ = R`. -/
def pinchScale (Q : LevelTree) (z1 : ℂ) : ℝ :=
  (‖z1‖ - outerRadius (rootKinks Q) / 2) / (outerRadius (rootKinks Q) / 2)

theorem pinchScale_pos {Q : LevelTree}
    (u : OpenCollar Q (outerRadius (rootKinks Q) / 2)) :
    0 < pinchScale Q u.val.1.val := by
  have hR : 0 < outerRadius (rootKinks Q) := outerRadius_pos _
  have hu : outerRadius (rootKinks Q) / 2 < ‖u.val.1.val‖ := u.property
  exact div_pos (sub_pos.mpr hu) (half_pos hR)

theorem pinchScale_le_one {Q : LevelTree}
    (u : OpenCollar Q (outerRadius (rootKinks Q) / 2)) :
    pinchScale Q u.val.1.val ≤ 1 := by
  have hR : 0 < outerRadius (rootKinks Q) := outerRadius_pos _
  have hle : ‖u.val.1.val‖ ≤ outerRadius (rootKinks Q) :=
    mem_closedBall_zero_iff.mp u.val.1.property
  rw [pinchScale, div_le_one (half_pos hR)]
  linarith

/-- Self-embedding of `OpenCollar Q (R/2)` pinching the normal disk to radius `0`
as `‖z₁‖ → (R/2)⁺` while fixing the attaching root `‖z₁‖ = R` pointwise. -/
def pinchOpenCollar (Q : LevelTree) :
    C(OpenCollar Q (outerRadius (rootKinks Q) / 2),
      OpenCollar Q (outerRadius (rootKinks Q) / 2)) :=
  ⟨fun u =>
    ⟨(u.val.1,
      ⟨Complex.ofReal (pinchScale Q u.val.1.val) * u.val.2.val, by
        rw [mem_ball_zero_iff, norm_mul, norm_ofReal_nonneg (pinchScale_pos u).le]
        have h2 : ‖u.val.2.val‖ < normalRadius := mem_ball_zero_iff.mp u.val.2.property
        have h1 : pinchScale Q u.val.1.val ≤ 1 := pinchScale_le_one u
        nlinarith [norm_nonneg u.val.2.val]⟩),
     u.property⟩,
   by
     have hc1 : Continuous fun u : OpenCollar Q (outerRadius (rootKinks Q) / 2) =>
         u.val.1 := continuous_fst.comp continuous_subtype_val
     have hc1v : Continuous fun u : OpenCollar Q (outerRadius (rootKinks Q) / 2) =>
         u.val.1.val := continuous_subtype_val.comp hc1
     have hc2v : Continuous fun u : OpenCollar Q (outerRadius (rootKinks Q) / 2) =>
         u.val.2.val := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
     have hcs : Continuous fun u : OpenCollar Q (outerRadius (rootKinks Q) / 2) =>
         Complex.ofReal (pinchScale Q u.val.1.val) :=
       Complex.continuous_ofReal.comp ((hc1v.norm.sub continuous_const).div_const _)
     exact (hc1.prodMk ((hcs.mul hc2v).subtype_mk _)).subtype_mk _⟩

theorem pinchOpenCollar_embedding (Q : LevelTree) :
    IsEmbedding (pinchOpenCollar Q) := by
  let unpinch : OpenCollar Q (outerRadius (rootKinks Q) / 2) → ℂ × ℂ :=
    fun w => (w.val.1.val, Complex.ofReal ((pinchScale Q w.val.1.val)⁻¹) * w.val.2.val)
  have hunpinch : Continuous unpinch := by
    have hc1v : Continuous fun w : OpenCollar Q (outerRadius (rootKinks Q) / 2) =>
        w.val.1.val := continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hc2v : Continuous fun w : OpenCollar Q (outerRadius (rootKinks Q) / 2) =>
        w.val.2.val := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have hps : Continuous fun w : OpenCollar Q (outerRadius (rootKinks Q) / 2) =>
        pinchScale Q w.val.1.val := (hc1v.norm.sub continuous_const).div_const _
    have hinv : Continuous fun w : OpenCollar Q (outerRadius (rootKinks Q) / 2) =>
        (pinchScale Q w.val.1.val)⁻¹ :=
      hps.inv₀ fun w => (pinchScale_pos w).ne'
    exact hc1v.prodMk ((Complex.continuous_ofReal.comp hinv).mul hc2v)
  apply IsEmbedding.of_comp (pinchOpenCollar Q).continuous hunpinch
  have heq : unpinch ∘ pinchOpenCollar Q =
      fun u : OpenCollar Q (outerRadius (rootKinks Q) / 2) => (u.val.1.val, u.val.2.val) := by
    funext u
    dsimp [unpinch, pinchOpenCollar]
    have hne : Complex.ofReal (pinchScale Q u.val.1.val) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pinchScale_pos u).ne'
    ext <;> simp [hne]
  rw [heq]
  exact (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal

theorem pinchOpenCollar_root (Q : LevelTree) (a : OpenAttachingRegion Q)
    (x : OpenCollar Q (outerRadius (rootKinks Q) / 2))
    (hx : x.val = standardAttachingMap Q a) :
    pinchOpenCollar Q x = x := by
  have hx1 : x.val.1.val = a.1.val := congrArg (fun p : OpenHandle Q => p.1.val) hx
  have hnorm : ‖x.val.1.val‖ = outerRadius (rootKinks Q) :=
    hx1 ▸ mem_sphere_zero_iff_norm.mp a.1.property
  have hR : 0 < outerRadius (rootKinks Q) := outerRadius_pos _
  have hscale : pinchScale Q x.val.1.val = 1 := by
    rw [pinchScale, hnorm]
    have h2 : outerRadius (rootKinks Q) - outerRadius (rootKinks Q) / 2 =
        outerRadius (rootKinks Q) / 2 := by ring
    rw [h2, div_self (half_pos hR).ne']
  apply Subtype.ext; apply Prod.ext
  · rfl
  · apply Subtype.ext
    change Complex.ofReal (pinchScale Q x.val.1.val) * x.val.2.val = x.val.2.val
    rw [hscale, Complex.ofReal_one, one_mul]

/-- Named valid `R44.RepairedFramedTower` on `Stage Q 5` whose open collar frame pinches
to zero normal thickness at the cut `R/2`, preventing any `ClosedFrameLeafR45` extension. -/
def pinchedRepairedFramedTower (Q : LevelTree) :
    RepairedFramedTower (Stage Q 5) Q :=
  let F₀ := (canonicalRepairedFramedTower Q).base
  { base :=
    { intoLevel := ContinuousMap.id _
      tower_embedding := IsClosedEmbedding.id
      cut := outerRadius (rootKinks Q) / 2
      cut_pos := half_pos (outerRadius_pos _)
      cut_lt := half_lt_self (outerRadius_pos _)
      frame := F₀.frame.comp (pinchOpenCollar Q)
      frame_embedding := F₀.frame_embedding.comp (pinchOpenCollar_embedding Q)
      frame_root := fun a x hx => by
        change F₀.frame (pinchOpenCollar Q x) = _
        rw [pinchOpenCollar_root Q a x hx]
        exact F₀.frame_root a x hx }
    frame_in_tower := fun y _ => ⟨y, rfl⟩ }

private theorem pinched_closedFrame_const_on_cut {Q : LevelTree}
    (CF : ClosedFrameLeafR45 (pinchedRepairedFramedTower Q))
    (w : ball (0 : ℂ) normalRadius) :
    let R := outerRadius (rootKinks Q)
    have hR : 0 < R := outerRadius_pos _
    let CF₀ := Corrected.Model.closedFrameOnCorrectedStage Q (R / 2) (half_pos hR) (half_lt_self hR)
    let zCF : ClosedCollar Q CF.closedCut :=
      ⟨(⟨Complex.ofReal (R / 2), by
          rw [mem_closedBall_zero_iff, norm_ofReal_nonneg (half_pos hR).le]
          exact (half_lt_self hR).le⟩,
        ⟨w.val, ball_subset_closedBall w.property⟩),
       by
         change CF.closedCut ≤ ‖Complex.ofReal (R / 2)‖
         rw [norm_ofReal_nonneg (half_pos hR).le]
         exact CF.closedCut_lt.le⟩
    let z0 : ClosedCollar Q CF₀.closedCut :=
      ⟨(⟨Complex.ofReal (R / 2), by
          rw [mem_closedBall_zero_iff, norm_ofReal_nonneg (half_pos hR).le]
          exact (half_lt_self hR).le⟩,
        ⟨0, mem_closedBall_zero_iff.mpr (by rw [norm_zero]; norm_num [normalRadius])⟩),
       by
         change R / 2 / 2 ≤ ‖Complex.ofReal (R / 2)‖
         rw [norm_ofReal_nonneg (half_pos hR).le]
         linarith⟩
    CF.map zCF = CF₀.map z0 := by
  intro R hR CF₀ zCF z0
  let r (n : ℕ) : ℝ := R / 2 + R / (4 * ((n : ℝ) + 1))
  have hr_gt (n : ℕ) : R / 2 < r n := by
    dsimp [r]
    have hpos : 0 < R / (4 * ((n : ℝ) + 1)) := div_pos hR (by positivity)
    linarith
  have hr_le (n : ℕ) : r n ≤ R := by
    dsimp [r]
    have hle : R / (4 * ((n : ℝ) + 1)) ≤ R / 4 :=
      div_le_div_of_nonneg_left hR.le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  let u (n : ℕ) : OpenCollar Q (R / 2) :=
    ⟨(⟨Complex.ofReal (r n), by
        rw [mem_closedBall_zero_iff, norm_ofReal_nonneg ((half_pos hR).trans (hr_gt n)).le]
        exact hr_le n⟩, w),
     by
       change R / 2 < ‖Complex.ofReal (r n)‖
       rw [norm_ofReal_nonneg ((half_pos hR).trans (hr_gt n)).le]
       exact hr_gt n⟩
  have hhr : Tendsto r atTop (𝓝 (R / 2)) := by
    have h0 : Tendsto (fun n : ℕ => R / (4 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (4 : ℝ) * ((n : ℝ) + 1)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact tendsto_const_nhds.div_atTop h1
    simpa using tendsto_const_nhds.add h0
  have hcr : @Tendsto ℕ Plane (fun n : ℕ => Complex.ofReal (r n)) atTop (𝓝 (Complex.ofReal (R / 2))) :=
    (Complex.continuous_ofReal.tendsto (R / 2)).comp hhr
  have hlim1 : Tendsto (fun n => CF.restrict (u n)) atTop (𝓝 zCF) := by
    rw [tendsto_subtype_rng, Prod.tendsto_iff, tendsto_subtype_rng, tendsto_subtype_rng]
    exact ⟨hcr, tendsto_const_nhds⟩
  have hscale_tendsto : Tendsto (fun n => pinchScale Q (Complex.ofReal (r n))) atTop (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => pinchScale Q (Complex.ofReal x)) :=
      ((Complex.continuous_ofReal.norm.sub continuous_const).div_const _)
    have hval : pinchScale Q (Complex.ofReal (R / 2)) = 0 := by
      rw [pinchScale, norm_ofReal_nonneg (half_pos hR).le, sub_self, zero_div]
    have ht := (hc.tendsto (R / 2)).comp hhr
    rwa [hval] at ht
  have hlim2 : Tendsto (fun n => CF₀.restrict (pinchOpenCollar Q (u n))) atTop (𝓝 z0) := by
    rw [tendsto_subtype_rng, Prod.tendsto_iff, tendsto_subtype_rng, tendsto_subtype_rng]
    refine ⟨hcr, ?_⟩
    have hm : @Tendsto ℕ Plane (fun n => Complex.ofReal (pinchScale Q (Complex.ofReal (r n))) * w.val)
        atTop (𝓝 (Complex.ofReal 0 * w.val)) :=
      ((Complex.continuous_ofReal.tendsto 0).comp hscale_tendsto).mul tendsto_const_nhds
    have h0w : (Complex.ofReal 0 * w.val : Plane) = (0 : Plane) := by simp
    rw [h0w] at hm
    exact hm
  have heq (n : ℕ) : CF.map (CF.restrict (u n)) = CF₀.map (CF₀.restrict (pinchOpenCollar Q (u n))) :=
    CF.frame_eq (u n)
  have ht1 : Tendsto (fun n => CF.map (CF.restrict (u n))) atTop (𝓝 (CF.map zCF)) :=
    (CF.map.continuous.tendsto zCF).comp hlim1
  have ht2' : Tendsto (fun n => CF₀.map (CF₀.restrict (pinchOpenCollar Q (u n))))
      atTop (𝓝 (CF₀.map z0)) :=
    (CF₀.map.continuous.tendsto z0).comp hlim2
  have ht2 : Tendsto (fun n => CF.map (CF.restrict (u n))) atTop (𝓝 (CF₀.map z0)) :=
    ht2'.congr fun n => (heq n).symm
  exact tendsto_nhds_unique ht1 ht2

/-- REFUTATION OF LEAF `CF`: for every plumbing tree `Q`, `pinchedRepairedFramedTower Q`
is a valid `R44.RepairedFramedTower (Stage Q 5) Q` whose `R45.ClosedFrameLeafR45` type is empty. -/
theorem pinchedRepairedFramedTower_closedFrame_empty (Q : LevelTree) :
    IsEmpty (ClosedFrameLeafR45 (pinchedRepairedFramedTower Q)) := by
  refine ⟨fun CF => ?_⟩
  have hnr : 0 < normalRadius := by norm_num [normalRadius]
  let w0 : ball (0 : ℂ) normalRadius := ⟨0, mem_ball_self hnr⟩
  let w1 : ball (0 : ℂ) normalRadius := ⟨Complex.ofReal (normalRadius / 2), by
    rw [mem_ball_zero_iff, norm_ofReal_nonneg (half_pos hnr).le]
    exact half_lt_self hnr⟩
  have h0 := pinched_closedFrame_const_on_cut CF w0
  have h1 := pinched_closedFrame_const_on_cut CF w1
  have hinj := CF.embedding.injective (h0.trans h1.symm)
  have hw : (0 : ℂ) = Complex.ofReal (normalRadius / 2) :=
    congrArg (fun z : ClosedCollar Q CF.closedCut => z.val.2.val) hinj
  have hre : (0 : ℝ) = normalRadius / 2 := by exact_mod_cast hw
  linarith [half_pos hnr]

/-- Consequently `R41.row10Target` is FALSE on `(pinchedRepairedFramedTower Q).base`. -/
theorem pinchedRepairedFramedTower_row10Target_false (Q : LevelTree) (hQ : NoTerminalVertices Q) :
    ¬ R41.row10Target (pinchedRepairedFramedTower Q).base hQ := by
  rintro ⟨_, A, _, _⟩
  exact (pinchedRepairedFramedTower_closedFrame_empty Q).false (R41.closedFrameOfMarked A)

theorem unary_pinched_closedFrame_empty :
    IsEmpty (ClosedFrameLeafR45 (pinchedRepairedFramedTower unary)) :=
  pinchedRepairedFramedTower_closedFrame_empty unary

theorem unaryPos_pinched_closedFrame_empty :
    IsEmpty (ClosedFrameLeafR45 (pinchedRepairedFramedTower unaryPos)) :=
  pinchedRepairedFramedTower_closedFrame_empty unaryPos

theorem binaryMixed_pinched_closedFrame_empty :
    IsEmpty (ClosedFrameLeafR45 (pinchedRepairedFramedTower binaryMixed)) :=
  pinchedRepairedFramedTower_closedFrame_empty binaryMixed

end Poincare4D.R10X
