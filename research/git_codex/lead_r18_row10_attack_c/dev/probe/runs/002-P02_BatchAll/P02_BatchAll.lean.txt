import R10FJointR45
import R10FBetaCountableR42

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open Set Metric Topology TopologicalSpace Filter Function IsManifold
open scoped OnePoint Manifold ContDiff ContinuousMap

namespace Poincare4D.R10X.Probe2Batch

open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex Step vertexPath vertexStep
  vertexPath_succ parent unaryTree rootVertex)
open CoreCassonTarget (NoTerminalVertices rootKinks OpenAttachingRegion standardAttachingMap)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)
open ThreadingContract (OpenHandle OpenCollar)
open PlacementContractR3 (Stage SBDefiningData GeometricTower ClosedCollar RootTorus
  standardMark collarRestriction fullParameter physicalBoundary lowerSpine SmoothEmbedding4)
open ActualOffLimitStage (offLimit offLimitCharts offLimitManifold offLimitChart
  offLimitChart_source offLimitChart_apply offLimitPoint offStageDomain
  retainedIntoOffLimit retainedIntoOffLimit_smoothEmbedding)
open JointAssociation (OrderedAssociation Word startDepth blockDepth unary)
open JointAssociationR4 (MeetingR4)
open ActualBetaDesignR4 (BetaPresentationR4 betaCollarSeparationTargetR4 betaSphereMapR4)
open Poincare4D.R10F
open Poincare4D.R10F.R41
open Poincare4D.R10F.R42
open Poincare4D.R10F.R43
open Poincare4D.R10F.R44
open Poincare4D.R10F.R45

-- Inspect outer-collar & LargeFiberValues definitions for J-refutation and B8-invariance
#print FiniteChildOuterCollar.collar
#print FiniteCorrectedOuterMark.markingTwist
#print CassonDesignRealization.ArbitraryTree.nodeBlock
#print LargeFiberValues

-- ============================================================================
-- 1. Refutation of Leaf 1 (`CF : ClosedFrameLeafR45 F`)
-- ============================================================================

private theorem norm_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.ofReal x‖ = x := by
  rw [Complex.norm_real, Real.norm_of_nonneg hx]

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

theorem pinched_closedFrame_const_on_cut {Q : LevelTree}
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
  have hcr : Tendsto (fun n : ℕ => Complex.ofReal (r n)) atTop (𝓝 (Complex.ofReal (R / 2))) :=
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
    have hm : Tendsto (fun n => Complex.ofReal (pinchScale Q (Complex.ofReal (r n))) * w.val)
        atTop (𝓝 (Complex.ofReal 0 * w.val)) :=
      ((Complex.continuous_ofReal.tendsto 0).comp hscale_tendsto).mul tendsto_const_nhds
    simpa only [Complex.ofReal_zero, zero_mul] using hm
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

theorem pinchedRepairedFramedTower_row10Target_false (Q : LevelTree) (hQ : NoTerminalVertices Q) :
    ¬ R41.row10Target (pinchedRepairedFramedTower Q).base hQ := by
  rintro ⟨_, A, _, _⟩
  exact (pinchedRepairedFramedTower_closedFrame_empty Q).false (R41.closedFrameOfMarked A)

-- ============================================================================
-- 2. Refutation of Leaf 7 (`Bind : R41.FullCollarBinding M.meeting p`)
-- ============================================================================

def openCollarRestrict (T : LevelTree) {c₁ c₂ : ℝ} (hle : c₁ ≤ c₂) :
    C(OpenCollar T c₂, OpenCollar T c₁) :=
  ⟨fun v => ⟨v.val, lt_of_le_of_lt hle v.property⟩,
   continuous_subtype_val.subtype_mk _⟩

theorem openCollarRestrict_embedding (T : LevelTree) {c₁ c₂ : ℝ} (hle : c₁ ≤ c₂) :
    IsEmbedding (openCollarRestrict T hle) := by
  apply IsEmbedding.of_comp (openCollarRestrict T hle).continuous continuous_subtype_val
  exact IsEmbedding.subtypeVal

def narrowBetaPresentation {T : LevelTree} {D : SBDefiningData T}
    (B : BetaPresentationR4 D) (c' : ℝ) (hc_gt : B.cut < c')
    (hc_lt : c' < outerRadius (rootKinks T)) : BetaPresentationR4 D where
  design := B.design
  design_closed := B.design_closed
  frontier_in_design := B.frontier_in_design
  negative_in_design := B.negative_in_design
  disk := B.disk
  disk_embedding := B.disk_embedding
  disk_flat := B.disk_flat
  disk_disjoint := B.disk_disjoint
  disk_in_design := B.disk_in_design
  cut := c'
  cut_pos := B.cut_pos.trans hc_gt
  cut_lt := hc_lt
  collar := B.collar.comp (openCollarRestrict T hc_gt.le)
  collar_embedding := B.collar_embedding.comp (openCollarRestrict_embedding T hc_gt.le)
  collar_root := fun a x hx => B.collar_root a (openCollarRestrict T hc_gt.le x) hx
  collar_in_design := fun x => B.collar_in_design (openCollarRestrict T hc_gt.le x)

def narrowMeetingChoice {T : LevelTree} {O : OrderedAssociation T} {D : SBDefiningData T}
    (M : MeetingChoice O D) (c' : ℝ) (hc_gt : M.meeting.B.cut < c')
    (hc_lt : c' < outerRadius (rootKinks T)) : MeetingChoice O D :=
  letI := M.metric
  let inc := openCollarRestrict T hc_gt.le
  { space := M.space
    metric := M.metric
    meeting :=
      { θ := M.meeting.θ
        admissible := M.meeting.admissible
        B := narrowBetaPresentation M.meeting.B c' hc_gt hc_lt
        qA := M.meeting.qA
        alpha_exact := M.meeting.alpha_exact
        f := M.meeting.f
        f_rep := M.meeting.f_rep
        g := M.meeting.g
        g_embedding := M.meeting.g_embedding
        g_range := M.meeting.g_range
        r := M.meeting.r
        representative := M.meeting.representative
        designLift := M.meeting.designLift.comp inc
        collar_protected := fun v => M.meeting.collar_protected (inc v)
        collar_lift := fun v => M.meeting.collar_lift (inc v)
        diskIndex := M.meeting.diskIndex
        disk_carrier := M.meeting.disk_carrier
        diskParam := M.meeting.diskParam
        diskParam_range := M.meeting.diskParam_range
        disk_transport := M.meeting.disk_transport
        gapIndex := M.meeting.gapIndex
        hole_frontier_carrier := M.meeting.hole_frontier_carrier
        gap_frontier := M.meeting.gap_frontier } }

theorem exists_narrowed_meeting_fullCollarBinding_empty
    {N : Type} [TopologicalSpace N] {Q T : LevelTree}
    {F : Corrected.FramedTower N Q} {D : SBDefiningData T}
    (p : Corrected.Placement F D.Retained)
    (hneg : {x : D.Retained | x.val ∈ range D.openAttaching} ⊆ range p.attaching)
    {O : OrderedAssociation T} (M : MeetingChoice O D) :
    ∃ M' : MeetingChoice O D,
      (letI := M'.metric; IsEmpty (R41.FullCollarBinding M'.meeting p)) := by
  let RQ := outerRadius (rootKinks Q)
  let rmid := (F.cut + RQ) / 2
  have hrmid_gt : F.cut < rmid := by dsimp [rmid]; linarith [F.cut_lt]
  have hrmid_lt : rmid < RQ := by dsimp [rmid]; linarith [F.cut_lt]
  have hrmid_pos : 0 < rmid := F.cut_pos.trans hrmid_gt
  have hnr : 0 < normalRadius := by norm_num [normalRadius]
  let u₀ : OpenCollar Q F.cut :=
    ⟨(⟨Complex.ofReal rmid, by
        rw [mem_closedBall_zero_iff, norm_ofReal_nonneg hrmid_pos.le]
        exact hrmid_lt.le⟩,
      ⟨0, mem_ball_self hnr⟩),
     by
       change F.cut < ‖Complex.ofReal rmid‖
       rw [norm_ofReal_nonneg hrmid_pos.le]
       exact hrmid_gt⟩
  have hu₀_not_att : p.collar u₀ ∉ range p.attaching := by
    rintro ⟨a, ha⟩
    have hroot : p.collar (F.rootInCollar a) = p.attaching a :=
      p.collar_root a (F.rootInCollar a) rfl
    have heq : F.rootInCollar a = u₀ :=
      p.collar_embedding.injective (hroot.trans ha.symm)
    have hn : ‖(F.rootInCollar a).val.1.val‖ = ‖u₀.val.1.val‖ :=
      congrArg (fun z : OpenCollar Q F.cut => ‖z.val.1.val‖) heq
    have ha_norm : ‖(F.rootInCollar a).val.1.val‖ = RQ :=
      mem_sphere_zero_iff_norm.mp a.1.property
    have hu_norm : ‖u₀.val.1.val‖ = rmid := norm_ofReal_nonneg hrmid_pos.le
    linarith
  by_cases hmem : p.collar u₀ ∈ range M.meeting.B.collar
  · obtain ⟨v₀, hv₀⟩ := hmem
    let RT := outerRadius (rootKinks T)
    have hv₀_le : ‖v₀.val.1.val‖ ≤ RT := mem_closedBall_zero_iff.mp v₀.val.1.property
    have hv₀_lt : ‖v₀.val.1.val‖ < RT := by
      refine lt_of_le_of_ne hv₀_le ?_
      intro heq
      let aT : OpenAttachingRegion T :=
        (⟨v₀.val.1.val, mem_sphere_zero_iff_norm.mpr heq⟩, v₀.val.2)
      have hcr : (M.meeting.B.collar v₀).val = D.openAttaching aT :=
        M.meeting.B.collar_root aT v₀ rfl
      have hneg_mem : p.collar u₀ ∈ {x : D.Retained | x.val ∈ range D.openAttaching} := by
        rw [← hv₀]
        exact ⟨aT, hcr.symm⟩
      exact hu₀_not_att (hneg hneg_mem)
    let c' := (‖v₀.val.1.val‖ + RT) / 2
    have hc'_gt_v : ‖v₀.val.1.val‖ < c' := by dsimp [c']; linarith
    have hc'_gt : M.meeting.B.cut < c' := v₀.property.trans hc'_gt_v
    have hc'_lt : c' < RT := by dsimp [c']; linarith
    refine ⟨narrowMeetingChoice M c' hc'_gt hc'_lt, ?_⟩
    letI := M.metric
    refine ⟨fun b => ?_⟩
    have hcm : p.collar u₀ = M.meeting.B.collar (openCollarRestrict T hc'_gt.le (b.delta u₀)) :=
      b.collar_model u₀
    have hv_eq : openCollarRestrict T hc'_gt.le (b.delta u₀) = v₀ :=
      M.meeting.B.collar_embedding.injective (hcm.symm.trans hv₀)
    have hval_eq : (b.delta u₀).val = v₀.val := congrArg Subtype.val hv_eq
    have hprop : c' < ‖(b.delta u₀).val.1.val‖ := (b.delta u₀).property
    rw [hval_eq] at hprop
    linarith
  · refine ⟨M, ?_⟩
    letI := M.metric
    exact ⟨fun b => hmem ⟨b.delta u₀, (b.collar_model u₀).symm⟩⟩

theorem exists_narrowed_meeting_on_repairedPlacement_empty
    {N : Type} [TopologicalSpace N] {Q : LevelTree} {hQ : NoTerminalVertices Q}
    {F : RepairedFramedTower N Q} {P : PlacementFamilyLeaf}
    (U : ProtectedUpperChartLeaf P) (CF : ClosedFrameLeafR45 F)
    (J : RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) F hQ CF)
    (O : OrderedAssociation (sourceOfRepairedIterationR45 U J).source.tree)
    (M : MeetingChoice O (sourceOfRepairedIterationR45 U J).source.defining) :
    ∃ M' : MeetingChoice O (sourceOfRepairedIterationR45 U J).source.defining,
      (letI := M'.metric;
       IsEmpty (R41.FullCollarBinding M'.meeting (placementOfRepairedIterationR45 U CF J))) := by
  let S₅₁ := sourceOfRepairedIterationR45 U J
  let L := markedLift_of_repaired_iteration_R45 U CF J
  have hneg : range (placementOfRepairedIterationR45 U CF J).attaching = M.meeting.B.negativeFace :=
    attaching_range_eq_negative (MarkedLiftLeaf.mark S₅₁ L) S₅₁.source
      (MarkedLiftLeaf.lift S₅₁ L) S₅₁.defining_actual M.meeting.B
  exact exists_narrowed_meeting_fullCollarBinding_empty
    (placementOfRepairedIterationR45 U CF J) hneg.symm.subset M

-- ============================================================================
-- 3. Surviving Leaf Probes (`P`, `U`, `O`, `M`, `SphereSource`, `B8`)
-- ============================================================================

private def truncChildren (d : ℕ) :
    Fin (if d + 1 ≤ 6 then 1 else 0) ≃
      (v : Fin (if d ≤ 6 then 1 else 0)) × Fin (if d ≤ 5 then 1 else 0) where
  toFun x := by
    by_cases hd : d ≤ 5
    · have h1 : d + 1 ≤ 6 := by omega
      have h2 : d ≤ 6 := by omega
      exact ⟨⟨0, by simp [h2]⟩, ⟨0, by simp [hd]⟩⟩
    · have h1 : ¬ (d + 1 ≤ 6) := by omega
      simp [h1] at x
      exact x.elim0
  invFun p := by
    by_cases hd : d ≤ 5
    · have h1 : d + 1 ≤ 6 := by omega
      exact ⟨0, by simp [h1]⟩
    · simp [hd] at p
      exact p.2.elim0
  left_inv x := by
    by_cases hd : d ≤ 5
    · have h1 : d + 1 ≤ 6 := by omega
      apply Fin.ext
      have hx := x.isLt; simp [h1] at hx; omega
    · have h1 : ¬ (d + 1 ≤ 6) := by omega
      have hx := x.isLt; simp [h1] at hx
  right_inv p := by
    rcases p with ⟨v, k⟩
    by_cases hd : d ≤ 5
    · have h2 : d ≤ 6 := by omega
      refine Sigma.ext (Fin.ext ?_) (heq_of_eq (Fin.ext ?_))
      · have hv := v.isLt; simp [h2] at hv; dsimp; omega
      · have hk := k.isLt; simp [hd] at hk; dsimp; omega
    · simp [hd] at k; exact k.elim0

def truncatedAfter5 : LevelTree where
  width d := if d ≤ 6 then 1 else 0
  width_zero := rfl
  kinkCount d _ := if d ≤ 5 then 1 else 0
  sign _ _ _ := false
  children := truncChildren

theorem truncatedAfter5_not_nonterminal : ¬ NoTerminalVertices truncatedAfter5 := by
  intro h
  have h6 := h 6 ⟨0, by decide⟩
  simp [truncatedAfter5] at h6

def truncatedAfter5Tower : GeometricTower truncatedAfter5 5 where
  nonterminal := fun d hd _ => by
    have hd5 : d.val ≤ 5 := by omega
    simp [truncatedAfter5, hd5]
  calibration := PlacementContractR3.correctedCalibration
  spines := SpinesR3Assembly.finiteSpines truncatedAfter5 5
  smoothStage := ActualExplicitSeam.smoothStage truncatedAfter5 5

theorem truncatedAfter5_pin : Thm51Rows34.R2.BlockPin truncatedAfter5Tower :=
  SpinesR3Assembly.finiteSpines_block truncatedAfter5 5

theorem placement_and_upper_survive_on_truncatedAfter5 (P : PlacementFamilyLeaf)
    (U : ProtectedUpperChartLeaf P) :
    let pl := placed P truncatedAfter5Tower truncatedAfter5_pin
    NoTerminalVertices pl.tree ∧
    (∀ v, (protectedEngulfingR45 U truncatedAfter5 truncatedAfter5Tower
        truncatedAfter5_pin 1 zero_lt_one).move '' ActualMitosis.placedUpperSix pl.into v ⊆
      ((protectedEngulfingR45 U truncatedAfter5 truncatedAfter5Tower
        truncatedAfter5_pin 1 zero_lt_one).ball v).chart '' {z : FourBall | ‖z.val‖ < 1}) ∧
    (∀ v, range ((protectedEngulfingR45 U truncatedAfter5 truncatedAfter5Tower
        truncatedAfter5_pin 1 zero_lt_one).ball v).chart ⊆
      (physicalBoundary truncatedAfter5 5 ∪
        lowerSpine truncatedAfter5Tower.spines ⟨2, by decide⟩)ᶜ) :=
  ⟨(placed P truncatedAfter5Tower truncatedAfter5_pin).tower.infinite,
   protectedEngulfingR45_strict U truncatedAfter5 truncatedAfter5Tower truncatedAfter5_pin 1 zero_lt_one,
   protectedEngulfingR45_protected U truncatedAfter5 truncatedAfter5Tower truncatedAfter5_pin 1 zero_lt_one⟩

def switchedSignUnary : LevelTree := unaryTree (fun d => decide (6 ≤ d))

theorem switchedSignUnary_nonterminal : NoTerminalVertices switchedSignUnary :=
  fun _ _ => Nat.zero_lt_succ 0

theorem switchedSignUnary_path_le6 :
    ∀ d ≤ 6, ∀ v : Vertex switchedSignUnary d,
      vertexPath switchedSignUnary d v = vertexPath unary d (0 : Fin 1) := by
  intro d hd
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro v
    have hd5 : ¬ (6 ≤ d) := by omega
    rw [vertexPath_succ, vertexPath_succ, ih (by omega) (parent switchedSignUnary d v)]
    have hs1 : vertexStep switchedSignUnary d v = Step.mk 1 0 false := by
      change Step.mk 1 _ (decide (6 ≤ d)) = Step.mk 1 0 false
      simp [hd5]
    have hs2 : vertexStep unary d (0 : Fin 1) = Step.mk 1 0 false := rfl
    rw [hs1, hs2]

def switchedPackageOrdered : OrderedAssociation unary where
  base_infinite := R4NonVacuity.unary_nonterminal
  trees := JointAssociation.unaryOrdered.trees
  infinite := JointAssociation.unaryOrdered.infinite
  prefix_coherent := JointAssociation.unaryOrdered.prefix_coherent
  top := JointAssociation.unaryOrdered.top
  count := JointAssociation.unaryOrdered.count
  rootOrder := JointAssociation.unaryOrdered.rootOrder
  packageTree _ _ := switchedSignUnary
  package_infinite _ _ := switchedSignUnary_nonterminal
  generatorCount := JointAssociation.unaryOrdered.generatorCount
  generatorOrder := JointAssociation.unaryOrdered.generatorOrder
  terminalOrder := JointAssociation.unaryOrdered.terminalOrder
  childOrder := JointAssociation.unaryOrdered.childOrder
  local_paths := by
    intro e d hd
    have hbase := JointAssociation.unaryOrdered.local_paths e d hd
    rw [hbase]
    ext p; simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨i, _, ⟨v, rfl⟩, rfl⟩
      exact ⟨i, _, ⟨(0 : Fin 1), switchedSignUnary_path_le6 d hd v⟩, rfl⟩
    · rintro ⟨i, _, ⟨v, rfl⟩, rfl⟩
      exact ⟨i, _, ⟨(0 : Fin 1), (switchedSignUnary_path_le6 d hd (0 : Fin 1)).symm.trans
        (congrArg (vertexPath unary d) (Subsingleton.elim (0 : Fin 1) v))⟩, rfl⟩
  terminal_path := JointAssociation.unaryOrdered.terminal_path
  child_path := JointAssociation.unaryOrdered.child_path

theorem sphereSource_interior_indep {T : LevelTree} {D : SBDefiningData T}
    (B₁ B₂ : BetaPresentationR4 D) : B₁.Interior = B₂.Interior := rfl

theorem singularValues_betaSphereMap_indep {T : LevelTree} {D : SBDefiningData T}
    (B : BetaPresentationR4 D)
    (s₁ s₂ : OnePoint B.Interior ≃ₜ DiagramSphere)
    (t : B.SphereQuotient ≃ₜ DiagramSphere) :
    SingularValues (betaSphereMapR4 B s₁ t) = SingularValues (betaSphereMapR4 B s₂ t) := by
  ext z
  constructor
  · rintro ⟨x, y, hne, hx, hy⟩
    refine ⟨s₂ (s₁.symm x), s₂ (s₁.symm y),
      fun h => hne (s₁.symm.injective (s₂.injective h)), ?_, ?_⟩
    · change t (B.sphereQ (s₂.symm (s₂ (s₁.symm x)))) = z
      rw [s₂.symm_apply_apply]; exact hx
    · change t (B.sphereQ (s₂.symm (s₂ (s₁.symm y)))) = z
      rw [s₂.symm_apply_apply]; exact hy
  · rintro ⟨x, y, hne, hx, hy⟩
    refine ⟨s₁ (s₂.symm x), s₁ (s₂.symm y),
      fun h => hne (s₂.symm.injective (s₁.injective h)), ?_, ?_⟩
    · change t (B.sphereQ (s₁.symm (s₁ (s₂.symm x)))) = z
      rw [s₁.symm_apply_apply]; exact hx
    · change t (B.sphereQ (s₁.symm (s₁ (s₂.symm y)))) = z
      rw [s₁.symm_apply_apply]; exact hy

-- ============================================================================
-- 4. Repaired SmoothIterationDataR2 (restricting finite_smooth to offStageDomain)
-- ============================================================================

local notation "H4" => EuclideanHalfSpace 4

structure SmoothIterationDataR2 (P : PlacementFamilyLeaf) (E : RelativeEngulfingLeaf P)
    (Q : LevelTree) (hQ : NoTerminalVertices Q) where
  base : IterationData P E Q hQ
  finite_smooth : ∀ n (y : Stage base.tree (chunkDepth n)),
    y ∈ offStageDomain base.infinite (chunkDepth n) (chunkDepth n) →
    letI := (base.defining.smoothStage (chunkDepth n)).charts
    letI := (sourceHost Q hQ).smoothStage.charts
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (base.finite n) y ∧
      Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (base.finite n) y)

theorem smooth_regular_of_smooth_iteration_R2 {Q : LevelTree} {hQ : NoTerminalVertices Q}
    {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P}
    (I : SmoothIterationDataR2 P E Q hQ) (C : IterationControl I.base) :
    letI := offLimitCharts I.base.infinite
    letI := (sourceHost Q hQ).smoothStage.charts
    SmoothEmbedding4 (fun x : offLimit I.base.infinite => (I.base.reads C).read x.val) := by
  let T := I.base.tree
  let hT := I.base.infinite
  let D := I.base.defining
  let f : offLimit hT → Stage Q 5 := fun x => (I.base.reads C).read x.val
  letI : ChartedSpace H4 (offLimit hT) := offLimitCharts hT
  letI : IsManifold (𝓡∂ 4) ∞ (offLimit hT) := offLimitManifold hT
  letI : ChartedSpace H4 (Stage Q 5) := (sourceHost Q hQ).smoothStage.charts
  letI : IsManifold (𝓡∂ 4) ∞ (Stage Q 5) := (sourceHost Q hQ).smoothStage.manifold
  have hgerm (x : offLimit hT) :
      ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f x ∧
        Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) f x) := by
    obtain ⟨n, k, hk⟩ := regular_chunk_cover I.base x
    letI : ChartedSpace H4 (Stage T (chunkDepth n)) := (D.smoothStage (chunkDepth n)).charts
    letI : IsManifold (𝓡∂ 4) ∞ (Stage T (chunkDepth n)) := (D.smoothStage (chunkDepth n)).manifold
    let c : D.FiniteChart (chunkDepth n) := ⟨chartAt H4 k.val, chart_mem_atlas H4 k.val⟩
    let e₀ := offLimitChart hT (chunkDepth n) c
    let e₁ := c.val
    have ha₀ : e₀ ∈ maximalAtlas (𝓡∂ 4) ∞ (offLimit hT) :=
      subset_maximalAtlas (⟨⟨chunkDepth n, c⟩, rfl⟩ : e₀ ∈ (offLimitCharts hT).atlas)
    have ha₁ : e₁ ∈ maximalAtlas (𝓡∂ 4) ∞ (Stage T (chunkDepth n)) :=
      subset_maximalAtlas c.property
    let φ : PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) (offLimit hT) H4 ∞ :=
      { __ := e₀
        contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas ha₀
        contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas ha₀ }
    let ψ : PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) (Stage T (chunkDepth n)) H4 ∞ :=
      { __ := e₁
        contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas ha₁
        contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas ha₁ }
    let χ := φ.trans ψ.symm
    have hx₀ : x ∈ e₀.source := by
      rw [offLimitChart_source]
      exact ⟨k, mem_chart_source H4 k.val, hk⟩
    have he₀x : e₀ x = e₁ k.val := by
      rw [← hk]
      exact offLimitChart_apply hT (chunkDepth n) c k
    have hx_src : x ∈ χ.source := by
      refine ⟨hx₀, ?_⟩
      change e₀ x ∈ e₁.target
      rw [he₀x]
      exact e₁.map_source (mem_chart_source H4 k.val)
    have hχx : χ x = k.val := by
      change e₁.symm (e₀ x) = k.val
      rw [he₀x, e₁.left_inv (mem_chart_source H4 k.val)]
    have hread : (I.base.finite n ∘ χ) =ᶠ[𝓝 x] f := by
      filter_upwards [χ.open_source.mem_nhds hx_src] with y hy
      obtain ⟨u, hu, rfl⟩ :=
        (Set.ext_iff.mp (offLimitChart_source hT (chunkDepth n) c) y).mp hy.1
      have hχu : χ (offLimitPoint hT (chunkDepth n) u) = u.val := by
        change e₁.symm (e₀ (offLimitPoint hT (chunkDepth n) u)) = u.val
        rw [offLimitChart_apply hT (chunkDepth n) c u, e₁.left_inv hu]
      change I.base.finite n (χ (offLimitPoint hT (chunkDepth n) u)) =
        (I.base.reads C).read (offLimitPoint hT (chunkDepth n) u).val
      rw [hχu]
      exact (I.base.finite_read C n u.val).symm
    have hld : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ χ x :=
      ⟨χ, hx_src, fun _ _ => rfl⟩
    have hχ_sm : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ χ x := hld.contMDiffAt
    have hχ_inj : Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) χ x) :=
      (hld.mfderivToContinuousLinearEquiv (by simp)).injective
    have hfin := I.finite_smooth n (χ x) (hχx ▸ k.property)
    have hcomp_sm : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (I.base.finite n ∘ χ) x :=
      hfin.1.comp x hχ_sm
    have hcomp_inj : Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (I.base.finite n ∘ χ) x) := by
      rw [mfderiv_comp x (hfin.1.mdifferentiableAt (by simp))
        (hχ_sm.mdifferentiableAt (by simp))]
      exact hfin.2.comp hχ_inj
    refine ⟨hcomp_sm.congr_of_eventuallyEq hread.symm, fun u v huv => ?_⟩
    apply hcomp_inj
    rw [hread.mfderiv_eq]
    simp only [ContinuousLinearMap.comp_apply, huv]
  exact ⟨fun x => (hgerm x).1, (I.base.read_embedding C).isEmbedding.comp IsEmbedding.subtypeVal,
    fun x => (hgerm x).2⟩

-- Consumer forgetful gap check
theorem row10Target_of_corrected_row10Target {N : Type} [TopologicalSpace N]
    {Q : LevelTree} {F : Corrected.FramedTower N Q} {hQ : NoTerminalVertices Q}
    (h : Corrected.row10Target F hQ) : R41.row10Target F hQ := by
  obtain ⟨S, A, L, ⟨std⟩⟩ := h
  let S' : R41.SourceChoice Q hQ := ⟨R41.SourcePlacement.ofR4 S.source, S.defining_actual⟩
  let L' : R41.CollarLift A.collar S'.source :=
    { collar := L.collar
      embedding := L.embedding
      root_eq := L.root_eq
      closedCollar := L.closedCollar
      closed_embedding := L.closed_embedding
      closed_eq := L.closed_eq
      restrict_eq := L.restrict_eq }
  exact ⟨S', A, L', ⟨std⟩⟩

end Poincare4D.R10X.Probe2Batch
