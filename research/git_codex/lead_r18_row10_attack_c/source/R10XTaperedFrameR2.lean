import R10XRefuteJ

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open Set Metric Topology Function
open scoped ContinuousMap

namespace Poincare4D.R10X

open FiniteBranchingPlumbingTower (LevelTree rootVertex rootVertex_unique)
open CoreCassonTarget (rootKinks OpenAttachingRegion standardAttachingMap)
open FiniteKinkPorts (outerRadius outerRadius_pos bandRadius)
open GlobalSelfPlumbing (normalRadius Plane)
open ThreadingContract (OpenHandle OpenCollar)
open PlacementContractR3 (Stage blockIn rootMark rootOpen ClosedCollar RootTorus standardMark
  collarRestriction fullParameter physicalBoundary)
open FiniteCorrectedOuterMark (markingTwist markingTwist_norm)
open JointAssociation (unary)
open Poincare4D.R10F
open Poincare4D.R10F.R41
open Poincare4D.R10F.R42
open Poincare4D.R10F.R43
open Poincare4D.R10F.R44
open Poincare4D.R10F.R45

/-- PROPOSED R2 REPAIR FOR `CF`: closed-collar leaf carrying `AdmissibleCollar.boundary_contact`,
so `CF.map` meets `physicalBoundary Q 5` ONLY on `range (rootMark Q 5)`. -/
structure AdmissibleClosedFrameLeafR2 {N : Type} [TopologicalSpace N] {Q : LevelTree}
    (F : RepairedFramedTower N Q) extends Corrected.ClosedFrame F.base where
  boundary_contact : ∀ z, toClosedFrame.map z ∈ physicalBoundary Q 5 →
    toClosedFrame.map z ∈ range (rootMark Q 5)

/-- PROPOSED R2 REPAIR FOR `F`: framed tower whose open-collar frame is witnessed to extend
to an admissible closed collar (ruling out open-cut pinching and lateral boundary grazing). -/
structure CollaredFramedTowerR2 (N : Type) [TopologicalSpace N] (Q : LevelTree)
    extends RepairedFramedTower N Q where
  closed_extensible : Nonempty (AdmissibleClosedFrameLeafR2 toRepairedFramedTower)

/-- Radial normal-tapering factor `(1 + ‖z₁‖ / R) / 2 ∈ (1/2, 1]`, equal to `1` on `‖z₁‖ = R`
and strictly `< 1` for `‖z₁‖ < R` so the lateral rim stays inside the interior of `Stage Q 5`. -/
def taperScale (Q : LevelTree) (z1 : ℂ) : ℝ :=
  (1 + ‖z1‖ / outerRadius (rootKinks Q)) / 2

theorem taperScale_gt_half {Q : LevelTree} {b : ℝ} (hb : 0 < b) (z : ClosedCollar Q b) :
    (1 / 2 : ℝ) < taperScale Q z.val.1.val := by
  have hR : 0 < outerRadius (rootKinks Q) := outerRadius_pos _
  have hz : 0 < ‖z.val.1.val‖ := hb.trans_le z.property
  have hq : 0 < ‖z.val.1.val‖ / outerRadius (rootKinks Q) := div_pos hz hR
  dsimp [taperScale]; linarith

theorem taperScale_le_one {Q : LevelTree} {b : ℝ} (z : ClosedCollar Q b) :
    taperScale Q z.val.1.val ≤ 1 := by
  have hR : 0 < outerRadius (rootKinks Q) := outerRadius_pos _
  have hle : ‖z.val.1.val‖ ≤ outerRadius (rootKinks Q) :=
    mem_closedBall_zero_iff.mp z.val.1.property
  have hq : ‖z.val.1.val‖ / outerRadius (rootKinks Q) ≤ 1 := (div_le_one hR).mpr hle
  dsimp [taperScale]; linarith

theorem taperScale_lt_one_of_lt {Q : LevelTree} {z1 : ℂ}
    (hlt : ‖z1‖ < outerRadius (rootKinks Q)) :
    taperScale Q z1 < 1 := by
  have hR : 0 < outerRadius (rootKinks Q) := outerRadius_pos _
  have hq : ‖z1‖ / outerRadius (rootKinks Q) < 1 := (div_lt_one hR).mpr hlt
  dsimp [taperScale]; linarith

def taperClosedCollar (Q : LevelTree) (b : ℝ) (hb : 0 < b) :
    C(ClosedCollar Q b, ClosedCollar Q b) :=
  ⟨fun z =>
    ⟨(z.val.1,
      ⟨Complex.ofReal (taperScale Q z.val.1.val) * z.val.2.val, by
        have hpos : 0 < taperScale Q z.val.1.val := by linarith [taperScale_gt_half hb z]
        have hle1 : taperScale Q z.val.1.val ≤ 1 := taperScale_le_one z
        have h2 : ‖z.val.2.val‖ ≤ normalRadius := mem_closedBall_zero_iff.mp z.val.2.property
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
        nlinarith [norm_nonneg z.val.2.val]⟩),
     z.property⟩,
   by
     have hc1 : Continuous fun z : ClosedCollar Q b => z.val.1 :=
       continuous_fst.comp continuous_subtype_val
     have hc1v : Continuous fun z : ClosedCollar Q b => z.val.1.val :=
       continuous_subtype_val.comp hc1
     have hc2v : Continuous fun z : ClosedCollar Q b => z.val.2.val :=
       continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
     have hcs : Continuous fun z : ClosedCollar Q b =>
         Complex.ofReal (taperScale Q z.val.1.val) :=
       Complex.continuous_ofReal.comp
         (((continuous_const.add (hc1v.norm.div_const _))).div_const 2)
     exact (hc1.prodMk ((hcs.mul hc2v).subtype_mk _)).subtype_mk _⟩

theorem taperClosedCollar_embedding (Q : LevelTree) (b : ℝ) (hb : 0 < b) :
    IsEmbedding (taperClosedCollar Q b hb) := by
  let untaper : ClosedCollar Q b → ℂ × ℂ :=
    fun w => (w.val.1.val, Complex.ofReal ((taperScale Q w.val.1.val)⁻¹) * w.val.2.val)
  have huntaper : Continuous untaper := by
    have hc1v : Continuous fun w : ClosedCollar Q b => w.val.1.val :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hc2v : Continuous fun w : ClosedCollar Q b => w.val.2.val :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have hts : Continuous fun w : ClosedCollar Q b => taperScale Q w.val.1.val :=
      ((continuous_const.add (hc1v.norm.div_const _))).div_const 2
    have hinv : Continuous fun w : ClosedCollar Q b => (taperScale Q w.val.1.val)⁻¹ :=
      hts.inv₀ fun w => (by linarith [taperScale_gt_half hb w] : 0 < taperScale Q w.val.1.val).ne'
    exact hc1v.prodMk ((Complex.continuous_ofReal.comp hinv).mul hc2v)
  apply IsEmbedding.of_comp (taperClosedCollar Q b hb).continuous huntaper
  have heq : untaper ∘ taperClosedCollar Q b hb =
      fun z : ClosedCollar Q b => (z.val.1.val, z.val.2.val) := by
    funext z
    dsimp [untaper, taperClosedCollar]
    have hpos : 0 < taperScale Q z.val.1.val := by linarith [taperScale_gt_half hb z]
    have hne : Complex.ofReal (taperScale Q z.val.1.val) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hpos.ne'
    ext <;> simp [hne]
  rw [heq]
  exact (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal

theorem taperClosedCollar_root (Q : LevelTree) (b : ℝ) (hb : 0 < b) (a : RootTorus Q)
    (z : ClosedCollar Q b) (hz : z.val = standardMark _ a) :
    taperClosedCollar Q b hb z = z := by
  have hz1 : z.val.1.val = a.1.val := congrArg (fun p : PlacementContractR3.FullHandle Q => p.1.val) hz
  have hnorm : ‖z.val.1.val‖ = outerRadius (rootKinks Q) :=
    hz1 ▸ mem_sphere_zero_iff_norm.mp a.1.property
  have hR : 0 < outerRadius (rootKinks Q) := outerRadius_pos _
  have hscale : taperScale Q z.val.1.val = 1 := by
    rw [taperScale, hnorm, div_self hR.ne']; norm_num
  apply Subtype.ext; apply Prod.ext
  · rfl
  · apply Subtype.ext
    change Complex.ofReal (taperScale Q z.val.1.val) * z.val.2.val = z.val.2.val
    rw [hscale, Complex.ofReal_one, one_mul]

/-- Closed-collar embedding into `Stage Q 5` with tapered normal coordinate, genuinely satisfying
`AdmissibleCollar.boundary_contact`! -/
def taperedAnnulus (Q : LevelTree) (b : ℝ) (hb : 0 < b) :
    C(ClosedCollar Q b, Stage Q 5) :=
  (Corrected.Model.correctedAnnulus Q b hb).comp (taperClosedCollar Q b hb)

theorem taperedAnnulus_embedding (Q : LevelTree) (b : ℝ) (hb : 0 < b) :
    IsEmbedding (taperedAnnulus Q b hb) :=
  (Corrected.Model.correctedAnnulus_embedding Q b hb).comp (taperClosedCollar_embedding Q b hb)

theorem taperedAnnulus_root (Q : LevelTree) (b : ℝ) (hb : 0 < b) (a : RootTorus Q)
    (z : ClosedCollar Q b) (hz : z.val = standardMark _ a) :
    taperedAnnulus Q b hb z = rootMark Q 5 a := by
  change Corrected.Model.correctedAnnulus Q b hb (taperClosedCollar Q b hb z) = _
  rw [taperClosedCollar_root Q b hb a z hz]
  exact Corrected.Model.correctedAnnulus_root Q b hb a z hz

theorem taperedAnnulus_boundary_contact (Q : LevelTree) (b : ℝ) (hb : 0 < b)
    (z : ClosedCollar Q b) (hz : taperedAnnulus Q b hb z ∈ physicalBoundary Q 5) :
    taperedAnnulus Q b hb z ∈ range (rootMark Q 5) := by
  let R := outerRadius (rootKinks Q)
  have hR : 0 < R := outerRadius_pos _
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp z.val.1.property) with hlt | heq
  · exfalso
    let w := taperClosedCollar Q b hb z
    have hw1_pos : 0 < ‖w.val.1.val‖ := hb.trans_le z.property
    have hw1_lt : ‖w.val.1.val‖ < R := hlt
    have hw2_lt : ‖(w.val.2 : Plane)‖ < normalRadius := by
      have hpos : 0 < taperScale Q z.val.1.val := by linarith [taperScale_gt_half hb z]
      have hts_lt : taperScale Q z.val.1.val < 1 := taperScale_lt_one_of_lt hlt
      have hz2_le : ‖z.val.2.val‖ ≤ normalRadius := mem_closedBall_zero_iff.mp z.val.2.property
      have hnr : 0 < normalRadius := by norm_num [normalRadius]
      change ‖Complex.ofReal (taperScale Q z.val.1.val) * z.val.2.val‖ < normalRadius
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      nlinarith [norm_nonneg z.val.2.val]
    let s := Q.sign 0 (rootVertex Q)
    let base_w : sphere (0 : Plane) R := ⟨Complex.ofReal (R / ‖w.val.1.val‖) * w.val.1.val, by
      rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_pos hR hw1_pos).le, div_mul_cancel₀ _ hw1_pos.ne']⟩
    let t_w : unitInterval := ⟨1 - ‖w.val.1.val‖ / R,
      sub_nonneg.mpr ((div_le_one hR).mpr hw1_lt.le),
      sub_le_self _ (div_nonneg hw1_pos.le hR.le)⟩
    have hdef : taperedAnnulus Q b hb z = blockIn Q 5 0 (by decide) (rootVertex Q)
        (FiniteChildOuterCollar.collar s (markingTwist s (base_w, w.val.2), t_w)) := rfl
    let q_out := FiniteChildOuterCollar.collarOutside (rootKinks Q)
      (markingTwist s (base_w, w.val.2), t_w)
    have ht_pos : 0 < (t_w : ℝ) := sub_pos.mpr ((div_lt_one hR).mpr hw1_lt)
    have ht_lt : (t_w : ℝ) < 1 := by
      change 1 - ‖w.val.1.val‖ / R < 1
      linarith [div_pos hw1_pos hR]
    have hq_norm1 : ‖(q_out.1 : Plane)‖ = R - (t_w : ℝ) := by
      have hn := FiniteChildOuterCollar.norm_collarBase (markingTwist s (base_w, w.val.2)).1 t_w
      dsimp [R, rootKinks]
      exact hn
    have hband : bandRadius (rootKinks Q) < ‖(q_out.1 : Plane)‖ := by
      rw [hq_norm1]; dsimp [R, bandRadius]; linarith
    have hq_not_bdry : FiniteChildOuterCollar.collar s
        (markingTwist s (base_w, w.val.2), t_w) ∉ FiniteKinkBoundary.boundarySet s := by
      change FiniteKinkPlumbing.outsideInclusion s q_out ∉ FiniteKinkBoundary.boundarySet s
      rw [FiniteKinkBoundary.outsideInclusion_mem_iff, FiniteKinkBoundary.outsideBoundary_iff]
      rintro (h1 | h2)
      · change ‖(q_out.1 : Plane)‖ = outerRadius (Q.kinkCount 0 (rootVertex Q)) at h1
        dsimp [R, rootKinks] at hq_norm1
        linarith
      · have hm2 : ‖(q_out.2 : Plane)‖ = ‖(w.val.2 : Plane)‖ :=
          markingTwist_norm s (base_w, w.val.2)
        linarith
    obtain ⟨d, hd_u⟩ := mem_iUnion.mp hz.1
    obtain ⟨v, q_b, hqb_mem, hqb_eq⟩ := mem_iUnion.mp hd_u
    rw [hdef] at hqb_eq
    have hval_eq : CassonDesignRealization.ArbitraryTree.nodeBlock Q d.val v q_b =
        CassonDesignRealization.ArbitraryTree.nodeBlock Q 0 (rootVertex Q)
          (FiniteKinkPlumbing.outerOpenMap s ⟨q_out, hband⟩) :=
      congrArg Subtype.val hqb_eq
    rcases d with ⟨_ | d', hdlt⟩
    · have hv : v = rootVertex Q := rootVertex_unique Q v
      subst v
      have hinj := (CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock
        Q 0 (rootVertex Q)).injective hval_eq
      rw [hinj] at hqb_mem
      exact hq_not_bdry hqb_mem
    · apply root_outerOpenMap_not_mem_region_succ Q ⟨q_out, hband⟩ d' v
      rw [← hval_eq]
      exact ⟨CassonDesignRealization.ArbitraryTree.block (Q.sign (d' + 1) v) q_b, rfl⟩
  · let a : RootTorus Q := (⟨z.val.1.val, mem_sphere_zero_iff_norm.mpr heq⟩, z.val.2)
    exact ⟨a, (taperedAnnulus_root Q b hb a z rfl).symm⟩

/-- Canonical tapered `RepairedFramedTower` on `Stage Q 5` (for every `Q`). -/
def taperedRepairedFramedTower (Q : LevelTree) : RepairedFramedTower (Stage Q 5) Q :=
  let R := outerRadius (rootKinks Q)
  have hR : 0 < R := outerRadius_pos _
  have ha : 0 < R / 2 := half_pos hR
  { base :=
    { intoLevel := ContinuousMap.id _
      tower_embedding := IsClosedEmbedding.id
      cut := R / 2
      cut_pos := ha
      cut_lt := half_lt_self hR
      frame := (taperedAnnulus Q (R / 2 / 2) (half_pos ha)).comp
        (collarRestriction Q (R / 2 / 2) (R / 2) (half_lt_self ha))
      frame_embedding := (taperedAnnulus_embedding Q (R / 2 / 2) (half_pos ha)).comp
        (LocalCollar.collarRestriction_embedding Q (R / 2 / 2) (R / 2) (half_lt_self ha))
      frame_root := fun p z hz => by
        change taperedAnnulus Q (R / 2 / 2) (half_pos ha)
          (collarRestriction Q (R / 2 / 2) (R / 2) (half_lt_self ha) z) = rootOpen Q 5 p
        apply taperedAnnulus_root Q (R / 2 / 2) (half_pos ha) (fullParameter _ p)
        apply Prod.ext
        · exact congrArg (fun u : OpenHandle Q => u.1) hz
        · apply Subtype.ext; exact congrArg (fun u : OpenHandle Q => u.2.val) hz }
    frame_in_tower := fun y _ => ⟨y, rfl⟩ }

/-- Canonical inhabitant of `AdmissibleClosedFrameLeafR2 (taperedRepairedFramedTower Q)`. -/
def taperedAdmissibleClosedFrameR2 (Q : LevelTree) :
    AdmissibleClosedFrameLeafR2 (taperedRepairedFramedTower Q) where
  closedCut := outerRadius (rootKinks Q) / 2 / 2
  closedCut_pos := half_pos (half_pos (outerRadius_pos _))
  closedCut_lt := half_lt_self (half_pos (outerRadius_pos _))
  map := taperedAnnulus Q _ (half_pos (half_pos (outerRadius_pos _)))
  embedding := taperedAnnulus_embedding Q _ (half_pos (half_pos (outerRadius_pos _)))
  root_eq := taperedAnnulus_root Q _ (half_pos (half_pos (outerRadius_pos _)))
  frame_eq := fun _ => rfl
  boundary_contact := taperedAnnulus_boundary_contact Q _ (half_pos (half_pos (outerRadius_pos _)))

/-- Canonical inhabitant of `CollaredFramedTowerR2 (Stage Q 5) Q`. -/
def taperedCollaredFramedTowerR2 (Q : LevelTree) : CollaredFramedTowerR2 (Stage Q 5) Q where
  toRepairedFramedTower := taperedRepairedFramedTower Q
  closed_extensible := ⟨taperedAdmissibleClosedFrameR2 Q⟩

theorem unary_collaredFramedTowerR2_nonvacuous :
    ∃ F : CollaredFramedTowerR2 (Stage unary 5) unary,
      Nonempty (AdmissibleClosedFrameLeafR2 F.toRepairedFramedTower) :=
  ⟨taperedCollaredFramedTowerR2 unary, ⟨taperedAdmissibleClosedFrameR2 unary⟩⟩

theorem unaryPos_collaredFramedTowerR2_nonvacuous :
    ∃ F : CollaredFramedTowerR2 (Stage unaryPos 5) unaryPos,
      Nonempty (AdmissibleClosedFrameLeafR2 F.toRepairedFramedTower) :=
  ⟨taperedCollaredFramedTowerR2 unaryPos, ⟨taperedAdmissibleClosedFrameR2 unaryPos⟩⟩

theorem binaryMixed_collaredFramedTowerR2_nonvacuous :
    ∃ F : CollaredFramedTowerR2 (Stage binaryMixed 5) binaryMixed,
      Nonempty (AdmissibleClosedFrameLeafR2 F.toRepairedFramedTower) :=
  ⟨taperedCollaredFramedTowerR2 binaryMixed, ⟨taperedAdmissibleClosedFrameR2 binaryMixed⟩⟩

end Poincare4D.R10X
