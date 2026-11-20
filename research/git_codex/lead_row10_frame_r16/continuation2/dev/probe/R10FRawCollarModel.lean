import R10FFixedLift
import R10FModelFrame
import JointAssociationSanity
import Poincare4D.FiniteChildOuterCollar

/-! A literal marked raw-stage collar, using the existing finite root-block
collar. This is a ground witness for the raw closed frame at a wide cut. -/
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.FixedLift

open FiniteBranchingPlumbingTower ThreadingContract
open PlacementContractR3 (ClosedCollar RootTorus standardMark collarRestriction fullParameter)
open CoreCassonTarget (rootKinks OpenAttachingRegion standardAttachingMap)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open FiniteCorrectedOuterMark (markingTwist correctedMark)

private def radius (Q : LevelTree) := outerRadius (rootKinks Q)

private theorem radius_pos (Q : LevelTree) : 0 < radius Q := outerRadius_pos _

private theorem norm_bound {Q : LevelTree} {b : ℝ} (z : ClosedCollar Q b) :
    ‖z.val.1.val‖ ≤ radius Q :=
  mem_closedBall_zero_iff.mp z.val.1.property

private def coords {Q : LevelTree} {b : ℝ} (hb : 0 < b) (z : ClosedCollar Q b) :
    RootTorus Q × unitInterval :=
  let r := ‖z.val.1.val‖
  let R := radius Q
  have hr : 0 < r := hb.trans_le z.property
  let base : sphere (0 : ℂ) R := ⟨↑(R / r) * z.val.1.val, by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos (radius_pos Q) hr), div_mul_cancel₀ _ hr.ne']⟩
  ((base, z.val.2), ⟨1 - r / R,
    sub_nonneg.mpr ((div_le_one (radius_pos Q)).mpr (norm_bound z)),
    sub_le_self _ (div_nonneg hr.le (radius_pos Q).le)⟩)

private theorem coords_continuous {Q : LevelTree} {b : ℝ} (hb : 0 < b) :
    Continuous (coords (Q := Q) hb) := by
  have hz : Continuous fun z : ClosedCollar Q b => z.val.1.val := by fun_prop
  have hr : Continuous fun z : ClosedCollar Q b => radius Q / ‖z.val.1.val‖ :=
    continuous_const.div hz.norm fun z => (hb.trans_le z.property).ne'
  have ht : Continuous fun z : ClosedCollar Q b => 1 - ‖z.val.1.val‖ / radius Q :=
    continuous_const.sub (hz.norm.div_const _)
  exact (((Complex.continuous_ofReal.comp hr).mul hz).subtype_mk _ |>.prodMk (by fun_prop)).prodMk
    (ht.subtype_mk _)

private theorem coords_injective {Q : LevelTree} {b : ℝ} (hb : 0 < b) :
    Function.Injective (coords (Q := Q) hb) := by
  intro x y h
  have hn := congrArg (fun p : RootTorus Q × unitInterval => p.2.val) h
  change 1 - ‖x.val.1.val‖ / radius Q = 1 - ‖y.val.1.val‖ / radius Q at hn
  have hr : ‖x.val.1.val‖ = ‖y.val.1.val‖ := by
    field_simp [(radius_pos Q).ne'] at hn
    linarith
  have hbEq := congrArg (fun p : RootTorus Q × unitInterval => p.1.1.val) h
  change ↑(radius Q / ‖x.val.1.val‖) * x.val.1.val =
    ↑(radius Q / ‖y.val.1.val‖) * y.val.1.val at hbEq
  rw [hr] at hbEq
  have hscalar : (↑(radius Q / ‖y.val.1.val‖) : ℂ) ≠ 0 := by
    exact_mod_cast (div_pos (radius_pos Q) (hb.trans_le y.property)).ne'
  exact Subtype.ext (Prod.ext (Subtype.ext (mul_left_cancel₀ hscalar hbEq))
    (congrArg (fun p : RootTorus Q × unitInterval => p.1.2) h))

private theorem coords_embedding {Q : LevelTree} {b : ℝ} (hb : 0 < b) :
    IsEmbedding (coords (Q := Q) hb) := by
  have hc : IsClosed (ClosedCollar Q b : Set (PlacementContractR3.FullHandle Q)) :=
    isClosed_le continuous_const (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))
  letI : CompactSpace (ClosedCollar Q b) := isCompact_iff_compactSpace.mp hc.isCompact
  exact ((coords_continuous hb).isClosedEmbedding (coords_injective hb)).isEmbedding

private theorem coords_root {Q : LevelTree} {b : ℝ} (hb : 0 < b)
    (z : ClosedCollar Q b) (a : RootTorus Q) (hz : z.val = standardMark _ a) :
    coords hb z = (a, 0) := by
  have hbase : z.val.1.val = a.1.val :=
    congrArg (fun v : PlacementContractR3.FullHandle Q => v.1.val) hz
  have hr : ‖z.val.1.val‖ = radius Q := hbase ▸ mem_sphere_zero_iff_norm.mp a.1.property
  apply Prod.ext
  · apply Prod.ext
    · apply Subtype.ext
      change ↑(radius Q / ‖z.val.1.val‖) * z.val.1.val = a.1.val
      rw [hr, div_self (radius_pos Q).ne']
      simpa using hbase
    · exact congrArg (fun v : PlacementContractR3.FullHandle Q => v.2) hz
  · apply Subtype.ext
    change 1 - ‖z.val.1.val‖ / radius Q = 0
    rw [hr, div_self (radius_pos Q).ne', sub_self]

private theorem isClosedEmbedding_stepTo (Q : LevelTree) (d : ℕ) :
    IsClosedEmbedding (Consumers.stepTo Q d) := by
  induction d with
  | zero => exact IsClosedEmbedding.id
  | succ d ih => exact (isClosedEmbedding_step Q d).comp ih

private theorem rootInclusion_embedding (Q : LevelTree) : IsEmbedding (Consumers.rootInclusion Q) :=
  (isClosedEmbedding_frontierInclusion Q 0).isEmbedding.comp (rootFrontierHomeomorph Q).isEmbedding

def rawAnnulus (Q : LevelTree) (b : ℝ) (hb : 0 < b) :
    C(ClosedCollar Q b, Stage Q 5) :=
  let s := Q.sign 0 (rootVertex Q)
  (Consumers.stepTo Q 5).comp ((Consumers.rootInclusion Q).comp
    ((⟨FiniteChildOuterCollar.collar s, (FiniteChildOuterCollar.isClosedEmbedding_collar s).continuous⟩ :
      C(_, _)).comp (⟨fun z => (markingTwist s (coords hb z).1, (coords hb z).2),
        (markingTwist s).continuous.comp (coords_continuous hb).fst |>.prodMk
          (coords_continuous hb).snd⟩ : C(_, _))))

theorem rawAnnulus_embedding (Q : LevelTree) (b : ℝ) (hb : 0 < b) :
    IsEmbedding (rawAnnulus Q b hb) :=
  (isClosedEmbedding_stepTo Q 5).isEmbedding.comp ((rootInclusion_embedding Q).comp
    ((FiniteChildOuterCollar.isClosedEmbedding_collar _).isEmbedding.comp
      (((markingTwist (Q.sign 0 (rootVertex Q))).isEmbedding.prodMap IsEmbedding.id).comp
        (coords_embedding hb))))

theorem rawAnnulus_root (Q : LevelTree) (b : ℝ) (hb : 0 < b) (a : RootTorus Q)
    (z : ClosedCollar Q b) (hz : z.val = standardMark _ a) :
    rawAnnulus Q b hb z = Consumers.rootAttaching Q 5 a := by
  let s := Q.sign 0 (rootVertex Q)
  change Consumers.stepTo Q 5 (Consumers.rootInclusion Q
    (FiniteChildOuterCollar.collar s (markingTwist s (coords hb z).1, (coords hb z).2))) = _
  rw [coords_root hb z a hz, FiniteChildOuterCollar.collar_zero]
  rfl

/-- All parameters remain exactly the selected positive cut. -/
def frameOnRawStage (Q : LevelTree) (a : ℝ) (ha : 0 < a)
    (hR : a < outerRadius (rootKinks Q)) : FramedTower (Stage Q 5) Q where
  tower := Consumers.TowerIn.self Q 5
  cut := a
  cut_pos := ha
  cut_lt := hR
  frame := (rawAnnulus Q (a / 2) (half_pos ha)).comp
    (collarRestriction Q (a / 2) a (half_lt_self ha))
  frame_embedding := (rawAnnulus_embedding Q (a / 2) (half_pos ha)).comp
    (LocalCollar.collarRestriction_embedding Q (a / 2) a (half_lt_self ha))
  frame_root := by
    intro p z hz
    change rawAnnulus Q (a / 2) (half_pos ha)
      (collarRestriction Q (a / 2) a (half_lt_self ha) z) = rootOpenIn Q p
    apply rawAnnulus_root Q (a / 2) (half_pos ha) (fullParameter _ p)
    apply Prod.ext
    · exact congrArg (fun u : OpenHandle Q => u.1) hz
    · apply Subtype.ext
      exact congrArg (fun u : OpenHandle Q => u.2.val) hz

def rawClosedFrameOnRawStage (Q : LevelTree) (a : ℝ) (ha : 0 < a)
    (hR : a < outerRadius (rootKinks Q)) : RawClosedFrame (frameOnRawStage Q a ha hR) where
  closedCut := a / 2
  closedCut_pos := half_pos ha
  closedCut_lt := half_lt_self ha
  map := rawAnnulus Q (a / 2) (half_pos ha)
  embedding := rawAnnulus_embedding Q (a / 2) (half_pos ha)
  root_eq := rawAnnulus_root Q (a / 2) (half_pos ha)
  frame_eq := fun _ => rfl

theorem unary_wide_rawClosedFrame :
    ∃ F : FramedTower (Stage JointAssociation.unary 5) JointAssociation.unary,
      F.cut = outerRadius (rootKinks JointAssociation.unary) / 2 ∧ Nonempty (RawClosedFrame F) := by
  let Q := JointAssociation.unary
  have ha := half_pos (outerRadius_pos (rootKinks Q))
  have hR := half_lt_self (outerRadius_pos (rootKinks Q))
  exact ⟨frameOnRawStage Q _ ha hR, rfl, ⟨rawClosedFrameOnRawStage Q _ ha hR⟩⟩

end Poincare4D.R10F.FixedLift
