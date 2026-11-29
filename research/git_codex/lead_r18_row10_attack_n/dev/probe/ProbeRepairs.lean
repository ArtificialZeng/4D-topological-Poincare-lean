import R10XAttackCollar
import R10XAttackO

/-!
# Proposed Repaired Statements (`*R46`) and Ground Witnesses (`Poincare4D.R10X`)

Minimal PROPOSED repaired statements under new names (`*R46`) for every `FALSE`,
`EMPTY HERE`, and `TRIVIAL` finding in R4.5 (without editing R4.5):
1. `InteriorClosedFrameR46 F`: repairs `CF` (`ClosedFrameLeafR45 F`) by adding
   `boundary_contact` (matching `AdmissibleCollar.boundary_contact`).
2. `InteriorFramedTowerR46 N Q`: repairs `F` (`RepairedFramedTower N Q`) by requiring
   `Nonempty (InteriorClosedFrameR46 toRepaired)`, ruling out pinched towers
   (`pinchedRepairedFramedTower`) and boundary-hitting collars (`canonicalRepairedFramedTower`).
3. `taperedFramedTowerR46 Q` & `taperedInteriorClosedFrame Q`: compiled ground witnesses
   inhabiting `InteriorFramedTowerR46 (Stage Q 5) Q` and `InteriorClosedFrameR46` for EVERY
   tree `Q` (instantiated on `unary`, `unaryPos`, `binaryMixed`).
4. `RepairedBallIterationLeafR46 P E F hQ CF`: repairs `J` by taking `CF : InteriorClosedFrameR46 F`.
5. `CoupledDesignBindingLeafR46 S₅₁ p`: repairs trivial `O` and uncoupled `M → Bind` jointly.
6. `row10Target_of_repaired_leaves_R46`: re-derives the exact frozen conclusion
   `R10F.R41.row10Target F.toRepaired.base hQ` from the repaired leaves.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Poincare4D.R10X

open Set Metric Topology Function
open scoped ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)
open ThreadingContract (OpenHandle OpenCollar)
open PlacementContractR3 PlacementContractR4
open JointAssociation (unary OrderedAssociation)
open R4NonVacuity (unary_nonterminal)
open R10F.Corrected (FramedTower ClosedFrame)
open R10F.Corrected.Model
open R10F.R41 R10F.R42 R10F.R43 R10F.R44 R10F.R45

/-! ### 1. Proposed repaired `CF`, `F`, `J`, and coupled `(O, M, Bind)` -/

/-- PROPOSED repair of `CF` (`ClosedFrameLeafR45 F`): requires the closed collar
to meet `physicalBoundary Q 5` only along `range (rootMark Q 5)`. -/
structure InteriorClosedFrameR46 {N : Type} [TopologicalSpace N] {Q : LevelTree}
    (F : RepairedFramedTower N Q) extends ClosedFrame F.base where
  boundary_contact : ∀ z : ClosedCollar Q closedCut,
    map z ∈ physicalBoundary Q 5 → map z ∈ range (rootMark Q 5)

/-- PROPOSED repair of `F` (`RepairedFramedTower N Q`): guarantees that the framed
tower admits an interior-contact closed collar extension. -/
structure InteriorFramedTowerR46 (N : Type) [TopologicalSpace N] (Q : LevelTree) where
  toRepaired : RepairedFramedTower N Q
  has_interior_closedFrame : Nonempty (InteriorClosedFrameR46 toRepaired)

/-- PROPOSED repair of `J` (`RepairedBallIterationLeafR45`): takes an interior-contact
closed collar `CF : InteriorClosedFrameR46 F.toRepaired`. -/
abbrev RepairedBallIterationLeafR46
    (P : PlacementFamilyLeaf) (E : RelativeEngulfingLeaf P)
    {N : Type} [TopologicalSpace N] {Q : LevelTree}
    (F : InteriorFramedTowerR46 N Q) (hQ : NoTerminalVertices Q)
    (CF : InteriorClosedFrameR46 F.toRepaired) : Type :=
  RepairedBallIterationLeafR45 P E F.toRepaired hQ CF.toClosedFrame

/-- PROPOSED repair of trivial `O` and uncoupled `M → Bind`: chooses the ordered
association, meeting realization, and collar binding jointly relative to `p`. -/
structure CoupledDesignBindingLeafR46 {N : Type} [TopologicalSpace N] {Q : LevelTree}
    {hQ : NoTerminalVertices Q} {F : FramedTower N Q}
    (S₅₁ : R10F.R41.SourceChoice Q hQ)
    (p : R10F.Corrected.Placement F S₅₁.source.defining.Retained) where
  order : OrderedAssociation S₅₁.source.tree
  meetingChoice : R10F.MeetingChoice order S₅₁.source.defining
  binding : letI := meetingChoice.metric
    R10F.R41.FullCollarBinding meetingChoice.meeting p

/-- Repaired reduction to the exact frozen conclusion `R10F.R41.row10Target F.toRepaired.base hQ`. -/
theorem row10Target_of_repaired_leaves_R46 {N : Type} [TopologicalSpace N]
    {Q : LevelTree} {hQ : NoTerminalVertices Q} (F : InteriorFramedTowerR46 N Q)
    (CF : InteriorClosedFrameR46 F.toRepaired)
    (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P)
    (J : RepairedBallIterationLeafR46 P (protectedEngulfingR45 U) F hQ CF)
    (DB : CoupledDesignBindingLeafR46 (sourceOfRepairedIterationR45 U J)
      (placementOfRepairedIterationR45 U CF.toClosedFrame J))
    (SphereSource : letI := DB.meetingChoice.metric
      SphereSourceLeaf DB.meetingChoice.meeting.B (sourceOfRepairedIterationR45 U J).defining_actual)
    (B8 : letI := DB.meetingChoice.metric
      SphereResidualOn DB.meetingChoice.meeting.B SphereSource.chart
        (targetOnRepairedPlacementR45 U CF.toClosedFrame J DB.meetingChoice DB.binding)) :
    R10F.R41.row10Target F.toRepaired.base hQ :=
  row10Target_of_named_leaves_R45 F.toRepaired CF.toClosedFrame P U J
    DB.order DB.meetingChoice DB.binding SphereSource B8

/-! ### 2. Tapered interior-contact ground witness on every tree `Q` -/

def taperFactor (Q : LevelTree) (r : ℝ) : ℝ :=
  1 - (1 / 4) * (1 - r / outerRadius (rootKinks Q))

def taperCollar (Q : LevelTree) (b : ℝ) : C(ClosedCollar Q b, ClosedCollar Q b) := by
  let R := outerRadius (rootKinks Q)
  have hR : 0 < R := outerRadius_pos _
  refine ⟨fun z => ⟨(z.val.1, ⟨((taperFactor Q ‖z.val.1.val‖ : ℝ) : ℂ) * z.val.2.val, by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h0 : 0 ≤ ‖z.val.1.val‖ / R := div_nonneg (norm_nonneg _) hR.le
    have h1 : ‖z.val.1.val‖ / R ≤ 1 := (div_le_one hR).mpr (mem_closedBall_zero_iff.mp z.val.1.property)
    have htf_pos : 0 < taperFactor Q ‖z.val.1.val‖ := by dsimp [taperFactor]; linarith
    have htf_le : taperFactor Q ‖z.val.1.val‖ ≤ 1 := by dsimp [taperFactor]; linarith
    rw [abs_of_pos htf_pos]
    have h2 : ‖z.val.2.val‖ ≤ normalRadius := mem_closedBall_zero_iff.mp z.val.2.property
    nlinarith [norm_nonneg z.val.2.val]⟩), z.property⟩, ?_⟩
  have h1 : Continuous fun z : ClosedCollar Q b => z.val.1 := continuous_fst.comp continuous_subtype_val
  have h2 : Continuous fun z : ClosedCollar Q b => z.val.2.val :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have htf : Continuous fun z : ClosedCollar Q b => taperFactor Q ‖z.val.1.val‖ := by
    unfold taperFactor
    exact continuous_const.sub (continuous_const.mul (continuous_const.sub ((continuous_subtype_val.comp h1).norm.div_const _)))
  exact (h1.prodMk (((Complex.continuous_ofReal.comp htf).mul h2).subtype_mk _)).subtype_mk _

theorem taperCollar_embedding (Q : LevelTree) (b : ℝ) : IsEmbedding (taperCollar Q b) := by
  let R := outerRadius (rootKinks Q)
  have hR : 0 < R := outerRadius_pos _
  let inv : ClosedCollar Q b → ℂ × ℂ := fun w =>
    (w.val.1.val, ((taperFactor Q ‖w.val.1.val‖)⁻¹ : ℝ) * w.val.2.val)
  have htf_pos (w : ClosedCollar Q b) : 0 < taperFactor Q ‖w.val.1.val‖ := by
    have h0 : 0 ≤ ‖w.val.1.val‖ / R := div_nonneg (norm_nonneg _) hR.le
    dsimp [taperFactor]; linarith
  have hinv_cont : Continuous inv := by
    have h1 : Continuous fun w : ClosedCollar Q b => w.val.1.val :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have h2 : Continuous fun w : ClosedCollar Q b => w.val.2.val :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have htf : Continuous fun w : ClosedCollar Q b => taperFactor Q ‖w.val.1.val‖ := by
      unfold taperFactor
      exact continuous_const.sub (continuous_const.mul (continuous_const.sub (h1.norm.div_const _)))
    exact h1.prodMk ((Complex.continuous_ofReal.comp (htf.inv₀ fun w => (htf_pos w).ne')).mul h2)
  have hcomp : inv ∘ taperCollar Q b = fun z : ClosedCollar Q b => (z.val.1.val, z.val.2.val) := by
    funext z; apply Prod.ext
    · rfl
    · change (((taperFactor Q ‖z.val.1.val‖)⁻¹ : ℝ) : ℂ) *
        (((taperFactor Q ‖z.val.1.val‖ : ℝ) : ℂ) * z.val.2.val) = z.val.2.val
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (htf_pos z).ne', Complex.ofReal_one, one_mul]
  exact IsEmbedding.of_comp (taperCollar Q b).continuous hinv_cont
    (hcomp ▸ ((IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal))

def taperedAnnulus (Q : LevelTree) (b : ℝ) (hb : 0 < b) : C(ClosedCollar Q b, Stage Q 5) :=
  (correctedAnnulus Q b hb).comp (taperCollar Q b)

theorem taperedAnnulus_embedding (Q : LevelTree) (b : ℝ) (hb : 0 < b) :
    IsEmbedding (taperedAnnulus Q b hb) :=
  (correctedAnnulus_embedding Q b hb).comp (taperCollar_embedding Q b)

theorem taperedAnnulus_root (Q : LevelTree) (b : ℝ) (hb : 0 < b) (a : RootTorus Q)
    (z : ClosedCollar Q b) (hz : z.val = standardMark _ a) :
    taperedAnnulus Q b hb z = rootMark Q 5 a := by
  have hR : 0 < outerRadius (rootKinks Q) := outerRadius_pos _
  have htz : taperCollar Q b z = z := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · apply Subtype.ext
      have hn : ‖z.val.1.val‖ = outerRadius (rootKinks Q) := by
        have hb1 : z.val.1.val = a.1.val := congrArg (fun u : FullHandle Q => u.1.val) hz
        rw [hb1, mem_sphere_zero_iff_norm.mp a.1.property]
      have htf : taperFactor Q ‖z.val.1.val‖ = 1 := by
        dsimp [taperFactor]; rw [hn, div_self hR.ne']; ring
      change ((taperFactor Q ‖z.val.1.val‖ : ℝ) : ℂ) * z.val.2.val = z.val.2.val
      rw [htf, Complex.ofReal_one, one_mul]
  change correctedAnnulus Q b hb (taperCollar Q b z) = rootMark Q 5 a
  rw [htz]
  exact correctedAnnulus_root Q b hb a z hz

/-- Every point of `taperedAnnulus Q b hb` in `physicalBoundary Q 5` lies in `range (rootMark Q 5)`. -/
theorem taperedAnnulus_boundary_contact (Q : LevelTree) (b : ℝ) (hb : 0 < b)
    (z : ClosedCollar Q b) (hz : taperedAnnulus Q b hb z ∈ physicalBoundary Q 5) :
    taperedAnnulus Q b hb z ∈ range (rootMark Q 5) := by
  let R := outerRadius (rootKinks Q)
  have hR : 0 < R := outerRadius_pos _
  have hnr : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp z.val.1.property) with hlt | heq
  · exfalso
    obtain ⟨⟨d, hdlt⟩, hd⟩ := mem_iUnion.mp hz.1
    obtain ⟨v, q, hqb, hqeq⟩ := mem_iUnion.mp hd
    cases d with
    | zero =>
      have hv : v = rootVertex Q :=
        Fin.ext (by have h : v.val < Q.width 0 := v.isLt; have hw := Q.width_zero; change v.val = 0; omega)
      subst hv
      have hq_eq := (R10F.RawStages.correctedBlock_embedding Q 5 0 (by decide) (rootVertex Q)).injective hqeq
      rw [hq_eq] at hqb
      have hout := (FiniteKinkBoundary.outsideInclusion_mem_iff (Q.sign 0 (rootVertex Q)) _).mp hqb
      rcases (FiniteKinkBoundary.outsideBoundary_iff _).mp hout with h1 | h2
      · dsimp only [FiniteChildOuterCollar.collarOutside, ContinuousMap.coe_mk] at h1
        rw [FiniteChildOuterCollar.norm_collarBase] at h1
        change R - (1 - ‖z.val.1.val‖ / R) = R at h1
        have hdiv : ‖z.val.1.val‖ / R < 1 := (div_lt_one hR).mpr hlt
        linarith
      · dsimp only [FiniteChildOuterCollar.collarOutside, ContinuousMap.coe_mk] at h2
        have htf_pos : 0 < taperFactor Q ‖z.val.1.val‖ := by
          have h0 : 0 ≤ ‖z.val.1.val‖ / R := div_nonneg (norm_nonneg _) hR.le
          dsimp [taperFactor]; linarith
        have htf_lt : taperFactor Q ‖z.val.1.val‖ < 1 := by
          have hdiv : ‖z.val.1.val‖ / R < 1 := (div_lt_one hR).mpr hlt
          dsimp [taperFactor]; linarith
        have hw2_lt : ‖((taperFactor Q ‖z.val.1.val‖ : ℝ) : ℂ) * z.val.2.val‖ < normalRadius := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg htf_pos.le]
          have h2le : ‖z.val.2.val‖ ≤ normalRadius := mem_closedBall_zero_iff.mp z.val.2.property
          nlinarith [norm_nonneg z.val.2.val]
        exact ((R10F.R42.solidTorus_open_disk_iff (outerRadius_pos _) (outerRadius_pos _)
            hnr (FiniteCorrectedOuterMark.markingTwist (Q.sign 0 (rootVertex Q))) _).mpr hw2_lt).ne h2
    | succ d' =>
      have hval : (taperedAnnulus Q b hb z).val =
          CassonDesignRealization.ArbitraryTree.nodeBlock Q (d' + 1) v q :=
        (congrArg Subtype.val hqeq).symm
      exact outerCollar_not_mem_region_depthOne Q _ (depthOneAncestor Q d' v)
        (region_subset_depthOne Q d' v (by
          rw [CassonDesignRealization.ArbitraryTree.region_layer_cover]
          exact Or.inl ⟨q, hval.symm⟩))
  · let a : RootTorus Q := (⟨z.val.1.val, mem_sphere_zero_iff_norm.mpr heq⟩, z.val.2)
    exact ⟨a, (taperedAnnulus_root Q b hb a z rfl).symm⟩

def taperedRepairedFramedTower (Q : LevelTree) : RepairedFramedTower (Stage Q 5) Q := by
  let R := outerRadius (rootKinks Q)
  have hR : 0 < R := outerRadius_pos _
  have hR2 : 0 < R / 2 := half_pos hR
  exact {
    base := {
      intoLevel := ContinuousMap.id _
      tower_embedding := IsClosedEmbedding.id
      cut := R / 2
      cut_pos := hR2
      cut_lt := half_lt_self hR
      frame := (taperedAnnulus Q ((R / 2) / 2) (half_pos hR2)).comp
        (collarRestriction Q ((R / 2) / 2) (R / 2) (half_lt_self hR2))
      frame_embedding := (taperedAnnulus_embedding Q ((R / 2) / 2) (half_pos hR2)).comp
        (LocalCollar.collarRestriction_embedding Q ((R / 2) / 2) (R / 2) (half_lt_self hR2))
      frame_root := fun a x hx => by
        change taperedAnnulus Q ((R / 2) / 2) (half_pos hR2)
          (collarRestriction Q ((R / 2) / 2) (R / 2) (half_lt_self hR2) x) = rootOpen Q 5 a
        apply taperedAnnulus_root Q ((R / 2) / 2) (half_pos hR2) (fullParameter _ a)
        exact Prod.ext (congrArg (fun u : OpenHandle Q => u.1) hx)
          (Subtype.ext (congrArg (fun u : OpenHandle Q => u.2.val) hx)) }
    frame_in_tower := fun y _ => ⟨y, rfl⟩ }

def taperedInteriorClosedFrame (Q : LevelTree) :
    InteriorClosedFrameR46 (taperedRepairedFramedTower Q) := by
  let R := outerRadius (rootKinks Q)
  have hR2 : 0 < R / 2 := half_pos (outerRadius_pos _)
  exact {
    closedCut := (R / 2) / 2
    closedCut_pos := half_pos hR2
    closedCut_lt := half_lt_self hR2
    map := taperedAnnulus Q ((R / 2) / 2) (half_pos hR2)
    embedding := taperedAnnulus_embedding Q ((R / 2) / 2) (half_pos hR2)
    root_eq := taperedAnnulus_root Q ((R / 2) / 2) (half_pos hR2)
    frame_eq := fun _ => rfl
    boundary_contact := taperedAnnulus_boundary_contact Q ((R / 2) / 2) (half_pos hR2) }

def taperedFramedTowerR46 (Q : LevelTree) : InteriorFramedTowerR46 (Stage Q 5) Q where
  toRepaired := taperedRepairedFramedTower Q
  has_interior_closedFrame := ⟨taperedInteriorClosedFrame Q⟩

/-! ### 3. Compiled inhabitants on the three test trees (`unary`, `unaryPos`, `binaryMixed`) -/

def RepairsInhabitedOn (Q : LevelTree) (hQ : NoTerminalVertices Q) : Prop :=
  let D := ActualStableStage.definingData Q hQ
  Nonempty (InteriorFramedTowerR46 (Stage Q 5) Q) ∧
  Nonempty (InteriorClosedFrameR46 (taperedFramedTowerR46 Q).toRepaired) ∧
  Nonempty (GeometricTower Q 5) ∧
  Thm51Rows34.R2.BlockPin (sourceHost Q hQ) ∧
  Nonempty (CollarAlignmentR45 Q hQ) ∧
  R10F.DefinesActual D ∧
  Nonempty (OrderedAssociation Q) ∧
  Nonempty (ActualBetaDesignR4.BetaPresentationR4 D) ∧
  Nonempty (RetainedGeometryR4 D)

theorem repairs_inhabited_on (Q : LevelTree) (hQ : NoTerminalVertices Q) :
    RepairsInhabitedOn Q hQ :=
  ⟨⟨taperedFramedTowerR46 Q⟩, ⟨taperedInteriorClosedFrame Q⟩,
    ⟨sourceHost Q hQ⟩, sourceHostPin Q hQ, ⟨CollarAlignmentR45.id Q hQ⟩,
    rfl, o_trivial_every_nonterminal Q hQ, (R10F.actualRetainedSeed Q hQ).2.2,
    ⟨explicitRetainedGeometryR4 Q hQ⟩⟩

theorem unary_repairs_inhabited : RepairsInhabitedOn unary unary_nonterminal :=
  repairs_inhabited_on unary unary_nonterminal

theorem unaryPos_repairs_inhabited : RepairsInhabitedOn unaryPos unaryPos_nonterminal :=
  repairs_inhabited_on unaryPos unaryPos_nonterminal

theorem binaryMixed_repairs_inhabited : RepairsInhabitedOn binaryMixed binaryMixed_nonterminal :=
  repairs_inhabited_on binaryMixed binaryMixed_nonterminal

end Poincare4D.R10X
