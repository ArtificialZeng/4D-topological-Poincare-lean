import R10FNonVacuityR45
import R10FBetaCountableR42

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open Set Metric Topology Filter Function
open scoped OnePoint ContinuousMap

namespace Poincare4D.R10X

open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex unaryTree parent)
open CoreCassonTarget (NoTerminalVertices rootKinks OpenAttachingRegion)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)
open ThreadingContract (OpenCollar)
open PlacementContractR3 (Stage SBDefiningData GeometricTower physicalBoundary lowerSpine)
open IdealAdapter IdealDesign
open JointAssociation (OrderedAssociation unary)
open ActualBetaDesignR4 (BetaPresentationR4 betaCollarSeparationTargetR4 betaSphereMapR4)
open Poincare4D.R10F
open Poincare4D.R10F.R41
open Poincare4D.R10F.R42
open Poincare4D.R10F.R43
open Poincare4D.R10F.R44
open Poincare4D.R10F.R45

private theorem norm_ofReal_nonneg'' {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.ofReal x‖ = x := by
  rw [Complex.norm_real, Real.norm_of_nonneg hx]

-- ============================================================================
-- 1. Refutation of Leaf 7 (`Bind : R41.FullCollarBinding M.meeting p`)
-- ============================================================================

def openCollarRestrict (T : LevelTree) {c₁ c₂ : ℝ} (hle : c₁ ≤ c₂) :
    C(OpenCollar T c₂, OpenCollar T c₁) :=
  ⟨fun v => ⟨v.val, lt_of_le_of_lt hle v.property⟩,
   continuous_subtype_val.subtype_mk _⟩

theorem openCollarRestrict_embedding (T : LevelTree) {c₁ c₂ : ℝ} (hle : c₁ ≤ c₂) :
    IsEmbedding (openCollarRestrict T hle) := by
  apply IsEmbedding.of_comp (openCollarRestrict T hle).continuous continuous_subtype_val
  exact IsEmbedding.subtypeVal

/-- Restricting the β open collar of any `BetaPresentationR4 D` to a narrower cut `c' ∈ (B.cut, R)`
leaves `design`, `disk`, `Unexplored`, `bareGap`, `support`, `Space`, and `q` definitionally unchanged. -/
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

/-- Restricting the β collar cut inside any `MeetingChoice O D` produces another valid
`MeetingChoice O D` because `M` is chosen without reference to the placement `p`. -/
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

/-- REFUTATION OF LEAF `Bind`: because `M : MeetingChoice O D` does not depend on `p`,
whenever `MeetingChoice O D` is inhabited there exists a valid `M' : MeetingChoice O D`
whose `FullCollarBinding M'.meeting p` type is EMPTY. -/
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
        rw [mem_closedBall_zero_iff, norm_ofReal_nonneg'' hrmid_pos.le]
        exact hrmid_lt.le⟩,
      ⟨0, mem_ball_self hnr⟩),
     by
       change F.cut < ‖Complex.ofReal rmid‖
       rw [norm_ofReal_nonneg'' hrmid_pos.le]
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
    have hu_norm : ‖u₀.val.1.val‖ = rmid := norm_ofReal_nonneg'' hrmid_pos.le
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

/-- Specialization of the `Bind` refutation to the exact R4.5 telescope placement
`placementOfRepairedIterationR45 U CF J`. -/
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
-- 2. Surviving Leaf Structural Probes (`P`, `U`, `O`, `M`, `SphereSource`, `B8`)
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

/-- Degenerate finite tree terminating at depth 6 (`¬ NoTerminalVertices`), yet admitting
`GeometricTower _ 5` and `BlockPin`, probing `P` and `U` off nonterminal hosts. -/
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

/-- Non-self-similar `packageTree` probe for `O`: `local_paths` only constrains depths `≤ 6`. -/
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

/-- Probe of `SphereSource` & `B8`: `B.Interior` is independent of `B`, and `SphereResidualOn`
is completely invariant under replacing `SphereSource.chart` by any other homeomorphism! -/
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
    · change t (B.sphereQ (s₂.symm (s₂ (s₁.symm x)))) = z; rw [s₂.symm_apply_apply]; exact hx
    · change t (B.sphereQ (s₂.symm (s₂ (s₁.symm y)))) = z; rw [s₂.symm_apply_apply]; exact hy
  · rintro ⟨x, y, hne, hx, hy⟩
    refine ⟨s₁ (s₂.symm x), s₁ (s₂.symm y),
      fun h => hne (s₂.symm.injective (s₁.injective h)), ?_, ?_⟩
    · change t (B.sphereQ (s₁.symm (s₁ (s₂.symm x)))) = z; rw [s₁.symm_apply_apply]; exact hx
    · change t (B.sphereQ (s₁.symm (s₁ (s₂.symm y)))) = z; rw [s₁.symm_apply_apply]; exact hy

theorem sphereResidualOn_iff_of_other_chart {T : LevelTree} {D : SBDefiningData T}
    (B : BetaPresentationR4 D)
    (s₁ s₂ : OnePoint B.Interior ≃ₜ DiagramSphere)
    (t : B.SphereQuotient ≃ₜ DiagramSphere) :
    SphereResidualOn B s₁ t ↔ SphereResidualOn B s₂ t := by
  have aux : ∀ (a b : OnePoint B.Interior ≃ₜ DiagramSphere),
      (∀ δ : ℝ, 0 < δ → (LargeFiberValues (betaSphereMapR4 B a t) δ).Finite) →
      (∀ δ : ℝ, 0 < δ → (LargeFiberValues (betaSphereMapR4 B b t) δ).Finite) := by
    intro a b ha δ hδ
    have huc : UniformContinuous (a.symm.trans b) :=
      CompactSpace.uniformContinuous_of_continuous (a.symm.trans b).continuous
    obtain ⟨δ₁, hδ₁, hdist⟩ := Metric.uniformContinuous_iff.mp huc δ hδ
    refine (ha δ₁ hδ₁).subset ?_
    rintro y ⟨x, x', hx, hx', hxx'⟩
    let u := a (b.symm x)
    let u' := a (b.symm x')
    refine ⟨u, u', ?_, ?_, ?_⟩
    · change t (B.sphereQ (a.symm (a (b.symm x)))) = y; rw [a.symm_apply_apply]; exact hx
    · change t (B.sphereQ (a.symm (a (b.symm x')))) = y; rw [a.symm_apply_apply]; exact hx'
    · by_contra hlt
      have hd := hdist (lt_of_not_ge hlt)
      change dist (b (a.symm u)) (b (a.symm u')) < δ at hd
      simp only [u, u', a.symm_apply_apply, b.apply_symm_apply] at hd
      linarith
  constructor
  · rintro ⟨hL, hN⟩
    exact ⟨aux s₁ s₂ hL, singularValues_betaSphereMap_indep B s₁ s₂ t ▸ hN⟩
  · rintro ⟨hL, hN⟩
    exact ⟨aux s₂ s₁ hL, singularValues_betaSphereMap_indep B s₂ s₁ t ▸ hN⟩

/-- Consumer gap witness: Master Frame R4's `Corrected.row10Target` (4-spine `SourcePlacementR4`)
strictly implies `R41.row10Target` (3-spine `R41.SourcePlacement`), whereas `R41.row10Target`
omits the 4th spine required by `Corrected.ReturnedRequest`. -/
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

end Poincare4D.R10X
