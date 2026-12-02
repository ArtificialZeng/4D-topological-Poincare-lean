import ActualAntichainShellOverlap
import ActualUnaryShellRadialGuard

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Function Metric
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualSignedRamifiedDesignBridge (Parameters parameterGauge)
open ActualDepthDesign (stdPath continuous_stdPath stdPath_succ_interior)
open ActualDesignDatum (parameterGauge_involutive continuous_toPair_parameter injective_toPair_parameter
  PrototypeAmbient)
open ActualDesignOpenCharts (toPair gaugeH openStage openStage_props toPair_parameterGauge)

structure AntichainExpansion (T : LevelTree) where
  root : ShellVertex T
  leaves : Finset (ShellVertex T)
  depth : ℕ
  vertex : Vertex T (depth+1)
  selected : (⟨depth+1,vertex⟩ : ShellVertex T) ∈ leaves
  desc : ∀ a ∈ leaves, shellStrictDescendant T root a
  anti : ∀ a ∈ leaves, ∀ b ∈ leaves, a ≠ b → ¬ shellStrictDescendant T a b

namespace AntichainExpansion

variable {T : LevelTree} (E : AntichainExpansion T)

abbrev address : ShellVertex T := ⟨E.depth+1,E.vertex⟩

abbrev tube : Set Parameters := shellVertexTube T E.address

abbrev oldShell : Set Parameters := actualAntichainShell T E.root E.leaves

abbrev newShell : Set Parameters := multiChildShell T (E.depth+1) E.vertex

abbrev total : Set Parameters := E.oldShell ∪ E.newShell

abbrev incomingSign : Bool := T.sign E.depth (T.children E.depth E.vertex).1 (T.children E.depth E.vertex).2

theorem overlap_eq : E.oldShell ∩ E.newShell = frontier E.tube :=
  actualAntichainShell_inter_multiChildShell T E.root E.leaves E.address E.selected E.desc E.anti

theorem tube_closed : IsClosed E.tube :=
  (isCompact_range (continuous_stdPath T (E.depth+1) E.vertex)).isClosed

def excludedTubes : Set Parameters :=
  ⋃ a ∈ E.leaves, ⋃ _ : a ≠ E.address, shellVertexTube T a

theorem excludedTubes_closed : IsClosed E.excludedTubes := by
  apply isClosed_biUnion_finset
  intro a _
  by_cases h : a = E.address
  · simp [h]
  · have hk : IsClosed (shellVertexTube T a) := (isCompact_range (continuous_stdPath T a.1 a.2)).isClosed
    simpa [h] using hk

def outerRegion : Set Parameters :=
  interior (shellVertexTube T E.root) \ E.excludedTubes

theorem outerRegion_open : IsOpen E.outerRegion :=
  isOpen_interior.sdiff E.excludedTubes_closed

theorem tube_subset_outerRegion : E.tube ⊆ E.outerRegion := by
  intro z hz
  refine ⟨shellStrictDescendant_tubeInterior T (E.desc E.address E.selected) hz,?_⟩
  intro H
  obtain ⟨a,ha⟩ := mem_iUnion.mp H
  obtain ⟨haL,ha'⟩ := mem_iUnion.mp ha
  obtain ⟨hne,haz⟩ := mem_iUnion.mp ha'
  exact disjoint_left.mp
    (shellVertexTube_disjoint_of_incomparable T hne (E.anti a haL E.address E.selected hne)
      (E.anti E.address E.selected a haL (Ne.symm hne))) haz hz

/-- The open chart is the actual original stage with the actual incoming
source gauge. Its raw meridian layer is the shared printed torus. -/
def stageChart : OpenPartialHomeomorph PrototypeAmbient PrototypeAmbient :=
  (gaugeH E.incomingSign).toOpenPartialHomeomorph.trans (openStage T (E.depth+1) E.vertex)

theorem stageChart_read (p : Parameters) :
    E.stageChart (toPair p) =
      toPair (stdPath T (E.depth+1) E.vertex (parameterGauge true E.incomingSign p)) := by
  change openStage T (E.depth+1) E.vertex (gaugeH E.incomingSign (toPair p)) = _
  rw [← toPair_parameterGauge, (openStage_props T (E.depth+1) E.vertex).2]

theorem stageChart_source_closed : rawRadialClosedDisk 2 ⊆ E.stageChart.source := by
  intro p hp
  change ‖p.2‖ ≤ 2 at hp
  change p ∈ (gaugeH E.incomingSign).toOpenPartialHomeomorph.source ∧
    gaugeH E.incomingSign p ∈ (openStage T (E.depth+1) E.vertex).source
  refine ⟨mem_univ _,(openStage_props T (E.depth+1) E.vertex).1 _ ?_⟩
  have he : ‖(gaugeH E.incomingSign p).2‖ = ‖p.2‖ := by
    cases E.incomingSign <;> simp [gaugeH]
  rwa [he]

def rawOuterRegion : Set PrototypeAmbient :=
  Subtype.val '' {p : rawRadialOpenDisk 2 | strictParametersOfRaw p ∈ E.outerRegion}

theorem rawOuterRegion_open : IsOpen E.rawOuterRegion :=
  (rawRadialOpenDisk_open 2).isOpenEmbedding_subtypeVal.isOpenMap _
    (E.outerRegion_open.preimage continuous_strictParametersOfRaw)

def chartGuard : Set PrototypeAmbient :=
  E.stageChart.source ∩ E.stageChart ⁻¹' E.rawOuterRegion

theorem chartGuard_open : IsOpen E.chartGuard :=
  E.stageChart.continuousOn.isOpen_inter_preimage E.stageChart.open_source E.rawOuterRegion_open

theorem rawClosedTwo_subset_guard : rawRadialClosedDisk 2 ⊆ E.chartGuard := by
  intro p hp
  let q := closedParametersOfRaw ⟨p,hp⟩
  have hq : toPair q = p := rfl
  refine ⟨E.stageChart_source_closed hp,?_⟩
  change E.stageChart p ∈ E.rawOuterRegion
  rw [← hq,E.stageChart_read]
  let b := stdPath T (E.depth+1) E.vertex (parameterGauge true E.incomingSign q)
  have hb : ‖(b.2 : ℂ)‖ < 2 := stdPath_succ_interior T E.depth E.vertex _
  let x : rawRadialOpenDisk 2 := ⟨toPair b,hb⟩
  exact ⟨x,E.tube_subset_outerRegion ⟨_,rfl⟩,rfl⟩

private def targetStrict (p : E.chartGuard) : rawRadialOpenDisk 2 := by
  have h : E.stageChart p.val ∈ rawRadialOpenDisk 2 := by
    obtain ⟨q,_,hq⟩ := p.property.2
    rw [← hq]
    exact q.property
  exact ⟨E.stageChart p.val,h⟩

def collarChart : C(E.chartGuard,Parameters) :=
  ⟨fun p => strictParametersOfRaw (E.targetStrict p),
    continuous_strictParametersOfRaw.comp
      ((E.stageChart.continuousOn.comp_continuous continuous_subtype_val
        (fun p => p.property.1)).subtype_mk _)⟩

theorem collarChart_toPair (p : E.chartGuard) :
    toPair (E.collarChart p) = E.stageChart p.val := rfl

theorem collarChart_inside (p : E.chartGuard) : E.collarChart p ∈ E.outerRegion := by
  obtain ⟨q,hq,he⟩ := p.property.2
  have h : strictParametersOfRaw q = E.collarChart p := injective_toPair_parameter he
  rwa [← h]

theorem collarChart_openEmbedding : IsOpenEmbedding E.collarChart := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap E.collarChart.continuous
  · intro p q h
    apply Subtype.ext
    apply E.stageChart.injOn p.property.1 q.property.1
    exact congrArg toPair h
  · intro U hU
    let V : Set PrototypeAmbient := Subtype.val '' U
    have hV : IsOpen V := E.chartGuard_open.isOpenEmbedding_subtypeVal.isOpenMap _ hU
    have hVs : V ⊆ E.stageChart.source := by
      rintro _ ⟨p,_,rfl⟩
      exact p.property.1
    have hEq : E.collarChart '' U = toPair ⁻¹' (E.stageChart '' V) := by
      ext q
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact ⟨p.val,⟨p,hp,rfl⟩,(E.collarChart_toPair p).symm⟩
      · rintro ⟨_,⟨p,hp,rfl⟩,he⟩
        exact ⟨p,hp,injective_toPair_parameter ((E.collarChart_toPair p).trans he)⟩
    rw [hEq]
    exact (E.stageChart.isOpen_image_of_subset_source hV hVs).preimage continuous_toPair_parameter

theorem collarChart_read (p : E.chartGuard) (q : Parameters) (h : p.val = toPair q) :
    E.collarChart p = stdPath T (E.depth+1) E.vertex (parameterGauge true E.incomingSign q) := by
  apply injective_toPair_parameter
  rw [E.collarChart_toPair,h,E.stageChart_read]

theorem tube_subset_collarChart_range : E.tube ⊆ range E.collarChart := by
  rintro z ⟨q,rfl⟩
  let w := parameterGauge true E.incomingSign q
  let p : E.chartGuard := ⟨toPair w,E.rawClosedTwo_subset_guard (mem_closedBall_zero_iff.mp w.2.property)⟩
  exact ⟨p,(E.collarChart_read p w rfl).trans
    (congrArg (stdPath T (E.depth+1) E.vertex) (parameterGauge_involutive true E.incomingSign q))⟩

theorem collarChart_tube_iff (p : E.chartGuard) :
    E.collarChart p ∈ E.tube ↔ ‖p.val.2‖ ≤ 2 := by
  constructor
  · rintro ⟨q,hq⟩
    let w := parameterGauge true E.incomingSign q
    let a : E.chartGuard := ⟨toPair w,E.rawClosedTwo_subset_guard (mem_closedBall_zero_iff.mp w.2.property)⟩
    have hEq : E.collarChart a = E.collarChart p :=
      (E.collarChart_read a w rfl).trans <|
        (congrArg (stdPath T (E.depth+1) E.vertex) (parameterGauge_involutive true E.incomingSign q)).trans hq
    rw [← E.collarChart_openEmbedding.injective hEq]
    exact mem_closedBall_zero_iff.mp w.2.property
  · intro h
    let q := closedParametersOfRaw ⟨p.val,h⟩
    exact ⟨parameterGauge true E.incomingSign q,(E.collarChart_read p q rfl).symm⟩

theorem collarChart_tubeInterior_iff (p : E.chartGuard) :
    E.collarChart p ∈ interior E.tube ↔ ‖p.val.2‖ < 2 := by
  have hE := E.collarChart_openEmbedding.isOpenMap.preimage_interior_eq_interior_preimage
    E.collarChart.continuous E.tube
  have he : E.collarChart ⁻¹' E.tube =
      (Subtype.val : E.chartGuard → PrototypeAmbient) ⁻¹' rawRadialClosedDisk 2 := by
    ext q
    exact E.collarChart_tube_iff q
  rw [he,← E.chartGuard_open.isOpenEmbedding_subtypeVal.isOpenMap.preimage_interior_eq_interior_preimage
    continuous_subtype_val] at hE
  have hR : interior (rawRadialClosedDisk 2) = rawRadialOpenDisk 2 := by
    have hc : rawRadialClosedDisk 2 = (univ : Set Real.Angle) ×ˢ closedBall (0 : ℂ) 2 := by
      ext q
      simp [rawRadialClosedDisk]
    rw [hc,interior_prod_eq,interior_univ,interior_closedBall _ (by norm_num : (2 : ℝ) ≠ 0)]
    ext q
    simp [rawRadialOpenDisk]
  rw [hR] at hE
  exact Iff.of_eq (congrArg (fun R : Set E.chartGuard => p ∈ R) hE)

end AntichainExpansion
end Poincare4D.ActualFrontier
