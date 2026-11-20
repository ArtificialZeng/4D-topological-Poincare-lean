import R10FCorrectedFrame

/-! Chosen and returned charts carry corrected-stage provenance, with the
same flow, radius, original levels and ambient support equations. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.R10F.Corrected

open FiniteBranchingPlumbingTower (LevelTree)
open OriginalCountableMorseDecomposition Section10Skeleton
open GlobalSelfPlumbing (normalRadius)
open ThreadingContract (OpenHandle OpenCollar CompactHandle compactInOpen compactInOpen_injective)

structure ChosenHandle {N : Type} [TopologicalSpace N] {Q : LevelTree}
    (F : FramedTower N Q) (r : ℝ) (hr : 0 < r ∧ r < normalRadius) where
  openChart : C(OpenHandle Q, N)
  open_embedding : IsEmbedding openChart
  in_tower : range openChart ⊆ range F.intoLevel
  exact_frame : ∀ x : OpenCollar Q F.cut, openChart x.val = F.frame x
  compactChart : C(CompactHandle Q r, N)
  compact_embedding : IsClosedEmbedding compactChart
  restrict_eq : ∀ z, compactChart z = openChart (compactInOpen Q r hr.2 z)

def chosenHandleOfRelative {N : Type} [TopologicalSpace N] [T2Space N] {Q : LevelTree}
    {F : FramedTower N Q} {A : Type} [TopologicalSpace A] {P : Placement F A}
    (s : RelativeOpenStandard P) (r : ℝ) (hr : 0 < r ∧ r < normalRadius) :
    ChosenHandle F r hr := by
  let op := F.intoLevel.comp (P.intoTower.comp ⟨s.e.symm, s.e.symm.continuous⟩)
  have he : IsEmbedding op :=
    F.tower_embedding.isEmbedding.comp (P.embedding.comp s.e.symm.isEmbedding)
  let cc := op.comp (compactInOpen Q r hr.2)
  refine ⟨op, he, ?_, ?_, cc, ?_, fun _ => rfl⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨P.intoTower (s.e.symm z), rfl⟩
  · intro x
    change F.intoLevel (P.intoTower (s.e.symm x.val)) = F.frame x
    rw [← s.collar_eq x, Homeomorph.symm_apply_apply, P.frame_eq]
  · exact cc.continuous.isClosedEmbedding (he.injective.comp (compactInOpen_injective r hr.2))

theorem ChosenHandle.compact_in_tower {N : Type} [TopologicalSpace N] {Q : LevelTree}
    {F : FramedTower N Q} {r : ℝ} {hr : 0 < r ∧ r < normalRadius}
    (C : ChosenHandle F r hr) : range C.compactChart ⊆ range F.intoLevel := by
  rintro _ ⟨z, rfl⟩
  rw [C.restrict_eq]
  exact C.in_tower (mem_range_self _)

section Actual

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace Euclidean4 X]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ X] {U : Opens X} {R : OriginalRealization U}
  {S₀ S₁ : Set (W U)} {Q : LevelTree} {ρ : Request R S₀ S₁ Q}

structure Threaded (ρ : Request R S₀ S₁ Q) where
  hQ : CoreCassonTarget.NoTerminalVertices Q
  source : R10F.SourceChoice Q hQ
  markedStage : MarkedStageChoice ρ.sourceFrame.framed
  lift : PlacementContractR4.CollarLiftR4 markedStage.collar source.source
  standard : RelativeOpenStandard (placementOf markedStage source.source lift)

def Threaded.chosen (T : Threaded ρ) :
    ChosenHandle ρ.sourceFrame.framed ρ.radius ρ.radius_ok :=
  chosenHandleOfRelative T.standard ρ.radius ρ.radius_ok

theorem threading_of_leaves {hQ : CoreCassonTarget.NoTerminalVertices Q}
    (L : Leaves ρ.sourceFrame.framed hQ) : Nonempty (Threaded ρ) :=
  (relativeStandard_on_leaves L).elim fun s => ⟨⟨hQ, L.source, L.markedStage, L.lift, s⟩⟩

structure TowerTube (ρ : Request R S₀ S₁ Q) where
  tube : ThreadingContract.SameTrackTube R ρ.flow S₀ S₁ ρ.protectedSet
  covers : range ρ.sourceFrame.framed.intoLevel ⊆ tube.source
  tower_in : ∀ x (hx : x ∈ range ρ.sourceFrame.framed.intoLevel),
    (tube.terminal ⟨x, covers hx⟩).val ∈ range ρ.targetFrame.framed.intoLevel
  cut_le : ρ.sourceFrame.framed.cut ≤ ρ.targetFrame.framed.cut
  frame_eq : ∀ (x : OpenCollar Q ρ.targetFrame.framed.cut)
    (hx : ρ.sourceFrame.framed.frame ⟨x.val, lt_of_le_of_lt cut_le x.property⟩ ∈ tube.source),
    (tube.terminal ⟨_, hx⟩).val = ρ.targetFrame.framed.frame x

structure ReturnedHandle (ρ : Request R S₀ S₁ Q)
    (C : ChosenHandle ρ.sourceFrame.framed ρ.radius ρ.radius_ok)
    (τ : ThreadingContract.SameTrackTube R ρ.flow S₀ S₁ ρ.protectedSet) where
  contained : range C.compactChart ⊆ τ.source
  chart : C(CompactHandle Q ρ.radius, S₁)
  embedding : IsClosedEmbedding chart
  transport_eq : ∀ z, chart z = (τ.terminal ⟨C.compactChart z, contained (mem_range_self z)⟩).val
  in_original_tower : range chart ⊆ range ρ.targetFrame.framed.intoLevel
  exact_return_frame : ∀ z : CompactHandle Q ρ.radius,
    ∀ hz : ρ.targetFrame.framed.cut < ‖(z.1 : ℂ)‖,
      chart z = ρ.targetFrame.framed.frame ⟨compactInOpen Q ρ.radius ρ.radius_ok.2 z, hz⟩

def TowerTube.returned (τ : TowerTube ρ)
    (C : ChosenHandle ρ.sourceFrame.framed ρ.radius ρ.radius_ok) :
    ReturnedHandle ρ C τ.tube :=
  have hc : range C.compactChart ⊆ τ.tube.source := C.compact_in_tower.trans τ.covers
  have hp : Continuous fun z : CompactHandle Q ρ.radius =>
      (τ.tube.terminal ⟨C.compactChart z, hc (mem_range_self z)⟩).val :=
    continuous_subtype_val.comp (τ.tube.terminal.continuous.comp
      (C.compactChart.continuous.subtype_mk _))
  { contained := hc
    chart := ⟨_, hp⟩
    embedding := hp.isClosedEmbedding (fun _ _ h =>
      C.compact_embedding.injective
        (congrArg Subtype.val (τ.tube.terminal.injective (Subtype.ext h))))
    transport_eq := fun _ => rfl
    in_original_tower := by
      rintro _ ⟨z, rfl⟩
      exact τ.tower_in _ (C.compact_in_tower (mem_range_self z))
    exact_return_frame := fun z hz => by
      let u : OpenCollar Q ρ.targetFrame.framed.cut :=
        ⟨compactInOpen Q ρ.radius ρ.radius_ok.2 z, hz⟩
      let v : OpenCollar Q ρ.sourceFrame.framed.cut := ⟨u.val, lt_of_le_of_lt τ.cut_le hz⟩
      have he : C.compactChart z = ρ.sourceFrame.framed.frame v :=
        (C.restrict_eq z).trans (C.exact_frame v)
      have hx : ρ.sourceFrame.framed.frame v ∈ τ.tube.source := he ▸ hc (mem_range_self z)
      exact (congrArg (fun x => (τ.tube.terminal x).val) (Subtype.ext he)).trans (τ.frame_eq u hx) }

structure ReturnedChart (ρ : Request R S₀ S₁ Q) where
  chosen : ChosenHandle ρ.sourceFrame.framed ρ.radius ρ.radius_ok
  tube : ThreadingContract.SameTrackTube R ρ.flow S₀ S₁ ρ.protectedSet
  returned : ReturnedHandle ρ chosen tube

def Produced (C : ReturnedChart ρ) : Prop := ∃ T : Threaded ρ, C.chosen = T.chosen

structure ReturnedRequest (ρ : Request R S₀ S₁ Q) (Z : Set S₀) where
  threaded : Threaded ρ
  towerTube : TowerTube ρ
  extra : Z ⊆ towerTube.tube.source

def ReturnedRequest.chart {Z : Set S₀} (C : ReturnedRequest ρ Z) : ReturnedChart ρ :=
  ⟨C.threaded.chosen, C.towerTube.tube, C.towerTube.returned C.threaded.chosen⟩

theorem ReturnedRequest.produced {Z : Set S₀} (C : ReturnedRequest ρ Z) : Produced C.chart :=
  ⟨C.threaded, rfl⟩

theorem returnedRequest_of {Z : Set S₀} (ht : Nonempty (Threaded ρ))
    (hτ : ∃ τ : TowerTube ρ, Z ⊆ τ.tube.source) : Nonempty (ReturnedRequest ρ Z) := by
  obtain ⟨T⟩ := ht
  obtain ⟨τ, hZ⟩ := hτ
  exact ⟨⟨T, τ, hZ⟩⟩

/-- The legacy same-tower proof uses the target carrier equality. This
version reads that equality in the ambient level and preserves both charts. -/
theorem two_returns_same_tower {S₀' : Set (W U)} {ρ' : Request R S₀' S₁ Q}
    (A : ReturnedChart ρ) (B : ReturnedChart ρ')
    (h : range ρ'.targetFrame.framed.intoLevel = range ρ.targetFrame.framed.intoLevel) :
    range A.returned.chart ⊆ range ρ.targetFrame.framed.intoLevel ∧
    range B.returned.chart ⊆ range ρ.targetFrame.framed.intoLevel :=
  ⟨A.returned.in_original_tower, h ▸ B.returned.in_original_tower⟩

end Actual
end Poincare4D.R10F.Corrected
