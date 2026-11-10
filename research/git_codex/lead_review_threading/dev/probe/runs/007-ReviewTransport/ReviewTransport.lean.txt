import ThreadingReturnTarget

/-! Elementary restriction/composition ONLY. No actual Casson placement,
standardization, framed Whitney tower, flow tube or returned chart is produced. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.ThreadingContract
open FiniteBranchingPlumbingTower Consumers GlobalSelfPlumbing
universe u
variable {N : Type u} [TopologicalSpace N] {Q : LevelTree}

theorem compactInOpen_injective (ρ : ℝ) (hρ : ρ < normalRadius) :
    Function.Injective (compactInOpen Q ρ hρ) := by
  intro x y h
  apply Prod.ext
  · exact congrArg (fun z : OpenHandle Q => z.1) h
  · apply Subtype.ext
    exact congrArg (fun z : OpenHandle Q => z.2.val) h

/-- Supplied adequate chart -> chosen actual-level chart, with unchanged collar. -/
def chosenHandleOfModel [T2Space N] {F : FramedTower N Q}
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < normalRadius) (M : ModelCollarChart F) :
    ChosenHandle F ρ hρ := by
  let op : C(OpenHandle Q,N) :=
    (⟨F.tower.e, F.tower.isClosedEmbedding.continuous⟩ : C(Stage Q 5,N)).comp M.chart
  have he : IsEmbedding op := F.tower.isClosedEmbedding.isEmbedding.comp M.embedding
  let cc := op.comp (compactInOpen Q ρ hρ.2)
  refine ⟨op, he, ?_, M.collar_eq, cc, ?_, fun _ => rfl⟩
  · rintro _ ⟨z,rfl⟩
    exact ⟨M.chart z,rfl⟩
  · exact cc.continuous.isClosedEmbedding (he.injective.comp (compactInOpen_injective ρ hρ.2))

/-- Standardness is an INPUT. This merely composes its chosen inverse with
row8's placement and keeps exact collar equality. -/
def modelChartOfRelative {F : FramedTower N Q} {X : Type u} [TopologicalSpace X]
    (P : OpenCassonPlacement F X) (s : RelativeOpenStandard P) : ModelCollarChart F where
  chart := P.intoTower.comp ⟨s.e.symm, s.e.symm.continuous⟩
  embedding := P.embedding.comp s.e.symm.isEmbedding
  collar_eq := by
    intro x
    have hx : s.e.symm x.val = P.collar x := (s.e.symm_apply_eq).mpr (s.collar_eq x).symm
    change F.tower.e (P.intoTower (s.e.symm x.val)) = F.frame x
    rw [hx]
    exact P.frame_eq x

/-- Full prescribed collar equality includes the attaching-pair condition. -/
theorem relativeOpenStandard_pair {F : FramedTower N Q} {X : Type u} [TopologicalSpace X]
    (P : OpenCassonPlacement F X) (s : RelativeOpenStandard P) : OpenPairStandard P := by
  have ha (a : CoreCassonTarget.OpenAttachingRegion Q) :
      s.e (P.attaching a) = CoreCassonTarget.standardAttachingMap Q a := by
    have hn : ‖(a.1 : ℂ)‖ = FiniteKinkPorts.outerRadius (rootKinks Q) :=
      mem_sphere_zero_iff_norm.mp a.1.property
    have hx : F.cut < ‖(a.1 : ℂ)‖ := by rw [hn]; exact F.cut_lt
    let x : OpenCollar Q F.cut := ⟨CoreCassonTarget.standardAttachingMap Q a,hx⟩
    rw [← P.collar_root a x rfl]
    exact s.collar_eq x
  refine ⟨s.e, ?_⟩
  ext z
  constructor
  · rintro ⟨x,⟨a,rfl⟩,rfl⟩
    exact ⟨a,(ha a).symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨P.attaching a,⟨a,rfl⟩,ha a⟩

/-- Same placement and same selected relative standardization; no new choices. -/
def chosenHandleOfRelative [T2Space N] {F : FramedTower N Q} {X : Type u} [TopologicalSpace X]
    (P : OpenCassonPlacement F X) (s : RelativeOpenStandard P)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < normalRadius) : ChosenHandle F ρ hρ :=
  chosenHandleOfModel ρ hρ (modelChartOfRelative P s)

theorem modelCollarTransportTarget_holds : modelCollarTransportTarget.{u} := by
  intro N _ _ Q F ρ hρ M
  exact ⟨chosenHandleOfModel ρ hρ M, fun _ => rfl⟩

theorem chosenHandleOfRelative_open [T2Space N] {F : FramedTower N Q}
    {X : Type u} [TopologicalSpace X] (P : OpenCassonPlacement F X)
    (s : RelativeOpenStandard P) (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < normalRadius) (z : OpenHandle Q) :
    (chosenHandleOfRelative P s ρ hρ).openChart z = F.tower.e (P.intoTower (s.e.symm z)) := rfl

/-- Explicit preservation of the full prescribed collar, hence of its framing. -/
theorem chosenHandleOfRelative_frame [T2Space N] {F : FramedTower N Q}
    {X : Type u} [TopologicalSpace X] (P : OpenCassonPlacement F X)
    (s : RelativeOpenStandard P) (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < normalRadius)
    (z : OpenCollar Q F.cut) : (chosenHandleOfRelative P s ρ hρ).openChart z.val = F.frame z :=
  (chosenHandleOfRelative P s ρ hρ).exact_frame z

section ActualReturn
open ProperCobordism OriginalCountableMorseDecomposition
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {Φ : LocalMorseFlow R}
  {S₀ S₁ : Set (RealW U)} {F₀ : ActualFramedTower R S₀ Q} {F₁ : ActualFramedTower R S₁ Q}
  {ρ : ℝ} {hρ : 0 < ρ ∧ ρ < normalRadius} {C : ChosenHandle F₀.framed ρ hρ}
  {protectedSet : Set (RealW U)} {tube : SameTrackTube R Φ S₀ S₁ protectedSet}

/-- The returned endpoint lies on the actual chosen Phi track, with the exact
chosen source point and time. This does not construct the return record. -/
theorem returned_on_same_track (D : ReturnedHandle F₀ F₁ C tube) (z : CompactHandle Q ρ) :
    (D.chart z).val = Φ.map
      (tube.duration ⟨C.compactChart z, D.contained (mem_range_self z)⟩) (C.compactChart z).val := by
  let x : tube.source := ⟨C.compactChart z,D.contained (mem_range_self z)⟩
  have hx : (tube.duration x,x) ∈ tube.box.source := by
    simpa using tube.segment_source 1 x
  rw [D.transport_eq z]
  exact (tube.box_end x).symm.trans (tube.box_flow _ x hx).2

theorem returned_track_start (D : ReturnedHandle F₀ F₁ C tube) (z : CompactHandle Q ρ) :
    tube.box (0,⟨C.compactChart z,D.contained (mem_range_self z)⟩) = (C.compactChart z).val :=
  tube.box_start _
end ActualReturn
end Poincare4D.ThreadingContract
