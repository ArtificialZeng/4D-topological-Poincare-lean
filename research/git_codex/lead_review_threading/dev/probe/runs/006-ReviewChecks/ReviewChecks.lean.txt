import ThreadingTransport
import Lean
noncomputable section
set_option autoImplicit false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.ThreadingReview
open ThreadingContract FiniteBranchingPlumbingTower Consumers GlobalSelfPlumbing
universe u
variable {N : Type u} [TopologicalSpace N] {Q : LevelTree}

-- An entire finite stage qualifies as X. No infinite-tree certificate is demanded.
def finiteStagePlacement {N₀ : Type} [TopologicalSpace N₀] {F : FramedTower N₀ Q} {X : Type} [TopologicalSpace X]
    (P : OpenCassonPlacement F X) : OpenCassonPlacement F (Stage Q 5) where
  intoTower := ContinuousMap.id _
  embedding := IsClosedEmbedding.id.isEmbedding
  attaching := P.intoTower.comp P.attaching
  attaching_embedding := P.embedding.comp P.attaching_embedding
  collar := P.intoTower.comp P.collar
  collar_embedding := P.embedding.comp P.collar_embedding
  collar_root := by
    intro a x hx
    change P.intoTower (P.collar x) = P.intoTower (P.attaching a)
    rw [P.collar_root a x hx]
  frame_eq := P.frame_eq

-- The attaching pair equation is already forced by the embedding/collar/root fields.
theorem placement_root {F : FramedTower N Q} {X : Type u} [TopologicalSpace X]
    (P : OpenCassonPlacement F X) (a : CoreCassonTarget.OpenAttachingRegion Q) :
    P.intoTower (P.attaching a) = rootOpenIn Q a := by
  have hn : ‖(a.1 : ℂ)‖ = FiniteKinkPorts.outerRadius (rootKinks Q) :=
    mem_sphere_zero_iff_norm.mp a.1.property
  let x : OpenCollar Q F.cut := ⟨CoreCassonTarget.standardAttachingMap Q a, by
    change F.cut < ‖(a.1 : ℂ)‖
    rw [hn]; exact F.cut_lt⟩
  apply F.tower.isClosedEmbedding.injective
  rw [← P.collar_root a x rfl]
  exact (P.frame_eq x).trans (F.frame_root a x rfl)

-- Full collar cannot be empty: the positive-radius root point with normal 0 lies in it.
theorem collar_nonempty (F : FramedTower N Q) : Nonempty (OpenCollar Q F.cut) := by
  let r := FiniteKinkPorts.outerRadius (rootKinks Q)
  have hr : 0 < r := by dsimp [r, FiniteKinkPorts.outerRadius]; positivity
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) normalRadius := by
    rw [mem_ball_zero_iff]; norm_num [normalRadius]
  have hn : ‖(r : ℂ)‖ = r := by simp [abs_of_pos hr]
  refine ⟨⟨(⟨(r : ℂ), ?_⟩, ⟨0,hz⟩), ?_⟩⟩
  · rw [mem_closedBall_zero_iff, hn]
    exact le_rfl
  · change F.cut < ‖(r : ℂ)‖
    rw [hn]
    exact F.cut_lt

theorem placement_nonempty {F : FramedTower N Q} {X : Type u} [TopologicalSpace X]
    (P : OpenCassonPlacement F X) : Nonempty X := by
  obtain ⟨x⟩ := collar_nonempty F
  exact ⟨P.collar x⟩

-- A finite-stage substitute cannot satisfy row 10: Stage is compact, H is not.
theorem standardHandle_not_compact (Q : LevelTree) : ¬ CompactSpace (OpenHandle Q) := by
  intro h
  let _ := h
  have hr : 0 < normalRadius := by norm_num [normalRadius]
  have hb : (0 : ℂ) ∈ closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius (rootKinks Q)) := by
    rw [mem_closedBall_zero_iff]; simp [FiniteKinkPorts.outerRadius]; positivity
  have hs : range (fun z : OpenHandle Q => z.2.val) = ball (0 : ℂ) normalRadius := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩; exact x.2.property
    · intro hz; exact ⟨(⟨0,hb⟩,⟨z,hz⟩),rfl⟩
  have hc : IsCompact (ball (0 : ℂ) normalRadius) := by
    have hc₀ : IsCompact ((fun z : OpenHandle Q => z.2.val) '' univ) :=
      (isCompact_univ : IsCompact (univ : Set (OpenHandle Q))).image
        (continuous_subtype_val.comp continuous_snd)
    rwa [image_univ, hs] at hc₀
  have hn : ‖(normalRadius : ℂ)‖ = normalRadius := by norm_num [normalRadius]
  have hx : (normalRadius : ℂ) ∈ closure (ball (0 : ℂ) normalRadius) := by
    rw [closure_ball (0 : ℂ) hr.ne', mem_closedBall_zero_iff, hn]
  rw [hc.isClosed.closure_eq, mem_ball_zero_iff, hn] at hx
  exact (lt_irrefl normalRadius) hx

theorem finiteStage_cannot_standardize {N₀ : Type} [TopologicalSpace N₀]
    {F : FramedTower N₀ Q} {X : Type} [TopologicalSpace X]
    (P : OpenCassonPlacement F X) :
    ¬ Nonempty (RelativeOpenStandard (finiteStagePlacement P)) := by
  rintro ⟨s⟩
  exact standardHandle_not_compact Q s.e.compactSpace

-- The exact extension hypothesis needed to normalize one specified full collar.
def normalizeByExtension {F : FramedTower N Q} {X : Type u} [TopologicalSpace X]
    (P : OpenCassonPlacement F X) (e₀ : X ≃ₜ OpenHandle Q)
    (A : OpenHandle Q ≃ₜ OpenHandle Q)
    (hA : ∀ x : OpenCollar Q F.cut, A x.val = e₀ (P.collar x)) :
    RelativeOpenStandard P where
  e := e₀.trans A.symm
  collar_eq := by intro x; change A.symm (e₀ (P.collar x)) = x.val; rw [← hA x]; simp

theorem normalization_iff {F : FramedTower N Q} {X : Type u} [TopologicalSpace X]
    (P : OpenCassonPlacement F X) (e₀ : X ≃ₜ OpenHandle Q) :
    Nonempty (RelativeOpenStandard P) ↔
      ∃ A : OpenHandle Q ≃ₜ OpenHandle Q,
        ∀ x : OpenCollar Q F.cut, A x.val = e₀ (P.collar x) := by
  constructor
  · rintro ⟨s⟩
    refine ⟨s.e.symm.trans e₀, ?_⟩
    intro x
    change e₀ (s.e.symm x.val) = e₀ (P.collar x)
    rw [← s.collar_eq x]
    simp
  · rintro ⟨A,hA⟩
    exact ⟨normalizeByExtension P e₀ A hA⟩

-- Common-quotient collar agreement is sufficient; quotient maps are never inverted.
def ofCommonQuotient {F : FramedTower N Q} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (P : OpenCassonPlacement F X)
    (a : OpenHandle Q ≃ₜ Y) (b : X ≃ₜ Y)
    (hc : ∀ x : OpenCollar Q F.cut, b (P.collar x) = a x.val) : RelativeOpenStandard P where
  e := b.trans a.symm
  collar_eq := by intro x; change a.symm (b (P.collar x)) = x.val; rw [hc x]; simp

-- The apparently larger obligation adds no deep input beyond s, in Hausdorff N.
theorem chartObligation_iff [T2Space N] {F : FramedTower N Q} {X : Type u}
    [TopologicalSpace X] (P : OpenCassonPlacement F X) (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < normalRadius) :
    openCassonPairToChartObligation P ρ hρ ↔ Nonempty (RelativeOpenStandard P) := by
  constructor
  · rintro ⟨s,_,_⟩; exact ⟨s⟩
  · rintro ⟨s⟩
    exact ⟨s,chosenHandleOfRelative P s ρ hρ,fun _ => rfl⟩

section Return
open ProperCobordism OriginalCountableMorseDecomposition
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {B : Type} [TopologicalSpace B] [T2Space B] [ChartedSpace Euclidean4 B]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ B] {U : Opens B}
  {R : OriginalRealization U} {Φ : LocalMorseFlow R}
  {S₀ S₁ : Set (RealW U)} {protectedSet : Set (RealW U)}

-- Any supplied genuine tube yields a zero-duration tube on its source level.
def stationaryTube (t : SameTrackTube R Φ S₀ S₁ protectedSet) :
    SameTrackTube R Φ S₀ S₀ protectedSet where
  source := t.source
  source_open := t.source_open
  target := t.source
  target_open := t.source_open
  terminal := Homeomorph.refl _
  duration := 0
  box := t.box
  box_start := t.box_start
  segment_source := by intro s x; simpa using t.segment_source 0 x
  box_flow := t.box_flow
  box_end := by intro x; simpa using t.box_start x
  height_smooth := t.height_smooth
  field_nonzero := t.field_nonzero
  nonsingular := t.nonsingular
  avoids := by intro s x; simpa using t.avoids 0 x

def stationaryReturn {Q : LevelTree} (F : ActualFramedTower R S₀ Q)
    {ρ : ℝ} {hρ : 0 < ρ ∧ ρ < normalRadius}
    (C : ChosenHandle F.framed ρ hρ) (t : SameTrackTube R Φ S₀ S₁ protectedSet)
    (hc : range C.compactChart ⊆ t.source) : ReturnedHandle F F C (stationaryTube t) where
  contained := hc
  chart := C.compactChart
  embedding := C.compact_embedding
  transport_eq := fun _ => rfl
  in_original_tower := by
    rintro _ ⟨z,rfl⟩
    rw [C.restrict_eq]
    exact C.in_tower (mem_range_self _)
  exact_return_frame := by
    intro z hz
    rw [C.restrict_eq]
    exact C.exact_frame ⟨compactInOpen Q ρ hρ.2 z,hz⟩

-- Generic LocalMorseFlow alone is vacuous on an empty domain; tubes add real content.
def emptyFlow (R : OriginalRealization U) : LocalMorseFlow R where
  height := fun _ => 0
  field := fun _ => 0
  map := fun _ w => w
  domain := ∅
  domain_open := isOpen_empty
  continuous := continuousOn_empty _
  zero := by simp
  add := by simp
  integral := by intro w; exact fun t ht => False.elim ht

theorem noTubeForEmptyFlow {S₀ S₁ : Set (RealW U)} (s : S₀)
    (t : SameTrackTube R (emptyFlow R) S₀ S₁ protectedSet) : False := by
  let x : t.source := (t.box.symm s.val).2
  have h := (t.box_flow 0 x (by simpa using t.segment_source 0 x)).1
  exact h
end Return
#print axioms chartObligation_iff
#print axioms ofCommonQuotient
#print axioms stationaryReturn
end Poincare4D.ThreadingReview
end
