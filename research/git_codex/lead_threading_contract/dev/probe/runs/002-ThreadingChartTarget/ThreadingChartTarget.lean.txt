import OriginalRealizationTerminal
import TowerConsumer
import CandidateTargets

/-! LEAD-CX-THREADING: chosen charts and explicit open obligations only.
The prescribed collar is input data: its derivation from actual Whitney sheets
is an H3 obligation, not certified by its name. No standardness is proved here. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.ThreadingContract
open FiniteBranchingPlumbingTower Consumers GlobalSelfPlumbing
universe u

abbrev OpenHandle (Q : LevelTree) := CoreCassonTarget.StandardOpenHandle Q
abbrev CompactHandle (Q : LevelTree) (ρ : ℝ) :=
  closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius (rootKinks Q)) × closedBall (0 : ℂ) ρ
abbrev OpenCollar (Q : LevelTree) (a : ℝ) :=
  {z : OpenHandle Q | a < ‖(z.1 : ℂ)‖}

/-- A compact normal disk must lie STRICTLY inside the open normal disk. -/
def compactInOpen (Q : LevelTree) (ρ : ℝ) (hρ : ρ < normalRadius) :
    C(CompactHandle Q ρ, OpenHandle Q) :=
  ⟨fun z => (z.1, ⟨z.2.val,
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp z.2.property).trans_lt hρ)⟩),
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)⟩

/-- Corrected finite root marking restricted to the OPEN normal disk. -/
def rootOpenIn (Q : LevelTree) : C(CoreCassonTarget.OpenAttachingRegion Q, Stage Q 5) :=
  (rootAttaching Q 5).comp
    ⟨fun a => (a.1, ⟨a.2.val, ball_subset_closedBall a.2.property⟩),
      continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)⟩

/-- A six-layer tower with a FIXED full collar parametrization, including its
normal-disk coordinates. Equality to this map fixes the framing, not just a loop.
H3 must identify this prescribed collar with the one dictated by the two sheets. -/
structure FramedTower (N : Type u) [TopologicalSpace N] (Q : LevelTree) where
  tower : TowerIn N Q 5
  cut : ℝ
  cut_pos : 0 < cut
  cut_lt : cut < FiniteKinkPorts.outerRadius (rootKinks Q)
  frame : C(OpenCollar Q cut, N)
  frame_embedding : IsEmbedding frame
  frame_root : ∀ (a : CoreCassonTarget.OpenAttachingRegion Q) (x : OpenCollar Q cut),
    x.val = CoreCassonTarget.standardAttachingMap Q a → frame x = tower.e (rootOpenIn Q a)

/-- Chosen data, NOT a Prop hiding independently chosen handle witnesses.
The open extension gives normal coordinates around the entire compact core;
the separate compact map is the actual handle to be returned and used in H5. -/
structure ChosenHandle {N : Type u} [TopologicalSpace N] {Q : LevelTree}
    (F : FramedTower N Q) (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < normalRadius) where
  openChart : C(OpenHandle Q, N)
  open_embedding : IsEmbedding openChart
  in_tower : range openChart ⊆ range F.tower.e
  exact_frame : ∀ x : OpenCollar Q F.cut, openChart x.val = F.frame x
  compactChart : C(CompactHandle Q ρ, N)
  compact_embedding : IsClosedEmbedding compactChart
  restrict_eq : ∀ z, compactChart z = openChart (compactInOpen Q ρ hρ.2 z)

/-- Adequate SUPPLIED model chart. A bare ModelTowerStandard is weaker: it
has neither an open normal extension nor agreement on a full prescribed collar. -/
structure ModelCollarChart {N : Type u} [TopologicalSpace N] {Q : LevelTree}
    (F : FramedTower N Q) where
  chart : C(OpenHandle Q, Stage Q 5)
  embedding : IsEmbedding chart
  collar_eq : ∀ x : OpenCollar Q F.cut, F.tower.e (chart x.val) = F.frame x

/-- Row8's placement interface AFTER geometric/corrected-model comparisons.
X is the actual retained open Casson space (its construction/provenance is an
external geometric obligation); Q is the finite TOWER tree, not its infinite tree.
In particular this record never identifies those two trees by fiat. -/
structure OpenCassonPlacement {N : Type u} [TopologicalSpace N] {Q : LevelTree}
    (F : FramedTower N Q) (X : Type u) [TopologicalSpace X] where
  intoTower : C(X, Stage Q 5)
  embedding : IsEmbedding intoTower
  attaching : C(CoreCassonTarget.OpenAttachingRegion Q, X)
  attaching_embedding : IsEmbedding attaching
  collar : C(OpenCollar Q F.cut, X)
  collar_embedding : IsEmbedding collar
  collar_root : ∀ (a : CoreCassonTarget.OpenAttachingRegion Q) (x : OpenCollar Q F.cut),
    x.val = CoreCassonTarget.standardAttachingMap Q a → collar x = attaching a
  frame_eq : ∀ x, F.tower.e (intoTower (collar x)) = F.frame x

/-- Theorem1.1-style SETWISE pair conclusion, with this placement's attaching map.
No claim that it implies relative standardness for arbitrary framed data. -/
def OpenPairStandard {N : Type u} [TopologicalSpace N] {Q : LevelTree}
    {F : FramedTower N Q} {X : Type u} [TopologicalSpace X]
    (P : OpenCassonPlacement F X) : Prop :=
  ∃ e : X ≃ₜ OpenHandle Q,
    e '' range P.attaching = range (CoreCassonTarget.standardAttachingMap Q)

/-- Row10's consumer AFTER the allowable attaching-collar adjustment and
normalization. Full collar equality is an explicit extra obligation beyond a
setwise pair theorem; it is not asserted to follow for arbitrary P. -/
structure RelativeOpenStandard {N : Type u} [TopologicalSpace N] {Q : LevelTree}
    {F : FramedTower N Q} {X : Type u} [TopologicalSpace X]
    (P : OpenCassonPlacement F X) where
  e : X ≃ₜ OpenHandle Q
  collar_eq : ∀ x : OpenCollar Q F.cut, e (P.collar x) = x.val

/-- UNPROVED instance obligation: actual open Casson placement admits the relative
standardization and the resulting chosen chart. This is a definition, not an axiom
or a theorem, and is not asserted universally for arbitrary spaces/collars. -/
def openCassonPairToChartObligation {N : Type u} [TopologicalSpace N] {Q : LevelTree}
    {F : FramedTower N Q} {X : Type u} [TopologicalSpace X]
    (P : OpenCassonPlacement F X) (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < normalRadius) : Prop :=
  ∃ s : RelativeOpenStandard P, ∃ C : ChosenHandle F ρ hρ,
    ∀ z, C.openChart z = F.tower.e (P.intoTower (s.e.symm z))

/-- Frozen conditional transport target. The chart on the model is a supplied
input; it is not a conclusion or a hidden standardness assertion. -/
def modelCollarTransportTarget : Prop :=
  ∀ (N : Type u) [TopologicalSpace N] [T2Space N] (Q : LevelTree)
    (F : FramedTower N Q) (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < normalRadius)
    (M : ModelCollarChart F),
    ∃ C : ChosenHandle F ρ hρ, ∀ z, C.openChart z = F.tower.e (M.chart z)

end Poincare4D.ThreadingContract
