import CanonCharts

/-!
# LEAD-CL-SMOOTH-STAGE: frozen statements (2026-11-13)

FROZEN.  This file contains definitions and `Prop`-valued targets only; no target is proved here.

The frozen `PlacementContractR3.SmoothStage T m` is NOT revised (deliverable 1: it is satisfiable in the
argued sense of `REPORT.md`; no refutation exists).  The statements below organise its construction.

**Why the seam statement is relative.**  The block-boundary set of the Stage is connected through every seam
rim, so a seam neighbourhood always meets the rest of the atlas in physical-boundary points.  Compatibility
at such points cannot be derived from the canonical block-interior charts (`canonChart`), whose sources contain
no boundary point.  Every seam statement is therefore relative to an off-seam structure `StageBase`.

* `SeamIndex`, `closedSeam`, `seamLocus`: the seams of `Stage T m` (child corrected marks of depth `≤ m`).
* `StageBase T m`: a smooth half-space structure on the complement of the closed seams: charts off every
  closed seam, covering every off-seam point, reading `physicalBoundary` as height `0`, pairwise compatible,
  compatible with every canonical block chart.
* `RoundedSeam B s`: charts covering the closed seam `s`, off every other closed seam, reading the boundary,
  pairwise compatible and compatible with every chart of `B`.
* `smoothStageOfSeamsTarget` (the reduction `smoothStage_of_seams`): a base and a rounded patch at every seam
  give `SmoothStage T m`.
* `seamModel δ ε`: the fixed relative coordinates `q = (x, ζ)` of a two-sided seam neighbourhood: `Re x` is
  the real lift of the phase, `Im x` the signed depth (`≤ 0` parent, `≥ 0` child), `ζ` the transverse tube
  coordinate (`‖ζ‖ ≤ δ` on the seam, `δ < ‖ζ‖ < δ + ε` only on the parent side).
* `SeamCollar B s`: an explicit two-sided collar `Γ` of the closed seam in those coordinates (explicit open
  `U = Γ '' seamModel δ ε`), with the original corrected mark at depth zero, the explicit child formula
  `childCoord` at positive depth, and the two piece charts (parent piece, child sheet piece) compatible with `B`.
* `singleSeamRoundingTarget`: every seam collar can be rounded: `SeamCollar B s → Nonempty (RoundedSeam B s)`.
  This is a statement about the fixed model (rim rounding); it contains no block geometry.
* `stageBaseTarget`: the geometric input: a base with a collar at every seam.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.SmoothStageLead
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount rootVertex)
open GlobalSelfPlumbing (Ambient normalRadius)
open DifferentialGeometry.Topology (loopCircle)
open PlacementContractR3 (Stage blockIn physicalBoundary SmoothStage)

/-! ### Seams -/

/-- A seam of `Stage T m`: a child vertex `w` of depth `d + 1 ≤ m`. -/
structure SeamIndex (T : LevelTree) (m : ℕ) where
  d : ℕ
  hd : d < m
  w : Vertex T (d + 1)

namespace SeamIndex
variable {T : LevelTree} {m : ℕ} (s : SeamIndex T m)

/-- The parent vertex. -/
abbrev parent : Vertex T s.d := (T.children s.d s.w).1

/-- The port (kink) of the parent carrying the seam. -/
abbrev port : Fin (T.kinkCount s.d s.parent) := (T.children s.d s.w).2

/-- The kink count of the child. -/
abbrev count : ℕ := T.kinkCount (s.d + 1) s.w

/-- The actual attaching radius of the seam in the parent boundary. -/
def delta : ℝ := ExplicitFiniteGeneratorTubes.radius (T.sign s.d s.parent) s.port

/-- The corrected twist exponent of the child. -/
def twist : ℤ := FiniteCorrectedOuterMark.correction (T.sign (s.d + 1) s.w)

/-- The seam read on the child: the original corrected mark. -/
def childMark (a : FiniteKinkPorts.OuterTorus s.count) : Stage T m :=
  blockIn T m (s.d + 1) s.hd s.w (FiniteCorrectedOuterMark.correctedMark (T.sign (s.d + 1) s.w) a)

/-- The seam read on the parent: the original explicit attaching map. -/
def parentMark (a : FiniteKinkPorts.OuterTorus s.count) : Stage T m :=
  blockIn T m s.d (le_of_lt s.hd) s.parent
    (CoreFramedTubeBridge.explicitAttachMap (T.sign s.d s.parent) (fun _ => s.count) s.port a)

end SeamIndex

variable (T : LevelTree) (m : ℕ)

/-- The closed seam: the whole corrected outer solid torus of the child, rim included. -/
def closedSeam (s : SeamIndex T m) : Set (Stage T m) := range s.childMark

/-- The union of all closed seams of the Stage. -/
def seamLocus : Set (Stage T m) := ⋃ s : SeamIndex T m, closedSeam T m s

/-! ### Chart contracts -/

/-- A chart reads the physical boundary as height zero. -/
def ReadsBoundary (e : OpenPartialHomeomorph (Stage T m) H4) : Prop :=
  ∀ x ∈ e.source, (x ∈ physicalBoundary T m ↔ (e x).val 0 = 0)

/-- **Off-seam structure.** A smooth half-space structure on the complement of the closed seams of the Stage,
compatible with every canonical block chart. -/
structure StageBase where
  ι : Type
  chart : ι → OpenPartialHomeomorph (Stage T m) H4
  off_seams : ∀ i, Disjoint (chart i).source (seamLocus T m)
  cover : ∀ x, x ∉ seamLocus T m → ∃ i, x ∈ (chart i).source
  reads : ∀ i, ReadsBoundary T m (chart i)
  compat : ∀ i j, Compat (chart i) (chart j)
  canon : ∀ i (d : ℕ) (hd : d ≤ m) (v : Vertex T d) (b : Option (FiniteKinkPorts.Label (T.kinkCount d v))),
    Compat (chart i) (canonChart T m d hd v b)

variable {T m}

/-- **A rounded seam.** Charts of the Stage covering the closed seam `s` (rim included), relative to `B`. -/
structure RoundedSeam (B : StageBase T m) (s : SeamIndex T m) where
  ι : Type
  chart : ι → OpenPartialHomeomorph (Stage T m) H4
  cover : closedSeam T m s ⊆ ⋃ i, (chart i).source
  off_others : ∀ i (s' : SeamIndex T m), s' ≠ s → Disjoint (chart i).source (closedSeam T m s')
  reads : ∀ i, ReadsBoundary T m (chart i)
  compat : ∀ i j, Compat (chart i) (chart j)
  base : ∀ i j, Compat (chart i) (B.chart j)

/-! ### The fixed relative coordinates of a seam neighbourhood -/

/-- `e(τ) = exp(2πiτ)`. -/
def eArg (τ : ℝ) : ℂ := (Circle.exp (2 * Real.pi * τ) : ℂ)

/-- The two-sided model: `q = (x, ζ)`, `|Im x| < ε`, `‖ζ‖ < δ + ε`, and `Im x ≤ 0` (parent) or `‖ζ‖ ≤ δ`
(child). -/
def seamModel (δ ε : ℝ) : Set (ℂ × ℂ) :=
  {q | |q.1.im| < ε ∧ ‖q.2‖ < δ + ε ∧ (q.1.im ≤ 0 ∨ ‖q.2‖ ≤ δ)}

/-- The closed seam in the model. -/
def seamModelCore (δ : ℝ) : Set (ℂ × ℂ) := {q | q.1.im = 0 ∧ ‖q.2‖ ≤ δ}

/-- The model boundary: the parent boundary outside the seam, the rim, and the child normal sheet. -/
def seamModelBoundary (δ : ℝ) : Set (ℂ × ℂ) :=
  {q | (q.1.im = 0 ∧ δ ≤ ‖q.2‖) ∨ (0 ≤ q.1.im ∧ ‖q.2‖ = δ)}

/-- A phase window of length `1/2` around the real lift `τ₀`. -/
def phaseWindow (τ₀ : ℝ) : Set (ℂ × ℂ) := {q | |q.1.re - τ₀| < 1 / 4}

/-- The parent piece of the model: the parent side minus the closed seam. -/
def parentPiece (δ ε : ℝ) : Set (ℂ × ℂ) := seamModel δ ε ∩ {q | q.1.im < 0 ∨ δ < ‖q.2‖}

/-- The child sheet piece of the model in the angular window around `θ₀`: positive depth, `ζ ≠ 0` with
argument in `(θ₀ − π, θ₀ + π)`. -/
def childPiece (δ ε θ₀ : ℝ) : Set (ℂ × ℂ) :=
  seamModel δ ε ∩ {q | 0 < q.1.im ∧ q.2 * (Circle.exp (-θ₀) : ℂ) ∈ Complex.slitPlane}

/-- The argument of `z` read in the window `(θ₀ − π, θ₀ + π]`. -/
def argNear (θ₀ : ℝ) (z : ℂ) : ℝ := θ₀ + Complex.arg (z * (Circle.exp (-θ₀) : ℂ))

/-- The explicit child-side coordinates of a model point of positive depth: base radius `R − Im x`, phase
`e(Re x)`, normal `e(Re x)^twist · (normalRadius/δ)·ζ` (the formula of `ThreeStageSmoothAtlas.childCoord`). -/
def childCoord (nC : ℕ) (tw : ℤ) (δ : ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  ((FiniteKinkPorts.outerRadius nC - q.1.im) • eArg q.1.re, eArg q.1.re ^ tw * ((normalRadius / δ) • q.2))

/-- **A two-sided collar of the closed seam `s`, adapted to the base `B`.**
The explicit open neighbourhood is `U = Γ '' seamModel s.delta ε`. -/
structure SeamCollar (B : StageBase T m) (s : SeamIndex T m) where
  ε : ℝ
  ε_pos : 0 < ε
  ε_lt : ε < s.delta
  Γ : ℂ × ℂ → Stage T m
  periodic : ∀ q ∈ seamModel s.delta ε, Γ (q.1 + 1, q.2) = Γ q
  inj : ∀ q ∈ seamModel s.delta ε, ∀ q' ∈ seamModel s.delta ε, Γ q = Γ q' →
    q'.2 = q.2 ∧ q'.1.im = q.1.im ∧ ∃ n : ℤ, q'.1.re = q.1.re + n
  emb : ∀ τ₀ : ℝ, IsOpenEmbedding
    (fun q : (seamModel s.delta ε ∩ phaseWindow τ₀ : Set (ℂ × ℂ)) => Γ q)
  /-- Depth zero over the closed attaching disk: the original corrected mark. -/
  seam : ∀ q ∈ seamModel s.delta ε, q.1.im = 0 → ‖q.2‖ ≤ s.delta →
    ∃ a : FiniteKinkPorts.OuterTorus s.count,
      a.1 = (FiniteOuterCoordinates.circleCoordinate s.count).symm ((q.1.re : ℝ) : loopCircle) ∧
      (a.2 : ℂ) = (normalRadius / s.delta) • q.2 ∧ Γ q = s.childMark a
  /-- The collar meets the closed seams only in its own core. -/
  off_seams : ∀ q ∈ seamModel s.delta ε, Γ q ∈ seamLocus T m → q ∈ seamModelCore s.delta
  /-- The collar meets no other closed seam. -/
  off_others : ∀ q ∈ seamModel s.delta ε, ∀ s' : SeamIndex T m, s' ≠ s → Γ q ∉ closedSeam T m s'
  /-- Positive depth: the explicit child outside point. -/
  child : ∀ q ∈ seamModel s.delta ε, 0 < q.1.im →
    ∃ o : FiniteKinkPorts.Outside s.count,
      ((o.1 : ℂ), (o.2 : ℂ)) = childCoord s.count s.twist s.delta q ∧
      Γ q = blockIn T m (s.d + 1) s.hd s.w (FiniteKinkPlumbing.outsideInclusion (T.sign (s.d + 1) s.w) o)
  /-- Positive depth off the child normal sheet: the canonical outside chart of the child at `childCoord`. -/
  child_interior : ∀ q ∈ seamModel s.delta ε, 0 < q.1.im → ‖q.2‖ < s.delta →
    ∃ h : childCoord s.count s.twist s.delta q ∈
        ThreeStageSmoothAtlas.blockSrc (none : Option (FiniteKinkPorts.Label s.count)),
      Γ q = stageBlockMap T m (s.d + 1) s.hd s.w none ⟨_, h⟩
  /-- Nonpositive depth: a point of the parent block. -/
  parent : ∀ q ∈ seamModel s.delta ε, q.1.im ≤ 0 → Γ q ∈ range (blockIn T m s.d (le_of_lt s.hd) s.parent)
  boundary : ∀ q ∈ seamModel s.delta ε, (Γ q ∈ physicalBoundary T m ↔ q ∈ seamModelBoundary s.delta)
  /-- The parent piece chart `(−Im x, Re x, Re ζ, Im ζ)` in each phase window. -/
  parentChart : ℝ → OpenPartialHomeomorph (Stage T m) H4
  parentChart_source : ∀ τ₀, (parentChart τ₀).source = Γ '' (parentPiece s.delta ε ∩ phaseWindow τ₀)
  parentChart_apply : ∀ τ₀, ∀ q ∈ parentPiece s.delta ε ∩ phaseWindow τ₀,
    (parentChart τ₀ (Γ q)).val = !₂[-q.1.im, q.1.re, q.2.re, q.2.im]
  parentChart_base : ∀ τ₀ j, Compat (parentChart τ₀) (B.chart j)
  /-- The child sheet chart `(δ − ‖ζ‖, Re x, Im x, arg ζ)` in each phase and angular window. -/
  childChart : ℝ → ℝ → OpenPartialHomeomorph (Stage T m) H4
  childChart_source : ∀ τ₀ θ₀, (childChart τ₀ θ₀).source = Γ '' (childPiece s.delta ε θ₀ ∩ phaseWindow τ₀)
  childChart_apply : ∀ τ₀ θ₀, ∀ q ∈ childPiece s.delta ε θ₀ ∩ phaseWindow τ₀,
    (childChart τ₀ θ₀ (Γ q)).val = !₂[s.delta - ‖q.2‖, q.1.re, q.1.im, argNear θ₀ q.2]
  childChart_base : ∀ τ₀ θ₀ j, Compat (childChart τ₀ θ₀) (B.chart j)

/-! ### The frozen targets -/

/-- **Target (frozen): the geometric input.** An off-seam structure with a two-sided collar at every seam. -/
def stageBaseTarget : Prop :=
  ∀ (T : LevelTree) (m : ℕ), ∃ B : StageBase T m, ∀ s : SeamIndex T m, Nonempty (SeamCollar B s)

/-- **Target (frozen): single-seam rounding.** Every two-sided seam collar adapted to a base can be rounded:
there are charts covering the whole closed seam, rim included, compatible with the base. -/
def singleSeamRoundingTarget : Prop :=
  ∀ (T : LevelTree) (m : ℕ) (B : StageBase T m) (s : SeamIndex T m),
    SeamCollar B s → Nonempty (RoundedSeam B s)

/-- **Target (frozen): the reduction `smoothStage_of_seams`.** A base and a rounded patch at every seam give
the frozen revision-3 `SmoothStage T m`. -/
def smoothStageOfSeamsTarget : Prop :=
  ∀ (T : LevelTree) (m : ℕ) (B : StageBase T m),
    (∀ s : SeamIndex T m, Nonempty (RoundedSeam B s)) → Nonempty (SmoothStage T m)

/-- **Target (frozen): existence of the smooth Stage.** -/
def smoothStageTarget : Prop := ∀ (T : LevelTree) (m : ℕ), Nonempty (SmoothStage T m)

end Poincare4D.SmoothStageLead
