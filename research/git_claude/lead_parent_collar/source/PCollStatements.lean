import SmoothStageTargets
import JunctionDisk
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# LEAD-CL-PARENT-COLLAR: frozen statements for SmoothStage A2/A3 (2026-11-13)

FROZEN.  Definitions and `Prop`-valued targets only; nothing is proved in this file.

* `regDepth lam D ζ = √(D² + lam(‖ζ‖)²)`: the regularised depth `D̃` (PLAN §1).
* `collarCoordR`, `collarRealR`: the corrected local collar.  The regularised depth enters `collarBase` and
  `collarAngle` (the regularisations `smoothGraph`, `smoothWeight`), the TRUE depth enters the radii.
  Output of `collarCoordR`: the corner coordinates `(D, σ, α₁, α₂)`.
* `cornerInv`: the explicit inverse of the corner map at a FIXED regularisation parameter `d`.
* `jLocalR`, `jWeightR`, `jPolarR`: the corrected junction cone, with the zero-depth trace branch
  (`regDepth = 0`: weight `1` on the outside side, `0` on the local side, as the old `jWC`).
* `ParentCollar sign k N` (A2): the extended parent collar of the tube `k` of the block `Space sign`, on
  `parentSide δ ε = seamModel δ ε ∩ {Im x ≤ 0}`, with the corrected formula pinned.
* Targets: `pcollEstimateTarget` (estimate E), `pcollInjTarget` (injectivity of the corrected corner map),
  `pcollCornerHomeoTarget`, `pcollCornerSmoothTarget` (A2/A3 for the local region), `pcollA3OutsideTarget`,
  `pcollA3JunctionTarget`, `pcollA2Target`, and the plug `pcollParentHalfTarget` into the frozen
  `SeamCollar.parent` / `seam` / `parentChart_source` / `parentChart_apply` fields.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open BoundaryPeriodicLocal (gap epsilon phaseConstant leftParameter rightParameter)
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (Stage blockIn)

/-! ### The regularisation -/

/-- The regularised depth `D̃ = √(D² + lam(‖ζ‖)²)`. -/
def regDepth (lam : ℝ → ℝ) (D : ℝ) (ζ : ℂ) : ℝ := Real.sqrt (D ^ 2 + lam ‖ζ‖ ^ 2)

/-- An admissible profile: smooth, zero up to `δ`, positive after `δ`, `L`-Lipschitz, bounded by `κ`. -/
def IsProfile (lam : ℝ → ℝ) (δ L κ : ℝ) : Prop :=
  ContDiff ℝ ∞ lam ∧ (∀ s ≤ δ, lam s = 0) ∧ (∀ s, δ < s → 0 < lam s) ∧
    (∀ s s', |lam s - lam s'| ≤ L * |s - s'|) ∧ ∀ s, lam s ≤ κ

/-! ### The corrected local collar -/

/-- The corrected corner coordinates `(D, σ, α₁, α₂)` of the collar point `((τ, ζ), D)`. -/
def collarCoordR (negative : Bool) (lam : ℝ → ℝ) (p : (ℝ × ℂ) × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let d := regDepth lam p.2 p.1.2
  let b := collarBase negative d
    (AffineMap.lineMap (leftParameter negative) (rightParameter negative) (2 * p.1.1), p.1.2.re)
  let a := collarAngle negative d (b.1, b.2, p.1.2.im)
  (p.2, a.1, a.2.1, a.2.2)

/-- The corrected local collar in polar form: true depth in the radii. -/
def collarRealR (negative : Bool) (lam : ℝ → ℝ) (p : (ℝ × ℂ) × ℝ) : Ambient :=
  let c := collarCoordR negative lam p
  (collarRadius1 c.1 c.2.1 • (Circle.exp c.2.2.1 : ℂ), collarRadius2 c.1 c.2.1 • (Circle.exp c.2.2.2 : ℂ))

/-- The inverse of the corner map at a FIXED regularisation parameter `d`: from `(σ, α₁, α₂)` to `(τ, ζ)`. -/
def cornerInv (negative : Bool) (d : ℝ) (y : ℝ × ℝ × ℝ) : ℝ × ℂ :=
  let a := collarAngleInv negative d y
  let b := collarBaseInv negative d (a.1, a.2.1)
  ((b.1 - leftParameter negative) / (rightParameter negative - leftParameter negative) / 2, ⟨b.2, a.2.2⟩)

/-- Model point `q = (x, ζ)` to collar parameters `((Re x, ζ), −Im x)`. -/
def toCollar (q : ℂ × ℂ) : (ℝ × ℂ) × ℝ := ((q.1.re, q.2), -q.1.im)

/-! ### The corrected junction cone -/

/-- `jLocal` with the regularised depth in the regularisations and the true depth in the radii. -/
def jLocalR (negative j : Bool) (lam : ℝ → ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  let D := -q.1.im
  let d := regDepth lam D q.2
  let b := collarBase negative d
    (AffineMap.lineMap (leftParameter negative) (rightParameter negative) (2 * q.1.re), q.2.re)
  if j then
    (⟨collarRadius2 D b.1, collarRadius1 D b.1⟩,
      ⟨-b.2 + epsilon negative * phaseConstant negative +
          epsilon negative * (1 - smoothWeight d b.1) * q.2.im + (if negative then 2 * Real.pi else 0),
        q.2.im⟩)
  else
    (⟨collarRadius1 D b.1, collarRadius2 D b.1⟩,
      ⟨b.2 + epsilon negative * smoothWeight d b.1 * q.2.im, q.2.im⟩)

/-- The corrected cone weight, with the zero-depth trace branch at `regDepth = 0`. -/
def jWeightR (j : Bool) (lam : ℝ → ℝ) (q : ℂ × ℂ) : ℝ :=
  if 0 < regDepth lam (-q.1.im) q.2 then
    1 - Real.smoothTransition (2 * jSide j * (q.1.re - jTau j) / regDepth lam (-q.1.im) q.2)
  else if jSide j * (q.1.re - jTau j) ≤ 0 then 1 else 0

/-- The corrected cone-smoothed parent polar point. -/
def jPolarR (negative j : Bool) (lam : ℝ → ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  jLocalR negative j lam q + jWeightR j lam q • (jOut negative j q - jLocalR negative j lam q)

/-! ### Domains -/

/-- The parent side of the seam model: `|Im x| < ε`, `Im x ≤ 0`, `‖ζ‖ < δ + ε`. -/
def parentSide (δ ε : ℝ) : Set (ℂ × ℂ) := SmoothStageLead.seamModel δ ε ∩ {q | q.1.im ≤ 0}

/-- The negative-depth part of a phase window of the parent side, as a set of `Ambient = ℂ × ℂ`. -/
def negWindow (δ ε τ₀ : ℝ) : Set Ambient :=
  parentSide δ ε ∩ SmoothStageLead.phaseWindow τ₀ ∩ {q | q.1.im < 0}

/-- The open region of collar parameters where the regularised depth is positive, in the slab `|Im ζ| < h`. -/
def regRegion (δ h : ℝ) : Set ((ℝ × ℂ) × ℝ) := {p | |p.1.2.im| < h ∧ (0 < p.2 ∨ δ < ‖p.1.2‖)}

/-- The slab `|Im ζ| < h` of collar parameters (all depths, all phases). -/
def slab (h : ℝ) : Set ((ℝ × ℂ) × ℝ) := {p | |p.1.2.im| < h}

/-! ### A2: the extended parent collar (block level, tree free) -/

/-- **A2.** The extended parent collar of the tube `k` of the block `Space sign` (child kink count `N`), with
the corrected formula pinned. `δ = radius sign k`. -/
structure ParentCollar {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ) where
  ε : ℝ
  ε_pos : 0 < ε
  ε_lt : ε < ExplicitFiniteGeneratorTubes.radius sign k
  ε_small : ExplicitFiniteGeneratorTubes.radius sign k + ε ≤ 1 / 16
  lam : ℝ → ℝ
  lam_profile : IsProfile lam (ExplicitFiniteGeneratorTubes.radius sign k) (1 / 4) ε
  G : ℂ × ℂ → FiniteKinkPlumbing.Space sign
  periodic : ∀ q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) ε, G (q.1 + 1, q.2) = G q
  inj : ∀ q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) ε,
    ∀ q' ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) ε, G q = G q' →
      q'.2 = q.2 ∧ q'.1.im = q.1.im ∧ ∃ z : ℤ, q'.1.re = q.1.re + z
  /-- Open embedding INTO THE BLOCK on every phase window of the parent side (depth zero included). -/
  emb : ∀ τ₀ : ℝ, IsOpenEmbedding
    (fun q : (parentSide (ExplicitFiniteGeneratorTubes.radius sign k) ε ∩ SmoothStageLead.phaseWindow τ₀ :
      Set (ℂ × ℂ)) => G q)
  /-- The zero-depth trace on the closed disk: the original attaching map. -/
  trace : ∀ q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) ε, q.1.im = 0 →
    ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k →
    ∃ a : FiniteKinkPorts.OuterTorus N,
      a.1 = (FiniteOuterCoordinates.circleCoordinate N).symm ((q.1.re : ℝ) : loopCircle) ∧
      (a.2 : ℂ) = (normalRadius / ExplicitFiniteGeneratorTubes.radius sign k) • q.2 ∧
      G q = CoreFramedTubeBridge.explicitAttachMap sign (fun _ => N) k a
  /-- Boundary exactly at depth zero. -/
  boundary : ∀ q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) ε,
    (G q ∈ FiniteKinkBoundary.boundarySet sign ↔ q.1.im = 0)
  /-- The collar meets the attached tubes only in its own core. -/
  off_tubes : ∀ q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) ε,
    ∀ (count : Fin n → ℕ) (k' : Fin n) (a : FiniteKinkPorts.OuterTorus (count k')),
      G q = CoreFramedTubeBridge.explicitAttachMap sign count k' a →
        k' = k ∧ q ∈ SmoothStageLead.seamModelCore (ExplicitFiniteGeneratorTubes.radius sign k)
  /-- The collar misses the block's own outer mark. -/
  off_outer : ∀ q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) ε,
    ∀ a : FiniteKinkPorts.OuterTorus n, G q ≠ FiniteCorrectedOuterMark.correctedMark sign a
  /-- Pinned formula, local middle `D̃/2 ≤ τ ≤ 1/2 − D̃/2`, off the core. -/
  local_formula : ∀ q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) ε,
    0 < regDepth lam (-q.1.im) q.2 →
    regDepth lam (-q.1.im) q.2 / 2 ≤ q.1.re → q.1.re ≤ 1 / 2 - regDepth lam (-q.1.im) q.2 / 2 →
    ∃ h : collarRealR (sign k) lam (toCollar q) ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius,
      G q = FiniteKinkPlumbing.localInclusion sign k
        ((KinkyPlumbing.closedPlumbingHomeomorph (sign k) (by norm_num : normalRadius ≤ portRadius)).symm ⟨_, h⟩)
  /-- Pinned formula, outside arc `1/2 ≤ τ ≤ 1`, off the core: the unchanged `parentCoord`. -/
  outside_formula : ∀ q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) ε,
    0 < regDepth lam (-q.1.im) q.2 → 1 / 2 ≤ q.1.re → q.1.re ≤ 1 →
    ∃ o : FiniteKinkPorts.Outside n, ((o.1 : ℂ), (o.2 : ℂ)) = parentCoord sign k q ∧
      G q = FiniteKinkPlumbing.outsideInclusion sign o
  /-- Pinned formula, the junction cones `0 ≤ s_j(τ − τ_j) ≤ D̃/2`, off the core. -/
  cone_formula : ∀ (j : Bool), ∀ q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) ε,
    0 < regDepth lam (-q.1.im) q.2 → 0 ≤ jSide j * (q.1.re - jTau j) →
    jSide j * (q.1.re - jTau j) ≤ regDepth lam (-q.1.im) q.2 / 2 →
    ∃ h : jDisk (sign k) (FiniteKinkPorts.center (k, j)) (jPolarR (sign k) j lam q) ∈
        cReg ((k, j) : FiniteKinkPorts.Label n),
      G q = cdisk sign (k, j) ⟨_, h⟩
  /-- Negative depth: smooth with smooth inverse against every canonical chart of the block. -/
  smooth_neg : ∀ (τ₀ : ℝ) (i : Option (FiniteKinkPorts.Label n)),
    compatOn (fun p : negWindow (ExplicitFiniteGeneratorTubes.radius sign k) ε τ₀ => G p)
        (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign)) ∧
      compatOn (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign))
        (fun p : negWindow (ExplicitFiniteGeneratorTubes.radius sign k) ε τ₀ => G p)

/-- **Target A2 (frozen).** Every tube of every block has an extended parent collar. -/
def pcollA2Target : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ), Nonempty (ParentCollar sign k N)

/-! ### The estimate and the corner-map targets -/

/-- **Target E (frozen): the estimate replacing the false unit bound.** The `Re ζ`-output of the inverse corner
map is Lipschitz in the regularisation parameter `d ≥ 0`, with constant `1 + 16|Im ζ|`, where
`Im ζ = α₂ + ε α₁ − phaseConstant` is read off the target. -/
def pcollEstimateTarget : Prop :=
  ∀ (negative : Bool) (d d' : ℝ), 0 ≤ d → 0 ≤ d' → ∀ y : ℝ × ℝ × ℝ,
    |(cornerInv negative d y).2.re - (cornerInv negative d' y).2.re| ≤
      (1 + 16 * |y.2.2 + epsilon negative * y.2.1 - phaseConstant negative|) * |d - d'|

/-- **Target (frozen): injectivity of the corrected corner map** on the slab `|Im ζ| ≤ h`, all depths and
phases, for every `L`-Lipschitz profile with `L(1 + 16h) < 1`. -/
def pcollInjTarget : Prop :=
  ∀ (negative : Bool) (lam : ℝ → ℝ) (L h : ℝ), 0 ≤ L → L * (1 + 16 * h) < 1 →
    (∀ s s', |lam s - lam s'| ≤ L * |s - s'|) →
    ∀ p p' : (ℝ × ℂ) × ℝ, |p.1.2.im| ≤ h → |p'.1.2.im| ≤ h →
      collarCoordR negative lam p = collarCoordR negative lam p' → p = p'

/-- **Target (frozen): the corrected corner map is a homeomorphism of the slab onto an open set.** -/
def pcollCornerHomeoTarget : Prop :=
  ∀ (negative : Bool) (lam : ℝ → ℝ) (L h : ℝ), 0 ≤ L → L * (1 + 16 * h) < 1 → Continuous lam →
    (∀ s s', |lam s - lam s'| ≤ L * |s - s'|) →
    IsOpen (collarCoordR negative lam '' slab h) ∧
    ∃ Q : ℝ × ℝ × ℝ × ℝ → (ℝ × ℂ) × ℝ, ContinuousOn Q (collarCoordR negative lam '' slab h) ∧
      ∀ p ∈ slab h, Q (collarCoordR negative lam p) = p

/-- **Target A2/A3, local region (frozen).** On the region where the regularised depth is positive (all negative
depths, and the open annulus `δ < ‖ζ‖` at EVERY depth, so across the boundary) the corrected corner map is
`C^∞` with open image and `C^∞` inverse. -/
def pcollCornerSmoothTarget : Prop :=
  ∀ (negative : Bool) (lam : ℝ → ℝ) (δ L κ : ℝ), 0 < δ → IsProfile lam δ L κ → 0 ≤ L → L * 2 < 1 →
    ContDiffOn ℝ ∞ (collarCoordR negative lam) (regRegion δ (1 / 16)) ∧
    IsOpen (collarCoordR negative lam '' regRegion δ (1 / 16)) ∧
    ∃ Q : ℝ × ℝ × ℝ × ℝ → (ℝ × ℂ) × ℝ,
      ContDiffOn ℝ ∞ Q (collarCoordR negative lam '' regRegion δ (1 / 16)) ∧
      ∀ p ∈ regRegion δ (1 / 16), Q (collarCoordR negative lam p) = p

/-- **Target A3, outside arc (frozen).** The outside sheet coordinates `(D, base, θ)` of `parentCoord` form a
local diffeomorphism near every outside-arc point with `‖ζ‖ < 1/16` (no regularisation is involved). -/
def pcollA3OutsideTarget : Prop :=
  ∀ (negative : Bool) (q₀ : ℂ × ℂ), q₀.1.re ∈ Icc (1 / 2 : ℝ) 1 → ‖q₀.2‖ < 1 / 16 →
    ∃ U : Set (ℂ × ℂ), IsOpen U ∧ q₀ ∈ U ∧
      let F := fun q : ℂ × ℂ => (-q.1.im, BoundaryPeriodicOutside.gamma (2 - 2 * q.1.re) q.2.re,
        BoundaryPeriodicFamily.normalAngle negative (2 - 2 * q.1.re) q.2.re q.2.im)
      ContDiffOn ℝ ∞ F U ∧ InjOn F U ∧ IsOpen (F '' U) ∧
        ∃ Q : ℝ × ℂ × ℝ → ℂ × ℂ, ContDiffOn ℝ ∞ Q (F '' U) ∧ ∀ q ∈ U, Q (F q) = q

/-- **Target A3, junction cones (frozen).** There is a Lipschitz threshold `c` such that for every profile with
`L ≤ c` the corrected cone map is, on a junction box with the extended disk, `C^∞` and injective where the
regularised depth is positive, with open image and `C^∞` inverse. -/
def pcollA3JunctionTarget : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (negative j : Bool) (lam : ℝ → ℝ) (δ ρ L κ : ℝ), 0 < δ → δ < ρ → ρ ≤ 1 / 16 →
    IsProfile lam δ L κ → L ≤ c → ∃ η : ℝ, 0 < η ∧
      let O : Set (ℂ × ℂ) := {q | |q.1.re - jTau j| < η ∧ |q.1.im| < η ∧ ‖q.2‖ < ρ ∧ (q.1.im < 0 ∨ δ < ‖q.2‖)}
      ContDiffOn ℝ ∞ (jPolarR negative j lam) O ∧ InjOn (jPolarR negative j lam) O ∧
        IsOpen (jPolarR negative j lam '' O) ∧
        ∃ Q : ℂ × ℂ → ℂ × ℂ, ContDiffOn ℝ ∞ Q (jPolarR negative j lam '' O) ∧
          ∀ q ∈ O, Q (jPolarR negative j lam q) = q

/-! ### The plug into the frozen `SeamCollar` fields -/

/-- **Target (frozen): the plug.** A parent collar of the seam's parent block gives `Γ := blockIn ∘ G` with the
frozen `SeamCollar.parent` field, the parent half of `SeamCollar.seam` (through `parentMark`), and the piece
charts with the frozen `parentChart_source`/`parentChart_apply`.  (`parentChart_base` is the base-side
statement A3 + A5: the base contains these charts and they are compatible with the A1 charts.) -/
def pcollParentHalfTarget : Prop :=
  ∀ (T : LevelTree) (m : ℕ) (s : SmoothStageLead.SeamIndex T m)
    (P : ParentCollar (T.sign s.d s.parent) s.port s.count),
    let Γ : ℂ × ℂ → Stage T m := fun q => blockIn T m s.d (le_of_lt s.hd) s.parent (P.G q)
    (∀ q ∈ SmoothStageLead.seamModel s.delta P.ε, q.1.im ≤ 0 →
      Γ q ∈ range (blockIn T m s.d (le_of_lt s.hd) s.parent)) ∧
    (∀ q ∈ SmoothStageLead.seamModel s.delta P.ε, q.1.im ≤ 0 → q.1.im = 0 → ‖q.2‖ ≤ s.delta →
      ∃ a : FiniteKinkPorts.OuterTorus s.count,
        a.1 = (FiniteOuterCoordinates.circleCoordinate s.count).symm ((q.1.re : ℝ) : loopCircle) ∧
        (a.2 : ℂ) = (normalRadius / s.delta) • q.2 ∧ Γ q = s.parentMark a) ∧
    ∀ τ₀ : ℝ, ∃ e : OpenPartialHomeomorph (Stage T m) SmoothStageLead.H4,
      e.source = Γ '' (SmoothStageLead.parentPiece s.delta P.ε ∩ SmoothStageLead.phaseWindow τ₀) ∧
      ∀ q ∈ SmoothStageLead.parentPiece s.delta P.ε ∩ SmoothStageLead.phaseWindow τ₀,
        (e (Γ q)).val = !₂[-q.1.im, q.1.re, q.2.re, q.2.im]

end Poincare4D.ParentCollarLead
