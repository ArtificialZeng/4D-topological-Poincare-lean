import PCollStatements

/-!
# LEAD-CL-PARENT-COLLAR, revision 2: frozen statements (2026-11-13)

FROZEN.  Definitions and `Prop`-valued targets only.  Revision 1 (`PCollStatements.lean`, hash in
`STATEMENT_FREEZE.sha256`) is NOT edited; its definitions are reused here.  Changes after the review
(`lead_review_parent_collar/REVIEW.md`):

* F1 (junction cone not injective for the positive sign where `D ≪ D̃`).  Redesign `jPolarR2`: inside the junction
  box the BASE-radius row of the local collar is lowered by `jCut η₀ X · (D̃ − D)`, so that the radial jump
  `jOut − jLocal` carries the SAME regularised depth `D̃` as the cone width (model: `PCollConeModel`).  The normal
  radius keeps the true depth (boundary reading unchanged); on the closed core `D̃ = D` and nothing changes.
  `jCut η₀ X = smoothTransition(2 − 2|X|/η₀)` is `1` for `|X| ≤ η₀/2`, `0` for `|X| ≥ η₀`.
* F2.  `pcollA3JunctionTargetR2`: `η₀` and the thresholds are chosen BEFORE the profile (uniformly in `δ`,
  `lam`); injectivity and invertible derivative only on the parent side `Im x ≤ 0` of the box, smoothness on the
  whole open box (so across the boundary), openness of the image of the open negative-depth part.
* F3.  `ParentCollarR2`: the profile bound `κ` is a separate field (`IsProfile lam δ (1/4) κ`), coupled only to the
  box size (`ε + κ ≤ η₀`); `pcollA2TargetR2` asks for collars of arbitrarily small width.
* Unchanged: `regDepth`, `IsProfile`, `collarCoordR`, `collarRealR`, `cornerInv`, `jLocalR`, `jWeightR`, the
  domains, and the targets `pcollEstimateTarget`, `pcollInjTarget`, `pcollCornerHomeoTarget` (proved, accepted),
  `pcollCornerSmoothTarget`, `pcollA3OutsideTarget` (open).  Revision-2 replacements: `ParentCollarR2`,
  `pcollA2TargetR2`, `pcollA3JunctionTargetR2`, `pcollParentHalfTargetR2`.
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

/-! ### The redesigned junction cone -/

/-- The junction-box cutoff: `1` for `|X| ≤ η₀/2`, `0` for `|X| ≥ η₀`, `C^∞`. -/
def jCut (η₀ X : ℝ) : ℝ := Real.smoothTransition (2 - 2 * |X| / η₀)

/-- `jLocalR` with the base radius lowered by `jCut · (D̃ − D)`: the radial jump then carries `D̃`. -/
def jLocalR2 (negative j : Bool) (lam : ℝ → ℝ) (η₀ : ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  let c := jLocalR negative j lam q
  (⟨c.1.re - jCut η₀ (q.1.re - jTau j) * (regDepth lam (-q.1.im) q.2 - -q.1.im), c.1.im⟩, c.2)

/-- The redesigned cone-smoothed parent polar point (same weight `jWeightR`, zero-depth branch included). -/
def jPolarR2 (negative j : Bool) (lam : ℝ → ℝ) (η₀ : ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  jLocalR2 negative j lam η₀ q + jWeightR j lam q • (jOut negative j q - jLocalR2 negative j lam η₀ q)

/-- The junction box with the extended disk, where the regularised depth is positive. -/
def jBoxR2 (j : Bool) (δ ρ η₀ : ℝ) : Set (ℂ × ℂ) :=
  {q | |q.1.re - jTau j| < η₀ ∧ |q.1.im| < η₀ ∧ ‖q.2‖ < ρ ∧ (q.1.im < 0 ∨ δ < ‖q.2‖)}

/-! ### A2, revision 2 -/

/-- **A2, revision 2.** The extended parent collar of the tube `k` of the block `Space sign`, with the
redesigned junction cone pinned and the profile bound `κ` decoupled from `ε`. `δ = radius sign k`. -/
structure ParentCollarR2 {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ) where
  ε : ℝ
  ε_pos : 0 < ε
  ε_lt : ε < ExplicitFiniteGeneratorTubes.radius sign k
  ε_small : ExplicitFiniteGeneratorTubes.radius sign k + ε ≤ 1 / 16
  /-- The half-width of the junction boxes (the cutoff scale of `jPolarR2`). -/
  η₀ : ℝ
  η₀_pos : 0 < η₀
  η₀_small : η₀ ≤ 1 / 32
  /-- The profile bound, DECOUPLED from `ε`. -/
  κ : ℝ
  lam : ℝ → ℝ
  lam_profile : IsProfile lam (ExplicitFiniteGeneratorTubes.radius sign k) (1 / 4) κ
  /-- The cones `|X| ≤ D̃/2 ≤ (ε + κ)/2` lie well inside the junction boxes. -/
  cone_fits : ε + κ ≤ η₀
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
  /-- Pinned formula, local middle `η₀ ≤ τ ≤ 1/2 − η₀`, off the core: the corrected local collar. -/
  local_formula : ∀ q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) ε,
    0 < regDepth lam (-q.1.im) q.2 → η₀ ≤ q.1.re → q.1.re ≤ 1 / 2 - η₀ →
    ∃ h : collarRealR (sign k) lam (toCollar q) ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius,
      G q = FiniteKinkPlumbing.localInclusion sign k
        ((KinkyPlumbing.closedPlumbingHomeomorph (sign k) (by norm_num : normalRadius ≤ portRadius)).symm ⟨_, h⟩)
  /-- Pinned formula, outside arc `1/2 ≤ τ ≤ 1`, off the core: the unchanged `parentCoord`. -/
  outside_formula : ∀ q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) ε,
    0 < regDepth lam (-q.1.im) q.2 → 1 / 2 ≤ q.1.re → q.1.re ≤ 1 →
    ∃ o : FiniteKinkPorts.Outside n, ((o.1 : ℂ), (o.2 : ℂ)) = parentCoord sign k q ∧
      G q = FiniteKinkPlumbing.outsideInclusion sign o
  /-- Pinned formula, the local side of the junction boxes `0 ≤ s_j(τ − τ_j) < η₀`, off the core: the
  redesigned cone `jPolarR2` (it is the exact local collar for `s_j(τ − τ_j) ≥ η₀`, the exact outside collar for
  `s_j(τ − τ_j) ≤ 0`). -/
  cone_formula : ∀ (j : Bool), ∀ q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) ε,
    0 < regDepth lam (-q.1.im) q.2 → 0 ≤ jSide j * (q.1.re - jTau j) → jSide j * (q.1.re - jTau j) < η₀ →
    ∃ h : jDisk (sign k) (FiniteKinkPorts.center (k, j)) (jPolarR2 (sign k) j lam η₀ q) ∈
        cReg ((k, j) : FiniteKinkPorts.Label n),
      G q = cdisk sign (k, j) ⟨_, h⟩
  /-- Negative depth: smooth with smooth inverse against every canonical chart of the block. -/
  smooth_neg : ∀ (τ₀ : ℝ) (i : Option (FiniteKinkPorts.Label n)),
    compatOn (fun p : negWindow (ExplicitFiniteGeneratorTubes.radius sign k) ε τ₀ => G p)
        (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign)) ∧
      compatOn (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign))
        (fun p : negWindow (ExplicitFiniteGeneratorTubes.radius sign k) ε τ₀ => G p)


/-- **Target A2, revision 2 (frozen).** Every tube of every block has extended parent collars of arbitrarily
small width. -/
def pcollA2TargetR2 : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ), 0 < ε₀ →
    ∃ P : ParentCollarR2 sign k N, P.ε ≤ ε₀

/-- **Target A3, junction cones, revision 2 (frozen).** For each sign, junction and extended radius `ρ < 1/16`
there are a box size `η₀` and a threshold `c`, chosen BEFORE the tube radius and the profile, such that for every
profile with Lipschitz constant `≤ c` and bound `≤ c·η₀` the redesigned cone is `C^∞` on the open box (across the
boundary), injective with invertible derivative on its parent side `Im x ≤ 0`, and the image of the open
negative-depth part is open. -/
def pcollA3JunctionTargetR2 : Prop :=
  ∀ (negative j : Bool) (ρ : ℝ), ρ < 1 / 16 → ∃ η₀ c : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 32 ∧ 0 < c ∧
    ∀ (δ : ℝ) (lam : ℝ → ℝ) (L κ : ℝ), 0 < δ → δ < ρ → IsProfile lam δ L κ → L ≤ c → κ ≤ c * η₀ →
      ContDiffOn ℝ ∞ (jPolarR2 negative j lam η₀) (jBoxR2 j δ ρ η₀) ∧
      InjOn (jPolarR2 negative j lam η₀) (jBoxR2 j δ ρ η₀ ∩ {q | q.1.im ≤ 0}) ∧
      (∀ q ∈ jBoxR2 j δ ρ η₀ ∩ {q | q.1.im ≤ 0}, (fderiv ℝ (jPolarR2 negative j lam η₀) q).IsInvertible) ∧
      IsOpen (jPolarR2 negative j lam η₀ '' (jBoxR2 j δ ρ η₀ ∩ {q | q.1.im < 0}))

/-- **Target (frozen): the plug, revision 2.** As `pcollParentHalfTarget`, for `ParentCollarR2`. -/
def pcollParentHalfTargetR2 : Prop :=
  ∀ (T : LevelTree) (m : ℕ) (s : SmoothStageLead.SeamIndex T m)
    (P : ParentCollarR2 (T.sign s.d s.parent) s.port s.count),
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
