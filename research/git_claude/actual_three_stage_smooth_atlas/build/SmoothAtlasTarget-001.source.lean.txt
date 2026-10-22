import InnerChart
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# CL-ACTUAL-THREE-STAGE-SMOOTH-ATLAS: frozen targets

Consumer: the native immersed cap (`native_torus_generator_immersed_cap`, `77d5c990f`), Freedman 1982
Lemma 4.2, p. 388. Its first input is a genuine smooth structure on the ORIGINAL
`ThreeStageLowSpineComplement T`, in which the marked interior-torus chart is smooth.

**The original model.** `BlockUnion T` is the quotient of the original blocks by the corrected edge seams.
Each block `FiniteKinkPlumbing.Space sign` is an adjunction space:
- the outside piece `Outside n = outsideBase n × closedBall 0 normalRadius ⊂ ℂ × ℂ`, a disk bundle over the
  base disk with `2n` open port disks removed;
- one closed plumbing patch per kink, glued along each port solid torus;
  - the left port `(k, false)` is glued by translation `p ↦ (center + p.1, p.2)`;
  - the right port `(k, true)` is glued by translation and the signed swap `KinkyPlumbing.signedSwap`.

Each patch is realized in `ℂ × ℂ` as the closed cross `closedCrossSet normalRadius portRadius`
(`closedPlumbingHomeomorph`).

**Explicit candidate charts frozen here (`diskChart`).** For each port label `a`, on
`diskSource a = {dist b (center a) < 1/2, ‖w‖ < normalRadius}`:
- `diskChart a (b, w)` is the outside point `(b, w)` when `portRadius ≤ dist b (center a)`;
- otherwise it is the patch point with realization `portMap a (b − center a, w)`.

Together with the original `FiniteNormalGerms.outsideChart`, these charts cover every non-boundary point of
the block. The two charts of one kink overlap exactly on the plumbing square, and there the transition is the
actual plumbing map `plumbSwap`. It exchanges base and normal coordinates, with conjugation for a negative
kink.

**Targets.**
- `kinkPlumbingTarget`: genuine open charts of the actual block and their exact transitions, all smooth with
  smooth inverses.
- `blockAtlasTarget`: a smooth half-space atlas on the non-boundary points of every actual block, in which the
  original outside chart and every disk chart are smooth charts.
- `depthOneMarkedAtlasTarget`: for each depth-1 vertex `v`, a smooth structure on an open set `W` of the
  ORIGINAL complement containing every non-boundary point of block `v` off the spine. It carries the marked
  chart: the annulus `|‖p_i‖ − 1| < collarWidth/2` goes to the SAME `innerOpenPoint T v j`. The angles are
  `p_i/‖p_i‖` and the radial parameters are `‖p_i‖ − 1`, the affine rescaling with slope `1` that fixes the
  unit torus.
- `actualSmoothAtlasTarget` (main, OPEN): the same on the WHOLE complement, including the corrected
  inter-block seams and the physical boundary with its corners.

No atlas, transition, smoothing theorem or cap success is a premise.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian (threeStagePrefix lowSpine ThreeStageLowSpineComplement)
open TorusNeighborhood (innerOpenPoint collarWidth unitDir)

variable {n : ℕ}

/-! ### Explicit port disk charts of the actual block -/

/-- The source of the port disk chart around the hole `a`. -/
def diskSource (a : Label n) : Set Ambient :=
  {p | dist p.1 (center a) < 1 / 2 ∧ ‖p.2‖ < normalRadius}

/-- The port gluing in coordinates: the identity at a left port, the signed swap at a right port. -/
def portMap (sign : Fin n → Bool) (a : Label n) : Ambient →L[ℝ] Ambient :=
  if a.2 then (KinkyPlumbing.signedSwap (sign a.1) : Ambient →L[ℝ] Ambient)
  else ContinuousLinearMap.id ℝ Ambient

/-- Patch (realization) coordinates of a disk-chart point. -/
def patchCoord (sign : Fin n → Bool) (a : Label n) (p : Ambient) : Ambient :=
  portMap sign a (p.1 - center a, p.2)

theorem norm_planeTwist (negative : Bool) (z : Plane) : ‖KinkyPlumbing.planeTwist negative z‖ = ‖z‖ := by
  unfold KinkyPlumbing.planeTwist
  split_ifs
  · exact Complex.norm_conj z
  · rfl

theorem patchCoord_mem (sign : Fin n → Bool) (a : Label n) {p : Ambient} (hw : ‖p.2‖ < normalRadius)
    (hb : dist p.1 (center a) < portRadius) :
    patchCoord sign a p ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  rw [dist_eq_norm] at hb
  unfold patchCoord portMap
  cases a.2
  · exact Or.inl ⟨hb.le, hw.le⟩
  · refine Or.inr ⟨?_, ?_⟩
    · change ‖KinkyPlumbing.planeTwist (sign a.1) p.2‖ ≤ normalRadius
      rw [norm_planeTwist]; exact hw.le
    · change ‖KinkyPlumbing.planeTwist (sign a.1) (p.1 - center a)‖ ≤ portRadius
      rw [norm_planeTwist]; exact hb.le

theorem outside_mem {a : Label n} {b : Plane} (h1 : portRadius ≤ dist b (center a))
    (h2 : dist b (center a) < 1 / 2) : b ∈ FiniteKinkPorts.outsideBase n := by
  refine ⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩
  · have hc := FiniteKinkPorts.norm_center_le a
    have ht : ‖b‖ ≤ ‖center a‖ + dist b (center a) := by
      rw [dist_eq_norm]
      calc ‖b‖ = ‖center a + (b - center a)‖ := by rw [add_sub_cancel]
        _ ≤ ‖center a‖ + ‖b - center a‖ := norm_add_le _ _
    unfold outerRadius
    linarith
  · intro hb
    obtain ⟨a', ha'⟩ := mem_iUnion.mp hb
    rw [mem_ball] at ha'
    by_cases h : a' = a
    · subst h
      exact absurd ha' (not_lt.mpr h1)
    · have hs := FiniteKinkPorts.center_separation a a' (Ne.symm h)
      have ht := dist_triangle (center a) b (center a')
      rw [dist_comm (center a) b] at ht
      norm_num [portRadius] at ha'
      linarith

/-- **The explicit port disk chart of the actual block.** -/
def diskChart (sign : Fin n → Bool) (a : Label n) (p : diskSource a) : FiniteKinkPlumbing.Space sign :=
  if h : portRadius ≤ dist (p : Ambient).1 (center a) then
    FiniteKinkPlumbing.outsideInclusion sign
      (⟨(p : Ambient).1, outside_mem h p.2.1⟩, ⟨(p : Ambient).2, mem_closedBall_zero_iff.mpr p.2.2.le⟩)
  else
    FiniteKinkPlumbing.localInclusion sign a.1
      ((KinkyPlumbing.closedPlumbingHomeomorph (sign a.1) (by norm_num : normalRadius ≤ portRadius)).symm
        ⟨patchCoord sign a p, patchCoord_mem sign a p.2.2 (not_le.mp h)⟩)

/-- The plumbing transition from the left-port chart to the right-port chart of kink `k`. -/
def plumbSwap (sign : Fin n → Bool) (k : Fin n) (p : Ambient) : Ambient :=
  (center (k, true) + KinkyPlumbing.planeTwist (sign k) p.2,
    KinkyPlumbing.planeTwist (sign k) (p.1 - center (k, false)))

/-- Its inverse, from the right-port chart to the left-port chart. -/
def plumbSwapInv (sign : Fin n → Bool) (k : Fin n) (q : Ambient) : Ambient :=
  (center (k, false) + KinkyPlumbing.planeTwist (sign k) q.2,
    KinkyPlumbing.planeTwist (sign k) (q.1 - center (k, true)))

/-- **CP2 (frozen).** The disk charts are genuine open charts of the actual block, and their transitions
with the original outside chart, the original patch chart and each other are exactly as stated, all smooth
with smooth inverses. -/
def kinkPlumbingTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool),
    (∀ a : Label n, IsOpenEmbedding (diskChart sign a)) ∧
    (∀ (a : Label n) (p : diskSource a) (hp : (p : Ambient) ∈ FiniteNormalGerms.outsideSource n),
      diskChart sign a p = FiniteNormalGerms.outsideChart sign ⟨p, hp⟩) ∧
    (∀ (a : Label n) (p : diskSource a) (q : FiniteNormalGerms.outsideSource n),
      diskChart sign a p = FiniteNormalGerms.outsideChart sign q → (p : Ambient) = q) ∧
    (∀ (a : Label n) (p : diskSource a) (hp : patchCoord sign a p ∈ GlobalPlumbingInteriorCharts.localSource),
      dist (p : Ambient).1 (center a) < portRadius →
        diskChart sign a p = FiniteNormalGerms.localChart sign a.1 ⟨_, hp⟩) ∧
    (∀ (k : Fin n) (p : diskSource (k, false)) (q : diskSource (k, true)),
      diskChart sign (k, false) p = diskChart sign (k, true) q ↔
        dist (p : Ambient).1 (center (k, false)) < normalRadius ∧ (q : Ambient) = plumbSwap sign k p) ∧
    (∀ (k : Fin n) (p : Ambient), p ∈ diskSource (k, false) →
      dist p.1 (center (k, false)) < normalRadius → plumbSwap sign k p ∈ diskSource (k, true)) ∧
    (∀ a b : Label n, a.1 ≠ b.1 → Disjoint (range (diskChart sign a)) (range (diskChart sign b))) ∧
    (∀ k : Fin n, ContDiff ℝ ∞ (plumbSwap sign k) ∧ ContDiff ℝ ∞ (plumbSwapInv sign k) ∧
      LeftInverse (plumbSwapInv sign k) (plumbSwap sign k) ∧
      Function.RightInverse (plumbSwapInv sign k) (plumbSwap sign k))

/-! ### Block interiors -/

/-- The non-boundary points of an actual block. -/
def blockInterior (sign : Fin n → Bool) : Set (FiniteKinkPlumbing.Space sign) :=
  (FiniteKinkBoundary.boundarySet sign)ᶜ

/-- **CP3 (frozen).** A smooth half-space atlas on the non-boundary points of every actual block. Every point
is interior. The original outside chart and every disk chart are smooth charts of it. -/
def blockAtlasTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool),
    ∃ A : ChartedSpace (EuclideanHalfSpace 4) (blockInterior sign),
      @IsManifold ℝ _ _ _ _ _ _ (𝓡∂ 4) ∞ (blockInterior sign) _ A ∧
      (∀ x : blockInterior sign, @ModelWithCorners.IsInteriorPoint ℝ _ _ _ _ _ _ (𝓡∂ 4) _ _ A x) ∧
      (∀ a : Label n, ∃ φ : @PartialDiffeomorph ℝ _ Ambient _ _ (EuclideanSpace ℝ (Fin 4)) _ _ Ambient _
          (EuclideanHalfSpace 4) _ 𝓘(ℝ, Ambient) (𝓡∂ 4) Ambient _ _ (blockInterior sign) _ A ∞,
        φ.source = diskSource a ∧
        ∀ (p : Ambient) (hp : p ∈ diskSource a),
          ((φ.toPartialEquiv p : blockInterior sign) : FiniteKinkPlumbing.Space sign) = diskChart sign a ⟨p, hp⟩) ∧
      ∃ φ : @PartialDiffeomorph ℝ _ Ambient _ _ (EuclideanSpace ℝ (Fin 4)) _ _ Ambient _
          (EuclideanHalfSpace 4) _ 𝓘(ℝ, Ambient) (𝓡∂ 4) Ambient _ _ (blockInterior sign) _ A ∞,
        φ.source = FiniteNormalGerms.outsideSource n ∧
        ∀ (p : Ambient) (hp : p ∈ FiniteNormalGerms.outsideSource n),
          ((φ.toPartialEquiv p : blockInterior sign) : FiniteKinkPlumbing.Space sign) =
            FiniteNormalGerms.outsideChart sign ⟨p, hp⟩

/-! ### The marked annular chart -/

/-- The product annulus about the unit torus (the same set as `NativeImmersedCap.annulus`). -/
def annulus (ε : ℝ) : Set Ambient := {p | |‖p.1‖ - 1| < ε ∧ |‖p.2‖ - 1| < ε}

/-- The unit direction, made total. -/
def dir (z : ℂ) : Circle := if h : z ≠ 0 then unitDir z h else 1

theorem markRadial_mem {p : Ambient} (hp : p ∈ annulus (collarWidth / 2)) :
    ((‖p.1‖ - 1, ‖p.2‖ - 1) : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) (collarWidth / 2) := by
  rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_lt hp.1 hp.2

/-- **The marking.** Angles `p_i/‖p_i‖`, radial parameters `‖p_i‖ − 1`. -/
def annulusMark (p : Ambient) (hp : p ∈ annulus (collarWidth / 2)) :
    (Circle × Circle) × ball (0 : ℝ × ℝ) (collarWidth / 2) :=
  ((dir p.1, dir p.2), ⟨(‖p.1‖ - 1, ‖p.2‖ - 1), markRadial_mem hp⟩)

/-- **CP4 (frozen).** For each depth-1 vertex: a smooth structure on an open set `W` of the ORIGINAL
complement containing every non-boundary point of block `v` off the spine. Every point is interior, and the
marked chart lands on the SAME `innerOpenPoint`. -/
def depthOneMarkedAtlasTarget : Prop :=
  ∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    ∃ W : Set (ThreeStageLowSpineComplement T), IsOpen W ∧
      (∀ p : FiniteKinkPlumbing.Space (T.sign 1 v), p ∈ blockInterior (T.sign 1 v) →
        ∀ h : blockIn T 1 v p ∈ threeStagePrefix T \ lowSpine T,
          (⟨blockIn T 1 v p, h⟩ : ThreeStageLowSpineComplement T) ∈ W) ∧
      ∃ A : ChartedSpace (EuclideanHalfSpace 4) W,
        @IsManifold ℝ _ _ _ _ _ _ (𝓡∂ 4) ∞ W _ A ∧
        (∀ x : W, @ModelWithCorners.IsInteriorPoint ℝ _ _ _ _ _ _ (𝓡∂ 4) _ _ A x) ∧
        ∀ j : Fin (T.kinkCount 1 v),
          ∃ c : @PartialDiffeomorph ℝ _ Ambient _ _ (EuclideanSpace ℝ (Fin 4)) _ _ Ambient _
              (EuclideanHalfSpace 4) _ 𝓘(ℝ, Ambient) (𝓡∂ 4) Ambient _ _ W _ A ∞,
            annulus (collarWidth / 2) ⊆ c.source ∧
            ∀ (p : Ambient) (hp : p ∈ annulus (collarWidth / 2)),
              (((c.toPartialEquiv p : W) : ThreeStageLowSpineComplement T) : BlockUnion T) =
                innerOpenPoint T v j (annulusMark p hp)

/-- **Main target (frozen, OPEN).** A smooth half-space atlas on the WHOLE original complement, including
the corrected inter-block seams and the physical boundary and corners, in which every marked chart is
smooth. -/
def actualSmoothAtlasTarget : Prop :=
  ∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T),
    ∃ A : ChartedSpace (EuclideanHalfSpace 4) (ThreeStageLowSpineComplement T),
      @IsManifold ℝ _ _ _ _ _ _ (𝓡∂ 4) ∞ (ThreeStageLowSpineComplement T) _ A ∧
      ∀ (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)),
        ∃ c : @PartialDiffeomorph ℝ _ Ambient _ _ (EuclideanSpace ℝ (Fin 4)) _ _ Ambient _
            (EuclideanHalfSpace 4) _ 𝓘(ℝ, Ambient) (𝓡∂ 4) Ambient _ _ (ThreeStageLowSpineComplement T) _ A ∞,
          annulus (collarWidth / 2) ⊆ c.source ∧
          ∀ (p : Ambient) (hp : p ∈ annulus (collarWidth / 2)),
            ((c.toPartialEquiv p : ThreeStageLowSpineComplement T) : BlockUnion T) =
              innerOpenPoint T v j (annulusMark p hp)

end Poincare4D.ThreeStageSmoothAtlas

#print Poincare4D.ThreeStageSmoothAtlas.kinkPlumbingTarget
#print Poincare4D.ThreeStageSmoothAtlas.blockAtlasTarget
#print Poincare4D.ThreeStageSmoothAtlas.depthOneMarkedAtlasTarget
#print Poincare4D.ThreeStageSmoothAtlas.actualSmoothAtlasTarget
