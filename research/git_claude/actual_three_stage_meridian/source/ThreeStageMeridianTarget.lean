import Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockQuotient
import Poincare4D.FiniteKinkRetraction
import Poincare4D.FiniteKinkCoreRange
import Poincare4D.FiniteKinkBoundaryDefs

/-!
# CL-ACTUAL-THREE-STAGE-MERIDIAN, CP1 frozen geometry and target

Freedman (1982) §4, pp. 385–388. Notation `C_{a–b}` is the union of the cores at levels `a` through
`b`, together with the mapping cylinders joining each next-level core boundary to the earlier spine.
Lemma 4.1 (p. 387) works in `T₃ − C₁₋₂`. Its final clause (p. 388) is "a small linking circle to `C₂`
is already null homotopic in `T₃ − C₁₋₂`". Theorem 4.4 (p. 391) uses exactly that clause.

Every object below is built from EXISTING corrected maps on the EXISTING quotient
`InfiniteCorrected.BlockUnion T`. No capped `Windows.Window` is used, nothing is raw, and nothing is
chosen from a desired filling.

- `threeStagePrefix T`: the UNFILLED three-stage prefix, i.e. the union of the original node-block
  ranges at depths 0, 1, 2.
- `coreImage T d v`: the original kinky core `FiniteKinkCore.coreDisk (T.sign d v)` in block
  `(d, v)`.
- `tubeCore T w z`: the generator core circle of the parent at the generator carrying the second-stage
  vertex `w`. This is the explicit zero-child attaching map at normal zero.
- `attachTrack T w`: the track of `tubeCore` under the parent's ACTUAL strong deformation retraction
  `FiniteKinkRetraction.homotopyFun`. Its image `attachCylinder T w` is the candidate attachment
  mapping cylinder `M_{p|∂C₂}`. The SDR track is not assumed to be a faithful cylinder. CP1 states the
  properties that make it one:
  - its top is the child core boundary (through the corrected seam);
  - its bottom lies in the parent core;
  - it is off the parent core before the bottom;
  - it is off the parent's physical boundary after the top;
  - it meets the second-stage blocks only along its top.
- `lowSpine T` is `C₁₋₂`: the depth-0 and depth-1 core images together with all depth-1 attachment
  cylinders.
- `ThreeStageLowSpineComplement T` is the subtype `threeStagePrefix T \ lowSpine T`.
- `meridianPoint T v`: the small oriented normal circle, of radius `normalRadius / 2`, around the
  regular core point at base `2i` in the outside chart of the depth-1 block `v`. It is chosen
  independently of any filling.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ThreeStageMeridian

open Set Metric Topology unitInterval
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)

/-- The actual unfilled three-stage prefix: original node blocks at depths 0, 1, 2. -/
def threeStagePrefix (T : LevelTree) : Set (BlockUnion T) :=
  ⋃ d : Fin 3, ⋃ v : Vertex T d.val, range (blockIn T d.val v)

/-- The original kinky core of the node `(d, v)`. -/
def coreImage (T : LevelTree) (d : ℕ) (v : Vertex T d) : Set (BlockUnion T) :=
  blockIn T d v '' range (FiniteKinkCore.coreDisk (T.sign d v))

/-- The parent of a second-stage vertex. -/
abbrev parentOf (T : LevelTree) (w : Vertex T 1) : Vertex T 0 := (T.children 0 w).1

/-- The parent generator carrying a second-stage vertex. -/
abbrev kinkOf (T : LevelTree) (w : Vertex T 1) : Fin (T.kinkCount 0 (parentOf T w)) :=
  (T.children 0 w).2

/-- The child's own outer circle, which parametrizes its core boundary. -/
abbrev ChildCircle (T : LevelTree) (w : Vertex T 1) :=
  sphere (0 : Plane) (FiniteKinkPorts.outerRadius (T.kinkCount 1 w))

/-- The parent's generator core circle: the explicit attaching map at normal zero. -/
def tubeCore (T : LevelTree) (w : Vertex T 1) (z : ChildCircle T w) :
    FiniteKinkPlumbing.Space (T.sign 0 (parentOf T w)) :=
  CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (parentOf T w)) (fun _ => T.kinkCount 1 w)
    (kinkOf T w) (z, GlobalPlumbingCore.normalZero)

/-- The track of the generator core under the parent's actual strong deformation retraction. -/
def attachTrack (T : LevelTree) (w : Vertex T 1) (p : I × ChildCircle T w) :
    FiniteKinkPlumbing.Space (T.sign 0 (parentOf T w)) :=
  FiniteKinkRetraction.homotopyFun (T.sign 0 (parentOf T w)) (p.1, tubeCore T w p.2)

theorem continuous_attachTrack (T : LevelTree) (w : Vertex T 1) : Continuous (attachTrack T w) :=
  (FiniteKinkRetraction.continuous_homotopyFun _).comp (continuous_fst.prodMk
    ((CoreFramedTubeBridge.explicitAttachMap _ _ _).continuous.comp
      (continuous_snd.prodMk continuous_const)))

/-- The candidate attachment mapping cylinder in the actual quotient. -/
def attachCylinder (T : LevelTree) (w : Vertex T 1) : C(I × ChildCircle T w, BlockUnion T) :=
  ⟨fun p => blockIn T 0 (parentOf T w) (attachTrack T w p),
    (blockIn T 0 (parentOf T w)).continuous.comp (continuous_attachTrack T w)⟩

/-- The original first-two-stage spine `C₁₋₂`. -/
def lowSpine (T : LevelTree) : Set (BlockUnion T) :=
  (⋃ u : Vertex T 0, coreImage T 0 u) ∪ (⋃ v : Vertex T 1, coreImage T 1 v) ∪
    ⋃ w : Vertex T 1, range (attachCylinder T w)

/-- `T₃ − C₁₋₂` inside the actual quotient, with its subspace topology. -/
abbrev ThreeStageLowSpineComplement (T : LevelTree) := ↥(threeStagePrefix T \ lowSpine T)

/-- The regular outside-chart base point of every meridian: far from every port center. -/
def meridianBase : Plane := 2 * Complex.I

/-- The meridian radius, strictly inside the normal disk. -/
def meridianRadius : ℝ := normalRadius / 2

theorem meridianBase_mem (n : ℕ) : meridianBase ∈ FiniteKinkPorts.outsideBase n := by
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff, meridianBase, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    unfold FiniteKinkPorts.outerRadius
    linarith
  · intro h
    obtain ⟨a, ha⟩ := mem_iUnion.mp h
    have hd : dist meridianBase (FiniteKinkPorts.center a) < portRadius := mem_ball.mp ha
    have hge : 2 ≤ dist meridianBase (FiniteKinkPorts.center a) := by
      rw [dist_eq_norm, meridianBase, FiniteKinkPorts.center]
      have h := Complex.abs_im_le_norm (2 * Complex.I - (FiniteKinkPorts.centerReal a : ℂ))
      simp at h
      exact h
    norm_num [GlobalSelfPlumbing.portRadius] at hd
    linarith

/-- The outside-chart meridian point over `meridianBase`, with normal `meridianRadius • z`. -/
def meridianOutside (n : ℕ) (z : sphere (0 : ℂ) 1) : FiniteKinkPorts.Outside n :=
  (⟨meridianBase, meridianBase_mem n⟩, ⟨meridianRadius • (z : ℂ), by
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.mp z.2, mul_one,
      Real.norm_of_nonneg (by norm_num [meridianRadius, GlobalSelfPlumbing.normalRadius])]
    norm_num [meridianRadius, GlobalSelfPlumbing.normalRadius]⟩)

theorem continuous_meridianOutside (n : ℕ) : Continuous (meridianOutside n) :=
  continuous_const.prodMk ((continuous_subtype_val.const_smul meridianRadius).subtype_mk _)

/-- The small oriented normal meridian to the second-stage core of `v`, as a raw quotient loop. -/
def meridianPoint (T : LevelTree) (v : Vertex T 1) : C(sphere (0 : ℂ) 1, BlockUnion T) :=
  ⟨fun z => blockIn T 1 v (FiniteKinkPlumbing.outsideInclusion (T.sign 1 v)
      (meridianOutside (T.kinkCount 1 v) z)),
    (blockIn T 1 v).continuous.comp
      ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion _).continuous.comp
        (continuous_meridianOutside _))⟩

/-- **CP1 frozen target.** The SDR track is a genuinely attached mapping cylinder: top = child core
boundary, bottom in the parent core, off the parent core before the bottom, off the parent boundary
after the top, and meeting second-stage blocks only along its top. The spine lies in the prefix, and
the whole meridian lies in `T₃ − C₁₋₂`. -/
def cp1Target : Prop :=
  ∀ T : LevelTree,
    (∀ (w : Vertex T 1) (z : ChildCircle T w),
      attachCylinder T w (0, z) =
        blockIn T 1 w (FiniteKinkCore.coreDisk (T.sign 1 w)
          ⟨(z : Plane), sphere_subset_closedBall z.2⟩)) ∧
    (∀ (w : Vertex T 1) (z : ChildCircle T w),
      attachCylinder T w (1, z) ∈ coreImage T 0 (parentOf T w)) ∧
    (∀ (w : Vertex T 1) (t : I) (z : ChildCircle T w), (t : ℝ) < 1 →
      attachTrack T w (t, z) ∉ range (FiniteKinkCore.coreDisk (T.sign 0 (parentOf T w)))) ∧
    (∀ (w : Vertex T 1) (t : I) (z : ChildCircle T w), 0 < (t : ℝ) →
      attachTrack T w (t, z) ∉ FiniteKinkBoundary.boundarySet (T.sign 0 (parentOf T w))) ∧
    (∀ (w : Vertex T 1) (t : I) (z : ChildCircle T w), 0 < (t : ℝ) →
      ∀ (w' : Vertex T 1) (q : FiniteKinkPlumbing.Space (T.sign 1 w')),
        attachCylinder T w (t, z) ≠ blockIn T 1 w' q) ∧
    lowSpine T ⊆ threeStagePrefix T ∧
    (∀ (v : Vertex T 1) (z : sphere (0 : ℂ) 1),
      meridianPoint T v z ∈ threeStagePrefix T \ lowSpine T)

end Poincare4D.ThreeStageMeridian

#print Poincare4D.ThreeStageMeridian.cp1Target
#print Poincare4D.ThreeStageMeridian.lowSpine
#print Poincare4D.ThreeStageMeridian.attachTrack
#print Poincare4D.ThreeStageMeridian.meridianPoint
