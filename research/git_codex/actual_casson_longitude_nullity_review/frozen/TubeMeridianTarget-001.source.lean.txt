import CylinderDescent

/-!
# CL-ACTUAL-THREE-STAGE-MERIDIAN, CP2 leaf L2b frozen target: the tube meridian at any tube parameter

L2 descended the tube normal circle at `seamPoint`, which is tube parameter `1/4`. That is the middle
of the LOCAL arc of the generator. There the geometry depends on the sign of the root kink:
- positive: a corner torus with one puncture;
- negative: radial variation along a diagonal slit.

The next leaf works at a point of the local arc where, for both signs, the descended tube meridian
lies on a single torus of the local chart. This leaf therefore lets the tube parameter be any point
`b` of the child's outer circle.

`tubeNormalAt n b c z` is the outer-torus point `(b, meridianRadius • (c z))`.
`descendedAt T v b c s` is its image under the parent's explicit attaching map, pushed for time `s`
along the parent's actual SDR.

**Frozen statement `tubeMeridianTarget`.** For every `v` and every outer-circle point `b` there is a
phase `c` with:
- the child's normal circle `outerMark (b, meridianRadius • z)` is the tube normal circle at `b` with
  phase `c` (the corrected seam);
- for every `s < 1`, the second-core meridian is freely homotopic in `T₃ − C₁₋₂` to
  `descendedAt T v b c s`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageMeridian

open Set Metric Topology unitInterval
open GlobalSelfPlumbing (Plane normalRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)

/-- The outer-torus point at base `b` with normal `meridianRadius • (c z)`. -/
def tubeNormalAt (n : ℕ) (b : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n)) (c : Circle)
    (z : sphere (0 : ℂ) 1) : FiniteKinkPorts.OuterTorus n :=
  (b, (tubeNormal n c z).2)

theorem continuous_tubeNormalAt (n : ℕ) (b : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n))
    (c : Circle) : Continuous (tubeNormalAt n b c) :=
  continuous_const.prodMk (continuous_snd.comp (continuous_tubeNormal n c))

/-- The tube normal circle at `b`, pushed for time `s` along the parent's actual SDR. -/
def descendedAt (T : LevelTree) (v : Vertex T 1)
    (b : sphere (0 : Plane) (FiniteKinkPorts.outerRadius (T.kinkCount 1 v))) (c : Circle) (s : I) :
    C(sphere (0 : ℂ) 1, BlockUnion T) :=
  ⟨fun z => blockIn T 0 (parentOf T v)
      (FiniteKinkRetraction.homotopyFun (T.sign 0 (parentOf T v))
        (s, CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (parentOf T v))
          (fun _ => T.kinkCount 1 v) (kinkOf T v) (tubeNormalAt (T.kinkCount 1 v) b c z))),
    (blockIn T 0 (parentOf T v)).continuous.comp
      ((FiniteKinkRetraction.continuous_homotopyFun _).comp (continuous_const.prodMk
        ((CoreFramedTubeBridge.explicitAttachMap _ _ _).continuous.comp
          (continuous_tubeNormalAt _ b c))))⟩

/-- **L2b (frozen).** -/
def tubeMeridianTarget : Prop :=
  ∀ (T : LevelTree) (v : Vertex T 1)
    (b : sphere (0 : Plane) (FiniteKinkPorts.outerRadius (T.kinkCount 1 v))), ∃ c : Circle,
    (∀ z : sphere (0 : ℂ) 1,
      blockIn T 1 v (FiniteKinkPlumbing.outerMark (T.sign 1 v)
          (b, (meridianOutside (T.kinkCount 1 v) z).2)) = descendedAt T v b c 0 z) ∧
    ∀ s : I, (s : ℝ) < 1 →
      ∃ H : C(I × sphere (0 : ℂ) 1, ThreeStageLowSpineComplement T),
        (∀ z, (H (0, z)).val = meridianPoint T v z) ∧
        (∀ z, (H (1, z)).val = descendedAt T v b c s z)

end Poincare4D.ThreeStageMeridian

#print Poincare4D.ThreeStageMeridian.tubeMeridianTarget
