import SpineFaithful

/-!
# CL-ACTUAL-THREE-STAGE-MERIDIAN, CP2 leaf L2 frozen target: descent along the attachment cylinder

The first leaf (`seamSlide_holds`) moved the second-core meridian to the seam meridian. The seam
meridian is a full normal circle, of radius `meridianRadius` and phase `c`, of the parent's explicit
generator tube at `seamPoint`.

This leaf pushes that circle down the attachment cylinder. The push is by the parent's ACTUAL strong
deformation retraction `FiniteKinkRetraction.homotopyFun`, for any time `s < 1`, and stays in
`T₃ − C₁₋₂`.

`descendedMeridian T v c s` is the image of the tube normal circle at time `s`. At `s = 0` it is the
seam meridian. As `s → 1` it shrinks onto the foot of the cylinder in the root core.

**Frozen statement `cylinderDescentTarget`.** For every `v` there is a phase `c` with:
- the seam meridian is the tube normal circle with phase `c`;
- for every `s < 1`, the second-core meridian is freely homotopic in `T₃ − C₁₋₂` to
  `descendedMeridian T v c s`.

The phase `c` is the one of the frozen `seamSlideTarget`. It is not chosen afresh.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageMeridian

open Set Metric Topology unitInterval
open GlobalSelfPlumbing (Plane normalRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)

theorem meridianRadius_pos : (0 : ℝ) < meridianRadius := by
  norm_num [meridianRadius, GlobalSelfPlumbing.normalRadius]

/-- The tube normal circle at the seam, with phase `c`, as an outer-torus point of the child. -/
def tubeNormal (n : ℕ) (c : Circle) (z : sphere (0 : ℂ) 1) : FiniteKinkPorts.OuterTorus n :=
  (seamPoint n, ⟨meridianRadius • ((c : ℂ) * (z : ℂ)), by
    rw [mem_closedBall_zero_iff, norm_smul, norm_mul, Circle.norm_coe, one_mul,
      mem_sphere_zero_iff_norm.mp z.2,
      Real.norm_of_nonneg meridianRadius_pos.le]
    norm_num [meridianRadius, GlobalSelfPlumbing.normalRadius]⟩)

theorem continuous_tubeNormal (n : ℕ) (c : Circle) : Continuous (tubeNormal n c) := by
  have h : Continuous fun z : sphere (0 : ℂ) 1 => meridianRadius • ((c : ℂ) * (z : ℂ)) := by
    fun_prop
  exact continuous_const.prodMk (h.subtype_mk _)

/-- The tube normal circle pushed for time `s` along the parent's actual SDR. -/
def descendedMeridian (T : LevelTree) (v : Vertex T 1) (c : Circle) (s : I) :
    C(sphere (0 : ℂ) 1, BlockUnion T) :=
  ⟨fun z => blockIn T 0 (parentOf T v)
      (FiniteKinkRetraction.homotopyFun (T.sign 0 (parentOf T v))
        (s, CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (parentOf T v))
          (fun _ => T.kinkCount 1 v) (kinkOf T v) (tubeNormal (T.kinkCount 1 v) c z))),
    (blockIn T 0 (parentOf T v)).continuous.comp
      ((FiniteKinkRetraction.continuous_homotopyFun _).comp (continuous_const.prodMk
        ((CoreFramedTubeBridge.explicitAttachMap _ _ _).continuous.comp
          (continuous_tubeNormal _ c))))⟩

/-- **L2 (frozen).** -/
def cylinderDescentTarget : Prop :=
  ∀ (T : LevelTree) (v : Vertex T 1), ∃ c : Circle,
    (∀ z, seamMeridian T v z = descendedMeridian T v c 0 z) ∧
    ∀ s : I, (s : ℝ) < 1 →
      ∃ H : C(I × sphere (0 : ℂ) 1, ThreeStageLowSpineComplement T),
        (∀ z, (H (0, z)).val = meridianPoint T v z) ∧
        (∀ z, (H (1, z)).val = descendedMeridian T v c s z)

end Poincare4D.ThreeStageMeridian

#print Poincare4D.ThreeStageMeridian.cylinderDescentTarget
