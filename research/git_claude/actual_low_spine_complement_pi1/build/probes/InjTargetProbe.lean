import CollarSurjectivity
import MeridianDisk
import Poincare4D.FinitePushOffFibers

/-! Frozen leaves of `CollarInjObligation`, the injectivity half of Freedman 1982 Lemma 4.1 for the actual
`T₃ − C₁₋₂ → T₃ − C₁`. They are frozen BEFORE any of their proofs.

The route is local disk pasting; no transversality or finite intersection count is used.

* **(A) `gridPushoffTarget`.** Take a homotopy in `B` between two paths of `B − C`.
  - Hypotheses: `C` is closed; every point of `C` has an open neighbourhood in which any two paths off `C` with
    common ends have homotopic images in `Z` (`LoopDead`); flat pieces form a neighbourhood basis at `C`.
  - Conclusion: the images in `Z` of the two paths are homotopic.
  - Mechanism: subdivide the homotopy square by a Lebesgue number. Push every grid edge off `C` inside the
    intersection of its adjacent cell sets. Each cell commutes in `Z`, either through the actual square (cells off
    `C`) or by `LoopDead`.
* **(B) `sourceMeridianNullTarget`.** At every non-centre point of a depth-1 source disk, every normal circle of the
  actual joint pushoff is null-homotopic in `T₃ − C₁₋₂`. The proof slides the circle to the CP2 meridian
  (`lemma41_meridian_filling`, claude `160623043`).
* **(E) `collarFreeGoodBasisTarget`.** Inside every neighbourhood, every collar-free spine point has a flat piece
  that is `LoopDead` for the literal inclusion into `T₃ − C₁₋₂`.

`collarInjTarget` is exactly the remaining obligation of milestone 2, at every tree without terminal vertices. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualLowSpinePi1Proof
open Set Topology Function Metric
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian
open GlobalSelfPlumbing (Plane Ambient normalRadius)

/-- Local loop death: any two paths off `C` inside `V` with the same ends have homotopic images in `Z`. -/
def LoopDead {B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z] (C : Set B) (j : C(↥Cᶜ, Z))
    (V : Set B) : Prop :=
  ∀ {x y : ↥Cᶜ} (α β : Path x y), (∀ t, (α t : B) ∈ V) → (∀ t, (β t : B) ∈ V) →
    (α.map j.continuous).Homotopic (β.map j.continuous)

/-- **Leaf A (generic grid pasting).** -/
def gridPushoffTarget : Prop :=
  ∀ (B Z : Type) [TopologicalSpace B] [TopologicalSpace Z] (C : Set B) (j : C(↥Cᶜ, Z)), IsClosed C →
    (∀ x ∈ C, ∃ V : Set B, IsOpen V ∧ x ∈ V ∧ LoopDead C j V) →
    (∀ x ∈ C, ∀ U : Set B, IsOpen U → x ∈ U →
      ∃ F : FlatPiece C Ambient, x ∈ range F.Φ ∧ range F.Φ ⊆ U) →
    ∀ {x y : ↥Cᶜ} (α β : Path x y),
      (α.map continuous_subtype_val).Homotopic (β.map continuous_subtype_val) →
        (α.map j.continuous).Homotopic (β.map j.continuous)

/-- The normal circle of radius `r`, as points of the actual normal disk. -/
def normalCirclePoint (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ normalRadius) (u : sphere (0 : ℂ) 1) :
    GlobalPlumbingPushOff.NormalDisk :=
  ⟨r • (u : ℂ), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr0, mem_sphere_zero_iff_norm.mp u.2, mul_one]
    exact hr⟩

/-- **Leaf B (meridian nullity at every non-centre source point).** -/
def sourceMeridianNullTarget : Prop :=
  ∀ (T : LevelTree), CoreCassonTarget.NoTerminalVertices T → ∀ (v : Vertex T 1)
    (x : FiniteKinkCore.SourceDisk (T.kinkCount 1 v)), (∀ a, x ≠ FiniteKinkCore.sourceCenter a) →
    ∀ (r : ℝ) (hr0 : 0 < r) (hr : r ≤ normalRadius),
      ∃ m : C(sphere (0 : ℂ) 1, ThreeStageLowSpineComplement T),
        (∀ u, (m u).val =
          blockIn T 1 v (FiniteNormalPushOff.jointPush (T.sign 1 v) (x, normalCirclePoint r hr0.le hr u))) ∧
        m.Nullhomotopic

/-- The literal inclusion of the collar-free part minus the spine into `T₃ − C₁₋₂` (identity on quotient points). -/
def collarFreeInclusion (T : LevelTree) : C(↥(collarFreeSpine T)ᶜ, ThreeStageLowSpineComplement T) :=
  ⟨fun x => ⟨x.val.val.val, x.val.val.2.1, x.2⟩,
    ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _⟩

/-- **Leaf E (good neighbourhood basis at the collar-free spine).** -/
def collarFreeGoodBasisTarget : Prop :=
  ∀ (T : LevelTree), CoreCassonTarget.NoTerminalVertices T → ∀ x ∈ collarFreeSpine T,
    ∀ U : Set (CollarFree T), IsOpen U → x ∈ U →
      ∃ F : FlatPiece (collarFreeSpine T) Ambient, x ∈ range F.Φ ∧ range F.Φ ⊆ U ∧
        LoopDead (collarFreeSpine T) (collarFreeInclusion T) (range F.Φ)

/-- **The remaining milestone-2 obligation**, at every tree without terminal vertices. -/
def collarInjTarget : Prop :=
  ∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T → CollarInjObligation T

end Poincare4D.ActualLowSpinePi1Proof

#print axioms Poincare4D.ActualLowSpinePi1Proof.gridPushoffTarget
#print axioms Poincare4D.ActualLowSpinePi1Proof.sourceMeridianNullTarget
#print axioms Poincare4D.ActualLowSpinePi1Proof.collarFreeGoodBasisTarget
#print axioms Poincare4D.ActualLowSpinePi1Proof.collarInjTarget
