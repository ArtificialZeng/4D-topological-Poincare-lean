import ThreeStageMeridian
import CandidateTargets

/-!
# CL-ACTUAL-THREE-STAGE-MERIDIAN, CP2 frozen targets

**The CP2 target** (`lemma41_meridian_filling_target`) is the dispatch statement, verbatim. It is
stated with the actual CP1 names: the second-core meridian bounds a disk in `T₃ − C₁₋₂`
(Freedman 1982, Lemma 4.1 final clause, p. 388; consumed in Theorem 4.4, p. 391).

**The first leaf** (`seamSlideTarget`) is the first step of the printed mechanism. Freedman's proof
of Theorem 4.2 (p. 388) reads `a₂ = [a₁, γ⁻¹ a₁ γ]`: the linking circle to `C₂` is first pushed to the
attaching region. Concretely, the second-core meridian is freely homotopic INSIDE `T₃ − C₁₋₂` to the
seam meridian. The seam meridian is the normal circle, in the child's incoming corrected torus, at
the child-circle point `seamPoint = outerRadius · i`. Through the corrected seam it is literally a full
normal circle of the parent's explicit generator tube at the cylinder top. This is the meridian of
the attachment cylinder's top.

Remaining leaves, recorded and NOT asserted:
- slide down the cylinder to its foot;
- the three-page relation at the foot;
- the nullity of the zero-framed pushoff `γ`, which needs the third stage;
- assembly into the disk.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ThreeStageMeridian

open Set Metric Topology unitInterval
open GlobalSelfPlumbing (Plane normalRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)

/-- **CP2 frozen target** (dispatch statement, with the actual CP1 names). -/
def lemma41_meridian_filling_target : Prop :=
  ∀ (T : FiniteBranchingPlumbingTower.LevelTree),
    CoreCassonTarget.NoTerminalVertices T →
    ∀ v : FiniteBranchingPlumbingTower.Vertex T 1,
      ∃ F : C(Metric.closedBall (0 : ℂ) 1, ThreeStageLowSpineComplement T),
        ∀ z : Metric.sphere (0 : ℂ) 1,
          F ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ =
            secondCoreMeridian T v z

/-- The child-circle point `outerRadius · i` where the meridian reaches the seam. -/
def seamPoint (n : ℕ) : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n) :=
  ⟨(FiniteKinkPorts.outerRadius n : ℂ) * Complex.I, by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (FiniteKinkPorts.outerRadius_pos n).le]⟩

/-- The seam meridian: the normal circle of radius `meridianRadius` in the child's incoming torus
at `seamPoint`. -/
def seamMeridian (T : LevelTree) (v : Vertex T 1) : C(sphere (0 : ℂ) 1, BlockUnion T) :=
  ⟨fun z => blockIn T 1 v (FiniteKinkPlumbing.outerMark (T.sign 1 v)
      (seamPoint (T.kinkCount 1 v), (meridianOutside (T.kinkCount 1 v) z).2)),
    (blockIn T 1 v).continuous.comp
      ((FiniteKinkPlumbing.isClosedEmbedding_outerMark _).continuous.comp
        (continuous_const.prodMk (continuous_snd.comp (continuous_meridianOutside _))))⟩

/-- **First leaf (frozen).**
- In `T₃ − C₁₋₂`, the second-core meridian is freely homotopic to the seam meridian.
- The seam meridian is literally a full normal circle (some unit phase `c`) of the parent's explicit
  generator tube at the attachment-cylinder top. -/
def seamSlideTarget : Prop :=
  ∀ (T : LevelTree) (v : Vertex T 1),
    (∃ H : C(I × sphere (0 : ℂ) 1, ThreeStageLowSpineComplement T),
      (∀ z, (H (0, z)).val = meridianPoint T v z) ∧ (∀ z, (H (1, z)).val = seamMeridian T v z)) ∧
    ∃ c : Circle, ∀ z : sphere (0 : ℂ) 1,
      seamMeridian T v z =
        blockIn T 0 (parentOf T v)
          (CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (parentOf T v))
            (fun _ => T.kinkCount 1 v) (kinkOf T v)
            (seamPoint (T.kinkCount 1 v), ⟨meridianRadius • ((c : ℂ) * (z : ℂ)), by
              rw [mem_closedBall_zero_iff, norm_smul, norm_mul, Circle.norm_coe, one_mul,
                mem_sphere_zero_iff_norm.mp z.2,
                Real.norm_of_nonneg (by norm_num [meridianRadius, GlobalSelfPlumbing.normalRadius])]
              norm_num [meridianRadius, GlobalSelfPlumbing.normalRadius]⟩))

end Poincare4D.ThreeStageMeridian

#print Poincare4D.ThreeStageMeridian.lemma41_meridian_filling_target
#print Poincare4D.ThreeStageMeridian.seamSlideTarget
