import ActualAlphaSanity
import Lean
set_option autoImplicit false
noncomputable section
open Set Topology
open Poincare4D Poincare4D.ActualAlphaDesign Poincare4D.IdealDesign
open Poincare4D.IdealHandleModel
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree)
namespace IndependentAlphaReview
example : IsCantorTreeCode (forkTree false) forkCode := forkCode_valid
example : pathDesignOf forkCode [false] ≠ pathDesignOf forkCode [true] := forkCode_branch_variation
example (e : List Bool) : (pathDesignOf (repeatedCode (unaryTree (fun _ => false))) e).Nonempty :=
  unary_repeated_nonempty e
example (T : LevelTree) (h : NoTerminalVertices T) : IsCantorTreeCode T (repeatedCode T) :=
  repeatedCode_valid h
example (S : CantorTreeCode) (theta : List Bool → List Step → ℝ × ℝ → ℝ)
    (h : AdmissibleDesign (pathDesignOf S) theta) : IsPathDesign (pathDesignOf S) := h.1

-- An alpha quotient is forced to be injective on the protected collar.
-- This is a necessary condition, using only the already proved ideal supplier.
theorem protected_injective (S : CantorTreeCode) (theta : List Bool → List Step → ℝ × ℝ → ℝ)
    (h : AdmissibleDesign (pathDesignOf S) theta)
    {Y : Type} [MetricSpace Y] (q : Handle → Y) (hq : IsAlphaQuotient S theta q)
    (x y : Handle) (hx : x ∈ protectedCollar) (hy : y ∈ protectedCollar)
    (he : q x = q y) : x = y := by
  obtain ⟨a,ha⟩ := (idealTheorem81_holds (pathDesignOf S) theta h).2.1
  apply a.injective
  rw [ha x hx,ha y hy]
  exact Quot.eqvGen_sound ((hq.2 x y).mp he)

-- Any descended design map must respect the source quotient relation.
example (S : CantorTreeCode) {Y : Type} (f : DesignSpace S → Y)
    (a b : designCarrier S) (h : designWhGen S a b) :
    f (designProjection S a) = f (designProjection S b) := congrArg f (Quot.sound h)
#check idealTheorem81_holds
#check Poincare4D.IdealWholeModel.MajorantNearHomeomorphismRel
#print axioms protected_injective
end IndependentAlphaReview
