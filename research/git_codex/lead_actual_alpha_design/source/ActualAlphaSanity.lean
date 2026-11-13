import ActualAlphaDesignQuotientTarget
import IdealTreePaths

/-! Small combinatorial, seam and carrier checks only; no frozen target proof. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAlphaDesign
open Set Topology Metric
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.IdealAdapter (vertexPath vertexPath_length)
open Poincare4D.IdealDesign (Step)
open Poincare4D.IdealHandleModel
open Poincare4D.BingShrinking.Whitehead (Ambient)

def repeatedCode (T : LevelTree) : CantorTreeCode := ⟨fun _ => T⟩

theorem repeatedCode_valid {T : LevelTree} (h : NoTerminalVertices T) :
    IsCantorTreeCode T (repeatedCode T) :=
  ⟨fun _ => h, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

def unaryTree (σ : ℕ → Bool) : LevelTree where
  width := fun _ => 1
  width_zero := rfl
  kinkCount := fun _ _ => 1
  sign := fun d _ _ => σ d
  children := fun _ =>
    { toFun := fun v => ⟨v,0⟩
      invFun := fun p => p.1
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨v,k⟩; have hk : k=0 := Fin.eq_zero k; cases hk; rfl }

def forkTree (s : Bool) : LevelTree := unaryTree (fun d => if d < 6 then false else s)
def forkCode : CantorTreeCode := ⟨fun e => forkTree (!(e.head?.getD true))⟩

theorem fork_prefix (s t : Bool) : PrefixMatches (forkTree s) (forkTree t) 6 := by
  intro d hd
  interval_cases d <;> rfl

theorem forkCode_valid : IsCantorTreeCode (forkTree false) forkCode := by
  refine ⟨?_,?_,?_⟩
  · intro e d v; exact Nat.zero_lt_succ 0
  · intro e b
    cases e with
    | nil => exact fork_prefix _ _
    | cons a e => intro d hd; rfl
  · intro n
    cases n with
    | zero => intro d hd; rfl
    | succ n => intro d hd; rfl

theorem forkCode_branch_variation : pathDesignOf forkCode [false] ≠ pathDesignOf forkCode [true] := by
  intro he
  have hm : vertexPath (forkTree true) 12 (0 : Fin 1) ∈ pathDesignOf forkCode [false] := ⟨(0 : Fin 1),rfl⟩
  rw [he] at hm
  obtain ⟨v,hv⟩ := hm
  have hv0 : v = (0 : Fin 1) := Fin.eq_zero v
  subst v
  have hs := congrArg (fun l : List Step => (l[6]?).map Step.s) hv
  change (some false : Option Bool) = some true at hs
  cases hs

theorem pathDesignOf_length (S : CantorTreeCode) (e : List Bool) {p : List Step}
    (hp : p ∈ pathDesignOf S e) : p.length = blockDepth e := by
  obtain ⟨v,rfl⟩ := hp
  exact vertexPath_length _ _ _

theorem unary_repeated_nonempty (e : List Bool) :
    (pathDesignOf (repeatedCode (unaryTree (fun _ => false))) e).Nonempty := ⟨_,(0 : Fin 1),rfl⟩

theorem designCarrier_closed (S : CantorTreeCode) : IsClosed (designCarrier S) := by
  apply IsOpen.isClosed_compl
  exact isOpen_interior.union (isOpen_iUnion fun e => isOpen_iUnion fun p => isOpen_iUnion fun _ => isOpen_interior)

theorem designChart_agrees (X : Annular) :
    designChart ⟨(X : Ambient),X.2.1.le,X.2.2⟩ = chart X := rfl

theorem designChart_inner_seam (X : DesignAnnular) (h0 : (X : Ambient).2.1 = 0)
    (hb : ‖(X : Ambient).2.2‖ ≤ 3) : designChart X ∈ typeIII := by
  refine ⟨hb,?_⟩
  change ‖(rawChart X).2‖ ≤ 1
  rw [norm_rawChart (by dsimp [radial]; linarith [X.2.1])]
  simp [radial,h0]

end Poincare4D.ActualAlphaDesign
