import ActualAlphaSanity
import IdealTreePaths
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAlphaDesign
open Set
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex)
open Poincare4D.IdealAdapter
open Poincare4D.IdealDesign

/-- Split a tree path after a specified number of ports. -/
theorem vertexPath_split (T : LevelTree) (m : ℕ) : ∀ k (w : Vertex T (m+k)),
    ∃ (v : Vertex T m) (r : List Step), r.length = k ∧
      vertexPath T (m+k) w = vertexPath T m v ++ r
  | 0,w => ⟨w,[],rfl,(List.append_nil _).symm⟩
  | k+1,w => by
    obtain ⟨v,r,hr,he⟩ := vertexPath_split T m k (parent T (m+k) w)
    refine ⟨v,r ++ [vertexStep T (m+k) w],by simp [hr],?_⟩
    change vertexPath T ((m+k)+1) w = _
    rw [vertexPath_succ,he,List.append_assoc]

theorem vertices_nonempty (T : LevelTree) (hT : NoTerminalVertices T) : ∀ d, Nonempty (Vertex T d)
  | 0 => ⟨rootVertex T⟩
  | d+1 => by
    obtain ⟨v⟩ := vertices_nonempty T hT d
    exact ⟨(T.children d).symm ⟨v,⟨0,hT d v⟩⟩⟩

theorem code_isPathDesign {T : LevelTree} {S : CantorTreeCode}
    (hS : IsCantorTreeCode T S) : IsPathDesign (pathDesignOf S) where
  finite _ := finite_range _
  ext e b p hp := by
    have hl : blockDepth (e ++ [b]) = blockDepth e + 6 := by simp [blockDepth]; omega
    change p ∈ range (vertexPath (S.tree (e ++ [b])) (blockDepth (e ++ [b]))) at hp
    rw [hl] at hp
    obtain ⟨w,rfl⟩ := hp
    obtain ⟨v,r,hr,he⟩ := vertexPath_split (S.tree (e ++ [b])) (blockDepth e) 6 w
    refine ⟨vertexPath (S.tree (e ++ [b])) (blockDepth e) v,?_,r,?_,he⟩
    · change _ ∈ range (vertexPath (S.tree e) (blockDepth e))
      rw [← hS.2.1 e b (blockDepth e) le_rfl]
      exact mem_range_self v
    · intro hz; simp [hz] at hr
  anti e p hp q hq hpq := by
    obtain ⟨v,rfl⟩ := hp
    obtain ⟨w,rfl⟩ := hq
    exact vertexPath_diff (S.tree e) _ v w (fun h => hpq (h ▸ rfl))

theorem code_no_empty (S : CantorTreeCode) (e : List Bool) : ([] : List Step) ∉ pathDesignOf S e := by
  intro h
  have hl := pathDesignOf_length S e h
  simp only [List.length_nil,blockDepth] at hl
  omega

theorem code_paths_nonempty {T : LevelTree} {S : CantorTreeCode}
    (hS : IsCantorTreeCode T S) (e : List Bool) : (pathDesignOf S e).Nonempty := by
  obtain ⟨v⟩ := vertices_nonempty (S.tree e) (hS.1 e) (blockDepth e)
  exact ⟨_,v,rfl⟩

theorem treePathDesignOf_holds : treePathDesignOfTarget := by
  intro T hT
  refine ⟨⟨repeatedCode T,repeatedCode_valid hT⟩,?_⟩
  intro S hS
  have hP := code_isPathDesign hS
  refine ⟨hP,code_no_empty S,code_paths_nonempty hS,?_⟩
  intro ρ hρ
  obtain ⟨eps,κ,W,θ,hF,hsep⟩ := idealDiskSep_holds.2 (pathDesignOf S) hP ρ (fun e => (hρ e).1)
  exact ⟨eps,κ,W,θ,hF,hsep,hP,code_no_empty S,ρ,eps,κ,W,fun e => (hρ e).2,hF,hsep⟩

end Poincare4D.ActualAlphaDesign
