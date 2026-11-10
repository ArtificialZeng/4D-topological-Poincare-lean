import IdealTreeAdapterTarget
import IdealPathDesign

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealAdapter
open Set Function
open Poincare4D.IdealDesign
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex_unique)

variable (T : LevelTree)

def vertexStep (d : ℕ) (w : Vertex T (d + 1)) : Step :=
  ⟨T.kinkCount d (T.children d w).1, (T.children d w).2, T.sign d (T.children d w).1 (T.children d w).2⟩

theorem vertexPath_succ (d : ℕ) (w : Vertex T (d + 1)) :
    vertexPath T (d + 1) w = vertexPath T d (parent T d w) ++ [vertexStep T d w] := rfl

theorem vertexPath_length : ∀ (d : ℕ) (w : Vertex T d), (vertexPath T d w).length = d
  | 0, _ => rfl
  | d + 1, w => by simp [vertexPath_succ, vertexPath_length d]

theorem vertexPath_injective : ∀ d : ℕ, Injective (vertexPath T d)
  | 0 => fun v w _ => (rootVertex_unique T v).trans (rootVertex_unique T w).symm
  | d + 1 => by
    intro v w he
    have hpar : parent T d v = parent T d w := by
      apply vertexPath_injective d
      have ht := congrArg (List.take d) he
      simpa [vertexPath_succ, List.take_append, vertexPath_length] using ht
    have hst : vertexStep T d v = vertexStep T d w := by
      have ht := congrArg (List.drop d) he
      simpa [vertexPath_succ, List.drop_append, vertexPath_length] using ht
    apply (T.children d).injective
    apply Sigma.ext hpar
    have hk := congrArg (fun st : Step => st.k.val) hst
    exact (Fin.heq_ext_iff (congrArg (T.kinkCount d) hpar)).mpr hk

theorem vertexPath_diff : ∀ (d : ℕ) (v w : Vertex T d), v ≠ w →
    ∃ (q : List Step) (st st' : Step) (r r' : List Step),
      vertexPath T d v = q ++ st :: r ∧ vertexPath T d w = q ++ st' :: r' ∧
        st.n = st'.n ∧ (st.k : ℕ) ≠ (st'.k : ℕ)
  | 0, v, w, h => (h ((rootVertex_unique T v).trans (rootVertex_unique T w).symm)).elim
  | d + 1, v, w, h => by
    by_cases hp : parent T d v = parent T d w
    · refine ⟨vertexPath T d (parent T d v), vertexStep T d v, vertexStep T d w, [], [], rfl, ?_, ?_, ?_⟩
      · rw [vertexPath_succ, hp]
      · change T.kinkCount d (parent T d v) = T.kinkCount d (parent T d w)
        rw [hp]
      · intro hk
        apply h
        apply (T.children d).injective
        exact Sigma.ext hp ((Fin.heq_ext_iff (congrArg (T.kinkCount d) hp)).mpr hk)
    · obtain ⟨q, st, st', r, r', hv, hw, hn, hk⟩ := vertexPath_diff d _ _ hp
      refine ⟨q, st, st', r ++ [vertexStep T d v], r' ++ [vertexStep T d w], ?_, ?_, hn, hk⟩
      · rw [vertexPath_succ, hv, List.append_assoc, List.cons_append]
      · rw [vertexPath_succ, hw, List.append_assoc, List.cons_append]

theorem pathMap_append' (q r : List Step) : pathMap (q ++ r) = pathMap q ∘ pathMap r := by
  induction q with
  | nil => rfl
  | cons st q ih => simpa [pathMap, List.foldr, ih, Function.comp_def] using congrArg (fun f => stepMap st ∘ f) ih

theorem tree_path_rel : ∀ (e : ℕ) (w : Vertex T (0 + e)) (x : TorusAmbient),
    pathMap (vertexPath T (0 + e) w) x = relIdeal T 0 e w x
  | 0, _, _ => rfl
  | e + 1, w, x => by
    change pathMap (vertexPath T ((0 + e) + 1) w) x = _
    rw [vertexPath_succ, pathMap_append']
    change pathMap (vertexPath T (0 + e) (parent T (0 + e) w))
      (idealStep (fun _ => T.sign (0 + e) (parent T (0 + e) w) (T.children (0 + e) w).2)
        (T.children (0 + e) w).2 x) = _
    have hs : idealStep (fun _ => T.sign (0 + e) (parent T (0 + e) w) (T.children (0 + e) w).2)
        (T.children (0 + e) w).2 = idealStep (T.sign (0 + e) (parent T (0 + e) w)) (T.children (0 + e) w).2 := by
      unfold idealStep
      rfl
    rw [hs, tree_path_rel e]
    rfl

theorem tree_isPathDesign : IsPathDesign (treeDesign T) where
  finite _ := finite_range _
  ext e d p hp := by
    change p ∈ range (vertexPath T ((e ++ [d]).length + 1)) at hp
    have hp' : p ∈ range (vertexPath T (e.length + 1 + 1)) := by
      have hL : (e ++ [d]).length + 1 = e.length + 1 + 1 := by simp
      exact Eq.mp (congrArg (fun N : ℕ => p ∈ range (vertexPath T N)) hL) hp
    obtain ⟨w, rfl⟩ := hp'
    refine ⟨vertexPath T (e.length + 1) (parent T _ w), ⟨_, rfl⟩, [vertexStep T _ w], by simp, rfl⟩
  anti e p hp p' hp' hne := by
    obtain ⟨v, rfl⟩ := hp
    obtain ⟨w, rfl⟩ := hp'
    exact vertexPath_diff T _ v w (fun h => hne (h ▸ rfl))

/-- Exact frozen tree/path bridge, including the no-empty-path convention. -/
theorem treePathDesign_holds : treePathDesignTarget := by
  intro T
  refine ⟨vertexPath_length T, vertexPath_injective T, tree_path_rel T, tree_isPathDesign T, ?_⟩
  rintro e ⟨w, hw⟩
  have h := congrArg List.length hw
  rw [vertexPath_length] at h
  simp at h

end Poincare4D.IdealAdapter
