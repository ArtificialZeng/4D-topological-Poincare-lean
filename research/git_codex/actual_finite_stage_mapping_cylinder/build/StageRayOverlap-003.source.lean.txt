import StageRayPasting
import StageOffSeam

/-! Actual original block intersection classification reduces compatibility
precisely to adjacent parent-child rays, with no other overlaps left implicit. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteStageRays
open Set Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder ActualFiniteStageOffSeam
variable (T : LevelTree) (N : ℕ)

def AdjacentCompatible : Prop :=
  ∀ (d : ℕ) (hd : d+1 ≤ N) (w : Vertex T (d+1))
    (a : LocalBoundary T N d (T.children d w).1) (b : LocalBoundary T N (d+1) w),
    stageBlock T N d ((Nat.le_succ d).trans hd) (T.children d w).1 a.val =
      stageBlock T N (d+1) hd w b.val →
    ∀ t : I,
      stageBlock T N d ((Nat.le_succ d).trans hd) (T.children d w).1
        (localRay T N d (T.children d w).1 (a,t)) =
      stageBlock T N (d+1) hd w (localRay T N (d+1) w (b,t))

variable (h : AdjacentCompatible T N)

include h in
theorem ordered_ray_agree {d e : ℕ} (hd : d ≤ N) (he : e ≤ N) (hde : d ≤ e)
    (v : Vertex T d) (w : Vertex T e)
    (a : LocalBoundary T N d v) (b : LocalBoundary T N e w)
    (hab : stageBlock T N d hd v a.val = stageBlock T N e he w b.val) (t : I) :
    stageBlock T N d hd v (localRay T N d v (a,t)) =
      stageBlock T N e he w (localRay T N e w (b,t)) := by
  by_cases hsame : d = e
  · subst e
    have hv := same_level T N hab
    subst w
    have hp : a = b := Subtype.ext ((isClosedEmbedding_stageBlock T N d hd v).injective hab)
    subst b
    rfl
  · have hlt : d < e := lt_of_le_of_ne hde hsame
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hsucc | hfar
    · subst e
      have hv := adjacent_level T N hab
      subst v
      exact h d he w a b hab t
    · exact False.elim (far_levels T N (Nat.succ_le_of_lt hfar) a.val b.val hab)

include h in
/-- No extra intersection condition is smuggled into global pasting: same-level
pieces use actual embeddings; far levels are disjoint; only real adjacent seams remain. -/
theorem compatible_of_adjacent : RayCompatible T N := by
  rintro ⟨d,v⟩ ⟨e,w⟩ a b hab t
  have hab' : stageBlock T N d (Nat.le_of_lt_succ d.isLt) v a.val =
      stageBlock T N e (Nat.le_of_lt_succ e.isLt) w b.val := congrArg Subtype.val hab
  rcases le_total d.val e.val with hde | hed
  · exact ordered_ray_agree T N h (Nat.le_of_lt_succ d.isLt) (Nat.le_of_lt_succ e.isLt) hde v w a b hab' t
  · exact (ordered_ray_agree T N h (Nat.le_of_lt_succ e.isLt) (Nat.le_of_lt_succ d.isLt) hed w v b a hab'.symm t).symm

end Poincare4D.ActualFiniteStageRays
