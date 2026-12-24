import Submission.P4D.Port436
import Submission.P4D.CubeSimplex
import Submission.P4D.PoincareLib.Topology.Homotopy.Simplex.Singular.SimplexHornFilling

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual standard faces of the existing simplex horn, including the empty
zero-vertex simplex needed for the lowest-dimensional double-face condition. -/
noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped BigOperators ContinuousMap
open Convexity.StdSimplex
open LashofSimplexHornPair

namespace LashofHornFaceCoordinates

abbrev VertexSimplex (n : ℕ) := coordinateSet ℝ (Fin n)
abbrev Face (m : ℕ) := VertexSimplex (m+1)
abbrev DoubleFace (m : ℕ) := VertexSimplex m

/-- The ordinary order-preserving simplicial coface. -/
def coface {n : ℕ} (j : Fin (n+1)) (z : VertexSimplex n) : VertexSimplex (n+1) :=
  coordinateMap j.succAbove z

private theorem no_zero_vertex_simplex (z : VertexSimplex 0) : False := by
  have h := z.property.2
  simp at h

@[simp] theorem coface_zero {n : ℕ} (j : Fin (n+1)) (z : VertexSimplex n) :
    (coface j z).val j = 0 := by
  cases n with
  | zero => exact (no_zero_vertex_simplex z).elim
  | succ n => exact Poincare.Topology.stdSimplex_face_zero n j z

@[simp] theorem coface_other {n : ℕ} (j : Fin (n+1)) (z : VertexSimplex n)
    (k : Fin n) : (coface j z).val (j.succAbove k) = z.val k := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ n => exact Poincare.Topology.stdSimplex_face_succAbove n j z k

theorem coface_injective {n : ℕ} (j : Fin (n+1)) : Injective (coface j) := by
  intro z w h
  apply Subtype.ext
  funext k
  exact (coface_other j z k).symm.trans
    ((congrArg (fun y => y.val (j.succAbove k)) h).trans (coface_other j w k))

/-- Zero-coordinate deletion, with the empty-simplex case retained. -/
theorem coface_range_iff {n : ℕ} (j : Fin (n+1)) (y : VertexSimplex (n+1)) :
    (∃ z : VertexSimplex n, coface j z = y) ↔ y.val j = 0 := by
  constructor
  · rintro ⟨z,rfl⟩
    exact coface_zero j z
  · intro hy
    have hs : ∑ k : Fin n, y.val (j.succAbove k) = 1 := by
      have h := y.property.2
      rw [Fin.sum_univ_succAbove (fun k => y.val k) j,hy,zero_add] at h
      exact h
    let z : VertexSimplex n :=
      ⟨fun k => y.val (j.succAbove k),⟨fun k => y.property.1 _,hs⟩⟩
    refine ⟨z,Subtype.ext (funext fun k => ?_)⟩
    by_cases hk : k = j
    · subst k
      exact (coface_zero j z).trans hy.symm
    · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hk
      exact coface_other j z l

/-- The two standard successive face insertions omit exactly the same ordered
pair of vertices. This is a coordinate equality, not a chosen overlap witness. -/
theorem coface_double {m : ℕ} (a : Fin (m+2)) (b : Fin (m+1))
    (u : DoubleFace m) :
    coface a (coface b u) =
      coface (a.succAbove b) (coface (b.predAbove a) u) := by
  change coordinateMap a.succAbove (coordinateMap b.succAbove u) =
    coordinateMap (a.succAbove b).succAbove
      (coordinateMap (b.predAbove a).succAbove u)
  rw [coordinateMap_comp_apply,coordinateMap_comp_apply]
  congr 1
  funext k
  exact (Fin.succAbove_succAbove_succAbove_predAbove a b k).symm

/-- A whole standard face, regarded as actual points of the existing horn. -/
def faceInHorn {m : ℕ} {i : Fin (m+2)} (j : Fin (m+2)) (hj : j ≠ i) :
    C(Face m,horn m i) :=
  ⟨fun z => ⟨coface j z,⟨j,hj,coface_zero j z⟩⟩,
    (continuous_coordinateMap j.succAbove).subtype_mk _⟩

/-- The actual closed j-th face inside the horn, not a replacement parameter. -/
def faceCarrier (m : ℕ) (i j : Fin (m+2)) : Set (horn m i) :=
  {z | z.val.val j = 0}

theorem isClosed_faceCarrier (m : ℕ) (i j : Fin (m+2)) :
    IsClosed (faceCarrier m i j) :=
  isClosed_eq ((continuous_apply j).comp continuous_subtype_val.subtype_val) continuous_const

theorem faceCarrier_cover (m : ℕ) (i : Fin (m+2)) (z : horn m i) :
    ∃ j : {j : Fin (m+2) // j ≠ i}, z ∈ faceCarrier m i j.val := by
  obtain ⟨j,hj,hz⟩ := z.property
  exact ⟨⟨j,hj⟩,hz⟩

/-- Standard face parameters and the actual face subtype are homeomorphic.
The inverse is literal deletion of the zero barycentric coordinate. -/
def faceHomeomorph (m : ℕ) (i j : Fin (m+2)) (hj : j ≠ i) :
    Face m ≃ₜ faceCarrier m i j where
  toFun z := ⟨faceInHorn j hj z,coface_zero j z⟩
  invFun z := ⟨fun k => z.val.val.val (j.succAbove k), by
    constructor
    · intro k
      exact z.val.val.property.1 _
    · have h := z.val.val.property.2
      rw [Fin.sum_univ_succAbove (fun k => z.val.val.val k) j,z.property,zero_add] at h
      exact h⟩
  left_inv z := Subtype.ext (funext (coface_other j z))
  right_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext k
    by_cases hk : k = j
    · subst k
      exact (coface_zero _ _).trans z.property.symm
    · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hk
      exact coface_other _ _ l
  continuous_toFun := (faceInHorn j hj).continuous.subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    have h1 : Continuous (fun z : faceCarrier m i j => z.val) := continuous_subtype_val
    have h2 : Continuous (fun z : faceCarrier m i j => z.val.val) :=
      continuous_subtype_val.comp h1
    have h3 : Continuous (fun z : faceCarrier m i j => z.val.val.val) :=
      continuous_subtype_val.comp h2
    exact (continuous_apply (j.succAbove k)).comp h3

@[simp] theorem faceHomeomorph_val (m : ℕ) (i j : Fin (m+2)) (hj : j ≠ i)
    (z : Face m) : (faceHomeomorph m i j hj z).val = faceInHorn j hj z := rfl

end LashofHornFaceCoordinates
