import Submission.P4D.Port436
import Submission.P4D.DifferentialGeometry.Topology.Simplex.Coordinates
import Submission.P4D.CubicalIncomingFaces
import Mathlib.Topology.Order.Lattice
import Mathlib.Algebra.Order.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology Function LashofHandleContract
open scoped BigOperators

namespace LashofSimplexHornPair

abbrev Simplex (m : ℕ) := Convexity.StdSimplex.coordinateSet ℝ (Fin (m+2))

def lowerFacetUnion (m : ℕ) : Set (Cube (m+1)) := {x | ∃ k, x k = 0}
def horn (m : ℕ) (i : Fin (m+2)) : Set (Simplex m) :=
  {z | ∃ j, j ≠ i ∧ z.val j = 0}

private def coordMax {m : ℕ} (v : Fin (m+1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty v

private theorem le_coordMax {m : ℕ} (v : Fin (m+1) → ℝ) (k) : v k ≤ coordMax v :=
  Finset.le_sup' v (Finset.mem_univ k)

private theorem coordMax_le {m : ℕ} (v : Fin (m+1) → ℝ) (b : ℝ)
    (h : ∀ k, v k ≤ b) : coordMax v ≤ b :=
  Finset.sup'_le Finset.univ_nonempty v (fun k _ => h k)

private theorem coordMax_div {m : ℕ} (v : Fin (m+1) → ℝ) (q : ℝ) (hq : 0 ≤ q) :
    coordMax (fun k => v k / q) = coordMax v / q :=
  (Finset.sup'_div₀ hq v Finset.univ Finset.univ_nonempty).symm

private theorem continuous_coordMax {m : ℕ} : Continuous (coordMax (m:=m)) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty (fun k _ => continuous_apply k)

private def cubeMax {m : ℕ} (x : Cube (m+1)) : ℝ := coordMax (fun k => (x k : ℝ))
private def cubeSum {m : ℕ} (x : Cube (m+1)) : ℝ := ∑ k, (x k : ℝ)
private def cubeDenom {m : ℕ} (x : Cube (m+1)) : ℝ := cubeSum x + 1 - cubeMax x

private theorem cubeMax_le_one {m : ℕ} (x : Cube (m+1)) : cubeMax x ≤ 1 :=
  coordMax_le _ _ (fun k => (x k).property.2)

private theorem cubeMax_le_sum {m : ℕ} (x : Cube (m+1)) : cubeMax x ≤ cubeSum x := by
  apply coordMax_le
  intro k
  exact Finset.single_le_sum (fun j _ => (x j).property.1) (Finset.mem_univ k)

private theorem cubeDenom_pos {m : ℕ} (x : Cube (m+1)) : 0 < cubeDenom x := by
  have h := cubeMax_le_sum x
  dsimp [cubeDenom]
  linarith

private theorem continuous_cubeMax {m : ℕ} : Continuous (cubeMax (m:=m)) :=
  continuous_coordMax.comp (continuous_pi fun k => continuous_subtype_val.comp (continuous_apply k))
private theorem continuous_cubeSum {m : ℕ} : Continuous (cubeSum (m:=m)) :=
  continuous_finsetSum _ (fun k _ => continuous_subtype_val.comp (continuous_apply k))
private theorem continuous_cubeDenom {m : ℕ} : Continuous (cubeDenom (m:=m)) :=
  (continuous_cubeSum.add continuous_const).sub continuous_cubeMax

private def cubeCoordinates {m : ℕ} (i : Fin (m+2)) (x : Cube (m+1)) : Fin (m+2) → ℝ :=
  Fin.insertNth i ((1-cubeMax x)/cubeDenom x) (fun k => (x k : ℝ)/cubeDenom x)

/-- The actual explicit cube-to-barycentric-coordinate map. -/
def cubeToSimplex {m : ℕ} (i : Fin (m+2)) (x : Cube (m+1)) : Simplex m :=
  ⟨cubeCoordinates i x, by
    constructor
    · intro j
      refine Fin.succAboveCases i ?_ ?_ j
      · simp only [cubeCoordinates,Fin.insertNth_apply_same]
        exact div_nonneg (sub_nonneg.mpr (cubeMax_le_one x)) (cubeDenom_pos x).le
      · intro k
        simp only [cubeCoordinates,Fin.insertNth_apply_succAbove]
        exact div_nonneg (x k).property.1 (cubeDenom_pos x).le
    · rw [Fin.sum_univ_succAbove _ i]
      simp only [cubeCoordinates,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
      rw [← Finset.sum_div]
      change (1-cubeMax x)/cubeDenom x + cubeSum x/cubeDenom x = 1
      have hd := (cubeDenom_pos x).ne'
      dsimp [cubeDenom] at *
      field_simp
      ring⟩

@[simp] theorem cubeToSimplex_pivot {m : ℕ} (i : Fin (m+2)) (x : Cube (m+1)) :
    (cubeToSimplex i x).val i = (1-cubeMax x)/cubeDenom x :=
  by simp only [cubeToSimplex,cubeCoordinates,Fin.insertNth_apply_same]
@[simp] theorem cubeToSimplex_other {m : ℕ} (i : Fin (m+2)) (x : Cube (m+1)) (k) :
    (cubeToSimplex i x).val (i.succAbove k) = (x k : ℝ)/cubeDenom x :=
  by simp only [cubeToSimplex,cubeCoordinates,Fin.insertNth_apply_succAbove]

private def simplexMax {m : ℕ} (i : Fin (m+2)) (z : Simplex m) : ℝ :=
  coordMax (fun k => z.val (i.succAbove k))
private def simplexDenom {m : ℕ} (i : Fin (m+2)) (z : Simplex m) : ℝ :=
  z.val i + simplexMax i z

private theorem simplexDenom_pos {m : ℕ} (i : Fin (m+2)) (z : Simplex m) :
    0 < simplexDenom i z := by
  have h0 := z.property.1 i
  have hm0 : 0 ≤ simplexMax i z :=
    (z.property.1 (i.succAbove 0)).trans (le_coordMax (fun k => z.val (i.succAbove k)) 0)
  by_contra h
  have he : z.val i = 0 := by dsimp [simplexDenom] at h; linarith
  have hm : simplexMax i z ≤ 0 := by dsimp [simplexDenom] at h; linarith
  have hother (k : Fin (m+1)) : z.val (i.succAbove k) = 0 :=
    le_antisymm ((le_coordMax _ k).trans hm) (z.property.1 _)
  have hs := z.property.2
  rw [Fin.sum_univ_succAbove _ i,he] at hs
  simp only [hother,Finset.sum_const_zero,add_zero] at hs
  norm_num at hs

/-- The inverse uses all other barycentric coordinates and their actual maximum. -/
def simplexToCube {m : ℕ} (i : Fin (m+2)) (z : Simplex m) : Cube (m+1) := fun k =>
  ⟨z.val (i.succAbove k)/simplexDenom i z,
    div_nonneg (z.property.1 _) (simplexDenom_pos i z).le,
    (div_le_one (simplexDenom_pos i z)).mpr (by
      have h : z.val (i.succAbove k) ≤ simplexMax i z :=
        le_coordMax (fun k => z.val (i.succAbove k)) k
      have hi := z.property.1 i
      change z.val (i.succAbove k) ≤ z.val i + simplexMax i z
      linarith)⟩

private theorem simplexDenom_cube {m : ℕ} (i : Fin (m+2)) (x : Cube (m+1)) :
    simplexDenom i (cubeToSimplex i x) = 1/cubeDenom x := by
  have hm : simplexMax i (cubeToSimplex i x) = cubeMax x/cubeDenom x := by
    simp only [simplexMax,cubeToSimplex_other]
    exact coordMax_div _ _ (cubeDenom_pos x).le
  rw [simplexDenom,cubeToSimplex_pivot,hm]
  ring

theorem simplexToCube_cubeToSimplex {m : ℕ} (i : Fin (m+2)) (x : Cube (m+1)) :
    simplexToCube i (cubeToSimplex i x) = x := by
  funext k
  apply Subtype.ext
  change (cubeToSimplex i x).val (i.succAbove k)/simplexDenom i (cubeToSimplex i x) = (x k : ℝ)
  rw [cubeToSimplex_other,simplexDenom_cube]
  have hd := (cubeDenom_pos x).ne'
  field_simp

private theorem cubeDenom_simplex {m : ℕ} (i : Fin (m+2)) (z : Simplex m) :
    cubeDenom (simplexToCube i z) = 1/simplexDenom i z := by
  have hm : cubeMax (simplexToCube i z) = simplexMax i z/simplexDenom i z :=
    coordMax_div _ _ (simplexDenom_pos i z).le
  have hs : cubeSum (simplexToCube i z) =
      (∑ k : Fin (m+1), z.val (i.succAbove k))/simplexDenom i z :=
    (Finset.sum_div _ _ _).symm
  rw [cubeDenom,hm,hs]
  have hsum := z.property.2
  rw [Fin.sum_univ_succAbove _ i] at hsum
  have hd := (simplexDenom_pos i z).ne'
  dsimp [simplexDenom] at *
  field_simp
  linarith

theorem cubeToSimplex_simplexToCube {m : ℕ} (i : Fin (m+2)) (z : Simplex m) :
    cubeToSimplex i (simplexToCube i z) = z := by
  apply Subtype.ext
  funext j
  refine Fin.succAboveCases i ?_ ?_ j
  · rw [cubeToSimplex_pivot,cubeDenom_simplex]
    have hm : cubeMax (simplexToCube i z) = simplexMax i z/simplexDenom i z :=
      coordMax_div _ _ (simplexDenom_pos i z).le
    rw [hm]
    have hd := (simplexDenom_pos i z).ne'
    dsimp [simplexDenom] at *
    field_simp
    ring
  · intro k
    rw [cubeToSimplex_other,cubeDenom_simplex]
    change (z.val (i.succAbove k)/simplexDenom i z)/(1/simplexDenom i z) = z.val (i.succAbove k)
    have hd := (simplexDenom_pos i z).ne'
    field_simp

private theorem continuous_simplexMax {m : ℕ} (i : Fin (m+2)) :
    Continuous (simplexMax i) :=
  continuous_coordMax.comp (continuous_pi fun k =>
    (continuous_apply (i.succAbove k)).comp continuous_subtype_val)
private theorem continuous_simplexDenom {m : ℕ} (i : Fin (m+2)) :
    Continuous (simplexDenom i) :=
  ((continuous_apply i).comp continuous_subtype_val).add (continuous_simplexMax i)

theorem continuous_cubeToSimplex {m : ℕ} (i : Fin (m+2)) : Continuous (cubeToSimplex i) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  refine Fin.succAboveCases i ?_ ?_ j
  · simp only [cubeCoordinates,Fin.insertNth_apply_same]
    exact (continuous_const.sub (continuous_cubeMax (m:=m))).div
      (continuous_cubeDenom (m:=m)) (fun x => (cubeDenom_pos x).ne')
  · intro k
    simp only [cubeCoordinates,Fin.insertNth_apply_succAbove]
    exact (continuous_subtype_val.comp (continuous_apply k)).div
      (continuous_cubeDenom (m:=m)) (fun x => (cubeDenom_pos x).ne')

theorem continuous_simplexToCube {m : ℕ} (i : Fin (m+2)) : Continuous (simplexToCube i) := by
  apply continuous_pi
  intro k
  apply Continuous.subtype_mk
  exact ((continuous_apply (i.succAbove k)).comp continuous_subtype_val).div
    (continuous_simplexDenom i) (fun z => (simplexDenom_pos i z).ne')

/-- Actual cube/simplex homeomorphism in every dimension, including m=0. -/
def cubeSimplexHomeomorph (m : ℕ) (i : Fin (m+2)) : Cube (m+1) ≃ₜ Simplex m where
  toFun := cubeToSimplex i
  invFun := simplexToCube i
  left_inv := simplexToCube_cubeToSimplex i
  right_inv := cubeToSimplex_simplexToCube i
  continuous_toFun := continuous_cubeToSimplex i
  continuous_invFun := continuous_simplexToCube i

/-- The ENTIRE union of coordinate-lower cube facets is exactly the actual horn. -/
theorem cubeToSimplex_mem_horn_iff {m : ℕ} (i : Fin (m+2)) (x : Cube (m+1)) :
    cubeToSimplex i x ∈ horn m i ↔ x ∈ lowerFacetUnion m := by
  constructor
  · rintro ⟨j,hji,hj⟩
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hji
    rw [cubeToSimplex_other] at hj
    have hz : (x k : ℝ) = 0 := (div_eq_zero_iff.mp hj).resolve_right (cubeDenom_pos x).ne'
    exact ⟨k,Subtype.ext hz⟩
  · rintro ⟨k,hk⟩
    refine ⟨i.succAbove k,Fin.succAbove_ne _ _,?_⟩
    rw [cubeToSimplex_other,hk]
    simp

theorem cubeSimplexHomeomorph_image_lower (m : ℕ) (i : Fin (m+2)) :
    cubeSimplexHomeomorph m i '' lowerFacetUnion m = horn m i := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (cubeToSimplex_mem_horn_iff i x).mpr hx
  · intro hz
    refine ⟨(cubeSimplexHomeomorph m i).symm z,?_,(cubeSimplexHomeomorph m i).apply_symm_apply z⟩
    apply (cubeToSimplex_mem_horn_iff i _).mp
    change cubeSimplexHomeomorph m i ((cubeSimplexHomeomorph m i).symm z) ∈ horn m i
    rw [Homeomorph.apply_symm_apply]
    exact hz

end LashofSimplexHornPair
