import TangentSweepAvoidance
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! An explicit second transverse field from three independent columns in
real four-space. All coefficients are actual determinants. No continuous
choice of fourth basis vectors is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CleanArcRealization
open Set Function
open scoped ContDiff

def fourBasis : Module.Basis (Fin 4) ℝ FourSpace :=
  (Complex.basisOneI.prod Complex.basisOneI).reindex
    (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)

def volumeCovector (u : Fin 3 → FourSpace) : FourSpace →ₗ[ℝ] ℝ :=
  fourBasis.det.toMultilinearMap.toLinearMap ![0,u 0,u 1,u 2] 0

theorem volumeCovector_apply (u : Fin 3 → FourSpace) (x : FourSpace) :
    volumeCovector u x = fourBasis.det ![x,u 0,u 1,u 2] := by
  change fourBasis.det (Function.update ![0,u 0,u 1,u 2] 0 x) = _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem volumeCovector_column (u : Fin 3 → FourSpace) (j : Fin 3) : volumeCovector u (u j) = 0 := by
  rw [volumeCovector_apply]
  fin_cases j
  · exact fourBasis.det.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  · exact fourBasis.det.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  · exact fourBasis.det.map_eq_zero_of_eq _ (i := 0) (j := 3) rfl (by decide)

theorem volumeCovector_ne_zero (u : Fin 3 → FourSpace) (hu : LinearIndependent ℝ u) :
    volumeCovector u ≠ 0 := by
  let P := Submodule.span ℝ (range u)
  have hd : Module.finrank ℝ P = 3 := by simpa [P] using finrank_span_eq_card hu
  have hP : P ≠ ⊤ := by
    intro he
    rw [he] at hd
    norm_num [Module.finrank_prod] at hd
  have hex : ∃ w : FourSpace, w ∉ P := by
    by_contra hn
    push Not at hn
    apply hP
    exact le_antisymm le_top (fun w _ => hn w)
  obtain ⟨w,hw⟩ := hex
  have h4 : LinearIndependent ℝ (![w,u 0,u 1,u 2] : Fin 4 → FourSpace) := by
    apply linearIndependent_finSucc.mpr
    have ht : Fin.tail (![w,u 0,u 1,u 2] : Fin 4 → FourSpace) = u := by
      funext i
      fin_cases i <;> rfl
    rw [ht]
    exact ⟨hu,hw⟩
  have hs := h4.span_eq_top_of_card_eq_finrank' (by norm_num [Module.finrank_prod])
  have hn : fourBasis.det ![w,u 0,u 1,u 2] ≠ 0 :=
    isUnit_iff_ne_zero.mp ((fourBasis.is_basis_iff_det).mp ⟨h4,hs⟩)
  intro he
  apply hn
  rw [← volumeCovector_apply,he]
  rfl

/-- Coordinate dual of the determinant covector; it is polynomial in all
three columns, despite the noncomputable existence proof of nonvanishing. -/
def volumeComplement (u : Fin 3 → FourSpace) : FourSpace :=
  ∑ i : Fin 4, (volumeCovector u (fourBasis i)) • fourBasis i

theorem volumeCovector_complement (u : Fin 3 → FourSpace) :
    volumeCovector u (volumeComplement u) = ∑ i : Fin 4, (volumeCovector u (fourBasis i))^2 := by
  simp only [volumeComplement,map_sum,map_smul,smul_eq_mul,pow_two]

theorem volumeCovector_complement_pos (u : Fin 3 → FourSpace) (hu : LinearIndependent ℝ u) :
    0 < volumeCovector u (volumeComplement u) := by
  rw [volumeCovector_complement]
  apply Finset.sum_pos' (fun i _ => sq_nonneg _)
  have hex : ∃ i : Fin 4, volumeCovector u (fourBasis i) ≠ 0 := by
    by_contra hn
    push Not at hn
    apply volumeCovector_ne_zero u hu
    apply fourBasis.ext
    intro i
    simp [hn i]
  obtain ⟨i,hi⟩ := hex
  exact ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero hi⟩

theorem volumeComplement_not_mem_span (u : Fin 3 → FourSpace) (hu : LinearIndependent ℝ u) :
    volumeComplement u ∉ Submodule.span ℝ (range u) := by
  intro h
  have hz : volumeCovector u (volumeComplement u) = 0 := by
    apply Submodule.span_induction (p := fun x _ => volumeCovector u x = 0) _ _ _ _ h
    · rintro x ⟨j,rfl⟩
      exact volumeCovector_column u j
    · simp
    · intro x y _ _ hx hy
      simp [hx,hy]
    · intro c x _ hx
      simp [hx]
  exact (ne_of_gt (volumeCovector_complement_pos u hu)) hz


private theorem contDiff_finite_product {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun t => ∏ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (1 : ℝ)))
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using
      (hf i (Finset.mem_insert_self _ _)).mul
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private theorem contDiff_matrix_determinant {M : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ (fun t => M t i j)) :
    ContDiff ℝ ∞ (fun t => (M t).det) := by
  simp only [Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  exact contDiff_const.mul (contDiff_finite_product Finset.univ
    (fun i t => M t (σ i) i) (fun i _ => hM (σ i) i))

theorem contDiff_volumeCovector_apply {u : ℝ → Fin 3 → FourSpace}
    (hu : ∀ i, ContDiff ℝ ∞ (fun t => u t i)) (x : FourSpace) :
    ContDiff ℝ ∞ (fun t => volumeCovector (u t) x) := by
  simp only [volumeCovector_apply,fourBasis.det_apply]
  apply contDiff_matrix_determinant
  intro i j
  change ContDiff ℝ ∞ (fun t => fourBasis.equivFunL (![x,u t 0,u t 1,u t 2] j) i)
  let L : FourSpace →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp fourBasis.equivFunL.toContinuousLinearMap
  change ContDiff ℝ ∞ (fun t => L (![x,u t 0,u t 1,u t 2] j))
  apply L.contDiff.comp
  fin_cases j
  · exact contDiff_const
  · exact hu 0
  · exact hu 1
  · exact hu 2

theorem contDiff_volumeComplement {u : ℝ → Fin 3 → FourSpace}
    (hu : ∀ i, ContDiff ℝ ∞ (fun t => u t i)) :
    ContDiff ℝ ∞ (fun t => volumeComplement (u t)) := by
  apply ContDiff.sum
  intro i _
  exact (contDiff_volumeCovector_apply hu (fourBasis i)).smul contDiff_const

def tangentColumns (A : Plane →L[ℝ] FourSpace) (v : FourSpace) : Fin 3 → FourSpace :=
  ![v,A 1,A Complex.I]

theorem tangentColumns_independent (A : Plane →L[ℝ] FourSpace) (hA : Function.Injective A)
    (v : FourSpace) (hv : v ∉ LinearMap.range A.toLinearMap) :
    LinearIndependent ℝ (tangentColumns A v) := by
  have hp : LinearIndependent ℝ (![A 1,A Complex.I] : Fin 2 → FourSpace) := by
    convert Complex.basisOneI.linearIndependent.map' A.toLinearMap (LinearMap.ker_eq_bot.mpr hA) using 1
    funext i
    fin_cases i <;> simp [Complex.basisOneI]
  have hs : Submodule.span ℝ (range (![A 1,A Complex.I] : Fin 2 → FourSpace)) ≤
      LinearMap.range A.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro z ⟨i,rfl⟩
    fin_cases i
    · exact ⟨1,rfl⟩
    · exact ⟨Complex.I,rfl⟩
  exact hp.finCons (fun h => hv (hs h))

/-- The second field is an actual determinant formula, jointly smooth in
the varying tangent plane and the first transverse vector. -/
theorem volume_normal_transverse (A : Plane →L[ℝ] FourSpace) (hA : Function.Injective A)
    (v : FourSpace) (hv : v ∉ LinearMap.range A.toLinearMap) :
    volumeComplement (tangentColumns A v) ∉
      Submodule.span ℝ (range (tangentColumns A v)) :=
  volumeComplement_not_mem_span _ (tangentColumns_independent A hA v hv)

end Poincare4D.CleanArcRealization
