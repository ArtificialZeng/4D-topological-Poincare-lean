import AdaptedWhitneyMoveTarget

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff
namespace Poincare4D.ActualAdaptedWhitneyMove
open ReferenceWhitneyIsotopy

theorem standard_A_iff (y : Standard) : y ∈ whitneyA 4 2 ↔ y 1 = 0 ∧ y 3 = 0 := by
  constructor
  · intro h
    exact ⟨by simpa [coordN] using h.1,by simpa [coordN] using h.2 3 (by omega)⟩
  · rintro ⟨h1,h3⟩
    refine ⟨by simpa [coordN] using h1,?_⟩
    intro j hj
    by_cases hj4 : j < 4
    · have he : j = 3 := by omega
      subst j
      simpa [coordN] using h3
    · simp [coordN,hj4]

theorem standard_B_iff (y : Standard) :
    y ∈ whitneyB 4 2 ↔ (y 0)^2 + (y 1)^2 = 1 ∧ y 2 = 0 := by
  constructor
  · intro h
    exact ⟨by simpa [coordN] using h.1,by simpa [coordN] using h.2 2 (by omega) (by omega)⟩
  · rintro ⟨hc,h2⟩
    refine ⟨by simpa [coordN] using hc,?_⟩
    intro j hj hj2
    have he : j = 2 := by omega
    subst j
    simpa [coordN] using h2

theorem standard_intersection :
    whitneyA 4 2 ∩ whitneyB 4 2 = {whitneyPt 4 (-1),whitneyPt 4 1} := by
  ext y
  rw [mem_inter_iff,standard_A_iff,standard_B_iff,mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨⟨h1,h3⟩,⟨hc,h2⟩⟩
    have hp : (y 0 - 1) * (y 0 + 1) = 0 := by rw [h1] at hc; nlinarith
    rcases mul_eq_zero.mp hp with hp | hp
    · right
      have h0 : y 0 = 1 := by linarith
      funext i
      fin_cases i <;> simp [whitneyPt,h0,h1,h2,h3]
    · left
      have h0 : y 0 = -1 := by linarith
      funext i
      fin_cases i <;> simp [whitneyPt,h0,h1,h2,h3]
  · rintro (rfl | rfl) <;> norm_num [whitneyPt]

theorem standard_points_distinct : whitneyPt 4 (-1) ≠ whitneyPt 4 1 := by
  intro h
  have he := congrFun h (0 : Fin 4)
  norm_num [whitneyPt] at he

theorem standard_points_in_domain {η : ℝ} (hη : 0 < η) :
    whitneyPt 4 (-1) ∈ whitneyDom 4 η ∧ whitneyPt 4 1 ∈ whitneyDom 4 η := by
  have hm : whitneyPt 4 (-1) ∈ whitneyA 4 2 ∩ whitneyB 4 2 := by
    rw [standard_intersection]
    exact mem_insert _ _
  have hp : whitneyPt 4 1 ∈ whitneyA 4 2 ∩ whitneyB 4 2 := by
    rw [standard_intersection]
    exact mem_insert_of_mem _ (mem_singleton _)
  exact ⟨CoreReembedding.WhitneyIsotopyDiffeomorph.intersection_in_domain hη hm.1 hm.2,
    CoreReembedding.WhitneyIsotopyDiffeomorph.intersection_in_domain hη hp.1 hp.2⟩

end Poincare4D.ActualAdaptedWhitneyMove
