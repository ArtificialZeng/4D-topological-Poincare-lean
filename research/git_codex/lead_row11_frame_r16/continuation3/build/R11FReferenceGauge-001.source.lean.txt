import R11FReferenceGerm

noncomputable section

namespace Poincare4D.R11F

open Set Topology TopologicalSpace
open ReferenceWhitneyIsotopy

private def flipNormal (x : Standard) : Standard :=
  fun i => if i.val = 2 then -x i else x i

private theorem flipNormal_involutive (x : Standard) : flipNormal (flipNormal x) = x := by
  funext i
  by_cases h : i.val = 2 <;> simp [flipNormal,h]

private theorem flipNormal_continuous : Continuous flipNormal := by
  apply continuous_pi
  intro i
  by_cases h : i.val = 2
  · simp only [flipNormal,h,if_true]
    exact (continuous_apply i : Continuous (fun x : Standard => x i)).neg
  · simp only [flipNormal,h,if_false]
    exact (continuous_apply i : Continuous (fun x : Standard => x i))

def referenceNormalReflection : Standard ≃ₜ Standard where
  toFun := flipNormal
  invFun := flipNormal
  left_inv := flipNormal_involutive
  right_inv := flipNormal_involutive
  continuous_toFun := flipNormal_continuous
  continuous_invFun := flipNormal_continuous

private theorem reflection_coord (x : Standard) (i : ℕ) :
    coordN (referenceNormalReflection x) i = if i = 2 then -coordN x i else coordN x i := by
  by_cases h : i < 4
  · simp [coordN,referenceNormalReflection,flipNormal,h]
  · simp [coordN,h]

theorem referenceNormalReflection_d (x : Standard) :
    referenceNormalReflection x ∈ modelD ↔ x ∈ modelD := by
  change (coordN (referenceNormalReflection x) 1 = 0 ∧
    ∀ i, 3 ≤ i → coordN (referenceNormalReflection x) i = 0) ↔
    (coordN x 1 = 0 ∧ ∀ i, 3 ≤ i → coordN x i = 0)
  simp only [reflection_coord,show (1 : ℕ) ≠ 2 by decide,ite_false]
  apply and_congr_right
  intro _
  constructor <;> intro h i hi
  · simpa only [show i ≠ 2 by omega,ite_false] using h i hi
  · simpa only [show i ≠ 2 by omega,ite_false] using h i hi

theorem referenceNormalReflection_a (x : Standard) :
    referenceNormalReflection x ∈ modelA ↔ x ∈ modelA := by
  change (coordN (referenceNormalReflection x) 0 ^ 2 + coordN (referenceNormalReflection x) 1 ^ 2 = 1 ∧
    ∀ i, 2 ≤ i → i ≤ 2 → coordN (referenceNormalReflection x) i = 0) ↔
    (coordN x 0 ^ 2 + coordN x 1 ^ 2 = 1 ∧ ∀ i, 2 ≤ i → i ≤ 2 → coordN x i = 0)
  simp only [reflection_coord,show (0 : ℕ) ≠ 2 by decide,show (1 : ℕ) ≠ 2 by decide,ite_false]
  apply and_congr_right
  intro _
  constructor <;> intro h i hi hj
  · obtain rfl : i = 2 := le_antisymm hj hi
    simpa using h 2 le_rfl le_rfl
  · obtain rfl : i = 2 := le_antisymm hj hi
    simp [h 2 le_rfl le_rfl]

theorem referenceNormalReflection_fixes_center {x : Standard} (h : coordN x 2 = 0) :
    referenceNormalReflection x = x := by
  funext i
  by_cases hi : i.val = 2
  · have hz : x i = 0 := by
      have he : coordN x i.val = x i := by simp [coordN,i.isLt]
      rw [← he,hi]
      exact h
    simp [referenceNormalReflection,flipNormal,hi,hz]
  · simp [referenceNormalReflection,flipNormal,hi]

theorem referenceNormalReflection_changes_normal :
    coordN (referenceNormalReflection (![0,0,1,0] : Standard)) 2 ≠
      coordN (![0,0,1,0] : Standard) 2 := by
  rw [reflection_coord]
  change -(1 : ℝ) ≠ 1
  norm_num

/-- Reflecting one of the two normal coordinates gives a second sheet read at
the same ordered corner. The supplied sheet reads do not name its sign. -/
def ReferenceCornerGerm.reflectNormal {S : Type} [TopologicalSpace S]
    {D A : Set S} {p : S} {right : Bool} (G : ReferenceCornerGerm S D A p right) :
    ReferenceCornerGerm S D A p right := by
  have hfix : referenceNormalReflection (ReferenceEndpoint right) = ReferenceEndpoint right :=
    referenceNormalReflection_fixes_center (by simp [ReferenceEndpoint,whitneyPt,coordN])
  refine ⟨referenceNormalReflection.toOpenPartialHomeomorph.trans G.chart,?_,?_,?_,?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨mem_univ _,?_⟩
    change referenceNormalReflection (ReferenceEndpoint right) ∈ G.chart.source
    rw [hfix]
    exact G.source
  · change G.chart (referenceNormalReflection (ReferenceEndpoint right)) = p
    rw [hfix]
    exact G.center
  · intro x hx
    rw [OpenPartialHomeomorph.trans_source] at hx
    exact (G.d_read _ hx.2).trans (referenceNormalReflection_d x)
  · intro x hx
    rw [OpenPartialHomeomorph.trans_source] at hx
    exact (G.a_read _ hx.2).trans (referenceNormalReflection_a x)

end Poincare4D.R11F
