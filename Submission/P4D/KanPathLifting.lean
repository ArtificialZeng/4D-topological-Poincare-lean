import Submission.P4D.Port436
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual Kan-fibration edge and triangular-homotopy lifting.
Mathlib already supplies arbitrary compatible-horn lifting. Here its dimension
one case is exposed with a prescribed endpoint, and two actually matched lifted
edges are assembled into a genuine 2-horn over the SAME base 2-simplex.
No covering-space hypothesis or arbitrary two-endpoint connectivity is used. -/
noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory HomotopicalAlgebra
open scoped Simplicial
open SSet SSet.modelCategoryQuillen

namespace LashofKanPathLifting
variable {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]

/-- A genuine 1-simplex lifts from either chosen endpoint. Endpoint 1 is the
source (δ1), and endpoint 0 is the target (δ0). This uses Mathlib's existing
compatible-horn API rather than postulating an endpoint-lifting operation. -/
theorem exists_edge_lift (b : Δ[1] ⟶ B) (j : Fin 2) (x : Δ[0] ⟶ E)
    (hx : x ≫ p = stdSimplex.δ j ≫ b) :
    ∃ a : Δ[1] ⟶ E, stdSimplex.δ j ≫ a = x ∧ a ≫ p = b := by
  let f : ∀ (k : Fin 2) (_ : k ≠ j.rev), (Δ[0] : SSet) ⟶ E := fun _ _ => x
  have hf : horn.IsCompatible (n := 0) f := trivial
  have hc : ∀ (k : Fin 2) (hk : k ≠ j.rev), f k hk ≫ p = stdSimplex.δ k ≫ b := by
    intro k hk
    have hkj : k = j := by fin_cases k <;> fin_cases j <;> simp_all
    simpa [f,hkj] using hx
  obtain ⟨a,ha,hp⟩ := hf.exists_lift p b hc
  exact ⟨a,ha j (by fin_cases j <;> decide),hp⟩

/-- Lift an actual base triangle from two composable chosen lifted edges.
The common endpoint and both projected faces are input data, but the third
edge and entire lifted triangle are genuinely produced by the Kan property. -/
theorem exists_triangle_lift (b : Δ[2] ⟶ B) (a₀₁ a₁₂ : Δ[1] ⟶ E)
    (hjoin : stdSimplex.δ 0 ≫ a₀₁ = stdSimplex.δ 1 ≫ a₁₂)
    (h₂ : a₀₁ ≫ p = stdSimplex.δ 2 ≫ b)
    (h₀ : a₁₂ ≫ p = stdSimplex.δ 0 ≫ b) :
    ∃ t : Δ[2] ⟶ E,
      stdSimplex.δ 2 ≫ t = a₀₁ ∧ stdSimplex.δ 0 ≫ t = a₁₂ ∧ t ≫ p = b := by
  obtain ⟨h,hh₀₁,hh₁₂⟩ := horn₂₁.isPushout.exists_desc a₀₁ a₁₂ hjoin
  have sq : CommSq h (horn 2 1).ι p b := by
    constructor
    apply horn₂₁.isPushout.hom_ext
    · simpa [← Category.assoc,hh₀₁,horn₂₁.ι₀₁,horn.ι_ι] using h₂
    · simpa [← Category.assoc,hh₁₂,horn₂₁.ι₁₂,horn.ι_ι] using h₀
  refine ⟨sq.lift,?_,?_,sq.fac_right⟩
  · calc
      stdSimplex.δ 2 ≫ sq.lift = horn₂₁.ι₀₁ ≫ (horn 2 1).ι ≫ sq.lift :=
        (horn.ι_ι_assoc 1 2 (by decide) sq.lift).symm
      _ = a₀₁ := by rw [sq.fac_left,hh₀₁]
  · calc
      stdSimplex.δ 0 ≫ sq.lift = horn₂₁.ι₁₂ ≫ (horn 2 1).ι ≫ sq.lift :=
        (horn.ι_ι_assoc 1 0 (by decide) sq.lift).symm
      _ = a₁₂ := by rw [sq.fac_left,hh₁₂]

/-- A triangular right homotopy of a projected edge lifts to a triangular
homotopy with BOTH original lifted endpoints fixed. The constant endpoint
edge is constructed, not an extra unknown lift. -/
theorem exists_right_homotopy_lift (a : Δ[1] ⟶ E) (b : Δ[2] ⟶ B)
    (h₂ : a ≫ p = stdSimplex.δ 2 ≫ b)
    (h₀ : stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ a ≫ p = stdSimplex.δ 0 ≫ b) :
    ∃ (a' : Δ[1] ⟶ E) (t : Δ[2] ⟶ E),
      a' ≫ p = stdSimplex.δ 1 ≫ b ∧
      stdSimplex.δ 1 ≫ a' = stdSimplex.δ 1 ≫ a ∧
      stdSimplex.δ 0 ≫ a' = stdSimplex.δ 0 ≫ a ∧
      stdSimplex.δ 2 ≫ t = a ∧
      stdSimplex.δ 0 ≫ t = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ a ∧
      stdSimplex.δ 1 ≫ t = a' ∧ t ≫ p = b := by
  obtain ⟨t,ht₂,ht₀,htp⟩ := exists_triangle_lift p b a
    (stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ a)
    (by simpa using (stdSimplex.δ_comp_σ_succ_assoc
      (i := (0 : Fin 1)) (stdSimplex.δ 0 ≫ a)).symm) h₂ h₀
  refine ⟨stdSimplex.δ 1 ≫ t,t,?_,?_,?_,ht₂,ht₀,rfl,htp⟩
  · simp [htp]
  · rw [dsimp% stdSimplex.δ_comp_δ_self_assoc (i := (1 : Fin 2)),ht₂]
  · rw [dsimp% stdSimplex.δ_comp_δ_assoc (n := 0)
      (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide),ht₀]
    simpa using stdSimplex.δ_comp_σ_self_assoc (i := (0 : Fin 1))
      (stdSimplex.δ 0 ≫ a)

end LashofKanPathLifting
