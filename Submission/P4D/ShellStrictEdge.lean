import Submission.P4D.Port436
import Submission.P4D.KanPathLifting

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The specialized strictification needed after the existing DS027 isotopy:
two paths with a common target, the second stationary after restriction. The
original first projected edge is preserved literally by one actual outer horn. -/
noncomputable section
set_option autoImplicit false
open CategoryTheory HomotopicalAlgebra SSet
open scoped Simplicial SSet.modelCategoryQuillen
namespace LashofOriginalShellComparison

universe u

theorem exists_strict_edge_of_common_target {F B : SSet.{u}}
    (q : F ⟶ B) [Fibration q] (a b : Δ[1] ⟶ F) (old : Δ[1] ⟶ B)
    (hjoin : stdSimplex.δ 0 ≫ a = stdSimplex.δ 0 ≫ b)
    (ha : a ≫ q = old)
    (hb : b ≫ q = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ old) :
    ∃ c : Δ[1] ⟶ F,
      stdSimplex.δ 1 ≫ c = stdSimplex.δ 1 ≫ a ∧
      stdSimplex.δ 0 ≫ c = stdSimplex.δ 1 ≫ b ∧ c ≫ q = old := by
  let base : Δ[2] ⟶ B := stdSimplex.σ 1 ≫ old
  have ha' : a ≫ q = stdSimplex.δ 1 ≫ base := by
    change a ≫ q = stdSimplex.δ 1 ≫ stdSimplex.σ 1 ≫ old
    rw [dsimp% stdSimplex.δ_comp_σ_self_assoc (i := (1 : Fin 2))]
    exact ha
  have hb' : b ≫ q = stdSimplex.δ 0 ≫ base := by
    change b ≫ q = stdSimplex.δ 0 ≫ stdSimplex.σ 1 ≫ old
    rw [dsimp% stdSimplex.δ_comp_σ_of_le_assoc (i := (0 : Fin 2))
      (j := (0 : Fin 1)) (by decide)]
    exact hb
  obtain ⟨h,hh₁,hh₀⟩ := horn₂₂.isPushout.exists_desc a b hjoin
  have sq : CommSq h (horn 2 2).ι q base := by
    constructor
    apply horn₂₂.isPushout.hom_ext
    · simpa [← Category.assoc,hh₁,horn₂₂.ι₀₂,horn.ι_ι] using ha'
    · simpa [← Category.assoc,hh₀,horn₂₂.ι₁₂,horn.ι_ι] using hb'
  let t := sq.lift
  have ht₁ : stdSimplex.δ 1 ≫ t = a := by
    rw [← horn.ι_ι_assoc 2 1 (by decide),sq.fac_left,hh₁]
  have ht₀ : stdSimplex.δ 0 ≫ t = b := by
    rw [← horn.ι_ι_assoc 2 0 (by decide),sq.fac_left,hh₀]
  refine ⟨stdSimplex.δ 2 ≫ t,?_,?_,?_⟩
  · rw [← dsimp% stdSimplex.δ_comp_δ_self_assoc (i := (1 : Fin 2)),ht₁]
  · rw [dsimp% stdSimplex.δ_comp_δ_assoc (n := 0)
      (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide),ht₀]
  · change stdSimplex.δ 2 ≫ sq.lift ≫ q = old
    rw [sq.fac_right]
    exact dsimp% stdSimplex.δ_comp_σ_succ_assoc (i := (1 : Fin 2)) old

#print axioms exists_strict_edge_of_common_target
end LashofOriginalShellComparison
