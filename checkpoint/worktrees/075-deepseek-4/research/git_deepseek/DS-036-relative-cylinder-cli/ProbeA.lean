import CylinderAPIStarter
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.UnionProd

noncomputable section
open CategoryTheory Simplicial MonoidalCategory
open HomotopicalAlgebra

namespace DS036Fresh

universe u

open scoped SSet.modelCategoryQuillen

/-- Every simplex of the vertex-1 horn, seen in `Δ[1]`, is the constant `1` simplex. -/
example {m : ℕ} (z : (SSet.horn 1 1).obj (op ⦋m⦌)) :
    ∀ k : Fin (m + 1), ((z.1 : Δ[1] _⦋m⦌) k) = 1 := by
  have h := z.2
  rw [SSet.mem_horn_iff_notMem_range] at h
  obtain ⟨j, hj, hjr⟩ := h
  intro k
  have hne : z.1 k ≠ j := fun h' => hjr ⟨k, h'⟩
  fin_cases j
  · fin_cases (z.1 k)
    · exact absurd rfl hne
    · rfl
  · exact absurd rfl hj

example {m : ℕ} (z : (SSet.horn 1 1).obj (op ⦋m⦌)) :
    (SSet.horn 1 1).ι.app (op ⦋m⦌) z = stdSimplex.const 1 1 (op ⦋m⦌) := by
  change (z.1 : Δ[1] _⦋m⦌) = stdSimplex.const 1 1 (op ⦋m⦌)
  apply stdSimplex.ext
  intro k
  rw [show (z.1 : Δ[1] _⦋m⦌) k = 1 from by
    have h := z.2
    rw [SSet.mem_horn_iff_notMem_range] at h
    obtain ⟨j, hj, hjr⟩ := h
    have hne : z.1 k ≠ j := fun h' => hjr ⟨k, h'⟩
    fin_cases j
    · fin_cases (z.1 k)
      · exact absurd rfl hne
      · rfl
    · exact absurd rfl hj]
  rfl

/-- Key comparison: on the overlap, `A ◁ B.ι` is the time-one inclusion. -/
example (A : SSet.{u}) :
    A ◁ (SSet.horn 1 1).ι =
      SemiCartesianMonoidalCategory.fst A (SSet.horn 1 1) ≫ SSet.ι₁ := by
  ext m z
  apply Prod.ext
  · rfl
  · change (SSet.horn 1 1).ι.app (op ⦋m⦌) z.2 =
      ((SSet.ι₁ (X := A)).app (op ⦋m⦌) z.1).2
    rw [show (SSet.horn 1 1).ι.app (op ⦋m⦌) z.2 =
        stdSimplex.const 1 1 (op ⦋m⦌) from by
      change (z.2.1 : Δ[1] _⦋m⦌) = stdSimplex.const 1 1 (op ⦋m⦌)
      apply stdSimplex.ext
      intro k
      rw [show (z.2.1 : Δ[1] _⦋m⦌) k = 1 from by
        have h := z.2.2
        rw [SSet.mem_horn_iff_notMem_range] at h
        obtain ⟨j, hj, hjr⟩ := h
        have hne : z.2.1 k ≠ j := fun h' => hjr ⟨k, h'⟩
        fin_cases j
        · fin_cases (z.2.1 k)
          · exact absurd rfl hne
          · rfl
        · exact absurd rfl hj]
      rfl]
    apply stdSimplex.ext
    intro k
    rw [show ((SSet.ι₁ (X := A)).app (op ⦋m⦌) z.1).2 k = 1 from
      SSet.ι₁_app_snd_apply z.1 k]
    rfl

/-- `fst` is an isomorphism when the second factor is the vertex-1 horn. -/
example (X : SSet.{u}) : IsIso (SemiCartesianMonoidalCategory.fst X (SSet.horn 1 1)) := by
  haveI hB : IsTerminal (SSet.horn 1 1 : SSet.{u}) := by
    -- prove terminal via iso with Δ[0]
    sorry
  exact ⟨hB.from (X ⊗ SSet.horn 1 1), ?_, ?_⟩

end DS036Fresh
