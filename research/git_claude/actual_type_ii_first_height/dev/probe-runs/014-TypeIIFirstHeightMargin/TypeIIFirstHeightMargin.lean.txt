import TypeIIFirstHeightMarginTarget
import TypeIIFirstHeight

/-!
# CL-ACTUAL-TYPE-II-FIRST-HEIGHT: proof of the same-packet margin (root `3464b8a9c`)

`firstHeightMargin_holds` destructures the SAME tuple of `firstHeightRefinement_holds`, so no new `a` is chosen. It
inserts the common margin from `common_margin`. For each index, `CantorExit.exists_ball_avoiding_gaps` gives a ball
avoiding every `closedGap v` with `v.length < e.length + 3`. The margin is the finite minimum of their radii, or `1`
when the index type is empty.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIFirstHeight

open Set
open DS045CantorGapIntervals (closedGap)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels)

/-- **A common finite-gap margin for finitely many Cantor exit levels.** -/
theorem common_margin {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, a i ∈ cantorExitLevels) (m : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (i : ι) (y : ℝ), |y - a i| < δ → ∀ v : List Bool, v.length < m → y ∉ closedGap v := by
  classical
  choose δf hδpos hδ using fun i => Poincare4D.BingShrinking.Whitehead.CantorExit.exists_ball_avoiding_gaps (ha i) m
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · refine ⟨(Finset.univ.image δf).min' (hne.image _), ?_, fun i y hy v hv => hδ i y (lt_of_lt_of_le hy ?_) v hv⟩
    · rw [Finset.lt_min'_iff]
      intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      exact hδpos j
    · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · exact ⟨1, one_pos, fun i => absurd ⟨i, Finset.mem_univ i⟩ hne⟩

/-- **The first height refinement with the common finite-gap margin for the SAME `a`** (frozen
`firstHeightMarginTarget`). -/
theorem firstHeightMargin_holds : firstHeightMarginTarget := by
  intro T D w e ε hε
  obtain ⟨h1, h2, h3, W, κ, θ₁, a, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    J, Fdisk, E, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12⟩ := firstHeightRefinement_holds T D w e ε hε
  exact ⟨h1, h2, h3, W, κ, θ₁, a, c1, c2, c3, c4, c5, c6, c7, c8, c9, common_margin c9 _, c10, c11, c12, c13, c14,
    c15, c16, c17, c18, J, Fdisk, E, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12⟩

end Poincare4D.ActualTypeIIFirstHeight
