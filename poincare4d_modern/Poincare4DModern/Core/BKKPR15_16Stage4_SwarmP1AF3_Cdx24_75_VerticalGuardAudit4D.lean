import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_74_GuardedFig159Disc4D

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Filter Topology Metric
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Vertical shadow in the lens: a candidate hit is blocked exactly when a
guard contact lies on its vertical route down to the lower attaching arc. -/
def cdx24VerticalShadow (G : Set (Euc 2)) : Set (Euc 2) :=
  {p ∈ parabLens2D | ∃ q ∈ G, q 0 = p 0 ∧ q 1 ≤ p 1}

theorem cdx24_verticalShadow_compact {G : Set (Euc 2)} (hG : IsCompact G) :
    IsCompact (cdx24VerticalShadow G) := by
  let T : Set (Euc 2 × Euc 2) := (parabLens2D ×ˢ G) ∩
    {pq | pq.2 0 = pq.1 0 ∧ pq.2 1 ≤ pq.1 1}
  have hT_comp : IsCompact T := (isCompact_parabLens2D.prod hG).inter_right
    ((isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst)).inter
      (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd)
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_fst)))
  have he : cdx24VerticalShadow G = Prod.fst '' T := by
    ext p; constructor
    · rintro ⟨hp,q,hq,hs,hy⟩
      exact ⟨(p,q),⟨⟨hp,hq⟩,hs,hy⟩,rfl⟩
    · rintro ⟨⟨p,q⟩,⟨⟨hp,hq⟩,hs,hy⟩,rfl⟩
      exact ⟨hp,q,hq,hs,hy⟩
  rw [he]
  exact hT_comp.image continuous_fst

/-- Exact test for the vertical guiding family, not a global guard-clear
condition. It remains valid for a solid, infinite guard-contact set. -/
theorem cdx24_vertical_guiding_clear_iff {G : Set (Euc 2)}
    (hGsub : G ⊆ parabLens2D) {p : Euc 2} (hp : p ∈ parabLensInt2D) :
    (∀ τ ∈ Icc (0 : ℝ) 1,
      parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ),τ]) ∉ G) ↔
      p ∉ cdx24VerticalShadow G := by
  have hL : 0 < p 1 - (p 0)^2 + 1 := by linarith [hp.2.1]
  have hpL : p ∈ parabLens2D := ⟨hp.1.le,hp.2.1.le,hp.2.2.le⟩
  constructor
  · intro h ⟨_,q,hq,hs,hy⟩
    let τ := (q 1 - ((p 0)^2 - 1)) / (p 1 - ((p 0)^2 - 1))
    have hd : 0 < p 1 - ((p 0)^2 - 1) := by linarith
    have ht0 : 0 ≤ τ := by
      apply div_nonneg _ hd.le
      have hqL := (hGsub hq).2.1
      rw [hs] at hqL
      linarith
    have ht1 : τ ≤ 1 := (div_le_one hd).2 (by linarith)
    have he : parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ),τ]) = q := by
      ext i; fin_cases i
      · simp [parabGuidingArcDiffeo, hs]
      · simp [parabGuidingArcDiffeo, τ, div_mul_cancel₀ _ hd.ne']
    exact h τ ⟨ht0,ht1⟩ (he ▸ hq)
  · intro h τ ht hg
    apply h
    refine ⟨hpL, _, hg, ?_, ?_⟩
    · simp [parabGuidingArcDiffeo]
    · simp only [parabGuidingArcDiffeo, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, add_zero]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) hL.le]

#print axioms cdx24_verticalShadow_compact
#print axioms cdx24_vertical_guiding_clear_iff
end Poincare4DModern.Core
