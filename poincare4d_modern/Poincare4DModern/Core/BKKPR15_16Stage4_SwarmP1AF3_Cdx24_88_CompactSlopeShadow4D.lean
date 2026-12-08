import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_87_LowerBandGuard4D

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Exact compact shadow in slope space, not just the vertical shadow.
The closed interval includes the two degenerate corner routes for
compactness; admissible interior slopes are its strict interior. -/
def cdx24BlockedGuidingSlopes (p : Euc 2) (G : Set (Euc 2)) : Set ℝ :=
  {c | |p 0+c| ≤ 1 ∧ ∃ t ∈ Icc (0 : ℝ) 1,
    parabGuidingArcDiffeo (p 0) (p 1) c (WithLp.toLp 2 ![(0 : ℝ),t]) ∈ G}

theorem cdx24_blockedGuidingSlopes_compact (p : Euc 2)
    {G : Set (Euc 2)} (hG : IsClosed G) :
    IsCompact (cdx24BlockedGuidingSlopes p G) := by
  let F : ℝ × ℝ → Euc 2 := fun a =>
    parabGuidingArcDiffeo (p 0) (p 1) a.1 (WithLp.toLp 2 ![(0 : ℝ),a.2])
  have hF : Continuous F := by
    unfold F parabGuidingArcDiffeo
    apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero,Matrix.cons_val_one,add_zero] <;> fun_prop
  let R : Set (ℝ × ℝ) := Icc (-1-p 0) (1-p 0) ×ˢ Icc 0 1
  let C := R ∩ F ⁻¹' G
  have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hC : IsCompact C :=
    hR.of_isClosed_subset (hR.isClosed.inter (hG.preimage hF)) inter_subset_left
  have hEq : cdx24BlockedGuidingSlopes p G = Prod.fst '' C := by
    ext c
    constructor
    · rintro ⟨hc,t,ht,hg⟩
      have hcc := abs_le.mp hc
      exact ⟨(c,t),⟨⟨⟨by linarith,by linarith⟩,ht⟩,hg⟩,rfl⟩
    · rintro ⟨⟨c,t⟩,⟨⟨hc,ht⟩,hg⟩,rfl⟩
      exact ⟨abs_le.mpr ⟨by linarith [hc.1],by linarith [hc.2]⟩,t,ht,hg⟩
  rw [hEq]
  exact hC.image continuous_fst

/-- If either limiting corner route is clear, some strictly admissible
neighboring route is clear. The implication uses an actual open margin
in slope space, not an assumption that the degenerate route is usable. -/
theorem cdx24_exists_strictSlope_of_corner_clear
    (p : Euc 2) {G : Set (Euc 2)} (hG : IsClosed G)
    (c₀ : ℝ) (hc₀ : |p 0+c₀| ≤ 1)
    (hRef : ∀ t ∈ Icc (0 : ℝ) 1,
      parabGuidingArcDiffeo (p 0) (p 1) c₀ (WithLp.toLp 2 ![(0 : ℝ),t]) ∉ G) :
    ∃ c : ℝ, |p 0+c| < 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        parabGuidingArcDiffeo (p 0) (p 1) c (WithLp.toLp 2 ![(0 : ℝ),t]) ∉ G := by
  have hc : c₀ ∉ cdx24BlockedGuidingSlopes p G := by
    rintro ⟨_,t,ht,hg⟩
    exact hRef t ht hg
  obtain ⟨a,ha,hBall⟩ := Metric.isOpen_iff.mp
    (cdx24_blockedGuidingSlopes_compact p hG).isClosed.isOpen_compl c₀ hc
  let ε := min (a/4) (1/2 : ℝ)
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let c := c₀-ε*(p 0+c₀)
  have hpc : |p 0+c| < 1 := by
    have he : p 0+c = (1-ε)*(p 0+c₀) := by dsimp [c]; ring
    rw [he,abs_mul,abs_of_pos (sub_pos.mpr hε1)]
    calc (1-ε)*|p 0+c₀| ≤ (1-ε)*1 := mul_le_mul_of_nonneg_left hc₀ (by linarith)
      _ < 1 := by linarith
  have hdist : c ∈ Metric.ball c₀ a := by
    rw [Metric.mem_ball,Real.dist_eq]
    have he : c-c₀ = -(ε*(p 0+c₀)) := by dsimp [c]; ring
    rw [he,abs_neg,abs_mul,abs_of_pos hε]
    have hle : ε*|p 0+c₀| ≤ ε := by nlinarith [mul_le_mul_of_nonneg_left hc₀ hε.le]
    have hεa : ε ≤ a/4 := min_le_left _ _
    linarith
  refine ⟨c,hpc,?_⟩
  intro t ht hg
  exact hBall hdist ⟨hpc.le,t,ht,hg⟩

#print axioms cdx24_blockedGuidingSlopes_compact
#print axioms cdx24_exists_strictSlope_of_corner_clear
end Poincare4DModern.Core
