import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_85_FullSlopeGeometry4D

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Filter Topology Metric
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff Classical

/-- A closed ambient guard may meet an arbitrary part of the Whitney lens,
provided an admissible reference arc misses it. Finite bad points (including
all Whitney self-double points) are then avoided by a small slope change. -/
theorem cdx24_fig159_arc_of_reference_guard
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    {p_q : Euc 2} (hpq : p_q ∈ parabLensInt2D)
    (hpq_nodp : ∀ p ∈ parabLens2D, p ≠ p_q → W.wCore p ≠ W.wCore p_q)
    {Z_W : Set (Euc 2)} (hZ_fin : Z_W.Finite) (hpq_Z : p_q ∉ Z_W)
    {K_avoid G : Set M} (hG : IsClosed G)
    (hK_disj_W : ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 →
      W.wCore p ∈ K_avoid → p ∈ Z_W)
    (hF_disj_W : ∀ p ∈ parabLensInt2D, ∀ q : Euc 2,
      |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      W.wCore p = Φ_col (parabSheetF q) → p ∈ Z_W)
    {U_nbhd : Set M}
    (hU_cov_W : ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 →
      p ∉ Z_W → W.wCore p ∈ U_nbhd)
    {c₀ : ℝ} (hc₀ : |p_q 0+c₀| < 1)
    (hRef : ∀ τ ∈ Icc (0 : ℝ) 1,
      W.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c₀
        (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ G) :
    Cdx24Fig159Arc W p_q (K_avoid ∪ G) U_nbhd := by
  let Z_dp : Set (Euc 2) := Prod.fst '' {pq : Euc 2 × Euc 2 |
    pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
    pq.1 ≠ pq.2 ∧ W.wCore pq.1 = W.wCore pq.2}
  have hZdp_fin : Z_dp.Finite := W.core_finite_dp.image Prod.fst
  let Z_all := Z_W ∪ Z_dp
  have hZall_fin : Z_all.Finite := hZ_fin.union hZdp_fin
  have hpq_Zall : p_q ∉ Z_all := by
    rintro (h | ⟨⟨a, b⟩, ⟨_, hb, hne, hWeq⟩, rfl⟩)
    · exact hpq_Z h
    · exact hpq_nodp b hb hne.symm hWeq.symm
  let H := parabLens2D ∩ W.wCore ⁻¹' G
  have hH : IsClosed H := (v6attack_wCore_continuousOn W).preimage_isClosed_of_isClosed
    isCompact_parabLens2D.isClosed hG
  obtain ⟨c,hsc,hL,hI,hZ,hHavoid⟩ :=
    cdx24_exists_guarded_guiding_slope_of_reference hpq hZall_fin hpq_Zall hH hc₀
      (fun τ ht hh => hRef τ ht hh.2)
  refine ⟨c,hsc,hL,hI,?_,?_,?_⟩
  · intro τ ht
    let p := parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])
    have hbelow : p 1 < 1 - p 0 ^ 2 := by
      rcases eq_or_lt_of_le ht.1 with rfl | hτ_pos
      · have hsq : (p_q 0 + c)^2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (p_q 0+c)]
        simp [p,parabGuidingArcDiffeo] <;> nlinarith
      · exact (hI τ ⟨hτ_pos,ht.2⟩).2.2
    have hn : p ∉ Z_W := fun h => hZ τ ht (Or.inl h)
    exact ⟨hU_cov_W p (hL τ ht) hbelow hn,
      fun h => h.elim (fun hk => hn (hK_disj_W p (hL τ ht) hbelow hk))
        (fun hg => hHavoid τ ht ⟨hL τ ht,hg⟩)⟩
  · intro τ ht p hp he
    by_contra hne
    exact hZ τ ht (Or.inr ⟨(_,p),⟨hL τ ht,hp,hne,he⟩,rfl⟩)
  · intro τ ht q hq0 hq1 he
    exact hZ τ ⟨ht.1.le,ht.2⟩ (Or.inl (hF_disj_W _ (hI τ ht) q hq0 hq1 he))

#print axioms cdx24_fig159_arc_of_reference_guard
end Poincare4DModern.Core
