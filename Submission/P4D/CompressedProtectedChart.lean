import Submission.P4D.Port436
import Submission.P4D.ActualOpenChart
import Submission.P4D.CompactProductTubes

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Metric Classical Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyExpandedDerivedChart
open EdwardsKirbyDerivedHandlePair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {s : Finset E} (hs : s ∈ K.faces)

include hs

/-- The expanded ambient chart needed for finite protected gluing. Original D
is separated from the whole A; previous handles are treated by exact geometry.
The ORIGINAL U and V are not replaced. No chart or collar is an input. -/
theorem exists_protected_expanded_chart {k : ℕ}
    (hdim : Module.finrank ℝ E = 4)
    (hK : IsCombinatorialManifoldWithBoundary 4 K)
    (hsB : s ∉ (boundaryComplex 4 K).faces) (hcard : s.card = k + 1) (hk : k ≤ 4)
    (U V D : Set E) (hU : IsOpen U) (hV : IsOpen V) (hD : IsClosed D)
    (hAU : (derivedNeighborhoodCell K s).space ⊆ U)
    (hAD : Disjoint (derivedNeighborhoodCell K s).space D)
    (hBV : lowerTrace K s ⊆ V) :
    ∃ c : OpenPartialHomeomorph (CoordinateProduct k) E,
      c.source = univ ∧
      (∀ p, c p ∈ actualOpenStar K s) ∧
      (∀ p, c p ∈ U ∧ c p ∉ D) ∧
      (∀ p, ‖p.1‖ = 1 → c p ∈ V) ∧
      (∀ p, c p ∈ (derivedNeighborhoodCell K s).space ↔ ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 / 2) ∧
      (∀ p, c p ∈ lowerTrace K s ↔ ‖p.1‖ = 1 ∧ ‖p.2‖ ≤ 1 / 2) ∧
      c '' {p | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 / 2} = (derivedNeighborhoodCell K s).space ∧
      (∀ p, ‖p.1‖ ≤ 1 →
        (c p ∈ ⋃ t ∈ {t ∈ K.faces | t.card < s.card}, (derivedNeighborhoodCell K t).space ↔
          c p ∈ lowerTrace K s)) ∧
      (∀ p t, t ∈ K.faces → t.card = s.card → t ≠ s → c p ∉ (derivedNeighborhoodCell K t).space) := by
  obtain ⟨c₀, hsrc, htarget, hcell, htrace, hunit, hprev, hsame⟩ :=
    exists_all_index_open_chart K hs hdim hK hsB hcard hk
  have hc₀ : Continuous c₀ := continuousOn_univ.mp (hsrc ▸ c₀.continuousOn)
  have hunitW (p : CoordinateProduct k) (hp1 : ‖p.1‖ ≤ 1) (hp2 : ‖p.2‖ ≤ 1) :
      c₀ p ∈ U \ D := by
    have hx := (hcell p).mpr ⟨hp1, hp2⟩
    exact ⟨hAU hx, fun hxD => Set.disjoint_left.mp hAD hx hxD⟩
  have hsideV (p : CoordinateProduct k) (hp1 : ‖p.1‖ = 1) (hp2 : ‖p.2‖ ≤ 1) : c₀ p ∈ V :=
    hBV ((htrace p).mpr ⟨hp1, hp2⟩)
  obtain ⟨a, ha, hwhole, hside⟩ := exists_compact_product_tube
    ⟨c₀, hc₀⟩ (U \ D) V (hU.sdiff hD) hV hunitW hsideV
  let M : CoordinateProduct k → CoordinateProduct k :=
    fun p => (tubeCompressValue a p.1, tubeCompressValue a ((2 : ℝ) • p.2))
  have hcomp₁ : IsOpenEmbedding (tubeCompressValue a : (Fin k → ℝ) → (Fin k → ℝ)) :=
    (tubeCompression a ha).isOpenEmbedding rfl
  have hcomp₂ : IsOpenEmbedding (tubeCompressValue a : (Fin (4 - k) → ℝ) → (Fin (4 - k) → ℝ)) :=
    (tubeCompression a ha).isOpenEmbedding rfl
  have hM : IsOpenEmbedding M := hcomp₁.prodMap
    (hcomp₂.comp (Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num)).isOpenEmbedding)
  let F : CoordinateProduct k → E := fun p => c₀ (M p)
  have hF : IsOpenEmbedding F := (c₀.isOpenEmbedding hsrc).comp hM
  let c : OpenPartialHomeomorph (CoordinateProduct k) E := hF.toOpenPartialHomeomorph F
  have hc (p : CoordinateProduct k) : c p = c₀ (M p) := rfl
  have hMnorm (p : CoordinateProduct k) : ‖(M p).1‖ < a ∧ ‖(M p).2‖ < a :=
    ⟨mem_ball_zero_iff.mp (tubeCompress_mem_ball a ha p.1),
      mem_ball_zero_iff.mp (tubeCompress_mem_ball a ha ((2 : ℝ) • p.2))⟩
  have hMside (p : CoordinateProduct k) : ‖(M p).1‖ ≤ 1 ↔ ‖p.1‖ ≤ 1 :=
    tubeCompress_mem_unit_iff a ha p.1
  have hMsideB (p : CoordinateProduct k) : ‖(M p).1‖ = 1 ↔ ‖p.1‖ = 1 :=
    tubeCompress_norm_eq_one_iff a ha p.1
  have hMfree (p : CoordinateProduct k) : ‖(M p).2‖ ≤ 1 ↔ ‖p.2‖ ≤ 1 / 2 := by
    rw [show (M p).2 = tubeCompressValue a ((2 : ℝ) • p.2) from rfl,
      tubeCompress_mem_unit_iff a ha, norm_smul, Real.norm_eq_abs]
    norm_num
    constructor <;> intro h <;> linarith
  have hcell' (p : CoordinateProduct k) : c p ∈ (derivedNeighborhoodCell K s).space ↔
      ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 / 2 := by
    rw [hc, hcell]
    exact and_congr (hMside p) (hMfree p)
  have htrace' (p : CoordinateProduct k) : c p ∈ lowerTrace K s ↔
      ‖p.1‖ = 1 ∧ ‖p.2‖ ≤ 1 / 2 := by
    rw [hc, htrace]
    exact and_congr (hMsideB p) (hMfree p)
  refine ⟨c, rfl, ?_, ?_, ?_, hcell', htrace', ?_, ?_, ?_⟩
  · intro p
    rw [actualOpenStar_eq K]
    exact htarget ▸ c₀.map_source (hsrc ▸ mem_univ (M p))
  · intro p
    exact hwhole (M p) (hMnorm p).1.le (hMnorm p).2.le
  · intro p hp
    exact hside (M p) ((hMsideB p).mpr hp) (hMnorm p).2.le
  · apply Subset.antisymm
    · rintro x ⟨p, hp, rfl⟩
      exact (hcell' p).mpr hp
    · intro x hx
      obtain ⟨q, hq, hqx⟩ := hunit.symm ▸ hx
      let p : CoordinateProduct k := (q.1, (1 / 2 : ℝ) • q.2)
      have hMp : M p = q := by
        apply Prod.ext
        · exact tubeCompress_eq_self a ha hq.1
        · change tubeCompressValue a ((2 : ℝ) • ((1 / 2 : ℝ) • q.2)) = q.2
          rw [smul_smul]
          norm_num
          exact tubeCompress_eq_self a ha hq.2
      have hcp : c p = x := by rw [hc, hMp]; exact hqx
      exact ⟨p, (hcell' p).mp (hcp ▸ hx), hcp⟩
  · intro p hp
    exact hprev (M p) ((hMside p).mpr hp)
  · intro p t ht htc hts
    exact hsame (M p) t ht htc hts

end EdwardsKirbyExpandedDerivedChart
