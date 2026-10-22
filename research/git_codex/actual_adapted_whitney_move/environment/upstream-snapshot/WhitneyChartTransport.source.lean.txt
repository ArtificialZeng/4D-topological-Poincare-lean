import WhitneyStandardCoordinates
import WhitneyIsotopyDiffeomorph
import DifferentialGeometry.Topology.Manifold.PartialChartSupportedExtension

/-! Transport the actual reference move through a smooth whole Whitney
neighborhood. The concrete connected-finger neighborhood is its consumer.
The fixed sheet is kept stationary; applying the ambient map to both sheets
would preserve their intersection and is not the asserted operation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.WhitneyChartTransport
open Set Metric Topology KinkyPlumbing ReferenceWhitneyIsotopy
open scoped ContDiff Manifold
open DifferentialGeometry.Topology.Manifold
abbrev Standard := Fin 4 → ℝ

theorem exists_move (c : OpenPartialHomeomorph Standard Ambient)
    (hc : ContDiffOn ℝ ∞ c c.source) (hci : ContDiffOn ℝ ∞ c.symm c.target)
    {η : ℝ} (hη : 0 < η) (hdom : whitneyDom 4 η ⊆ c.source) :
    ∃ C : Set Ambient, IsCompact C ∧ C ⊆ c.target ∧
      C ⊆ c '' whitneyDom 4 η ∧
      ∃ Φ : ℝ → Ambient ≃ₘ[ℝ] Ambient,
        ContDiff ℝ ∞ (fun p : ℝ × Ambient => Φ p.1 p.2) ∧
        ContDiff ℝ ∞ (fun p : ℝ × Ambient => (Φ p.1).symm p.2) ∧
        (∀ t x, x ∉ C → Φ t x = x ∧ (Φ t).symm x = x) ∧
        (∀ t, t ≤ 0 → ∀ x, Φ t x = x) ∧
        (∀ t, 1 ≤ t → ∀ x, Φ t x = Φ 1 x) ∧
        (∀ t, MapsTo (Φ t) c.target c.target) ∧
        Disjoint (Φ 1 '' (c '' (whitneyA 4 2 ∩ c.source)))
          (c '' (whitneyB 4 2 ∩ c.source)) := by
  classical
  obtain ⟨K,hK,hKs,D,hD,hDi,hfix,hzero,hone,havoid⟩ :=
    WhitneyIsotopyDiffeomorph.exists_whitney_diffeomorph hη
  have hKc : K ⊆ c.source := hKs.trans hdom
  obtain ⟨Φ,hΦ,hΦi,hformula,hC,hCs,hΦfix⟩ :=
    exists_diffeomorph_extension_of_partial_chart_family c.symm
      hci.contMDiffOn hc.contMDiffOn D hD hDi hK hKc hfix
  have hmap (t : ℝ) : MapsTo (D t) c.source c.source := by
    intro y hy
    by_contra hn
    have he := (hfix t (D t y) (fun hk => hn (hKc hk))).1
    have he' : D t y = y := (D t).injective he
    exact hn (he'.symm ▸ hy)
  have hformula' (t : ℝ) (y : Standard) (hy : y ∈ c.source) :
      Φ t (c y) = c (D t y) := by
    rw [(hformula t (c y)).1]
    change (if c y ∈ c.target then c (D t (c.symm (c y))) else c y) = _
    rw [ite_eq_left (c.map_source hy), c.left_inv hy]
  refine ⟨c '' K,hC,hCs,image_mono hKs,Φ,?_,?_,hΦfix,?_,?_,?_,?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hΦ
    exact hΦ.contDiff
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hΦi
    exact hΦi.contDiff
  · intro t ht x
    rw [(hformula t x).1]
    change (if x ∈ c.target then c (D t (c.symm x)) else x) = x
    by_cases hx : x ∈ c.target
    · rw [ite_eq_left hx, hzero t ht, c.right_inv hx]
    · rw [ite_eq_right hx]
  · intro t ht x
    rw [(hformula t x).1, (hformula 1 x).1]
    change (if x ∈ c.target then c (D t (c.symm x)) else x) =
      (if x ∈ c.target then c (D 1 (c.symm x)) else x)
    rw [hone t ht]
  · intro t x hx
    rw [← c.right_inv hx, hformula' t (c.symm x) (c.map_target hx)]
    exact c.map_source (hmap t (c.map_target hx))
  · apply disjoint_left.mpr
    rintro x ⟨_,⟨y,⟨hy,hys⟩,rfl⟩,rfl⟩ ⟨z,⟨hz,hzs⟩,he⟩
    rw [hformula' 1 y hys] at he
    have he' : z = D 1 y := c.injOn hzs (hmap 1 hys) he
    exact havoid y hy (he' ▸ hz)

end Poincare4D.CoreReembedding.WhitneyChartTransport
