import StandardIntersection

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualAdaptedWhitneyMove
open ReferenceWhitneyIsotopy ManifoldRelativeImmersion
open DifferentialGeometry.Topology.Manifold

theorem mapsTo_of_fix_compl {Y : Type*} (f : Y → Y) (hi : Injective f)
    (K U : Set Y) (hKU : K ⊆ U) (hf : ∀ x, x ∉ K → f x = x) : MapsTo f U U := by
  intro x hx
  by_contra hn
  have he : f (f x) = f x := hf (f x) (fun hk => hn (hKU hk))
  exact hn ((hi he).symm ▸ hx)

/-- The existing standard move and official partial-chart extension, in the
actual native target. This is the native consumer of the Euclidean transport
template, retaining its concrete forward and inverse chart formulas. -/
theorem native_transport
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (η : ℝ) (hη : 0 < η) (c : OpenPartialHomeomorph Standard X)
    (hc : ContMDiffOn 𝓘(ℝ,Standard) JFour ∞ c c.source)
    (hci : ContMDiffOn JFour 𝓘(ℝ,Standard) ∞ c.symm c.target)
    (hdom : whitneyDom 4 η ⊆ c.source) :
    ∃ C : Set X, IsCompact C ∧ C ⊆ c.target ∧ C ⊆ c '' whitneyDom 4 η ∧
      ∃ D : ℝ → Standard ≃ₘ[ℝ] Standard,
        ContDiff ℝ ∞ (fun q : ℝ × Standard => D q.1 q.2) ∧
        ContDiff ℝ ∞ (fun q : ℝ × Standard => (D q.1).symm q.2) ∧
        (∀ y ∈ whitneyA 4 2, D 1 y ∉ whitneyB 4 2) ∧
        (∀ t, MapsTo (D t) c.source c.source) ∧
        (∀ t, MapsTo (D t).symm c.source c.source) ∧
        ∃ Φ : ℝ → X ≃ₘ⟮JFour,JFour⟯ X,
          ContMDiff (𝓘(ℝ,ℝ).prod JFour) JFour ∞ (fun q : ℝ × X => Φ q.1 q.2) ∧
          ContMDiff (𝓘(ℝ,ℝ).prod JFour) JFour ∞ (fun q : ℝ × X => (Φ q.1).symm q.2) ∧
          (∀ t x, x ∉ C → Φ t x = x ∧ (Φ t).symm x = x) ∧
          (∀ t, t ≤ 0 → ∀ x, Φ t x = x) ∧
          (∀ t, 1 ≤ t → ∀ x, Φ t x = Φ 1 x) ∧
          (∀ t, Φ t '' c.target = c.target) ∧
          (∀ t, (Φ t).symm '' c.target = c.target) ∧
          (∀ t y, y ∈ c.source →
            Φ t (c y) = c (D t y) ∧ (Φ t).symm (c y) = c ((D t).symm y)) := by
  classical
  obtain ⟨K,hK,hKs,D,hD,hDi,hfix,hzero,hone,havoid⟩ :=
    CoreReembedding.WhitneyIsotopyDiffeomorph.exists_whitney_diffeomorph hη
  have hKc : K ⊆ c.source := hKs.trans hdom
  obtain ⟨Φ,hΦ,hΦi,hformula,hC,hCs,hΦfix⟩ :=
    exists_diffeomorph_extension_of_partial_chart_family c.symm hci hc
      D hD hDi hK hKc hfix
  have hmap (t : ℝ) : MapsTo (D t) c.source c.source :=
    mapsTo_of_fix_compl (D t) (D t).injective K c.source hKc (fun y hy => (hfix t y hy).1)
  have hmapi (t : ℝ) : MapsTo (D t).symm c.source c.source :=
    mapsTo_of_fix_compl (D t).symm (D t).symm.injective K c.source hKc (fun y hy => (hfix t y hy).2)
  have hpm (t : ℝ) : MapsTo (Φ t) c.target c.target :=
    mapsTo_of_fix_compl (Φ t) (Φ t).injective _ _ hCs (fun x hx => (hΦfix t x hx).1)
  have hpmi (t : ℝ) : MapsTo (Φ t).symm c.target c.target :=
    mapsTo_of_fix_compl (Φ t).symm (Φ t).symm.injective _ _ hCs (fun x hx => (hΦfix t x hx).2)
  refine ⟨c '' K,hC,hCs,image_mono hKs,D,hD,hDi,havoid,hmap,hmapi,
    Φ,hΦ,hΦi,hΦfix,?_,?_,?_,?_,?_⟩
  · intro t ht x
    rw [(hformula t x).1]
    change (if x ∈ c.target then c (D t (c.symm x)) else x) = x
    by_cases hx : x ∈ c.target
    · rw [ite_eq_left hx,hzero t ht,c.right_inv hx]
    · rw [ite_eq_right hx]
  · intro t ht x
    rw [(hformula t x).1,(hformula 1 x).1]
    change (if x ∈ c.target then c (D t (c.symm x)) else x) =
      (if x ∈ c.target then c (D 1 (c.symm x)) else x)
    rw [hone t ht]
  · intro t
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact hpm t hx
    · intro x hx
      exact ⟨(Φ t).symm x,hpmi t hx,(Φ t).apply_symm_apply x⟩
  · intro t
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact hpmi t hx
    · intro x hx
      exact ⟨Φ t x,hpm t hx,(Φ t).symm_apply_apply x⟩
  · intro t y hy
    constructor
    · rw [(hformula t (c y)).1]
      change (if c y ∈ c.target then c (D t (c.symm (c y))) else c y) = _
      rw [ite_eq_left (c.map_source hy),c.left_inv hy]
    · rw [(hformula t (c y)).2]
      change (if c y ∈ c.target then c ((D t).symm (c.symm (c y))) else c y) = _
      rw [ite_eq_left (c.map_source hy),c.left_inv hy]

end Poincare4D.ActualAdaptedWhitneyMove
