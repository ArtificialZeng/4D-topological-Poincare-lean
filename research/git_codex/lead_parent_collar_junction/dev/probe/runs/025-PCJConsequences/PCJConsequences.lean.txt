import PCJModelPair

noncomputable section
set_option autoImplicit false
open Set Metric Topology Filter
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

/-- J3 closure step on the exact R2 box. The interior inequality is an explicit input. -/
theorem pcj_strong_mono_closed {f : ℂ × ℂ → ℂ × ℂ} {j : Bool} {δ ρ η p μ : ℝ}
    (hf : ContinuousOn f (jBoxR2 j δ ρ η))
    (hm : ∀ q ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im < 0},
      ∀ r ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im < 0},
      μ * nsq (q - r) ≤ jPair p j (f q - f r) (q - r))
    {q r : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im ≤ 0})
    (hr : r ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im ≤ 0}) :
    μ * nsq (q - r) ≤ jPair p j (f q - f r) (q - r) := by
  let sh : ℝ → ℂ × ℂ → ℂ × ℂ := fun t z => (z.1 - (t : ℂ) * Complex.I, z.2)
  have hshim : ∀ t z, (sh t z).1.im = z.1.im - t := by intro t z; simp [sh]
  have hmem : ∀ z ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im ≤ 0},
      ∀ᶠ t in 𝓝[>] (0 : ℝ), sh t z ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im < 0} := by
    intro z hz
    have hgap : 0 < η - |z.1.im| := by linarith [hz.1.2.1]
    filter_upwards [Ioo_mem_nhdsGT hgap] with t ht
    have hzi : z.1.im ≤ 0 := hz.2
    have ht0 : 0 < t := ht.1
    have him : (sh t z).1.im < 0 := by rw [hshim]; linarith
    refine ⟨⟨by simpa [sh] using hz.1.1, ?_, by simpa [sh] using hz.1.2.2.1, Or.inl him⟩, him⟩
    rw [hshim, abs_lt]
    constructor
    · have := neg_abs_le z.1.im; linarith [ht.2]
    · linarith [ht.1, hz.1.2.1, le_abs_self z.1.im]
  have hlim : ∀ z ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im ≤ 0},
      Tendsto (fun t => f (sh t z)) (𝓝[>] 0) (𝓝 (f z)) := by
    intro z hz
    have hc := hf.continuousAt ((pcj_isOpen_box j δ ρ η).mem_nhds hz.1)
    have hs : Tendsto (fun t => sh t z) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
      have hcont : Continuous (fun t : ℝ => sh t z) := by dsimp [sh]; fun_prop
      have he : sh 0 z = z := by simp [sh]
      simpa [he] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hc.tendsto.comp hs
  have hd : ∀ t, sh t q - sh t r = q - r := by intro t; ext <;> simp [sh]
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), μ * nsq (q - r) ≤
      jPair p j (f (sh t q) - f (sh t r)) (q - r) := by
    filter_upwards [hmem q hq, hmem r hr] with t htq htr
    rw [← hd t]
    exact hm _ htq _ htr
  have hc : Continuous (fun y : ℂ × ℂ => jPair p j y (q - r)) := by unfold jPair; fun_prop
  exact ge_of_tendsto ((hc.tendsto _).comp ((hlim q hq).sub (hlim r hr))) hev

/-- The J4 injectivity implication; actual-map coercivity is still required. -/
theorem pcj_inj_of_coercive {f : ℂ × ℂ → ℂ × ℂ} {S : Set (ℂ × ℂ)} {j : Bool} {p μ : ℝ}
    (hμ : 0 < μ) (hm : ∀ q ∈ S, ∀ r ∈ S,
      μ * nsq (q - r) ≤ jPair p j (f q - f r) (q - r)) : InjOn f S := by
  intro q hq r hr he
  have h := hm q hq r hr
  rw [he, sub_self] at h
  have hz : jPair p j (0 : ℂ × ℂ) (q - r) = 0 := by simp [jPair]
  rw [hz] at h
  have hn : 0 ≤ nsq (q - r) := by unfold nsq; positivity
  exact sub_eq_zero.mp (nsq_eq_zero (by nlinarith))

/-- Finite-dimensional derivative invertibility from coercivity at the actual point. -/
theorem pcj_inv_of_coercive {A : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)} {j : Bool} {p μ : ℝ}
    (hμ : 0 < μ) (hm : ∀ v, μ * nsq v ≤ jPair p j (A v) v) : A.IsInvertible := by
  have hker : ∀ v, A v = 0 → v = 0 := by
    intro v hv
    have h := hm v
    rw [hv] at h
    have hz : jPair p j (0 : ℂ × ℂ) v = 0 := by simp [jPair]
    rw [hz] at h
    have hn : 0 ≤ nsq v := by unfold nsq; positivity
    exact nsq_eq_zero (by nlinarith)
  have hinj : Function.Injective (A : (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ)) := by
    intro v w he
    apply sub_eq_zero.mp
    apply hker
    change A v = A w at he
    rw [map_sub, he, sub_self]
  exact ⟨(LinearEquiv.ofInjectiveEndo (A : (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ)) hinj).toContinuousLinearEquiv,
    by ext x <;> rfl⟩

/-- The exact R2 negative-depth image is open, conditional on actual derivative invertibility. -/
theorem pcj_open_image {f : ℂ × ℂ → ℂ × ℂ} {j : Bool} {δ ρ η : ℝ}
    (hf : ContDiffOn ℝ ∞ f (jBoxR2 j δ ρ η))
    (hi : ∀ q ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im ≤ 0}, (fderiv ℝ f q).IsInvertible) :
    IsOpen (f '' (jBoxR2 j δ ρ η ∩ {q | q.1.im < 0})) := by
  have hu : IsOpen (jBoxR2 j δ ρ η ∩ {q | q.1.im < 0}) :=
    (pcj_isOpen_box j δ ρ η).inter (isOpen_lt (by fun_prop) continuous_const)
  have hinv : ∀ q ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im < 0}, (fderiv ℝ f q).IsInvertible := by
    intro q hq
    have hh : q.1.im < 0 := hq.2
    exact hi q ⟨hq.1, hh.le⟩
  exact (ift_package_on hu (hf.mono inter_subset_left) hinv).1 _ subset_rfl hu

end Poincare4D.ParentCollarLead
