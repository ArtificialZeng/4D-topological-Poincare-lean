import B2SInteriorManifoldRankTarget
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
set_option autoImplicit false

open Set Metric Function Topology
open scoped ContDiff Manifold

namespace Poincare4D.B2S

variable {L : Type} [TopologicalSpace L] [ChartedSpace E4 L]

/-- The original manifold chart reads the injective derivative at its center.
Postcomposing that readout with a linear left inverse gives an invertible
derivative, hence an actual open set of injectivity by the inverse function theorem. -/
theorem exists_open_injOn_of_manifold_rank (g : ℂ → L)
    (hg : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ g) (z : ℂ)
    (hrank : Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) g z)) :
    ∃ O : Set ℂ, IsOpen O ∧ z ∈ O ∧ InjOn g O := by
  let φ := extChartAt 𝓘(ℝ,E4) (g z)
  let c : ℂ → E4 := φ ∘ g
  have hc : ContDiffAt ℝ ∞ c z := (contMDiffAt_iff_target.mp (hg z)).2.contDiffAt
  have hread : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) g z = fderiv ℝ c z := by
    have h := (hg.mdifferentiable (by simp) z).mfderiv_abuse
    change mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) g z = fderivWithin ℝ c (range (id : ℂ → ℂ)) z at h
    rwa [range_id, fderivWithin_univ] at h
  have hcRank : Injective (fderiv ℝ c z) := by
    intro v w hvw
    apply hrank (a₁ := v) (a₂ := w)
    rwa [hread]
  obtain ⟨A, hA⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hcRank
  let f : ℂ → ℂ := A ∘ c
  have hf : ContDiffAt ℝ ∞ f z := A.contDiff.contDiffAt.comp z hc
  have hlinear : A.comp (fderiv ℝ c z) = ContinuousLinearMap.id ℝ ℂ := by
    ext v
    exact hA v
  have hfd : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ) z := by
    change HasFDerivAt (A ∘ c) (ContinuousLinearMap.id ℝ ℂ) z
    rw [← hlinear]
    exact A.hasFDerivAt.comp z (hc.differentiableAt (by simp)).hasFDerivAt
  let E := hf.toOpenPartialHomeomorph f hfd (by simp)
  refine ⟨E.source, E.open_source, hf.mem_toOpenPartialHomeomorph_source hfd (by simp), ?_⟩
  intro x hx y hy hxy
  apply E.injOn hx hy
  exact congrArg (A ∘ φ) hxy

/-- One open injective neighborhood of the whole original circle. The
off-diagonal open set uses only the Hausdorff topology of the target. -/
theorem exists_open_injOn_of_manifold_circle [T2Space L]
    (g : ℂ → L) (hg : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ g)
    (hinj : InjOn g (sphere (0 : ℂ) 1))
    (hRank : ∀ z ∈ sphere (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) g z)) :
    ∃ O : Set ℂ, IsOpen O ∧ sphere (0 : ℂ) 1 ⊆ O ∧ InjOn g O := by
  classical
  have hloc (z : Circle) : ∃ O : Set ℂ, IsOpen O ∧ z.val ∈ O ∧ InjOn g O :=
    exists_open_injOn_of_manifold_rank g hg z.val (hRank z.val z.property)
  choose V hV hzV hVin using hloc
  let Q : Set (ℂ × ℂ) := {p | g p.1 ≠ g p.2} ∪ ⋃ z : Circle, V z ×ˢ V z
  have hsep : IsOpen {p : ℂ × ℂ | g p.1 ≠ g p.2} :=
    (isClosed_eq (hg.continuous.comp continuous_fst)
      (hg.continuous.comp continuous_snd)).isOpen_compl
  have hQ : IsOpen Q := hsep.union (isOpen_iUnion fun z => (hV z).prod (hV z))
  have hcover : sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1 ⊆ Q := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    by_cases he : g x = g y
    · have hxy : x = y := hinj hx hy he
      subst y
      let z : Circle := ⟨x, hx⟩
      exact Or.inr (mem_iUnion.mpr ⟨z, hzV z, hzV z⟩)
    · exact Or.inl he
  have hc := isCompact_sphere (0 : ℂ) 1
  obtain ⟨P, R, hP, hR, hSP, hSR, hPR⟩ := generalized_tube_lemma hc hc hQ hcover
  refine ⟨P ∩ R, hP.inter hR, fun z hz => ⟨hSP hz, hSR hz⟩, ?_⟩
  intro x hx y hy he
  rcases hPR (show (x, y) ∈ P ×ˢ R from ⟨hx.1, hy.2⟩) with hne | hloc
  · exact (hne he).elim
  · obtain ⟨z, hz⟩ := mem_iUnion.mp hloc
    exact hVin z hz.1 hz.2 he

end Poincare4D.B2S
