import ActualFourDimensionalEmbeddedArc
import ActualControlledOpenEndPaths
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualOriginalRegularEndArcs

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- Genuine transport back to the ORIGINAL Euclidean4 model, including the
nonzero tangent vector, rather than silently substituting a different model. -/
theorem exists_original_model_regular_arc {D : Set M} (hD : IsOpen D)
    {p q : M} (hpq : p ≠ q) (hjoin : JoinedIn D p q) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Euclidean4) ∞ γ ∧
      γ 0 = p ∧ γ 1 = q ∧ (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D) ∧
      InjOn γ (Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Euclidean4) γ t (1 : ℝ) ≠ 0 := by
  let e : Euclidean4 ≃L[ℝ] (Fin 4 → ℝ) := EuclideanSpace.equiv (Fin 4) ℝ
  let I4 := (𝓘(ℝ, Euclidean4)).transContinuousLinearEquiv e
  letI : I4.Boundaryless := by
    constructor
    change range ((𝓘(ℝ, Euclidean4)).transContinuousLinearEquiv e) = univ
    rw [ModelWithCorners.transContinuousLinearEquiv_range,
      ModelWithCorners.range_eq_univ, image_univ, e.surjective.range_eq]
  obtain ⟨γ,hγ,h0,h1,hDγ,hinj,himm⟩ :=
    ActualFourDimensionalEmbeddedArc.exists_regular_embedded_arc I4 hD hpq hjoin
  have hγold : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Euclidean4) ∞ γ := by
    simpa only [I4, ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_right]
      using hγ
  refine ⟨γ,hγold,h0,h1,hDγ,hinj,?_⟩
  intro t ht hz
  let d : M ≃ₘ⟮𝓘(ℝ, Euclidean4), I4⟯ M :=
    ContinuousLinearEquiv.toTransContinuousLinearEquiv (𝓘(ℝ, Euclidean4)) M e
  have hc := mfderiv_comp_apply t
    (d.mdifferentiable (by simp) (γ t))
    (hγold.mdifferentiable (by simp) t) (1 : ℝ)
  have heq : d ∘ γ = γ := rfl
  rw [heq,hz,map_zero] at hc
  exact himm t ht hc

open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualControlledOpenEndPaths

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- The actual original realization supplies regular embedded boundary arcs
in the previous OPEN physical-end region, from its actual next-tail component
relation. No desired path, regular seed, embedding, or changed W is an input. -/
theorem exists_original_controlled_regular_end_arcs (R : OriginalRealization U) :
    ∃ j : ℕ → ℕ, j 0 = 0 ∧ StrictMono j ∧ (∀ m : ℕ, ∃ n : ℕ, m < j n) ∧
      ∀ n : ℕ,
        (∀ p q : P, p ≠ q → bottom (U : Set P) p ∈ retainedSet R (j (n+1)) →
          bottom (U : Set P) q ∈ connectedComponentIn (retainedSet R (j (n+1)))
            (bottom (U : Set P) p) →
          ∃ γ : ℝ → P, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Euclidean4) ∞ γ ∧
            γ 0 = p ∧ γ 1 = q ∧
            (∀ t ∈ Icc (0 : ℝ) 1,
              bottom (U : Set P) (γ t) ∈ interior (retainedSet R (j n))) ∧
            InjOn γ (Icc (0 : ℝ) 1) ∧
            ∀ t ∈ Icc (0 : ℝ) 1,
              mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Euclidean4) γ t (1 : ℝ) ≠ 0) ∧
        (∀ p q : U, p ≠ q → top (U : Set P) p ∈ retainedSet R (j (n+1)) →
          top (U : Set P) q ∈ connectedComponentIn (retainedSet R (j (n+1)))
            (top (U : Set P) p) →
          ∃ γ : ℝ → U, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Euclidean4) ∞ γ ∧
            γ 0 = p ∧ γ 1 = q ∧
            (∀ t ∈ Icc (0 : ℝ) 1,
              top (U : Set P) (γ t) ∈ interior (retainedSet R (j n))) ∧
            InjOn γ (Icc (0 : ℝ) 1) ∧
            ∀ t ∈ Icc (0 : ℝ) 1,
              mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Euclidean4) γ t (1 : ℝ) ≠ 0) := by
  obtain ⟨j,h0,hmono,hcofinal,hpaths⟩ := exists_original_controlled_open_end_paths R
  refine ⟨j,h0,hmono,hcofinal,?_⟩
  intro n
  obtain ⟨hbot,htop,hbotpath,htoppath⟩ := hpaths n
  constructor
  · intro p q hpq hp hq
    exact exists_original_model_regular_arc hbot hpq (hbotpath p q hp hq)
  · intro p q hpq hp hq
    exact exists_original_model_regular_arc htop hpq (htoppath p q hp hq)

/-- Sigma compactness of the ORIGINAL bottom end is supplied by the stored
actual compact exhaustion and retraction, not an extra geometric input. -/
theorem original_bottom_sigmaCompact (R : OriginalRealization U) : SigmaCompactSpace P := by
  refine ⟨⟨fun n => R.bottom_retraction '' R.original_exhaustion n, ?_, ?_⟩⟩
  · intro n
    exact (R.original_exhaustion.isCompact n).image R.bottom_retraction.continuous
  · apply iUnion_eq_univ_iff.mpr
    intro p
    obtain ⟨n,hn⟩ := R.original_exhaustion.exists_mem (bottom (U : Set P) p)
    refine ⟨n,bottom (U : Set P) p,hn,?_⟩
    exact DFunLike.congr_fun R.bottom_retracts p

/-- The same actual compact exhaustion supplies the ORIGINAL top-end
sigma compactness independently of a desired tube or metric. -/
theorem original_top_sigmaCompact (R : OriginalRealization U) : SigmaCompactSpace U := by
  refine ⟨⟨fun n => R.top_retraction '' R.original_exhaustion n, ?_, ?_⟩⟩
  · intro n
    exact (R.original_exhaustion.isCompact n).image R.top_retraction.continuous
  · apply iUnion_eq_univ_iff.mpr
    intro p
    obtain ⟨n,hn⟩ := R.original_exhaustion.exists_mem (top (U : Set P) p)
    refine ⟨n,top (U : Set P) p,hn,?_⟩
    exact DFunLike.congr_fun R.top_retracts p

end Poincare4D.ActualOriginalRegularEndArcs
