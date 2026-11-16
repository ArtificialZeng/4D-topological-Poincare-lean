import PCEWindowGeometry
import PCEContinuous

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.ParentCollarLead.PCE
open PCA2

/-- The remaining whole-parent continuity obligation for the actual chosen maps. -/
def ContinuousProduced (hJ : junctionSmallTarget) : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀),
    ContinuousOn (producedMap hJ sign k N ε₀ hε₀)
      (parentSide (ExplicitFiniteGeneratorTubes.radius sign k) (chosenTube hJ sign k ε₀ hε₀).coordinates.ε)

/-- Actual block openness follows from window continuity and fundamental injectivity. -/
theorem window_openEmbedding_of_continuous
    (hJ : junctionSmallTarget) (hI : FundamentalInjectivityProduced hJ)
    {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) (τ : ℝ)
    (hc : Continuous (fun q : windowDomain (ExplicitFiniteGeneratorTubes.radius sign k)
      (chosenTube hJ sign k ε₀ hε₀).coordinates.ε τ => producedMap hJ sign k N ε₀ hε₀ q)) :
    IsOpenEmbedding (fun q : windowDomain (ExplicitFiniteGeneratorTubes.radius sign k)
      (chosenTube hJ sign k ε₀ hε₀).coordinates.ε τ => producedMap hJ sign k N ε₀ hε₀ q) := by
  let δ := ExplicitFiniteGeneratorTubes.radius sign k
  let ε := (chosenTube hJ sign k ε₀ hε₀).coordinates.ε
  let U := windowHalfDomain δ ε τ
  let f : Half3 → FiniteKinkPlumbing.Space sign :=
    fun p => producedMap hJ sign k N ε₀ hε₀ (parentHalfCoordinates.symm p).val
  have hfc : ContinuousOn f U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact hc.comp (windowCoordinates δ ε τ).symm.continuous
  have hfi : InjOn f U := by
    intro p hp p' hp' heq
    let q : windowDomain δ ε τ := ⟨(parentHalfCoordinates.symm p).val, hp⟩
    let q' : windowDomain δ ε τ := ⟨(parentHalfCoordinates.symm p').val, hp'⟩
    have hqq : q = q' := phase_window_injective hJ hI sign k N ε₀ hε₀ τ heq
    apply parentHalfCoordinates.symm.injective
    exact Subtype.ext (congrArg (fun q : windowDomain δ ε τ => (q : ℂ × ℂ)) hqq)
  have hcharts : ∀ p ∈ U, ∃ e : OpenPartialHomeomorph (FiniteKinkPlumbing.Space sign) Half3,
      f p ∈ e.source ∧ ∀ z ∈ U, f z ∈ e.source →
        ((e (f z)).2.val = 0 ↔ z.2.val = 0) := by
    intro p hp
    obtain ⟨e, he, hb⟩ := block_product_halfspace_chart sign (f p)
    refine ⟨e, he, ?_⟩
    intro z hz hze
    rw [← hb (f z) hze]
    have hbd := pieceMap_boundary (chosenTube hJ sign k ε₀ hε₀) N
      (parentHalfCoordinates.symm z).val hz.1
    simpa [f, producedMap, parentHalfCoordinates] using hbd
  have hE := isOpenEmbedding_halfspace_restrict (isOpen_windowHalfDomain δ ε τ) hfc hfi hcharts
  have hcomp := hE.comp (windowCoordinates δ ε τ).isOpenEmbedding
  have heq : (fun q : windowDomain δ ε τ => f ((windowCoordinates δ ε τ) q)) =
      (fun q : windowDomain δ ε τ => producedMap hJ sign k N ε₀ hε₀ q) := by
    funext q
    simp [f, windowCoordinates]
  change IsOpenEmbedding (fun q : windowDomain δ ε τ => f ((windowCoordinates δ ε τ) q)) at hcomp
  rwa [heq] at hcomp

/-- Conditional completion with whole-parent continuity as the sole additional geometric input. -/
theorem embProduced_of_inj_of_continuous
    (hJ : junctionSmallTarget) (hI : FundamentalInjectivityProduced hJ)
    (hC : ContinuousProduced hJ) : EmbProduced hJ := by
  intro n sign k N ε₀ hε₀ τ
  apply window_openEmbedding_of_continuous hJ hI sign k N ε₀ hε₀ τ
  exact continuousOn_iff_continuous_domRestrict.mp
    ((hC n sign k N ε₀ hε₀).mono inter_subset_left)

end Poincare4D.ParentCollarLead.PCE
