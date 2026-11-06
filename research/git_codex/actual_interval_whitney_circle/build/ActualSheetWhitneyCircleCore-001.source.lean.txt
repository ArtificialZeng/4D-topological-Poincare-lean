import ActualSheetWhitneyCircleLiteral
import IntervalWhitneyCircleCore

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology

namespace Poincare4D.ActualIntervalWhitneyCircle
open ManifoldRelativeImmersion (IPlane JFour)

/-- The existing clean arcs have nonzero physical velocity wherever the
opposing disk differential is known to be injective. -/
theorem actual_sheet_whitney_circle : actualSheetWhitneyCircleTarget := by
  intro X ι _ _ _ _ S g R E hSmoothS hSmoothG hRankS hRankG hClean i j hij
  obtain ⟨Γ,Δ,hΓ0,hΓ1,hΔ0,hΔ1,hΓinj,hΔinj,hΓsmooth,hΔsmooth,hΓregular,hΔregular,
    hAvoid,hPhysicalΓ,hPhysicalΔ,hCross⟩ := hClean i j hij
  obtain ⟨hSmoothA,hVelocityA⟩ :=
    ActualAmbientRegularWhitneyBoundaryArcs.sphere_curve_comp_regular S
      hSmoothS hRankS Γ hΓsmooth hΓregular
  have hΔmanifold : ContMDiff 𝓘(ℝ,ℝ) IPlane ∞ Δ := hΔsmooth.contMDiff
  have hSmoothB : ContMDiff 𝓘(ℝ,ℝ) JFour ∞ (g ∘ Δ) := hSmoothG.comp hΔmanifold
  have hVelocityB : ∀ t ∈ Icc (0:ℝ) 1,
      mfderiv 𝓘(ℝ,ℝ) JFour (g ∘ Δ) t (1:ℝ) ≠ 0 := by
    intro t ht hZero
    have hChain := mfderiv_comp_apply (g := g) (f := Δ) (x := t)
      (hSmoothG.mdifferentiableAt (by simp)) (hΔmanifold.mdifferentiableAt (by simp)) (1:ℝ)
    have hDisk : Δ t ∈ Metric.closedBall (0:ℂ) R := Metric.ball_subset_closedBall (hAvoid t ht).2.1
    have hInner : mfderiv 𝓘(ℝ,ℝ) IPlane Δ t (1:ℝ) = 0 :=
      hRankG (Δ t) hDisk ((hChain.symm.trans hZero).trans (map_zero _).symm)
    have hDerivative : mfderiv 𝓘(ℝ,ℝ) IPlane Δ t (1:ℝ) = deriv Δ t := by
      rw [mfderiv_eq_fderiv]
      rfl
    exact hΔregular t (hDerivative.symm.trans hInner)
  have h0 : (S ∘ Γ) 0 = (g ∘ Δ) 0 := by
    change S (Γ 0) = g (Δ 0)
    rw [hΓ0,hΔ0]
    exact (E i).property
  have h1 : (S ∘ Γ) 1 = (g ∘ Δ) 1 := by
    change S (Γ 1) = g (Δ 1)
    rw [hΓ1,hΔ1]
    exact (E j).property
  have hCrossUnit (s t : unitInterval) : S (Γ s.val) = g (Δ t.val) ↔
      (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
    constructor
    · intro he
      rcases (hCross _ s.property _ t.property).mp he with h | h
      · exact Or.inl ⟨Subtype.ext h.1,Subtype.ext h.2⟩
      · exact Or.inr ⟨Subtype.ext h.1,Subtype.ext h.2⟩
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact h0
      · exact h1
  refine ⟨Γ,Δ,hΓ0,hΓ1,hΔ0,hΔ1,hΓinj,hΔinj,hΓsmooth,hΔsmooth,hΓregular,hΔregular,
    hAvoid,hPhysicalΓ,hPhysicalΔ,hCross,hSmoothA,hSmoothB,fun t _ => hVelocityA t,hVelocityB,?_⟩
  exact actual_interval_whitney_circle X (S ∘ Γ) (g ∘ Δ) hSmoothA hSmoothB
    hPhysicalΓ hPhysicalΔ (fun t _ => hVelocityA t) hVelocityB h0 h1 hCrossUnit

end Poincare4D.ActualIntervalWhitneyCircle
#print axioms Poincare4D.ActualIntervalWhitneyCircle.actual_sheet_whitney_circle
