import InteriorPositionTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualInteriorPositionTransport
open ManifoldArcRealization.FiniteFamilyDiskClearing
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H H' M M' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace H M] [ChartedSpace H' M']
  {J : ModelWithCorners ℝ E H} {K : ModelWithCorners ℝ E' H'}
  {HN N : Type*} [TopologicalSpace HN] [TopologicalSpace N] [ChartedSpace HN N]
  {I : ModelWithCorners ℝ ℂ HN}

/-- Derivative equality uses the actual equality of ambient basepoints,
explicitly removing the native tangentSpaceCast, not a guessed defeq. -/
theorem derivative_of_comp_germ
    (e : M' → M) (he : IsLocalDiffeomorph K J ∞ e)
    (β : ℂ → M') (η : ℂ → M) (p : ℂ)
    (hβ : MDifferentiableAt 𝓘(ℝ,ℂ) K β p)
    (hgerm : (e ∘ β) =ᶠ[𝓝 p] η) (v : ℂ) :
    mfderiv 𝓘(ℝ,ℂ) J η p v =
      mfderiv K J e (β p) (mfderiv 𝓘(ℝ,ℂ) K β p v) := by
  have hc := mfderiv_comp (I:=𝓘(ℝ,ℂ)) (I':=K) (I'':=J) p
    ((he (β p)).mdifferentiableAt (by simp)) hβ
  have hcast (w : E) : tangentSpaceCast J (η p) ((e ∘ β) p) w = w := by
    rw [hgerm.self_of_nhds]
    rfl
  have hh := congrArg (fun L => L v) (hgerm.mfderiv_eq (I:=𝓘(ℝ,ℂ)) (I':=J))
  change mfderiv 𝓘(ℝ,ℂ) J (e ∘ β) p v =
    tangentSpaceCast J (η p) ((e ∘ β) p) (mfderiv 𝓘(ℝ,ℂ) J η p v) at hh
  rw [hcast, hc] at hh
  exact hh.symm

omit [TopologicalSpace M] [TopologicalSpace M'] in
/-- Parametrize the lifted sheet with the very same original source chart. -/
theorem chart_param_germ
    (c : PartialDiffeomorph I 𝓘(ℝ,ℂ) N ℂ ∞) (hz : (0:ℂ)∈c.target)
    (e : M' → M) (f : N → M) (f' : N → M') (η : ℂ → M)
    (hef : ∀ x, e (f' x)=f x)
    (hform : ∀ x∈c.source, f x=η (c x)) :
    (e ∘ (f' ∘ c.symm)) =ᶠ[𝓝 (0:ℂ)] η := by
  filter_upwards [c.open_target.mem_nhds hz] with z hzt
  change e (f' (c.symm z)) = η z
  exact (hef _).trans ((hform _ (c.map_target hzt)).trans (congrArg η (c.right_inv hzt)))

end Poincare4D.ActualInteriorPositionTransport
