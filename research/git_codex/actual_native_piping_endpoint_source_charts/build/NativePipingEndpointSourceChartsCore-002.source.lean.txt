import NativePipingEndpointSourceChartsLiteral

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff Manifold

namespace Poincare4D.ActualNativePipingEndpointSourceCharts
open ManifoldRelativeImmersion (IPlane)
open CoreReembedding.ActualArcWholeMove (sourceWindow)

/-- The original cap start and exit coordinates can both be restricted to
caller rooms without changing either total map or its inverse. -/
theorem nativePipingEndpointSourceChartsTarget_holds : nativePipingEndpointSourceChartsTarget := by
  intro y₀ L Ψ hΨ₀ U₀ U₁ hU₀ hU₁ hy₀ hy₁ hDisjoint
  let start : Diffeomorph IPlane IPlane ℂ ℂ ∞ := {
    toEquiv := {
      toFun := fun z => y₀ + L z
      invFun := fun x => L.symm (x - y₀)
      left_inv := by
        intro z
        change L.symm (y₀ + L z - y₀) = z
        have h : y₀ + L z - y₀ = L z := by abel
        rw [h, L.symm_apply_apply]
      right_inv := by
        intro x
        change y₀ + L (L.symm (x - y₀)) = x
        rw [L.apply_symm_apply]
        abel }
    contMDiff_toFun := (contDiff_const.add L.contDiff).contMDiff
    contMDiff_invFun := (L.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff }
  let a := (sourceWindow start.toPartialDiffeomorph U₀ hU₀).symm
  let b := (sourceWindow Ψ U₁ hU₁).symm
  have ha₀ : a.symm 0 = y₀ := by
    change y₀ + L 0 = y₀
    simp
  have haTarget : (0 : ℂ) ∈ a.target := by
    refine ⟨mem_univ _, ?_⟩
    change a.symm 0 ∈ U₀
    rwa [ha₀]
  have hbTarget : (0 : ℂ) ∈ b.target := ⟨hΨ₀, hy₁⟩
  have haSource : a.source ⊆ U₀ := fun _ hx => hx.2
  have hbSource : b.source ⊆ U₁ := fun _ hx => hx.2
  refine ⟨a,b,haTarget,hbTarget,haSource,hbSource,hDisjoint.mono haSource hbSource,
    fun _ hx => hx.1,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,
    ha₀,rfl,?_,?_⟩
  · intro x _
    exact start.toEquiv.right_inv x
  · intro x hx
    exact Ψ.toPartialEquiv.right_inv hx.1

end Poincare4D.ActualNativePipingEndpointSourceCharts
#print axioms Poincare4D.ActualNativePipingEndpointSourceCharts.nativePipingEndpointSourceChartsTarget_holds
