import NativeCancelDynamicsTools
noncomputable section
set_option autoImplicit false
open Set Filter DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology
namespace Poincare4D.NativeCancelSmoothTransfer
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (Fin n → ℝ) H}
  [IsManifold I ∞ M] [T2Space M]
/-- Native C1 uniqueness transfers smoothness to the GIVEN flow. -/
theorem contMDiff_time (S : (x:M)→TangentSpace I x)
    (hs : ContMDiff I I.tangent 1 (fun x=>(⟨x,S x⟩ : TangentBundle I M)))
    (Φ Ψ : Flow ℝ M)
    (hΦ : ∀x, IsMIntegralCurve (fun t=>Φ t x) S)
    (hΨ : ∀x, IsMIntegralCurve (fun t=>Ψ t x) S)
    (hsm : ContMDiff (𝓘(ℝ,ℝ).prod I) I ∞ (fun z:ℝ×M=>Ψ z.1 z.2)) (t : ℝ) :
    ContMDiff I I ∞ (Φ t) := by
  have heq : (Φ t : M→M)=Ψ t := by
    funext x
    exact congrFun (NativeFlow.integralCurve_eq (I:=I) (t₀:=0) hs (hΦ x) (hΨ x)
      (by simp only [Φ.map_zero_apply,Ψ.map_zero_apply])) t
  rw [heq]
  exact hsm.comp (contMDiff_const.prodMk contMDiff_id)
end Poincare4D.NativeCancelSmoothTransfer
