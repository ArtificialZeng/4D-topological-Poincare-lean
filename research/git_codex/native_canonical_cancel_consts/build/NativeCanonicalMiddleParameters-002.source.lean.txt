import NativeCanonicalCancelConsts
import NativeMiddleField

/-! The existing actual middle-field parameters on the same internally
constructed canonical full constants. No additional geometric premise. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CanonicalCancelConsts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets CancelAxisTube CancelBufferCone
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
  {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))} {ε : ℝ}

namespace CanonicalFullCancelConsts
variable (C : CanonicalFullCancelConsts D F hp hq ε)
  (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hε : 0<ε)
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (hlt : g p+2*ε<g q)

/-- Literal reference choices, using the actual middle-field record. -/
def middleParameters : NativeMiddleField.Parameters D F hq := by
  have buf := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
  dsimp only at buf
  have hη : 0<bufferEta D hp hq ε := buf.eta_pos
  have hνlt : upperEps D hq ε<ε := buf.eps_right.2.1
  have hc : g p+lowerEps D hp ε<g q-upperEps D hq ε := buf.c_lt
  have hsl : a<g p+lowerEps D hp ε-bufferEta D hp hq ε := buf.strip_left
  have hsr : g q-upperEps D hq ε+bufferEta D hp hq ε<b := buf.strip_right
  exact {
    ν := C.cone.data.ν
    η := bufferEta D hp hq ε
    δ := C.consts.δ
    δ' := C.consts.δ'
    c₁ := g p+C.cone.data.γ
    c₂ := g q-C.cone.data.ν
    σ := C.cone.σ
    lam := 1/(C.cone.data.ν-bufferEta D hp hq ε)+1
    hν := C.cone.data.hν
    hη := hη
    hδ := C.consts.hδ
    hδδ' := C.consts.hδδ'
    hc := C.cone.data.levels
    hc₂ := rfl
    hc₂ab := by rw [C.cone.nu_eq];constructor <;> linarith
    hreg := by
      rw [C.cone.gamma_eq,C.cone.nu_eq]
      intro x hx
      exact buf.tube_flow_domain ⟨hx.1.le,hx.2.le⟩
    hkq := C.cone.data.hkq
    hσ := C.cone.sigma_cases
    hwidth := by
      rw [C.cone.nu_eq]
      linarith [C.consts.hδ'ε,(hchart q hq).2] }

/-- All parameter choices are literal values on the same full constants. -/
theorem middleParameters_values :
    let M := C.middleParameters hg hε hchart hlt
    M.ν=C.cone.data.ν ∧ M.η=bufferEta D hp hq ε ∧
    M.c₁=g p+C.cone.data.γ ∧ M.c₂=g q-C.cone.data.ν ∧
    M.δ=C.consts.δ ∧ M.δ'=C.consts.δ' ∧ M.σ=C.cone.σ ∧
    M.lam=1/(C.cone.data.ν-bufferEta D hp hq ε)+1 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem middleParameters_nu_sub_eta_pos :
    0<(C.middleParameters hg hε hchart hlt).ν-
      (C.middleParameters hg hε hchart hlt).η := by
  change 0<C.cone.data.ν-bufferEta D hp hq ε
  rw [C.cone.nu_eq]
  have buf := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
  have hη : bufferEta D hp hq ε<upperEps D hq ε-(D.chart q hq).r₀^2/2 := buf.eta_right
  nlinarith [sq_nonneg (D.chart q hq).r₀]

theorem middleParameters_lam_bound :
    let M := C.middleParameters hg hε hchart hlt
    1/(M.ν-M.η)<M.lam := by
  change 1/(C.cone.data.ν-bufferEta D hp hq ε)<
    1/(C.cone.data.ν-bufferEta D hp hq ε)+1
  linarith

theorem middleParameters_lam_pos : 0<(C.middleParameters hg hε hchart hlt).lam := by
  have hpos := one_div_pos.mpr (C.middleParameters_nu_sub_eta_pos hg hε hchart hlt)
  exact hpos.trans (C.middleParameters_lam_bound hg hε hchart hlt)
end CanonicalFullCancelConsts

/-- The original good pair supplies both full constants and actual middle
parameters together, with no additional input data. -/
theorem exists_canonical_full_cancel_parameters
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hε : 0<ε) (hgood : F.nativeGoodPairAt ε p q hp hq)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) :
    ∃ C : CanonicalFullCancelConsts D F hp hq ε,
    ∃ M : NativeMiddleField.Parameters D F hq,
      M.ν=C.cone.data.ν ∧ M.η=bufferEta D hp hq ε ∧
      M.c₁=g p+C.cone.data.γ ∧ M.c₂=g q-C.cone.data.ν ∧
      M.δ=C.consts.δ ∧ M.δ'=C.consts.δ' ∧ M.σ=C.cone.σ ∧
      M.lam=1/(C.cone.data.ν-bufferEta D hp hq ε)+1 := by
  obtain ⟨C⟩ := exists_canonical_full_cancel_consts D F hp hq hg hε hgood hchart hlt
  exact ⟨C,C.middleParameters hg hε hchart hlt,C.middleParameters_values hg hε hchart hlt⟩

end Poincare4D.NativeRelativeCriticalSwap.CanonicalCancelConsts
