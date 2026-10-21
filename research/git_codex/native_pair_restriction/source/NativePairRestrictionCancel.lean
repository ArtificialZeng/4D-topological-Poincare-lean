import NativePairRestrictionCore

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativePairRestrictionCancel
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeHighPairTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b a₁ a₂ : ℝ}
  {crit : Finset (CappedCylinder (U:Set P))} {p q : CappedCylinder (U:Set P)}
  {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

open NativePairRestrictionTargets NativePairRestrictionCore NativeFiniteDisjointCancelTargets

/-- The original many-critical good pair itself forces distinct endpoints;
no extra p-ne-q premise is needed for cancellation. -/
theorem good_pair_distinct (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D)
    (hp : p∈crit) (hq : q∈crit) {ε : ℝ} (good : F.nativeGoodPairAt ε p q hp hq) : p≠q := by
  intro he
  subst q
  have hk0 := good.1
  obtain ⟨hk1,_,_⟩ := good.2
  have hk1' : (D.chart p hp).k=1 := hk1
  omega

/-- CP2: same original F/good pair, actual deterministic restricted D/F,
internal RawCancelPair and actual root open-end cancellation. -/
theorem nativePairRestrictionCancelTarget_holds :
    nativePairRestrictionCancelTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)
      (a₁:=a₁) (a₂:=a₂) (crit:=crit) (p:=p) (q:=q) := by
  intro hg hM D F hp hq ha hcut hb hpImage hqImage hclear ε hε good hchart gap
  let Dp := restrictedStrip D hp hq ha hb hpImage hqImage hclear
  let Fp := restrictedFlow D hp hq ha hb hpImage hqImage hclear F
  let data : RawCancelPair (U:=U) g a₁ a₂ := {
    p := p
    q := q
    D := Dp
    F := Fp
    hp := by simp
    hq := by simp
    ε := ε
    hε := hε
    good := good
    chart := by
      intro r hr
      exact hchart r (pair_mem hp hq hr) (by
        simpa only [Finset.mem_insert,Finset.mem_singleton] using hr)
    gap := gap }
  obtain ⟨h,hm,hs,hn,O,hO,hends,heq⟩ :=
    NativeOpenEndPair.nativeOpenEndPairTarget_holds a₁ a₂ data hg
  have H : WindowResult g h a₁ a₂ := ⟨hm,hs,hn,O,hO,hends,heq⟩
  have S := NativeHighPairPreservation.survivorResult_of_window hg
    (restrictedMorseStrip D hp hq ha hb hpImage hqImage hclear hg hM hcut) H
  exact ⟨h,H,S⟩

/-- CP3: reuse the existing one-window record mapper on the same produced
h; unchanged f0/f1 and all three actual old neighbourhoods shrunk openly. -/
theorem nativePairRestrictionOriginalTarget_holds :
    nativePairRestrictionOriginalTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)
      (a₁:=a₁) (a₂:=a₂) (crit:=crit) (p:=p) (q:=q) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀ hg hM D F hp hq ha hcut hb hpImage hqImage hclear ε hε good hchart gap
  obtain ⟨h,H,S⟩ := nativePairRestrictionCancelTarget_holds
    hg hM D F hp hq ha hcut hb hpImage hqImage hclear hε good hchart gap
  obtain ⟨O,hO,hends,heq⟩ := H.openEnds
  exact ⟨h,H,S,⟨NativeHighPairPreservation.originalData_of_window D₀ H S O hO hends heq⟩⟩

#print axioms nativePairRestrictionCancelTarget_holds
#print axioms nativePairRestrictionOriginalTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.NativePairRestrictionCancel
