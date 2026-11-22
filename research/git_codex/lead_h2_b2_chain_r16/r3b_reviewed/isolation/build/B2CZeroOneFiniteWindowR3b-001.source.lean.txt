import B2CIsolatedZeroOneDataR3b

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff Topology Classical
namespace Poincare4D.B2S.ZeroOne
open Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def mkIsolatedWindowOfFinite
    {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P} {Z : RelTriad U}
    [IsManifold fiveModel ∞ (W U)]

    {D : BoundaryData Z} {A : StandaloneR3b.AdmissibleInputR3 D}
    (S : StandaloneR3b.AdmissibleState A) (p q : W U) (a b : ℝ)
    (hPC : p ∈ Crit S.val) (hQC : q ∈ Crit S.val)
    (hP : Index S.val p = 0) (hQ : Index S.val q = 1)
    (hw : a < S.val.f p ∧ S.val.f p < S.val.f q ∧ S.val.f q < b)
    {crit : Finset (W U)} (G : GradientLikeStrip fiveModel S.val.f a b crit)
    (F : RelativeGradientFlow G) (hBand : StandaloneR3b.B2CActiveStripBand A S.val G)
    (hCrit : ∀ x, S.val.f x ∈ Ioo a b → (IsCriticalPointAt nativeModel S.val.f x ↔ x = p ∨ x = q))
    (hc : ∀ x, x ∈ crit ↔ x = p ∨ x = q) (ε : ℝ) (hε : 0 < ε)
    (hp : p ∈ crit) (hq : q ∈ crit) (hr : 2*ε < G.rm q hq^2)
    (hGood : F.nativeGoodPairAt ε p q hp hq) : StandaloneR3b.B2CIsolatedZeroOneWindowR3b S := by
  have he : crit = {p,q} := Finset.ext (fun x => by rw [hc,Finset.mem_insert,Finset.mem_singleton])
  subst crit
  exact ⟨p,q,hPC,hQC,hP,hQ,a,b,hw,G,F,hBand,hCrit,ε,hε,hr,hGood⟩

end Poincare4D.B2S.ZeroOne
