import ProtectedCurveTarget
import CompactParameterTube

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualProtectedCurveAvoidance
open FiniteNativePatchFamily

/-- Genuine compact old curve-free regions persist by the CLOSED diagonal
in the actual T2 target. No target metric or infinite intersection is used. -/
theorem exists_open_curve_free_parameter_tube
    {P X : Type} [TopologicalSpace P] [Zero P] [TopologicalSpace X] [T2Space X]
    (f : P → ℂ → X) (c : ℝ → ℂ) (hc : Continuous c)
    (L : Set CurvePair) (hL : IsCompact L)
    (hf : ∀ q∈L,ContinuousAt (uncurry f) (0,c q.1) ∧
      ContinuousAt (uncurry f) (0,q.2)) (hfree : CurveFreeOn (f 0) c L) :
    ∃ V : Set P,IsOpen V ∧ 0∈V ∧ ∀ v∈V,CurveFreeOn (f v) c L := by
  let D : Set (X × X) := {p | p.1=p.2}
  have hD : IsClosed D := isClosed_eq continuous_fst continuous_snd
  let F : P × CurvePair → X × X := fun p=>(f p.1 (c p.2.1),f p.1 p.2.2)
  have hFc : ∀ q∈L,ContinuousAt F (0,q) := by
    intro q hq
    have h := hf q hq
    have ha : ContinuousAt (fun p : P × CurvePair=>f p.1 (c p.2.1)) (0,q) :=
      ContinuousAt.comp_of_eq (g:=uncurry f) (f:=fun p : P × CurvePair=>(p.1,c p.2.1))
        h.1 (continuousAt_fst.prodMk (hc.continuousAt.comp continuousAt_snd.fst)) rfl
    have hb : ContinuousAt (fun p : P × CurvePair=>f p.1 p.2.2) (0,q) :=
      ContinuousAt.comp_of_eq (g:=uncurry f) (f:=fun p : P × CurvePair=>(p.1,p.2.2))
        h.2 (continuousAt_fst.prodMk continuousAt_snd.snd) rfl
    exact ha.prodMk hb
  obtain ⟨V,hVo,h0V,hV⟩ := compact_parameter_open_tube F L hL Dᶜ hD.isOpen_compl hFc
    (fun q hq=>hfree q hq)
  exact ⟨V,hVo,h0V,fun v hv q hq=>hV v hv q hq⟩

end Poincare4D.ActualProtectedCurveAvoidance
