import ActualCurveBump
import FixedCurvePatchStep

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualProtectedCurveAvoidance
open ManifoldRelativeImmersion ManifoldRelativeCompletion CoreReembedding.WhitneyGeneralPosition

/-- Original RAW protected curve versus movable disk point. The chart,
genuine compact bump and curve-zero/open coincidence neighbourhoods are
all constructed before genuine Sard chooses the SAME patch parameter. -/
theorem protectedCurveAvoidanceTarget_holds : protectedCurveAvoidanceTarget := by
  intro X _ _ _ _ d hd c hc U hU t0 y hy hprotected heq hint G hG h0G ε hε
  let e := nativeInteriorChart (d (c t0))
  obtain ⟨ρ,T,W,B⟩ := exists_actual_curve_bump_region d hd c hc.continuous U hU
    t0 y hy hprotected heq hint
  have hbound : ∀ z,‖ρ z‖≤1 := by
    intro z
    rw [Real.norm_of_nonneg (B.bounds z).1]
    exact (B.bounds z).2
  obtain ⟨v,β,hv,hvG,hdef,hβ,hrel,hfixed,hfree⟩ :=
    fixedCurvePatchStepTarget_holds X e d hd c hc ρ B.smooth B.compact hbound
      (fun z hz=>(B.support hz).2) U (fun z hz=>(B.support hz).1)
      W B.open_pairs (fun q hq=>⟨(B.local_data q hq).2.2.1,(B.local_data q hq).2.2.2⟩)
      (fun q hq=>⟨B.curve_zero _ (B.local_data q hq).1,(B.local_data q hq).2.1⟩)
      ∅ isCompact_empty (by intro q hq; exact False.elim hq) G hG h0G ε hε
  refine ⟨ρ,T,W,v,β,B.smooth,B.compact,B.bounds,B.support,B.open_curve,B.curve_center,
    B.curve_zero,B.open_pairs,B.pair_center,B.local_data,hv,hvG,hdef,hβ,hrel,hfixed,?_,?_⟩
  · intro t ht
    rw [hdef]
    exact curve_patch_fixed_of_zero e d ρ v _ (B.curve_zero t ht)
  · intro q hq
    exact hfree q (Or.inr hq)

#print axioms protectedCurveAvoidanceTarget_holds
end Poincare4D.ActualProtectedCurveAvoidance
