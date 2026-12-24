import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3OrientedStripCollars4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3FiniteProbes4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual, rather than abstract, probe conditions on the certified inner
part of a mixed Whitney filling. The finite lists are selected before
filling, from a compact carrier obtained via proper control.
The theorem makes no assertion that the generic inner region covers
the complete Whitney interior. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

private lemma stage3_sphereLocalCoreMap_at_point
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (G : CInfFramedSphere M K) (u : SphereS2) :
    sphereLocalCoreMap4D G u (sphereLocalCoord4D u) = G.core u := by
  simp only [sphereLocalCoreMap4D,sphereLocalParam4D,sphereLocalCoord4D]
  by_cases hz : 0 ≤ u.1 2
  · rw [ite_eq_left hz,ite_eq_left hz]
    change G.extMap (sphereS2HemispherePlus (sphereUPlus u),0) = _
    rw [sphereS2HemispherePlus_uPlus (by linarith : -1 < u.1 2)]
    exact G.extMap_eq u ⟨0,mem_closedBall_self zero_le_one⟩
  · rw [ite_eq_right hz,ite_eq_right hz]
    change G.extMap (sphereS2HemisphereMinusOriented (sphereUMinus u),0) = _
    rw [sphereS2HemisphereMinusOriented_uMinus (by linarith : u.1 2 < 1)]
    exact G.extMap_eq u ⟨0,mem_closedBall_self zero_le_one⟩

section ActualWhitneyProbes
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs S)

namespace Stage3MixedWhitneyArcs

/-- The actual Whitney filling for one selected mixed pair, with no sign
or probe-list hypotheses. Its certified inner region meets only one
original sheet at any given point, transversely, and avoids all selected
guiding arcs of both families, including the original dual intersections.
The full thickened framing has the reserved control diameter. -/
theorem exists_framedWhitneyDisc_with_actual_probes (k : D.κ) (δW : ControlRadius)
    (hgeom : ∀ t, δ_geom t ≤ stage3WhitneyLoopRadius δW t)
    {N : Set M}
    (hIN : D.image k ⊆ interior N)
    (hNsmall : HasControlDiameter r (stage3WhitneyLoopRadius δW) N)
    (hNavoid : Disjoint N (K ∪ ⋃ i, Set.range (P.boundary i).map)) :
    ∃ (b : Bool) (ρ_c : ℝ) (Φ_col : Euc4 → M)
      (W : FramedWhitneyDiscOnCollar4D r δW
        (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ_c Φ_col),
      0 < ρ_c ∧ ρ_c < 1 / 4 ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) ∧
      Φ_col '' Metric.thickening ρ_c parabLensBdry4D ⊆ interior N ∧
      (∀ s t : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetF (WithLp.toLp 2 ![s,t])) = D.orientedDiscStripMap k b (WithLp.toLp 2 ![s,t,(0:ℝ),0])) ∧
      (∀ t s : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetG (WithLp.toLp 2 ![t,s])) = D.sphereStripMap k (WithLp.toLp 2 ![t,s,(0:ℝ),0])) ∧
      (∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4),
        ∀ i (x : ClosedD2), IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (S.F₁ i)) p x.1) ∧
      (∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4),
        ∀ i (u : SphereS2), IsManifoldTransverseAt 4 W.wCore
          (sphereLocalCoreMap4D (S.G₁ i) u) p (sphereLocalCoord4D u)) ∧
      (∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4),
        ∀ a d : SheetDom ι, a ≠ d → sheetCore S.F₁ S.G₁ a = sheetCore S.F₁ S.G₁ d →
          W.wCore p ≠ sheetCore S.F₁ S.G₁ a) ∧
      (∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4),
        ∀ l (t : unitInterval), W.wCore p ≠ D.discArc l t ∧ W.wCore p ≠ D.sphereArc l t) := by
  classical
  let x₀ := D.discStripMap k (WithLp.toLp 2 ![(0:ℝ),0,0,0])
  obtain ⟨U,hUcpt,hU⟩ := stage3_exists_compact_probe_carrier P δW x₀
  obtain ⟨m,surf,hsurf,hcovD,hcovG⟩ := exists_stage3_finite_surface_probes S hUcpt
  obtain ⟨Z,hZfin,hZ⟩ := exists_stage3_finite_double_point_probes S hUcpt
  obtain ⟨n,curve,K_c,hcurves,hKc,hcD,hcG⟩ := D.exists_finite_guide_arc_probes hUcpt
  obtain ⟨b,ρ,Φ,W,hρ,hρlt,hsm,hinj,hbij,hN,hF,hG,htrans,hZavoid,hcavoid⟩ :=
    D.exists_oriented_framedWhitneyDisc_on_strips k δW hgeom hIN hNsmall hNavoid
      hsurf hZfin hKc hcurves
  have hx₀ : x₀ ∈ W.Ψ_W '' Metric.thickening W.r_W parabLens4D := by
    have hz : parabSheetF (WithLp.toLp 2 ![(0:ℝ),0]) ∈ parabLens4D := by
      norm_num [parabSheetF,parabLens4D]
    refine ⟨_,Metric.self_subset_thickening W.hrW_pos parabLens4D hz,?_⟩
    rw [W.eq_parabSheetF 0 0 (by rw [abs_zero]; linarith [W.hrtop_pos])
          (by rw [abs_zero]; exact div_pos W.hrtop_pos (by norm_num)),
      hF 0 0 (by rw [abs_zero]; linarith) (by rw [abs_zero]; exact div_pos hρ (by norm_num)),
      D.orientedDiscStripMap_on_arc]
  have hWsub := hU _ hx₀ W.small
  have hinner_U (p : Euc 2)
      (hp : p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4)) :
      W.wCore p ∈ U := by
    rcases hp with ⟨v,hv,rfl⟩
    have hv1 : v ∈ Metric.closedBall (0 : Euc 2) 1 :=
      Metric.closedBall_subset_closedBall (by nlinarith [sq_nonneg W.ε]) hv
    have hε : W.ε < 1 / 4 := by linarith [W.hε_le.trans (min_le_right _ _)]
    have h := lensInnerMap_mem_intLens W.hε_pos hε hv1
    apply hWsub
    exact ⟨WithLp.toLp 2 ![(0:ℝ), (lensInnerMap W.ε v) 0, (lensInnerMap W.ε v) 1, 0],
      Metric.self_subset_thickening W.hrW_pos parabLens4D
        ⟨rfl,rfl,h.1.le,h.2.1.le,h.2.2.le⟩,rfl⟩
  refine ⟨b,ρ,Φ,W,hρ,hρlt,hsm,hinj,hbij,hN,hF,hG,?_,?_,?_,?_⟩
  · intro p hp i x he
    have hx : (S.F₁ i).core x ∈ U := by
      rw [← discCoreMap4D_eq_core,← he]; exact hinner_U p hp
    obtain ⟨j,hj,hx1⟩ := hcovD i x hx
    have ht := htrans j p hp x.1 hx1
    rw [hj] at ht; exact ht he
  · intro p hp i u he
    have hu : (S.G₁ i).core u ∈ U := by
      rw [← stage3_sphereLocalCoreMap_at_point,← he]; exact hinner_U p hp
    obtain ⟨j,hj,hu1⟩ := hcovG i u hu
    have ht := htrans j p hp _ hu1
    rw [hj] at ht; exact ht he
  · intro p hp a d hne heq hw
    apply hZavoid p hp
    rw [hw]
    exact hZ a d hne heq (hw ▸ hinner_U p hp)
  · intro p hp l t
    have hu := hinner_U p hp
    constructor
    · intro he
      obtain ⟨j,z,hz,hval⟩ := hcD l t (he ▸ hu)
      exact hcavoid j p hp z hz (he.trans hval.symm)
    · intro he
      obtain ⟨j,z,hz,hval⟩ := hcG l t (he ▸ hu)
      exact hcavoid j p hp z hz (he.trans hval.symm)

end Stage3MixedWhitneyArcs
end ActualWhitneyProbes

#print axioms Stage3MixedWhitneyArcs.exists_framedWhitneyDisc_with_actual_probes
end Poincare4DModern.Core
