import Poincare4DModern.Core.BKKPR15_16Stage3WholeBandWhitney4D
import Poincare4DModern.Core.BKKPR15_16Stage3OuterSlotTransverse4D
import Poincare4DModern.Core.BKKPR15_16Stage3FiniteWholeWhitney4D

/-! Add the finite actual source-labelled strict interior hit conclusion
to the whole-generic mixed Whitney filling theorem. The same prepared
output also satisfies all original whole-interior transversality and
avoidance clauses. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section WholeWhitney

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs S)

namespace Stage3MixedWhitneyArcs

private lemma wholeWhitneySphereLocalCore_eval (i : ι) (u : SphereS2) :
    sphereLocalCoreMap4D (S.G₁ i) u (sphereLocalCoord4D u) = (S.G₁ i).core u := by
  simp only [sphereLocalCoreMap4D,sphereLocalParam4D,sphereLocalCoord4D]
  by_cases hz : 0 ≤ u.1 2
  · rw [ite_eq_left hz,ite_eq_left hz]
    change (S.G₁ i).extMap (sphereS2HemispherePlus (sphereUPlus u),0) = _
    rw [sphereS2HemispherePlus_uPlus (by linarith : -1 < u.1 2)]
    exact (S.G₁ i).extMap_eq u ⟨0,mem_closedBall_self zero_le_one⟩
  · rw [ite_eq_right hz,ite_eq_right hz]
    change (S.G₁ i).extMap (sphereS2HemisphereMinusOriented (sphereUMinus u),0) = _
    rw [sphereS2HemisphereMinusOriented_uMinus (by linarith : u.1 2 < 1)]
    exact (S.G₁ i).extMap_eq u ⟨0,mem_closedBall_self zero_le_one⟩

/-- The whole strict interior of an actual controlled framed mixed Whitney
disc is transverse to every original sheet, avoids all original double
points, and misses all chosen original Whitney guiding arcs. Boundary
intersections are the original intended guiding arcs; the theorem does
not assert embeddedness of the Whitney interior or disjointness from
other Whitney-disc interiors. -/
theorem exists_whole_generic_mixed_whitney_finite (k : D.κ) (δW : ControlRadius)
    (hgeom : ∀ t, δ_geom t ≤ stage3WhitneyLoopRadius δW t)
    {N : Set M}
    (hIN : D.image k ⊆ interior N)
    (hNsmall : HasControlDiameter r (stage3WhitneyLoopRadius δW) N)
    (hNavoid : Disjoint N (K ∪ ⋃ i, Set.range (P.boundary i).map)) :
    ∃ (b : Bool) (ρ : ℝ) (Φ : Euc4 → M)
      (W : FramedWhitneyDiscOnCollar4D r δW
        (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ),
      0 < ρ ∧ ρ < 1 / 4 ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Φ (Metric.thickening ρ parabLensBdry4D) ∧
      Set.InjOn Φ (Metric.thickening ρ parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)) ∧
      Φ '' Metric.thickening ρ parabLensBdry4D ⊆ interior N ∧
      (∀ s t : ℝ, |s| ≤ 1+ρ/4 → |t| < ρ/4 →
        Φ (parabSheetF (WithLp.toLp 2 ![s,t])) = D.orientedDiscStripMap k b (WithLp.toLp 2 ![s,t,(0:ℝ),0])) ∧
      (∀ t s : ℝ, |s| ≤ 1+ρ/4 → |t| < ρ/4 →
        Φ (parabSheetG (WithLp.toLp 2 ![t,s])) = D.sphereStripMap k (WithLp.toLp 2 ![t,s,(0:ℝ),0])) ∧
      (∀ p ∈ parabLensInt2D, ∀ i (x : ClosedD2),
        IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (S.F₁ i)) p x.1) ∧
      (∀ p ∈ parabLensInt2D, ∀ i (u : SphereS2),
        IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (S.G₁ i) u) p (sphereLocalCoord4D u)) ∧
      (∀ p ∈ parabLensInt2D, ∀ a d : SheetDom ι, a ≠ d →
        sheetCore S.F₁ S.G₁ a = sheetCore S.F₁ S.G₁ d → W.wCore p ≠ sheetCore S.F₁ S.G₁ a) ∧
      (∀ p ∈ parabLensInt2D, ∀ l (t : unitInterval),
        W.wCore p ≠ D.discArc l t ∧ W.wCore p ≠ D.sphereArc l t) ∧
      {pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧
        W.wCore pa.1 = sheetCore S.F₁ S.G₁ pa.2}.Finite := by
  obtain ⟨b,ρ,Φ,W,hρ,hρlt,hρS,hlamε,hlamρ,hsm,hinj,hbij,hN,hF,hG,
    hinnerD,hinnerG,hinnerPts,hinnerArcs,houterD,houterG⟩ :=
    D.exists_actual_whitney_with_band k δW hgeom hIN hNsmall hNavoid
  let A := lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1-W.ε^2/8)
  have hslot (p : Euc 2) (hp : p ∈ parabLensInt2D) (hout : p ∉ A)
      (i : ι) (u : SphereS2) (he : W.wCore p = (S.G₁ i).core u) :
      IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (S.G₁ i) u)
          p (sphereLocalCoord4D u) ∧
        (∀ j (v : SphereS2), W.wCore p = (S.G₁ j).core v → (i,u) = (j,v)) ∧
        (∀ l (t : unitInterval), W.wCore p ≠ D.sphereArc l t) := by
    obtain ⟨hi,j,hp0,hp1⟩ := houterG p hp hout i u he
    let c := -(1/4:ℝ) + ((j.1:ℝ)+1/2)/(2*(W.m.natAbs:ℝ))
    let p_j : Euc 2 := WithLp.toLp 2 ![c,1-c^2-W.lam_box]
    let q_j : Euc 2 := WithLp.toLp 2 ![W.lam_box,c]
    let u_j := D.sphereStripParam k q_j
    have hpj : p = p_j := by
      ext z
      fin_cases z
      · exact hp0
      · change p 1 = 1-c^2-W.lam_box
        exact hp1.trans (by rw [hp0])
    obtain ⟨_,_,_,htr,huniq,harc⟩ :=
      D.actual_outer_twist_slot k W hρ hρlt hρS hsm hbij hG hlamε hlamρ j
    have he' : W.wCore p_j = (S.G₁ i).core u := hpj ▸ he
    have hu : ((D.pair k).sphere,u_j) = (i,u) := huniq i u he'
    have htag := congrArg Prod.fst hu
    have hparam : u_j = u := congrArg Prod.snd hu
    refine ⟨?_,fun j' v' he'' => ?_,fun l t => ?_⟩
    · rw [hpj,hi,← hparam]
      exact htr
    · have hnew : W.wCore p_j = (S.G₁ j').core v' := by rw [← hpj]; exact he''
      exact hu.symm.trans (huniq j' v' hnew)
    · rw [hpj]
      exact harc l t
  have hfullD : ∀ p ∈ parabLensInt2D, ∀ i (x : ClosedD2),
      IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (S.F₁ i)) p x.1 := by
    intro p hp i x
    by_cases hin : p ∈ A
    · exact hinnerD p hin i x
    · intro he
      exact False.elim (houterD p hp hin i x (he.trans (discCoreMap4D_eq_core _ _)))
  have hfullG : ∀ p ∈ parabLensInt2D, ∀ i (u : SphereS2),
      IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (S.G₁ i) u) p (sphereLocalCoord4D u) := by
    intro p hp i u
    by_cases hin : p ∈ A
    · exact hinnerG p hin i u
    · intro he
      exact (hslot p hp hin i u (he.trans (wholeWhitneySphereLocalCore_eval i u))).1 he
  have hfinite := D.wholeWhitney_finite_hits k W hρ hρlt hρS hsm hbij hG hlamε hlamρ hfullD hfullG houterD houterG
  refine ⟨b,ρ,Φ,W,hρ,hρlt,hsm,hinj,hbij,hN,hF,hG,hfullD,hfullG,?_,?_,hfinite⟩
  · intro p hp a d hne he hw
    by_cases hin : p ∈ A
    · exact hinnerPts p hin a d hne he hw
    · rcases a with ⟨i,x⟩|⟨i,u⟩
      · exact houterD p hp hin i x hw
      · rcases d with ⟨j,y⟩|⟨j,v⟩
        · exact houterD p hp hin j y (hw.trans he)
        · have hh := (hslot p hp hin i u hw).2.1 j v (hw.trans he)
          exact hne (congrArg Sum.inr hh)
  · intro p hp l t
    by_cases hin : p ∈ A
    · exact hinnerArcs p hin l t
    · constructor
      · exact houterD p hp hin (D.pair l).disc (D.α l t)
      · intro he
        exact (hslot p hp hin (D.pair l).sphere (D.β l t) he).2.2 l t he

end Stage3MixedWhitneyArcs
end WholeWhitney

#print axioms Stage3MixedWhitneyArcs.exists_whole_generic_mixed_whitney_finite
end Poincare4DModern.Core
