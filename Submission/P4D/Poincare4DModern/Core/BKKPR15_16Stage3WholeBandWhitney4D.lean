import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ExactCollarCapture4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ActualWhitneyProbes4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WhitneyDiscGlueBandMargin4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Whole transition-band refinement for the actual mixed Whitney discs.
The shrunk collar exactly captures the two participating original sheets.
Consequently its strict model lens interior misses the entire locally
finite original core family. Use this closed subset in the perturbation
construction and obtain actual inner genericity with no transition gap,
plus explicit classification of all remaining outer-collar hits. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section WholeBand
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs S)

/-- The closed original core union, not the immersed full framed
neighborhoods (which the strict lens may intersect). -/
def stage3CoreUnion (S : Stage2BalancedDETData P δ) : Set M :=
  ⋃ i, Set.range (S.F₁ i).core ∪ Set.range (S.G₁ i).core

theorem stage3CoreUnion_closed (S : Stage2BalancedDETData P δ) : IsClosed (stage3CoreUnion S) :=
  (S.FG_lf.subset fun i => Set.union_subset_union
    (S.F₁ i).range_core_subset (S.G₁ i).range_core_subset).isClosed_iUnion
    (fun i => ((isCompact_range (S.F₁ i).core.continuous).union
      (isCompact_range (S.G₁ i).core.continuous)).isClosed)

private lemma stage3CoreUnion_disc (i : ι) (x : ClosedD2) :
    (S.F₁ i).core x ∈ stage3CoreUnion S :=
  Set.mem_iUnion.mpr ⟨i,Or.inl ⟨x,rfl⟩⟩

private lemma stage3CoreUnion_sphere (i : ι) (u : SphereS2) :
    (S.G₁ i).core u ∈ stage3CoreUnion S :=
  Set.mem_iUnion.mpr ⟨i,Or.inr ⟨u,rfl⟩⟩

private lemma stage3CoreUnion_sheet (a : SheetDom ι) :
    sheetCore S.F₁ S.G₁ a ∈ stage3CoreUnion S := by
  rcases a with ⟨i,x⟩|⟨i,u⟩
  · exact stage3CoreUnion_disc i x
  · exact stage3CoreUnion_sphere i u

namespace Stage3MixedWhitneyArcs

private lemma actual_sphereCore_eval (i : ι) (u : SphereS2) :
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

/-- Normalized exact collar plus actual filling whose generic probe region
extends all the way to the outer collar: the transition band contains
NO original core hits. In the outer collar an interior point cannot hit
a disc and can hit a sphere only at its own explicit twist slots. -/
theorem exists_actual_whitney_with_band (k : D.κ) (δW : ControlRadius)
    (hgeom : ∀ t, δ_geom t ≤ stage3WhitneyLoopRadius δW t)
    {N : Set M}
    (hIN : D.image k ⊆ interior N)
    (hNsmall : HasControlDiameter r (stage3WhitneyLoopRadius δW) N)
    (hNavoid : Disjoint N (K ∪ ⋃ i, Set.range (P.boundary i).map)) :
    ∃ (b : Bool) (ρ : ℝ) (Φ : Euc4 → M)
      (W : FramedWhitneyDiscOnCollar4D r δW
        (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ),
      0 < ρ ∧ ρ < 1 / 4 ∧ ρ ≤ D.stripRadius k ∧
      34 * W.lam_box < (3 / 4 : ℝ) * W.ε ∧ 81 * W.lam_box < ρ / 8 ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (Metric.thickening ρ parabLensBdry4D) ∧
      Set.InjOn Φ (Metric.thickening ρ parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)) ∧
      Φ '' Metric.thickening ρ parabLensBdry4D ⊆ interior N ∧
      (∀ s t : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
        Φ (parabSheetF (WithLp.toLp 2 ![s,t])) = D.orientedDiscStripMap k b (WithLp.toLp 2 ![s,t,(0:ℝ),0])) ∧
      (∀ t s : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
        Φ (parabSheetG (WithLp.toLp 2 ![t,s])) = D.sphereStripMap k (WithLp.toLp 2 ![t,s,(0:ℝ),0])) ∧
      (∀ p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8),
        ∀ i (x : ClosedD2), IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (S.F₁ i)) p x.1) ∧
      (∀ p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8),
        ∀ i (u : SphereS2), IsManifoldTransverseAt 4 W.wCore
          (sphereLocalCoreMap4D (S.G₁ i) u) p (sphereLocalCoord4D u)) ∧
      (∀ p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8),
        ∀ a d : SheetDom ι, a ≠ d → sheetCore S.F₁ S.G₁ a = sheetCore S.F₁ S.G₁ d →
          W.wCore p ≠ sheetCore S.F₁ S.G₁ a) ∧
      (∀ p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8),
        ∀ l (t : unitInterval), W.wCore p ≠ D.discArc l t ∧ W.wCore p ≠ D.sphereArc l t) ∧
      (∀ p ∈ parabLensInt2D, p ∉ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8) →
        ∀ i (x : ClosedD2), W.wCore p ≠ (S.F₁ i).core x) ∧
      (∀ p ∈ parabLensInt2D, p ∉ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8) →
        ∀ i (u : SphereS2), W.wCore p = (S.G₁ i).core u →
          i = (D.pair k).sphere ∧ ∃ j : Fin W.m.natAbs,
            p 0 = -(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (W.m.natAbs : ℝ)) ∧
            p 1 = 1 - (p 0) ^ 2 - W.lam_box) := by
  classical
  let x₀ := D.discStripMap k (WithLp.toLp 2 ![(0:ℝ),0,0,0])
  obtain ⟨U,hUcpt,hU⟩ := stage3_exists_compact_probe_carrier P δW x₀
  obtain ⟨m,surf,hsurf,hcovD,hcovG⟩ := exists_stage3_finite_surface_probes S hUcpt
  obtain ⟨Z,hZfin,hZ⟩ := exists_stage3_finite_double_point_probes S hUcpt
  obtain ⟨n,curve,K_c,hcurves,hKc,hcD,hcG⟩ := D.exists_finite_guide_arc_probes hUcpt
  obtain ⟨b,ρ₀,Φ,hρ₀,hρ₀lt,hs0,hi0,hb0,hN0,hF0,hG0⟩ :=
    D.exists_oriented_controlled_collar_on_strips k hIN
  obtain ⟨ρc,hρc,hρcle,hcapF0,hcapG0⟩ := D.exists_exact_shrunken_collar hρ₀ hs0 hi0 hF0 hG0
  let ρ := min ρc (D.stripRadius k)
  have hρ : 0 < ρ := lt_min hρc (D.stripRadius_pos k)
  have hρS : ρ ≤ D.stripRadius k := min_le_right _ _
  have hρle : ρ ≤ ρ₀ := (min_le_left _ _).trans hρcle
  have hρlt : ρ < 1/4 := hρle.trans_lt hρ₀lt
  have hcapF z hz := hcapF0 z (Metric.thickening_mono (min_le_left ρc (D.stripRadius k)) _ hz)
  have hcapG z hz := hcapG0 z (Metric.thickening_mono (min_le_left ρc (D.stripRadius k)) _ hz)
  have hsub := Metric.thickening_mono hρle parabLensBdry4D
  have hsm := hs0.mono hsub
  have hinj := hi0.mono hsub
  have hbij := fun z hz => hb0 z (hsub hz)
  have hN := (Set.image_mono hsub).trans hN0
  have hF : ∀ s t : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
      Φ (parabSheetF (WithLp.toLp 2 ![s,t])) = D.orientedDiscStripMap k b (WithLp.toLp 2 ![s,t,(0:ℝ),0]) :=
    fun s t hs ht => hF0 s t (by linarith) (by linarith)
  have hG : ∀ t s : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
      Φ (parabSheetG (WithLp.toLp 2 ![t,s])) = D.sphereStripMap k (WithLp.toLp 2 ![t,s,(0:ℝ),0]) :=
    fun t s hs ht => hG0 t s (by linarith) (by linarith)
  have hQclear : ∀ p ∈ parabLensInt2D,
      (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0] : Euc4) ∈ Metric.thickening ρ parabLensBdry4D →
      Φ (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0]) ∉ stage3CoreUnion S := by
    intro p hp hz hQ
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hQ
    rcases hi with ⟨x,hx⟩|⟨u,hu⟩
    · obtain ⟨_,q,hq,_⟩ := hcapF _ hz i x hx.symm
      have h1 : p 0 = q 0 := congrArg (fun z : Euc4 => z 1) hq
      have h2 : p 1 = q 0 ^ 2 - 1 := congrArg (fun z : Euc4 => z 2) hq
      rw [← h1] at h2
      exact (ne_of_gt hp.2.1) h2
    · obtain ⟨_,q,hq,_⟩ := hcapG _ hz i u hu.symm
      have h1 : p 0 = q 1 := congrArg (fun z : Euc4 => z 1) hq
      have h2 : p 1 = 1 - q 1 ^ 2 := congrArg (fun z : Euc4 => z 2) hq
      rw [← h1] at h2
      exact (ne_of_lt hp.2.2) h2
  obtain ⟨W,τ,hτlo,hτhi,hlamε,hlamρ,htrans,hZavoid,hcavoid,hband,houter⟩ :=
    exists_framed_whitney_disc_on_collar_band_margin_4d P.continuous_r
      (fun t => chainControlRadius_le_self _ (by omega) t)
      (fun _ => le_rfl) (fun _ => le_rfl)
      P.isClosed_K_union_bdy (stage3_whitney_one_connected P δW hgeom)
      hρ hρlt hsm hinj hbij (hNsmall.mono (hN.trans interior_subset))
      (hNavoid.mono_left (hN.trans interior_subset))
      (stage3CoreUnion_closed S) hQclear hsurf hZfin hKc hcurves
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
      (hp : p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ) :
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
  refine ⟨b,ρ,Φ,W,hρ,hρlt,hρS,hlamε,hlamρ,hsm,hinj,hbij,hN,hF,hG,?_,?_,?_,?_,?_,?_⟩
  · intro p hp i x he
    by_cases hi : p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ
    · have hx : (S.F₁ i).core x ∈ U := by
        rw [← discCoreMap4D_eq_core,← he]; exact hinner_U p hi
      obtain ⟨j,hj,hx1⟩ := hcovD i x hx
      have ht := htrans j p hi x.1 hx1
      rw [hj] at ht; exact ht he
    · exact False.elim (hband p hp hi (by
        rw [he,discCoreMap4D_eq_core]; exact stage3CoreUnion_disc i x))
  · intro p hp i u he
    by_cases hi : p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ
    · have hu : (S.G₁ i).core u ∈ U := by
        rw [← actual_sphereCore_eval,← he]; exact hinner_U p hi
      obtain ⟨j,hj,hu1⟩ := hcovG i u hu
      have ht := htrans j p hi _ hu1
      rw [hj] at ht; exact ht he
    · exact False.elim (hband p hp hi (by
        rw [he,actual_sphereCore_eval]; exact stage3CoreUnion_sphere i u))
  · intro p hp a d hne heq hw
    by_cases hi : p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ
    · apply hZavoid p hi
      rw [hw]; exact hZ a d hne heq (hw ▸ hinner_U p hi)
    · exact hband p hp hi (hw.symm ▸ stage3CoreUnion_sheet a)
  · intro p hp l t
    by_cases hi : p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ
    · have hu := hinner_U p hi
      constructor
      · intro he
        obtain ⟨j,z,hz,hval⟩ := hcD l t (he ▸ hu)
        exact hcavoid j p hi z hz (he.trans hval.symm)
      · intro he
        obtain ⟨j,z,hz,hval⟩ := hcG l t (he ▸ hu)
        exact hcavoid j p hi z hz (he.trans hval.symm)
    · constructor
      · intro he; apply hband p hp hi; rw [he]
        exact stage3CoreUnion_disc (D.pair l).disc (D.α l t)
      · intro he; apply hband p hp hi; rw [he]
        exact stage3CoreUnion_sphere (D.pair l).sphere (D.β l t)
  · intro p hp hout i x he
    unfold FramedWhitneyDiscOnCollar4D.wCore at he
    rw [W.core_outer_eq_collarTwist p (parabLensInt2D_subset_parabLens2D hp) hout] at he
    obtain ⟨_,q,hq,_⟩ := hcapF _ (houter p (parabLensInt2D_subset_parabLens2D hp) hout) i x he
    exact (collarTwistMap_core_meet_sheets W.m W.hlam_pos W.hlam_lt hp.1 hp.2.1 hp.2.2).1 q hq
  · intro p hp hout i u he
    unfold FramedWhitneyDiscOnCollar4D.wCore at he
    rw [W.core_outer_eq_collarTwist p (parabLensInt2D_subset_parabLens2D hp) hout] at he
    obtain ⟨hi,q,hq,_⟩ := hcapG _ (houter p (parabLensInt2D_subset_parabLens2D hp) hout) i u he
    exact ⟨hi,(collarTwistMap_core_meet_sheets W.m W.hlam_pos W.hlam_lt hp.1 hp.2.1 hp.2.2).2.mp ⟨q,hq⟩⟩

end Stage3MixedWhitneyArcs
end WholeBand

#print axioms stage3CoreUnion_closed
#print axioms Stage3MixedWhitneyArcs.exists_actual_whitney_with_band
end Poincare4DModern.Core
