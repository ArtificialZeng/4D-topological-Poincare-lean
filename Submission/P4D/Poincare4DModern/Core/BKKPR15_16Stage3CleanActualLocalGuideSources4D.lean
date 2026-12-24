import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CleanActualSources4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3TaggedSourceCover4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3LocalGuideExterior4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ExternalSourceHits4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual prepared local Whitney state using only arbitrarily narrow exact current guide strips:
the two broad compact guide rectangles miss all finite compact external
chart images, so the external charts represent only stationary source
points during a Whitney move. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section ActualClean
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs S)
namespace Stage3MixedWhitneyArcs

theorem exists_clean_actual_whitney_state_with_local_guides
    (k : D.κ) {b : Bool} {δW : ControlRadius} {ρ : ℝ} {Φ : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ)
    (hρ : 0 < ρ)
    {d : ℝ} (hd : 0 < d)
    (hF : ∀ q : Euc 2, |q 0| ≤ 1+d/8 → |q 1| ≤ d/8 →
      Φ (parabSheetF q) = D.clearDiscCore k b q)
    (hG : ∀ q : Euc 2, |q 1| ≤ 1+d/8 → |q 0| ≤ d/8 →
      Φ (parabSheetG q) = D.sphereStripCore k q)
    (htrD : ∀ p ∈ parabLensInt2D, ∀ i (x : ClosedD2),
      IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (S.F₁ i)) p x.1)
    (htrG : ∀ p ∈ parabLensInt2D, ∀ i (u : SphereS2),
      IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (S.G₁ i) u) p (sphereLocalCoord4D u))
    (hnoDp : ∀ p ∈ parabLensInt2D, ∀ a d : SheetDom ι, a ≠ d →
      sheetCore S.F₁ S.G₁ a = sheetCore S.F₁ S.G₁ d → W.wCore p ≠ sheetCore S.F₁ S.G₁ a)
    (harc : ∀ p ∈ parabLensInt2D, ∀ l (t : unitInterval),
      W.wCore p ≠ D.discArc l t ∧ W.wCore p ≠ D.sphereArc l t)
    (hfinite : {pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧
      W.wCore pa.1 = sheetCore S.F₁ S.G₁ pa.2}.Finite) :
    ∃ (n : ℕ) (source : Fin n → SheetDom ι) (surf : Fin n → Euc 2 → M)
      (c : Fin n → Euc 2) (rad : Fin n → ℝ) (Q : Set M) (a r_W' r_top' : ℝ)
      (C : CleanWhitneyState W.m r_W' r_top' Φ Q
        surf (fun j => Metric.closedBall (c j) (rad j))),
      Function.Injective source ∧ (∀ j, 0 < rad j) ∧
      (∀ j, surf j = stage3ActualSourceChartMap S (source j)) ∧
      (∀ j, c j = stage3ActualSourceChartCenter (source j)) ∧
      (∀ j, Metric.closedBall (c j) (rad j) ⊆ stage3ActualSourceChartDomain (source j)) ∧
      IsClosed Q ∧ (K ∪ ⋃ i, Set.range (P.boundary i).map) ⊆ Q ∧
      0 < a ∧ a ≤ W.r_top ∧ a ≤ D.stripRadius k ∧ a ≤ d ∧
      IsCompact (stage3GuideFRect a) ∧ IsCompact (stage3GuideGRect a) ∧
      Set.MapsTo parabSheetF (stage3GuideFRect a) (Metric.thickening ρ parabLensBdry4D) ∧
      Set.MapsTo parabSheetG (stage3GuideGRect a) (Metric.thickening ρ parabLensBdry4D) ∧
      (∀ q ∈ stage3GuideFRect a, Φ (parabSheetF q) =
        D.orientedDiscStripMap k b (euc2ProdToEuc4 (q,0))) ∧
      (∀ q ∈ stage3GuideGRect a, Φ (parabSheetG q) =
        D.sphereStripMap k (euc2ProdToEuc4 (q,0))) ∧
      (∀ p ∈ parabLensInt2D, ∀ q ∈ stage3GuideFRect a,
        W.wCore p ≠ Φ (parabSheetF q)) ∧
      (∀ p ∈ parabLensInt2D, ∀ q ∈ stage3GuideGRect a,
        W.wCore p ≠ Φ (parabSheetG q)) ∧
      (∀ q ∈ stage3GuideFRect a, ∀ j, ∀ y ∈ Metric.closedBall (c j) (rad j),
        D.clearDiscCore k b q ≠ surf j y) ∧
      (∀ q ∈ stage3GuideGRect a, ∀ j, ∀ y ∈ Metric.closedBall (c j) (rad j),
        D.sphereStripCore k q ≠ surf j y) ∧
      (∀ i (x : ClosedD2), (S.F₁ i).core x ∉ Q →
        (i = (D.pair k).disc ∧ ∃ q ∈ stage3GuideFRect a,
          D.orientedDiscStripMap k b (euc2ProdToEuc4 (q,0)) = (S.F₁ i).core x ∧
          D.discStripBase k (flipEuc2 b q) = x.1) ∨
        ∃ j, ∃ q ∈ Metric.ball (c j) (rad j), stage3ActualSourceChartLift (source j) q = Sum.inl (i,x)) ∧
      (∀ i (u : SphereS2), (S.G₁ i).core u ∉ Q →
        (i = (D.pair k).sphere ∧ ∃ q ∈ stage3GuideGRect a,
          D.sphereStripMap k (euc2ProdToEuc4 (q,0)) = (S.G₁ i).core u ∧
          D.sphereStripParam k q = u) ∨
        ∃ j, ∃ q ∈ Metric.ball (c j) (rad j), stage3ActualSourceChartLift (source j) q = Sum.inr (i,u)) ∧
      (∀ j, ContMDiff (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ (surf j)) ∧
      (∀ j, surf j (c j) = sheetCore S.F₁ S.G₁ (source j)) ∧
      (∀ j, ∃ p ∈ parabLensInt2D, W.wCore p = surf j (c j)) ∧
      C.Ψ_W = W.Ψ_W ∧ C.img_sub = W.compactCarrier ∧
      r_W' ≤ W.r_W ∧ r_top' ≤ W.r_top ∧
      (∀ p ∈ parabLensInt2D, ∀ a : SheetDom ι, W.wCore p = sheetCore S.F₁ S.G₁ a →
        ∃ j, source j = a ∧ W.wCore p = surf j (c j)) ∧
      (∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 1| ≤ 1+r_top'/8 → |q 0| ≤ r_top'/8 →
        W.wCore p ≠ Φ (parabSheetG q)) := by
  have hFa (s : ℝ) (hs : |s| ≤ 1) :=
    hF (WithLp.toLp 2 ![s,(0:ℝ)]) (by change |s| ≤ _; linarith)
      (by change |(0:ℝ)| ≤ _; rw [abs_zero]; linarith)
  have hGa (s : ℝ) (hs : |s| ≤ 1) :=
    hG (WithLp.toLp 2 ![(0:ℝ),s]) (by change |s| ≤ _; linarith)
      (by change |(0:ℝ)| ≤ _; rw [abs_zero]; linarith)
  have hEqbdry := D.guiding_circle_eq_whitney_boundary_axis k W hFa hGa
  have hboundary : W.wCore '' (parabLens2D \ parabLensInt2D) ⊆ D.image k :=
    by rw [← hEqbdry]
  obtain ⟨n,source,surf,c,rad,hsource,hmap,hc,hdom,hrad,hhit,hsm,hcenter,hcover,hexact,htr,hfin,havoid⟩ :=
    exists_actual_external_hit_patches_with_source_hits D W
      (hboundary.trans (Set.subset_iUnion (fun l => D.image l) k)) htrD htrG hnoDp harc hfinite
  let d₀ := min d W.r_top
  have hd₀ : 0 < d₀ := lt_min hd W.hrtop_pos
  obtain ⟨a,ha,haa₀,haR,hFe,hGe⟩ := D.exists_guiding_strips_clear_external_of_boundary k W hEqbdry
    (fun j => (hsm j).continuous) (fun j => isCompact_closedBall _ _)
    (fun j p hp y hy he => (hexact j p hp y hy he).1) hd₀
  have hale : a ≤ W.r_top := haa₀.trans (min_le_right _ _)
  have had : a ≤ d := haa₀.trans (min_le_left _ _)
  have hFfull (q : Euc 2) (h0 : |q 0| ≤ 1+a/8) (h1 : |q 1| ≤ a/8) :
      Φ (parabSheetF q) = D.clearDiscCore k b q := hF q (by linarith) (by linarith)
  have hGfull (q : Euc 2) (h1 : |q 1| ≤ 1+a/8) (h0 : |q 0| ≤ a/8) :
      Φ (parabSheetG q) = D.sphereStripCore k q := hG q (by linarith) (by linarith)
  have hFmodel : ∀ q ∈ stage3GuideFRect a, Φ (parabSheetF q) =
      D.orientedDiscStripMap k b (euc2ProdToEuc4 (q,0)) := by
    intro q hq
    have he := hFfull q hq.1 hq.2
    have hz : (WithLp.toLp 2 ![q 0,q 1,(0:ℝ),0] : Euc4) = euc2ProdToEuc4 (q,0) := by
      ext j; fin_cases j <;> rfl
    change Φ (parabSheetF q) = D.orientedDiscStripMap k b (WithLp.toLp 2 ![q 0,q 1,(0:ℝ),0]) at he
    rwa [hz] at he
  have hGmodel : ∀ q ∈ stage3GuideGRect a, Φ (parabSheetG q) =
      D.sphereStripMap k (euc2ProdToEuc4 (q,0)) := by
    intro q hq
    have he := hGfull q hq.1 hq.2
    have hz : (WithLp.toLp 2 ![q 0,q 1,(0:ℝ),0] : Euc4) = euc2ProdToEuc4 (q,0) := by
      ext j; fin_cases j <;> rfl
    change Φ (parabSheetG q) = D.sphereStripMap k (WithLp.toLp 2 ![q 0,q 1,(0:ℝ),0]) at he
    rwa [hz] at he
  have hFclear : ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1+a/8 → |q 1| ≤ a/8 →
      W.wCore p ≠ Φ (parabSheetF q) := by
    intro p hp q h0 h1 he
    obtain ⟨x,hx⟩ := D.clearDiscCore_actual_source k b q (by linarith) (by linarith)
    have hhit0 : W.wCore p = sheetCore S.F₁ S.G₁ (Sum.inl ((D.pair k).disc,x)) :=
      he.trans ((hFfull q h0 h1).trans hx)
    obtain ⟨j,_,hj⟩ := hcover p hp _ hhit0
    exact hFe q h0 h1 j (c j) (Metric.mem_closedBall_self (hrad j).le)
      ((hFfull q h0 h1).symm.trans (he.symm.trans hj))
  have hGclear : ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 1| ≤ 1+a/8 → |q 0| ≤ a/8 →
      W.wCore p ≠ Φ (parabSheetG q) := by
    intro p hp q h1 h0 he
    have hhit0 : W.wCore p = sheetCore S.F₁ S.G₁ (Sum.inr ((D.pair k).sphere,D.sphereStripParam k q)) :=
      he.trans ((hGfull q h1 h0).trans (D.sphereStripCore_param k q))
    obtain ⟨j,_,hj⟩ := hcover p hp _ hhit0
    exact hGe q h1 h0 j (c j) (Metric.mem_closedBall_self (hrad j).le)
      ((hGfull q h1 h0).symm.trans (he.symm.trans hj))
  have h8 : 0 < a/8 := by positivity
  obtain ⟨Q,hQ,hKQ,hdis,hQF,hQG⟩ := Stage3MixedWhitneyArcs.exists_actual_tagged_source_exclusion source surf c rad D k b W hboundary
    hmap hc hrad hdom (fun p hp z he => by obtain ⟨j,hj,_⟩ := hcover p hp z he; exact ⟨j,hj⟩) h8
    (by linarith)
  have haρ : a < ρ := by linarith [W.hrtop_le,W.hrW_lt]
  have halt : a < 1 := by linarith [W.hrtop_lt,W.hlam_lt,hale]
  have hAFdom : Set.MapsTo parabSheetF (stage3GuideFRect a) (Metric.thickening ρ parabLensBdry4D) := by
    intro q hq
    have hq' : (WithLp.toLp 2 ![q 0,q 1] : Euc 2) = q := by ext j; fin_cases j <;> rfl
    apply Metric.thickening_mono haρ.le _
    rw [← hq']
    exact stage3_parabSheetF_mem_bdryThickening ha halt _ _ hq.1 hq.2
  have hAGdom : Set.MapsTo parabSheetG (stage3GuideGRect a) (Metric.thickening ρ parabLensBdry4D) := by
    intro q hq
    have hq' : (WithLp.toLp 2 ![q 0,q 1] : Euc 2) = q := by ext j; fin_cases j <;> rfl
    apply Metric.thickening_mono haρ.le _
    rw [← hq']
    exact stage3_parabSheetG_mem_bdryThickening ha halt _ _ hq.1 hq.2
  let w := min a (W.r_W/2)
  have hw : 0 < w := lt_min ha (half_pos W.hrW_pos)
  have hwa : w ≤ a := min_le_left _ _
  have hwTop : w ≤ W.r_top := hwa.trans hale
  have hwHalf : w ≤ W.r_W/2 := min_le_right _ _
  have hwW : w ≤ W.r_W := hwHalf.trans (half_le_self W.hrW_pos.le)
  have hwlt : w < 1/4 := hwTop.trans_lt (by linarith [W.hrtop_lt,W.hlam_lt])
  let C : CleanWhitneyState W.m w w Φ Q
      surf (fun j => Metric.closedBall (c j) (rad j)) :=
    { rW_pos := hw
      rtop_pos := hw
      rtop_le := le_rfl
      rtop_lt := hwlt
      Ψ_W := W.Ψ_W
      sm := W.contMDiffOn_Ψ.mono (Metric.thickening_mono hwW _)
      bij := fun z hz => W.bij_fderiv_Ψ z (Metric.thickening_mono hwW _ hz)
      eq_top := fun z hz => W.eq_topTwist_near_bdry z (Metric.thickening_mono hwTop _ hz)
      img_sub := W.compactCarrier
      img_in := Set.image_mono ((Metric.thickening_subset_cthickening _ _).trans (Metric.cthickening_mono hwHalf _))
      disj_K := fun p hp => Set.disjoint_left.mp hdis ⟨p,hp,rfl⟩
      F_disj_int := fun p hp q h0 h1 => hFclear p hp q (by linarith) (by linarith)
      self_tr := W.core_self_transv
      dp_fin := W.core_finite_dp
      dp_int := W.core_dp_int
      ext_int := fun j p hp y hy he => (hexact j p hp y hy he).1
      ext_dom_int := fun j p hp y hy he => by
        rw [(hexact j p hp y hy he).2]
        exact mem_interior.mpr ⟨Metric.ball (c j) (rad j), Metric.ball_subset_closedBall,
          Metric.isOpen_ball, Metric.mem_ball_self (hrad j)⟩
      ext_tr := htr
      ext_fin := hfin
      ext_no_dp_on_W := havoid }
  refine ⟨n,source,surf,c,rad,Q,a,w,w,C,hsource,hrad,hmap,hc,hdom,hQ,hKQ,
    ha,hale,haR,had,stage3GuideFRect_compact ha.le,stage3GuideGRect_compact ha.le,hAFdom,hAGdom,hFmodel,hGmodel,
    (fun p hp q hq => hFclear p hp q hq.1 hq.2),
    (fun p hp q hq => hGclear p hp q hq.1 hq.2),
    (fun q hq => hFe q hq.1 hq.2),(fun q hq => hGe q hq.1 hq.2),?_,?_,
    hsm,hcenter,hhit,rfl,rfl,hwW,hwTop,hcover,?_⟩
  · intro i x hx
    rcases hQF i x hx with ⟨hi,q,h0,h1,he,htg⟩|ht
    · exact Or.inl ⟨hi,q,⟨h0.le,h1.le⟩,he,htg⟩
    · exact Or.inr ht
  · intro i u hu
    rcases hQG i u hu with ⟨hi,q,h0,h1,he,htg⟩|ht
    · exact Or.inl ⟨hi,q,⟨h0.le,h1.le⟩,he,htg⟩
    · exact Or.inr ht
  · intro p hp q h0 h1
    exact hGclear p hp q (by linarith) (by linarith)

end Stage3MixedWhitneyArcs
end ActualClean
#print axioms Stage3MixedWhitneyArcs.exists_clean_actual_whitney_state_with_local_guides
end Poincare4DModern.Core
