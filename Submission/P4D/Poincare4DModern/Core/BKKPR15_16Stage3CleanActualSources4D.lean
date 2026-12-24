import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CleanActualWhitney4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ActualSourceExclusion4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CleanRebase4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The actual prepared local Whitney state with a full closed excluded
source obstacle. Both broad compact guide rectangles are selected
before any subsequent triple splitting or shear; full-guide envelope
control can use these exact rectangles at all subsequent widths. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

def stage3GuideFRect (a : ℝ) : Set (Euc 2) :=
  {q | |q 0| ≤ 1+a/8 ∧ |q 1| ≤ a/8}

def stage3GuideGRect (a : ℝ) : Set (Euc 2) :=
  {q | |q 1| ≤ 1+a/8 ∧ |q 0| ≤ a/8}

theorem stage3GuideFRect_compact {a : ℝ} (ha : 0 ≤ a) :
    IsCompact (stage3GuideFRect a) := by
  refine (isCompact_closedBall (0:Euc 2) (2+a)).of_isClosed_subset
    ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).continuous.abs continuous_const).inter
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).continuous.abs continuous_const)) ?_
  intro q hq
  rw [mem_closedBall_zero_iff]
  have hsq : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]; simp [Real.norm_eq_abs,sq_abs]
  have h0 : q 0 ^ 2 ≤ (1+a/8)^2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 0),hq.1]
  have h1 : q 1 ^ 2 ≤ (a/8)^2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 1),hq.2]
  nlinarith [norm_nonneg q]

theorem stage3GuideGRect_compact {a : ℝ} (ha : 0 ≤ a) :
    IsCompact (stage3GuideGRect a) := by
  refine (isCompact_closedBall (0:Euc 2) (2+a)).of_isClosed_subset
    ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).continuous.abs continuous_const).inter
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).continuous.abs continuous_const)) ?_
  intro q hq
  rw [mem_closedBall_zero_iff]
  have hsq : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]; simp [Real.norm_eq_abs,sq_abs]
  have h0 : q 1 ^ 2 ≤ (1+a/8)^2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 1),hq.1]
  have h1 : q 0 ^ 2 ≤ (a/8)^2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 0),hq.2]
  nlinarith [norm_nonneg q]

section ActualClean
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs S)
namespace Stage3MixedWhitneyArcs

theorem exists_clean_actual_whitney_state_with_sources
    (k : D.κ) {b : Bool} {δW : ControlRadius} {ρ : ℝ} {Φ : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ)
    (hρ : 0 < ρ)
    (hF : ∀ s t : ℝ, |s| ≤ 1+ρ/4 → |t| < ρ/4 →
      Φ (parabSheetF (WithLp.toLp 2 ![s,t])) = D.orientedDiscStripMap k b (WithLp.toLp 2 ![s,t,(0:ℝ),0]))
    (hG : ∀ t s : ℝ, |s| ≤ 1+ρ/4 → |t| < ρ/4 →
      Φ (parabSheetG (WithLp.toLp 2 ![t,s])) = D.sphereStripMap k (WithLp.toLp 2 ![t,s,(0:ℝ),0]))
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
      0 < a ∧ a ≤ W.r_top ∧
      IsCompact (stage3GuideFRect a) ∧ IsCompact (stage3GuideGRect a) ∧
      Set.MapsTo parabSheetF (stage3GuideFRect a) (Metric.thickening ρ parabLensBdry4D) ∧
      Set.MapsTo parabSheetG (stage3GuideGRect a) (Metric.thickening ρ parabLensBdry4D) ∧
      (∀ p ∈ parabLensInt2D, ∀ q ∈ stage3GuideFRect a,
        W.wCore p ≠ Φ (parabSheetF q)) ∧
      (∀ p ∈ parabLensInt2D, ∀ q ∈ stage3GuideGRect a,
        W.wCore p ≠ Φ (parabSheetG q)) ∧
      (∀ i (x : ClosedD2), (S.F₁ i).core x ∉ Q →
        (i = (D.pair k).disc ∧ ∃ q ∈ stage3GuideFRect a,
          D.orientedDiscStripMap k b (euc2ProdToEuc4 (q,0)) = (S.F₁ i).core x) ∨
        ∃ j, ∃ q ∈ Metric.ball (c j) (rad j), surf j q = (S.F₁ i).core x) ∧
      (∀ i (u : SphereS2), (S.G₁ i).core u ∉ Q →
        (i = (D.pair k).sphere ∧ ∃ q ∈ stage3GuideGRect a,
          D.sphereStripMap k (euc2ProdToEuc4 (q,0)) = (S.G₁ i).core u) ∨
        ∃ j, ∃ q ∈ Metric.ball (c j) (rad j), surf j q = (S.G₁ i).core u) ∧
      (∀ j, ContMDiff (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ (surf j)) ∧
      (∀ j, surf j (c j) = sheetCore S.F₁ S.G₁ (source j)) ∧
      C.Ψ_W = W.Ψ_W ∧ C.img_sub = W.compactCarrier ∧
      r_W' ≤ W.r_W ∧ r_top' ≤ W.r_top ∧
      (∀ p ∈ parabLensInt2D, ∀ a : SheetDom ι, W.wCore p = sheetCore S.F₁ S.G₁ a →
        ∃ j, source j = a ∧ W.wCore p = surf j (c j)) ∧
      (∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 1| ≤ 1+r_top'/8 → |q 0| ≤ r_top'/8 →
        W.wCore p ≠ Φ (parabSheetG q)) := by
  have hboundary := whitney_boundary_in_guiding_circle D k W hρ hF hG
  obtain ⟨n,source,surf,c,rad,hsource,hmap,hc,hdom,hrad,hsm,hcenter,hcover,hexact,htr,hfin,havoid⟩ :=
    exists_actual_external_hit_patches_with_sources D W
      (hboundary.trans (Set.subset_iUnion (fun l => D.image l) k)) htrD htrG hnoDp harc hfinite
  obtain ⟨a,ha,hale,hFclear,hGclear⟩ := D.exists_clear_guiding_strip_width k W hρ hF hG harc hfinite
  have h8 : 0 < a/8 := by positivity
  obtain ⟨Q,hQ,hKQ,hdis,hQF,hQG⟩ := Stage3MixedWhitneyArcs.exists_actual_source_exclusion source surf c rad D k b W hboundary
    hmap hc hrad (fun p hp z he => by obtain ⟨j,hj,_⟩ := hcover p hp z he; exact ⟨j,hj⟩) h8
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
    ha,hale,stage3GuideFRect_compact ha.le,stage3GuideGRect_compact ha.le,hAFdom,hAGdom,
    (fun p hp q hq => hFclear p hp q hq.1 hq.2),
    (fun p hp q hq => hGclear p hp q hq.1 hq.2),?_,?_,
    hsm,hcenter,rfl,rfl,hwW,hwTop,hcover,?_⟩
  · intro i x hx
    rcases hQF i x hx with ⟨hi,q,h0,h1,he⟩|ht
    · exact Or.inl ⟨hi,q,⟨h0.le,h1.le⟩,he⟩
    · exact Or.inr ht
  · intro i u hu
    rcases hQG i u hu with ⟨hi,q,h0,h1,he⟩|ht
    · exact Or.inl ⟨hi,q,⟨h0.le,h1.le⟩,he⟩
    · exact Or.inr ht
  · intro p hp q h0 h1
    exact hGclear p hp q (by linarith) (by linarith)

end Stage3MixedWhitneyArcs
end ActualClean
#print axioms stage3GuideFRect_compact
#print axioms stage3GuideGRect_compact
#print axioms Stage3MixedWhitneyArcs.exists_clean_actual_whitney_state_with_sources
end Poincare4DModern.Core
