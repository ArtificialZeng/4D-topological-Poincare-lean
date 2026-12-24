import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ActualHitPatches4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ClearGuidingStrips4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3TriplePoints4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3FramedWhitneyCarriers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The actual prepared mixed Whitney filling supplies the exact
CleanWhitneyState consumed by the compiled triple-point elimination:
complete finite external source charts, with compact patches and
unique hits, stationary-sheet clearance by narrowing, and all
previous framing and compact-carrier control. -/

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

/-- A fully actual clean state from the selected whole-generic Whitney
disc. The external branch family is chosen from its finite actual
strict hits. Only normal and top widths are shrunk; the original
framing map, core, boundary twist integer and compact carrier remain. -/
theorem exists_clean_actual_whitney_state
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
      (c : Fin n → Euc 2) (rad : Fin n → ℝ) (r_W' r_top' : ℝ)
      (C : CleanWhitneyState W.m r_W' r_top' Φ (K ∪ ⋃ i, Set.range (P.boundary i).map)
        surf (fun j => Metric.closedBall (c j) (rad j))),
      Function.Injective source ∧ (∀ j, 0 < rad j) ∧
      (∀ j, ContMDiff (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ (surf j)) ∧
      (∀ j, surf j (c j) = sheetCore S.F₁ S.G₁ (source j)) ∧
      C.Ψ_W = W.Ψ_W ∧ C.img_sub = W.compactCarrier ∧
      r_W' ≤ W.r_W ∧ r_top' ≤ W.r_top ∧
      (∀ p ∈ parabLensInt2D, ∀ a : SheetDom ι, W.wCore p = sheetCore S.F₁ S.G₁ a →
        ∃ j, source j = a ∧ W.wCore p = surf j (c j)) ∧
      (∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 1| ≤ 1+r_top'/8 → |q 0| ≤ r_top'/8 →
        W.wCore p ≠ Φ (parabSheetG q)) := by
  have hboundary : W.wCore '' (parabLens2D \ parabLensInt2D) ⊆ ⋃ l, D.image l :=
    (whitney_boundary_in_guiding_circle D k W hρ hF hG).trans (Set.subset_iUnion (fun l => D.image l) k)
  obtain ⟨n,source,surf,c,rad,hsource,hrad,hsm,hcenter,hcover,hexact,htr,hfin,havoid⟩ :=
    exists_actual_external_hit_patches D W hboundary htrD htrG hnoDp harc hfinite
  obtain ⟨a,ha,hale,hFclear,hGclear⟩ := D.exists_clear_guiding_strip_width k W hρ hF hG harc hfinite
  let w := min a (W.r_W/2)
  have hw : 0 < w := lt_min ha (half_pos W.hrW_pos)
  have hwa : w ≤ a := min_le_left _ _
  have hwTop : w ≤ W.r_top := hwa.trans hale
  have hwHalf : w ≤ W.r_W/2 := min_le_right _ _
  have hwW : w ≤ W.r_W := hwHalf.trans (half_le_self W.hrW_pos.le)
  have hwlt : w < 1/4 := hwTop.trans_lt (by linarith [W.hrtop_lt,W.hlam_lt])
  let C : CleanWhitneyState W.m w w Φ (K ∪ ⋃ i, Set.range (P.boundary i).map)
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
      disj_K := fun p hp => Set.disjoint_left.mp W.disj_K
        ⟨WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0],
          Metric.self_subset_thickening W.hrW_pos _ ⟨rfl,rfl,hp.1,hp.2.1,hp.2.2⟩,rfl⟩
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
  refine ⟨n,source,surf,c,rad,w,w,C,hsource,hrad,hsm,hcenter,rfl,rfl,hwW,hwTop,hcover,?_⟩
  intro p hp q h0 h1
  exact hGclear p hp q (by linarith) (by linarith)

end Stage3MixedWhitneyArcs
end ActualClean

#print axioms Stage3MixedWhitneyArcs.exists_clean_actual_whitney_state
end Poincare4DModern.Core
