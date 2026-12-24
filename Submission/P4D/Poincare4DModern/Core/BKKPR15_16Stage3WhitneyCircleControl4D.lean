import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3AmbientWhitneyArcs4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WhitneyDiscGlue4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The control radii and neighborhoods of the actual mixed Whitney circles.
The radius budget accounts separately for loop filling, the two enlargement
steps in the framing construction, and the ambient boundary neighborhoods. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- Radius before the last enlargement in the Whitney-disc framing construction. -/
def stage3WhitneyInnerRadius (δW : ControlRadius) : ControlRadius :=
  chainControlRadius δW 2 (by omega)

/-- Radius of the continuous Whitney disc obtained from controlled loop filling. -/
def stage3WhitneyFillRadius (δW : ControlRadius) : ControlRadius :=
  chainControlRadius (stage3WhitneyInnerRadius δW) 2 (by omega)

/-- Smallness required of the entire framed boundary collar. -/
def stage3WhitneyLoopRadius (δW : ControlRadius) : ControlRadius :=
  chainControlRadius (stage3WhitneyFillRadius δW) 2 (by omega)

/-- The initial disc and sphere radii: two hops join points on the two sheets,
then three hops give the ambient compact neighborhood of the Whitney circle. -/
def stage3WhitneySourceRadius (δW : ControlRadius) : ControlRadius :=
  chainControlRadius (chainControlRadius (stage3WhitneyLoopRadius δW) 3 (by omega)) 2 (by omega)

/-- Stage 1/2 input radius leaving room for the actual mixed Whitney discs.
It includes the Stage 2 eight-hop tube bound. -/
def stage3WhitneyInputRadius (δW : ControlRadius) : ControlRadius :=
  chainControlRadius (stage3WhitneySourceRadius δW) 8 (by omega)

lemma stage3WhitneyInputRadius_le_loop (δW : ControlRadius) (t : HalfLine) :
    stage3WhitneyInputRadius δW t ≤ stage3WhitneyLoopRadius δW t :=
  (chainControlRadius_le_self _ (by omega) t).trans
    ((chainControlRadius_le_self _ (by omega) t).trans
      (chainControlRadius_le_self _ (by omega) t))

section ActualCircles
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}

/-- The images of the actual selected mixed Whitney circles have pairwise
disjoint, locally finite, control-small compact neighborhoods in the obstacle
complement. In particular the local collar chart can be constructed in the
interior of these neighborhoods. -/
theorem Stage3MixedWhitneyArcs.exists_control_neighborhoods
    (D : Stage3MixedWhitneyArcs S) (δW : ControlRadius)
    (hδ : ∀ t, δ t ≤ stage3WhitneySourceRadius δW t) :
    ∃ N : D.κ → Set M,
      (∀ k, IsCompact (N k)) ∧
      (∀ k, D.image k ⊆ interior (N k)) ∧
      (∀ k, Disjoint (N k) (K ∪ ⋃ i, Set.range (P.boundary i).map)) ∧
      Pairwise (Disjoint on N) ∧ LocallyFinite N ∧
      (∀ k, HasControlDiameter r (stage3WhitneyLoopRadius δW) (N k)) := by
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  exact exists_disjoint_controlled_compact_nbhds P.continuous_r P.proper_r
    P.isClosed_K_union_bdy D.isCompact_image D.image_disjoint_obstacle
    D.image_pairwise_disjoint D.locallyFinite_image
      (D.image_small (chainControlRadius (stage3WhitneyLoopRadius δW) 3 (by omega)) hδ)

/-- Controlled one-connectedness of the punctured manifold at the precise
Whitney filling radius, with the two further framing enlargement steps
reserved. This uses only the input's two-scale condition. -/
theorem stage3_whitney_one_connected
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (δW : ControlRadius)
    (hgeom : ∀ t, δ_geom t ≤ stage3WhitneyLoopRadius δW t) :
    IsDeltaEtaOneConnected
      (fun x : {y : M // y ∉ K ∪ ⋃ i, Set.range (P.boundary i).map} => r x.1)
      (stage3WhitneyLoopRadius δW) (stage3WhitneyFillRadius δW) :=
  P.one_connected_compl_at hgeom (fun _ => le_rfl)

/-- The exact spliced loop on a paired mixed crossing bounds a controlled
continuous Whitney disc in the obstacle complement. No nullhomotopy of an
arbitrary loop unrelated to the paired arcs is assumed. -/
theorem Stage3MixedWhitneyArcs.exists_controlled_loop_filling
    (D : Stage3MixedWhitneyArcs S) (δW : ControlRadius)
    (hgeom : ∀ t, δ_geom t ≤ stage3WhitneyLoopRadius δW t)
    (hδ : ∀ t, δ t ≤ stage3WhitneySourceRadius δW t) (k : D.κ) :
    ∃ f : C(ClosedD2, M),
      (∀ z : BoundaryS1, f (boundaryS1ToD2 z) = D.loop k z) ∧
      Disjoint (Set.range f) (K ∪ ⋃ i, Set.range (P.boundary i).map) ∧
      HasControlDiameter r (stage3WhitneyFillRadius δW) (Set.range f) := by
  let obs : Set M := K ∪ ⋃ i, Set.range (P.boundary i).map
  have havoid (z : BoundaryS1) : D.loop k z ∉ obs :=
    (Set.disjoint_left.mp (D.image_disjoint_obstacle k)) (D.range_loop_subset k ⟨z, rfl⟩)
  let γ : C(BoundaryS1, {x : M // x ∉ obs}) :=
    ⟨fun z => ⟨D.loop k z, havoid z⟩, (D.loop k).continuous.subtype_mk _⟩
  have hsmall : HasControlDiameter r (stage3WhitneyLoopRadius δW) (D.image k) :=
    hasControlDiameter_mono_radius (fun t => chainControlRadius_le_self _ (by omega) t)
      (D.image_small (chainControlRadius (stage3WhitneyLoopRadius δW) 3 (by omega)) hδ k)
  have hγsmall : HasControlDiameter (fun x : {y : M // y ∉ obs} => r x.1)
      (stage3WhitneyLoopRadius δW) (Set.range γ) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact hsmall _ (D.range_loop_subset k ⟨x, rfl⟩) _ (D.range_loop_subset k ⟨y, rfl⟩)
  obtain ⟨f, hb, hfs⟩ := stage3_whitney_one_connected P δW hgeom γ hγsmall
  refine ⟨⟨fun z => (f z).1, continuous_subtype_val.comp f.continuous⟩,
    fun z => congrArg Subtype.val (hb z), Set.disjoint_left.mpr ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact (f z).2
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact hfs _ ⟨x, rfl⟩ _ ⟨y, rfl⟩

/-- Once the actual chosen Whitney strip has its regular collar chart in the
pair's controlled neighborhood, the input's two-scale filling supplies the
whole framed Whitney disc at the prescribed final radius, including finite
probe-point and smooth curve avoidance. The hypotheses on probes and sheets
are precisely those of the verified relative immersion construction. -/
theorem stage3_framedWhitneyDisc_from_prepared_collar
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (δW : ControlRadius)
    (hgeom : ∀ t, δ_geom t ≤ stage3WhitneyLoopRadius δW t)
    {N : Set M}
    (hNsmall : HasControlDiameter r (stage3WhitneyLoopRadius δW) N)
    (hNavoid : Disjoint N (K ∪ ⋃ i, Set.range (P.boundary i).map))
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col
      (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_sub : Φ_col '' Metric.thickening ρ_c parabLensBdry4D ⊆ N)
    {B : ℕ} {surf : Fin B → Euc 2 → M}
    (hsurf_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf j))
    {P_pts : Set M} (hP_fin : P_pts.Finite)
    {C : ℕ} {K_c : Fin C → Set (Euc 1)} {curve : Fin C → Euc 1 → M}
    (hKc_cpt : ∀ c, IsCompact (K_c c))
    (hcurve_sm : ∀ c, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve c)) :
    ∃ W : FramedWhitneyDiscOnCollar4D r δW
        (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ_c Φ_col,
      (∀ (j : Fin B), ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4),
        ∀ y ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 W.wCore (surf j) p y) ∧
      (∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4), W.wCore p ∉ P_pts) ∧
      (∀ (c : Fin C), ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4),
        ∀ t ∈ K_c c, W.wCore p ≠ curve c t) :=
  exists_framed_whitney_disc_on_collar_4d P.continuous_r
    (fun t => chainControlRadius_le_self _ (by omega) t)
    (fun _ => le_rfl) (fun _ => le_rfl)
    P.isClosed_K_union_bdy (stage3_whitney_one_connected P δW hgeom)
    hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij (hNsmall.mono hΦ_sub)
    (hNavoid.mono_left hΦ_sub) hsurf_sm hP_fin hKc_cpt hcurve_sm

end ActualCircles

#print axioms Stage3MixedWhitneyArcs.exists_control_neighborhoods
#print axioms stage3_whitney_one_connected
#print axioms Stage3MixedWhitneyArcs.exists_controlled_loop_filling
#print axioms stage3_framedWhitneyDisc_from_prepared_collar

end Poincare4DModern.Core
