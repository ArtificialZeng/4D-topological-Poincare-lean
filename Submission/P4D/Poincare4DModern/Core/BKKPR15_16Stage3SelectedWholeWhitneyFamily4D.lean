import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SelectedActualWhitneyFamily4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WholeWhitney4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WhitneyBoundaryCore4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Construction of the entire actual mixed Whitney system with genericity
on the full strict interior of each Whitney disk, including the
transition band and boundary-twist slots. In particular every foreign
Whitney core misses the selected compact guide loops. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}

/-- Actual whole-lens strict-interior genericity and guide avoidance.
This strengthens the previous inner certificate; no Whitney interior
is assumed embedded or disjoint from other Whitney interiors. -/
def Stage3SelectedMixedWhitneyFamily.actualWholeGenericity
    {D : Stage3MixedWhitneyArcs S} {δW : ControlRadius}
    (T : Stage3SelectedMixedWhitneyFamily D δW) : Prop :=
  (∀ k p, p ∈ parabLensInt2D →
    ∀ i (x : ClosedD2),
      IsManifoldTransverseAt 4 (T.framed k).wCore (discCoreMap4D (S.F₁ i)) p x.1) ∧
  (∀ k p, p ∈ parabLensInt2D →
    ∀ i (u : SphereS2),
      IsManifoldTransverseAt 4 (T.framed k).wCore
        (sphereLocalCoreMap4D (S.G₁ i) u) p (sphereLocalCoord4D u)) ∧
  (∀ k p, p ∈ parabLensInt2D →
    ∀ a d : SheetDom ι, a ≠ d → sheetCore S.F₁ S.G₁ a = sheetCore S.F₁ S.G₁ d →
      (T.framed k).wCore p ≠ sheetCore S.F₁ S.G₁ a) ∧
  (∀ k p, p ∈ parabLensInt2D →
    ∀ l (t : unitInterval), (T.framed k).wCore p ≠ D.discArc l t ∧
      (T.framed k).wCore p ≠ D.sphereArc l t)

/-- Every certified inner point is in the strict model lens. -/
theorem Stage3SelectedMixedWhitneyFamily.certifiedInner_sub_intLens
    {D : Stage3MixedWhitneyArcs S} {δW : ControlRadius}
    (T : Stage3SelectedMixedWhitneyFamily D δW) (k : D.κ) :
    T.certifiedInner k ⊆ parabLensInt2D := by
  rintro p ⟨v,hv,rfl⟩
  have hv₁ : v ∈ Metric.closedBall (0 : Euc 2) 1 :=
    Metric.closedBall_subset_closedBall (by nlinarith [sq_nonneg (T.framed k).ε]) hv
  have hε : (T.framed k).ε < 1/4 :=
    lt_of_le_of_lt ((T.framed k).hε_le.trans (min_le_right _ _)) (by norm_num)
  exact lensInnerMap_mem_intLens (T.framed k).hε_pos hε hv₁

/-- The whole certificate gives back the previously prepared inner one,
so old proved consumers remain usable. -/
theorem Stage3SelectedMixedWhitneyFamily.actualInnerGenericity_of_whole
    {D : Stage3MixedWhitneyArcs S} {δW : ControlRadius}
    (T : Stage3SelectedMixedWhitneyFamily D δW) (h : T.actualWholeGenericity) :
    T.actualInnerGenericity :=
  ⟨fun k p hp => h.1 k p (T.certifiedInner_sub_intLens k hp),
   fun k p hp => h.2.1 k p (T.certifiedInner_sub_intLens k hp),
   fun k p hp => h.2.2.1 k p (T.certifiedInner_sub_intLens k hp),
   fun k p hp => h.2.2.2 k p (T.certifiedInner_sub_intLens k hp)⟩

/-- Actual whole-generic mixed Whitney system with no probe or sign
hypotheses. The repaired band and explicit slot geometry are verified
by the local constructor before choosing the entire family. -/
theorem exists_stage3_selected_whole_generic_mixed_whitney_family
    (D : Stage3MixedWhitneyArcs S) (δW : ControlRadius)
    (hgeom : ∀ t, δ_geom t ≤ stage3WhitneyLoopRadius δW t)
    (hδ : ∀ t, δ t ≤ stage3WhitneySourceRadius δW t) :
    ∃ T : Stage3SelectedMixedWhitneyFamily D δW, T.actualWholeGenericity := by
  classical
  obtain ⟨N,hNcpt,himage,hNav,hNpw,hNlf,hNsmall⟩ :=
    D.exists_control_neighborhoods δW hδ
  choose b ρ Φ W hρ hρlt hsm hinj hreg hsub hF hG htrD htrG hZ hguide using
    (fun k => D.exists_whole_generic_mixed_whitney k δW hgeom (himage k)
      (hNsmall k) (hNav k))
  exact ⟨{ N := N
           N_cpt := hNcpt
           image_sub := himage
           N_avoid := hNav
           N_pw := hNpw
           N_lf := hNlf
           N_small := hNsmall
           flip := b
           radius := ρ
           collar := Φ
           framed := W
           radius_pos := hρ
           radius_lt := hρlt
           collar_smooth := hsm
           collar_inj := hinj
           collar_regular := hreg
           collar_sub := hsub
           disc_eq := hF
           sphere_eq := hG }, htrD,htrG,hZ,hguide⟩

/-- Construction from the actual existentially finer initial input,
including the whole strict-interior certificate and all fixed compact
sheet envelopes at the prepared Casson output scale. -/
theorem exists_p1a_initial_whole_generic_mixed_whitney_family
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι) (η : ControlRadius)
    (hgeom : ∀ t, δ_geom t ≤ p1aPreparedGeometricRadius η t) :
    ∃ S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η),
      ∃ D : Stage3MixedWhitneyArcs S,
      ∃ T : Stage3SelectedMixedWhitneyFamily D (p1aPreparedMixedWhitneyRadius η),
        T.actualWholeGenericity ∧
        (∀ i, IsCompact (stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier i)) ∧
        LocallyFinite (stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier) ∧
        (∀ i, HasControlDiameter r (p1aPreparedCassonRadius η)
          (stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier i)) ∧
        (∀ k, T.carrier k ⊆ stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier (D.pair k).disc) ∧
        (∀ k, T.carrier k ⊆ stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier (D.pair k).sphere) := by
  obtain ⟨S⟩ := stage3_fine_initial_balanced_data P (p1aPreparedMixedWhitneyRadius η) hgeom
  obtain ⟨D⟩ := exists_stage3_mixed_whitney_arcs S
  obtain ⟨T,hT⟩ := exists_stage3_selected_whole_generic_mixed_whitney_family D
    (p1aPreparedMixedWhitneyRadius η)
    (fun t => (hgeom t).trans (p1aPreparedGeometricRadius_le_mixedLoop η t))
    (fun _ => le_rfl)
  exact ⟨S,D,T,hT,T.control_envelopes (p1aPreparedCassonRadius η)
    (stage3WhitneySourceRadius_le_twoHop _) (fun _ => le_rfl)⟩

#print axioms exists_stage3_selected_whole_generic_mixed_whitney_family
#print axioms exists_p1a_initial_whole_generic_mixed_whitney_family

end Poincare4DModern.Core
