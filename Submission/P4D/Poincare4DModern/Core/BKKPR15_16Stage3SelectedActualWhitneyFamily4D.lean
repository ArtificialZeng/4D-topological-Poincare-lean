import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SelectedMixedWhitneyFamily4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ActualWhitneyProbes4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Simultaneous genuine mixed Whitney system whose prescribed finite
probes are the actual original sheets, their old intersections and their
selected guiding arcs. The certified probe region is precisely the
inner region of each filling; nothing is assumed or asserted about
the remaining transition band. -/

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

/-- The chosen compact inner model region on which genericity was proved. -/
def Stage3SelectedMixedWhitneyFamily.certifiedInner
    {D : Stage3MixedWhitneyArcs S} {δW : ControlRadius}
    (T : Stage3SelectedMixedWhitneyFamily D δW) (k : D.κ) : Set (Euc 2) :=
  lensInnerMap (T.framed k).ε '' Metric.closedBall (0 : Euc 2)
    (1 - (T.framed k).ε ^ 2 / 4)

/-- Exact genericity certificate for the real selected old sheets and
their guide curves, restricted to the actual proved inner region.
The certificate deliberately says nothing about the outer band. -/
def Stage3SelectedMixedWhitneyFamily.actualInnerGenericity
    {D : Stage3MixedWhitneyArcs S} {δW : ControlRadius}
    (T : Stage3SelectedMixedWhitneyFamily D δW) : Prop :=
  (∀ k p, p ∈ T.certifiedInner k →
    ∀ i (x : ClosedD2),
      IsManifoldTransverseAt 4 (T.framed k).wCore (discCoreMap4D (S.F₁ i)) p x.1) ∧
  (∀ k p, p ∈ T.certifiedInner k →
    ∀ i (u : SphereS2),
      IsManifoldTransverseAt 4 (T.framed k).wCore
        (sphereLocalCoreMap4D (S.G₁ i) u) p (sphereLocalCoord4D u)) ∧
  (∀ k p, p ∈ T.certifiedInner k →
    ∀ a d : SheetDom ι, a ≠ d → sheetCore S.F₁ S.G₁ a = sheetCore S.F₁ S.G₁ d →
      (T.framed k).wCore p ≠ sheetCore S.F₁ S.G₁ a) ∧
  (∀ k p, p ∈ T.certifiedInner k →
    ∀ l (t : unitInterval), (T.framed k).wCore p ≠ D.discArc l t ∧
      (T.framed k).wCore p ≠ D.sphereArc l t)

/-- Select the entire actual mixed Whitney filling family and give the
actual inner genericity certificate, with no probe choices or sign
hypotheses required. Local finiteness allows each filling to use only
finitely many of the old sheet and boundary-curve probes. -/
theorem exists_stage3_selected_mixed_whitney_family_with_actual_probes
    (D : Stage3MixedWhitneyArcs S) (δW : ControlRadius)
    (hgeom : ∀ t, δ_geom t ≤ stage3WhitneyLoopRadius δW t)
    (hδ : ∀ t, δ t ≤ stage3WhitneySourceRadius δW t) :
    ∃ T : Stage3SelectedMixedWhitneyFamily D δW, T.actualInnerGenericity := by
  classical
  obtain ⟨N,hNcpt,himage,hNav,hNpw,hNlf,hNsmall⟩ :=
    D.exists_control_neighborhoods δW hδ
  choose b ρ Φ W hρ hρlt hsm hinj hreg hsub hF hG htrD htrG hZ hguide using
    (fun k => D.exists_framedWhitneyDisc_with_actual_probes k δW hgeom (himage k)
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

/-- Direct construction from the existentially finer geometric input,
at the full initial mixed Whitney radius, anchored for its subsequent
controlled Casson moves. The certified genericity is confined to
certifiedInner, so the transition band remains a geometric obligation. -/
theorem exists_p1a_initial_mixed_whitney_family_with_actual_probes
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι) (η : ControlRadius)
    (hgeom : ∀ t, δ_geom t ≤ p1aPreparedGeometricRadius η t) :
    ∃ S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η),
      ∃ D : Stage3MixedWhitneyArcs S,
      ∃ T : Stage3SelectedMixedWhitneyFamily D (p1aPreparedMixedWhitneyRadius η),
        T.actualInnerGenericity ∧
        (∀ i, IsCompact (stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier i)) ∧
        LocallyFinite (stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier) ∧
        (∀ i, HasControlDiameter r (p1aPreparedCassonRadius η)
          (stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier i)) ∧
        (∀ k, T.carrier k ⊆ stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier (D.pair k).disc) ∧
        (∀ k, T.carrier k ⊆ stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier (D.pair k).sphere) := by
  obtain ⟨S⟩ := stage3_fine_initial_balanced_data P (p1aPreparedMixedWhitneyRadius η) hgeom
  obtain ⟨D⟩ := exists_stage3_mixed_whitney_arcs S
  obtain ⟨T,hT⟩ := exists_stage3_selected_mixed_whitney_family_with_actual_probes D
    (p1aPreparedMixedWhitneyRadius η)
    (fun t => (hgeom t).trans (p1aPreparedGeometricRadius_le_mixedLoop η t))
    (fun _ => le_rfl)
  exact ⟨S,D,T,hT,T.control_envelopes (p1aPreparedCassonRadius η)
    (stage3WhitneySourceRadius_le_twoHop _) (fun _ => le_rfl)⟩

#print axioms exists_stage3_selected_mixed_whitney_family_with_actual_probes
#print axioms exists_p1a_initial_mixed_whitney_family_with_actual_probes

end Poincare4DModern.Core
