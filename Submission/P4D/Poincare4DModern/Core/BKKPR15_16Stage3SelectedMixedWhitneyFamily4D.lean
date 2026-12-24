import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3FramedWhitneyCarriers4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3OrientedStripCollars4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3PreparedScales4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual orientation-normalized, simultaneously selected mixed Whitney
discs at the finer initial scale. Their compact carriers are anchored to
the original Stage 2 families, not to a later modified state. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}

/-- The framed Whitney carrier contains both prescribed ambient arcs even
after the orientation normalization of the transverse disc coordinate. -/
theorem Stage3MixedWhitneyArcs.image_subset_orientedWhitneyCarrier
    (D : Stage3MixedWhitneyArcs S) (k : D.κ) {δW : ControlRadius}
    {ρ : ℝ} {Φ : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ)
    (hρ : 0 < ρ) (b : Bool)
    (hF : ∀ s t : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
      Φ (parabSheetF (WithLp.toLp 2 ![s,t])) = D.orientedDiscStripMap k b (WithLp.toLp 2 ![s,t,(0:ℝ),0]))
    (hG : ∀ t s : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
      Φ (parabSheetG (WithLp.toLp 2 ![t,s])) = D.sphereStripMap k (WithLp.toLp 2 ![t,s,(0:ℝ),0])) :
    D.image k ⊆ W.compactCarrier := by
  intro x hx
  rcases hx with ⟨u,rfl⟩ | ⟨u,rfl⟩
  · let s : ℝ := 2 * (u : ℝ) - 1
    have hs : s ∈ Set.Icc (-1 : ℝ) 1 := by
      constructor <;> dsimp [s] <;> linarith [u.2.1,u.2.2]
    have hsabs : |s| ≤ 1 := abs_le.mpr hs
    have hu : Stage3MixedWhitneyArcs.stripClock s hs = u := by
      apply Subtype.ext
      change (s+1)/2 = (u:ℝ)
      dsimp [s]
      ring
    have hz : parabSheetF (WithLp.toLp 2 ![s,(0:ℝ)]) ∈ parabLens4D := by
      have hsq : s^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
      simp [parabLens4D, parabSheetF, hsabs] <;> linarith
    apply W.image_lens_subset_compactCarrier
    refine ⟨_,hz,?_⟩
    rw [W.eq_parabSheetF s 0 (by linarith [W.hrtop_pos,hsabs])
      (by rw [abs_zero]; exact div_pos W.hrtop_pos (by norm_num)),
      hF s 0 (by linarith [hsabs]) (by rw [abs_zero]; exact div_pos hρ (by norm_num)),
      D.orientedDiscStripMap_on_arc, D.discStripMap_on_arc k s hs,hu]
  · let s : ℝ := 2 * (u : ℝ) - 1
    have hs : s ∈ Set.Icc (-1 : ℝ) 1 := by
      constructor <;> dsimp [s] <;> linarith [u.2.1,u.2.2]
    have hsabs : |s| ≤ 1 := abs_le.mpr hs
    have hu : Stage3MixedWhitneyArcs.stripClock s hs = u := by
      apply Subtype.ext
      change (s+1)/2 = (u:ℝ)
      dsimp [s]
      ring
    have hz : parabSheetG (WithLp.toLp 2 ![(0:ℝ),s]) ∈ parabLens4D := by
      have hsq : s^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
      simp [parabLens4D, parabSheetG, hsabs] <;> linarith
    apply W.image_lens_subset_compactCarrier
    refine ⟨_,hz,?_⟩
    rw [W.eq_parabSheetG 0 s (by linarith [W.hrtop_pos,hsabs])
      (by rw [abs_zero]; exact div_pos W.hrtop_pos (by norm_num)),
      hG 0 s (by linarith [hsabs]) (by rw [abs_zero]; exact div_pos hρ (by norm_num)),
      D.sphereStripMap_on_arc k s hs,hu]

/-- The selected Whitney system consists of the genuine oriented boundary
collars, framed immersed Whitney fillings, and their exact equations
on both sheets. Its constructor below uses no residual geometric
hypothesis. Optional genericity probes are allowed in the constructor. -/
structure Stage3SelectedMixedWhitneyFamily
    (D : Stage3MixedWhitneyArcs S) (δW : ControlRadius) where
  N : D.κ → Set M
  N_cpt : ∀ k, IsCompact (N k)
  image_sub : ∀ k, D.image k ⊆ interior (N k)
  N_avoid : ∀ k, Disjoint (N k) (K ∪ ⋃ i, Set.range (P.boundary i).map)
  N_pw : Pairwise (Disjoint on N)
  N_lf : LocallyFinite N
  N_small : ∀ k, HasControlDiameter r (stage3WhitneyLoopRadius δW) (N k)
  flip : D.κ → Bool
  radius : D.κ → ℝ
  collar : D.κ → Euc4 → M
  framed : ∀ k, FramedWhitneyDiscOnCollar4D r δW
    (K ∪ ⋃ i, Set.range (P.boundary i).map) (radius k) (collar k)
  radius_pos : ∀ k, 0 < radius k
  radius_lt : ∀ k, radius k < 1/4
  collar_smooth : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (collar k)
    (Metric.thickening (radius k) parabLensBdry4D)
  collar_inj : ∀ k, Set.InjOn (collar k) (Metric.thickening (radius k) parabLensBdry4D)
  collar_regular : ∀ k z, z ∈ Metric.thickening (radius k) parabLensBdry4D →
    Function.Bijective (fderiv ℝ (chartAt Euc4 (collar k z) ∘ collar k) z)
  collar_sub : ∀ k, collar k '' Metric.thickening (radius k) parabLensBdry4D ⊆ interior (N k)
  disc_eq : ∀ k, ∀ s t : ℝ, |s| ≤ 1 + radius k / 4 → |t| < radius k / 4 →
    collar k (parabSheetF (WithLp.toLp 2 ![s,t])) = D.orientedDiscStripMap k (flip k) (WithLp.toLp 2 ![s,t,(0:ℝ),0])
  sphere_eq : ∀ k, ∀ t s : ℝ, |s| ≤ 1 + radius k / 4 → |t| < radius k / 4 →
    collar k (parabSheetG (WithLp.toLp 2 ![t,s])) = D.sphereStripMap k (WithLp.toLp 2 ![t,s,(0:ℝ),0])

namespace Stage3SelectedMixedWhitneyFamily
variable {D : Stage3MixedWhitneyArcs S} {δW : ControlRadius}
  (T : Stage3SelectedMixedWhitneyFamily D δW)

/-- Actual compact supports (as opposed to merely the continuous core filling). -/
def carrier (k : D.κ) : Set M := (T.framed k).compactCarrier

theorem image_subset_carrier (k : D.κ) : D.image k ⊆ T.carrier k :=
  D.image_subset_orientedWhitneyCarrier k (T.framed k) (T.radius_pos k) (T.flip k)
    (T.disc_eq k) (T.sphere_eq k)

theorem carrier_compact (k : D.κ) : IsCompact (T.carrier k) :=
  (T.framed k).isCompact_compactCarrier

theorem carrier_small (k : D.κ) : HasControlDiameter r δW (T.carrier k) :=
  (T.framed k).compactCarrier_small

theorem carrier_avoids (k : D.κ) :
    Disjoint (T.carrier k) (K ∪ ⋃ i, Set.range (P.boundary i).map) :=
  (T.framed k).compactCarrier_disjoint

theorem carrier_locallyFinite : LocallyFinite T.carrier := by
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  refine stage3_locallyFinite_anchored_carriers P.continuous_r P.proper_r D.locallyFinite_image ?_
    δW T.carrier_small
  intro k
  let p := D.discArc k (Stage3MixedWhitneyArcs.endParam false)
  have hp : p ∈ D.image k := Or.inl ⟨_,rfl⟩
  exact ⟨p,hp,T.image_subset_carrier k hp⟩

/-- The fixed support envelope is small at the chosen Casson output scale. -/
theorem control_envelopes (ε : ControlRadius)
    (hδ : ∀ t, δ t ≤ chainControlRadius (chainControlRadius ε 3 (by omega)) 2 (by omega) t)
    (hW : ∀ t, δW t ≤ chainControlRadius ε 3 (by omega) t) :
    (∀ i, IsCompact (stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier i)) ∧
    LocallyFinite (stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier) ∧
    (∀ i, HasControlDiameter r ε (stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier i)) ∧
    (∀ k, T.carrier k ⊆ stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier (D.pair k).disc) ∧
    (∀ k, T.carrier k ⊆ stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier (D.pair k).sphere) :=
  (D.anchored_control_envelopes T.carrier_compact T.image_subset_carrier ε hδ
    (fun k => hasControlDiameter_mono_radius hW (T.carrier_small k))).2

end Stage3SelectedMixedWhitneyFamily

/-- For all the selected paired Whitney arcs simultaneously, choose the
actual oriented framed filling with prescribed finite probes; no
assumption of compactness of the whole family is used. The input
control is at the precise smallness scale for these discs. -/
theorem exists_stage3_selected_mixed_whitney_family
    (D : Stage3MixedWhitneyArcs S) (δW : ControlRadius)
    (hgeom : ∀ t, δ_geom t ≤ stage3WhitneyLoopRadius δW t)
    (hδ : ∀ t, δ t ≤ stage3WhitneySourceRadius δW t)
    {B : D.κ → ℕ} {surf : ∀ k, Fin (B k) → Euc 2 → M}
    (hsurf : ∀ k j, ContMDiff (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ (surf k j))
    {P_pts : D.κ → Set M} (hpts : ∀ k, (P_pts k).Finite)
    {C : D.κ → ℕ} {K_c : ∀ k, Fin (C k) → Set (Euc 1)}
    {curve : ∀ k, Fin (C k) → Euc 1 → M}
    (hKc : ∀ k c, IsCompact (K_c k c))
    (hcurve : ∀ k c, ContMDiff (𝓘(ℝ,Euc 1)) (𝓘(ℝ,Euc4)) ∞ (curve k c)) :
    ∃ T : Stage3SelectedMixedWhitneyFamily D δW,
      (∀ k (j : Fin (B k)), ∀ p ∈ lensInnerMap (T.framed k).ε '' Metric.closedBall (0 : Euc 2)
          (1 - (T.framed k).ε ^ 2 / 4),
        ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
          IsManifoldTransverseAt 4 (T.framed k).wCore (surf k j) p y) ∧
      (∀ k, ∀ p ∈ lensInnerMap (T.framed k).ε '' Metric.closedBall (0 : Euc 2)
        (1 - (T.framed k).ε ^ 2 / 4), (T.framed k).wCore p ∉ P_pts k) ∧
      (∀ k (c : Fin (C k)), ∀ p ∈ lensInnerMap (T.framed k).ε '' Metric.closedBall (0 : Euc 2)
        (1 - (T.framed k).ε ^ 2 / 4), ∀ t ∈ K_c k c, (T.framed k).wCore p ≠ curve k c t) := by
  classical
  obtain ⟨N,hNcpt,himage,hNav,hNpw,hNlf,hNsmall⟩ := D.exists_control_neighborhoods δW hδ
  choose b ρ Φ W hρ hρlt hsm hinj hreg hsub hF hG htr hP hC using
    (fun k => D.exists_oriented_framedWhitneyDisc_on_strips k δW hgeom (himage k)
      (hNsmall k) (hNav k) (hsurf k) (hpts k) (hKc k) (hcurve k))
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
           sphere_eq := hG }, htr, hP, hC⟩

/-- For input chosen at the existentially finer geometric scale, the
actual Stage 1/2 construction and the actual global mixed Whitney
system produce the prepared source geometry. Its support envelopes
retain the full required scale for the subsequent disc–disc pairing.
The probe theorem above only certifies the specified inner region,
not the transition band or full Whitney disc. No local Casson move
is asserted here. -/
theorem exists_p1a_initial_mixed_whitney_family
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι) (η : ControlRadius)
    (hgeom : ∀ t, δ_geom t ≤ p1aPreparedGeometricRadius η t) :
    ∃ S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η),
      ∃ D : Stage3MixedWhitneyArcs S,
        Nonempty (Stage3SelectedMixedWhitneyFamily D (p1aPreparedMixedWhitneyRadius η)) := by
  obtain ⟨S⟩ := stage3_fine_initial_balanced_data P (p1aPreparedMixedWhitneyRadius η) hgeom
  obtain ⟨D⟩ := exists_stage3_mixed_whitney_arcs S
  obtain ⟨T, _, _, _⟩ := exists_stage3_selected_mixed_whitney_family D
    (p1aPreparedMixedWhitneyRadius η)
    (fun t => (hgeom t).trans (stage3WhitneyInputRadius_le_loop _ t))
    (fun _ => le_rfl) (B := fun _ => 0) (surf := fun _ j => Fin.elim0 j)
    (fun _ j => Fin.elim0 j) (P_pts := fun _ => ∅) (fun _ => Set.finite_empty)
    (C := fun _ => 0) (K_c := fun _ j => Fin.elim0 j)
    (curve := fun _ j => Fin.elim0 j) (fun _ j => Fin.elim0 j) (fun _ j => Fin.elim0 j)
  exact ⟨S,D,⟨T⟩⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_stage3_selected_mixed_whitney_family
#print axioms Poincare4DModern.Core.exists_p1a_initial_mixed_whitney_family
