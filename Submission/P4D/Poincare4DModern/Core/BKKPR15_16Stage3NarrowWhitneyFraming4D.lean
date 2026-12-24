import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WhitneyBoundaryCore4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CarrierInterior4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Restrict the positive normal and top-strip widths of an existing
framed Whitney disk, without altering its whole core, framing map,
collar, or boundary twist. This is the actual data needed after
separating the locally finite foreign guiding neighborhoods. -/

set_option autoImplicit false

noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Narrow
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δW : ControlRadius} {K_fill : Set M}
  {ρ : ℝ} {Φ : Euc4 → M}
  (W : FramedWhitneyDiscOnCollar4D r δW K_fill ρ Φ)

/-- The same actual immersed Whitney disk at a smaller width. Its
full original core and its exact twisted outer collar equations are
unchanged. Unlike reducing the collar-scale geometric data, this only
restricts the domain of the already regular ambient normal map. -/
def FramedWhitneyDiscOnCollar4D.narrow
    (a : ℝ) (ha : 0 < a) (ha_le : a ≤ W.r_W) :
    FramedWhitneyDiscOnCollar4D r δW K_fill ρ Φ where
  m := W.m
  ε := W.ε
  lam_box := W.lam_box
  r_W := a
  r_top := min W.r_top a
  hε_pos := W.hε_pos
  hε_le := W.hε_le
  hlam_pos := W.hlam_pos
  hlam_lt := W.hlam_lt
  hrW_pos := ha
  hrW_lt := ha_le.trans_lt W.hrW_lt
  hrtop_pos := lt_min W.hrtop_pos ha
  hrtop_le := min_le_right _ _
  hrtop_lt := (min_le_left _ _).trans_lt W.hrtop_lt
  Ψ_W := W.Ψ_W
  contMDiffOn_Ψ := W.contMDiffOn_Ψ.mono (Metric.thickening_mono ha_le _)
  bij_fderiv_Ψ := fun z hz => W.bij_fderiv_Ψ z (Metric.thickening_mono ha_le _ hz)
  eq_topTwist_near_bdry := fun z hz =>
    W.eq_topTwist_near_bdry z (Metric.thickening_mono (min_le_left _ _) _ hz)
  eq_parabSheetF := fun s t hs ht =>
    W.eq_parabSheetF s t (by linarith [min_le_left W.r_top a])
      (by linarith [min_le_left W.r_top a])
  eq_parabSheetG := fun t s hs ht =>
    W.eq_parabSheetG t s (by linarith [min_le_left W.r_top a])
      (by linarith [min_le_left W.r_top a])
  disj_K := W.disj_K.mono_left (Set.image_mono (Metric.thickening_mono ha_le _))
  small := W.small.mono (Set.image_mono (Metric.thickening_mono ha_le _))
  core_imm := W.core_imm
  core_self_transv := W.core_self_transv
  core_finite_dp := W.core_finite_dp
  core_dp_int := W.core_dp_int
  core_outer_eq_collarTwist := W.core_outer_eq_collarTwist

@[simp] lemma FramedWhitneyDiscOnCollar4D.narrow_wCore
    (a : ℝ) (ha : 0 < a) (ha_le : a ≤ W.r_W) :
    (W.narrow a ha ha_le).wCore = W.wCore := rfl

@[simp] lemma FramedWhitneyDiscOnCollar4D.narrow_Ψ
    (a : ℝ) (ha : 0 < a) (ha_le : a ≤ W.r_W) :
    (W.narrow a ha ha_le).Ψ_W = W.Ψ_W := rfl

lemma FramedWhitneyDiscOnCollar4D.narrow_image_sub_closed
    (a : ℝ) (ha : 0 < a) (ha_le : a ≤ W.r_W) :
    (W.narrow a ha ha_le).Ψ_W '' Metric.thickening
      (W.narrow a ha ha_le).r_W parabLens4D ⊆ W.Ψ_W '' Metric.cthickening a parabLens4D :=
  Set.image_mono (Metric.thickening_subset_cthickening _ _)

end Narrow

section Actual
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ δW : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  {D : Stage3MixedWhitneyArcs S}
  (T : Stage3SelectedMixedWhitneyFamily D δW)

open scoped unitInterval

/-- After whole strict-interior guide avoidance is proved, each actual
framed Whitney can be narrowed so all its local edit supports miss
the foreign chosen compact guide neighborhoods and lie in the
original preselected compact control carrier. -/
theorem Stage3SelectedMixedWhitneyFamily.exists_isolated_narrow_framings
    (hInterior : ∀ k p, p ∈ parabLensInt2D →
      ∀ l (t : unitInterval), (T.framed k).wCore p ≠ D.discArc l t ∧
        (T.framed k).wCore p ≠ D.sphereArc l t) :
    ∃ (N' : D.κ → Set M) (W' : ∀ k, FramedWhitneyDiscOnCollar4D r δW
      (K ∪ ⋃ i, Set.range (P.boundary i).map) (T.radius k) (T.collar k)),
      (∀ k, IsCompact (N' k)) ∧
      (∀ k, D.image k ⊆ interior (N' k)) ∧
      (∀ k, N' k ⊆ interior (T.N k)) ∧
      Pairwise (Disjoint on N') ∧ LocallyFinite N' ∧
      (∀ k, (W' k).wCore = (T.framed k).wCore) ∧
      (∀ k, (W' k).Ψ_W = (T.framed k).Ψ_W) ∧
      (∀ k, (W' k).Ψ_W '' Metric.thickening (W' k).r_W parabLens4D ⊆ T.carrier k) ∧
      (∀ k l, k ≠ l → Disjoint
        ((W' k).Ψ_W '' Metric.thickening (W' k).r_W parabLens4D) (N' l)) := by
  obtain ⟨N',τ,hNc,hNint,hNsub,hNpw,hNlf,hτ,hC,hcore,hCsub,hCdisj⟩ :=
    T.exists_isolated_guide_carriers hInterior
  let W' k := (T.framed k).narrow (τ k) (hτ k).1
    ((hτ k).2.le.trans (half_le_self (T.framed k).hrW_pos.le))
  have hsub (k : D.κ) :
      (W' k).Ψ_W '' Metric.thickening (W' k).r_W parabLens4D ⊆
        (T.framed k).Ψ_W '' Metric.cthickening (τ k) parabLens4D :=
    (T.framed k).narrow_image_sub_closed _ _ _
  exact ⟨N',W',hNc,hNint,hNsub,hNpw,hNlf,fun _ => rfl,fun _ => rfl,
    fun k => (hsub k).trans (hCsub k), fun k l hne => (hCdisj k l hne).mono_left (hsub k)⟩

end Actual

#print axioms Stage3SelectedMixedWhitneyFamily.exists_isolated_narrow_framings

end Poincare4DModern.Core
