import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ReparamWhitneyDisc4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Transport of a complete prepared witness to normalized Whitney base coordinates. -/
set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
variable {M : Type} [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  (Qv : P1APreparedStage3Output_v5 η P) (a : Qv.Q.S.κ → SwarmInteriorPunctureParam)
  (hzero : ∀ k, (a k).ψ.toEquiv 0 = 0)
  (hband : ∀ k (u : Euc2), ‖(a k).ψ.toEquiv u‖ < Qv.Q.bandStart k ↔ ‖u‖ < 7/16)

private theorem prange (k : Qv.Q.S.κ) :
    range ((cdxAstra25_paramStage3 Qv a).whitney k).core = range (Qv.Q.S.whitney k).core :=
  cdxAstra25_paramWhitney_range _ _

private theorem prange_union :
    (⋃ l : (cdxAstra25_paramStage3 Qv a).κ, range ((cdxAstra25_paramStage3 Qv a).whitney l).core) =
      ⋃ l, range (Qv.Q.S.whitney l).core := by
  exact congrArg Set.iUnion (funext (prange Qv a))

private theorem pmap (k : Qv.Q.S.κ) :
    discCoreMap4D ((cdxAstra25_paramStage3 Qv a).whitney k) = discCoreMap4D (Qv.Q.S.whitney k) ∘ (a k).ψ.toEquiv :=
  cdxAstra25_paramWhitney_coreMap _ _

include hband in
private theorem outer_iff (k : Qv.Q.S.κ) (u : Euc2) :
    Qv.Q.bandStart k ≤ ‖(a k).ψ.toEquiv u‖ ↔ 7/16 ≤ ‖u‖ := le_iff_le_iff_lt_iff_lt.mpr (hband k u)

private theorem pinj {L : Type} (s : L → SwarmInteriorPunctureParam) :
    Injective (fun p : L × ClosedD2 => (p.1,(s p.1).discEquiv p.2)) := by
  rintro ⟨k,x⟩ ⟨l,y⟩ h
  obtain rfl : k = l := congrArg Prod.fst h
  exact Prod.ext rfl ((s k).discEquiv.injective (congrArg Prod.snd h))

def cdxAstra25_normPiece
    (hzero : ∀ k, (a k).ψ.toEquiv 0 = 0)
    (hband : ∀ k (u : Euc2), ‖(a k).ψ.toEquiv u‖ < Qv.Q.bandStart k ↔ ‖u‖ < 7/16) : P1APreparedStage3Output_piece_v5 η P where
  S := cdxAstra25_paramStage3 Qv a
  pushTubes := {
    tube := fun i =>
      let T := Qv.Q.pushTubes.tube i
      ⟨T.base,T.base_open,T.base_subset,T.radius,T.radius_gt_one,T.map,T.isOpenEmbedding,
        T.extends_framing,T.fixed_on_axis,T.small⟩
    pairwise_disjoint := Qv.Q.pushTubes.pairwise_disjoint
    covers := Qv.Q.pushTubes.covers
    avoids_inner_half := Qv.Q.pushTubes.avoids_inner_half }
  charts := {
    moving_sheet := Qv.Q.charts.moving_sheet
    moving_frontier := Qv.Q.charts.moving_frontier
    collisions_covered := Qv.Q.charts.collisions_covered
    stationary_sheet := Qv.Q.charts.stationary_sheet
    stationary_injective := Qv.Q.charts.stationary_injective }
  excision := Qv.Q.excision
  q := Qv.Q.q
  q_core k := by rw [prange Qv a k]; exact Qv.Q.q_core k
  q_clean k l hn := by rw [prange Qv a l]; exact Qv.Q.q_clean k l hn
  collarDomain := Qv.Q.collarDomain
  collarExt := Qv.Q.collarExt
  collarDomain_open := Qv.Q.collarDomain_open
  collarDomain_contains := Qv.Q.collarDomain_contains
  collarExt_smooth := Qv.Q.collarExt_smooth
  collarExt_regular := Qv.Q.collarExt_regular
  collarExt_eq := Qv.Q.collarExt_eq
  inner_match k p hp := by
    let z := preparedInnerHandle p hp
    have hh : 1/2 ≤ ‖z.1.1‖ := by
      change 1/2 ≤ ‖(2 : ℝ) • p.1.1.1‖
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      have h := p.2
      change (1/4 : ℝ) ≤ ‖p.1.1.1‖ at h
      linarith
    change _ = (Qv.Q.S.whitney k).framing ((a k).handleEquiv z)
    rw [show (a k).handleEquiv z = z from Prod.ext ((a k).discEquiv_fix z.1 hh) rfl]
    exact Qv.Q.inner_match k p hp
  cornerSide := Qv.Q.cornerSide
  cornerChart := Qv.Q.cornerChart
  clifford := Qv.Q.clifford
  clifford_torus := Qv.Q.clifford_torus
  clifford_capA := Qv.Q.clifford_capA
  clifford_capB := Qv.Q.clifford_capB
  b_Sigma := Qv.Q.b_Sigma
  transverseSurface := Qv.Q.transverseSurface
  genus_one := Qv.Q.genus_one
  torusPuncture := Qv.Q.torusPuncture
  puncture_core_embedding := Qv.Q.puncture_core_embedding
  puncture_core_in_torus := Qv.Q.puncture_core_in_torus
  body_eq := Qv.Q.body_eq
  puncture_avoids_whitney k := by rw [prange_union Qv a]; exact Qv.Q.puncture_avoids_whitney k
  puncture_avoids_basis := Qv.Q.puncture_avoids_basis
  body_chart := Qv.Q.body_chart
  puncture_chart := Qv.Q.puncture_chart
  transverse_small := Qv.Q.transverse_small
  transverse_lf := Qv.Q.transverse_lf
  body_pw := Qv.Q.body_pw
  body_hit k := by rw [prange Qv a k]; exact Qv.Q.body_hit k
  body_off_diag k l hn := by rw [prange Qv a l]; exact Qv.Q.body_off_diag k l hn
  body_transverse k := by
    obtain ⟨x,hx,hm,ht⟩ := Qv.Q.body_transverse k
    let y := (a k).discEquiv.symm x
    have hy : (a k).discEquiv y = x := (a k).discEquiv.apply_symm_apply x
    have hy' : (a k).ψ.toEquiv y.1 = x.1 := congrArg Subtype.val hy
    refine ⟨y,?_,hm,?_⟩
    · change (Qv.Q.S.whitney k).core ((a k).discEquiv y) = _
      rwa [hy]
    · rw [pmap Qv a k]
      apply cdxAstra25_paramWhitney_transverse _ (swarmW03_contMDiff_discCoreMap4D _)
      rwa [hy']
  meridian := Qv.Q.meridian
  meridian_radius := Qv.Q.meridian_radius
  meridian_normal := Qv.Q.meridian_normal
  meridian_radius_near := Qv.Q.meridian_radius_near
  meridian_normal_near := Qv.Q.meridian_normal_near
  meridian_core_eq := Qv.Q.meridian_core_eq
  meridian_unique_sheet_hit := Qv.Q.meridian_unique_sheet_hit
  meridian_tubed := Qv.Q.meridian_tubed
  meridian_dual_tube := Qv.Q.meridian_dual_tube
  meridian_tubed_clear := Qv.Q.meridian_tubed_clear
  final_cap_whitney_clear k j := by rw [prange_union Qv a]; exact Qv.Q.final_cap_whitney_clear k j
  transverse_outer_clear := Qv.Q.transverse_outer_clear
  caps_alg_trivial_distinct := Qv.Q.caps_alg_trivial_distinct
  caps_self_trivial := Qv.Q.caps_self_trivial
  central_core_clear k x hx := Qv.Q.central_core_clear k ((a k).discEquiv x)
    (mem_ball_zero_iff.mp ((a k).mapsTo_open (mem_ball_zero_iff.mpr hx)))
  foreign_core_clear k l h := by rw [prange Qv a k]; exact Qv.Q.foreign_core_clear k l h
  bandStart := fun _ => 7/16
  bandStart_pos := fun _ => by norm_num
  bandStart_lt_half := fun _ => by norm_num
  band_regular_injective k p q hp hq hn he := (a k).handleEquiv.injective
    (Qv.Q.band_regular_injective k _ _ (hp.imp_right (outer_iff Qv a hband k _).mpr)
      (hq.imp_right (outer_iff Qv a hband k _).mpr) hn he)
  band_own_clear k p hp hlt := Qv.Q.band_own_clear k ((a k).handleEquiv p)
    ((outer_iff Qv a hband k _).mpr hp)
    (mem_ball_zero_iff.mp ((a k).mapsTo_open (mem_ball_zero_iff.mpr hlt)))
  band_foreign_clear k l hn p hp := Qv.Q.band_foreign_clear k l hn ((a k).handleEquiv p)
    ((outer_iff Qv a hband k _).mpr hp)
  private_hit_room k := by
    obtain ⟨x,hx,hpos,hlt,hu⟩ := Qv.Q.private_hit_room k
    let y := (a k).discEquiv.symm x
    have hy : (a k).discEquiv y = x := (a k).discEquiv.apply_symm_apply x
    have hy' : (a k).ψ.toEquiv y.1 = x.1 := congrArg Subtype.val hy
    refine ⟨y,?_,?_,(hband k _).mp (hy' ▸ hlt),?_⟩
    · change (Qv.Q.S.whitney k).core ((a k).discEquiv y) = _
      rwa [hy]
    · apply norm_pos_iff.mpr
      intro he
      rw [he,hzero k] at hy'
      exact (norm_pos_iff.mp hpos) hy'.symm
    · intro l z he
      apply pinj a
      change (l,(a l).discEquiv z) = (k,(a k).discEquiv y)
      rw [hy]
      exact hu l _ he
  transverse_model := Qv.Q.transverse_model
  transverse_model_eq := Qv.Q.transverse_model_eq
  transverse_cap_smooth := Qv.Q.transverse_cap_smooth
  transverse_full_collar_clear := Qv.Q.transverse_full_collar_clear

def cdxAstra25_normPrepared
    (hzero : ∀ k, (a k).ψ.toEquiv 0 = 0)
    (hband : ∀ k (u : Euc2), ‖(a k).ψ.toEquiv u‖ < Qv.Q.bandStart k ↔ ‖u‖ < 7/16) : P1APreparedStage3Output_v5 η P :=
  { Qv with
    Q := cdxAstra25_normPiece Qv a hzero hband
    crossGeneric_v4 := by
      constructor
      · intro k l x y hn
        change IsManifoldTransverseAt 4 (discCoreMap4D ((cdxAstra25_paramStage3 Qv a).whitney k))
          (discCoreMap4D ((cdxAstra25_paramStage3 Qv a).whitney l)) x.1 y.1
        rw [pmap Qv a k,pmap Qv a l]
        apply cdxAstra25_paramWhitney_transverse _ (swarmW03_contMDiff_discCoreMap4D _)
        apply isManifoldTransverseAt_symm_local
        apply cdxAstra25_paramWhitney_transverse _ (swarmW03_contMDiff_discCoreMap4D _)
        exact isManifoldTransverseAt_symm_local (Qv.crossGeneric_v4.1 k l _ _ (fun h => hn (pinj a h)))
      · intro k l m x y z h₁ h₂ h₃
        exact Qv.crossGeneric_v4.2 k l m ((a k).discEquiv x) ((a l).discEquiv y) ((a m).discEquiv z)
          (fun h => h₁ (pinj a h)) (fun h => h₂ (pinj a h)) (fun h => h₃ (pinj a h))
    badCentral := by
      intro k x ⟨l,y,hn,he⟩
      have hc := Qv.badCentral k ((a k).discEquiv x) ⟨l,(a l).discEquiv y,fun h => hn (pinj a h),he⟩
      by_contra! hh
      change ‖(a k).ψ.toEquiv x.1‖ < 1/2 at hc
      rw [(a k).fix _ hh] at hc
      exact hh.not_gt hc
    body_foreign_whitney_clear := by
      intro k l hn
      change Disjoint _ (range ((cdxAstra25_paramStage3 Qv a).whitney l).core)
      rw [prange Qv a l]
      exact Qv.body_foreign_whitney_clear k l hn
    body_own_whitney_model := by
      intro k m hm
      exact Qv.body_own_whitney_model k ⟨⟨(a k).discEquiv hm.1.choose,hm.1.choose_spec⟩,hm.2⟩ }

#print axioms cdxAstra25_normPiece
#print axioms cdxAstra25_normPrepared
end Poincare4DModern.Core
