import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_26_EquatorSlideCollarPrep4D
import Batteries.Tactic.OpenPrivate

/-!
# Uniform geometric fitting of a meridian equator slide

The only possible intersection of the meridian core with the tower is
its central hit on the planar patch. Choose the new equator inside a
small obstacle-free disk, and a common normal radius on the entire
exterior annulus. The choice is uniform over the compact annulus.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open scoped ContDiff Manifold Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

theorem cdxS1_meridian_core_hit_only
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i : dec.r₁.Outlet}
    (S : P1BStep3Stage2DualSphere T6 dec i)
    (x : ClosedD2) (hx : S.M0.disc.core x ∈ T6.baseCarrier) :
    (x : Euc2) = 0 := by
  obtain ⟨y,_,heq⟩ := S.M_base_loc (x,⟨0,mem_closedBall_self zero_le_one⟩) hx
  exact (S.M_hit_uniq x y heq.symm).1

theorem cdxS1_meridian_center_avoids
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i : dec.r₁.Outlet}
    (S : P1BStep3Stage2DualSphere T6 dec i) {Z : Set M}
    (hZ : Disjoint (range S.F_patch.core) Z) :
    S.M0.disc.core ⟨0,mem_closedBall_self zero_le_one⟩ ∉ Z := by
  rw [← discCoreMap4D_eq_core, S.M_hit_eq,
    discCoreMap4D_eq_core _ ⟨S.x_end,ball_subset_closedBall S.x_end_open.1⟩]
  exact hZ.subset_compl_right (mem_range_self _)

/-- Choose a small closed disk missing the obstacle, and simultaneously
clear the full annulus from the tower by restricting its normal width.
The normal bound is strict enough to retain an open neighborhood of the
new attaching torus in the old meridian framing. -/
theorem cdxS1_meridian_slide_fit
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i : dec.r₁.Outlet}
    (S : P1BStep3Stage2DualSphere T6 dec i) {Z : Set M}
    (hZcl : IsClosed Z) (hZ : Disjoint (range S.F_patch.core) Z) :
    ∃ τ ρ : ℝ, 0 < τ ∧ τ < 1 / 4 ∧ 0 < ρ ∧ ρ < 1 / 2 ∧
      Disjoint (S.M0.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 2 * τ ∧
        ‖(p.2 : Euc2)‖ ≤ 2 * ρ}) Z ∧
      Disjoint (S.M0.disc.framing '' {p : StandardHandle | τ / 2 ≤ ‖(p.1 : Euc2)‖ ∧
        ‖(p.2 : Euc2)‖ ≤ 2 * ρ}) T6.baseCarrier := by
  let w : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  have hw : S.M0.disc.framing (w,w) ∈ Zᶜ := cdxS1_meridian_center_avoids S hZ
  obtain ⟨η,hη,hball⟩ := Metric.isOpen_iff.mp
    (hZcl.isOpen_compl.preimage S.M0.disc.framing.continuous) (w,w) hw
  let τ := min (1 / 8) (η / 4)
  have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ4 : τ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  let A : Set StandardHandle := {p | τ / 2 ≤ ‖(p.1 : Euc2)‖ ∧ p.2 = w}
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hAc : IsCompact A :=
    ((isClosed_le continuous_const (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))).inter
      (isClosed_eq continuous_snd continuous_const)).isCompact
  have hAs : A ⊆ S.M0.disc.framing ⁻¹' T6.baseCarrierᶜ := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩ hbase
    change y = w at hy
    subst y
    have hx0 := cdxS1_meridian_core_hit_only S x hbase
    change τ / 2 ≤ ‖(x : Euc2)‖ at hx
    rw [hx0,norm_zero] at hx
    linarith
  obtain ⟨δ,hδ,hA⟩ := hAc.exists_thickening_subset_open
    (T6.isCompact_baseCarrier.isClosed.isOpen_compl.preimage S.M0.disc.framing.continuous) hAs
  let ρ := min (1 / 4) (min (η / 4) (δ / 4))
  have hρ : 0 < ρ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hρ2 : ρ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hρη : ρ ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hρδ : ρ ≤ δ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨τ,ρ,hτ,hτ4,hρ,hρ2,?_ ,?_⟩
  · rw [disjoint_left]
    rintro _ ⟨p,⟨hp,hq⟩,rfl⟩
    apply hball
    rw [mem_ball,Prod.dist_eq,Subtype.dist_eq,Subtype.dist_eq,dist_zero_right,dist_zero_right]
    exact max_lt (hp.trans_lt (by linarith [min_le_right (1 / 8 : ℝ) (η / 4)]))
      (hq.trans_lt (by linarith))
  · rw [disjoint_left]
    rintro _ ⟨p,⟨hp,hq⟩,rfl⟩
    apply hA
    rw [Metric.mem_thickening_iff]
    refine ⟨(p.1,w),⟨hp,rfl⟩,?_⟩
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Subtype.dist_eq,dist_zero_right]
    exact hq.trans_lt (by linarith)

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS1_meridian_core_hit_only
#print axioms Poincare4DModern.Core.cdxS1_meridian_center_avoids
#print axioms Poincare4DModern.Core.cdxS1_meridian_slide_fit
