import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_DirectChildMeridianCollar4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A closed obstacle may meet the actual attaching boundary of a child.
This does not obstruct normal thinning on its open disk: an open-end
full framed collar together with core clearance suffices. The extended
core, not just its compact restriction, is preserved. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Thin
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}

theorem cdxUltra25_thinNormal_coreMap
    (C : SmoothCap4D b) {ρ a : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (ha0 : 0 < a) (ha1 : a < 1) :
    discCoreMap4D (C.thinNormal hρ0 hρ1 ha0 ha1).disc = discCoreMap4D C.disc := by
  funext u
  change C.disc.extMap (thinNormalMap4D ρ a (euc2ProdToEuc4 (u,0))) = _
  rw [thinNormalMap4D_core]
  rfl

/-- A positive-radius actual framed entry plus open-core avoidance
upgrades to a full open-framing avoidance certificate without changing
the literal framed attaching boundary. In particular the obstacle is
allowed to contain the entire attaching region. -/
theorem cdxUltra25_thin_open_child_clear
    (C : SmoothCap4D b) {Z : Set M} (hZ : IsClosed Z)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hCore : Disjoint (C.disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) Z)
    (hEntry : Disjoint (C.disc.framing '' {p : StandardHandle |
      a ≤ ‖(p.1 : Euc 2)‖ ∧ (p.1 : Euc 2) ∈ OpenD2}) Z) :
    ∃ D : SmoothCap4D b,
      Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) Z ∧
      Set.range D.disc.framing ⊆ Set.range C.disc.framing ∧
      D.disc.core = C.disc.core ∧ discCoreMap4D D.disc = discCoreMap4D C.disc ∧
      D.disc.doublePoints = C.disc.doublePoints := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let S : Set StandardHandle := C.disc.framing ⁻¹' Z ∩ {p | ‖(p.1 : Euc 2)‖ ≤ a}
  have hS : IsCompact S := ((hZ.preimage C.disc.framing.continuous).inter
    (isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const)).isCompact
  have hPos (p : StandardHandle) (hp : p ∈ S) : 0 < ‖(p.2 : Euc 2)‖ := by
    by_contra! hn
    have hzero : (p.2 : Euc 2) = 0 := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
    have hEq : p = (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hzero)
    exact Set.disjoint_left.mp hCore ⟨p.1, mem_ball_zero_iff.mpr (hp.2.trans_lt ha1), by
      change C.disc.framing (p.1, ⟨0,mem_closedBall_self zero_le_one⟩) = C.disc.framing p
      rw [← hEq]⟩ hp.1
  obtain ⟨ρ,hρ0,hρ1,hρavoid⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ p : StandardHandle, p ∈ S → ρ < ‖(p.2 : Euc 2)‖ := by
    by_cases hSnon : S.Nonempty
    · obtain ⟨p,hp,hmin⟩ := hS.exists_isMinOn hSnon
        (continuous_subtype_val.comp continuous_snd).norm.continuousOn
      exact ⟨min 1 (‖(p.2 : Euc 2)‖ / 2), lt_min zero_lt_one (half_pos (hPos p hp)), min_le_left _ _,
        fun q hq => lt_of_le_of_lt (min_le_right _ _) ((half_lt_self (hPos p hp)).trans_le (hmin hq))⟩
    · exact ⟨1,zero_lt_one,le_rfl,fun p hp => (hSnon ⟨p,hp⟩).elim⟩
  let D := C.thinNormal hρ0 hρ1 ha0 ha1
  refine ⟨D,?_,C.thinNormal_range_subset hρ0 hρ1 ha0 ha1,
    ContinuousMap.ext (C.thinNormal_core_eq hρ0 hρ1 ha0 ha1),
    cdxUltra25_thinNormal_coreMap C hρ0 hρ1 ha0 ha1,
    C.thinNormal_doublePoints_eq_v5 hρ0 hρ1 ha0 ha1⟩
  rw [Set.disjoint_left]
  rintro _ ⟨p,hp,rfl⟩ hbad
  let s := thinNormalScale ρ a ‖(p.1 : Euc 2)‖
  have hs0 : 0 ≤ s := hρ0.le.trans (thinNormalScale_bounds hρ1 _).1
  have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
  let q : StandardHandle := (p.1,⟨s • (p.2 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
  have he : D.disc.framing p = C.disc.framing q := rfl
  rw [he] at hbad
  by_cases hpa : a ≤ ‖(p.1 : Euc 2)‖
  · exact Set.disjoint_left.mp hEntry ⟨q,⟨hpa,hp⟩,rfl⟩ hbad
  · have hq : q ∈ S := ⟨hbad,(lt_of_not_ge hpa).le⟩
    have hqnorm : ‖(q.2 : Euc 2)‖ ≤ ρ := by
      change ‖s • (p.2 : Euc 2)‖ ≤ ρ
      rw [show s = ρ from thinNormalScale_eq_rho ha1 (lt_of_not_ge hpa).le,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ0.le]
      exact mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp p.2.2)
    exact (not_lt_of_ge hqnorm) (hρavoid q hq)

end Thin

section Good
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

/-- Top-cap witness transports across a thickness change with exactly
the same extended core. This preserves all signs and actual pairings. -/
theorem cdxUltra25_topCapGood_of_core_eq
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (C D : SmoothCap4D b)
    (hSub : Set.range D.disc.framing ⊆ Set.range C.disc.framing)
    (hCore : D.disc.core = C.disc.core)
    (hExtCore : discCoreMap4D D.disc = discCoreMap4D C.disc)
    (hGood : CdxUltra25TopCapGood (sep := sep) C) :
    CdxUltra25TopCapGood (sep := sep) D := by
  unfold CdxUltra25TopCapGood at *
  rw [hCore,hExtCore]
  exact ⟨hGood.1.mono hSub,hGood.2⟩

/-- The normal-thinning upgrade simultaneously retains the literal V3
top-cap control, transversality, and filled pairing obligations. -/
theorem cdxUltra25_good_child_of_core_and_framed_entry
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (C : SmoothCap4D b)
    (hFin : C.disc.doublePoints.Finite)
    (hGood : CdxUltra25TopCapGood (sep := sep) C)
    {Z : Set M} (hZ : IsClosed Z)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hCore : Disjoint (C.disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) Z)
    (hEntry : Disjoint (C.disc.framing '' {p : StandardHandle |
      a ≤ ‖(p.1 : Euc 2)‖ ∧ (p.1 : Euc 2) ∈ OpenD2}) Z) :
    ∃ D : SmoothCap4D b,
      D.disc.doublePoints.Finite ∧ CdxUltra25TopCapGood (sep := sep) D ∧
      Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) Z := by
  obtain ⟨D,hD,hSub,hCore',hExtCore,hDouble⟩ :=
    cdxUltra25_thin_open_child_clear C hZ ha0 ha1 hCore hEntry
  exact ⟨D,hDouble.symm ▸ hFin,cdxUltra25_topCapGood_of_core_eq C D hSub hCore' hExtCore hGood,hD⟩

end Good

#print axioms cdxUltra25_thinNormal_coreMap
#print axioms cdxUltra25_thin_open_child_clear
#print axioms cdxUltra25_topCapGood_of_core_eq
#print axioms cdxUltra25_good_child_of_core_and_framed_entry
end Poincare4DModern.Core
