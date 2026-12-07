import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_08_EmbeddedFramingFactoryObstruction4D

/-!
# Exact reframe freedom of the separated B caps
Normal thinning preserves the entire extended core map, collar, and exact
dual core. This permits a new admissible input to the same factory.
-/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Thin
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}
  {b : FramedDiskBoundary M K}

/-- Thinning fixes the extended core, not merely its restriction to the disk. -/
theorem cdx25p1_thinHalfCollar_coreMap (C : SmoothCap4D b)
    {ρ a : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    discCoreMap4D (C.thinHalfCollar_v5 hρ0 hρ1 ha0 ha1).disc = discCoreMap4D C.disc := by
  funext u
  change C.disc.extMap (preparedThinMap ρ a (euc2ProdToEuc4 (u, 0))) = _
  rw [preparedThinMap_product_eq_v3, smul_zero]
  rfl

/-- When a closed target is disjoint from the core and the fixed half collar,
one can choose explicit positive thin-half-collar parameters avoiding it. -/
theorem cdx25p1_exists_half_thin_params (C : SmoothCap4D b) (Z : Set M)
    (hZ : IsClosed Z)
    (hCol : Disjoint (C.disc.framing '' {p : StandardHandle | (1/2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) Z)
    (hCore : Disjoint (Set.range C.disc.core) Z) :
    ∃ (ρ a : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (ha0 : 0 < a) (ha1 : a < 1/2),
      Disjoint (Set.range (C.thinHalfCollar_v5 hρ0 hρ1 ha0 ha1).disc.framing) Z := by
  let S := C.disc.framing ⁻¹' Z
  have hS_cpt : IsCompact S := (hZ.preimage C.disc.framing.continuous).isCompact
  by_cases hS_ne : S.Nonempty
  · have hcont_u : Continuous (fun p : StandardHandle => ‖(p.1 : Euc 2)‖) :=
      (continuous_subtype_val.comp continuous_fst).norm
    have hcont_v : Continuous (fun p : StandardHandle => ‖(p.2 : Euc 2)‖) :=
      (continuous_subtype_val.comp continuous_snd).norm
    obtain ⟨pu, hpu, hpu_max⟩ := hS_cpt.exists_isMaxOn hS_ne hcont_u.continuousOn
    obtain ⟨pv, hpv, hpv_min⟩ := hS_cpt.exists_isMinOn hS_ne hcont_v.continuousOn
    have hpu_lt : ‖(pu.1 : Euc 2)‖ < 1 / 2 := lt_of_not_ge fun hge =>
      Set.disjoint_left.mp hCol ⟨pu, hge, rfl⟩ hpu
    have hpv_pos : 0 < ‖(pv.2 : Euc 2)‖ := by
      refine lt_of_le_of_ne (norm_nonneg _) fun heq => ?_
      have hv0 : (pv.2 : Euc 2) = 0 := norm_eq_zero.mp heq.symm
      have hpv_eq : pv = (pv.1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
        Prod.ext rfl (Subtype.ext hv0)
      have hmem : C.disc.framing pv ∈ Set.range C.disc.core := by
        rw [hpv_eq]; exact ⟨pv.1, rfl⟩
      exact Set.disjoint_left.mp hCore hmem hpv
    let a : ℝ := max (1 / 4) ((‖(pu.1 : Euc 2)‖ + 1 / 2) / 2)
    have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have ha1 : a < 1 / 2 := max_lt (by norm_num) (by linarith)
    have hpu_lt_a : ‖(pu.1 : Euc 2)‖ < a := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    let ρ : ℝ := min 1 (‖(pv.2 : Euc 2)‖ / 2)
    have hρ0 : 0 < ρ := lt_min one_pos (half_pos hpv_pos)
    have hρ1 : ρ ≤ 1 := min_le_left _ _
    have hρ_lt_pv : ρ < ‖(pv.2 : Euc 2)‖ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    refine ⟨ρ, a, hρ0, hρ1, ha0, ha1, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hpZ
    let s : ℝ := thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖)
    have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
    have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
    let q : StandardHandle := (p.1, ⟨s • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
    have hqS : q ∈ S := hpZ
    by_cases hpu_case : a ≤ ‖(p.1 : Euc 2)‖
    · have hle : ‖(q.1 : Euc 2)‖ ≤ ‖(pu.1 : Euc 2)‖ := hpu_max hqS
      change ‖(p.1 : Euc 2)‖ ≤ ‖(pu.1 : Euc 2)‖ at hle
      linarith
    · push Not at hpu_case
      have hs_eq : s = ρ := thinNormalScale_eq_rho (by linarith : 2 * a < 1) (by linarith)
      have hge : ‖(pv.2 : Euc 2)‖ ≤ ‖(q.2 : Euc 2)‖ := hpv_min hqS
      have hqv : ‖(q.2 : Euc 2)‖ ≤ ρ := by
        change ‖s • p.2.1‖ ≤ ρ
        rw [hs_eq, norm_smul, Real.norm_of_nonneg hρ0.le]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]
      linarith
  · have hh : Disjoint (Set.range C.disc.framing) Z := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ hpZ
      exact hS_ne ⟨p, hpZ⟩
    refine ⟨1 / 2, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    exact hh.mono_left (C.thinHalfCollar_range_subset_v5 _ _ _ _)
end Thin

section Sep
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}

/-- A family of replacements for the B caps preserving all exact input data
used by the separated-cap specification. -/
structure Cdx25p1BReframe
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1) where
  C : ∀ k, SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))
  sub : ∀ k, Set.range (C k).disc.framing ⊆ Set.range (sep.M_B1 k).disc.framing
  col : ∀ k (p : StandardHandle), (1/2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (C k).disc.framing p = (sep.M_B1 k).disc.framing p
  core : ∀ k, (C k).disc.core = (sep.M_B1 k).disc.core
  coreMap : ∀ k, discCoreMap4D (C k).disc = discCoreMap4D (sep.M_B1 k).disc

theorem cdx25p1_reframe_exactCore (D : Cdx25p1BReframe sep) (k : Qv.Q.S.κ) :
    SwarmV5.swarmRound2ExactDualCore Qv k (D.C k) =
      SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k) := by
  unfold SwarmV5.swarmRound2ExactDualCore
  rw [D.core k]
  have h : (D.C k).disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} =
      (sep.M_B1 k).disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} :=
    Set.image_congr fun p hp => D.col k p hp.1
  rw [h]

/-- Literal replacement separated caps with the same Round-1 core data,
pairings, collar, initial parallel caps, and Stage-1 constraints. -/
def cdx25p1_reframeSep (D : Cdx25p1BReframe sep) :
    Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1 where
  hG_eq := sep.hG_eq
  M_A1 := sep.M_A1
  M_B1 := D.C
  validMB1 := {
    hCollar := fun k p hp => (D.col k p hp).trans (sep.validMB1.hCollar k p hp)
    hSmall := fun k => HasControlDiameter.mono (D.sub k) (sep.validMB1.hSmall k)
    hOuterCollarCore := fun k l => by rw [D.core]; exact sep.validMB1.hOuterCollarCore k l
    hWhitneyCore := fun k l => by rw [D.core]; exact sep.validMB1.hWhitneyCore k l
    hInner_clear_neckSlab := fun k m => by rw [D.core]; exact sep.validMB1.hInner_clear_neckSlab k m
    hCoreDisjPar := fun k l sgn _ _ hα0 hα hρ0 hρ => by
      rw [D.core]; exact sep.validMB1.hCoreDisjPar k l sgn hα0 hα hρ0 hρ }
  hMA1_collar := sep.hMA1_collar
  hMA1_small := sep.hMA1_small
  hMA1_outerCollar := sep.hMA1_outerCollar
  hMA1_whitney := sep.hMA1_whitney
  hMA1_inner_clear_neckSlab := sep.hMA1_inner_clear_neckSlab
  hMA1_inner_clear_capBdy := sep.hMA1_inner_clear_capBdy
  hMA1_finDP := sep.hMA1_finDP
  hMB1_inner_clear_crescent := fun k m => by rw [D.core]; exact sep.hMB1_inner_clear_crescent k m
  hMB1_inner_clear_capBdy := fun k m => by rw [D.core]; exact sep.hMB1_inner_clear_capBdy k m
  hM1_clear_stage1Tor := fun k l j => by rw [cdx25p1_reframe_exactCore D]; exact sep.hM1_clear_stage1Tor k l j
  hM1_clear_retBase := fun k l => by rw [D.core]; exact sep.hM1_clear_retBase k l
  hM1_clear_localFill_closed := fun k l j h => by
    rw [cdx25p1_reframe_exactCore D]; exact sep.hM1_clear_localFill_closed k l j h
  hM1_hit_inner := by
    intro k m isB u v hne
    simpa only [D.core] using sep.hM1_hit_inner k m isB u v hne
  hM1_hit_transv := by
    intro k m isB u v hne
    simpa only [D.core, D.coreMap] using sep.hM1_hit_transv k m isB u v hne
  C_parA := sep.C_parA
  C_parB := sep.C_parB
  hCpar_collar := sep.hCpar_collar
  hCpar_small := sep.hCpar_small
  hCpar_disj_M1 := fun m k j h => by rw [cdx25p1_reframe_exactCore D]; exact sep.hCpar_disj_M1 m k j h
  hCpar_open_disj_ownStage1 := sep.hCpar_open_disj_ownStage1
  hCpar_clear_ext := sep.hCpar_clear_ext
  hCpar_open_clear_v0Stage4Obs := sep.hCpar_open_clear_v0Stage4Obs
  hCpar_open_clear_crescent := sep.hCpar_open_clear_crescent
  Z_fill_sep := sep.Z_fill_sep
  hZfill_closed := sep.hZfill_closed
  hZfill_disj := sep.hZfill_disj
  hM1_pair := by
    intro k m isB
    let L (f g : C(ClosedD2, M)) (fm gm : Euc 2 → M) : Prop :=
      let S := {p : ClosedD2 × ClosedD2 | ((k, isB), p.1) ≠ ((m, true), p.2) ∧ f p.1 = g p.2}
      ∃ pair : SwarmV5.SwarmFilledPairing r η_sep (v0Stage4Obs Qv) f g S
          (fun p => manifoldTransverseSign4D P.orient fm gm p.1.1 p.2.1),
        ∀ p : S, ∃ T : C(ClosedD2, M),
          (∀ z : BoundaryS1, T (boundaryS1ToD2 z) =
            whitneySegLoop f g p.1.1 (pair.inv p).1.1 p.1.2 (pair.inv p).1.2
              (pair.hit p) (pair.hit (pair.inv p)) z) ∧
          Set.range T ⊆ sep.Z_fill_sep ∧ HasControlDiameter r η_sep (Set.range T)
    change L (if isB then (D.C k).disc.core else (sep.M_A1 k).disc.core)
      (D.C m).disc.core (if isB then discCoreMap4D (D.C k).disc else discCoreMap4D (sep.M_A1 k).disc)
      (discCoreMap4D (D.C m).disc)
    rw [D.core k, D.core m, D.coreMap k, D.coreMap m]
    exact sep.hM1_pair k m isB

end Sep
#print axioms cdx25p1_thinHalfCollar_coreMap
#print axioms cdx25p1_exists_half_thin_params
#print axioms cdx25p1_reframe_exactCore
#print axioms cdx25p1_reframeSep
end Poincare4DModern.Core
