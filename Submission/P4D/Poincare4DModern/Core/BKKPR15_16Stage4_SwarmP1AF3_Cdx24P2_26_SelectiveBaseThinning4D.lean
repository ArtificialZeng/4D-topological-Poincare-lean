import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_25_BaseMeridianSafePath4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_01A_Stage3ExtraBodyDisc4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Uniform Stage-1 thinning on a closed set of safe base
parameters. In contrast with global thinning, the guard is permitted to
meet the Whitney core over the removed parameters. -/
theorem cdx24P2_exists_band_and_thin_avoids_on_closed
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ)
    {A : Set ClosedD2} (hA : IsClosed A)
    {Z : Set M} (hZ_cl : IsClosed Z)
    (hZ_whit : Disjoint ((Qv.Q.S.whitney k).core '' A) Z)
    (hZ_col : Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z) :
    ∃ (a_min ρ_cap : ℝ), a_min < 1 / 2 ∧ 0 < ρ_cap ∧
      ∀ (a ρ : ℝ), a_min ≤ a → a < 1 / 2 → 0 < ρ → ρ ≤ ρ_cap → ρ ≤ 1 →
        Disjoint
          (((Qv.Q.S.whitney k).extMap ∘ preparedThinMap ρ a) '' (handleToEuc4 '' {p : StandardHandle | p.1 ∈ A}))
          Z := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hHalf_disj : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (Qv.Q.S.whitney k).framing p ∉ Z := by
    intro p hp
    have hnorm1 : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    let u_col : ClosedD2 := ⟨(1 / 2 : ℝ) • (p.1 : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith⟩
    have hu_norm : ‖(u_col : Euc 2)‖ = (1 / 2 : ℝ) * ‖(p.1 : Euc 2)‖ := by
      change ‖(1 / 2 : ℝ) • (p.1 : Euc 2)‖ = _
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    let q : outerCollarAnnulus := ⟨(u_col, p.2), by
      change (1 / 4 : ℝ) ≤ ‖(u_col : Euc 2)‖; rw [hu_norm]; linarith⟩
    have hq_le : ‖(q.1.1 : Euc 2)‖ ≤ 1 / 2 := by
      change ‖(u_col : Euc 2)‖ ≤ 1 / 2; rw [hu_norm]; linarith
    have hprep : preparedInnerHandle q hq_le = p := by
      apply Prod.ext
      · apply Subtype.ext
        change (2 : ℝ) • ((1 / 2 : ℝ) • (p.1 : Euc 2)) = (p.1 : Euc 2)
        rw [smul_smul]; norm_num
      · rfl
    have hcol_mem : (Qv.Q.S.whitney k).framing p ∈ Set.range (Qv.Q.S.outerCollar k).collarMap :=
      ⟨q, by rw [Qv.Q.inner_match k q hq_le, hprep]⟩
    exact Set.disjoint_left.mp hZ_col hcol_mem
  let S_pre : Set StandardHandle := Prod.fst ⁻¹' A ∩ (Qv.Q.S.whitney k).framing ⁻¹' Z
  have hSpre_cpt : IsCompact S_pre := ((hA.preimage continuous_fst).inter
    (hZ_cl.preimage (Qv.Q.S.whitney k).framing.continuous)).isCompact
  have ha_ex : ∃ a_min : ℝ, 0 < a_min ∧ a_min < 1 / 2 ∧
      ∀ p : StandardHandle, p.1 ∈ A → a_min ≤ ‖(p.1 : Euc 2)‖ → (Qv.Q.S.whitney k).framing p ∉ Z := by
    by_cases hne : S_pre.Nonempty
    · have hcont : Continuous (fun p : StandardHandle => ‖(p.1 : Euc 2)‖) :=
        (continuous_subtype_val.comp continuous_fst).norm
      obtain ⟨pm, hpm, hmax⟩ := hSpre_cpt.exists_isMaxOn hne hcont.continuousOn
      have hpm_lt : ‖(pm.1 : Euc 2)‖ < 1 / 2 := lt_of_not_ge fun hge => hHalf_disj pm hge hpm.2
      let a_min : ℝ := max (1 / 4) ((‖(pm.1 : Euc 2)‖ + 1 / 2) / 2)
      refine ⟨a_min, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
        max_lt (by norm_num) (by linarith), fun p hpA hp hZ => ?_⟩
      have hle : ‖(p.1 : Euc 2)‖ ≤ ‖(pm.1 : Euc 2)‖ := hmax ⟨hpA,hZ⟩
      have hlt : ‖(pm.1 : Euc 2)‖ < a_min := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1 / 4, by norm_num, by norm_num, fun p hpA _ hZ => ?_⟩
      have : p ∈ S_pre := ⟨hpA,hZ⟩; rw [hne] at this; exact this
  obtain ⟨a_min, _, ha_lt, ha_disj⟩ := ha_ex
  have hρ_ex : ∃ ρ_cap : ℝ, 0 < ρ_cap ∧
      ∀ p : StandardHandle, p.1 ∈ A → ‖(p.2 : Euc 2)‖ ≤ ρ_cap → (Qv.Q.S.whitney k).framing p ∉ Z := by
    by_cases hne : S_pre.Nonempty
    · have hcont : Continuous (fun p : StandardHandle => ‖(p.2 : Euc 2)‖) :=
        (continuous_subtype_val.comp continuous_snd).norm
      obtain ⟨pv, hpv, hmin⟩ := hSpre_cpt.exists_isMinOn hne hcont.continuousOn
      have hpv_pos : 0 < ‖(pv.2 : Euc 2)‖ := by
        refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
        have hv0 : (pv.2 : Euc 2) = 0 := norm_eq_zero.mp h0.symm
        have hpv_eq : pv = (pv.1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
          Prod.ext rfl (Subtype.ext hv0)
        have hmem : (Qv.Q.S.whitney k).framing pv ∈ (Qv.Q.S.whitney k).core '' A := by
          rw [hpv_eq]; exact ⟨pv.1, hpv.1, rfl⟩
        exact Set.disjoint_left.mp hZ_whit hmem hpv.2
      refine ⟨min 1 (‖(pv.2 : Euc 2)‖ / 2), lt_min one_pos (half_pos hpv_pos), fun p hpA hp hZ => ?_⟩
      have hle : ‖(pv.2 : Euc 2)‖ ≤ ‖(p.2 : Euc 2)‖ := hmin ⟨hpA,hZ⟩
      have hlt : min 1 (‖(pv.2 : Euc 2)‖ / 2) < ‖(pv.2 : Euc 2)‖ :=
        lt_of_le_of_lt (min_le_right _ _) (by linarith)
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, fun p hpA _ hZ => ?_⟩
      have : p ∈ S_pre := ⟨hpA,hZ⟩; rw [hne] at this; exact this
  obtain ⟨ρ_cap, hρ_pos, hρ_disj⟩ := hρ_ex
  refine ⟨a_min, ρ_cap, ha_lt, hρ_pos, fun a ρ ha_ge ha1 hρ0 hρ_le hρ1 => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨p, hpA, rfl⟩, rfl⟩ hZ
  change (Qv.Q.S.whitney k).extMap (preparedThinMap ρ a (handleToEuc4 p)) ∈ Z at hZ
  let s : ℝ := thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖)
  have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
  have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
  let q : StandardHandle := (p.1, ⟨s • (p.2 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
  have hprep_eq : preparedThinMap ρ a (handleToEuc4 p) = handleToEuc4 q := by
    unfold handleToEuc4 q s; exact preparedThinMap_product_eq_v3 ρ a p.1.1 p.2.1
  rw [hprep_eq, (Qv.Q.S.whitney k).extMap_eq q] at hZ
  by_cases hpa : a ≤ ‖(p.1 : Euc 2)‖
  · exact ha_disj q hpA (ha_ge.trans hpa) hZ
  · push Not at hpa
    have hs_eq : s = ρ := thinNormalScale_eq_rho (by linarith : 2 * a < 1) (by linarith)
    have hqn : ‖(q.2 : Euc 2)‖ ≤ ρ_cap := by
      change ‖s • (p.2 : Euc 2)‖ ≤ ρ_cap
      rw [hs_eq, norm_smul, Real.norm_of_nonneg hρ0.le]
      exact (mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp p.2.2)).trans hρ_le
    exact hρ_disj q hpA hqn hZ


/-- The narrow shell is entirely inside the closed Clifford carrier union. -/
theorem cdx24P2_narrowShell_sub_carrierUnion
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv) :
    sub24NarrowClosedShellUnion Qv ⊆ ⋃ l, Qv.swarmClosedTorusCarrier l := by
  intro y hy
  obtain ⟨l,hl⟩ := Set.mem_iUnion.mp (sub24_narrowClosedShellUnion_sub_shell Qv hy)
  exact Set.mem_iUnion.mpr ⟨l,s24cParTorusShell_sub_carrier Qv hLift l hl⟩

/-- Actual narrow-shell projected contacts are confined to the embedded
body disc after sufficiently thin Stage-1 choices. The open neighborhood
may be chosen separately at every corner, before selecting the thinning. -/
theorem cdx24P2_narrowShell_thinning_outside_bodyDisc
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : Sub24ProtStage3Extra η P Qv hLift) (k : Qv.Q.S.κ) :
    ∃ D : EmbeddedDisc2D,
      D.disc ⊆ Metric.ball (0 : Euc 2) (7 / 16) ∧
      (∀ x : ClosedD2, (Qv.Q.S.whitney k).core x ∈ Qv.swarmClosedTorusCarrier k → x.1 ∈ D.disc) ∧
      (∀ x : ClosedD2, x.1 ∈ D.disc →
        (Qv.Q.S.whitney k).core x ∈ (Qv.Q.cornerChart k).chart.scaledEmbed ''
          (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4)) ∧
      (∀ x y : ClosedD2, x.1 ∈ D.disc → y.1 ∈ D.disc →
        (Qv.Q.S.whitney k).core x = (Qv.Q.S.whitney k).core y → x = y) ∧
      ∀ U : Set (Euc 2), IsOpen U → D.disc ⊆ U →
        ∃ (a_min ρ_cap : ℝ), a_min < 1 / 2 ∧ 0 < ρ_cap ∧
          ∀ (a ρ : ℝ), a_min ≤ a → a < 1 / 2 → 0 < ρ → ρ ≤ ρ_cap → ρ ≤ 1 →
            ∀ p : StandardHandle,
              (Qv.Q.S.whitney k).extMap (preparedThinMap ρ a (handleToEuc4 p)) ∈
                sub24NarrowClosedShellUnion Qv → (p.1 : Euc 2) ∈ U := by
  obtain ⟨D,hD,hcover,hModel,hInj⟩ := hFull.body_disc_core k
  refine ⟨D,hD,hcover,hModel,hInj,fun U hU hDU => ?_⟩
  let A : Set ClosedD2 := Subtype.val ⁻¹' Uᶜ
  have hA : IsClosed A := hU.isClosed_compl.preimage continuous_subtype_val
  have hW : Disjoint ((Qv.Q.S.whitney k).core '' A) (sub24NarrowClosedShellUnion Qv) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u,hu,rfl⟩ hy
    obtain ⟨l,hl⟩ := Set.mem_iUnion.mp (cdx24P2_narrowShell_sub_carrierUnion Qv hLift hy)
    by_cases hlk : l = k
    · subst l
      exact hu (hDU (hcover u hl))
    · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear l k hlk)
        hl ⟨u,rfl⟩
  have hC : Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap)
      (sub24NarrowClosedShellUnion Qv) := by
    refine ((disjoint_iUnion_right.mpr fun l =>
      (Qv.swarm_closed_torus_carrier_collar_clear l k).symm) :
      Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) (⋃ l, Qv.swarmClosedTorusCarrier l)).mono_right
      (cdx24P2_narrowShell_sub_carrierUnion Qv hLift)
  obtain ⟨a_min,ρ_cap,ha,hρ,havoid⟩ := cdx24P2_exists_band_and_thin_avoids_on_closed Qv k hA
    (sub24_narrowClosedShellUnion_isClosed Qv hFull.toFull.cornerChart_lf) hW hC
  refine ⟨a_min,ρ_cap,ha,hρ,fun a ρ ha0 ha1 hρ0 hρcap hρ1 p hp => ?_⟩
  by_contra hnot
  exact Set.disjoint_left.mp (havoid a ρ ha0 ha1 hρ0 hρcap hρ1)
    ⟨_,⟨p,hnot,rfl⟩,rfl⟩ hp

end
#print axioms cdx24P2_exists_band_and_thin_avoids_on_closed
#print axioms cdx24P2_narrowShell_sub_carrierUnion
#print axioms cdx24P2_narrowShell_thinning_outside_bodyDisc
end Poincare4DModern.Core
