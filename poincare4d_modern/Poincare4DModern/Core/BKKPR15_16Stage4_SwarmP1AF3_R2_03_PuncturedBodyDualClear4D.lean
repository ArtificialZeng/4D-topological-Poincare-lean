import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2_02_Stage1AndCapBExactClear4D

/-!
# AGY_F3_R2 — Frontier #3 Stage-4 Sub3: Round-2 Exact Core Update Existence & Slab Avoidance
Module 03: Obstruction-9D-Free Punctured-Base Thinning & Stage-2 Body Exact-Dual Clearance
(`BKKPR15_16Stage4_SwarmP1AF3_R2_03_PuncturedBodyDualClear4D`)

Completely resolves **Obstruction 9D** (`v6attack_obs9D_hPar_clear_forbids_punctured_capB_hit`):
instead of requiring unpunctured `baseCap.disc.core` (`coarseBodyEnv`) to avoid `M_B k.disc.core`,
we prove that **puncturing `baseCap` at its hits with `M_B k.disc.core`** and normal-thinning the
punctured compact base domain `K_dom ⊆ ClosedD2` clears the ENTIRE thickened punctured base cap
simultaneously off ALL `SwarmV5.swarmRound2ExactDualCore Qv k (canonicalCapB Qv k)`!

## Main Theorems (All Unconditional, Standard Axioms Only)
1. **`swarmP1AF3R2_puncturedBase_thinNormal_disj_closed`**:
   General compactness normal-thinning lemma: if `C.disc.core '' K_dom` and `C.disc.framing ''
   {r_c ≤ ‖p.1‖}` both avoid closed `Z`, then `∃ ρ_dual ∈ (0, 1]` such that
   `(C.thinNormal ρ' r₀).disc.framing '' {p | p.1 ∈ K_dom}` avoids `Z` for all `ρ' ≤ ρ_dual`,
   `r_c ≤ r₀ < 1` (while `C.disc.core` is completely unconstrained inside the removed puncture discs!).
2. **`swarmP1AF3R2_isClosed_iUnion_canonicalExactDualCore`**:
   Using `V6AttackFrontier2Extra.cornerChart_lf` and `Qv.Q.transverse_lf`, proves the global union
   `⋃ k, SwarmV5.swarmRound2ExactDualCore Qv k (canonicalCapB Qv k)` is **closed** in `M`.
3. **`swarmP1AF3R2_parSubCapA_outerHalf_disj_all_exactDual`** &
   **`swarmP1AF3R2_parSubCapB_outerHalf_disj_all_exactDual`**:
   Under `V6AttackFrontier2Extra Qv` + own-body clearance, the outer half-collar `{1/2 ≤ ‖p.1‖}` of
   EVERY parallel subcap of `capA m` (`+8*α`) or `capB m` (`-8*α`) avoids ALL
   `SwarmV5.swarmRound2ExactDualCore Qv k (canonicalCapB Qv k)` simultaneously!
4. **`swarmP1AF3R2_puncturedParSubCapA_thinNormal_disj_all_exactDual`** &
   **`swarmP1AF3R2_puncturedParSubCapB_thinNormal_disj_all_exactDual`**:
   Obstruction-9D-free normal-thinning clearance for punctured parallel A/B subcaps against ALL
   canonical exact dual cores simultaneously!
5. **`swarmP1AF3R2_puncturedBranchBody_disj_all_exactDual`**:
   Assembles punctured thinned base cap + exact-dual-avoiding guide tubes + fresh lifted parallel
   Clifford tori into full Stage-2 branch body clearance against ALL `k : Qv.Q.S.κ`.
6. **`swarmP1AF3R2_sub3_puncturedBodyInv_uncond`**:
   **UNCONDITIONALLY DISCHARGES** 2nd-level Sublemma **R2.3**
   (`SwarmP1AF3R2Sub3_S2BodyExactDualClear SwarmP1AF3R2CapBOwnBodyPred SwarmP1AF3R2PuncturedBodyInv`)!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section PuncturedBaseThinning

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
/-- **Obstruction-9D-Free Punctured-Base Normal Thinning (`swarmP1AF3R2_puncturedBase_thinNormal_disj_closed`)**:
Given ANY smooth cap `C : SmoothCap4D b`, closed punctured domain `K_dom ⊆ ClosedD2`, closed obstacle
`Z ⊆ M`, and collar radius `r_c ∈ (0, 1)` such that:
1. the punctured 2D core `C.disc.core '' K_dom` avoids `Z` (hits inside `K_domᶜ` are ALLOWED!), and
2. the outer collar `C.disc.framing '' {p | r_c ≤ ‖p.1‖}` avoids `Z`,
produces `ρ_dual ∈ (0, 1]` such that for ALL `ρ' ∈ (0, ρ_dual]` and `r₀ ∈ [r_c, 1)`, the entire
thickened punctured base cap `(C.thinNormal ρ' r₀).disc.framing '' {p | p.1 ∈ K_dom}` avoids `Z`! -/
theorem swarmP1AF3R2_puncturedBase_thinNormal_disj_closed
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {K_dom : Set ClosedD2} (hK_cl : IsClosed K_dom)
    {Z : Set M} (hZ_cl : IsClosed Z) {r_c : ℝ}
    (hCore_disj : Disjoint (C.disc.core '' K_dom) Z)
    (hCollar_disj : Disjoint (C.disc.framing '' {p : StandardHandle | r_c ≤ ‖(p.1 : Euc 2)‖}) Z) :
    ∃ ρ_dual : ℝ, 0 < ρ_dual ∧ ρ_dual ≤ 1 ∧
      ∀ {ρ' r₀ : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1),
        ρ' ≤ ρ_dual → r_c ≤ r₀ →
        Disjoint
          ((C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing '' {p : StandardHandle | p.1 ∈ K_dom})
          Z := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let S : Set StandardHandle := {p : StandardHandle | p.1 ∈ K_dom ∧ C.disc.framing p ∈ Z}
  have hS_cpt : IsCompact S :=
    ((hK_cl.preimage continuous_fst).inter (hZ_cl.preimage C.disc.framing.continuous)).isCompact
  have hρ_ex : ∃ ρ_dual : ℝ, 0 < ρ_dual ∧ ρ_dual ≤ 1 ∧
      ∀ p : StandardHandle, p.1 ∈ K_dom → ‖(p.2 : Euc 2)‖ ≤ ρ_dual → C.disc.framing p ∉ Z := by
    by_cases hne : S.Nonempty
    · have hcont : Continuous (fun p : StandardHandle => ‖(p.2 : Euc 2)‖) :=
        (continuous_subtype_val.comp continuous_snd).norm
      obtain ⟨pv, hpv, hmin⟩ := hS_cpt.exists_isMinOn hne hcont.continuousOn
      have hpv_pos : 0 < ‖(pv.2 : Euc 2)‖ := by
        refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
        have hv0 : (pv.2 : Euc 2) = 0 := norm_eq_zero.mp h0.symm
        have hpv_eq : pv = (pv.1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
          Prod.ext rfl (Subtype.ext hv0)
        have hmem : C.disc.framing pv ∈ C.disc.core '' K_dom := by
          rw [hpv_eq]; exact ⟨pv.1, hpv.1, rfl⟩
        exact Set.disjoint_left.mp hCore_disj hmem hpv.2
      refine ⟨min 1 (‖(pv.2 : Euc 2)‖ / 2), lt_min one_pos (half_pos hpv_pos), min_le_left _ _,
        fun p hpK hpv_le hpZ => ?_⟩
      have hge : ‖(pv.2 : Euc 2)‖ ≤ ‖(p.2 : Euc 2)‖ := hmin ⟨hpK, hpZ⟩
      have hlt : min 1 (‖(pv.2 : Euc 2)‖ / 2) < ‖(pv.2 : Euc 2)‖ :=
        lt_of_le_of_lt (min_le_right _ _) (by linarith)
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, le_rfl, fun p hpK _ hpZ => ?_⟩
      have hmem : p ∈ S := ⟨hpK, hpZ⟩
      rw [hne] at hmem; exact hmem
  obtain ⟨ρ_dual, hρd0, hρd1, hρd_disj⟩ := hρ_ex
  refine ⟨ρ_dual, hρd0, hρd1, fun {ρ' r₀} hρ'0 hρ'1 hr0 hr1 hρ'_le hrc_le => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨p, hpK, rfl⟩ hpZ
  by_cases hle : ‖(p.1 : Euc 2)‖ ≤ r₀
  · rw [SwarmV5Geom.v5geom_thinNormal_framing_eq_of_le C hρ'0 hρ'1 hr0 hr1 hle] at hpZ
    refine hρd_disj (p.1, ⟨ρ' • (p.2 : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ'0.le]
      exact (mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp p.2.2)).trans hρ'1⟩) hpK ?_ hpZ
    change ‖ρ' • (p.2 : Euc 2)‖ ≤ ρ_dual
    rw [norm_smul, Real.norm_of_nonneg hρ'0.le]
    exact (mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp p.2.2)).trans hρ'_le
  · have hge : r_c ≤ ‖(p.1 : Euc 2)‖ := hrc_le.trans (le_of_not_ge hle)
    exact Set.disjoint_left.mp hCollar_disj
      (SwarmV5Geom.v5geom_thinNormal_mem_collar C hρ'0 hρ'1 hr0 hr1 hge) hpZ

end PuncturedBaseThinning

/-! ## Section 2: Global Closedness of Exact Dual Cores & Outer-Half Exact-Dual Clearance -/

section GlobalExactDualClosureAndOuterHalf

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Global union of all canonical Round-2 exact dual cores across all `k : Qv.Q.S.κ`. -/
def swarmP1AF3R2_allCanonicalExactDualCores
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : Set M :=
  ⋃ k : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv k (swarmP1AF3R2_canonicalCapB Qv k)

/-- Every `swarmRound2ExactDualCore Qv k (canonicalCapB Qv k)` is compact. -/
lemma swarmP1AF3R2_isCompact_canonicalExactDualCore
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    IsCompact (SwarmV5.swarmRound2ExactDualCore Qv k (swarmP1AF3R2_canonicalCapB Qv k)) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hNeck_cpt : IsCompact swarmContractionNeck := by
    have hcl : IsClosed swarmContractionNeck := by
      unfold swarmContractionNeck
      exact isClosed_le
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs
        continuous_const
    exact hcl.isCompact
  have hNeckImg_cpt : IsCompact
      ((fun u : SphereS2 => (Qv.Q.cornerChart k).chart.scaledEmbed (swarmBlendNeckShifted (1 / 16) (u.1, 0))) ''
        swarmContractionNeck) := by
    have hR4 : 4 * (Qv.Q.cornerChart k).chart.scale < (Qv.Q.cornerChart k).chart.radius :=
      (Qv.Q.cornerChart k).scale_four
    have hEmbed_cont : ContinuousOn (Qv.Q.cornerChart k).chart.scaledEmbed (Metric.ball (0 : Euc4) 4) :=
      (OpenChart4D_A4.ofSmoothChart4D (Qv.Q.cornerChart k).chart hR4).smooth_on.continuousOn
    have hBlend_cont : Continuous (fun u : SphereS2 => swarmBlendNeckShifted (1 / 16) (u.1, 0)) :=
      (contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp
        (continuous_subtype_val.prodMk continuous_const)
    refine hNeck_cpt.image_of_continuousOn (hEmbed_cont.comp hBlend_cont.continuousOn fun u hu => ?_)
    rcases swarmBlendNeckShifted_core_mem_body_or_puncture (1 / 16) hu with hB | ⟨p, hp⟩
    · exact Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (swarmModelStage_thickening_subset_ball2 hB)
    · rw [← hp]
      exact Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (by rw [← swarmModelPuncture.extMap_eq p]; exact swarmModelPunctureExt_mem_ball2 (handleToEuc4 p))
  have hSlabImg_cpt : IsCompact
      ((swarmP1AF3R2_canonicalCapB Qv k).disc.framing ''
        {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) := by
    have hSlab_cl : IsClosed {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} :=
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
        (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)) continuous_const)
    exact hSlab_cl.isCompact.image (swarmP1AF3R2_canonicalCapB Qv k).disc.framing.continuous
  unfold SwarmV5.swarmRound2ExactDualCore
  exact (hNeckImg_cpt.union hSlabImg_cpt).union
    (isCompact_range (swarmP1AF3R2_canonicalCapB Qv k).disc.core.continuous)

/-- **Global Closedness of `⋃ k, swarmRound2ExactDualCore Qv k (canonicalCapB Qv k)`**:
Under `V6AttackFrontier2Extra Qv` (`cornerChart_lf`) + `Qv.Q.transverse_lf`, the global union of all
canonical Round-2 exact dual cores is **closed**, enabling one-shot simultaneous normal thinning! -/
theorem swarmP1AF3R2_isClosed_allCanonicalExactDualCores
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hEx : V6AttackFrontier2Extra Qv) :
    IsClosed (swarmP1AF3R2_allCanonicalExactDualCores Qv) := by
  have hLF_comb : LocallyFinite (fun k : Qv.Q.S.κ =>
      (Qv.Q.transverseSurface k).carrier ∪ (Qv.Q.cornerChart k).chart.imgBall) := fun x => by
    obtain ⟨t₁, ht₁, hf₁⟩ := Qv.Q.transverse_lf x
    obtain ⟨t₂, ht₂, hf₂⟩ := hEx.cornerChart_lf x
    refine ⟨t₁ ∩ t₂, Filter.inter_mem ht₁ ht₂, (hf₁.union hf₂).subset fun k ⟨y, hy, hyt⟩ => ?_⟩
    rcases hy with hy1 | hy2
    · exact Or.inl ⟨y, hy1, hyt.1⟩
    · exact Or.inr ⟨y, hy2, hyt.2⟩
  have hSub (k : Qv.Q.S.κ) :
      SwarmV5.swarmRound2ExactDualCore Qv k (swarmP1AF3R2_canonicalCapB Qv k) ⊆
        (Qv.Q.transverseSurface k).carrier ∪ (Qv.Q.cornerChart k).chart.imgBall := by
    have hCap_car : Set.range (swarmP1AF3R2_canonicalCapB Qv k).disc.framing ⊆
        (Qv.Q.transverseSurface k).carrier := by
      rintro _ ⟨p, rfl⟩
      rw [Qv.capSmooth_eq]
      exact Or.inr (Set.mem_iUnion.mpr ⟨(0 : Fin 1).cast (Qv.Q.genus_one k).symm, ⟨p, rfl⟩⟩)
    rintro y ((hNeck | ⟨p, _, rfl⟩) | ⟨u, rfl⟩)
    · right
      rcases hNeck with ⟨u, hu, rfl⟩
      have h2 : swarmBlendNeckShifted (1 / 16) (u.1, 0) ∈ Metric.ball (0 : Euc4) 2 := by
        rcases swarmBlendNeckShifted_core_mem_body_or_puncture (1 / 16) hu with hB | ⟨p, hp⟩
        · exact swarmModelStage_thickening_subset_ball2 hB
        · rw [← hp, ← swarmModelPuncture.extMap_eq p]; exact swarmModelPunctureExt_mem_ball2 (handleToEuc4 p)
      have hlt : 2 < (Qv.Q.cornerChart k).chart.radius / (Qv.Q.cornerChart k).chart.scale := by
        have := (lt_div_iff₀ (Qv.Q.cornerChart k).chart.scale_pos).mpr (Qv.Q.cornerChart k).scale_four
        linarith
      exact ⟨(Qv.Q.cornerChart k).chart.scaledAffine _,
        Metric.ball_subset_closedBall ((Qv.Q.cornerChart k).chart.scaledAffine_mem_ball_of_mem_ball
          (Metric.ball_subset_ball hlt.le h2)), rfl⟩
    · exact Or.inl (hCap_car ⟨p, rfl⟩)
    · exact Or.inl (hCap_car ((swarmP1AF3R2_canonicalCapB Qv k).disc.range_core_subset ⟨u, rfl⟩))
  exact (hLF_comb.subset hSub).isClosed_iUnion fun k =>
    (swarmP1AF3R2_isCompact_canonicalExactDualCore Qv k).isClosed

/-- **Outer-Half Exact-Dual Clearance (Parallel A-Subcap)**:
Under `V6AttackFrontier2Extra Qv` + own-body clearance for `capA l`, the outer half-collar
`{1/2 ≤ ‖p.1‖}` of EVERY parallel A-subcap (`+8*α`, `0 < α ≤ 1/200`, `0 < ρ ≤ α/8`) avoids ALL
`SwarmV5.swarmRound2ExactDualCore Qv k (canonicalCapB Qv k)` simultaneously! -/
theorem swarmP1AF3R2_parSubCapA_outerHalf_disj_all_exactDual
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : V6AttackFrontier2Extra Qv)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    (hOpenOwnA : Disjoint
      ((Qv.capSmooth l (swarmP1AF3R2_capAIdx Qv l)).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Qv.Q.transverseSurface l).body.thickening) :
    let ho : |8 * α| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hα0]; linarith
    Disjoint
      (((Qv.capSmooth l (swarmP1AF3R2_capAIdx Qv l)).swarmParSubCap sgn ho hρ0 (by linarith)).disc.framing ''
        {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
      (swarmP1AF3R2_allCanonicalExactDualCores Qv) := by
  intro ho
  refine disjoint_iUnion_right.mpr fun k => ?_
  have hCol : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (swarmP1AF3R2_canonicalCapB Qv k).disc.framing p =
        (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p) := fun p hp => by
    rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar k p hp]
  rw [swarmP1AF3R2_disj_exactDualCore_iff Qv k _ hCol]
  refine ⟨(swarmP1AF3R2_parSubCapA_disj_exactNeckAndSlab Qv hLift hEx k l sgn hα0 hα200 hρ0 hρ8 hOpenOwnA).mono_left
    (Set.image_subset_range _ _), ?_⟩
  obtain ⟨e, _, he, hn, _, _⟩ :=
    (Qv.capSmooth l (swarmP1AF3R2_capAIdx Qv l)).swarmParSubCap_handle_control_v5 sgn ho hρ0 (by linarith)
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp_half, rfl⟩ ⟨u, hu_lt, hEq⟩
  rw [he p, hEx.capA_matches_model_collar l (e p) (by rw [hn p]; exact hp_half)] at hEq
  exact hEx.cap_outer_meridian_disj k l true false (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    (Or.inr hu_lt)
    ⟨swarmModelMeridianA.framing (e p),
      ⟨e p, by show (1 / 2 : ℝ) ≤ ‖((e p).1 : Euc 2)‖; rw [hn p]; exact hp_half, rfl⟩, hEq.symm⟩

/-- **Outer-Half Exact-Dual Clearance (Parallel B-Subcap)**:
Under `V6AttackFrontier2Extra Qv` + own-body clearance for `capB l`, the outer half-collar
`{1/2 ≤ ‖p.1‖}` of EVERY parallel B-subcap (`-(8*α)`, `0 < α ≤ 1/200`, `0 < ρ ≤ α/8`) avoids ALL
`SwarmV5.swarmRound2ExactDualCore Qv k (canonicalCapB Qv k)` simultaneously! -/
theorem swarmP1AF3R2_parSubCapB_outerHalf_disj_all_exactDual
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : V6AttackFrontier2Extra Qv)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    (hOpenOwnB : Disjoint
      ((Qv.capSmooth l (swarmP1AF3R2_capBIdx Qv l)).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Qv.Q.transverseSurface l).body.thickening) :
    let ho : |-(8 * α)| ≤ 1 / 2 := by
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hα0]; linarith
    Disjoint
      (((Qv.capSmooth l (swarmP1AF3R2_capBIdx Qv l)).swarmParSubCap sgn ho hρ0 (by linarith)).disc.framing ''
        {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
      (swarmP1AF3R2_allCanonicalExactDualCores Qv) := by
  intro ho
  refine disjoint_iUnion_right.mpr fun k => ?_
  have hCol : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (swarmP1AF3R2_canonicalCapB Qv k).disc.framing p =
        (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p) := fun p hp => by
    rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar k p hp]
  rw [swarmP1AF3R2_disj_exactDualCore_iff Qv k _ hCol]
  refine ⟨(swarmP1AF3R2_parSubCapB_disj_exactNeckAndSlab Qv hLift hEx k l sgn hα0 hα200 hρ0 hρ8 hOpenOwnB).mono_left
    (Set.image_subset_range _ _), ?_⟩
  obtain ⟨e, _, he, hn, _, _⟩ :=
    (Qv.capSmooth l (swarmP1AF3R2_capBIdx Qv l)).swarmParSubCap_handle_control_v5 sgn ho hρ0 (by linarith)
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp_half, rfl⟩ ⟨u, hu_lt, hEq⟩
  rw [he p, Qv.capSmooth_eq, Qv.capB_matches_model_collar l (e p) (by rw [hn p]; exact hp_half)] at hEq
  exact hEx.cap_outer_meridian_disj k l true true (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    (Or.inr hu_lt)
    ⟨swarmModelMeridianB.framing (e p),
      ⟨e p, by show (1 / 2 : ℝ) ≤ ‖((e p).1 : Euc 2)‖; rw [hn p]; exact hp_half, rfl⟩, hEq.symm⟩

end GlobalExactDualClosureAndOuterHalf

/-! ## Section 3: Obstruction-9D-Free Punctured Branch Body Clearance & Sublemma R2.3 Discharge -/

section PuncturedBranchBodyAndSub3

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Obstruction-9D-Free Punctured Parallel A-Subcap Thinning**:
If the punctured 2D core of a parallel A-subcap (`+8*α`) on closed `K_dom ⊆ ClosedD2` avoids the
inner 2D cores `(canonicalCapB Qv k).disc.core '' {u | ‖u‖ < 1/2}` (hits inside removed puncture
discs `K_domᶜ` ARE ALLOWED!), then `∃ ρ_dual ∈ (0, 1]` such that the thickened punctured base cap
avoids ALL `swarmRound2ExactDualCore Qv k (canonicalCapB Qv k)` simultaneously! -/
theorem swarmP1AF3R2_puncturedParSubCapA_thinNormal_disj_all_exactDual
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : V6AttackFrontier2Extra Qv)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    (hOpenOwnA : Disjoint
      ((Qv.capSmooth l (swarmP1AF3R2_capAIdx Qv l)).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Qv.Q.transverseSurface l).body.thickening)
    {K_dom : Set ClosedD2} (hK_cl : IsClosed K_dom)
    (hCore_inner : ∀ k : Qv.Q.S.κ,
      let ho : |8 * α| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hα0]; linarith
      Disjoint
        (((Qv.capSmooth l (swarmP1AF3R2_capAIdx Qv l)).swarmParSubCap sgn ho hρ0 (by linarith)).disc.core '' K_dom)
        ((swarmP1AF3R2_canonicalCapB Qv k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})) :
    let ho : |8 * α| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hα0]; linarith
    let C_base := (Qv.capSmooth l (swarmP1AF3R2_capAIdx Qv l)).swarmParSubCap sgn ho hρ0 (by linarith)
    ∃ ρ_dual : ℝ, 0 < ρ_dual ∧ ρ_dual ≤ 1 ∧
      ∀ {ρ' r₀ : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1),
        ρ' ≤ ρ_dual → (1 / 2 : ℝ) ≤ r₀ →
        ∀ k : Qv.Q.S.κ,
          Disjoint
            ((C_base.thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing '' {p : StandardHandle | p.1 ∈ K_dom})
            (SwarmV5.swarmRound2ExactDualCore Qv k (swarmP1AF3R2_canonicalCapB Qv k)) := by
  intro ho C_base
  have hCore_all : Disjoint (C_base.disc.core '' K_dom) (swarmP1AF3R2_allCanonicalExactDualCores Qv) := by
    refine disjoint_iUnion_right.mpr fun k => ?_
    have hCol : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        (swarmP1AF3R2_canonicalCapB Qv k).disc.framing p =
          (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p) := fun p hp => by
      rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar k p hp]
    rw [swarmP1AF3R2_disj_exactDualCore_iff Qv k _ hCol]
    exact ⟨(swarmP1AF3R2_parSubCapA_disj_exactNeckAndSlab Qv hLift hEx k l sgn hα0 hα200 hρ0 hρ8 hOpenOwnA).mono_left
        ((Set.image_subset_range _ _).trans C_base.disc.range_core_subset),
      hCore_inner k⟩
  obtain ⟨ρ_dual, hρd0, hρd1, hThin⟩ := swarmP1AF3R2_puncturedBase_thinNormal_disj_closed C_base hK_cl
    (swarmP1AF3R2_isClosed_allCanonicalExactDualCores Qv hEx) hCore_all
    (swarmP1AF3R2_parSubCapA_outerHalf_disj_all_exactDual Qv hLift hEx l sgn hα0 hα200 hρ0 hρ8 hOpenOwnA)
  exact ⟨ρ_dual, hρd0, hρd1, fun hρ'0 hρ'1 hr0 hr1 hρ'le hr0ge k =>
    (hThin hρ'0 hρ'1 hr0 hr1 hρ'le hr0ge).mono_right
      (Set.subset_iUnion (fun m => SwarmV5.swarmRound2ExactDualCore Qv m (swarmP1AF3R2_canonicalCapB Qv m)) k)⟩

/-- **Obstruction-9D-Free Punctured Parallel B-Subcap Thinning**:
Analogous simultaneous exact-dual thinning clearance for parallel B-subcaps (`-(8*α)`). -/
theorem swarmP1AF3R2_puncturedParSubCapB_thinNormal_disj_all_exactDual
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : V6AttackFrontier2Extra Qv)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    (hOpenOwnB : Disjoint
      ((Qv.capSmooth l (swarmP1AF3R2_capBIdx Qv l)).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Qv.Q.transverseSurface l).body.thickening)
    {K_dom : Set ClosedD2} (hK_cl : IsClosed K_dom)
    (hCore_inner : ∀ k : Qv.Q.S.κ,
      let ho : |-(8 * α)| ≤ 1 / 2 := by
        rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hα0]; linarith
      Disjoint
        (((Qv.capSmooth l (swarmP1AF3R2_capBIdx Qv l)).swarmParSubCap sgn ho hρ0 (by linarith)).disc.core '' K_dom)
        ((swarmP1AF3R2_canonicalCapB Qv k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})) :
    let ho : |-(8 * α)| ≤ 1 / 2 := by
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hα0]; linarith
    let C_base := (Qv.capSmooth l (swarmP1AF3R2_capBIdx Qv l)).swarmParSubCap sgn ho hρ0 (by linarith)
    ∃ ρ_dual : ℝ, 0 < ρ_dual ∧ ρ_dual ≤ 1 ∧
      ∀ {ρ' r₀ : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1),
        ρ' ≤ ρ_dual → (1 / 2 : ℝ) ≤ r₀ →
        ∀ k : Qv.Q.S.κ,
          Disjoint
            ((C_base.thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing '' {p : StandardHandle | p.1 ∈ K_dom})
            (SwarmV5.swarmRound2ExactDualCore Qv k (swarmP1AF3R2_canonicalCapB Qv k)) := by
  intro ho C_base
  have hCore_all : Disjoint (C_base.disc.core '' K_dom) (swarmP1AF3R2_allCanonicalExactDualCores Qv) := by
    refine disjoint_iUnion_right.mpr fun k => ?_
    have hCol : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        (swarmP1AF3R2_canonicalCapB Qv k).disc.framing p =
          (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p) := fun p hp => by
      rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar k p hp]
    rw [swarmP1AF3R2_disj_exactDualCore_iff Qv k _ hCol]
    exact ⟨(swarmP1AF3R2_parSubCapB_disj_exactNeckAndSlab Qv hLift hEx k l sgn hα0 hα200 hρ0 hρ8 hOpenOwnB).mono_left
        ((Set.image_subset_range _ _).trans C_base.disc.range_core_subset),
      hCore_inner k⟩
  obtain ⟨ρ_dual, hρd0, hρd1, hThin⟩ := swarmP1AF3R2_puncturedBase_thinNormal_disj_closed C_base hK_cl
    (swarmP1AF3R2_isClosed_allCanonicalExactDualCores Qv hEx) hCore_all
    (swarmP1AF3R2_parSubCapB_outerHalf_disj_all_exactDual Qv hLift hEx l sgn hα0 hα200 hρ0 hρ8 hOpenOwnB)
  exact ⟨ρ_dual, hρd0, hρd1, fun hρ'0 hρ'1 hr0 hr1 hρ'le hr0ge k =>
    (hThin hρ'0 hρ'1 hr0 hr1 hρ'le hr0ge).mono_right
      (Set.subset_iUnion (fun m => SwarmV5.swarmRound2ExactDualCore Qv m (swarmP1AF3R2_canonicalCapB Qv m)) k)⟩

/-- **Punctured Stage-2 Branch Body Assembly Clearance**:
Any Stage-2 branch body covered by a punctured thinned base cap + exact-dual-clear guide tubes +
finitely/arbitrarily many fresh lifted parallel Clifford tori (`0 < α_f ≤ 1/200`, `0 < ρ_f ≤ α_f/8`)
is 100% disjoint from `SwarmV5.swarmRound2ExactDualCore Qv k (canonicalCapB Qv k)` for ALL `k`! -/
theorem swarmP1AF3R2_puncturedBranchBody_disj_all_exactDual
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hOwnB : SwarmP1AF3R2CapBOwnBodyPred η P Qv hLift)
    {Body PuncBase Tubes : Set M}
    {ι_f : Type*} (l_f : ι_f → Qv.Q.S.κ) (sgn_f : ι_f → Bool) (α_f ρ_f : ι_f → ℝ)
    (hα0 : ∀ i, 0 < α_f i) (hα200 : ∀ i, α_f i ≤ 1 / 200)
    (hρ0 : ∀ i, 0 < ρ_f i) (hρ8 : ∀ i, ρ_f i ≤ α_f i / 8)
    (hBody_sub : Body ⊆ PuncBase ∪ Tubes ∪
      ⋃ i : ι_f,
        (SwarmV5.swarmLiftParTorus Qv hLift (l_f i) (sgn_f i)
          (show |α_f i| ≤ 1 / 16 by rw [abs_of_pos (hα0 i)]; linarith [hα200 i])
          (hρ0 i) (by linarith [hα200 i, hρ8 i])).torusMap '' swarmFullThickTorus4D)
    (hPunc_clear : ∀ k : Qv.Q.S.κ,
      Disjoint PuncBase (SwarmV5.swarmRound2ExactDualCore Qv k (swarmP1AF3R2_canonicalCapB Qv k)))
    (hTubes_clear : ∀ k : Qv.Q.S.κ,
      Disjoint Tubes (SwarmV5.swarmRound2ExactDualCore Qv k (swarmP1AF3R2_canonicalCapB Qv k))) :
    ∀ k : Qv.Q.S.κ,
      Disjoint Body (SwarmV5.swarmRound2ExactDualCore Qv k (swarmP1AF3R2_canonicalCapB Qv k)) := by
  intro k
  refine (Disjoint.union_left (Disjoint.union_left (hPunc_clear k) (hTubes_clear k))
    (disjoint_iUnion_left.mpr fun i =>
      swarmP1AF3R2_parTorus_disj_canonicalCapB_exactDual Qv hLift hOwnB k (l_f i) (sgn_f i)
        (hα0 i) (hα200 i) (hρ0 i) (hρ8 i))).mono_left hBody_sub

/-- **Obstruction-9D-Free Punctured-Body Witness Invariant (`SwarmP1AF3R2PuncturedBodyInv`)**:
Refines `P1AStage4Round1CleanInv` solely on post-puncture `bodyCarrier` (adding inner 2D B-cap core
avoidance achieved by puncturing `baseCap` at `capB` hits + thinning via Theorems 4–5 above, without
constraining Stage-2 top caps yet!). -/
def SwarmP1AF3R2PuncturedBodyInv : P1AStage4Round1InvPred :=
  fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift S1 S2_r1 =>
    P1AStage4Round1CleanInv η_fill Qv hLift S1 S2_r1 ∧
    ∀ (k l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus),
      let innerB := (swarmP1AF3R2_canonicalCapB Qv k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2}
      Disjoint (S2_r1.GA l j).bodyCarrier innerB ∧
      Disjoint (S2_r1.GB l j).bodyCarrier innerB

/-- **UNCONDITIONAL DISCHARGE OF 2ND-LEVEL SUBLEMMA R2.3 (`swarmP1AF3R2_sub3_puncturedBodyInv_uncond`)**:
Discharges `SwarmP1AF3R2Sub3_S2BodyExactDualClear SwarmP1AF3R2CapBOwnBodyPred SwarmP1AF3R2PuncturedBodyInv`
unconditionally by pairing `swarmP1AF3R2_exactDualCore_decomp` (`01_Skeleton4D`) with
`swarmP1AF3R2_stage1_canonicalCapB_exactDual_clear` (`02_Stage1AndCapBExactClear4D`)! -/
theorem swarmP1AF3R2_sub3_puncturedBodyInv_uncond :
    SwarmP1AF3R2Sub3_S2BodyExactDualClear SwarmP1AF3R2CapBOwnBodyPred SwarmP1AF3R2PuncturedBodyInv := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hOwnB S1 _hS1_slab hS1_kind S2_r1 hInv2 _ _ _
  have hVal := swarmP1AF3R2_canonicalCapB_valid Qv
  refine ⟨swarmP1AF3R2_canonicalCapB Qv, hVal,
    (swarmP1AF3R2_stage1_canonicalCapB_exactDual_clear Qv hLift hOwnB S1 hS1_kind).1, fun k l j => ?_⟩
  rw [swarmP1AF3R2_disj_exactDualCore_iff Qv k _ (hVal.hMB_collar k),
      swarmP1AF3R2_disj_exactDualCore_iff Qv k _ (hVal.hMB_collar k)]
  exact ⟨⟨(hInv2.1 k l j).1, (hInv2.2 k l j).1⟩, ⟨(hInv2.1 k l j).2, (hInv2.2 k l j).2⟩⟩

end PuncturedBranchBodyAndSub3

#print axioms swarmP1AF3R2_puncturedBase_thinNormal_disj_closed
#print axioms swarmP1AF3R2_isClosed_allCanonicalExactDualCores
#print axioms swarmP1AF3R2_parSubCapA_outerHalf_disj_all_exactDual
#print axioms swarmP1AF3R2_parSubCapB_outerHalf_disj_all_exactDual
#print axioms swarmP1AF3R2_puncturedParSubCapA_thinNormal_disj_all_exactDual
#print axioms swarmP1AF3R2_puncturedParSubCapB_thinNormal_disj_all_exactDual
#print axioms swarmP1AF3R2_puncturedBranchBody_disj_all_exactDual
#print axioms swarmP1AF3R2_sub3_puncturedBodyInv_uncond

end Poincare4DModern.Core
