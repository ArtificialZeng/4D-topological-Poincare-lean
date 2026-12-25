import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusGeom2B_02_OutwardSplice4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Genuine 4D Geometric Producer — Module 03: Obstruction-6-Free Post-`y_min` Wide-Shell Tubing Engine
(`BKKPR15_16Stage4_SwarmTorusGeom2B_03_WideShellTubing4D`)

Resolves **Obstructions 6A, 6B, and 6C** (Module `01A`) via a post-`y_min` compact wide-shell
multi-puncture tubing engine directly targeting `SwarmOblig2BPushedCapBranchData.punctured`:
- `close3WideShellGuideBox` + `geom2B_exists_thinNormal_disj_closed` / `geom2B_exists_collar_disj_closed`
  / `geom2B_exists_thinNormal_pair_disj`
- `SwarmGeom2BTransversePunctureRoute`: replaces 4D-thickened `hHollowBox_disj_cap_far` /
  `hTorus_disj_cap` with 2D-core clearances permitting transverse self-intersections, cross-cap
  intersections, and external obstacle hits inside punctures (with guide arcs running along `{x = 0}`).
- `swarm_geom2B_wideShell_prepare_and_build` & `swarm_geom2B_wideShell_capBranch_avoiding_closed`:
  runs `exists_close3_glued_parTorus_family` FIRST to obtain `r_punc j, y_min j > 0`, then thins the
  cap framing below the positive compact separation from `wideShellEnv (y_min j)` and `Z_ext`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section WideShellCompactHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Compact post-`y_min` guide-box shell `{p ∈ close3GuideBox L R_cap ε_cap | y_min ≤ ‖p.1‖}`
matching the exact neck image bound in `Close3GluedNeckTorus.himage_subset`! -/
def close3WideShellGuideBox (L R_cap ε_cap y_min : ℝ) : Set Euc4 :=
  {p ∈ close3GuideBox L R_cap ε_cap | y_min ≤ ‖(euc4ToEuc2Prod p).1‖}

lemma isCompact_close3WideShellGuideBox (L R_cap ε_cap y_min : ℝ) :
    IsCompact (close3WideShellGuideBox L R_cap ε_cap y_min) :=
  (isCompact_close3GuideBox L R_cap ε_cap).inter_right
    (isClosed_le continuous_const ((continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).norm))

lemma close3WideShellGuideBox_subset_hollow {L R_cap ε_cap y_min : ℝ} (hy : 0 < y_min) :
    close3WideShellGuideBox L R_cap ε_cap y_min ⊆ close3HollowGuideBox L R_cap ε_cap :=
  fun _ hp => ⟨hp.1, norm_pos_iff.mp (lt_of_lt_of_le hy hp.2)⟩

private instance instCompactSpaceClosedD2_geom2B : CompactSpace ClosedD2 :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)

omit [SecondCountableTopology M] in
/-- **Core-to-Normal Compact Separation**: if a cap's 2D core over closed `K_u ⊆ ClosedD2` is
disjoint from a closed set `F ⊆ M`, then there is `ρ_disj ∈ (0, 1]` such that the `ρ_disj`-thinned
4D framing over `K_u` is disjoint from `F`! -/
theorem geom2B_exists_thinNormal_disj_closed
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {K_u : Set ClosedD2} (hKu : IsClosed K_u)
    {F : Set M} (hF : IsClosed F)
    (hCore : Disjoint (C.disc.core '' K_u) F) :
    ∃ ρ_disj : ℝ, 0 < ρ_disj ∧ ρ_disj ≤ 1 ∧
      Disjoint (C.disc.framing '' {p : StandardHandle | p.1 ∈ K_u ∧ ‖(p.2 : Euc 2)‖ ≤ ρ_disj}) F := by
  let S_pre : Set StandardHandle := {p : StandardHandle | p.1 ∈ K_u ∧ C.disc.framing p ∈ F}
  have hS_cl : IsClosed S_pre :=
    (hKu.preimage continuous_fst).inter (hF.preimage C.disc.framing.continuous)
  have hS_cpt : IsCompact S_pre := hS_cl.isCompact
  have hS_pos : ∀ p ∈ S_pre, 0 < ‖(p.2 : Euc 2)‖ := fun p hp => by
    by_contra hle; push Not at hle
    have hw0 : p.2 = ⟨0, mem_closedBall_self zero_le_one⟩ := by
      apply Subtype.ext; exact norm_le_zero_iff.mp hle
    have hcore_eq : C.disc.framing p = C.disc.core p.1 := by
      change C.disc.framing (p.1, p.2) = C.disc.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [hw0]
    exact Set.disjoint_left.mp hCore ⟨p.1, hp.1, rfl⟩ (hcore_eq ▸ hp.2)
  by_cases hne : S_pre.Nonempty
  · obtain ⟨p₀, hp₀, hmin⟩ := hS_cpt.exists_isMinOn hne
      ((continuous_subtype_val.comp continuous_snd).norm.continuousOn)
    let ρ₀ : ℝ := min 1 (‖(p₀.2 : Euc 2)‖ / 2)
    have hρ₀_pos : 0 < ρ₀ := lt_min zero_lt_one (by linarith [hS_pos p₀ hp₀])
    refine ⟨ρ₀, hρ₀_pos, min_le_left _ _, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hpK, hpρ⟩, rfl⟩ hpF
    have hle : ‖(p₀.2 : Euc 2)‖ ≤ ‖(p.2 : Euc 2)‖ := hmin ⟨hpK, hpF⟩
    have hlt : ρ₀ < ‖(p₀.2 : Euc 2)‖ := lt_of_le_of_lt (min_le_right _ _) (by linarith [hS_pos p₀ hp₀])
    linarith
  · refine ⟨1, zero_lt_one, le_rfl, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hpK, _⟩, rfl⟩ hpF
    exact hne ⟨p, hpK, hpF⟩

omit [SecondCountableTopology M] in
/-- **Boundary-to-Collar Compact Separation**: if `Set.range b.map` is disjoint from a closed set
`F ⊆ M`, then there is `r_bdy ∈ (0, 1)` such that the outer collar `C.disc.framing '' {r_bdy ≤ ‖p.1‖}`
is disjoint from `F`! -/
theorem geom2B_exists_collar_disj_closed
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {F : Set M} (hF : IsClosed F)
    (hBdy : Disjoint (Set.range b.map) F) :
    ∃ r_bdy : ℝ, 0 < r_bdy ∧ r_bdy < 1 ∧
      Disjoint (C.disc.framing '' {p : StandardHandle | r_bdy ≤ ‖(p.1 : Euc 2)‖}) F := by
  let S_pre : Set StandardHandle := {p : StandardHandle | C.disc.framing p ∈ F}
  have hS_cpt : IsCompact S_pre := (hF.preimage C.disc.framing.continuous).isCompact
  have hS_lt1 : ∀ p ∈ S_pre, ‖(p.1 : Euc 2)‖ < 1 := fun p hp => by
    by_contra hge; push Not at hge
    have h1 : ‖(p.1 : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) hge
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
    exact Set.disjoint_left.mp hBdy ⟨q, (C.disc.agrees_boundary q).symm⟩ hp
  by_cases hne : S_pre.Nonempty
  · obtain ⟨p₀, hp₀, hmax⟩ := hS_cpt.exists_isMaxOn hne
      ((continuous_subtype_val.comp continuous_fst).norm.continuousOn)
    let r_bdy : ℝ := max (1 / 2) ((‖(p₀.1 : Euc 2)‖ + 1) / 2)
    refine ⟨r_bdy, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) (by linarith [hS_lt1 p₀ hp₀]), ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨p, hpr, rfl⟩ hpF
    have hpr' : r_bdy ≤ ‖(p.1 : Euc 2)‖ := hpr
    have hle : ‖(p.1 : Euc 2)‖ ≤ ‖(p₀.1 : Euc 2)‖ := hmax hpF
    have hgt : ‖(p₀.1 : Euc 2)‖ < r_bdy :=
      lt_of_lt_of_le (by linarith [hS_lt1 p₀ hp₀]) (le_max_right _ _)
    linarith
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨p, _, rfl⟩ hpF
    exact hne ⟨p, hpF⟩

omit [SecondCountableTopology M] in
/-- **Pairwise-Cap Core-to-Normal Compact Separation**: if two caps have disjoint 2D cores over
closed subsets `K₁, K₂ ⊆ ClosedD2`, then there is `ρ₁₂ ∈ (0, 1]` such that their `ρ₁₂`-thinned 4D
framings over `K₁` and `K₂` are disjoint! -/
theorem geom2B_exists_thinNormal_pair_disj
    {K₁_obs K₂_obs : Set M} {b₁ : FramedDiskBoundary M K₁_obs} {b₂ : FramedDiskBoundary M K₂_obs}
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    {K₁ K₂ : Set ClosedD2} (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (hCore : Disjoint (C₁.disc.core '' K₁) (C₂.disc.core '' K₂)) :
    ∃ ρ₁₂ : ℝ, 0 < ρ₁₂ ∧ ρ₁₂ ≤ 1 ∧
      Disjoint
        (C₁.disc.framing '' {p : StandardHandle | p.1 ∈ K₁ ∧ ‖(p.2 : Euc 2)‖ ≤ ρ₁₂})
        (C₂.disc.framing '' {q : StandardHandle | q.1 ∈ K₂ ∧ ‖(q.2 : Euc 2)‖ ≤ ρ₁₂}) := by
  let S_pre : Set (StandardHandle × StandardHandle) :=
    {pq | pq.1.1 ∈ K₁ ∧ pq.2.1 ∈ K₂ ∧ C₁.disc.framing pq.1 = C₂.disc.framing pq.2}
  have hS_cl : IsClosed S_pre :=
    (hK₁.preimage (continuous_fst.comp continuous_fst)).inter
      ((hK₂.preimage (continuous_fst.comp continuous_snd)).inter
        (isClosed_eq (C₁.disc.framing.continuous.comp continuous_fst)
          (C₂.disc.framing.continuous.comp continuous_snd)))
  have hS_cpt : IsCompact S_pre := hS_cl.isCompact
  let f : StandardHandle × StandardHandle → ℝ :=
    fun pq => max ‖(pq.1.2 : Euc 2)‖ ‖(pq.2.2 : Euc 2)‖
  have hf_cont : Continuous f :=
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).norm).max
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).norm)
  have hf_pos : ∀ pq ∈ S_pre, 0 < f pq := fun pq hpq => by
    by_contra hle; push Not at hle
    have h1 : ‖(pq.1.2 : Euc 2)‖ ≤ 0 := (le_max_left _ _).trans hle
    have h2 : ‖(pq.2.2 : Euc 2)‖ ≤ 0 := (le_max_right _ _).trans hle
    have hw1 : pq.1.2 = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (norm_le_zero_iff.mp h1)
    have hw2 : pq.2.2 = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (norm_le_zero_iff.mp h2)
    have heq1 : C₁.disc.framing pq.1 = C₁.disc.core pq.1.1 := by
      change C₁.disc.framing (pq.1.1, pq.1.2) = C₁.disc.framing (pq.1.1, ⟨0, _⟩); rw [hw1]
    have heq2 : C₂.disc.framing pq.2 = C₂.disc.core pq.2.1 := by
      change C₂.disc.framing (pq.2.1, pq.2.2) = C₂.disc.framing (pq.2.1, ⟨0, _⟩); rw [hw2]
    exact Set.disjoint_left.mp hCore ⟨pq.1.1, hpq.1, rfl⟩
      ⟨pq.2.1, hpq.2.1, heq2.symm.trans (hpq.2.2.symm.trans heq1)⟩
  by_cases hne : S_pre.Nonempty
  · obtain ⟨pq₀, hpq₀, hmin⟩ := hS_cpt.exists_isMinOn hne hf_cont.continuousOn
    let ρ₀ : ℝ := min 1 (f pq₀ / 2)
    have hρ₀_pos : 0 < ρ₀ := lt_min zero_lt_one (by linarith [hf_pos pq₀ hpq₀])
    refine ⟨ρ₀, hρ₀_pos, min_le_left _ _, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hpK, hpρ⟩, rfl⟩ ⟨q, ⟨hqK, hqρ⟩, hEq⟩
    have hle : f pq₀ ≤ f (p, q) := hmin ⟨hpK, hqK, hEq.symm⟩
    have hfpq : f (p, q) ≤ ρ₀ := max_le hpρ hqρ
    have hlt : ρ₀ < f pq₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith [hf_pos pq₀ hpq₀])
    linarith
  · refine ⟨1, zero_lt_one, le_rfl, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hpK, _⟩, rfl⟩ ⟨q, ⟨hqK, _⟩, hEq⟩
    exact hne ⟨(p, q), hpK, hqK, hEq.symm⟩

omit [SecondCountableTopology M] in
private lemma geom2B_thinNormal_mem_collar {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {ρ' r₀ r_c : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1)
    (hr0 : 0 < r₀) (hr1 : r₀ < 1) {p : StandardHandle} (hge : r_c ≤ ‖(p.1 : Euc 2)‖) :
    (C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing p ∈
      C.disc.framing '' {q : StandardHandle | r_c ≤ ‖(q.1 : Euc 2)‖} := by
  let s : ℝ := thinNormalScale ρ' r₀ ‖(p.1 : Euc 2)‖
  have hs0 : 0 ≤ s := le_trans hρ'0.le (thinNormalScale_bounds hρ'1 _).1
  have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ'1 _).2
  exact ⟨(p.1, ⟨s • (p.2 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]⟩), hge, rfl⟩

omit [SecondCountableTopology M] in
private lemma geom2B_thinNormal_mem_collar_open {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {ρ' r₀ r_c : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1)
    (hr0 : 0 < r₀) (hr1 : r₀ < 1) {p : StandardHandle} (hge : r_c ≤ ‖(p.1 : Euc 2)‖)
    (hop : (p.1 : Euc 2) ∈ OpenD2) :
    (C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing p ∈
      C.disc.framing '' {q : StandardHandle | r_c ≤ ‖(q.1 : Euc 2)‖ ∧ (q.1 : Euc 2) ∈ OpenD2} := by
  let s : ℝ := thinNormalScale ρ' r₀ ‖(p.1 : Euc 2)‖
  have hs0 : 0 ≤ s := le_trans hρ'0.le (thinNormalScale_bounds hρ'1 _).1
  have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ'1 _).2
  exact ⟨(p.1, ⟨s • (p.2 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]⟩), ⟨hge, hop⟩, rfl⟩

omit [SecondCountableTopology M] in
private lemma geom2B_thinNormal_framing_eq_of_le {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {ρ' r₀ : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1)
    (hr0 : 0 < r₀) (hr1 : r₀ < 1) {p : StandardHandle} (hle : ‖(p.1 : Euc 2)‖ ≤ r₀) :
    (C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing p =
      C.disc.framing (p.1, ⟨ρ' • (p.2 : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ'0.le]
        exact (mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp p.2.2)).trans hρ'1⟩) := by
  let q : StandardHandle := (p.1, ⟨ρ' • (p.2 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ'0.le]
    exact (mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp p.2.2)).trans hρ'1⟩)
  rw [← (C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.extMap_eq p]
  change (C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.extMap (euc2ProdToEuc4 (p.1.1, p.2.1)) = _
  rw [r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0 hr1 hle]
  exact C.disc.extMap_eq q

end WideShellCompactHelpers

section WideShellPunctureEngine

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Obstruction-6-Free Transverse Wide-Shell Puncture Route (`SwarmGeom2BTransversePunctureRoute`)**:
Replaces `SwarmOblig2BPushedPunctureRoute`'s 4D-thickened `hHollowBox_disj_cap_far` and
`hTorus_disj_cap` with **2D-core** clearances (`hHollowBox_disj_core_far`, `hTorus_disj_core`).
Because the guide-box centerline `{x = 0}` is excluded from `close3HollowGuideBox`, a transverse
sheet of `C` itself (`C.disc.core u₂ = C.disc.core u_s`), a crossing cap `C₂`, or a Stage-1 body
passing along `{x = 0}` is **100% permitted**! -/
structure SwarmGeom2BTransversePunctureRoute
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (C : SmoothCap4D b) where
  l_t : Qv.Q.S.κ
  α : ℝ
  ρ_par : ℝ
  hα0 : 0 < α
  hα : α ≤ 1 / 200
  hρ0 : 0 < ρ_par
  hρ : ρ_par ≤ α / 8
  E : Euc4 → M
  U_E : Set Euc4
  hUE_open : IsOpen U_E
  hE_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E U_E
  hE_bij : ∀ p ∈ U_E, Function.Bijective (fderiv ℝ (chartAt Euc4 (E p) ∘ E) p)
  hE_inj : Set.InjOn E U_E
  L : ℝ
  R_cap : ℝ
  ε_cap : ℝ
  r_H : ℝ
  r_start_max : ℝ
  ρ_max_in : ℝ
  hL : 0 < L
  hRcap : 0 < R_cap
  hεcap : 0 < ε_cap
  hrH0 : 0 < r_H
  hrH_lt : r_H < 1 / 4
  hrs_max : 0 < r_start_max
  hρ_max_in : 0 < ρ_max_in
  hBox_sub : close3GuideBox L R_cap ε_cap ⊆ U_E
  u_s : Euc 2
  hu_s_rH : ‖u_s‖ + r_H / 2 < 1
  H_start : Euc4 → Euc4
  H_end : Euc4 → Euc4
  hHs_cd : ContDiffOn ℝ ∞ H_start (Metric.ball (0 : Euc4) r_H)
  hHs0 : H_start 0 = 0
  hHs_bij : Function.Bijective (fderiv ℝ H_start 0)
  hAs_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_start 0).comp (euc2ProdToEuc4CLM.comp
    ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))))
  hHs_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
    (euc4ToEuc2Prod (H_start (euc2ProdToEuc4 (u, 0)))).1 ≠ 0
  hHs_sub : ∀ z ∈ Metric.ball (0 : Euc4) r_H, H_start z ∈ U_E
  hHs_eq : ∀ u v : Euc 2, euc2ProdToEuc4 (u, v) ∈ Metric.ball (0 : Euc4) r_H →
    E (H_start (euc2ProdToEuc4 (u, v))) = C.disc.extMap (euc2ProdToEuc4 (u_s + u, v))
  hHe_cd : ContDiffOn ℝ ∞ H_end (Metric.ball (0 : Euc4) r_H)
  hHe0 : H_end 0 = 0
  hHe_bij : Function.Bijective (fderiv ℝ H_end 0)
  hAe_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_end 0).comp (euc2ProdToEuc4CLM.comp
    ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))))
  hHe_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
    (euc4ToEuc2Prod (H_end (euc2ProdToEuc4 (u, 0)))).1 ≠ 0
  hHe_sub : ∀ z ∈ Metric.ball (0 : Euc4) r_H,
    euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) + H_end z ∈ U_E
  hHe_eq : ∀ u v : Euc 2, euc2ProdToEuc4 (u, v) ∈ Metric.ball (0 : Euc4) r_H →
    E (euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) + H_end (euc2ProdToEuc4 (u, v))) =
      (swarmLiftParTorus Qv hLift l_t false
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap
        (torusChordMap (euc2ProdToEuc4 (u, tgReflX2D false v)))
  hBox_disj_far : Disjoint (E '' close3GuideBox L R_cap ε_cap)
    ((swarmLiftParTorus Qv hLift l_t false
      (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
        (swarmFullThickTorus4D \ close3ChordBall (r_H / 2)))
  /-- **Obstruction-6A Repair**: 2D-core far clearance against the hollow box, permitting transverse
  self-intersections `C.disc.core u₂ = C.disc.core u_s = E 0` along the centerline `{x = 0}`! -/
  hHollowBox_disj_core_far : Disjoint
    (C.disc.core '' {u : ClosedD2 | r_H / 2 ≤ ‖(u : Euc 2) - u_s‖})
    (E '' close3HollowGuideBox L R_cap ε_cap)
  /-- **2D-Core Target-Torus Clearance**: only the 2D core needs to avoid the fresh parallel torus
  (the boundary `Set.range b.map` is handled via `hEnv_lower` + `geom2B_exists_collar_disj_closed`). -/
  hTorus_disj_core : Disjoint
    (Set.range C.disc.core)
    ((swarmLiftParTorus Qv hLift l_t false
      (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
        swarmFullThickTorus4D)

namespace SwarmGeom2BTransversePunctureRoute

def hollowEnv
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {C : SmoothCap4D b} (R : SwarmGeom2BTransversePunctureRoute Qv hLift C) : Set M :=
  R.E '' close3HollowGuideBox R.L R.R_cap R.ε_cap ∪
    (swarmLiftParTorus Qv hLift R.l_t false
      (show |R.α| ≤ 1 / 16 by rw [abs_of_pos R.hα0]; linarith [R.hα]) R.hρ0
      (by linarith [R.hα, R.hρ])).torusMap '' swarmFullThickTorus4D

def wideShellEnv
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {C : SmoothCap4D b} (R : SwarmGeom2BTransversePunctureRoute Qv hLift C) (y_min : ℝ) : Set M :=
  R.E '' close3WideShellGuideBox R.L R.R_cap R.ε_cap y_min ∪
    (swarmLiftParTorus Qv hLift R.l_t false
      (show |R.α| ≤ 1 / 16 by rw [abs_of_pos R.hα0]; linarith [R.hα]) R.hρ0
      (by linarith [R.hα, R.hρ])).torusMap '' swarmFullThickTorus4D

lemma wideShellEnv_subset_hollowEnv
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {C : SmoothCap4D b} (R : SwarmGeom2BTransversePunctureRoute Qv hLift C) {y_min : ℝ} (hy : 0 < y_min) :
    R.wideShellEnv y_min ⊆ R.hollowEnv :=
  union_subset_union_left _ (Set.image_mono (close3WideShellGuideBox_subset_hollow hy))

lemma isCompact_swarmFullThickTorus4D : IsCompact swarmFullThickTorus4D := by
  have hprod : IsCompact ((Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.sphere (0 : Euc 2) 1) ×ˢ
      Metric.closedBall (0 : Euc 2) 1) :=
    ((isCompact_sphere (0 : Euc 2) 1).prod (isCompact_sphere (0 : Euc 2) 1)).prod
      (isCompact_closedBall (0 : Euc 2) 1)
  have hcont : Continuous (fun q : (Euc 2 × Euc 2) × Euc 2 => torusThickMap q.1.1 q.1.2 q.2) := by
    unfold torusThickMap
    refine contDiff_euc2ProdToEuc4.continuous.comp (Continuous.prodMk ?_ ?_)
    · exact (continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd))).smul
        (continuous_fst.comp continuous_fst)
    · exact (continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd))).smul
        (continuous_snd.comp continuous_fst)
  have hEq : swarmFullThickTorus4D =
      (fun q : (Euc 2 × Euc 2) × Euc 2 => torusThickMap q.1.1 q.1.2 q.2) ''
        ((Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.sphere (0 : Euc 2) 1) ×ˢ Metric.closedBall (0 : Euc 2) 1) := by
    ext z; simp only [swarmFullThickTorus4D, mem_image, mem_prod, mem_ofPred_eq,
      mem_sphere_zero_iff_norm, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨θ, φ, v, hθ, hφ, hv, rfl⟩; exact ⟨((θ, φ), v), ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩
    · rintro ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ⟩, hv⟩, rfl⟩; exact ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
  rw [hEq]; exact hprod.image hcont

lemma isCompact_wideShellEnv
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {C : SmoothCap4D b} (R : SwarmGeom2BTransversePunctureRoute Qv hLift C) (y_min : ℝ) :
    IsCompact (R.wideShellEnv y_min) := by
  have h1 : IsCompact (R.E '' close3WideShellGuideBox R.L R.R_cap R.ε_cap y_min) :=
    (isCompact_close3WideShellGuideBox R.L R.R_cap R.ε_cap y_min).image_of_continuousOn
      (R.hE_cd.continuousOn.mono (by exact fun _ hp => R.hBox_sub hp.1))
  let T := swarmLiftParTorus Qv hLift R.l_t false
    (show |R.α| ≤ 1 / 16 by rw [abs_of_pos R.hα0]; linarith [R.hα]) R.hρ0
    (by linarith [R.hα, R.hρ])
  have h2 : IsCompact (T.torusMap '' swarmFullThickTorus4D) :=
    isCompact_swarmFullThickTorus4D.image_of_continuousOn (T.htor_cd.continuousOn.mono T.htor_dom_full)
  exact h1.union h2

lemma parTorus_image_eq_false
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {C : SmoothCap4D b} (R : SwarmGeom2BTransversePunctureRoute Qv hLift C) (sgn : Bool) :
    let hα16 : |R.α| ≤ 1 / 16 := by rw [abs_of_pos R.hα0]; linarith [R.hα]
    let hρ32 : R.ρ_par ≤ 1 / 32 := by linarith [R.hα, R.hρ]
    (swarmLiftParTorus Qv hLift R.l_t sgn hα16 R.hρ0 hρ32).torusMap '' swarmFullThickTorus4D =
    (swarmLiftParTorus Qv hLift R.l_t false hα16 R.hρ0 hρ32).torusMap '' swarmFullThickTorus4D := by
  intro hα16 hρ32
  have hEq : swarmParTorusMap sgn R.α R.ρ_par '' swarmFullThickTorus4D =
      swarmParTorusMap false R.α R.ρ_par '' swarmFullThickTorus4D := by
    have h0 := swarmParTorusMap_far_image_eq sgn R.α R.ρ_par 0
    have hempty : close3ChordBall (0 : ℝ) = ∅ := by
      ext z; simp only [close3ChordBall, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _; exact norm_nonneg _
    simpa [hempty] using h0
  change ((Qv.Q.cornerChart R.l_t).chart.scaledEmbed ∘ swarmParTorusMap sgn R.α R.ρ_par) '' swarmFullThickTorus4D =
    ((Qv.Q.cornerChart R.l_t).chart.scaledEmbed ∘ swarmParTorusMap false R.α R.ρ_par) '' swarmFullThickTorus4D
  rw [Set.image_comp, Set.image_comp, hEq]

end SwarmGeom2BTransversePunctureRoute

set_option maxHeartbeats 800000 in
/-- **Core Wide-Shell Single-Cap Builder (`swarm_geom2B_wideShell_prepare_and_build`)**:
Given ANY cap `C : SmoothCap4D b` (POSSIBLY WITH SELF-INTERSECTIONS `C.disc.doublePoints ≠ ∅`,
OWN-STAGE-1 HITS, AND EXTERNAL OBSTACLE HITS INSIDE THE PUNCTURES!), produces `r_punc j, y_min j,
ρ_self_max > 0` and `r_self_min ∈ (0, 1)` such that for EVERY `0 < ρ' ≤ ρ_self_max` and EVERY
`r_self_min ≤ r₀ < 1`, the thinned punctured cap `C' := C.thinNormal ρ' r₀` glues cleanly to the
wide-shell necks `(G j)` into a literal `.punctured` `SwarmOblig2BPushedCapBranchData b S_lower`
whose body envelope is:
  `C'.disc.framing '' {p | ∀ j, r_punc j ≤ ‖p.1 - (R j).u_s‖} ∪ ⋃ j, (G j).torusMap '' modelPuncturedTorus4D`
  `⊆ C'.disc.framing '' {p | ∀ j, r_punc j ≤ ‖p.1 - (R j).u_s‖} ∪ ⋃ j, (R j).wideShellEnv (y_min j)`! -/
theorem swarm_geom2B_wideShell_prepare_and_build
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {S_lower : Set M} (hS_cl : IsClosed S_lower) (hb_sub : Set.range b.map ⊆ S_lower)
    (C : SmoothCap4D b) {g : ℕ} (hg : 1 ≤ g)
    (R : Fin g → SwarmGeom2BTransversePunctureRoute Qv hLift C)
    (hu_gap_max : Pairwise fun j₁ j₂ => (R j₁).r_start_max + (R j₂).r_start_max < ‖(R j₁).u_s - (R j₂).u_s‖)
    (hCore_inj_off : Set.InjOn C.disc.core {u : ClosedD2 | ∀ j : Fin g, (u : Euc 2) ≠ (R j).u_s})
    (hEnv_pw : Pairwise fun j₁ j₂ : Fin g => Disjoint (R j₁).hollowEnv (R j₂).hollowEnv)
    (hEnv_K : ∀ j, Disjoint (R j).hollowEnv (stage3WhitneyObstacle P Qv.Q.S.F'))
    {r_col : ℝ} (hrcol0 : 0 < r_col) (hrcol1 : r_col < 1)
    (hC_collar_lower : Disjoint
      (C.disc.framing '' {p : StandardHandle | r_col ≤ ‖(p.1 : Euc 2)‖ ∧ (p.1 : Euc 2) ∈ OpenD2}) S_lower)
    (hC_core_punc_lower : Disjoint
      (C.disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, (u : Euc 2) ≠ (R j).u_s}) S_lower)
    (hEnv_lower : ∀ j, Disjoint (R j).hollowEnv S_lower)
    (CA : ∀ (j : Fin g) (sgn : Bool),
      SmoothCap4D ((preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
        (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc sgn
        (offset := 8 * (R j).α)
        (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
        (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])))
    (CB : ∀ (j : Fin g) (sgn : Bool),
      SmoothCap4D ((preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
        (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc sgn
        (offset := -(8 * (R j).α))
        (by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
        (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])))
    (hCA_fin : ∀ j sgn, (CA j sgn).disc.doublePoints.Finite)
    (hCB_fin : ∀ j sgn, (CB j sgn).disc.doublePoints.Finite)
    (hCA_disj_env : ∀ j sgn, Disjoint (swarmTwoRoundOpenCap (CA j sgn)) (Set.range C.disc.framing ∪ ⋃ l, (R l).hollowEnv))
    (hCB_disj_env : ∀ j sgn, Disjoint (swarmTwoRoundOpenCap (CB j sgn)) (Set.range C.disc.framing ∪ ⋃ l, (R l).hollowEnv))
    (hCA_sm : ∀ j sgn, HasControlDiameter r (swarmTwoRoundTopCapRadius η_branch) (Set.range (CA j sgn).disc.framing))
    (hCB_sm : ∀ j sgn, HasControlDiameter r (swarmTwoRoundTopCapRadius η_branch) (Set.range (CB j sgn).disc.framing))
    (hC_small : HasControlDiameter r (swarmTwoRoundBranchSubRadius η_branch) (Set.range C.disc.framing))
    (hEnv_small : ∀ j, HasControlDiameter r (swarmTwoRoundTopCapRadius η_branch) (R j).hollowEnv) :
    ∃ (sgn : Fin g → Bool) (r_punc y_min : Fin g → ℝ) (ρ_self_max r_self_min : ℝ),
      (∀ j, 0 < r_punc j ∧ r_punc j ≤ (R j).r_start_max ∧ r_punc j < (R j).r_H / 4 ∧ 0 < y_min j) ∧
      0 < ρ_self_max ∧ ρ_self_max ≤ 1 ∧ 0 < r_self_min ∧ r_self_min < 1 ∧
      r_col ≤ r_self_min ∧
      (∀ (ρ' r₀ : ℝ) (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (_hρ'_le : ρ' ≤ ρ_self_max)
        (hr0_pos : 0 < r₀) (_hr0_ge : r_self_min ≤ r₀) (hr0_lt1 : r₀ < 1),
        let C' := C.thinNormal hρ'0 hρ'1 hr0_pos hr0_lt1
        ∃ B : SwarmOblig2BPushedCapBranchData b S_lower,
          B.bodyEnv ⊆
            C'.disc.framing '' {p : StandardHandle | ∀ j, r_punc j ≤ ‖(p.1 : Euc 2) - (R j).u_s‖} ∪
            ⋃ j, (R j).wideShellEnv (y_min j) ∧
          B.openCapsEnv = (⋃ j, swarmTwoRoundOpenCap (CA j (sgn j))) ∪ (⋃ j, swarmTwoRoundOpenCap (CB j (sgn j))) ∧
          HasControlDiameter r η_branch (B.bodyEnv ∪ B.openCapsEnv)) := by
  classical
  have hFam (j : Fin g) :=
    exists_close3_glued_parTorus_family Qv hLift (R j).l_t (R j).hα0 (R j).hα (R j).hρ0 (R j).hρ
      (R j).hUE_open (R j).hE_cd (R j).hE_bij (R j).hE_inj
      (R j).hL (R j).hRcap (R j).hεcap (R j).hrH0 (R j).hrH_lt (R j).hrs_max (R j).hρ_max_in
      (R j).hBox_sub (R j).hHs_cd (R j).hHs0 (R j).hHs_bij (R j).hAs_bij (R j).hHs_axis
      (R j).hHs_sub (R j).hHs_eq (R j).hHe_cd (R j).hHe0 (R j).hHe_bij (R j).hAe_bij
      (R j).hHe_axis (R j).hHe_sub (R j).hHe_eq (R j).hBox_disj_far
  choose sgn r_punc ρ_nmax y_min hrp0 hrp_max hrp_rH hρn0 hρn_in hρn_le1 hρn_rH hymin hGlue using hFam
  -- 1. Punctured core injectivity threshold `(r_inj, ρ_inj)`
  let K_base : Set ClosedD2 := {u : ClosedD2 | ∀ j : Fin g, r_punc j ≤ ‖(u : Euc 2) - (R j).u_s‖}
  have hKbase_cl : IsClosed K_base := by
    have hEq : K_base = ⋂ j : Fin g, {u : ClosedD2 | r_punc j ≤ ‖(u : Euc 2) - (R j).u_s‖} := by
      ext u; simp [K_base]
    rw [hEq]
    exact isClosed_iInter fun j => isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)
  have hKbase_inj : Set.InjOn C.disc.core K_base :=
    hCore_inj_off.mono (by
      intro u hu j heq
      have hle : r_punc j ≤ ‖(u : Euc 2) - (R j).u_s‖ := hu j
      rw [heq, sub_self, norm_zero] at hle; linarith [hrp0 j])
  obtain ⟨r_inj, ρ_inj, hrinj0, hrinj1, hρinj0, hρinj1, hThinInj⟩ :=
    C.exists_thinNormal_injOn_punctured hKbase_cl hKbase_inj
  -- 2. Outer collar threshold `r_bdy j` avoiding compact `wideShellEnv (y_min j)` (via `Set.range b.map ⊆ S_lower`!)
  have hColEach (j : Fin g) : ∃ r_b : ℝ, 0 < r_b ∧ r_b < 1 ∧
      Disjoint (C.disc.framing '' {p : StandardHandle | r_b ≤ ‖(p.1 : Euc 2)‖})
        ((R j).wideShellEnv (y_min j)) :=
    geom2B_exists_collar_disj_closed C ((R j).isCompact_wideShellEnv (y_min j)).isClosed
      ((hEnv_lower j).symm.mono hb_sub ((R j).wideShellEnv_subset_hollowEnv (hymin j)))
  choose r_bdy hrb0 hrb1 hrb_disj using hColEach
  -- 3. Normal width threshold `ρ_shell j` making `{r_H / 2 ≤ ‖u - u_s j‖}` avoid compact post-`y_min` shell!
  have hShellEach (j : Fin g) : ∃ ρ_sh : ℝ, 0 < ρ_sh ∧ ρ_sh ≤ 1 ∧
      Disjoint
        (C.disc.framing '' {p : StandardHandle | (R j).r_H / 2 ≤ ‖(p.1 : Euc 2) - (R j).u_s‖ ∧ ‖(p.2 : Euc 2)‖ ≤ ρ_sh})
        ((R j).E '' close3WideShellGuideBox (R j).L (R j).R_cap (R j).ε_cap (y_min j)) := by
    have hKu : IsClosed {u : ClosedD2 | (R j).r_H / 2 ≤ ‖(u : Euc 2) - (R j).u_s‖} :=
      isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)
    have hF : IsClosed ((R j).E '' close3WideShellGuideBox (R j).L (R j).R_cap (R j).ε_cap (y_min j)) :=
      ((isCompact_close3WideShellGuideBox _ _ _ _).image_of_continuousOn
        ((R j).hE_cd.continuousOn.mono fun _ hp => (R j).hBox_sub hp.1)).isClosed
    exact geom2B_exists_thinNormal_disj_closed C hKu hF
      ((R j).hHollowBox_disj_core_far.mono_right (Set.image_mono (close3WideShellGuideBox_subset_hollow (hymin j))))
  choose ρ_sh hρsh0 hρsh1 hρsh_disj using hShellEach
  -- 4. Normal width threshold `ρ_tor j` making `C` on `{‖p.1‖ ≤ r₀}` avoid target parallel torus!
  have hTorEach (j : Fin g) : ∃ ρ_t : ℝ, 0 < ρ_t ∧ ρ_t ≤ 1 ∧
      Disjoint
        (C.disc.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ρ_t})
        ((swarmLiftParTorus Qv hLift (R j).l_t false
          (show |(R j).α| ≤ 1 / 16 by rw [abs_of_pos (R j).hα0]; linarith [(R j).hα]) (R j).hρ0
          (by linarith [(R j).hα, (R j).hρ])).torusMap '' swarmFullThickTorus4D) := by
    let T := swarmLiftParTorus Qv hLift (R j).l_t false
      (show |(R j).α| ≤ 1 / 16 by rw [abs_of_pos (R j).hα0]; linarith [(R j).hα]) (R j).hρ0
      (by linarith [(R j).hα, (R j).hρ])
    have hT_cl : IsClosed (T.torusMap '' swarmFullThickTorus4D) :=
      (SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.image_of_continuousOn
        (T.htor_cd.continuousOn.mono T.htor_dom_full)).isClosed
    obtain ⟨ρ_t, hρt0, hρt1, hdisj⟩ := geom2B_exists_thinNormal_disj_closed C isClosed_univ hT_cl
      (by simpa [Set.image_univ] using (R j).hTorus_disj_core)
    exact ⟨ρ_t, hρt0, hρt1, hdisj.mono_left (Set.image_mono (by intro p hp; exact ⟨trivial, hp⟩))⟩
  choose ρ_tor hρtor0 hρtor1 hρtor_disj using hTorEach
  -- 5. Normal width threshold `ρ_low` making `{‖p.1‖ ≤ r_col ∧ p.1 ∈ K_base}` avoid `S_lower`!
  let K_inLow : Set ClosedD2 := {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_col ∧ u ∈ K_base}
  have hKinLow_cl : IsClosed K_inLow :=
    (isClosed_le continuous_subtype_val.norm continuous_const).inter hKbase_cl
  have hKinLow_core : Disjoint (C.disc.core '' K_inLow) S_lower :=
    hC_core_punc_lower.mono_left (Set.image_mono (by
      intro u hu
      refine ⟨mem_ball_zero_iff.mpr (lt_of_le_of_lt hu.1 hrcol1), fun j heq => ?_⟩
      have hle : r_punc j ≤ ‖(u : Euc 2) - (R j).u_s‖ := hu.2 j
      rw [heq, sub_self, norm_zero] at hle; linarith [hrp0 j]))
  obtain ⟨ρ_low, hρlow0, hρlow1, hρlow_disj⟩ :=
    geom2B_exists_thinNormal_disj_closed C hKinLow_cl hS_cl hKinLow_core
  -- 6. Combine finite thresholds into `(ρ_self_max, r_self_min)`!
  have hFin_ne : (Finset.univ : Finset (Fin g)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  let m_rad : ℝ := Finset.univ.sup' hFin_ne fun j => ‖(R j).u_s‖ + (R j).r_H / 2
  have hm_lt1 : m_rad < 1 := (Finset.sup'_lt_iff hFin_ne).mpr fun j _ => (R j).hu_s_rH
  let m_bdy : ℝ := Finset.univ.sup' hFin_ne r_bdy
  have hmb_lt1 : m_bdy < 1 := (Finset.sup'_lt_iff hFin_ne).mpr fun j _ => hrb1 j
  let r_self_min : ℝ := max (max r_col r_inj) (max m_bdy ((m_rad + 1) / 2))
  have hrmin0 : 0 < r_self_min := lt_of_lt_of_le hrcol0 ((le_max_left _ _).trans (le_max_left _ _))
  have hrmin1 : r_self_min < 1 := max_lt (max_lt hrcol1 hrinj1) (max_lt hmb_lt1 (by linarith))
  have hrcol_le : r_col ≤ r_self_min := (le_max_left _ _).trans (le_max_left _ _)
  let ρ_n_inf : ℝ := Finset.univ.inf' hFin_ne ρ_nmax
  let ρ_sh_inf : ℝ := Finset.univ.inf' hFin_ne ρ_sh
  let ρ_tor_inf : ℝ := Finset.univ.inf' hFin_ne ρ_tor
  let ρ_self_max : ℝ := min (min ρ_inj ρ_low) (min ρ_n_inf (min ρ_sh_inf ρ_tor_inf))
  have hρmax0 : 0 < ρ_self_max := lt_min (lt_min hρinj0 hρlow0)
    (lt_min ((Finset.lt_inf'_iff hFin_ne).mpr fun j _ => hρn0 j)
      (lt_min ((Finset.lt_inf'_iff hFin_ne).mpr fun j _ => hρsh0 j)
        ((Finset.lt_inf'_iff hFin_ne).mpr fun j _ => hρtor0 j)))
  have hρmax1 : ρ_self_max ≤ 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans hρinj1
  refine ⟨sgn, r_punc, y_min, ρ_self_max, r_self_min,
    fun j => ⟨hrp0 j, hrp_max j, hrp_rH j, hymin j⟩, hρmax0, hρmax1, hrmin0, hrmin1, hrcol_le, ?_⟩
  intro ρ' r₀ hρ'0 hρ'1 hρ'_le hr0_pos hr0_ge hr0_lt1
  have hr_inj_le : r_inj ≤ r₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hr0_ge
  have hr_col_le_r0 : r_col ≤ r₀ := hrcol_le.trans hr0_ge
  have hr_bdy_le : ∀ j, r_bdy j ≤ r₀ := fun j =>
    ((Finset.le_sup' (f := r_bdy) (Finset.mem_univ j)).trans (le_max_left _ _)).trans
      ((le_max_right _ _).trans hr0_ge)
  have hu_rH_lt_r0 : ∀ j, ‖(R j).u_s‖ + (R j).r_H / 2 < r₀ := fun j => by
    have hle : ‖(R j).u_s‖ + (R j).r_H / 2 ≤ m_rad :=
      Finset.le_sup' (f := fun j => ‖(R j).u_s‖ + (R j).r_H / 2) (Finset.mem_univ j)
    exact lt_of_lt_of_le (by linarith) (((le_max_right _ _).trans (le_max_right _ _)).trans hr0_ge)
  have hu_65_lt_r0 : ∀ j, ‖(R j).u_s‖ + (65 / 64 : ℝ) * r_punc j < r₀ := fun j => by
    linarith [hrp0 j, hrp_rH j, hu_rH_lt_r0 j, (R j).hrH0]
  have hu_in : ∀ j, ‖(R j).u_s‖ + r_punc j < 1 := fun j => by linarith [hu_65_lt_r0 j, hrp0 j]
  have hu_gap : Pairwise fun j₁ j₂ => r_punc j₁ + r_punc j₂ < ‖(R j₁).u_s - (R j₂).u_s‖ :=
    fun j₁ j₂ hne => by linarith [hu_gap_max hne, hrp_max j₁, hrp_max j₂]
  have hρ'_le_inj : ρ' ≤ ρ_inj := hρ'_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ'_le_low : ρ' ≤ ρ_low := hρ'_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρ'_le_nmax : ∀ j, ρ' ≤ ρ_nmax j := fun j =>
    hρ'_le.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (Finset.inf'_le _ (Finset.mem_univ j)))
  have hρ'_le_sh : ∀ j, ρ' ≤ ρ_sh j := fun j =>
    hρ'_le.trans (((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans
      (Finset.inf'_le _ (Finset.mem_univ j)))
  have hρ'_le_tor : ∀ j, ρ' ≤ ρ_tor j := fun j =>
    hρ'_le.trans (((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans
      (Finset.inf'_le _ (Finset.mem_univ j)))
  let C' : SmoothCap4D b := C.thinNormal hρ'0 hρ'1 hr0_pos hr0_lt1
  let G (j : Fin g) := Classical.choice (hGlue j ρ' hρ'0 (hρ'_le_nmax j))
  have hG_sub_ws (j : Fin g) : (G j).torusMap '' modelPuncturedTorus4D ⊆ (R j).wideShellEnv (y_min j) := by
    refine (G j).himage_subset.trans (union_subset subset_union_left ?_)
    refine ((Set.image_mono sdiff_subset).trans ?_).trans subset_union_right
    rw [(R j).parTorus_image_eq_false (sgn j)]
  have hG_sub_hol (j : Fin g) : (G j).torusMap '' modelPuncturedTorus4D ⊆ (R j).hollowEnv :=
    (hG_sub_ws j).trans ((R j).wideShellEnv_subset_hollowEnv (hymin j))
  have hC'_sub : Set.range C'.disc.framing ⊆ Set.range C.disc.framing :=
    C.thinNormal_range_subset hρ'0 hρ'1 hr0_pos hr0_lt1
  have hseam_glue' : ∀ (j : Fin g) (p : attachingRegion),
      C'.disc.extMap (handleToEuc4 (⟨(R j).u_s + r_punc j • (p.1.1 : Euc 2), by
        rw [mem_closedBall_zero_iff]
        calc ‖(R j).u_s + r_punc j • (p.1.1 : Euc 2)‖
            ≤ ‖(R j).u_s‖ + ‖r_punc j • (p.1.1 : Euc 2)‖ := norm_add_le _ _
          _ = ‖(R j).u_s‖ + r_punc j := by rw [norm_smul, Real.norm_of_nonneg (hrp0 j).le,
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := (hu_in j).le⟩, p.1.2)) =
      (G j).torusMap (torusThickMap
        ((G j).seamParam ⟨p.1.1.1, p.2⟩).1.1.1 ((G j).seamParam ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1) := by
    intro j p
    have hnorm_le : ‖(R j).u_s + r_punc j • (p.1.1 : Euc 2)‖ ≤ r₀ := by
      have h1 : ‖(R j).u_s + r_punc j • (p.1.1 : Euc 2)‖ ≤ ‖(R j).u_s‖ + r_punc j := by
        calc ‖(R j).u_s + r_punc j • (p.1.1 : Euc 2)‖
            ≤ ‖(R j).u_s‖ + ‖r_punc j • (p.1.1 : Euc 2)‖ := norm_add_le _ _
          _ = ‖(R j).u_s‖ + r_punc j := by rw [norm_smul, Real.norm_of_nonneg (hrp0 j).le,
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
      linarith [hu_65_lt_r0 j, hrp0 j]
    change C'.disc.extMap (euc2ProdToEuc4 ((R j).u_s + r_punc j • (p.1.1 : Euc 2), p.1.2.1)) = _
    rw [r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hnorm_le]
    exact (G j).hseam_glue p
  -- Exact post-`y_min` wide-shell seam intersection (ZERO Obstruction 6A!)
  have hbase_inter : ∀ j : Fin g,
      (C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, r_punc l ≤ ‖(p.1 : Euc 2) - (R l).u_s‖})) ∩
        ((G j).torusMap '' modelPuncturedTorus4D) =
      C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - (R j).u_s‖ = r_punc j}) := by
    intro j; ext y; constructor
    · rintro ⟨⟨_, ⟨p, hp_all, rfl⟩, rfl⟩, ⟨z, hz_dom, hz_eq⟩⟩
      rcases (G j).himage_cases z hz_dom with ⟨hz_cd, hq_lo, hq_hi, pE, hpE_box, hpE_ymin, hz_E⟩ | ⟨w, hw_diff, _, hz_par⟩
      · rcases eq_or_lt_of_le hq_lo with hq_eq | hq_gt
        · obtain ⟨u, v, hu1, hv1, hz_st⟩ := (G j).hbdry_eq_start z hz_dom hz_cd hq_eq.symm
          have hu_le_r0 : ‖(R j).u_s + r_punc j • u‖ ≤ r₀ := by
            have h1 : ‖(R j).u_s + r_punc j • u‖ ≤ ‖(R j).u_s‖ + r_punc j := by
              calc ‖(R j).u_s + r_punc j • u‖ ≤ ‖(R j).u_s‖ + ‖r_punc j • u‖ := norm_add_le _ _
                _ = ‖(R j).u_s‖ + r_punc j := by rw [norm_smul, Real.norm_of_nonneg (hrp0 j).le, hu1, mul_one]
            linarith [hu_65_lt_r0 j, hrp0 j]
          let qH : StandardHandle :=
            (⟨(R j).u_s + r_punc j • u, mem_closedBall_zero_iff.mpr (hu_le_r0.trans hr0_lt1.le)⟩,
             ⟨v, mem_closedBall_zero_iff.mpr hv1⟩)
          refine ⟨handleToEuc4 qH, ⟨qH, ?_, rfl⟩, ?_⟩
          · change ‖(R j).u_s + r_punc j • u - (R j).u_s‖ = r_punc j
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hrp0 j).le, hu1, mul_one]
          · change C'.disc.extMap (euc2ProdToEuc4 ((R j).u_s + r_punc j • u, v)) = _
            rw [r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hu_le_r0, ← hz_st, hz_eq]
        · exfalso
          by_cases hnear : ‖(p.1 : Euc 2) - (R j).u_s‖ ≤ (R j).r_H / 2
          · have hp_le_r0 : ‖(p.1 : Euc 2)‖ ≤ r₀ := by
              have htri := norm_add_le (R j).u_s ((p.1 : Euc 2) - (R j).u_s)
              rw [add_sub_cancel] at htri; linarith [hu_rH_lt_r0 j]
            have hp_ext : C'.disc.extMap (handleToEuc4 p) =
                C.disc.extMap (euc2ProdToEuc4 ((R j).u_s + ((p.1 : Euc 2) - (R j).u_s), ρ' • (p.2 : Euc 2))) := by
              rw [add_sub_cancel]; exact r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hp_le_r0
            have hws : ‖ρ' • (p.2 : Euc 2)‖ ≤ ρ' := by
              rw [norm_smul, Real.norm_of_nonneg hρ'0.le]
              exact mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp p.2.2)
            exact (G j).hneck_disj_start_near z hz_dom hz_cd hq_gt hq_hi
              ((p.1 : Euc 2) - (R j).u_s) (ρ' • (p.2 : Euc 2)) (hp_all j) hnear hws (hz_eq.trans hp_ext)
          · push Not at hnear
            by_cases hcol : r₀ ≤ ‖(p.1 : Euc 2)‖
            · exact Set.disjoint_left.mp (hrb_disj j)
                (C'.disc.extMap_eq p ▸ geom2B_thinNormal_mem_collar C hρ'0 hρ'1 hr0_pos hr0_lt1 ((hr_bdy_le j).trans hcol))
                (Or.inl ⟨pE, ⟨hpE_box, hpE_ymin⟩, hz_E.symm.trans hz_eq⟩)
            · push Not at hcol
              have hws_le : ‖ρ' • (p.2 : Euc 2)‖ ≤ ρ_sh j := by
                rw [norm_smul, Real.norm_of_nonneg hρ'0.le]
                exact (mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp p.2.2)).trans (hρ'_le_sh j)
              have hp_eq := (C'.disc.extMap_eq p).trans
                (geom2B_thinNormal_framing_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hcol.le)
              exact Set.disjoint_left.mp (hρsh_disj j)
                ⟨(p.1, ⟨ρ' • (p.2 : Euc 2), by rw [mem_closedBall_zero_iff]; exact hws_le.trans (hρsh1 j)⟩),
                  ⟨hnear.le, hws_le⟩, hp_eq.symm⟩
                ⟨pE, ⟨hpE_box, hpE_ymin⟩, hz_E.symm.trans hz_eq⟩
      · exfalso
        have hz_in_T : (G j).torusMap z ∈
            (swarmLiftParTorus Qv hLift (R j).l_t false
              (show |(R j).α| ≤ 1 / 16 by rw [abs_of_pos (R j).hα0]; linarith [(R j).hα]) (R j).hρ0
              (by linarith [(R j).hα, (R j).hρ])).torusMap '' swarmFullThickTorus4D := by
          rw [← (R j).parTorus_image_eq_false (sgn j), hz_par]; exact ⟨w, hw_diff.1, rfl⟩
        by_cases hcol : r₀ ≤ ‖(p.1 : Euc 2)‖
        · exact Set.disjoint_left.mp (hrb_disj j)
            (C'.disc.extMap_eq p ▸ geom2B_thinNormal_mem_collar C hρ'0 hρ'1 hr0_pos hr0_lt1 ((hr_bdy_le j).trans hcol))
            (Or.inr (hz_eq ▸ hz_in_T))
        · push Not at hcol
          have hws_le : ‖ρ' • (p.2 : Euc 2)‖ ≤ ρ_tor j := by
            rw [norm_smul, Real.norm_of_nonneg hρ'0.le]
            exact (mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp p.2.2)).trans (hρ'_le_tor j)
          have hp_eq := (C'.disc.extMap_eq p).trans
            (geom2B_thinNormal_framing_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hcol.le)
          exact Set.disjoint_left.mp (hρtor_disj j)
            ⟨(p.1, ⟨ρ' • (p.2 : Euc 2), by rw [mem_closedBall_zero_iff]; exact hws_le.trans (hρtor1 j)⟩),
              hws_le, hp_eq.symm⟩ (hz_eq ▸ hz_in_T)
    · rintro ⟨_, ⟨p, hp_eq, rfl⟩, rfl⟩
      have hp_eq' : ‖(p.1 : Euc 2) - (R j).u_s‖ = r_punc j := hp_eq
      refine ⟨?_, ?_⟩
      · refine ⟨handleToEuc4 p, ⟨p, fun l => ?_, rfl⟩, rfl⟩
        by_cases hlj : l = j
        · subst hlj; exact hp_eq'.ge
        · have hgap := hu_gap hlj
          have htri := norm_sub_le ((p.1 : Euc 2) - (R l).u_s) ((p.1 : Euc 2) - (R j).u_s)
          rw [show ((p.1 : Euc 2) - (R l).u_s) - ((p.1 : Euc 2) - (R j).u_s) = (R j).u_s - (R l).u_s by abel,
            norm_sub_rev (R j).u_s (R l).u_s] at htri; linarith [hp_eq']
      · let u' : Euc 2 := (r_punc j)⁻¹ • ((p.1 : Euc 2) - (R j).u_s)
        have hu'_norm : ‖u'‖ = 1 := by
          dsimp only [u']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hrp0 j).le), hp_eq',
            inv_mul_cancel₀ (hrp0 j).ne']
        obtain ⟨z, hz_dom, -, hz_eq⟩ := (G j).hseam_collar_eq u' (p.2 : Euc 2)
          (by rw [hu'_norm]; norm_num) hu'_norm.le (mem_closedBall_zero_iff.mp p.2.2)
        have hp_le_r0 : ‖(p.1 : Euc 2)‖ ≤ r₀ := by
          have htri := norm_add_le (R j).u_s ((p.1 : Euc 2) - (R j).u_s)
          rw [add_sub_cancel] at htri; linarith [hp_eq', hu_65_lt_r0 j, hrp0 j]
        refine ⟨z, hz_dom, ?_⟩
        rw [hz_eq]
        have hu_rec : (R j).u_s + r_punc j • u' = (p.1 : Euc 2) := by
          dsimp only [u']; rw [smul_smul, mul_inv_cancel₀ (hrp0 j).ne', one_smul, add_sub_cancel]
        rw [hu_rec]
        exact (r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hp_le_r0).symm
  -- Punctured-base lower clearance of `C'` from `S_lower` (combining `ρ_low` on `‖p.1‖ ≤ r_col` and `hC_collar_lower` on `r_col ≤ ‖p.1‖ < 1`!)
  have hC'_punc_lower : Disjoint
      (C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, r_punc j ≤ ‖(p.1 : Euc 2) - (R j).u_s‖})
      S_lower := by
    rw [Set.disjoint_left]; rintro _ ⟨p, ⟨hp_open, hp_punc⟩, rfl⟩ hyS
    by_cases hcol : r_col ≤ ‖(p.1 : Euc 2)‖
    · exact Set.disjoint_left.mp hC_collar_lower
        (geom2B_thinNormal_mem_collar_open C hρ'0 hρ'1 hr0_pos hr0_lt1 hcol hp_open) hyS
    · push Not at hcol
      have hws_le : ‖ρ' • (p.2 : Euc 2)‖ ≤ ρ_low := by
        rw [norm_smul, Real.norm_of_nonneg hρ'0.le]
        exact (mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp p.2.2)).trans hρ'_le_low
      have hp_eq := geom2B_thinNormal_framing_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 (hcol.le.trans hr_col_le_r0)
      exact Set.disjoint_left.mp hρlow_disj
        ⟨(p.1, ⟨ρ' • (p.2 : Euc 2), by rw [mem_closedBall_zero_iff]; exact hws_le.trans hρlow1⟩),
          ⟨⟨hcol.le, hp_punc⟩, hws_le⟩, hp_eq.symm⟩ hyS
  have hBodySub_hol :
      C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, r_punc l ≤ ‖(p.1 : Euc 2) - (R l).u_s‖}) ∪
        (⋃ l : Fin g, (G l).torusMap '' modelPuncturedTorus4D) ⊆
      Set.range C.disc.framing ∪ ⋃ l, (R l).hollowEnv := by
    refine union_subset ?_ ((iUnion_mono hG_sub_hol).trans subset_union_right)
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; rw [C'.disc.extMap_eq p]; exact Or.inl (hC'_sub ⟨p, rfl⟩)
  let bA (j : Fin g) :=
    (preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
      (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc (sgn j)
      (offset := 8 * (R j).α)
      (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
      (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])
  let bB (j : Fin g) :=
    (preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc (sgn j)
      (offset := -(8 * (R j).α))
      (by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
      (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])
  let B : SwarmOblig2BPushedCapBranchData b S_lower :=
    .punctured C' g hg (fun j => (R j).u_s) r_punc hrp0 hu_in hu_gap
      (hThinInj hρ'0 hρ'1 hr0_pos hr0_lt1 hr_inj_le hρ'_le_inj)
      (fun j => (G j).torusMap) (fun j => (G j).torusOpenDom)
      (fun j => (G j).htor_open) (fun j => (G j).htor_cd) (fun j => (G j).htor_bij)
      (fun j => (G j).htor_dom) (fun j => (G j).htor_inj)
      (fun j₁ j₂ hne => (hEnv_pw hne).mono (hG_sub_hol j₁) (hG_sub_hol j₂))
      (fun j => (hEnv_K j).mono_left (hG_sub_hol j))
      (fun j => (G j).seamParam) hseam_glue' hbase_inter
      (fun j p hp hpv => r2p_seam_open_of_close3 C hρ'0 hρ'1 hr0_pos hr0_lt1
        (fun l => (R l).u_s) r_punc hrp0 hu_65_lt_r0 hu_gap j (G j).hseam_collar_eq p hp hpv)
      bA bB
      (fun j p => ((Qv.capSmooth (R j).l_t (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubCap
        (sgn j) (offset := 8 * (R j).α)
        (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
        (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])).disc.agrees_boundary p |>.symm.trans ((G j).hbasisA p).symm)
      (fun j p => ((Qv.capSmooth (R j).l_t (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubCap
        (sgn j) (offset := -(8 * (R j).α))
        (by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
        (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])).disc.agrees_boundary p |>.symm.trans ((G j).hbasisB p).symm)
      (fun j => CA j (sgn j)) (fun j => CB j (sgn j))
      (fun j => (hCA_disj_env j (sgn j)).mono_right hBodySub_hol)
      (fun j => (hCB_disj_env j (sgn j)).mono_right hBodySub_hol)
      (fun j => hCA_fin j (sgn j)) (fun j => hCB_fin j (sgn j))
      hC'_punc_lower
      (fun j => (hEnv_lower j).mono_left (hG_sub_hol j))
  refine ⟨B, union_subset subset_union_left ((iUnion_mono hG_sub_ws).trans subset_union_right), rfl, ?_⟩
  exact B.small_of_pieces
    ⟨hC_small.mono ((Set.image_subset_range _ _).trans hC'_sub),
     fun j => (hEnv_small j).mono (hG_sub_hol j),
     fun j => hCA_sm j (sgn j), fun j => hCB_sm j (sgn j)⟩

/-- **Single-Cap External-Obstacle Clearance Wrapper (`swarm_geom2B_wideShell_capBranch_avoiding_closed`)**:
Directly demonstrates Obstruction 6A & 6C elimination: given ANY cap `C` (EVEN WITH NON-EMPTY
`C.disc.doublePoints` AND NON-EMPTY HITS `Set.range C.disc.core ∩ Z_ext ≠ ∅`!) whose punctured 2D
core and boundary avoid a closed obstacle `Z_ext` (e.g. foreign Stage-1 bodies + localFill balls +
collars + already-built branches), emits a `.punctured` `B : SwarmOblig2BPushedCapBranchData b S_lower`
satisfying `Disjoint B.bodyEnv Z_ext`! -/
theorem swarm_geom2B_wideShell_capBranch_avoiding_closed
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {S_lower : Set M} (hS_cl : IsClosed S_lower) (hb_sub : Set.range b.map ⊆ S_lower)
    (C : SmoothCap4D b) {g : ℕ} (hg : 1 ≤ g)
    (R : Fin g → SwarmGeom2BTransversePunctureRoute Qv hLift C)
    (hu_gap_max : Pairwise fun j₁ j₂ => (R j₁).r_start_max + (R j₂).r_start_max < ‖(R j₁).u_s - (R j₂).u_s‖)
    (hCore_inj_off : Set.InjOn C.disc.core {u : ClosedD2 | ∀ j : Fin g, (u : Euc 2) ≠ (R j).u_s})
    (hEnv_pw : Pairwise fun j₁ j₂ : Fin g => Disjoint (R j₁).hollowEnv (R j₂).hollowEnv)
    (hEnv_K : ∀ j, Disjoint (R j).hollowEnv (stage3WhitneyObstacle P Qv.Q.S.F'))
    {r_col : ℝ} (hrcol0 : 0 < r_col) (hrcol1 : r_col < 1)
    (hC_collar_lower : Disjoint
      (C.disc.framing '' {p : StandardHandle | r_col ≤ ‖(p.1 : Euc 2)‖ ∧ (p.1 : Euc 2) ∈ OpenD2}) S_lower)
    (hC_core_punc_lower : Disjoint
      (C.disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, (u : Euc 2) ≠ (R j).u_s}) S_lower)
    (hEnv_lower : ∀ j, Disjoint (R j).hollowEnv S_lower)
    {Z_ext : Set M} (hZ_cl : IsClosed Z_ext)
    (hBdy_Z : Disjoint (Set.range b.map) Z_ext)
    (hCore_punc_Z : Disjoint (C.disc.core '' {u : ClosedD2 | ∀ j : Fin g, (u : Euc 2) ≠ (R j).u_s}) Z_ext)
    (hEnv_Z : ∀ j, Disjoint (R j).hollowEnv Z_ext)
    (CA : ∀ (j : Fin g) (sgn : Bool),
      SmoothCap4D ((preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
        (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc sgn
        (offset := 8 * (R j).α)
        (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
        (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])))
    (CB : ∀ (j : Fin g) (sgn : Bool),
      SmoothCap4D ((preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
        (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc sgn
        (offset := -(8 * (R j).α))
        (by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
        (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])))
    (hCA_fin : ∀ j sgn, (CA j sgn).disc.doublePoints.Finite)
    (hCB_fin : ∀ j sgn, (CB j sgn).disc.doublePoints.Finite)
    (hCA_disj_env : ∀ j sgn, Disjoint (swarmTwoRoundOpenCap (CA j sgn)) (Set.range C.disc.framing ∪ ⋃ l, (R l).hollowEnv))
    (hCB_disj_env : ∀ j sgn, Disjoint (swarmTwoRoundOpenCap (CB j sgn)) (Set.range C.disc.framing ∪ ⋃ l, (R l).hollowEnv))
    (hCA_sm : ∀ j sgn, HasControlDiameter r (swarmTwoRoundTopCapRadius η_branch) (Set.range (CA j sgn).disc.framing))
    (hCB_sm : ∀ j sgn, HasControlDiameter r (swarmTwoRoundTopCapRadius η_branch) (Set.range (CB j sgn).disc.framing))
    (hC_small : HasControlDiameter r (swarmTwoRoundBranchSubRadius η_branch) (Set.range C.disc.framing))
    (hEnv_small : ∀ j, HasControlDiameter r (swarmTwoRoundTopCapRadius η_branch) (R j).hollowEnv) :
    ∃ (B : SwarmOblig2BPushedCapBranchData b S_lower) (sgn : Fin g → Bool),
      Disjoint B.bodyEnv Z_ext ∧
      B.bodyEnv ⊆ Set.range C.disc.framing ∪ ⋃ j, (R j).hollowEnv ∧
      B.openCapsEnv = (⋃ j, swarmTwoRoundOpenCap (CA j (sgn j))) ∪ (⋃ j, swarmTwoRoundOpenCap (CB j (sgn j))) ∧
      HasControlDiameter r η_branch (B.bodyEnv ∪ B.openCapsEnv) := by
  obtain ⟨sgn, r_punc, y_min, ρ_max, r_min, hrp, hρmax0, hρmax1, hrmin0, hrmin1, _, hBuild⟩ :=
    swarm_geom2B_wideShell_prepare_and_build Qv hLift hS_cl hb_sub C hg R hu_gap_max hCore_inj_off
      hEnv_pw hEnv_K hrcol0 hrcol1 hC_collar_lower hC_core_punc_lower hEnv_lower
      CA CB hCA_fin hCB_fin hCA_disj_env hCB_disj_env hCA_sm hCB_sm hC_small hEnv_small
  obtain ⟨r_Z, hrZ0, hrZ1, hrZ_disj⟩ := geom2B_exists_collar_disj_closed C hZ_cl hBdy_Z
  let K_base : Set ClosedD2 := {u : ClosedD2 | ∀ j : Fin g, r_punc j ≤ ‖(u : Euc 2) - (R j).u_s‖}
  have hKbase_cl : IsClosed K_base := by
    have hEq : K_base = ⋂ j : Fin g, {u : ClosedD2 | r_punc j ≤ ‖(u : Euc 2) - (R j).u_s‖} := by
      ext u; simp [K_base]
    rw [hEq]
    exact isClosed_iInter fun j => isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)
  obtain ⟨ρ_Z, hρZ0, hρZ1, hρZ_disj⟩ := geom2B_exists_thinNormal_disj_closed C hKbase_cl hZ_cl
    (hCore_punc_Z.mono_left (Set.image_mono (by
      intro u hu j heq
      have hle : r_punc j ≤ ‖(u : Euc 2) - (R j).u_s‖ := hu j
      rw [heq, sub_self, norm_zero] at hle; linarith [(hrp j).1])))
  let ρ' : ℝ := min ρ_max ρ_Z
  let r₀ : ℝ := max r_min r_Z
  have hρ'0 : 0 < ρ' := lt_min hρmax0 hρZ0
  have hρ'_le : ρ' ≤ ρ_max := min_le_left _ _
  have hρ'1 : ρ' ≤ 1 := hρ'_le.trans hρmax1
  have hρ'_le_Z : ρ' ≤ ρ_Z := min_le_right _ _
  have hr0_ge : r_min ≤ r₀ := le_max_left _ _
  have hr0_pos : 0 < r₀ := lt_of_lt_of_le hrmin0 hr0_ge
  have hrZ_le : r_Z ≤ r₀ := le_max_right _ _
  have hr0_lt1 : r₀ < 1 := max_lt hrmin1 hrZ1
  obtain ⟨B, hB_sub, hO_eq, hSm⟩ := hBuild ρ' r₀ hρ'0 hρ'1 hρ'_le hr0_pos hr0_ge hr0_lt1
  let C' := C.thinNormal hρ'0 hρ'1 hr0_pos hr0_lt1
  have hC'_punc_disj_Z : Disjoint
      (C'.disc.framing '' {p : StandardHandle | ∀ j, r_punc j ≤ ‖(p.1 : Euc 2) - (R j).u_s‖}) Z_ext := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp_punc, rfl⟩ hz
    by_cases hcol : r₀ ≤ ‖(p.1 : Euc 2)‖
    · exact Set.disjoint_left.mp hrZ_disj
        (geom2B_thinNormal_mem_collar C hρ'0 hρ'1 hr0_pos hr0_lt1 (hrZ_le.trans hcol)) hz
    · push Not at hcol
      have hws : ‖ρ' • (p.2 : Euc 2)‖ ≤ ρ_Z := by
        rw [norm_smul, Real.norm_of_nonneg hρ'0.le]
        exact (mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp p.2.2)).trans hρ'_le_Z
      have hp_eq := geom2B_thinNormal_framing_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hcol.le
      exact Set.disjoint_left.mp hρZ_disj
        ⟨(p.1, ⟨ρ' • (p.2 : Euc 2), by rw [mem_closedBall_zero_iff]; exact hws.trans hρZ1⟩),
          ⟨hp_punc, hws⟩, hp_eq.symm⟩ hz
  have hBody_Z : Disjoint B.bodyEnv Z_ext :=
    (Disjoint.union_left hC'_punc_disj_Z (disjoint_iUnion_left.mpr fun j =>
      (hEnv_Z j).mono_left ((R j).wideShellEnv_subset_hollowEnv (hrp j).2.2.2))).mono_left hB_sub
  have hBody_coarse : B.bodyEnv ⊆ Set.range C.disc.framing ∪ ⋃ j, (R j).hollowEnv :=
    hB_sub.trans (union_subset
      (((Set.image_subset_range _ _).trans (C.thinNormal_range_subset hρ'0 hρ'1 hr0_pos hr0_lt1)).trans subset_union_left)
      ((iUnion_mono fun j => (R j).wideShellEnv_subset_hollowEnv (hrp j).2.2.2).trans subset_union_right))
  exact ⟨B, sgn, hBody_Z, hBody_coarse, hO_eq, hSm⟩

end WideShellPunctureEngine

#print axioms geom2B_exists_thinNormal_disj_closed
#print axioms geom2B_exists_collar_disj_closed
#print axioms geom2B_exists_thinNormal_pair_disj
#print axioms swarm_geom2B_wideShell_prepare_and_build
#print axioms swarm_geom2B_wideShell_capBranch_avoiding_closed

end Poincare4DModern.Core


