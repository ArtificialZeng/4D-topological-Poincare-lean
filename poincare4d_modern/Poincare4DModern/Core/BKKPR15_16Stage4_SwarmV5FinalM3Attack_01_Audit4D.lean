import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalA1_06B_M3GlobalVoronoiArcsA14D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalA1_05_UncondBaseM1M2AndM4Bridge4D

/-!
# AGY #71 — Adversarial Audit of Universal-Form M3 (`SwarmV5FinalM3Sublemmas_A1` & `SwarmV5FinalM3Thinned28_A1`)

Standalone adversarial audit of all 17 named fields of `SwarmV5FinalM3Sublemmas_A1`
(`SwarmV5FinalA1_02_M3BridgeA14D.lean:737-782`) and the thinned 28+2 assembly
`SwarmV5FinalM3Thinned28_A1` (`A1_02:410-506`) under universal quantification
`∀ fb pre (m2 : SwarmV5FinalM2_A1 fb pre)` on frozen Amendment **A1**.

## Main Theorems

### Section 1: Structural Obstructions / Method Incompatibilities on `D_cap_cases` (Field #9) & Un-Thinned / Un-Dodged Paths
1. `swarmV5FinalM3Attack_hitIdx_finite` (**unconditional**): every `hitIdx` satisfying
   `hitIdx_meets` is finite.
2. `swarmV5FinalM3Attack_D_cap_cases_frontier_subset` (**unconditional**): for ANY
   `sub : SwarmV5FinalM3Sublemmas_A1 fb pre m2`, setting
   `K_bad := ⋃ l ∈ sub.hitIdx k b, (range (m2.W' l).framing ∪ range (m2.sym l).sphere.framing)`
   and `E := {p : StandardHandle | D_cap.framing p ≠ U.framing p}`, `K_bad` is compact and closed,
   `D_cap.framing '' closure E ⊆ K_bad`, `U.framing '' frontier E ⊆ K_bad`, and every normal-fiber
   hit `U.framing p ∈ ⋃ l, range (m2.W' l).core` is forced into `E`.
3. `swarmV5FinalM3Attack_strict_fiber_thin_violates_D_cap_cases` (**unconditional method obstruction**):
   NO strict normal-fiber thinning `D_cap.framing (x, w) = U.framing (x, μ • w)` (`0 ≤ μ < 1`) at
   any point `x` with `U.core x ∉ K_bad` can satisfy pointwise `SwarmV5FinalM3Sublemmas_A1.D_cap_cases`
   (blocking naive `swarmV5Seal_central_thin_avoid_closed` and `swarmV5FinalM3_local_fiber_thin` on
   `Sublemmas_A1`, whereas `Thinned28_A1.D_cap_inner_sub` explicitly accommodates it).
4. `swarmV5FinalM3Attack_dodge_diffeo_violates_D_cap_cases` (**unconditional method obstruction**):
   at any `x` with `U.core x ∉ K_bad`, there exists `δ > 0` such that ANY non-identity reparameterization
   `D_cap.core x = U.core y` (`0 < dist y x < δ`) violates `SwarmV5FinalM3Sublemmas_A1.D_cap_cases`
   at `(x, 0)` (blocking `03B_SegmentDodging2D` on `Sublemmas_A1`, whereas `Thinned28_A1` accepts it).
5. `swarmV5FinalM3Attack_unthinned_gSphere_framing_hits_W'` (**unconditional**): for any
   `plan : SwarmV5FinalM3GlobalArcPlan_A1` with `‖vOff l h‖ ≤ ρPush l h` (in particular `06B:345`,
   where `ρPush = 1/2` and `‖vOff‖ < 1/4`), `Set.range (plan.gSphere l h).framing` LITERALLY meets
   `Set.range (m2.W' l).core` at `pre.sym_q l` — proving `cap_whitney_clear` (#14) cannot be derived
   from `sym_hit_unique` without shrinking/thinning normal fibers.
6. `swarmV5FinalM3Attack_hit_on_sym_seg_blocks_undodged_eq` (**conditional on `x_W ∈ seg(y₁, y₂)`**):
   whenever a `U ∩ W'` hit `x_W` lies on `Set.range (closedD2SegPath y₁ y₂)` (not excluded by
   `SwarmV5FinalM2_A1`), `cap_whitney_clear` forbids `D_cap.core = U.core` along that segment,
   requiring either `03B` segment-dodging (`ψ ≠ id`, via `Thinned28_A1`) or an explicit witness-form
   extra property `W'_avoid_U_sym_segs` on `m2`.

### Section 2: Surviving-Vector Certifications Under Universal `∀ fb pre (m2 : SwarmV5FinalM2_A1 fb pre)`
7. `swarmV5FinalM3Attack_pipeSet_avoid_bodyObs`: Fields #10–#12 imply `Disjoint pipeSet bodyObstacle_v4`.
8. `swarmV5FinalM3Attack_U_cap_small_fineFill`: every `U(k, b).framing` satisfies `swarmW12FineFillRadius η_fill`.
9. `swarmV5FinalM3Attack_isClosed_bodyObstacle_v4`: `IsClosed fb.B.S3.pkg.bodyObstacle_v4` holds universally.
10. `swarmV5FinalM3Attack_sym_self_pushoff_stability`: `e(ν(sym l)) = 0` diagonal-free constant-pushoff
    stability for BOTH `v₁ ≠ v₂` (two distinct parallel copies of the same `sym l`) and `v₁ = v₂`
    off-diagonal, with exact `sphereLocalCoreMap4D` sign preservation.
11. `swarmV5FinalM3Attack_sym_sym_inv_no_swap`: in dimension 4, `m2.sym_pair_fill_sym l l`'s
    sign-reversing involution never maps `(u, v)` to `(v, u)`.
12. `swarmV5FinalM3Attack_dodge_diffeo_04A_ready`: verifies that `03B`'s `exists_dodge_diffeo`
    produces a valid `C(ClosedD2, ClosedD2)` satisfying `04A`'s convexity hypothesis `hψ_case`
    and `Disjoint (U.core '' W_dodge) bodyObstacle_v4` for arbitrary `m2 : SwarmV5FinalM2_A1 fb pre`.
13. `swarmV5FinalM3Attack_uncond_nonvacuity`: re-exports non-vacuity via `swarmV5Final_exists_base_m1_and_m2_A1`.

All declarations depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Structural Obstructions on `D_cap_cases` (Field #9) & Un-Thinned / Un-Dodged Paths -/

section SublemmasDcapCasesAudit

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

private abbrev atkUFraming
    (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool) : C(StandardHandle, M) :=
  if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing

private lemma atkUFraming_zero
    (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool) (x : ClosedD2) :
    atkUFraming fb k b (x, ⟨0, mem_closedBall_self zero_le_one⟩) = swarmV5FinalUCore fb k b x := by
  cases b <;> rfl

private lemma atkUFraming_locally_injective
    (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool) (p : StandardHandle) :
    ∃ U ∈ 𝓝 p, Set.InjOn (atkUFraming fb k b) U := by
  cases b
  · exact (fb.U.meridianA_tubed k).locally_injective p
  · exact (fb.U.meridianB_tubed k).locally_injective p

/-- Any `hitIdx` set satisfying `SwarmV5FinalM3Sublemmas_A1.hitIdx_meets` is automatically finite
(by compactness of `Set.range U.framing` and `m2.hW'_lf`). -/
theorem swarmV5FinalM3Attack_hitIdx_finite
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (k : fb.B.S3.S.κ) (b : Bool)
    (hitIdx : Set fb.B.S3.S.κ)
    (hMeets : ∀ l ∈ hitIdx,
      (Set.range (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) ∩
        Set.range (m2.W' l).framing).Nonempty) :
    hitIdx.Finite := by
  have hcpt : IsCompact (Set.range (atkUFraming fb k b)) :=
    isCompact_range (atkUFraming fb k b).continuous
  refine (swarmV5FinalM3_locallyFinite_finite_inter_compact m2.hW'_lf hcpt).subset fun l hl => ?_
  have hm := hMeets l hl
  cases b <;> exact hm

private lemma atkKbad_isCompact
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) {hitIdx : Set fb.B.S3.S.κ} (hfin : hitIdx.Finite) :
    IsCompact (⋃ l ∈ hitIdx,
      (Set.range (m2.W' l).framing ∪ Set.range (m2.sym l).sphere.framing)) :=
  hfin.isCompact_biUnion fun l _ =>
    (isCompact_range (m2.W' l).framing.continuous).union
      (isCompact_range (m2.sym l).sphere.framing.continuous)

/-- **UNCONDITIONAL Forced-Frontier Theorem for Field #9 (`SwarmV5FinalM3Sublemmas_A1.D_cap_cases`)**:
For ANY `sub : SwarmV5FinalM3Sublemmas_A1 fb pre m2`, let
`K_bad := ⋃ l ∈ sub.hitIdx k b, (Set.range (m2.W' l).framing ∪ Set.range (m2.sym l).sphere.framing)`
and let `E := {p : StandardHandle | D_cap.framing p ≠ U.framing p}` be the open modified locus.
Then `K_bad` is compact and closed, `D_cap.framing '' closure E ⊆ K_bad`,
`U.framing '' frontier E ⊆ K_bad`, and every normal-fiber hit `U.framing p ∈ ⋃ l, range (m2.W' l).core`
lies in `E` with `D_cap.framing p ∈ K_bad`. -/
theorem swarmV5FinalM3Attack_D_cap_cases_frontier_subset
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} (sub : SwarmV5FinalM3Sublemmas_A1 fb pre m2)
    (k : fb.B.S3.S.κ) (b : Bool) :
    let Df : C(StandardHandle, M) :=
      if b then (sub.D_capB k).framing else (sub.D_capA k).framing
    let Uf : C(StandardHandle, M) := atkUFraming fb k b
    let K_bad : Set M := ⋃ l ∈ sub.hitIdx k b,
      (Set.range (m2.W' l).framing ∪ Set.range (m2.sym l).sphere.framing)
    let E : Set StandardHandle := {p | Df p ≠ Uf p}
    (sub.hitIdx k b).Finite ∧ IsCompact K_bad ∧ IsClosed K_bad ∧ IsOpen E ∧
    Df '' closure E ⊆ K_bad ∧
    Uf '' frontier E ⊆ K_bad ∧
    (∀ p : StandardHandle, Uf p ∈ (⋃ l, Set.range (m2.W' l).core) → p ∈ E ∧ Df p ∈ K_bad) := by
  intro Df Uf K_bad E
  have hfin : (sub.hitIdx k b).Finite :=
    swarmV5FinalM3Attack_hitIdx_finite m2 k b (sub.hitIdx k b) (sub.hitIdx_meets k b)
  have hcpt : IsCompact K_bad := atkKbad_isCompact m2 hfin
  have hcl : IsClosed K_bad := hcpt.isClosed
  have hEo : IsOpen E := isClosed_eq Df.continuous Uf.continuous |>.isOpen_compl
  have hcases_bad : ∀ p ∈ E, Df p ∈ K_bad := fun p hp => by
    have hD_coe : Df p = (if b then (sub.D_capB k).framing else (sub.D_capA k).framing) p := by
      cases b <;> rfl
    have hU_coe : Uf p = (if b then (fb.U.meridianB_tubed k).framing
        else (fb.U.meridianA_tubed k).framing) p := by
      cases b <;> rfl
    rcases sub.D_cap_cases k b p with hEq | hP | hS
    · exact False.elim (hp (hD_coe.trans (hEq.trans hU_coe.symm)))
    · rw [hD_coe]
      obtain ⟨l, hl, hWl⟩ := mem_iUnion₂.mp (sub.pipeSet_sub_W' k b hP)
      exact mem_iUnion₂.mpr ⟨l, hl, Or.inl hWl⟩
    · rw [hD_coe]
      obtain ⟨l, hl, hSl⟩ := mem_iUnion₂.mp hS
      exact mem_iUnion₂.mpr ⟨l, hl, Or.inr hSl⟩
  have hsub_cl : closure E ⊆ Df ⁻¹' K_bad :=
    closure_minimal (fun p hp => hcases_bad p hp) (hcl.preimage Df.continuous)
  have hDf_cl : Df '' closure E ⊆ K_bad := by
    rintro _ ⟨p, hp, rfl⟩; exact hsub_cl hp
  have hUf_fr : Uf '' frontier E ⊆ K_bad := by
    rintro _ ⟨p, ⟨hp_cl, hp_nint⟩, rfl⟩
    have hp_notE : p ∉ E := fun hE => hp_nint (hEo.interior_eq.symm ▸ hE)
    have hp_eq : Df p = Uf p := by_contra hp_notE
    rw [← hp_eq]; exact hsub_cl hp_cl
  refine ⟨hfin, hcpt, hcl, hEo, hDf_cl, hUf_fr, fun p hpW => ?_⟩
  have hpE : p ∈ E := fun hEq => by
    have hD_coe : Df p = (if b then (sub.D_capB k).framing else (sub.D_capA k).framing) p := by
      cases b <;> rfl
    have hmem : (if b then (sub.D_capB k).framing else (sub.D_capA k).framing) p ∈
        Set.range (if b then (sub.D_capB k).framing else (sub.D_capA k).framing) := by
      cases b <;> exact ⟨p, rfl⟩
    exact Set.disjoint_left.mp (sub.cap_whitney_clear k b) hmem (hD_coe ▸ hEq ▸ hpW)
  exact ⟨hpE, hcases_bad p hpE⟩

/-- **UNCONDITIONAL Method Obstruction #1 — Strict Normal-Fiber Thinning Violates `D_cap_cases` (Field #9)**:
For ANY `(fb, pre, m2 : SwarmV5FinalM2_A1 fb pre)`, ANY `hitIdx` satisfying `hitIdx_meets`, ANY
`pipeSet ⊆ ⋃ l ∈ hitIdx, range (m2.W' l).framing`, ANY cap point `x : ClosedD2` with
`swarmV5FinalUCore fb k b x ∉ K_bad`, and ANY strict thinning factor `0 ≤ μ < 1`:
if `Df (x, w) = Uf (x, μ • w)` along the fiber over `x`, there exists `w ≠ 0` such that
`Df (x, w) ≠ Uf (x, w)` AND `Df (x, w) ∉ pipeSet ∪ ⋃ l ∈ hitIdx, Set.range (m2.sym l).sphere.framing`.

Consequently, neither `swarmV5Seal_central_thin_avoid_closed` (`03B2:145`, when `λ < 1`) nor
`swarmV5FinalM3_local_fiber_thin` (`04B2a0:102`, when `ε_loc < 1`) can populate the un-thinned
17-field `SwarmV5FinalM3Sublemmas_A1`; M3 pipelines using normal-fiber thinning MUST target
`SwarmV5FinalM3Thinned28_A1` (`A1_02:410`, already compiled into `SwarmV5TubedCapsPackage`). -/
theorem swarmV5FinalM3Attack_strict_fiber_thin_violates_D_cap_cases
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (k : fb.B.S3.S.κ) (b : Bool)
    (hitIdx : Set fb.B.S3.S.κ)
    (hMeets : ∀ l ∈ hitIdx,
      (Set.range (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) ∩
        Set.range (m2.W' l).framing).Nonempty)
    (pipeSet : Set M)
    (hPipe_sub : pipeSet ⊆ ⋃ l ∈ hitIdx, Set.range (m2.W' l).framing)
    (Df : StandardHandle → M) (x : ClosedD2) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hx_clear : swarmV5FinalUCore fb k b x ∉
      ⋃ l ∈ hitIdx, (Set.range (m2.W' l).framing ∪ Set.range (m2.sym l).sphere.framing))
    (hthin : ∀ w : ClosedD2, Df (x, w) = atkUFraming fb k b (x, ⟨μ • w.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hμ0]
      nlinarith [norm_le_one_of_closedD2 w, norm_nonneg w.1]⟩)) :
    ∃ p : StandardHandle, p.1 = x ∧ p.2.1 ≠ 0 ∧
      Df p ≠ atkUFraming fb k b p ∧
      Df p ∉ pipeSet ∪ ⋃ l ∈ hitIdx, Set.range (m2.sym l).sphere.framing := by
  let Uf := atkUFraming fb k b
  let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  let K_bad : Set M := ⋃ l ∈ hitIdx,
    (Set.range (m2.W' l).framing ∪ Set.range (m2.sym l).sphere.framing)
  have hKcl : IsClosed K_bad :=
    (atkKbad_isCompact m2 (swarmV5FinalM3Attack_hitIdx_finite m2 k b hitIdx hMeets)).isClosed
  obtain ⟨U_li, hU_li, hU_inj⟩ := atkUFraming_locally_injective fb k b (x, z0)
  have hOpen : IsOpen (Uf ⁻¹' K_badᶜ) := hKcl.isOpen_compl.preimage Uf.continuous
  have hx0_mem : (x, z0) ∈ Uf ⁻¹' K_badᶜ := by
    change Uf (x, z0) ∉ K_bad; rw [atkUFraming_zero]; exact hx_clear
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem hU_li (hOpen.mem_nhds hx0_mem))
  let t : ℝ := min (1 / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ_pos)
  have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
  let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e0]
  let w : ClosedD2 := ⟨t • e0, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, he0_norm, mul_one]; exact ht_le1)⟩
  let wμ : ClosedD2 := ⟨μ • w.1, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_of_nonneg hμ0]
    nlinarith [norm_le_one_of_closedD2 w, norm_nonneg w.1])⟩
  have hw_norm : ‖w.1‖ = t := by
    change ‖t • e0‖ = t; rw [norm_smul, Real.norm_of_nonneg ht_pos.le, he0_norm, mul_one]
  have hwμ_norm : ‖wμ.1‖ = μ * t := by
    change ‖μ • w.1‖ = μ * t; rw [norm_smul, Real.norm_of_nonneg hμ0, hw_norm]
  have hw_in : (x, w) ∈ U_li := (hδ_sub (by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self]
    exact max_lt hδ_pos (by change dist w.1 (0 : Euc 2) < δ; rw [dist_zero_right, hw_norm]; exact ht_lt_δ))).1
  have hwμ_both : (x, wμ) ∈ U_li ∩ Uf ⁻¹' K_badᶜ := hδ_sub (by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self]
    exact max_lt hδ_pos (by
      change dist wμ.1 (0 : Euc 2) < δ; rw [dist_zero_right, hwμ_norm]; nlinarith))
  have hw_ne0 : w.1 ≠ 0 := fun h => by rw [h, norm_zero] at hw_norm; linarith
  have hwμ_ne_w : wμ ≠ w := fun h => by
    have := congrArg (fun v : ClosedD2 => ‖v.1‖) h
    rw [hwμ_norm, hw_norm] at this; nlinarith
  refine ⟨(x, w), rfl, hw_ne0, ?_, ?_⟩
  · rw [hthin w]; intro hEq
    exact hwμ_ne_w (Prod.mk.inj (hU_inj hwμ_both.1 hw_in hEq)).2
  · rw [hthin w]; rintro (hP | hS)
    · obtain ⟨l, hl, hWl⟩ := mem_iUnion₂.mp (hPipe_sub hP)
      exact hwμ_both.2 (mem_iUnion₂.mpr ⟨l, hl, Or.inl hWl⟩)
    · obtain ⟨l, hl, hSl⟩ := mem_iUnion₂.mp hS
      exact hwμ_both.2 (mem_iUnion₂.mpr ⟨l, hl, Or.inr hSl⟩)

/-- **UNCONDITIONAL Method Obstruction #2 — Non-Identity 2D Segment-Dodging Violates `D_cap_cases` (Field #9)**:
At any `x : ClosedD2` with `swarmV5FinalUCore fb k b x ∉ K_bad`, there exists `δ > 0` such that
for EVERY `y : ClosedD2` with `0 < dist y x < δ`, setting `Df (x, 0) = UCore y` violates pointwise
`SwarmV5FinalM3Sublemmas_A1.D_cap_cases` at `(x, 0)`. (In contrast, `SwarmV5FinalM3Thinned28_A1`
explicitly permits inner `ball 0 (1/2)` reparameterizations `ψ` from `03B_SegmentDodging2D`.) -/
theorem swarmV5FinalM3Attack_dodge_diffeo_violates_D_cap_cases
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (k : fb.B.S3.S.κ) (b : Bool)
    (hitIdx : Set fb.B.S3.S.κ)
    (hMeets : ∀ l ∈ hitIdx,
      (Set.range (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) ∩
        Set.range (m2.W' l).framing).Nonempty)
    (pipeSet : Set M)
    (hPipe_sub : pipeSet ⊆ ⋃ l ∈ hitIdx, Set.range (m2.W' l).framing)
    (x : ClosedD2)
    (hx_clear : swarmV5FinalUCore fb k b x ∉
      ⋃ l ∈ hitIdx, (Set.range (m2.W' l).framing ∪ Set.range (m2.sym l).sphere.framing)) :
    ∃ δ > 0, ∀ y : ClosedD2, y ≠ x → dist y x < δ →
      swarmV5FinalUCore fb k b y ≠ swarmV5FinalUCore fb k b x ∧
      swarmV5FinalUCore fb k b y ∉ pipeSet ∪ ⋃ l ∈ hitIdx, Set.range (m2.sym l).sphere.framing := by
  let Uf := atkUFraming fb k b
  let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  let K_bad : Set M := ⋃ l ∈ hitIdx,
    (Set.range (m2.W' l).framing ∪ Set.range (m2.sym l).sphere.framing)
  have hKcl : IsClosed K_bad :=
    (atkKbad_isCompact m2 (swarmV5FinalM3Attack_hitIdx_finite m2 k b hitIdx hMeets)).isClosed
  obtain ⟨U_li, hU_li, hU_inj⟩ := atkUFraming_locally_injective fb k b (x, z0)
  have hOpen : IsOpen (Uf ⁻¹' K_badᶜ) := hKcl.isOpen_compl.preimage Uf.continuous
  have hx0_mem : (x, z0) ∈ Uf ⁻¹' K_badᶜ := by
    change Uf (x, z0) ∉ K_bad; rw [atkUFraming_zero]; exact hx_clear
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem hU_li (hOpen.mem_nhds hx0_mem))
  have hx_in : (x, z0) ∈ U_li := (hδ_sub (Metric.mem_ball_self hδ_pos)).1
  refine ⟨δ, hδ_pos, fun y hyx hdy => ?_⟩
  have hy_both : (y, z0) ∈ U_li ∩ Uf ⁻¹' K_badᶜ := hδ_sub (by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self]; exact max_lt hdy hδ_pos)
  constructor
  · intro hEq
    rw [← atkUFraming_zero fb k b y, ← atkUFraming_zero fb k b x] at hEq
    exact hyx (Prod.mk.inj (hU_inj hy_both.1 hx_in hEq)).1
  · rintro (hP | hS)
    · obtain ⟨l, hl, hWl⟩ := mem_iUnion₂.mp (hPipe_sub hP)
      exact hy_both.2 (by rw [show Uf (y, z0) = swarmV5FinalUCore fb k b y from atkUFraming_zero fb k b y]; exact mem_iUnion₂.mpr ⟨l, hl, Or.inl hWl⟩)
    · obtain ⟨l, hl, hSl⟩ := mem_iUnion₂.mp hS
      exact hy_both.2 (by rw [show Uf (y, z0) = swarmV5FinalUCore fb k b y from atkUFraming_zero fb k b y]; exact mem_iUnion₂.mpr ⟨l, hl, Or.inr hSl⟩)

/-- **UNCONDITIONAL Framing-Hit Witness (`swarmV5FinalM3Attack_unthinned_gSphere_framing_hits_W'`)**:
Whenever a `SwarmV5FinalM3GlobalArcPlan_A1` sets `‖(plan.vOff l h).1‖ ≤ plan.ρPush l h` (as in
`SwarmV5FinalA1_06B:345`, where `ρPush = 1/2` and `‖vOff‖ < 1/4`), the UN-THINNED pushoff sphere
framing `Set.range (plan.gSphere l h).framing` **literally intersects** `Set.range (m2.W' l).core`
at `pre.sym_q l`! Hence `cap_whitney_clear` (Field #14) CANNOT hold for un-thinned `gSphere` framing
from `m2.sym_hit_unique` alone; post-piping normal-fiber thinning (`central_thin`) or fiber radius
shrinking is mandatory. -/
theorem swarmV5FinalM3Attack_unthinned_gSphere_framing_hits_W'
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre)
    {ε_tol δ_pole : fb.B.S3.S.κ → ℝ}
    (plan : SwarmV5FinalM3GlobalArcPlan_A1 fb pre m2 ε_tol δ_pole)
    (l : fb.B.S3.S.κ) (h : swarmV5FinalM3HitsOnW'_A1 m2 l)
    (hRad : ‖(plan.vOff l h).1‖ ≤ plan.ρPush l h) :
    pre.sym_q l ∈ Set.range (plan.gSphere l h).framing ∩ Set.range (m2.W' l).core := by
  have hρ_pos : 0 < plan.ρPush l h := plan.ρPush_pos l h
  let w0 : ClosedD2 := ⟨(-(plan.ρPush l h)⁻¹) • (plan.vOff l h).1, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hρ_pos),
      ← div_eq_inv_mul, div_le_one hρ_pos]
    exact hRad)⟩
  obtain ⟨x₀, hx₀_eq, _, _⟩ := m2.sym_hit_unique l
  refine ⟨⟨(symHitPole, w0), ?_⟩, ⟨x₀, hx₀_eq⟩⟩
  change (m2.sym l).sphere.framing (symHitPole, ⟨(plan.vOff l h).1 + plan.ρPush l h • w0.1, _⟩) = pre.sym_q l
  have hzero : (plan.vOff l h).1 + plan.ρPush l h • w0.1 = 0 := by
    change (plan.vOff l h).1 + plan.ρPush l h • ((-(plan.ρPush l h)⁻¹) • (plan.vOff l h).1) = 0
    rw [smul_smul, mul_neg, mul_inv_cancel₀ hρ_pos.ne', neg_one_smul, add_neg_cancel]
  have hfr_eq : (plan.gSphere l h).framing (symHitPole, w0) = (m2.sym l).sphere.core symHitPole := by
    change (m2.sym l).sphere.framing (symHitPole, ⟨(plan.vOff l h).1 + plan.ρPush l h • w0.1, _⟩) =
      (m2.sym l).sphere.framing (symHitPole, ⟨0, mem_closedBall_self zero_le_one⟩)
    exact congrArg (m2.sym l).sphere.framing (Prod.ext rfl (Subtype.ext hzero))
  exact hfr_eq.trans (m2.sym l).hit_eq

/-- **CONDITIONAL Un-Dodged Segment Witness (`swarmV5FinalM3Attack_hit_on_sym_seg_blocks_undodged_eq`)**:
Explicit premise: `(k, b)` has a `U ∩ W' l` hit `x_W` lying on `Set.range (closedD2SegPath y₁ y₂)`
(which `SwarmV5FinalM2_A1` does NOT forbid, since `W'_avoid_U_M_par_segs` / `W'_avoid_U_sym_segs` is
omitted from the 37 frozen fields). Then NO `D_cap` satisfying `cap_whitney_clear` can agree
with `swarmV5FinalUCore fb k b` along `closedD2SegPath y₁ y₂` — so `04A`'s
`swarmV5FinalM3_upgrade_sym_disc_fill` requires EITHER a non-identity `ψ` (`03B_SegmentDodging2D`,
handled by `SwarmV5FinalM3Thinned28_A1`) OR a witness-form `Extra` avoiding `U ∩ sym` segments. -/
theorem swarmV5FinalM3Attack_hit_on_sym_seg_blocks_undodged_eq
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre)
    (k l : fb.B.S3.S.κ) (b : Bool) (y₁ y₂ x_W y_W : ClosedD2)
    (hHit : swarmV5FinalUCore fb k b x_W = (m2.W' l).core y_W)
    (hOnSeg : x_W ∈ Set.range (closedD2SegPath y₁ y₂))
    {b_D : FramedDiskBoundary M (stage3WhitneyObstacle P fb.B.S3.S.F')}
    (D_cap : CInfFramedDisc b_D)
    (hClear : Disjoint (Set.range D_cap.framing) (⋃ m, Set.range (m2.W' m).core)) :
    ¬ ∀ t : Set.Icc (0 : ℝ) 1,
      D_cap.core (closedD2SegPath y₁ y₂ t) =
        swarmV5FinalUCore fb k b (closedD2SegPath y₁ y₂ t) := by
  intro hall
  obtain ⟨t, ht⟩ := hOnSeg
  have heq : D_cap.core x_W = (m2.W' l).core y_W := by
    rw [← ht, hall t, ht, hHit]
  exact Set.disjoint_left.mp hClear (D_cap.range_core_subset ⟨x_W, rfl⟩)
    (mem_iUnion.mpr ⟨l, y_W, heq.symm⟩)

end SublemmasDcapCasesAudit

/-! ## Section 2: Surviving-Vector Certifications Under Universal `∀ fb pre (m2 : SwarmV5FinalM2_A1 fb pre)` -/

section SurvivingVectorsA1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-- **SURVIVED — `pipeSet` avoids full `bodyObstacle_v4`**:
Fields #10–#12 (`pipeSet_sub_W'`, `pipeSet_avoid_bodyPunc`, `pipeSet_avoid_collar`) together with
`(m2.W' l).disjoint_K` universally imply `Disjoint pipeSet fb.B.S3.pkg.bodyObstacle_v4`. -/
theorem swarmV5FinalM3Attack_pipeSet_avoid_bodyObs
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre)
    {pipeSet : Set M} {hitIdx : Set fb.B.S3.S.κ}
    (hSub : pipeSet ⊆ ⋃ l ∈ hitIdx, Set.range (m2.W' l).framing)
    (hBP : ∀ l, Disjoint pipeSet ((fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
      Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing))
    (hCol : ∀ l, Disjoint pipeSet (Set.range (fb.B.S3.S.outerCollar l).collarMap)) :
    Disjoint pipeSet fb.B.S3.pkg.bodyObstacle_v4 := by
  rw [Set.disjoint_left]
  rintro x hx ((hobs | hcol) | hbp)
  · obtain ⟨l, _, hWl⟩ := mem_iUnion₂.mp (hSub hx)
    exact Set.disjoint_left.mp (m2.W' l).disjoint_K hWl hobs
  · obtain ⟨l, q, _, hq⟩ := mem_iUnion.mp hcol
    exact Set.disjoint_left.mp (hCol l) hx ⟨q, hq⟩
  · obtain ⟨l, hl⟩ := mem_iUnion.mp hbp
    exact Set.disjoint_left.mp (hBP l) hx hl

/-- **SURVIVED — Meridian cap `swarmW12FineFillRadius η_fill` bound (`04A:499` `hU_sm`)**:
Holds universally for every `fb : SwarmV5FinalBase η_fill P A` without extra premises. -/
theorem swarmV5FinalM3Attack_U_cap_small_fineFill
    (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool) :
    HasControlDiameter r (swarmW12FineFillRadius η_fill)
      (Set.range (if b then (fb.U.meridianB_tubed k).framing
        else (fb.U.meridianA_tubed k).framing)) := by
  refine hasControlDiameter_mono_radius (swarmV5FinalA1_stage4Piece_le_fineFill η_fill)
    ((fb.U.transverse_small k).mono ?_)
  cases b
  · exact Set.subset_union_right.trans Set.subset_union_left
  · exact Set.subset_union_right

/-- **SURVIVED — `fb.B.S3.pkg.bodyObstacle_v4` is universally closed**. -/
theorem swarmV5FinalM3Attack_isClosed_bodyObstacle_v4
    (fb : SwarmV5FinalBase η_fill P A) :
    IsClosed fb.B.S3.pkg.bodyObstacle_v4 :=
  swarmW13_part2C_isClosed_bodyObs fb

/-- **SURVIVED — Zero normal Euler number (`e(ν(sym l)) = 0`) diagonal self-pushoff stability**:
For ANY `m2 : SwarmV5FinalM2_A1 fb pre` and `l : κ`, distinct parallel copies `v₁ ≠ v₂` of the SAME
symmetric sphere `(m2.sym l).sphere` produce ZERO diagonal (`q.1 = q.2`) intersections and sit in
a sign-preserving bijection with the off-diagonal self-double points `{p | p.1 ≠ p.2 ∧ f p.1 = f p.2}`
(as does `v₁ = v₂` off-diagonal), directly matching `m2.sym_pair_fill_sym l l`! -/
theorem swarmV5FinalM3Attack_sym_self_pushoff_stability
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l : fb.B.S3.S.κ) {δ_pt : ℝ} (hδ : 0 < δ_pt) :
    let G := (m2.sym l).sphere
    let S := {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ G.core p.1 = G.core p.2}
    S.Finite ∧
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      (∀ v₁ v₂ : ClosedD2, ‖v₁.1‖ < ε → ‖v₂.1‖ < ε → v₁ ≠ v₂ →
        ∃ e : S ≃ {q : SphereS2 × SphereS2 | G.parallelPushoff v₁ q.1 = G.parallelPushoff v₂ q.2},
          (∀ p : S, dist (e p).1.1 p.1.1 < δ_pt ∧ dist (e p).1.2 p.1.2 < δ_pt) ∧
          (∀ p : S,
            manifoldTransverseSign4D P.orient
              (fun u => G.extMap (sphereLocalParam4D (e p).1.1 u, v₁.1))
              (fun u => G.extMap (sphereLocalParam4D (e p).1.2 u, v₂.1))
              (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
            manifoldTransverseSign4D P.orient
              (sphereLocalCoreMap4D G p.1.1) (sphereLocalCoreMap4D G p.1.2)
              (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))) ∧
      (∀ v : ClosedD2, ‖v.1‖ < ε →
        ∃ e : S ≃ {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ G.parallelPushoff v q.1 = G.parallelPushoff v q.2},
          (∀ p : S, dist (e p).1.1 p.1.1 < δ_pt ∧ dist (e p).1.2 p.1.2 < δ_pt) ∧
          (∀ p : S,
            manifoldTransverseSign4D P.orient
              (fun u => G.extMap (sphereLocalParam4D (e p).1.1 u, v.1))
              (fun u => G.extMap (sphereLocalParam4D (e p).1.2 u, v.1))
              (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
            manifoldTransverseSign4D P.orient
              (sphereLocalCoreMap4D G p.1.1) (sphereLocalCoreMap4D G p.1.2)
              (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))) :=
  swarmW10_twoSphere_constPushoff_stability_same P.orient (m2.sym l).sphere
    (fun u₁ u₂ hne hEq => swarmV5FinalM3_twoSphere_reflect_to_local_sign_ne P.orient
      (m2.sym l).sphere (m2.sym l).sphere u₁ u₂ hEq
      (m2.sym_transverse_sym l l u₁ u₂ (fun h => hne (congrArg Prod.snd h))))
    hδ

/-- **SURVIVED — In dimension 4, `sym_pair_fill_sym l l` never pairs `(u, v)` with `(v, u)`**:
Because `(-1)^{2·2} = +1`, `manifoldTransverseSign4D_swap` preserves sign, ruling out swap-fixed
orbits in `self_pair_fill` / `distinct_pair_fill` on diagonal `k = l`. -/
theorem swarmV5FinalM3Attack_sym_sym_inv_no_swap
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l : fb.B.S3.S.κ)
    (inv : {p : SphereS2 × SphereS2 | (l, p.1) ≠ (l, p.2) ∧
        (m2.sym l).sphere.core p.1 = (m2.sym l).sphere.core p.2} →
      {p : SphereS2 × SphereS2 | (l, p.1) ≠ (l, p.2) ∧
        (m2.sym l).sphere.core p.1 = (m2.sym l).sphere.core p.2})
    (hflip : ∀ p,
      decide (0 < manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (m2.sym l).sphere (inv p).1.1)
        (sphereLocalCoreMap4D (m2.sym l).sphere (inv p).1.2)
        (sphereLocalCoord4D (inv p).1.1) (sphereLocalCoord4D (inv p).1.2)) =
      !(decide (0 < manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (m2.sym l).sphere p.1.1)
        (sphereLocalCoreMap4D (m2.sym l).sphere p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))))
    (p : {p : SphereS2 × SphereS2 | (l, p.1) ≠ (l, p.2) ∧
      (m2.sym l).sphere.core p.1 = (m2.sym l).sphere.core p.2}) :
    (inv p).1 ≠ (p.1.2, p.1.1) := by
  intro hsw
  have hf := hflip p
  have h1 : (inv p).1.1 = p.1.2 := congrArg Prod.fst hsw
  have h2 : (inv p).1.2 = p.1.1 := congrArg Prod.snd hsw
  rw [h1, h2] at hf
  have hEq : sphereLocalCoreMap4D (m2.sym l).sphere p.1.1 (sphereLocalCoord4D p.1.1) =
      sphereLocalCoreMap4D (m2.sym l).sphere p.1.2 (sphereLocalCoord4D p.1.2) := by
    unfold sphereLocalCoreMap4D
    rw [sphereLocalParam4D_sphereLocalCoord4D, sphereLocalParam4D_sphereLocalCoord4D,
      (m2.sym l).sphere.extMap_eq p.1.1 ⟨0, mem_closedBall_self zero_le_one⟩,
      (m2.sym l).sphere.extMap_eq p.1.2 ⟨0, mem_closedBall_self zero_le_one⟩]
    exact p.2.2
  rw [manifoldTransverseSign4D_swap P.orient hEq] at hf
  exact (Bool.eq_not_self _).mp hf

/-- **SURVIVED — `03B_SegmentDodging2D` satisfies `04A_FillUpgrade4D`'s exact convexity hypothesis**:
Given any finite `U ∩ W'` hit centers `X : Fin m → Euc 2` inside disjoint open balls
`ball (X i) (ρ i) ⊆ ball 0 (1/2)` with `U.core '' ball (X i) (ρ i)` avoiding `bodyObstacle_v4`,
`swarmV5FinalM3_exists_dodge_diffeo` yields `ψ : C(ClosedD2, ClosedD2)` matching `04A:523` verbatim
while moving every `ψ.symm (X i)` strictly off all `N` affine lines `segs j` (even if `X i ∈ segs j`
or `(segs j).1 = (segs j).2`). -/
theorem swarmV5FinalM3Attack_dodge_diffeo_04A_ready
    (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool)
    {m N : ℕ} (X : Fin m → Euc 2) (ρ : Fin m → ℝ)
    (hρ_pos : ∀ i, 0 < ρ i)
    (hsub_half : ∀ i, Metric.ball (X i) (ρ i) ⊆ Metric.ball (0 : Euc 2) (1 / 2))
    (hdisj : Pairwise fun i j => Disjoint (Metric.ball (X i) (ρ i)) (Metric.ball (X j) (ρ j)))
    (hObs : ∀ i (z : ClosedD2), z.1 ∈ Metric.ball (X i) (ρ i) →
      swarmV5FinalUCore fb k b z ∉ fb.B.S3.pkg.bodyObstacle_v4)
    (segs : Fin N → Euc 2 × Euc 2) :
    let W_dodge : Set ClosedD2 := {z : ClosedD2 | ∃ i : Fin m, z.1 ∈ Metric.ball (X i) (ρ i)}
    Disjoint (swarmV5FinalUCore fb k b '' W_dodge) fb.B.S3.pkg.bodyObstacle_v4 ∧
    ∃ (ψ : Euc 2 ≃ₜ Euc 2) (ψD : C(ClosedD2, ClosedD2)),
      ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ ψ.symm ∧
      (∀ z : ClosedD2, (ψD z).1 = ψ z.1) ∧
      (∀ u : Euc 2, (1 / 2 : ℝ) ≤ ‖u‖ → ψ u = u ∧ ψ.symm u = u) ∧
      (∀ z : ClosedD2, ψD z = z ∨ ∀ s : Set.Icc (0 : ℝ) 1, closedD2SegPath z (ψD z) s ∈ W_dodge) ∧
      (∀ i, ψ.symm (X i) ∈ Metric.ball (X i) (ρ i / 4) ∧
        ∀ j : Fin N, ∀ s : ℝ, ψ.symm (X i) ≠ (1 - s) • (segs j).1 + s • (segs j).2) := by
  intro W_dodge
  have hWd_av : Disjoint (swarmV5FinalUCore fb k b '' W_dodge) fb.B.S3.pkg.bodyObstacle_v4 := by
    rw [Set.disjoint_left]; rintro _ ⟨z, ⟨i, hi⟩, rfl⟩; exact hObs i z hi
  obtain ⟨ψ, hcd, hinv, hout, hin, hpts⟩ :=
    swarmV5FinalM3_exists_dodge_diffeo X ρ hρ_pos hdisj segs
  have hfix_half : ∀ u : Euc 2, (1 / 2 : ℝ) ≤ ‖u‖ → ψ u = u ∧ ψ.symm u = u := fun u hu =>
    hout u fun i => by
      by_contra hlt; push Not at hlt
      have := mem_ball_zero_iff.mp (hsub_half i (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hlt)))
      linarith
  have hmaps : ∀ z : ClosedD2, ψ z.1 ∈ ClosedD2 := fun z => by
    by_cases hall : ∀ i, ρ i ≤ ‖z.1 - X i‖
    · rw [(hout z.1 hall).1]; exact z.2
    · push Not at hall; obtain ⟨i, hi⟩ := hall
      have hbi : ψ z.1 ∈ Metric.ball (X i) (ρ i) :=
        (hin i z.1 (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hi))).1
      exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (hsub_half i hbi))
  let ψD : C(ClosedD2, ClosedD2) :=
    ⟨fun z => ⟨ψ z.1, hmaps z⟩, (ψ.continuous.comp continuous_subtype_val).subtype_mk hmaps⟩
  refine ⟨hWd_av, ψ, ψD, hcd, hinv, fun _ => rfl, hfix_half, fun z => ?_, hpts⟩
  by_cases hall : ∀ i, ρ i ≤ ‖z.1 - X i‖
  · left; exact Subtype.ext (hout z.1 hall).1
  · right; push Not at hall; obtain ⟨i, hi⟩ := hall
    have hz_in : z.1 ∈ Metric.ball (X i) (ρ i) :=
      Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hi)
    have hψz_in : (ψD z).1 ∈ Metric.ball (X i) (ρ i) := (hin i z.1 hz_in).1
    intro s
    exact ⟨i, convex_ball (X i) (ρ i) hz_in hψz_in (sub_nonneg.mpr s.2.2) s.2.1 (by ring)⟩

/-- Non-vacuity reference: `(fb, pre, m2 : SwarmV5FinalM2_A1 fb pre)` is unconditionally inhabited. -/
theorem swarmV5FinalM3Attack_uncond_nonvacuity
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    ∃ (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb),
      Nonempty (SwarmV5FinalM2_A1 fb pre) :=
  swarmV5Final_exists_base_m1_and_m2_A1 η_fill P A

end SurvivingVectorsA1

#print axioms swarmV5FinalM3Attack_hitIdx_finite
#print axioms swarmV5FinalM3Attack_D_cap_cases_frontier_subset
#print axioms swarmV5FinalM3Attack_strict_fiber_thin_violates_D_cap_cases
#print axioms swarmV5FinalM3Attack_dodge_diffeo_violates_D_cap_cases
#print axioms swarmV5FinalM3Attack_unthinned_gSphere_framing_hits_W'
#print axioms swarmV5FinalM3Attack_hit_on_sym_seg_blocks_undodged_eq
#print axioms swarmV5FinalM3Attack_pipeSet_avoid_bodyObs
#print axioms swarmV5FinalM3Attack_U_cap_small_fineFill
#print axioms swarmV5FinalM3Attack_isClosed_bodyObstacle_v4
#print axioms swarmV5FinalM3Attack_sym_self_pushoff_stability
#print axioms swarmV5FinalM3Attack_sym_sym_inv_no_swap
#print axioms swarmV5FinalM3Attack_dodge_diffeo_04A_ready
#print axioms swarmV5FinalM3Attack_uncond_nonvacuity

end Poincare4DModern.Core
