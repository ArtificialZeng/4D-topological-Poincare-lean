import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusClose3_04A_CapMoveAndPushOff
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_02A_ScaleAndGuideRoute4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Attack Module 03B: Zero-Cascade Depth-1 Simultaneous Fig. 15.9 Casson Push-Off
(`BKKPR15_16Stage4_SwarmP1AV6Attack_03B_Depth1CassonPushOff4D`)

Proves the **genuine 4D depth-1 zero-cascade simultaneous Fig. 15.9 push-off engine** powering
BKKPR Prop. 16.2 Round-1 (`Sub2.4`) and Round-2 (`Sub3.3`) cap separation across **arbitrary
infinite locally-finite cap and Whitney-disc families** on noncompact 4-manifolds `M`!

## Geometric Mechanism (Why Depth = 1, Zero Infinite Cascade)
Given a locally-finite family of **mutually crossing** immersed framed Whitney discs
`W : ι_W → FramedWhitneyDiscOnCollar4D` and a cap family `B₀ : ι_B → SmoothCap4D` hitting `W`
transversely away from `Z_W i` (which contains all pairwise Whitney crossings `W i ∩ W j`, `j ≠ i`):
- For each cap `D₀ = B₀ α`, compactness + local finiteness selects the **finite** subset `s_α` of
  Whitney discs `W i` meeting `Set.range D₀.disc.core`, while `K_far := ⋃_{j ∉ s_α} (W j).wCore '' parabLens2D`
  is closed and disjoint from `D₀`.
- Stepping across `i ∈ s_α` via `close3_push_one_cap_off_whitney_lower` (`Close3_04A:1272`) with:
  1. augmented obstacle `K_avoid_i := K_avoid ∪ K_far ∪ ⋃_{j ∈ s_α, j ≠ i} (W j).wCore '' parabLens2D`
     (so fingers created along `W i` NEVER hit ANY other `W j` — zero cascade!), and
  2. uniform open-ball `P_keep` guards around all hits `D₀ ∩ W j` (`j ≠ i`) (preserving
     `IsManifoldTransverseAt 4` for all future `j > i` verbatim!),
  eliminates **100%** of `B' α ∩ (W i).wCore '' parabLensInt2D` simultaneously for **ALL** `i : ι_W`!
- Support satisfies `range (B' α).framing ⊆ range (B₀ α).framing ∪ ⋃_{i hits B₀ α} ((U_nbhd i \ K_avoid) ∩ W_i.thickening)`,
  giving an **`N`-independent, single-`chainControlRadius _ 3` diameter bound**
  (`v6attack_depth1_push_one_cap_small` & `v6attack_depth1_push_lf_family_off_lf_whitney`)
  AND preserving **`LocallyFinite`** across infinite families (`v6attack_depth1_push_lf_preserving`)!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, zero active-writer imports.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Depth1Helpers

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma v6attack_lensEmbed_mem_parabLens4D {p : Euc 2} (hp : p ∈ parabLens2D) :
    (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ parabLens4D := by
  refine ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩

private lemma v6attack_lensEmbed_cont :
    Continuous (fun p : Euc 2 => (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i
    · exact continuous_const
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    · exact continuous_const)

lemma v6attack_wCore_continuousOn {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M}
    {ρ_c : ℝ} {Φ_col : Euc4 → M} (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col) :
    ContinuousOn W.wCore parabLens2D :=
  W.contMDiffOn_Ψ.continuousOn.comp v6attack_lensEmbed_cont.continuousOn fun _ hp =>
    Metric.self_subset_thickening W.hrW_pos _ (v6attack_lensEmbed_mem_parabLens4D hp)

lemma v6attack_wCore_isCompact {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M}
    {ρ_c : ℝ} {Φ_col : Euc4 → M} (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col) :
    IsCompact (W.wCore '' parabLens2D) :=
  isCompact_parabLens2D.image_of_continuousOn (v6attack_wCore_continuousOn W)

lemma v6attack_wCore_mem_thickening {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M}
    {ρ_c : ℝ} {Φ_col : Euc4 → M} (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    {p : Euc 2} (hp : p ∈ parabLens2D) :
    W.wCore p ∈ W.Ψ_W '' Metric.thickening W.r_W parabLens4D :=
  ⟨_, Metric.self_subset_thickening W.hrW_pos _ (v6attack_lensEmbed_mem_parabLens4D hp), rfl⟩

lemma v6attack_parabLensInt2D_sub {p : Euc 2} (hp : p ∈ parabLensInt2D) : p ∈ parabLens2D :=
  ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩

lemma v6attack_discCoreMap4D_eq_core {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (u : ClosedD2) :
    discCoreMap4D C.disc u.1 = C.disc.core u := by
  change C.disc.extMap (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) =
    C.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)
  exact C.disc.extMap_eq _

/-- Local-equality transfer of `IsManifoldTransverseAt 4` when two smooth caps agree on a
closed ball around an interior hit `u₀` (`‖u₀‖ < 1`). -/
lemma v6attack_transv_congr_of_core_eqOn_closedBall
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {D₁ D₂ : SmoothCap4D b}
    {α : Euc 2 → M} {p : Euc 2} {u₀ : ClosedD2} {ε : ℝ}
    (hε : 0 < ε) (hu₀ : ‖(u₀ : Euc 2)‖ < 1)
    (heq : ∀ u : ClosedD2, u.1 ∈ Metric.closedBall u₀.1 ε → D₂.disc.core u = D₁.disc.core u)
    (htr : IsManifoldTransverseAt 4 α (discCoreMap4D D₁.disc) p u₀.1) :
    IsManifoldTransverseAt 4 α (discCoreMap4D D₂.disc) p u₀.1 := by
  intro hhit
  let δ : ℝ := min ε (1 - ‖(u₀ : Euc 2)‖)
  have hδ : 0 < δ := lt_min hε (by linarith)
  have hev : discCoreMap4D D₂.disc =ᶠ[𝓝 u₀.1] discCoreMap4D D₁.disc := by
    filter_upwards [Metric.ball_mem_nhds u₀.1 hδ] with v hv
    have hv_norm : ‖v‖ ≤ 1 := by
      have hd : dist v u₀.1 < 1 - ‖u₀.1‖ := lt_of_lt_of_le (Metric.mem_ball.mp hv) (min_le_right _ _)
      have htri := norm_sub_norm_le v u₀.1
      rw [← dist_eq_norm] at htri; linarith
    have hv_cb : v ∈ Metric.closedBall u₀.1 ε :=
      Metric.mem_closedBall.mpr (le_trans (Metric.mem_ball.mp hv).le (min_le_left _ _))
    let vc : ClosedD2 := ⟨v, mem_closedBall_zero_iff.mpr hv_norm⟩
    rw [v6attack_discCoreMap4D_eq_core D₂ vc, v6attack_discCoreMap4D_eq_core D₁ vc]
    exact heq vc hv_cb
  have hhit₁ : α p = discCoreMap4D D₁.disc u₀.1 := hhit.trans hev.self_of_nhds
  have hfd : fderiv ℝ (chartAt Euc4 (α p) ∘ discCoreMap4D D₂.disc) u₀.1 =
      fderiv ℝ (chartAt Euc4 (α p) ∘ discCoreMap4D D₁.disc) u₀.1 :=
    (hev.fun_comp (chartAt Euc4 (α p))).fderiv_eq
  dsimp only [IsManifoldTransverseAt] at htr ⊢
  rw [hfd]
  exact htr hhit₁

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Single-`chainControlRadius _ 3` star diameter bound: if `S` lies in `S₀ ∪ ⋃ i, T i` where
every `T i` actually intersects `S₀` and both `S₀` and every `T i` fit inside `chain3 η_out`,
then `S` fits inside `η_out` — **completely independent of the number of pieces `ι_T`**! -/
theorem v6attack_star_union_hasControlDiameter
    {ι_T : Type*} {r : M → HalfLine} {η_in η_ball η_out : ControlRadius}
    (hη_in : ∀ t, η_in t ≤ chainControlRadius η_out 3 (by omega) t)
    (hη_ball : ∀ t, η_ball t ≤ chainControlRadius η_out 3 (by omega) t)
    {S S₀ : Set M} {T : ι_T → Set M}
    (hSub : S ⊆ S₀ ∪ ⋃ i : ι_T, T i)
    (hS₀_small : HasControlDiameter r η_in S₀)
    (hT_small : ∀ i : ι_T, HasControlDiameter r η_ball (T i))
    (hT_meets : ∀ i : ι_T, (S₀ ∩ T i).Nonempty) :
    HasControlDiameter r η_out S := by
  classical
  have hAnchor : ∀ x : S, ∃ y ∈ S₀, x.1 = y ∨
      ∃ T_i : Set M, y ∈ T_i ∧ x.1 ∈ T_i ∧ HasControlDiameter r η_ball T_i := by
    intro ⟨x, hx⟩
    rcases hSub hx with hx0 | hxT
    · exact ⟨x, hx0, Or.inl rfl⟩
    · rcases Set.mem_iUnion.mp hxT with ⟨i, hxi⟩
      obtain ⟨y, hy0, hyi⟩ := hT_meets i
      exact ⟨y, hy0, Or.inr ⟨T i, hyi, hxi, hT_small i⟩⟩
  let anc : S → M := fun x => Classical.choose (hAnchor x)
  have hanc_mem (x : S) : anc x ∈ S₀ := (Classical.choose_spec (hAnchor x)).1
  have hanc_rel (x : S) : x.1 = anc x ∨
      ∃ T_i : Set M, anc x ∈ T_i ∧ x.1 ∈ T_i ∧ HasControlDiameter r η_ball T_i :=
    (Classical.choose_spec (hAnchor x)).2
  have hRng : HasControlDiameter r η_out (Set.range (Subtype.val : S → M)) :=
    v6attack_hasControlDiameter_of_chain3_rel hη_in hη_ball
      (hS₀_small.mono fun _ ⟨x, hx⟩ => hx ▸ hanc_mem x) hanc_rel
  simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hRng

private lemma v6attack_exists_pos_min_finset {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 < f a) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ∀ a ∈ s, ε ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1 / 4, by norm_num, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert a s ha ih =>
    obtain ⟨ε, hε0, hε4, hεs⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a s)
    refine ⟨min ε (f a), lt_min hε0 hfa, (min_le_left _ _).trans hε4, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hεs b hbs)

end Depth1Helpers

section Depth1BatchPushOff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
/-- **Depth-1 Zero-Cascade Simultaneous Fig. 15.9 Push-Off (Single Cap off Finite Crossing Batch)**:
Pushes `D₀ : SmoothCap4D b_D` simultaneously off `N` **mutually intersecting** immersed framed
Whitney discs `W : Fin N → FramedWhitneyDiscOnCollar4D` using `close3_push_one_cap_off_whitney_lower`,
creating **ZERO** new intersections with ANY `W j` (`j ≠ i`), preserving `{1/2 ≤ ‖u‖}` core and
`P_keep`, avoiding `K_avoid`, and enlarging `Set.range D₀.disc.framing` ONLY by the thickenings of
those `W i` that **actually intersect `D₀`** (depth = 1, zero cascade!). -/
theorem v6attack_depth1_push_one_cap_off_whitney_batch
    {r : M → HalfLine} {N : ℕ} {δ_W : Fin N → ControlRadius} {K_fill K_D : Set M}
    {ρ_c : Fin N → ℝ} {Φ_col : Fin N → Euc4 → M}
    (W : ∀ i : Fin N, FramedWhitneyDiscOnCollar4D r (δ_W i) K_fill (ρ_c i) (Φ_col i))
    (hρc0 : ∀ i, 0 < ρ_c i) (hρc1 : ∀ i, ρ_c i < 1 / 4)
    (hΦ_inj : ∀ i, Set.InjOn (Φ_col i) (Metric.thickening (ρ_c i) parabLensBdry4D))
    (orient : SmoothOrientation4D M)
    {b_D : FramedDiskBoundary M K_D} (D₀ : SmoothCap4D b_D)
    (hKD_cl : IsClosed K_D)
    {Z_W : Fin N → Set (Euc 2)} (hZ_fin : ∀ i, (Z_W i).Finite)
    (hKD_disj_W : ∀ i, ∀ p ∈ parabLens2D, (W i).wCore p ∈ K_D → p ∈ Z_W i)
    {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    (hBdy_sub_K : Set.range b_D.map ⊆ K_avoid)
    (hK_disj_W : ∀ i, ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 → (W i).wCore p ∈ K_avoid → p ∈ Z_W i)
    (hW_cross : ∀ i j : Fin N, i ≠ j → ∀ p ∈ parabLens2D,
      (W i).wCore p ∈ (W j).wCore '' parabLens2D → p ∈ Z_W i)
    (hF_disj_W : ∀ i, ∀ p ∈ parabLensInt2D, ∀ q : Euc 2,
      |q 0| ≤ 1 + (W i).r_top / 8 → |q 1| ≤ (W i).r_top / 8 →
      (W i).wCore p = Φ_col i (parabSheetF q) → p ∈ Z_W i)
    {U_nbhd : Fin N → Set M} (hU_open : ∀ i, IsOpen (U_nbhd i))
    (hU_cov_W : ∀ i, ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 → p ∉ Z_W i → (W i).wCore p ∈ U_nbhd i)
    {P_keep : Set (Euc 2)} (hPkeep_cl : IsClosed P_keep)
    (hPkeep_disj_hits : ∀ i (u : ClosedD2), u.1 ∈ P_keep →
      ∀ p ∈ parabLensInt2D, D₀.disc.core u ≠ (W i).wCore p)
    (hHits_fin : ∀ i, {u : ClosedD2 | ∃ p ∈ parabLensInt2D, D₀.disc.core u = (W i).wCore p}.Finite)
    (hHits_good : ∀ i (u : ClosedD2), ∀ p ∈ parabLensInt2D, D₀.disc.core u = (W i).wCore p →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ p ∉ Z_W i ∧
      (∀ p' ∈ parabLens2D, p' ≠ p → (W i).wCore p' ≠ (W i).wCore p) ∧
      (∀ u' : ClosedD2, D₀.disc.core u' = (W i).wCore p → u' = u) ∧
      IsManifoldTransverseAt 4 (W i).wCore (discCoreMap4D D₀.disc) p u.1) :
    let H (i : Fin N) : Set ClosedD2 :=
      {u : ClosedD2 | ∃ p ∈ parabLensInt2D, D₀.disc.core u = (W i).wCore p}
    ∃ D' : SmoothCap4D b_D,
      (∀ u : ClosedD2, 1 / 2 ≤ ‖(u : Euc 2)‖ → D'.disc.core u = D₀.disc.core u) ∧
      (∀ u : ClosedD2, u.1 ∈ P_keep → D'.disc.core u = D₀.disc.core u) ∧
      (∀ u : ClosedD2, D'.disc.core u = D₀.disc.core u ∨
        ∃ i : Fin N, (H i).Nonempty ∧
          D'.disc.core u ∈ U_nbhd i ∧
          D'.disc.core u ∉ K_avoid ∧
          D'.disc.core u ∈ (W i).Ψ_W '' Metric.thickening (W i).r_W parabLens4D) ∧
      Set.range D'.disc.framing ⊆ Set.range D₀.disc.framing ∪
        ⋃ i : {i : Fin N // (H i).Nonempty},
          ((U_nbhd i.1 \ K_avoid) ∩ ((W i.1).Ψ_W '' Metric.thickening (W i.1).r_W parabLens4D)) ∧
      (∀ i : Fin N, ∀ p ∈ parabLensInt2D, ∀ u : ClosedD2, D'.disc.core u ≠ (W i).wCore p) := by
  classical
  intro H
  have hW_cl (j : Fin N) : IsClosed ((W j).wCore '' parabLens2D) :=
    (v6attack_wCore_isCompact (W j)).isClosed
  -- Uniform guard radius `ε_g > 0`: for every `i ≠ j` and `u ∈ H j`, `closedBall u.1 ε_g` misses
  -- `D₀.disc.core ⁻¹' ((W i).wCore '' parabLens2D)` (preserving local smooth germs & transversality!).
  let allTriples : Finset (Fin N × Fin N × ClosedD2) :=
    Finset.univ.biUnion fun i =>
      (Finset.univ.filter fun j => j ≠ i).biUnion fun j =>
        ((hHits_fin j).toFinset).image fun u => (i, j, u)
  have hTri_rad : ∀ t ∈ allTriples, ∃ δ : ℝ, 0 < δ ∧
      ∀ v : ClosedD2, v.1 ∈ Metric.closedBall t.2.2.1 δ →
        D₀.disc.core v ∉ (W t.1).wCore '' parabLens2D := by
    intro ⟨i, j, u⟩ ht
    rcases Finset.mem_biUnion.mp ht with ⟨i', -, ht1⟩
    rcases Finset.mem_biUnion.mp ht1 with ⟨j', hj', ht2⟩
    rcases Finset.mem_image.mp ht2 with ⟨u', hu', heq⟩
    have hi : i' = i := congrArg Prod.fst heq
    have hj : j' = j := congrArg (fun x => x.2.1) heq
    have hu : u' = u := congrArg (fun x => x.2.2) heq
    rw [← hi, ← hj, ← hu]
    have hji : j' ≠ i' := (Finset.mem_filter.mp hj').2
    obtain ⟨q, hq_int, hqu⟩ := (hHits_fin j').mem_toFinset.mp hu'
    have hnot : D₀.disc.core u' ∉ (W i').wCore '' parabLens2D := fun hmem =>
      (hHits_good j' u' q hq_int hqu).2.1
        (hW_cross j' i' hji q (v6attack_parabLensInt2D_sub hq_int) (hqu ▸ hmem))
    have hopen : IsOpen (D₀.disc.core ⁻¹' ((W i').wCore '' parabLens2D)ᶜ) :=
      (hW_cl i').isOpen_compl.preimage D₀.disc.core.continuous
    obtain ⟨δ, hδ0, hball⟩ := Metric.isOpen_iff.mp hopen u' hnot
    refine ⟨δ / 2, half_pos hδ0, fun v hv => hball ?_⟩
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hv) (by linarith))
  choose δ_fn hδ_pos hδ_clear using fun t : {t // t ∈ allTriples} => hTri_rad t.1 t.2
  obtain ⟨ε_g, hεg0, -, hεg_le⟩ :=
    v6attack_exists_pos_min_finset allTriples.attach (fun t => δ_fn t) (fun t _ => hδ_pos t)
  have hGuard_clear : ∀ (i j : Fin N), j ≠ i → ∀ u ∈ H j, ∀ v : ClosedD2,
      v.1 ∈ Metric.closedBall u.1 ε_g → D₀.disc.core v ∉ (W i).wCore '' parabLens2D := by
    intro i j hji u hu v hv
    have hmem : (i, j, u) ∈ allTriples :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩,
          Finset.mem_image.mpr ⟨u, (hHits_fin j).mem_toFinset.mpr hu, rfl⟩⟩⟩
    have hle : ε_g ≤ δ_fn ⟨(i, j, u), hmem⟩ := hεg_le _ (Finset.mem_attach _ _)
    exact hδ_clear ⟨(i, j, u), hmem⟩ v (Metric.closedBall_subset_closedBall hle hv)
  -- Prefix induction over `k ≤ N`.
  let E_i (i : Fin N) : Set M :=
    (U_nbhd i \ K_avoid) ∩ ((W i).Ψ_W '' Metric.thickening (W i).r_W parabLens4D)
  suffices hInd : ∀ k : ℕ, k ≤ N →
      ∃ D : SmoothCap4D b_D,
        (∀ u : ClosedD2, 1 / 2 ≤ ‖(u : Euc 2)‖ → D.disc.core u = D₀.disc.core u) ∧
        (∀ u : ClosedD2, u.1 ∈ P_keep → D.disc.core u = D₀.disc.core u) ∧
        (∀ (j : Fin N), k ≤ j.1 → ∀ u ∈ H j, ∀ v : ClosedD2,
          v.1 ∈ Metric.closedBall u.1 ε_g → D.disc.core v = D₀.disc.core v) ∧
        (∀ u : ClosedD2, D.disc.core u = D₀.disc.core u ∨
          ∃ i : Fin N, i.1 < k ∧ (H i).Nonempty ∧
            D.disc.core u ∈ U_nbhd i ∧
            D.disc.core u ∉ K_avoid ∧
            (∀ j : Fin N, j ≠ i → D.disc.core u ∉ (W j).wCore '' parabLens2D) ∧
            D.disc.core u ∈ (W i).Ψ_W '' Metric.thickening (W i).r_W parabLens4D) ∧
        Set.range D.disc.framing ⊆ Set.range D₀.disc.framing ∪
          ⋃ i : {i : Fin N // i.1 < k ∧ (H i).Nonempty}, E_i i.1 ∧
        (∀ i : Fin N, i.1 < k → ∀ p ∈ parabLensInt2D, ∀ u : ClosedD2,
          D.disc.core u ≠ (W i).wCore p) by
    obtain ⟨D', hhalf, hpk, -, hmov, hfr, hclr⟩ := hInd N le_rfl
    refine ⟨D', hhalf, hpk, fun u => (hmov u).imp_right fun ⟨i, _, hne, h2, h3, _, h5⟩ =>
        ⟨i, hne, h2, h3, h5⟩,
      hfr.trans (union_subset_union_right _ fun _ hx => by
        rcases Set.mem_iUnion.mp hx with ⟨⟨i, _, hne⟩, hi⟩
        exact Set.mem_iUnion.mpr ⟨⟨i, hne⟩, hi⟩),
      fun i => hclr i i.2⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨D₀, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ => Or.inl rfl,
      subset_union_left, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hkN
    obtain ⟨D, hhalf, hpk, hguard, hmov, hfr, hclr⟩ := ih (Nat.le_of_succ_le hkN)
    let i : Fin N := ⟨k, hkN⟩
    -- Helper: at step `i`, `D.disc.core v ∈ (W i).wCore '' parabLens2D` implies `D.disc.core v = D₀.disc.core v`.
    have hUnmoved_on_Wi : ∀ v : ClosedD2, D.disc.core v ∈ (W i).wCore '' parabLens2D →
        D.disc.core v = D₀.disc.core v := by
      intro v hv
      rcases hmov v with heq | ⟨l, hlk, -, -, -, hnoW, -⟩
      · exact heq
      · exact absurd hv (hnoW i (fun h => Nat.ne_of_lt hlk (congrArg Fin.val h).symm))
    by_cases hHne : (H i).Nonempty
    · let K_av_i : Set M :=
        K_avoid ∪ ⋃ j : {j : Fin N // j ≠ i}, (W j.1).wCore '' parabLens2D
      have hKav_cl : IsClosed K_av_i :=
        hK_cl.union (isClosed_iUnion_of_finite fun j => hW_cl j.1)
      let P_i : Set (Euc 2) :=
        P_keep ∪ ⋃ j : {j : Fin N // j ≠ i},
          ⋃ u : {u : ClosedD2 // u ∈ (hHits_fin j.1).toFinset}, Metric.closedBall u.1.1 ε_g
      have hPi_cl : IsClosed P_i :=
        hPkeep_cl.union (isClosed_iUnion_of_finite fun _ =>
          isClosed_iUnion_of_finite fun _ => Metric.isClosed_closedBall)
      have hPi_disj : ∀ u : ClosedD2, u.1 ∈ P_i → ∀ p ∈ parabLensInt2D, D.disc.core u ≠ (W i).wCore p := by
        intro u hu p hp hEq
        have hu0 : D₀.disc.core u = (W i).wCore p :=
          (hUnmoved_on_Wi u ⟨p, v6attack_parabLensInt2D_sub hp, hEq.symm⟩).symm.trans hEq
        rcases hu with hpk_u | hgu
        · exact hPkeep_disj_hits i u hpk_u p hp hu0
        · rcases Set.mem_iUnion.mp hgu with ⟨⟨j, hji⟩, hju⟩
          rcases Set.mem_iUnion.mp hju with ⟨⟨u₀, hu₀⟩, hv_cb⟩
          exact hGuard_clear i j hji u₀ ((hHits_fin j).mem_toFinset.mp hu₀) u hv_cb
            ⟨p, v6attack_parabLensInt2D_sub hp, hu0.symm⟩
      have hHits_sub : {u : ClosedD2 | ∃ p ∈ parabLensInt2D, D.disc.core u = (W i).wCore p} ⊆ H i := by
        rintro u ⟨p, hp, hEq⟩
        exact ⟨p, hp, (hUnmoved_on_Wi u ⟨p, v6attack_parabLensInt2D_sub hp, hEq.symm⟩).symm.trans hEq⟩
      obtain ⟨D', h1, h2, h3, h4, h5⟩ := close3_push_one_cap_off_whitney_lower
        (W i) (hρc0 i) (hρc1 i) (hΦ_inj i) orient D hKD_cl (hZ_fin i) (hKD_disj_W i)
        hKav_cl (hBdy_sub_K.trans subset_union_left)
        (fun p hp hlt hmem => by
          rcases hmem with hK | hW
          · exact hK_disj_W i p hp hlt hK
          · rcases Set.mem_iUnion.mp hW with ⟨⟨j, hji⟩, hj⟩
            exact hW_cross i j hji.symm p hp hj)
        (hF_disj_W i) (hU_open i) (hU_cov_W i) hPi_cl hPi_disj
        ((hHits_fin i).subset hHits_sub)
        (fun u p hp hEq => by
          have hu0 : D₀.disc.core u = (W i).wCore p :=
            (hUnmoved_on_Wi u ⟨p, v6attack_parabLensInt2D_sub hp, hEq.symm⟩).symm.trans hEq
          obtain ⟨hnorm, hpZ, huniqW, huniqD0, htr0⟩ := hHits_good i u p hp hu0
          refine ⟨hnorm, hpZ, huniqW, fun u' hu' => ?_, ?_⟩
          · exact huniqD0 u' ((hUnmoved_on_Wi u' ⟨p, v6attack_parabLensInt2D_sub hp, hu'.symm⟩).symm.trans hu')
          · exact v6attack_transv_congr_of_core_eqOn_closedBall hεg0 (by linarith)
              (hguard i le_rfl u ⟨p, hp, hu0⟩) htr0)
      refine ⟨D',
        fun u hu => (h1 u hu).trans (hhalf u hu),
        fun u hu => (h2 u (Or.inl hu)).trans (hpk u hu),
        fun j hkj u hu v hv => ?_,
        fun u => ?_,
        ?_,
        fun j hj p hp u => ?_⟩
      · have hji : j ≠ i := fun h => by have := congrArg Fin.val h; dsimp only [i] at this; omega
        have hvP : v.1 ∈ P_i := Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hji⟩,
          Set.mem_iUnion.mpr ⟨⟨u, (hHits_fin j).mem_toFinset.mpr hu⟩, hv⟩⟩)
        exact (h2 v hvP).trans (hguard j (Nat.le_of_succ_le hkj) u hu v hv)
      · rcases h3 u with hsame | ⟨-, hD'u, hD'noK, hD'th⟩
        · rw [hsame]
          exact (hmov u).imp_right fun ⟨l, hlk, hne, a2, a3, a4, a5⟩ =>
            ⟨l, Nat.lt_succ_of_lt hlk, hne, a2, a3, a4, a5⟩
        · exact Or.inr ⟨i, Nat.lt_succ_self k, hHne, hD'u,
            fun h => hD'noK (Or.inl h),
            fun j hji h => hD'noK (Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, h⟩)),
            hD'th⟩
      · refine h4.trans (union_subset ?_ ?_)
        · exact hfr.trans (union_subset_union_right _ fun _ hx => by
            rcases Set.mem_iUnion.mp hx with ⟨⟨l, hlk, hne⟩, hl⟩
            exact Set.mem_iUnion.mpr ⟨⟨l, Nat.lt_succ_of_lt hlk, hne⟩, hl⟩)
        · intro x ⟨⟨hxU, hxnoK⟩, hxth⟩
          exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i, Nat.lt_succ_self k, hHne⟩,
            ⟨⟨hxU, fun h => hxnoK (Or.inl h)⟩, hxth⟩⟩)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · rcases h3 u with hsame | ⟨-, -, hD'noK, -⟩
          · rw [hsame]; exact hclr j hlt p hp u
          · intro hEq
            have hji : j ≠ i := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
            exact hD'noK (Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hji⟩,
              ⟨p, v6attack_parabLensInt2D_sub hp, hEq.symm⟩⟩))
        · have hjeq : j = i := Fin.ext heq
          subst hjeq; exact h5 p hp u
    · -- `H i = ∅`: no hits with `W i`, skip without touching `D`!
      refine ⟨D, hhalf, hpk, fun j hkj => hguard j (Nat.le_of_succ_le hkj),
        fun u => (hmov u).imp_right fun ⟨l, hlk, hne, a2, a3, a4, a5⟩ =>
          ⟨l, Nat.lt_succ_of_lt hlk, hne, a2, a3, a4, a5⟩,
        hfr.trans (union_subset_union_right _ fun _ hx => by
          rcases Set.mem_iUnion.mp hx with ⟨⟨l, hlk, hne⟩, hl⟩
          exact Set.mem_iUnion.mpr ⟨⟨l, Nat.lt_succ_of_lt hlk, hne⟩, hl⟩),
        fun j hj p hp u hEq => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact hclr j hlt p hp u hEq
      · have hjeq : j = i := Fin.ext heq; subst hjeq
        exact hHne ⟨u, p, hp, (hUnmoved_on_Wi u ⟨p, v6attack_parabLensInt2D_sub hp, hEq.symm⟩).symm.trans hEq⟩

omit [SecondCountableTopology M] in
/-- **Uniform `N`-Independent Single-`chainControlRadius _ 3` Diameter Control**:
If `D₀` and every `W i` (`i : ι_W`) satisfy `chain3 η_out`, any cap `D'` supported in
`range D₀.framing ∪ ⋃_{i hits D₀} W_i.thickening` satisfies `HasControlDiameter r η_out`! -/
theorem v6attack_depth1_push_cap_small
    {ι_W : Type*} {r : M → HalfLine} {η_in η_W η_out : ControlRadius}
    (hη_in : ∀ t, η_in t ≤ chainControlRadius η_out 3 (by omega) t)
    (hη_W : ∀ t, η_W t ≤ chainControlRadius η_out 3 (by omega) t)
    {δ_W : ι_W → ControlRadius} (hδ_le : ∀ i t, δ_W i t ≤ η_W t)
    {K_fill K_D : Set M} {ρ_c : ι_W → ℝ} {Φ_col : ι_W → Euc4 → M}
    (W : ∀ i : ι_W, FramedWhitneyDiscOnCollar4D r (δ_W i) K_fill (ρ_c i) (Φ_col i))
    {b_D : FramedDiskBoundary M K_D} (D₀ D' : SmoothCap4D b_D)
    (hD₀_small : HasControlDiameter r η_in (Set.range D₀.disc.framing))
    (hSub : Set.range D'.disc.framing ⊆ Set.range D₀.disc.framing ∪
      ⋃ i : {i : ι_W // {u : ClosedD2 | ∃ p ∈ parabLensInt2D, D₀.disc.core u = (W i).wCore p}.Nonempty},
        ((W i.1).Ψ_W '' Metric.thickening (W i.1).r_W parabLens4D)) :
    HasControlDiameter r η_out (Set.range D'.disc.framing) :=
  v6attack_star_union_hasControlDiameter hη_in hη_W hSub hD₀_small
    (fun i => hasControlDiameter_mono_radius (hδ_le i.1) (W i.1).small)
    (fun i => by
      obtain ⟨u, p, hp, hEq⟩ := i.2
      exact ⟨D₀.disc.core u, D₀.disc.range_core_subset ⟨u, rfl⟩,
        hEq ▸ v6attack_wCore_mem_thickening (W i.1) (v6attack_parabLensInt2D_sub hp)⟩)

omit [SecondCountableTopology M] in
/-- **Infinite Locally-Finite Depth-1 Zero-Cascade Simultaneous Fig. 15.9 Push-Off**:
Given an ARBITRARY (possibly infinite) cap family `B₀ : ∀ α : ι_B, SmoothCap4D (b_B α)` and an
ARBITRARY (possibly infinite) **locally-finite** family of **mutually crossing** immersed framed
Whitney discs `W : ∀ i : ι_W, FramedWhitneyDiscOnCollar4D` on a noncompact 4-manifold `M`:
produces updated smooth caps `B' α : SmoothCap4D (b_B α)` simultaneously satisfying:
1. `{1/2 ≤ ‖u‖}` core and `P_keep α` fixed pointwise on every cap,
2. **100% core disjointness** `(B' α).disc.core u ≠ (W i).wCore p` for ALL `α : ι_B`, ALL `i : ι_W`,
   ALL `p ∈ parabLensInt2D`,
3. Depth-1 support inside `range (B₀ α).framing ∪ ⋃_{i hits B₀ α} ((U_nbhd i \ K_avoid) ∩ W_i.thickening)`,
4. Single-`chainControlRadius _ 3` diameter control `HasControlDiameter r η_out (range (B' α).framing)`,
5. **`LocallyFinite` preservation** when `B₀` and `W.thickening` are locally finite! -/
theorem v6attack_depth1_push_lf_family_off_lf_whitney
    {ι_B ι_W : Type*} {r : M → HalfLine} {η_in η_W η_out : ControlRadius}
    (hη_in : ∀ t, η_in t ≤ chainControlRadius η_out 3 (by omega) t)
    (hη_W : ∀ t, η_W t ≤ chainControlRadius η_out 3 (by omega) t)
    {δ_W : ι_W → ControlRadius} (hδ_le : ∀ i t, δ_W i t ≤ η_W t)
    {K_fill K_obs : Set M} {ρ_c : ι_W → ℝ} {Φ_col : ι_W → Euc4 → M}
    (W : ∀ i : ι_W, FramedWhitneyDiscOnCollar4D r (δ_W i) K_fill (ρ_c i) (Φ_col i))
    (hW_lf : LocallyFinite fun i : ι_W => (W i).wCore '' parabLens2D)
    (hW_th_lf : LocallyFinite fun i : ι_W => (W i).Ψ_W '' Metric.thickening (W i).r_W parabLens4D)
    (hρc0 : ∀ i, 0 < ρ_c i) (hρc1 : ∀ i, ρ_c i < 1 / 4)
    (hΦ_inj : ∀ i, Set.InjOn (Φ_col i) (Metric.thickening (ρ_c i) parabLensBdry4D))
    (orient : SmoothOrientation4D M)
    {b_B : ι_B → FramedDiskBoundary M K_obs}
    (B₀ : ∀ α : ι_B, SmoothCap4D (b_B α))
    (hB₀_small : ∀ α, HasControlDiameter r η_in (Set.range (B₀ α).disc.framing))
    (hB₀_lf : LocallyFinite fun α : ι_B => Set.range (B₀ α).disc.framing)
    (hKobs_cl : IsClosed K_obs)
    {Z_W : ι_W → Set (Euc 2)} (hZ_fin : ∀ i, (Z_W i).Finite)
    (hKobs_disj_W : ∀ i, ∀ p ∈ parabLens2D, (W i).wCore p ∈ K_obs → p ∈ Z_W i)
    {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    (hBdy_sub_K : ∀ α, Set.range (b_B α).map ⊆ K_avoid)
    (hK_disj_W : ∀ i, ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 → (W i).wCore p ∈ K_avoid → p ∈ Z_W i)
    (hW_cross : ∀ i j : ι_W, i ≠ j → ∀ p ∈ parabLens2D,
      (W i).wCore p ∈ (W j).wCore '' parabLens2D → p ∈ Z_W i)
    (hF_disj_W : ∀ i, ∀ p ∈ parabLensInt2D, ∀ q : Euc 2,
      |q 0| ≤ 1 + (W i).r_top / 8 → |q 1| ≤ (W i).r_top / 8 →
      (W i).wCore p = Φ_col i (parabSheetF q) → p ∈ Z_W i)
    {U_nbhd : ι_W → Set M} (hU_open : ∀ i, IsOpen (U_nbhd i))
    (hU_cov_W : ∀ i, ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 → p ∉ Z_W i → (W i).wCore p ∈ U_nbhd i)
    {P_keep : ι_B → Set (Euc 2)} (hPkeep_cl : ∀ α, IsClosed (P_keep α))
    (hPkeep_disj_hits : ∀ α i (u : ClosedD2), u.1 ∈ P_keep α →
      ∀ p ∈ parabLensInt2D, (B₀ α).disc.core u ≠ (W i).wCore p)
    (hHits_fin : ∀ α i, {u : ClosedD2 | ∃ p ∈ parabLensInt2D, (B₀ α).disc.core u = (W i).wCore p}.Finite)
    (hHits_good : ∀ α i (u : ClosedD2), ∀ p ∈ parabLensInt2D, (B₀ α).disc.core u = (W i).wCore p →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ p ∉ Z_W i ∧
      (∀ p' ∈ parabLens2D, p' ≠ p → (W i).wCore p' ≠ (W i).wCore p) ∧
      (∀ u' : ClosedD2, (B₀ α).disc.core u' = (W i).wCore p → u' = u) ∧
      IsManifoldTransverseAt 4 (W i).wCore (discCoreMap4D (B₀ α).disc) p u.1) :
    ∃ B' : ∀ α : ι_B, SmoothCap4D (b_B α),
      (∀ α (u : ClosedD2), 1 / 2 ≤ ‖(u : Euc 2)‖ → (B' α).disc.core u = (B₀ α).disc.core u) ∧
      (∀ α (u : ClosedD2), u.1 ∈ P_keep α → (B' α).disc.core u = (B₀ α).disc.core u) ∧
      (∀ α (i : ι_W), ∀ p ∈ parabLensInt2D, ∀ u : ClosedD2, (B' α).disc.core u ≠ (W i).wCore p) ∧
      (∀ α, Set.range (B' α).disc.framing ⊆ Set.range (B₀ α).disc.framing ∪
        ⋃ i : {i : ι_W // {u : ClosedD2 | ∃ p ∈ parabLensInt2D, (B₀ α).disc.core u = (W i).wCore p}.Nonempty},
          ((U_nbhd i.1 \ K_avoid) ∩ ((W i.1).Ψ_W '' Metric.thickening (W i.1).r_W parabLens4D))) ∧
      (∀ α, HasControlDiameter r η_out (Set.range (B' α).disc.framing)) ∧
      LocallyFinite (fun α : ι_B => Set.range (B' α).disc.framing) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let H (α : ι_B) (i : ι_W) : Set ClosedD2 :=
    {u : ClosedD2 | ∃ p ∈ parabLensInt2D, (B₀ α).disc.core u = (W i).wCore p}
  have hEach : ∀ α : ι_B, ∃ D' : SmoothCap4D (b_B α),
      (∀ u : ClosedD2, 1 / 2 ≤ ‖(u : Euc 2)‖ → D'.disc.core u = (B₀ α).disc.core u) ∧
      (∀ u : ClosedD2, u.1 ∈ P_keep α → D'.disc.core u = (B₀ α).disc.core u) ∧
      (∀ i : ι_W, ∀ p ∈ parabLensInt2D, ∀ u : ClosedD2, D'.disc.core u ≠ (W i).wCore p) ∧
      Set.range D'.disc.framing ⊆ Set.range (B₀ α).disc.framing ∪
        ⋃ i : {i : ι_W // (H α i).Nonempty},
          ((U_nbhd i.1 \ K_avoid) ∩ ((W i.1).Ψ_W '' Metric.thickening (W i.1).r_W parabLens4D)) := by
    intro α
    have hCore_cpt : IsCompact (Set.range (B₀ α).disc.core) := isCompact_range (B₀ α).disc.core.continuous
    have hAct_fin : {i : ι_W | ((W i).wCore '' parabLens2D ∩ Set.range (B₀ α).disc.core).Nonempty}.Finite :=
      hW_lf.finite_nonempty_inter_compact hCore_cpt
    let s : Finset ι_W := hAct_fin.toFinset
    let e : Fin s.card ≃ {i : ι_W // i ∈ s} := s.equivFin.symm
    let idx : Fin s.card → ι_W := fun k => (e k).1
    have hidx_inj : Function.Injective idx := fun a b h => e.injective (Subtype.ext h)
    let K_far : Set M := ⋃ j : {j : ι_W // j ∉ s}, (W j.1).wCore '' parabLens2D
    have hKfar_cl : IsClosed K_far :=
      (hW_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j =>
        (v6attack_wCore_isCompact (W j.1)).isClosed
    have hKfar_disj_core : Disjoint (Set.range (B₀ α).disc.core) K_far := by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hmem
      rcases Set.mem_iUnion.mp hmem with ⟨⟨j, hj⟩, hjW⟩
      exact hj (hAct_fin.mem_toFinset.mpr ⟨(B₀ α).disc.core u, hjW, ⟨u, rfl⟩⟩)
    obtain ⟨D', hhalf, hpk, hmov, hfr, hclr⟩ :=
      v6attack_depth1_push_one_cap_off_whitney_batch
        (fun k => W (idx k)) (fun k => hρc0 (idx k)) (fun k => hρc1 (idx k))
        (fun k => hΦ_inj (idx k)) orient (B₀ α) hKobs_cl (fun k => hZ_fin (idx k))
        (fun k => hKobs_disj_W (idx k)) (hK_cl.union hKfar_cl)
        ((hBdy_sub_K α).trans subset_union_left)
        (fun k p hp hlt hmem => by
          rcases hmem with hK | hF
          · exact hK_disj_W (idx k) p hp hlt hK
          · rcases Set.mem_iUnion.mp hF with ⟨⟨j, hj⟩, hjW⟩
            have hne : idx k ≠ j := fun h => hj (h ▸ (e k).2)
            exact hW_cross (idx k) j hne p hp hjW)
        (fun a b hab => hW_cross (idx a) (idx b) fun h => hab (hidx_inj h))
        (fun k => hF_disj_W (idx k)) (fun k => hU_open (idx k)) (fun k => hU_cov_W (idx k))
        (hPkeep_cl α) (fun k => hPkeep_disj_hits α (idx k))
        (fun k => hHits_fin α (idx k)) (fun k => hHits_good α (idx k))
    refine ⟨D', hhalf, hpk, fun i p hp u hEq => ?_, ?_⟩
    · by_cases hi : i ∈ s
      · let k : Fin s.card := e.symm ⟨i, hi⟩
        have hkeq : idx k = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
        have hEq' : D'.disc.core u = (W (idx k)).wCore p := by rw [hkeq]; exact hEq
        exact hclr k p hp u hEq'
      · rcases hmov u with hsame | ⟨_, _, _, hnoKF, _⟩
        · exact Set.disjoint_left.mp hKfar_disj_core ⟨u, rfl⟩
            (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, ⟨p, v6attack_parabLensInt2D_sub hp, (hsame.symm.trans hEq).symm⟩⟩)
        · exact hnoKF (Or.inr (Set.mem_iUnion.mpr ⟨⟨i, hi⟩,
            ⟨p, v6attack_parabLensInt2D_sub hp, hEq.symm⟩⟩))
    · refine hfr.trans (union_subset_union_right _ fun x hx => ?_)
      rcases Set.mem_iUnion.mp hx with ⟨⟨k, hkne⟩, ⟨⟨hxU, hxnoK⟩, hxth⟩⟩
      exact Set.mem_iUnion.mpr ⟨⟨idx k, hkne⟩, ⟨⟨hxU, fun h => hxnoK (Or.inl h)⟩, hxth⟩⟩
  choose B' h1 h2 h3 h4 using hEach
  have h5 (α : ι_B) : HasControlDiameter r η_out (Set.range (B' α).disc.framing) :=
    v6attack_depth1_push_cap_small hη_in hη_W hδ_le W (B₀ α) (B' α) (hB₀_small α)
      ((h4 α).trans (union_subset_union_right _ fun _ hx => by
        rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
        exact Set.mem_iUnion.mpr ⟨i, hi.2⟩))
  have h6 : LocallyFinite (fun α : ι_B => Set.range (B' α).disc.framing) := by
    intro x
    obtain ⟨U₁, hU₁, hfin₁⟩ := hB₀_lf x
    obtain ⟨U₂, hU₂, hfin₂⟩ := hW_th_lf x
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, ?_⟩
    have hHitCapFin (i : ι_W) : {α : ι_B | (H α i).Nonempty}.Finite :=
      (hB₀_lf.finite_nonempty_inter_compact (v6attack_wCore_isCompact (W i))).subset
        fun α ⟨u, p, hp, hEq⟩ =>
          ⟨(B₀ α).disc.core u, (B₀ α).disc.range_core_subset ⟨u, rfl⟩,
            ⟨p, v6attack_parabLensInt2D_sub hp, hEq.symm⟩⟩
    have hUnionFin : ({α : ι_B | (Set.range (B₀ α).disc.framing ∩ U₁).Nonempty} ∪
        ⋃ i ∈ {i : ι_W | ((W i).Ψ_W '' Metric.thickening (W i).r_W parabLens4D ∩ U₂).Nonempty},
          {α : ι_B | (H α i).Nonempty}).Finite :=
      hfin₁.union (hfin₂.biUnion fun i _ => hHitCapFin i)
    refine hUnionFin.subset fun α ⟨y, hyB', hyU₁, hyU₂⟩ => ?_
    rcases h4 α hyB' with hy0 | hyW
    · exact Or.inl ⟨y, hy0, hyU₁⟩
    · rcases Set.mem_iUnion.mp hyW with ⟨⟨i, hne⟩, -, hyth⟩
      exact Or.inr (Set.mem_biUnion ⟨y, hyth, hyU₂⟩ hne)
  exact ⟨B', h1, h2, h3, h4, h5, h6⟩

end Depth1BatchPushOff

#print axioms v6attack_star_union_hasControlDiameter
#print axioms v6attack_depth1_push_one_cap_off_whitney_batch
#print axioms v6attack_depth1_push_cap_small
#print axioms v6attack_depth1_push_lf_family_off_lf_whitney

end Poincare4DModern.Core
