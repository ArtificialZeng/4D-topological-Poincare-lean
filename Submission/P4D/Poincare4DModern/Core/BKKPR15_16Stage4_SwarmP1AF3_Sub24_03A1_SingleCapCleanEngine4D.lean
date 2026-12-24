import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_01A_FillTransferAndSardShift4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusGuide4D_Stage2Surgery_V5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` V2 — Module 03A1: `R = 1/2` Collar-Preserving Single-Cap Stage-0 Clean Engine
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_03A1_SingleCapCleanEngine4D`)

Interface-independent 4D Stage-0 cleanup engine fixing the full outer half-collar `{1/2 ≤ ‖p.1‖}`
of any `SmoothCap4D b` verbatim (matching `Extra05Round1SeparatedCapsV2Gen.hCpar_collar` directly,
with zero radial rescaling or normal thinning):

1. **`sub24_hasControlDiameter_thickening`**: any compact set `K` with `HasControlDiameter r η K`
   admits a positive metric thickening `Metric.thickening δ K` still satisfying
   `HasControlDiameter r η (Metric.thickening δ K)`.
2. **`sub24_c1_pair_transfer_threshold_half`**: exact zero-scale-loss `SwarmFilledPairing` transfer
   under any `C¹`-small `collarShear` fixing `{1/2 ≤ ‖p.1‖}`.
3. **`sub24_single_parCap_clean_step_half`**: 3-pass `C¹`-small `collarShear` pipeline at `R = 1/2`:
   - Pass (i): `swarmW09B_disc_make_self_transverse_collar`
   - Pass (ii): `swarmW09B_disc_make_transverse_to_discs_and_avoid_collar` (against finite `E_prev`
     and finite `Z_avoid`)
   - Pass (iii): finite Sard-shift loop (`sub32_single_hit_sard_shift`) killing all `DP(D) ∩ E_base`
     hits while preserving every `SwarmFilledPairing r η_pair Z_obs`, every transverse hit with
     `E_prev`, closed obstacle avoidance on `{‖x‖ < 1/2}`, `Disjoint (range D'.core) Z_avoid`, and
     the full outer half-collar `{1/2 ≤ ‖p.1‖}` verbatim!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section HalfCollarCleanEngine

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma sub24_03a1_extMap_core_eq
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b) (x : ClosedD2) :
    D.extMap (euc2ProdToEuc4 (x.1, 0)) = D.core x :=
  D.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma sub24_03a1_compact_closed_avoid
    {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {F : A × Euc 2 → M} (hF : Continuous F)
    {C : Set M} (hC : IsClosed C) (h0 : ∀ a : A, F (a, 0) ∉ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : A) (v : Euc 2), ‖v‖ < ε → F (a, v) ∉ C := by
  have hopen : IsOpen (F ⁻¹' Cᶜ) := hC.isOpen_compl.preimage hF
  have hEach : ∀ a : A, ∃ (U : Set A) (δ : ℝ), IsOpen U ∧ a ∈ U ∧ 0 < δ ∧
      U ×ˢ Metric.ball (0 : Euc 2) δ ⊆ F ⁻¹' Cᶜ := fun a => by
    obtain ⟨U, V, hUo, hVo, haU, h0V, hUV⟩ :=
      isOpen_prod_iff.mp hopen a 0 (h0 a)
    obtain ⟨δ, hδ0, hδV⟩ := Metric.isOpen_iff.mp hVo 0 h0V
    exact ⟨U, δ, hUo, haU, hδ0, (Set.prod_mono Subset.rfl hδV).trans hUV⟩
  choose U δ hUo haU hδ0 hSub using hEach
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun a _ => Set.mem_iUnion.mpr ⟨a, haU a⟩)
  by_cases hne : t.Nonempty
  · let ε : ℝ := t.inf' hne δ
    have hε0 : 0 < ε := (Finset.lt_inf'_iff hne).mpr fun a _ => hδ0 a
    refine ⟨ε, hε0, fun a v hv => ?_⟩
    rcases Set.mem_iUnion₂.mp (ht (Set.mem_univ a)) with ⟨b, hbt, hab⟩
    have hv_b : v ∈ Metric.ball (0 : Euc 2) (δ b) := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hv.trans_le (Finset.inf'_le (f := δ) hbt)
    exact hSub b ⟨hab, hv_b⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun a _ _ => ?_⟩
    have := ht (Set.mem_univ a)
    simp [hne] at this

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma sub24_03a1_compact_dist_small
    {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {F : A × Euc 2 → M} (hF : Continuous F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : A) (v : Euc 2), ‖v‖ < ε → dist (F (a, v)) (F (a, 0)) < δ := by
  let G : A × Euc 2 → ℝ := fun q => dist (F q) (F (q.1, 0))
  have hG : Continuous G :=
    hF.dist (hF.comp (continuous_fst.prodMk continuous_const))
  have hopen : IsOpen (G ⁻¹' Set.Iio δ) := isOpen_Iio.preimage hG
  have hEach : ∀ a : A, ∃ (U : Set A) (r : ℝ), IsOpen U ∧ a ∈ U ∧ 0 < r ∧
      U ×ˢ Metric.ball (0 : Euc 2) r ⊆ G ⁻¹' Set.Iio δ := fun a => by
    have hmem : (a, (0 : Euc 2)) ∈ G ⁻¹' Set.Iio δ := by simpa [G] using hδ
    obtain ⟨U, V, hUo, hVo, haU, h0V, hUV⟩ := isOpen_prod_iff.mp hopen a 0 hmem
    obtain ⟨r, hr0, hrV⟩ := Metric.isOpen_iff.mp hVo 0 h0V
    exact ⟨U, r, hUo, haU, hr0, (Set.prod_mono Subset.rfl hrV).trans hUV⟩
  choose U r hUo haU hr0 hSub using hEach
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun a _ => Set.mem_iUnion.mpr ⟨a, haU a⟩)
  by_cases hne : t.Nonempty
  · let ε : ℝ := t.inf' hne r
    have hε0 : 0 < ε := (Finset.lt_inf'_iff hne).mpr fun a _ => hr0 a
    refine ⟨ε, hε0, fun a v hv => ?_⟩
    rcases Set.mem_iUnion₂.mp (ht (Set.mem_univ a)) with ⟨b, hbt, hab⟩
    have hv_b : v ∈ Metric.ball (0 : Euc 2) (r b) := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hv.trans_le (Finset.inf'_le (f := r) hbt)
    exact hSub b ⟨hab, hv_b⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun a _ _ => ?_⟩
    have := ht (Set.mem_univ a)
    simp [hne] at this

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- **Compact Thickening Preserves `HasControlDiameter` (`sub24_hasControlDiameter_thickening`)**:
Any compact set `A ⊆ M` with `HasControlDiameter r η A` admits `δ > 0` such that
`HasControlDiameter r η (Metric.thickening δ A)`. -/
theorem sub24_hasControlDiameter_thickening
    {r : M → HalfLine} (hr : Continuous r) (η : ControlRadius)
    {A : Set M} (hA_cpt : IsCompact A) (hA_small : HasControlDiameter r η A) :
    ∃ δ : ℝ, 0 < δ ∧ HasControlDiameter r η (Metric.thickening δ A) := by
  by_cases hne : A.Nonempty
  · let gap : M × M → ℝ := fun q => η (r q.1) - dist (r q.1) (r q.2)
    have hgap_c : Continuous gap :=
      (η.continuous_toFun.comp (hr.comp continuous_fst)).sub
        ((hr.comp continuous_fst).dist (hr.comp continuous_snd))
    obtain ⟨q₀, hq₀_mem, hq₀_min⟩ :=
      (hA_cpt.prod hA_cpt).exists_isMinOn (hne.prod hne) hgap_c.continuousOn
    have hg0 : 0 < gap q₀ := sub_pos.mpr (hA_small q₀.1 hq₀_mem.1 q₀.2 hq₀_mem.2)
    let m : ℝ := gap q₀
    have hEach : ∀ a : M, a ∈ A → ∃ δ_a : ℝ, 0 < δ_a ∧
        ∀ x ∈ Metric.ball a (2 * δ_a),
          dist (r x) (r a) < m / 4 ∧ |η (r x) - η (r a)| < m / 4 := fun a _ => by
      have hc1 : ContinuousAt (fun x => dist (r x) (r a)) a :=
        (hr.continuousAt.dist continuousAt_const)
      have hc2 : ContinuousAt (fun x => |η (r x) - η (r a)|) a :=
        ((η.continuous_toFun.comp hr).continuousAt.sub continuousAt_const).abs
      obtain ⟨d1, hd10, hd1⟩ := Metric.continuousAt_iff.mp hc1 (m / 4) (by positivity)
      obtain ⟨d2, hd20, hd2⟩ := Metric.continuousAt_iff.mp hc2 (m / 4) (by positivity)
      refine ⟨min d1 d2 / 2, by positivity, fun x hx => ?_⟩
      have hdx : dist x a < min d1 d2 := by
        have hlt := Metric.mem_ball.mp hx
        linarith [show 2 * (min d1 d2 / 2) = min d1 d2 by ring]
      refine ⟨?_, ?_⟩
      · have h1 := hd1 (hdx.trans_le (min_le_left _ _))
        simpa [dist_self, Real.dist_eq, abs_of_nonneg dist_nonneg] using h1
      · have h2 := hd2 (hdx.trans_le (min_le_right _ _))
        simpa [sub_self, abs_zero, Real.dist_eq, abs_abs] using h2
    choose δ_a hδa0 hδa using fun a : A => hEach a.1 a.2
    obtain ⟨t, ht⟩ := hA_cpt.elim_finite_subcover (fun a : A => Metric.ball a.1 (δ_a a))
      (fun _ => Metric.isOpen_ball) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδa0 ⟨x, hx⟩)⟩)
    have ht_ne : t.Nonempty := by
      rcases hne with ⟨a, ha⟩
      rcases Set.mem_iUnion₂.mp (ht ha) with ⟨b, hbt, _⟩
      exact ⟨b, hbt⟩
    let δ : ℝ := t.inf' ht_ne δ_a
    have hδ0 : 0 < δ := (Finset.lt_inf'_iff ht_ne).mpr fun a _ => hδa0 a
    refine ⟨δ, hδ0, fun x hx y hy => ?_⟩
    obtain ⟨ax, haxA, hdx⟩ := Metric.mem_thickening_iff.mp hx
    obtain ⟨ay, hayA, hdy⟩ := Metric.mem_thickening_iff.mp hy
    rcases Set.mem_iUnion₂.mp (ht haxA) with ⟨bx, hbx_t, hbx_ball⟩
    rcases Set.mem_iUnion₂.mp (ht hayA) with ⟨by_, hby_t, hby_ball⟩
    have hdx_bx : x ∈ Metric.ball bx.1 (2 * δ_a bx) := by
      rw [Metric.mem_ball]
      have h1 : dist x ax < δ_a bx := hdx.trans_le (Finset.inf'_le (f := δ_a) hbx_t)
      have h2 : dist ax bx.1 < δ_a bx := Metric.mem_ball.mp hbx_ball
      exact (dist_triangle x ax bx.1).trans_lt (by linarith)
    have hdy_by : y ∈ Metric.ball by_.1 (2 * δ_a by_) := by
      rw [Metric.mem_ball]
      have h1 : dist y ay < δ_a by_ := hdy.trans_le (Finset.inf'_le (f := δ_a) hby_t)
      have h2 : dist ay by_.1 < δ_a by_ := Metric.mem_ball.mp hby_ball
      exact (dist_triangle y ay by_.1).trans_lt (by linarith)
    have h1 := hδa bx x hdx_bx
    have h2 := hδa by_ y hdy_by
    have hmin : m ≤ η (r bx.1) - dist (r bx.1) (r by_.1) :=
      hq₀_min (show (bx.1, by_.1) ∈ A ×ˢ A from ⟨bx.2, by_.2⟩)
    have htri : dist (r x) (r y) ≤ dist (r x) (r bx.1) + dist (r bx.1) (r by_.1) + dist (r y) (r by_.1) := by
      have h1 := dist_triangle (r x) (r bx.1) (r y)
      have h2 := dist_triangle (r bx.1) (r by_.1) (r y)
      rw [dist_comm (r by_.1) (r y)] at h2
      linarith
    have hη_lo : η (r bx.1) - m / 4 < η (r x) := by linarith [(abs_lt.mp h1.2).1]
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun x hx => ?_⟩
    rw [hne] at hx
    rcases Metric.mem_thickening_iff.mp hx with ⟨a, ha, _⟩
    exact False.elim ha

private lemma sub24_03a1_quant_stab_left
    (orient : SmoothOrientation4D M)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (D₁ : SmoothCap4D b₁) (D₂ : SmoothCap4D b₂)
    (hInner : ∀ (x y : ClosedD2), D₁.disc.core x = D₂.disc.core y → ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1)
    (hTransv : ∀ (x y : ClosedD2), D₁.disc.core x = D₂.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D₁.disc) (discCoreMap4D D₂.disc) x.1 y.1 ≠ 0)
    {τ : ℝ} (hτ : 0 < τ) :
    {p : ClosedD2 × ClosedD2 | D₁.disc.core p.1 = D₂.disc.core p.2}.Finite ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1 / 2)
        (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
        (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
        (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4),
        (∀ u : Euc 2, ‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε) →
        let D₁' := D₁.collarShear hr₀_pos hr₀_lt (by norm_num : (1 / 2 : ℝ) ≤ 1) φ hφ_cd hφ_supp hφ_bd
        ∃ e : {p : ClosedD2 × ClosedD2 | D₁.disc.core p.1 = D₂.disc.core p.2} ≃
            {p : ClosedD2 × ClosedD2 | D₁'.disc.core p.1 = D₂.disc.core p.2},
          ∀ p,
            ‖(e p).1.1.1 - p.1.1.1‖ < τ ∧
            ‖(e p).1.2.1 - p.1.2.1‖ < τ ∧
            manifoldTransverseSign4D orient (discCoreMap4D D₁'.disc) (discCoreMap4D D₂.disc)
              (e p).1.1.1 (e p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D D₁.disc) (discCoreMap4D D₂.disc)
              p.1.1.1 p.1.2.1 := by
  obtain ⟨hFin, ε, hε0, hst⟩ :=
    sub32_quant_transverse_stability_disc_pair orient D₁.disc D₂.disc
      (by norm_num : (1 / 2 : ℝ) ≤ 1) le_rfl D₁.bij_fderiv D₂.bij_fderiv hInner hTransv hτ
  refine ⟨hFin, ε, hε0, fun {r₀} hr₀_pos hr₀_lt φ hφ_cd hφ_supp hφ_bd hφ_lt => ?_⟩
  let D₂0 := collarShearDisc D₂.disc (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
    le_rfl (fun _ => (0 : Euc 2)) contDiff_const (fun _ _ => rfl) (fun _ => by norm_num) D₂.bij_fderiv
  have hD₂0_core : ∀ x : ClosedD2, D₂0.core x = D₂.disc.core x := fun x => by
    rw [collarShearDisc_core_eq, sub24_03a1_extMap_core_eq D₂.disc x]
  have hD₂0_cm : discCoreMap4D D₂0 = discCoreMap4D D₂.disc := by
    ext u
    change D₂.disc.extMap (collarShearMap4D (1 / 2) 1 (fun _ => (0 : Euc 2)) (euc2ProdToEuc4 (u, 0))) =
      D₂.disc.extMap (euc2ProdToEuc4 (u, 0))
    congr 1
    simp [collarShearMap4D, euc4ToEuc2Prod_euc2ProdToEuc4]
  obtain ⟨_, e0, he0⟩ := hst hr₀_pos hr₀_lt (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
    φ (fun _ => 0) hφ_cd contDiff_const hφ_supp (fun _ _ => rfl) hφ_bd (fun _ => by norm_num) hφ_lt
    (fun _ => by rw [fderiv_const_apply]; simpa using hε0)
  let e : {p : ClosedD2 × ClosedD2 | D₁.disc.core p.1 = D₂.disc.core p.2} ≃
      {p : ClosedD2 × ClosedD2 | (D₁.collarShear hr₀_pos hr₀_lt (by norm_num) φ hφ_cd hφ_supp hφ_bd).disc.core p.1 = D₂.disc.core p.2} :=
    { toFun := fun p => ⟨(e0 p).1, (e0 p).2.trans (hD₂0_core (e0 p).1.2)⟩
      invFun := fun q => e0.symm ⟨q.1, q.2.trans (hD₂0_core q.1.2).symm⟩
      left_inv := fun p => by
        change e0.symm ⟨(e0 p).1, _⟩ = p
        exact e0.symm_apply_apply p
      right_inv := fun q => by
        apply Subtype.ext
        change (e0 (e0.symm ⟨q.1, q.2.trans (hD₂0_core q.1.2).symm⟩)).1 = q.1
        exact congrArg Subtype.val (e0.apply_symm_apply ⟨q.1, q.2.trans (hD₂0_core q.1.2).symm⟩) }
  refine ⟨e, fun p => ?_⟩
  have hp := he0 p
  refine ⟨by simpa [e, Subtype.dist_eq, dist_eq_norm] using hp.1,
    by simpa [e, Subtype.dist_eq, dist_eq_norm] using hp.2.1, ?_⟩
  have h1 := hp.2.2
  rw [hD₂0_cm] at h1
  exact h1

/-- **Zero-Scale-Loss `SwarmFilledPairing` Transfer Under `C¹`-Small Half-Collar Shear
(`sub24_c1_pair_transfer_threshold_half`)**:
Given transverse caps `D, E` with all hits strictly inside `{‖u‖ < 1/2 ∧ ‖v‖ < 1/2}` and a
`SwarmFilledPairing` at `η_pair` avoiding closed `Z_obs`, yields `ε_tr > 0` such that ANY
`C¹`-small `collarShear` of `D` fixing `{1/2 ≤ ‖p.1‖}` preserves `{‖u‖ < 1/2 ∧ ‖v‖ < 1/2}`,
transversality, and `SwarmFilledPairing r η_pair Z_obs` verbatim! -/
theorem sub24_c1_pair_transfer_threshold_half
    {r : M → HalfLine} (hr : Continuous r) (orient : SmoothOrientation4D M)
    (η_pair : ControlRadius) {Z_obs : Set M} (hZ_cl : IsClosed Z_obs)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (D : SmoothCap4D b₁) (E : SmoothCap4D b₂)
    (hHit_in : ∀ u v : ClosedD2, D.disc.core u = E.disc.core v → ‖u.1‖ < 1 / 2 ∧ ‖v.1‖ < 1 / 2)
    (hHit_tr : ∀ u v : ClosedD2, D.disc.core u = E.disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D E.disc) u.1 v.1)
    (pair : SwarmV5.SwarmFilledPairing r η_pair Z_obs D.disc.core E.disc.core
      {p : ClosedD2 × ClosedD2 | D.disc.core p.1 = E.disc.core p.2}
      (fun p => manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D E.disc) p.1.1 p.2.1)) :
    ∃ ε_tr : ℝ, 0 < ε_tr ∧
      ∀ {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1 / 2)
        (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
        (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
        (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4),
        (∀ u : Euc 2, ‖φ u‖ < ε_tr ∧ ‖fderiv ℝ φ u‖ < ε_tr) →
        let D' := D.collarShear hr₀_pos hr₀_lt (by norm_num : (1 / 2 : ℝ) ≤ 1) φ hφ_cd hφ_supp hφ_bd
        (∀ u v : ClosedD2, D'.disc.core u = E.disc.core v → ‖u.1‖ < 1 / 2 ∧ ‖v.1‖ < 1 / 2) ∧
        (∀ u v : ClosedD2, D'.disc.core u = E.disc.core v →
          IsManifoldTransverseAt 4 (discCoreMap4D D'.disc) (discCoreMap4D E.disc) u.1 v.1) ∧
        Nonempty (SwarmV5.SwarmFilledPairing r η_pair Z_obs D'.disc.core E.disc.core
          {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = E.disc.core p.2}
          (fun p => manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D E.disc) p.1.1 p.2.1)) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let S := {p : ClosedD2 × ClosedD2 | D.disc.core p.1 = E.disc.core p.2}
  have hS_fin : S.Finite := pair.finite
  let _ : Fintype S := hS_fin.fintype
  have hEach_fill : ∀ p : S, ∃ (D₀ : C(ClosedD2, M)) (δ_rad ε_loop δ_c0 δ_pt : ℝ),
      (∀ z : BoundaryS1, D₀ (boundaryS1ToD2 z) =
        whitneySegLoop D.disc.core E.disc.core p.1.1 (pair.inv p).1.1 p.1.2 (pair.inv p).1.2
          (pair.hit p) (pair.hit (pair.inv p)) z) ∧
      Disjoint (Set.range D₀) Z_obs ∧
      0 < δ_rad ∧ HasControlDiameter r η_pair (Metric.thickening δ_rad (Set.range D₀)) ∧
      0 < ε_loop ∧ 0 < δ_c0 ∧ 0 < δ_pt ∧
      (∀ γ₁ : C(BoundaryS1, M),
        (∀ z : BoundaryS1, dist (γ₁ z) (D₀ (boundaryS1ToD2 z)) < ε_loop) →
        ∃ D₁ : C(ClosedD2, M),
          (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = γ₁ z) ∧
          Set.range D₁ ⊆ Set.range D₀ ∪ (Metric.thickening δ_rad (Set.range D₀) ∩ Z_obsᶜ)) ∧
      (∀ (f₁ : C(ClosedD2, M)) (u₁ u₂ v₁ v₂ : ClosedD2)
          (h1 : f₁ u₁ = E.disc.core v₁) (h2 : f₁ u₂ = E.disc.core v₂),
        (∀ x : ClosedD2, dist (f₁ x) (D.disc.core x) < δ_c0) →
        ‖u₁.1 - p.1.1.1‖ < δ_pt → ‖u₂.1 - (pair.inv p).1.1.1‖ < δ_pt →
        ‖v₁.1 - p.1.2.1‖ < δ_pt → ‖v₂.1 - (pair.inv p).1.2.1‖ < δ_pt →
        ∀ z : BoundaryS1,
          dist (whitneySegLoop f₁ E.disc.core u₁ u₂ v₁ v₂ h1 h2 z)
            (D₀ (boundaryS1ToD2 z)) < ε_loop) := by
    intro p
    obtain ⟨D₀, hD₀_bdy, hD₀_disj, hD₀_small⟩ := pair.fill p
    obtain ⟨δ_rad, hδrad0, hδrad_diam⟩ :=
      sub24_hasControlDiameter_thickening hr η_pair (isCompact_range D₀.continuous) hD₀_small
    let W_op : Set M := Metric.thickening δ_rad (Set.range D₀) ∩ Z_obsᶜ
    have hWop_open : IsOpen W_op := Metric.isOpen_thickening.inter hZ_cl.isOpen_compl
    let γ₀ : C(BoundaryS1, M) := ⟨fun z => D₀ (boundaryS1ToD2 z), D₀.continuous.comp continuous_boundaryS1ToD2⟩
    have hγ₀_W : ∀ z : BoundaryS1, γ₀ z ∈ W_op := fun z =>
      ⟨Metric.self_subset_thickening hδrad0 _ ⟨boundaryS1ToD2 z, rfl⟩,
       Set.disjoint_left.mp hD₀_disj ⟨boundaryS1ToD2 z, rfl⟩⟩
    obtain ⟨ε_loop, hεloop0, hfill⟩ :=
      sub32_fill_transfer_of_close_loop hr hWop_open γ₀ hγ₀_W D₀ (fun _ => rfl)
    obtain ⟨δ_loop, hδloop0, hseg⟩ :=
      sub32_whitneySegLoop_close_of_pert D.disc.core E.disc.core hεloop0
    refine ⟨D₀, δ_rad, ε_loop, δ_loop, δ_loop, hD₀_bdy, hD₀_disj, hδrad0, hδrad_diam,
      hεloop0, hδloop0, hδloop0, hfill, fun f₁ u₁ u₂ v₁ v₂ h1 h2 hfc0 hu1 hu2 hv1 hv2 z => ?_⟩
    rw [hD₀_bdy z]
    exact hseg f₁ E.disc.core p.1.1 (pair.inv p).1.1 p.1.2 (pair.inv p).1.2 u₁ u₂ v₁ v₂
      (pair.hit p) (pair.hit (pair.inv p)) h1 h2 hfc0 (fun _ => by simp [hδloop0])
      (by simpa [Subtype.dist_eq, dist_eq_norm] using hu1)
      (by simpa [Subtype.dist_eq, dist_eq_norm] using hu2)
      (by simpa [Subtype.dist_eq, dist_eq_norm] using hv1)
      (by simpa [Subtype.dist_eq, dist_eq_norm] using hv2) z
  choose D₀ δ_rad ε_loop δ_c0 δ_pt hD₀_bdy hD₀_disj hδrad0 hδrad_diam hεloop0 hδc00 hδpt0 hfill hseg using hEach_fill
  let δ_pt_min : ℝ :=
    if hne : (Finset.univ : Finset S).Nonempty then
      (Finset.univ : Finset S).inf' hne fun p =>
        min (δ_pt p) (min (1 / 2 - ‖p.1.1.1‖) (1 / 2 - ‖p.1.2.1‖))
    else 1 / 4
  have hδpt_min0 : 0 < δ_pt_min := by
    dsimp only [δ_pt_min]
    split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun p _ =>
        lt_min (hδpt0 p) (lt_min (by linarith [(hHit_in p.1.1 p.1.2 p.2).1])
          (by linarith [(hHit_in p.1.1 p.1.2 p.2).2]))
    · norm_num
  let δ_c0_min : ℝ :=
    if hne : (Finset.univ : Finset S).Nonempty then
      (Finset.univ : Finset S).inf' hne fun p => δ_c0 p
    else 1 / 4
  have hδc0_min0 : 0 < δ_c0_min := by
    dsimp only [δ_c0_min]
    split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun p _ => hδc00 p
    · norm_num
  obtain ⟨_, ε_st, hεst0, hst⟩ :=
    sub24_03a1_quant_stab_left orient D E
      (fun u v h => ⟨(hHit_in u v h).1, (hHit_in u v h).2.trans (by norm_num)⟩)
      (fun u v h => (manifoldTransverseSign4D_ne_zero_iff_transverse orient
        (by simpa [discCoreMap4D_eq_core] using h)).mpr (hHit_tr u v h))
      hδpt_min0
  obtain ⟨ε_c0, hεc00, hεc0⟩ :=
    sub24_03a1_compact_dist_small (A := ClosedD2)
      (F := fun q : ClosedD2 × Euc 2 => D.disc.extMap (euc2ProdToEuc4 (q.1.1, q.2)))
      (D.disc.contMDiff_extMap.continuous.comp
        (euc2ProdToEuc4CLM.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
      hδc0_min0
  let ε_tr : ℝ := min ε_st ε_c0
  refine ⟨ε_tr, lt_min hεst0 hεc00, fun {r₀} hr₀_pos hr₀_lt φ hφ_cd hφ_supp hφ_bd hφ_lt => ?_⟩
  let D' := D.collarShear hr₀_pos hr₀_lt (by norm_num) φ hφ_cd hφ_supp hφ_bd
  have hD'_core : ∀ x : ClosedD2, D'.disc.core x = D.disc.extMap (euc2ProdToEuc4 (x.1, φ x.1)) :=
    fun x => collarShearDisc_core_eq D.disc hr₀_pos hr₀_lt (by norm_num) φ hφ_cd hφ_supp hφ_bd D.bij_fderiv x
  have hφ_st : ∀ u : Euc 2, ‖φ u‖ < ε_st ∧ ‖fderiv ℝ φ u‖ < ε_st := fun u =>
    ⟨(hφ_lt u).1.trans_le (min_le_left _ _), (hφ_lt u).2.trans_le (min_le_left _ _)⟩
  have hD'_c0 : ∀ x : ClosedD2, dist (D'.disc.core x) (D.disc.core x) < δ_c0_min := fun x => by
    rw [hD'_core x, ← sub24_03a1_extMap_core_eq D.disc x]
    exact hεc0 x (φ x.1) ((hφ_lt x.1).1.trans_le (min_le_right _ _))
  obtain ⟨e, he⟩ := hst hr₀_pos hr₀_lt φ hφ_cd hφ_supp hφ_bd hφ_st
  have he_close : ∀ p : S, ‖(e p).1.1.1 - p.1.1.1‖ < δ_pt_min ∧ ‖(e p).1.2.1 - p.1.2.1‖ < δ_pt_min :=
    fun p => ⟨(he p).1, (he p).2.1⟩
  have he_sgn : ∀ p : S, manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D E.disc)
      (e p).1.1.1 (e p).1.2.1 =
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D E.disc) p.1.1.1 p.1.2.1 :=
    fun p => (he p).2.2
  have hHit_in' : ∀ u v : ClosedD2, D'.disc.core u = E.disc.core v → ‖u.1‖ < 1 / 2 ∧ ‖v.1‖ < 1 / 2 := by
    intro u v hEq
    let q : {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = E.disc.core p.2} := ⟨(u, v), hEq⟩
    let p : S := e.symm q
    have hpe : e p = q := e.apply_symm_apply q
    have hcl := he_close p; rw [hpe] at hcl
    have hle : δ_pt_min ≤ min (1 / 2 - ‖p.1.1.1‖) (1 / 2 - ‖p.1.2.1‖) := by
      dsimp only [δ_pt_min]
      have hne : (Finset.univ : Finset S).Nonempty := ⟨p, Finset.mem_univ p⟩
      split_ifs
      exact (Finset.inf'_le (f := fun a : S => min (δ_pt a) (min (1 / 2 - ‖a.1.1.1‖) (1 / 2 - ‖a.1.2.1‖)))
        (Finset.mem_univ p)).trans (min_le_right _ _)
    have h1 := norm_add_le p.1.1.1 (u.1 - p.1.1.1); simp only [add_sub_cancel] at h1
    have h2 := norm_add_le p.1.2.1 (v.1 - p.1.2.1); simp only [add_sub_cancel] at h2
    exact ⟨by linarith [hcl.1, hle.trans (min_le_left _ _)],
           by linarith [hcl.2, hle.trans (min_le_right _ _)]⟩
  have hHit_tr' : ∀ u v : ClosedD2, D'.disc.core u = E.disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D D'.disc) (discCoreMap4D E.disc) u.1 v.1 := by
    intro u v hEq
    let q : {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = E.disc.core p.2} := ⟨(u, v), hEq⟩
    let p : S := e.symm q
    have hpe : e p = q := e.apply_symm_apply q
    have hsgn := he_sgn p; rw [hpe] at hsgn
    have hne0 : manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D E.disc) u.1 v.1 ≠ 0 := by
      rw [hsgn]
      have hpEq : discCoreMap4D D.disc p.1.1.1 = discCoreMap4D E.disc p.1.2.1 := by
        rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact p.2
      exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hpEq).mpr (hHit_tr p.1.1 p.1.2 p.2)
    have hqEq : discCoreMap4D D'.disc u.1 = discCoreMap4D E.disc v.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hqEq).mp hne0
  let S' := {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = E.disc.core p.2}
  have hS'_fin : S'.Finite := by
    have : Finite S' := Finite.of_equiv S e
    exact Set.toFinite S'
  let inv' : S' → S' := fun q => e (pair.inv (e.symm q))
  refine ⟨hHit_in', hHit_tr', ⟨{
    finite := hS'_fin
    inv := inv'
    involutive := fun q => by dsimp only [inv']; rw [e.symm_apply_apply, pair.involutive, e.apply_symm_apply]
    no_fixed := fun q h => pair.no_fixed (e.symm q) (e.injective (by simpa [inv'] using h))
    sign_abs := fun q => by
      have hs := he_sgn (e.symm q); rw [e.apply_symm_apply] at hs
      rw [hs]; exact pair.sign_abs (e.symm q)
    opposite := fun q => by
      have h1 := he_sgn (pair.inv (e.symm q))
      have h2 := he_sgn (e.symm q); rw [e.apply_symm_apply] at h2
      change manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D E.disc)
          (e (pair.inv (e.symm q))).1.1.1 (e (pair.inv (e.symm q))).1.2.1 = _
      rw [h1, h2]; exact pair.opposite (e.symm q)
    hit := fun q => q.2
    fill := fun q => by
      let p : S := e.symm q
      have hne : (Finset.univ : Finset S).Nonempty := ⟨p, Finset.mem_univ p⟩
      have hδc0_le : δ_c0_min ≤ δ_c0 p := by
        dsimp only [δ_c0_min]; split_ifs
        exact Finset.inf'_le (f := fun a : S => δ_c0 a) (Finset.mem_univ p)
      have hδpt_le : δ_pt_min ≤ δ_pt p := by
        dsimp only [δ_pt_min]; split_ifs
        exact (Finset.inf'_le (f := fun a : S => min (δ_pt a) (min (1 / 2 - ‖a.1.1.1‖) (1 / 2 - ‖a.1.2.1‖)))
          (Finset.mem_univ p)).trans (min_le_left _ _)
      have hq_eq : e p = q := e.apply_symm_apply q
      have hcl1 := he_close p; rw [hq_eq] at hcl1
      have hcl2 := he_close (pair.inv p)
      let γ₁ : C(BoundaryS1, M) :=
        whitneySegLoop D'.disc.core E.disc.core q.1.1 (inv' q).1.1 q.1.2 (inv' q).1.2 q.2 (inv' q).2
      have hγ_close : ∀ z : BoundaryS1, dist (γ₁ z) (D₀ p (boundaryS1ToD2 z)) < ε_loop p := fun z =>
        hseg p D'.disc.core q.1.1 (inv' q).1.1 q.1.2 (inv' q).1.2 q.2 (inv' q).2
          (fun x => (hD'_c0 x).trans_le hδc0_le)
          (hcl1.1.trans_le hδpt_le) (hcl2.1.trans_le hδpt_le)
          (hcl1.2.trans_le hδpt_le) (hcl2.2.trans_le hδpt_le) z
      obtain ⟨D₁, hD₁_bdy, hD₁_sub⟩ := hfill p γ₁ hγ_close
      refine ⟨D₁, hD₁_bdy, ?_, ?_⟩
      · rw [Set.disjoint_left]
        intro y hy hZ
        rcases hD₁_sub hy with h0 | ⟨_, hnotZ⟩
        · exact Set.disjoint_left.mp (hD₀_disj p) h0 hZ
        · exact hnotZ hZ
      · intro x hx y hy
        exact hδrad_diam p x
          (by rcases hD₁_sub hx with h0 | ⟨h1, _⟩; exact Metric.self_subset_thickening (hδrad0 p) _ h0; exact h1)
          y
          (by rcases hD₁_sub hy with h0 | ⟨h1, _⟩; exact Metric.self_subset_thickening (hδrad0 p) _ h0; exact h1)
  }⟩⟩

private lemma sub24_03a1_collarShear_preserves_base
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
    (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
    (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4) (p : StandardHandle) :
    ∃ w : ClosedD2,
      (D.collarShear hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd).disc.framing p =
        D.disc.framing (p.1, w) := by
  let v' : Euc 2 := collarNormalScaleFactor r₀ R p.1.1 • p.2.1 + φ p.1.1
  have hv'_mem : v' ∈ ClosedD2 := by
    rw [mem_closedBall_zero_iff]
    by_cases hle : ‖(p.1 : Euc 2)‖ ≤ r₀
    · have hsc : collarNormalScaleFactor r₀ R p.1.1 = 1 / 2 := by
        unfold collarNormalScaleFactor
        rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
        norm_num
      have h1 : ‖v'‖ ≤ ‖(1 / 2 : ℝ) • p.2.1‖ + ‖φ p.1.1‖ := by dsimp [v']; rw [hsc]; exact norm_add_le _ _
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
      have hp2 : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
      linarith [hφ_bd p.1.1]
    · push Not at hle
      have hφ0 : φ p.1.1 = 0 := hφ_supp p.1.1 hle
      have hsc := collarNormalScaleFactor_bounds r₀ R p.1.1
      have h1 : v' = collarNormalScaleFactor r₀ R p.1.1 • p.2.1 := by dsimp [v']; rw [hφ0, add_zero]
      rw [h1, norm_smul, Real.norm_of_nonneg (by linarith [hsc.1])]
      have hp2 : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
      nlinarith [norm_nonneg (p.2 : Euc 2)]
  refine ⟨⟨v', hv'_mem⟩, ?_⟩
  change D.disc.extMap (collarShearMap4D r₀ R φ (handleToEuc4 p)) = D.disc.framing (p.1, ⟨v', hv'_mem⟩)
  rw [← D.disc.extMap_eq (p.1, ⟨v', hv'_mem⟩)]
  congr 1
  simp [collarShearMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v']

set_option maxHeartbeats 1200000 in
/-- **Single-Cap 3-Pass `R = 1/2` Clean Step (`sub24_single_parCap_clean_step_half`)**:
Cleans one Stage-1 parallel subcap `D` against finite previous parallel caps `E_prev`, finite
intersecting base caps `E_base`, closed obstacle `ClosedAvoid` on `{‖x‖ < 1/2}`, and finite
`Z_avoid`, fixing `{1/2 ≤ ‖p.1‖}` verbatim and discharging every Obstruction-11A condition! -/
theorem sub24_single_parCap_clean_step_half
    {r : M → HalfLine} (hr : Continuous r) (orient : SmoothOrientation4D M)
    (η_pair : ControlRadius) {Z_obs : Set M} (hZobs_cl : IsClosed Z_obs)
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    (hD_self_central : ∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y → ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 / 2)
    {mP : ℕ} {KP : Fin mP → Set M} {bP : ∀ j : Fin mP, FramedDiskBoundary M (KP j)}
    (E_prev : ∀ j : Fin mP, SmoothCap4D (bP j))
    (hD_prev_central : ∀ (j : Fin mP) (x y : ClosedD2), D.disc.core x = (E_prev j).disc.core y → ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1)
    (hD_bdy_prev : ∀ j : Fin mP, Disjoint (Set.range D.disc.framing) (Set.range (bP j).map))
    {mB : ℕ} {KB : Fin mB → Set M} {bB : ∀ j : Fin mB, FramedDiskBoundary M (KB j)}
    (E_base : ∀ j : Fin mB, SmoothCap4D (bB j))
    (hHit_in : ∀ (j : Fin mB) (u v : ClosedD2), D.disc.core u = (E_base j).disc.core v → ‖u.1‖ < 1 / 2 ∧ ‖v.1‖ < 1 / 2)
    (hHit_tr : ∀ (j : Fin mB) (u v : ClosedD2), D.disc.core u = (E_base j).disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D (E_base j).disc) u.1 v.1)
    (pair_base : ∀ j : Fin mB, SwarmV5.SwarmFilledPairing r η_pair Z_obs D.disc.core (E_base j).disc.core
      {p : ClosedD2 × ClosedD2 | D.disc.core p.1 = (E_base j).disc.core p.2}
      (fun p => manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D (E_base j).disc) p.1.1 p.2.1))
    {ClosedAvoid : Set M} (hCl_cl : IsClosed ClosedAvoid)
    (hCl_avoid : ∀ x : ClosedD2, ‖x.1‖ < 1 / 2 → D.disc.core x ∉ ClosedAvoid)
    {Z_avoid : Set M} (hZav_fin : Z_avoid.Finite)
    (hZav_central : ∀ x : ClosedD2, D.disc.core x ∈ Z_avoid → ‖x.1‖ < 1 / 2)
    (hBase_cross_sub_Z : ∀ j₁ j₂ : Fin mB, j₁ ≠ j₂ → ∀ v₁ v₂ : ClosedD2,
      (E_base j₁).disc.core v₁ = (E_base j₂).disc.core v₂ → (E_base j₁).disc.core v₁ ∈ Z_avoid)
    (hBase_dp_sub_Z : ∀ j : Fin mB, ∀ v₁ v₂ : ClosedD2, v₁ ≠ v₂ →
      (E_base j).disc.core v₁ = (E_base j).disc.core v₂ → (E_base j).disc.core v₁ ∈ Z_avoid) :
    ∃ D' : SmoothCap4D b,
      Set.range D'.disc.framing ⊆ Set.range D.disc.framing ∧
      (∀ p : StandardHandle, ∃ w : ClosedD2, D'.disc.framing p = D.disc.framing (p.1, w)) ∧
      (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → D'.disc.framing p = D.disc.framing p) ∧
      D'.disc.doublePoints.Finite ∧
      (∀ x y : ClosedD2, x ≠ y → D'.disc.core x = D'.disc.core y → ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 / 2) ∧
      (∀ (j : Fin mP) (x y : ClosedD2), D'.disc.core x = (E_prev j).disc.core y →
        ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 ∧
        IsManifoldTransverseAt 4 (discCoreMap4D D'.disc) (discCoreMap4D (E_prev j).disc) x.1 y.1) ∧
      (∀ j : Fin mP, {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = (E_prev j).disc.core p.2}.Finite) ∧
      (∀ x : ClosedD2, ‖x.1‖ < 1 / 2 → D'.disc.core x ∉ ClosedAvoid) ∧
      Disjoint (Set.range D'.disc.core) Z_avoid ∧
      (∀ (j : Fin mB) (u v : ClosedD2), D'.disc.core u = (E_base j).disc.core v → ‖u.1‖ < 1 / 2 ∧ ‖v.1‖ < 1 / 2) ∧
      (∀ (j : Fin mB) (u v : ClosedD2), D'.disc.core u = (E_base j).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D D'.disc) (discCoreMap4D (E_base j).disc) u.1 v.1) ∧
      (∀ j : Fin mB, Nonempty (SwarmV5.SwarmFilledPairing r η_pair Z_obs D'.disc.core (E_base j).disc.core
        {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = (E_base j).disc.core p.2}
        (fun p => manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D (E_base j).disc) p.1.1 p.2.1))) ∧
      (∀ (j : Fin mB) (u v : ClosedD2), D'.disc.core u = (E_base j).disc.core v →
        ∀ u' : ClosedD2, D'.disc.core u' = D'.disc.core u → u' = u) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hHalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hHalf_le : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hJointThresh : ∀ (Dc : SmoothCap4D b),
      (∀ (j : Fin mB) (u v : ClosedD2), Dc.disc.core u = (E_base j).disc.core v → ‖u.1‖ < 1 / 2 ∧ ‖v.1‖ < 1 / 2) →
      (∀ (j : Fin mB) (u v : ClosedD2), Dc.disc.core u = (E_base j).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D Dc.disc) (discCoreMap4D (E_base j).disc) u.1 v.1) →
      (∀ j : Fin mB, SwarmV5.SwarmFilledPairing r η_pair Z_obs Dc.disc.core (E_base j).disc.core
        {p : ClosedD2 × ClosedD2 | Dc.disc.core p.1 = (E_base j).disc.core p.2}
        (fun p => manifoldTransverseSign4D orient (discCoreMap4D Dc.disc) (discCoreMap4D (E_base j).disc) p.1.1 p.2.1)) →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1 / 2)
          (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
          (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
          (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4),
          (∀ u : Euc 2, ‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε) →
          let Dc' := Dc.collarShear hr₀_pos hr₀_lt hHalf_le φ hφ_cd hφ_supp hφ_bd
          (∀ (j : Fin mB) (u v : ClosedD2), Dc'.disc.core u = (E_base j).disc.core v → ‖u.1‖ < 1 / 2 ∧ ‖v.1‖ < 1 / 2) ∧
          (∀ (j : Fin mB) (u v : ClosedD2), Dc'.disc.core u = (E_base j).disc.core v →
            IsManifoldTransverseAt 4 (discCoreMap4D Dc'.disc) (discCoreMap4D (E_base j).disc) u.1 v.1) ∧
          (∀ j : Fin mB, Nonempty (SwarmV5.SwarmFilledPairing r η_pair Z_obs Dc'.disc.core (E_base j).disc.core
            {p : ClosedD2 × ClosedD2 | Dc'.disc.core p.1 = (E_base j).disc.core p.2}
            (fun p => manifoldTransverseSign4D orient (discCoreMap4D Dc'.disc) (discCoreMap4D (E_base j).disc) p.1.1 p.2.1))) := by
    intro Dc hIn hTr hP
    choose ε_j hεj0 hεj using fun j : Fin mB =>
      sub24_c1_pair_transfer_threshold_half hr orient η_pair hZobs_cl Dc (E_base j) (hIn j) (hTr j) (hP j)
    let ε_min : ℝ :=
      if hne : (Finset.univ : Finset (Fin mB)).Nonempty then
        (Finset.univ : Finset (Fin mB)).inf' hne ε_j
      else 1
    have hεmin0 : 0 < ε_min := by
      dsimp only [ε_min]; split_ifs with hne
      · exact (Finset.lt_inf'_iff hne).mpr fun j _ => hεj0 j
      · exact zero_lt_one
    refine ⟨ε_min, hεmin0, fun hr₀_pos hr₀_lt φ hφ_cd hφ_supp hφ_bd hφ_lt => ?_⟩
    have hφ_j : ∀ j : Fin mB, ∀ u : Euc 2, ‖φ u‖ < ε_j j ∧ ‖fderiv ℝ φ u‖ < ε_j j := fun j u => by
      have hle : ε_min ≤ ε_j j := by
        dsimp only [ε_min]
        have hne : (Finset.univ : Finset (Fin mB)).Nonempty := ⟨j, Finset.mem_univ j⟩
        split_ifs
        exact Finset.inf'_le (f := ε_j) (Finset.mem_univ j)
      exact ⟨(hφ_lt u).1.trans_le hle, (hφ_lt u).2.trans_le hle⟩
    exact ⟨fun j => (hεj j hr₀_pos hr₀_lt φ hφ_cd hφ_supp hφ_bd (hφ_j j)).1,
      fun j => (hεj j hr₀_pos hr₀_lt φ hφ_cd hφ_supp hφ_bd (hφ_j j)).2.1,
      fun j => (hεj j hr₀_pos hr₀_lt φ hφ_cd hφ_supp hφ_bd (hφ_j j)).2.2⟩
  have hPrev_central_of_sub : ∀ (Dc : SmoothCap4D b),
      Set.range Dc.disc.framing ⊆ Set.range D.disc.framing →
      (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → Dc.disc.framing p = D.disc.framing p) →
      ∀ (j : Fin mP) (x y : ClosedD2), Dc.disc.core x = (E_prev j).disc.core y → ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 := by
    intro Dc hsub hcol j x y hEq
    constructor
    · by_contra hge; push Not at hge
      have h1 : Dc.disc.core x = D.disc.core x := hcol (x, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) hge
      exact not_lt_of_ge hge (hD_prev_central j x y (h1.symm.trans hEq)).1
    · by_contra hge; push Not at hge
      have hy1 : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) hge
      let py : attachingRegion := ⟨(y, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), mem_sphere_zero_iff_norm.mpr hy1⟩
      have hmem_bdy : Dc.disc.core x ∈ Set.range (bP j).map :=
        ⟨py, ((E_prev j).disc.agrees_boundary py).symm.trans hEq.symm⟩
      exact Set.disjoint_left.mp (hD_bdy_prev j) (hsub (Dc.disc.range_core_subset ⟨x, rfl⟩)) hmem_bdy
  -- Pass (i): self-transversality (`D1`)
  obtain ⟨ε₁, hε10, hε1⟩ := hJointThresh D hHit_in hHit_tr pair_base
  obtain ⟨r₁, hr1_pos, hr1_lt, φ₁, hφ1_cd, hφ1_supp, hφ1_bd, hφ1_lt,
      hD1_self_cent, hD1_self_tr, hD1_cl, _⟩ :=
    swarmW09B_disc_make_self_transverse_collar orient (mS := 0) (K_S := ∅) Fin.elim0 (fun l => l.elim0)
      D.disc hHalf_pos hHalf_le D.bij_fderiv hD_self_central hCl_cl hCl_avoid (fun l => l.elim0) hε10
  let D1 : SmoothCap4D b := D.collarShear hr1_pos hr1_lt hHalf_le φ₁ hφ1_cd hφ1_supp hφ1_bd
  have hD1_sub : Set.range D1.disc.framing ⊆ Set.range D.disc.framing :=
    collarShearDisc_range_subset D.disc hr1_pos hr1_lt hHalf_le φ₁ hφ1_cd hφ1_supp hφ1_bd D.bij_fderiv
  have hD1_base : ∀ p : StandardHandle, ∃ w : ClosedD2, D1.disc.framing p = D.disc.framing (p.1, w) :=
    sub24_03a1_collarShear_preserves_base D hr1_pos hr1_lt hHalf_le φ₁ hφ1_cd hφ1_supp hφ1_bd
  have hD1_col : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → D1.disc.framing p = D.disc.framing p :=
    fun p hp => collarShearDisc_framing_eq_of_norm_ge D.disc hr1_pos hr1_lt hHalf_le φ₁ hφ1_cd hφ1_supp hφ1_bd D.bij_fderiv hp
  have hD1_t := hε1 hr1_pos hr1_lt φ₁ hφ1_cd hφ1_supp hφ1_bd hφ1_lt
  let pair1 := fun j => Classical.choice (hD1_t.2.2 j)
  have hD1_Z_cent : ∀ x : ClosedD2, D1.disc.core x ∈ Z_avoid → ‖x.1‖ < 1 / 2 := fun x hx => by
    by_contra hge; push Not at hge
    have h1 : D1.disc.core x = D.disc.core x := hD1_col (x, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) hge
    exact not_lt_of_ge hge (hZav_central x (h1 ▸ hx))
  -- Pass (ii): transversality to `E_prev` & avoidance of `Z_avoid` (`D2`)
  obtain ⟨ε₂, hε20, hε2⟩ := hJointThresh D1 hD1_t.1 hD1_t.2.1 pair1
  obtain ⟨r₂, hr2_pos, hr2_lt, φ₂, hφ2_cd, hφ2_supp, hφ2_bd, hφ2_lt,
      hD2_self_cent, hD2_prev_cent, hD2_cl, hD2_disjZ, he_self2, _, hD2_prev_tr⟩ :=
    swarmW09B_disc_make_transverse_to_discs_and_avoid_collar orient (mS := 0) (K_S := ∅) Fin.elim0
      (fun j => (E_prev j).disc) hZav_fin D1.disc hHalf_pos hHalf_le (fun l => l.elim0)
      D1.bij_fderiv hD1_self_cent (hPrev_central_of_sub D1 hD1_sub hD1_col)
      (fun j => (hD_bdy_prev j).mono_left hD1_sub) hD1_Z_cent hCl_cl hD1_cl hD1_self_tr (fun l => l.elim0) hε20
  let D2 : SmoothCap4D b := D1.collarShear hr2_pos hr2_lt hHalf_le φ₂ hφ2_cd hφ2_supp hφ2_bd
  have hD2_sub : Set.range D2.disc.framing ⊆ Set.range D.disc.framing :=
    (collarShearDisc_range_subset D1.disc hr2_pos hr2_lt hHalf_le φ₂ hφ2_cd hφ2_supp hφ2_bd D1.bij_fderiv).trans hD1_sub
  have hD2_base : ∀ p : StandardHandle, ∃ w : ClosedD2, D2.disc.framing p = D.disc.framing (p.1, w) := fun p => by
    obtain ⟨w₁, hw₁⟩ := sub24_03a1_collarShear_preserves_base D1 hr2_pos hr2_lt hHalf_le φ₂ hφ2_cd hφ2_supp hφ2_bd p
    obtain ⟨w₂, hw₂⟩ := hD1_base (p.1, w₁)
    exact ⟨w₂, hw₁.trans hw₂⟩
  have hD2_col : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → D2.disc.framing p = D.disc.framing p := fun p hp =>
    (collarShearDisc_framing_eq_of_norm_ge D1.disc hr2_pos hr2_lt hHalf_le φ₂ hφ2_cd hφ2_supp hφ2_bd D1.bij_fderiv hp).trans (hD1_col p hp)
  have hD2_t := hε2 hr2_pos hr2_lt φ₂ hφ2_cd hφ2_supp hφ2_bd hφ2_lt
  let pair2 := fun j => Classical.choice (hD2_t.2.2 j)
  have hD1_finDP : D1.disc.doublePoints.Finite := by
    obtain ⟨δ_inj, hδinj0, ε_inj, hεinj0, hinj⟩ := disc_uniform_local_inj D1.disc D1.bij_fderiv
    let S_dp : Set (ClosedD2 × ClosedD2) :=
      {p : ClosedD2 × ClosedD2 | δ_inj ≤ ‖p.1.1 - p.2.1‖ ∧ D1.disc.core p.1 = D1.disc.core p.2}
    have hSdp_cpt : IsCompact S_dp :=
      ((isClosed_le continuous_const
        ((continuous_subtype_val.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd)).norm).inter
        (isClosed_eq (D1.disc.core.continuous.comp continuous_fst)
          (D1.disc.core.continuous.comp continuous_snd))).isCompact
    have hdp_sub : D1.disc.doublePoints ⊆ S_dp := by
      rintro ⟨x, y⟩ ⟨hne, hEq⟩
      refine ⟨?_, hEq⟩
      by_contra hlt; push Not at hlt
      have hneq := hinj (fun _ => 0) contDiff_const (fun _ _ => by simpa using hεinj0)
        (fun _ _ => by rw [fderiv_const_apply]; simpa using hεinj0) x y hlt hne
      rw [sub24_03a1_extMap_core_eq D1.disc x, sub24_03a1_extMap_core_eq D1.disc y] at hneq
      exact hneq hEq
    have hiso : ∀ p : S_dp, ∃ U : Set (ClosedD2 × ClosedD2), IsOpen U ∧ p.1 ∈ U ∧ ∀ q ∈ U ∩ S_dp, q = p.1 := by
      rintro ⟨⟨x, y⟩, ⟨hd, hEq⟩⟩
      have hxy_ne : x ≠ y := fun h => by subst h; simp only [sub_self, norm_zero] at hd; linarith
      have hEqE : D1.disc.extMap (euc2ProdToEuc4 (x.1, 0)) = D1.disc.extMap (euc2ProdToEuc4 (y.1, 0)) := by
        rw [sub24_03a1_extMap_core_eq D1.disc x, sub24_03a1_extMap_core_eq D1.disc y]; exact hEq
      obtain ⟨ρ_st, ε_st, hρst0, hεst0, hst⟩ :=
        local_manifold_transverse_stability_normal_pert orient orient.chartSign_locallyConstant
          D1.disc.contMDiff_extMap D1.disc.contMDiff_extMap hEqE (hD1_self_tr x y hxy_ne hEq)
      obtain ⟨q₀, _, _, _, _, huniq⟩ := hst (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
        (fun _ _ => by simp [hεst0]) (fun _ _ => by simp [hεst0])
      have hq₀_eq : (x.1, y.1) = q₀ := huniq (x.1, y.1) (Metric.mem_closedBall_self hρst0.le)
        (Metric.mem_closedBall_self hρst0.le) hEqE
      let U : Set (ClosedD2 × ClosedD2) :=
        {q | q.1.1 ∈ Metric.ball x.1 ρ_st ∧ q.2.1 ∈ Metric.ball y.1 ρ_st}
      refine ⟨U, (Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_fst)).inter
        (Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_snd)),
        ⟨Metric.mem_ball_self hρst0, Metric.mem_ball_self hρst0⟩, fun ⟨a, b⟩ ⟨⟨ha, hb⟩, _, habEq⟩ => ?_⟩
      have habE : D1.disc.extMap (euc2ProdToEuc4 (a.1, 0)) = D1.disc.extMap (euc2ProdToEuc4 (b.1, 0)) := by
        rw [sub24_03a1_extMap_core_eq D1.disc a, sub24_03a1_extMap_core_eq D1.disc b]; exact habEq
      have hqab := huniq (a.1, b.1) (Metric.ball_subset_closedBall ha) (Metric.ball_subset_closedBall hb) habE
      have hpair : (a.1, b.1) = (x.1, y.1) := hqab.trans hq₀_eq.symm
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hpair)) (Subtype.ext (congrArg Prod.snd hpair))
    choose U hU_open hpU hU_iso using hiso
    obtain ⟨t, ht_cov⟩ := hSdp_cpt.elim_finite_subcover (fun p : S_dp => U p) (fun p => hU_open p)
      (fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hpU ⟨p, hp⟩⟩)
    exact ((t.finite_toSet.image Subtype.val).subset fun p hp => by
      rcases mem_iUnion₂.mp (ht_cov hp) with ⟨b, hbt, hpb⟩
      exact ⟨b, hbt, (hU_iso b p ⟨hpb, hp⟩).symm⟩).subset hdp_sub
  have hD2_finDP : D2.disc.doublePoints.Finite := by
    obtain ⟨e_self, _⟩ := he_self2
    have : Finite {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D1.disc.core p.1 = D1.disc.core p.2} := hD1_finDP.to_subtype
    have : Finite D2.disc.doublePoints := Finite.of_equiv _ e_self
    exact Set.toFinite _
  have hD2_finPrev : ∀ j : Fin mP, {p : ClosedD2 × ClosedD2 | D2.disc.core p.1 = (E_prev j).disc.core p.2}.Finite := by
    intro j
    obtain ⟨hFin, _⟩ := sub24_03a1_quant_stab_left orient D2 (E_prev j)
      (fun u v h => hD2_prev_cent j u v h)
      (fun u v h => hD2_prev_tr j u v h) zero_lt_one
    exact hFin
  -- Pass (iii): finite Sard-shift loop killing all `DP(Dc) ∩ E_base` hits!
  let BadHits (Dc : SmoothCap4D b) : Set ClosedD2 :=
    {u : ClosedD2 | (∃ j : Fin mB, ∃ v : ClosedD2, Dc.disc.core u = (E_base j).disc.core v) ∧
      ∃ u' : ClosedD2, u' ≠ u ∧ Dc.disc.core u' = Dc.disc.core u}
  have hPass3 : ∀ (N : ℕ) (Dc : SmoothCap4D b),
      Set.range Dc.disc.framing ⊆ Set.range D.disc.framing →
      (∀ p : StandardHandle, ∃ w : ClosedD2, Dc.disc.framing p = D.disc.framing (p.1, w)) →
      (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → Dc.disc.framing p = D.disc.framing p) →
      Dc.disc.doublePoints.Finite →
      (∀ x y : ClosedD2, x ≠ y → Dc.disc.core x = Dc.disc.core y → ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 / 2) →
      (∀ (j : Fin mP) (x y : ClosedD2), Dc.disc.core x = (E_prev j).disc.core y →
        ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 ∧
        IsManifoldTransverseAt 4 (discCoreMap4D Dc.disc) (discCoreMap4D (E_prev j).disc) x.1 y.1) →
      (∀ j : Fin mP, {p : ClosedD2 × ClosedD2 | Dc.disc.core p.1 = (E_prev j).disc.core p.2}.Finite) →
      (∀ x : ClosedD2, ‖x.1‖ < 1 / 2 → Dc.disc.core x ∉ ClosedAvoid) →
      Disjoint (Set.range Dc.disc.core) Z_avoid →
      (∀ (j : Fin mB) (u v : ClosedD2), Dc.disc.core u = (E_base j).disc.core v → ‖u.1‖ < 1 / 2 ∧ ‖v.1‖ < 1 / 2) →
      (∀ (j : Fin mB) (u v : ClosedD2), Dc.disc.core u = (E_base j).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D Dc.disc) (discCoreMap4D (E_base j).disc) u.1 v.1) →
      (∀ j : Fin mB, SwarmV5.SwarmFilledPairing r η_pair Z_obs Dc.disc.core (E_base j).disc.core
        {p : ClosedD2 × ClosedD2 | Dc.disc.core p.1 = (E_base j).disc.core p.2}
        (fun p => manifoldTransverseSign4D orient (discCoreMap4D Dc.disc) (discCoreMap4D (E_base j).disc) p.1.1 p.2.1)) →
      ∀ (hBad_fin : (BadHits Dc).Finite), hBad_fin.toFinset.card ≤ N →
      ∃ D' : SmoothCap4D b,
        Set.range D'.disc.framing ⊆ Set.range D.disc.framing ∧
        (∀ p : StandardHandle, ∃ w : ClosedD2, D'.disc.framing p = D.disc.framing (p.1, w)) ∧
        (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → D'.disc.framing p = D.disc.framing p) ∧
        D'.disc.doublePoints.Finite ∧
        (∀ x y : ClosedD2, x ≠ y → D'.disc.core x = D'.disc.core y → ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 / 2) ∧
        (∀ (j : Fin mP) (x y : ClosedD2), D'.disc.core x = (E_prev j).disc.core y →
          ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 ∧
          IsManifoldTransverseAt 4 (discCoreMap4D D'.disc) (discCoreMap4D (E_prev j).disc) x.1 y.1) ∧
        (∀ j : Fin mP, {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = (E_prev j).disc.core p.2}.Finite) ∧
        (∀ x : ClosedD2, ‖x.1‖ < 1 / 2 → D'.disc.core x ∉ ClosedAvoid) ∧
        Disjoint (Set.range D'.disc.core) Z_avoid ∧
        (∀ (j : Fin mB) (u v : ClosedD2), D'.disc.core u = (E_base j).disc.core v → ‖u.1‖ < 1 / 2 ∧ ‖v.1‖ < 1 / 2) ∧
        (∀ (j : Fin mB) (u v : ClosedD2), D'.disc.core u = (E_base j).disc.core v →
          IsManifoldTransverseAt 4 (discCoreMap4D D'.disc) (discCoreMap4D (E_base j).disc) u.1 v.1) ∧
        (∀ j : Fin mB, Nonempty (SwarmV5.SwarmFilledPairing r η_pair Z_obs D'.disc.core (E_base j).disc.core
          {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = (E_base j).disc.core p.2}
          (fun p => manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D (E_base j).disc) p.1.1 p.2.1))) ∧
        (∀ (j : Fin mB) (u v : ClosedD2), D'.disc.core u = (E_base j).disc.core v →
          ∀ u' : ClosedD2, D'.disc.core u' = D'.disc.core u → u' = u) := by
    intro N
    induction N with
    | zero =>
      intro Dc hsub hbase hcol hfinDP hselfC hprev hprevF hcl hdisjZ hin htr hpair hBad_fin hcard
      have hemp : hBad_fin.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      refine ⟨Dc, hsub, hbase, hcol, hfinDP, hselfC, hprev, hprevF, hcl, hdisjZ, hin, htr,
        fun j => ⟨hpair j⟩, fun j u v hEq u' hu' => ?_⟩
      by_contra hne
      have hu_mem : u ∈ hBad_fin.toFinset := hBad_fin.mem_toFinset.mpr ⟨⟨j, v, hEq⟩, u', hne, hu'⟩
      rw [hemp] at hu_mem; exact Finset.notMem_empty u hu_mem
    | succ N ih =>
      intro Dc hsub hbase hcol hfinDP hselfC hprev hprevF hcl hdisjZ hin htr hpair hBad_fin hcard
      by_cases hne : hBad_fin.toFinset.Nonempty
      · obtain ⟨u₀, hu₀_fs⟩ := hne
        have hu₀_bad : u₀ ∈ BadHits Dc := hBad_fin.mem_toFinset.mp hu₀_fs
        obtain ⟨⟨j₀, v₀, hMeet₀⟩, _, _, _⟩ := hu₀_bad
        have hu₀_half : ‖u₀.1‖ < 1 / 2 := (hin j₀ u₀ v₀ hMeet₀).1
        have hv₀_half : ‖v₀.1‖ < 1 / 2 := (hin j₀ u₀ v₀ hMeet₀).2
        have hTr₀ : manifoldTransverseSign4D orient (discCoreMap4D Dc.disc) (discCoreMap4D (E_base j₀).disc) u₀.1 v₀.1 ≠ 0 :=
          (manifoldTransverseSign4D_ne_zero_iff_transverse orient
            (by simpa [discCoreMap4D_eq_core] using hMeet₀)).mpr (htr j₀ u₀ v₀ hMeet₀)
        let AllB_U : Set ClosedD2 :=
          ⋃ j : Fin mB, Prod.fst '' {p : ClosedD2 × ClosedD2 | Dc.disc.core p.1 = (E_base j).disc.core p.2}
        have hAllU_fin : AllB_U.Finite := Set.finite_iUnion fun j => (hpair j).finite.image Prod.fst
        let OtherU : Set (Euc 2) := (Subtype.val '' AllB_U) \ {u₀.1}
        have hOtherU_fin : OtherU.Finite := (hAllU_fin.image _).sdiff
        let OtherImg : Set M := (Dc.disc.core '' AllB_U) \ {Dc.disc.core u₀}
        have hOtherImg_fin : OtherImg.Finite := (hAllU_fin.image _).sdiff
        have hρ_u : ∃ d > 0, ∀ u ∈ OtherU, 4 * d < ‖u - u₀.1‖ := by
          let s := hOtherU_fin.toFinset
          by_cases hs : s.Nonempty
          · let m := s.inf' hs fun a => ‖a - u₀.1‖
            have hm : 0 < m := (Finset.lt_inf'_iff hs).mpr fun a ha =>
              norm_pos_iff.mpr (sub_ne_zero.mpr ((hOtherU_fin.mem_toFinset.mp ha).2))
            refine ⟨m / 5, by positivity, fun u hu => ?_⟩
            have hle : m ≤ ‖u - u₀.1‖ := Finset.inf'_le (f := fun a => ‖a - u₀.1‖) (hOtherU_fin.mem_toFinset.mpr hu)
            linarith
          · exact ⟨1 / 8, by norm_num, fun u hu => False.elim (hs ⟨u, hOtherU_fin.mem_toFinset.mpr hu⟩)⟩
        obtain ⟨d_u, hdu0, hdu⟩ := hρ_u
        let K_for : Set M := OtherImg ∪ ⋃ j : {j : Fin mB // j ≠ j₀}, Set.range (E_base j.1).disc.core
        have hKfor_cl : IsClosed K_for :=
          hOtherImg_fin.isClosed.union (isClosed_iUnion_of_finite fun j =>
            (isCompact_range (E_base j.1).disc.core.continuous).isClosed)
        have hu₀_not_Kfor : Dc.disc.core u₀ ∉ K_for := by
          rintro (hO | hE)
          · exact hO.2 rfl
          · rcases Set.mem_iUnion.mp hE with ⟨⟨j, hjj₀⟩, v, hv⟩
            have hZmem : (E_base j₀).disc.core v₀ ∈ Z_avoid :=
              hBase_cross_sub_Z j₀ j hjj₀.symm v₀ v (hMeet₀.symm.trans hv.symm)
            exact Set.disjoint_left.mp hdisjZ ⟨u₀, rfl⟩ (hMeet₀ ▸ hZmem)
        obtain ⟨d_for, hdfor0, hdfor⟩ :=
          Metric.isOpen_iff.mp (hKfor_cl.isOpen_compl.preimage Dc.disc.core.continuous) u₀ hu₀_not_Kfor
        let ρ_max : ℝ := min (min d_u (d_for / 4)) ((1 / 2 - ‖u₀.1‖) / 4)
        have hρmax0 : 0 < ρ_max := lt_min (lt_min hdu0 (by positivity)) (by linarith)
        let C_ball : Set ClosedD2 := {u : ClosedD2 | ‖u.1 - u₀.1‖ ≤ ρ_max}
        have hCball_cpt : IsCompact C_ball :=
          (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).isCompact
        have : CompactSpace C_ball := isCompact_iff_compactSpace.mp hCball_cpt
        obtain ⟨ε_for, hεfor0, hεfor⟩ := sub24_03a1_compact_closed_avoid (A := C_ball)
          (F := fun q : C_ball × Euc 2 => Dc.disc.extMap (euc2ProdToEuc4 (q.1.1.1, q.2)))
          (Dc.disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
            ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)))
          hKfor_cl (fun a => by
            rw [sub24_03a1_extMap_core_eq Dc.disc a.1]
            have ha_le : ‖a.1.1 - u₀.1‖ ≤ ρ_max := a.2
            have hlt : dist a.1 u₀ < d_for := by
              rw [Subtype.dist_eq, dist_eq_norm]
              have : ρ_max ≤ d_for / 4 := (min_le_left _ _).trans (min_le_right _ _)
              linarith
            exact hdfor hlt)
        obtain ⟨ε_mb, hεmb0, hεmb⟩ := hJointThresh Dc hin htr hpair
        choose _ ε_pr hεpr0 hεpr using fun j : Fin mP =>
          sub24_03a1_quant_stab_left orient Dc (E_prev j)
            (fun u v h => ⟨(hprev j u v h).1, (hprev j u v h).2.1⟩)
            (fun u v h => (manifoldTransverseSign4D_ne_zero_iff_transverse orient
              (by simpa [discCoreMap4D_eq_core] using h)).mpr (hprev j u v h).2.2)
            zero_lt_one
        let ε_prev_min : ℝ :=
          if hneP : (Finset.univ : Finset (Fin mP)).Nonempty then
            (Finset.univ : Finset (Fin mP)).inf' hneP ε_pr
          else 1
        have hεpr_min0 : 0 < ε_prev_min := by
          dsimp only [ε_prev_min]; split_ifs with hneP
          · exact (Finset.lt_inf'_iff hneP).mpr fun j _ => hεpr0 j
          · exact zero_lt_one
        obtain ⟨_, ε_st0, hεst00, hst0⟩ :=
          sub24_03a1_quant_stab_left orient Dc (E_base j₀)
            (fun u v h => ⟨(hin j₀ u v h).1, (hin j₀ u v h).2.trans (by norm_num)⟩)
            (fun u v h => (manifoldTransverseSign4D_ne_zero_iff_transverse orient
              (by simpa [discCoreMap4D_eq_core] using h)).mpr (htr j₀ u v h))
            (half_pos hρmax0)
        let ε_c1 : ℝ := min (min ε_for ε_mb) (min ε_prev_min ε_st0)
        have hεc10 : 0 < ε_c1 := lt_min (lt_min hεfor0 hεmb0) (lt_min hεpr_min0 hεst00)
        let Z_bad : Set M := Z_avoid ∪ {Dc.disc.core u₀}
        have hZbad_fin : Z_bad.Finite := hZav_fin.union (Set.finite_singleton _)
        let OuterDc : Set M := Dc.disc.core '' {a : ClosedD2 | (1 / 2 : ℝ) ≤ ‖a.1‖}
        have hOuterDc_cl : IsClosed OuterDc :=
          ((isClosed_le continuous_const continuous_subtype_val.norm).isCompact.image Dc.disc.core.continuous).isClosed
        let Cl_all : Set M := ClosedAvoid ∪ Z_avoid ∪ OuterDc
        have hClall_cl : IsClosed Cl_all := (hCl_cl.union hZav_fin.isClosed).union hOuterDc_cl
        have hClall_av : ∀ x : ClosedD2, ‖x.1‖ < 1 / 2 → Dc.disc.core x ∉ Cl_all := by
          intro x hx hmem
          rcases hmem with (h1 | h2) | ⟨a, haR, haEq⟩
          · exact hcl x hx h1
          · exact Set.disjoint_left.mp hdisjZ ⟨x, rfl⟩ h2
          · have haR' : (1 / 2 : ℝ) ≤ ‖a.1‖ := haR
            have hax_ne : a ≠ x := fun h => by subst h; linarith
            exact not_lt_of_ge haR' (hselfC a x hax_ne haEq).1
        obtain ⟨r₀, ρ, hr₀_pos, hr₀_lt, φ, hφ_cd, hφ_supp, hφ_bd, hρ0, hρ_le_max, hφ_out, hφ_c1,
            hDP'_fin, hClall', _, hcl_ne_u0, u₁, v₁, hu₁_ball, _, hMeet₁, _, hu₁_noDP⟩ :=
          sub32_single_hit_sard_shift orient Dc (E_base j₀) hfinDP hu₀_half hv₀_half hMeet₀ hTr₀
            (hpair j₀).finite hZbad_fin hClall_cl hClall_av hρmax0 hεc10
        let Dc' : SmoothCap4D b := Dc.collarShear hr₀_pos hr₀_lt hHalf_le φ hφ_cd hφ_supp hφ_bd
        have hDc'_core : ∀ x : ClosedD2, Dc'.disc.core x = Dc.disc.extMap (euc2ProdToEuc4 (x.1, φ x.1)) :=
          fun x => collarShearDisc_core_eq Dc.disc hr₀_pos hr₀_lt hHalf_le φ hφ_cd hφ_supp hφ_bd Dc.bij_fderiv x
        have hDc'_eq_out : ∀ x : ClosedD2, ρ ≤ ‖x.1 - u₀.1‖ → Dc'.disc.core x = Dc.disc.core x := fun x hx => by
          rw [hDc'_core x, hφ_out x.1 hx, sub24_03a1_extMap_core_eq Dc.disc x]
        have hDc'_eq_half : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → Dc'.disc.framing p = Dc.disc.framing p :=
          fun p hp => collarShearDisc_framing_eq_of_norm_ge Dc.disc hr₀_pos hr₀_lt hHalf_le φ hφ_cd hφ_supp hφ_bd Dc.bij_fderiv hp
        have hDc'_sub : Set.range Dc'.disc.framing ⊆ Set.range D.disc.framing :=
          (collarShearDisc_range_subset Dc.disc hr₀_pos hr₀_lt hHalf_le φ hφ_cd hφ_supp hφ_bd Dc.bij_fderiv).trans hsub
        have hDc'_base : ∀ p : StandardHandle, ∃ w : ClosedD2, Dc'.disc.framing p = D.disc.framing (p.1, w) := fun p => by
          obtain ⟨w₁, hw₁⟩ := sub24_03a1_collarShear_preserves_base Dc hr₀_pos hr₀_lt hHalf_le φ hφ_cd hφ_supp hφ_bd p
          obtain ⟨w₂, hw₂⟩ := hbase (p.1, w₁)
          exact ⟨w₂, hw₁.trans hw₂⟩
        have hDc'_col : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → Dc'.disc.framing p = D.disc.framing p := fun p hp =>
          (hDc'_eq_half p hp).trans (hcol p hp)
        have hDc'_selfC : ∀ x y : ClosedD2, x ≠ y → Dc'.disc.core x = Dc'.disc.core y → ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 / 2 := by
          have h1 : ∀ a b : ClosedD2, a ≠ b → Dc'.disc.core a = Dc'.disc.core b → ‖a.1‖ < 1 / 2 := by
            intro a b hab hE
            by_contra hge; push Not at hge
            have ha_eq : Dc'.disc.core a = Dc.disc.core a := hDc'_eq_half (a, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) hge
            by_cases hb_ge : (1 / 2 : ℝ) ≤ ‖b.1‖
            · have hb_eq : Dc'.disc.core b = Dc.disc.core b := hDc'_eq_half (b, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) hb_ge
              exact not_lt_of_ge hge (hselfC a b hab (ha_eq.symm.trans (hE.trans hb_eq))).1
            · exact hClall' b (not_le.mp hb_ge) (Or.inr ⟨a, hge, ha_eq.symm.trans hE⟩)
          exact fun x y hxy hEq => ⟨h1 x y hxy hEq, h1 y x hxy.symm hEq.symm⟩
        have hφ_mb : ∀ u : Euc 2, ‖φ u‖ < ε_mb ∧ ‖fderiv ℝ φ u‖ < ε_mb := fun u =>
          ⟨(hφ_c1 u).1.trans_le ((min_le_left _ _).trans (min_le_right _ _)),
           (hφ_c1 u).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
        have hDc'_mb := hεmb hr₀_pos hr₀_lt φ hφ_cd hφ_supp hφ_bd hφ_mb
        let pair' := fun j => Classical.choice (hDc'_mb.2.2 j)
        have hDc'_cl : ∀ x : ClosedD2, ‖x.1‖ < 1 / 2 → Dc'.disc.core x ∉ ClosedAvoid := fun x hx hm =>
          hClall' x hx (Or.inl (Or.inl hm))
        have hDc'_disjZ : Disjoint (Set.range Dc'.disc.core) Z_avoid := by
          rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hZ
          by_cases hx_half : ‖x.1‖ < 1 / 2
          · exact hClall' x hx_half (Or.inl (Or.inr hZ))
          · have hEq : Dc'.disc.core x = Dc.disc.core x :=
              hDc'_eq_half (x, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) (not_lt.mp hx_half)
            rw [hEq] at hZ
            exact Set.disjoint_left.mp hdisjZ ⟨x, rfl⟩ hZ
        have hDc'_prev_all : ∀ j : Fin mP,
            (∀ x y : ClosedD2, Dc'.disc.core x = (E_prev j).disc.core y →
              ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 ∧
              IsManifoldTransverseAt 4 (discCoreMap4D Dc'.disc) (discCoreMap4D (E_prev j).disc) x.1 y.1) ∧
            {p : ClosedD2 × ClosedD2 | Dc'.disc.core p.1 = (E_prev j).disc.core p.2}.Finite := by
          intro j
          have hle : ε_c1 ≤ ε_pr j := by
            have hneP : (Finset.univ : Finset (Fin mP)).Nonempty := ⟨j, Finset.mem_univ j⟩
            have h1 : ε_prev_min ≤ ε_pr j := by
              dsimp only [ε_prev_min]; split_ifs
              exact Finset.inf'_le (f := ε_pr) (Finset.mem_univ j)
            exact ((min_le_right _ _).trans (min_le_left _ _)).trans h1
          obtain ⟨eP, heP⟩ := hεpr j hr₀_pos hr₀_lt φ hφ_cd hφ_supp hφ_bd
            (fun u => ⟨(hφ_c1 u).1.trans_le hle, (hφ_c1 u).2.trans_le hle⟩)
          have hFinP : {p : ClosedD2 × ClosedD2 | Dc'.disc.core p.1 = (E_prev j).disc.core p.2}.Finite := by
            have : Finite {p : ClosedD2 × ClosedD2 | Dc.disc.core p.1 = (E_prev j).disc.core p.2} := (hprevF j).to_subtype
            have : Finite {p : ClosedD2 × ClosedD2 | Dc'.disc.core p.1 = (E_prev j).disc.core p.2} := Finite.of_equiv _ eP
            exact Set.toFinite _
          refine ⟨fun x y hEq => ?_, hFinP⟩
          have hcent := hPrev_central_of_sub Dc' hDc'_sub hDc'_col j x y hEq
          refine ⟨hcent.1, hcent.2, ?_⟩
          let q : {p : ClosedD2 × ClosedD2 | Dc'.disc.core p.1 = (E_prev j).disc.core p.2} := ⟨(x, y), hEq⟩
          let p := eP.symm q
          have hs := (heP p).2.2; rw [eP.apply_symm_apply] at hs
          have hne0 : manifoldTransverseSign4D orient (discCoreMap4D Dc'.disc) (discCoreMap4D (E_prev j).disc) x.1 y.1 ≠ 0 := by
            rw [hs]
            have hpEq : discCoreMap4D Dc.disc p.1.1.1 = discCoreMap4D (E_prev j).disc p.1.2.1 := by
              rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact p.2
            exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hpEq).mpr (hprev j p.1.1 p.1.2 p.2).2.2
          have hqEq : discCoreMap4D Dc'.disc x.1 = discCoreMap4D (E_prev j).disc y.1 := by
            rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
          exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hqEq).mp hne0
        have hCball_avoid_Kfor : ∀ u : ClosedD2, ‖u.1 - u₀.1‖ ≤ ρ → Dc'.disc.core u ∉ K_for := fun u hu => by
          rw [hDc'_core u]
          exact hεfor ⟨u, hu.trans hρ_le_max⟩ (φ u.1)
            ((hφ_c1 u.1).1.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        have hBad'_fin : (BadHits Dc').Finite :=
          (Set.finite_iUnion fun j : Fin mB => (pair' j).finite.image Prod.fst).subset fun u hu => by
            rcases hu.1 with ⟨j, v, hEq⟩; exact Set.mem_iUnion.mpr ⟨j, (u, v), hEq, rfl⟩
        obtain ⟨e0, he0⟩ := hst0 hr₀_pos hr₀_lt φ hφ_cd hφ_supp hφ_bd
          (fun u => ⟨(hφ_c1 u).1.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
                     (hφ_c1 u).2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩)
        have hu1_uniq_in_ball : ∀ u v : ClosedD2, ‖u.1 - u₀.1‖ ≤ ρ → Dc'.disc.core u = (E_base j₀).disc.core v → u = u₁ := by
          intro u v hu hEq
          let q : {p : ClosedD2 × ClosedD2 | Dc'.disc.core p.1 = (E_base j₀).disc.core p.2} := ⟨(u, v), hEq⟩
          let q1 : {p : ClosedD2 × ClosedD2 | Dc'.disc.core p.1 = (E_base j₀).disc.core p.2} := ⟨(u₁, v₁), hMeet₁⟩
          let p := e0.symm q
          let p1 := e0.symm q1
          have hp_cl := (he0 p).1; rw [e0.apply_symm_apply] at hp_cl
          have hp1_cl := (he0 p1).1; rw [e0.apply_symm_apply] at hp1_cl
          have hp_eq_u0 : p.1.1 = u₀ := by
            by_contra hne
            have hmemO : p.1.1.1 ∈ OtherU :=
              ⟨⟨p.1.1, Set.mem_iUnion.mpr ⟨j₀, p.1, p.2, rfl⟩, rfl⟩, fun h => hne (Subtype.ext h)⟩
            have hgt := hdu p.1.1.1 hmemO
            have htri := norm_add_le (p.1.1.1 - u.1) (u.1 - u₀.1)
            simp only [sub_add_sub_cancel] at htri
            have hrev : ‖p.1.1.1 - u.1‖ = ‖u.1 - p.1.1.1‖ := norm_sub_rev _ _
            have hle_du : ρ_max ≤ d_u := (min_le_left _ _).trans (min_le_left _ _)
            linarith [hp_cl, hu, hρ_le_max, hle_du]
          have hp1_eq_u0 : p1.1.1 = u₀ := by
            by_contra hne
            have hmemO : p1.1.1.1 ∈ OtherU :=
              ⟨⟨p1.1.1, Set.mem_iUnion.mpr ⟨j₀, p1.1, p1.2, rfl⟩, rfl⟩, fun h => hne (Subtype.ext h)⟩
            have hgt := hdu p1.1.1.1 hmemO
            have htri := norm_add_le (p1.1.1.1 - u₁.1) (u₁.1 - u₀.1)
            simp only [sub_add_sub_cancel] at htri
            have hrev : ‖p1.1.1.1 - u₁.1‖ = ‖u₁.1 - p1.1.1.1‖ := norm_sub_rev _ _
            have hu1_le : ‖u₁.1 - u₀.1‖ < ρ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hu₁_ball
            have hle_du : ρ_max ≤ d_u := (min_le_left _ _).trans (min_le_left _ _)
            linarith [hp1_cl, hu1_le, hρ_le_max, hle_du]
          have hp_eq_p1 : p = p1 := by
            apply Subtype.ext; apply Prod.ext
            · exact hp_eq_u0.trans hp1_eq_u0.symm
            · have hEqV : (E_base j₀).disc.core p.1.2 = (E_base j₀).disc.core p1.1.2 := by
                rw [← p.2, ← p1.2, hp_eq_u0, hp1_eq_u0]
              by_contra hvne
              exact Set.disjoint_left.mp hdisjZ ⟨u₀, rfl⟩
                (by rw [← hp_eq_u0, p.2]; exact hBase_dp_sub_Z j₀ p.1.2 p1.1.2 hvne hEqV)
          have hq_eq : q = q1 := by
            have := congrArg e0 hp_eq_p1
            rwa [e0.apply_symm_apply, e0.apply_symm_apply] at this
          exact congrArg (fun a => a.1.1) hq_eq
        have hBad'_sub : BadHits Dc' ⊆ BadHits Dc \ {u₀} := by
          rintro u ⟨⟨j, v, hEq⟩, u', hu'ne, hu'Eq⟩
          by_cases hu_in : ‖u.1 - u₀.1‖ ≤ ρ
          · by_cases hjj0 : j = j₀
            · subst hjj0
              have hu1 := hu1_uniq_in_ball u v hu_in hEq
              subst hu1
              exact False.elim (hu'ne (hu₁_noDP u' hu'Eq))
            · exact False.elim (hCball_avoid_Kfor u hu_in (Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hjj0⟩, v, hEq.symm⟩)))
          · push Not at hu_in
            have hDc'_u : Dc'.disc.core u = Dc.disc.core u := hDc'_eq_out u hu_in.le
            have hu_ne_u0 : u ≠ u₀ := fun h => by subst h; simp only [sub_self, norm_zero] at hu_in; linarith
            refine ⟨⟨⟨j, v, hDc'_u.symm.trans hEq⟩, ?_⟩, hu_ne_u0⟩
            by_cases hu'_in : ‖u'.1 - u₀.1‖ ≤ ρ
            · exfalso
              have hEq' : Dc'.disc.core u' = Dc.disc.core u := hu'Eq.trans hDc'_u
              by_cases himg : Dc.disc.core u = Dc.disc.core u₀
              · exact hcl_ne_u0 (Or.inr rfl) u' (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])) (hEq'.trans himg)
              · exact hCball_avoid_Kfor u' hu'_in
                  (Or.inl ⟨⟨u, Set.mem_iUnion.mpr ⟨j, (u, v), hDc'_u.symm.trans hEq, rfl⟩, hEq'.symm⟩,
                    by change Dc'.disc.core u' ≠ Dc.disc.core u₀; rw [hEq']; exact himg⟩)
            · push Not at hu'_in
              exact ⟨u', hu'ne, (hDc'_eq_out u' hu'_in.le).symm.trans (hu'Eq.trans hDc'_u)⟩
        have hcard' : hBad'_fin.toFinset.card ≤ N := by
          have hsub_fs : hBad'_fin.toFinset ⊆ hBad_fin.toFinset.erase u₀ := by
            intro u hu
            have h1 := hBad'_sub (hBad'_fin.mem_toFinset.mp hu)
            exact Finset.mem_erase.mpr ⟨h1.2, hBad_fin.mem_toFinset.mpr h1.1⟩
          have h1 := Finset.card_le_card hsub_fs
          rw [Finset.card_erase_of_mem hu₀_fs] at h1
          omega
        exact ih Dc' hDc'_sub hDc'_base hDc'_col hDP'_fin hDc'_selfC (fun j => (hDc'_prev_all j).1)
          (fun j => (hDc'_prev_all j).2) hDc'_cl hDc'_disjZ hDc'_mb.1 hDc'_mb.2.1
          pair' hBad'_fin hcard'
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨Dc, hsub, hbase, hcol, hfinDP, hselfC, hprev, hprevF, hcl, hdisjZ, hin, htr,
          fun j => ⟨hpair j⟩, fun j u v hEq u' hu' => ?_⟩
        by_contra hne'
        have hu_mem : u ∈ hBad_fin.toFinset := hBad_fin.mem_toFinset.mpr ⟨⟨j, v, hEq⟩, u', hne', hu'⟩
        rw [hne] at hu_mem; exact Finset.notMem_empty u hu_mem
  have hBad2_fin : (BadHits D2).Finite :=
    (Set.finite_iUnion fun j : Fin mB => (pair2 j).finite.image Prod.fst).subset fun u hu => by
      rcases hu.1 with ⟨j, v, hEq⟩; exact Set.mem_iUnion.mpr ⟨j, (u, v), hEq, rfl⟩
  exact hPass3 hBad2_fin.toFinset.card D2 hD2_sub hD2_base hD2_col hD2_finDP hD2_self_cent
    (fun j x y h => ⟨(hD2_prev_cent j x y h).1, (hD2_prev_cent j x y h).2,
      (manifoldTransverseSign4D_ne_zero_iff_transverse orient
        (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact h)).mp (hD2_prev_tr j x y h)⟩)
    hD2_finPrev hD2_cl hD2_disjZ hD2_t.1 hD2_t.2.1 pair2 hBad2_fin le_rfl

end HalfCollarCleanEngine

#print axioms sub24_hasControlDiameter_thickening
#print axioms sub24_c1_pair_transfer_threshold_half
#print axioms sub24_single_parCap_clean_step_half

end Poincare4DModern.Core
