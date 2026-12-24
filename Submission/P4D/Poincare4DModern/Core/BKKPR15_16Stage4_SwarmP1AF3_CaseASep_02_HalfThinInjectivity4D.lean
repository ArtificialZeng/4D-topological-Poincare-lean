import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellPrethinEmbeddedGeneric4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTwoRoundS2_03_GeneralIntegration_V5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# CaseASep Module 02: Outer-Half-Collar-Preserving Thinning for Global Framing Injectivity

Proves the pure geometric thinning engine for `SmoothCap4D.thinHalfCollar_v5`:
1. **`caseASep_exists_open_nhd_injOn`**: Any continuous locally injective map from a compact metric
   space that is injective on a closed subset `S` is injective on an open neighborhood of `S`.
2. **`caseASep_thinHalfCollar_monotone_nhd`** & **`caseASep_thinHalfCollar_inner_monotone_nhd`**:
   As `(ρ, a) → (0⁺, (1/2)⁻)`, `thinHalfCollar_v5` maps all of `StandardHandle` into any open
   neighborhood of `S_half := {p | p.2 = 0 ∨ 1/2 ≤ ‖p.1‖}`, and maps `{‖p.1‖ ≤ 1/2}` into any open
   neighborhood of `S_inner := {p | (p.2 = 0 ∧ ‖p.1‖ ≤ 1/2) ∨ ‖p.1‖ = 1/2}`, monotonically in `ρ`
   and `a`.
3. **`caseASep_exists_thinHalfCollar_family_inj_pw_avoid`**: Simultaneous outer-half-collar-preserving
   thinning of any locally finite cap family whose `S_half`-images are injective and pairwise
   disjoint, yielding globally injective, pairwise disjoint full framings avoiding per-index closed
   inner obstacles on `{‖p.1‖ ≤ 1/2}`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- The core-union-outer-half compact subset of `StandardHandle`. -/
def caseASepSHalf : Set StandardHandle :=
  {p : StandardHandle | (p.2 : Euc 2) = 0 ∨ (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}

/-- The inner-core-union-mid-sphere compact subset of `StandardHandle`. -/
def caseASepSInner : Set StandardHandle :=
  {p : StandardHandle | ((p.2 : Euc 2) = 0 ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2) ∨ ‖(p.1 : Euc 2)‖ = 1 / 2}

lemma caseASepSHalf_isClosed : IsClosed caseASepSHalf :=
  (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).union
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm)

lemma caseASepSHalf_isCompact : IsCompact caseASepSHalf :=
  caseASepSHalf_isClosed.isCompact

lemma caseASepSInner_isClosed : IsClosed caseASepSInner :=
  ((isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).inter
    (isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const)).union
    (isClosed_eq (continuous_subtype_val.comp continuous_fst).norm continuous_const)

lemma caseASepSInner_isCompact : IsCompact caseASepSInner :=
  caseASepSInner_isClosed.isCompact

/-- Any locally injective continuous map from a compact metric space that is injective on a closed
subset `S` is injective on an open neighborhood of `S`. -/
theorem caseASep_exists_open_nhd_injOn
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : C(X, Y))
    (hLoc : ∀ x : X, ∃ U ∈ 𝓝 x, Set.InjOn f U)
    {S : Set X} (hS_cl : IsClosed S) (hInj : Set.InjOn f S) :
    ∃ U : Set X, IsOpen U ∧ S ⊆ U ∧ Set.InjOn f U := by
  classical
  have hOpenLoc : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ Set.InjOn f V := fun x => by
    obtain ⟨W, hW, hWinj⟩ := hLoc x
    obtain ⟨V, hVW, hVopen, hxV⟩ := _root_.mem_nhds_iff.mp hW
    exact ⟨V, hVopen, hxV, hWinj.mono hVW⟩
  choose V hV_open hxV hV_inj using hOpenLoc
  let DiagOpen : Set (X × X) := ⋃ x : X, V x ×ˢ V x
  have hDiag_open : IsOpen DiagOpen :=
    isOpen_iUnion fun x => (hV_open x).prod (hV_open x)
  let EqSet : Set (X × X) := {pq : X × X | f pq.1 = f pq.2}
  have hEq_cl : IsClosed EqSet :=
    isClosed_eq (f.continuous.comp continuous_fst) (f.continuous.comp continuous_snd)
  let Bad : Set (X × X) := EqSet \ DiagOpen
  have hBad_cl : IsClosed Bad := hEq_cl.sdiff hDiag_open
  have hSub : S ×ˢ S ⊆ Badᶜ := by
    rintro ⟨p, q⟩ ⟨hp, hq⟩ ⟨hfeq, hnotD⟩
    have hpq : p = q := hInj hp hq hfeq
    subst hpq
    exact hnotD (mem_iUnion.mpr ⟨p, hxV p, hxV p⟩)
  obtain ⟨δ, hδ0, hThick⟩ :=
    (hS_cl.isCompact.prod hS_cl.isCompact).exists_thickening_subset_open hBad_cl.isOpen_compl hSub
  refine ⟨Metric.thickening δ S, Metric.isOpen_thickening, Metric.self_subset_thickening hδ0 S, ?_⟩
  intro p hp q hq hfeq
  obtain ⟨p', hp', hdp⟩ := Metric.mem_thickening_iff.mp hp
  obtain ⟨q', hq', hdq⟩ := Metric.mem_thickening_iff.mp hq
  have hpq_thick : (p, q) ∈ Metric.thickening δ (S ×ˢ S) := by
    refine Metric.mem_thickening_iff.mpr ⟨(p', q'), ⟨hp', hq'⟩, ?_⟩
    exact max_lt hdp hdq
  have hnotBad : (p, q) ∉ Bad := hThick hpq_thick
  have hInDiag : (p, q) ∈ DiagOpen := by
    by_contra hnot
    exact hnotBad ⟨hfeq, hnot⟩
  rcases mem_iUnion.mp hInDiag with ⟨x, hpx, hqx⟩
  exact hV_inj x hpx hqx hfeq

/-- Pointwise handle action of `preparedThinMap ρ a`. -/
def caseASepThinHandle {ρ a : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (p : StandardHandle) : StandardHandle :=
  let s : ℝ := thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖)
  (p.1, ⟨s • p.2.1, by
    have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
    have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)

lemma caseASepThinHandle_apply_framing
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {ρ a : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (ha0 : 0 < a) (ha1 : a < 1 / 2) (p : StandardHandle) :
    (C.thinHalfCollar_v5 hρ0 hρ1 ha0 ha1).disc.framing p =
      C.disc.framing (caseASepThinHandle (a := a) hρ0 hρ1 p) := by
  rw [← (C.thinHalfCollar_v5 hρ0 hρ1 ha0 ha1).disc.extMap_eq, ← C.disc.extMap_eq]
  change C.disc.extMap (preparedThinMap ρ a (euc2ProdToEuc4 (p.1.1, p.2.1))) = _
  rw [preparedThinMap_product_eq_v3]
  rfl

lemma caseASepThinHandle_injective {ρ a : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    Function.Injective (caseASepThinHandle (a := a) hρ0 hρ1) := by
  intro p₁ p₂ h
  have h1 : p₁.1 = p₂.1 := by simpa [caseASepThinHandle] using congrArg Prod.fst h
  have h2val : thinNormalScale ρ (2 * a) (2 * ‖(p₁.1 : Euc 2)‖) • (p₁.2 : Euc 2) =
      thinNormalScale ρ (2 * a) (2 * ‖(p₂.1 : Euc 2)‖) • (p₂.2 : Euc 2) := by
    simpa [caseASepThinHandle] using congrArg (fun q : StandardHandle => (q.2 : Euc 2)) h
  rw [h1] at h2val
  have hs_ne : thinNormalScale ρ (2 * a) (2 * ‖(p₂.1 : Euc 2)‖) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le hρ0 (thinNormalScale_bounds hρ1 _).1)
  have h2 : p₁.2 = p₂.2 := Subtype.ext (smul_right_injective (Euc 2) hs_ne h2val)
  exact Prod.ext h1 h2

/-- Monotone threshold lemma: for any open neighborhood `U` of `caseASepSHalf`, there exist
`ρ₀ ∈ (0, 1]` and `a₀ ∈ (0, 1/2)` such that `caseASepThinHandle` maps ALL of `StandardHandle`
into `U` whenever `0 < ρ ≤ ρ₀` and `a₀ ≤ a < 1/2`. -/
theorem caseASep_thinHalfCollar_monotone_nhd
    {U : Set StandardHandle} (hU_open : IsOpen U) (hSub : caseASepSHalf ⊆ U) :
    ∃ (ρ₀ a₀ : ℝ), 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ 0 < a₀ ∧ a₀ < 1 / 2 ∧
      ∀ {ρ a : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (_ha0 : 0 < a) (_ha1 : a < 1 / 2),
        ρ ≤ ρ₀ → a₀ ≤ a → ∀ p : StandardHandle, caseASepThinHandle (a := a) hρ0 hρ1 p ∈ U := by
  let S : Set StandardHandle := Uᶜ
  have hS_cpt : IsCompact S := hU_open.isClosed_compl.isCompact
  by_cases hS_ne : S.Nonempty
  · have hcont_u : Continuous (fun p : StandardHandle => ‖(p.1 : Euc 2)‖) :=
      (continuous_subtype_val.comp continuous_fst).norm
    have hcont_v : Continuous (fun p : StandardHandle => ‖(p.2 : Euc 2)‖) :=
      (continuous_subtype_val.comp continuous_snd).norm
    obtain ⟨pu, hpu, hpu_max⟩ := hS_cpt.exists_isMaxOn hS_ne hcont_u.continuousOn
    obtain ⟨pv, hpv, hpv_min⟩ := hS_cpt.exists_isMinOn hS_ne hcont_v.continuousOn
    have hpu_lt : ‖(pu.1 : Euc 2)‖ < 1 / 2 :=
      lt_of_not_ge fun hge => hpu (hSub (Or.inr hge))
    have hpv_pos : 0 < ‖(pv.2 : Euc 2)‖ := by
      refine lt_of_le_of_ne (norm_nonneg _) fun heq => ?_
      exact hpv (hSub (Or.inl (norm_eq_zero.mp heq.symm)))
    let a₀ : ℝ := max (1 / 4) ((‖(pu.1 : Euc 2)‖ + 1 / 2) / 2)
    have ha₀_pos : 0 < a₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have ha₀_lt : a₀ < 1 / 2 := max_lt (by norm_num) (by linarith)
    have hpu_lt_a₀ : ‖(pu.1 : Euc 2)‖ < a₀ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    let ρ₀ : ℝ := min 1 (‖(pv.2 : Euc 2)‖ / 2)
    have hρ₀_pos : 0 < ρ₀ := lt_min one_pos (half_pos hpv_pos)
    have hρ₀_le1 : ρ₀ ≤ 1 := min_le_left _ _
    have hρ₀_lt_pv : ρ₀ < ‖(pv.2 : Euc 2)‖ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    refine ⟨ρ₀, a₀, hρ₀_pos, hρ₀_le1, ha₀_pos, ha₀_lt, ?_⟩
    intro ρ a hρ0 hρ1 _ ha1 hρ_le ha_ge p
    by_contra hnotU
    have hqS : caseASepThinHandle (a := a) hρ0 hρ1 p ∈ S := hnotU
    by_cases hpa : a ≤ ‖(p.1 : Euc 2)‖
    · have hle : ‖((caseASepThinHandle (a := a) hρ0 hρ1 p).1 : Euc 2)‖ ≤ ‖(pu.1 : Euc 2)‖ :=
        hpu_max hqS
      change ‖(p.1 : Euc 2)‖ ≤ ‖(pu.1 : Euc 2)‖ at hle
      linarith
    · push Not at hpa
      have hs_eq : thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖) = ρ :=
        thinNormalScale_eq_rho (by linarith : 2 * a < 1) (by linarith)
      have hge : ‖(pv.2 : Euc 2)‖ ≤ ‖((caseASepThinHandle (a := a) hρ0 hρ1 p).2 : Euc 2)‖ :=
        hpv_min hqS
      have hqv : ‖((caseASepThinHandle (a := a) hρ0 hρ1 p).2 : Euc 2)‖ ≤ ρ := by
        change ‖thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖) • p.2.1‖ ≤ ρ
        rw [hs_eq, norm_smul, Real.norm_of_nonneg hρ0.le]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]
      linarith
  · refine ⟨1 / 2, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro ρ a hρ0 hρ1 _ _ _ _ p
    by_contra hnotU
    exact hS_ne ⟨caseASepThinHandle (a := a) hρ0 hρ1 p, hnotU⟩

/-- Monotone inner threshold lemma: for any open neighborhood `U` of `caseASepSInner`, there exist
`ρ₀ ∈ (0, 1]` and `a₀ ∈ (0, 1/2)` such that `caseASepThinHandle` maps `{p | ‖p.1‖ ≤ 1/2}` into `U`
whenever `0 < ρ ≤ ρ₀` and `a₀ ≤ a < 1/2`. -/
theorem caseASep_thinHalfCollar_inner_monotone_nhd
    {U : Set StandardHandle} (hU_open : IsOpen U) (hSub : caseASepSInner ⊆ U) :
    ∃ (ρ₀ a₀ : ℝ), 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ 0 < a₀ ∧ a₀ < 1 / 2 ∧
      ∀ {ρ a : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (_ha0 : 0 < a) (_ha1 : a < 1 / 2),
        ρ ≤ ρ₀ → a₀ ≤ a → ∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ ≤ 1 / 2 →
          caseASepThinHandle (a := a) hρ0 hρ1 p ∈ U := by
  let S : Set StandardHandle := {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2} ∩ Uᶜ
  have hS_cl : IsClosed S :=
    (isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
      hU_open.isClosed_compl
  have hS_cpt : IsCompact S := hS_cl.isCompact
  by_cases hS_ne : S.Nonempty
  · have hcont_u : Continuous (fun p : StandardHandle => ‖(p.1 : Euc 2)‖) :=
      (continuous_subtype_val.comp continuous_fst).norm
    have hcont_v : Continuous (fun p : StandardHandle => ‖(p.2 : Euc 2)‖) :=
      (continuous_subtype_val.comp continuous_snd).norm
    obtain ⟨pu, hpu, hpu_max⟩ := hS_cpt.exists_isMaxOn hS_ne hcont_u.continuousOn
    obtain ⟨pv, hpv, hpv_min⟩ := hS_cpt.exists_isMinOn hS_ne hcont_v.continuousOn
    have hpu_lt : ‖(pu.1 : Euc 2)‖ < 1 / 2 :=
      lt_of_le_of_ne hpu.1 fun heq => hpu.2 (hSub (Or.inr heq))
    have hpv_pos : 0 < ‖(pv.2 : Euc 2)‖ := by
      refine lt_of_le_of_ne (norm_nonneg _) fun heq => ?_
      exact hpv.2 (hSub (Or.inl ⟨norm_eq_zero.mp heq.symm, hpv.1⟩))
    let a₀ : ℝ := max (1 / 4) ((‖(pu.1 : Euc 2)‖ + 1 / 2) / 2)
    have ha₀_pos : 0 < a₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have ha₀_lt : a₀ < 1 / 2 := max_lt (by norm_num) (by linarith)
    have hpu_lt_a₀ : ‖(pu.1 : Euc 2)‖ < a₀ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    let ρ₀ : ℝ := min 1 (‖(pv.2 : Euc 2)‖ / 2)
    have hρ₀_pos : 0 < ρ₀ := lt_min one_pos (half_pos hpv_pos)
    have hρ₀_le1 : ρ₀ ≤ 1 := min_le_left _ _
    have hρ₀_lt_pv : ρ₀ < ‖(pv.2 : Euc 2)‖ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    refine ⟨ρ₀, a₀, hρ₀_pos, hρ₀_le1, ha₀_pos, ha₀_lt, ?_⟩
    intro ρ a hρ0 hρ1 _ ha1 hρ_le ha_ge p hp_half
    by_contra hnotU
    have hqS : caseASepThinHandle (a := a) hρ0 hρ1 p ∈ S := ⟨hp_half, hnotU⟩
    by_cases hpa : a ≤ ‖(p.1 : Euc 2)‖
    · have hle : ‖((caseASepThinHandle (a := a) hρ0 hρ1 p).1 : Euc 2)‖ ≤ ‖(pu.1 : Euc 2)‖ :=
        hpu_max hqS
      change ‖(p.1 : Euc 2)‖ ≤ ‖(pu.1 : Euc 2)‖ at hle
      linarith
    · push Not at hpa
      have hs_eq : thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖) = ρ :=
        thinNormalScale_eq_rho (by linarith : 2 * a < 1) (by linarith)
      have hge : ‖(pv.2 : Euc 2)‖ ≤ ‖((caseASepThinHandle (a := a) hρ0 hρ1 p).2 : Euc 2)‖ :=
        hpv_min hqS
      have hqv : ‖((caseASepThinHandle (a := a) hρ0 hρ1 p).2 : Euc 2)‖ ≤ ρ := by
        change ‖thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖) • p.2.1‖ ≤ ρ
        rw [hs_eq, norm_smul, Real.norm_of_nonneg hρ0.le]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]
      linarith
  · refine ⟨1 / 2, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro ρ a hρ0 hρ1 _ _ _ _ p hp_half
    by_contra hnotU
    exact hS_ne ⟨caseASepThinHandle (a := a) hρ0 hρ1 p, hp_half, hnotU⟩

section FamilyHalfThin

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Single-cap outer-half-collar-preserving thinning achieving simultaneous global framing
injectivity, full-framing containment in an open neighborhood `U_full ⊇ f '' S_half`, and
inner-half (`‖p.1‖ ≤ 1/2`) avoidance of a closed obstacle `Z_inner` disjoint from `f '' S_inner`. -/
theorem caseASep_exists_thinHalfCollar_inj_room_avoid
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b)
    (hInjHalf : Set.InjOn C.disc.framing caseASepSHalf)
    {U_full : Set M} (hU_open : IsOpen U_full)
    (hU_sub : C.disc.framing '' caseASepSHalf ⊆ U_full)
    {Z_inner : Set M} (hZ_cl : IsClosed Z_inner)
    (hZ_disj : Disjoint (C.disc.framing '' caseASepSInner) Z_inner) :
    ∃ C' : SmoothCap4D b,
      (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → C'.disc.framing p = C.disc.framing p) ∧
      Set.range C'.disc.framing ⊆ Set.range C.disc.framing ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      Function.Injective C'.disc.framing ∧
      Set.range C'.disc.framing ⊆ U_full ∧
      Disjoint (C'.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2}) Z_inner := by
  obtain ⟨U_inj, hUinj_open, hUinj_sub, hUinj⟩ :=
    caseASep_exists_open_nhd_injOn C.disc.framing C.disc.locally_injective
      caseASepSHalf_isClosed hInjHalf
  let U_1 : Set StandardHandle := U_inj ∩ C.disc.framing ⁻¹' U_full
  have hU1_open : IsOpen U_1 := hUinj_open.inter (hU_open.preimage C.disc.framing.continuous)
  have hU1_sub : caseASepSHalf ⊆ U_1 := fun p hp => ⟨hUinj_sub hp, hU_sub ⟨p, hp, rfl⟩⟩
  let U_2 : Set StandardHandle := C.disc.framing ⁻¹' Z_innerᶜ
  have hU2_open : IsOpen U_2 := hZ_cl.isOpen_compl.preimage C.disc.framing.continuous
  have hU2_sub : caseASepSInner ⊆ U_2 := fun p hp hpZ =>
    Set.disjoint_left.mp hZ_disj ⟨p, hp, rfl⟩ hpZ
  obtain ⟨ρ₁, a₁, hρ₁0, hρ₁1, ha₁0, ha₁1, hThin1⟩ :=
    caseASep_thinHalfCollar_monotone_nhd hU1_open hU1_sub
  obtain ⟨ρ₂, a₂, hρ₂0, _, _, ha₂1, hThin2⟩ :=
    caseASep_thinHalfCollar_inner_monotone_nhd hU2_open hU2_sub
  let ρ : ℝ := min ρ₁ ρ₂
  let a : ℝ := max a₁ a₂
  have hρ0 : 0 < ρ := lt_min hρ₁0 hρ₂0
  have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans hρ₁1
  have ha0 : 0 < a := lt_of_lt_of_le ha₁0 (le_max_left _ _)
  have ha1 : a < 1 / 2 := max_lt ha₁1 ha₂1
  let C' : SmoothCap4D b := C.thinHalfCollar_v5 hρ0 hρ1 ha0 ha1
  refine ⟨C', C.thinHalfCollar_eq_of_half_v5 hρ0 hρ1 ha0 ha1,
    C.thinHalfCollar_range_subset_v5 hρ0 hρ1 ha0 ha1,
    C.thinHalfCollar_core_eq_v5 hρ0 hρ1 ha0 ha1, ?_, ?_, ?_⟩
  · intro p₁ p₂ hEq
    rw [caseASepThinHandle_apply_framing, caseASepThinHandle_apply_framing] at hEq
    have h1 := (hThin1 hρ0 hρ1 ha0 ha1 (min_le_left _ _) (le_max_left _ _) p₁).1
    have h2 := (hThin1 hρ0 hρ1 ha0 ha1 (min_le_left _ _) (le_max_left _ _) p₂).1
    exact caseASepThinHandle_injective hρ0 hρ1 (hUinj h1 h2 hEq)
  · rintro _ ⟨p, rfl⟩
    rw [caseASepThinHandle_apply_framing]
    exact (hThin1 hρ0 hρ1 ha0 ha1 (min_le_left _ _) (le_max_left _ _) p).2
  · rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hpZ
    rw [caseASepThinHandle_apply_framing] at hpZ
    exact hThin2 hρ0 hρ1 ha0 ha1 (min_le_right _ _) (le_max_right _ _) p hp hpZ

/-- **Simultaneous Outer-Half-Collar-Preserving Family Thinning**:
Given a locally finite family `C : ∀ l : Idx, SmoothCap4D (b l)` whose `caseASepSHalf`-images are
individually injective and pairwise disjoint, and per-index closed inner obstacles `Z_inner l`
avoiding `C l '' caseASepSInner`, constructs thinned `C' l` agreeing identically on `{1/2 ≤ ‖p.1‖}`
with globally injective, pairwise disjoint full framings avoiding `Z_inner l` on `{‖p.1‖ ≤ 1/2}`. -/
theorem caseASep_exists_thinHalfCollar_family_inj_pw_avoid
    {Idx : Type} {K : Set M} {b : Idx → FramedDiskBoundary M K}
    (C : ∀ l : Idx, SmoothCap4D (b l))
    (hLF : LocallyFinite (fun l : Idx => Set.range (C l).disc.framing))
    (hInjHalf : ∀ l : Idx, Set.InjOn (C l).disc.framing caseASepSHalf)
    (hPwHalf : Pairwise (fun l₁ l₂ : Idx =>
      Disjoint ((C l₁).disc.framing '' caseASepSHalf) ((C l₂).disc.framing '' caseASepSHalf)))
    (Z_inner : Idx → Set M)
    (hZ_cl : ∀ l : Idx, IsClosed (Z_inner l))
    (hZ_disj : ∀ l : Idx, Disjoint ((C l).disc.framing '' caseASepSInner) (Z_inner l)) :
    ∃ C' : ∀ l : Idx, SmoothCap4D (b l),
      (∀ l (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        (C' l).disc.framing p = (C l).disc.framing p) ∧
      (∀ l, Set.range (C' l).disc.framing ⊆ Set.range (C l).disc.framing) ∧
      (∀ l (u : ClosedD2), (C' l).disc.core u = (C l).disc.core u) ∧
      (∀ l, Function.Injective (C' l).disc.framing) ∧
      Pairwise (fun l₁ l₂ : Idx =>
        Disjoint (Set.range (C' l₁).disc.framing) (Set.range (C' l₂).disc.framing)) ∧
      (∀ l, Disjoint ((C' l).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2})
        (Z_inner l)) := by
  let Keep (l : Idx) : Set M := (C l).disc.framing '' caseASepSHalf
  have hKeep_lf : LocallyFinite Keep := hLF.subset fun l => Set.image_subset_range _ _
  have hKeep_cl (l : Idx) : IsClosed (Keep l) :=
    (caseASepSHalf_isCompact.image (C l).disc.framing.continuous).isClosed
  have hKeep_ne (l : Idx) : (Keep l).Nonempty :=
    ⟨(C l).disc.core ⟨0, mem_closedBall_self zero_le_one⟩,
      ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
        Or.inl rfl, rfl⟩⟩
  obtain ⟨U, hU_open, hU_sub, hU_pw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_locallyFinite_closed_Boost Keep hKeep_lf hKeep_cl hKeep_ne hPwHalf
  have hOne (l : Idx) :=
    caseASep_exists_thinHalfCollar_inj_room_avoid (C l) (hInjHalf l)
      (hU_open l) (hU_sub l) (hZ_cl l) (hZ_disj l)
  choose C' hCol hSub hCore hInj hInU hDisjZ using hOne
  exact ⟨C', hCol, hSub, hCore, hInj,
    fun l₁ l₂ hne => (hU_pw hne).mono (hInU l₁) (hInU l₂), hDisjZ⟩

end FamilyHalfThin

#print axioms caseASepSHalf_isClosed
#print axioms caseASepSHalf_isCompact
#print axioms caseASepSInner_isClosed
#print axioms caseASepSInner_isCompact
#print axioms caseASep_exists_open_nhd_injOn
#print axioms caseASepThinHandle_apply_framing
#print axioms caseASepThinHandle_injective
#print axioms caseASep_thinHalfCollar_monotone_nhd
#print axioms caseASep_thinHalfCollar_inner_monotone_nhd
#print axioms caseASep_exists_thinHalfCollar_inj_room_avoid
#print axioms caseASep_exists_thinHalfCollar_family_inj_pw_avoid

end Poincare4DModern.Core
