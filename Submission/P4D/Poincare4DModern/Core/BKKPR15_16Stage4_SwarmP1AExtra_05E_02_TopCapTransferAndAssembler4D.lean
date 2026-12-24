import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05A_CanonicalInv24D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStage2FillTransfer4D_V5
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusOblig2B_03B_RepairedAssembler_V5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 `Sub2.5` Module 02: Top-Cap Pairing Transfer & Child-Preserving Stage-2 Assembler
(`BKKPR15_16Stage4_SwarmP1AExtra_05E_02_TopCapTransferAndAssembler4D`)

Obstacle-parametric analytic engines for `Sub2.5` (works for ANY closed `Z_obs : Set M`, including
`v0Stage4Obs Qv` or `extra05_bodyAndNeckSlabObs Qv`):

1. **Parallel Subcap Offset Clearance & Filled-Pairing Transfer**:
   - `extra05E_exists_distinct_offset_inner_thresh` / `extra05E_exists_self_offset_inner_thresh`:
     compactness + `disc_framing_uniform_local_inj_v3` keeping all small nonzero offset hits inside
     `{‖u‖ < 1/2 ∧ ‖v‖ < 1/2}`.
   - `extra05E_parSubCap_transfer_distinct` / `extra05E_parSubCap_transfer_self`:
     transfers inner-hit, transversality, and controlled `SwarmFilledPairing r η Z_obs` from
     `(C₁, C₂)` at `chainControlRadius η 3` to `(C₁.swarmParSubCap sgn o ρ, C₂)` at `η` for all
     small nonzero `|o| < ε`.
   - `extra05E_parSubCap_simultaneous_transfer`: applies `swarm_locallyFinite_pair_thresholds` to
     extract a single per-label threshold `ε_tr : κ → ℝ` (`0 < ε_tr l ≤ 1/4`) working simultaneously
     across every pair `(l, isB)` vs `(k, M_B k)`.
2. **Closed Locally-Finite `Z_fill_r2` Assembler**:
   - `extra05E_capPairInZ_of_disjoint` (for `.localFill` and `.embedded` top caps disjoint from `M_B`).
   - `extra05E_capPairInZ_of_eq_framing_extMap` (transports `Extra05CapPairInZ` across boundary casts).
   - `extra05E_closed_Zfill_of_topCaps`: builds a single closed `Z_fill_r2` disjoint from `Z_obs`
     containing every chosen filling disc across all `(k, t)` pairs.
3. **Child-Preserving Stage-2 Branch Assembler**:
   - `extra05E_pushedCapBranchData_build_with_children`: strengthens
     `SwarmV5.SwarmOblig2BPushedCapBranchData.build` so `.punctured` child caps literally match
     `(CA (i.cast hG), CB (i.cast hG))` in `.disc.framing` and `.disc.extMap`, and `.embedded`
     child caps stay inside `Set.range C.disc.framing`.
   - `extra05E_stage2_of_pushedDown_branches_with_children`: assembles `S2_r1` from any
     `SwarmV5.SwarmOblig2BBranchResolution S1 η_branch` while preserving exact child-cap identities.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section OffsetTransfer05E

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
/-- For distinct smooth caps `(C₁, C₂)` whose core hits lie in `{‖u‖ < 1/2 ∧ ‖v‖ < 1/2}`,
all sufficiently small normal offsets `‖v‖ < ε` keep every `discOffsetCore4D C₁.disc v u = C₂.disc.core u'`
strictly in `{‖u‖ < 1/2 ∧ ‖u'‖ < 1/2}`. -/
theorem extra05E_exists_distinct_offset_inner_thresh
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    (hInner : ∀ u u' : ClosedD2, C₁.disc.core u = C₂.disc.core u' →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(u' : Euc 2)‖ < 1 / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ (v : Euc 2), ‖v‖ < ε → ∀ u u' : ClosedD2,
        discOffsetCore4D C₁.disc v u.1 = C₂.disc.core u' →
          ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(u' : Euc 2)‖ < 1 / 2 := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let K_out : Set (ClosedD2 × ClosedD2) :=
    {p | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∨ (1 / 2 : ℝ) ≤ ‖(p.2 : Euc 2)‖}
  have hK_cpt : IsCompact K_out :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).union
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd).norm)).isCompact
  have hdisj : ∀ p ∈ K_out, C₁.disc.core p.1 ≠ C₂.disc.core p.2 := fun p hp hEq => by
    obtain ⟨h1, h2⟩ := hInner p.1 p.2 hEq
    rcases hp with h | h <;> linarith
  let f : ClosedD2 × ClosedD2 → ℝ := fun p => dist (C₁.disc.core p.1) (C₂.disc.core p.2)
  have hf_cont : Continuous f :=
    (C₁.disc.core.continuous.comp continuous_fst).dist (C₂.disc.core.continuous.comp continuous_snd)
  by_cases hne : K_out.Nonempty
  · obtain ⟨p₀, hp₀, hmin⟩ := hK_cpt.exists_isMinOn hne hf_cont.continuousOn
    have hd0 : 0 < f p₀ := dist_pos.mpr (hdisj p₀ hp₀)
    have hUC : UniformContinuous (fun q : ClosedD2 × ClosedD2 =>
        C₁.disc.framing (q.1, q.2)) :=
      CompactSpace.uniformContinuous_of_continuous C₁.disc.framing.continuous
    rw [Metric.uniformContinuous_iff] at hUC
    obtain ⟨δ, hδ0, hδ⟩ := hUC (f p₀ / 2) (half_pos hd0)
    refine ⟨min δ (1 / 4), lt_min hδ0 (by norm_num), min_le_right _ _, fun v hv u u' hEq => ?_⟩
    by_contra hnot
    have hp_mem : (u, u') ∈ K_out := by
      by_cases h1 : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
      · exact Or.inl h1
      · right; by_contra h2; exact hnot ⟨not_le.mp h1, not_le.mp h2⟩
    have hv1 : ‖v‖ ≤ 1 := (hv.le.trans (min_le_right _ _)).trans (by norm_num)
    let vD : ClosedD2 := ⟨v, mem_closedBall_zero_iff.mpr hv1⟩
    let zD : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
    have hdist_q : dist ((u, vD) : ClosedD2 × ClosedD2) (u, zD) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      change dist v 0 < δ
      rw [dist_zero_right]
      exact hv.trans_le (min_le_left _ _)
    have hclose : dist (C₁.disc.framing (u, vD)) (C₁.disc.framing (u, zD)) < f p₀ / 2 :=
      hδ hdist_q
    have hfv : C₁.disc.framing (u, vD) = C₂.disc.core u' := by
      rw [← C₁.disc.extMap_eq (u, vD)]; exact hEq
    have hfz : C₁.disc.framing (u, zD) = C₁.disc.core u := rfl
    rw [hfv, hfz, dist_comm] at hclose
    have hle : f p₀ ≤ dist (C₁.disc.core u) (C₂.disc.core u') := hmin hp_mem
    linarith
  · refine ⟨1 / 4, by norm_num, le_rfl, fun v _ u u' _ => ?_⟩
    by_contra hnot
    apply hne
    refine ⟨(u, u'), ?_⟩
    by_cases h1 : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
    · exact Or.inl h1
    · right; by_contra h2; exact hnot ⟨not_le.mp h1, not_le.mp h2⟩

omit [SecondCountableTopology M] in
/-- Self-case analogue of `extra05E_exists_distinct_offset_inner_thresh`: for a smooth cap `C`
whose self-double-points lie in `{‖u‖ < 1/2 ∧ ‖v‖ < 1/2}`, all sufficiently small **nonzero**
normal offsets `0 < ‖v‖ < ε` keep every `discOffsetCore4D C.disc v u = C.disc.core u'` strictly
in `{‖u‖ < 1/2 ∧ ‖u'‖ < 1/2}` (avoiding the diagonal via `disc_framing_uniform_local_inj_v3`). -/
theorem extra05E_exists_self_offset_inner_thresh
    {K₁ : Set M} {b₁ : FramedDiskBoundary M K₁}
    (C : SmoothCap4D b₁)
    (hInner : ∀ u u' : ClosedD2, u ≠ u' → C.disc.core u = C.disc.core u' →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(u' : Euc 2)‖ < 1 / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ (v : Euc 2), 0 < ‖v‖ → ‖v‖ < ε → ∀ u u' : ClosedD2,
        discOffsetCore4D C.disc v u.1 = C.disc.core u' →
          ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(u' : Euc 2)‖ < 1 / 2 := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  obtain ⟨δ_inj, ε_inj, hδ_pos, hε_pos, hε_le, hinj⟩ := disc_framing_uniform_local_inj_v3 C.disc
  let K_out : Set (ClosedD2 × ClosedD2) :=
    {p | δ_inj ≤ ‖(p.1 : Euc 2) - (p.2 : Euc 2)‖ ∧
      ((1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∨ (1 / 2 : ℝ) ≤ ‖(p.2 : Euc 2)‖)}
  have hK_cpt : IsCompact K_out :=
    ((isClosed_le continuous_const
        ((continuous_subtype_val.comp continuous_fst).sub
          (continuous_subtype_val.comp continuous_snd)).norm).inter
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).union
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd).norm))).isCompact
  have hdisj : ∀ p ∈ K_out, C.disc.core p.1 ≠ C.disc.core p.2 := fun p hp hEq => by
    have hne : p.1 ≠ p.2 := fun h => by
      have h0 : ‖(p.1 : Euc 2) - (p.2 : Euc 2)‖ = 0 := by rw [h, sub_self, norm_zero]
      linarith [hp.1]
    obtain ⟨h1, h2⟩ := hInner p.1 p.2 hne hEq
    rcases hp.2 with h | h <;> linarith
  let f : ClosedD2 × ClosedD2 → ℝ := fun p => dist (C.disc.core p.1) (C.disc.core p.2)
  have hf_cont : Continuous f :=
    (C.disc.core.continuous.comp continuous_fst).dist (C.disc.core.continuous.comp continuous_snd)
  have hFar : ∃ ε_far : ℝ, 0 < ε_far ∧ ε_far ≤ 1 / 4 ∧
      ∀ (v : Euc 2), ‖v‖ < ε_far → ∀ p ∈ K_out, discOffsetCore4D C.disc v p.1.1 ≠ C.disc.core p.2 := by
    by_cases hne : K_out.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := hK_cpt.exists_isMinOn hne hf_cont.continuousOn
      have hd0 : 0 < f p₀ := dist_pos.mpr (hdisj p₀ hp₀)
      have hUC : UniformContinuous (fun q : ClosedD2 × ClosedD2 => C.disc.framing (q.1, q.2)) :=
        CompactSpace.uniformContinuous_of_continuous C.disc.framing.continuous
      rw [Metric.uniformContinuous_iff] at hUC
      obtain ⟨δ, hδ0, hδ⟩ := hUC (f p₀ / 2) (half_pos hd0)
      refine ⟨min δ (1 / 4), lt_min hδ0 (by norm_num), min_le_right _ _, fun v hv p hp hEq => ?_⟩
      have hv1 : ‖v‖ ≤ 1 := (hv.le.trans (min_le_right _ _)).trans (by norm_num)
      let vD : ClosedD2 := ⟨v, mem_closedBall_zero_iff.mpr hv1⟩
      let zD : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
      have hdist_q : dist ((p.1, vD) : ClosedD2 × ClosedD2) (p.1, zD) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        change dist v 0 < δ; rw [dist_zero_right]; exact hv.trans_le (min_le_left _ _)
      have hclose : dist (C.disc.framing (p.1, vD)) (C.disc.framing (p.1, zD)) < f p₀ / 2 := hδ hdist_q
      have hfv : C.disc.framing (p.1, vD) = C.disc.core p.2 := by
        rw [← C.disc.extMap_eq (p.1, vD)]; exact hEq
      have hfz : C.disc.framing (p.1, zD) = C.disc.core p.1 := rfl
      rw [hfv, hfz, dist_comm] at hclose
      have hle : f p₀ ≤ dist (C.disc.core p.1) (C.disc.core p.2) := hmin hp
      linarith
    · exact ⟨1 / 4, by norm_num, le_rfl, fun _ _ p hp _ => hne ⟨p, hp⟩⟩
  obtain ⟨ε_far, hεf0, hεf_le, hfar⟩ := hFar
  refine ⟨min ε_inj ε_far, lt_min hε_pos hεf0, (min_le_left _ _).trans hε_le,
    fun v hv0 hv u u' hEq => ?_⟩
  have hge_inj : δ_inj ≤ ‖(u : Euc 2) - (u' : Euc 2)‖ := by
    by_contra hlt
    have hvne : v ≠ 0 := norm_pos_iff.mp hv0
    have hEq' : C.disc.extMap (euc2ProdToEuc4 (u.1, v)) = C.disc.extMap (euc2ProdToEuc4 (u'.1, 0)) :=
      hEq.trans (C.disc.extMap_eq (u', ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    exact hinj u u' v 0 (not_le.mp hlt) (hv.trans_le (min_le_left _ _))
      (by simp [hε_pos]) (Or.inr hvne) hEq'
  by_contra hnot
  have hp_mem : (u, u') ∈ K_out := by
    refine ⟨hge_inj, ?_⟩
    by_cases h1 : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
    · exact Or.inl h1
    · right; by_contra h2; exact hnot ⟨not_le.mp h1, not_le.mp h2⟩
  exact hfar v (hv.trans_le (min_le_right _ _)) (u, u') hp_mem hEq

omit [SecondCountableTopology M] in
/-- **Distinct-Cap Parallel Subcap Transfer (`extra05E_parSubCap_transfer_distinct`)**:
Given two smooth caps `(C₁, C₂)` with inner transverse intersections and a controlled filling
pairing at `chainControlRadius η 3` avoiding closed `Z_obs`, produces `ε ∈ (0, 1/4]` such that for
every `sgn : Bool`, `|o| < ε` (`|o| ≤ 1/2`), and `0 < ρ ≤ 1/32`, `D := C₁.swarmParSubCap sgn ho hρ0 hρ`
vs `C₂` inherits inner hits `{‖u‖ < 1/2 ∧ ‖v‖ < 1/2}`, transversality, and a controlled
`SwarmFilledPairing r η Z_obs`. -/
theorem extra05E_parSubCap_transfer_distinct
    (orient : SmoothOrientation4D M)
    (hr : Continuous r) (hproper : Tendsto r (cocompact M) (cocompact HalfLine))
    {Z_obs : Set M} (hZ_cl : IsClosed Z_obs) (η : ControlRadius)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    (hInner : ∀ u v : ClosedD2, C₁.disc.core u = C₂.disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2)
    (hTransv : ∀ u v : ClosedD2, C₁.disc.core u = C₂.disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D C₁.disc) (discCoreMap4D C₂.disc) u.1 v.1)
    (A : SwarmV5.SwarmFilledPairing r (chainControlRadius η 3 (by omega)) Z_obs
      C₁.disc.core C₂.disc.core {p : ClosedD2 × ClosedD2 | C₁.disc.core p.1 = C₂.disc.core p.2}
      (fun p => manifoldTransverseSign4D orient (discCoreMap4D C₁.disc) (discCoreMap4D C₂.disc)
        p.1.1 p.2.1)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ (sgn : Bool) {o ρ : ℝ} (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
        |o| < ε →
        let D := C₁.swarmParSubCap sgn ho hρ0 hρ
        (∀ u v : ClosedD2, D.disc.core u = C₂.disc.core v →
          ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) ∧
        (∀ u v : ClosedD2, D.disc.core u = C₂.disc.core v →
          IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D C₂.disc) u.1 v.1) ∧
        Nonempty (SwarmV5.SwarmFilledPairing r η Z_obs D.disc.core C₂.disc.core
          {p : ClosedD2 × ClosedD2 | D.disc.core p.1 = C₂.disc.core p.2}
          (fun p => manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D C₂.disc)
            p.1.1 p.2.1)) := by
  classical
  obtain ⟨ε_in, hεin0, hεin_le, hin_off⟩ :=
    extra05E_exists_distinct_offset_inner_thresh C₁ C₂ hInner
  let S' (v w : ClosedD2) : Set (ClosedD2 × ClosedD2) :=
    {p | discOffsetCore4D C₁.disc v.1 p.1.1 = discOffsetCore4D C₂.disc w.1 p.2.1}
  let sgn' (v w : ClosedD2) (p : ClosedD2 × ClosedD2) : ℤ :=
    manifoldTransverseSign4D orient (discOffsetCore4D C₁.disc v.1) (discOffsetCore4D C₂.disc w.1)
      p.1.1 p.2.1
  have hHit : ∀ (v w : ClosedD2) (p : S' v w),
      SwarmV5.swarmDiscSlice C₁.disc v p.1.1 = SwarmV5.swarmDiscSlice C₂.disc w p.1.2 := by
    intro v w p
    change C₁.disc.framing (p.1.1, v) = C₂.disc.framing (p.1.2, w)
    rw [← C₁.disc.extMap_eq, ← C₂.disc.extMap_eq]; exact p.2
  have hTransv_nz : ∀ x y : ClosedD2, C₁.disc.core x = C₂.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D C₁.disc) (discCoreMap4D C₂.disc) x.1 y.1 ≠ 0 :=
    fun x y he =>
      (manifoldTransverseSign4D_ne_zero_iff_transverse orient
        ((C₁.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
          (he.trans (C₂.disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)).symm))).mpr
        (hTransv x y he)
  obtain ⟨ε_pair, hεp0, hpair_slice⟩ :=
    SwarmV5.swarm_offset_filled_pairing_of_close_correspondence C₁.disc C₂.disc hr hproper hZ_cl η A
      S' sgn' hHit (fun τ hτ => by
        obtain ⟨ε_c, hεc0, _, heq⟩ :=
          SwarmV5.swarm_distinct_disc_parallelOffset_signs_close orient τ hτ C₁.disc C₂.disc
            (fun x y he => by
              obtain ⟨h1, h2⟩ := hInner x y he
              exact ⟨h1.trans (by norm_num), h2.trans (by norm_num)⟩)
            hTransv_nz A.finite
        exact ⟨ε_c, hεc0, fun v w hv hw => heq v.1 w.1 hv hw⟩)
  let ε : ℝ := min ε_in ε_pair
  refine ⟨ε, lt_min hεin0 hεp0, (min_le_left _ _).trans hεin_le,
    fun sgn o ρ ho hρ0 hρ ho_lt => ?_⟩
  dsimp only
  let D := C₁.swarmParSubCap sgn ho hρ0 hρ
  let v : Euc 2 := swarmCapOffset o
  have hv_norm : ‖v‖ = |o| := swarmCapOffset_norm o
  have hv_in : ‖v‖ < ε_in := hv_norm ▸ ho_lt.trans_le (min_le_left _ _)
  have hv_p : ‖v‖ < ε_pair := hv_norm ▸ ho_lt.trans_le (min_le_right _ _)
  let vv : ClosedD2 := ⟨v, mem_closedBall_zero_iff.mpr
    ((hv_in.le.trans hεin_le).trans (by norm_num))⟩
  let zz : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hz_p : ‖(zz : Euc 2)‖ < ε_pair := by simpa [zz] using hεp0
  obtain ⟨B_sl⟩ := hpair_slice vv zz hv_p hz_p
  let φ (x : ClosedD2) : ClosedD2 :=
    ⟨swarmPuncDiskDiffeo2D.toEquiv x.1, mem_closedBall_zero_iff.mpr
      (by rw [norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp x.2)⟩
  have hD_core (x : ClosedD2) : D.disc.core x = discOffsetCore4D C₁.disc v (φ x).1 := by
    change D.disc.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [← D.disc.extMap_eq]
    exact C₁.swarm_parallel_coreMap_eq_v5 sgn ho hρ0 hρ x.1
  have hC2_zero (y : ClosedD2) : discOffsetCore4D C₂.disc (0 : Euc 2) y.1 = C₂.disc.core y :=
    C₂.disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hD_inner : ∀ u u' : ClosedD2, D.disc.core u = C₂.disc.core u' →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(u' : Euc 2)‖ < 1 / 2 := fun u u' hEq => by
    rw [hD_core] at hEq
    obtain ⟨h1, h2⟩ := hin_off v hv_in (φ u) u' hEq
    change ‖swarmPuncDiskDiffeo2D.toEquiv u.1‖ < 1 / 2 at h1
    rw [norm_swarmPuncDiskDiffeo2D] at h1
    exact ⟨h1, h2⟩
  let SD : Set (ClosedD2 × ClosedD2) := {p | D.disc.core p.1 = C₂.disc.core p.2}
  have hset : S' vv zz = SD := by
    ext p; constructor
    · intro hp
      change discOffsetCore4D C₁.disc v p.1.1 = discOffsetCore4D C₂.disc 0 p.2.1 at hp
      rw [hC2_zero] at hp
      obtain ⟨h1, _⟩ := hin_off v hv_in p.1 p.2 hp
      have hφ1 : φ p.1 = p.1 := Subtype.ext (swarmPuncDiskDiffeo2D_eq_id_of_norm_le h1.le)
      show D.disc.core p.1 = C₂.disc.core p.2
      rw [hD_core, hφ1]; exact hp
    · intro hp
      obtain ⟨h1, _⟩ := hD_inner p.1 p.2 hp
      have hφ1 : φ p.1 = p.1 := Subtype.ext (swarmPuncDiskDiffeo2D_eq_id_of_norm_le h1.le)
      show discOffsetCore4D C₁.disc v p.1.1 = discOffsetCore4D C₂.disc 0 p.2.1
      rw [hC2_zero, ← hφ1, ← hD_core]; exact hp
  let e : S' vv zz ≃ SD :=
    { toFun := fun p => ⟨p.1, hset ▸ p.2⟩
      invFun := fun p => ⟨p.1, hset.symm ▸ p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsgn (p : S' vv zz) :
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D C₂.disc)
        (e p).1.1.1 (e p).1.2.1 = sgn' vv zz p.1 := by
    have hD_hit : D.disc.core p.1.1 = C₂.disc.core p.1.2 := (e p).2
    obtain ⟨hx, _⟩ := hD_inner p.1.1 p.1.2 hD_hit
    have hC2_germ : discCoreMap4D C₂.disc =ᶠ[𝓝 p.1.2.1] discOffsetCore4D C₂.disc 0 :=
      Filter.EventuallyEq.rfl
    exact SwarmV5.swarm_sign_congr_germ orient
      (C₁.swarm_parallel_coreMap_germ_v5 sgn ho hρ0 hρ hx) hC2_germ
  have hD_transv : ∀ u u' : ClosedD2, D.disc.core u = C₂.disc.core u' →
      IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D C₂.disc) u.1 u'.1 := by
    intro u u' hEq
    let q : SD := ⟨(u, u'), hEq⟩
    let p : S' vv zz := e.symm q
    have hnz_sl : sgn' vv zz p.1 ≠ 0 := by
      have habs := B_sl.sign_abs p
      intro hz; rw [hz] at habs; norm_num at habs
    have hnz : manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D C₂.disc)
        u.1 u'.1 ≠ 0 := by
      have h1 := hsgn p
      change manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D C₂.disc)
        u.1 u'.1 = sgn' vv zz p.1 at h1
      rw [h1]; exact hnz_sl
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient
      ((D.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
        (hEq.trans (C₂.disc.extMap_eq (u', ⟨0, mem_closedBall_self zero_le_one⟩)).symm))).mp hnz
  let B_fin : SwarmV5.SwarmFiniteOppositePairing SD
      (fun p => manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D C₂.disc)
        p.1.1 p.2.1) :=
    B_sl.toSwarmFiniteOppositePairing.transport e hsgn
  have hf_cent (x : ClosedD2) (hx : ‖(x : Euc 2)‖ ≤ 1 / 2) :
      SwarmV5.swarmDiscSlice C₁.disc vv x = D.disc.core x := by
    change C₁.disc.framing (x, vv) = D.disc.core x
    rw [← C₁.disc.extMap_eq]
    exact (C₁.swarmParSubCap_core_central sgn ho hρ0 hρ hx).symm
  have hg_cent (x : ClosedD2) (_hx : ‖(x : Euc 2)‖ ≤ 1 / 2) :
      SwarmV5.swarmDiscSlice C₂.disc zz x = C₂.disc.core x := rfl
  refine ⟨hD_inner, hD_transv, ⟨{ toSwarmFiniteOppositePairing := B_fin, hit := fun p => p.2, fill := ?_ }⟩⟩
  intro y
  let p := e.symm y
  obtain ⟨F, hF, hFC, hFS⟩ := B_sl.fill p
  have hy_eq : e p = y := e.apply_symm_apply y
  have hp_hit : D.disc.core p.1.1 = C₂.disc.core p.1.2 := (e p).2
  have hpinv_hit : D.disc.core (B_sl.inv p).1.1 = C₂.disc.core (B_sl.inv p).1.2 := (e (B_sl.inv p)).2
  obtain ⟨hx1, hy1⟩ := hD_inner p.1.1 p.1.2 hp_hit
  obtain ⟨hx2, hy2⟩ := hD_inner (B_sl.inv p).1.1 (B_sl.inv p).1.2 hpinv_hit
  have hloop := SwarmV5.swarm_whitneySegLoop_eq_of_central hf_cent hg_cent
    hx1.le hx2.le hy1.le hy2.le (B_sl.hit p) (B_sl.hit (B_sl.inv p)) hp_hit hpinv_hit
  refine ⟨F, fun z => ?_, hFC, hFS⟩
  rw [hF z, hloop]; rfl

omit [SecondCountableTopology M] in
/-- **Self-Cap Parallel Subcap Transfer (`extra05E_parSubCap_transfer_self`)**:
Self-intersection analogue of `extra05E_parSubCap_transfer_distinct`: transfers off-diagonal
self-pairing of `C` at `chainControlRadius η 3` avoiding closed `Z_obs` to ALL intersections of
`C.swarmParSubCap sgn ho hρ0 hρ` (`0 < |o| < ε`) with `C` at radius `η`. -/
theorem extra05E_parSubCap_transfer_self
    (orient : SmoothOrientation4D M)
    (hr : Continuous r) (hproper : Tendsto r (cocompact M) (cocompact HalfLine))
    {Z_obs : Set M} (hZ_cl : IsClosed Z_obs) (η : ControlRadius)
    {K₁ : Set M} {b₁ : FramedDiskBoundary M K₁}
    (C : SmoothCap4D b₁)
    (hInner : ∀ u v : ClosedD2, u ≠ v → C.disc.core u = C.disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2)
    (hTransv : ∀ u v : ClosedD2, u ≠ v → C.disc.core u = C.disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u.1 v.1)
    (A : SwarmV5.SwarmFilledPairing r (chainControlRadius η 3 (by omega)) Z_obs
      C.disc.core C.disc.core {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}
      (fun p => manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc)
        p.1.1 p.2.1)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ (sgn : Bool) {o ρ : ℝ} (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
        0 < |o| → |o| < ε →
        let D := C.swarmParSubCap sgn ho hρ0 hρ
        (∀ u v : ClosedD2, D.disc.core u = C.disc.core v →
          ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) ∧
        (∀ u v : ClosedD2, D.disc.core u = C.disc.core v →
          IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D C.disc) u.1 v.1) ∧
        Nonempty (SwarmV5.SwarmFilledPairing r η Z_obs D.disc.core C.disc.core
          {p : ClosedD2 × ClosedD2 | D.disc.core p.1 = C.disc.core p.2}
          (fun p => manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D C.disc)
            p.1.1 p.2.1)) := by
  classical
  obtain ⟨ε_in, hεin0, hεin_le, hin_off⟩ :=
    extra05E_exists_self_offset_inner_thresh C hInner
  let S' (v w : ClosedD2) : Set (ClosedD2 × ClosedD2) :=
    {p | (p.1 ≠ p.2 ∨ v.1 ≠ w.1) ∧
      discOffsetCore4D C.disc v.1 p.1.1 = discOffsetCore4D C.disc w.1 p.2.1}
  let sgn' (v w : ClosedD2) (p : ClosedD2 × ClosedD2) : ℤ :=
    manifoldTransverseSign4D orient (discOffsetCore4D C.disc v.1) (discOffsetCore4D C.disc w.1)
      p.1.1 p.2.1
  have hHit : ∀ (v w : ClosedD2) (p : S' v w),
      SwarmV5.swarmDiscSlice C.disc v p.1.1 = SwarmV5.swarmDiscSlice C.disc w p.1.2 := by
    intro v w p
    change C.disc.framing (p.1.1, v) = C.disc.framing (p.1.2, w)
    rw [← C.disc.extMap_eq, ← C.disc.extMap_eq]; exact p.2.2
  have hTransv_nz : ∀ x y : ClosedD2, x ≠ y → C.disc.core x = C.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) x.1 y.1 ≠ 0 :=
    fun x y hxy he =>
      (manifoldTransverseSign4D_ne_zero_iff_transverse orient
        ((C.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
          (he.trans (C.disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)).symm))).mpr
        (hTransv x y hxy he)
  obtain ⟨ε_pair, hεp0, hpair_slice⟩ :=
    SwarmV5.swarm_offset_filled_pairing_of_close_correspondence C.disc C.disc hr hproper hZ_cl η A
      S' sgn' hHit (fun τ hτ => by
        obtain ⟨ε_c, hεc0, _, heq⟩ :=
          SwarmV5.swarm_self_disc_parallelOffset_signs_close orient τ hτ C.disc
            (fun x y hxy he => by
              obtain ⟨h1, h2⟩ := hInner x y hxy he
              exact ⟨h1.trans (by norm_num), h2.trans (by norm_num)⟩)
            hTransv_nz A.finite
        exact ⟨ε_c, hεc0, fun v w hv hw => heq v.1 w.1 hv hw⟩)
  let ε : ℝ := min ε_in ε_pair
  refine ⟨ε, lt_min hεin0 hεp0, (min_le_left _ _).trans hεin_le,
    fun sgn o ρ ho hρ0 hρ ho0 ho_lt => ?_⟩
  dsimp only
  let D := C.swarmParSubCap sgn ho hρ0 hρ
  let v : Euc 2 := swarmCapOffset o
  have hv_norm : ‖v‖ = |o| := swarmCapOffset_norm o
  have hv_pos : 0 < ‖v‖ := hv_norm ▸ ho0
  have hv_ne0 : v ≠ 0 := norm_pos_iff.mp hv_pos
  have hv_in : ‖v‖ < ε_in := hv_norm ▸ ho_lt.trans_le (min_le_left _ _)
  have hv_p : ‖v‖ < ε_pair := hv_norm ▸ ho_lt.trans_le (min_le_right _ _)
  let vv : ClosedD2 := ⟨v, mem_closedBall_zero_iff.mpr
    ((hv_in.le.trans hεin_le).trans (by norm_num))⟩
  let zz : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hz_p : ‖(zz : Euc 2)‖ < ε_pair := by simpa [zz] using hεp0
  obtain ⟨B_sl⟩ := hpair_slice vv zz hv_p hz_p
  let φ (x : ClosedD2) : ClosedD2 :=
    ⟨swarmPuncDiskDiffeo2D.toEquiv x.1, mem_closedBall_zero_iff.mpr
      (by rw [norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp x.2)⟩
  have hD_core (x : ClosedD2) : D.disc.core x = discOffsetCore4D C.disc v (φ x).1 := by
    change D.disc.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [← D.disc.extMap_eq]
    exact C.swarm_parallel_coreMap_eq_v5 sgn ho hρ0 hρ x.1
  have hC_zero (y : ClosedD2) : discOffsetCore4D C.disc (0 : Euc 2) y.1 = C.disc.core y :=
    C.disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hD_inner : ∀ u u' : ClosedD2, D.disc.core u = C.disc.core u' →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(u' : Euc 2)‖ < 1 / 2 := fun u u' hEq => by
    rw [hD_core] at hEq
    obtain ⟨h1, h2⟩ := hin_off v hv_pos hv_in (φ u) u' hEq
    change ‖swarmPuncDiskDiffeo2D.toEquiv u.1‖ < 1 / 2 at h1
    rw [norm_swarmPuncDiskDiffeo2D] at h1
    exact ⟨h1, h2⟩
  let SD : Set (ClosedD2 × ClosedD2) := {p | D.disc.core p.1 = C.disc.core p.2}
  have hset : S' vv zz = SD := by
    ext p; constructor
    · intro hp
      have h2 : discOffsetCore4D C.disc v p.1.1 = C.disc.core p.2 := by
        have hp2 : discOffsetCore4D C.disc v p.1.1 = discOffsetCore4D C.disc 0 p.2.1 := hp.2
        rwa [hC_zero] at hp2
      obtain ⟨h1, _⟩ := hin_off v hv_pos hv_in p.1 p.2 h2
      have hφ1 : φ p.1 = p.1 := Subtype.ext (swarmPuncDiskDiffeo2D_eq_id_of_norm_le h1.le)
      show D.disc.core p.1 = C.disc.core p.2
      rw [hD_core, hφ1]; exact h2
    · intro hp
      obtain ⟨h1, _⟩ := hD_inner p.1 p.2 hp
      have hφ1 : φ p.1 = p.1 := Subtype.ext (swarmPuncDiskDiffeo2D_eq_id_of_norm_le h1.le)
      refine ⟨Or.inr hv_ne0, ?_⟩
      show discOffsetCore4D C.disc v p.1.1 = discOffsetCore4D C.disc 0 p.2.1
      rw [hC_zero, ← hφ1, ← hD_core]; exact hp
  let e : S' vv zz ≃ SD :=
    { toFun := fun p => ⟨p.1, hset ▸ p.2⟩
      invFun := fun p => ⟨p.1, hset.symm ▸ p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsgn (p : S' vv zz) :
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D C.disc)
        (e p).1.1.1 (e p).1.2.1 = sgn' vv zz p.1 := by
    have hD_hit : D.disc.core p.1.1 = C.disc.core p.1.2 := (e p).2
    obtain ⟨hx, _⟩ := hD_inner p.1.1 p.1.2 hD_hit
    exact SwarmV5.swarm_sign_congr_germ orient
      (C.swarm_parallel_coreMap_germ_v5 sgn ho hρ0 hρ hx) Filter.EventuallyEq.rfl
  have hD_transv : ∀ u u' : ClosedD2, D.disc.core u = C.disc.core u' →
      IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D C.disc) u.1 u'.1 := by
    intro u u' hEq
    let q : SD := ⟨(u, u'), hEq⟩
    let p : S' vv zz := e.symm q
    have hnz_sl : sgn' vv zz p.1 ≠ 0 := by
      have habs := B_sl.sign_abs p
      intro hz; rw [hz] at habs; norm_num at habs
    have hnz : manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D C.disc)
        u.1 u'.1 ≠ 0 := by
      have h1 := hsgn p
      change manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D C.disc)
        u.1 u'.1 = sgn' vv zz p.1 at h1
      rw [h1]; exact hnz_sl
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient
      ((D.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
        (hEq.trans (C.disc.extMap_eq (u', ⟨0, mem_closedBall_self zero_le_one⟩)).symm))).mp hnz
  let B_fin : SwarmV5.SwarmFiniteOppositePairing SD
      (fun p => manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D C.disc)
        p.1.1 p.2.1) :=
    B_sl.toSwarmFiniteOppositePairing.transport e hsgn
  have hf_cent (x : ClosedD2) (hx : ‖(x : Euc 2)‖ ≤ 1 / 2) :
      SwarmV5.swarmDiscSlice C.disc vv x = D.disc.core x := by
    change C.disc.framing (x, vv) = D.disc.core x
    rw [← C.disc.extMap_eq]
    exact (C.swarmParSubCap_core_central sgn ho hρ0 hρ hx).symm
  have hg_cent (x : ClosedD2) (_hx : ‖(x : Euc 2)‖ ≤ 1 / 2) :
      SwarmV5.swarmDiscSlice C.disc zz x = C.disc.core x := rfl
  refine ⟨hD_inner, hD_transv, ⟨{ toSwarmFiniteOppositePairing := B_fin, hit := fun p => p.2, fill := ?_ }⟩⟩
  intro y
  let p := e.symm y
  obtain ⟨F, hF, hFC, hFS⟩ := B_sl.fill p
  have hp_hit : D.disc.core p.1.1 = C.disc.core p.1.2 := (e p).2
  have hpinv_hit : D.disc.core (B_sl.inv p).1.1 = C.disc.core (B_sl.inv p).1.2 := (e (B_sl.inv p)).2
  obtain ⟨hx1, hy1⟩ := hD_inner p.1.1 p.1.2 hp_hit
  obtain ⟨hx2, hy2⟩ := hD_inner (B_sl.inv p).1.1 (B_sl.inv p).1.2 hpinv_hit
  have hloop := SwarmV5.swarm_whitneySegLoop_eq_of_central hf_cent hg_cent
    hx1.le hx2.le hy1.le hy2.le (B_sl.hit p) (B_sl.hit (B_sl.inv p)) hp_hit hpinv_hit
  refine ⟨F, fun z => ?_, hFC, hFS⟩
  rw [hF z, hloop]; rfl

omit [SecondCountableTopology M] in
/-- **Simultaneous Per-Label Parallel Subcap Transfer (`extra05E_parSubCap_simultaneous_transfer`)**:
Given locally-finite smooth cap families `(M_A, M_B)` indexed by `κ` with inner transverse
intersections against `M_B` and controlled fillings at `chainControlRadius η 3` avoiding closed
`Z_obs`, produces a SINGLE per-label threshold `ε_tr : κ → ℝ` (`0 < ε_tr l ≤ 1/4`) working
simultaneously for EVERY `(l, isB, k)`. -/
theorem extra05E_parSubCap_simultaneous_transfer
    {κ : Type} {K_obs : Set M}
    {bA bB : κ → FramedDiskBoundary M K_obs}
    (M_A : ∀ k, SmoothCap4D (bA k)) (M_B : ∀ k, SmoothCap4D (bB k))
    (orient : SmoothOrientation4D M)
    (hr : Continuous r) (hproper : Tendsto r (cocompact M) (cocompact HalfLine))
    {Z_obs : Set M} (hZ_cl : IsClosed Z_obs) (η : ControlRadius)
    (hMA_lf : LocallyFinite fun k => Set.range (M_A k).disc.framing)
    (hMB_lf : LocallyFinite fun k => Set.range (M_B k).disc.framing)
    (hInner : ∀ (l k : κ) (isB : Bool) (u v : ClosedD2),
      ((l, isB), u) ≠ ((k, true), v) →
      (if isB then (M_B l).disc.core else (M_A l).disc.core) u = (M_B k).disc.core v →
        ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2)
    (hTransv : ∀ (l k : κ) (isB : Bool) (u v : ClosedD2),
      ((l, isB), u) ≠ ((k, true), v) →
      (if isB then (M_B l).disc.core else (M_A l).disc.core) u = (M_B k).disc.core v →
        IsManifoldTransverseAt 4
          (if isB then discCoreMap4D (M_B l).disc else discCoreMap4D (M_A l).disc)
          (discCoreMap4D (M_B k).disc) u.1 v.1)
    (hPair : ∀ (l k : κ) (isB : Bool),
      let f := if isB then (M_B l).disc.core else (M_A l).disc.core
      let g := (M_B k).disc.core
      let S := {p : ClosedD2 × ClosedD2 | ((l, isB), p.1) ≠ ((k, true), p.2) ∧ f p.1 = g p.2}
      Nonempty (SwarmV5.SwarmFilledPairing r (chainControlRadius η 3 (by omega)) Z_obs f g S
        (fun p => manifoldTransverseSign4D orient
          (if isB then discCoreMap4D (M_B l).disc else discCoreMap4D (M_A l).disc)
          (discCoreMap4D (M_B k).disc) p.1.1 p.2.1))) :
    ∃ ε_tr : κ → ℝ, (∀ l, 0 < ε_tr l ∧ ε_tr l ≤ 1 / 4) ∧
      ∀ (l k : κ) (sgn : Bool) {o ρ : ℝ}
        (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
        0 < |o| → |o| < ε_tr l →
        (let DA := (M_A l).swarmParSubCap sgn ho hρ0 hρ
         (∀ u v : ClosedD2, DA.disc.core u = (M_B k).disc.core v →
           ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) ∧
         (∀ u v : ClosedD2, DA.disc.core u = (M_B k).disc.core v →
           IsManifoldTransverseAt 4 (discCoreMap4D DA.disc) (discCoreMap4D (M_B k).disc) u.1 v.1) ∧
         Nonempty (SwarmV5.SwarmFilledPairing r η Z_obs DA.disc.core (M_B k).disc.core
           {p : ClosedD2 × ClosedD2 | DA.disc.core p.1 = (M_B k).disc.core p.2}
           (fun p => manifoldTransverseSign4D orient (discCoreMap4D DA.disc) (discCoreMap4D (M_B k).disc)
             p.1.1 p.2.1))) ∧
        (let DB := (M_B l).swarmParSubCap sgn ho hρ0 hρ
         (∀ u v : ClosedD2, DB.disc.core u = (M_B k).disc.core v →
           ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) ∧
         (∀ u v : ClosedD2, DB.disc.core u = (M_B k).disc.core v →
           IsManifoldTransverseAt 4 (discCoreMap4D DB.disc) (discCoreMap4D (M_B k).disc) u.1 v.1) ∧
         Nonempty (SwarmV5.SwarmFilledPairing r η Z_obs DB.disc.core (M_B k).disc.core
           {p : ClosedD2 × ClosedD2 | DB.disc.core p.1 = (M_B k).disc.core p.2}
           (fun p => manifoldTransverseSign4D orient (discCoreMap4D DB.disc) (discCoreMap4D (M_B k).disc)
             p.1.1 p.2.1))) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have hPairThreshA : ∀ (l k : κ),
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
        ∀ (sgn : Bool) {o ρ : ℝ} (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
          0 < |o| → |o| < ε →
          let DA := (M_A l).swarmParSubCap sgn ho hρ0 hρ
          (∀ u v : ClosedD2, DA.disc.core u = (M_B k).disc.core v →
            ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) ∧
          (∀ u v : ClosedD2, DA.disc.core u = (M_B k).disc.core v →
            IsManifoldTransverseAt 4 (discCoreMap4D DA.disc) (discCoreMap4D (M_B k).disc) u.1 v.1) ∧
          Nonempty (SwarmV5.SwarmFilledPairing r η Z_obs DA.disc.core (M_B k).disc.core
            {p : ClosedD2 × ClosedD2 | DA.disc.core p.1 = (M_B k).disc.core p.2}
            (fun p => manifoldTransverseSign4D orient (discCoreMap4D DA.disc) (discCoreMap4D (M_B k).disc)
              p.1.1 p.2.1)) := by
    intro l k
    obtain ⟨A0⟩ := hPair l k false
    have hSeq : {p : ClosedD2 × ClosedD2 | ((l, false), p.1) ≠ ((k, true), p.2) ∧
        (M_A l).disc.core p.1 = (M_B k).disc.core p.2} =
        {p : ClosedD2 × ClosedD2 | (M_A l).disc.core p.1 = (M_B k).disc.core p.2} := by
      ext p; simp
    have A : SwarmV5.SwarmFilledPairing r (chainControlRadius η 3 (by omega)) Z_obs
        (M_A l).disc.core (M_B k).disc.core
        {p : ClosedD2 × ClosedD2 | (M_A l).disc.core p.1 = (M_B k).disc.core p.2}
        (fun p => manifoldTransverseSign4D orient
          (discCoreMap4D (M_A l).disc) (discCoreMap4D (M_B k).disc) p.1.1 p.2.1) :=
      hSeq ▸ A0
    obtain ⟨ε, hε0, hεle, h⟩ := extra05E_parSubCap_transfer_distinct orient hr hproper hZ_cl η
      (M_A l) (M_B k)
      (fun u v he => hInner l k false u v (by simp) he)
      (fun u v he => hTransv l k false u v (by simp) he) A
    exact ⟨ε, hε0, hεle, fun sgn o ρ ho hρ0 hρ _ ho_lt => h sgn ho hρ0 hρ ho_lt⟩
  have hPairThreshB : ∀ (l k : κ),
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
        ∀ (sgn : Bool) {o ρ : ℝ} (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
          0 < |o| → |o| < ε →
          let DB := (M_B l).swarmParSubCap sgn ho hρ0 hρ
          (∀ u v : ClosedD2, DB.disc.core u = (M_B k).disc.core v →
            ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) ∧
          (∀ u v : ClosedD2, DB.disc.core u = (M_B k).disc.core v →
            IsManifoldTransverseAt 4 (discCoreMap4D DB.disc) (discCoreMap4D (M_B k).disc) u.1 v.1) ∧
          Nonempty (SwarmV5.SwarmFilledPairing r η Z_obs DB.disc.core (M_B k).disc.core
            {p : ClosedD2 × ClosedD2 | DB.disc.core p.1 = (M_B k).disc.core p.2}
            (fun p => manifoldTransverseSign4D orient (discCoreMap4D DB.disc) (discCoreMap4D (M_B k).disc)
              p.1.1 p.2.1)) := by
    intro l k
    by_cases hlk : l = k
    · subst hlk
      obtain ⟨A0⟩ := hPair l l true
      have hSeq : {p : ClosedD2 × ClosedD2 | ((l, true), p.1) ≠ ((l, true), p.2) ∧
          (M_B l).disc.core p.1 = (M_B l).disc.core p.2} =
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (M_B l).disc.core p.1 = (M_B l).disc.core p.2} := by
        ext p; simp
      have A : SwarmV5.SwarmFilledPairing r (chainControlRadius η 3 (by omega)) Z_obs
          (M_B l).disc.core (M_B l).disc.core
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (M_B l).disc.core p.1 = (M_B l).disc.core p.2}
          (fun p => manifoldTransverseSign4D orient
            (discCoreMap4D (M_B l).disc) (discCoreMap4D (M_B l).disc) p.1.1 p.2.1) :=
        hSeq ▸ A0
      exact extra05E_parSubCap_transfer_self orient hr hproper hZ_cl η (M_B l)
        (fun u v huv he => hInner l l true u v (by simp [huv]) he)
        (fun u v huv he => hTransv l l true u v (by simp [huv]) he) A
    · obtain ⟨A0⟩ := hPair l k true
      have hSeq : {p : ClosedD2 × ClosedD2 | ((l, true), p.1) ≠ ((k, true), p.2) ∧
          (M_B l).disc.core p.1 = (M_B k).disc.core p.2} =
          {p : ClosedD2 × ClosedD2 | (M_B l).disc.core p.1 = (M_B k).disc.core p.2} := by
        ext p; simp [hlk]
      have A : SwarmV5.SwarmFilledPairing r (chainControlRadius η 3 (by omega)) Z_obs
          (M_B l).disc.core (M_B k).disc.core
          {p : ClosedD2 × ClosedD2 | (M_B l).disc.core p.1 = (M_B k).disc.core p.2}
          (fun p => manifoldTransverseSign4D orient
            (discCoreMap4D (M_B l).disc) (discCoreMap4D (M_B k).disc) p.1.1 p.2.1) :=
        hSeq ▸ A0
      obtain ⟨ε, hε0, hεle, h⟩ := extra05E_parSubCap_transfer_distinct orient hr hproper hZ_cl η
        (M_B l) (M_B k)
        (fun u v he => hInner l k true u v (by simp [hlk]) he)
        (fun u v he => hTransv l k true u v (by simp [hlk]) he) A
      exact ⟨ε, hε0, hεle, fun sgn o ρ ho hρ0 hρ _ ho_lt => h sgn ho hρ0 hρ ho_lt⟩
  choose dA hdA0 _ hdA_ok using hPairThreshA
  choose dB hdB0 _ hdB_ok using hPairThreshB
  let A_set (l : κ) : Set M := Set.range (M_A l).disc.framing ∪ Set.range (M_B l).disc.framing
  have hA_lf : LocallyFinite A_set := fun x => by
    obtain ⟨U, hU, hfinU⟩ := hMA_lf x
    obtain ⟨V, hV, hfinV⟩ := hMB_lf x
    refine ⟨U ∩ V, Filter.inter_mem hU hV, (hfinU.union hfinV).subset ?_⟩
    rintro k ⟨y, hyA | hyB, hyU, hyV⟩
    · exact Or.inl ⟨y, hyA, hyU⟩
    · exact Or.inr ⟨y, hyB, hyV⟩
  have hA_cpt (l : κ) : IsCompact (A_set l) :=
    (isCompact_range (M_A l).disc.framing.continuous).union
      (isCompact_range (M_B l).disc.framing.continuous)
  let d_min (l k : κ) : ℝ := min (dA l k) (dB l k)
  obtain ⟨a, ha0, hbound⟩ := SwarmV5.swarm_locallyFinite_pair_thresholds hA_lf hA_cpt d_min
    (fun l k => lt_min (hdA0 l k) (hdB0 l k))
  let ε_tr (l : κ) : ℝ := min (a l) (1 / 4)
  refine ⟨ε_tr, fun l => ⟨lt_min (ha0 l) (by norm_num), min_le_right _ _⟩, ?_⟩
  intro l k sgn o ρ ho hρ0 hρ ho0 ho_lt
  by_cases hmeet : (A_set l ∩ A_set k).Nonempty
  · have h1 := (hbound l k hmeet).1
    have h2 : ε_tr l ≤ a l := min_le_left _ _
    exact ⟨hdA_ok l k sgn ho hρ0 hρ ho0 (ho_lt.trans_le ((h2.trans h1).trans (min_le_left _ _))),
           hdB_ok l k sgn ho hρ0 hρ ho0 (ho_lt.trans_le ((h2.trans h1).trans (min_le_right _ _)))⟩
  · have hMB_sub : Set.range (M_B k).disc.core ⊆ A_set k := fun y hy =>
      Or.inr ((M_B k).disc.range_core_subset hy)
    have hEmptyA : ∀ u v : ClosedD2,
        ((M_A l).swarmParSubCap sgn ho hρ0 hρ).disc.core u ≠ (M_B k).disc.core v := fun u v hEq =>
      hmeet ⟨_, Or.inl ((M_A l).swarmParSubCap_range_subset sgn ho hρ0 hρ
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩),
        hMB_sub ⟨v, hEq.symm⟩⟩
    have hEmptyB : ∀ u v : ClosedD2,
        ((M_B l).swarmParSubCap sgn ho hρ0 hρ).disc.core u ≠ (M_B k).disc.core v := fun u v hEq =>
      hmeet ⟨_, Or.inr ((M_B l).swarmParSubCap_range_subset sgn ho hρ0 hρ
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩),
        hMB_sub ⟨v, hEq.symm⟩⟩
    refine ⟨⟨fun u v h => (hEmptyA u v h).elim, fun u v h => (hEmptyA u v h).elim, ⟨{
        finite := Set.finite_empty.subset (fun p hp => (hEmptyA p.1 p.2 hp).elim)
        inv := id, involutive := fun _ => rfl, no_fixed := fun p => (hEmptyA p.1.1 p.1.2 p.2).elim
        opposite := fun p => (hEmptyA p.1.1 p.1.2 p.2).elim
        sign_abs := fun p => (hEmptyA p.1.1 p.1.2 p.2).elim
        hit := fun p => (hEmptyA p.1.1 p.1.2 p.2).elim
        fill := fun p => (hEmptyA p.1.1 p.1.2 p.2).elim
      }⟩⟩,
      ⟨fun u v h => (hEmptyB u v h).elim, fun u v h => (hEmptyB u v h).elim, ⟨{
        finite := Set.finite_empty.subset (fun p hp => (hEmptyB p.1 p.2 hp).elim)
        inv := id, involutive := fun _ => rfl, no_fixed := fun p => (hEmptyB p.1.1 p.1.2 p.2).elim
        opposite := fun p => (hEmptyB p.1.1 p.1.2 p.2).elim
        sign_abs := fun p => (hEmptyB p.1.1 p.1.2 p.2).elim
        hit := fun p => (hEmptyB p.1.1 p.1.2 p.2).elim
        fill := fun p => (hEmptyB p.1.1 p.1.2 p.2).elim
      }⟩⟩⟩

end OffsetTransfer05E

section ClosedZfillHelpers05E

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
/-- Trivial `Extra05CapPairInZ` whenever two caps have disjoint 2D cores. -/
theorem extra05E_capPairInZ_of_disjoint
    (orient : SmoothOrientation4D M) (η_pair : ControlRadius) (Z_obs Z_fill : Set M)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    (hDisj : Disjoint (Set.range C₁.disc.core) (Set.range C₂.disc.core)) :
    Extra05CapPairInZ (r := r) orient η_pair Z_obs Z_fill C₁ C₂ := by
  have hEmpty : ∀ p : ClosedD2 × ClosedD2, C₁.disc.core p.1 ≠ C₂.disc.core p.2 := fun p hEq =>
    Set.disjoint_left.mp hDisj ⟨p.1, rfl⟩ ⟨p.2, hEq.symm⟩
  refine ⟨{
    finite := Set.finite_empty.subset (fun p hp => (hEmpty p hp).elim)
    inv := id
    involutive := fun _ => rfl
    no_fixed := fun p => (hEmpty p.1 p.2).elim
    opposite := fun p => (hEmpty p.1 p.2).elim
    sign_abs := fun p => (hEmpty p.1 p.2).elim
    hit := fun p => (hEmpty p.1 p.2).elim
    fill := fun p => (hEmpty p.1 p.2).elim
  }, fun p => (hEmpty p.1 p.2).elim⟩

omit [SecondCountableTopology M] in
/-- Transports a `SwarmFilledPairing` across two `SmoothCap4D`s with identical `.disc.framing`
and `.disc.extMap` (e.g. across `swarmGuideCapCastBoundary`). -/
def extra05E_filledPairing_of_eq_framing_extMap
    (orient : SmoothOrientation4D M) (η_pair : ControlRadius) (Z_obs : Set M)
    {K₁ K₂ K₃ : Set M}
    {b₁ : FramedDiskBoundary M K₁} {b₁' : FramedDiskBoundary M K₂}
    {b₂ : FramedDiskBoundary M K₃}
    (C₁ : SmoothCap4D b₁) (C₁' : SmoothCap4D b₁') (C₂ : SmoothCap4D b₂)
    (hFr : C₁'.disc.framing = C₁.disc.framing)
    (hExt : C₁'.disc.extMap = C₁.disc.extMap)
    (A : SwarmV5.SwarmFilledPairing r η_pair Z_obs C₁.disc.core C₂.disc.core
      {p : ClosedD2 × ClosedD2 | C₁.disc.core p.1 = C₂.disc.core p.2}
      (fun p => manifoldTransverseSign4D orient (discCoreMap4D C₁.disc) (discCoreMap4D C₂.disc)
        p.1.1 p.2.1)) :
    SwarmV5.SwarmFilledPairing r η_pair Z_obs C₁'.disc.core C₂.disc.core
      {p : ClosedD2 × ClosedD2 | C₁'.disc.core p.1 = C₂.disc.core p.2}
      (fun p => manifoldTransverseSign4D orient (discCoreMap4D C₁'.disc) (discCoreMap4D C₂.disc)
        p.1.1 p.2.1) := by
  have hCore : C₁'.disc.core = C₁.disc.core := by
    ext u; change C₁'.disc.framing (u, _) = C₁.disc.framing (u, _); rw [hFr]
  have hCoreMap : discCoreMap4D C₁'.disc = discCoreMap4D C₁.disc := by
    funext x; unfold discCoreMap4D; rw [hExt]
  rw [hCore, hCoreMap]
  exact A

omit [SecondCountableTopology M] in
/-- Given locally finite cap families `C₁ : I → SmoothCap4D ...` and `C₂ : J → SmoothCap4D ...`
together with `SwarmFilledPairing r η_pair Z_obs` for every `(i, j)`, produces a SINGLE closed
locally-finite union `Z_fill` disjoint from `Z_obs` certifying `Extra05CapPairInZ` simultaneously
for every `(i, j)`. -/
theorem extra05E_closed_Zfill_of_pairings
    {I J : Type} {K₁ K₂ : Set M}
    {b₁ : I → FramedDiskBoundary M K₁} {b₂ : J → FramedDiskBoundary M K₂}
    (C₁ : ∀ i, SmoothCap4D (b₁ i)) (C₂ : ∀ j, SmoothCap4D (b₂ j))
    (orient : SmoothOrientation4D M)
    (hr : Continuous r) (hproper : Tendsto r (cocompact M) (cocompact HalfLine))
    {Z_obs : Set M} (η_pair : ControlRadius)
    (hC₁_lf : LocallyFinite fun i => Set.range (C₁ i).disc.core)
    (hC₂_lf : LocallyFinite fun j => Set.range (C₂ j).disc.core)
    (hPair : ∀ (i : I) (j : J),
      Nonempty (SwarmV5.SwarmFilledPairing r η_pair Z_obs (C₁ i).disc.core (C₂ j).disc.core
        {p : ClosedD2 × ClosedD2 | (C₁ i).disc.core p.1 = (C₂ j).disc.core p.2}
        (fun p => manifoldTransverseSign4D orient
          (discCoreMap4D (C₁ i).disc) (discCoreMap4D (C₂ j).disc) p.1.1 p.2.1))) :
    ∃ Z_fill : Set M,
      IsClosed Z_fill ∧
      Disjoint Z_fill Z_obs ∧
      ∀ (i : I) (j : J), Extra05CapPairInZ (r := r) orient η_pair Z_obs Z_fill (C₁ i) (C₂ j) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let P (i : I) (j : J) := Classical.choice (hPair i j)
  let S (i : I) (j : J) : Set (ClosedD2 × ClosedD2) :=
    {p | (C₁ i).disc.core p.1 = (C₂ j).disc.core p.2}
  have hFill (i : I) (j : J) (p : S i j) := (P i j).fill p
  choose D hDbdy hDdisj hDsm using hFill
  let F_ij (i : I) (j : J) : Set M := ⋃ p : S i j, Set.range (D i j p)
  have hFij_cpt (i : I) (j : J) : IsCompact (F_ij i j) := by
    let _ : Finite (S i j) := (P i j).finite.to_subtype
    exact isCompact_iUnion fun p => isCompact_range (D i j p).continuous
  let F_i (i : I) : Set M := ⋃ j : J, F_ij i j
  have hJ_fin (i : I) : {j : J | (Set.range (C₂ j).disc.core ∩ Set.range (C₁ i).disc.core).Nonempty}.Finite :=
    hC₂_lf.finite_nonempty_inter_compact (isCompact_range (C₁ i).disc.core.continuous)
  have hFi_eq (i : I) :
      F_i i = ⋃ j ∈ {j : J | (Set.range (C₂ j).disc.core ∩ Set.range (C₁ i).disc.core).Nonempty},
        F_ij i j := by
    ext y; simp only [F_i, mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      rcases mem_iUnion.mp hj with ⟨p, hp⟩
      exact ⟨j, ⟨(C₁ i).disc.core p.1.1, ⟨p.1.2, p.2.symm⟩, ⟨p.1.1, rfl⟩⟩, hj⟩
    · rintro ⟨j, _, hj⟩; exact ⟨j, hj⟩
  have hFi_cpt (i : I) : IsCompact (F_i i) := by
    rw [hFi_eq i]
    exact (hJ_fin i).isCompact_biUnion fun j _ => hFij_cpt i j
  have hFi_lf : LocallyFinite F_i := by
    refine locallyFinite_of_proper_r_proximity hr hproper hC₁_lf ?_
    intro R
    obtain ⟨C_bd, _, hC_bd⟩ := exists_bound_controlRadius_on_Iic η_pair R
    refine ⟨R + C_bd, fun i x hx hxr => ?_⟩
    rcases mem_iUnion.mp hx with ⟨j, hj⟩
    rcases mem_iUnion.mp hj with ⟨p, hp⟩
    let z0 : BoundaryS1 := ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num⟩
    have hz_mem : D i j p (boundaryS1ToD2 z0) ∈ Set.range (D i j p) := ⟨_, rfl⟩
    have hD_meet : D i j p (boundaryS1ToD2 z0) ∈ Set.range (C₁ i).disc.core := by
      rw [hDbdy i j p z0]
      unfold whitneySegLoop; dsimp only [ContinuousMap.coe_mk]
      split_ifs with h0
      · exact ⟨_, rfl⟩
      · exfalso
        have hval : (z0 : Euc 2) 1 = 0 := by simp [z0]
        linarith
    have hdist : dist (r x) (r (D i j p (boundaryS1ToD2 z0))) < η_pair (r x) :=
      hDsm i j p x hp _ hz_mem
    have hd' : |(r x).1 - (r (D i j p (boundaryS1ToD2 z0))).1| ≤ C_bd := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hdist.le.trans (hC_bd _ hxr)
    exact ⟨D i j p (boundaryS1ToD2 z0), hD_meet, by linarith [(abs_le.mp hd').1]⟩
  refine ⟨⋃ i : I, F_i i, hFi_lf.isClosed_iUnion fun i => (hFi_cpt i).isClosed, ?_, ?_⟩
  · refine disjoint_iUnion_left.mpr fun i => disjoint_iUnion_left.mpr fun j =>
      disjoint_iUnion_left.mpr fun p => hDdisj i j p
  · intro i j
    refine ⟨P i j, fun p => ⟨D i j p, hDbdy i j p, ?_, hDsm i j p⟩⟩
    exact (Set.subset_iUnion (fun q => Set.range (D i j q)) p).trans
      ((Set.subset_iUnion (fun j' => F_ij i j') j).trans (Set.subset_iUnion F_i i))

end ClosedZfillHelpers05E

section ChildPreservingAssembler05E

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Child-preserving characterization of a height-1 grope built from
`B : SwarmV5.SwarmOblig2BPushedCapBranchData b S_lower`:
- for `.embedded C _ _`, `G.carrier ⊆ Set.range C.disc.framing`;
- for `.punctured C g ... CA CB ...`, there is `hG : G.stage.toThickened.genus = g` such that
  every `G.childA i` / `G.childB i` has identical `.disc.framing` and `.disc.extMap` to
  `CA (i.cast hG)` / `CB (i.cast hG)`. -/
def Extra05EBranchChildrenMatch {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} {S_lower : Set M}
    (B : SwarmV5.SwarmOblig2BPushedCapBranchData b S_lower)
    (G : SmoothModelGrope4D b 1) : Prop :=
  match B with
  | .embedded C _ _ =>
      G.carrier ⊆ Set.range C.disc.framing
  | .punctured _ g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CA CB _ _ _ _ _ _ =>
      ∃ hG : G.stage.toThickened.genus = g,
        (∀ i : Fin G.stage.toThickened.genus,
          (G.childA i).disc.framing = (CA (i.cast hG)).disc.framing ∧
          (G.childA i).disc.extMap = (CA (i.cast hG)).disc.extMap) ∧
        (∀ i : Fin G.stage.toThickened.genus,
          (G.childB i).disc.framing = (CB (i.cast hG)).disc.framing ∧
          (G.childB i).disc.extMap = (CB (i.cast hG)).disc.extMap)

omit [SecondCountableTopology M] in
private lemma extra05E_capCastBoundary_extMap {K_obs : Set M}
    {b₁ b₂ : FramedDiskBoundary M K_obs} (h : b₁ = b₂) (C : SmoothCap4D b₁) :
    (SwarmV5.swarmGuideCapCastBoundary h C).disc.extMap = C.disc.extMap := by
  subst h; rfl

omit [SecondCountableTopology M] in
/-- Child-preserving upgrade of `SwarmV5.SwarmOblig2BPushedCapBranchData.build`. -/
theorem extra05E_pushedCapBranchData_build_with_children {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} {S_lower : Set M}
    (B : SwarmV5.SwarmOblig2BPushedCapBranchData b S_lower)
    (hb_sub : Set.range b.map ⊆ S_lower) :
    ∃ G : SmoothModelGrope4D b 1,
      G.bodyCarrier ⊆ B.bodyEnv ∧
      G.openCapsCarrier ⊆ B.openCapsEnv ∧
      G.bodyCarrier ∩ S_lower = Set.range b.map ∧
      (∀ l, (G.childA l).disc.doublePoints.Finite) ∧
      (∀ l, (G.childB l).disc.doublePoints.Finite) ∧
      Extra05EBranchChildrenMatch B G := by
  classical
  cases B with
  | embedded C hInj hOpen =>
    obtain ⟨G, hCar, hSeam, hOpenSub, hfA, hfB⟩ :=
      SwarmV5.swarm_guide_stage2_branch_of_embedded_cap C hInj hb_sub hOpen
    exact ⟨G, subset_union_left.trans hCar, hOpenSub, hSeam, hfA, hfB, hCar⟩
  | punctured C g hg u δ hδ0 hu_in hu_disj hC_inj torusMap torusOpenDom htor_open htor_cd
      htor_bij htor_dom htor_inj htor_pw htor_K seamParam hseam_glue hbase_inter hseam_open
      bA bB hbA hbB CA CB hCA hCB hfA hfB hC_punc htor_low =>
    obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := C.exists_open_bij_nhds
    have hDom : handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖} ⊆ U_bij := by
      rintro _ ⟨p, _, rfl⟩; exact hUbij_sub ⟨p, trivial, rfl⟩
    have hBaseEq :
        C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖}) =
          C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖} := by
      ext y; constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, (C.disc.extMap_eq p).symm⟩
      · rintro ⟨p, hp, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, C.disc.extMap_eq p⟩
    have hC_K : Disjoint
        (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖}))
        K_obs := by
      rw [hBaseEq]; exact C.disc.disjoint_K.mono_left (Set.image_subset_range _ _)
    have hC_b : ∀ p : attachingRegion, C.disc.extMap (handleToEuc4 p.1) = b.map p := fun p =>
      (C.disc.extMap_eq p.1).trans (C.disc.agrees_boundary p)
    let S_sub := SmoothModelSurfaceStage4D.ofMultiPuncturedBase hg u δ hδ0 hu_in hu_disj
      C.disc.extMap U_bij hUbij_open C.disc.contMDiff_extMap.contMDiffOn hUbij hDom hC_inj hC_K hC_b
      torusMap torusOpenDom htor_open htor_cd htor_bij htor_dom htor_inj htor_pw htor_K
      seamParam hseam_glue hbase_inter hseam_open
    let S : SmoothModelSurfaceStage4D b := S_sub.val
    obtain ⟨hG_eq, hThick_eq, hBasisA_eq, hBasisB_eq⟩ := S_sub.property
    have hCastA (j : Fin S.toThickened.genus) : bA (j.cast hG_eq) = S.toThickened.basisA j := by
      apply framedDiskBoundary_ext_map; funext p
      have h1 := hbA (j.cast hG_eq) p
      have h2 := hBasisA_eq (j.cast hG_eq) p
      have hcast : (j.cast hG_eq).cast hG_eq.symm = j := Fin.ext rfl
      rw [hcast] at h2; exact h1.trans h2.symm
    have hCastB (j : Fin S.toThickened.genus) : bB (j.cast hG_eq) = S.toThickened.basisB j := by
      apply framedDiskBoundary_ext_map; funext p
      have h1 := hbB (j.cast hG_eq) p
      have h2 := hBasisB_eq (j.cast hG_eq) p
      have hcast : (j.cast hG_eq).cast hG_eq.symm = j := Fin.ext rfl
      rw [hcast] at h2; exact h1.trans h2.symm
    let CA' (j : Fin S.toThickened.genus) : SmoothCap4D (S.toThickened.basisA j) :=
      SwarmV5.swarmGuideCapCastBoundary (hCastA j) (CA (j.cast hG_eq))
    let CB' (j : Fin S.toThickened.genus) : SmoothCap4D (S.toThickened.basisB j) :=
      SwarmV5.swarmGuideCapCastBoundary (hCastB j) (CB (j.cast hG_eq))
    have hCA'_disj (j : Fin S.toThickened.genus) :
        Disjoint ((CA' j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          S.toThickened.thickening := by
      rw [hThick_eq, SwarmV5.swarmGuideCapCastBoundary_framing]; exact hCA (j.cast hG_eq)
    have hCB'_disj (j : Fin S.toThickened.genus) :
        Disjoint ((CB' j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          S.toThickened.thickening := by
      rw [hThick_eq, SwarmV5.swarmGuideCapCastBoundary_framing]; exact hCB (j.cast hG_eq)
    let G : SmoothModelGrope4D b 1 := smoothModelGropeOne_of_basis_caps S CA' CB' hCA'_disj hCB'_disj
    have hBodyEq : G.bodyCarrier =
        C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖} ∪
        ⋃ j : Fin g, torusMap j '' modelPuncturedTorus4D := by
      rw [SwarmV5.swarmGuide_height1_bodyCarrier_eq]; change S.toThickened.thickening = _; rw [hThick_eq, hBaseEq]
    have hOpenEq : G.openCapsCarrier =
        (⋃ j : Fin g, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
        (⋃ j : Fin g, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
      change (⋃ j : Fin S.toThickened.genus,
            (CA' j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          (⋃ j : Fin S.toThickened.genus,
            (CB' j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) = _
      congr 1
      · ext y; simp only [mem_iUnion, CA', SwarmV5.swarmGuideCapCastBoundary_framing]
        constructor
        · rintro ⟨j, hj⟩; exact ⟨j.cast hG_eq, hj⟩
        · rintro ⟨j, hj⟩
          refine ⟨j.cast hG_eq.symm, ?_⟩
          have hcast : (j.cast hG_eq.symm).cast hG_eq = j := Fin.ext rfl
          rwa [hcast]
      · ext y; simp only [mem_iUnion, CB', SwarmV5.swarmGuideCapCastBoundary_framing]
        constructor
        · rintro ⟨j, hj⟩; exact ⟨j.cast hG_eq, hj⟩
        · rintro ⟨j, hj⟩
          refine ⟨j.cast hG_eq.symm, ?_⟩
          have hcast : (j.cast hG_eq.symm).cast hG_eq = j := Fin.ext rfl
          rwa [hcast]
    have hSeam : G.bodyCarrier ∩ S_lower = Set.range b.map := by
      refine subset_antisymm ?_ ?_
      · rintro y ⟨hyB, hyS⟩
        rw [hBodyEq] at hyB
        rcases hyB with ⟨p, hp_punc, rfl⟩ | hyTor
        · by_cases hp : (p.1 : Euc2) ∈ OpenD2
          · exact (Set.disjoint_left.mp hC_punc ⟨p, ⟨hp, hp_punc⟩, rfl⟩ hyS).elim
          · have hpn : ‖(p.1 : Euc2)‖ = 1 :=
              le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
                (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
            let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hpn⟩
            exact ⟨q, (C.disc.agrees_boundary q).symm⟩
        · rcases mem_iUnion.mp hyTor with ⟨j, hj⟩
          exact (Set.disjoint_left.mp (htor_low j) hj hyS).elim
      · intro y hy
        exact ⟨(G.stage.toThickened.bdry_subset.trans (subset_union_left.trans subset_union_left)) hy,
          hb_sub hy⟩
    refine ⟨G, hBodyEq.subset, hOpenEq.subset, hSeam,
      fun l => by simpa only [G, smoothModelGropeOne_of_basis_caps, CA',
        SwarmV5.swarmGuideCapCastBoundary_doublePoints] using hfA (l.cast hG_eq),
      fun l => by simpa only [G, smoothModelGropeOne_of_basis_caps, CB',
        SwarmV5.swarmGuideCapCastBoundary_doublePoints] using hfB (l.cast hG_eq),
      ⟨hG_eq,
        fun i => ⟨by simpa only [G, smoothModelGropeOne_of_basis_caps, CA'] using
            SwarmV5.swarmGuideCapCastBoundary_framing (hCastA i) (CA (i.cast hG_eq)),
          by simpa only [G, smoothModelGropeOne_of_basis_caps, CA'] using
            extra05E_capCastBoundary_extMap (hCastA i) (CA (i.cast hG_eq))⟩,
        fun i => ⟨by simpa only [G, smoothModelGropeOne_of_basis_caps, CB'] using
            SwarmV5.swarmGuideCapCastBoundary_framing (hCastB i) (CB (i.cast hG_eq)),
          by simpa only [G, smoothModelGropeOne_of_basis_caps, CB'] using
            extra05E_capCastBoundary_extMap (hCastB i) (CB (i.cast hG_eq))⟩⟩⟩

/-- **Child-Preserving Global Stage-2 Assembler (`extra05E_stage2_of_pushedDown_branches_with_children`)**:
Strengthens `SwarmV5.swarm_oblig2B_stage2_of_pushedDown_branches` to simultaneously return
`Extra05EBranchChildrenMatch` for every `.parallelTorus` branch `(k, j)`! -/
theorem extra05E_stage2_of_pushedDown_branches_with_children
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hLoopLe : ∀ t, stage4LoopFillRadius_A3 η t ≤ η_branch t)
    (R : SwarmV5.SwarmOblig2BBranchResolution S1 η_branch) :
    ∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch,
      (∀ k j, (S2.GA k j).bodyCarrier ⊆ R.totalBodyEnv k (.inl j)) ∧
      (∀ k j, (S2.GB k j).bodyCarrier ⊆ R.totalBodyEnv k (.inr j)) ∧
      (∀ k j, (S2.GA k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inl j)) ∧
      (∀ k j, (S2.GB k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inr j)) ∧
      (∀ k j (h : S1.isParTorus k (j.cast (R.hG_eq k))),
        Extra05EBranchChildrenMatch (R.branchA k j h) (S2.GA k j) ∧
        Extra05EBranchChildrenMatch (R.branchB k j h) (S2.GB k j)) := by
  classical
  have hStage1_props (k : Qv.Q.S.κ) :
      (S1.T k).stage.toThickened.thickening =
        S1.B.swarmRetainedBase S1.ρ k ∪ ⋃ j, (S1.t k).torusMap j '' modelPuncturedTorus4D ∧
      (∀ (j : Fin (S1.C k).g) (p : attachingRegion),
        ((S1.T k).stage.toThickened.basisA (j.cast (R.hG_eq k).symm)).map p =
          (S1.t k).torusMap j (torusBasisAMap p)) ∧
      (∀ (j : Fin (S1.C k).g) (p : attachingRegion),
        ((S1.T k).stage.toThickened.basisB (j.cast (R.hG_eq k).symm)).map p =
          (S1.t k).torusMap j (torusBasisBMap p)) := by
    obtain ⟨_, hTh, hA, hB⟩ := S1.stage1_basis_props k
    exact ⟨hTh, hA, hB⟩
  have hBuild (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) :
      ∃ (GA : SmoothModelGrope4D ((S1.T k).stage.toThickened.basisA j) 1)
        (GB : SmoothModelGrope4D ((S1.T k).stage.toThickened.basisB j) 1),
        GA.bodyCarrier ∩ (S1.T k).stage.toThickened.thickening = Set.range ((S1.T k).stage.toThickened.basisA j).map ∧
        GB.bodyCarrier ∩ (S1.T k).stage.toThickened.thickening = Set.range ((S1.T k).stage.toThickened.basisB j).map ∧
        GA.bodyCarrier ⊆ R.totalBodyEnv k (.inl j) ∧
        GB.bodyCarrier ⊆ R.totalBodyEnv k (.inr j) ∧
        GA.openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inl j) ∧
        GB.openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inr j) ∧
        (¬ S1.isParTorus k (j.cast (R.hG_eq k)) →
          Disjoint GA.carrier GB.carrier ∧
          Disjoint GA.openCapsCarrier (S1.T k).stage.toThickened.thickening ∧
          Disjoint GB.openCapsCarrier (S1.T k).stage.toThickened.thickening) ∧
        (∀ l, (GA.childA l).disc.doublePoints.Finite) ∧
        (∀ l, (GA.childB l).disc.doublePoints.Finite) ∧
        (∀ l, (GB.childA l).disc.doublePoints.Finite) ∧
        (∀ l, (GB.childB l).disc.doublePoints.Finite) ∧
        (∀ h : S1.isParTorus k (j.cast (R.hG_eq k)),
          Extra05EBranchChildrenMatch (R.branchA k j h) GA ∧
          Extra05EBranchChildrenMatch (R.branchB k j h) GB) := by
    let j0 : Fin (S1.C k).g := j.cast (R.hG_eq k)
    have hcast : j0.cast (R.hG_eq k).symm = j := Fin.ext rfl
    by_cases hpar : S1.isParTorus k j0
    · obtain ⟨GA, hGA_b, hGA_o, hGA_s, hfAA, hfAB, hChA⟩ :=
        extra05E_pushedCapBranchData_build_with_children (R.branchA k j hpar)
          ((S1.T k).stage.toThickened.basisA_subset j)
      obtain ⟨GB, hGB_b, hGB_o, hGB_s, hfBA, hfBB, hChB⟩ :=
        extra05E_pushedCapBranchData_build_with_children (R.branchB k j hpar)
          ((S1.T k).stage.toThickened.basisB_subset j)
      refine ⟨GA, GB, hGA_s, hGB_s, ?_, ?_, ?_, ?_, fun hn => False.elim (hn hpar),
        hfAA, hfAB, hfBA, hfBB, fun _ => ⟨hChA, hChB⟩⟩
      · unfold SwarmV5.SwarmOblig2BBranchResolution.totalBodyEnv; dsimp only; split_ifs with hp; exact hGA_b; exact (hp hpar).elim
      · unfold SwarmV5.SwarmOblig2BBranchResolution.totalBodyEnv; dsimp only; split_ifs with hp; exact hGB_b; exact (hp hpar).elim
      · unfold SwarmV5.SwarmOblig2BBranchResolution.totalOpenCapsEnv; dsimp only; split_ifs with hp; exact hGA_o; exact (hp hpar).elim
      · unfold SwarmV5.SwarmOblig2BBranchResolution.totalOpenCapsEnv; dsimp only; split_ifs with hp; exact hGB_o; exact (hp hpar).elim
    · obtain ⟨hTh, hA_eq, hB_eq⟩ := hStage1_props k
      cases hk : S1.kind k j0 with
      | parallelTorus => exact False.elim (hpar (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
      | localFill V fill htor_eq hret hoth _ _ _ =>
        have hbA : fill.bA = (S1.T k).stage.toThickened.basisA j := by
          apply framedDiskBoundary_ext_map; funext p
          have h1 := fill.hbA_map p; have h2 := hA_eq j0 p
          rw [hcast, htor_eq] at h2; exact h1.trans h2.symm
        have hbB : fill.bB = (S1.T k).stage.toThickened.basisB j := by
          apply framedDiskBoundary_ext_map; funext p
          have h1 := fill.hbB_map p; have h2 := hB_eq j0 p
          rw [hcast, htor_eq] at h2; exact h1.trans h2.symm
        let GA := SwarmV5.grope1CastBoundary hbA fill.GA
        let GB := SwarmV5.grope1CastBoundary hbB fill.GB
        have hGA_car : GA.carrier = fill.GA.carrier := SwarmV5.grope1CastBoundary_carrier hbA fill.GA
        have hGB_car : GB.carrier = fill.GB.carrier := SwarmV5.grope1CastBoundary_carrier hbB fill.GB
        have hGA_body : GA.bodyCarrier = fill.GA.bodyCarrier := SwarmV5.grope1CastBoundary_bodyCarrier hbA fill.GA
        have hGB_body : GB.bodyCarrier = fill.GB.bodyCarrier := SwarmV5.grope1CastBoundary_bodyCarrier hbB fill.GB
        have hGA_open : GA.openCapsCarrier = fill.GA.openCapsCarrier := SwarmV5.grope1CastBoundary_openCapsCarrier hbA fill.GA
        have hGB_open : GB.openCapsCarrier = fill.GB.openCapsCarrier := SwarmV5.grope1CastBoundary_openCapsCarrier hbB fill.GB
        refine ⟨GA, GB, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ⟨?_, ?_, ?_⟩,
          SwarmV5.grope1CastBoundary_finiteA hbA fill.GA fill.hGA_finA,
          SwarmV5.grope1CastBoundary_finiteB hbA fill.GA fill.hGA_finB,
          SwarmV5.grope1CastBoundary_finiteA hbB fill.GB fill.hGB_finA,
          SwarmV5.grope1CastBoundary_finiteB hbB fill.GB fill.hGB_finB,
          fun h => False.elim (hpar h)⟩
        · rw [hGA_body, hTh]
          refine subset_antisymm ?_ (fun y hy => ⟨by rw [← hGA_body]; exact (GA.stage.toThickened.bdry_subset.trans (subset_union_left.trans subset_union_left)) hy, hTh ▸ (S1.T k).stage.toThickened.basisA_subset j hy⟩)
          rintro y ⟨hyB, hyRet | hyTorU⟩
          · exact (Set.disjoint_left.mp hret (fill.hGA_sub (Or.inl hyB)) hyRet).elim
          · rcases mem_iUnion.mp hyTorU with ⟨l, hyTor⟩
            by_cases hlj : l = j0
            · rw [hlj, htor_eq] at hyTor
              have hmem : y ∈ fill.GA.bodyCarrier ∩ fill.torusMap '' modelPuncturedTorus4D := ⟨hyB, hyTor⟩
              rw [fill.hGA_seam, hbA] at hmem; exact hmem
            · exact (Set.disjoint_left.mp (hoth l hlj) (fill.hGA_sub (Or.inl hyB)) hyTor).elim
        · rw [hGB_body, hTh]
          refine subset_antisymm ?_ (fun y hy => ⟨by rw [← hGB_body]; exact (GB.stage.toThickened.bdry_subset.trans (subset_union_left.trans subset_union_left)) hy, hTh ▸ (S1.T k).stage.toThickened.basisB_subset j hy⟩)
          rintro y ⟨hyB, hyRet | hyTorU⟩
          · exact (Set.disjoint_left.mp hret (fill.hGB_sub (Or.inl hyB)) hyRet).elim
          · rcases mem_iUnion.mp hyTorU with ⟨l, hyTor⟩
            by_cases hlj : l = j0
            · rw [hlj, htor_eq] at hyTor
              have hmem : y ∈ fill.GB.bodyCarrier ∩ fill.torusMap '' modelPuncturedTorus4D := ⟨hyB, hyTor⟩
              rw [fill.hGB_seam, hbB] at hmem; exact hmem
            · exact (Set.disjoint_left.mp (hoth l hlj) (fill.hGB_sub (Or.inl hyB)) hyTor).elim
        · unfold SwarmV5.SwarmOblig2BBranchResolution.totalBodyEnv; dsimp only; split_ifs with hp
          · exact (hpar hp).elim
          · rw [hGA_body]; exact subset_union_left.trans fill.hGA_sub
        · unfold SwarmV5.SwarmOblig2BBranchResolution.totalBodyEnv; dsimp only; split_ifs with hp
          · exact (hpar hp).elim
          · rw [hGB_body]; exact subset_union_left.trans fill.hGB_sub
        · unfold SwarmV5.SwarmOblig2BBranchResolution.totalOpenCapsEnv; dsimp only; split_ifs with hp
          · exact (hpar hp).elim
          · rw [hGA_open]; exact (SwarmV5.swarmGuide_height1_openCaps_subset_carrier fill.GA).trans fill.hGA_sub
        · unfold SwarmV5.SwarmOblig2BBranchResolution.totalOpenCapsEnv; dsimp only; split_ifs with hp
          · exact (hpar hp).elim
          · rw [hGB_open]; exact (SwarmV5.swarmGuide_height1_openCaps_subset_carrier fill.GB).trans fill.hGB_sub
        · rw [hGA_car, hGB_car]; exact fill.hGA_GB_disj
        · rw [hGA_open, hTh]
          refine Disjoint.union_right (hret.mono_left ((SwarmV5.swarmGuide_height1_openCaps_subset_carrier fill.GA).trans fill.hGA_sub))
            (disjoint_iUnion_right.mpr fun l => ?_)
          by_cases hlj : l = j0
          · rw [hlj, htor_eq]; exact fill.hGA_openCaps_disj_torus
          · exact (hoth l hlj).mono_left ((SwarmV5.swarmGuide_height1_openCaps_subset_carrier fill.GA).trans fill.hGA_sub)
        · rw [hGB_open, hTh]
          refine Disjoint.union_right (hret.mono_left ((SwarmV5.swarmGuide_height1_openCaps_subset_carrier fill.GB).trans fill.hGB_sub))
            (disjoint_iUnion_right.mpr fun l => ?_)
          by_cases hlj : l = j0
          · rw [hlj, htor_eq]; exact fill.hGB_openCaps_disj_torus
          · exact (hoth l hlj).mono_left ((SwarmV5.swarmGuide_height1_openCaps_subset_carrier fill.GB).trans fill.hGB_sub)
  choose GA GB hSeamA hSeamB hBodyA hBodyB hOpenA hOpenB hLocExtra hfAA hfAB hfBA hfBB hChildren using hBuild
  have hBodyA_par : ∀ k a (h : S1.isParTorus k (a.cast (R.hG_eq k))), (GA k a).bodyCarrier ⊆ (R.branchA k a h).bodyEnv :=
    fun k a h => by have := hBodyA k a; unfold SwarmV5.SwarmOblig2BBranchResolution.totalBodyEnv at this; dsimp only at this; split_ifs at this; exact this
  have hBodyB_par : ∀ k a (h : S1.isParTorus k (a.cast (R.hG_eq k))), (GB k a).bodyCarrier ⊆ (R.branchB k a h).bodyEnv :=
    fun k a h => by have := hBodyB k a; unfold SwarmV5.SwarmOblig2BBranchResolution.totalBodyEnv at this; dsimp only at this; split_ifs at this; exact this
  have hBodyA_loc : ∀ k a (h : ¬ S1.isParTorus k (a.cast (R.hG_eq k))),
      (GA k a).bodyCarrier ⊆ (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u (a.cast (R.hG_eq k))‖ < (S1.δ k).1 (a.cast (R.hG_eq k)) ∧ (p.2 : Euc 2) ∈ OpenD2}) :=
    fun k a h => by have := hBodyA k a; unfold SwarmV5.SwarmOblig2BBranchResolution.totalBodyEnv at this; dsimp only at this; split_ifs at this; exact this
  have hBodyB_loc : ∀ k a (h : ¬ S1.isParTorus k (a.cast (R.hG_eq k))),
      (GB k a).bodyCarrier ⊆ (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u (a.cast (R.hG_eq k))‖ < (S1.δ k).1 (a.cast (R.hG_eq k)) ∧ (p.2 : Euc 2) ∈ OpenD2}) :=
    fun k a h => by have := hBodyB k a; unfold SwarmV5.SwarmOblig2BBranchResolution.totalBodyEnv at this; dsimp only at this; split_ifs at this; exact this
  have hOpenA_par : ∀ k a (h : S1.isParTorus k (a.cast (R.hG_eq k))), (GA k a).openCapsCarrier ⊆ (R.branchA k a h).openCapsEnv :=
    fun k a h => by have := hOpenA k a; unfold SwarmV5.SwarmOblig2BBranchResolution.totalOpenCapsEnv at this; dsimp only at this; split_ifs at this; exact this
  have hOpenB_par : ∀ k a (h : S1.isParTorus k (a.cast (R.hG_eq k))), (GB k a).openCapsCarrier ⊆ (R.branchB k a h).openCapsEnv :=
    fun k a h => by have := hOpenB k a; unfold SwarmV5.SwarmOblig2BBranchResolution.totalOpenCapsEnv at this; dsimp only at this; split_ifs at this; exact this
  have hOpenA_loc : ∀ k a (h : ¬ S1.isParTorus k (a.cast (R.hG_eq k))),
      (GA k a).openCapsCarrier ⊆ (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u (a.cast (R.hG_eq k))‖ < (S1.δ k).1 (a.cast (R.hG_eq k)) ∧ (p.2 : Euc 2) ∈ OpenD2}) :=
    fun k a h => by have := hOpenA k a; unfold SwarmV5.SwarmOblig2BBranchResolution.totalOpenCapsEnv at this; dsimp only at this; split_ifs at this; exact this
  have hOpenB_loc : ∀ k a (h : ¬ S1.isParTorus k (a.cast (R.hG_eq k))),
      (GB k a).openCapsCarrier ⊆ (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u (a.cast (R.hG_eq k))‖ < (S1.δ k).1 (a.cast (R.hG_eq k)) ∧ (p.2 : Euc 2) ∈ OpenD2}) :=
    fun k a h => by have := hOpenB k a; unfold SwarmV5.SwarmOblig2BBranchResolution.totalOpenCapsEnv at this; dsimp only at this; split_ifs at this; exact this
  have hOpenAvoidSelf : ∀ {b' : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
      (G : SmoothModelGrope4D b' 1), Disjoint G.openCapsCarrier G.bodyCarrier := fun G => by
    rw [SwarmV5.swarmGuide_height1_bodyCarrier_eq]
    exact Disjoint.union_left
      (disjoint_iUnion_left.mpr fun r =>
        (G.child_openCaps_disj_body (.inl r)).mono_right (subset_union_left.trans subset_union_left))
      (disjoint_iUnion_left.mpr fun r =>
        (G.child_openCaps_disj_body (.inr r)).mono_right (subset_union_left.trans subset_union_left))
  have hBodyPw : Pairwise fun (x y : Σ k : Qv.Q.S.κ,
      Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus) =>
        Disjoint
          (Sum.elim (fun j => (GA x.1 j).bodyCarrier) (fun j => (GB x.1 j).bodyCarrier) x.2)
          (Sum.elim (fun j => (GA y.1 j).bodyCarrier) (fun j => (GB y.1 j).bodyCarrier) y.2) := by
    rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hne
    let j₁ := Sum.elim id id i₁; let j₂ := Sum.elim id id i₂
    by_cases hp1 : S1.isParTorus k₁ (j₁.cast (R.hG_eq k₁)) <;>
      by_cases hp2 : S1.isParTorus k₂ (j₂.cast (R.hG_eq k₂))
    · have hne' : (⟨k₁, ⟨i₁, hp1⟩⟩ : SwarmV5.SwarmOblig2BParBranchIdx S1 R.hG_eq) ≠ ⟨k₂, ⟨i₂, hp2⟩⟩ := by
        intro h; have hk : k₁ = k₂ := congrArg Sigma.fst h; subst hk
        have hi : i₁ = i₂ := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2); subst hi; exact hne rfl
      have hdisj := @R.parBodies_pw ⟨k₁, ⟨i₁, hp1⟩⟩ ⟨k₂, ⟨i₂, hp2⟩⟩ hne'
      rcases i₁ with a | a <;> rcases i₂ with b | b
      · exact hdisj.mono (hBodyA_par k₁ a hp1) (hBodyA_par k₂ b hp2)
      · exact hdisj.mono (hBodyA_par k₁ a hp1) (hBodyB_par k₂ b hp2)
      · exact hdisj.mono (hBodyB_par k₁ a hp1) (hBodyA_par k₂ b hp2)
      · exact hdisj.mono (hBodyB_par k₁ a hp1) (hBodyB_par k₂ b hp2)
    · have hpd := R.par_disj_localFill k₁ j₁ hp1 k₂ (j₂.cast (R.hG_eq k₂))
      cases hk2 : S1.kind k₂ (j₂.cast (R.hG_eq k₂)) with
      | parallelTorus => exact False.elim (hp2 (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk2]))
      | localFill =>
        simp only [hk2] at hpd
        rcases i₁ with a | a <;> rcases i₂ with b | b
        · exact hpd.1.mono ((hBodyA_par k₁ a hp1).trans subset_union_left) (hBodyA_loc k₂ b hp2)
        · exact hpd.1.mono ((hBodyA_par k₁ a hp1).trans subset_union_left) (hBodyB_loc k₂ b hp2)
        · exact hpd.2.mono ((hBodyB_par k₁ a hp1).trans subset_union_left) (hBodyA_loc k₂ b hp2)
        · exact hpd.2.mono ((hBodyB_par k₁ a hp1).trans subset_union_left) (hBodyB_loc k₂ b hp2)
    · have hpd := R.par_disj_localFill k₂ j₂ hp2 k₁ (j₁.cast (R.hG_eq k₁))
      cases hk1 : S1.kind k₁ (j₁.cast (R.hG_eq k₁)) with
      | parallelTorus => exact False.elim (hp1 (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk1]))
      | localFill =>
        simp only [hk1] at hpd
        rcases i₁ with a | a <;> rcases i₂ with b | b
        · exact hpd.1.symm.mono (hBodyA_loc k₁ a hp1) ((hBodyA_par k₂ b hp2).trans subset_union_left)
        · exact hpd.2.symm.mono (hBodyA_loc k₁ a hp1) ((hBodyB_par k₂ b hp2).trans subset_union_left)
        · exact hpd.1.symm.mono (hBodyB_loc k₁ a hp1) ((hBodyA_par k₂ b hp2).trans subset_union_left)
        · exact hpd.2.symm.mono (hBodyB_loc k₁ a hp1) ((hBodyB_par k₂ b hp2).trans subset_union_left)
    · by_cases hkj : (⟨k₁, j₁.cast (R.hG_eq k₁)⟩ : Σ k, Fin (S1.C k).g) = ⟨k₂, j₂.cast (R.hG_eq k₂)⟩
      · have hk : k₁ = k₂ := congrArg Sigma.fst hkj; subst hk
        have hj : j₁ = j₂ := Fin.ext (congrArg Fin.val (eq_of_heq (Sigma.mk.inj hkj).2))
        rcases i₁ with a | a <;> rcases i₂ with b | b
        · dsimp only [j₁, j₂] at hj; subst hj; exact False.elim (hne rfl)
        · dsimp only [j₁, j₂] at hj; subst hj; exact (hLocExtra k₁ a hp1).1.mono subset_union_left subset_union_left
        · dsimp only [j₁, j₂] at hj; subst hj; exact (hLocExtra k₁ a hp1).1.symm.mono subset_union_left subset_union_left
        · dsimp only [j₁, j₂] at hj; subst hj; exact False.elim (hne rfl)
      · have hloc := S1.localFill_pw k₁ (j₁.cast (R.hG_eq k₁)) k₂ (j₂.cast (R.hG_eq k₂)) hkj
        cases hk1 : S1.kind k₁ (j₁.cast (R.hG_eq k₁)) with
        | parallelTorus => exact False.elim (hp1 (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk1]))
        | localFill =>
          cases hk2 : S1.kind k₂ (j₂.cast (R.hG_eq k₂)) with
          | parallelTorus => exact False.elim (hp2 (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk2]))
          | localFill =>
            simp only [hk1, hk2] at hloc
            rcases i₁ with a | a <;> rcases i₂ with b | b
            · exact hloc.mono (hBodyA_loc k₁ a hp1) (hBodyA_loc k₂ b hp2)
            · exact hloc.mono (hBodyA_loc k₁ a hp1) (hBodyB_loc k₂ b hp2)
            · exact hloc.mono (hBodyB_loc k₁ a hp1) (hBodyA_loc k₂ b hp2)
            · exact hloc.mono (hBodyB_loc k₁ a hp1) (hBodyB_loc k₂ b hp2)
  refine ⟨{
    GA := GA, GB := GB, seamA := hSeamA, seamB := hSeamB, branchBodiesDisjoint_global := hBodyPw
    branchBodyDisjointForeignStage1 := fun k l hkl i => ?_
    openCapsAvoidAllBodies := fun k l i => ?_
    finiteAA := hfAA, finiteAB := hfAB, finiteBA := hfBA, finiteBB := hfBB
    branchOwnCollar := fun k i => ?_
    branchForeignCollar := fun k l hkl i => ?_
    branchSmall := fun k i => ?_ }, hBodyA, hBodyB, hOpenA, hOpenB, hChildren⟩
  · let j := Sum.elim id id i
    by_cases hpar : S1.isParTorus k (j.cast (R.hG_eq k))
    · rcases i with a | a
      · exact (R.parBody_disj_foreign_stage1 k l hkl a hpar).1.mono_left (hBodyA_par k a hpar)
      · exact (R.parBody_disj_foreign_stage1 k l hkl a hpar).2.mono_left (hBodyB_par k a hpar)
    · have hlf := S1.localFill_disj_foreign_stage1 k l hkl (j.cast (R.hG_eq k))
      cases hk : S1.kind k (j.cast (R.hG_eq k)) with
      | parallelTorus => exact False.elim (hpar (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
      | localFill =>
        simp only [hk] at hlf; rw [(hStage1_props l).1]
        rcases i with a | a
        · exact hlf.mono_left (hBodyA_loc k a hpar)
        · exact hlf.mono_left (hBodyB_loc k a hpar)
  · let j₁ := Sum.elim id id i
    by_cases hp1 : S1.isParTorus k (j₁.cast (R.hG_eq k))
    · have hS1 : Disjoint (Sum.elim (fun j => (GA k j).openCapsCarrier) (fun j => (GB k j).openCapsCarrier) i)
          (S1.T l).stage.toThickened.thickening := by
        rcases i with a | a
        · exact (R.parOpenCaps_disj_stage1 k l a hp1).1.mono_left (hOpenA_par k a hp1)
        · exact (R.parOpenCaps_disj_stage1 k l a hp1).2.mono_left (hOpenB_par k a hp1)
      have hOther : ∀ (i₂ : Fin (S1.T l).stage.toThickened.genus ⊕ Fin (S1.T l).stage.toThickened.genus),
          Disjoint (Sum.elim (fun j => (GA k j).openCapsCarrier) (fun j => (GB k j).openCapsCarrier) i)
            (Sum.elim (fun j => (GA l j).bodyCarrier) (fun j => (GB l j).bodyCarrier) i₂) := by
        intro i₂; let j₂ := Sum.elim id id i₂
        by_cases hp2 : S1.isParTorus l (j₂.cast (R.hG_eq l))
        · by_cases heq : (⟨k, ⟨i, hp1⟩⟩ : SwarmV5.SwarmOblig2BParBranchIdx S1 R.hG_eq) = ⟨l, ⟨i₂, hp2⟩⟩
          · have hk : k = l := congrArg Sigma.fst heq; subst hk
            have hi : i = i₂ := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj heq).2); subst hi
            rcases i with a | a
            · exact hOpenAvoidSelf (GA k a)
            · exact hOpenAvoidSelf (GB k a)
          · have hdisj := R.parOpenCaps_disj_otherParBodies ⟨k, ⟨i, hp1⟩⟩ ⟨l, ⟨i₂, hp2⟩⟩ heq
            rcases i with a | a <;> rcases i₂ with b | b
            · exact hdisj.mono (hOpenA_par k a hp1) (hBodyA_par l b hp2)
            · exact hdisj.mono (hOpenA_par k a hp1) (hBodyB_par l b hp2)
            · exact hdisj.mono (hOpenB_par k a hp1) (hBodyA_par l b hp2)
            · exact hdisj.mono (hOpenB_par k a hp1) (hBodyB_par l b hp2)
        · have hpd := R.par_disj_localFill k j₁ hp1 l (j₂.cast (R.hG_eq l))
          cases hk2 : S1.kind l (j₂.cast (R.hG_eq l)) with
          | parallelTorus => exact False.elim (hp2 (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk2]))
          | localFill =>
            simp only [hk2] at hpd
            rcases i with a | a <;> rcases i₂ with b | b
            · exact hpd.1.mono ((hOpenA_par k a hp1).trans subset_union_right) (hBodyA_loc l b hp2)
            · exact hpd.1.mono ((hOpenA_par k a hp1).trans subset_union_right) (hBodyB_loc l b hp2)
            · exact hpd.2.mono ((hOpenB_par k a hp1).trans subset_union_right) (hBodyA_loc l b hp2)
            · exact hpd.2.mono ((hOpenB_par k a hp1).trans subset_union_right) (hBodyB_loc l b hp2)
      exact Disjoint.union_right (Disjoint.union_right hS1
        (disjoint_iUnion_right.mpr fun j => hOther (.inl j)))
        (disjoint_iUnion_right.mpr fun j => hOther (.inr j))
    · have hS1 : Disjoint (Sum.elim (fun j => (GA k j).openCapsCarrier) (fun j => (GB k j).openCapsCarrier) i)
          (S1.T l).stage.toThickened.thickening := by
        by_cases hkl : k = l
        · subst hkl; rcases i with a | a; exact (hLocExtra k a hp1).2.1; exact (hLocExtra k a hp1).2.2
        · have hlf := S1.localFill_disj_foreign_stage1 k l hkl (j₁.cast (R.hG_eq k))
          cases hk1 : S1.kind k (j₁.cast (R.hG_eq k)) with
          | parallelTorus => exact False.elim (hp1 (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk1]))
          | localFill =>
            simp only [hk1] at hlf; rw [(hStage1_props l).1]
            rcases i with a | a
            · exact hlf.mono_left (hOpenA_loc k a hp1)
            · exact hlf.mono_left (hOpenB_loc k a hp1)
      have hLoc_other : ∀ (i₂ : Fin (S1.T l).stage.toThickened.genus ⊕ Fin (S1.T l).stage.toThickened.genus),
          Disjoint (Sum.elim (fun j => (GA k j).openCapsCarrier) (fun j => (GB k j).openCapsCarrier) i)
            (Sum.elim (fun j => (GA l j).bodyCarrier) (fun j => (GB l j).bodyCarrier) i₂) := by
        intro i₂; let j₂ := Sum.elim id id i₂
        by_cases hp2 : S1.isParTorus l (j₂.cast (R.hG_eq l))
        · have hpd := R.par_disj_localFill l j₂ hp2 k (j₁.cast (R.hG_eq k))
          cases hk1 : S1.kind k (j₁.cast (R.hG_eq k)) with
          | parallelTorus => exact False.elim (hp1 (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk1]))
          | localFill =>
            simp only [hk1] at hpd
            rcases i with a | a <;> rcases i₂ with b | b
            · exact hpd.1.symm.mono (hOpenA_loc k a hp1) ((hBodyA_par l b hp2).trans subset_union_left)
            · exact hpd.2.symm.mono (hOpenA_loc k a hp1) ((hBodyB_par l b hp2).trans subset_union_left)
            · exact hpd.1.symm.mono (hOpenB_loc k a hp1) ((hBodyA_par l b hp2).trans subset_union_left)
            · exact hpd.2.symm.mono (hOpenB_loc k a hp1) ((hBodyB_par l b hp2).trans subset_union_left)
        · by_cases hkj : (⟨k, j₁.cast (R.hG_eq k)⟩ : Σ m, Fin (S1.C m).g) = ⟨l, j₂.cast (R.hG_eq l)⟩
          · have hk : k = l := congrArg Sigma.fst hkj; subst hk
            have hj : j₁ = j₂ := Fin.ext (congrArg Fin.val (eq_of_heq (Sigma.mk.inj hkj).2))
            rcases i with a | a <;> rcases i₂ with b | b
            · dsimp only [j₁, j₂] at hj; subst hj; exact hOpenAvoidSelf (GA k a)
            · dsimp only [j₁, j₂] at hj; subst hj; exact (hLocExtra k a hp1).1.mono (SwarmV5.swarmGuide_height1_openCaps_subset_carrier _) subset_union_left
            · dsimp only [j₁, j₂] at hj; subst hj; exact (hLocExtra k a hp1).1.symm.mono (SwarmV5.swarmGuide_height1_openCaps_subset_carrier _) subset_union_left
            · dsimp only [j₁, j₂] at hj; subst hj; exact hOpenAvoidSelf (GB k a)
          · have hloc := S1.localFill_pw k (j₁.cast (R.hG_eq k)) l (j₂.cast (R.hG_eq l)) hkj
            cases hk1 : S1.kind k (j₁.cast (R.hG_eq k)) with
            | parallelTorus => exact False.elim (hp1 (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk1]))
            | localFill =>
              cases hk2 : S1.kind l (j₂.cast (R.hG_eq l)) with
              | parallelTorus => exact False.elim (hp2 (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk2]))
              | localFill =>
                simp only [hk1, hk2] at hloc
                rcases i with a | a <;> rcases i₂ with b | b
                · exact hloc.mono (hOpenA_loc k a hp1) (hBodyA_loc l b hp2)
                · exact hloc.mono (hOpenA_loc k a hp1) (hBodyB_loc l b hp2)
                · exact hloc.mono (hOpenB_loc k a hp1) (hBodyA_loc l b hp2)
                · exact hloc.mono (hOpenB_loc k a hp1) (hBodyB_loc l b hp2)
      exact Disjoint.union_right (Disjoint.union_right hS1
        (disjoint_iUnion_right.mpr fun j => hLoc_other (.inl j)))
        (disjoint_iUnion_right.mpr fun j => hLoc_other (.inr j))
  · let j := Sum.elim id id i
    by_cases hpar : S1.isParTorus k (j.cast (R.hG_eq k))
    · rcases i with a | a
      · exact (R.parOwnCollar k a hpar).1.mono_left (union_subset_union (hBodyA_par k a hpar) (hOpenA_par k a hpar))
      · exact (R.parOwnCollar k a hpar).2.mono_left (union_subset_union (hBodyB_par k a hpar) (hOpenB_par k a hpar))
    · cases hk : S1.kind k (j.cast (R.hG_eq k)) with
      | parallelTorus => exact False.elim (hpar (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
      | localFill _ _ _ _ _ hown _ _ =>
        rcases i with a | a
        · exact hown.mono_left (union_subset (hBodyA_loc k a hpar) (hOpenA_loc k a hpar))
        · exact hown.mono_left (union_subset (hBodyB_loc k a hpar) (hOpenB_loc k a hpar))
  · let j := Sum.elim id id i
    by_cases hpar : S1.isParTorus k (j.cast (R.hG_eq k))
    · rcases i with a | a
      · exact (R.parForeignCollar k l hkl a hpar).1.mono_left (union_subset_union (hBodyA_par k a hpar) (hOpenA_par k a hpar))
      · exact (R.parForeignCollar k l hkl a hpar).2.mono_left (union_subset_union (hBodyB_par k a hpar) (hOpenB_par k a hpar))
    · cases hk : S1.kind k (j.cast (R.hG_eq k)) with
      | parallelTorus => exact False.elim (hpar (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
      | localFill _ _ _ _ _ _ hfor _ =>
        rcases i with a | a
        · exact (hfor l hkl.symm).mono_left (union_subset (hBodyA_loc k a hpar) (hOpenA_loc k a hpar))
        · exact (hfor l hkl.symm).mono_left (union_subset (hBodyB_loc k a hpar) (hOpenB_loc k a hpar))
  · let j := Sum.elim id id i
    by_cases hpar : S1.isParTorus k (j.cast (R.hG_eq k))
    · rcases i with a | a
      · exact (R.parSmall k a hpar).1.mono (union_subset_union (hBodyA_par k a hpar) (hOpenA_par k a hpar))
      · exact (R.parSmall k a hpar).2.mono (union_subset_union (hBodyB_par k a hpar) (hOpenB_par k a hpar))
    · cases hk : S1.kind k (j.cast (R.hG_eq k)) with
      | parallelTorus => exact False.elim (hpar (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
      | localFill _ _ _ _ _ _ _ hsm =>
        rcases i with a | a
        · exact (hasControlDiameter_mono_radius hLoopLe hsm).mono (union_subset (hBodyA_loc k a hpar) (hOpenA_loc k a hpar))
        · exact (hasControlDiameter_mono_radius hLoopLe hsm).mono (union_subset (hBodyB_loc k a hpar) (hOpenB_loc k a hpar))

end ChildPreservingAssembler05E

#print axioms extra05E_exists_distinct_offset_inner_thresh
#print axioms extra05E_exists_self_offset_inner_thresh
#print axioms extra05E_parSubCap_transfer_distinct
#print axioms extra05E_parSubCap_transfer_self
#print axioms extra05E_parSubCap_simultaneous_transfer
#print axioms extra05E_capPairInZ_of_disjoint
#print axioms extra05E_filledPairing_of_eq_framing_extMap
#print axioms extra05E_closed_Zfill_of_pairings
#print axioms extra05E_pushedCapBranchData_build_with_children
#print axioms extra05E_stage2_of_pushedDown_branches_with_children

end Poincare4DModern.Core
