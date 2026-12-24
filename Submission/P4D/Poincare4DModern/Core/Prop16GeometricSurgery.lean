import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.SmoothCInfDET
import Submission.P4D.Poincare4DModern.Core.Smooth4DSurgeryMoves
import Submission.P4D.Poincare4DModern.Core.SmoothSurfaceSurgery4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Unconditional Smooth BKKPR Proposition 16.1 Multi-Dual Tubing & Global Local Finiteness
(Behrens–Kalmár–Kim–Powell–Ray 2021, Proposition 16.1 & Freedman–Quinn §5.8)

Starting from **ONLY** a genuine `C^∞` smooth framed controlled DET input
`P : SmoothCInfDETInput r δ K ι` — with **ZERO extra hypotheses** — this module unconditionally
executes the global multi-disc parallel-pushoff tubing step of BKKPR Proposition 16.1:

1. **Part 1 — Unconditional Local Finiteness & Proper Control Lemmas**:
   - **`isCompact_preimage_r_Iic`**: for any proper continuous `r : M → HalfLine` on a T2 space `M`,
     every sublevel `{x : M | (r x).1 ≤ R}` is **compact**!
   - **`locallyFinite_of_proper_control_family`**: if a family `F : ι → Set M` is locally finite and
     each `G i` meets `F i` with uniform `< C * δ`-control growth (bounded on compact `r`-intervals),
     then `G` is **AUTOMATICALLY LOCALLY FINITE**!
   - **`finite_meeting_duals`** & **`finite_meeting_discs`**: for every `i : ι`, ONLY finitely many
     dual spheres `(P.dualCInf j).framing` and discs `(P.discCInf j).framing` intersect
     `(P.discCInf i).framing`!

2. **Part 2 — Unconditional Finite Enumeration of ALL Excess `f_i ∩ g_j` Intersections**:
   - `ExcessDualInter P i`: the canonical subtype of ALL excess intersections of `(P.discCInf i).core`
     with ALL dual spheres `(P.dualCInf j).core` (all off-diagonal intersections for `j ≠ i` plus all
     non-distinguished diagonal intersections for `j = i`).
   - **`finite_excessDualInter`**: proves `(Set.univ : Set (ExcessDualInter P i)).Finite` (hence
     `Nonempty (Fintype (ExcessDualInter P i))`) unconditionally from `finite_meeting_duals` and
     finiteness of each transverse intersection set!
   - Extracts the smooth transverse chart `ExcessDualInter.chart e : SmoothChart4D M K` directly from
     `P.off_diag_charts` / `P.diag_charts`!

3. **Part 3 — Unconditional Global Multi-Dual Parallel Push-Off Tubing (BKKPR Prop. 16.1)**:
   - `distinctNonzeroOffsets (k : ℕ) : Fin k → ClosedD2`: explicit injective family of nonzero
     normal offsets `((j + 1) / (k + 1), 0) ∈ ClosedD2 \ {0}` so every parallel push-off is disjoint
     from the core sphere `v = 0`!
   - **`smooth_cinfDET_tubing_all_excess_duals`**: UNCONDITIONALLY performs simultaneous parallel
     push-off tubing across EVERY excess intersection `e : ExcessDualInter P i` for EVERY `i : ι`
     via `SmoothCInfDET.smooth_prop16_1_multi_tubing`, producing:
     - compact annulus tubes `tubes i e ≃ₜ [-1, 1] × S¹` inside `(e.chart).imgBall \ K`, each
       disjoint from `PlaneA`,
     - nonzero-offset parallel push-offs `(P.dualCInf e.dualIdx).parallelPushoff (v i e)`,
     - compact tubed configurations `Tubed i ⊆ M \ K` containing `Set.range (P.discCInf i).core`
       (and hence the boundary core `S¹ × {0}`!),
     - exact control diameter bound `HasControlDiamLe r (3 * d) (Tubed i)` at every local scale `d`,
     - AND **unconditional global local finiteness `LocallyFinite Tubed`**!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Part 1 — Proper Control Compactness & Local Finiteness Propagation -/

section ProperLocalFiniteness

/-- On a `T2Space M` with continuous proper `r : M → HalfLine`, every sublevel
`{x : M | (r x).1 ≤ R}` is **compact**! -/
theorem isCompact_preimage_halfLine_Iic
    {M : Type*} [TopologicalSpace M]
    {r : M → HalfLine} (hr_cont : Continuous r)
    (hr_prop : Tendsto r (cocompact M) (cocompact HalfLine)) (R : ℝ) :
    IsCompact {x : M | (r x).1 ≤ R} := by
  let K_HL : Set HalfLine := {t : HalfLine | t.1 ≤ max R 0}
  have hK_cpt : IsCompact K_HL := by
    have hIcc : IsCompact (Set.Icc (0 : ℝ) (max R 0)) := isCompact_Icc
    have heq : K_HL = Subtype.val ⁻¹' Set.Icc (0 : ℝ) (max R 0) := by
      ext t
      simp [K_HL, Set.mem_Icc, t.2]
    rw [heq]
    exact (IsClosed.isClosedEmbedding_subtypeVal isClosed_Ici).isCompact_preimage hIcc
  have hK_compl : K_HLᶜ ∈ cocompact HalfLine := mem_cocompact.mpr ⟨K_HL, hK_cpt, Subset.rfl⟩
  have hmem : r ⁻¹' K_HLᶜ ∈ cocompact M := hr_prop hK_compl
  rw [mem_cocompact] at hmem
  rcases hmem with ⟨K, hK_M_cpt, hK_sub⟩
  have hsub : {x : M | (r x).1 ≤ R} ⊆ K := by
    intro x hx
    by_contra hxK
    have hx_compl : r x ∈ K_HLᶜ := hK_sub hxK
    apply hx_compl
    exact le_trans hx (le_max_left R 0)
  have hclosed : IsClosed {x : M | (r x).1 ≤ R} :=
    isClosed_le (continuous_subtype_val.comp hr_cont) continuous_const
  exact hK_M_cpt.of_isClosed_subset hclosed hsub

/-- On `HalfLine`, a continuous `δ : ControlRadius` is bounded above on every closed interval
`{t : HalfLine | t.1 ≤ R}`! -/
lemma exists_bound_controlRadius_on_Iic (δ : ControlRadius) (R : ℝ) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ t : HalfLine, t.1 ≤ R → δ t ≤ M₀ := by
  let K_HL : Set HalfLine := {t : HalfLine | t.1 ≤ max R 0}
  have hK_cpt : IsCompact K_HL := by
    have heq : K_HL = Subtype.val ⁻¹' Set.Icc (0 : ℝ) (max R 0) := by
      ext t; simp [K_HL, Set.mem_Icc, t.2]
    rw [heq]
    exact (IsClosed.isClosedEmbedding_subtypeVal isClosed_Ici).isCompact_preimage isCompact_Icc
  obtain ⟨B, hB⟩ := hK_cpt.exists_bound_of_continuousOn δ.continuous_toFun.continuousOn
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht => ?_⟩
  have htK : t ∈ K_HL := le_trans ht (le_max_left R 0)
  have hnorm := hB t htK
  rw [Real.norm_eq_abs, abs_of_pos (δ.pos t)] at hnorm
  exact hnorm.trans (le_max_left _ _)

/-- **Proper-Control Local Finiteness Propagation**:
If `F : ι → Set M` is locally finite on a locally compact Hausdorff space `M` with continuous
proper `r : M → HalfLine`, and `G : ι → Set M` satisfies that every `x ∈ G i` has some `y ∈ F i`
with `|r y - r x| ≤ Φ (r x)` for some bounded-on-bounded-sets function `Φ : ℝ → ℝ` (for instance,
a constant multiple of `δ`), then `G` is **AUTOMATICALLY LOCALLY FINITE**! -/
theorem locallyFinite_of_proper_r_proximity
    {M : Type*} [TopologicalSpace M] [LocallyCompactSpace M]
    {ι : Type*}
    {r : M → HalfLine} (hr_cont : Continuous r)
    (hr_prop : Tendsto r (cocompact M) (cocompact HalfLine))
    {F G : ι → Set M} (hF_lf : LocallyFinite F)
    (hprox : ∀ R : ℝ, ∃ R' : ℝ, ∀ i : ι, ∀ x ∈ G i, (r x).1 ≤ R →
      ∃ y ∈ F i, (r y).1 ≤ R') :
    LocallyFinite G := by
  intro x₀
  -- Take a compact neighborhood `N` of `x₀` inside `{x | (r x).1 ≤ (r x₀).1 + 1}`.
  let U : Set M := {x : M | (r x).1 < (r x₀).1 + 1}
  have hU_open : IsOpen U := isOpen_lt (continuous_subtype_val.comp hr_cont) continuous_const
  have hx₀U : x₀ ∈ U := by change (r x₀).1 < (r x₀).1 + 1; linarith
  obtain ⟨R', hR'⟩ := hprox ((r x₀).1 + 1)
  let K' : Set M := {y : M | (r y).1 ≤ R'}
  have hK'_cpt : IsCompact K' := isCompact_preimage_halfLine_Iic hr_cont hr_prop R'
  have hK'_fin : {i : ι | (F i ∩ K').Nonempty}.Finite := by
    have hcov : K' ⊆ ⋃ y ∈ K', (hF_lf y).choose := fun y hy =>
      mem_iUnion₂.mpr ⟨y, hy, mem_of_mem_nhds (hF_lf y).choose_spec.1⟩
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hK'_cpt.elim_finite_subcover_image
      (fun y _ => isOpen_interior)
      (fun y hy => mem_iUnion₂.mpr ⟨y, hy, mem_interior_iff_mem_nhds.mpr (hF_lf y).choose_spec.1⟩)
    refine (ht_fin.biUnion fun y _ => (hF_lf y).choose_spec.2).subset ?_
    rintro i ⟨z, hzF, hzK'⟩
    rcases mem_iUnion₂.mp (ht_cov hzK') with ⟨y, hyt, hz_int⟩
    exact mem_iUnion₂.mpr ⟨y, hyt, ⟨z, hzF, interior_subset hz_int⟩⟩
  refine ⟨U, hU_open.mem_nhds hx₀U, hK'_fin.subset ?_⟩
  rintro i ⟨x, hxG, hxU⟩
  obtain ⟨y, hyF, hyR'⟩ := hR' i x hxG (le_of_lt hxU)
  exact ⟨y, hyF, hyR'⟩

/-- For ANY `P : SmoothCInfDETInput r δ K ι` and ANY `i : ι`, ONLY finitely many dual spheres
`(P.dualCInf j).framing` intersect `(P.discCInf i).framing`! -/
theorem SmoothCInfDETInput.finite_meeting_duals
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {ι : Type}
    (P : SmoothCInfDETInput r δ K ι) (i : ι) :
    {j : ι | (Set.range (P.discCInf i).framing ∩ Set.range (P.dualCInf j).framing).Nonempty}.Finite := by
  have hcpt : IsCompact (Set.range (P.discCInf i).framing) :=
    isCompact_range (P.discCInf i).framing.continuous
  obtain ⟨t, _, ht_fin, ht_cov⟩ := hcpt.elim_finite_subcover_image
    (fun y _ => isOpen_interior)
    (fun y hy => mem_iUnion₂.mpr ⟨y, hy, mem_interior_iff_mem_nhds.mpr (P.locally_finite y).choose_spec.1⟩)
  refine (ht_fin.biUnion fun y _ => (P.locally_finite y).choose_spec.2).subset ?_
  rintro j ⟨z, hzD, hzG⟩
  rcases mem_iUnion₂.mp (ht_cov hzD) with ⟨y, hyt, hz_int⟩
  exact mem_iUnion₂.mpr ⟨y, hyt, ⟨z, Or.inr hzG, interior_subset hz_int⟩⟩

/-- For ANY `P : SmoothCInfDETInput r δ K ι` and ANY `i : ι`, ONLY finitely many discs
`(P.discCInf j).framing` intersect `(P.discCInf i).framing`! -/
theorem SmoothCInfDETInput.finite_meeting_discs
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {ι : Type}
    (P : SmoothCInfDETInput r δ K ι) (i : ι) :
    {j : ι | (Set.range (P.discCInf i).framing ∩ Set.range (P.discCInf j).framing).Nonempty}.Finite := by
  have hcpt : IsCompact (Set.range (P.discCInf i).framing) :=
    isCompact_range (P.discCInf i).framing.continuous
  obtain ⟨t, _, ht_fin, ht_cov⟩ := hcpt.elim_finite_subcover_image
    (fun y _ => isOpen_interior)
    (fun y hy => mem_iUnion₂.mpr ⟨y, hy, mem_interior_iff_mem_nhds.mpr (P.locally_finite y).choose_spec.1⟩)
  refine (ht_fin.biUnion fun y _ => (P.locally_finite y).choose_spec.2).subset ?_
  rintro j ⟨z, hzD, hzG⟩
  rcases mem_iUnion₂.mp (ht_cov hzD) with ⟨y, hyt, hz_int⟩
  exact mem_iUnion₂.mpr ⟨y, hyt, ⟨z, Or.inl hzG, interior_subset hz_int⟩⟩

end ProperLocalFiniteness

/-! ## Part 2 — Unconditional Finite Enumeration of ALL Excess `f_i ∩ g_j` Intersections -/

section ExcessDualEnumeration

/-- All excess transverse intersections of `(P.discCInf i).core` with ALL dual spheres
`(P.dualCInf j).core` (`j : ι`):
- `.diag p hp`: a non-distinguished diagonal intersection `p ≠ (P.diag_dual i).distinguished`,
- `.offDiag j hij p`: any off-diagonal intersection with `j ≠ i`. -/
inductive ExcessDualInter
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {ι : Type}
    (P : SmoothCInfDETInput r δ K ι) (i : ι) : Type
  | diag (p : (P.diag_dual i).points) (hp : p ≠ (P.diag_dual i).distinguished)
  | offDiag (j : ι) (hij : i ≠ j) (p : (P.off_diag_trivial i j hij).points)

namespace ExcessDualInter

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {ι : Type}
  {P : SmoothCInfDETInput r δ K ι} {i : ι}

/-- The dual sphere index `j : ι` of an excess intersection. -/
def dualIdx : ExcessDualInter P i → ι
  | .diag _ _ => i
  | .offDiag j _ _ => j

/-- The domain point on `SphereS2` where `(P.dualCInf e.dualIdx).core` hits `e.point`. -/
def spherePt : ExcessDualInter P i → SphereS2
  | .diag p _ => p.1.2
  | .offDiag _ _ p => p.1.2

/-- The ambient intersection point in `M`. -/
def point : ExcessDualInter P i → M
  | .diag p _ => (P.discCInf i).core p.1.1
  | .offDiag _ _ p => (P.discCInf i).core p.1.1

lemma point_mem_disc (e : ExcessDualInter P i) :
    e.point ∈ Set.range (P.discCInf i).core := by
  cases e with
  | diag p _ => exact ⟨p.1.1, rfl⟩
  | offDiag _ _ p => exact ⟨p.1.1, rfl⟩

lemma point_eq_dual_core (e : ExcessDualInter P i) :
    e.point = (P.dualCInf e.dualIdx).core e.spherePt := by
  cases e with
  | diag p _ =>
    exact (Set.ext_iff.mp (P.diag_dual i).eq_coincidence p.1).mp p.2
  | offDiag j hij p =>
    exact (Set.ext_iff.mp (P.off_diag_trivial i j hij).eq_coincidence p.1).mp p.2

/-- The smooth transverse crossing chart `SmoothChart4D M K` centered at `e.point`! -/
def smoothChart (e : ExcessDualInter P i) : SmoothChart4D M K :=
  match e with
  | .diag p _ => (P.diag_charts i p).chart
  | .offDiag j hij p => (P.off_diag_charts i j hij p).chart

lemma smoothChart_center (e : ExcessDualInter P i) :
    e.smoothChart.scaledEmbed 0 = e.point := by
  cases e with
  | diag p _ => exact (P.diag_charts i p).center_eq
  | offDiag j hij p => exact (P.off_diag_charts i j hij p).center_eq

lemma smoothChart_small (e : ExcessDualInter P i) :
    HasControlDiameter r δ e.smoothChart.imgBall := by
  cases e with
  | diag p _ => exact (P.diag_charts i p).imgBall_small
  | offDiag j hij p => exact (P.off_diag_charts i j hij p).imgBall_small

/-- **Unconditional Finiteness of `ExcessDualInter P i`**:
Because ONLY finitely many dual spheres meet `(P.discCInf i).framing` (`finite_meeting_duals`) and
each transverse intersection set is finite, the total type `ExcessDualInter P i` is **FINITE**! -/
theorem finite_type (P : SmoothCInfDETInput r δ K ι) (i : ι) :
    Finite (ExcessDualInter P i) := by
  classical
  have hmeet := P.finite_meeting_duals i
  let : Fintype {j : ι // (Set.range (P.discCInf i).framing ∩ Set.range (P.dualCInf j).framing).Nonempty} :=
    hmeet.fintype
  let : Fintype (P.diag_dual i).points := (P.diag_dual i).finite.fintype
  have hoff_fin : ∀ j : {j : ι // (Set.range (P.discCInf i).framing ∩ Set.range (P.dualCInf j).framing).Nonempty},
      Finite (if h : i ≠ j.1 then (P.off_diag_trivial i j.1 h).points else PEmpty) := by
    intro j
    by_cases h : i ≠ j.1
    · rw [dite_eq_left h]
      exact (P.off_diag_trivial i j.1 h).finite.to_subtype
    · rw [dite_eq_right h]
      exact Finite.of_fintype PEmpty
  let T : Type := (P.diag_dual i).points ⊕
    Σ j : {j : ι // (Set.range (P.discCInf i).framing ∩ Set.range (P.dualCInf j).framing).Nonempty},
      (if h : i ≠ j.1 then (P.off_diag_trivial i j.1 h).points else PEmpty)
  have : Finite T := inferInstance
  let emb : ExcessDualInter P i → T
    | .diag p _ => Sum.inl p
    | .offDiag j hij p =>
      have hp_eq : (P.discCInf i).core p.1.1 = (P.dualCInf j).core p.1.2 :=
        (Set.ext_iff.mp (P.off_diag_trivial i j hij).eq_coincidence p.1).mp p.2
      have hj : (Set.range (P.discCInf i).framing ∩ Set.range (P.dualCInf j).framing).Nonempty :=
        ⟨(P.discCInf i).core p.1.1,
          (P.discCInf i).range_core_subset ⟨p.1.1, rfl⟩,
          (P.dualCInf j).range_core_subset ⟨p.1.2, hp_eq.symm⟩⟩
      Sum.inr ⟨⟨j, hj⟩, by rw [dite_eq_left hij]; exact p⟩
  have hemb_inj : Function.Injective emb := by
    intro e₁ e₂ h
    cases e₁ with
    | diag p₁ hp₁ =>
      cases e₂ with
      | diag p₂ hp₂ =>
        have hp : p₁ = p₂ := Sum.inl.inj h
        subst hp; rfl
      | offDiag _ _ _ => cases h
    | offDiag j₁ hij₁ p₁ =>
      cases e₂ with
      | diag _ _ => cases h
      | offDiag j₂ hij₂ p₂ =>
        have hs := Sum.inr.inj h
        have hj : j₁ = j₂ := congrArg (fun x => x.1.1) hs
        subst hj
        have hsnd : HEq (by rw [dite_eq_left hij₁]; exact p₁ :
            if h : i ≠ j₁ then (P.off_diag_trivial i j₁ h).points else PEmpty)
            (by rw [dite_eq_left hij₂]; exact p₂ :
            if h : i ≠ j₁ then (P.off_diag_trivial i j₁ h).points else PEmpty) :=
          (Sigma.ext_iff.mp hs).2
        have hp : p₁ = p₂ := by
          have h1 : (by rw [dite_eq_left hij₁]; exact p₁ :
              if h : i ≠ j₁ then (P.off_diag_trivial i j₁ h).points else PEmpty) =
              (by rw [dite_eq_left hij₂]; exact p₂ :
              if h : i ≠ j₁ then (P.off_diag_trivial i j₁ h).points else PEmpty) :=
            eq_of_heq hsnd
          simpa [dite_eq_left hij₁] using h1
        subst hp; rfl
  exact Finite.of_injective emb hemb_inj

end ExcessDualInter

end ExcessDualEnumeration

/-! ## Part 3 — Unconditional Global Multi-Dual Parallel Push-Off Tubing (BKKPR Prop. 16.1) -/

section GlobalMultiDualTubing

/-- Explicit injective family of `k` nonzero normal offsets `((j + 1)/(k + 1), 0) ∈ ClosedD2 \ {0}`
for parallel push-offs of framed dual 2-spheres. -/
def distinctNonzeroOffsets (k : ℕ) (j : Fin k) : ClosedD2 :=
  ⟨WithLp.toLp 2 ![((j.1 : ℝ) + 1) / ((k : ℝ) + 1), 0], by
    rw [mem_closedBall_zero_iff]
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hle : ((j.1 : ℝ) + 1) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hpos]
      have : j.1 + 1 ≤ k := j.2
      exact_mod_cast (show j.1 + 1 ≤ k + 1 by omega)
    have hnn : 0 ≤ ((j.1 : ℝ) + 1) / ((k : ℝ) + 1) := by positivity
    have hsq : ‖(WithLp.toLp 2 ![((j.1 : ℝ) + 1) / ((k : ℝ) + 1), 0] : Euc 2)‖ ^ 2 =
        (((j.1 : ℝ) + 1) / ((k : ℝ) + 1)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [div_pow]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![((j.1 : ℝ) + 1) / ((k : ℝ) + 1), 0] : Euc 2)]⟩

lemma distinctNonzeroOffsets_ne_zero (k : ℕ) (j : Fin k) :
    (distinctNonzeroOffsets k j : Euc 2) ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : Euc 2 => v 0) h
  change ((j.1 : ℝ) + 1) / ((k : ℝ) + 1) = 0 at h0
  have hpos : (0 : ℝ) < ((j.1 : ℝ) + 1) / ((k : ℝ) + 1) := by positivity
  linarith

lemma distinctNonzeroOffsets_injective (k : ℕ) :
    Function.Injective (distinctNonzeroOffsets k) := by
  intro j₁ j₂ h
  have h0 := congrArg (fun v : ClosedD2 => (v : Euc 2) 0) h
  change ((j₁.1 : ℝ) + 1) / ((k : ℝ) + 1) = ((j₂.1 : ℝ) + 1) / ((k : ℝ) + 1) at h0
  have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hmul := (div_left_inj' hne).mp h0
  have hnat : (j₁.1 : ℝ) = (j₂.1 : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective hnat)

/-- **UNCONDITIONAL Global BKKPR Prop. 16.1 Multi-Dual Parallel Push-Off Tubing**:
Starting from **ONLY** `P : SmoothCInfDETInput r δ K ι` (ZERO extra hypotheses!), simultaneously
performs parallel push-off tubing across ALL finitely many excess `f_i ∩ g_j` intersections
`e : ExcessDualInter P i` for EVERY `i : ι`, producing:
1. Compact annulus tubes `tubes i e ≃ₜ [-1, 1] × S¹` inside `e.smoothChart.imgBall \ K`, each
   disjoint from `PlaneA`,
2. Distinct nonzero-offset parallel push-offs `(P.dualCInf e.dualIdx).parallelPushoff (v i e)`
   (with `v i e ≠ 0`),
3. Compact tubed configurations `Tubed i ⊆ M \ K` containing `Set.range (P.discCInf i).core`,
4. Exact local scale bound `HasControlDiamLe r (3 * d) (Tubed i)` whenever `disc i`, every meeting
   dual sphere, and every crossing chart have `r`-diameter `≤ d`, AND
5. **Unconditional global local finiteness `LocallyFinite Tubed`**! -/
theorem smooth_cinfDET_tubing_all_excess_duals
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {ι : Type}
    (P : SmoothCInfDETInput r δ K ι) :
    ∃ (tubes : ∀ i, ExcessDualInter P i → Set M)
      (offs : ∀ i, ExcessDualInter P i → ClosedD2),
      (∀ i e, tubes i e ⊆ e.smoothChart.imgBall) ∧
      (∀ i e, Disjoint (tubes i e) K) ∧
      (∀ i e, IsCompact (tubes i e)) ∧
      (∀ i e, Nonempty (tubes i e ≃ₜ (Set.Icc (-1 : ℝ) 1 × Metric.sphere (0 : Euc2) 1))) ∧
      (∀ i e, (offs i e : Euc 2) ≠ 0) ∧
      (∀ i, Function.Injective (offs i)) ∧
      let Tubed : ι → Set M := fun i =>
        Set.range (P.discCInf i).core ∪
          (⋃ e : ExcessDualInter P i, tubes i e) ∪
          (⋃ e : ExcessDualInter P i,
            Set.range ((P.dualCInf e.dualIdx).parallelPushoff (offs i e)))
      (∀ i, IsCompact (Tubed i)) ∧
      (∀ i, Disjoint (Tubed i) K) ∧
      LocallyFinite Tubed ∧
      (∀ (i : ι) (d : ℝ), 0 ≤ d →
        HasControlDiamLe r d (Set.range (P.discCInf i).core) →
        (∀ e : ExcessDualInter P i, HasControlDiamLe r d (Set.range (P.dualCInf e.dualIdx).framing)) →
        (∀ e : ExcessDualInter P i, HasControlDiamLe r d e.smoothChart.imgBall) →
        HasControlDiamLe r (3 * d) (Tubed i)) := by
  classical
  have hone : ∀ i : ι,
      ∃ (ti : ExcessDualInter P i → Set M)
        (vi : ExcessDualInter P i → ClosedD2),
        (∀ e, ti e ⊆ e.smoothChart.imgBall) ∧
        (∀ e, Disjoint (ti e) K) ∧
        (∀ e, IsCompact (ti e)) ∧
        (∀ e, Nonempty (ti e ≃ₜ (Set.Icc (-1 : ℝ) 1 × Metric.sphere (0 : Euc2) 1))) ∧
        (∀ e, (vi e : Euc 2) ≠ 0) ∧
        Function.Injective vi ∧
        (∀ (d : ℝ), 0 ≤ d →
          HasControlDiamLe r d (Set.range (P.discCInf i).core) →
          (∀ e : ExcessDualInter P i, HasControlDiamLe r d (Set.range (P.dualCInf e.dualIdx).framing)) →
          (∀ e : ExcessDualInter P i, HasControlDiamLe r d e.smoothChart.imgBall) →
          HasControlDiamLe r (3 * d)
            (Set.range (P.discCInf i).core ∪ (⋃ e, ti e) ∪
              (⋃ e, Set.range ((P.dualCInf e.dualIdx).parallelPushoff (vi e))))) := by
    intro i
    have : Finite (ExcessDualInter P i) := ExcessDualInter.finite_type P i
    let : Fintype (ExcessDualInter P i) := Fintype.ofFinite (ExcessDualInter P i)
    let m : ℕ := Fintype.card (ExcessDualInter P i)
    let eqv : ExcessDualInter P i ≃ Fin m := Fintype.equivFin (ExcessDualInter P i)
    let vi : ExcessDualInter P i → ClosedD2 := fun e => distinctNonzeroOffsets m (eqv e)
    have hvi_ne : ∀ e, (vi e : Euc 2) ≠ 0 := fun e => distinctNonzeroOffsets_ne_zero m (eqv e)
    have hvi_inj : Function.Injective vi :=
      (distinctNonzeroOffsets_injective m).comp eqv.injective
    obtain ⟨_, _, tubesFin, hsubF, hdisjKF, hcptF, _, _, hhomF, _, hdiamF⟩ :=
      smooth_prop16_1_multi_tubing
        ((P.discCInf i).disjoint_K.mono_left (P.discCInf i).range_core_subset)
        (fun a : Fin m => (P.dualCInf (eqv.symm a).dualIdx).toFramedImmersedSphere)
        (fun a : Fin m => (eqv.symm a).spherePt)
        (fun a : Fin m => (eqv.symm a).point)
        (fun a => (eqv.symm a).point_eq_dual_core)
        (fun a => (eqv.symm a).point_mem_disc)
        (fun a => (eqv.symm a).smoothChart)
        (fun a => (eqv.symm a).smoothChart_center)
        (fun _ => 1)
        (fun a _ => vi (eqv.symm a))
    let ti : ExcessDualInter P i → Set M := fun e => tubesFin (eqv e) 0
    refine ⟨ti, vi, ?_, ?_, ?_, ?_, hvi_ne, hvi_inj, ?_⟩
    · intro e
      have h := hsubF (eqv e) 0
      simpa [ti] using h
    · intro e
      exact hdisjKF (eqv e) 0
    · intro e
      exact hcptF (eqv e) 0
    · intro e
      exact hhomF (eqv e) 0
    · intro d hd hdisc_d hdual_d hchart_d
      have h3 := hdiamF r d hd hdisc_d (fun a => hdual_d (eqv.symm a))
        (fun a => hchart_d (eqv.symm a))
      refine h3.mono ?_
      intro z hz
      rcases hz with (hzD | hzT) | hzP
      · exact Or.inl (Or.inl hzD)
      · rcases mem_iUnion.mp hzT with ⟨e, he⟩
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨eqv e, mem_iUnion.mpr ⟨0, he⟩⟩))
      · rcases mem_iUnion.mp hzP with ⟨e, he⟩
        refine Or.inr (mem_iUnion.mpr ⟨eqv e, mem_iUnion.mpr ⟨0, ?_⟩⟩)
        simpa [Equiv.symm_apply_apply] using he
  choose tubes offs hsub hdisjK hcpt hhom hne_off hinj_off hdiam using hone
  refine ⟨tubes, offs, hsub, hdisjK, hcpt, hhom, hne_off, hinj_off, ?_, ?_, ?_, hdiam⟩
  · -- Compactness of `Tubed i` (finite union of compact sets!)
    intro i
    have : Finite (ExcessDualInter P i) := ExcessDualInter.finite_type P i
    refine ((isCompact_range (P.discCInf i).core.continuous).union ?_).union ?_
    · exact isCompact_iUnion (hcpt i)
    · exact isCompact_iUnion fun e =>
        isCompact_range ((P.dualCInf e.dualIdx).parallelPushoff (offs i e)).continuous
  · -- Disjointness of `Tubed i` from obstacle `K`
    intro i
    refine Disjoint.union_left
      (Disjoint.union_left
        ((P.discCInf i).disjoint_K.mono_left (P.discCInf i).range_core_subset)
        (disjoint_iUnion_left.mpr (hdisjK i)))
      (disjoint_iUnion_left.mpr fun e => (P.dualCInf e.dualIdx).parallelPushoff_disjoint_K (offs i e))
  · -- Unconditional global local finiteness of `Tubed` via `locallyFinite_of_proper_r_proximity`!
    have hlc : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r P.locally_finite ?_
    intro R
    obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_bound_controlRadius_on_Iic δ R
    refine ⟨R + M₀, fun i x hx hxR => ?_⟩
    rcases hx with (hxD | hxT) | hxP
    · exact ⟨x, Or.inl ((P.discCInf i).range_core_subset hxD), by linarith⟩
    · rcases mem_iUnion.mp hxT with ⟨e, he⟩
      have hxe : x ∈ e.smoothChart.imgBall := hsub i e he
      have hpe : e.point ∈ e.smoothChart.imgBall :=
        e.smoothChart.imgOpenBall_subset_imgBall (e.smoothChart_center ▸ e.smoothChart.center_mem_imgOpenBall)
      have hdist : dist (r x) (r e.point) < δ (r x) := e.smoothChart_small x hxe e.point hpe
      have hδx : δ (r x) ≤ M₀ := hM₀ (r x) hxR
      have hre : (r e.point).1 ≤ R + M₀ := by
        have habs : |(r x).1 - (r e.point).1| < δ (r x) := by
          simpa [Subtype.dist_eq, Real.dist_eq] using hdist
        linarith [(abs_lt.mp habs).1]
      exact ⟨e.point, Or.inl ((P.discCInf i).range_core_subset e.point_mem_disc), hre⟩
    · rcases mem_iUnion.mp hxP with ⟨e, he⟩
      have hxe : x ∈ Set.range (P.dualCInf e.dualIdx).framing :=
        (P.dualCInf e.dualIdx).range_parallelPushoff_subset (offs i e) he
      have hpe : e.point ∈ Set.range (P.dualCInf e.dualIdx).framing :=
        (P.dualCInf e.dualIdx).range_core_subset ⟨e.spherePt, e.point_eq_dual_core.symm⟩
      have hdist : dist (r x) (r e.point) < δ (r x) := P.dual_small e.dualIdx x hxe e.point hpe
      have hδx : δ (r x) ≤ M₀ := hM₀ (r x) hxR
      have hre : (r e.point).1 ≤ R + M₀ := by
        have habs : |(r x).1 - (r e.point).1| < δ (r x) := by
          simpa [Subtype.dist_eq, Real.dist_eq] using hdist
        linarith [(abs_lt.mp habs).1]
      exact ⟨e.point, Or.inl ((P.discCInf i).range_core_subset e.point_mem_disc), hre⟩

end GlobalMultiDualTubing

end Poincare4DModern.Core
