import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_ActiveEndToEndBridge5D
import Submission.P4D.Poincare4DModern.Outer.MiddleLevelGradientProjection5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingManifoldBirth5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingCircleEmb5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingCancelFull5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 2B Step 1B — Unconditional Boundary-Collar Construction & Pure-2/3 Top-Level Assembly

This module delivers the boundary-collar and top-level handle-trading assembly layer for Pillar 2B
Step 1B on `CappedCylinder U`:

1. **Part 1 — Boundary-Collar Transfer & UNCONDITIONAL Construction of `CappedBoundaryCollarData5D`**:
   - Note on `WallTrappedSelfIndexedStructure`: an arbitrary abstract `S : WallTrappedSelfIndexedStructure`
     does not record the oscillating boundary-collar formula `hF_collar` or collar-independence
     `hr_bot_indep` / `hr_top_indep` (for example, post-composing `S.F_self` with a boundary-flat
     smooth strictly increasing diffeomorphism `ψ` on `(-1/2, 11/2)` with `ψ(s) = -1/2 + (s + 1/2)^2`
     near `-1/2` preserves all 30 fields of `WallTrappedSelfIndexedStructure` while violating
     `hF_collar`).
   - Instead, we prove **UNCONDITIONALLY** (zero external hypotheses):
     - `cappedBoundaryCollarData5D_of_collar_agree`,
       `cappedBoundaryCollarData5D_of_locallyFinite_compact_interior_edit`,
       `cappedBoundaryCollarData5D_of_height_band_edit`: automatic preservation of
       `CappedBoundaryCollarData5D` across any interior edit (self-indexing, birth, collar twists,
       cancellation, same-leveling).
     - `exists_wall_trapped_gradient_with_boundaryCollar_5d`: replays the public engines of
       `WallTrappedMorseFlow5D` while exposing `(V₀'', V₁'', β)` and all boundary-collar identities.
     - `exists_wall_trapped_self_indexed_structure_with_boundaryCollar_5d`: unconditionally builds
       `(S : WallTrappedSelfIndexedStructure hU D eU δ, C_col : CappedBoundaryCollarData5D S)` for
       every `(P, U, hU, D, eU, Wctrl)`.
     - `exists_wall_trapped_self_indexed_structure_with_L0_and_boundaryCollar_5d`: unconditionally
       combines this with simultaneous `L₀` track control (`SimplyConnectedOrientationAndL0Control5D`).

2. **Part 2 — Exact `SimultaneousMilnorCancellation5D` Interface & Wall-Trapped Interior Surgery Engines**:
   - `SimultaneousMilnorCancellation5D`: exact byte-for-byte signature of
     `exists_simultaneous_milnor_cancellation_5d` from `BKKPR20_Step1_HandleTradingCancelLocal5D`.
   - `mkWallTrappedSelfIndexedOfInteriorEdit_5d`: reusable constructor lifting any interior edit
     preserving wall signs and self-indexing bounds to a full `WallTrappedSelfIndexedStructure` +
     `CappedBoundaryCollarData5D` with identical `Wctrl`, `r_sm`, `slabCut`, `δ_wall`.
   - `exists_wallTrapped_simultaneous_23_birth_5d`: lifts `exists_simultaneous_23_birth_5d` directly
     to `(WallTrappedSelfIndexedStructure, CappedBoundaryCollarData5D)`.
   - `exists_wallTrapped_simultaneous_cancellation_5d`: lifts `SimultaneousMilnorCancellation5D`
     directly to `(WallTrappedSelfIndexedStructure, CappedBoundaryCollarData5D)`.
   - `exists_wallTrapped_middleLevel_circle_isotopy_twist_5d`: chains
     `exists_wallTrapped_gradient_projection_middleLevel_5d`,
     `exists_middleLevel_disc_of_projection_5d`, `exists_smooth_circle_homotopy_4d`,
     `exists_simultaneous_smooth_circle_isotopies_4d`, and
     `exists_simultaneous_collar_twist_of_circle_isotopies_5d` on the smooth middle level `M_{5/2}`.

3. **Part 3 — Top-Level Handle-Trading & `Pure23RegularCobordismPackage5D` Assembly**:
   - Chains the unconditional `(S₀, C₀, hL₀_track)` construction, the wall-trapped surgery engines
     (parameterized by `SimultaneousMilnorCancellation5D` and explicit handle-trading geometric data),
     boundary-collar preservation, and `exists_regular23_cobordism_and_slabControl_of_pure23_morse_5d`
     to produce a pure-2/3 same-level `S_23 : WallTrappedSelfIndexedStructure hU D eU δ`,
     `C_23 : CappedBoundaryCollarData5D S_23`, simultaneous `L₀` track control, and
     `Pure23RegularCobordismPackage5D S_23`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

/-! ## Part 1 — Boundary-Collar Preservation & Unconditional Construction of `CappedBoundaryCollarData5D` -/

section BoundaryCollarTransfer5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- **Boundary-Collar Transfer under Local Boundary Agreement (`cappedBoundaryCollarData5D_of_collar_agree`)**:
If `S'` agrees with `(S, C_col)` on open neighborhoods `W₀ ⊇ M₀` and `W₁ ⊇ M₁` for both `r_sm`
and `F_self`, then `S'` automatically inherits `CappedBoundaryCollarData5D S'`! -/
def cappedBoundaryCollarData5D_of_collar_agree
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ δ' : ControlRadius}
    {S : WallTrappedSelfIndexedStructure hU D eU δ}
    (C_col : CappedBoundaryCollarData5D S)
    (S' : WallTrappedSelfIndexedStructure hU D eU δ')
    {W₀ W₁ : Set (CappedCylinder U)}
    (hW₀_open : IsOpen W₀) (hW₁_open : IsOpen W₁)
    (hM₀_W₀ : Set.range (cappedBottom U) ⊆ W₀)
    (hM₁_W₁ : Set.range (cappedTop U) ⊆ W₁)
    (hr_eq : ∀ w ∈ W₀ ∪ W₁, S'.r_sm w = S.r_sm w)
    (hF_eq : ∀ w ∈ W₀ ∪ W₁, S'.F_self w = S.F_self w) :
    CappedBoundaryCollarData5D S' where
  V₀ := C_col.V₀ ∩ W₀
  V₁ := C_col.V₁ ∩ W₁
  β := C_col.β
  hV₀_open := C_col.hV₀_open.inter hW₀_open
  hV₁_open := C_col.hV₁_open.inter hW₁_open
  hV₀₁_disj := C_col.hV₀₁_disj.mono Set.inter_subset_left Set.inter_subset_left
  hM₀_V₀ := Set.subset_inter C_col.hM₀_V₀ hM₀_W₀
  hM₁_V₁ := Set.subset_inter C_col.hM₁_V₁ hM₁_W₁
  hV₁_sub := Set.inter_subset_left.trans C_col.hV₁_sub
  hβ_sm := C_col.hβ_sm
  hβ_bound := C_col.hβ_bound
  hF_collar := fun w hw => by
    rcases hw with ⟨hwV₀, hwW₀⟩ | ⟨hwV₁, hwW₁⟩
    · rw [hF_eq w (Or.inl hwW₀), hr_eq w (Or.inl hwW₀)]
      exact C_col.hF_collar w (Or.inl hwV₀)
    · rw [hF_eq w (Or.inr hwW₁), hr_eq w (Or.inr hwW₁)]
      exact C_col.hF_collar w (Or.inr hwV₁)
  hr_bot_indep := fun w ⟨hwV₀, hwW₀⟩ => by
    rw [hr_eq w (Or.inl hwW₀), hr_eq (cappedBottom U w.1.1) (Or.inl (hM₀_W₀ ⟨w.1.1, rfl⟩))]
    exact C_col.hr_bot_indep w hwV₀
  hr_top_indep := fun w ⟨hwV₁, hwW₁⟩ hwU => by
    rw [hr_eq w (Or.inr hwW₁), hr_eq (cappedTop U ⟨w.1.1, hwU⟩) (Or.inr (hM₁_W₁ ⟨⟨w.1.1, hwU⟩, rfl⟩))]
    exact C_col.hr_top_indep w hwV₁ hwU
  hr_bot_sm := by
    have heq : (S'.r_sm ∘ cappedBottom U) = (S.r_sm ∘ cappedBottom U) := by
      funext x; exact hr_eq (cappedBottom U x) (Or.inl (hM₀_W₀ ⟨x, rfl⟩))
    rw [heq]; exact C_col.hr_bot_sm
  hr_top_sm := by
    have heq : (fun u : (⟨U, hU⟩ : TopologicalSpace.Opens P) => S'.r_sm (cappedTop U u)) =
        (fun u : (⟨U, hU⟩ : TopologicalSpace.Opens P) => S.r_sm (cappedTop U u)) := by
      funext u; exact hr_eq (cappedTop U u) (Or.inr (hM₁_W₁ ⟨u, rfl⟩))
    rw [heq]; exact C_col.hr_top_sm

/-- **Boundary-Collar Transfer under Locally Finite Compact Interior Edits**:
Any modification `S'` sharing `r_sm` with `S` and modifying `F_self` only inside `⋃ i, Subtype.val '' K i`
for a locally finite family of compact interior sets `K i ⊆ CappedInterior U` automatically inherits
`CappedBoundaryCollarData5D S'`! -/
def cappedBoundaryCollarData5D_of_locallyFinite_compact_interior_edit
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ δ' : ControlRadius}
    {S : WallTrappedSelfIndexedStructure hU D eU δ}
    (C_col : CappedBoundaryCollarData5D S)
    (S' : WallTrappedSelfIndexedStructure hU D eU δ')
    {ι : Type*} (K : ι → Set (CappedInterior U))
    (hK_cpt : ∀ i, IsCompact (K i))
    (hK_lf : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' K i))
    (hr_eq : S'.r_sm = S.r_sm)
    (hF_out : ∀ w : CappedCylinder U, (∀ i, w ∉ (Subtype.val : CappedInterior U → CappedCylinder U) '' K i) →
      S'.F_self w = S.F_self w) :
    CappedBoundaryCollarData5D S' := by
  let Z : Set (CappedCylinder U) := ⋃ i, (Subtype.val : CappedInterior U → CappedCylinder U) '' K i
  have hZ_closed : IsClosed Z :=
    hK_lf.isClosed_iUnion fun i => ((hK_cpt i).image continuous_subtype_val).isClosed
  have hM₀_compl : Set.range (cappedBottom U) ⊆ Zᶜ := by
    rintro _ ⟨x, rfl⟩ hmem
    rcases Set.mem_iUnion.mp hmem with ⟨i, w, _, hwEq⟩
    have h0 : (0 : ℝ) < (w.1.1.2 : ℝ) := w.2.1
    have hval : (w.1.1.2 : ℝ) = 0 := congrArg (fun z : CappedCylinder U => (z.1.2 : ℝ)) hwEq
    linarith
  have hM₁_compl : Set.range (cappedTop U) ⊆ Zᶜ := by
    rintro _ ⟨u, rfl⟩ hmem
    rcases Set.mem_iUnion.mp hmem with ⟨i, w, _, hwEq⟩
    have h1 : (w.1.1.2 : ℝ) < 1 := w.2.2
    have hval : (w.1.1.2 : ℝ) = 1 := congrArg (fun z : CappedCylinder U => (z.1.2 : ℝ)) hwEq
    linarith
  exact cappedBoundaryCollarData5D_of_collar_agree C_col S'
    hZ_closed.isOpen_compl hZ_closed.isOpen_compl hM₀_compl hM₁_compl
    (fun w _ => congrFun hr_eq w)
    (fun w hw => by
      have hwZ : w ∉ Z := by rcases hw with h | h <;> exact h
      exact hF_out w fun i hi => hwZ (Set.mem_iUnion.mpr ⟨i, hi⟩))

/-- **Boundary-Collar Transfer under Height-Band Interior Edits**:
Any modification `S'` sharing `r_sm` with `S` and agreeing with `S.F_self` outside `{a ≤ S.F_self ≤ b}`
for `-1/2 < a` and `b < 11/2` automatically inherits `CappedBoundaryCollarData5D S'`! -/
def cappedBoundaryCollarData5D_of_height_band_edit
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ δ' : ControlRadius}
    {S : WallTrappedSelfIndexedStructure hU D eU δ}
    (C_col : CappedBoundaryCollarData5D S)
    (S' : WallTrappedSelfIndexedStructure hU D eU δ')
    {a b : ℝ} (ha : -(1 / 2 : ℝ) < a) (hb : b < (11 / 2 : ℝ))
    (hr_eq : S'.r_sm = S.r_sm)
    (hF_out : ∀ w : CappedCylinder U, S.F_self w < a ∨ b < S.F_self w → S'.F_self w = S.F_self w) :
    CappedBoundaryCollarData5D S' :=
  cappedBoundaryCollarData5D_of_collar_agree C_col S'
    (isOpen_lt S.F_self_continuous continuous_const)
    (isOpen_lt continuous_const S.F_self_continuous)
    (by rintro _ ⟨x, rfl⟩; change S.F_self (cappedBottom U x) < a; rw [S.F_self_bot x]; exact ha)
    (by rintro _ ⟨u, rfl⟩; change b < S.F_self (cappedTop U u); rw [S.F_self_top u]; exact hb)
    (fun w _ => congrFun hr_eq w)
    (fun w hw => hF_out w hw)

end BoundaryCollarTransfer5D

/-! ### Part 1B — Unconditional Construction of `(S, C_col : CappedBoundaryCollarData5D S)` -/

section UnconditionalBoundaryCollarConstruction5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

private lemma exists_nested_collar_between_bc
    {U : Set P} (hU : IsOpen U)
    {A O : Set (CappedCylinder U)}
    (hA_closed : IsClosed A) (hO_open : IsOpen O) (hAO : A ⊆ O) :
    ∃ V C : Set (CappedCylinder U),
      IsOpen V ∧ IsClosed C ∧ A ⊆ V ∧ V ⊆ C ∧ C ⊆ O := by
  let _ := cappedChartedSpace hU
  have : IsManifold ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞ (CappedCylinder U) :=
    isManifold_cappedCylinder hU
  have : SigmaCompactSpace (CappedCylinder U) := sigmaCompactSpace_cappedCylinder hU
  let cov : Bool → Set (CappedCylinder U) := fun b => if b then O else Aᶜ
  have hcov_open : ∀ b, IsOpen (cov b) := fun b => by
    cases b
    · exact hA_closed.isOpen_compl
    · exact hO_open
  have hcov_univ : (Set.univ : Set (CappedCylinder U)) ⊆ ⋃ b, cov b := by
    intro w _
    by_cases hw : w ∈ A
    · exact mem_iUnion.mpr ⟨true, hAO hw⟩
    · exact mem_iUnion.mpr ⟨false, hw⟩
  obtain ⟨φ, hφ_sub⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1))
      isClosed_univ cov hcov_open hcov_univ
  let ψ : CappedCylinder U → ℝ := φ true
  have hψ_cont : Continuous ψ := (φ true).contMDiff.continuous
  let V : Set (CappedCylinder U) := {w | 1 / 2 < ψ w}
  let C : Set (CappedCylinder U) := {w | 1 / 2 ≤ ψ w}
  refine ⟨V, C, isOpen_lt continuous_const hψ_cont, isClosed_le continuous_const hψ_cont,
    ?_, fun w hw => show 1 / 2 ≤ ψ w from le_of_lt hw, ?_⟩
  · intro w hwA
    have hfalse_zero : φ false w = 0 := by
      by_contra hne
      exact (hφ_sub false (subset_tsupport _ (Function.mem_support.mpr hne))) hwA
    have hsum : φ false w + φ true w = 1 := by
      have hs := φ.sum_eq_one (mem_univ w)
      rw [finsum_eq_sum_of_fintype, Fintype.sum_bool] at hs
      linarith
    have hψ1 : ψ w = 1 := by dsimp [ψ]; linarith
    change 1 / 2 < ψ w
    linarith
  · intro w hwC
    have hne : ψ w ≠ 0 := by change 1 / 2 ≤ ψ w at hwC; linarith
    exact hφ_sub true (subset_tsupport _ (Function.mem_support.mpr hne))

omit [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
private lemma isCompact_interior_slab_diff_collar_bc
    {U : Set P} {r_sm : CappedCylinder U → ℝ} {V : Set (CappedCylinder U)}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (hV_open : IsOpen V) (hV_bdry : Set.range (cappedBottom U) ∪ Set.range (cappedTop U) ⊆ V)
    (a b : ℝ) :
    IsCompact {w : CappedInterior U | a ≤ r_sm w.1 ∧ r_sm w.1 ≤ b ∧ w.1 ∉ V} := by
  have hslab_cpt : IsCompact (r_sm ⁻¹' Set.Icc a b) :=
    isCompact_slab_of_tendsto_atTop hr_cont hr_prop a b
  have hdiff_cpt : IsCompact (r_sm ⁻¹' Set.Icc a b \ V) := hslab_cpt.diff hV_open
  rw [Topology.IsInducing.subtypeVal'.isCompact_iff]
  have himg : (Subtype.val : CappedInterior U → CappedCylinder U) ''
      {w : CappedInterior U | a ≤ r_sm w.1 ∧ r_sm w.1 ≤ b ∧ w.1 ∉ V} =
      r_sm ⁻¹' Set.Icc a b \ V := by
    ext z
    constructor
    · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hz_int : z ∈ CappedInterior U := by
        rw [cappedInterior_eq_compl_ends]
        intro hm
        exact h3 (hV_bdry hm)
      exact ⟨⟨z, hz_int⟩, ⟨h1, h2, h3⟩, rfl⟩
  rw [himg]
  exact hdiff_cpt

private lemma exists_pos_gap_on_compact_bc {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {g : X → ℝ} (hg : Continuous g) {c δ_max : ℝ}
    (hδ_max : 0 < δ_max) (hne : ∀ x ∈ K, g x ≠ c) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ_max ∧ ∀ x ∈ K, δ ≤ |g x - c| := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨δ_max, hδ_max, le_rfl, fun _ hx => False.elim hx⟩
  · have hcont : Continuous (fun x => |g x - c|) := continuous_abs.comp (hg.sub continuous_const)
    obtain ⟨x₀, hx₀K, hx₀_min⟩ := hK.exists_isMinOn hKne hcont.continuousOn
    have hpos : 0 < |g x₀ - c| := abs_pos.mpr (sub_ne_zero.mpr (hne x₀ hx₀K))
    refine ⟨min δ_max |g x₀ - c|, lt_min hδ_max hpos, min_le_left _ _, fun x hx => ?_⟩
    exact (min_le_right _ _).trans (hx₀_min hx)

set_option maxHeartbeats 1200000 in
/-- **UNCONDITIONAL Wall-Trapped Morse Gradient with Explicit Oscillating Boundary Collars**:
Direct collar-preserving version of `WallTrappedMorseFlow5D.exists_wall_trapped_gradient_on_cappedCylinder`,
exposing `β`, `hβ_cd`, `hβ_bound`, `hFmorse_collar`, `hr_indep_bot`, `hr_indep_top`, `hr_bot_sm`,
and `hr_top_sm` unconditionally from `(P, U, hU, D, eU, Wctrl, a)`! -/
theorem exists_wall_trapped_gradient_with_boundaryCollar_5d
    {U : Set P} (hU : IsOpen U)
    (D : CappedProperEndData U)
    (eU : U ≃ₜ Euc4)
    {δ : ControlRadius}
    (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
    {a : ℕ → ℝ} (ha_step : ∀ k : ℕ, a k + 1 / 2 ≤ a (k + 1)) :
    ∃ (r_sm : CappedCylinder U → ℝ) (slabCut : ℕ → ℝ) (F_morse : CappedCylinder U → ℝ)
      (V₀'' V₁'' : Set (CappedCylinder U)) (β : ℝ → ℝ)
      (X_trap : SmoothVectorField 5 (CappedInterior U)) (δ_wall : ℕ → ℝ),
      Continuous r_sm ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ) ∧
      (∀ w : CappedCylinder U, |r_sm w - (Wctrl.r w).1| < 1 / 8) ∧
      Tendsto r_sm (cocompact (CappedCylinder U)) atTop ∧
      StrictMono slabCut ∧
      (∀ k : ℕ, slabCut k ∈ Set.Ioo (a k - 1 / 4) (a k + 1 / 4)) ∧
      (∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1)) ∧
      Continuous F_morse ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (F_morse ∘ Subtype.val : CappedInterior U → ℝ) ∧
      IsOpen V₀'' ∧ IsOpen V₁'' ∧ Disjoint V₀'' V₁'' ∧
      Set.range (cappedBottom U) ⊆ V₀'' ∧
      Set.range (cappedTop U) ⊆ V₁'' ∧
      V₁'' ⊆ {w : CappedCylinder U | 0 < (w.1.2 : ℝ) ∧ w.1.1 ∈ U} ∧
      ContDiff ℝ ∞ β ∧
      (∀ s : ℝ, |β s| ≤ 1) ∧
      (∀ w ∈ V₀'' ∪ V₁'',
        F_morse w = (w.1.2 : ℝ) + (1 / 4 : ℝ) * (w.1.2 : ℝ) * (1 - (w.1.2 : ℝ)) * β (r_sm w)) ∧
      (∀ w ∈ V₀'', r_sm w = r_sm (cappedBottom U w.1.1)) ∧
      (∀ w ∈ V₁'', ∀ hw : w.1.1 ∈ U, r_sm w = r_sm (cappedTop U ⟨w.1.1, hw⟩)) ∧
      ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ cappedBottom U) ∧
      ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞
        (fun u : (⟨U, hU⟩ : TopologicalSpace.Opens P) => r_sm (cappedTop U u)) ∧
      (∀ x : P, F_morse (cappedBottom U x) = 0) ∧
      (∀ u : U, F_morse (cappedTop U u) = 1) ∧
      (∀ w : CappedInterior U, 0 < F_morse w.1 ∧ F_morse w.1 < 1) ∧
      IsMorse 5 (F_morse ∘ Subtype.val : CappedInterior U → ℝ) ∧
      Set.InjOn (F_morse ∘ Subtype.val)
        {w : CappedInterior U | IsCriticalPt 5 (F_morse ∘ Subtype.val) w} ∧
      (∀ k : ℕ, {w : CappedInterior U | IsCriticalPt 5 (F_morse ∘ Subtype.val) w ∧
        r_sm w.1 ≤ slabCut k}.Finite) ∧
      (∀ k : ℕ, 0 < δ_wall k) ∧
      (∀ w : CappedInterior U, 0 ≤ X_trap.lieDeriv (F_morse ∘ Subtype.val) w) ∧
      (∀ w : CappedInterior U,
        0 < X_trap.lieDeriv (F_morse ∘ Subtype.val) w ↔
          ¬ IsCriticalPt 5 (F_morse ∘ Subtype.val) w) ∧
      (∀ (k : ℕ) (w : CappedInterior U),
        |r_sm w.1 - slabCut (2 * k)| < δ_wall (2 * k) →
          0 < X_trap.lieDeriv (r_sm ∘ Subtype.val) w) ∧
      (∀ (k : ℕ) (w : CappedInterior U),
        |r_sm w.1 - slabCut (2 * k + 1)| < δ_wall (2 * k + 1) →
          X_trap.lieDeriv (r_sm ∘ Subtype.val) w < 0) := by
  classical
  let _ := cappedChartedSpace hU
  obtain ⟨r_sm, slabCut, f, V₀', V₁', hr_cyl, hr_int, hr_close, hr_prop,
    hf_cyl, hf_int, hV₀'_open, hV₁'_open, hV₀₁'_disj, hM₀_V₀', hM₁_V₁', hV₁'_O₁,
    hf_bot, hf_top, hf_collar, _, hf_bounds, _, _, _,
    hr_indep_bot, hr_indep_top, hslab_mono, hslab_Ioo, hslab_step,
    hreg_int, hreg_bot, hreg_top, _, _, hsub_cpt⟩ :=
    exists_collar_independent_regular_walls_cappedCylinder hU D eU Wctrl ha_step
  have hr_cont : Continuous r_sm := hr_cyl.continuous
  have hf_cont : Continuous f := hf_cyl.continuous
  obtain ⟨ρ, hρ_sub⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, Euc 5))
      (M := CappedInterior U) isClosed_univ
      (fun i : CappedInterior U => (chartAt (Euc 5) i).source)
      (fun i => (chartAt (Euc 5) i).open_source)
      (fun w _ => Set.mem_iUnion.mpr ⟨w, mem_chart_source (Euc 5) w⟩)
  let g_fr : CappedInterior U → ℝ := productCometric ρ hρ_sub (f ∘ Subtype.val) hf_int (r_sm ∘ Subtype.val)
  let g_rr : CappedInterior U → ℝ := productCometric ρ hρ_sub (r_sm ∘ Subtype.val) hr_int (r_sm ∘ Subtype.val)
  have hg_fr_cont : Continuous g_fr :=
    ((productChartGradVF ρ hρ_sub (f ∘ Subtype.val) hf_int).contMDiff_lieDeriv hr_int).continuous
  have hg_rr_cont : Continuous g_rr :=
    ((productChartGradVF ρ hρ_sub (r_sm ∘ Subtype.val) hr_int).contMDiff_lieDeriv hr_int).continuous
  have hpick_L : ∀ k : ℕ, ∃ L_k : ℝ, 0 < L_k ∧
      ∀ w : CappedInterior U, r_sm w.1 = slabCut k → w.1 ∉ V₀' ∪ V₁' →
        |g_fr w| < L_k * ((1 / 4 : ℝ) * f w.1 * (1 - f w.1) * g_rr w) := by
    intro k
    let K_k : Set (CappedInterior U) :=
      {w : CappedInterior U | slabCut k ≤ r_sm w.1 ∧ r_sm w.1 ≤ slabCut k ∧ w.1 ∉ V₀' ∪ V₁'}
    have hKk_cpt : IsCompact K_k :=
      isCompact_interior_slab_diff_collar_bc hr_cont hr_prop (hV₀'_open.union hV₁'_open)
        (Set.union_subset_union hM₀_V₀' hM₁_V₁') (slabCut k) (slabCut k)
    rcases K_k.eq_empty_or_nonempty with hKe | hKne
    · refine ⟨1, zero_lt_one, fun w hrw hnot => ?_⟩
      have hmem : w ∈ K_k := ⟨hrw.ge, hrw.le, hnot⟩
      rw [hKe] at hmem; exact False.elim hmem
    · let denom : CappedInterior U → ℝ := fun w => (1 / 4 : ℝ) * f w.1 * (1 - f w.1) * g_rr w
      have hdenom_cont : Continuous denom :=
        ((continuous_const.mul (hf_cont.comp continuous_subtype_val)).mul
          (continuous_const.sub (hf_cont.comp continuous_subtype_val))).mul hg_rr_cont
      obtain ⟨w_min, hw_min_K, hw_min_le⟩ := hKk_cpt.exists_isMinOn hKne hdenom_cont.continuousOn
      obtain ⟨w_max, _, hw_max_ge⟩ :=
        hKk_cpt.exists_isMaxOn hKne (continuous_abs.comp hg_fr_cont).continuousOn
      have hc_pos : 0 < denom w_min := by
        have hfb := hf_bounds w_min
        have hreq : r_sm w_min.1 = slabCut k := le_antisymm hw_min_K.2.1 hw_min_K.1
        have hgrr_pos : 0 < g_rr w_min :=
          (productCometric_self_pos_iff ρ hρ_sub hr_int w_min).mpr (hreg_int k w_min hreq)
        dsimp [denom]
        have h1 : 0 < f w_min.1 * (1 - f w_min.1) := mul_pos hfb.1 (sub_pos.mpr hfb.2)
        nlinarith
      let c_k : ℝ := denom w_min
      let M_k : ℝ := |g_fr w_max|
      have hMk_nn : 0 ≤ M_k := abs_nonneg _
      let L_k : ℝ := M_k / c_k + 1
      have hLk_pos : 0 < L_k := by dsimp [L_k]; positivity
      refine ⟨L_k, hLk_pos, fun w hrw hnot => ?_⟩
      have hwK : w ∈ K_k := ⟨hrw.ge, hrw.le, hnot⟩
      have h1 : |g_fr w| ≤ M_k := hw_max_ge hwK
      have h2 : c_k ≤ denom w := hw_min_le hwK
      have h3 : L_k * c_k = M_k + c_k := by
        dsimp [L_k]; rw [add_mul, div_mul_cancel₀ _ hc_pos.ne', one_mul]
      have h4 : L_k * c_k ≤ L_k * denom w := mul_le_mul_of_nonneg_left h2 hLk_pos.le
      change |g_fr w| < L_k * denom w; linarith
  choose L hL_pos hL_dom using hpick_L
  obtain ⟨β, η, hβ_cd, hβ_Icc, hη_spec, hβ_zero, _, _, hβ'_even, hβ'_odd⟩ :=
    exists_alternating_wall_slope_profile hslab_step hL_pos
  have hβ_bound : ∀ s : ℝ, |β s| ≤ 1 := fun s => by
    have h := hβ_Icc s; rw [abs_le]; constructor <;> linarith [h.1, h.2]
  let F : CappedCylinder U → ℝ := oscillatingCobordismFun f r_sm β
  have hF_cyl : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ F :=
    contMDiff_oscillatingCobordismFun_cylinder hU hf_cyl hr_cyl hβ_cd
  have hF_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (F ∘ Subtype.val : CappedInterior U → ℝ) :=
    contMDiff_oscillatingCobordismFun_interior hf_int hr_int hβ_cd
  let X_raw : SmoothVectorField 5 (CappedInterior U) :=
    productChartGradVF ρ hρ_sub (F ∘ Subtype.val) hF_int
  have hXraw_r_cont : Continuous (X_raw.lieDeriv (r_sm ∘ Subtype.val)) :=
    (X_raw.contMDiff_lieDeriv hr_int).continuous
  have hXraw_r_eq : ∀ w : CappedInterior U,
      X_raw.lieDeriv (r_sm ∘ Subtype.val) w =
        (1 + (1 / 4 : ℝ) * (1 - 2 * f w.1) * β (r_sm w.1)) * g_fr w +
        ((1 / 4 : ℝ) * f w.1 * (1 - f w.1) * deriv β (r_sm w.1)) * g_rr w := fun w =>
    productCometric_oscillating_r ρ hρ_sub hf_int hr_int hβ_cd w
  have hr_bot_sm : ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ cappedBottom U) :=
    hr_cyl.comp (contMDiff_cappedBottom hU)
  let Uopen : TopologicalSpace.Opens P := ⟨U, hU⟩
  let r₁ : Uopen → ℝ := fun v => r_sm (cappedTop U v)
  have hr₁_sm : ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞ r₁ := hr_cyl.comp (contMDiff_cappedTop hU)
  have hwall_collar : ∀ k : ℕ, ∃ d : ℝ, 0 < d ∧ d ≤ η k / 2 ∧
      ∀ w : CappedInterior U, |r_sm w.1 - slabCut k| < d →
        (Even k → 0 < X_raw.lieDeriv (r_sm ∘ Subtype.val) w) ∧
        (Odd k → X_raw.lieDeriv (r_sm ∘ Subtype.val) w < 0) := by
    intro k
    have hηk_pos : 0 < η k := (hη_spec k).1
    let S_int : Set (CappedInterior U) :=
      {w : CappedInterior U | slabCut k - η k ≤ r_sm w.1 ∧ r_sm w.1 ≤ slabCut k + η k ∧
        w.1 ∉ V₀' ∪ V₁'}
    have hSint_cpt : IsCompact S_int :=
      isCompact_interior_slab_diff_collar_bc hr_cont hr_prop (hV₀'_open.union hV₁'_open)
        (Set.union_subset_union hM₀_V₀' hM₁_V₁') (slabCut k - η k) (slabCut k + η k)
    let Bad_int : Set (CappedInterior U) :=
      if Even k then
        S_int ∩ {w : CappedInterior U | X_raw.lieDeriv (r_sm ∘ Subtype.val) w ≤ 0}
      else
        S_int ∩ {w : CappedInterior U | 0 ≤ X_raw.lieDeriv (r_sm ∘ Subtype.val) w}
    have hBad_int_cpt : IsCompact Bad_int := by
      dsimp [Bad_int]; split_ifs
      · exact hSint_cpt.inter_right (isClosed_le hXraw_r_cont continuous_const)
      · exact hSint_cpt.inter_right (isClosed_le continuous_const hXraw_r_cont)
    have hBad_int_ne : ∀ w ∈ Bad_int, (r_sm ∘ Subtype.val) w ≠ slabCut k := by
      intro w hw hreq
      change r_sm w.1 = slabCut k at hreq
      have hnot_col : w.1 ∉ V₀' ∪ V₁' := by dsimp [Bad_int] at hw; split_ifs at hw <;> exact hw.1.2.2
      have hdom := hL_dom k w hreq hnot_col
      have hβ0 : β (r_sm w.1) = 0 := by rw [hreq]; exact hβ_zero k
      have hmem_Ioo : r_sm w.1 ∈ Set.Ioo (slabCut k - η k) (slabCut k + η k) := by
        rw [hreq]; exact ⟨by linarith, by linarith⟩
      dsimp [Bad_int] at hw
      split_ifs at hw with hev
      · rcases hev with ⟨m, rfl⟩
        have hm2 : m + m = 2 * m := by ring
        rw [hm2] at hreq hmem_Ioo hdom
        have hd : deriv β (r_sm w.1) = L (2 * m) := hβ'_even m (r_sm w.1) hmem_Ioo
        have hval := hXraw_r_eq w
        rw [hβ0, mul_zero, add_zero, one_mul, hd] at hval
        have habs_le : -|g_fr w| ≤ g_fr w := neg_abs_le _
        have hle0 : X_raw.lieDeriv (r_sm ∘ Subtype.val) w ≤ 0 := hw.2
        linarith
      · have hodd : Odd k := Nat.not_even_iff_odd.mp hev
        rcases hodd with ⟨m, rfl⟩
        have hd : deriv β (r_sm w.1) = -L (2 * m + 1) := hβ'_odd m (r_sm w.1) hmem_Ioo
        have hval := hXraw_r_eq w
        rw [hβ0, mul_zero, add_zero, one_mul, hd] at hval
        have habs_le : g_fr w ≤ |g_fr w| := le_abs_self _
        have hge0 : 0 ≤ X_raw.lieDeriv (r_sm ∘ Subtype.val) w := hw.2
        linarith
    obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hδ₁_gap⟩ :=
      exists_pos_gap_on_compact_bc hBad_int_cpt (hr_cont.comp continuous_subtype_val)
        (half_pos hηk_pos) hBad_int_ne
    have hK₀_cpt : IsCompact ((r_sm ∘ cappedBottom U) ⁻¹' Set.Icc (slabCut k - η k) (slabCut k + η k)) :=
      isCompact_preimage_cappedBottom_Icc hr_cont hr_prop (slabCut k - η k) (slabCut k + η k)
    let Crit₀ : Set P :=
      ((r_sm ∘ cappedBottom U) ⁻¹' Set.Icc (slabCut k - η k) (slabCut k + η k)) ∩
        {x : P | IsCriticalPt 4 (r_sm ∘ cappedBottom U) x}
    have hCrit₀_cpt : IsCompact Crit₀ := hK₀_cpt.inter_right (isClosed_isCriticalPt hr_bot_sm)
    obtain ⟨δ₂, hδ₂_pos, _, hδ₂_gap⟩ :=
      exists_pos_gap_on_compact_bc hCrit₀_cpt hr_bot_sm.continuous (half_pos hηk_pos)
        (fun x hx hreq => hreg_bot k x hreq hx.2)
    have hK₁_cpt : IsCompact (r₁ ⁻¹' Set.Icc (slabCut k - η k) (slabCut k + η k)) :=
      isCompact_preimage_cappedTop_Icc hU hr_cont hr_prop (slabCut k - η k) (slabCut k + η k)
    let Crit₁ : Set Uopen :=
      (r₁ ⁻¹' Set.Icc (slabCut k - η k) (slabCut k + η k)) ∩ {v : Uopen | IsCriticalPt 4 r₁ v}
    have hCrit₁_cpt : IsCompact Crit₁ := hK₁_cpt.inter_right (isClosed_isCriticalPt hr₁_sm)
    obtain ⟨δ₃, hδ₃_pos, _, hδ₃_gap⟩ :=
      exists_pos_gap_on_compact_bc hCrit₁_cpt hr₁_sm.continuous (half_pos hηk_pos)
        (fun v hv hreq => hreg_top k v hreq hv.2)
    let d : ℝ := min (min δ₁ δ₂) δ₃
    have hd_pos : 0 < d := lt_min (lt_min hδ₁_pos hδ₂_pos) hδ₃_pos
    have hd_le : d ≤ η k / 2 := ((min_le_left _ _).trans (min_le_left _ _)).trans hδ₁_le
    refine ⟨d, hd_pos, hd_le, fun w hw_abs => ?_⟩
    have hw_Ioo : r_sm w.1 ∈ Set.Ioo (slabCut k - η k) (slabCut k + η k) := by
      have habs := abs_lt.mp hw_abs; exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    by_cases hw_col : w.1 ∈ V₀' ∪ V₁'
    · have hgfr0 : g_fr w = 0 :=
        productCometric_collar_orthogonal ρ hρ_sub hV₀'_open hV₁'_open hV₁'_O₁
          hf_collar hr_indep_bot hr_indep_top hf_int hr_int w hw_col
      have hreg_w : ¬ IsCriticalPt 5 (r_sm ∘ Subtype.val : CappedInterior U → ℝ) w := by
        rcases hw_col with hw0 | hw1
        · apply not_isCriticalPt_interior_of_bottom_collar hV₀'_open hr_indep_bot hr_int hw0
          intro hcrit₀
          have hr_eq : (r_sm ∘ cappedBottom U) w.1.1.1 = r_sm w.1 := (hr_indep_bot w.1 hw0).symm
          have hmem₀ : w.1.1.1 ∈ Crit₀ :=
            ⟨⟨by rw [hr_eq]; linarith [hw_Ioo.1], by rw [hr_eq]; linarith [hw_Ioo.2]⟩, hcrit₀⟩
          have hge := hδ₂_gap w.1.1.1 hmem₀
          rw [hr_eq] at hge
          have hd_le2 : d ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
          linarith
        · have hwU : w.1.1.1 ∈ U := (hV₁'_O₁ hw1).2
          apply not_isCriticalPt_interior_of_top_collar hU hV₁'_open hr_indep_top hr_int hw1 hwU
          intro hcrit₁
          have hr_eq : r₁ ⟨w.1.1.1, hwU⟩ = r_sm w.1 := (hr_indep_top w.1 hw1 hwU).symm
          have hmem₁ : (⟨w.1.1.1, hwU⟩ : Uopen) ∈ Crit₁ :=
            ⟨⟨by rw [hr_eq]; linarith [hw_Ioo.1], by rw [hr_eq]; linarith [hw_Ioo.2]⟩, hcrit₁⟩
          have hge := hδ₃_gap ⟨w.1.1.1, hwU⟩ hmem₁
          rw [hr_eq] at hge
          have hd_le3 : d ≤ δ₃ := min_le_right _ _
          linarith
      have hgrr_pos : 0 < g_rr w :=
        (productCometric_self_pos_iff ρ hρ_sub hr_int w).mpr hreg_w
      have hfb := hf_bounds w
      have hprod_pos : 0 < (1 / 4 : ℝ) * f w.1 * (1 - f w.1) * g_rr w := by
        have h1 : 0 < f w.1 * (1 - f w.1) := mul_pos hfb.1 (sub_pos.mpr hfb.2); nlinarith
      have hval := hXraw_r_eq w
      rw [hgfr0, mul_zero, zero_add] at hval
      constructor
      · rintro ⟨m, rfl⟩
        have hm2 : m + m = 2 * m := by ring
        rw [hm2] at hw_Ioo; rw [hval, hβ'_even m (r_sm w.1) hw_Ioo]
        have hLm : 0 < L (2 * m) := hL_pos (2 * m); nlinarith
      · rintro ⟨m, rfl⟩
        rw [hval, hβ'_odd m (r_sm w.1) hw_Ioo]
        have hLm : 0 < L (2 * m + 1) := hL_pos (2 * m + 1); nlinarith
    · have hwS : w ∈ S_int := ⟨hw_Ioo.1.le, hw_Ioo.2.le, hw_col⟩
      have hwNotBad : w ∉ Bad_int := fun hbad => by
        have hge : δ₁ ≤ |r_sm w.1 - slabCut k| := hδ₁_gap w hbad
        have hd_le1 : d ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
        linarith
      constructor
      · intro hev; by_contra hle; push Not at hle
        apply hwNotBad; dsimp [Bad_int]; rw [ite_eq_left hev]; exact ⟨hwS, hle⟩
      · intro hodd
        have hnot_ev : ¬ Even k := Nat.not_even_iff_odd.mpr hodd
        by_contra hge; push Not at hge
        apply hwNotBad; dsimp [Bad_int]; rw [ite_eq_right hnot_ev]; exact ⟨hwS, hge⟩
  choose δ_raw hδraw_pos hδraw_le hδraw_sign using hwall_collar
  obtain ⟨V₀_mid, C₀_big, hV₀m_open, hC₀b_closed, hM₀_V₀m, hV₀m_C₀b, hC₀b_V₀'⟩ :=
    exists_nested_collar_between_bc hU (isClosed_range_cappedBottom U) hV₀'_open hM₀_V₀'
  obtain ⟨V₁_mid, C₁_big, hV₁m_open, hC₁b_closed, hM₁_V₁m, hV₁m_C₁b, hC₁b_V₁'⟩ :=
    exists_nested_collar_between_bc hU (isClosed_range_cappedTop U) hV₁'_open hM₁_V₁'
  obtain ⟨V₀'', C₀_small, hV₀''_open, hC₀s_closed, hM₀_V₀'', hV₀''_C₀s, hC₀s_V₀m⟩ :=
    exists_nested_collar_between_bc hU (isClosed_range_cappedBottom U) hV₀m_open hM₀_V₀m
  obtain ⟨V₁'', C₁_small, hV₁''_open, hC₁s_closed, hM₁_V₁'', hV₁''_C₁s, hC₁s_V₁m⟩ :=
    exists_nested_collar_between_bc hU (isClosed_range_cappedTop U) hV₁m_open hM₁_V₁m
  have hband_locfin : ∀ (c : ℕ → ℝ), (∀ k, c k ≤ 1 / 16) →
      LocallyFinite (fun k : ℕ => {w : CappedInterior U | |r_sm w.1 - slabCut k| ≤ c k}) := by
    intro c hc w
    let W_w : Set (CappedInterior U) := {z : CappedInterior U | |r_sm z.1 - r_sm w.1| < 1 / 32}
    have hWw_open : IsOpen W_w :=
      isOpen_lt (continuous_abs.comp ((hr_cont.comp continuous_subtype_val).sub continuous_const))
        continuous_const
    refine ⟨W_w, hWw_open.mem_nhds (by change |r_sm w.1 - r_sm w.1| < 1 / 32; norm_num), ?_⟩
    have hsub : {k : ℕ | ({z : CappedInterior U | |r_sm z.1 - slabCut k| ≤ c k} ∩ W_w).Nonempty}.Subsingleton := by
      rintro j ⟨z₁, hz₁_b, hz₁_W⟩ k ⟨z₂, hz₂_b, hz₂_W⟩
      by_contra hne
      have hge := abs_sub_ge_quarter_of_step hslab_step hne
      have htri : |slabCut k - slabCut j| ≤
          |slabCut k - r_sm z₂.1| + |r_sm z₂.1 - r_sm w.1| +
            |r_sm w.1 - r_sm z₁.1| + |r_sm z₁.1 - slabCut j| := by
        have ha1 := abs_add_le
          ((slabCut k - r_sm z₂.1) + (r_sm z₂.1 - r_sm w.1) + (r_sm w.1 - r_sm z₁.1))
          (r_sm z₁.1 - slabCut j)
        have ha2 := abs_add_le
          ((slabCut k - r_sm z₂.1) + (r_sm z₂.1 - r_sm w.1))
          (r_sm w.1 - r_sm z₁.1)
        have ha3 := abs_add_le (slabCut k - r_sm z₂.1) (r_sm z₂.1 - r_sm w.1)
        have hEq : (slabCut k - r_sm z₂.1) + (r_sm z₂.1 - r_sm w.1) +
            (r_sm w.1 - r_sm z₁.1) + (r_sm z₁.1 - slabCut j) = slabCut k - slabCut j := by ring
        rw [hEq] at ha1; linarith
      rw [abs_sub_comm (slabCut k) (r_sm z₂.1), abs_sub_comm (r_sm w.1) (r_sm z₁.1)] at htri
      have h1 : |r_sm z₁.1 - slabCut j| ≤ c j := hz₁_b
      have h2 : |r_sm z₂.1 - slabCut k| ≤ c k := hz₂_b
      have h3 : |r_sm z₁.1 - r_sm w.1| < 1 / 32 := hz₁_W
      have h4 : |r_sm z₂.1 - r_sm w.1| < 1 / 32 := hz₂_W
      linarith [hc j, hc k]
    exact hsub.finite
  have hδraw_lt16 : ∀ k, δ_raw k ≤ 1 / 16 := fun k => by linarith [(hη_spec k).2, hδraw_le k]
  let U_reg : Set (CappedInterior U) :=
    (Subtype.val ⁻¹' (V₀' ∪ V₁')) ∪
      ⋃ k : ℕ, {w : CappedInterior U | |r_sm w.1 - slabCut k| < δ_raw k}
  have hUreg_open : IsOpen U_reg :=
    ((hV₀'_open.union hV₁'_open).preimage continuous_subtype_val).union
      (isOpen_iUnion fun k => isOpen_lt
        (continuous_abs.comp ((hr_cont.comp continuous_subtype_val).sub continuous_const))
        continuous_const)
  have hF_no_crit_Ureg : ∀ w ∈ U_reg, ¬ IsCriticalPt 5 (F ∘ Subtype.val : CappedInterior U → ℝ) w := by
    rintro w (hw_col | hw_wall)
    · exact not_isCriticalPt_oscillatingCobordismFun_collar hV₀'_open hV₁'_open hV₁'_O₁
        hf_collar hf_bounds hf_int hr_int hr_indep_bot hr_indep_top hβ_cd hβ_Icc w hw_col
    · rcases Set.mem_iUnion.mp hw_wall with ⟨k, hwk⟩
      intro hcrit
      have hlie0 : X_raw.lieDeriv (r_sm ∘ Subtype.val) w = 0 := by
        change productCometric ρ hρ_sub (F ∘ Subtype.val) hF_int (r_sm ∘ Subtype.val) w = 0
        rw [productCometric_eq_finsum ρ hρ_sub hF_int hr_int w]
        have hzero : ∀ i : CappedInterior U,
            (if w ∈ (chartAt (Euc 5) i).source then
              ρ i w * inner ℝ (eucGrad ((F ∘ Subtype.val) ∘ (chartAt (Euc 5) i).symm) (chartAt (Euc 5) i w))
                (eucGrad ((r_sm ∘ Subtype.val) ∘ (chartAt (Euc 5) i).symm) (chartAt (Euc 5) i w))
            else 0) = 0 := by
          intro i
          split_ifs with hw_src
          · have hfd0 : fderiv ℝ ((F ∘ Subtype.val) ∘ (chartAt (Euc 5) i).symm)
                (chartAt (Euc 5) i w) = 0 :=
              (isCriticalPt_iff_chart (IsManifold.chart_mem_maximalAtlas i) hw_src
                ((hF_int w).of_le (by norm_num))).mp hcrit
            have hg0 : eucGrad ((F ∘ Subtype.val) ∘ (chartAt (Euc 5) i).symm)
                (chartAt (Euc 5) i w) = 0 := (eucGrad_eq_zero_iff _ _).mpr hfd0
            rw [hg0, inner_zero_left, mul_zero]
          · rfl
        rw [show (fun i : CappedInterior U =>
            if w ∈ (chartAt (Euc 5) i).source then
              ρ i w * inner ℝ (eucGrad ((F ∘ Subtype.val) ∘ (chartAt (Euc 5) i).symm) (chartAt (Euc 5) i w))
                (eucGrad ((r_sm ∘ Subtype.val) ∘ (chartAt (Euc 5) i).symm) (chartAt (Euc 5) i w))
            else 0) = fun _ => 0 from funext hzero, finsum_zero]
      rcases Nat.even_or_odd k with hev | hodd
      · linarith [(hδraw_sign k w hwk).1 hev]
      · linarith [(hδraw_sign k w hwk).2 hodd]
  let C_lock_big : Set (CappedInterior U) :=
    (Subtype.val ⁻¹' (C₀_big ∪ C₁_big)) ∪
      ⋃ k : ℕ, {w : CappedInterior U | |r_sm w.1 - slabCut k| ≤ 3 * δ_raw k / 4}
  let U_lock : Set (CappedInterior U) :=
    (Subtype.val ⁻¹' (V₀_mid ∪ V₁_mid)) ∪
      ⋃ k : ℕ, {w : CappedInterior U | |r_sm w.1 - slabCut k| < 3 * δ_raw k / 4}
  let C_lock_small : Set (CappedInterior U) :=
    (Subtype.val ⁻¹' (C₀_small ∪ C₁_small)) ∪
      ⋃ k : ℕ, {w : CappedInterior U | |r_sm w.1 - slabCut k| ≤ δ_raw k / 2}
  have hClock_big_closed : IsClosed C_lock_big :=
    ((hC₀b_closed.union hC₁b_closed).preimage continuous_subtype_val).union
      ((hband_locfin (fun k => 3 * δ_raw k / 4) (fun k => by linarith [hδraw_lt16 k])).isClosed_iUnion
        fun k => isClosed_le
          (continuous_abs.comp ((hr_cont.comp continuous_subtype_val).sub continuous_const))
          continuous_const)
  have hUlock_open : IsOpen U_lock :=
    ((hV₀m_open.union hV₁m_open).preimage continuous_subtype_val).union
      (isOpen_iUnion fun k => isOpen_lt
        (continuous_abs.comp ((hr_cont.comp continuous_subtype_val).sub continuous_const))
        continuous_const)
  have hClock_small_closed : IsClosed C_lock_small :=
    ((hC₀s_closed.union hC₁s_closed).preimage continuous_subtype_val).union
      ((hband_locfin (fun k => δ_raw k / 2) (fun k => by linarith [hδraw_lt16 k])).isClosed_iUnion
        fun k => isClosed_le
          (continuous_abs.comp ((hr_cont.comp continuous_subtype_val).sub continuous_const))
          continuous_const)
  have hCbig_Ureg : C_lock_big ⊆ U_reg := by
    rintro w (hw | hw)
    · exact Or.inl (Set.union_subset_union hC₀b_V₀' hC₁b_V₁' hw)
    · rcases Set.mem_iUnion.mp hw with ⟨k, hwk⟩
      have hwk' : |r_sm w.1 - slabCut k| ≤ 3 * δ_raw k / 4 := hwk
      exact Or.inr (Set.mem_iUnion.mpr ⟨k, show |r_sm w.1 - slabCut k| < δ_raw k by linarith [hδraw_pos k]⟩)
  have hUlock_Cbig : U_lock ⊆ C_lock_big := by
    rintro w (hw | hw)
    · exact Or.inl (Set.union_subset_union hV₀m_C₀b hV₁m_C₁b hw)
    · rcases Set.mem_iUnion.mp hw with ⟨k, hwk⟩
      have hwk' : |r_sm w.1 - slabCut k| < 3 * δ_raw k / 4 := hwk
      exact Or.inr (Set.mem_iUnion.mpr ⟨k, show |r_sm w.1 - slabCut k| ≤ 3 * δ_raw k / 4 from le_of_lt hwk'⟩)
  have hCsmall_Ulock : C_lock_small ⊆ U_lock := by
    rintro w (hw | hw)
    · exact Or.inl (Set.union_subset_union hC₀s_V₀m hC₁s_V₁m hw)
    · rcases Set.mem_iUnion.mp hw with ⟨k, hwk⟩
      have hwk' : |r_sm w.1 - slabCut k| ≤ δ_raw k / 2 := hwk
      exact Or.inr (Set.mem_iUnion.mpr ⟨k, show |r_sm w.1 - slabCut k| < 3 * δ_raw k / 4 by linarith [hδraw_pos k]⟩)
  let ε₁ : CappedInterior U → ℝ := fun w => min (1 / 64 : ℝ) (min (F w.1 / 4) ((1 - F w.1) / 4))
  have hε₁_cont : Continuous ε₁ :=
    continuous_const.min
      (((hF_int.continuous.div_const 4)).min ((continuous_const.sub hF_int.continuous).div_const 4))
  have hε₁_pos : ∀ w : CappedInterior U, 0 < ε₁ w := fun w => by
    have hb : 0 < F w.1 ∧ F w.1 < 1 := oscillatingCobordismFun_int_bounds hf_bounds hβ_Icc w
    exact lt_min (by norm_num) (lt_min (by linarith [hb.1]) (by linarith [hb.2]))
  obtain ⟨g₁, hg₁_sm, hg₁_morse, hg₁_eq, hg₁_close⟩ :=
    exists_morse_approx_manifold hF_int hClock_big_closed hUreg_open hCbig_Ureg
      (fun w hw hc => False.elim (hF_no_crit_Ureg w hw hc)) hε₁_cont hε₁_pos
  have hg₁_bounds : ∀ w : CappedInterior U, 0 < g₁ w ∧ g₁ w < 1 := fun w => by
    have hb : 0 < F w.1 ∧ F w.1 < 1 := oscillatingCobordismFun_int_bounds hf_bounds hβ_Icc w
    have hcl : -(ε₁ w) < g₁ w - F w.1 ∧ g₁ w - F w.1 < ε₁ w := abs_lt.mp (hg₁_close w)
    have hle1 : ε₁ w ≤ F w.1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hle2 : ε₁ w ≤ (1 - F w.1) / 4 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hcl.1, hb.1], by linarith [hcl.2, hb.2]⟩
  have hg₁_reg_small : ∀ w ∈ C_lock_small, ¬ IsCriticalPt 5 g₁ w := by
    intro w hw
    have hev : g₁ =ᶠ[𝓝 w] (F ∘ Subtype.val : CappedInterior U → ℝ) := by
      filter_upwards [hUlock_open.mem_nhds (hCsmall_Ulock hw)] with z hz
      exact hg₁_eq (hUlock_Cbig hz)
    have hmf := mfderivReal_congr_of_eventuallyEq (n := 5) hev
    intro hc
    apply hF_no_crit_Ureg w (hCbig_Ureg (hUlock_Cbig (hCsmall_Ulock hw)))
    rw [← mfderivReal_eq_zero_iff, ← hmf, mfderivReal_eq_zero_iff]; exact hc
  let ε₂ : CappedInterior U → ℝ := fun w => min (1 / 64 : ℝ) (min (g₁ w / 2) ((1 - g₁ w) / 2))
  have hε₂_cont : Continuous ε₂ :=
    continuous_const.min
      ((hg₁_sm.continuous.div_const 2).min ((continuous_const.sub hg₁_sm.continuous).div_const 2))
  have hε₂_pos : ∀ w : CappedInterior U, 0 < ε₂ w := fun w => by
    have hb := hg₁_bounds w
    exact lt_min (by norm_num) (lt_min (by linarith [hb.1]) (by linarith [hb.2]))
  obtain ⟨g₂, hg₂_sm, hg₂_morse, _, hg₂_eq, hg₂_close, hg₂_inj⟩ :=
    exists_morse_distinct_critical_values_rel hg₁_sm hg₁_morse hClock_small_closed
      hg₁_reg_small hε₂_cont hε₂_pos
  let F_morse : CappedCylinder U → ℝ := fun w =>
    if hw : w ∈ CappedInterior U then g₂ ⟨w, hw⟩ else F w
  have hFmorse_int_eq : (F_morse ∘ Subtype.val : CappedInterior U → ℝ) = g₂ := by
    funext w; simp [F_morse, w.2]
  have hFmorse_eq_F_on_small : ∀ w : CappedInterior U, w ∈ C_lock_small → g₂ w = F w.1 :=
    fun w hw => (hg₂_eq hw).trans (hg₁_eq (hUlock_Cbig (hCsmall_Ulock hw)))
  have hFmorse_eq_F_collar : ∀ w ∈ V₀'' ∪ V₁'', F_morse w = F w := by
    intro w hw; dsimp [F_morse]
    split_ifs with hint
    · exact hFmorse_eq_F_on_small ⟨w, hint⟩ (Or.inl (Set.union_subset_union hV₀''_C₀s hV₁''_C₁s hw))
    · rfl
  have hFmorse_cyl : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ F_morse := by
    refine contMDiff_cappedCylinder_of_interior_and_collar hU (hV₀''_open.union hV₁''_open)
      (Set.union_subset_union hM₀_V₀'' hM₁_V₁'') ?_ (by rwa [hFmorse_int_eq])
    exact hF_cyl.contMDiffOn.congr fun w hw => hFmorse_eq_F_collar w hw
  have hFmorse_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞
      (F_morse ∘ Subtype.val : CappedInterior U → ℝ) := by rwa [hFmorse_int_eq]
  have hFmorse_bounds : ∀ w : CappedInterior U, 0 < F_morse w.1 ∧ F_morse w.1 < 1 := fun w => by
    change 0 < (F_morse ∘ Subtype.val) w ∧ (F_morse ∘ Subtype.val) w < 1
    rw [hFmorse_int_eq]
    have hb := hg₁_bounds w
    have hcl := abs_lt.mp (hg₂_close w)
    have hle1 : ε₂ w ≤ g₁ w / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hle2 : ε₂ w ≤ (1 - g₁ w) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hcl.1], by linarith [hcl.2]⟩
  have hFmorse_reg_collar : ∀ w : CappedInterior U, w.1 ∈ V₀'' ∪ V₁'' →
      ¬ IsCriticalPt 5 (F_morse ∘ Subtype.val : CappedInterior U → ℝ) w := by
    intro w hw; rw [hFmorse_int_eq]
    have hev : g₂ =ᶠ[𝓝 w] (F ∘ Subtype.val : CappedInterior U → ℝ) := by
      filter_upwards [((hV₀''_open.union hV₁''_open).preimage continuous_subtype_val).mem_nhds hw]
        with z hz
      exact hFmorse_eq_F_on_small z (Or.inl (Set.union_subset_union hV₀''_C₀s hV₁''_C₁s hz))
    have hmf := mfderivReal_congr_of_eventuallyEq (n := 5) hev
    intro hc
    apply hF_no_crit_Ureg w (hCbig_Ureg (hUlock_Cbig (hCsmall_Ulock
      (Or.inl (Set.union_subset_union hV₀''_C₀s hV₁''_C₁s hw)))))
    rw [← mfderivReal_eq_zero_iff, ← hmf, mfderivReal_eq_zero_iff]; exact hc
  have hFmorse_crit_fin : ∀ k : ℕ,
      {w : CappedInterior U | IsCriticalPt 5 (F_morse ∘ Subtype.val) w ∧
        r_sm w.1 ≤ slabCut k}.Finite := by
    intro k
    have hK_cpt : IsCompact {w : CappedInterior U | w.1 ∉ V₀'' ∪ V₁'' ∧ r_sm w.1 ≤ slabCut k} := by
      have hdiff_cpt : IsCompact (r_sm ⁻¹' Set.Iic (slabCut k) \ (V₀'' ∪ V₁'')) :=
        (hsub_cpt k).diff (hV₀''_open.union hV₁''_open)
      rw [Topology.IsInducing.subtypeVal'.isCompact_iff]
      have himg : (Subtype.val : CappedInterior U → CappedCylinder U) ''
          {w : CappedInterior U | w.1 ∉ V₀'' ∪ V₁'' ∧ r_sm w.1 ≤ slabCut k} =
          r_sm ⁻¹' Set.Iic (slabCut k) \ (V₀'' ∪ V₁'') := by
        ext z; constructor
        · rintro ⟨w, ⟨h1, h2⟩, rfl⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩
          have hz_int : z ∈ CappedInterior U := by
            rw [cappedInterior_eq_compl_ends]
            intro hm; exact h2 (Set.union_subset_union hM₀_V₀'' hM₁_V₁'' hm)
          exact ⟨⟨z, hz_int⟩, ⟨h2, h1⟩, rfl⟩
      rw [himg]; exact hdiff_cpt
    have hmorse_K : IsManifoldMorseOn 5 (F_morse ∘ Subtype.val : CappedInterior U → ℝ)
        {w : CappedInterior U | w.1 ∉ V₀'' ∪ V₁'' ∧ r_sm w.1 ≤ slabCut k} := by
      rw [hFmorse_int_eq]; exact hg₂_morse.mono (Set.subset_univ _)
    refine (criticalPoints_inter_compact_finite (hFmorse_int.of_le (by norm_num))
      hK_cpt hmorse_K).subset ?_
    rintro w ⟨hc, hrle⟩; exact ⟨⟨fun hw_col => hFmorse_reg_collar w hw_col hc, hrle⟩, hc⟩
  let X_trap : SmoothVectorField 5 (CappedInterior U) :=
    productChartGradVF ρ hρ_sub (F_morse ∘ Subtype.val) hFmorse_int
  let δ_wall : ℕ → ℝ := fun k => δ_raw k / 2
  have hδwall_pos : ∀ k, 0 < δ_wall k := fun k => half_pos (hδraw_pos k)
  have hXtrap_eq_raw_wall : ∀ (k : ℕ) (w : CappedInterior U),
      |r_sm w.1 - slabCut k| < δ_wall k →
      X_trap.lieDeriv (r_sm ∘ Subtype.val) w = X_raw.lieDeriv (r_sm ∘ Subtype.val) w := by
    intro k w hwk
    have hopen : IsOpen {z : CappedInterior U | |r_sm z.1 - slabCut k| < δ_wall k} :=
      isOpen_lt (continuous_abs.comp ((hr_cont.comp continuous_subtype_val).sub continuous_const))
        continuous_const
    have hev : (F_morse ∘ Subtype.val : CappedInterior U → ℝ) =ᶠ[𝓝 w]
        (F ∘ Subtype.val : CappedInterior U → ℝ) := by
      filter_upwards [hopen.mem_nhds hwk] with z hz
      change (F_morse ∘ Subtype.val) z = F z.1
      rw [hFmorse_int_eq]
      exact hFmorse_eq_F_on_small z (Or.inr (Set.mem_iUnion.mpr ⟨k, le_of_lt hz⟩))
    have hXeq : X_trap.toFun w = X_raw.toFun w :=
      productChartGradVF_eq_of_eventuallyEq ρ hρ_sub hFmorse_int hF_int hev
    unfold SmoothVectorField.lieDeriv; rw [hXeq]
  have hwall_even : ∀ (k : ℕ) (w : CappedInterior U),
      |r_sm w.1 - slabCut (2 * k)| < δ_wall (2 * k) →
      0 < X_trap.lieDeriv (r_sm ∘ Subtype.val) w := fun k w hwk => by
    rw [hXtrap_eq_raw_wall (2 * k) w hwk]
    exact (hδraw_sign (2 * k) w (lt_trans hwk (half_lt_self (hδraw_pos (2 * k))))).1 ⟨k, by ring⟩
  have hwall_odd : ∀ (k : ℕ) (w : CappedInterior U),
      |r_sm w.1 - slabCut (2 * k + 1)| < δ_wall (2 * k + 1) →
      X_trap.lieDeriv (r_sm ∘ Subtype.val) w < 0 := fun k w hwk => by
    rw [hXtrap_eq_raw_wall (2 * k + 1) w hwk]
    exact (hδraw_sign (2 * k + 1) w (lt_trans hwk (half_lt_self (hδraw_pos (2 * k + 1))))).2 ⟨k, rfl⟩
  have hV₀''_V₀' : V₀'' ⊆ V₀' := (hV₀''_C₀s.trans hC₀s_V₀m).trans (hV₀m_C₀b.trans hC₀b_V₀')
  have hV₁''_V₁' : V₁'' ⊆ V₁' := (hV₁''_C₁s.trans hC₁s_V₁m).trans (hV₁m_C₁b.trans hC₁b_V₁')
  refine ⟨r_sm, slabCut, F_morse, V₀'', V₁'', β, X_trap, δ_wall,
    hr_cont, hr_int, hr_close, hr_prop, hslab_mono, hslab_Ioo, hslab_step,
    hFmorse_cyl.continuous, hFmorse_int, hV₀''_open, hV₁''_open, hV₀₁'_disj.mono hV₀''_V₀' hV₁''_V₁',
    hM₀_V₀'', hM₁_V₁'', hV₁''_V₁'.trans hV₁'_O₁, hβ_cd, hβ_bound, ?_, ?_, ?_, hr_bot_sm, hr₁_sm,
    fun x => by rw [hFmorse_eq_F_collar _ (Or.inl (hM₀_V₀'' ⟨x, rfl⟩))]; exact oscillatingCobordismFun_bot hf_bot x,
    fun u => by rw [hFmorse_eq_F_collar _ (Or.inr (hM₁_V₁'' ⟨u, rfl⟩))]; exact oscillatingCobordismFun_top hf_top u,
    hFmorse_bounds, by rwa [hFmorse_int_eq], by rwa [hFmorse_int_eq], hFmorse_crit_fin,
    hδwall_pos,
    fun w => productCometric_self_nonneg ρ hρ_sub hFmorse_int w,
    fun w => productCometric_self_pos_iff ρ hρ_sub hFmorse_int w,
    hwall_even, hwall_odd⟩
  · intro w hw
    rw [hFmorse_eq_F_collar w hw]
    unfold F oscillatingCobordismFun
    rw [hf_collar w (Set.union_subset_union hV₀''_V₀' hV₁''_V₁' hw)]
  · exact fun w hw => hr_indep_bot w (hV₀''_V₀' hw)
  · exact fun w hw hwU => hr_indep_top w (hV₁''_V₁' hw) hwU

/-! #### Collar-Preserving 12-Pass Wall-Trapped Self-Indexing -/

private def revEuc5BC : Euc 5 ≃L[ℝ] Euc 5 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => WithLp.toLp 2 fun i : Fin 5 => y (Fin.rev i)
      invFun := fun y => WithLp.toLp 2 fun i : Fin 5 => y (Fin.rev i)
      left_inv := fun y => by ext i; change y (Fin.rev (Fin.rev i)) = y i; rw [Fin.rev_rev]
      right_inv := fun y => by ext i; change y (Fin.rev (Fin.rev i)) = y i; rw [Fin.rev_rev]
      map_add' := fun _ _ => by ext i; rfl
      map_smul' := fun _ _ => by ext i; rfl }

private lemma morseQuad_revEuc5BC {k : ℕ} (hk : k ≤ 5) (y : Euc 5) :
    morseQuad (5 - k) 5 (revEuc5BC y) = -(morseQuad k 5 y) := by
  rw [morseQuad_eq_pos_sub_neg, morseQuad_eq_pos_sub_neg]
  have h1 : posNormSq (5 - k) 5 (revEuc5BC y) = negNormSq k 5 y := by
    refine Finset.sum_bij (fun i _ => Fin.rev i)
      (fun i hi => by rw [Finset.mem_filter] at hi ⊢; refine ⟨Finset.mem_univ _, ?_⟩; rw [Fin.val_rev]; omega)
      (fun _ _ _ _ h => Fin.rev_injective h)
      (fun j hj => by
        rw [Finset.mem_filter] at hj
        refine ⟨Fin.rev j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.rev_rev j⟩
        rw [Fin.val_rev]; omega)
      (fun _ _ => rfl)
  have h2 : negNormSq (5 - k) 5 (revEuc5BC y) = posNormSq k 5 y := by
    refine Finset.sum_bij (fun i _ => Fin.rev i)
      (fun i hi => by rw [Finset.mem_filter] at hi ⊢; refine ⟨Finset.mem_univ _, ?_⟩; rw [Fin.val_rev]; omega)
      (fun _ _ _ _ h => Fin.rev_injective h)
      (fun j hj => by
        rw [Finset.mem_filter] at hj
        refine ⟨Fin.rev j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.rev_rev j⟩
        rw [Fin.val_rev]; omega)
      (fun _ _ => rfl)
  rw [h1, h2]; ring

private lemma neg_vf_lieDeriv_neg_bc
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    (X : SmoothVectorField 5 M) {g : M → ℝ}
    (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g) (x : M) :
    X.neg.lieDeriv (fun y => -g y) x = X.lieDeriv g x := by
  have hneg_lie : X.neg.lieDeriv (fun y => -g y) x = -(X.lieDeriv (fun y => -g y) x) := by
    unfold SmoothVectorField.neg; rw [SmoothVectorField.lieDeriv_smul]; ring
  rw [hneg_lie]
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc 5)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ)) x
    (f := g) (g := fun t : ℝ => -t)
    (mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_id.neg)
    ((hg x).mdifferentiableAt (by simp))
  have hneg_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (g x) = fderiv ℝ (fun t : ℝ => -t) (g x) := by
    have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (g x) :=
      mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_id.neg
    ext; simp [mfderiv, hm, writtenInExtChartAt, extChartAt, fderivWithin_univ]; rfl
  have h1 : (mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ((fun t : ℝ => -t) ∘ g) x (X.toFun x) : ℝ) =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (g x)
        ((mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) g x) (X.toFun x)) : ℝ) :=
    congrArg (fun L => (L (X.toFun x) : ℝ)) hcomp
  have h2 : fderiv ℝ (fun t : ℝ => -t) (g x) (mfderivReal 5 g x (X.toFun x)) =
      -(mfderivReal 5 g x (X.toFun x)) := by
    have hd : HasDerivAt (fun t : ℝ => -t) (-1) (g x) := (hasDerivAt_id (g x)).neg
    rw [hd.hasFDerivAt.fderiv]; simp
  have hmf : mfderivReal 5 (fun y => -g y) x (X.toFun x) =
      -(mfderivReal 5 g x (X.toFun x)) :=
    h1.trans ((congrArg (fun L => (L ((mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) g x) (X.toFun x)) : ℝ)) hneg_d).trans h2)
  change -(mfderivReal 5 (fun y => -g y) x (X.toFun x)) = mfderivReal 5 g x (X.toFun x)
  rw [hmf, neg_neg]

private lemma restrict_morse_chart_of_eventuallyEq_add_bc
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {g g' : M → ℝ} {p : M} {c : ℝ} {k : ℕ}
    {φ : OpenPartialHomeomorph M (Euc 5)}
    (hp_src : p ∈ φ.source) (hφp : φ p = 0)
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source)
    (hφs_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target)
    (hquad : ∀ y ∈ φ.target, g (φ.symm y) = g p + morseQuad k 5 y)
    (hev : g' =ᶠ[𝓝 p] fun x => g x + c) :
    ∃ φ' : OpenPartialHomeomorph M (Euc 5),
      p ∈ φ'.source ∧ φ' p = 0 ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ' φ'.source ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ'.symm φ'.target ∧
      (∀ y ∈ φ'.target, g' (φ'.symm y) = g' p + morseQuad k 5 y) := by
  obtain ⟨U_e, hU_sub, hU_open, hp_U⟩ := mem_nhds_iff.mp hev
  let V : Set M := φ.source ∩ U_e
  have hV_open : IsOpen V := φ.open_source.inter hU_open
  let φ' : OpenPartialHomeomorph M (Euc 5) := φ.restrOpen V hV_open
  have hsrc : φ'.source = V := Set.inter_eq_right.mpr Set.inter_subset_left
  have hp_src' : p ∈ φ'.source := by rw [hsrc]; exact ⟨hp_src, hp_U⟩
  have hsrc_sub : φ'.source ⊆ φ.source := by rw [hsrc]; exact Set.inter_subset_left
  have htgt_sub : φ'.target ⊆ φ.target := fun _ hy => hy.1
  have hgp' : g' p = g p + c := hU_sub hp_U
  refine ⟨φ', hp_src', hφp, hφ_sm.mono hsrc_sub, hφs_sm.mono htgt_sub, fun y hy => ?_⟩
  have h1 : φ'.symm y ∈ φ'.source := φ'.map_target hy
  rw [hsrc] at h1
  have hge : g' (φ.symm y) = g (φ.symm y) + c := hU_sub h1.2
  change g' (φ.symm y) = g' p + morseQuad k 5 y
  rw [hge, hquad y (htgt_sub hy), hgp']; ring

private lemma isCriticalPt_and_isMorse_affine_bc
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {a b : ℝ} (ha : a ≠ 0) :
    (∀ x : M, IsCriticalPt 5 (fun z => a * g z + b) x ↔ IsCriticalPt 5 g x) ∧
    (IsMorse 5 g → IsMorse 5 (fun z => a * g z + b)) := by
  have hg_aff : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (fun z => a * g z + b) :=
    (contMDiff_const.mul hg).add contMDiff_const
  have hloc_cd : ∀ x : M, ContDiffOn ℝ ∞ (localRep 5 g x) (chartAt (Euc 5) x).target := fun x =>
    contDiffOn_comp_chart_symm le_rfl (IsManifold.subset_maximalAtlas (chart_mem_atlas (Euc 5) x)) hg
  have hloc_fd : ∀ x : M,
      fderiv ℝ (localRep 5 (fun z => a * g z + b) x) =ᶠ[𝓝 (extChartAt (𝓘(ℝ, Euc 5)) x x)]
        fun y => a • fderiv ℝ (localRep 5 g x) y := fun x => by
    have hmem : extChartAt (𝓘(ℝ, Euc 5)) x x ∈ (chartAt (Euc 5) x).target :=
      (chartAt (Euc 5) x).map_source (mem_chart_source (Euc 5) x)
    filter_upwards [(chartAt (Euc 5) x).open_target.mem_nhds hmem] with y hy
    have hdiff : DifferentiableAt ℝ (localRep 5 g x) y :=
      ((hloc_cd x).contDiffAt ((chartAt (Euc 5) x).open_target.mem_nhds hy)).differentiableAt (by simp)
    have hEq : localRep 5 (fun z => a * g z + b) x = fun z => a * localRep 5 g x z + b := rfl
    rw [hEq, fderiv_add_const, fderiv_const_mul hdiff]
  have hcrit : ∀ x : M, IsCriticalPt 5 (fun z => a * g z + b) x ↔ IsCriticalPt 5 g x := fun x => by
    rw [isCriticalPt_iff_localRep ((hg_aff x).mdifferentiableAt (by simp)),
      isCriticalPt_iff_localRep ((hg x).mdifferentiableAt (by simp)),
      (hloc_fd x).eq_of_nhds, smul_eq_zero]
    simp [ha]
  refine ⟨hcrit, fun hmorse x _ hcx => ?_⟩
  have hcx_g : IsCriticalPt 5 g x := (hcrit x).mp hcx
  have hnd := hmorse x (Set.mem_univ _) hcx_g
  refine ⟨hcx, ?_⟩
  have hmem : extChartAt (𝓘(ℝ, Euc 5)) x x ∈ (chartAt (Euc 5) x).target :=
    (chartAt (Euc 5) x).map_source (mem_chart_source (Euc 5) x)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (localRep 5 g x)) (extChartAt (𝓘(ℝ, Euc 5)) x x) := by
    have h1 := (hloc_cd x).fderiv_of_isOpen (chartAt (Euc 5) x).open_target (m := 1) (by simp)
    exact (h1.contDiffAt ((chartAt (Euc 5) x).open_target.mem_nhds hmem)).differentiableAt (by simp)
  rw [(hloc_fd x).fderiv_eq, fderiv_fun_const_smul hfd_diff]
  constructor
  · intro u v huv
    apply hnd.2.1
    change a • fderiv ℝ (fderiv ℝ (localRep 5 g x)) (extChartAt (𝓘(ℝ, Euc 5)) x x) u =
      a • fderiv ℝ (fderiv ℝ (localRep 5 g x)) (extChartAt (𝓘(ℝ, Euc 5)) x x) v at huv
    exact smul_right_injective _ ha huv
  · intro w
    obtain ⟨u, hu⟩ := hnd.2.2 (a⁻¹ • w)
    refine ⟨u, ?_⟩
    change a • fderiv ℝ (fderiv ℝ (localRep 5 g x)) (extChartAt (𝓘(ℝ, Euc 5)) x x) u = w
    rw [hu, smul_smul, mul_inv_cancel₀ ha, one_smul]

private structure WallTrappedMorseStateBC
    {U : Set P} (r_sm : CappedCylinder U → ℝ) (slabCut δ_wall : ℕ → ℝ)
    (A_bot B_top : ℝ) (s : Bool)
    (critSet : Set (CappedInterior U)) (critIdx : CappedInterior U → Fin 6) where
  F : CappedCylinder U → ℝ
  X : SmoothVectorField 5 (CappedInterior U)
  F_cont : Continuous F
  F_bot : ∀ x : P, F (cappedBottom U x) ≤ A_bot ∨ B_top ≤ F (cappedBottom U x)
  F_top : ∀ u : U, F (cappedTop U u) ≤ A_bot ∨ B_top ≤ F (cappedTop U u)
  F_int_bounds : ∀ w : CappedInterior U, A_bot < F w.1 ∧ F w.1 < B_top
  g_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (F ∘ Subtype.val : CappedInterior U → ℝ)
  g_morse : IsMorse 5 (F ∘ Subtype.val : CappedInterior U → ℝ)
  crit_eq : {w : CappedInterior U | IsCriticalPt 5 (F ∘ Subtype.val) w} = critSet
  chart_ex : ∀ p ∈ critSet, ∃ φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5),
    p ∈ φ.source ∧ φ p = 0 ∧
    ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
    ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
    ∀ y ∈ φ.target, F (φ.symm y).1 = F p.1 + morseQuad (critIdx p).1 5 y
  inj_B5 : ∀ m : ℕ, Set.InjOn (F ∘ Subtype.val) (critSet ∩ slabB5 r_sm slabCut m)
  X_nn : ∀ w, 0 ≤ X.lieDeriv (F ∘ Subtype.val) w
  X_pos : ∀ w, 0 < X.lieDeriv (F ∘ Subtype.val) w ↔ ¬ IsCriticalPt 5 (F ∘ Subtype.val) w
  X_walls : HasAlternatingWallSigns r_sm slabCut δ_wall s X

private def WallTrappedMorseStateBC.neg
    {U : Set P} {r_sm : CappedCylinder U → ℝ} {slabCut δ_wall : ℕ → ℝ}
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (st : WallTrappedMorseStateBC r_sm slabCut δ_wall A_bot B_top s critSet critIdx) :
    WallTrappedMorseStateBC r_sm slabCut δ_wall (-B_top) (-A_bot) (!s) critSet
      (fun w => ⟨5 - (critIdx w).1, by omega⟩) := by
  have hneg_eq : (fun z : CappedCylinder U => -st.F z) ∘ Subtype.val =
      fun w : CappedInterior U => (-1 : ℝ) * (st.F ∘ Subtype.val) w + 0 := by
    funext w; simp
  have haff := isCriticalPt_and_isMorse_affine_bc st.g_sm (a := -1) (b := 0) (by norm_num)
  have hcrit_iff : ∀ w, IsCriticalPt 5 ((fun z => -st.F z) ∘ Subtype.val) w ↔
      IsCriticalPt 5 (st.F ∘ Subtype.val) w := fun w => by rw [hneg_eq]; exact haff.1 w
  refine {
    F := fun z => -st.F z
    X := st.X.neg
    F_cont := st.F_cont.neg
    F_bot := fun x => by rcases st.F_bot x with h | h <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
    F_top := fun u => by rcases st.F_top u with h | h <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
    F_int_bounds := fun w => ⟨by linarith [(st.F_int_bounds w).2], by linarith [(st.F_int_bounds w).1]⟩
    g_sm := st.g_sm.neg
    g_morse := by rw [hneg_eq]; exact haff.2 st.g_morse
    crit_eq := by ext w; simp only [Set.mem_ofPred_eq, hcrit_iff]; exact Set.ext_iff.mp st.crit_eq w
    chart_ex := fun p hp => by
      obtain ⟨φ, hp_src, hφp, hφ_sm, hφs_sm, hquad⟩ := st.chart_ex p hp
      let φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5) := φ.transHomeomorph revEuc5BC.toHomeomorph
      refine ⟨φ', hp_src, by change revEuc5BC (φ p) = 0; rw [hφp, map_zero],
        revEuc5BC.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn hφ_sm,
        hφs_sm.comp (revEuc5BC.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn) (fun y hy => hy),
        fun y hy => ?_⟩
      change -st.F (φ.symm (revEuc5BC.symm y)).1 = -st.F p.1 + morseQuad (5 - (critIdx p).1) 5 y
      have hq := hquad (revEuc5BC.symm y) hy
      have hr := morseQuad_revEuc5BC (Nat.le_of_lt_succ (critIdx p).2) (revEuc5BC.symm y)
      rw [revEuc5BC.apply_symm_apply y] at hr
      linarith
    inj_B5 := fun m p hp q hq hEq => st.inj_B5 m hp hq
      (by change st.F p.1 = st.F q.1; change -st.F p.1 = -st.F q.1 at hEq; linarith)
    X_nn := fun w => by
      have hlie := neg_vf_lieDeriv_neg_bc st.X st.g_sm w
      change 0 ≤ st.X.neg.lieDeriv (fun z => -(st.F ∘ Subtype.val) z) w
      rw [hlie]; exact st.X_nn w
    X_pos := fun w => by
      have hlie := neg_vf_lieDeriv_neg_bc st.X st.g_sm w
      rw [hcrit_iff w]
      change 0 < st.X.neg.lieDeriv (fun z => -(st.F ∘ Subtype.val) z) w ↔ _
      rw [hlie]; exact st.X_pos w
    X_walls := st.X_walls.neg }

private def WallTrappedMorseStateBC.unneg
    {U : Set P} {r_sm : CappedCylinder U → ℝ} {slabCut δ_wall : ℕ → ℝ}
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (st : WallTrappedMorseStateBC r_sm slabCut δ_wall (-B_top) (-A_bot) (!s) critSet
      (fun w => ⟨5 - (critIdx w).1, by omega⟩)) :
    WallTrappedMorseStateBC r_sm slabCut δ_wall A_bot B_top s critSet critIdx := by
  let st2 := st.neg
  have hs : (!(!s)) = s := Bool.not_not s
  have hAb : -(-A_bot) = A_bot := neg_neg A_bot
  have hBt : -(-B_top) = B_top := neg_neg B_top
  refine {
    F := st2.F
    X := st2.X
    F_cont := st2.F_cont
    F_bot := fun x => by simpa [hAb, hBt] using st2.F_bot x
    F_top := fun u => by simpa [hAb, hBt] using st2.F_top u
    F_int_bounds := fun w => by simpa [hAb, hBt] using st2.F_int_bounds w
    g_sm := st2.g_sm
    g_morse := st2.g_morse
    crit_eq := st2.crit_eq
    chart_ex := fun p hp => by
      obtain ⟨φ, h1, h2, h3, h4, h5⟩ := st2.chart_ex p hp
      have hidx : 5 - (5 - (critIdx p).1) = (critIdx p).1 := by omega
      exact ⟨φ, h1, h2, h3, h4, fun y hy => by simpa [hidx] using h5 y hy⟩
    inj_B5 := st2.inj_B5
    X_nn := st2.X_nn
    X_pos := st2.X_pos
    X_walls := by simpa [hs] using st2.X_walls }

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
private lemma milnor_wall_trapped_shift_step_bc
    {U : Set P} {r_sm : CappedCylinder U → ℝ} {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (st : WallTrappedMorseStateBC r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
    {m : ℕ} {p_i : CappedInterior U} (hpi_crit : p_i ∈ critSet)
    (hpi_O1 : p_i ∈ slabO1 r_sm slabCut m)
    {a₀ b₀ c_new : ℝ} (ha₀_bot : A_bot < a₀) (hb₀_top : b₀ < B_top)
    (hgp_Ioo : st.F p_i.1 ∈ Set.Ioo a₀ b₀) (hc_Ioo : c_new ∈ Set.Ioo a₀ b₀)
    (hc_avoid : ∀ q ∈ critSet, q ≠ p_i → r_sm q.1 ≤ slabCut (m + 4) → c_new ≠ st.F q.1)
    {X_new : SmoothVectorField 5 (CappedInterior U)}
    (hXnew_nn : ∀ w, 0 ≤ X_new.lieDeriv (st.F ∘ Subtype.val) w)
    (hXnew_pos : ∀ w, 0 < X_new.lieDeriv (st.F ∘ Subtype.val) w ↔ ¬ IsCriticalPt 5 (st.F ∘ Subtype.val) w)
    (hXnew_walls : HasAlternatingWallSigns r_sm slabCut δ_wall s X_new)
    {T_r : Set (CappedInterior U)} {ρ : CappedInterior U → ℝ}
    (hTr_cpt : IsCompact T_r)
    (hpi_Tr : p_i ∈ T_r) (hother_Tr : ∀ q ∈ critSet, q ≠ p_i → q ∉ T_r)
    (hρ_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ)
    (hρ_Icc : ∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1)
    (hρ_van : ∀ w ∉ T_r, ρ w = 0)
    (hρ_one : ρ =ᶠ[𝓝 p_i] fun _ => (1 : ℝ))
    (hρ_inv : ∀ w ∈ T_r, st.F w.1 ∈ Set.Ioo a₀ b₀ → X_new.lieDeriv ρ w = 0) :
    ∃ st' : WallTrappedMorseStateBC r_sm slabCut δ_wall A_bot B_top s critSet critIdx,
      st'.X = X_new ∧
      (∀ z : CappedCylinder U, z ∉ (Subtype.val : CappedInterior U → CappedCylinder U) '' T_r → st'.F z = st.F z) ∧
      st'.F p_i.1 = c_new ∧
      (∀ q ∈ critSet, q ≠ p_i → st'.F q.1 = st.F q.1) := by
  classical
  let g : CappedInterior U → ℝ := st.F ∘ Subtype.val
  obtain ⟨φ_1d, a', b', η_1d, ha'_gt, hb'_lt, hη_pos, hφ1d_sm, hφ1d_pos, hφ1d_le, hφ1d_ge, hφ1d_mid, _⟩ :=
    exists_smooth_value_shift_1d_in_Ioo hgp_Ioo hc_Ioo
  have hφ1d_strict : StrictMono φ_1d := strictMono_of_deriv_pos hφ1d_pos
  let g' : CappedInterior U → ℝ := fun w => (1 - ρ w) * g w + ρ w * φ_1d (g w)
  let F' : CappedCylinder U → ℝ := fun z => if hz : z ∈ CappedInterior U then g' ⟨z, hz⟩ else st.F z
  have hF'_int : ∀ w : CappedInterior U, F' w.1 = g' w := fun w => by dsimp only [F']; exact dite_eq_left w.2
  have hF'_comp : (F' ∘ Subtype.val : CappedInterior U → ℝ) = g' := funext hF'_int
  have hg'_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g' :=
    ((contMDiff_const.sub hρ_sm).mul st.g_sm).add (hρ_sm.mul (hφ1d_sm.contMDiff.comp st.g_sm))
  have hg'_out : ∀ w ∉ T_r, g' w = g w := fun w hw => by simp [g', hρ_van w hw]
  have hF'_out : ∀ z : CappedCylinder U, z ∉ Subtype.val '' T_r → F' z = st.F z := fun z hz => by
    by_cases hint : z ∈ CappedInterior U
    · dsimp only [F']; rw [dite_eq_left hint]
      exact hg'_out ⟨z, hint⟩ fun hw => hz ⟨⟨z, hint⟩, hw, rfl⟩
    · dsimp only [F']; exact dite_eq_right hint
  have hKcyl_cpt : IsCompact ((Subtype.val : CappedInterior U → CappedCylinder U) '' T_r) :=
    hTr_cpt.image continuous_subtype_val
  have hF'_cont : Continuous F' := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hint : z ∈ CappedInterior U
    · have hcont_on : ContinuousOn F' (CappedInterior U) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hEq : (CappedInterior U).domRestrict F' = g' := funext hF'_int
        rw [hEq]; exact hg'_sm.continuous
      exact hcont_on.continuousAt ((isOpen_cappedInterior U).mem_nhds hint)
    · have hnotK : z ∉ Subtype.val '' T_r := by rintro ⟨w, _, rfl⟩; exact hint w.2
      exact st.F_cont.continuousAt.congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(Subtype.val '' T_r)ᶜ, hKcyl_cpt.isClosed.isOpen_compl.mem_nhds hnotK, fun y hy => (hF'_out y hy).symm⟩)
  have hF'_bot : ∀ x : P, F' (cappedBottom U x) ≤ A_bot ∨ B_top ≤ F' (cappedBottom U x) := fun x => by
    have hnot : cappedBottom U x ∉ CappedInterior U := fun h => by
      have : (0 : ℝ) < (cappedBottom U x).1.2 := h.1; change (0 : ℝ) < 0 at this; exact lt_irrefl _ this
    rw [show F' (cappedBottom U x) = st.F (cappedBottom U x) by dsimp only [F']; exact dite_eq_right hnot]
    exact st.F_bot x
  have hF'_top : ∀ u : U, F' (cappedTop U u) ≤ A_bot ∨ B_top ≤ F' (cappedTop U u) := fun u => by
    have hnot : cappedTop U u ∉ CappedInterior U := fun h => by
      have : ((cappedTop U u).1.2 : ℝ) < 1 := h.2; change (1 : ℝ) < 1 at this; exact lt_irrefl _ this
    rw [show F' (cappedTop U u) = st.F (cappedTop U u) by dsimp only [F']; exact dite_eq_right hnot]
    exact st.F_top u
  have hg'_le : ∀ w, g w ≤ a' → g' w = g w := fun w hw => by dsimp only [g']; rw [hφ1d_le (g w) hw]; ring
  have hg'_ge : ∀ w, b' ≤ g w → g' w = g w := fun w hw => by dsimp only [g']; rw [hφ1d_ge (g w) hw]; ring
  have hF'_int_bounds : ∀ w : CappedInterior U, A_bot < F' w.1 ∧ F' w.1 < B_top := fun w => by
    rw [hF'_int w]
    by_cases h1 : g w ≤ a'
    · rw [hg'_le w h1]; exact st.F_int_bounds w
    · by_cases h2 : b' ≤ g w
      · rw [hg'_ge w h2]; exact st.F_int_bounds w
      · push Not at h1 h2
        have hφ_lo : a' < φ_1d (g w) := by rw [← hφ1d_le a' le_rfl]; exact hφ1d_strict h1
        have hφ_hi : φ_1d (g w) < b' := by rw [← hφ1d_ge b' le_rfl]; exact hφ1d_strict h2
        have hρ := hρ_Icc w
        dsimp only [g']
        rcases eq_or_lt_of_le hρ.1 with h0 | hpos
        · rw [← h0]; simp only [sub_zero, one_mul, zero_mul, add_zero]; exact st.F_int_bounds w
        · have h1m : 0 ≤ 1 - ρ w := sub_nonneg.mpr hρ.2
          have hlo1 : 0 ≤ (1 - ρ w) * (g w - a') := mul_nonneg h1m (sub_pos.mpr h1).le
          have hlo2 : 0 < ρ w * (φ_1d (g w) - a') := mul_pos hpos (sub_pos.mpr hφ_lo)
          have hhi1 : 0 ≤ (1 - ρ w) * (b' - g w) := mul_nonneg h1m (sub_pos.mpr h2).le
          have hhi2 : 0 < ρ w * (b' - φ_1d (g w)) := mul_pos hpos (sub_pos.mpr hφ_hi)
          exact ⟨by linarith, by linarith⟩
  have hg'_ev_out : ∀ w ∉ T_r, g' =ᶠ[𝓝 w] g := fun w hw => by
    filter_upwards [hTr_cpt.isClosed.isOpen_compl.mem_nhds hw] with z hz; exact hg'_out z hz
  have hg'_ev_pi : g' =ᶠ[𝓝 p_i] fun w => g w + (c_new - g p_i) := by
    have hg_nhds : ∀ᶠ w in 𝓝 p_i, g w ∈ Set.Ioo (g p_i - η_1d) (g p_i + η_1d) :=
      st.g_sm.continuous.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [hρ_one, hg_nhds] with w hρw hgw
    simp only [g', hρw, sub_self, zero_mul, zero_add, one_mul]
    exact hφ1d_mid (g w) ⟨hgw.1.le, hgw.2.le⟩
  have hg'_pi : g' p_i = c_new := by have h1 := hg'_ev_pi.eq_of_nhds; linarith
  have hF'_pi : F' p_i.1 = c_new := by rw [hF'_int, hg'_pi]
  have hF'_other : ∀ q ∈ critSet, q ≠ p_i → F' q.1 = st.F q.1 := fun q hq hne => by
    rw [hF'_int, hg'_out q (hother_Tr q hq hne)]; rfl
  have hXnew_lie_g' : ∀ w : CappedInterior U,
      ∃ c > 0, X_new.lieDeriv g' w = c * X_new.lieDeriv g w := fun w => by
    by_cases hwT : w ∈ T_r
    · by_cases hgw : g w ∈ Set.Ioo a₀ b₀
      · refine ⟨(1 - ρ w) + ρ w * deriv φ_1d (g w), ?_, ?_⟩
        · have hρm := hρ_Icc w; have hp := hφ1d_pos (g w)
          rcases eq_or_lt_of_le hρm.1 with h0 | hpos
          · rw [← h0]; norm_num
          · linarith [sub_nonneg.mpr hρm.2, mul_pos hpos hp]
        · change mfderivReal 5 g' w (X_new.toFun w) = _
          rw [mfderivReal_milnor_mod st.g_sm hρ_sm hφ1d_sm w (X_new.toFun w),
            show mfderivReal 5 ρ w (X_new.toFun w) = 0 from hρ_inv w hwT hgw, mul_zero, zero_add]
          rfl
      · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hgw
        have hev : g' =ᶠ[𝓝 w] g := by
          rcases hgw with hle | hge
          · filter_upwards [(isOpen_lt st.g_sm.continuous continuous_const).mem_nhds (show g w < a' by linarith)]
              with z hz; exact hg'_le z hz.le
          · filter_upwards [(isOpen_lt continuous_const st.g_sm.continuous).mem_nhds (show b' < g w by linarith)]
              with z hz; exact hg'_ge z hz.le
        refine ⟨1, zero_lt_one, ?_⟩
        change mfderivReal 5 g' w (X_new.toFun w) = 1 * mfderivReal 5 g w (X_new.toFun w)
        rw [mfderivReal_congr_of_eventuallyEq hev, one_mul]
    · refine ⟨1, zero_lt_one, ?_⟩
      change mfderivReal 5 g' w (X_new.toFun w) = 1 * mfderivReal 5 g w (X_new.toFun w)
      rw [mfderivReal_congr_of_eventuallyEq (hg'_ev_out w hwT), one_mul]
  have hcrit_eq : {w : CappedInterior U | IsCriticalPt 5 g' w} = critSet := by
    rw [← st.crit_eq]; ext w; simp only [Set.mem_ofPred_eq]
    by_cases hwT : w ∈ T_r
    · by_cases hwp : w = p_i
      · rcases hwp.symm with rfl
        have h1 : MDifferentiableAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) g p_i := (st.g_sm p_i).mdifferentiableAt (by simp)
        have h2 : MDifferentiableAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) (fun z => g z + (c_new - g p_i)) p_i :=
          h1.add (mdifferentiableAt_const (c := c_new - g p_i))
        rw [isCriticalPt_congr_of_eventuallyEq hg'_ev_pi, isCriticalPt_iff_localRep h2, isCriticalPt_iff_localRep h1]
        have hloc : localRep 5 (fun z => g z + (c_new - g p_i)) p_i = fun y => localRep 5 g p_i y + (c_new - g p_i) := rfl
        rw [hloc, fderiv_add_const]
      · have hnot_g : ¬ IsCriticalPt 5 g w := fun hc =>
          hother_Tr w (by rw [← st.crit_eq]; exact hc) hwp hwT
        obtain ⟨c, hc_pos, hlie⟩ := hXnew_lie_g' w
        have hpos_g' : 0 < X_new.lieDeriv g' w := by rw [hlie]; exact mul_pos hc_pos ((hXnew_pos w).mpr hnot_g)
        have hnot_g' : ¬ IsCriticalPt 5 g' w := fun hc' => by
          rw [← mfderivReal_eq_zero_iff 5] at hc'
          have h0 : X_new.lieDeriv g' w = 0 := by change mfderivReal 5 g' w (X_new.toFun w) = 0; rw [hc']; rfl
          linarith
        exact iff_of_false hnot_g' hnot_g
    · exact isCriticalPt_congr_of_eventuallyEq (hg'_ev_out w hwT)
  have hg'_morse : IsMorse 5 g' := by
    intro w _ hcw
    have hcw_g : IsCriticalPt 5 g w := by
      have hm : w ∈ {z | IsCriticalPt 5 g' z} := hcw; rw [hcrit_eq, ← st.crit_eq] at hm; exact hm
    by_cases hwT : w ∈ T_r
    · have hwp : w = p_i := by
        by_contra hne; exact hother_Tr w (by rw [← st.crit_eq]; exact hcw_g) hne hwT
      rcases hwp.symm with rfl
      rw [isNondegenerateCrit_congr_of_eventuallyEq hg'_ev_pi]
      have hnd := st.g_morse p_i (Set.mem_univ _) hcw_g
      refine ⟨?_, ?_⟩
      · have h1 : MDifferentiableAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) g p_i := (st.g_sm p_i).mdifferentiableAt (by simp)
        have h2 : MDifferentiableAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) (fun z => g z + (c_new - g p_i)) p_i :=
          h1.add (mdifferentiableAt_const (c := c_new - g p_i))
        rw [isCriticalPt_iff_localRep h2]
        have hloc : localRep 5 (fun z => g z + (c_new - g p_i)) p_i = fun y => localRep 5 g p_i y + (c_new - g p_i) := rfl
        rw [hloc, fderiv_add_const, ← isCriticalPt_iff_localRep h1]; exact hcw_g
      · have hfd : fderiv ℝ (localRep 5 (fun z => g z + (c_new - g p_i)) p_i) = fderiv ℝ (localRep 5 g p_i) := by
          ext y v
          have hloc : localRep 5 (fun z => g z + (c_new - g p_i)) p_i = fun z => localRep 5 g p_i z + (c_new - g p_i) := rfl
          rw [hloc, fderiv_add_const]
        rw [hfd]; exact hnd.2
    · rw [isNondegenerateCrit_congr_of_eventuallyEq (hg'_ev_out w hwT)]
      exact st.g_morse w (Set.mem_univ _) hcw_g
  have hchart_ex' : ∀ p ∈ critSet, ∃ φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5),
      p ∈ φ.source ∧ φ p = 0 ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
      ∀ y ∈ φ.target, F' (φ.symm y).1 = F' p.1 + morseQuad (critIdx p).1 5 y := by
    intro p hp
    obtain ⟨φ, hp_src, hφp, hφ_sm, hφs_sm, hquad⟩ := st.chart_ex p hp
    by_cases hpi : p = p_i
    · rcases hpi with rfl
      obtain ⟨φ', h1, h2, h3, h4, h5⟩ :=
        restrict_morse_chart_of_eventuallyEq_add_bc (g := g) (g' := g') hp_src hφp hφ_sm hφs_sm hquad hg'_ev_pi
      exact ⟨φ', h1, h2, h3, h4, fun y hy => by simpa only [hF'_int] using h5 y hy⟩
    · obtain ⟨φ', h1, h2, h3, h4, h5⟩ :=
        restrict_morse_chart_of_eventuallyEq_add_bc (g := g) (g' := g') (c := 0) hp_src hφp hφ_sm hφs_sm hquad
          (by filter_upwards [hg'_ev_out p (hother_Tr p hp hpi)] with z hz; linarith)
      exact ⟨φ', h1, h2, h3, h4, fun y hy => by simpa only [hF'_int] using h5 y hy⟩
  have hinj_B5' : ∀ k : ℕ, Set.InjOn (F' ∘ Subtype.val) (critSet ∩ slabB5 r_sm slabCut k) := by
    intro k p hp q hq hEq
    change F' p.1 = F' q.1 at hEq
    by_cases h1 : p = p_i
    · by_cases h2 : q = p_i
      · rw [h1, h2]
      · exfalso; subst h1
        rw [hF'_pi, hF'_other q hq.1 h2] at hEq
        exact hc_avoid q hq.1 h2 (slabO1_share_slabB5_le hslab_mono hpi_O1 hp.2 hq.2) hEq
    · by_cases h2 : q = p_i
      · exfalso; subst h2
        rw [hF'_pi, hF'_other p hp.1 h1] at hEq
        exact hc_avoid p hp.1 h1 (slabO1_share_slabB5_le hslab_mono hpi_O1 hq.2 hp.2) hEq.symm
      · rw [hF'_other p hp.1 h1, hF'_other q hq.1 h2] at hEq
        exact st.inj_B5 k hp hq hEq
  refine ⟨{
    F := F'
    X := X_new
    F_cont := hF'_cont
    F_bot := hF'_bot
    F_top := hF'_top
    F_int_bounds := hF'_int_bounds
    g_sm := by rw [hF'_comp]; exact hg'_sm
    g_morse := by rw [hF'_comp]; exact hg'_morse
    crit_eq := by rw [hF'_comp]; exact hcrit_eq
    chart_ex := hchart_ex'
    inj_B5 := hinj_B5'
    X_nn := fun w => by
      rw [hF'_comp]; obtain ⟨c, hc_pos, hlie⟩ := hXnew_lie_g' w
      rw [hlie]; exact mul_nonneg hc_pos.le (hXnew_nn w)
    X_pos := fun w => by
      rw [hF'_comp]; obtain ⟨c, hc_pos, hlie⟩ := hXnew_lie_g' w
      rw [hlie, mul_pos_iff_of_pos_left hc_pos, hXnew_pos w]
      have hiff : IsCriticalPt 5 g' w ↔ IsCriticalPt 5 g w := by
        have h1 := Set.ext_iff.mp hcrit_eq w; have h2 := Set.ext_iff.mp st.crit_eq w
        simp only [Set.mem_ofPred_eq] at h1 h2; exact h1.trans h2.symm
      exact not_congr hiff.symm
    X_walls := hXnew_walls }, rfl, hF'_out, hF'_pi, hF'_other⟩

private lemma exists_gap_around_Icc_bc {A_bot B_top u v : ℝ}
    (huA : A_bot < u) (huv : u ≤ v) (hvB : v < B_top)
    (S : Finset ℝ) (hdisj : ∀ x ∈ S, x ∉ Set.Icc u v) :
    ∃ η > 0, A_bot < u - η ∧ v + η < B_top ∧ ∀ x ∈ S, x < u - η ∨ v + η < x := by
  let d₀ : ℝ := min ((u - A_bot) / 2) ((B_top - v) / 2)
  have hd₀_pos : 0 < d₀ := lt_min (by linarith) (by linarith)
  by_cases hne : S.Nonempty
  · let distIcc : ℝ → ℝ := fun x => max (u - x) (x - v)
    obtain ⟨x₀, hx₀, hmin⟩ := S.exists_min_image distIcc hne
    have hx₀_pos : 0 < distIcc x₀ := by
      have hnot := hdisj x₀ hx₀
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · exact lt_of_lt_of_le (sub_pos.mpr hlt) (le_max_left _ _)
      · exact lt_of_lt_of_le (sub_pos.mpr hgt) (le_max_right _ _)
    refine ⟨min d₀ (distIcc x₀ / 2), lt_min hd₀_pos (half_pos hx₀_pos), ?_, ?_, fun x hx => ?_⟩
    · have : min d₀ (distIcc x₀ / 2) ≤ (u - A_bot) / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith
    · have : min d₀ (distIcc x₀ / 2) ≤ (B_top - v) / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith
    · have hle : distIcc x₀ ≤ distIcc x := hmin x hx
      have hηd : min d₀ (distIcc x₀ / 2) ≤ distIcc x₀ / 2 := min_le_right _ _
      have hnot := hdisj x hx
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · left; have hdx : distIcc x = u - x := max_eq_left (by linarith); rw [hdx] at hle; linarith
      · right; have hdx : distIcc x = x - v := max_eq_right (by linarith); rw [hdx] at hle; linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨d₀, hd₀_pos, ?_, ?_, fun x hx => by rw [hne] at hx; exact (Finset.notMem_empty x hx).elim⟩
    · have : d₀ ≤ (u - A_bot) / 2 := min_le_left _ _; linarith
    · have : d₀ ≤ (B_top - v) / 2 := min_le_right _ _; linarith

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
private theorem move_single_crit_down_bc
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    (hδ_pos : ∀ k : ℕ, 0 < δ_wall k) (hδ_le : ∀ k : ℕ, δ_wall k ≤ 1 / 16)
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (hcrit_fin : ∀ k : ℕ, (critSet ∩ {w | r_sm w.1 ≤ slabCut k}).Finite)
    (hcrit_no_wall : ∀ p ∈ critSet, ∀ j : ℕ, δ_wall j < |r_sm p.1 - slabCut j|)
    (st : WallTrappedMorseStateBC r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
    (m : ℕ) (p_i : CappedInterior U) (hpi_crit : p_i ∈ critSet)
    (hpi_O1 : p_i ∈ slabO1 r_sm slabCut m)
    {lo hi : ℝ} (hlo_bot : A_bot < lo) (hlo_hi : lo < hi) (_hhi_top : hi < B_top)
    (hpi_gt_lo : lo < st.F p_i.1)
    (hidx_le : ∀ q ∈ critSet ∩ slabB5 r_sm slabCut m,
      lo < st.F q.1 → st.F q.1 < st.F p_i.1 → (critIdx p_i).1 ≤ (critIdx q).1) :
    ∃ (st' : WallTrappedMorseStateBC r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
      (K_f K_x : Set (CappedInterior U)),
      IsCompact K_f ∧ K_f ⊆ slabO5 r_sm slabCut m ∧
      IsCompact K_x ∧ K_x ⊆ slabO5 r_sm slabCut m ∧
      (∀ z : CappedCylinder U, z ∉ Subtype.val '' K_f → st'.F z = st.F z) ∧
      (∀ w ∉ K_x, st'.X.toFun w = st.X.toFun w) ∧
      st'.F p_i.1 ∈ Set.Ioo lo hi ∧
      (∀ q ∈ critSet, q ≠ p_i → st'.F q.1 = st.F q.1) := by
  classical
  have hslab_mono : StrictMono slabCut := strictMono_nat_of_lt_succ fun k => by linarith [hslab_step k]
  have hpi_B5 : p_i ∈ slabB5 r_sm slabCut m := slabO1_subset_slabB5 hslab_mono m hpi_O1
  have hSB5_fin : (critSet ∩ slabB5 r_sm slabCut m).Finite :=
    (hcrit_fin (m + 2)).subset fun w hw => ⟨hw.1, slabB5_r_le m hw.2⟩
  let S_B5 : Finset (CappedInterior U) := hSB5_fin.toFinset
  have hmem_SB5 : ∀ q, q ∈ S_B5 ↔ q ∈ critSet ∧ q ∈ slabB5 r_sm slabCut m := fun q => hSB5_fin.mem_toFinset
  let S_avoid : Finset (CappedInterior U) := (hcrit_fin (m + 4)).toFinset
  let S_between : WallTrappedMorseStateBC r_sm slabCut δ_wall A_bot B_top s critSet critIdx →
      Finset (CappedInterior U) := fun st0 =>
    S_B5.filter (fun q => lo < st0.F q.1 ∧ st0.F q.1 < st0.F p_i.1)
  have hind : ∀ n : ℕ, ∀ st0 : WallTrappedMorseStateBC r_sm slabCut δ_wall A_bot B_top s critSet critIdx,
      lo < st0.F p_i.1 →
      (∀ q ∈ critSet ∩ slabB5 r_sm slabCut m,
        lo < st0.F q.1 → st0.F q.1 < st0.F p_i.1 → (critIdx p_i).1 ≤ (critIdx q).1) →
      (S_between st0).card = n →
      ∃ (st' : WallTrappedMorseStateBC r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
        (K_f K_x : Set (CappedInterior U)),
        IsCompact K_f ∧ K_f ⊆ slabO5 r_sm slabCut m ∧
        IsCompact K_x ∧ K_x ⊆ slabO5 r_sm slabCut m ∧
        (∀ z : CappedCylinder U, z ∉ Subtype.val '' K_f → st'.F z = st0.F z) ∧
        (∀ w ∉ K_x, st'.X.toFun w = st0.X.toFun w) ∧
        st'.F p_i.1 ∈ Set.Ioo lo hi ∧
        (∀ q ∈ critSet, q ≠ p_i → st'.F q.1 = st0.F q.1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro st0 hpi_lo0 hidx0 hcard
      by_cases hlt_hi : st0.F p_i.1 < hi
      · exact ⟨st0, ∅, ∅, isCompact_empty, Set.empty_subset _, isCompact_empty, Set.empty_subset _,
          fun _ _ => rfl, fun _ _ => rfl, ⟨hpi_lo0, hlt_hi⟩, fun _ _ _ => rfl⟩
      · push Not at hlt_hi
        have hpi_Btop : st0.F p_i.1 < B_top := (st0.F_int_bounds p_i).2
        let badVals : Finset ℝ := S_avoid.image (fun q => st0.F q.1)
        let S_above : Finset (CappedInterior U) := S_B5.filter (fun q => st0.F p_i.1 < st0.F q.1)
        have hb₀_ex : ∃ b₀ : ℝ, st0.F p_i.1 < b₀ ∧ b₀ < B_top ∧ ∀ q ∈ S_above, b₀ < st0.F q.1 := by
          by_cases hne : S_above.Nonempty
          · obtain ⟨q₀, hq₀, hmin⟩ := S_above.exists_min_image (fun q => st0.F q.1) hne
            have hgt : st0.F p_i.1 < st0.F q₀.1 := (Finset.mem_filter.mp hq₀).2
            refine ⟨(st0.F p_i.1 + st0.F q₀.1) / 2, by linarith, by linarith [(st0.F_int_bounds q₀).2], fun q hq => ?_⟩
            linarith [hmin q hq]
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            exact ⟨(st0.F p_i.1 + B_top) / 2, by linarith, by linarith,
              fun q hq => by rw [hne] at hq; exact (Finset.notMem_empty q hq).elim⟩
        obtain ⟨b₀, hb₀_gt, hb₀_top, hb₀_above⟩ := hb₀_ex
        obtain ⟨φ_i, hpi_src, hφip, hφi_sm, hφis_sm, hquad_i⟩ := st0.chart_ex p_i hpi_crit
        by_cases hne_bet : (S_between st0).Nonempty
        · obtain ⟨p_j, hpj_mem, hpj_max⟩ := (S_between st0).exists_max_image (fun q => st0.F q.1) hne_bet
          have hpj_SB5 : p_j ∈ S_B5 := (Finset.mem_filter.mp hpj_mem).1
          have hpj_crit : p_j ∈ critSet := ((hmem_SB5 p_j).mp hpj_SB5).1
          have hpj_B5 : p_j ∈ slabB5 r_sm slabCut m := ((hmem_SB5 p_j).mp hpj_SB5).2
          have hpj_lo : lo < st0.F p_j.1 := (Finset.mem_filter.mp hpj_mem).2.1
          have hgp_lt : st0.F p_j.1 < st0.F p_i.1 := (Finset.mem_filter.mp hpj_mem).2.2
          have hk_le : (critIdx p_i).1 ≤ (critIdx p_j).1 := hidx0 p_j ⟨hpj_crit, hpj_B5⟩ hpj_lo hgp_lt
          let S_below : Finset (CappedInterior U) := S_B5.filter (fun q => st0.F q.1 < st0.F p_j.1)
          have ha₀_ex : ∃ a₀ : ℝ, lo < a₀ ∧ a₀ < st0.F p_j.1 ∧ ∀ q ∈ S_below, st0.F q.1 < a₀ := by
            by_cases hne_b : S_below.Nonempty
            · obtain ⟨q₀, hq₀, hmax⟩ := S_below.exists_max_image (fun q => st0.F q.1) hne_b
              have hlt : st0.F q₀.1 < st0.F p_j.1 := (Finset.mem_filter.mp hq₀).2
              let lb : ℝ := max lo (st0.F q₀.1)
              have hlb_lt : lb < st0.F p_j.1 := max_lt hpj_lo hlt
              refine ⟨(lb + st0.F p_j.1) / 2, by linarith [le_max_left lo (st0.F q₀.1)], by linarith, fun q hq => ?_⟩
              linarith [hmax q hq, le_max_right lo (st0.F q₀.1)]
            · rw [Finset.not_nonempty_iff_eq_empty] at hne_b
              exact ⟨(lo + st0.F p_j.1) / 2, by linarith, by linarith,
                fun q hq => by rw [hne_b] at hq; exact (Finset.notMem_empty q hq).elim⟩
          obtain ⟨a₀, ha₀_lo, ha₀_lt, ha₀_below⟩ := ha₀_ex
          let others_vals : Finset ℝ := ((S_B5.erase p_i).erase p_j).image (fun q => st0.F q.1)
          have hdisj_other : ∀ x ∈ others_vals, x ∉ Set.Icc a₀ b₀ := by
            intro x hx hIcc
            rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
            have hq_nej : q ≠ p_j := (Finset.mem_erase.mp hq).1
            have hq_nei : q ≠ p_i := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
            have hq_SB5 : q ∈ S_B5 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2
            have hq_mem := (hmem_SB5 q).mp hq_SB5
            have hne_i : st0.F q.1 ≠ st0.F p_i.1 := fun h => hq_nei (st0.inj_B5 m hq_mem ⟨hpi_crit, hpi_B5⟩ h)
            have hne_j : st0.F q.1 ≠ st0.F p_j.1 := fun h => hq_nej (st0.inj_B5 m hq_mem ⟨hpj_crit, hpj_B5⟩ h)
            rcases lt_or_gt_of_ne hne_j with hltj | hgtj
            · linarith [ha₀_below q (Finset.mem_filter.mpr ⟨hq_SB5, hltj⟩), hIcc.1]
            · rcases lt_or_gt_of_ne hne_i with hlti | hgti
              · have hmem_bet : q ∈ S_between st0 := Finset.mem_filter.mpr ⟨hq_SB5, ⟨lt_trans hpj_lo hgtj, hlti⟩⟩
                linarith [hpj_max q hmem_bet]
              · linarith [hb₀_above q (Finset.mem_filter.mpr ⟨hq_SB5, hgti⟩), hIcc.2]
          obtain ⟨η, hη_pos, hη_Abot, hη_Btop, hη_gap⟩ :=
            exists_gap_around_Icc_bc (lt_trans hlo_bot ha₀_lo) (by linarith) hb₀_top others_vals hdisj_other
          have honly_two : ∀ w ∈ slabB5 r_sm slabCut m,
              a₀ - η ≤ st0.F w.1 → st0.F w.1 ≤ b₀ + η → IsCriticalPt 5 (st0.F ∘ Subtype.val) w →
              w = p_i ∨ w = p_j := by
            intro w hwB hlo_w hhi_w hcw
            by_contra hnot; push Not at hnot
            have hw_crit : w ∈ critSet := by rw [← st0.crit_eq]; exact hcw
            have hw_val : st0.F w.1 ∈ others_vals := Finset.mem_image.mpr
              ⟨w, Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, (hmem_SB5 w).mpr ⟨hw_crit, hwB⟩⟩⟩, rfl⟩
            rcases hη_gap _ hw_val with hlt | hgt <;> linarith
          obtain ⟨φ_j, hpj_src, hφjp, hφj_sm, hφjs_sm, hquad_j⟩ := st0.chart_ex p_j hpj_crit
          obtain ⟨X_new, K_x, T_r, ρ, hKx_cpt, hKx_O5, hXnew_out, hXnew_nn, hXnew_pos, hXnew_walls,
              hTr_cpt, hTr_O5, hTr_band, hpi_Tr, hpj_not_Tr, hρ_sm, hρ_Icc, hρ_van, hρ_one, hρ_inv⟩ :=
            exists_wall_trapped_downward_swap_tube_5d hr_cont hr_prop hr_int hslab_step hδ_pos hδ_le
              st0.F_cont st0.F_bot st0.F_top (fun _ => rfl) st0.g_sm st0.X_nn st0.X_pos st0.X_walls
              hk_le (Nat.le_of_lt_succ (critIdx p_j).2) hpi_O1 (hcrit_no_wall p_i hpi_crit)
              (hcrit_no_wall p_j hpj_crit) hgp_lt hpi_src hφip hφi_sm hφis_sm hquad_i
              hpj_src hφjp hφj_sm hφjs_sm hquad_j hη_pos ha₀_lt hb₀_gt hη_Abot hη_Btop honly_two
          have hother_Tr : ∀ q ∈ critSet, q ≠ p_i → q ∉ T_r := fun q hq hne hqT => by
            have hqB5 : q ∈ slabB5 r_sm slabCut m := openWallWindow_subset_closed _ _ _ _ (hTr_O5 hqT)
            have hqb := hTr_band hqT
            have hcq : IsCriticalPt 5 (st0.F ∘ Subtype.val) q := by rwa [← st0.crit_eq] at hq
            rcases honly_two q hqB5 hqb.1 hqb.2 hcq with rfl | rfl
            · exact hne rfl
            · exact hpj_not_Tr hqT
          obtain ⟨c_new, hc_Ioo, hc_not_bad⟩ := (Set.Ioo_infinite ha₀_lt).exists_notMem_finset badVals
          have hc_avoid : ∀ q ∈ critSet, q ≠ p_i → r_sm q.1 ≤ slabCut (m + 4) → c_new ≠ st0.F q.1 := by
            intro q hq _ hrle hEq; apply hc_not_bad
            exact Finset.mem_image.mpr ⟨q, (hcrit_fin (m + 4)).mem_toFinset.mpr ⟨hq, hrle⟩, hEq.symm⟩
          obtain ⟨st₁, hst₁_X, hst₁_out, hst₁_pi, hst₁_other⟩ :=
            milnor_wall_trapped_shift_step_bc hslab_mono st0 hpi_crit hpi_O1 (lt_trans hlo_bot ha₀_lo) hb₀_top
              ⟨lt_trans ha₀_lt hgp_lt, hb₀_gt⟩ ⟨hc_Ioo.1, lt_trans (lt_trans hc_Ioo.2 hgp_lt) hb₀_gt⟩
              hc_avoid hXnew_nn hXnew_pos hXnew_walls hTr_cpt hpi_Tr hother_Tr
              hρ_sm hρ_Icc hρ_van hρ_one hρ_inv
          have hsub_bet : S_between st₁ ⊆ (S_between st0).erase p_j := by
            intro q hq
            have hq_SB5 : q ∈ S_B5 := (Finset.mem_filter.mp hq).1
            have hq_lo : lo < st₁.F q.1 := (Finset.mem_filter.mp hq).2.1
            have hq_lt : st₁.F q.1 < st₁.F p_i.1 := (Finset.mem_filter.mp hq).2.2
            have hq_nei : q ≠ p_i := fun h => by rw [h] at hq_lt; exact lt_irrefl _ hq_lt
            have hq_eq : st₁.F q.1 = st0.F q.1 := hst₁_other q ((hmem_SB5 q).mp hq_SB5).1 hq_nei
            rw [hq_eq] at hq_lo hq_lt; rw [hst₁_pi] at hq_lt
            have hq_nej : q ≠ p_j := fun h => by rw [h] at hq_lt; linarith [hc_Ioo.2]
            exact Finset.mem_erase.mpr ⟨hq_nej, Finset.mem_filter.mpr ⟨hq_SB5, hq_lo, lt_trans (lt_trans hq_lt hc_Ioo.2) hgp_lt⟩⟩
          have hcard_lt : (S_between st₁).card < n := by
            have h1 := Finset.card_le_card hsub_bet
            have h2 := Finset.card_erase_lt_of_mem hpj_mem
            omega
          have hidx₁ : ∀ q ∈ critSet ∩ slabB5 r_sm slabCut m,
              lo < st₁.F q.1 → st₁.F q.1 < st₁.F p_i.1 → (critIdx p_i).1 ≤ (critIdx q).1 := by
            intro q hq hqlo hqlt
            have hq_bet : q ∈ S_between st₁ := Finset.mem_filter.mpr ⟨(hmem_SB5 q).mpr hq, hqlo, hqlt⟩
            have hq_bet0 : q ∈ S_between st0 := (Finset.mem_erase.mp (hsub_bet hq_bet)).2
            exact hidx0 q hq (Finset.mem_filter.mp hq_bet0).2.1 (Finset.mem_filter.mp hq_bet0).2.2
          obtain ⟨st₂, K_f₂, K_x₂, hKf₂_cpt, hKf₂_O5, hKx₂_cpt, hKx₂_O5, hst₂_out, hst₂_Xout, hst₂_pi, hst₂_other⟩ :=
            ih (S_between st₁).card hcard_lt st₁ (by rw [hst₁_pi]; exact lt_trans ha₀_lo hc_Ioo.1) hidx₁ rfl
          refine ⟨st₂, T_r ∪ K_f₂, K_x ∪ K_x₂, hTr_cpt.union hKf₂_cpt, Set.union_subset hTr_O5 hKf₂_O5,
            hKx_cpt.union hKx₂_cpt, Set.union_subset hKx_O5 hKx₂_O5, ?_, ?_, hst₂_pi, ?_⟩
          · intro z hz
            rw [hst₂_out z (fun ⟨w, hw, hEq⟩ => hz ⟨w, Or.inr hw, hEq⟩),
              hst₁_out z (fun ⟨w, hw, hEq⟩ => hz ⟨w, Or.inl hw, hEq⟩)]
          · intro w hw
            rw [hst₂_Xout w (fun h => hw (Or.inr h)), hst₁_X, hXnew_out w (fun h => hw (Or.inl h))]
          · intro q hq hne; rw [hst₂_other q hq hne, hst₁_other q hq hne]
        · rw [Finset.not_nonempty_iff_eq_empty] at hne_bet
          obtain ⟨c_new, hc_Ioo, hc_not_bad⟩ :=
            (Set.Ioo_infinite (show (lo + hi) / 2 < hi by linarith)).exists_notMem_finset badVals
          let a₀ : ℝ := (lo + c_new) / 2
          have ha₀_lo : lo < a₀ := by dsimp [a₀]; linarith [hc_Ioo.1]
          have ha₀_c : a₀ < c_new := by dsimp [a₀]; linarith [hc_Ioo.1]
          let others_vals : Finset ℝ := (S_B5.erase p_i).image (fun q => st0.F q.1)
          have hdisj_other : ∀ x ∈ others_vals, x ∉ Set.Icc a₀ b₀ := by
            intro x hx hIcc
            rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
            have hq_nei : q ≠ p_i := (Finset.mem_erase.mp hq).1
            have hq_SB5 : q ∈ S_B5 := (Finset.mem_erase.mp hq).2
            have hne_i : st0.F q.1 ≠ st0.F p_i.1 := fun h => hq_nei (st0.inj_B5 m ((hmem_SB5 q).mp hq_SB5) ⟨hpi_crit, hpi_B5⟩ h)
            rcases lt_or_gt_of_ne hne_i with hlti | hgti
            · by_cases hlo_q : lo < st0.F q.1
              · have hmem : q ∈ S_between st0 := Finset.mem_filter.mpr ⟨hq_SB5, hlo_q, hlti⟩
                rw [hne_bet] at hmem; exact Finset.notMem_empty q hmem
              · linarith [hIcc.1]
            · linarith [hb₀_above q (Finset.mem_filter.mpr ⟨hq_SB5, hgti⟩), hIcc.2]
          obtain ⟨η, hη_pos, hη_Abot, hη_Btop, hη_gap⟩ :=
            exists_gap_around_Icc_bc (lt_trans hlo_bot ha₀_lo) (by linarith [hc_Ioo.2]) hb₀_top others_vals hdisj_other
          have hB3_B5 : closedWallWindow r_sm slabCut (expandLo (slabLo1 m)) (m + 1) ⊆ slabB5 r_sm slabCut m := fun w hw => by
            rcases m with _ | _ | _ | k
            · exact le_trans hw (hslab_mono (by omega)).le
            · exact le_trans hw (hslab_mono (by omega)).le
            · exact le_trans hw.2 (hslab_mono (by omega)).le
            · exact ⟨le_trans (hslab_mono (by omega)).le hw.1, le_trans hw.2 (hslab_mono (by omega)).le⟩
          have honly_one : ∀ w ∈ closedWallWindow r_sm slabCut (expandLo (slabLo1 m)) (m + 1),
              a₀ - η ≤ st0.F w.1 → st0.F w.1 ≤ b₀ + η → IsCriticalPt 5 (st0.F ∘ Subtype.val) w → w = p_i := by
            intro w hw3 hlo_w hhi_w hcw
            by_contra hne
            have hw_crit : w ∈ critSet := by rw [← st0.crit_eq]; exact hcw
            have hw_val : st0.F w.1 ∈ others_vals := Finset.mem_image.mpr
              ⟨w, Finset.mem_erase.mpr ⟨hne, (hmem_SB5 w).mpr ⟨hw_crit, hB3_B5 hw3⟩⟩, rfl⟩
            rcases hη_gap _ hw_val with hlt | hgt <;> linarith
          have hO1_O5 : slabO1 r_sm slabCut m ⊆ slabO5 r_sm slabCut m :=
            (openWallWindow_subset_expand r_sm hslab_mono _ _).trans (openWallWindow_subset_expand r_sm hslab_mono _ _)
          have hO3_O5 : openWallWindow r_sm slabCut (expandLo (slabLo1 m)) (m + 1) ⊆ slabO5 r_sm slabCut m :=
            openWallWindow_subset_expand r_sm hslab_mono _ _
          obtain ⟨X_new, K_x, T_r, ρ, hKx_cpt, hKx_O1, hXnew_out, hXnew_nn, hXnew_pos, hXnew_walls,
              hTr_cpt, hTr_O3, hTr_band, hpi_Tr, hρ_sm, hρ_Icc, hρ_van, hρ_one, hρ_inv⟩ :=
            exists_wall_trapped_normalized_tube_in_3slab_block hr_cont hr_int hr_prop hslab_step hδ_pos hδ_le
              st0.F_cont st0.F_bot st0.F_top st0.g_sm (fun _ => rfl) st0.X_nn st0.X_pos st0.X_walls
              hpi_O1 (hcrit_no_wall p_i hpi_crit) hpi_src hφip hφi_sm hφis_sm hquad_i
              (a₀ := a₀) (b₀ := b₀) hη_pos hη_Abot (show a₀ < st0.F p_i.1 by linarith [hc_Ioo.2]) hb₀_gt hη_Btop honly_one
          have hother_Tr : ∀ q ∈ critSet, q ≠ p_i → q ∉ T_r := fun q hq hne hqT =>
            hne (honly_one q (openWallWindow_subset_closed _ _ _ _ (hTr_O3 hqT))
              (hTr_band hqT).1 (hTr_band hqT).2 (by rwa [← st0.crit_eq] at hq))
          have hc_avoid : ∀ q ∈ critSet, q ≠ p_i → r_sm q.1 ≤ slabCut (m + 4) → c_new ≠ st0.F q.1 := by
            intro q hq _ hrle hEq; apply hc_not_bad
            exact Finset.mem_image.mpr ⟨q, (hcrit_fin (m + 4)).mem_toFinset.mpr ⟨hq, hrle⟩, hEq.symm⟩
          obtain ⟨st₁, hst₁_X, hst₁_out, hst₁_pi, hst₁_other⟩ :=
            milnor_wall_trapped_shift_step_bc hslab_mono st0 hpi_crit hpi_O1 (lt_trans hlo_bot ha₀_lo) hb₀_top
              ⟨by linarith [hc_Ioo.2], hb₀_gt⟩ ⟨ha₀_c, by linarith [hc_Ioo.2]⟩
              hc_avoid hXnew_nn hXnew_pos hXnew_walls hTr_cpt hpi_Tr hother_Tr
              hρ_sm hρ_Icc hρ_van hρ_one (fun w _ hgw => hρ_inv w hgw)
          exact ⟨st₁, T_r, K_x, hTr_cpt, hTr_O3.trans hO3_O5, hKx_cpt, hKx_O1.trans hO1_O5,
            hst₁_out, fun w hw => by rw [hst₁_X, hXnew_out w hw],
            by rw [hst₁_pi]; exact ⟨by linarith [hc_Ioo.1], hc_Ioo.2⟩, hst₁_other⟩
  exact hind (S_between st).card st hpi_gt_lo hidx_le rfl

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
private lemma move_finset_down_in_slab_bc
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    (hδ_pos : ∀ k : ℕ, 0 < δ_wall k) (hδ_le : ∀ k : ℕ, δ_wall k ≤ 1 / 16)
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (hcrit_fin : ∀ k : ℕ, (critSet ∩ {w | r_sm w.1 ≤ slabCut k}).Finite)
    (hcrit_no_wall : ∀ p ∈ critSet, ∀ j : ℕ, δ_wall j < |r_sm p.1 - slabCut j|)
    (m : ℕ) (k_tgt : Fin 6) {lo hi : ℝ}
    (hlo_bot : A_bot < lo) (hlo_hi : lo < hi) (hhi_top : hi < B_top)
    (S : Finset (CappedInterior U))
    (hS_sub : ∀ p ∈ S, p ∈ critSet ∧ p ∈ slabO1 r_sm slabCut m ∧ critIdx p = k_tgt)
    (st : WallTrappedMorseStateBC r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
    (hS_gt_lo : ∀ p ∈ S, lo < st.F p.1)
    (hbarrier : ∀ q ∈ critSet, (critIdx q).1 < k_tgt.1 → st.F q.1 ≤ lo) :
    ∃ (st' : WallTrappedMorseStateBC r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
      (K_f K_x : Set (CappedInterior U)),
      IsCompact K_f ∧ K_f ⊆ slabO5 r_sm slabCut m ∧
      IsCompact K_x ∧ K_x ⊆ slabO5 r_sm slabCut m ∧
      (∀ z : CappedCylinder U, z ∉ Subtype.val '' K_f → st'.F z = st.F z) ∧
      (∀ w ∉ K_x, st'.X.toFun w = st.X.toFun w) ∧
      (∀ p ∈ S, st'.F p.1 ∈ Set.Ioo lo hi) ∧
      (∀ q ∈ critSet, q ∉ S → st'.F q.1 = st.F q.1) := by
  classical
  induction S using Finset.induction_on generalizing st with
  | empty =>
    exact ⟨st, ∅, ∅, isCompact_empty, Set.empty_subset _, isCompact_empty, Set.empty_subset _,
      fun _ _ => rfl, fun _ _ => rfl, fun _ h => (Finset.notMem_empty _ h).elim, fun _ _ _ => rfl⟩
  | @insert p₀ S' hp₀_not ih =>
    have hp₀_spec := hS_sub p₀ (Finset.mem_insert_self p₀ S')
    have hidx_le : ∀ q ∈ critSet ∩ slabB5 r_sm slabCut m,
        lo < st.F q.1 → st.F q.1 < st.F p₀.1 → (critIdx p₀).1 ≤ (critIdx q).1 := by
      intro q hq hlo_q _
      rw [hp₀_spec.2.2]
      by_contra hlt; push Not at hlt
      linarith [hbarrier q hq.1 hlt]
    obtain ⟨st₁, Kf₁, Kx₁, hKf₁_cpt, hKf₁_O5, hKx₁_cpt, hKx₁_O5, hst₁_out, hst₁_Xout, hst₁_p₀, hst₁_other⟩ :=
      move_single_crit_down_bc hr_cont hr_prop hr_int hslab_step hδ_pos hδ_le hcrit_fin
        hcrit_no_wall st m p₀ hp₀_spec.1 hp₀_spec.2.1 hlo_bot hlo_hi hhi_top
        (hS_gt_lo p₀ (Finset.mem_insert_self p₀ S')) hidx_le
    have hS'_sub : ∀ p ∈ S', p ∈ critSet ∧ p ∈ slabO1 r_sm slabCut m ∧ critIdx p = k_tgt :=
      fun p hp => hS_sub p (Finset.mem_insert_of_mem hp)
    have hS'_gt : ∀ p ∈ S', lo < st₁.F p.1 := fun p hp => by
      have hne : p ≠ p₀ := fun h => hp₀_not (h ▸ hp)
      rw [hst₁_other p (hS'_sub p hp).1 hne]
      exact hS_gt_lo p (Finset.mem_insert_of_mem hp)
    have hbar₁ : ∀ q ∈ critSet, (critIdx q).1 < k_tgt.1 → st₁.F q.1 ≤ lo := fun q hq hlt => by
      have hne : q ≠ p₀ := fun h => by rw [h, hp₀_spec.2.2] at hlt; exact lt_irrefl _ hlt
      rw [hst₁_other q hq hne]; exact hbarrier q hq hlt
    obtain ⟨st₂, Kf₂, Kx₂, hKf₂_cpt, hKf₂_O5, hKx₂_cpt, hKx₂_O5, hst₂_out, hst₂_Xout, hst₂_S', hst₂_other⟩ :=
      ih hS'_sub st₁ hS'_gt hbar₁
    refine ⟨st₂, Kf₁ ∪ Kf₂, Kx₁ ∪ Kx₂, hKf₁_cpt.union hKf₂_cpt, Set.union_subset hKf₁_O5 hKf₂_O5,
      hKx₁_cpt.union hKx₂_cpt, Set.union_subset hKx₁_O5 hKx₂_O5, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rw [hst₂_out z (fun ⟨w, hw, hEq⟩ => hz ⟨w, Or.inr hw, hEq⟩),
        hst₁_out z (fun ⟨w, hw, hEq⟩ => hz ⟨w, Or.inl hw, hEq⟩)]
    · intro w hw
      rw [hst₂_Xout w (fun h => hw (Or.inr h)), hst₁_Xout w (fun h => hw (Or.inl h))]
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · rw [hst₂_other p hp₀_spec.1 hp₀_not]; exact hst₁_p₀
      · exact hst₂_S' p hp'
    · intro q hq hnot
      have hne : q ≠ p₀ := fun h => hnot (h ▸ Finset.mem_insert_self p₀ S')
      have hnot' : q ∉ S' := fun h => hnot (Finset.mem_insert_of_mem h)
      rw [hst₂_other q hq hnot', hst₁_other q hq hne]

private theorem global_downward_pass_bc
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    (hδ_pos : ∀ k : ℕ, 0 < δ_wall k) (hδ_le : ∀ k : ℕ, δ_wall k ≤ 1 / 16)
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (hcrit_fin : ∀ k : ℕ, (critSet ∩ {w | r_sm w.1 ≤ slabCut k}).Finite)
    (hcrit_no_wall : ∀ p ∈ critSet, ∀ j : ℕ, δ_wall j < |r_sm p.1 - slabCut j|)
    (st₀ : WallTrappedMorseStateBC r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
    (k_tgt : Fin 6) {lo hi : ℝ}
    (hlo_bot : A_bot < lo) (hlo_hi : lo < hi) (hhi_top : hi < B_top)
    (hbarrier : ∀ q ∈ critSet, (critIdx q).1 < k_tgt.1 → st₀.F q.1 ≤ lo) :
    ∃ st_inf : WallTrappedMorseStateBC r_sm slabCut δ_wall A_bot B_top s critSet critIdx,
      (∀ p ∈ critSet, critIdx p = k_tgt → st_inf.F p.1 < hi) ∧
      (∀ p ∈ critSet, critIdx p = k_tgt → lo < st₀.F p.1 → st_inf.F p.1 ∈ Set.Ioo lo hi) ∧
      (∀ q ∈ critSet, critIdx q ≠ k_tgt → st_inf.F q.1 = st₀.F q.1) ∧
      (∀ z : CappedCylinder U, z ∉ CappedInterior U →
        ∃ V : Set (CappedCylinder U), IsOpen V ∧ z ∈ V ∧ ∀ y ∈ V, st_inf.F y = st₀.F y) := by
  classical
  have hslab_mono : StrictMono slabCut := strictMono_nat_of_lt_succ fun k => by linarith [hslab_step k]
  have hO1_fin : ∀ m : ℕ, (critSet ∩ slabO1 r_sm slabCut m).Finite := fun m =>
    (hcrit_fin m).subset fun w hw => ⟨hw.1, (slabO1_r_lt m hw.2).le⟩
  let S_m : ℕ → Finset (CappedInterior U) := fun m =>
    (hO1_fin m).toFinset.filter (fun p => critIdx p = k_tgt ∧ lo < st₀.F p.1)
  have hSm_mem : ∀ m p, p ∈ S_m m ↔ p ∈ critSet ∧ p ∈ slabO1 r_sm slabCut m ∧ critIdx p = k_tgt ∧ lo < st₀.F p.1 := by
    intro m p; simp only [S_m, Finset.mem_filter, (hO1_fin m).mem_toFinset, Set.mem_inter_iff]; tauto
  let Inv : ℕ → WallTrappedMorseStateBC r_sm slabCut δ_wall A_bot B_top s critSet critIdx → Prop := fun m st =>
    (∀ q ∈ critSet, (∀ r < m, q ∉ S_m r) → st.F q.1 = st₀.F q.1) ∧
    (∀ r < m, ∀ p ∈ S_m r, st.F p.1 ∈ Set.Ioo lo hi)
  have hstep : ∀ (m : ℕ) (cur : {st : WallTrappedMorseStateBC r_sm slabCut δ_wall A_bot B_top s critSet critIdx // Inv m st}),
      ∃ (nxt : {st : WallTrappedMorseStateBC r_sm slabCut δ_wall A_bot B_top s critSet critIdx // Inv (m + 1) st})
        (Kf Kx : Set (CappedInterior U)),
        IsCompact Kf ∧ Kf ⊆ slabO5 r_sm slabCut m ∧
        IsCompact Kx ∧ Kx ⊆ slabO5 r_sm slabCut m ∧
        (∀ z : CappedCylinder U, z ∉ Subtype.val '' Kf → nxt.1.F z = cur.1.F z) ∧
        (∀ w ∉ Kx, nxt.1.X.toFun w = cur.1.X.toFun w) := by
    intro m ⟨st, hnot_yet, hdone⟩
    have hSm_sub : ∀ p ∈ S_m m, p ∈ critSet ∧ p ∈ slabO1 r_sm slabCut m ∧ critIdx p = k_tgt := fun p hp => by
      have h := (hSm_mem m p).mp hp; exact ⟨h.1, h.2.1, h.2.2.1⟩
    have hSm_gt : ∀ p ∈ S_m m, lo < st.F p.1 := fun p hp => by
      have h := (hSm_mem m p).mp hp
      have hnot_prev : ∀ r < m, p ∉ S_m r := fun r hr hpr =>
        Set.disjoint_left.mp (slabO1_pairwise_disjoint hslab_mono (Nat.ne_of_lt hr)) ((hSm_mem r p).mp hpr).2.1 h.2.1
      rw [hnot_yet p h.1 hnot_prev]; exact h.2.2.2
    have hbar_cur : ∀ q ∈ critSet, (critIdx q).1 < k_tgt.1 → st.F q.1 ≤ lo := fun q hq hlt => by
      have hnot_prev : ∀ r < m, q ∉ S_m r := fun r _ hqr => by
        rw [((hSm_mem r q).mp hqr).2.2.1] at hlt; exact lt_irrefl _ hlt
      rw [hnot_yet q hq hnot_prev]; exact hbarrier q hq hlt
    obtain ⟨st', Kf, Kx, hKf_cpt, hKf_O5, hKx_cpt, hKx_O5, hout, hXout, hSm_in, hother⟩ :=
      move_finset_down_in_slab_bc hr_cont hr_prop hr_int hslab_step hδ_pos hδ_le hcrit_fin
        hcrit_no_wall m k_tgt hlo_bot hlo_hi hhi_top (S_m m) hSm_sub st hSm_gt hbar_cur
    refine ⟨⟨st', ?_, ?_⟩, Kf, Kx, hKf_cpt, hKf_O5, hKx_cpt, hKx_O5, hout, hXout⟩
    · intro q hq hnot
      rw [hother q hq (hnot m (Nat.lt_succ_self m)), hnot_yet q hq (fun r hr => hnot r (Nat.lt_succ_of_lt hr))]
    · intro r hr p hp
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
      · have hnot_m : p ∉ S_m m := fun hpm =>
          Set.disjoint_left.mp (slabO1_pairwise_disjoint hslab_mono (Nat.ne_of_lt hlt))
            ((hSm_mem r p).mp hp).2.1 ((hSm_mem m p).mp hpm).2.1
        rw [hother p ((hSm_mem r p).mp hp).1 hnot_m]; exact hdone r hlt p hp
      · exact hSm_in p hp
  let seq : (m : ℕ) → {st : WallTrappedMorseStateBC r_sm slabCut δ_wall A_bot B_top s critSet critIdx // Inv m st} :=
    Nat.rec ⟨st₀, fun _ _ _ => rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩ (fun m cur => (hstep m cur).choose)
  let stSeq : ℕ → WallTrappedMorseStateBC r_sm slabCut δ_wall A_bot B_top s critSet critIdx := fun m => (seq m).1
  let KfSeq : ℕ → Set (CappedInterior U) := fun m => (hstep m (seq m)).choose_spec.choose
  let KxSeq : ℕ → Set (CappedInterior U) := fun m => (hstep m (seq m)).choose_spec.choose_spec.choose
  have hspec : ∀ m : ℕ,
      IsCompact (KfSeq m) ∧ KfSeq m ⊆ slabO5 r_sm slabCut m ∧
      IsCompact (KxSeq m) ∧ KxSeq m ⊆ slabO5 r_sm slabCut m ∧
      (∀ z : CappedCylinder U, z ∉ Subtype.val '' KfSeq m → (stSeq (m + 1)).F z = (stSeq m).F z) ∧
      (∀ w ∉ KxSeq m, (stSeq (m + 1)).X.toFun w = (stSeq m).X.toFun w) := fun m =>
    (hstep m (seq m)).choose_spec.choose_spec.choose_spec
  have hKf_B5 : ∀ m, KfSeq m ⊆ slabB5 r_sm slabCut m := fun m =>
    (hspec m).2.1.trans (openWallWindow_subset_closed _ _ _ _)
  have hKx_B5 : ∀ m, KxSeq m ⊆ slabB5 r_sm slabCut m := fun m =>
    (hspec m).2.2.2.1.trans (openWallWindow_subset_closed _ _ _ _)
  have hKf_lf_int : LocallyFinite KfSeq := (locallyFinite_slabB5_int hr_cont hslab_step).subset hKf_B5
  have hKx_lf_int : LocallyFinite KxSeq := (locallyFinite_slabB5_int hr_cont hslab_step).subset hKx_B5
  have hKf_lf_cyl : LocallyFinite (fun m => (Subtype.val : CappedInterior U → CappedCylinder U) '' KfSeq m) :=
    (locallyFinite_slabB5_cyl hr_cont hslab_step).subset fun m => Set.image_mono (hKf_B5 m)
  obtain ⟨g_inf, hg_loc, hginf_sm, hginf_morse, hginf_crit_pres, hginf_chart_pres⟩ :=
    exists_locally_finite_limit_of_morse_sequence (n := 5) (fun m => (stSeq m).F ∘ Subtype.val) KfSeq
      (fun m => (stSeq m).g_sm) (fun m => (stSeq m).g_morse) (fun m => (hspec m).1) hKf_lf_int
      (fun m w hw => (hspec m).2.2.2.2.1 w.1 (fun ⟨z, hz, hEq⟩ => hw (Subtype.ext hEq ▸ hz)))
  obtain ⟨F_inf, hFinf_cont, hFinf_int, hFinf_bdry⟩ :=
    exists_continuous_cappedCylinder_extension_of_locallyFinite st₀.F_cont
      (g := fun m => (stSeq m).F ∘ Subtype.val) (fun _ => rfl) hginf_sm.continuous
      (fun m => (hspec m).1) hKf_lf_cyl
      (fun m w hw => (hspec m).2.2.2.2.1 w.1 (fun ⟨z, hz, hEq⟩ => hw (Subtype.ext hEq ▸ hz)))
      (fun w => by obtain ⟨N, _, _, hwU, hEq, _⟩ := hg_loc w; exact ⟨N, hEq w hwU⟩)
  obtain ⟨X_inf, hX_loc⟩ :=
    exists_locally_finite_limit_of_vf_sequence (fun m => (stSeq m).X) KxSeq hKx_lf_int
      (fun m w hw => (hspec m).2.2.2.2.2 w hw)
  have hFinf_comp : (F_inf ∘ Subtype.val : CappedInterior U → ℝ) = g_inf := funext hFinf_int
  have hFinf_bdry_eq : ∀ z : CappedCylinder U, z ∉ CappedInterior U → F_inf z = st₀.F z := fun z hz => by
    obtain ⟨V, _, hzV, hVeq⟩ := hFinf_bdry z hz; exact hVeq z hzV
  have hsim_loc : ∀ w : CappedInterior U, ∃ (N : ℕ) (U_w : Set (CappedInterior U)),
      IsOpen U_w ∧ w ∈ U_w ∧ (∀ y ∈ U_w, g_inf y = (stSeq N).F y.1) ∧
      (∀ y ∈ U_w, X_inf.toFun y = (stSeq N).X.toFun y) := fun w => by
    obtain ⟨Nf, Uf, hUf, hwUf, hEqf, hstabf⟩ := hg_loc w
    obtain ⟨Nx, Ux, hUx, hwUx, hEqx, hstabx⟩ := hX_loc w
    refine ⟨max Nf Nx, Uf ∩ Ux, hUf.inter hUx, ⟨hwUf, hwUx⟩,
      fun y hy => by rw [hEqf y hy.1, ← hstabf (max Nf Nx) (le_max_left _ _) y hy.1]; rfl,
      fun y hy => by rw [hEqx y hy.2, ← hstabx (max Nf Nx) (le_max_right _ _) y hy.2]⟩
  have hB5_stable : ∀ (k : ℕ) (w : CappedInterior U), w ∈ slabB5 r_sm slabCut k →
      ∀ m ≥ k + 6, (stSeq m).F w.1 = (stSeq (k + 6)).F w.1 := by
    intro k w hwk m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc]
      have hnot : w ∉ KfSeq (k + 6 + d) := fun hmem =>
        Set.disjoint_left.mp (slabB5_disjoint_of_add_six hslab_mono (by omega : k + 6 ≤ k + 6 + d))
          hwk (hKf_B5 _ hmem)
      rw [(hspec (k + 6 + d)).2.2.2.2.1 w.1 (fun ⟨z, hz, hEq⟩ => hnot (Subtype.ext hEq ▸ hz)), ih (by omega)]
  have hFinf_eq_B5 : ∀ (k : ℕ) (w : CappedInterior U), w ∈ slabB5 r_sm slabCut k →
      F_inf w.1 = (stSeq (k + 6)).F w.1 := by
    intro k w hwk
    obtain ⟨N, U_w, _, hwU, hEq, hstab⟩ := hg_loc w
    have hM : (stSeq (max N (k + 6))).F w.1 = (stSeq N).F w.1 := hstab (max N (k + 6)) (le_max_left _ _) w hwU
    have hM2 : (stSeq (max N (k + 6))).F w.1 = (stSeq (k + 6)).F w.1 := hB5_stable k w hwk _ (le_max_right _ _)
    rw [hFinf_int w, hEq w hwU]; change (stSeq N).F w.1 = (stSeq (k + 6)).F w.1; rw [← hM, hM2]
  have hcrit_eq_inf : {w : CappedInterior U | IsCriticalPt 5 g_inf w} = critSet := by
    rw [hginf_crit_pres (fun m => (stSeq m).crit_eq.trans st₀.crit_eq.symm)]; exact st₀.crit_eq
  let st_inf : WallTrappedMorseStateBC r_sm slabCut δ_wall A_bot B_top s critSet critIdx := {
    F := F_inf
    X := X_inf
    F_cont := hFinf_cont
    F_bot := fun x => by
      have hnot : cappedBottom U x ∉ CappedInterior U := fun h => by
        have : (0 : ℝ) < (cappedBottom U x).1.2 := h.1; change (0 : ℝ) < 0 at this; exact lt_irrefl _ this
      rw [hFinf_bdry_eq _ hnot]; exact st₀.F_bot x
    F_top := fun u => by
      have hnot : cappedTop U u ∉ CappedInterior U := fun h => by
        have : ((cappedTop U u).1.2 : ℝ) < 1 := h.2; change (1 : ℝ) < 1 at this; exact lt_irrefl _ this
      rw [hFinf_bdry_eq _ hnot]; exact st₀.F_top u
    F_int_bounds := fun w => by
      obtain ⟨N, U_w, _, hwU, hEq, _⟩ := hg_loc w
      rw [hFinf_int w, hEq w hwU]; exact (stSeq N).F_int_bounds w
    g_sm := by rw [hFinf_comp]; exact hginf_sm
    g_morse := by rw [hFinf_comp]; exact hginf_morse
    crit_eq := by rw [hFinf_comp]; exact hcrit_eq_inf
    chart_ex := fun p hp => by
      obtain ⟨φ', h1, h2, h3, h4, h5⟩ := hginf_chart_pres p (critIdx p).1 (fun m => (stSeq m).chart_ex p hp)
      exact ⟨φ', h1, h2, h3, h4, fun y hy => by simpa only [hFinf_int] using h5 y hy⟩
    inj_B5 := fun k p hp q hq hEq => by
      change F_inf p.1 = F_inf q.1 at hEq
      rw [hFinf_eq_B5 k p hp.2, hFinf_eq_B5 k q hq.2] at hEq
      exact (stSeq (k + 6)).inj_B5 k hp hq hEq
    X_nn := fun w => by
      rw [hFinf_comp]
      obtain ⟨N, U_w, hUw, hwU, hEqf, hEqx⟩ := hsim_loc w
      have hev : g_inf =ᶠ[𝓝 w] (stSeq N).F ∘ Subtype.val := by
        filter_upwards [hUw.mem_nhds hwU] with y hy; exact hEqf y hy
      change 0 ≤ mfderivReal 5 g_inf w (X_inf.toFun w)
      rw [mfderivReal_congr_of_eventuallyEq hev, hEqx w hwU]
      exact (stSeq N).X_nn w
    X_pos := fun w => by
      rw [hFinf_comp]
      obtain ⟨N, U_w, hUw, hwU, hEqf, hEqx⟩ := hsim_loc w
      have hev : g_inf =ᶠ[𝓝 w] (stSeq N).F ∘ Subtype.val := by
        filter_upwards [hUw.mem_nhds hwU] with y hy; exact hEqf y hy
      change 0 < mfderivReal 5 g_inf w (X_inf.toFun w) ↔ _
      rw [mfderivReal_congr_of_eventuallyEq hev, hEqx w hwU, isCriticalPt_congr_of_eventuallyEq hev]
      exact (stSeq N).X_pos w
    X_walls := ⟨fun k w hwall => by
        obtain ⟨N, U_w, _, hwU, _, hEqx⟩ := hsim_loc w
        change if s then 0 < mfderivReal 5 (r_sm ∘ Subtype.val) w (X_inf.toFun w)
          else mfderivReal 5 (r_sm ∘ Subtype.val) w (X_inf.toFun w) < 0
        rw [hEqx w hwU]; exact (stSeq N).X_walls.1 k w hwall,
      fun k w hwall => by
        obtain ⟨N, U_w, _, hwU, _, hEqx⟩ := hsim_loc w
        change if s then mfderivReal 5 (r_sm ∘ Subtype.val) w (X_inf.toFun w) < 0
          else 0 < mfderivReal 5 (r_sm ∘ Subtype.val) w (X_inf.toFun w)
        rw [hEqx w hwU]; exact (stSeq N).X_walls.2 k w hwall⟩ }
  refine ⟨st_inf, ?_, ?_, ?_, hFinf_bdry⟩
  · intro p hp hidx
    obtain ⟨m, hm⟩ := exists_slabO1_of_no_wall hslab_step hδ_pos (hcrit_no_wall p hp)
    change F_inf p.1 < hi
    rw [hFinf_eq_B5 m p (slabO1_subset_slabB5 hslab_mono m hm)]
    by_cases hgt : lo < st₀.F p.1
    · exact ((seq (m + 6)).2.2 m (by omega) p ((hSm_mem m p).mpr ⟨hp, hm, hidx, hgt⟩)).2
    · have hnot_all : ∀ r < m + 6, p ∉ S_m r := fun r _ hpr => hgt ((hSm_mem r p).mp hpr).2.2.2
      rw [(seq (m + 6)).2.1 p hp hnot_all]; linarith
  · intro p hp hidx hgt
    obtain ⟨m, hm⟩ := exists_slabO1_of_no_wall hslab_step hδ_pos (hcrit_no_wall p hp)
    change F_inf p.1 ∈ Set.Ioo lo hi
    rw [hFinf_eq_B5 m p (slabO1_subset_slabB5 hslab_mono m hm)]
    exact (seq (m + 6)).2.2 m (by omega) p ((hSm_mem m p).mpr ⟨hp, hm, hidx, hgt⟩)
  · intro q hq hne
    obtain ⟨m, hm⟩ := exists_slabO1_of_no_wall hslab_step hδ_pos (hcrit_no_wall q hq)
    change F_inf q.1 = st₀.F q.1
    rw [hFinf_eq_B5 m q (slabO1_subset_slabB5 hslab_mono m hm)]
    exact (seq (m + 6)).2.1 q hq (fun r _ hqr => hne ((hSm_mem r q).mp hqr).2.2.1)

private theorem global_upward_pass_bc
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    (hδ_pos : ∀ k : ℕ, 0 < δ_wall k) (hδ_le : ∀ k : ℕ, δ_wall k ≤ 1 / 16)
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (hcrit_fin : ∀ k : ℕ, (critSet ∩ {w | r_sm w.1 ≤ slabCut k}).Finite)
    (hcrit_no_wall : ∀ p ∈ critSet, ∀ j : ℕ, δ_wall j < |r_sm p.1 - slabCut j|)
    (st₀ : WallTrappedMorseStateBC r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
    (k_tgt : Fin 6) {lo hi : ℝ}
    (hlo_bot : A_bot < lo) (hlo_hi : lo < hi) (hhi_top : hi < B_top)
    (hbarrier : ∀ q ∈ critSet, k_tgt.1 < (critIdx q).1 → hi ≤ st₀.F q.1) :
    ∃ st_inf : WallTrappedMorseStateBC r_sm slabCut δ_wall A_bot B_top s critSet critIdx,
      (∀ p ∈ critSet, critIdx p = k_tgt → lo < st_inf.F p.1) ∧
      (∀ p ∈ critSet, critIdx p = k_tgt → st₀.F p.1 < hi → st_inf.F p.1 ∈ Set.Ioo lo hi) ∧
      (∀ q ∈ critSet, critIdx q ≠ k_tgt → st_inf.F q.1 = st₀.F q.1) ∧
      (∀ z : CappedCylinder U, z ∉ CappedInterior U →
        ∃ V : Set (CappedCylinder U), IsOpen V ∧ z ∈ V ∧ ∀ y ∈ V, st_inf.F y = st₀.F y) := by
  let k' : Fin 6 := ⟨5 - k_tgt.1, by omega⟩
  obtain ⟨st_neg', hlt, hIoo, hother, hbdry⟩ :=
    global_downward_pass_bc hr_cont hr_prop hr_int hslab_step hδ_pos hδ_le hcrit_fin
      hcrit_no_wall st₀.neg k' (lo := -hi) (hi := -lo)
      (by linarith) (by linarith) (by linarith)
      (fun q hq hlt' => by
        change -st₀.F q.1 ≤ -hi
        have hgt : k_tgt.1 < (critIdx q).1 := by
          change 5 - (critIdx q).1 < 5 - k_tgt.1 at hlt'; omega
        linarith [hbarrier q hq hgt])
  refine ⟨st_neg'.unneg, ?_, ?_, ?_, ?_⟩
  · intro p hp hidx
    have h1 := hlt p hp (Fin.ext (by change 5 - (critIdx p).1 = 5 - k_tgt.1; rw [hidx]))
    change lo < -st_neg'.F p.1; linarith
  · intro p hp hidx hlt0
    have h1 := hIoo p hp (Fin.ext (by change 5 - (critIdx p).1 = 5 - k_tgt.1; rw [hidx]))
      (show -hi < -st₀.F p.1 by linarith)
    exact ⟨show lo < -st_neg'.F p.1 by linarith [h1.2], show -st_neg'.F p.1 < hi by linarith [h1.1]⟩
  · intro q hq hne
    have hne' : (⟨5 - (critIdx q).1, by omega⟩ : Fin 6) ≠ k' := fun h => hne (Fin.ext (by
      have := congrArg Fin.val h; dsimp [k'] at this; omega))
    change -st_neg'.F q.1 = st₀.F q.1
    rw [hother q hq hne']; change -(-st₀.F q.1) = st₀.F q.1; ring
  · intro z hz
    obtain ⟨V, hV_open, hzV, hVeq⟩ := hbdry z hz
    refine ⟨V, hV_open, hzV, fun y hy => ?_⟩
    change -st_neg'.F y = st₀.F y
    rw [hVeq y hy]; change -(-st₀.F y) = st₀.F y; ring

set_option maxHeartbeats 1200000 in
/-- **UNCONDITIONAL Wall-Trapped Self-Indexed Morse Structure WITH `CappedBoundaryCollarData5D`
(`exists_wall_trapped_self_indexed_structure_with_boundaryCollar_5d`)**:
For ANY `(P, U, hU, D, eU, Wctrl)`, constructs BOTH a complete
`S : WallTrappedSelfIndexedStructure hU D eU δ` (with `S.Wctrl = Wctrl`) AND genuine natural
boundary collar data `C_col : CappedBoundaryCollarData5D S` with ZERO external hypotheses! -/
theorem exists_wall_trapped_self_indexed_structure_with_boundaryCollar_5d
    {U : Set P} (hU : IsOpen U)
    (D : CappedProperEndData U)
    (eU : U ≃ₜ Euc4)
    {δ : ControlRadius}
    (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ) :
    ∃ (S : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S),
      S.Wctrl = Wctrl := by
  classical
  obtain ⟨r_sm, slabCut₀, F_morse, V₀'', V₁'', β, X_trap, δ_wall₀,
    hr_cont, hr_int, hr_close, hr_prop, _, hslab₀_Ioo, hslab₀_step,
    hFm_cont, hFm_int, hV₀''_open, hV₁''_open, hV₀₁''_disj, hM₀_V₀'', hM₁_V₁'', hV₁''_sub,
    hβ_cd, hβ_bound, hFm_collar, hr_indep_bot, hr_indep_top, hr_bot_sm, hr_top_sm,
    hFm_bot, hFm_top, hFm_bounds, hFm_morse, hFm_inj, hFm_crit_fin,
    hδ₀_pos, hXtrap_nn, hXtrap_pos, hwall₀_even, hwall₀_odd⟩ :=
    exists_wall_trapped_gradient_with_boundaryCollar_5d hU D eU Wctrl (a := fun k : ℕ => (k : ℝ) + 1)
      (fun k => by push_cast; linarith)
  have hpert_wall : ∀ k : ℕ, ∃ (t d : ℝ),
      t ∈ Set.Ioo ((k : ℝ) + 3 / 4) ((k : ℝ) + 5 / 4) ∧
      |t - slabCut₀ k| < min (δ_wall₀ k / 4) (1 / 32) ∧
      0 < d ∧ d ≤ min (δ_wall₀ k / 4) (1 / 16) ∧
      ∀ w : CappedInterior U, IsCriticalPt 5 (F_morse ∘ Subtype.val) w → d < |r_sm w.1 - t| := by
    intro k
    have hk_Ioo := hslab₀_Ioo k
    have hlo_k : (k : ℝ) + 3 / 4 < slabCut₀ k := by linarith [hk_Ioo.1]
    have hhi_k : slabCut₀ k < (k : ℝ) + 5 / 4 := by linarith [hk_Ioo.2]
    let ε_k : ℝ := min (min (δ_wall₀ k / 4) (1 / 32))
      (min ((slabCut₀ k - ((k : ℝ) + 3 / 4)) / 2) ((((k : ℝ) + 5 / 4) - slabCut₀ k) / 2))
    have hεk_pos : 0 < ε_k := lt_min (lt_min (by linarith [hδ₀_pos k]) (by norm_num)) (lt_min (by linarith) (by linarith))
    let Crit_k : Finset (CappedInterior U) := (hFm_crit_fin (k + 1)).toFinset
    let S_k : Finset ℝ := Crit_k.image (fun w => r_sm w.1)
    obtain ⟨t, ht_Ioo, ht_not⟩ := (Set.Ioo_infinite (show slabCut₀ k - ε_k < slabCut₀ k + ε_k by linarith)).exists_notMem_finset S_k
    have ht_dist : |t - slabCut₀ k| < ε_k := abs_lt.mpr ⟨by linarith [ht_Ioo.1], by linarith [ht_Ioo.2]⟩
    have ht_min : |t - slabCut₀ k| < min (δ_wall₀ k / 4) (1 / 32) :=
      lt_of_lt_of_le ht_dist (min_le_left _ _)
    have ht_band : t ∈ Set.Ioo ((k : ℝ) + 3 / 4) ((k : ℝ) + 5 / 4) := by
      have h1 : ε_k ≤ (slabCut₀ k - ((k : ℝ) + 3 / 4)) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : ε_k ≤ (((k : ℝ) + 5 / 4) - slabCut₀ k) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [ht_Ioo.1], by linarith [ht_Ioo.2]⟩
    have hd_ex : ∃ d > 0, d ≤ min (δ_wall₀ k / 4) (1 / 16) ∧ ∀ x ∈ S_k, d < |x - t| := by
      let d₀ : ℝ := min (δ_wall₀ k / 4) (1 / 16)
      have hd₀_pos : 0 < d₀ := lt_min (by linarith [hδ₀_pos k]) (by norm_num)
      by_cases hne : S_k.Nonempty
      · obtain ⟨x₀, hx₀, hmin⟩ := S_k.exists_min_image (fun x => |x - t|) hne
        have hpos : 0 < |x₀ - t| := abs_pos.mpr (sub_ne_zero.mpr fun hEq => ht_not (hEq ▸ hx₀))
        refine ⟨min d₀ (|x₀ - t| / 2), lt_min hd₀_pos (half_pos hpos), min_le_left _ _, fun x hx => ?_⟩
        exact lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le (half_lt_self hpos) (hmin x hx))
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨d₀, hd₀_pos, le_rfl, fun x hx => by rw [hne] at hx; exact (Finset.notMem_empty x hx).elim⟩
    obtain ⟨d, hd_pos, hd_le, hd_gap⟩ := hd_ex
    refine ⟨t, d, ht_band, ht_min, hd_pos, hd_le, fun w hcw => ?_⟩
    by_cases hle : r_sm w.1 ≤ slabCut₀ (k + 1)
    · exact hd_gap (r_sm w.1) (Finset.mem_image.mpr ⟨w, (hFm_crit_fin (k + 1)).mem_toFinset.mpr ⟨hcw, hle⟩, rfl⟩)
    · push Not at hle
      have h1 : t - slabCut₀ k < 1 / 32 := (abs_lt.mp (lt_of_lt_of_le ht_min (min_le_right _ _))).2
      have h2 : d ≤ 1 / 16 := hd_le.trans (min_le_right _ _)
      have h3 := hslab₀_step k
      rw [abs_of_pos (by linarith)]; linarith
  choose slabCut δ_wall hslab_Ioo hslab_near hδ_pos hδ_le_min hcrit_no_wall₀ using hpert_wall
  have hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1) := fun k => by
    have h1 := (hslab_Ioo k).2; have h2 := (hslab_Ioo (k + 1)).1; push_cast at h2; linarith
  have hslab_mono : StrictMono slabCut := strictMono_nat_of_lt_succ fun k => by linarith [hslab_step k]
  have hδ_le : ∀ k : ℕ, δ_wall k ≤ 1 / 16 := fun k => (hδ_le_min k).trans (min_le_right _ _)
  have hXtrap_walls : HasAlternatingWallSigns r_sm slabCut δ_wall true X_trap := by
    have hclose : ∀ (k : ℕ) (w : CappedInterior U), |r_sm w.1 - slabCut k| ≤ δ_wall k → |r_sm w.1 - slabCut₀ k| < δ_wall₀ k := fun k w hw => by
      have h1 : |slabCut k - slabCut₀ k| < δ_wall₀ k / 4 := lt_of_lt_of_le (hslab_near k) (min_le_left _ _)
      have h2 : δ_wall k ≤ δ_wall₀ k / 4 := (hδ_le_min k).trans (min_le_left _ _)
      have htri : |r_sm w.1 - slabCut₀ k| ≤ |r_sm w.1 - slabCut k| + |slabCut k - slabCut₀ k| := by
        simpa [sub_add_sub_cancel] using abs_add_le (r_sm w.1 - slabCut k) (slabCut k - slabCut₀ k)
      linarith [hδ₀_pos k]
    exact ⟨fun k w hw => by simpa using hwall₀_even k w (hclose (2 * k) w hw),
      fun k w hw => by simpa using hwall₀_odd k w (hclose (2 * k + 1) w hw)⟩
  let F₀ : CappedCylinder U → ℝ := fun z => 6 * F_morse z - 1 / 2
  have hF₀_comp : (F₀ ∘ Subtype.val : CappedInterior U → ℝ) = fun w => 6 * (F_morse ∘ Subtype.val) w + (-(1 / 2 : ℝ)) := by
    funext w; dsimp [F₀]; ring
  have hF₀_cont : Continuous F₀ := (continuous_const.mul hFm_cont).sub continuous_const
  have hF₀_int_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (F₀ ∘ Subtype.val : CappedInterior U → ℝ) :=
    (contMDiff_const.mul hFm_int).sub contMDiff_const
  have haff := isCriticalPt_and_isMorse_affine_bc hFm_int (a := 6) (b := -(1 / 2 : ℝ)) (by norm_num)
  have hcrit_iff₀ : ∀ w, IsCriticalPt 5 (F₀ ∘ Subtype.val) w ↔ IsCriticalPt 5 (F_morse ∘ Subtype.val) w := fun w => by
    rw [hF₀_comp]; exact haff.1 w
  have hF₀_morse : IsMorse 5 (F₀ ∘ Subtype.val : CappedInterior U → ℝ) := by
    rw [hF₀_comp]; exact haff.2 hFm_morse
  let critSet : Set (CappedInterior U) := {w : CappedInterior U | IsCriticalPt 5 (F₀ ∘ Subtype.val) w}
  have hcrit_fin : ∀ k : ℕ, (critSet ∩ {w | r_sm w.1 ≤ slabCut k}).Finite := fun k =>
    (hFm_crit_fin (k + 1)).subset fun w ⟨hcw, hrle⟩ => by
      have hrle' : r_sm w.1 ≤ slabCut k := hrle
      have h1 : slabCut k - slabCut₀ k < 1 / 32 := (abs_lt.mp (lt_of_lt_of_le (hslab_near k) (min_le_right _ _))).2
      exact ⟨(hcrit_iff₀ w).mp hcw, by linarith [hslab₀_step k]⟩
  have hcrit_no_wall : ∀ p ∈ critSet, ∀ j : ℕ, δ_wall j < |r_sm p.1 - slabCut j| := fun p hp j =>
    hcrit_no_wall₀ j p ((hcrit_iff₀ p).mp hp)
  have hidx_chart : ∀ p : CappedInterior U, ∃ j : Fin 6,
      p ∈ critSet →
      (∃ φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5),
        p ∈ φ.source ∧ φ p = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.target, F₀ (φ.symm y).1 = F₀ p.1 + morseQuad j.1 5 y) ∧
      (∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5)),
        p ∈ φ'.source → φ' p = 0 →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ' φ'.source →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ'.symm φ'.target →
        (∀ y ∈ φ'.target, F₀ (φ'.symm y).1 = F₀ p.1 + morseQuad k' 5 y) →
        k' = j.1) := by
    intro p
    by_cases hp : p ∈ critSet
    · obtain ⟨k, hk5, φ, hps, hφp, hφ_sm, hφs_sm, hquad⟩ := exists_smooth_morse_chart hF₀_int_sm hF₀_morse p hp
      obtain ⟨k₀, _, huniq₀, _⟩ := morse_critical_point_chart_and_index hF₀_int_sm hF₀_morse p hp
      have hk_eq : k = k₀ := huniq₀ k hk5 φ hps hφp (hφ_sm.of_le (by simp)) (hφs_sm.of_le (by simp)) hquad
      subst hk_eq
      exact ⟨⟨k, Nat.lt_succ_of_le hk5⟩, fun _ => ⟨⟨φ, hps, hφp, hφ_sm, hφs_sm, hquad⟩, huniq₀⟩⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose critIdx hcritIdx_spec using hidx_chart
  have hXtrap_lie₀ : ∀ w, X_trap.lieDeriv (F₀ ∘ Subtype.val) w = 6 * X_trap.lieDeriv (F_morse ∘ Subtype.val) w := by
    intro w
    let f_aff : ℝ → ℝ := fun t => 6 * t - 1 / 2
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc 5)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ)) w
      (f := F_morse ∘ Subtype.val) (g := f_aff)
      (mdifferentiableAt_iff_differentiableAt.mpr ((differentiableAt_id.const_mul 6).sub (differentiableAt_const _)))
      ((hFm_int w).mdifferentiableAt (by simp))
    have hlin_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f_aff (F_morse w.1) = fderiv ℝ f_aff (F_morse w.1) := by
      have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f_aff (F_morse w.1) :=
        mdifferentiableAt_iff_differentiableAt.mpr ((differentiableAt_id.const_mul 6).sub (differentiableAt_const _))
      ext; simp [mfderiv, hm, writtenInExtChartAt, extChartAt, fderivWithin_univ]; rfl
    have h1 : (mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) (f_aff ∘ (F_morse ∘ Subtype.val)) w (X_trap.toFun w) : ℝ) =
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f_aff (F_morse w.1)
          ((mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) (F_morse ∘ Subtype.val) w) (X_trap.toFun w)) : ℝ) :=
      congrArg (fun L => (L (X_trap.toFun w) : ℝ)) hcomp
    have h2 : fderiv ℝ f_aff (F_morse w.1) (X_trap.lieDeriv (F_morse ∘ Subtype.val) w) =
        6 * X_trap.lieDeriv (F_morse ∘ Subtype.val) w := by
      have hd : HasDerivAt f_aff 6 (F_morse w.1) := by
        simpa [f_aff] using ((hasDerivAt_id (F_morse w.1)).const_mul (6 : ℝ)).sub_const (1 / 2 : ℝ)
      rw [hd.hasFDerivAt.fderiv]; simp [mul_comm]
    exact h1.trans ((congrArg (fun L => (L ((mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) (F_morse ∘ Subtype.val) w) (X_trap.toFun w)) : ℝ)) hlin_d).trans h2)
  let st₀ : WallTrappedMorseStateBC r_sm slabCut δ_wall (-(1 / 2 : ℝ)) (11 / 2 : ℝ) true critSet critIdx := {
    F := F₀
    X := X_trap
    F_cont := hF₀_cont
    F_bot := fun x => Or.inl (by dsimp [F₀]; rw [hFm_bot x]; norm_num)
    F_top := fun u => Or.inr (by dsimp [F₀]; rw [hFm_top u]; norm_num)
    F_int_bounds := fun w => ⟨by dsimp [F₀]; linarith [(hFm_bounds w).1], by dsimp [F₀]; linarith [(hFm_bounds w).2]⟩
    g_sm := hF₀_int_sm
    g_morse := hF₀_morse
    crit_eq := rfl
    chart_ex := fun p hp => (hcritIdx_spec p hp).1
    inj_B5 := fun _ p hp q hq hEq => hFm_inj ((hcrit_iff₀ p).mp hp.1) ((hcrit_iff₀ q).mp hq.1)
      (by change 6 * F_morse p.1 - 1 / 2 = 6 * F_morse q.1 - 1 / 2 at hEq; change F_morse p.1 = F_morse q.1; linarith)
    X_nn := fun w => by rw [hXtrap_lie₀ w]; linarith [hXtrap_nn w]
    X_pos := fun w => by
      rw [hXtrap_lie₀ w, hcrit_iff₀ w]
      constructor
      · intro h; exact (hXtrap_pos w).mp (by linarith)
      · intro h; linarith [(hXtrap_pos w).mpr h]
    X_walls := hXtrap_walls }
  -- 6 upward passes preserving open boundary-collar neighborhoods!
  have hup_passes : ∀ d : ℕ, d ≤ 6 →
      ∃ st : WallTrappedMorseStateBC r_sm slabCut δ_wall (-(1 / 2 : ℝ)) (11 / 2 : ℝ) true critSet critIdx,
        (∀ p ∈ critSet, 6 - d ≤ (critIdx p).1 → ((critIdx p).1 : ℝ) - 1 / 4 < st.F p.1) ∧
        (∀ z : CappedCylinder U, z ∉ CappedInterior U →
          ∃ V : Set (CappedCylinder U), IsOpen V ∧ z ∈ V ∧ ∀ y ∈ V, st.F y = F₀ y) := by
    intro d
    induction d with
    | zero => intro _; exact ⟨st₀, fun p _ h => by have := (critIdx p).2; omega,
        fun z _ => ⟨Set.univ, isOpen_univ, trivial, fun _ _ => rfl⟩⟩
    | succ d ih =>
      intro hd6
      obtain ⟨st, hge_prev, hbdry_prev⟩ := ih (Nat.le_of_succ_le hd6)
      let j : Fin 6 := ⟨6 - (d + 1), by omega⟩
      have hbar : ∀ q ∈ critSet, j.1 < (critIdx q).1 → (j.1 : ℝ) + 1 / 4 ≤ st.F q.1 := fun q hq hlt => by
        have hstep_q : (j.1 : ℝ) + 1 ≤ ((critIdx q).1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hq_lo := hge_prev q hq (by dsimp [j] at hlt; omega)
        linarith
      obtain ⟨st', hgt_j, _, hother_j, hbdry_j⟩ :=
        global_upward_pass_bc hr_cont hr_prop hr_int hslab_step hδ_pos hδ_le hcrit_fin
          hcrit_no_wall st j (lo := (j.1 : ℝ) - 1 / 4) (hi := (j.1 : ℝ) + 1 / 4)
          (by have : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _; linarith)
          (by linarith)
          (by have : (j.1 : ℝ) ≤ 5 := (by exact_mod_cast Nat.le_of_lt_succ j.2); linarith)
          hbar
      refine ⟨st', fun p hp hge => ?_, fun z hz => ?_⟩
      · by_cases heq : critIdx p = j
        · rw [heq]; exact hgt_j p hp heq
        · rw [hother_j p hp heq]
          exact hge_prev p hp (by have hne : (critIdx p).1 ≠ j.1 := fun h => heq (Fin.ext h); dsimp [j] at hne; omega)
      · obtain ⟨V₁, hV₁_open, hzV₁, hV₁_eq⟩ := hbdry_j z hz
        obtain ⟨V₂, hV₂_open, hzV₂, hV₂_eq⟩ := hbdry_prev z hz
        exact ⟨V₁ ∩ V₂, hV₁_open.inter hV₂_open, ⟨hzV₁, hzV₂⟩, fun y hy => (hV₁_eq y hy.1).trans (hV₂_eq y hy.2)⟩
  obtain ⟨st_up, hup_all, hup_bdry⟩ := hup_passes 6 le_rfl
  -- 6 downward passes preserving open boundary-collar neighborhoods!
  have hdn_passes : ∀ d : ℕ, d ≤ 6 →
      ∃ st : WallTrappedMorseStateBC r_sm slabCut δ_wall (-(1 / 2 : ℝ)) (11 / 2 : ℝ) true critSet critIdx,
        (∀ p ∈ critSet, ((critIdx p).1 : ℝ) - 1 / 4 < st.F p.1) ∧
        (∀ p ∈ critSet, (critIdx p).1 < d → st.F p.1 < ((critIdx p).1 : ℝ) + 1 / 4) ∧
        (∀ z : CappedCylinder U, z ∉ CappedInterior U →
          ∃ V : Set (CappedCylinder U), IsOpen V ∧ z ∈ V ∧ ∀ y ∈ V, st.F y = F₀ y) := by
    intro d
    induction d with
    | zero => intro _; exact ⟨st_up, fun p hp => hup_all p hp (by omega),
        fun _ _ h => (Nat.not_lt_zero _ h).elim, hup_bdry⟩
    | succ d ih =>
      intro hd6
      obtain ⟨st, hlo_all, hhi_prev, hbdry_prev⟩ := ih (Nat.le_of_succ_le hd6)
      let j : Fin 6 := ⟨d, by omega⟩
      have hbar : ∀ q ∈ critSet, (critIdx q).1 < j.1 → st.F q.1 ≤ (j.1 : ℝ) - 1 / 4 := fun q hq hlt => by
        have hstep_q : ((critIdx q).1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hq_hi := hhi_prev q hq hlt
        linarith
      obtain ⟨st', hlt_j, hIoo_j, hother_j, hbdry_j⟩ :=
        global_downward_pass_bc hr_cont hr_prop hr_int hslab_step hδ_pos hδ_le hcrit_fin
          hcrit_no_wall st j (lo := (j.1 : ℝ) - 1 / 4) (hi := (j.1 : ℝ) + 1 / 4)
          (by have : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _; linarith)
          (by linarith)
          (by have : (j.1 : ℝ) ≤ 5 := (by exact_mod_cast Nat.le_of_lt_succ j.2); linarith)
          hbar
      refine ⟨st', fun p hp => ?_, fun p hp hlt => ?_, fun z hz => ?_⟩
      · by_cases heq : critIdx p = j
        · rw [heq]; exact (hIoo_j p hp heq (by rw [← heq]; exact hlo_all p hp)).1
        · rw [hother_j p hp heq]; exact hlo_all p hp
      · by_cases heq : critIdx p = j
        · rw [heq]; exact hlt_j p hp heq
        · rw [hother_j p hp heq]
          exact hhi_prev p hp (by have hne : (critIdx p).1 ≠ j.1 := fun h => heq (Fin.ext h); dsimp [j] at hne; omega)
      · obtain ⟨V₁, hV₁_open, hzV₁, hV₁_eq⟩ := hbdry_j z hz
        obtain ⟨V₂, hV₂_open, hzV₂, hV₂_eq⟩ := hbdry_prev z hz
        exact ⟨V₁ ∩ V₂, hV₁_open.inter hV₂_open, ⟨hzV₁, hzV₂⟩, fun y hy => (hV₁_eq y hy.1).trans (hV₂_eq y hy.2)⟩
  obtain ⟨st_self, hself_lo, hself_hi, hself_bdry_nhd⟩ := hdn_passes 6 le_rfl
  -- Open collar neighborhoods `W_bot ⊇ M₀` and `W_top ⊇ M₁` where `st_self.F = F₀`!
  have hbot_not_int : ∀ x : P, cappedBottom U x ∉ CappedInterior U := fun x h => by
    have : (0 : ℝ) < (cappedBottom U x).1.2 := h.1; change (0 : ℝ) < 0 at this; exact lt_irrefl _ this
  have htop_not_int : ∀ u : U, cappedTop U u ∉ CappedInterior U := fun u h => by
    have : ((cappedTop U u).1.2 : ℝ) < 1 := h.2; change (1 : ℝ) < 1 at this; exact lt_irrefl _ this
  choose V_bot hVbot_open hVbot_mem hVbot_eq using fun x : P => hself_bdry_nhd (cappedBottom U x) (hbot_not_int x)
  choose V_top hVtop_open hVtop_mem hVtop_eq using fun u : U => hself_bdry_nhd (cappedTop U u) (htop_not_int u)
  let V₀_col : Set (CappedCylinder U) := V₀'' ∩ ⋃ x : P, V_bot x
  let V₁_col : Set (CappedCylinder U) := V₁'' ∩ ⋃ u : U, V_top u
  have hV₀col_open : IsOpen V₀_col := hV₀''_open.inter (isOpen_iUnion hVbot_open)
  have hV₁col_open : IsOpen V₁_col := hV₁''_open.inter (isOpen_iUnion hVtop_open)
  have hFself_eq_F₀_col : ∀ w ∈ V₀_col ∪ V₁_col, st_self.F w = F₀ w := by
    rintro w (⟨_, hw⟩ | ⟨_, hw⟩)
    · rcases Set.mem_iUnion.mp hw with ⟨x, hwx⟩; exact hVbot_eq x w hwx
    · rcases Set.mem_iUnion.mp hw with ⟨u, hwu⟩; exact hVtop_eq u w hwu
  have hFself_bot : ∀ x : P, st_self.F (cappedBottom U x) = -(1 / 2 : ℝ) := fun x => by
    rw [hVbot_eq x _ (hVbot_mem x)]; dsimp [F₀]; rw [hFm_bot x]; norm_num
  have hFself_top : ∀ u : U, st_self.F (cappedTop U u) = (11 / 2 : ℝ) := fun u => by
    rw [hVtop_eq u _ (hVtop_mem u)]; dsimp [F₀]; rw [hFm_top u]; norm_num
  have hself_Ioo : ∀ w : CappedInterior U, IsCriticalPt 5 (st_self.F ∘ Subtype.val) w →
      st_self.F w.1 ∈ Set.Ioo (((critIdx w).1 : ℝ) - 1 / 4) (((critIdx w).1 : ℝ) + 1 / 4) := fun w hcw => by
    have hw_c : w ∈ critSet := by rw [← st_self.crit_eq]; exact hcw
    exact ⟨hself_lo w hw_c, hself_hi w hw_c (critIdx w).2⟩
  have hreg_five : ∀ (j : Fin 5) (w : CappedInterior U), st_self.F w.1 = (j.1 : ℝ) + 1 / 2 →
      ¬ IsCriticalPt 5 (st_self.F ∘ Subtype.val) w := fun j w hw hcw => by
    have hIoo := hself_Ioo w hcw; rw [hw] at hIoo
    have hle_or_ge : (critIdx w).1 ≤ j.1 ∨ j.1 + 1 ≤ (critIdx w).1 := by omega
    rcases hle_or_ge with hle | hge
    · have : ((critIdx w).1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hle
      linarith [hIoo.2]
    · have : (j.1 : ℝ) + 1 ≤ ((critIdx w).1 : ℝ) := by exact_mod_cast hge
      linarith [hIoo.1]
  have hidx_uniq : ∀ p : CappedInterior U, IsCriticalPt 5 (st_self.F ∘ Subtype.val) p →
      ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5)),
        p ∈ φ'.source → φ' p = 0 →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ' φ'.source →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ'.symm φ'.target →
        (∀ y ∈ φ'.target, st_self.F (φ'.symm y).1 = st_self.F p.1 + morseQuad k' 5 y) →
        k' = (critIdx p).1 := fun p hp k' hk' φ' h1 h2 h3 h4 h5 => by
    have hp_c : p ∈ critSet := by rw [← st_self.crit_eq]; exact hp
    obtain ⟨k₀, _, huniq, _⟩ := morse_critical_point_chart_and_index st_self.g_sm st_self.g_morse p hp
    obtain ⟨φ₀, hp0, hφ0p, hφ0_sm, hφ0s_sm, hquad0⟩ := st_self.chart_ex p hp_c
    have h1_eq := huniq k' hk' φ' h1 h2 h3 h4 h5
    have h2_eq := huniq (critIdx p).1 (Nat.le_of_lt_succ (critIdx p).2) φ₀ hp0 hφ0p
      (hφ0_sm.of_le (by simp)) (hφ0s_sm.of_le (by simp)) hquad0
    omega
  let layer : Fin 6 → Set (CappedCylinder U) := fun k =>
    if k.1 = 0 then {w | st_self.F w ≤ 1 / 2}
    else if k.1 = 5 then {w | 9 / 2 ≤ st_self.F w}
    else {w | (k.1 : ℝ) - 1 / 2 ≤ st_self.F w ∧ st_self.F w ≤ (k.1 : ℝ) + 1 / 2}
  have hlayer_closed : ∀ k : Fin 6, IsClosed (layer k) := by
    intro k; fin_cases k
    · exact isClosed_le st_self.F_cont continuous_const
    · exact (isClosed_le continuous_const st_self.F_cont).inter (isClosed_le st_self.F_cont continuous_const)
    · exact (isClosed_le continuous_const st_self.F_cont).inter (isClosed_le st_self.F_cont continuous_const)
    · exact (isClosed_le continuous_const st_self.F_cont).inter (isClosed_le st_self.F_cont continuous_const)
    · exact (isClosed_le continuous_const st_self.F_cont).inter (isClosed_le st_self.F_cont continuous_const)
    · exact isClosed_le continuous_const st_self.F_cont
  have hlayer_cover : (⋃ k : Fin 6, layer k) = Set.univ := by
    ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases h0 : st_self.F w ≤ 1 / 2
    · exact ⟨⟨0, by omega⟩, by simpa [layer] using h0⟩
    · by_cases h1 : st_self.F w ≤ 3 / 2
      · exact ⟨⟨1, by omega⟩, by simp only [layer]; norm_num; exact ⟨by linarith, h1⟩⟩
      · by_cases h2 : st_self.F w ≤ 5 / 2
        · exact ⟨⟨2, by omega⟩, by simp only [layer]; norm_num; exact ⟨by linarith, h2⟩⟩
        · by_cases h3 : st_self.F w ≤ 7 / 2
          · exact ⟨⟨3, by omega⟩, by simp only [layer]; norm_num; exact ⟨by linarith, h3⟩⟩
          · by_cases h4 : st_self.F w ≤ 9 / 2
            · exact ⟨⟨4, by omega⟩, by simp only [layer]; norm_num; exact ⟨by linarith, h4⟩⟩
            · exact ⟨⟨5, by omega⟩, by simp only [layer]; norm_num; linarith⟩
  let midEmb : {w : CappedInterior U // st_self.F w.1 = 5 / 2} → CappedCylinder U := fun w => w.1.1
  have hmid_range : Set.range midEmb = st_self.F ⁻¹' {5 / 2} := by
    ext z; simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff, midEmb]
    constructor
    · rintro ⟨⟨w, hw⟩, rfl⟩; exact hw
    · intro hz
      have hint : z ∈ CappedInterior U := by
        rw [cappedInterior_eq_compl_ends]
        rintro (⟨x, rfl⟩ | ⟨u, rfl⟩)
        · linarith [hFself_bot x]
        · linarith [hFself_top u]
      exact ⟨⟨⟨z, hint⟩, hz⟩, rfl⟩
  have hmid_closedEmb : Topology.IsClosedEmbedding midEmb := by
    refine ⟨⟨Topology.IsInducing.subtypeVal'.comp Topology.IsInducing.subtypeVal',
      Subtype.val_injective.comp Subtype.val_injective⟩, ?_⟩
    rw [hmid_range]; exact isClosed_singleton.preimage st_self.F_cont
  have hmid_iface : Set.range midEmb ⊆ (layer 0 ∪ layer 1 ∪ layer 2) ∩ (layer 3 ∪ layer 4 ∪ layer 5) := by
    rw [hmid_range]
    intro z (hz : st_self.F z = 5 / 2)
    refine ⟨Or.inr ?_, Or.inl (Or.inl ?_)⟩
    · simp only [layer]; norm_num; constructor <;> linarith
    · simp only [layer]; norm_num; constructor <;> linarith
  obtain ⟨htrap_Icc, htrap_Iic⟩ :=
    wall_trapping_3slab_of_alternatingSigns hr_int hslab_mono hδ_pos st_self.X_walls
  let S : WallTrappedSelfIndexedStructure hU D eU δ := {
    Wctrl := Wctrl
    r_sm := r_sm
    slabCut := slabCut
    δ_wall := δ_wall
    F_self := st_self.F
    X_self := st_self.X
    critIdx := critIdx
    layer := layer
    r_sm_continuous := hr_cont
    r_sm_smooth_int := hr_int
    r_sm_close := hr_close
    r_sm_proper := hr_prop
    slabCut_strictMono := hslab_mono
    slabCut_Ioo := hslab_Ioo
    slabCut_step := hslab_step
    slab_compact := fun k => isCompact_slab_of_tendsto_atTop hr_cont hr_prop (slabCut k) (slabCut (k + 1))
    sublevel_compact := fun k => isCompact_sublevel_of_tendsto_atTop hr_cont hr_prop (slabCut k)
    δ_wall_bounds := fun k => ⟨hδ_pos k, hδ_le k⟩
    F_self_continuous := st_self.F_cont
    F_self_bot := hFself_bot
    F_self_top := hFself_top
    F_self_int_bounds := st_self.F_int_bounds
    F_self_smooth_int := st_self.g_sm
    F_self_isMorse := st_self.g_morse
    crit_in_sublevel_finite := fun k =>
      (hcrit_fin k).subset fun w ⟨h1, h2⟩ => ⟨(Set.ext_iff.mp st_self.crit_eq w).mp h1, h2⟩
    crit_no_wall := fun w hcw => hcrit_no_wall w ((Set.ext_iff.mp st_self.crit_eq w).mp hcw)
    critIdx_unique := hidx_uniq
    self_indexed := hself_Ioo
    regular_five_levels := hreg_five
    isClosed_layer := hlayer_closed
    cover_layers := hlayer_cover
    isClosedEmbedding_midEmb := hmid_closedEmb
    mid_in_interface := hmid_iface
    X_self_nn := st_self.X_nn
    X_self_pos := st_self.X_pos
    X_self_walls := st_self.X_walls
    X_self_trapping_Icc := htrap_Icc
    X_self_trapping_Iic := htrap_Iic }
  let C_col : CappedBoundaryCollarData5D S := {
    V₀ := V₀_col
    V₁ := V₁_col
    β := β
    hV₀_open := hV₀col_open
    hV₁_open := hV₁col_open
    hV₀₁_disj := hV₀₁''_disj.mono Set.inter_subset_left Set.inter_subset_left
    hM₀_V₀ := by
      rintro _ ⟨x, rfl⟩
      exact ⟨hM₀_V₀'' ⟨x, rfl⟩, Set.mem_iUnion.mpr ⟨x, hVbot_mem x⟩⟩
    hM₁_V₁ := by
      rintro _ ⟨u, rfl⟩
      exact ⟨hM₁_V₁'' ⟨u, rfl⟩, Set.mem_iUnion.mpr ⟨u, hVtop_mem u⟩⟩
    hV₁_sub := Set.inter_subset_left.trans hV₁''_sub
    hβ_sm := hβ_cd
    hβ_bound := hβ_bound
    hF_collar := fun w hw => by
      change st_self.F w = _
      rw [hFself_eq_F₀_col w hw]
      dsimp only [F₀]
      rw [hFm_collar w (Set.union_subset_union Set.inter_subset_left Set.inter_subset_left hw)]
    hr_bot_indep := fun w hw => hr_indep_bot w hw.1
    hr_top_indep := fun w hw hwU => hr_indep_top w hw.1 hwU
    hr_bot_sm := hr_bot_sm
    hr_top_sm := hr_top_sm }
  exact ⟨S, C_col, rfl⟩

/-- **UNCONDITIONAL Wall-Trapped Self-Indexed Morse Structure WITH SIMULTANEOUS `L₀` Control AND
`CappedBoundaryCollarData5D` (`exists_wall_trapped_self_indexed_structure_with_L0_and_boundaryCollar_5d`)**:
Directly chains `exists_proper_control_map_cappedCylinder_with_L0` with
`exists_wall_trapped_self_indexed_structure_with_boundaryCollar_5d`! -/
theorem exists_wall_trapped_self_indexed_structure_with_L0_and_boundaryCollar_5d
    {U : Set P} (hU : IsOpen U)
    (D : CappedProperEndData U)
    (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀)
    (δ : ControlRadius) :
    ∃ (S : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S),
      ∀ (x : P) (t : unitInterval),
        dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
          δ (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) := by
  obtain ⟨Wctrl, hL₀_track⟩ :=
    exists_proper_control_map_cappedCylinder_with_L0 hU D eU L₀ hL₀_proper δ
  obtain ⟨S, C_col, hW⟩ :=
    exists_wall_trapped_self_indexed_structure_with_boundaryCollar_5d hU D eU Wctrl
  exact ⟨S, C_col, hW ▸ hL₀_track⟩

end UnconditionalBoundaryCollarConstruction5D

/-! ## Part 2 — Exact `SimultaneousMilnorCancellation5D` Interface & Wall-Trapped Surgery Engines -/

section SimultaneousMilnorCancelInterface5D

/-- **Exact Packaged Signature of `exists_simultaneous_milnor_cancellation_5d`**
(from `BKKPR20_Step1_HandleTradingCancelLocal5D.lean`, lines 7699–7769):
packaged cleanly as a universe-polymorphic `Prop` so plugging in
`@exists_simultaneous_milnor_cancellation_5d` immediately discharges this hypothesis with zero
conversion! -/
def SimultaneousMilnorCancellation5D.{u, v} : Prop :=
  ∀ {M : Type u} {ι : Type v} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (_hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X : SmoothVectorField 5 M}
    (_hX_nn : ∀ x : M, 0 ≤ X.lieDeriv F x)
    (_hX_pos_global : ∀ x : M, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    (W₀ K_cut₀ : ι → Set M) (_hW₀_open : ∀ i, IsOpen (W₀ i)) (_hKcut₀_cpt : ∀ i, IsCompact (K_cut₀ i))
    (_hW₀_pw : Pairwise (Disjoint on W₀))
    (_hW₀_lf : LocallyFinite W₀)
    (X_cut₀ : ι → SmoothVectorField 5 M)
    (_hXcut₀_eq : ∀ i, ∀ x ∈ W₀ i, (X_cut₀ i).toFun x = X.toFun x)
    (_hXcut₀_van : ∀ i, ∀ x ∉ K_cut₀ i, (X_cut₀ i).toFun x = 0)
    (Φ₀ : ι → ℝ → M → M)
    (_hΦ₀0 : ∀ i x, Φ₀ i 0 x = x)
    (_hΦ₀_add : ∀ i s t x, Φ₀ i s (Φ₀ i t x) = Φ₀ i (s + t) x)
    (_hΦ₀_sm : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry (Φ₀ i)))
    (_hΦ₀_curve : ∀ i x, (X_cut₀ i).IsIntegralCurve (fun t => Φ₀ i t x) Set.univ)
    (k : ι → Fin 5) (p q : ι → M) (a b r_p r_q s_p s_q T₀ : ι → ℝ)
    (_hrp : ∀ i, 0 < r_p i) (_hrq : ∀ i, 0 < r_q i)
    (_hsp : ∀ i, 0 < s_p i) (_hsp_lt : ∀ i, s_p i < r_p i / 4)
    (_hsq : ∀ i, 0 < s_q i) (_hsq_lt : ∀ i, s_q i < r_q i / 5)
    (_hT₀ : ∀ i, 0 < T₀ i)
    (_hFa_p : ∀ i, a i < F (p i) - (r_p i) ^ 2)
    (_hFpq_lt : ∀ i, F (p i) + (r_p i) ^ 2 < F (q i) - (r_q i) ^ 2)
    (_hFq_b : ∀ i, F (q i) + (r_q i) ^ 2 < b i)
    (_hX_pos_loc : ∀ i, ∀ x ∈ W₀ i, x ≠ p i → x ≠ q i → 0 < X.lieDeriv F x)
    (φ_p φ_q : ι → OpenPartialHomeomorph M Euc5)
    (_hφp_ma : ∀ i, φ_p i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (_hφq_ma : ∀ i, φ_q i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (_hcb_p : ∀ i, Metric.closedBall (0 : Euc5) (r_p i) ⊆ (φ_p i).target)
    (_hcb_q : ∀ i, Metric.closedBall (0 : Euc5) (r_q i) ⊆ (φ_q i).target)
    (_hp_zero : ∀ i, (φ_p i).symm 0 = p i) (_hq_zero : ∀ i, (φ_q i).symm 0 = q i)
    (_hφp_W₀ : ∀ i, (φ_p i).symm '' Metric.closedBall (0 : Euc5) (r_p i) ⊆ W₀ i)
    (_hφq_W₀ : ∀ i, (φ_q i).symm '' Metric.closedBall (0 : Euc5) (r_q i) ⊆ W₀ i)
    (_hφpq_disj : ∀ i, Disjoint ((φ_p i).symm '' Metric.closedBall (0 : Euc5) (r_p i))
      ((φ_q i).symm '' Metric.closedBall (0 : Euc5) (r_q i)))
    (_hφp_F : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_p i), F ((φ_p i).symm y) = F (p i) + morseQuad (k i).1 5 y)
    (_hφq_F : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_q i), F ((φ_q i).symm y) = F (q i) + morseQuad ((k i).1 + 1) 5 y)
    (_hφp_X : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_p i), chartVec (φ_p i) X.toFun y = morseGrad2 (k i).1 y)
    (_hφq_X : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_q i), chartVec (φ_q i) X.toFun y = morseGrad2 ((k i).1 + 1) y)
    (_hγ₀_W₀ : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) (T₀ i), Φ₀ i t ((φ_p i).symm (insertCoord (k i) (0, s_p i))) ∈ W₀ i)
    (_hγ₀_end : ∀ i, Φ₀ i (T₀ i) ((φ_p i).symm (insertCoord (k i) (0, s_p i))) = (φ_q i).symm (insertCoord (k i) (0, s_q i)))
    (_hγ₀_pos : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) (T₀ i), 0 < X.lieDeriv F (Φ₀ i t ((φ_p i).symm (insertCoord (k i) (0, s_p i)))))
    (_htrans : ∀ i, ∀ (P : Euc4 → Euc4) (τ : Euc4 → ℝ) (L_P : Euc4 ≃L[ℝ] Euc4) (r_P : ℝ),
      0 < r_P → P 0 = 0 → τ 0 = T₀ i → HasFDerivAt P L_P.toContinuousLinearMap 0 →
      (∀ w ∈ Metric.ball (0 : Euc4) r_P,
        Φ₀ i (τ w) ((φ_p i).symm (insertCoord (k i) (w, s_p i))) = (φ_q i).symm (insertCoord (k i) (P w, s_q i))) →
      ∀ w : Euc4, projU4 (k i) w = 0 → projV4 (k i) (L_P w) = 0 → w = 0)
    (_hSu_p_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p i / 4),
      projU4 (k i) (dropCoord (k i) y) = 0 → ¬ (dropCoord (k i) y = 0 ∧ 0 < y (k i)) →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ i t ((φ_p i).symm y) ∈ W₀ i) ∧ b i < F (Φ₀ i T ((φ_p i).symm y)))
    (_hSu_q_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q i / 4),
      projU4 (k i) (dropCoord (k i) y) = 0 → y (k i) = 0 →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ i t ((φ_q i).symm y) ∈ W₀ i) ∧ b i < F (Φ₀ i T ((φ_q i).symm y)))
    (_hSs_q_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q i / 4),
      projV4 (k i) (dropCoord (k i) y) = 0 → ¬ (dropCoord (k i) y = 0 ∧ 0 < y (k i)) →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ i t ((φ_q i).symm y) ∈ W₀ i) ∧ F (Φ₀ i (-T) ((φ_q i).symm y)) < a i)
    (_hSs_p_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p i / 4),
      projV4 (k i) (dropCoord (k i) y) = 0 → y (k i) = 0 →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ i t ((φ_p i).symm y) ∈ W₀ i) ∧ F (Φ₀ i (-T) ((φ_p i).symm y)) < a i),
    ∃ (F_new : M → ℝ) (X_new : SmoothVectorField 5 M) (K_supp : ι → Set M),
      (∀ i, IsCompact (K_supp i) ∧ K_supp i ⊆ W₀ i ∧ K_supp i ⊆ {x : M | a i < F x ∧ F x < b i}) ∧
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F_new ∧
      (∀ x, (∀ i, x ∉ K_supp i) → F_new x = F x) ∧
      (∀ x, (∀ i, x ∉ K_supp i) → X_new.toFun x = X.toFun x) ∧
      (∀ i, ∀ x ∈ W₀ i, 0 < X_new.lieDeriv F_new x) ∧
      (∀ i, ∀ x ∈ W₀ i, ¬ IsCriticalPt 5 F_new x) ∧
      (∀ x : M, 0 ≤ X_new.lieDeriv F_new x) ∧
      (∀ x : M, 0 < X_new.lieDeriv F_new x ↔ ¬ IsCriticalPt 5 F_new x) ∧
      (IsMorse 5 F → IsMorse 5 F_new)

/-- **Automatic `(0, 1)` Transversality**: for `k = 0`, `projV4 0 = id`, so ANY invertible
linearized Poincaré map `L_P : Euc4 ≃L[ℝ] Euc4` automatically satisfies `htrans`! -/
lemma milnor_transversality_auto_k0 (L_P : Euc4 ≃L[ℝ] Euc4) (w : Euc4)
    (_hu : projU4 (0 : Fin 5) w = 0) (hv : projV4 (0 : Fin 5) (L_P w) = 0) : w = 0 := by
  have hLw : L_P w = 0 := by
    ext i
    have hi := congrArg (fun z : Euc4 => z i) hv
    simp only [projV4_apply, show ¬ (i.1 < (0 : Fin 5).1) by omega, ↓reduceIte] at hi
    exact hi
  exact L_P.injective (hLw.trans (map_zero L_P).symm)

/-- **Automatic `(4, 5)` Transversality**: for `k = 4`, `projU4 4 = id`, so `projU4 4 w = 0`
immediately forces `w = 0`! -/
lemma milnor_transversality_auto_k4 (w : Euc4) (hu : projU4 (4 : Fin 5) w = 0) : w = 0 := by
  ext i
  have hi := congrArg (fun z : Euc4 => z i) hu
  simp only [projU4_apply, show i.1 < (4 : Fin 5).1 from i.2, ↓reduceIte] at hi
  exact hi

/-- **Automatic Vacuous `hSs_p_transit` for `k = 0`**: on `sphere 0 (3 * r_p / 4)` (`r_p > 0`),
`projV4 0 (dropCoord 0 y) = 0` and `y 0 = 0` force `y = 0`, impossible! -/
lemma milnor_hSs_p_transit_auto_k0 {r_p : ℝ} (hrp : 0 < r_p) {y : Euc5}
    (hy : y ∈ Metric.sphere (0 : Euc5) (3 * r_p / 4))
    (hv : projV4 (0 : Fin 5) (dropCoord (0 : Fin 5) y) = 0) (h0 : y (0 : Fin 5) = 0) : False := by
  have hd : dropCoord (0 : Fin 5) y = 0 := by
    ext i
    have hi := congrArg (fun z : Euc4 => z i) hv
    simp only [projV4_apply, show ¬ (i.1 < (0 : Fin 5).1) by omega, ↓reduceIte] at hi
    exact hi
  have hy0 : y = 0 := by
    rw [← insertCoord_dropCoord (0 : Fin 5) y, hd, h0]
    exact map_zero (insertCoord (0 : Fin 5))
  rw [Metric.mem_sphere, dist_zero_right, hy0, norm_zero] at hy
  linarith

/-- **Automatic Vacuous `hSu_q_transit` for `k = 4`**: on `sphere 0 (3 * r_q / 4)` (`r_q > 0`),
`projU4 4 (dropCoord 4 y) = 0` and `y 4 = 0` force `y = 0`, impossible! -/
lemma milnor_hSu_q_transit_auto_k4 {r_q : ℝ} (hrq : 0 < r_q) {y : Euc5}
    (hy : y ∈ Metric.sphere (0 : Euc5) (3 * r_q / 4))
    (hu : projU4 (4 : Fin 5) (dropCoord (4 : Fin 5) y) = 0) (h4 : y (4 : Fin 5) = 0) : False := by
  have hd : dropCoord (4 : Fin 5) y = 0 := milnor_transversality_auto_k4 _ hu
  have hy0 : y = 0 := by
    rw [← insertCoord_dropCoord (4 : Fin 5) y, hd, h4]
    exact map_zero (insertCoord (4 : Fin 5))
  rw [Metric.mem_sphere, dist_zero_right, hy0, norm_zero] at hy
  linarith

end SimultaneousMilnorCancelInterface5D

section WallTrappedInteriorSurgeryEngines5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- **Master Builder for Wall-Trapped Interior Edits (`mkWallTrappedSelfIndexedOfInteriorEdit_5d`)**:
Lifts ANY interior edit `(g_new, X_new, critIdx_new)` on `CappedInterior U` supported inside a
locally finite (in `CappedCylinder U`) family of compact interior subsets `K i ⊆ CappedInterior U`
to a complete `(S' : WallTrappedSelfIndexedStructure hU D eU δ, C_col' : CappedBoundaryCollarData5D S')`
with identical `Wctrl`, `r_sm`, `slabCut`, `δ_wall`! -/
def mkWallTrappedSelfIndexedOfInteriorEdit_5d
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C_col : CappedBoundaryCollarData5D S)
    {ι : Type*} (K : ι → Set (CappedInterior U))
    (hK_cpt : ∀ i, IsCompact (K i))
    (hK_lf : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' K i))
    (g_new : CappedInterior U → ℝ)
    (X_new : SmoothVectorField 5 (CappedInterior U))
    (critIdx_new : CappedInterior U → Fin 6)
    (hg_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g_new)
    (hg_out : ∀ w : CappedInterior U, (∀ i, w ∉ K i) → g_new w = S.F_self w.1)
    (hg_bounds : ∀ w : CappedInterior U, -(1 / 2 : ℝ) < g_new w ∧ g_new w < 11 / 2)
    (hg_morse : IsMorse 5 g_new)
    (hcrit_fin : ∀ k : ℕ, {w : CappedInterior U | IsCriticalPt 5 g_new w ∧ S.r_sm w.1 ≤ S.slabCut k}.Finite)
    (hcrit_nw : ∀ w : CappedInterior U, IsCriticalPt 5 g_new w → ∀ k : ℕ, S.δ_wall k < |S.r_sm w.1 - S.slabCut k|)
    (hcritIdx_uniq : ∀ p : CappedInterior U, IsCriticalPt 5 g_new p →
      ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5)),
        p ∈ φ'.source → φ' p = 0 →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ' φ'.source →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ'.symm φ'.target →
        (∀ y ∈ φ'.target, g_new (φ'.symm y) = g_new p + morseQuad k' 5 y) →
        k' = (critIdx_new p).1)
    (hself : ∀ w : CappedInterior U, IsCriticalPt 5 g_new w →
      g_new w ∈ Set.Ioo (((critIdx_new w).1 : ℝ) - 1 / 4) (((critIdx_new w).1 : ℝ) + 1 / 4))
    (hX_nn : ∀ w : CappedInterior U, 0 ≤ X_new.lieDeriv g_new w)
    (hX_pos : ∀ w : CappedInterior U, 0 < X_new.lieDeriv g_new w ↔ ¬ IsCriticalPt 5 g_new w)
    (hX_walls : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true X_new) :
    { p : WallTrappedSelfIndexedStructure hU D eU δ ×
        Σ S' : WallTrappedSelfIndexedStructure hU D eU δ, CappedBoundaryCollarData5D S' //
      p.2.1 = p.1 ∧ p.1.Wctrl = S.Wctrl ∧ p.1.r_sm = S.r_sm ∧ p.1.slabCut = S.slabCut ∧
      p.1.δ_wall = S.δ_wall ∧ (p.1.F_self ∘ Subtype.val) = g_new ∧
      p.1.X_self = X_new ∧ p.1.critIdx = critIdx_new } := by
  let Z : Set (CappedCylinder U) := ⋃ i, (Subtype.val : CappedInterior U → CappedCylinder U) '' K i
  have hZ_closed : IsClosed Z :=
    hK_lf.isClosed_iUnion fun i => ((hK_cpt i).image continuous_subtype_val).isClosed
  let F_new : CappedCylinder U → ℝ := fun z => if hz : z ∈ CappedInterior U then g_new ⟨z, hz⟩ else S.F_self z
  have hFnew_int : ∀ w : CappedInterior U, F_new w.1 = g_new w := fun w => by simp [F_new, w.2]
  have hFnew_comp : (F_new ∘ Subtype.val : CappedInterior U → ℝ) = g_new := funext hFnew_int
  have hFnew_out : ∀ z : CappedCylinder U, (∀ i, z ∉ (Subtype.val : CappedInterior U → CappedCylinder U) '' K i) →
      F_new z = S.F_self z := fun z hz => by
    dsimp only [F_new]
    split_ifs with hint
    · exact hg_out ⟨z, hint⟩ fun i hi => hz i ⟨⟨z, hint⟩, hi, rfl⟩
    · rfl
  have hFnew_cont : Continuous F_new := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hint : z ∈ CappedInterior U
    · have hcont_on : ContinuousOn F_new (CappedInterior U) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hEq : (CappedInterior U).domRestrict F_new = g_new := funext hFnew_int
        rw [hEq]; exact hg_sm.continuous
      exact hcont_on.continuousAt ((isOpen_cappedInterior U).mem_nhds hint)
    · have hnotZ : z ∉ Z := by
        intro hzZ
        rcases Set.mem_iUnion.mp hzZ with ⟨i, w, _, hwEq⟩
        exact hint (hwEq ▸ w.2)
      exact S.F_self_continuous.continuousAt.congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Zᶜ, hZ_closed.isOpen_compl.mem_nhds hnotZ, fun y hy =>
          (hFnew_out y fun i hi => hy (Set.mem_iUnion.mpr ⟨i, hi⟩)).symm⟩)
  have hFnew_bot : ∀ x : P, F_new (cappedBottom U x) = -(1 / 2 : ℝ) := fun x => by
    have hnot : cappedBottom U x ∉ CappedInterior U := fun h => by
      have : (0 : ℝ) < (cappedBottom U x).1.2 := h.1; change (0 : ℝ) < 0 at this; exact lt_irrefl _ this
    rw [show F_new (cappedBottom U x) = S.F_self (cappedBottom U x) by simp [F_new, hnot], S.F_self_bot x]
  have hFnew_top : ∀ u : U, F_new (cappedTop U u) = (11 / 2 : ℝ) := fun u => by
    have hnot : cappedTop U u ∉ CappedInterior U := fun h => by
      have : ((cappedTop U u).1.2 : ℝ) < 1 := h.2; change (1 : ℝ) < 1 at this; exact lt_irrefl _ this
    rw [show F_new (cappedTop U u) = S.F_self (cappedTop U u) by simp [F_new, hnot], S.F_self_top u]
  have hreg_five : ∀ (j : Fin 5) (w : CappedInterior U), F_new w.1 = (j.1 : ℝ) + 1 / 2 →
      ¬ IsCriticalPt 5 (F_new ∘ Subtype.val) w := fun j w hw hcw => by
    rw [hFnew_comp] at hcw
    have hIoo := hself w hcw
    rw [hFnew_int w] at hw
    rw [hw] at hIoo
    have hle_or_ge : (critIdx_new w).1 ≤ j.1 ∨ j.1 + 1 ≤ (critIdx_new w).1 := by omega
    rcases hle_or_ge with hle | hge
    · have : ((critIdx_new w).1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hle
      linarith [hIoo.2]
    · have : (j.1 : ℝ) + 1 ≤ ((critIdx_new w).1 : ℝ) := by exact_mod_cast hge
      linarith [hIoo.1]
  let layer : Fin 6 → Set (CappedCylinder U) := fun k =>
    if k.1 = 0 then {w | F_new w ≤ 1 / 2}
    else if k.1 = 5 then {w | 9 / 2 ≤ F_new w}
    else {w | (k.1 : ℝ) - 1 / 2 ≤ F_new w ∧ F_new w ≤ (k.1 : ℝ) + 1 / 2}
  have hlayer_closed : ∀ k : Fin 6, IsClosed (layer k) := by
    intro k; fin_cases k
    · exact isClosed_le hFnew_cont continuous_const
    · exact (isClosed_le continuous_const hFnew_cont).inter (isClosed_le hFnew_cont continuous_const)
    · exact (isClosed_le continuous_const hFnew_cont).inter (isClosed_le hFnew_cont continuous_const)
    · exact (isClosed_le continuous_const hFnew_cont).inter (isClosed_le hFnew_cont continuous_const)
    · exact (isClosed_le continuous_const hFnew_cont).inter (isClosed_le hFnew_cont continuous_const)
    · exact isClosed_le continuous_const hFnew_cont
  have hlayer_cover : (⋃ k : Fin 6, layer k) = Set.univ := by
    ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases h0 : F_new w ≤ 1 / 2
    · exact ⟨⟨0, by omega⟩, by simpa [layer] using h0⟩
    · by_cases h1 : F_new w ≤ 3 / 2
      · exact ⟨⟨1, by omega⟩, by simp only [layer]; norm_num; exact ⟨by linarith, h1⟩⟩
      · by_cases h2 : F_new w ≤ 5 / 2
        · exact ⟨⟨2, by omega⟩, by simp only [layer]; norm_num; exact ⟨by linarith, h2⟩⟩
        · by_cases h3 : F_new w ≤ 7 / 2
          · exact ⟨⟨3, by omega⟩, by simp only [layer]; norm_num; exact ⟨by linarith, h3⟩⟩
          · by_cases h4 : F_new w ≤ 9 / 2
            · exact ⟨⟨4, by omega⟩, by simp only [layer]; norm_num; exact ⟨by linarith, h4⟩⟩
            · exact ⟨⟨5, by omega⟩, by simp only [layer]; norm_num; linarith⟩
  let midEmb : {w : CappedInterior U // F_new w.1 = 5 / 2} → CappedCylinder U := fun w => w.1.1
  have hmid_range : Set.range midEmb = F_new ⁻¹' {5 / 2} := by
    ext z; simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff, midEmb]
    constructor
    · rintro ⟨⟨w, hw⟩, rfl⟩; exact hw
    · intro hz
      have hint : z ∈ CappedInterior U := by
        rw [cappedInterior_eq_compl_ends]
        rintro (⟨x, rfl⟩ | ⟨u, rfl⟩)
        · linarith [hFnew_bot x]
        · linarith [hFnew_top u]
      exact ⟨⟨⟨z, hint⟩, hz⟩, rfl⟩
  have hmid_closedEmb : Topology.IsClosedEmbedding midEmb := by
    refine ⟨⟨Topology.IsInducing.subtypeVal'.comp Topology.IsInducing.subtypeVal',
      Subtype.val_injective.comp Subtype.val_injective⟩, ?_⟩
    rw [hmid_range]; exact isClosed_singleton.preimage hFnew_cont
  have hmid_iface : Set.range midEmb ⊆ (layer 0 ∪ layer 1 ∪ layer 2) ∩ (layer 3 ∪ layer 4 ∪ layer 5) := by
    rw [hmid_range]
    intro z (hz : F_new z = 5 / 2)
    refine ⟨Or.inr ?_, Or.inl (Or.inl ?_)⟩
    · simp only [layer]; norm_num; constructor <;> linarith
    · simp only [layer]; norm_num; constructor <;> linarith
  have htrap := wall_trapping_3slab_of_alternatingSigns S.r_sm_smooth_int S.slabCut_strictMono
    (fun k => (S.δ_wall_bounds k).1) hX_walls
  let S' : WallTrappedSelfIndexedStructure hU D eU δ := {
    Wctrl := S.Wctrl
    r_sm := S.r_sm
    slabCut := S.slabCut
    δ_wall := S.δ_wall
    F_self := F_new
    X_self := X_new
    critIdx := critIdx_new
    layer := layer
    r_sm_continuous := S.r_sm_continuous
    r_sm_smooth_int := S.r_sm_smooth_int
    r_sm_close := S.r_sm_close
    r_sm_proper := S.r_sm_proper
    slabCut_strictMono := S.slabCut_strictMono
    slabCut_Ioo := S.slabCut_Ioo
    slabCut_step := S.slabCut_step
    slab_compact := S.slab_compact
    sublevel_compact := S.sublevel_compact
    δ_wall_bounds := S.δ_wall_bounds
    F_self_continuous := hFnew_cont
    F_self_bot := hFnew_bot
    F_self_top := hFnew_top
    F_self_int_bounds := fun w => by rw [hFnew_int w]; exact hg_bounds w
    F_self_smooth_int := by rw [hFnew_comp]; exact hg_sm
    F_self_isMorse := by rw [hFnew_comp]; exact hg_morse
    crit_in_sublevel_finite := fun k => by rw [hFnew_comp]; exact hcrit_fin k
    crit_no_wall := fun w hcw => by rw [hFnew_comp] at hcw; exact hcrit_nw w hcw
    critIdx_unique := fun p hp k' hk' φ' h1 h2 h3 h4 h5 => by
      rw [hFnew_comp] at hp
      exact hcritIdx_uniq p hp k' hk' φ' h1 h2 h3 h4
        (fun y hy => by simpa only [hFnew_int] using h5 y hy)
    self_indexed := fun w hcw => by rw [hFnew_comp] at hcw; rw [hFnew_int w]; exact hself w hcw
    regular_five_levels := hreg_five
    isClosed_layer := hlayer_closed
    cover_layers := hlayer_cover
    isClosedEmbedding_midEmb := hmid_closedEmb
    mid_in_interface := hmid_iface
    X_self_nn := fun w => by rw [hFnew_comp]; exact hX_nn w
    X_self_pos := fun w => by rw [hFnew_comp]; exact hX_pos w
    X_self_walls := hX_walls
    X_self_trapping_Icc := htrap.1
    X_self_trapping_Iic := htrap.2 }
  let C_col' : CappedBoundaryCollarData5D S' :=
    cappedBoundaryCollarData5D_of_locallyFinite_compact_interior_edit C_col S' K hK_cpt hK_lf rfl hFnew_out
  exact ⟨(S', ⟨S', C_col'⟩), rfl, rfl, rfl, rfl, rfl, hFnew_comp, rfl, rfl⟩

/-- **Wall-Trapped Simultaneous `(2, 3)` Morse Birth on `CappedCylinder U`
(`exists_wallTrapped_simultaneous_23_birth_5d`)**:
Unconditionally lifts `exists_simultaneous_23_birth_5d` onto `CappedCylinder U` inside any
pairwise-disjoint locally finite family of regular wall-free open neighborhoods `W i ∋ p₀ i`,
preserving `HasAlternatingWallSigns`, boundary collars, and exact flat round attaching circles for
every born index-2 critical point! -/
theorem exists_wallTrapped_simultaneous_23_birth_5d
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C_col : CappedBoundaryCollarData5D S)
    {ι : Type*}
    (p₀ : ι → CappedInterior U)
    (hXp : ∀ i, 0 < S.X_self.lieDeriv (S.F_self ∘ Subtype.val) (p₀ i))
    (W : ι → Set (CappedInterior U))
    (hW_open : ∀ i, IsOpen (W i)) (hp₀_W : ∀ i, p₀ i ∈ W i)
    (hW_pw : Pairwise (Disjoint on W))
    (hW_lf_cyl : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' W i))
    (hW_nw : ∀ i, ∀ w ∈ W i, ∀ k : ℕ, S.δ_wall k < |S.r_sm w.1 - S.slabCut k|)
    (η_h : ι → ℝ) (hη_pos : ∀ i, 0 < η_h i) :
    ∃ (e_box : ι → OpenPartialHomeomorph (CappedInterior U) Euc5) (R ρ δ_b r_bot : ι → ℝ)
      (K_box : ι → Set (CappedInterior U))
      (F_born : CappedCylinder U → ℝ) (X_born : SmoothVectorField 5 (CappedInterior U)),
      (∀ i, 0 < R i ∧ 0 < ρ i ∧ 0 < δ_b i ∧ 0 < r_bot i ∧ r_bot i < ρ i ∧
        ρ i + ρ i ^ 2 + 12 * δ_b i < R i / 2) ∧
      (∀ i, e_box i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U)) ∧
      (∀ i, Metric.closedBall (0 : Euc5) (R i) ⊆ (e_box i).target) ∧
      (∀ i, (e_box i).symm '' Metric.closedBall (0 : Euc5) (R i) ⊆ W i) ∧
      (∀ i, IsCompact (K_box i) ∧ K_box i ⊆ W i) ∧
      Continuous F_born ∧
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (F_born ∘ (Subtype.val : CappedInterior U → CappedCylinder U)) ∧
      IsMorse 5 (F_born ∘ (Subtype.val : CappedInterior U → CappedCylinder U)) ∧
      (∀ z : CappedCylinder U, (∀ i, z ∉ (Subtype.val : CappedInterior U → CappedCylinder U) '' K_box i) →
        F_born z = S.F_self z) ∧
      (∀ w : CappedInterior U, (∀ i, w ∉ K_box i) → X_born.toFun w = S.X_self.toFun w) ∧
      (∀ w : CappedInterior U, 0 ≤ X_born.lieDeriv (F_born ∘ (Subtype.val : CappedInterior U → CappedCylinder U)) w) ∧
      (∀ w : CappedInterior U, 0 < X_born.lieDeriv (F_born ∘ (Subtype.val : CappedInterior U → CappedCylinder U)) w ↔
        ¬ IsCriticalPt 5 (F_born ∘ (Subtype.val : CappedInterior U → CappedCylinder U)) w) ∧
      HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true X_born ∧
      (∃ V₀_b V₁_b : Set (CappedCylinder U), IsOpen V₀_b ∧ IsOpen V₁_b ∧
        Set.range (cappedBottom U) ⊆ V₀_b ∧ Set.range (cappedTop U) ⊆ V₁_b ∧
        ∀ w ∈ V₀_b ∪ V₁_b, F_born w = S.F_self w) ∧
      (∀ i, ∀ y ∈ Metric.ball (0 : Euc5) (R i),
        IsCriticalPt 5 (F_born ∘ (Subtype.val : CappedInterior U → CappedCylinder U)) ((e_box i).symm y) ↔
          y = localBirth23_p2 (δ_b i) ∨ y = localBirth23_p3 (δ_b i)) ∧
      (∀ i, S.F_self (p₀ i).1 - η_h i < F_born ((e_box i).symm (localBirth23_p2 (δ_b i))).1 ∧
        F_born ((e_box i).symm (localBirth23_p2 (δ_b i))).1 < F_born ((e_box i).symm (localBirth23_p3 (δ_b i))).1 ∧
        F_born ((e_box i).symm (localBirth23_p3 (δ_b i))).1 < S.F_self (p₀ i).1 + η_h i) ∧
      (∀ i, ∀ θ : ℝ, ∃ γ : ℝ → CappedInterior U,
        γ 0 = (e_box i).symm (mkEuc5 (r_bot i * Real.cos θ) (r_bot i * Real.sin θ)
          (-(ρ i ^ 2 + 7 * δ_b i)) 0 0) ∧
        X_born.IsIntegralCurve γ (Set.Ioi 0) ∧
        ContinuousOn γ (Set.Ici 0) ∧
        (∀ t : ℝ, 0 ≤ t → γ t ∈ (e_box i).symm '' Metric.closedBall (0 : Euc5) (R i / 2)) ∧
        Tendsto γ atTop (𝓝 ((e_box i).symm (localBirth23_p2 (δ_b i))))) := by
  classical
  have hW_lf_int : LocallyFinite W := fun w => by
    obtain ⟨t, ht, hfin⟩ := hW_lf_cyl w.1
    refine ⟨Subtype.val ⁻¹' t, continuous_subtype_val.continuousAt ht, hfin.subset ?_⟩
    rintro i ⟨z, hzW, hzt⟩
    exact ⟨z.1, ⟨z, hzW, rfl⟩, hzt⟩
  obtain ⟨e_box, R, ρ, δ_b, r_bot, K_box, g_born, X_born,
    hparams, he_ma, hcb_R, hW_R, _, hK_box, hg_sm, hg_out, hX_out,
    _, _, hcrit_ball, hvals, _, _, hMorse, hX_nn, hX_pos, hcirc⟩ :=
    exists_simultaneous_23_birth_5d S.F_self_smooth_int S.X_self_nn S.X_self_pos
      p₀ hXp W hW_open hp₀_W hW_pw hW_lf_int η_h hη_pos
  have hK_lf_cyl : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' K_box i) :=
    hW_lf_cyl.subset fun i => Set.image_mono (hK_box i).2
  let Z : Set (CappedCylinder U) := ⋃ i, (Subtype.val : CappedInterior U → CappedCylinder U) '' K_box i
  have hZ_closed : IsClosed Z :=
    hK_lf_cyl.isClosed_iUnion fun i => ((hK_box i).1.image continuous_subtype_val).isClosed
  let F_born : CappedCylinder U → ℝ := fun z => if hz : z ∈ CappedInterior U then g_born ⟨z, hz⟩ else S.F_self z
  have hFborn_int : ∀ w : CappedInterior U, F_born w.1 = g_born w := fun w => by simp [F_born, w.2]
  have hFborn_comp : (F_born ∘ Subtype.val : CappedInterior U → ℝ) = g_born := funext hFborn_int
  have hFborn_out : ∀ z : CappedCylinder U,
      (∀ i, z ∉ (Subtype.val : CappedInterior U → CappedCylinder U) '' K_box i) →
      F_born z = S.F_self z := fun z hz => by
    dsimp only [F_born]; split_ifs with hint
    · exact hg_out ⟨z, hint⟩ fun i hi => hz i ⟨⟨z, hint⟩, hi, rfl⟩
    · rfl
  have hFborn_cont : Continuous F_born := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hint : z ∈ CappedInterior U
    · have hcont_on : ContinuousOn F_born (CappedInterior U) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hEq : (CappedInterior U).domRestrict F_born = g_born := funext hFborn_int
        rw [hEq]; exact hg_sm.continuous
      exact hcont_on.continuousAt ((isOpen_cappedInterior U).mem_nhds hint)
    · have hnotZ : z ∉ Z := by
        intro hzZ; rcases Set.mem_iUnion.mp hzZ with ⟨i, w, _, hwEq⟩; exact hint (hwEq ▸ w.2)
      exact S.F_self_continuous.continuousAt.congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Zᶜ, hZ_closed.isOpen_compl.mem_nhds hnotZ, fun y hy =>
          (hFborn_out y fun i hi => hy (Set.mem_iUnion.mpr ⟨i, hi⟩)).symm⟩)
  have hX_walls : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true X_born := by
    refine ⟨fun k w hwall => ?_, fun k w hwall => ?_⟩
    · have hout : ∀ i, w ∉ K_box i := fun i hi => by
        linarith [hW_nw i w ((hK_box i).2 hi) (2 * k)]
      change 0 < mfderivReal 5 (S.r_sm ∘ Subtype.val) w (X_born.toFun w)
      rw [hX_out w hout]; exact S.X_self_walls.1 k w hwall
    · have hout : ∀ i, w ∉ K_box i := fun i hi => by
        linarith [hW_nw i w ((hK_box i).2 hi) (2 * k + 1)]
      change mfderivReal 5 (S.r_sm ∘ Subtype.val) w (X_born.toFun w) < 0
      rw [hX_out w hout]; exact S.X_self_walls.2 k w hwall
  have hM₀_compl : Set.range (cappedBottom U) ⊆ Zᶜ := by
    rintro _ ⟨x, rfl⟩ hmem
    rcases Set.mem_iUnion.mp hmem with ⟨i, w, _, hwEq⟩
    have h0 : (0 : ℝ) < (w.1.1.2 : ℝ) := w.2.1
    have hval : (w.1.1.2 : ℝ) = 0 := congrArg (fun z : CappedCylinder U => (z.1.2 : ℝ)) hwEq
    linarith
  have hM₁_compl : Set.range (cappedTop U) ⊆ Zᶜ := by
    rintro _ ⟨u, rfl⟩ hmem
    rcases Set.mem_iUnion.mp hmem with ⟨i, w, _, hwEq⟩
    have h1 : (w.1.1.2 : ℝ) < 1 := w.2.2
    have hval : (w.1.1.2 : ℝ) = 1 := congrArg (fun z : CappedCylinder U => (z.1.2 : ℝ)) hwEq
    linarith
  refine ⟨e_box, R, ρ, δ_b, r_bot, K_box, F_born, X_born,
    hparams, he_ma, hcb_R, hW_R, hK_box, hFborn_cont, by rw [hFborn_comp]; exact hg_sm,
    by rw [hFborn_comp]; exact hMorse S.F_self_isMorse, hFborn_out, hX_out,
    fun w => by rw [hFborn_comp]; exact hX_nn w,
    fun w => by rw [hFborn_comp]; exact hX_pos w,
    hX_walls,
    ⟨C_col.V₀ ∩ Zᶜ, C_col.V₁ ∩ Zᶜ, C_col.hV₀_open.inter hZ_closed.isOpen_compl,
      C_col.hV₁_open.inter hZ_closed.isOpen_compl, Set.subset_inter C_col.hM₀_V₀ hM₀_compl,
      Set.subset_inter C_col.hM₁_V₁ hM₁_compl, fun w hw => by
        have hwZ : w ∉ Z := by rcases hw with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
        exact hFborn_out w fun i hi => hwZ (Set.mem_iUnion.mpr ⟨i, hi⟩)⟩,
    fun i y hy => by rw [hFborn_comp]; exact hcrit_ball i y hy,
    fun i => by simpa only [hFborn_int, Function.comp_apply] using hvals i,
    hcirc⟩

/-- **Wall-Trapped Simultaneous Milnor Cancellation (`exists_wallTrapped_simultaneous_cancellation_5d`)**:
Given `hCancel : SimultaneousMilnorCancellation5D` and ANY pairwise-disjoint locally finite
(in `CappedCylinder U`) family of wall-free open cancellation neighborhoods `W₀ i ⊆ CappedInterior U`
satisfying the exact Milnor cancellation hypotheses on `(S.F_self ∘ Subtype.val, S.X_self)`,
simultaneously cancels ALL pairs `(p i, q i)` (automatically preserving the interior value range
`(-1/2, 11/2)` via Fermat's theorem on compact `K_supp i` since `g_new` is regular on `W₀ i`!)
and returns a complete `(S' : WallTrappedSelfIndexedStructure hU D eU δ, C_col' : CappedBoundaryCollarData5D S')`
with identical `Wctrl`, `r_sm`, `slabCut`, `δ_wall`, and exact surviving critical set
`Crit(S') = Crit(S) \ ⋃ i, W₀ i`! -/
theorem exists_wallTrapped_simultaneous_cancellation_5d
    (hCancel : SimultaneousMilnorCancellation5D.{0, 0})
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C_col : CappedBoundaryCollarData5D S)
    {ι : Type}
    (W₀ K_cut₀ : ι → Set (CappedInterior U))
    (hW₀_open : ∀ i, IsOpen (W₀ i)) (hKcut₀_cpt : ∀ i, IsCompact (K_cut₀ i))
    (hW₀_pw : Pairwise (Disjoint on W₀))
    (hW₀_lf_cyl : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' W₀ i))
    (hW₀_nw : ∀ i, ∀ w ∈ W₀ i, ∀ k : ℕ, S.δ_wall k < |S.r_sm w.1 - S.slabCut k|)
    (X_cut₀ : ι → SmoothVectorField 5 (CappedInterior U))
    (hXcut₀_eq : ∀ i, ∀ x ∈ W₀ i, (X_cut₀ i).toFun x = S.X_self.toFun x)
    (hXcut₀_van : ∀ i, ∀ x ∉ K_cut₀ i, (X_cut₀ i).toFun x = 0)
    (Φ₀ : ι → ℝ → CappedInterior U → CappedInterior U)
    (hΦ₀0 : ∀ i x, Φ₀ i 0 x = x)
    (hΦ₀_add : ∀ i s t x, Φ₀ i s (Φ₀ i t x) = Φ₀ i (s + t) x)
    (hΦ₀_sm : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry (Φ₀ i)))
    (hΦ₀_curve : ∀ i x, (X_cut₀ i).IsIntegralCurve (fun t => Φ₀ i t x) Set.univ)
    (k : ι → Fin 5) (p q : ι → CappedInterior U) (a b r_p r_q s_p s_q T₀ : ι → ℝ)
    (hrp : ∀ i, 0 < r_p i) (hrq : ∀ i, 0 < r_q i)
    (hsp : ∀ i, 0 < s_p i) (hsp_lt : ∀ i, s_p i < r_p i / 4)
    (hsq : ∀ i, 0 < s_q i) (hsq_lt : ∀ i, s_q i < r_q i / 5)
    (hT₀ : ∀ i, 0 < T₀ i)
    (hFa_p : ∀ i, a i < S.F_self (p i).1 - (r_p i) ^ 2)
    (hFpq_lt : ∀ i, S.F_self (p i).1 + (r_p i) ^ 2 < S.F_self (q i).1 - (r_q i) ^ 2)
    (hFq_b : ∀ i, S.F_self (q i).1 + (r_q i) ^ 2 < b i)
    (hX_pos_loc : ∀ i, ∀ x ∈ W₀ i, x ≠ p i → x ≠ q i → 0 < S.X_self.lieDeriv (S.F_self ∘ Subtype.val) x)
    (φ_p φ_q : ι → OpenPartialHomeomorph (CappedInterior U) Euc5)
    (hφp_ma : ∀ i, φ_p i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U))
    (hφq_ma : ∀ i, φ_q i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U))
    (hcb_p : ∀ i, Metric.closedBall (0 : Euc5) (r_p i) ⊆ (φ_p i).target)
    (hcb_q : ∀ i, Metric.closedBall (0 : Euc5) (r_q i) ⊆ (φ_q i).target)
    (hp_zero : ∀ i, (φ_p i).symm 0 = p i) (hq_zero : ∀ i, (φ_q i).symm 0 = q i)
    (hφp_W₀ : ∀ i, (φ_p i).symm '' Metric.closedBall (0 : Euc5) (r_p i) ⊆ W₀ i)
    (hφq_W₀ : ∀ i, (φ_q i).symm '' Metric.closedBall (0 : Euc5) (r_q i) ⊆ W₀ i)
    (hφpq_disj : ∀ i, Disjoint ((φ_p i).symm '' Metric.closedBall (0 : Euc5) (r_p i))
      ((φ_q i).symm '' Metric.closedBall (0 : Euc5) (r_q i)))
    (hφp_F : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_p i), S.F_self ((φ_p i).symm y).1 = S.F_self (p i).1 + morseQuad (k i).1 5 y)
    (hφq_F : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_q i), S.F_self ((φ_q i).symm y).1 = S.F_self (q i).1 + morseQuad ((k i).1 + 1) 5 y)
    (hφp_X : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_p i), chartVec (φ_p i) S.X_self.toFun y = morseGrad2 (k i).1 y)
    (hφq_X : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_q i), chartVec (φ_q i) S.X_self.toFun y = morseGrad2 ((k i).1 + 1) y)
    (hγ₀_W₀ : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) (T₀ i), Φ₀ i t ((φ_p i).symm (insertCoord (k i) (0, s_p i))) ∈ W₀ i)
    (hγ₀_end : ∀ i, Φ₀ i (T₀ i) ((φ_p i).symm (insertCoord (k i) (0, s_p i))) = (φ_q i).symm (insertCoord (k i) (0, s_q i)))
    (hγ₀_pos : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) (T₀ i), 0 < S.X_self.lieDeriv (S.F_self ∘ Subtype.val) (Φ₀ i t ((φ_p i).symm (insertCoord (k i) (0, s_p i)))))
    (htrans : ∀ i, ∀ (P_ret : Euc4 → Euc4) (τ : Euc4 → ℝ) (L_P : Euc4 ≃L[ℝ] Euc4) (r_P : ℝ),
      0 < r_P → P_ret 0 = 0 → τ 0 = T₀ i → HasFDerivAt P_ret L_P.toContinuousLinearMap 0 →
      (∀ w ∈ Metric.ball (0 : Euc4) r_P,
        Φ₀ i (τ w) ((φ_p i).symm (insertCoord (k i) (w, s_p i))) = (φ_q i).symm (insertCoord (k i) (P_ret w, s_q i))) →
      ∀ w : Euc4, projU4 (k i) w = 0 → projV4 (k i) (L_P w) = 0 → w = 0)
    (hSu_p_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p i / 4),
      projU4 (k i) (dropCoord (k i) y) = 0 → ¬ (dropCoord (k i) y = 0 ∧ 0 < y (k i)) →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ i t ((φ_p i).symm y) ∈ W₀ i) ∧ b i < S.F_self (Φ₀ i T ((φ_p i).symm y)).1)
    (hSu_q_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q i / 4),
      projU4 (k i) (dropCoord (k i) y) = 0 → y (k i) = 0 →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ i t ((φ_q i).symm y) ∈ W₀ i) ∧ b i < S.F_self (Φ₀ i T ((φ_q i).symm y)).1)
    (hSs_q_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q i / 4),
      projV4 (k i) (dropCoord (k i) y) = 0 → ¬ (dropCoord (k i) y = 0 ∧ 0 < y (k i)) →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ i t ((φ_q i).symm y) ∈ W₀ i) ∧ S.F_self (Φ₀ i (-T) ((φ_q i).symm y)).1 < a i)
    (hSs_p_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p i / 4),
      projV4 (k i) (dropCoord (k i) y) = 0 → y (k i) = 0 →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ i t ((φ_p i).symm y) ∈ W₀ i) ∧ S.F_self (Φ₀ i (-T) ((φ_p i).symm y)).1 < a i) :
    ∃ (S' : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S'),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ S'.slabCut = S.slabCut ∧ S'.δ_wall = S.δ_wall ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) w ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ ∀ i, w ∉ W₀ i) ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) w →
        S'.critIdx w = S.critIdx w ∧ S'.F_self w.1 = S.F_self w.1) := by
  classical
  have hW₀_lf_int : LocallyFinite W₀ := fun w => by
    obtain ⟨t, ht, hfin⟩ := hW₀_lf_cyl w.1
    refine ⟨Subtype.val ⁻¹' t, continuous_subtype_val.continuousAt ht, hfin.subset ?_⟩
    rintro i ⟨z, hzW, hzt⟩; exact ⟨z.1, ⟨z, hzW, rfl⟩, hzt⟩
  obtain ⟨g_new, X_new, K_supp, hK_spec, hg_sm, hg_out, hX_out,
    _, hW₀_nc, hX_nn, hX_pos, hMorse⟩ :=
    hCancel S.F_self_smooth_int S.X_self_nn S.X_self_pos
      W₀ K_cut₀ hW₀_open hKcut₀_cpt hW₀_pw hW₀_lf_int
      X_cut₀ hXcut₀_eq hXcut₀_van Φ₀ hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve
      k p q a b r_p r_q s_p s_q T₀ hrp hrq hsp hsp_lt hsq hsq_lt hT₀
      hFa_p hFpq_lt hFq_b hX_pos_loc φ_p φ_q hφp_ma hφq_ma hcb_p hcb_q
      hp_zero hq_zero hφp_W₀ hφq_W₀ hφpq_disj hφp_F hφq_F hφp_X hφq_X
      hγ₀_W₀ hγ₀_end hγ₀_pos htrans hSu_p_transit hSu_q_transit hSs_q_transit hSs_p_transit
  have hK_lf_int : LocallyFinite K_supp := hW₀_lf_int.subset fun i => (hK_spec i).2.1
  have hK_lf_cyl : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' K_supp i) :=
    hW₀_lf_cyl.subset fun i => Set.image_mono (hK_spec i).2.1
  have hK_closed_int : IsClosed (⋃ i, K_supp i) := hK_lf_int.isClosed_iUnion fun i => (hK_spec i).1.isClosed
  have hg_ev_out : ∀ w : CappedInterior U, (∀ i, w ∉ K_supp i) → g_new =ᶠ[𝓝 w] (S.F_self ∘ Subtype.val) := by
    intro w hw
    have hw' : w ∈ (⋃ i, K_supp i)ᶜ := by simpa using hw
    filter_upwards [hK_closed_int.isOpen_compl.mem_nhds hw'] with z hz
    exact hg_out z (by simpa using hz)
  have hcrit_iff : ∀ w : CappedInterior U,
      IsCriticalPt 5 g_new w ↔ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ ∀ i, w ∉ W₀ i := by
    intro w
    by_cases hwW : ∃ i, w ∈ W₀ i
    · rcases hwW with ⟨i, hwi⟩
      exact ⟨fun hc => (hW₀_nc i w hwi hc).elim, fun h => (h.2 i hwi).elim⟩
    · have hout : ∀ i, w ∉ K_supp i := fun i hi => hwW ⟨i, (hK_spec i).2.1 hi⟩
      rw [isCriticalPt_congr_of_eventuallyEq (hg_ev_out w hout)]
      exact ⟨fun hc => ⟨hc, fun i hi => hwW ⟨i, hi⟩⟩, fun h => h.1⟩
  have hX_walls : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true X_new := by
    refine ⟨fun n w hwall => ?_, fun n w hwall => ?_⟩
    · have hout : ∀ i, w ∉ K_supp i := fun i hi => by
        linarith [hW₀_nw i w ((hK_spec i).2.1 hi) (2 * n)]
      change 0 < mfderivReal 5 (S.r_sm ∘ Subtype.val) w (X_new.toFun w)
      rw [hX_out w hout]; exact S.X_self_walls.1 n w hwall
    · have hout : ∀ i, w ∉ K_supp i := fun i hi => by
        linarith [hW₀_nw i w ((hK_spec i).2.1 hi) (2 * n + 1)]
      change mfderivReal 5 (S.r_sm ∘ Subtype.val) w (X_new.toFun w) < 0
      rw [hX_out w hout]; exact S.X_self_walls.2 n w hwall
  have hcrit_fin : ∀ n : ℕ, {w : CappedInterior U | IsCriticalPt 5 g_new w ∧ S.r_sm w.1 ≤ S.slabCut n}.Finite :=
    fun n => (S.crit_in_sublevel_finite n).subset fun w ⟨hc, hr⟩ => ⟨((hcrit_iff w).mp hc).1, hr⟩
  have hcrit_nw : ∀ w : CappedInterior U, IsCriticalPt 5 g_new w →
      ∀ n : ℕ, S.δ_wall n < |S.r_sm w.1 - S.slabCut n| :=
    fun w hcw => S.crit_no_wall w ((hcrit_iff w).mp hcw).1
  have hcritIdx_uniq : ∀ x : CappedInterior U, IsCriticalPt 5 g_new x →
      ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5)),
        x ∈ φ'.source → φ' x = 0 →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ' φ'.source →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ'.symm φ'.target →
        (∀ y ∈ φ'.target, g_new (φ'.symm y) = g_new x + morseQuad k' 5 y) →
        k' = (S.critIdx x).1 := by
    intro x hcx k' hk' φ' hx_src hφx hφ_sm hφs_sm hquad
    have hcx' := (hcrit_iff x).mp hcx
    have hout : ∀ i, x ∉ K_supp i := fun i hi => hcx'.2 i ((hK_spec i).2.1 hi)
    have hev := hg_ev_out x hout
    obtain ⟨U_e, hUe_sub, hUe_open, hx_Ue⟩ := _root_.mem_nhds_iff.mp hev
    let V : Set (CappedInterior U) := φ'.source ∩ U_e
    have hV_open : IsOpen V := φ'.open_source.inter hUe_open
    let φ'' : OpenPartialHomeomorph (CappedInterior U) (Euc 5) := φ'.restrOpen V hV_open
    have hsrc : φ''.source = V := Set.inter_eq_right.mpr Set.inter_subset_left
    refine S.critIdx_unique x hcx'.1 k' hk' φ'' (by rw [hsrc]; exact ⟨hx_src, hx_Ue⟩) hφx
      (hφ_sm.mono (by rw [hsrc]; exact Set.inter_subset_left))
      (hφs_sm.mono (by exact fun _ hy => hy.1)) (fun y hy => ?_)
    have hyV : φ''.symm y ∈ φ''.source := φ''.map_target hy
    rw [hsrc] at hyV
    have h1 : g_new (φ'.symm y) = S.F_self (φ'.symm y).1 := hUe_sub hyV.2
    have h2 : g_new x = S.F_self x.1 := hUe_sub hx_Ue
    have h3 := hquad y hy.1
    change S.F_self (φ'.symm y).1 = S.F_self x.1 + morseQuad k' 5 y
    linarith
  have hself : ∀ w : CappedInterior U, IsCriticalPt 5 g_new w →
      g_new w ∈ Set.Ioo (((S.critIdx w).1 : ℝ) - 1 / 4) (((S.critIdx w).1 : ℝ) + 1 / 4) := by
    intro w hcw
    have hcw' := (hcrit_iff w).mp hcw
    rw [hg_out w fun i hi => hcw'.2 i ((hK_spec i).2.1 hi)]
    exact S.self_indexed w hcw'.1
  have hbounds : ∀ x : CappedInterior U, -(1 / 2 : ℝ) < g_new x ∧ g_new x < 11 / 2 := by
    intro x
    by_cases hxK : ∃ i, x ∈ K_supp i
    · rcases hxK with ⟨i, hxi⟩
      have hK_ne : (K_supp i).Nonempty := ⟨x, hxi⟩
      have hW_out : ∀ y ∈ W₀ i, y ∉ K_supp i → g_new y = S.F_self y.1 := fun y hyW hyK =>
        hg_out y fun j hj => by
          have hji : j = i := by
            by_contra hne
            exact Set.disjoint_left.mp (hW₀_pw hne) ((hK_spec j).2.1 hj) hyW
          exact hyK (hji ▸ hj)
      constructor
      · obtain ⟨x₀, hx₀K, hx₀_min⟩ :=
          (hK_spec i).1.exists_isMinOn hK_ne hg_sm.continuous.continuousOn
        have hx₀_lt : -(1 / 2 : ℝ) < g_new x₀ := by
          by_contra hle
          push Not at hle
          have hminW : ∀ y ∈ W₀ i, g_new x₀ ≤ g_new y := fun y hyW => by
            by_cases hyK : y ∈ K_supp i
            · exact hx₀_min hyK
            · rw [hW_out y hyW hyK]; linarith [(S.F_self_int_bounds y).1]
          let e := chartAt (Euc 5) x₀
          have hx₀_src : x₀ ∈ e.source := mem_chart_source (Euc 5) x₀
          have hO_open : IsOpen (e.target ∩ e.symm ⁻¹' W₀ i) :=
            e.continuousOn_symm.isOpen_inter_preimage e.open_target (hW₀_open i)
          have hO_mem : e x₀ ∈ e.target ∩ e.symm ⁻¹' W₀ i :=
            ⟨e.map_source hx₀_src,
              by rw [Set.mem_preimage, e.left_inv hx₀_src]; exact (hK_spec i).2.1 hx₀K⟩
          have hloc : IsLocalMin (localRep 5 g_new x₀) (extChartAt (𝓘(ℝ, Euc 5)) x₀ x₀) := by
            change ∀ᶠ y in 𝓝 (e x₀), localRep 5 g_new x₀ (e x₀) ≤ localRep 5 g_new x₀ y
            filter_upwards [hO_open.mem_nhds hO_mem] with y hy
            have heval₀ : localRep 5 g_new x₀ (e x₀) = g_new x₀ := by
              change g_new (e.symm (e x₀)) = g_new x₀; rw [e.left_inv hx₀_src]
            rw [heval₀]
            exact hminW (e.symm y) hy.2
          have hcrit : IsCriticalPt 5 g_new x₀ :=
            (isCriticalPt_iff_localRep (hg_sm.mdifferentiable (by simp) x₀)).mpr hloc.fderiv_eq_zero
          exact hW₀_nc i x₀ ((hK_spec i).2.1 hx₀K) hcrit
        exact lt_of_lt_of_le hx₀_lt (hx₀_min hxi)
      · obtain ⟨x₀, hx₀K, hx₀_max⟩ :=
          (hK_spec i).1.exists_isMaxOn hK_ne hg_sm.continuous.continuousOn
        have hx₀_lt : g_new x₀ < 11 / 2 := by
          by_contra hge
          push Not at hge
          have hmaxW : ∀ y ∈ W₀ i, g_new y ≤ g_new x₀ := fun y hyW => by
            by_cases hyK : y ∈ K_supp i
            · exact hx₀_max hyK
            · rw [hW_out y hyW hyK]; linarith [(S.F_self_int_bounds y).2]
          let e := chartAt (Euc 5) x₀
          have hx₀_src : x₀ ∈ e.source := mem_chart_source (Euc 5) x₀
          have hO_open : IsOpen (e.target ∩ e.symm ⁻¹' W₀ i) :=
            e.continuousOn_symm.isOpen_inter_preimage e.open_target (hW₀_open i)
          have hO_mem : e x₀ ∈ e.target ∩ e.symm ⁻¹' W₀ i :=
            ⟨e.map_source hx₀_src,
              by rw [Set.mem_preimage, e.left_inv hx₀_src]; exact (hK_spec i).2.1 hx₀K⟩
          have hloc : IsLocalMax (localRep 5 g_new x₀) (extChartAt (𝓘(ℝ, Euc 5)) x₀ x₀) := by
            change ∀ᶠ y in 𝓝 (e x₀), localRep 5 g_new x₀ y ≤ localRep 5 g_new x₀ (e x₀)
            filter_upwards [hO_open.mem_nhds hO_mem] with y hy
            have heval₀ : localRep 5 g_new x₀ (e x₀) = g_new x₀ := by
              change g_new (e.symm (e x₀)) = g_new x₀; rw [e.left_inv hx₀_src]
            rw [heval₀]
            exact hmaxW (e.symm y) hy.2
          have hcrit : IsCriticalPt 5 g_new x₀ :=
            (isCriticalPt_iff_localRep (hg_sm.mdifferentiable (by simp) x₀)).mpr hloc.fderiv_eq_zero
          exact hW₀_nc i x₀ ((hK_spec i).2.1 hx₀K) hcrit
        exact lt_of_le_of_lt (hx₀_max hxi) hx₀_lt
    · push Not at hxK
      rw [hg_out x hxK]
      exact S.F_self_int_bounds x
  let built := mkWallTrappedSelfIndexedOfInteriorEdit_5d S C_col K_supp (fun i => (hK_spec i).1) hK_lf_cyl
    g_new X_new S.critIdx hg_sm hg_out hbounds (hMorse S.F_self_isMorse) hcrit_fin hcrit_nw
    hcritIdx_uniq hself hX_nn hX_pos hX_walls
  refine ⟨built.1.1, built.2.1 ▸ built.1.2.2, built.2.2.1, built.2.2.2.1, built.2.2.2.2.1,
    built.2.2.2.2.2.1, ?_, ?_⟩
  · intro w; rw [built.2.2.2.2.2.2.1]; exact hcrit_iff w
  · intro w hcw
    rw [built.2.2.2.2.2.2.1] at hcw
    have hcw' := (hcrit_iff w).mp hcw
    refine ⟨by rw [built.2.2.2.2.2.2.2.2], ?_⟩
    change (built.1.1.F_self ∘ Subtype.val) w = S.F_self w.1
    rw [built.2.2.2.2.2.2.1, hg_out w fun i hi => hcw'.2 i ((hK_spec i).2.1 hi)]
    rfl

omit [SecondCountableTopology P] in
/-- **Unconditional Controlled Middle-Level Loop Filling (`exists_middleLevel_controlled_nullhomotopy_5d`)**:
Chains `exists_wallTrapped_gradient_projection_middleLevel_5d` and
`exists_middleLevel_disc_of_projection_5d` unconditionally on ANY
`S : WallTrappedSelfIndexedStructure hU D eU δ`, filling every continuous loop
`γ : C(BoundaryS1, S.intermediateLevel 2)` by a continuous disc `G : C(ClosedD2, S.intermediateLevel 2)`
inside `M_{5/2}` with explicit control bound `< δ + 5`! -/
theorem exists_middleLevel_controlled_nullhomotopy_5d
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (γ : C(BoundaryS1, S.intermediateLevel 2)) :
    ∃ G : C(ClosedD2, S.intermediateLevel 2),
      (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
      ∀ u : ClosedD2, ∃ z : BoundaryS1, ∃ w_int : CappedInterior U,
        dist (S.Wctrl.r (G u).1.1) (S.Wctrl.r (γ z).1.1) < δ (S.Wctrl.r w_int.1) + 5 ∧
        dist (S.Wctrl.r (G u).1.1) (S.Wctrl.r w_int.1) ≤ 5 := by
  obtain ⟨Z, hZ_closed, hZ_disj, π, ⟨ι, hι_cnt, s, φ, hφ_diff, hZ_cov⟩, hπ_cont, hπ_fix, hπ_disp⟩ :=
    exists_wallTrapped_gradient_projection_middleLevel_5d S
  have hZ_trace : IsSmooth2DTrace5D Z := ⟨ι, hι_cnt, s, φ, hφ_diff, hZ_cov⟩
  exact exists_middleLevel_disc_of_projection_5d S hZ_closed hZ_trace hZ_disj π hπ_cont hπ_fix hπ_disp γ

/-- **Simultaneous 4D Circle Isotopy & 5D Collar-Twist Lifting on `S.intermediateLevel 2`
(`exists_middleLevel_smooth_isotopies_and_collar_twist_5d`)**:
Chains `exists_smooth_circle_homotopy_4d`, `exists_simultaneous_smooth_circle_isotopies_4d`, and
`exists_simultaneous_collar_twist_of_circle_isotopies_5d` on the smooth regular middle level
`M_{5/2} = S.intermediateLevel 2`, upgrading any countable locally finite family of continuous
circle homotopies in open sets `U_i ⊆ M_{5/2}` to ONE globally smooth 5D vector field `X_tw`
preserving `X_tw.lieDeriv (S.F_self ∘ Subtype.val) = S.X_self.lieDeriv (S.F_self ∘ Subtype.val)`
identically everywhere! -/
theorem exists_middleLevel_smooth_isotopies_and_collar_twist_5d
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {c ε δ_col : ℝ} (hε : 0 < ε) (hδ_col : 0 < δ_col)
    {U_col : Set (CappedInterior U)} (hUcol_open : IsOpen U_col)
    (hUcol_slab : ∀ x : CappedInterior U, S.F_self x.1 ∈ Set.Ioo (c - δ_col) (c + ε + δ_col) → x ∈ U_col)
    {Ψ : S.intermediateLevel 2 × ℝ → CappedInterior U} {π_M4 : CappedInterior U → S.intermediateLevel 2}
    (hΨ_sm :
      letI := S.intermediateLevelChartedSpace 2
      ContMDiffOn (𝓘(ℝ, Euc4).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ Ψ (Set.univ ×ˢ Set.Ioo (c - δ_col) (c + ε + δ_col)))
    (hπ_sm :
      letI := S.intermediateLevelChartedSpace 2
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc4)) ∞ π_M4 U_col)
    (hΨ_mem : ∀ y s, s ∈ Set.Ioo (c - δ_col) (c + ε + δ_col) → Ψ (y, s) ∈ U_col)
    (hΨ_inv : ∀ y s, s ∈ Set.Ioo (c - δ_col) (c + ε + δ_col) → π_M4 (Ψ (y, s)) = y ∧ S.F_self (Ψ (y, s)).1 = s)
    (hUcol_inv : ∀ x ∈ U_col, S.F_self x.1 ∈ Set.Ioo (c - δ_col) (c + ε + δ_col) ∧ Ψ (π_M4 x, S.F_self x.1) = x)
    (hX_pos : ∀ x ∈ U_col, 0 < S.X_self.lieDeriv (S.F_self ∘ Subtype.val) x)
    (hΨ_flow : ∀ (y : S.intermediateLevel 2) (s : ℝ), s ∈ Set.Ioo (c - δ_col) (c + ε + δ_col) →
      ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U), Ψ (y, s) ∈ e.source →
        HasDerivAt (fun τ => e (Ψ (y, τ)))
          ((S.X_self.lieDeriv (S.F_self ∘ Subtype.val) (Ψ (y, s)))⁻¹ •
            chartVec e S.X_self.toFun (e (Ψ (y, s)))) s)
    {ι : Type} [Countable ι]
    {U_iso : ι → Set (S.intermediateLevel 2)} (hUiso_open : ∀ i, IsOpen (U_iso i)) (hUiso_lf : LocallyFinite U_iso)
    {γ₀ γ₁ : ι → ℝ → S.intermediateLevel 2}
    (hγ₀_sm : letI := S.intermediateLevelChartedSpace 2; ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ (γ₀ i))
    (hγ₁_sm : letI := S.intermediateLevelChartedSpace 2; ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ (γ₁ i))
    (hγ₀_per : ∀ i θ, γ₀ i (θ + 2 * Real.pi) = γ₀ i θ)
    (hγ₁_per : ∀ i θ, γ₁ i (θ + 2 * Real.pi) = γ₁ i θ)
    (hγ₀_U : ∀ i θ, γ₀ i θ ∈ U_iso i)
    (hγ₁_U : ∀ i θ, γ₁ i θ ∈ U_iso i)
    (hγ₀_inj : ∀ i, Set.InjOn (γ₀ i) (Set.Ico 0 (2 * Real.pi)))
    (hγ₁_inj : ∀ i, Set.InjOn (γ₁ i) (Set.Ico 0 (2 * Real.pi)))
    (hγ₀_imm : letI := S.intermediateLevelChartedSpace 2
      ∀ i θ, ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ (S.intermediateLevel 2),
        γ₀ i θ ∈ e.source → deriv (e ∘ γ₀ i) θ ≠ 0)
    (hγ₁_imm : letI := S.intermediateLevelChartedSpace 2
      ∀ i θ, ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ (S.intermediateLevel 2),
        γ₁ i θ ∈ e.source → deriv (e ∘ γ₁ i) θ ≠ 0)
    (hγ₀_disj : ∀ i j, i ≠ j → ∀ θ₁ θ₂, γ₀ i θ₁ ≠ γ₀ j θ₂)
    (hγ₁_disj : ∀ i j, i ≠ j → ∀ θ₁ θ₂, γ₁ i θ₁ ≠ γ₁ j θ₂)
    {D₀ : ι → Euc 2 → S.intermediateLevel 2} (hD₀_cont : ∀ i, Continuous (D₀ i))
    (hD₀_bdry : ∀ i (θ : ℝ), D₀ i (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) = γ₀ i θ)
    {H₀_cont : ι → ℝ × ℝ → S.intermediateLevel 2} (hH₀_cont : ∀ i, Continuous (H₀_cont i))
    (hH₀_per : ∀ i t θ, H₀_cont i (t, θ + 2 * Real.pi) = H₀_cont i (t, θ))
    (hH₀_0 : ∀ i, ∀ t ≤ 0, ∀ θ, H₀_cont i (t, θ) = γ₀ i θ)
    (hH₀_1 : ∀ i, ∀ t, 1 ≤ t → ∀ θ, H₀_cont i (t, θ) = γ₁ i θ)
    (hH₀_U : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, H₀_cont i (t, θ) ∈ U_iso i) :
    letI := S.intermediateLevelChartedSpace 2
    ∃ (H : ι → ℝ → ℝ → S.intermediateLevel 2)
      (X_tw : SmoothVectorField 5 (CappedInterior U)) (K_i : ι → Set (CappedInterior U)),
      (∀ i, IsCompact (K_i i)) ∧
      (∀ i, K_i i ⊆ U_col ∩ π_M4 ⁻¹' (U_iso i) ∩
        (S.F_self ∘ Subtype.val) ⁻¹' Set.Ioo (c + ε / 32) (c + 31 * ε / 32)) ∧
      LocallyFinite K_i ∧
      Pairwise (Function.onFun Disjoint K_i) ∧
      (∀ x, X_tw.lieDeriv (S.F_self ∘ Subtype.val) x = S.X_self.lieDeriv (S.F_self ∘ Subtype.val) x) ∧
      (∀ x ∉ ⋃ i, K_i i, X_tw.toFun x = S.X_self.toFun x) ∧
      (∀ i θ, H i 0 θ = γ₀ i θ) ∧
      (∀ i θ, H i 1 θ = γ₁ i θ) ∧
      (∀ (i : ι) (θ : ℝ) (s : ℝ), s ∈ Set.Ioo (c - δ_col) (c + ε + δ_col) →
        ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U), Ψ (H i ((s - c) / ε) θ, s) ∈ e.source →
          HasDerivAt (fun τ => e (Ψ (H i ((τ - c) / ε) θ, τ)))
            ((S.X_self.lieDeriv (S.F_self ∘ Subtype.val) (Ψ (H i ((s - c) / ε) θ, s)))⁻¹ •
              chartVec e X_tw.toFun (e (Ψ (H i ((s - c) / ε) θ, s)))) s) := by
  classical
  let : ChartedSpace Euc4 (S.intermediateLevel 2) := S.intermediateLevelChartedSpace 2
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ (S.intermediateLevel 2) := S.intermediateLevel_isManifold 2
  -- Step 1: Smooth each continuous homotopy `H₀_cont i` via `exists_smooth_circle_homotopy_4d`!
  have hsm_all := fun i : ι => exists_smooth_circle_homotopy_4d (hUiso_open i) (hγ₀_sm i) (hγ₁_sm i)
    (hγ₀_per i) (hγ₁_per i) (hγ₀_U i) (hγ₁_U i) (hD₀_cont i) (hD₀_bdry i)
    (hH₀_cont i) (hH₀_per i) (hH₀_0 i) (hH₀_1 i) (hH₀_U i)
  choose H_sm hHsm_cd hHsm_per hHsm_0 hHsm_1 hHsm_U using hsm_all
  -- Step 2: Upgrade simultaneously to pairwise-disjoint embedded smooth circle isotopies `H i`!
  obtain ⟨H, hH_cd, hH_per, hH_0, hH_1, hH_U, hH_imm, hH_inj, hH_disj⟩ :=
    exists_simultaneous_smooth_circle_isotopies_4d hUiso_open hγ₀_inj hγ₁_inj hγ₀_imm hγ₁_imm
      hγ₀_disj hγ₁_disj hHsm_cd hHsm_per hHsm_0 hHsm_1 hHsm_U
  -- Step 3: Lift simultaneously into ONE 5D collar-twist vector field `X_tw`!
  obtain ⟨X_tw, K_i, hK_cpt, hK_sub, hK_lf, hK_pw, hXtw_lie, hXtw_out, hXtw_flow⟩ :=
    exists_simultaneous_collar_twist_of_circle_isotopies_5d (F := S.F_self ∘ Subtype.val)
      S.F_self_smooth_int hε hδ_col hUcol_open hUcol_slab hΨ_sm hπ_sm hΨ_mem hΨ_inv hUcol_inv
      hX_pos hΨ_flow hUiso_open hUiso_lf hH_cd hH_per
      (fun i t ht θ => by rw [hH_0 i t ht θ, hH_0 i 0 (by norm_num) θ])
      (fun i t ht θ => by rw [hH_1 i t ht θ, hH_1 i 1 (by norm_num) θ])
      hH_U hH_inj hH_imm hH_disj
  exact ⟨H, X_tw, K_i, hK_cpt, hK_sub, hK_lf, hK_pw, hXtw_lie, hXtw_out,
    fun i θ => hH_0 i 0 (by norm_num) θ,
    fun i θ => hH_1 i 1 (by norm_num) θ,
    hXtw_flow⟩

end WallTrappedInteriorSurgeryEngines5D

/-! ## Part 3 — Top-Level Handle-Trading & `Pure23RegularCobordismPackage5D` Assembly -/

section TopLevelPure23Assembly5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- **Stage A Geometric Hypothesis (`WallTrappedZeroFiveEliminationHyp5D`)**:
Given `hCancel : SimultaneousMilnorCancellation5D` and a wall-trapped self-indexed Morse structure
`(S₀, C₀)` on `CappedCylinder U` with `[ContractibleSpace P]`, eliminates all index-`0` and
index-`5` critical points while preserving `Wctrl` and `CappedBoundaryCollarData5D`. -/
def WallTrappedZeroFiveEliminationHyp5D : Prop :=
  SimultaneousMilnorCancellation5D.{0, 0} →
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S₀ : WallTrappedSelfIndexedStructure hU D eU δ)
    (_C₀ : CappedBoundaryCollarData5D S₀)
    (_hδ_le : ∀ t : HalfLine, δ t ≤ 1 / 8),
    ∃ (S₁ : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S₁),
      S₁.Wctrl = S₀.Wctrl ∧
      ∀ w : CappedInterior U, IsCriticalPt 5 (S₁.F_self ∘ Subtype.val) w →
        (S₁.critIdx w).1 ≠ 0 ∧ (S₁.critIdx w).1 ≠ 5

/-- **Stage B Geometric Hypothesis (`WallTrappedOneFourTradingAndSameLevelHyp5D`)**:
Given `hCancel : SimultaneousMilnorCancellation5D` and a `0/5`-free wall-trapped self-indexed Morse
structure `(S₁, C₁)` on `CappedCylinder U` with `[ContractibleSpace P]`, executes `1 → 3` and
`4 → 2` handle trading together with same-leveling (`F_self = 2` on index-2, `F_self = 3` on
index-3) while preserving `Wctrl` and `CappedBoundaryCollarData5D`. -/
def WallTrappedOneFourTradingAndSameLevelHyp5D : Prop :=
  SimultaneousMilnorCancellation5D.{0, 0} →
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S₁ : WallTrappedSelfIndexedStructure hU D eU δ)
    (_C₁ : CappedBoundaryCollarData5D S₁)
    (_hNo05 : ∀ w : CappedInterior U, IsCriticalPt 5 (S₁.F_self ∘ Subtype.val) w →
      (S₁.critIdx w).1 ≠ 0 ∧ (S₁.critIdx w).1 ≠ 5)
    (_hδ_le : ∀ t : HalfLine, δ t ≤ 1 / 8),
    ∃ (S_23 : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S_23),
      S_23.Wctrl = S₁.Wctrl ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (S_23.F_self ∘ Subtype.val) w →
        (S_23.critIdx w).1 = 2 ∨ (S_23.critIdx w).1 = 3) ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (S_23.F_self ∘ Subtype.val) w →
        S_23.F_self w.1 = ((S_23.critIdx w).1 : ℝ))

/-- **Top-Level Pure-2/3 Same-Level & `Pure23RegularCobordismPackage5D` Assembly
(`exists_pure23_sameLevel_and_regular23_package_of_handleTrading_5d`)**:
Starts from our **UNCONDITIONAL** Part 1 `(S₀, C₀, hL₀_track)` construction
(`exists_wall_trapped_self_indexed_structure_with_L0_and_boundaryCollar_5d`), chains Stage A
(`0/5`-elimination) and Stage B (`1→3`, `4→2` handle trading & same-leveling) parameterized by
`hCancel : SimultaneousMilnorCancellation5D`, and feeds the resulting pure-2/3 same-level
`(S_23, C_23)` into `exists_regular23_cobordism_and_slabControl_of_pure23_morse_5d` to deliver
`Pure23RegularCobordismPackage5D S_23` together with simultaneous `L₀` control! -/
theorem exists_pure23_sameLevel_and_regular23_package_of_handleTrading_5d
    [ContractibleSpace P]
    {U : Set P} (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀)
    (δ : ControlRadius) (hδ_le : ∀ t : HalfLine, δ t ≤ 1 / 8)
    (hCancel : SimultaneousMilnorCancellation5D.{0, 0})
    (hElim05 : WallTrappedZeroFiveEliminationHyp5D)
    (hTrade14 : WallTrappedOneFourTradingAndSameLevelHyp5D) :
    ∃ (S_23 : WallTrappedSelfIndexedStructure hU D eU δ)
      (_ : CappedBoundaryCollarData5D S_23)
      (_ : Pure23RegularCobordismPackage5D S_23),
      (∀ w : CappedInterior U, IsCriticalPt 5 (S_23.F_self ∘ Subtype.val) w →
        (S_23.critIdx w).1 = 2 ∨ (S_23.critIdx w).1 = 3) ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (S_23.F_self ∘ Subtype.val) w →
        S_23.F_self w.1 = ((S_23.critIdx w).1 : ℝ)) ∧
      (∀ (x : P) (t : unitInterval),
        dist (S_23.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S_23.Wctrl.r (cappedBottom U x)) <
          δ (S_23.Wctrl.r (cappedBottom U (L₀ (t, x))))) := by
  obtain ⟨S₀, C₀, hL₀_track⟩ :=
    exists_wall_trapped_self_indexed_structure_with_L0_and_boundaryCollar_5d hU D eU L₀ hL₀_proper δ
  obtain ⟨S₁, C₁, hW₁, hNo05⟩ := hElim05 hCancel S₀ C₀ hδ_le
  obtain ⟨S_23, C_23, hW₂, hPure23, hSameLevel⟩ := hTrade14 hCancel S₁ C₁ hNo05 hδ_le
  obtain ⟨pkg⟩ := exists_regular23_cobordism_and_slabControl_of_pure23_morse_5d S_23 hPure23 hSameLevel C_23
  refine ⟨S_23, C_23, pkg, hPure23, hSameLevel, ?_⟩
  rw [hW₂, hW₁]
  exact hL₀_track

/-- Weakening a `WallTrappedSelfIndexedStructure` under pointwise control-radius enlargement
`δ₁ ≤ δ₂`, keeping `r_sm`, `slabCut`, `δ_wall`, `F_self`, `X_self`, `critIdx`, and `Wctrl.r`
definitionally identical! -/
def wallTrappedSelfIndexedStructure_weakenRadius
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ₁ δ₂ : ControlRadius} (hδ : ∀ t : HalfLine, δ₁ t ≤ δ₂ t)
    (S : WallTrappedSelfIndexedStructure hU D eU δ₁) :
    WallTrappedSelfIndexedStructure hU D eU δ₂ where
  Wctrl :=
    { r := S.Wctrl.r
      continuous_r := S.Wctrl.continuous_r
      proper_r := S.Wctrl.proper_r
      track_H₀ := fun x s₁ s₂ => lt_of_lt_of_le (S.Wctrl.track_H₀ x s₁ s₂) (hδ _)
      track_H₁ := fun x s₁ s₂ => lt_of_lt_of_le (S.Wctrl.track_H₁ x s₁ s₂) (hδ _)
      loop_fill := fun γ => by
        obtain ⟨F, hF_bdry, hF_diam⟩ := S.Wctrl.loop_fill γ
        exact ⟨F, hF_bdry, fun x => by
          obtain ⟨z, hz⟩ := hF_diam x
          exact ⟨z, lt_of_lt_of_le hz (hδ _)⟩⟩ }
  r_sm := S.r_sm
  slabCut := S.slabCut
  δ_wall := S.δ_wall
  F_self := S.F_self
  X_self := S.X_self
  critIdx := S.critIdx
  layer := S.layer
  r_sm_continuous := S.r_sm_continuous
  r_sm_smooth_int := S.r_sm_smooth_int
  r_sm_close := S.r_sm_close
  r_sm_proper := S.r_sm_proper
  slabCut_strictMono := S.slabCut_strictMono
  slabCut_Ioo := S.slabCut_Ioo
  slabCut_step := S.slabCut_step
  slab_compact := S.slab_compact
  sublevel_compact := S.sublevel_compact
  δ_wall_bounds := S.δ_wall_bounds
  F_self_continuous := S.F_self_continuous
  F_self_bot := S.F_self_bot
  F_self_top := S.F_self_top
  F_self_int_bounds := S.F_self_int_bounds
  F_self_smooth_int := S.F_self_smooth_int
  F_self_isMorse := S.F_self_isMorse
  crit_in_sublevel_finite := S.crit_in_sublevel_finite
  crit_no_wall := S.crit_no_wall
  critIdx_unique := S.critIdx_unique
  self_indexed := S.self_indexed
  regular_five_levels := S.regular_five_levels
  isClosed_layer := S.isClosed_layer
  cover_layers := S.cover_layers
  isClosedEmbedding_midEmb := S.isClosedEmbedding_midEmb
  mid_in_interface := S.mid_in_interface
  X_self_nn := S.X_self_nn
  X_self_pos := S.X_self_pos
  X_self_walls := S.X_self_walls
  X_self_trapping_Icc := S.X_self_trapping_Icc
  X_self_trapping_Iic := S.X_self_trapping_Iic

/-- **Exact `BKKPR20Step1BObligation5D_wallTrapped` Discharge (`bkkpr20Step1BObligation5D_of_handleTrading_5d`)**:
Directly discharges the wall-trapped `BKKPR20Step1BObligation5D_wallTrapped` target in
`BKKPR20_ActiveEndToEndBridge5D.lean` for EVERY `δ_in : ControlRadius` (clamping internally to
`min (δ_in t) (1 / 8)` and weakening the control radius back to `δ_in` via
`wallTrappedSelfIndexedStructure_weakenRadius`), from `hCancel`, `hElim05`, and `hTrade14`! -/
theorem bkkpr20Step1BObligation5D_of_handleTrading_5d
    (hCancel : SimultaneousMilnorCancellation5D.{0, 0})
    (hElim05 : WallTrappedZeroFiveEliminationHyp5D)
    (hTrade14 : WallTrappedOneFourTradingAndSameLevelHyp5D) :
    BKKPR20Step1BObligation5D_wallTrapped := by
  intro P _ _ _ _ _ _ U hU D eU L₀ hL₀_proper δ_in
  let δ_cl : ControlRadius :=
    { toFun := fun t => min (δ_in t) (1 / 8 : ℝ)
      continuous_toFun := δ_in.continuous_toFun.min continuous_const
      pos := fun t => lt_min (δ_in.pos t) (by norm_num) }
  have hδ_le_in : ∀ t : HalfLine, δ_cl t ≤ δ_in t := fun t => min_le_left _ _
  have hδ_le_eighth : ∀ t : HalfLine, δ_cl t ≤ 1 / 8 := fun t => min_le_right _ _
  obtain ⟨S_23, C_23, _, hPure23, hSameLevel, hL₀_track⟩ :=
    exists_pure23_sameLevel_and_regular23_package_of_handleTrading_5d
      hU D eU L₀ hL₀_proper δ_cl hδ_le_eighth hCancel hElim05 hTrade14
  let S_out : WallTrappedSelfIndexedStructure hU D eU δ_in :=
    wallTrappedSelfIndexedStructure_weakenRadius hδ_le_in S_23
  let C_out : CappedBoundaryCollarData5D S_out :=
    cappedBoundaryCollarData5D_of_collar_agree C_23 S_out
      C_23.hV₀_open C_23.hV₁_open C_23.hM₀_V₀ C_23.hM₁_V₁
      (fun _ _ => rfl) (fun _ _ => rfl)
  exact ⟨S_out, hPure23, hSameLevel, ⟨C_out⟩, fun x t =>
    lt_of_lt_of_le (hL₀_track x t) (hδ_le_in _)⟩

/-- **Exact `BKKPR20Step1BObligation5D_wallTrapped` + `Pure23RegularCobordismPackage5D` Combined Assembly
(`exists_step1B_data_of_handleTrading_5d`)**:
Delivers BOTH the `BKKPR20Step1BObligation5D_wallTrapped` witness AND the Step 1A
`Pure23RegularCobordismPackage5D S` for any `δ_in : ControlRadius`! -/
theorem exists_step1B_data_of_handleTrading_5d
    [ContractibleSpace P]
    {U : Set P} (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀)
    (δ_in : ControlRadius)
    (hCancel : SimultaneousMilnorCancellation5D.{0, 0})
    (hElim05 : WallTrappedZeroFiveEliminationHyp5D)
    (hTrade14 : WallTrappedOneFourTradingAndSameLevelHyp5D) :
    ∃ S : WallTrappedSelfIndexedStructure hU D eU δ_in,
      (∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
        (S.critIdx w).1 = 2 ∨ (S.critIdx w).1 = 3) ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
        S.F_self w.1 = ((S.critIdx w).1 : ℝ)) ∧
      Nonempty (CappedBoundaryCollarData5D S) ∧
      Nonempty (Pure23RegularCobordismPackage5D S) ∧
      (∀ (x : P) (t : unitInterval),
        dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
          δ_in (S.Wctrl.r (cappedBottom U (L₀ (t, x))))) := by
  obtain ⟨S, hPure23, hSameLevel, ⟨C_col⟩, hL₀_track⟩ :=
    bkkpr20Step1BObligation5D_of_handleTrading_5d hCancel hElim05 hTrade14 hU D eU L₀ hL₀_proper δ_in
  obtain ⟨pkg⟩ := exists_regular23_cobordism_and_slabControl_of_pure23_morse_5d S hPure23 hSameLevel C_col
  exact ⟨S, hPure23, hSameLevel, ⟨C_col⟩, ⟨pkg⟩, hL₀_track⟩

end TopLevelPure23Assembly5D

/-! ## Part 4 — Concrete Non-Vacuity Witness on `Euc 4` -/

section NonVacuityBoundaryCollar5D

/-- Concrete unconditional non-vacuity witness on `P = Euc 4`, `U = Set.univ`:
`CappedCylinder (Set.univ : Set Euc4)` admits a genuine `WallTrappedSelfIndexedStructure` WITH
both `CappedBoundaryCollarData5D S` AND simultaneous `L₀` track control! -/
theorem nonvacuity_wallTrapped_boundaryCollar_with_L0_euc4 (δ : ControlRadius) :
    let D : CappedProperEndData (Set.univ : Set Euc4) :=
      { r₀ := ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩
        R₀ :=
          { toFun := fun p =>
              ⟨(p.2.1.1, ⟨(p.1 : ℝ) * (p.2.1.2 : ℝ),
                mul_nonneg p.1.2.1 p.2.1.2.2.1,
                by nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.1, p.2.1.2.2.2]⟩), Or.inr trivial⟩
            continuous_toFun :=
              ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
                (((continuous_subtype_val.comp continuous_fst).mul
                  (continuous_subtype_val.comp
                    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _)).subtype_mk _
            map_zero_left := fun w => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [cappedBottom])))
            map_one_left := fun w => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp))) }
        hR₀_proper := by
          rw [isProperMap_iff_isCompact_preimage]
          refine ⟨by fun_prop, fun K hK => ?_⟩
          have hK1 : IsCompact ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) :=
            hK.image (continuous_fst.comp continuous_subtype_val)
          have hsub : (fun p : unitInterval × CappedCylinder (Set.univ : Set Euc4) =>
              (⟨(p.2.1.1, ⟨(p.1 : ℝ) * (p.2.1.2 : ℝ),
                mul_nonneg p.1.2.1 p.2.1.2.2.1,
                by nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.1, p.2.1.2.2.2]⟩), Or.inr trivial⟩ :
                CappedCylinder (Set.univ : Set Euc4))) ⁻¹' K ⊆
              Set.univ ×ˢ ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) ⁻¹'
                ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K)) := by
            intro p hp
            exact ⟨trivial, ⟨_, hp, rfl⟩⟩
          have hK2 : IsCompact ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) ⁻¹'
              ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K)) := by
            let e : CappedCylinder (Set.univ : Set Euc4) ≃ₜ Euc4 × unitInterval :=
              { toFun := fun w => w.1
                invFun := fun q => ⟨q, Or.inr trivial⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                continuous_toFun := continuous_subtype_val
                continuous_invFun := continuous_id.subtype_mk _ }
            have hpre : (fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) ⁻¹'
                ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) =
                e.symm '' (((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) ×ˢ Set.univ) := by
              ext w; simp only [Set.mem_preimage, Set.mem_image, Set.mem_prod, Set.mem_univ, and_true]
              constructor
              · intro hw; exact ⟨w.1, hw, rfl⟩
              · rintro ⟨q, hq, rfl⟩; exact hq
            rw [hpre]
            exact (hK1.prod isCompact_univ).image e.symm.continuous
          exact (isCompact_univ.prod hK2).of_isClosed_subset
            (hK.isClosed.preimage (by fun_prop)) hsub
        r₁ := ⟨fun w => ⟨w.1.1, trivial⟩, (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
        R₁ :=
          { toFun := fun p =>
              ⟨(p.2.1.1, ⟨1 - (p.1 : ℝ) * (1 - (p.2.1.2 : ℝ)),
                by nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.1, p.2.1.2.2.2],
                by nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.1, p.2.1.2.2.2]⟩), Or.inr trivial⟩
            continuous_toFun :=
              ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
                ((continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul
                  (continuous_const.sub (continuous_subtype_val.comp
                    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))))).subtype_mk _)).subtype_mk _
            map_zero_left := fun w => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [cappedTop])))
            map_one_left := fun w => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp))) }
        hR₁_proper := by
          rw [isProperMap_iff_isCompact_preimage]
          refine ⟨by fun_prop, fun K hK => ?_⟩
          have hK1 : IsCompact ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) :=
            hK.image (continuous_fst.comp continuous_subtype_val)
          let eC : CappedCylinder (Set.univ : Set Euc4) ≃ₜ Euc4 × unitInterval :=
            { toFun := fun w => w.1
              invFun := fun q => ⟨q, Or.inr trivial⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              continuous_toFun := continuous_subtype_val
              continuous_invFun := continuous_id.subtype_mk _ }
          have hK2 : IsCompact ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) ⁻¹'
              ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K)) := by
            have hpre : (fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) ⁻¹'
                ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) =
                eC.symm '' (((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) ×ˢ Set.univ) := by
              ext w; constructor
              · intro hw; exact ⟨w.1, ⟨hw, trivial⟩, rfl⟩
              · rintro ⟨q, ⟨hq, _⟩, rfl⟩; exact hq
            rw [hpre]
            exact (hK1.prod isCompact_univ).image eC.symm.continuous
          exact (isCompact_univ.prod hK2).of_isClosed_subset
            (hK.isClosed.preimage (by fun_prop)) (fun ⟨_, _⟩ hw => ⟨trivial, ⟨_, hw, rfl⟩⟩) }
    ∃ (S : WallTrappedSelfIndexedStructure isOpen_univ D (Homeomorph.Set.univ Euc4) δ)
      (_ : CappedBoundaryCollarData5D S),
      ∀ (x : Euc4) (t : unitInterval),
        dist (S.Wctrl.r (cappedBottom (Set.univ : Set Euc4) (ContinuousMap.Homotopy.refl (ContinuousMap.id Euc4) (t, x))))
          (S.Wctrl.r (cappedBottom (Set.univ : Set Euc4) x)) <
          δ (S.Wctrl.r (cappedBottom (Set.univ : Set Euc4) (ContinuousMap.Homotopy.refl (ContinuousMap.id Euc4) (t, x)))) := by
  have : ContractibleSpace Euc4 :=
    { hequiv_unit' := ⟨{
        toFun := ContinuousMap.const Euc4 ()
        invFun := ContinuousMap.const Unit (0 : Euc4)
        left_inv := ⟨{
          toFun := fun p => (p.1 : ℝ) • p.2
          continuous_toFun := (continuous_subtype_val.comp continuous_fst).smul continuous_snd
          map_zero_left := fun _ => by simp
          map_one_left := fun _ => by simp }⟩
        right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩ }
  intro D
  have hL₀_proper : IsProperMap (ContinuousMap.Homotopy.refl (ContinuousMap.id Euc4)) := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨(ContinuousMap.Homotopy.refl (ContinuousMap.id Euc4)).continuous, fun K hK => ?_⟩
    have hpre : (ContinuousMap.Homotopy.refl (ContinuousMap.id Euc4)) ⁻¹' K = Set.univ ×ˢ K := by
      ext ⟨t, x⟩; simp
    rw [hpre]; exact isCompact_univ.prod hK
  exact exists_wall_trapped_self_indexed_structure_with_L0_and_boundaryCollar_5d
    isOpen_univ D (Homeomorph.Set.univ Euc4)
    (ContinuousMap.Homotopy.refl (ContinuousMap.id Euc4)) hL₀_proper δ

end NonVacuityBoundaryCollar5D

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.cappedBoundaryCollarData5D_of_collar_agree
#print axioms Poincare4DModern.Outer.cappedBoundaryCollarData5D_of_locallyFinite_compact_interior_edit
#print axioms Poincare4DModern.Outer.cappedBoundaryCollarData5D_of_height_band_edit
#print axioms Poincare4DModern.Outer.exists_wall_trapped_gradient_with_boundaryCollar_5d
#print axioms Poincare4DModern.Outer.exists_wall_trapped_self_indexed_structure_with_boundaryCollar_5d
#print axioms Poincare4DModern.Outer.exists_wall_trapped_self_indexed_structure_with_L0_and_boundaryCollar_5d
#print axioms Poincare4DModern.Outer.mkWallTrappedSelfIndexedOfInteriorEdit_5d
#print axioms Poincare4DModern.Outer.exists_wallTrapped_simultaneous_23_birth_5d
#print axioms Poincare4DModern.Outer.exists_wallTrapped_simultaneous_cancellation_5d
#print axioms Poincare4DModern.Outer.exists_middleLevel_controlled_nullhomotopy_5d
#print axioms Poincare4DModern.Outer.exists_middleLevel_smooth_isotopies_and_collar_twist_5d
#print axioms Poincare4DModern.Outer.exists_pure23_sameLevel_and_regular23_package_of_handleTrading_5d
#print axioms Poincare4DModern.Outer.bkkpr20Step1BObligation5D_of_handleTrading_5d
#print axioms Poincare4DModern.Outer.exists_step1B_data_of_handleTrading_5d
#print axioms Poincare4DModern.Outer.nonvacuity_wallTrapped_boundaryCollar_with_L0_euc4
