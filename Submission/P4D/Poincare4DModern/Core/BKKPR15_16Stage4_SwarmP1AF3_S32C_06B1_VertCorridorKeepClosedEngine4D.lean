import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_06A_Stage1UncondCapsAndTrimTorus4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03B_Stage1ExtAndInv2V3Interface4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B2_ParTorusExactWall4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module 06B1: Vertical-Corridor Keep-Closed Push-Down Engine
(`BKKPR15_16Stage4_SwarmP1AF3_S32C_06B1_VertCorridorKeepClosedEngine4D`)

Provides the general vertical-corridor-preserving push-down and sequential induction machinery
shared by BOTH Stage-1 (`S32C_06B2`) and Stage-2 (`S32C_07B`):

1. **`s32cVertSegSet` & `s32c_exists_horiz_shift_off_vertSegs`**:
   For finite `P_MB, P_hit ⊆ parabLensInt2D` (`Disjoint P_hit P_MB`) and open `W_V ⊇ V_MB`,
   constructs a smooth diffeomorphism `φ : SmoothEucDiffeo 2` supported inside `W_V ∩ parabLensInt2D \ P_MB`
   (fixing `parabLensBdry2D`, `parabLens2Dᶜ`, `W_Vᶜ`, and `P_MB`) that shifts EVERY `p ∈ P_hit`
   horizontally off the vertical-segment union `V_MB := s32cVertSegSet P_MB`!
2. **`s32c_single_chart_pushdown_keep_closed`**:
   `K_stay`-preserving upgrade of `S32C_04.s32c_single_chart_transverse_pushdown_cap`: whenever
   `K_stay ⊆ Euc 2` is closed and disjoint from the core hit locus, every cut-out ball misses
   `K_stay`, so on `parabLens2D ∩ K_stay`, `f' p = f p ∨ f' p ∈ Ψ '' N_full` (hence zero `K_bB`
   hits are ever introduced on `K_stay` whenever `Ψ '' N_full` avoids `K_bB` — covering ALL
   Stage-1 retained bases and ALL Stage-2 open bases!).
3. **`s32c_trimmed_torus_pushdown_keep_closed`**:
   `K_stay`-preserving upgrade of `S32C_06A0.s32c_trimmed_torus_transverse_pushdown_cap`: returns
   `(f', r_lo, P)` with `f' p = P (f p)` and `‖v‖ ≥ r_lo` on `parabLens2D ∩ K_stay`, covering
   ALL Stage-1 `.localFill` tori, ALL Stage-2 tori, and feeding directly into `S32C_06B2`'s
   `.parallelTorus` `V_MB` wall-clearance step!
4. **`s32c_finite_vertCorridor_induction`**:
   Finite-step sequential induction over `Fin N` closed obstacles `Obs k` powered directly by
   `V0_03A.v0_resmooth_preserve_vertCorridor`, preserving `parabLensBdry2D`, the `(c, L)`-shell,
   and literal `03D2D` `hf_vert_corridor` at every single step!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff InnerProductSpace
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop

namespace Poincare4DModern.Core

/-! ## Section 1: Vertical-Segment Union `s32cVertSegSet` & Horizontal Hit-Shift Diffeomorphism -/

section HorizShiftOffVertSegs

/-- Finite union of downward `c = 0` vertical guiding segments below points of `P_MB ⊆ Euc 2`. -/
def s32cVertSegSet (P_MB : Set (Euc 2)) : Set (Euc 2) :=
  ⋃ q ∈ P_MB, v0VertArcPt q '' Set.Icc (0 : ℝ) 1

lemma s32cVertSegSet_isCompact {P_MB : Set (Euc 2)} (hfin : P_MB.Finite) :
    IsCompact (s32cVertSegSet P_MB) := by
  refine hfin.isCompact_biUnion fun q _ => ?_
  have hc : Continuous (fun τ : ℝ => v0VertArcPt q τ) :=
    v0VertArcPt_continuous.comp (continuous_const.prodMk continuous_id)
  exact isCompact_Icc.image hc

lemma s32cVertSegSet_isClosed {P_MB : Set (Euc 2)} (hfin : P_MB.Finite) :
    IsClosed (s32cVertSegSet P_MB) :=
  (s32cVertSegSet_isCompact hfin).isClosed

lemma s32cVertSegSet_subset_parabLens2D {P_MB : Set (Euc 2)} (hsub : P_MB ⊆ parabLens2D) :
    s32cVertSegSet P_MB ⊆ parabLens2D := by
  rintro _ hmem
  rcases Set.mem_iUnion₂.mp hmem with ⟨q, hq, τ, hτ, rfl⟩
  exact v0VertArcPt_mem_parabLens2D (hsub hq) hτ

lemma mem_s32cVertSegSet_self {P_MB : Set (Euc 2)} {q : Euc 2} (hq : q ∈ P_MB) :
    q ∈ s32cVertSegSet P_MB := by
  refine Set.mem_iUnion₂.mpr ⟨q, hq, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  ext i; fin_cases i
  · change (v0VertArcPt q 1) 0 = q 0
    exact (v0VertArcPt_coords q 1).1
  · change (v0VertArcPt q 1) 1 = q 1
    rw [(v0VertArcPt_coords q 1).2]; ring

lemma mem_s32cVertSegSet_imp_x_mem {P_MB : Set (Euc 2)} {p : Euc 2} (hp : p ∈ s32cVertSegSet P_MB) :
    ∃ q ∈ P_MB, p 0 = q 0 := by
  rcases Set.mem_iUnion₂.mp hp with ⟨q, hq, τ, _, rfl⟩
  exact ⟨q, hq, (v0VertArcPt_coords q τ).1⟩

/-- **Horizontal Hit-Shift Diffeomorphism Off `s32cVertSegSet P_MB` (`s32c_exists_horiz_shift_off_vertSegs`)**:
Given finite `P_MB, P_hit ⊆ parabLensInt2D` with `Disjoint P_hit P_MB` and open `W_V ⊇ s32cVertSegSet P_MB`,
constructs a `SmoothEucDiffeo 2` supported inside `W_V ∩ parabLensInt2D \ P_MB` (fixing a neighborhood
of `parabLensBdry2D`, `parabLens2Dᶜ`, `W_Vᶜ`, and `P_MB`) shifting every `p ∈ P_hit` strictly off
`s32cVertSegSet P_MB`! -/
theorem s32c_exists_horiz_shift_off_vertSegs
    {P_MB P_hit W_V : Set (Euc 2)}
    (hPMB_fin : P_MB.Finite) (_hPMB_int : P_MB ⊆ parabLensInt2D)
    (hPhit_fin : P_hit.Finite) (hPhit_int : P_hit ⊆ parabLensInt2D)
    (hDisj : Disjoint P_hit P_MB)
    (hWV_open : IsOpen W_V) (hV_sub_W : s32cVertSegSet P_MB ⊆ W_V) :
    ∃ (δ_bdry : ℝ) (φ : SmoothEucDiffeo 2),
      0 < δ_bdry ∧
      (∀ z : Euc 2, z ∈ Metric.thickening δ_bdry parabLensBdry2D ∨ z ∉ parabLens2D → φ.toEquiv z = z) ∧
      (∀ z : Euc 2, z ∉ W_V → φ.toEquiv z = z) ∧
      (∀ q ∈ P_MB, φ.toEquiv q = q) ∧
      (∀ z : Euc 2, z ∈ parabLens2D ↔ φ.toEquiv z ∈ parabLens2D) ∧
      (∀ z : Euc 2, z ∈ parabLensInt2D ↔ φ.toEquiv z ∈ parabLensInt2D) ∧
      (∀ z : Euc 2, z ∈ W_V ↔ φ.toEquiv z ∈ W_V) ∧
      (∀ p ∈ P_hit, φ.toEquiv p ∉ s32cVertSegSet P_MB) := by
  classical
  let P_bad : Set (Euc 2) := P_hit ∩ s32cVertSegSet P_MB
  have hPbad_fin : P_bad.Finite := hPhit_fin.subset Set.inter_subset_left
  let eB := hPbad_fin.equivFin
  let M_b : ℕ := Nat.card P_bad
  let p_b : Fin M_b → Euc 2 := fun a => (eB.symm a).1
  have hp_b_inj : Function.Injective p_b := fun a b h => eB.symm.injective (Subtype.ext h)
  have hp_b_mem : ∀ a : Fin M_b, p_b a ∈ P_bad := fun a => (eB.symm a).2
  -- Open neighborhood of `P_bad` inside `W_V ∩ parabLensInt2D` avoiding `P_MB ∪ (P_hit \ P_bad)`:
  let K_avoid_dom : Set (Euc 2) := P_MB ∪ (P_hit \ P_bad)
  have hKavoid_cl : IsClosed K_avoid_dom :=
    hPMB_fin.isClosed.union (hPhit_fin.subset (by exact fun _ h => h.1)).isClosed
  let U_dom : Set (Euc 2) := (W_V ∩ parabLensInt2D) \ K_avoid_dom
  have hUdom_open : IsOpen U_dom := (hWV_open.inter isOpen_parabLensInt2D).sdiff hKavoid_cl
  have hp_b_U : ∀ a : Fin M_b, p_b a ∈ U_dom := fun a => by
    have hpb := hp_b_mem a
    refine ⟨⟨hV_sub_W hpb.2, hPhit_int hpb.1⟩, ?_⟩
    rintro (hMB | hDiff)
    · exact Set.disjoint_left.mp hDisj hpb.1 hMB
    · exact hDiff.2 hpb
  obtain ⟨r_b, hrb0, hrb_sub, hrb_pw⟩ :=
    s32c_exists_disjoint_radii_in_open hp_b_inj hUdom_open hp_b_U
  -- Build smooth horizontal vector field `V` supported in `⋃ a, ball (p_b a) (r_b a / 2)`:
  let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let χ_a (a : Fin M_b) (z : Euc 2) : ℝ :=
    1 - v0Bump1D ((r_b a / 3) ^ 2) ((r_b a / 2) ^ 2) (‖z - p_b a‖ ^ 2)
  have hχa_cd : ∀ a : Fin M_b, ContDiff ℝ ∞ (χ_a a) := fun a => by
    have hnsq : ContDiff ℝ ∞ (fun z : Euc 2 => ‖z - p_b a‖ ^ 2) := by
      have hEq : (fun z : Euc 2 => ‖z - p_b a‖ ^ 2) =
          fun z => (z 0 - (p_b a) 0) ^ 2 + (z 1 - (p_b a) 1) ^ 2 := by
        funext z
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hEq]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 2).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).pow 2)
    exact contDiff_const.sub ((contDiff_v0Bump1D _ _).comp hnsq)
  have hχa_self : ∀ a : Fin M_b, χ_a a (p_b a) = 1 := fun a => by
    dsimp only [χ_a]
    rw [sub_self, norm_zero, zero_pow two_ne_zero,
      v0Bump1D_zero (by nlinarith [hrb0 a]) (by positivity), sub_zero]
  have hχa_zero : ∀ a : Fin M_b, ∀ z : Euc 2, r_b a / 2 ≤ ‖z - p_b a‖ → χ_a a z = 0 := fun a z hz => by
    dsimp only [χ_a]
    have hsq : (r_b a / 2) ^ 2 ≤ ‖z - p_b a‖ ^ 2 := by nlinarith [hrb0 a, norm_nonneg (z - p_b a)]
    rw [v0Bump1D_one (by nlinarith [hrb0 a]) hsq, sub_self]
  let V : Euc 2 → Euc 2 := fun z => (∑ a : Fin M_b, χ_a a z) • e0
  have hV_cd : ContDiff ℝ ∞ V :=
    (ContDiff.sum fun a _ => hχa_cd a).smul contDiff_const
  let U_act : Set (Euc 2) := ⋃ a : Fin M_b, Metric.ball (p_b a) (r_b a / 2)
  have hUact_sub : U_act ⊆ U_dom := by
    rintro z hz
    rcases Set.mem_iUnion.mp hz with ⟨a, ha⟩
    exact hrb_sub a (Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self (hrb0 a).le) ha))
  have hV_zero_out : ∀ z : Euc 2, z ∉ U_act → V z = 0 := fun z hz => by
    dsimp only [V]
    have hsum0 : ∑ a : Fin M_b, χ_a a z = 0 := by
      refine Finset.sum_eq_zero fun a _ => hχa_zero a z ?_
      by_contra hlt; push Not at hlt
      exact hz (Set.mem_iUnion.mpr ⟨a, by simpa [Metric.mem_ball, dist_eq_norm] using hlt⟩)
    rw [hsum0, zero_smul]
  have hV_zero_4 : ∀ z : Euc 2, (4 : ℝ) ≤ ‖z‖ → V z = 0 := fun z hz => by
    apply hV_zero_out; intro hU
    have hmem := (hUact_sub hU).1.2
    have hsq : ‖z‖ ^ 2 ≤ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      have hz0 : z 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hmem.1, abs_nonneg (z 0)]
      have hz1 : |z 1| ≤ 1 := abs_le.mpr ⟨by nlinarith [hmem.2.1, sq_nonneg (z 0)],
        by nlinarith [hmem.2.2, sq_nonneg (z 0)]⟩
      have hz1sq : z 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1)]
      linarith
    nlinarith [norm_nonneg z]
  obtain ⟨c₀, hc₀0, hmk⟩ := v0_exists_compact_step_diffeo V hV_cd (by norm_num : (0 : ℝ) < 4) hV_zero_4
  -- Avoid the finitely many horizontal differences `q 0 - p_b a 0` for `q ∈ P_MB`:
  let badC : Finset ℝ :=
    ((Finset.univ : Finset (Fin M_b)) ×ˢ hPMB_fin.toFinset).image fun aq => aq.2 0 - (p_b aq.1) 0
  obtain ⟨c, hc_Ioo, hc_not_bad⟩ := ((Set.Ioo_infinite hc₀0).sdiff badC.finite_toSet).nonempty
  obtain ⟨φ, hφ⟩ := hmk c hc_Ioo.1.le hc_Ioo.2.le
  -- Boundary collar margin `δ_bdry > 0` keeping `thickening δ_bdry parabLensBdry2D` outside `⋃ a, closedBall (p_b a) (r_b a)`:
  let K_supp : Set (Euc 2) := ⋃ a : Fin M_b, Metric.closedBall (p_b a) (r_b a)
  have hKsupp_cl : IsClosed K_supp := isClosed_iUnion_of_finite fun _ => Metric.isClosed_closedBall
  have hKsupp_sub_int : K_supp ⊆ parabLensInt2D := by
    rintro z hz; rcases Set.mem_iUnion.mp hz with ⟨a, ha⟩; exact (hrb_sub a ha).1.2
  have hBdry_sub_lens : parabLensBdry2D ⊆ parabLens2D := fun z hz => by
    have hsq : z 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hz.1, abs_nonneg (z 0)]
    refine ⟨hz.1, ?_, ?_⟩ <;> rcases hz.2 with h | h <;> linarith
  have hBdry_cl : IsClosed parabLensBdry2D :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      ((isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).sub continuous_const)).union
        (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2))))
  have hBdry_cpt : IsCompact parabLensBdry2D :=
    isCompact_parabLens2D.of_isClosed_subset hBdry_cl hBdry_sub_lens
  have hBdry_sub_compl : parabLensBdry2D ⊆ K_suppᶜ := fun z hz hK => by
    have hint := hKsupp_sub_int hK
    rcases hz.2 with hlo | hhi <;> linarith [hint.2.1, hint.2.2]
  obtain ⟨δ_bdry, hδ0, hδ_sub⟩ := hBdry_cpt.exists_thickening_subset_open hKsupp_cl.isOpen_compl hBdry_sub_compl
  have hUact_sub_Ksupp : U_act ⊆ K_supp := by
    rintro z hz; rcases Set.mem_iUnion.mp hz with ⟨a, ha⟩
    exact Set.mem_iUnion.mpr ⟨a, Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self (hrb0 a).le) ha)⟩
  have hφ_fix_out : ∀ z : Euc 2, z ∉ U_act → φ.toEquiv z = z := fun z hz => by
    rw [hφ z, hV_zero_out z hz, smul_zero, add_zero]
  have hφ_mem_Uact : ∀ z : Euc 2, z ∈ U_act ↔ φ.toEquiv z ∈ U_act := fun z => by
    constructor
    · intro hz; by_contra hnot
      exact hnot (by rw [φ.toEquiv.injective (hφ_fix_out (φ.toEquiv z) hnot)]; exact hz)
    · intro hz; by_contra hnot; rw [hφ_fix_out z hnot] at hz; exact hnot hz
  refine ⟨δ_bdry, φ, hδ0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    apply hφ_fix_out; intro hU
    rcases hz with hth | hout
    · exact hδ_sub hth (hUact_sub_Ksupp hU)
    · exact hout (parabLensInt2D_subset_parabLens2D (hUact_sub hU).1.2)
  · intro z hz
    apply hφ_fix_out; intro hU; exact hz (hUact_sub hU).1.1
  · intro q hq
    apply hφ_fix_out; intro hU; exact (hUact_sub hU).2 (Or.inl hq)
  · intro z; constructor
    · intro hz
      by_cases hU : z ∈ U_act
      · exact parabLensInt2D_subset_parabLens2D (hUact_sub ((hφ_mem_Uact z).mp hU)).1.2
      · rwa [hφ_fix_out z hU]
    · intro hz
      by_cases hU : z ∈ U_act
      · exact parabLensInt2D_subset_parabLens2D (hUact_sub hU).1.2
      · rwa [hφ_fix_out z hU] at hz
  · intro z; constructor
    · intro hz
      by_cases hU : z ∈ U_act
      · exact (hUact_sub ((hφ_mem_Uact z).mp hU)).1.2
      · rwa [hφ_fix_out z hU]
    · intro hz
      by_cases hU : z ∈ U_act
      · exact (hUact_sub hU).1.2
      · rwa [hφ_fix_out z hU] at hz
  · intro z; constructor
    · intro hz
      by_cases hU : z ∈ U_act
      · exact (hUact_sub ((hφ_mem_Uact z).mp hU)).1.1
      · rwa [hφ_fix_out z hU]
    · intro hz
      by_cases hU : z ∈ U_act
      · exact (hUact_sub hU).1.1
      · rwa [hφ_fix_out z hU] at hz
  · intro p hp
    by_cases hpB : p ∈ P_bad
    · let a : Fin M_b := eB ⟨p, hpB⟩
      have hpa : p_b a = p := congrArg Subtype.val (eB.symm_apply_apply ⟨p, hpB⟩)
      have hV_val : V p = e0 := by
        dsimp only [V]
        have hsum : ∑ b : Fin M_b, χ_a b p = 1 := by
          rw [Finset.sum_eq_single a]
          · rw [← hpa, hχa_self a]
          · intro b _ hba
            refine hχa_zero b p ?_
            by_contra hlt; push Not at hlt
            have h1 : p ∈ Metric.closedBall (p_b a) (r_b a) := hpa ▸ Metric.mem_closedBall_self (hrb0 a).le
            have h2 : p ∈ Metric.closedBall (p_b b) (r_b b) :=
              Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith [hrb0 b])
            exact Set.disjoint_left.mp (hrb_pw hba.symm) h1 h2
          · intro ha; exact (ha (Finset.mem_univ a)).elim
        rw [hsum, one_smul]
      intro hmemV
      obtain ⟨q, hqMB, hxEq⟩ := mem_s32cVertSegSet_imp_x_mem hmemV
      have hφ0 : (φ.toEquiv p) 0 = (p_b a) 0 + c := by
        rw [hφ p, hV_val, hpa]; simp [e0]
      have hc_eq : c = q 0 - (p_b a) 0 := by linarith
      exact hc_not_bad (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨(a, q), Finset.mem_product.mpr ⟨Finset.mem_univ a, hPMB_fin.mem_toFinset.mpr hqMB⟩, hc_eq.symm⟩))
    · have hp_out : p ∉ U_act := fun hU => (hUact_sub hU).2 (Or.inr ⟨hp, hpB⟩)
      rw [hφ_fix_out p hp_out]
      intro hmemV; exact hpB ⟨hp, hmemV⟩

end HorizShiftOffVertSegs

/-! ## Section 2: `K_stay`-Preserving Single-Chart & Trimmed-Torus Transverse Push-Down -/

section KeepClosedPushDown

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
/-- **`K_stay`-Preserving Single-Chart Transverse Push-Down (`s32c_single_chart_pushdown_keep_closed`)**:
Exact `K_stay`-preserving upgrade of `S32C_04.s32c_single_chart_transverse_pushdown_cap`:
whenever closed `K_stay ⊆ Euc 2` is disjoint from the core hit locus, every cut-out ball misses
`K_stay`, so on `parabLens2D ∩ K_stay`, `f' p = f p ∨ f' p ∈ Ψ '' N_full`! -/
theorem s32c_single_chart_pushdown_keep_closed
    {Ψ : Euc4 → M} {U_Ψ : Set Euc4}
    (hUΨ_open : IsOpen U_Ψ)
    (hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_Ψ)
    (hΨ_bij : ∀ z ∈ U_Ψ, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ z) ∘ Ψ) z))
    {A : Set (Euc 2)} (hA_cpt : IsCompact A) (hA_ne : A.Nonempty)
    {δ_u ε : ℝ} (hδu0 : 0 < δ_u) (hε0 : 0 < ε)
    (hFull_sub : (euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆ U_Ψ)
    (hFull_inj : Set.InjOn Ψ (euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))))
    {f : Euc 2 → M} {U_f : Set (Euc 2)}
    (hUf_open : IsOpen U_f) (hLens_Uf : parabLens2D ⊆ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_f)
    {K_avoid U_shell : Set M}
    (hf_avoid : Disjoint (f '' parabLens2D) K_avoid)
    (hf_shell : f '' parabLens2D ⊆ U_shell)
    (hNfull_avoid : Disjoint (Ψ '' (euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))) K_avoid)
    (hNfull_shell : Ψ '' (euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆ U_shell)
    (hf_bdry_miss : Disjoint (f '' parabLensBdry2D)
      (Ψ '' (euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))))
    (hHit_intA : ∀ p ∈ parabLens2D, ∀ x ∈ A, f p = Ψ (euc2ProdToEuc4 (x, 0)) → x ∈ interior A)
    (hHit_tr : ∀ p ∈ parabLens2D, ∀ x ∈ A, f p = Ψ (euc2ProdToEuc4 (x, 0)) →
      IsManifoldTransverseAt 4 (fun u : Euc 2 => Ψ (euc2ProdToEuc4 (u, 0))) f x p)
    {K_stay : Set (Euc 2)} (hKstay_cl : IsClosed K_stay)
    (hHit_miss_stay : ∀ p ∈ parabLens2D, ∀ x ∈ A, f p = Ψ (euc2ProdToEuc4 (x, 0)) → p ∉ K_stay)
    (hCap : ∀ x ∈ interior A,
      ∃ D_mer : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_mer (boundaryS1ToD2 z) = Ψ (euc2ProdToEuc4 (x, (1 + ε) • z.1))) ∧
        Disjoint (Set.range D_mer) (K_avoid ∪ Ψ '' (euc2ProdToEuc4 '' (A ×ˢ ClosedD2))) ∧
        Set.range D_mer ⊆ U_shell) :
    let N_full : Set Euc4 :=
      euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = f p) ∧
      Disjoint (f' '' parabLens2D) (K_avoid ∪ Ψ '' (euc2ProdToEuc4 '' (A ×ˢ ClosedD2))) ∧
      f' '' parabLens2D ⊆ U_shell ∧
      (∀ p ∈ parabLens2D, p ∈ K_stay → f' p = f p ∨ f' p ∈ Ψ '' N_full) ∧
      ∃ (N : ℕ) (D_cap : Fin N → C(ClosedD2, M)),
        (∀ a : Fin N, Disjoint (Set.range (D_cap a)) (K_avoid ∪ Ψ '' (euc2ProdToEuc4 '' (A ×ˢ ClosedD2))) ∧
          Set.range (D_cap a) ⊆ U_shell) ∧
        f' '' parabLens2D ⊆ f '' parabLens2D ∪ Ψ '' N_full ∪ ⋃ a : Fin N, Set.range (D_cap a) := by
  classical
  let N_full : Set Euc4 :=
    euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  have hA_sub_cth : A ⊆ Metric.cthickening δ_u A := Metric.self_subset_cthickening A
  have hmem_Nfull : ∀ u ∈ A, ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε → euc2ProdToEuc4 (u, v) ∈ N_full :=
    fun u hu v hv => ⟨(u, v), ⟨hA_sub_cth hu, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩
  have hA0_Nfull : euc2ProdToEuc4 '' (A ×ˢ ({(0 : Euc 2)} : Set (Euc 2))) ⊆ N_full := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, rfl⟩, rfl⟩; exact hmem_Nfull u hu 0 (by simp; linarith)
  have hf_cont : ContinuousOn f parabLens2D := hf_cd.continuousOn.mono hLens_Uf
  let S_hit : Set (Euc 2) := {p ∈ parabLens2D | ∃ x ∈ A, f p = Ψ (euc2ProdToEuc4 (x, 0))}
  have hShit_int : S_hit ⊆ parabLensInt2D := by
    intro p ⟨hpL, x, hxA, hfx⟩
    by_cases hbd : p ∈ parabLensBdry2D
    · exfalso
      exact Set.disjoint_left.mp hf_bdry_miss ⟨p, hbd, rfl⟩
        ⟨euc2ProdToEuc4 (x, 0), hmem_Nfull x hxA 0 (by simp; linarith), hfx.symm⟩
    · refine ⟨lt_of_le_of_ne hpL.1 ?_, lt_of_le_of_ne hpL.2.1 ?_, lt_of_le_of_ne hpL.2.2 ?_⟩
      · intro habs
        have hsq : p 0 ^ 2 = 1 := by have := congrArg (· ^ 2) habs; simpa [sq_abs] using this
        exact hbd ⟨hpL.1, Or.inl (by linarith [hpL.2.1, hpL.2.2])⟩
      · intro hlow; exact hbd ⟨hpL.1, Or.inl hlow.symm⟩
      · intro hhi; exact hbd ⟨hpL.1, Or.inr hhi⟩
  have hShit_cl : IsClosed S_hit := by
    have hA0_cpt : IsCompact (euc2ProdToEuc4 '' (A ×ˢ ({(0 : Euc 2)} : Set (Euc 2)))) :=
      (hA_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
    have hCore_cl : IsClosed (Ψ '' (euc2ProdToEuc4 '' (A ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))) :=
      (hA0_cpt.image_of_continuousOn (hΨ_cd.continuousOn.mono (hA0_Nfull.trans hFull_sub))).isClosed
    have hEq : S_hit = parabLens2D ∩ f ⁻¹' (Ψ '' (euc2ProdToEuc4 '' (A ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))) := by
      ext p; simp only [S_hit, mem_inter_iff, mem_preimage, mem_image, mem_prod, mem_singleton_iff]
      constructor
      · rintro ⟨hp, x, hxA, hfx⟩; exact ⟨hp, euc2ProdToEuc4 (x, 0), ⟨(x, 0), ⟨hxA, rfl⟩, rfl⟩, hfx.symm⟩
      · rintro ⟨hp, _, ⟨⟨x, v⟩, ⟨hxA, rfl⟩, rfl⟩, hfx⟩; exact ⟨hp, x, hxA, hfx.symm⟩
    rw [hEq]
    exact hf_cont.preimage_isClosed_of_isClosed isCompact_parabLens2D.isClosed hCore_cl
  have hShit_cpt : IsCompact S_hit := isCompact_parabLens2D.of_isClosed_subset hShit_cl (fun _ h => h.1)
  have hShit_iso : ∀ p ∈ S_hit, ∃ ρ > 0, Metric.ball p ρ ∩ S_hit ⊆ {p} := by
    intro p ⟨hpL, x, hxA, hfx⟩
    have hpInt : p ∈ parabLensInt2D := hShit_int ⟨hpL, x, hxA, hfx⟩
    have hxInt : x ∈ interior A := hHit_intA p hpL x hxA hfx
    obtain ⟨rU, hrU0, hrUsub⟩ := Metric.isOpen_iff.mp isOpen_parabLensInt2D p hpInt
    obtain ⟨ρ, r₀, _, _, hρ0, _, _, hr₀1, _, _, _, huniq⟩ :=
      r2b_transverse_hit_to_meridian_circle hUΨ_open
        (hFull_sub (hmem_Nfull x hxA 0 (by simp; linarith))) hΨ_cd
        (hΨ_bij _ (hFull_sub (hmem_Nfull x hxA 0 (by simp; linarith))))
        hUf_open (hLens_Uf hpL) hf_cd hfx (hHit_tr p hpL x hxA hfx)
        isOpen_interior hxInt (half_pos hrU0) zero_lt_one
        ((Metric.closedBall_subset_ball (half_lt_self hrU0)).trans
          (hrUsub.trans (parabLensInt2D_subset_parabLens2D.trans hLens_Uf)))
        (fun u hu v hv => hFull_sub (hmem_Nfull u (interior_subset hu) v (by linarith)))
    refine ⟨ρ, hρ0, fun q ⟨hqB, hqS⟩ => ?_⟩
    by_contra hqp
    rcases hqS with ⟨_, x', hx'A, hfqx'⟩
    obtain ⟨u, huInt, v, hv0, hv1, hfquv⟩ := huniq q (Metric.ball_subset_closedBall hqB) hqp
    have hEq_z : euc2ProdToEuc4 (x', 0) = euc2ProdToEuc4 (u, v) :=
      hFull_inj (hmem_Nfull x' hx'A 0 (by simp; linarith))
        (hmem_Nfull u (interior_subset huInt) v (by linarith))
        (hfqx'.symm.trans hfquv)
    have hv_zero : (0 : Euc 2) = v := by
      have := congrArg (fun z => (euc4ToEuc2Prod z).2) hEq_z
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
    rw [← hv_zero, norm_zero] at hv0; exact lt_irrefl 0 hv0
  have hShit_fin : S_hit.Finite := s32c_finite_of_compact_isolated hShit_cpt hShit_iso
  let e := hShit_fin.equivFin
  let N : ℕ := Nat.card S_hit
  let p_hit : Fin N → Euc 2 := fun a => (e.symm a).1
  have hp_hit_inj : Function.Injective p_hit := fun a b h => e.symm.injective (Subtype.ext h)
  have hp_hit_mem : ∀ a : Fin N, p_hit a ∈ S_hit := fun a => (e.symm a).2
  have hp_hit_int : ∀ a : Fin N, p_hit a ∈ parabLensInt2D := fun a => hShit_int (hp_hit_mem a)
  choose x_hit hx_hitA hx_hit_eq using fun a : Fin N => (hp_hit_mem a).2
  have hx_hit_int : ∀ a : Fin N, x_hit a ∈ interior A := fun a =>
    hHit_intA (p_hit a) (hp_hit_mem a).1 (x_hit a) (hx_hitA a) (hx_hit_eq a)
  have hp_hit_open : ∀ a : Fin N, p_hit a ∈ parabLensInt2D \ K_stay := fun a =>
    ⟨hp_hit_int a, hHit_miss_stay (p_hit a) (hp_hit_mem a).1 (x_hit a) (hx_hitA a) (hx_hit_eq a)⟩
  obtain ⟨r_max, hrmax0, hrmax_sub, hrmax_pw⟩ :=
    s32c_exists_disjoint_radii_in_open hp_hit_inj (isOpen_parabLensInt2D.sdiff hKstay_cl) hp_hit_open
  have hrmax_int : ∀ a : Fin N, Metric.closedBall (p_hit a) (r_max a) ⊆ parabLensInt2D :=
    fun a => (hrmax_sub a).trans (fun _ h => h.1)
  have hLocal : ∀ a : Fin N,
      ∃ (ρ r₀ : ℝ) (sgn : Bool) (H : C(unitInterval × BoundaryS1, M)),
        0 < ρ ∧ ρ < r_max a ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
        (∀ z : BoundaryS1, H (0, z) = f (p_hit a + ρ • z.1)) ∧
        (∀ z : BoundaryS1,
          H (1, z) = Ψ (euc2ProdToEuc4 (x_hit a, r₀ • (if sgn then z else r2bReflS1 z).1))) ∧
        (∀ (t : unitInterval) (z : BoundaryS1),
          ∃ u ∈ interior A, ∃ v : Euc 2, 0 < ‖v‖ ∧ ‖v‖ ≤ r₀ ∧ H (t, z) = Ψ (euc2ProdToEuc4 (u, v))) := fun a => by
    obtain ⟨ρ, r₀, sgn, H, hρ0, hρlt, hr₀0, hr₀1, hH0, hH1, hHimg, -⟩ :=
      r2b_transverse_hit_to_meridian_circle hUΨ_open
        (hFull_sub (hmem_Nfull (x_hit a) (hx_hitA a) 0 (by simp; linarith))) hΨ_cd
        (hΨ_bij _ (hFull_sub (hmem_Nfull (x_hit a) (hx_hitA a) 0 (by simp; linarith))))
        hUf_open (hLens_Uf (hp_hit_mem a).1) hf_cd (hx_hit_eq a)
        (hHit_tr (p_hit a) (hp_hit_mem a).1 (x_hit a) (hx_hitA a) (hx_hit_eq a))
        isOpen_interior (hx_hit_int a) (hrmax0 a) zero_lt_one
        ((hrmax_int a).trans (parabLensInt2D_subset_parabLens2D.trans hLens_Uf))
        (fun u hu v hv => hFull_sub (hmem_Nfull u (interior_subset hu) v (by linarith)))
    exact ⟨ρ, r₀, sgn, H, hρ0, hρlt, hr₀0, hr₀1, hH0, hH1, hHimg⟩
  choose ρ r₀ sgn H hρ0 hρlt hr₀0 hr₀1 hH0 hH1 hHimg using hLocal
  choose D_mer hDmer_bdry hDmer_avoid hDmer_shell using fun a : Fin N => hCap (x_hit a) (hx_hit_int a)
  let K_rem : Set (Euc 2) := parabLens2D \ ⋃ a : Fin N, Metric.ball (p_hit a) (ρ a)
  have hKrem_cpt : IsCompact K_rem :=
    isCompact_parabLens2D.of_isClosed_subset
      (isCompact_parabLens2D.isClosed.inter (isOpen_iUnion fun a => Metric.isOpen_ball).isClosed_compl)
      sdiff_subset
  let K_tot : Set M := (f '' K_rem) ∪ ⋃ a : Fin N, Set.range (H a)
  have hKtot_cl : IsClosed K_tot :=
    ((hKrem_cpt.image_of_continuousOn (hf_cont.mono sdiff_subset)).isClosed).union
      (isClosed_iUnion_of_finite fun a => (isCompact_range (H a).continuous).isClosed)
  have hA0_disj_Ktot : ∀ u ∈ A, Ψ (euc2ProdToEuc4 (u, 0)) ∉ K_tot := by
    intro u huA hmem
    rcases hmem with ⟨p, hpKrem, hfp⟩ | hmemH
    · have hpS : p ∈ S_hit := ⟨hpKrem.1, u, huA, hfp⟩
      let a : Fin N := e ⟨p, hpS⟩
      have hpa : p_hit a = p := congrArg Subtype.val (e.symm_apply_apply ⟨p, hpS⟩)
      exact hpKrem.2 (Set.mem_iUnion.mpr ⟨a, hpa ▸ Metric.mem_ball_self (hρ0 a)⟩)
    · rcases Set.mem_iUnion.mp hmemH with ⟨a, ⟨⟨t, z⟩, hEq⟩⟩
      obtain ⟨u', hu'Int, v, hv0, hv1, hHuv⟩ := hHimg a t z
      have hEq_z : euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (u', v) :=
        hFull_inj (hmem_Nfull u huA 0 (by simp; linarith))
          (hmem_Nfull u' (interior_subset hu'Int) v (by linarith [hr₀1 a]))
          (hEq.symm.trans hHuv)
      have hv_zero : (0 : Euc 2) = v := by
        have := congrArg (fun z => (euc4ToEuc2Prod z).2) hEq_z
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
      rw [← hv_zero, norm_zero] at hv0; exact lt_irrefl 0 hv0
  let r_cap : ℝ :=
    if h : (Finset.univ : Finset (Fin N)).Nonempty then
      min 1 ((Finset.univ.image r₀).min' (h.image r₀))
    else 1
  have hrcap0 : 0 < r_cap := by
    dsimp only [r_cap]; split_ifs with h
    · refine lt_min zero_lt_one ?_
      rw [Finset.lt_min'_iff]; rintro _ hmem
      rcases Finset.mem_image.mp hmem with ⟨a, _, rfl⟩; exact hr₀0 a
    · exact zero_lt_one
  have hrcap_le1 : r_cap ≤ 1 := by dsimp only [r_cap]; split_ifs; exact min_le_left _ _; exact le_rfl
  have hrcap_le_r0 : ∀ a : Fin N, r_cap ≤ r₀ a := fun a => by
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨a, Finset.mem_univ a⟩
    dsimp only [r_cap]; simp only [hne, ↓reduceDIte]
    exact (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem r₀ (Finset.mem_univ a)))
  obtain ⟨r_lo, hrlo0, hrlo_lt_cap, hrlo_disj⟩ :=
    s32c_exists_normal_clearance_radius hUΨ_open hΨ_cd.continuousOn hA_cpt hrcap0
      (fun u hu v hv => hFull_sub (hmem_Nfull u hu v (by linarith))) hKtot_cl hA0_disj_Ktot
  have hrlo1 : r_lo < 1 := lt_of_lt_of_le hrlo_lt_cap hrcap_le1
  obtain ⟨P, hP_out, hP_push, hP_box, hP_clear⟩ :=
    r2b_chart_radial_pushout_box hUΨ_open hΨ_cd hΨ_bij hA_cpt hA_ne hδu0 hrlo0 hrlo1 hε0 hFull_sub hFull_inj
  let B_box : Set Euc4 :=
    euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})
  have hB_sub_N : B_box ⊆ N_full := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, _, hv2⟩, rfl⟩; exact ⟨(u, v), ⟨hu, mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩
  have hP_img : ∀ x : M, P x = x ∨ P x ∈ Ψ '' N_full := fun x => by
    by_cases hx : x ∈ Ψ '' B_box
    · rcases hx with ⟨z, hzB, rfl⟩
      obtain ⟨t, _, htzB, hEq⟩ := hP_box z hzB
      exact Or.inr ⟨_, hB_sub_N htzB, hEq.symm⟩
    · exact Or.inl (hP_out x hx)
  have hPatch_ex : ∀ a : Fin N, ∃ D_patch : C(ClosedD2, M),
      (∀ z : BoundaryS1, D_patch (boundaryS1ToD2 z) = P (f (p_hit a + ρ a • z.1))) ∧
      Disjoint (Set.range D_patch) (K_avoid ∪ Ψ '' (euc2ProdToEuc4 '' (A ×ˢ ClosedD2))) ∧
      Set.range D_patch ⊆ U_shell ∧
      Set.range D_patch ⊆ Ψ '' N_full ∪ Set.range (D_mer a) := fun a => by
    let PH : C(unitInterval × BoundaryS1, M) := P.comp (H a)
    have hPH0 : ∀ z : BoundaryS1, PH (0, z) = (P ∘ f) (p_hit a + ρ a • z.1) := fun z => by
      change P (H a (0, z)) = P (f (p_hit a + ρ a • z.1)); rw [hH0 a z]
    have hPH1 : ∀ z : BoundaryS1, PH (1, z) =
        Ψ (euc2ProdToEuc4 (x_hit a, (1 + ε) • (if sgn a then z else r2bReflS1 z).1)) := fun z => by
      change P (H a (1, z)) = _
      rw [hH1 a z]
      let w : BoundaryS1 := if sgn a then z else r2bReflS1 z
      have hwn : ‖w.1‖ = 1 := norm_eq_one_of_boundaryS1 w
      have hnv : ‖r₀ a • w.1‖ = r₀ a := by
        rw [norm_smul, Real.norm_of_nonneg (hr₀0 a).le, hwn, mul_one]
      have hrlo_le : r_lo ≤ ‖r₀ a • w.1‖ := by
        rw [hnv]; exact (hrlo_lt_cap.le).trans (hrcap_le_r0 a)
      have hle1e : ‖r₀ a • w.1‖ ≤ 1 + ε := by rw [hnv]; linarith [hr₀1 a]
      rw [hP_push (x_hit a) (hx_hitA a) (r₀ a • w.1) hrlo_le hle1e, hnv, smul_smul,
        div_mul_cancel₀ _ (hr₀0 a).ne']
    obtain ⟨D_patch, hDp_bdry, hDp_sub⟩ :=
      r2b_transverse_hit_meridian_cap_glue (f := P ∘ f) PH hPH0 hPH1 (D_mer a) (hDmer_bdry a)
    have hPH_range : ∀ (t : unitInterval) (z : BoundaryS1),
        ∃ u ∈ A, ∃ v' : Euc 2, ‖v'‖ = 1 + ε ∧ PH (t, z) = Ψ (euc2ProdToEuc4 (u, v')) := fun t z => by
      obtain ⟨u, huInt, v, hv0, hv1, hHuv⟩ := hHimg a t z
      have huA : u ∈ A := interior_subset huInt
      have hv_ge : r_lo ≤ ‖v‖ := by
        by_contra hlt; push Not at hlt
        exact hrlo_disj u huA v hlt (Or.inr (Set.mem_iUnion.mpr ⟨a, ⟨(t, z), hHuv⟩⟩))
      have hv_le : ‖v‖ ≤ 1 + ε := hv1.trans ((hr₀1 a).trans (by linarith))
      refine ⟨u, huA, ((1 + ε) / ‖v‖) • v, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hv0.le), div_mul_cancel₀ _ hv0.ne']
      · change P (H a (t, z)) = _; rw [hHuv, hP_push u huA v hv_ge hv_le]
    have hPH_sub_Nfull : Set.range PH ⊆ Ψ '' N_full := by
      rintro _ ⟨⟨t, z⟩, rfl⟩
      obtain ⟨u, huA, v', hv', hEq⟩ := hPH_range t z
      exact ⟨euc2ProdToEuc4 (u, v'), hmem_Nfull u huA v' (by linarith), hEq.symm⟩
    have hPH_disj_A : Disjoint (Set.range PH) (Ψ '' (euc2ProdToEuc4 '' (A ×ˢ ClosedD2))) := by
      rw [Set.disjoint_left]
      rintro _ ⟨⟨t, z⟩, rfl⟩ ⟨_, ⟨⟨u₂, v₂⟩, ⟨hu₂, hv₂⟩, rfl⟩, hEq⟩
      obtain ⟨u₁, hu₁, v₁, hv₁, hPH_eq⟩ := hPH_range t z
      have hv₂_le : ‖v₂‖ ≤ 1 := mem_closedBall_zero_iff.mp hv₂
      have hz_eq : euc2ProdToEuc4 (u₁, v₁) = euc2ProdToEuc4 (u₂, v₂) :=
        hFull_inj (hmem_Nfull u₁ hu₁ v₁ (by linarith)) (hmem_Nfull u₂ hu₂ v₂ (by linarith))
          (hPH_eq.symm.trans hEq.symm)
      have hv_eq : v₁ = v₂ := by
        have := congrArg (fun z => (euc4ToEuc2Prod z).2) hz_eq
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
      rw [hv_eq] at hv₁; linarith
    refine ⟨D_patch, hDp_bdry, ?_, ?_, ?_⟩
    · exact (Disjoint.union_left (hDmer_avoid a)
        (Disjoint.union_right (hNfull_avoid.mono_left hPH_sub_Nfull) hPH_disj_A)).mono_left hDp_sub
    · exact hDp_sub.trans (Set.union_subset (hDmer_shell a) (hPH_sub_Nfull.trans hNfull_shell))
    · exact hDp_sub.trans (Set.union_subset Set.subset_union_right (hPH_sub_Nfull.trans Set.subset_union_left))
  choose D_patch hDp_bdry hDp_avoid hDp_shell hDp_img using hPatch_ex
  obtain ⟨f', hf'_cont, hf'_out, hf'_bdry, hf'_sub⟩ :=
    s32c_parabLens_cut_and_cap_many (P.continuous.comp_continuousOn hf_cont)
      hρ0
      (fun a => (Metric.closedBall_subset_closedBall (hρlt a).le).trans (hrmax_int a))
      (fun a b hab => (hrmax_pw hab).mono
        (Metric.closedBall_subset_closedBall (hρlt a).le)
        (Metric.closedBall_subset_closedBall (hρlt b).le))
      D_patch hDp_bdry
  refine ⟨f', hf'_cont, ?_, ?_, ?_, ?_, N, D_mer, fun a => ⟨hDmer_avoid a, hDmer_shell a⟩, ?_⟩
  · intro p hpB
    rw [hf'_bdry p hpB]
    exact hP_out (f p) fun hmem =>
      Set.disjoint_left.mp hf_bdry_miss ⟨p, hpB, rfl⟩ (Set.image_mono hB_sub_N hmem)
  · rw [Set.disjoint_left]
    rintro y hyf' hK
    rcases hf'_sub hyf' with ⟨p, hpKrem, rfl⟩ | hmemD
    · rcases hK with hKa | hKA
      · rcases hP_img (f p) with hsame | hNf
        · dsimp only [Function.comp_apply] at hKa; rw [hsame] at hKa
          exact Set.disjoint_left.mp hf_avoid ⟨p, hpKrem.1, rfl⟩ hKa
        · exact Set.disjoint_left.mp hNfull_avoid hNf hKa
      · have hmiss : f p ∉ Ψ '' (euc2ProdToEuc4 '' (A ×ˢ {v : Euc 2 | ‖v‖ < r_lo})) := by
          rintro ⟨_, ⟨⟨u, v⟩, ⟨huA, hvlt⟩, rfl⟩, hEq⟩
          exact hrlo_disj u huA v hvlt (Or.inl ⟨p, hpKrem, hEq.symm⟩)
        exact hP_clear (f p) hmiss hKA
    · rcases Set.mem_iUnion.mp hmemD with ⟨a, ha⟩
      exact Set.disjoint_left.mp (hDp_avoid a) ha hK
  · intro y hyf'
    rcases hf'_sub hyf' with ⟨p, hpKrem, rfl⟩ | hmemD
    · rcases hP_img (f p) with hsame | hNf
      · dsimp only [Function.comp_apply]; rw [hsame]; exact hf_shell ⟨p, hpKrem.1, rfl⟩
      · exact hNfull_shell hNf
    · rcases Set.mem_iUnion.mp hmemD with ⟨a, ha⟩
      exact hDp_shell a ha
  · intro p hpL hpStay
    have hp_not_ball : ∀ a : Fin N, p ∉ Metric.ball (p_hit a) (ρ a) := fun a hba =>
      (hrmax_sub a (Metric.ball_subset_closedBall (Metric.ball_subset_ball (hρlt a).le hba))).2 hpStay
    rw [hf'_out p hpL hp_not_ball]
    exact hP_img (f p)
  · intro y hyf'
    rcases hf'_sub hyf' with ⟨p, hpKrem, rfl⟩ | hmemD
    · rcases hP_img (f p) with hsame | hNf
      · exact Or.inl (Or.inl ⟨p, hpKrem.1, hsame.symm⟩)
      · exact Or.inl (Or.inr hNf)
    · rcases Set.mem_iUnion.mp hmemD with ⟨a, ha⟩
      rcases hDp_img a ha with hNf | hDm
      · exact Or.inl (Or.inr hNf)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨a, hDm⟩)

set_option maxHeartbeats 1200000 in
omit [SecondCountableTopology M] in
/-- **`K_stay`-Preserving Trimmed-Torus Transverse Push-Down (`s32c_trimmed_torus_pushdown_keep_closed`)**:
Exact `K_stay`-preserving upgrade of `S32C_06A0.s32c_trimmed_torus_transverse_pushdown_cap`:
additionally returns `(r_lo, P)` with `f' p = P (f p)` and `‖v‖ ≥ r_lo` on `parabLens2D ∩ K_stay`,
together with `hP_out, hP_push, hP_box`! -/
theorem s32c_trimmed_torus_pushdown_keep_closed
    {G : Euc4 → M} {UG : Set Euc4}
    (hUG_open : IsOpen UG)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    {η_Q ε : ℝ} (hηQ0 : 0 < η_Q) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hFull_sub : (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ UG)
    (hFull_inj : Set.InjOn G ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))))
    {f : Euc 2 → M} {U_f : Set (Euc 2)}
    (hUf_open : IsOpen U_f) (hLens_Uf : parabLens2D ⊆ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_f)
    {K_avoid U_shell : Set M}
    (hf_avoid : Disjoint (f '' parabLens2D) K_avoid)
    (hf_shell : f '' parabLens2D ⊆ U_shell)
    (hNtrim_avoid : Disjoint (G '' ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
          Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))) K_avoid)
    (hNtrim_shell : G '' ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
          Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆ U_shell)
    (hf_bdry_miss : Disjoint (f '' parabLensBdry2D)
      (G '' ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
          Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))))
    (hNoSeam : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : ClosedD2,
      (θ, φ) ∈ torusPunctured2D →
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 < 1 / 16 + η_Q →
      f p ≠ G (torusThickMap θ.1 φ.1 v.1))
    (hHit_strictQ : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1,
      (θ, φ) ∈ torusPunctured2D → f p = G (torusThickMap θ.1 φ.1 0) →
      1 / 16 + η_Q < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2)
    (hHit_tr : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1,
      (θ, φ) ∈ torusPunctured2D → f p = G (torusThickMap θ.1 φ.1 0) →
      IsManifoldTransverseAt 4
        (fun u : Euc 2 => G (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, 0)))) f 0 p)
    {K_stay : Set (Euc 2)} (hKstay_cl : IsClosed K_stay)
    (hHit_miss_stay : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1,
      (θ, φ) ∈ torusPunctured2D → f p = G (torusThickMap θ.1 φ.1 0) → p ∉ K_stay)
    (hCap : ∀ θ φ : BoundaryS1,
      1 / 16 + η_Q < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      ∃ D_mer : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_mer (boundaryS1ToD2 z) = G (torusThickMap θ.1 φ.1 ((1 + ε) • z.1))) ∧
        Disjoint (Set.range D_mer) (K_avoid ∪ G '' modelPuncturedTorus4D) ∧
        Set.range D_mer ⊆ U_shell) :
    let N_trim : Set Euc4 :=
      (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
          Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
    ∃ (f' : Euc 2 → M) (r_lo : ℝ) (P : C(M, M)),
      0 < r_lo ∧ r_lo < 1 ∧
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = f p) ∧
      Disjoint (f' '' parabLens2D) (K_avoid ∪ G '' modelPuncturedTorus4D) ∧
      f' '' parabLens2D ⊆ U_shell ∧
      (∀ x ∉ G '' ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
          ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
            {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})), P x = x) ∧
      (∀ θ φ : BoundaryS1, 1 / 16 + η_Q ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
        ∀ v : Euc 2, r_lo ≤ ‖v‖ → ‖v‖ ≤ 1 + ε →
        P (G (torusThickMap θ.1 φ.1 v)) = G (torusThickMap θ.1 φ.1 (((1 + ε) / ‖v‖) • v))) ∧
      (∀ z ∈ ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
          ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
            {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})),
        z ∈ r2bTorusUnpackDom ∧ ∃ t : ℝ, 1 ≤ t ∧
          torusThickMap (r2bTorusUnpackTheta z) (r2bTorusUnpackPhi z) (t • r2bTorusUnpackV z) ∈
            ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
              ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
                {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})) ∧
          P (G z) = G (torusThickMap (r2bTorusUnpackTheta z) (r2bTorusUnpackPhi z) (t • r2bTorusUnpackV z))) ∧
      (∀ p ∈ parabLens2D, p ∈ K_stay →
        f' p = P (f p) ∧ (f' p = f p ∨ f' p ∈ G '' N_trim) ∧
        ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D → ∀ v : Euc 2, ‖v‖ < r_lo →
          f p ≠ G (torusThickMap θ.1 φ.1 v)) ∧
      ∃ (N : ℕ) (D_cap : Fin N → C(ClosedD2, M)),
        (∀ a : Fin N, Disjoint (Set.range (D_cap a)) (K_avoid ∪ G '' modelPuncturedTorus4D) ∧
          Set.range (D_cap a) ⊆ U_shell) ∧
        f' '' parabLens2D ⊆ f '' parabLens2D ∪ G '' N_trim ∪ ⋃ a : Fin N, Set.range (D_cap a) := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_cont : Continuous mkT :=
    s32c_torusThickMap_continuous.comp
      ((((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  let N_full : Set Euc4 := mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  let N_trim : Set Euc4 :=
    mkT '' ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
      Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  have hmem_Nfull : ∀ (θ φ : BoundaryS1), (θ, φ) ∈ torusPunctured2D → ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε →
      torusThickMap θ.1 φ.1 v ∈ N_full := fun θ φ hq v hv =>
    ⟨((θ, φ), v), ⟨hq, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩
  have hmem_Ntrim : ∀ (θ φ : BoundaryS1),
      1 / 16 + η_Q / 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε → torusThickMap θ.1 φ.1 v ∈ N_trim := fun θ φ hq v hv =>
    ⟨((θ, φ), v), ⟨hq, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩
  have hT_unpack_norm : ∀ (θ φ : BoundaryS1) (v : Euc 2), ‖v‖ ≤ 1 + 2 * ε →
      r2bTorusUnpackV (torusThickMap θ.1 φ.1 v) = v := fun θ φ v hv => by
    have h0 : |v 0| ≤ 1 + 2 * ε := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v (0 : Fin 2)).trans hv
    have h1 : |v 1| ≤ 1 + 2 * ε := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v (1 : Fin 2)).trans hv
    exact (r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
      (by linarith [(abs_le.mp h0).1]) (by linarith [(abs_le.mp h1).1])).2.1
  have hLocChart : ∀ (θ φ : BoundaryS1),
      1 / 16 + η_Q < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      let V_ang : Set (Euc 2) := {u : Euc 2 | 1 / 16 + η_Q <
        ‖(s32cRotS1 (u 0) θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(s32cRotS1 (u 1) φ : Euc 2) - torusBaseE0‖ ^ 2}
      let U_loc : Set Euc4 := (r2bTorusLocalMap θ φ) ⁻¹' UG
      IsOpen V_ang ∧ (0 : Euc 2) ∈ V_ang ∧ IsOpen U_loc ∧ euc2ProdToEuc4 ((0 : Euc 2), 0) ∈ U_loc ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (G ∘ r2bTorusLocalMap θ φ) U_loc ∧
      Function.Bijective (fderiv ℝ (chartAt Euc4 (G (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (0, 0)))) ∘
        (G ∘ r2bTorusLocalMap θ φ)) (euc2ProdToEuc4 (0, 0))) ∧
      (∀ u ∈ V_ang, ∀ v : Euc 2, ‖v‖ ≤ 1 →
        (s32cRotS1 (u 0) θ, s32cRotS1 (u 1) φ) ∈ torusPunctured2D ∧
        r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, v)) = torusThickMap (s32cRotS1 (u 0) θ).1 (s32cRotS1 (u 1) φ).1 v ∧
        euc2ProdToEuc4 (u, v) ∈ U_loc) := by
    intro θ φ hQ
    let V_ang : Set (Euc 2) := {u : Euc 2 | 1 / 16 + η_Q <
      ‖(s32cRotS1 (u 0) θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(s32cRotS1 (u 1) φ : Euc 2) - torusBaseE0‖ ^ 2}
    let U_loc : Set Euc4 := (r2bTorusLocalMap θ φ) ⁻¹' UG
    have hV_open : IsOpen V_ang :=
      isOpen_lt continuous_const
        (((((continuous_subtype_val.comp ((s32cRotS1_continuous θ).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)).sub continuous_const).norm).pow 2).add
          ((((continuous_subtype_val.comp ((s32cRotS1_continuous φ).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).sub continuous_const).norm).pow 2))
    have h0_V : (0 : Euc 2) ∈ V_ang := by simpa [V_ang, s32cRotS1, rotAngle2D_zero] using hQ
    have hUloc_open : IsOpen U_loc := hUG_open.preimage (contDiff_r2bTorusLocalMap θ φ).continuous
    have h0_UG : r2bTorusLocalMap θ φ (euc2ProdToEuc4 (0, 0)) ∈ UG := by
      rw [r2bTorusLocalMap_zero_left]
      exact hFull_sub (hmem_Nfull θ φ (by show (1 / 16 : ℝ) ≤ _; linarith) 0 (by simp; linarith))
    have hcd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (G ∘ r2bTorusLocalMap θ φ) U_loc :=
      hG_cd.comp (contDiff_r2bTorusLocalMap θ φ).contMDiff.contMDiffOn (fun _ hz => hz)
    have hbij : Function.Bijective (fderiv ℝ (chartAt Euc4 (G (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (0, 0)))) ∘
        (G ∘ r2bTorusLocalMap θ φ)) (euc2ProdToEuc4 (0, 0))) := by
      have hz0_eq : euc2ProdToEuc4 ((0 : Euc 2), 0) = (0 : Euc4) := by ext i; fin_cases i <;> rfl
      rw [hz0_eq]
      set e := chartAt Euc4 (G (r2bTorusLocalMap θ φ 0))
      have heG_diff : DifferentiableAt ℝ (e ∘ G) (r2bTorusLocalMap θ φ 0) := by
        have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
          contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
        exact (contMDiffAt_iff_contDiffAt.mp
          ((he_on.contMDiffAt (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            (hG_cd.contMDiffAt (hUG_open.mem_nhds (hz0_eq ▸ h0_UG))))).differentiableAt (by simp)
      have hloc_diff : DifferentiableAt ℝ (r2bTorusLocalMap θ φ) 0 :=
        (contDiff_r2bTorusLocalMap θ φ).contDiffAt.differentiableAt (by simp)
      have hcomp : fderiv ℝ (e ∘ (G ∘ r2bTorusLocalMap θ φ)) 0 =
          (fderiv ℝ (e ∘ G) (r2bTorusLocalMap θ φ 0)).comp (fderiv ℝ (r2bTorusLocalMap θ φ) 0) :=
        fderiv_comp (0 : Euc4) heG_diff hloc_diff
      rw [hcomp]
      exact (hG_bij _ (hz0_eq ▸ h0_UG)).comp (r2bTorusLocalMap_bij_fderiv_zero θ φ)
    refine ⟨hV_open, h0_V, hUloc_open, h0_UG, hcd, hbij, fun u hu v hv => ?_⟩
    have hq : (s32cRotS1 (u 0) θ, s32cRotS1 (u 1) φ) ∈ torusPunctured2D := by
      show (1 / 16 : ℝ) ≤ _; linarith [show 1 / 16 + η_Q < _ from hu]
    have hEq : r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, v)) =
        torusThickMap (s32cRotS1 (u 0) θ).1 (s32cRotS1 (u 1) φ).1 v := by
      unfold r2bTorusLocalMap
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    exact ⟨hq, hEq, by change r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, v)) ∈ UG; rw [hEq]
                       exact hFull_sub (hmem_Nfull _ _ hq v (by linarith))⟩
  have hf_cont : ContinuousOn f parabLens2D := hf_cd.continuousOn.mono hLens_Uf
  let S_hit : Set (Euc 2) :=
    {p ∈ parabLens2D | ∃ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D ∧ f p = G (torusThickMap θ.1 φ.1 0)}
  have hShit_int : S_hit ⊆ parabLensInt2D := by
    intro p ⟨hpL, θ, φ, hq, hfp⟩
    by_cases hbd : p ∈ parabLensBdry2D
    · exfalso
      have hQ := hHit_strictQ p hpL θ φ hq hfp
      exact Set.disjoint_left.mp hf_bdry_miss ⟨p, hbd, rfl⟩
        ⟨torusThickMap θ.1 φ.1 0, hmem_Ntrim θ φ (by linarith) 0 (by simp; linarith), hfp.symm⟩
    · refine ⟨lt_of_le_of_ne hpL.1 ?_, lt_of_le_of_ne hpL.2.1 ?_, lt_of_le_of_ne hpL.2.2 ?_⟩
      · intro habs
        have hsq : p 0 ^ 2 = 1 := by have := congrArg (· ^ 2) habs; simpa [sq_abs] using this
        exact hbd ⟨hpL.1, Or.inl (by linarith [hpL.2.1, hpL.2.2])⟩
      · intro hlow; exact hbd ⟨hpL.1, Or.inl hlow.symm⟩
      · intro hhi; exact hbd ⟨hpL.1, Or.inr hhi⟩
  have hShit_cl : IsClosed S_hit := by
    have hQ_cpt : IsCompact torusPunctured2D :=
      (isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))).isCompact
    have hT0_cpt : IsCompact (mkT '' (torusPunctured2D ×ˢ ({(0 : Euc 2)} : Set (Euc 2)))) :=
      (hQ_cpt.prod isCompact_singleton).image hmkT_cont
    have hT0_sub : mkT '' (torusPunctured2D ×ˢ ({(0 : Euc 2)} : Set (Euc 2))) ⊆ N_full := by
      rintro _ ⟨⟨q, v⟩, ⟨hq, rfl⟩, rfl⟩; exact hmem_Nfull q.1 q.2 hq 0 (by simp; linarith)
    have hCore_cl : IsClosed (G '' (mkT '' (torusPunctured2D ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))) :=
      (hT0_cpt.image_of_continuousOn (hG_cd.continuousOn.mono (hT0_sub.trans hFull_sub))).isClosed
    have hEq : S_hit = parabLens2D ∩ f ⁻¹' (G '' (mkT '' (torusPunctured2D ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))) := by
      ext p; simp only [S_hit, mem_inter_iff, mem_preimage, mem_image, mem_prod, mem_singleton_iff]
      constructor
      · rintro ⟨hp, θ, φ, hq, hfp⟩; exact ⟨hp, torusThickMap θ.1 φ.1 0, ⟨((θ, φ), 0), ⟨hq, rfl⟩, rfl⟩, hfp.symm⟩
      · rintro ⟨hp, _, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, rfl⟩, rfl⟩, hfp⟩; exact ⟨hp, θ, φ, hq, hfp.symm⟩
    rw [hEq]
    exact hf_cont.preimage_isClosed_of_isClosed isCompact_parabLens2D.isClosed hCore_cl
  have hShit_cpt : IsCompact S_hit := isCompact_parabLens2D.of_isClosed_subset hShit_cl (fun _ h => h.1)
  have hShit_iso : ∀ p ∈ S_hit, ∃ ρ > 0, Metric.ball p ρ ∩ S_hit ⊆ {p} := by
    intro p ⟨hpL, θ, φ, hq, hfp⟩
    have hpInt : p ∈ parabLensInt2D := hShit_int ⟨hpL, θ, φ, hq, hfp⟩
    have hQ := hHit_strictQ p hpL θ φ hq hfp
    obtain ⟨hV_open, h0_V, hUloc_open, h0_loc, hloc_cd, hloc_bij, hloc_mem⟩ := hLocChart θ φ hQ
    obtain ⟨rU, hrU0, hrUsub⟩ := Metric.isOpen_iff.mp isOpen_parabLensInt2D p hpInt
    have hfp_loc : f p = (G ∘ r2bTorusLocalMap θ φ) (euc2ProdToEuc4 (0, 0)) := by
      change f p = G (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (0, 0)))
      rw [r2bTorusLocalMap_zero_left]; exact hfp
    obtain ⟨ρ, r₀, _, _, hρ0, _, _, hr₀1, _, _, _, huniq⟩ :=
      r2b_transverse_hit_to_meridian_circle hUloc_open h0_loc hloc_cd hloc_bij
        hUf_open (hLens_Uf hpL) hf_cd hfp_loc (hHit_tr p hpL θ φ hq hfp)
        hV_open h0_V (half_pos hrU0) zero_lt_one
        ((Metric.closedBall_subset_ball (half_lt_self hrU0)).trans
          (hrUsub.trans (parabLensInt2D_subset_parabLens2D.trans hLens_Uf)))
        (fun u hu v hv => (hloc_mem u hu v hv).2.2)
    refine ⟨ρ, hρ0, fun q ⟨hqB, hqS⟩ => ?_⟩
    by_contra hqp
    rcases hqS with ⟨_, θ', φ', hq', hfq⟩
    obtain ⟨u, huV, v, hv0, hv1, hfquv⟩ := huniq q (Metric.ball_subset_closedBall hqB) hqp
    obtain ⟨huq, hloc_eq, _⟩ := hloc_mem u huV v (hv1.trans hr₀1)
    have hfq_t : f q = G (torusThickMap (s32cRotS1 (u 0) θ).1 (s32cRotS1 (u 1) φ).1 v) := by
      simpa [Function.comp_apply, hloc_eq] using hfquv
    have hz_eq : torusThickMap θ'.1 φ'.1 0 = torusThickMap (s32cRotS1 (u 0) θ).1 (s32cRotS1 (u 1) φ).1 v :=
      hFull_inj (hmem_Nfull θ' φ' hq' 0 (by simp; linarith))
        (hmem_Nfull _ _ huq v (by linarith [hr₀1]))
        (hfq.symm.trans hfq_t)
    have hv_zero : (0 : Euc 2) = v := by
      have h1 := congrArg r2bTorusUnpackV hz_eq
      rw [hT_unpack_norm θ' φ' 0 (by simp; linarith), hT_unpack_norm _ _ v (by linarith [hr₀1])] at h1
      exact h1
    rw [← hv_zero, norm_zero] at hv0; exact lt_irrefl 0 hv0
  have hShit_fin : S_hit.Finite := s32c_finite_of_compact_isolated hShit_cpt hShit_iso
  let e := hShit_fin.equivFin
  let N : ℕ := Nat.card S_hit
  let p_hit : Fin N → Euc 2 := fun a => (e.symm a).1
  have hp_hit_inj : Function.Injective p_hit := fun a b h => e.symm.injective (Subtype.ext h)
  have hp_hit_mem : ∀ a : Fin N, p_hit a ∈ S_hit := fun a => (e.symm a).2
  have hp_hit_int : ∀ a : Fin N, p_hit a ∈ parabLensInt2D := fun a => hShit_int (hp_hit_mem a)
  choose θ_hit φ_hit hq_hit hfp_hit using fun a : Fin N => (hp_hit_mem a).2
  have hQ_hit : ∀ a : Fin N,
      1 / 16 + η_Q < ‖(θ_hit a).1 - torusBaseE0‖ ^ 2 + ‖(φ_hit a).1 - torusBaseE0‖ ^ 2 := fun a =>
    hHit_strictQ (p_hit a) (hp_hit_mem a).1 (θ_hit a) (φ_hit a) (hq_hit a) (hfp_hit a)
  have hp_hit_open : ∀ a : Fin N, p_hit a ∈ parabLensInt2D \ K_stay := fun a =>
    ⟨hp_hit_int a, hHit_miss_stay (p_hit a) (hp_hit_mem a).1 (θ_hit a) (φ_hit a) (hq_hit a) (hfp_hit a)⟩
  obtain ⟨r_max, hrmax0, hrmax_sub, hrmax_pw⟩ :=
    s32c_exists_disjoint_radii_in_open hp_hit_inj (isOpen_parabLensInt2D.sdiff hKstay_cl) hp_hit_open
  have hrmax_int : ∀ a : Fin N, Metric.closedBall (p_hit a) (r_max a) ⊆ parabLensInt2D :=
    fun a => (hrmax_sub a).trans (fun _ h => h.1)
  have hLocal : ∀ a : Fin N,
      ∃ (ρ r₀ : ℝ) (sgn : Bool) (H : C(unitInterval × BoundaryS1, M)),
        0 < ρ ∧ ρ < r_max a ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
        (∀ z : BoundaryS1, H (0, z) = f (p_hit a + ρ • z.1)) ∧
        (∀ z : BoundaryS1,
          H (1, z) = G (torusThickMap (θ_hit a).1 (φ_hit a).1
            (r₀ • (if sgn then z else r2bReflS1 z).1))) ∧
        (∀ (t : unitInterval) (z : BoundaryS1),
          ∃ θ φ : BoundaryS1,
            1 / 16 + η_Q ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ∧
            ∃ v : Euc 2, 0 < ‖v‖ ∧ ‖v‖ ≤ r₀ ∧ H (t, z) = G (torusThickMap θ.1 φ.1 v)) := fun a => by
    obtain ⟨hV_open, h0_V, hUloc_open, h0_loc, hloc_cd, hloc_bij, hloc_mem⟩ :=
      hLocChart (θ_hit a) (φ_hit a) (hQ_hit a)
    have hfp_loc : f (p_hit a) = (G ∘ r2bTorusLocalMap (θ_hit a) (φ_hit a)) (euc2ProdToEuc4 (0, 0)) := by
      change f (p_hit a) = G (r2bTorusLocalMap (θ_hit a) (φ_hit a) (euc2ProdToEuc4 (0, 0)))
      rw [r2bTorusLocalMap_zero_left]; exact hfp_hit a
    obtain ⟨ρ, r₀, sgn, H, hρ0, hρlt, hr₀0, hr₀1, hH0, hH1, hHimg, -⟩ :=
      r2b_transverse_hit_to_meridian_circle hUloc_open h0_loc hloc_cd hloc_bij
        hUf_open (hLens_Uf (hp_hit_mem a).1) hf_cd hfp_loc
        (hHit_tr (p_hit a) (hp_hit_mem a).1 (θ_hit a) (φ_hit a) (hq_hit a) (hfp_hit a))
        hV_open h0_V (hrmax0 a) zero_lt_one
        ((hrmax_int a).trans (parabLensInt2D_subset_parabLens2D.trans hLens_Uf))
        (fun u hu v hv => (hloc_mem u hu v hv).2.2)
    refine ⟨ρ, r₀, sgn, H, hρ0, hρlt, hr₀0, hr₀1, hH0, fun z => ?_, fun t z => ?_⟩
    · rw [hH1 z]; change G (r2bTorusLocalMap (θ_hit a) (φ_hit a) (euc2ProdToEuc4 (0, _))) = _
      rw [r2bTorusLocalMap_zero_left]
    · obtain ⟨u, huV, v, hv0, hv1, hHuv⟩ := hHimg t z
      obtain ⟨_, hloc_eq, _⟩ := hloc_mem u huV v (hv1.trans hr₀1)
      refine ⟨s32cRotS1 (u 0) (θ_hit a), s32cRotS1 (u 1) (φ_hit a), (show 1 / 16 + η_Q < _ from huV).le,
        v, hv0, hv1, ?_⟩
      simpa [Function.comp_apply, hloc_eq] using hHuv
  choose ρ r₀ sgn H hρ0 hρlt hr₀0 hr₀1 hH0 hH1 hHimg using hLocal
  choose D_mer hDmer_bdry hDmer_avoid hDmer_shell using fun a : Fin N => hCap (θ_hit a) (φ_hit a) (hQ_hit a)
  let K_rem : Set (Euc 2) := parabLens2D \ ⋃ a : Fin N, Metric.ball (p_hit a) (ρ a)
  have hKrem_cpt : IsCompact K_rem :=
    isCompact_parabLens2D.of_isClosed_subset
      (isCompact_parabLens2D.isClosed.inter (isOpen_iUnion fun a => Metric.isOpen_ball).isClosed_compl)
      sdiff_subset
  let K_tot : Set M := (f '' K_rem) ∪ ⋃ a : Fin N, Set.range (H a)
  have hKtot_cl : IsClosed K_tot :=
    ((hKrem_cpt.image_of_continuousOn (hf_cont.mono sdiff_subset)).isClosed).union
      (isClosed_iUnion_of_finite fun a => (isCompact_range (H a).continuous).isClosed)
  have hT0_disj_Ktot : ∀ q ∈ torusPunctured2D, G (torusThickMap q.1.1 q.2.1 0) ∉ K_tot := by
    intro q hq hmem
    rcases hmem with ⟨p, hpKrem, hfp⟩ | hmemH
    · have hpS : p ∈ S_hit := ⟨hpKrem.1, q.1, q.2, hq, hfp⟩
      let a : Fin N := e ⟨p, hpS⟩
      have hpa : p_hit a = p := congrArg Subtype.val (e.symm_apply_apply ⟨p, hpS⟩)
      exact hpKrem.2 (Set.mem_iUnion.mpr ⟨a, hpa ▸ Metric.mem_ball_self (hρ0 a)⟩)
    · rcases Set.mem_iUnion.mp hmemH with ⟨a, ⟨⟨t, z⟩, hEq⟩⟩
      obtain ⟨θ', φ', hQ', v, hv0, hv1, hHuv⟩ := hHimg a t z
      have hq' : (θ', φ') ∈ torusPunctured2D := by show (1 / 16 : ℝ) ≤ _; linarith
      have hz_eq : torusThickMap q.1.1 q.2.1 0 = torusThickMap θ'.1 φ'.1 v :=
        hFull_inj (hmem_Nfull q.1 q.2 hq 0 (by simp; linarith))
          (hmem_Nfull θ' φ' hq' v (by linarith [hr₀1 a]))
          (hEq.symm.trans hHuv)
      have hv_zero : (0 : Euc 2) = v := by
        have h1 := congrArg r2bTorusUnpackV hz_eq
        rw [hT_unpack_norm q.1 q.2 0 (by simp; linarith), hT_unpack_norm θ' φ' v (by linarith [hr₀1 a])] at h1
        exact h1
      rw [← hv_zero, norm_zero] at hv0; exact lt_irrefl 0 hv0
  let r_cap : ℝ :=
    if h : (Finset.univ : Finset (Fin N)).Nonempty then
      min 1 ((Finset.univ.image r₀).min' (h.image r₀))
    else 1
  have hrcap0 : 0 < r_cap := by
    dsimp only [r_cap]; split_ifs with h
    · refine lt_min zero_lt_one ?_
      rw [Finset.lt_min'_iff]; rintro _ hmem
      rcases Finset.mem_image.mp hmem with ⟨a, _, rfl⟩; exact hr₀0 a
    · exact zero_lt_one
  have hrcap_le1 : r_cap ≤ 1 := by dsimp only [r_cap]; split_ifs; exact min_le_left _ _; exact le_rfl
  have hrcap_le_r0 : ∀ a : Fin N, r_cap ≤ r₀ a := fun a => by
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨a, Finset.mem_univ a⟩
    dsimp only [r_cap]; simp only [hne, ↓reduceDIte]
    exact (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem r₀ (Finset.mem_univ a)))
  obtain ⟨r_lo, hrlo0, hrlo_lt_cap, hrlo_disj⟩ :=
    s32c_exists_torus_normal_clearance_radius hUG_open hG_cd.continuousOn hrcap0
      (fun q hq v hv => hFull_sub (hmem_Nfull q.1 q.2 hq v (by linarith))) hKtot_cl hT0_disj_Ktot
  have hrlo1 : r_lo < 1 := lt_of_lt_of_le hrlo_lt_cap hrcap_le1
  obtain ⟨P, hP_out, hP_push, hP_box, hP_clear⟩ :=
    r2b_torus_radial_pushout_box hUG_open hG_cd hG_bij hηQ0 hrlo0 hrlo1 hε0 hε1 hFull_sub hFull_inj
  let B_tor : Set Euc4 :=
    mkT '' ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
      {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})
  have hB_sub_Ntrim : B_tor ⊆ N_trim := by
    rintro _ ⟨⟨q, v⟩, ⟨hq, _, hv2⟩, rfl⟩; exact hmem_Ntrim q.1 q.2 hq v hv2
  have hP_img : ∀ x : M, P x = x ∨ P x ∈ G '' N_trim := fun x => by
    by_cases hx : x ∈ G '' B_tor
    · rcases hx with ⟨z, hzB, rfl⟩
      obtain ⟨_, t, _, htzB, hEq⟩ := hP_box z hzB
      exact Or.inr ⟨_, hB_sub_Ntrim htzB, hEq.symm⟩
    · exact Or.inl (hP_out x hx)
  have hPatch_ex : ∀ a : Fin N, ∃ D_patch : C(ClosedD2, M),
      (∀ z : BoundaryS1, D_patch (boundaryS1ToD2 z) = P (f (p_hit a + ρ a • z.1))) ∧
      Disjoint (Set.range D_patch) (K_avoid ∪ G '' modelPuncturedTorus4D) ∧
      Set.range D_patch ⊆ U_shell ∧
      Set.range D_patch ⊆ G '' N_trim ∪ Set.range (D_mer a) := fun a => by
    let PH : C(unitInterval × BoundaryS1, M) := P.comp (H a)
    have hPH0 : ∀ z : BoundaryS1, PH (0, z) = (P ∘ f) (p_hit a + ρ a • z.1) := fun z => by
      change P (H a (0, z)) = P (f (p_hit a + ρ a • z.1)); rw [hH0 a z]
    have hPH1 : ∀ z : BoundaryS1, PH (1, z) =
        (G ∘ r2bTorusLocalMap (θ_hit a) (φ_hit a))
          (euc2ProdToEuc4 (0, (1 + ε) • (if sgn a then z else r2bReflS1 z).1)) := fun z => by
      change P (H a (1, z)) = G (r2bTorusLocalMap (θ_hit a) (φ_hit a) (euc2ProdToEuc4 (0, _)))
      rw [hH1 a z, r2bTorusLocalMap_zero_left]
      let w : BoundaryS1 := if sgn a then z else r2bReflS1 z
      have hwn : ‖w.1‖ = 1 := norm_eq_one_of_boundaryS1 w
      have hnv : ‖r₀ a • w.1‖ = r₀ a := by
        rw [norm_smul, Real.norm_of_nonneg (hr₀0 a).le, hwn, mul_one]
      have hrlo_le : r_lo ≤ ‖r₀ a • w.1‖ := by rw [hnv]; exact hrlo_lt_cap.le.trans (hrcap_le_r0 a)
      have hle1e : ‖r₀ a • w.1‖ ≤ 1 + ε := by rw [hnv]; linarith [hr₀1 a]
      rw [hP_push (θ_hit a) (φ_hit a) (hQ_hit a).le (r₀ a • w.1) hrlo_le hle1e, hnv, smul_smul,
        div_mul_cancel₀ _ (hr₀0 a).ne']
    have hDmer_loc : ∀ z : BoundaryS1, D_mer a (boundaryS1ToD2 z) =
        (G ∘ r2bTorusLocalMap (θ_hit a) (φ_hit a)) (euc2ProdToEuc4 (0, (1 + ε) • z.1)) := fun z => by
      change D_mer a (boundaryS1ToD2 z) = G (r2bTorusLocalMap (θ_hit a) (φ_hit a) (euc2ProdToEuc4 (0, _)))
      rw [r2bTorusLocalMap_zero_left]; exact hDmer_bdry a z
    obtain ⟨D_patch, hDp_bdry, hDp_sub⟩ :=
      r2b_transverse_hit_meridian_cap_glue (f := P ∘ f) PH hPH0 hPH1 (D_mer a) hDmer_loc
    have hPH_range : ∀ (t : unitInterval) (z : BoundaryS1),
        ∃ θ φ : BoundaryS1,
          1 / 16 + η_Q ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ∧
          ∃ v' : Euc 2, ‖v'‖ = 1 + ε ∧ PH (t, z) = G (torusThickMap θ.1 φ.1 v') := fun t z => by
      obtain ⟨θ, φ, hQ, v, hv0, hv1, hHuv⟩ := hHimg a t z
      have hq_mem : (θ, φ) ∈ torusPunctured2D := by show (1 / 16 : ℝ) ≤ _; linarith
      have hv_ge : r_lo ≤ ‖v‖ := by
        by_contra hlt; push Not at hlt
        exact hrlo_disj (θ, φ) hq_mem v hlt (Or.inr (Set.mem_iUnion.mpr ⟨a, ⟨(t, z), hHuv⟩⟩))
      have hv_le : ‖v‖ ≤ 1 + ε := hv1.trans ((hr₀1 a).trans (by linarith))
      refine ⟨θ, φ, hQ, ((1 + ε) / ‖v‖) • v, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hv0.le), div_mul_cancel₀ _ hv0.ne']
      · change P (H a (t, z)) = _; rw [hHuv, hP_push θ φ hQ v hv_ge hv_le]
    have hPH_sub_Ntrim : Set.range PH ⊆ G '' N_trim := by
      rintro _ ⟨⟨t, z⟩, rfl⟩
      obtain ⟨θ, φ, hQ, v', hv', hEq⟩ := hPH_range t z
      exact ⟨torusThickMap θ.1 φ.1 v', hmem_Ntrim θ φ (by linarith) v' (by linarith), hEq.symm⟩
    have hPH_disj_mod : Disjoint (Set.range PH) (G '' modelPuncturedTorus4D) := by
      rw [Set.disjoint_left]
      rintro _ ⟨⟨t, z⟩, rfl⟩ ⟨_, ⟨⟨⟨θ₂, φ₂⟩, v₂⟩, ⟨hq₂, _⟩, rfl⟩, hEq⟩
      obtain ⟨θ₁, φ₁, hQ₁, v₁, hv₁, hPH_eq⟩ := hPH_range t z
      have hq₁ : (θ₁, φ₁) ∈ torusPunctured2D := by show (1 / 16 : ℝ) ≤ _; linarith
      have hv₂_le : ‖v₂.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v₂.2
      have hz_eq : torusThickMap θ₁.1 φ₁.1 v₁ = torusThickMap θ₂.1 φ₂.1 v₂.1 :=
        hFull_inj (hmem_Nfull θ₁ φ₁ hq₁ v₁ (by linarith)) (hmem_Nfull θ₂ φ₂ hq₂ v₂.1 (by linarith))
          (hPH_eq.symm.trans hEq.symm)
      have hv_eq : v₁ = v₂.1 := by
        have h1 := congrArg r2bTorusUnpackV hz_eq
        rw [hT_unpack_norm θ₁ φ₁ v₁ (by linarith), hT_unpack_norm θ₂ φ₂ v₂.1 (by linarith)] at h1
        exact h1
      rw [hv_eq] at hv₁; linarith
    refine ⟨D_patch, hDp_bdry, ?_, ?_, ?_⟩
    · exact (Disjoint.union_left (hDmer_avoid a)
        (Disjoint.union_right (hNtrim_avoid.mono_left hPH_sub_Ntrim) hPH_disj_mod)).mono_left hDp_sub
    · exact hDp_sub.trans (Set.union_subset (hDmer_shell a) (hPH_sub_Ntrim.trans hNtrim_shell))
    · exact hDp_sub.trans (Set.union_subset Set.subset_union_right (hPH_sub_Ntrim.trans Set.subset_union_left))
  choose D_patch hDp_bdry hDp_avoid hDp_shell hDp_img using hPatch_ex
  obtain ⟨f', hf'_cont, hf'_out, hf'_bdry, hf'_sub⟩ :=
    s32c_parabLens_cut_and_cap_many (P.continuous.comp_continuousOn hf_cont)
      hρ0
      (fun a => (Metric.closedBall_subset_closedBall (hρlt a).le).trans (hrmax_int a))
      (fun a b hab => (hrmax_pw hab).mono
        (Metric.closedBall_subset_closedBall (hρlt a).le)
        (Metric.closedBall_subset_closedBall (hρlt b).le))
      D_patch hDp_bdry
  refine ⟨f', r_lo, P, hrlo0, hrlo1, hf'_cont, ?_, ?_, ?_, hP_out, hP_push, hP_box, ?_,
    N, D_mer, fun a => ⟨hDmer_avoid a, hDmer_shell a⟩, ?_⟩
  · intro p hpB
    rw [hf'_bdry p hpB]
    exact hP_out (f p) fun hmem =>
      Set.disjoint_left.mp hf_bdry_miss ⟨p, hpB, rfl⟩ (Set.image_mono hB_sub_Ntrim hmem)
  · rw [Set.disjoint_left]
    rintro y hyf' hK
    rcases hf'_sub hyf' with ⟨p, hpKrem, rfl⟩ | hmemD
    · rcases hK with hKa | hKM
      · rcases hP_img (f p) with hsame | hNt
        · dsimp only [Function.comp_apply] at hKa; rw [hsame] at hKa
          exact Set.disjoint_left.mp hf_avoid ⟨p, hpKrem.1, rfl⟩ hKa
        · exact Set.disjoint_left.mp hNtrim_avoid hNt hKa
      · refine hP_clear (f p) (fun θ φ v hcond hq hEq => ?_) hKM
        rcases hcond with hQlt | hvlt
        · exact hNoSeam p hpKrem.1 θ φ v hq hQlt hEq
        · exact hrlo_disj (θ, φ) hq v.1 hvlt (Or.inl ⟨p, hpKrem, hEq⟩)
    · rcases Set.mem_iUnion.mp hmemD with ⟨a, ha⟩
      exact Set.disjoint_left.mp (hDp_avoid a) ha hK
  · intro y hyf'
    rcases hf'_sub hyf' with ⟨p, hpKrem, rfl⟩ | hmemD
    · rcases hP_img (f p) with hsame | hNt
      · dsimp only [Function.comp_apply]; rw [hsame]; exact hf_shell ⟨p, hpKrem.1, rfl⟩
      · exact hNtrim_shell hNt
    · rcases Set.mem_iUnion.mp hmemD with ⟨a, ha⟩
      exact hDp_shell a ha
  · intro p hpL hpStay
    have hp_not_ball : ∀ a : Fin N, p ∉ Metric.ball (p_hit a) (ρ a) := fun a hba =>
      (hrmax_sub a (Metric.ball_subset_closedBall (Metric.ball_subset_ball (hρlt a).le hba))).2 hpStay
    have hpKrem : p ∈ K_rem := ⟨hpL, fun hU => by
      rcases Set.mem_iUnion.mp hU with ⟨a, ha⟩; exact hp_not_ball a ha⟩
    have hEq := hf'_out p hpL hp_not_ball
    refine ⟨hEq, hEq.symm ▸ hP_img (f p), fun θ φ hq v hv hfp => ?_⟩
    exact hrlo_disj (θ, φ) hq v hv (Or.inl ⟨p, hpKrem, hfp⟩)
  · intro y hyf'
    rcases hf'_sub hyf' with ⟨p, hpKrem, rfl⟩ | hmemD
    · rcases hP_img (f p) with hsame | hNt
      · exact Or.inl (Or.inl ⟨p, hpKrem.1, hsame.symm⟩)
      · exact Or.inl (Or.inr hNt)
    · rcases Set.mem_iUnion.mp hmemD with ⟨a, ha⟩
      rcases hDp_img a ha with hNt | hDm
      · exact Or.inl (Or.inr hNt)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨a, hDm⟩)

end KeepClosedPushDown

/-! ## Section 3: Sequential Finite Induction Preserving Literal `hf_vert_corridor` -/

section FiniteVertCorridorInduction

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine}

omit [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Euc4) ∞ M] in
/-- **Finite-Step Sequential Induction Preserving Literal `hf_vert_corridor`
(`s32c_finite_vertCorridor_induction`)**:
Iterates `N` push-down + `V0_03A.v0_resmooth_preserve_vertCorridor` steps over closed obstacles
`Obs : Fin N → Set M`, accumulating `K₀ ∪ ⋃ k, Obs k` while preserving `parabLensBdry2D`, the
`(c, L)`-shell, and literal `03D2D` `hf_vert_corridor` at every single step! -/
theorem s32c_finite_vertCorridor_induction
    (_hr : Continuous r)
    {η_r2W : ControlRadius} {c L : ℝ}
    (_hc : 0 < c) (_hL : 0 ≤ L) (_hcL : 2 * c + c * L ≤ 1)
    (_hη_lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ L * dist x y)
    {p₀ : M}
    {ρ_c : ℝ} (_hρc0 : 0 < ρ_c) (_hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (_hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (_hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (_hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (_hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    {K₀ : Set M} (hK₀_cl : IsClosed K₀)
    (hΦ_disj0 : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K₀)
    {N : ℕ} (Obs : Fin N → Set M)
    (hObs_cl : ∀ k : Fin N, IsClosed (Obs k))
    (hΦ_disj_obs : ∀ k : Fin N, Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (Obs k))
    {K_bB K_MB : Set M} (_hKbB_cl : IsClosed K_bB) (_hKMB_cl : IsClosed K_MB)
    {f₀ : Euc 2 → M}
    (hf₀_cont : ContinuousOn f₀ parabLens2D)
    (hf₀_bdry : ∀ p ∈ parabLensBdry2D, f₀ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf₀_disj : Disjoint (f₀ '' parabLens2D) K₀)
    (hf₀_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f₀ p)) < c * η_r2W (r p₀))
    (hf₀_vert : ∀ p ∈ parabLens2D, f₀ p ∈ K_MB →
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, f₀ (v0VertArcPt p τ) ∉ K_bB)
    (hStep : ∀ (k : Fin N) (K_acc : Set M),
      IsClosed K_acc →
      K₀ ⊆ K_acc →
      Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K_acc →
      ∀ (f : Euc 2 → M),
        ContinuousOn f parabLens2D →
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) →
        Disjoint (f '' parabLens2D) K_acc →
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < c * η_r2W (r p₀)) →
        (∀ p ∈ parabLens2D, f p ∈ K_MB →
          ∀ τ ∈ Set.Icc (0 : ℝ) 1, f (v0VertArcPt p τ) ∉ K_bB) →
        ∃ f_next : Euc 2 → M,
          ContinuousOn f_next parabLens2D ∧
          (∀ p ∈ parabLensBdry2D, f_next p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
          Disjoint (f_next '' parabLens2D) (K_acc ∪ Obs k) ∧
          (∀ p ∈ parabLens2D, dist (r p₀) (r (f_next p)) < c * η_r2W (r p₀)) ∧
          (∀ p ∈ parabLens2D, f_next p ∈ K_MB →
            ∀ τ ∈ Set.Icc (0 : ℝ) 1, f_next (v0VertArcPt p τ) ∉ K_bB)) :
    ∃ f_fin : Euc 2 → M,
      ContinuousOn f_fin parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f_fin p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f_fin '' parabLens2D) (K₀ ∪ ⋃ k : Fin N, Obs k) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f_fin p)) < c * η_r2W (r p₀)) ∧
      (∀ p ∈ parabLens2D, f_fin p ∈ K_MB →
        ∀ τ ∈ Set.Icc (0 : ℝ) 1, f_fin (v0VertArcPt p τ) ∉ K_bB) := by
  have hInd : ∀ m : ℕ, m ≤ N →
      ∃ f_m : Euc 2 → M,
        ContinuousOn f_m parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f_m p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f_m '' parabLens2D) (K₀ ∪ ⋃ (k : Fin N) (_ : k.1 < m), Obs k) ∧
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f_m p)) < c * η_r2W (r p₀)) ∧
        (∀ p ∈ parabLens2D, f_m p ∈ K_MB →
          ∀ τ ∈ Set.Icc (0 : ℝ) 1, f_m (v0VertArcPt p τ) ∉ K_bB) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨f₀, hf₀_cont, hf₀_bdry, ?_, hf₀_shell, hf₀_vert⟩
      refine hf₀_disj.mono_right ?_
      rintro y (h0 | hU)
      · exact h0
      · rcases Set.mem_iUnion.mp hU with ⟨k, hk⟩
        rcases Set.mem_iUnion.mp hk with ⟨hlt, _⟩
        exact (Nat.not_lt_zero k.1 hlt).elim
    | succ m ih =>
      intro hm
      obtain ⟨f_m, hfm_c, hfm_b, hfm_d, hfm_sh, hfm_v⟩ := ih (Nat.le_of_succ_le hm)
      let k₀ : Fin N := ⟨m, hm⟩
      let K_acc : Set M := K₀ ∪ ⋃ (k : Fin N) (_ : k.1 < m), Obs k
      have hKacc_cl : IsClosed K_acc := by
        refine hK₀_cl.union ?_
        have hEq : (⋃ (k : Fin N) (_ : k.1 < m), Obs k) =
            ⋃ k : Fin N, if k.1 < m then Obs k else ∅ := by
          ext y; simp only [Set.mem_iUnion]
          constructor
          · rintro ⟨k, hk, hy⟩; exact ⟨k, by rw [ite_eq_left hk]; exact hy⟩
          · rintro ⟨k, hy⟩
            by_cases hk : k.1 < m
            · rw [ite_eq_left hk] at hy; exact ⟨k, hk, hy⟩
            · rw [ite_eq_right hk] at hy; exact hy.elim
        rw [hEq]
        refine isClosed_iUnion_of_finite fun k => ?_
        by_cases hk : k.1 < m
        · rw [ite_eq_left hk]; exact hObs_cl k
        · rw [ite_eq_right hk]; exact isClosed_empty
      have hΦ_disj_acc : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K_acc :=
        Disjoint.union_right hΦ_disj0 (Set.disjoint_iUnion_right.mpr fun k =>
          Set.disjoint_iUnion_right.mpr fun _ => hΦ_disj_obs k)
      obtain ⟨f_next, hfn_c, hfn_b, hfn_d, hfn_sh, hfn_v⟩ :=
        hStep k₀ K_acc hKacc_cl Set.subset_union_left hΦ_disj_acc f_m hfm_c hfm_b hfm_d hfm_sh hfm_v
      refine ⟨f_next, hfn_c, hfn_b, hfn_d.mono_right ?_, hfn_sh, hfn_v⟩
      rintro y (h0 | hU)
      · exact Or.inl (Or.inl h0)
      · rcases Set.mem_iUnion.mp hU with ⟨k, hk⟩
        rcases Set.mem_iUnion.mp hk with ⟨hlt, hy⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
        · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hlt', hy⟩⟩))
        · have hk_eq : k = k₀ := Fin.ext heq
          subst hk_eq; exact Or.inr hy
  obtain ⟨f_fin, hfc, hfb, hfd, hfsh, hfv⟩ := hInd N le_rfl
  refine ⟨f_fin, hfc, hfb, hfd.mono_right ?_, hfsh, hfv⟩
  rintro y (h0 | hU)
  · exact Or.inl h0
  · rcases Set.mem_iUnion.mp hU with ⟨k, hk⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨k.2, hk⟩⟩)

omit [SecondCountableTopology M] in
/-- **Helper: Finite Preimage of `K_MB` in `parabLensInt2D` From Band-Margin Transversality**:
Given `W : FramedWhitneyDiscOnCollar4D` transverse on `lensInnerMap W.ε '' closedBall 0 τ` to
finitely many smooth discs `B_surf : Fin N_B → Euc 2 → M` (covering `K_MB ∩ W.wCore '' parabLens2D`)
and missing `K_MB` on the boundary band outside `closedBall 0 τ`, proves
`{p ∈ parabLensInt2D | W.wCore p ∈ K_MB}.Finite`! -/
theorem s32c_finite_int_MB_hits_of_band_transv
    {η_r2W : ControlRadius} {K_obs : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r η_r2W K_obs ρ_c Φ_col)
    {τ : ℝ} (_hτ1 : 1 - W.ε ^ 2 / 4 < τ) (hτ2 : τ < 1 - W.ε ^ 2 / 8)
    {K_MB : Set M} (_hKMB_cl : IsClosed K_MB)
    {N_B : ℕ} {B_surf : Fin N_B → Euc 2 → M}
    (hB_cd : ∀ k, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (B_surf k))
    (hB_cover : ∀ p ∈ parabLensInt2D, W.wCore p ∈ K_MB →
      ∃ k : Fin N_B, ∃ u ∈ Metric.closedBall (0 : Euc 2) 1, W.wCore p = B_surf k u)
    (hB_inj : ∀ k, Set.InjOn (B_surf k) (Metric.closedBall (0 : Euc 2) 1))
    (hB_bdry_miss : ∀ p ∈ parabLensInt2D, ∀ k : Fin N_B, ∀ u ∈ Metric.sphere (0 : Euc 2) 1,
      W.wCore p ≠ B_surf k u)
    (hB_tr : ∀ k : Fin N_B, ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ,
      ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 W.wCore (B_surf k) p u)
    (hBand_miss : ∀ p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8),
      p ∉ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ → W.wCore p ∉ K_MB)
    (hCol_miss : ∀ p ∈ parabLensInt2D,
      (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening ρ_c parabLensBdry4D →
      Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ K_MB)
    (hAgrees_col : ∀ p ∈ parabLensInt2D,
      p ∉ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8) →
      (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening ρ_c parabLensBdry4D ∧
      W.wCore p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) :
    {p ∈ parabLensInt2D | W.wCore p ∈ K_MB}.Finite := by
  classical
  let K_in : Set (Euc 2) := lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ
  have hSub_in : {p ∈ parabLensInt2D | W.wCore p ∈ K_MB} ⊆ {p ∈ K_in | W.wCore p ∈ K_MB} := by
    intro p ⟨hpInt, hpMB⟩
    by_cases hball : p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)
    · refine ⟨?_, hpMB⟩
      by_contra hnot
      exact hBand_miss p hball hnot hpMB
    · exfalso
      obtain ⟨hth, hEq⟩ := hAgrees_col p hpInt hball
      rw [hEq] at hpMB
      exact hCol_miss p hpInt hth hpMB
  -- Prove `{p ∈ K_in | ∃ u ∈ ClosedD2, W.wCore p = B_surf k u}.Finite` for each `k : Fin N_B`:
  have hFin_each : ∀ k : Fin N_B,
      {p ∈ K_in | p ∈ parabLensInt2D ∧ ∃ u ∈ Metric.closedBall (0 : Euc 2) 1, W.wCore p = B_surf k u}.Finite := by
    intro k
    let S_k : Set (Euc 2) :=
      {p ∈ K_in | ∃ u ∈ Metric.closedBall (0 : Euc 2) 1, W.wCore p = B_surf k u}
    refine Set.Finite.subset (s := S_k) ?_ (fun p hp => ⟨hp.1, hp.2.2⟩)
    have hτ_le1 : τ ≤ 1 := by
      have hε2 : 0 ≤ W.ε ^ 2 / 8 := by positivity
      linarith
    have hCB_sub_dom : Metric.closedBall (0 : Euc 2) τ ⊆ {u : Euc 2 | u 0 ^ 2 < 1 + W.ε ^ 2} := by
      intro u hu
      have h1 : ‖u‖ ≤ 1 := (mem_closedBall_zero_iff.mp hu).trans hτ_le1
      have hu0 : |u 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans h1
      have hu0sq : u 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (u 0)]
      have hε2 : 0 < W.ε ^ 2 := sq_pos_of_pos W.hε_pos
      change u 0 ^ 2 < 1 + W.ε ^ 2; linarith
    have hKin_cpt : IsCompact K_in :=
      (isCompact_closedBall (0 : Euc 2) τ).image_of_continuousOn
        ((lensInnerMap_contDiffOn W.hε_pos).continuousOn.mono hCB_sub_dom)
    have hKin_sub_int : K_in ⊆ parabLensInt2D := by
      rintro _ ⟨q, hq, rfl⟩
      have hq_le : ‖q‖ ≤ 1 := (mem_closedBall_zero_iff.mp hq).trans hτ_le1
      have hε4 : W.ε < 1 / 4 := lt_of_le_of_lt (W.hε_le.trans (min_le_right _ _)) (by norm_num)
      exact lensInnerMap_mem_intLens W.hε_pos hε4 (mem_closedBall_zero_iff.mpr hq_le)
    have hKin_sub_lens : K_in ⊆ parabLens2D := hKin_sub_int.trans parabLensInt2D_subset_parabLens2D
    let emb24 : Euc 2 → Euc4 := fun p => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]
    have hemb24_cd : ContDiff ℝ ∞ emb24 := by
      have hpi : ContDiff ℝ ∞ (fun p : Euc 2 => fun i : Fin 4 => emb24 p i) := by
        rw [contDiff_pi]; intro i; fin_cases i
        · exact contDiff_const
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
        · exact contDiff_const
      exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi
    have hemb_sub : parabLens2D ⊆ emb24 ⁻¹' Metric.thickening W.r_W parabLens4D := by
      intro p hp
      exact Metric.self_subset_thickening W.hrW_pos parabLens4D ⟨rfl, rfl, hp⟩
    have hW_cd_open : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ W.wCore
        (emb24 ⁻¹' Metric.thickening W.r_W parabLens4D) := by
      have hEq : W.wCore = W.Ψ_W ∘ emb24 := rfl
      rw [hEq]
      exact W.contMDiffOn_Ψ.comp hemb24_cd.contMDiff.contMDiffOn (fun _ hp => hp)
    have hB_cpt : IsCompact (B_surf k '' Metric.closedBall (0 : Euc 2) 1) :=
      (isCompact_closedBall (0 : Euc 2) 1).image (hB_cd k).continuous
    have hW_cont : ContinuousOn W.wCore parabLens2D :=
      (hW_cd_open.mono hemb_sub).continuousOn
    have hSk_cl : IsClosed S_k := by
      have hEq : S_k = K_in ∩ W.wCore ⁻¹' (B_surf k '' Metric.closedBall (0 : Euc 2) 1) := by
        ext p; simp only [S_k, mem_inter_iff, mem_preimage, mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hp, u, hu, hEq⟩; exact ⟨hp, u, hu, hEq.symm⟩
        · rintro ⟨hp, u, hu, hEq⟩; exact ⟨hp, u, hu, hEq.symm⟩
      rw [hEq]
      exact (hW_cont.mono hKin_sub_lens).preimage_isClosed_of_isClosed hKin_cpt.isClosed hB_cpt.isClosed
    have hSk_cpt : IsCompact S_k := hKin_cpt.of_isClosed_subset hSk_cl fun _ h => h.1
    -- Every `(p, u)` with `p ∈ S_k` is an isolated transverse intersection in `Euc 2 × Euc 2`!
    let Pair_k : Set (Euc 2 × Euc 2) :=
      {pu ∈ K_in ×ˢ Metric.closedBall (0 : Euc 2) 1 | W.wCore pu.1 = B_surf k pu.2}
    have hPair_cl : IsClosed Pair_k := by
      have hC_cl : IsClosed (K_in ×ˢ Metric.closedBall (0 : Euc 2) 1) :=
        hKin_cpt.isClosed.prod isClosed_closedBall
      have hcont : ContinuousOn (fun pu : Euc 2 × Euc 2 => (W.wCore pu.1, B_surf k pu.2))
          (K_in ×ˢ Metric.closedBall (0 : Euc 2) 1) :=
        ((hW_cont.mono hKin_sub_lens).comp continuous_fst.continuousOn fun _ h => (by exact h.1)).prodMk
          ((hB_cd k).continuous.comp continuous_snd).continuousOn
      have hEq : Pair_k = (K_in ×ˢ Metric.closedBall (0 : Euc 2) 1) ∩
          (fun pu : Euc 2 × Euc 2 => (W.wCore pu.1, B_surf k pu.2)) ⁻¹' Set.diagonal M := by
        ext pu; simp [Pair_k, Set.mem_diagonal_iff]
      rw [hEq]
      exact hcont.preimage_isClosed_of_isClosed hC_cl isClosed_diagonal
    have hPair_cpt : IsCompact Pair_k :=
      (hKin_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).of_isClosed_subset hPair_cl fun _ h => h.1
    have hPair_iso : ∀ pu ∈ Pair_k, ∃ ρ > 0, Metric.ball pu ρ ∩ Pair_k ⊆ {pu} := by
      rintro ⟨p, u⟩ ⟨⟨hpK, huCB⟩, hEq⟩
      have hpInt : p ∈ parabLensInt2D := hKin_sub_int hpK
      have htr := hB_tr k p hpK u huCB
      have hW_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ W.wCore p :=
        hW_cd_open.contMDiffAt
          ((Metric.isOpen_thickening.preimage hemb24_cd.continuous).mem_nhds (hemb_sub (hKin_sub_lens hpK)))
      have hB_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (B_surf k) u := (hB_cd k).contMDiffAt
      let e := chartAt Euc4 (W.wCore p)
      have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
        contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
      have hF_cd : ContDiffAt ℝ ∞ (e ∘ W.wCore) p :=
        contMDiffAt_iff_contDiffAt.mp ((he_on.contMDiffAt (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp p hW_sm)
      have hG_cd : ContDiffAt ℝ ∞ (e ∘ B_surf k) u :=
        contMDiffAt_iff_contDiffAt.mp ((he_on.contMDiffAt (e.open_source.mem_nhds (hEq ▸ mem_chart_source Euc4 _))).comp u hB_sm)
      let D : Euc 2 × Euc 2 → Euc4 := fun q => e (W.wCore q.1) - e (B_surf k q.2)
      have hD_cd : ContDiffAt ℝ ∞ D (p, u) :=
        (hF_cd.comp (p, u) contDiffAt_fst).sub (hG_cd.comp (p, u) contDiffAt_snd)
      let L1 : Euc 2 →L[ℝ] Euc4 := fderiv ℝ (e ∘ W.wCore) p
      let L2 : Euc 2 →L[ℝ] Euc4 := fderiv ℝ (e ∘ B_surf k) u
      let LD : Euc 2 × Euc 2 →L[ℝ] Euc4 :=
        L1.comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)) -
        L2.comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))
      have hD_strict : HasStrictFDerivAt D LD (p, u) := by
        have h1 : HasStrictFDerivAt (fun q : Euc 2 × Euc 2 => (e ∘ W.wCore) q.1)
            (L1.comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))) (p, u) :=
          (hF_cd.hasStrictFDerivAt_fderiv (by simp)).comp (p, u) (hasStrictFDerivAt_fst (𝕜 := ℝ))
        have h2 : HasStrictFDerivAt (fun q : Euc 2 × Euc 2 => (e ∘ B_surf k) q.2)
            (L2.comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))) (p, u) :=
          (hG_cd.hasStrictFDerivAt_fderiv (by simp)).comp (p, u) (hasStrictFDerivAt_snd (𝕜 := ℝ))
        exact h1.sub h2
      have hLD_surj : Function.Surjective LD.toLinearMap := by
        intro z
        have htop : LinearMap.range L1.toLinearMap ⊔ LinearMap.range L2.toLinearMap = ⊤ :=
          htr hEq
        have hz : z ∈ LinearMap.range L1.toLinearMap ⊔ LinearMap.range L2.toLinearMap := by
          rw [htop]; trivial
        rcases Submodule.mem_sup.mp hz with ⟨z₁, ⟨v₁, rfl⟩, z₂, ⟨v₂, rfl⟩, rfl⟩
        refine ⟨(v₁, -v₂), ?_⟩
        simp [LD, L1, L2, map_neg, sub_neg_eq_add]
      have hLD_inj : Function.Injective LD.toLinearMap := by
        have hfin : Module.finrank ℝ (Euc 2 × Euc 2) = Module.finrank ℝ Euc4 := by
          simp [Module.finrank_prod]
        exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hLD_surj
      let eD : (Euc 2 × Euc 2) ≃L[ℝ] Euc4 :=
        (LinearEquiv.ofBijective LD.toLinearMap ⟨hLD_inj, hLD_surj⟩).toContinuousLinearEquiv
      have hD_strict' : HasStrictFDerivAt D (eD : (Euc 2 × Euc 2) →L[ℝ] Euc4) (p, u) := hD_strict
      let φD := hD_strict'.toOpenPartialHomeomorph D
      have hsrc : (p, u) ∈ φD.source := hD_strict'.mem_toOpenPartialHomeomorph_source
      have he_src_W : W.wCore ⁻¹' e.source ∈ 𝓝 p :=
        hW_sm.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (mem_chart_source Euc4 _))
      have he_src_B : B_surf k ⁻¹' e.source ∈ 𝓝 u :=
        hB_sm.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (hEq ▸ mem_chart_source Euc4 _))
      have hnhds : φD.source ∩ ((W.wCore ⁻¹' e.source) ×ˢ (B_surf k ⁻¹' e.source)) ∈ 𝓝 (p, u) :=
        Filter.inter_mem (φD.open_source.mem_nhds hsrc) (prod_mem_nhds he_src_W he_src_B)
      obtain ⟨ρ, hρ0, hρsub⟩ := Metric.mem_nhds_iff.mp hnhds
      refine ⟨ρ, hρ0, fun q ⟨hqB, hqP⟩ => ?_⟩
      have hq_mem := hρsub hqB
      have hDq : D q = D (p, u) := by
        dsimp only [D]; rw [hEq, hqP.2, sub_self, sub_self]
      have hEq_q : q = (p, u) := φD.injOn hq_mem.1 hsrc hDq
      exact hEq_q
    have hPair_fin : Pair_k.Finite := s32c_finite_of_compact_isolated hPair_cpt hPair_iso
    refine (hPair_fin.image Prod.fst).subset ?_
    rintro p ⟨hpK, u, huCB, hEq⟩
    exact ⟨(p, u), ⟨⟨hpK, huCB⟩, hEq⟩, rfl⟩
  have hFin_union : (⋃ k : Fin N_B, {p ∈ K_in | p ∈ parabLensInt2D ∧ ∃ u ∈ Metric.closedBall (0 : Euc 2) 1, W.wCore p = B_surf k u}).Finite :=
    Set.finite_iUnion hFin_each
  refine hFin_union.subset ?_
  intro p ⟨hpInt, hpMB⟩
  have hpKin : p ∈ K_in := (hSub_in ⟨hpInt, hpMB⟩).1
  obtain ⟨k, u, hu, hEq⟩ := hB_cover p hpInt hpMB
  exact Set.mem_iUnion.mpr ⟨k, hpKin, hpInt, u, hu, hEq⟩

end FiniteVertCorridorInduction

#print axioms s32c_exists_horiz_shift_off_vertSegs
#print axioms s32c_single_chart_pushdown_keep_closed
#print axioms s32c_trimmed_torus_pushdown_keep_closed
#print axioms s32c_finite_vertCorridor_induction
#print axioms s32c_finite_int_MB_hits_of_band_transv

end Poincare4DModern.Core
