import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.WallTrappedSelfIndex5D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# W2-A5 Module 1: Multi-Core Same-Height Wall-Trapped Swap Tube (5D)

Generalizes `downward_flow_avoids_hyperbolic_core_wt` and `exists_wall_trapped_swap_case3_5d`
from a single lower critical point `p_j` to an arbitrary finite family `Q : Fin r → CappedInterior U`
of critical points sitting at the SAME height `c < g p_i` and SAME Morse index `k ∈ {1, 2, 3, 4}`,
while also permitting other critical points at the same height `g p_i` outside a small Morse ball
around `p_i`.

Key geometric split:
- Every `Q q ∈ O3` contributes its ascending sphere `S_asc_q(2δ) ⊆ O3` to a single call to
  `exists_wall_preserving_separating_flow_5d` (whose `α` family already supports any finite index set).
- Every `Q q ∈ O5 \ O3` lies in the open set `O5 \ B3` (by `crit_no_wall`), so its Morse ball `B_q`
  is chosen inside `O5 \ B3`, automatically disjoint from `L₁ := Φ_sep (c₁ - c₂) '' S_desc_i ⊆ O3`.
- All `r` hyperbolic cores `C_q_cl` (`q : Fin r`) are avoided simultaneously by the downward flow
  via `downward_flow_avoids_fin_hyperbolic_cores_A5`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

open private
  neg_vf_flow_props_5d neg_vf_lieDeriv_neg_5d
  exists_morse_chart_vf_5d morse_cylinder_pack_local
  exists_half_tube_from_normalized_vf_local glue_milnor_tube_and_bump_single_vf
  exists_compact_scalar_normalization_vf flow_eq_of_vf_eq_on_Ioo_local_5d
  wall_window_trapping_normalized_uIcc isOpen_openWallWindow_int
  embNeg5_wt embPos5_wt embNeg5_wt_neg_pos embPos5_wt_neg_pos
  mem_range_embNeg5_wt_sphere mem_range_embPos5_wt_sphere
  morse_desc_radial_flow_eq_wt wall_window_trapping_backward_avoiding
  exists_wall_trapped_upper_tube_5d exists_wall_free_chart_ball_5d
  from Submission.P4D.Poincare4DModern.Outer.WallTrappedSelfIndex5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

section Helpers

/-- Finite sum of `SmoothVectorField 5 M` indexed by `Fin r`, without adding typeclass instances. -/
private def finSumVF_A5 {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 5) M]
    [IsManifold (𝓘(ℝ, Euc 5)) ∞ M] :
    ∀ {r : ℕ}, (Fin r → SmoothVectorField 5 M) → SmoothVectorField 5 M
  | 0, _ => SmoothVectorField.zero
  | _ + 1, V => (finSumVF_A5 (fun i => V i.castSucc)).add (V (Fin.last _))

private lemma finSumVF_A5_toFun {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 5) M]
    [IsManifold (𝓘(ℝ, Euc 5)) ∞ M] :
    ∀ {r : ℕ} (V : Fin r → SmoothVectorField 5 M) (w : M),
      (finSumVF_A5 V).toFun w = ∑ q : Fin r, (V q).toFun w
  | 0, _, _ => by simp [finSumVF_A5, SmoothVectorField.zero]
  | r + 1, V, w => by
    change (finSumVF_A5 (fun i : Fin r => V i.castSucc)).toFun w + (V (Fin.last r)).toFun w = _
    rw [finSumVF_A5_toFun (fun i : Fin r => V i.castSucc) w, Fin.sum_univ_castSucc]

private lemma finSumVF_A5_lieDeriv {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 5) M]
    [IsManifold (𝓘(ℝ, Euc 5)) ∞ M] :
    ∀ {r : ℕ} (V : Fin r → SmoothVectorField 5 M) (g : M → ℝ) (w : M),
      (finSumVF_A5 V).lieDeriv g w = ∑ q : Fin r, (V q).lieDeriv g w
  | 0, _, g, w => by
    simp only [finSumVF_A5, Finset.univ_eq_empty, Finset.sum_empty]
    change mfderivReal 5 g w (0 : TangentSpace (𝓘(ℝ, Euc 5)) w) = 0
    exact map_zero _
  | r + 1, V, g, w => by
    change ((finSumVF_A5 (fun i : Fin r => V i.castSucc)).add (V (Fin.last r))).lieDeriv g w = _
    rw [SmoothVectorField.lieDeriv_add, finSumVF_A5_lieDeriv (fun i : Fin r => V i.castSucc) g w,
      Fin.sum_univ_castSucc]

private lemma contMDiff_finSum_A5 {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 5) M]
    [IsManifold (𝓘(ℝ, Euc 5)) ∞ M] :
    ∀ {r : ℕ} {f : Fin r → M → ℝ},
      (∀ q, ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f q)) →
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (fun w => ∑ q : Fin r, f q w)
  | 0, _, _ => by simpa using (contMDiff_const (c := (0 : ℝ)))
  | r + 1, f, hf => by
    have hEq : (fun w => ∑ q : Fin (r + 1), f q w) =
        fun w => (∑ i : Fin r, f i.castSucc w) + f (Fin.last r) w := by
      funext w; exact Fin.sum_univ_castSucc _
    rw [hEq]
    exact (contMDiff_finSum_A5 (fun i => hf i.castSucc)).add (hf (Fin.last r))

/-- T2 separation for a distinguished point `p_i`, an injective finite family `Q : Fin r → X`
avoiding `p_i`, and a finite set `S` of points to keep outside `U_i`: produces open neighborhoods
`U_i` of `p_i` and `U_q q` of `Q q` that are pairwise disjoint, with `U_i` avoiding `S \ {p_i}`. -/
private lemma exists_pairwise_disjoint_nhds_fin_A5 {X : Type*} [TopologicalSpace X] [T2Space X]
    {p_i : X} {r : ℕ} {Q : Fin r → X}
    (hQ_inj : Function.Injective Q) (hQ_ne : ∀ q : Fin r, p_i ≠ Q q)
    (S : Finset X) :
    ∃ (U_i : Set X) (U_q : Fin r → Set X),
      IsOpen U_i ∧ p_i ∈ U_i ∧
      (∀ s ∈ S, s ≠ p_i → s ∉ U_i) ∧
      (∀ q, IsOpen (U_q q)) ∧ (∀ q, Q q ∈ U_q q) ∧
      (∀ q, Disjoint U_i (U_q q)) ∧
      (∀ q₁ q₂ : Fin r, q₁ ≠ q₂ → Disjoint (U_q q₁) (U_q q₂)) := by
  classical
  -- Separate `p_i` from each `Q q`.
  have hsep_iq : ∀ q : Fin r, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ p_i ∈ U ∧ Q q ∈ V ∧ Disjoint U V :=
    fun q => t2_separation (hQ_ne q)
  choose V_iq W_iq hViq_o hWiq_o hpi_Viq hQq_Wiq hdisj_iq using hsep_iq
  -- Separate `p_i` from each `s ∈ S` with `s ≠ p_i`.
  let S_ne : Finset X := S.filter (fun s => s ≠ p_i)
  have hsep_is : ∀ s : {s // s ∈ S_ne}, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ p_i ∈ U ∧ s.1 ∈ V ∧ Disjoint U V :=
    fun s => t2_separation (Finset.mem_filter.mp s.2).2.symm
  choose V_is W_is hVis_o hWis_o hpi_Vis hs_Wis hdisj_is using hsep_is
  -- Separate distinct pairs `Q q₁ ≠ Q q₂` (using ordered pairs `q₁.1 < q₂.1`).
  have hsep_qq : ∀ (q₁ q₂ : Fin r), ∃ U V : Set X,
      IsOpen U ∧ IsOpen V ∧ (q₁.1 < q₂.1 → Q q₁ ∈ U ∧ Q q₂ ∈ V ∧ Disjoint U V) := fun q₁ q₂ => by
    by_cases hlt : q₁.1 < q₂.1
    · have hne : Q q₁ ≠ Q q₂ := fun h => by have := hQ_inj h; omega
      obtain ⟨U, V, hUo, hVo, h1, h2, hd⟩ := t2_separation hne
      exact ⟨U, V, hUo, hVo, fun _ => ⟨h1, h2, hd⟩⟩
    · exact ⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ, fun h => (hlt h).elim⟩
  choose V_qq W_qq hVqq_o hWqq_o hqq_spec using hsep_qq
  let U_i : Set X :=
    (⋂ q : Fin r, V_iq q) ∩ (⋂ s : {s // s ∈ S_ne}, V_is s)
  let U_q : Fin r → Set X := fun q =>
    W_iq q ∩ (⋂ q' ∈ Finset.univ.filter (fun q' : Fin r => q.1 < q'.1), V_qq q q') ∩
      (⋂ q' ∈ Finset.univ.filter (fun q' : Fin r => q'.1 < q.1), W_qq q' q)
  refine ⟨U_i, U_q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (isOpen_iInter_of_finite hViq_o).inter (isOpen_iInter_of_finite hVis_o)
  · exact ⟨Set.mem_iInter.mpr hpi_Viq, Set.mem_iInter.mpr hpi_Vis⟩
  · intro s hs hne hsU
    have hsne : s ∈ S_ne := Finset.mem_filter.mpr ⟨hs, hne⟩
    have h1 : s ∈ V_is ⟨s, hsne⟩ := Set.mem_iInter.mp hsU.2 ⟨s, hsne⟩
    exact Set.disjoint_left.mp (hdisj_is ⟨s, hsne⟩) h1 (hs_Wis ⟨s, hsne⟩)
  · intro q
    exact ((hWiq_o q).inter (isOpen_biInter_finset fun q' _ => hVqq_o q q')).inter
      (isOpen_biInter_finset fun q' _ => hWqq_o q' q)
  · intro q
    refine ⟨⟨hQq_Wiq q, Set.mem_iInter₂.mpr fun q' hq' => ?_⟩, Set.mem_iInter₂.mpr fun q' hq' => ?_⟩
    · exact (hqq_spec q q' (Finset.mem_filter.mp hq').2).1
    · exact (hqq_spec q' q (Finset.mem_filter.mp hq').2).2.1
  · intro q
    exact (hdisj_iq q).mono (Set.inter_subset_left.trans (Set.iInter_subset _ q))
      (Set.inter_subset_left.trans Set.inter_subset_left)
  · intro q₁ q₂ hne
    rcases lt_or_gt_of_ne (fun h : q₁.1 = q₂.1 => hne (Fin.ext h)) with hlt | hgt
    · have hd := (hqq_spec q₁ q₂ hlt).2.2
      refine hd.mono ?_ ?_
      · intro x hx
        exact Set.mem_iInter₂.mp hx.1.2 q₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      · intro x hx
        exact Set.mem_iInter₂.mp hx.2 q₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    · have hd := (hqq_spec q₂ q₁ hgt).2.2.symm
      refine hd.mono ?_ ?_
      · intro x hx
        exact Set.mem_iInter₂.mp hx.2 q₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
      · intro x hx
        exact Set.mem_iInter₂.mp hx.1.2 q₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)

end Helpers

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- **Wall-Trapped Downward Avoidance of a Finite Family of Saddle Hyperbolic Cores**:
Generalizes `downward_flow_avoids_hyperbolic_core_wt` to `r` hyperbolic cores `C_cl q` (`q : Fin r`)
all at height `c` and index `k`: starting from `x ∈ openWallWindow lo hi` at height `g x = c + h_j`
outside `⋃ q, C_cl q`, the downward trajectory `Φ_dn τ x` (`τ ∈ Icc T_lo 0`) NEVER hits
`⋃ q, C_cl q`, stays in `openWallWindow (expandLo lo) (hi + 1) ∩ W_dn`, and satisfies
`g (Φ_dn τ x) = g x + τ`. Works for all `r : ℕ` (including `r = 0`). -/
theorem downward_flow_avoids_fin_hyperbolic_cores_A5
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut) (hδ_pos : ∀ k, 0 < δ_wall k)
    {k r : ℕ} {c : ℝ} {g : CappedInterior U → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {φ_q : Fin r → OpenPartialHomeomorph (CappedInterior U) (Euc 5)}
    (hφq_sm : ∀ q, ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ (φ_q q) (φ_q q).source)
    (hφqs_sm : ∀ q, ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ (φ_q q).symm (φ_q q).target)
    (hquad_q : ∀ q, ∀ y ∈ (φ_q q).target, g ((φ_q q).symm y) = c + morseQuad k 5 y)
    {R_q c_hyp_q : Fin r → ℝ} {h_op h_j a_lo c_top : ℝ}
    (hhop_le : h_op ≤ h_j) (hhj_pos : 0 < h_j) (hchyp_pos : ∀ q, 0 < c_hyp_q q)
    (hcb_Rq : ∀ q, Metric.closedBall (0 : Euc 5) (R_q q) ⊆ (φ_q q).target)
    (hchyp_lt : ∀ q, c_hyp_q q < (h_j / 2) ^ 2)
    (h3hj_Rq : ∀ q, 3 * (h_j / 2) < (8 * R_q q / 10) ^ 2)
    (hhi_le : c + h_j ≤ c_top)
    {X_morse_q : Fin r → SmoothVectorField 5 (CappedInterior U)}
    (hXmq_inv : ∀ q, ∀ x ∈ (φ_q q).source,
      mfderivReal 5 (fun z => morseHyperbolicProd k 5 (φ_q q z)) x ((X_morse_q q).toFun x) = 0)
    {X_dn : SmoothVectorField 5 (CappedInterior U)}
    {Φ_dn : ℝ → CappedInterior U → CappedInterior U}
    (hΦ0 : ∀ x, Φ_dn 0 x = x)
    (hΦ_add : ∀ s t x, Φ_dn s (Φ_dn t x) = Φ_dn (s + t) x)
    (hΦ_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc 5))) (𝓘(ℝ, Euc 5)) ∞ (Function.uncurry Φ_dn))
    (hΦ_deriv : ∀ (h : CappedInterior U → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h →
      ∀ t x, HasDerivAt (fun τ => h (Φ_dn τ x)) (X_dn.lieDeriv h (Φ_dn t x)) t)
    {W_dn : Set (CappedInterior U)} {W₀_q : Fin r → Set (CappedInterior U)}
    (hWdn_open : IsOpen W_dn) (hW₀q_open : ∀ q, IsOpen (W₀_q q))
    (hXdn_g : ∀ x ∈ W_dn, X_dn.lieDeriv g x = 1)
    (hXdn_col : ∀ q, ∀ x ∈ W₀_q q, X_dn.toFun x = ((X_morse_q q).lieDeriv g x)⁻¹ • (X_morse_q q).toFun x)
    {s : Bool}
    (hXdn_walls :
      (∀ (j : ℕ) (w : CappedInterior U), w ∈ W_dn → |r_sm w.1 - slabCut (2 * j)| ≤ δ_wall (2 * j) →
        if s then 0 < X_dn.lieDeriv (r_sm ∘ Subtype.val) w
        else X_dn.lieDeriv (r_sm ∘ Subtype.val) w < 0) ∧
      (∀ (j : ℕ) (w : CappedInterior U), w ∈ W_dn → |r_sm w.1 - slabCut (2 * j + 1)| ≤ δ_wall (2 * j + 1) →
        if s then X_dn.lieDeriv (r_sm ∘ Subtype.val) w < 0
        else 0 < X_dn.lieDeriv (r_sm ∘ Subtype.val) w))
    {lo : Option ℕ} {hi : ℕ}
    (hK_sub_W : ∀ w ∈ closedWallWindow r_sm slabCut (expandLo lo) (hi + 1),
      a_lo ≤ g w → g w ≤ c_top →
      w ∉ (⋃ q : Fin r, (φ_q q).symm '' {y : Euc 5 | ‖y‖ < R_q q ∧ |morseQuad k 5 y| < h_op ∧
        morseHyperbolicProd k 5 y < c_hyp_q q / 2}) → w ∈ W_dn)
    (hWall_sub : ∀ q : Fin r,
      ((φ_q q).symm '' {y : Euc 5 | ‖y‖ ≤ 8 * R_q q / 10 ∧ |morseQuad k 5 y| ≤ h_j ∧
        c_hyp_q q / 2 ≤ morseHyperbolicProd k 5 y ∧ morseHyperbolicProd k 5 y ≤ c_hyp_q q}) ⊆ W₀_q q)
    {x : CappedInterior U} (hx_win : x ∈ openWallWindow r_sm slabCut lo hi)
    (hfx_eq : g x = c + h_j)
    (hx_out : x ∉ ⋃ q : Fin r, (φ_q q).symm '' {y : Euc 5 | ‖y‖ ≤ R_q q ∧ |morseQuad k 5 y| ≤ h_j ∧
      morseHyperbolicProd k 5 y ≤ 3 * c_hyp_q q / 4})
    {T_lo : ℝ} (hT_lo : a_lo ≤ g x + T_lo) (hT_le0 : T_lo ≤ 0) :
    ∀ τ ∈ Set.Icc T_lo 0,
      Φ_dn τ x ∈ openWallWindow r_sm slabCut (expandLo lo) (hi + 1) ∧
      g (Φ_dn τ x) = g x + τ ∧ Φ_dn τ x ∈ W_dn := by
  classical
  let C_cl_q : Fin r → Set (CappedInterior U) := fun q =>
    (φ_q q).symm '' {y : Euc 5 | ‖y‖ ≤ R_q q ∧ |morseQuad k 5 y| ≤ h_j ∧
      morseHyperbolicProd k 5 y ≤ 3 * c_hyp_q q / 4}
  let C_op_q : Fin r → Set (CappedInterior U) := fun q =>
    (φ_q q).symm '' {y : Euc 5 | ‖y‖ < R_q q ∧ |morseQuad k 5 y| < h_op ∧
      morseHyperbolicProd k 5 y < c_hyp_q q / 2}
  let C_cl : Set (CappedInterior U) := ⋃ q : Fin r, C_cl_q q
  let C_op : Set (CappedInterior U) := ⋃ q : Fin r, C_op_q q
  have hquad_cont : Continuous (morseQuad k 5) := by
    have hEq : morseQuad k 5 = fun y => posNormSq k 5 y - negNormSq k 5 y :=
      funext (morseQuad_eq_pos_sub_neg k 5)
    rw [hEq]; exact ((contDiff_posNormSq k 5).sub (contDiff_negNormSq k 5)).continuous
  have hCcl_q_cpt : ∀ q : Fin r, IsCompact (C_cl_q q) := fun q => by
    have hclosed : IsClosed {y : Euc 5 | |morseQuad k 5 y| ≤ h_j ∧
        morseHyperbolicProd k 5 y ≤ 3 * c_hyp_q q / 4} :=
      (isClosed_le (continuous_abs.comp hquad_cont) continuous_const).inter
        (isClosed_le (contDiff_morseHyperbolicProd k 5).continuous continuous_const)
    have hsub : IsCompact {y : Euc 5 | y ∈ Metric.closedBall (0 : Euc 5) (R_q q) ∧
        |morseQuad k 5 y| ≤ h_j ∧ morseHyperbolicProd k 5 y ≤ 3 * c_hyp_q q / 4} :=
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_closedBall.inter hclosed) (fun _ h => h.1)
    have hEq : {y : Euc 5 | ‖y‖ ≤ R_q q ∧ |morseQuad k 5 y| ≤ h_j ∧
        morseHyperbolicProd k 5 y ≤ 3 * c_hyp_q q / 4} =
        {y : Euc 5 | y ∈ Metric.closedBall (0 : Euc 5) (R_q q) ∧
        |morseQuad k 5 y| ≤ h_j ∧ morseHyperbolicProd k 5 y ≤ 3 * c_hyp_q q / 4} := by
      ext y; simp [Metric.mem_closedBall, dist_zero_right]
    dsimp only [C_cl_q]; rw [hEq]
    exact hsub.image_of_continuousOn ((hφqs_sm q).continuousOn.mono (by exact fun _ hy => hcb_Rq q hy.1))
  have hCcl_cpt : IsCompact C_cl := isCompact_iUnion hCcl_q_cpt
  have hCop_q_open : ∀ q : Fin r, IsOpen (C_op_q q) := fun q => by
    have hEq : C_op_q q = (φ_q q).source ∩ (φ_q q) ⁻¹' {y : Euc 5 | ‖y‖ < R_q q ∧ |morseQuad k 5 y| < h_op ∧
        morseHyperbolicProd k 5 y < c_hyp_q q / 2} := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩
        have hyt : y ∈ (φ_q q).target := hcb_Rq q (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hy.1.le))
        exact ⟨(φ_q q).map_target hyt, by change ‖(φ_q q) ((φ_q q).symm y)‖ < _ ∧ _ ∧ _; rwa [(φ_q q).right_inv hyt]⟩
      · rintro ⟨hz, hy⟩; exact ⟨φ_q q z, hy, (φ_q q).left_inv hz⟩
    rw [hEq]
    exact (φ_q q).continuousOn.isOpen_inter_preimage (φ_q q).open_source
      ((isOpen_lt continuous_norm continuous_const).inter
        ((isOpen_lt (continuous_abs.comp hquad_cont) continuous_const).inter
          (isOpen_lt (contDiff_morseHyperbolicProd k 5).continuous continuous_const)))
  have hCop_open : IsOpen C_op := isOpen_iUnion hCop_q_open
  have hCop_sub_Ccl : C_op ⊆ C_cl := by
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨q, y, ⟨h1, h2, h3⟩, rfl⟩
    exact Set.mem_iUnion.mpr ⟨q, y, ⟨h1.le, by linarith, by linarith [hchyp_pos q]⟩, rfl⟩
  have hflow_cont : Continuous (fun τ : ℝ => Φ_dn τ x) :=
    hΦ_sm.continuous.comp (continuous_id.prodMk continuous_const)
  have hno_hit : ∀ τ ∈ Set.Icc T_lo 0, Φ_dn τ x ∉ C_cl := by
    by_contra hhit; push Not at hhit
    let S : Set ℝ := {τ ∈ Set.Icc T_lo 0 | Φ_dn τ x ∈ C_cl}
    have hS_ne : S.Nonempty := by rcases hhit with ⟨τ, hτ, hm⟩; exact ⟨τ, hτ, hm⟩
    have hS_cpt : IsCompact S :=
      isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter (hCcl_cpt.isClosed.preimage hflow_cont)) (fun _ h => h.1)
    obtain ⟨τ₁, hτ₁_S, hτ₁_max⟩ := hS_cpt.exists_isMaxOn hS_ne continuousOn_id
    have hτ₁_neg : τ₁ < 0 := lt_of_le_of_ne hτ₁_S.1.2 fun h0 => by
      have h1 : Φ_dn τ₁ x ∈ C_cl := hτ₁_S.2; rw [h0, hΦ0] at h1; exact hx_out h1
    have hnot_op : ∀ τ ∈ Set.Icc τ₁ 0, Φ_dn τ x ∉ C_op := by
      intro τ hτ hmem
      rcases lt_or_eq_of_le hτ.1 with hgt | rfl
      · exact not_lt_of_ge (hτ₁_max ⟨⟨hτ₁_S.1.1.trans hτ.1, hτ.2⟩, hCop_sub_Ccl hmem⟩) hgt
      · obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
          (hflow_cont.continuousAt.eventually (hCop_open.mem_nhds hmem))
        let τ' : ℝ := min 0 (τ₁ + ε / 2)
        have hτ'_gt : τ₁ < τ' := lt_min hτ₁_neg (by linarith)
        have hτ'_ball : τ' ∈ Metric.ball τ₁ ε := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_right 0 (τ₁ + ε / 2)]
        exact not_lt_of_ge (hτ₁_max ⟨⟨hτ₁_S.1.1.trans hτ'_gt.le, min_le_left _ _⟩,
          hCop_sub_Ccl (hε_sub hτ'_ball)⟩) hτ'_gt
    have hlin_Icc : ∀ τ ∈ Set.Icc τ₁ 0, g (Φ_dn τ x) = g x + τ := fun τ hτ =>
      (wall_window_trapping_backward_avoiding hr_int hslab_mono hδ_pos hg hΦ0 hΦ_add hΦ_sm hΦ_deriv
        hWdn_open hXdn_g hXdn_walls hK_sub_W hx_win (by linarith) hτ₁_neg.le (by linarith [hτ₁_S.1.1]) hnot_op τ hτ).2.1
    rcases Set.mem_iUnion.mp hτ₁_S.2 with ⟨q₀, y₁, ⟨hy₁_R, hy₁_q, hy₁_h⟩, hEq₁⟩
    have hy₁_tgt : y₁ ∈ (φ_q q₀).target :=
      hcb_Rq q₀ (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hy₁_R))
    have hnsq : ‖y₁‖ ^ 2 < 3 * (h_j / 2) := by
      have hsum := negNormSq_add_posNormSq k 5 y₁
      have hdiff := morseQuad_eq_pos_sub_neg k 5 y₁
      have hsq : (morseQuad k 5 y₁) ^ 2 ≤ h_j ^ 2 := by have h1 := abs_le.mp hy₁_q; nlinarith
      have hsq_sum : (‖y₁‖ ^ 2) ^ 2 < (3 * (h_j / 2)) ^ 2 := by
        have h1 : (posNormSq k 5 y₁ + negNormSq k 5 y₁) ^ 2 =
            (posNormSq k 5 y₁ - negNormSq k 5 y₁) ^ 2 +
              4 * (negNormSq k 5 y₁ * posNormSq k 5 y₁) := by ring
        rw [add_comm (posNormSq k 5 y₁) (negNormSq k 5 y₁), hsum, ← hdiff] at h1
        have hprod : negNormSq k 5 y₁ * posNormSq k 5 y₁ ≤ 3 * c_hyp_q q₀ / 4 := hy₁_h
        have hlt := hchyp_lt q₀
        nlinarith [sq_pos_of_pos hhj_pos]
      nlinarith [sq_nonneg ‖y₁‖]
    have hy₁_810 : ‖y₁‖ < 8 * R_q q₀ / 10 := by
      have h3 := h3hj_Rq q₀
      nlinarith [norm_nonneg y₁]
    have hτ₁_src : Φ_dn τ₁ x ∈ (φ_q q₀).source := by rw [← hEq₁]; exact (φ_q q₀).map_target hy₁_tgt
    have hφ_τ₁ : φ_q q₀ (Φ_dn τ₁ x) = y₁ := by rw [← hEq₁, (φ_q q₀).right_inv hy₁_tgt]
    have hq_τ₁ : morseQuad k 5 y₁ = h_j + τ₁ := by
      have h1 := hquad_q q₀ y₁ hy₁_tgt; have h2 := hlin_Icc τ₁ ⟨le_rfl, hτ₁_neg.le⟩
      rw [hEq₁, h2, hfx_eq] at h1; linarith
    by_cases hlt_half : morseHyperbolicProd k 5 y₁ < c_hyp_q q₀ / 2
    · let U_lt : Set (CappedInterior U) := (φ_q q₀).source ∩ (φ_q q₀) ⁻¹'
        (Metric.ball (0 : Euc 5) (R_q q₀) ∩ {y : Euc 5 | morseHyperbolicProd k 5 y < c_hyp_q q₀ / 2})
      have hUlt_open : IsOpen U_lt :=
        (φ_q q₀).continuousOn.isOpen_inter_preimage (φ_q q₀).open_source
          (Metric.isOpen_ball.inter (isOpen_lt (contDiff_morseHyperbolicProd k 5).continuous continuous_const))
      have hτ₁_Ult : Φ_dn τ₁ x ∈ U_lt :=
        ⟨hτ₁_src, by rw [hφ_τ₁, Metric.mem_ball, dist_zero_right]; linarith [norm_nonneg y₁],
          by change morseHyperbolicProd k 5 (φ_q q₀ _) < _; rwa [hφ_τ₁]⟩
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
        (hflow_cont.continuousAt.eventually (hUlt_open.mem_nhds hτ₁_Ult))
      let τ' : ℝ := min 0 (τ₁ + min (ε / 2) h_j)
      have hτ'_gt : τ₁ < τ' := lt_min hτ₁_neg (by linarith [lt_min (half_pos hε_pos) hhj_pos])
      have hτ'_Icc : τ' ∈ Set.Icc τ₁ 0 := ⟨hτ'_gt.le, min_le_left _ _⟩
      have hτ'_ball : τ' ∈ Metric.ball τ₁ ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        linarith [min_le_right 0 (τ₁ + min (ε / 2) h_j), min_le_left (ε / 2) h_j]
      have hτ'_mem := hε_sub hτ'_ball
      have hτ'_q : |morseQuad k 5 (φ_q q₀ (Φ_dn τ' x))| ≤ h_j := by
        have h1 := hquad_q q₀ (φ_q q₀ (Φ_dn τ' x)) ((φ_q q₀).map_source hτ'_mem.1)
        rw [(φ_q q₀).left_inv hτ'_mem.1, hlin_Icc τ' hτ'_Icc, hfx_eq] at h1
        have hmq : morseQuad k 5 (φ_q q₀ (Φ_dn τ' x)) = h_j + τ' := by linarith
        rw [hmq, abs_le]; exact ⟨by linarith [(abs_le.mp hy₁_q).1], by linarith [hτ'_Icc.2]⟩
      have hτ'_Ccl : Φ_dn τ' x ∈ C_cl :=
        Set.mem_iUnion.mpr ⟨q₀, φ_q q₀ (Φ_dn τ' x),
          ⟨(by simpa [Metric.mem_ball, dist_zero_right] using hτ'_mem.2.1 : ‖φ_q q₀ (Φ_dn τ' x)‖ < R_q q₀).le,
            hτ'_q, by have hH : morseHyperbolicProd k 5 (φ_q q₀ (Φ_dn τ' x)) < c_hyp_q q₀ / 2 := hτ'_mem.2.2; linarith [hchyp_pos q₀]⟩,
          (φ_q q₀).left_inv hτ'_mem.1⟩
      exact not_lt_of_ge (hτ₁_max ⟨⟨hτ₁_S.1.1.trans hτ'_gt.le, hτ'_Icc.2⟩, hτ'_Ccl⟩) hτ'_gt
    · push Not at hlt_half
      have hτ₁_W₀ : Φ_dn τ₁ x ∈ W₀_q q₀ :=
        hWall_sub q₀ ⟨y₁, ⟨hy₁_810.le, hy₁_q, hlt_half, by linarith [hchyp_pos q₀]⟩, hEq₁⟩
      let U_wall : Set (CappedInterior U) := W₀_q q₀ ∩ ((φ_q q₀).source ∩ (φ_q q₀) ⁻¹' Metric.ball (0 : Euc 5) (R_q q₀))
      have hUwall_open : IsOpen U_wall :=
        (hW₀q_open q₀).inter ((φ_q q₀).continuousOn.isOpen_inter_preimage (φ_q q₀).open_source Metric.isOpen_ball)
      have hτ₁_Uwall : Φ_dn τ₁ x ∈ U_wall :=
        ⟨hτ₁_W₀, hτ₁_src, by change φ_q q₀ _ ∈ Metric.ball 0 (R_q q₀); rw [hφ_τ₁, Metric.mem_ball, dist_zero_right]; linarith [norm_nonneg y₁]⟩
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
        (hflow_cont.continuousAt.eventually (hUwall_open.mem_nhds hτ₁_Uwall))
      obtain ⟨χ_loc, W_loc, K_loc, hWloc_open, hτ₁_Wloc, hWloc_K, hKloc_cpt, hKloc_sub, hχloc_sm, _, hχloc_one, hχloc_van⟩ :=
        exists_smooth_bump_on_compact_in_open (n := 5) isCompact_singleton hUwall_open
          (Set.singleton_subset_iff.mpr hτ₁_Uwall)
      let H_glob : CappedInterior U → ℝ := fun z =>
        if z ∈ (φ_q q₀).source then χ_loc z * morseHyperbolicProd k 5 (φ_q q₀ z) else 0
      have hHglob_eq : ∀ z ∈ W_loc, H_glob z = morseHyperbolicProd k 5 (φ_q q₀ z) := fun z hz => by
        have hzU : z ∈ U_wall := hKloc_sub (hWloc_K hz)
        simp only [H_glob, hzU.2.1, ↓reduceIte, hχloc_one z hz, one_mul]
      have hHglob_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ H_glob := by
        intro z
        by_cases hzK : z ∈ K_loc
        · have hzsrc : z ∈ (φ_q q₀).source := (hKloc_sub hzK).2.1
          have hev : H_glob =ᶠ[𝓝 z] fun w => χ_loc w * morseHyperbolicProd k 5 (φ_q q₀ w) := by
            filter_upwards [(φ_q q₀).open_source.mem_nhds hzsrc] with w hw; simp [H_glob, hw]
          exact ((hχloc_sm z).mul ((contDiff_morseHyperbolicProd k 5).contMDiff.contMDiffAt.comp z
            ((hφq_sm q₀).contMDiffAt ((φ_q q₀).open_source.mem_nhds hzsrc)))).congr_of_eventuallyEq hev
        · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
          filter_upwards [hKloc_cpt.isClosed.isOpen_compl.mem_nhds hzK] with w hw
          dsimp only [H_glob]; split_ifs <;> simp [hχloc_van w hw]
      obtain ⟨ε₂, hε₂_pos, hε₂_sub⟩ := Metric.mem_nhds_iff.mp
        (hflow_cont.continuousAt.eventually ((hUwall_open.inter hWloc_open).mem_nhds ⟨hτ₁_Uwall, hτ₁_Wloc rfl⟩))
      have hH_const : ∀ u ∈ Metric.ball τ₁ ε₂, H_glob (Φ_dn u x) = H_glob (Φ_dn τ₁ x) := by
        intro u hu
        have hd0 : ∀ v ∈ Metric.ball τ₁ ε₂, HasDerivAt (fun s => H_glob (Φ_dn s x)) 0 v := fun v hv => by
          have hvM := hε₂_sub hv
          have hev : H_glob =ᶠ[𝓝 (Φ_dn v x)] fun z => morseHyperbolicProd k 5 (φ_q q₀ z) := by
            filter_upwards [hWloc_open.mem_nhds hvM.2] with z hz; exact hHglob_eq z hz
          have hlie0 : X_dn.lieDeriv H_glob (Φ_dn v x) = 0 := by
            change mfderivReal 5 H_glob (Φ_dn v x) (X_dn.toFun (Φ_dn v x)) = 0
            rw [mfderivReal_congr_of_eventuallyEq hev, hXdn_col q₀ _ hvM.1.1, map_smul, smul_eq_mul,
              hXmq_inv q₀ _ hvM.1.2.1, mul_zero]
          simpa [hlie0] using hΦ_deriv H_glob hHglob_sm v x
        exact Convex.is_const_of_fderivWithin_eq_zero (f := fun s => H_glob (Φ_dn s x)) (convex_ball τ₁ ε₂)
          (fun v hv => (hd0 v hv).differentiableAt.differentiableWithinAt)
          (fun v hv => by rw [fderivWithin_of_isOpen Metric.isOpen_ball hv, (hd0 v hv).hasFDerivAt.fderiv]; ext; simp)
          hu (Metric.mem_ball_self hε₂_pos)
      let τ' : ℝ := min 0 (τ₁ + min (min (ε / 2) (ε₂ / 2)) h_j)
      have hτ'_gt : τ₁ < τ' := lt_min hτ₁_neg (by linarith [lt_min (lt_min (half_pos hε_pos) (half_pos hε₂_pos)) hhj_pos])
      have hτ'_Icc : τ' ∈ Set.Icc τ₁ 0 := ⟨hτ'_gt.le, min_le_left _ _⟩
      have hτ'_ball₂ : τ' ∈ Metric.ball τ₁ ε₂ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        have h1 : min (min (ε / 2) (ε₂ / 2)) h_j ≤ ε₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
        linarith [min_le_right 0 (τ₁ + min (min (ε / 2) (ε₂ / 2)) h_j)]
      have hτ'_M := hε₂_sub hτ'_ball₂
      have hH_eq : morseHyperbolicProd k 5 (φ_q q₀ (Φ_dn τ' x)) = morseHyperbolicProd k 5 y₁ := by
        rw [← hHglob_eq _ hτ'_M.2, hH_const τ' hτ'_ball₂, hHglob_eq _ (hτ₁_Wloc rfl), hφ_τ₁]
      have hτ'_q : |morseQuad k 5 (φ_q q₀ (Φ_dn τ' x))| ≤ h_j := by
        have h1 := hquad_q q₀ (φ_q q₀ (Φ_dn τ' x)) ((φ_q q₀).map_source hτ'_M.1.2.1)
        rw [(φ_q q₀).left_inv hτ'_M.1.2.1, hlin_Icc τ' hτ'_Icc, hfx_eq] at h1
        have hmq : morseQuad k 5 (φ_q q₀ (Φ_dn τ' x)) = h_j + τ' := by linarith
        rw [hmq, abs_le]; exact ⟨by linarith [(abs_le.mp hy₁_q).1], by linarith [hτ'_Icc.2]⟩
      have hτ'_Ccl : Φ_dn τ' x ∈ C_cl :=
        Set.mem_iUnion.mpr ⟨q₀, φ_q q₀ (Φ_dn τ' x),
          ⟨(by simpa [Metric.mem_ball, dist_zero_right] using hτ'_M.1.2.2 : ‖φ_q q₀ (Φ_dn τ' x)‖ < R_q q₀).le,
            hτ'_q, by rw [hH_eq]; exact hy₁_h⟩,
          (φ_q q₀).left_inv hτ'_M.1.2.1⟩
      exact not_lt_of_ge (hτ₁_max ⟨⟨hτ₁_S.1.1.trans hτ'_gt.le, hτ'_Icc.2⟩, hτ'_Ccl⟩) hτ'_gt
  exact wall_window_trapping_backward_avoiding hr_int hslab_mono hδ_pos hg hΦ0 hΦ_add hΦ_sm hΦ_deriv
    hWdn_open hXdn_g hXdn_walls hK_sub_W hx_win (by linarith) hT_le0 hT_lo
    (fun τ hτ hmem => hno_hit τ hτ (hCop_sub_Ccl hmem))

set_option maxHeartbeats 1200000 in
omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- **Multi-Core Same-Height Wall-Trapped Downward Tube & Global Gradient Update (`1 ≤ k ≤ 4`)**:
Given `p_i ∈ O1` of index `k ∈ {1, 2, 3, 4}`, a lower level `c < g p_i`, and a finite injective
family `Q : Fin r → CappedInterior U` in `O5` ALL at height `c` and index `k` (with every critical
point in `B5 ∩ [a₀ - η, b₀ + η]` either at height `g p_i` or in `range Q`), constructs a compactly
supported gradient modification `(X_new, K_x)` and Milnor trajectory tube `(T_r, ρ)` inside `O5`
containing `p_i` and disjoint from EVERY other critical point `w ≠ p_i`! -/
theorem exists_wall_trapped_multi_sameHeight_tube_A5
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ j : ℕ, slabCut j + 1 / 4 ≤ slabCut (j + 1))
    (hδ_pos : ∀ j : ℕ, 0 < δ_wall j)
    (hδ_le : ∀ j : ℕ, δ_wall j ≤ 1 / 16)
    {F : CappedCylinder U → ℝ} {g : CappedInterior U → ℝ} {A_bot B_top : ℝ}
    (hF_cont : Continuous F)
    (hF_bot : ∀ x : P, F (cappedBottom U x) ≤ A_bot ∨ B_top ≤ F (cappedBottom U x))
    (hF_top : ∀ u : U, F (cappedTop U u) ≤ A_bot ∨ B_top ≤ F (cappedTop U u))
    (hFg : ∀ w : CappedInterior U, F w.1 = g w)
    (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {s : Bool} {X : SmoothVectorField 5 (CappedInterior U)}
    (hX_nn : ∀ w, 0 ≤ X.lieDeriv g w)
    (hX_pos : ∀ w, 0 < X.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w)
    (hX_walls : HasAlternatingWallSigns r_sm slabCut δ_wall s X)
    {lo₀ : Option ℕ} {hi₀ : ℕ}
    {k : ℕ} (hk_pos : 1 ≤ k) (hk_le4 : k ≤ 4)
    {p_i : CappedInterior U}
    (hpi_win : p_i ∈ openWallWindow r_sm slabCut lo₀ hi₀)
    (hpi_no_wall : ∀ j : ℕ, δ_wall j < |r_sm p_i.1 - slabCut j|)
    {φ_i : OpenPartialHomeomorph (CappedInterior U) (Euc 5)}
    (hpi_src : p_i ∈ φ_i.source) (hφip : φ_i p_i = 0)
    (hφi_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ_i φ_i.source)
    (hφis_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ_i.symm φ_i.target)
    (hquad_i : ∀ y ∈ φ_i.target, g (φ_i.symm y) = g p_i + morseQuad k 5 y)
    {c : ℝ} (hc_lt : c < g p_i)
    {r : ℕ} {Q : Fin r → CappedInterior U}
    (hQ_inj : Function.Injective Q)
    (hQ_O5 : ∀ q, Q q ∈ openWallWindow r_sm slabCut (expandLo (expandLo lo₀)) (hi₀ + 2))
    (hQ_no_wall : ∀ q, ∀ j : ℕ, δ_wall j < |r_sm (Q q).1 - slabCut j|)
    (hQ_lvl : ∀ q, g (Q q) = c)
    {φ_q : Fin r → OpenPartialHomeomorph (CappedInterior U) (Euc 5)}
    (hQq_src : ∀ q, Q q ∈ (φ_q q).source) (hφqp : ∀ q, φ_q q (Q q) = 0)
    (hφq_sm : ∀ q, ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ (φ_q q) (φ_q q).source)
    (hφqs_sm : ∀ q, ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ (φ_q q).symm (φ_q q).target)
    (hquad_q : ∀ q, ∀ y ∈ (φ_q q).target, g ((φ_q q).symm y) = c + morseQuad k 5 y)
    {a₀ b₀ η : ℝ} (hη_pos : 0 < η) (ha₀_lt : a₀ < c) (hb₀_gt : g p_i < b₀)
    (hAbot_lt : A_bot < a₀ - η) (hb₀_Btop : b₀ + η < B_top)
    (hB5_fin : ({w : CappedInterior U | IsCriticalPt 5 g w} ∩
      closedWallWindow r_sm slabCut (expandLo (expandLo lo₀)) (hi₀ + 2)).Finite)
    (honly_crit : ∀ w ∈ closedWallWindow r_sm slabCut (expandLo (expandLo lo₀)) (hi₀ + 2),
      a₀ - η ≤ g w → g w ≤ b₀ + η → IsCriticalPt 5 g w → g w = g p_i ∨ ∃ q : Fin r, w = Q q) :
    ∃ (X_new : SmoothVectorField 5 (CappedInterior U)) (K_x T_r : Set (CappedInterior U))
      (ρ : CappedInterior U → ℝ),
      IsCompact K_x ∧
      K_x ⊆ openWallWindow r_sm slabCut (expandLo (expandLo lo₀)) (hi₀ + 2) ∧
      (∀ w ∉ K_x, X_new.toFun w = X.toFun w) ∧
      (∀ w, 0 ≤ X_new.lieDeriv g w) ∧
      (∀ w, 0 < X_new.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w) ∧
      HasAlternatingWallSigns r_sm slabCut δ_wall s X_new ∧
      IsCompact T_r ∧
      T_r ⊆ openWallWindow r_sm slabCut (expandLo (expandLo lo₀)) (hi₀ + 2) ∧
      T_r ⊆ {w | a₀ - η ≤ g w ∧ g w ≤ b₀ + η} ∧
      p_i ∈ T_r ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 g w → w ≠ p_i → w ∉ T_r) ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ ∧
      (∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ w ∉ T_r, ρ w = 0) ∧
      (ρ =ᶠ[𝓝 p_i] fun _ => (1 : ℝ)) ∧
      (∀ w ∈ T_r, g w ∈ Set.Ioo a₀ b₀ → X_new.lieDeriv ρ w = 0) := by
  classical
  have hslab_mono : StrictMono slabCut := strictMono_nat_of_lt_succ fun j => by linarith [hslab_step j]
  have hk_le5 : k ≤ 5 := by omega
  let O1 : Set (CappedInterior U) := openWallWindow r_sm slabCut lo₀ hi₀
  let O3 : Set (CappedInterior U) := openWallWindow r_sm slabCut (expandLo lo₀) (hi₀ + 1)
  let B3 : Set (CappedInterior U) := closedWallWindow r_sm slabCut (expandLo lo₀) (hi₀ + 1)
  let O5 : Set (CappedInterior U) := openWallWindow r_sm slabCut (expandLo (expandLo lo₀)) (hi₀ + 2)
  let B5 : Set (CappedInterior U) := closedWallWindow r_sm slabCut (expandLo (expandLo lo₀)) (hi₀ + 2)
  have hO1_open : IsOpen O1 := isOpen_openWallWindow_int hr_int.continuous slabCut _ _
  have hO3_open : IsOpen O3 := isOpen_openWallWindow_int hr_int.continuous slabCut _ _
  have hO5_open : IsOpen O5 := isOpen_openWallWindow_int hr_int.continuous slabCut _ _
  have hB3_closed : IsClosed B3 := isClosed_closedWallWindow hr_cont slabCut _ _
  have hO1_O3 : O1 ⊆ O3 := openWallWindow_subset_expand r_sm hslab_mono _ _
  have hO3_O5 : O3 ⊆ O5 := openWallWindow_subset_expand r_sm hslab_mono _ _
  have hB3_B5 : B3 ⊆ B5 := fun w hw => by
    cases lo₀ with
    | none => exact le_trans hw (hslab_mono (by omega : hi₀ + 1 < hi₀ + 2)).le
    | some k0 =>
      cases k0 with
      | zero => exact le_trans hw (hslab_mono (by omega : hi₀ + 1 < hi₀ + 2)).le
      | succ j =>
        cases j with
        | zero => exact le_trans hw.2 (hslab_mono (by omega : hi₀ + 1 < hi₀ + 2)).le
        | succ m =>
          exact ⟨le_trans (hslab_mono (by omega : m < m + 1)).le hw.1,
            le_trans hw.2 (hslab_mono (by omega : hi₀ + 1 < hi₀ + 2)).le⟩
  have hQ_ne_pi : ∀ q : Fin r, p_i ≠ Q q := fun q h => by
    have h1 := hQ_lvl q; rw [← h] at h1; linarith
  -- Pairwise disjoint open neighborhoods `U_i0` (avoiding all other critical points in `B5`) and `U_q0 q`!
  obtain ⟨U_i0, U_q0, hUi0_open, hpi_Ui0, hUi0_avoid, hUq0_open, hQq_Uq0, hUiq_disj, hUqq_disj⟩ :=
    exists_pairwise_disjoint_nhds_fin_A5 hQ_inj hQ_ne_pi hB5_fin.toFinset
  -- For each `q`, place its target open window inside `O3` if `Q q ∈ O3`, else inside `O5 \ B3` (disjoint from `O3`!).
  let W_tgt_q : Fin r → Set (CappedInterior U) := fun q =>
    if Q q ∈ O3 then O3 ∩ U_q0 q else (O5 \ B3) ∩ U_q0 q
  have hWtgt_open : ∀ q, IsOpen (W_tgt_q q) := fun q => by
    dsimp only [W_tgt_q]; split_ifs
    · exact hO3_open.inter (hUq0_open q)
    · exact (hO5_open.sdiff hB3_closed).inter (hUq0_open q)
  have hQq_Wtgt : ∀ q, Q q ∈ W_tgt_q q := fun q => by
    dsimp only [W_tgt_q]; split_ifs with hO3
    · exact ⟨hO3, hQq_Uq0 q⟩
    · refine ⟨⟨hQ_O5 q, ?_⟩, hQq_Uq0 q⟩
      intro hB3; apply hO3
      cases hlo : expandLo lo₀ with
      | none =>
        have hle : r_sm (Q q).1 ≤ slabCut (hi₀ + 1) := by simpa [B3, closedWallWindow, hlo] using hB3
        have hne : r_sm (Q q).1 ≠ slabCut (hi₀ + 1) := fun heq => by
          have := hQ_no_wall q (hi₀ + 1); rw [heq, sub_self, abs_zero] at this; linarith [hδ_pos (hi₀ + 1)]
        simpa [O3, openWallWindow, hlo] using lt_of_le_of_ne hle hne
      | some j0 =>
        have hle : slabCut j0 ≤ r_sm (Q q).1 ∧ r_sm (Q q).1 ≤ slabCut (hi₀ + 1) := by
          simpa [B3, closedWallWindow, hlo] using hB3
        have hne1 : r_sm (Q q).1 ≠ slabCut j0 := fun heq => by
          have := hQ_no_wall q j0; rw [heq, sub_self, abs_zero] at this; linarith [hδ_pos j0]
        have hne2 : r_sm (Q q).1 ≠ slabCut (hi₀ + 1) := fun heq => by
          have := hQ_no_wall q (hi₀ + 1); rw [heq, sub_self, abs_zero] at this; linarith [hδ_pos (hi₀ + 1)]
        simpa [O3, openWallWindow, hlo] using ⟨lt_of_le_of_ne hle.1 hne1.symm, lt_of_le_of_ne hle.2 hne2⟩
  -- Wall-free Morse balls `B_i ⊆ O1 ∩ U_i0` and `B_q q ⊆ W_tgt_q q`.
  obtain ⟨R_i, hRi_pos, hcbRi, hBi_sub, hBi_nw⟩ :=
    exists_wall_free_chart_ball_5d hr_int hslab_step hδ_le hpi_src hφip (hO1_open.inter hUi0_open)
      ⟨hpi_win, hpi_Ui0⟩ hpi_no_wall
  have hBq_ex : ∀ q : Fin r, ∃ R_q : ℝ, 0 < R_q ∧
      Metric.closedBall (0 : Euc 5) R_q ⊆ (φ_q q).target ∧
      (φ_q q).symm '' Metric.closedBall (0 : Euc 5) R_q ⊆ W_tgt_q q ∧
      ∀ (j : ℕ) (w : CappedInterior U), w ∈ (φ_q q).symm '' Metric.closedBall (0 : Euc 5) R_q →
        δ_wall j < |r_sm w.1 - slabCut j| := fun q =>
    exists_wall_free_chart_ball_5d hr_int hslab_step hδ_le (hQq_src q) (hφqp q)
      (hWtgt_open q) (hQq_Wtgt q) (hQ_no_wall q)
  choose R_q hRq_pos hcbRq hBq_sub hBq_nw using hBq_ex
  have hBq_Uq0 : ∀ q, (φ_q q).symm '' Metric.closedBall (0 : Euc 5) (R_q q) ⊆ U_q0 q := fun q =>
    (hBq_sub q).trans (by dsimp only [W_tgt_q]; split_ifs <;> exact Set.inter_subset_right)
  have hBq_O5 : ∀ q, (φ_q q).symm '' Metric.closedBall (0 : Euc 5) (R_q q) ⊆ O5 := fun q =>
    (hBq_sub q).trans (by
      dsimp only [W_tgt_q]; split_ifs
      · exact Set.inter_subset_left.trans hO3_O5
      · exact Set.inter_subset_left.trans Set.sdiff_subset)
  have hBq_O3_of : ∀ q, Q q ∈ O3 → (φ_q q).symm '' Metric.closedBall (0 : Euc 5) (R_q q) ⊆ O3 := fun q hq =>
    (hBq_sub q).trans (by dsimp only [W_tgt_q]; simp only [hq, ↓reduceIte]; exact Set.inter_subset_left)
  have hBq_disj_O3_of : ∀ q, Q q ∉ O3 →
      Disjoint ((φ_q q).symm '' Metric.closedBall (0 : Euc 5) (R_q q)) O3 := fun q hq => by
    rw [Set.disjoint_left]; intro z hzB hzO3
    have hzW : z ∈ (O5 \ B3) ∩ U_q0 q := by simpa [W_tgt_q, hq] using hBq_sub q hzB
    exact hzW.1.2 (openWallWindow_subset_closed _ _ _ _ hzO3)
  have hBi_Bq_disj : ∀ q, Disjoint (φ_i.symm '' Metric.closedBall (0 : Euc 5) R_i)
      ((φ_q q).symm '' Metric.closedBall (0 : Euc 5) (R_q q)) := fun q =>
    (hUiq_disj q).mono (hBi_sub.trans Set.inter_subset_right) (hBq_Uq0 q)
  have hBq_Bq_disj : ∀ q₁ q₂ : Fin r, q₁ ≠ q₂ →
      Disjoint ((φ_q q₁).symm '' Metric.closedBall (0 : Euc 5) (R_q q₁))
        ((φ_q q₂).symm '' Metric.closedBall (0 : Euc 5) (R_q q₂)) := fun q₁ q₂ hne =>
    (hUqq_disj q₁ q₂ hne).mono (hBq_Uq0 q₁) (hBq_Uq0 q₂)
  -- Criticality of `p_i` and all `Q q`.
  have hpi_crit : IsCriticalPt 5 g p_i := by
    rw [isCriticalPt_iff_chart (mem_maximalAtlas_of_contMDiffOn φ_i hφi_sm hφis_sm) hpi_src ((hg p_i).of_le (by norm_num))]
    have hev : g ∘ φ_i.symm =ᶠ[𝓝 (φ_i p_i)] fun z => g p_i + (posNormSq k 5 z - negNormSq k 5 z) := by
      filter_upwards [φ_i.open_target.mem_nhds (φ_i.map_source hpi_src)] with z hz
      rw [← morseQuad_eq_pos_sub_neg]; exact hquad_i z hz
    rw [hev.fderiv_eq, hφip]
    have hd := ((hasFDerivAt_posNormSq k 5 (0 : Euc 5)).sub (hasFDerivAt_negNormSq k 5 (0 : Euc 5))).const_add (g p_i)
    have h0 : (∑ i ∈ Finset.filter (fun j : Fin 5 => k ≤ j.1) Finset.univ, (2 * (0 : Euc 5) i) • EuclideanSpace.proj (𝕜 := ℝ) i) -
        (∑ i ∈ Finset.filter (fun j : Fin 5 => j.1 < k) Finset.univ, (2 * (0 : Euc 5) i) • EuclideanSpace.proj (𝕜 := ℝ) i) =
        (0 : Euc 5 →L[ℝ] ℝ) := by simp
    rw [h0] at hd; exact hd.fderiv
  have hQq_crit : ∀ q, IsCriticalPt 5 g (Q q) := fun q => by
    rw [isCriticalPt_iff_chart (mem_maximalAtlas_of_contMDiffOn (φ_q q) (hφq_sm q) (hφqs_sm q)) (hQq_src q) ((hg (Q q)).of_le (by norm_num))]
    have hev : g ∘ (φ_q q).symm =ᶠ[𝓝 (φ_q q (Q q))] fun z => c + (posNormSq k 5 z - negNormSq k 5 z) := by
      filter_upwards [(φ_q q).open_target.mem_nhds ((φ_q q).map_source (hQq_src q))] with z hz
      rw [← morseQuad_eq_pos_sub_neg]; exact hquad_q q z hz
    rw [hev.fderiv_eq, hφqp q]
    have hd := ((hasFDerivAt_posNormSq k 5 (0 : Euc 5)).sub (hasFDerivAt_negNormSq k 5 (0 : Euc 5))).const_add c
    have h0 : (∑ i ∈ Finset.filter (fun j : Fin 5 => k ≤ j.1) Finset.univ, (2 * (0 : Euc 5) i) • EuclideanSpace.proj (𝕜 := ℝ) i) -
        (∑ i ∈ Finset.filter (fun j : Fin 5 => j.1 < k) Finset.univ, (2 * (0 : Euc 5) i) • EuclideanSpace.proj (𝕜 := ℝ) i) =
        (0 : Euc 5 →L[ℝ] ℝ) := by simp
    rw [h0] at hd; exact hd.fderiv
  -- Step 1: Blend `X` with `X_morse_i` on `B_i` and `X_morse_q q` on each `B_q q` into `X_a`!
  obtain ⟨X_morse_i, χ_mi, _, _, _, hχmi_one, hXmi_nn, hXmi_lie, _, hXmi_cv, hXmi_inv⟩ :=
    exists_morse_chart_vf_5d hg hpi_src hφip hφi_sm hφis_sm hquad_i hRi_pos hcbRi
  have hXmq_ex : ∀ q : Fin r, ∃ (X_mq : SmoothVectorField 5 (CappedInterior U)) (χ_mq : CappedInterior U → ℝ),
      (∀ w ∈ (φ_q q).symm '' Metric.closedBall (0 : Euc 5) (9 * R_q q / 10), χ_mq w = 1) ∧
      (∀ w, 0 ≤ X_mq.lieDeriv g w) ∧
      (∀ w ∈ (φ_q q).source, X_mq.lieDeriv g w = χ_mq w * (2 * ‖φ_q q w‖ ^ 2)) ∧
      (∀ (h : Euc 5 → ℝ), ContDiff ℝ ∞ h →
        (∀ y : Euc 5, fderiv ℝ h y (morseGradVec k 5 y) = 0) →
        ∀ w ∈ (φ_q q).source, mfderivReal 5 (fun z => h (φ_q q z)) w (X_mq.toFun w) = 0) := fun q => by
    obtain ⟨X_mq, χ_mq, _, _, _, h1, h2, h3, _, _, h4⟩ :=
      exists_morse_chart_vf_5d hg (hQq_src q) (hφqp q) (hφq_sm q) (hφqs_sm q)
        (fun y hy => by rw [hQ_lvl q]; exact hquad_q q y hy) (hRq_pos q) (hcbRq q)
    exact ⟨X_mq, χ_mq, h1, h2, h3, h4⟩
  choose X_morse_q χ_mq hχmq_one hXmq_nn hXmq_lie hXmq_inv using hXmq_ex
  obtain ⟨χ_bi, hχbi_sm, hχbi_Icc, hχbi_one, hχbi_van, hKbi_cpt, _⟩ :=
    chartBump φ_i hφi_sm (0 : Euc 5) (r₁ := 85 * R_i / 100) (r₂ := 9 * R_i / 10)
      (by positivity) (by linarith) ((Metric.closedBall_subset_closedBall (by linarith)).trans hcbRi)
  have hχbq_ex : ∀ q : Fin r, ∃ χ_bq : CappedInterior U → ℝ,
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ χ_bq ∧
      (∀ w, χ_bq w ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ w ∈ (φ_q q).symm '' Metric.closedBall (0 : Euc 5) (85 * R_q q / 100), χ_bq w = 1) ∧
      (∀ w ∉ (φ_q q).symm '' Metric.closedBall (0 : Euc 5) (9 * R_q q / 10), χ_bq w = 0) ∧
      IsCompact ((φ_q q).symm '' Metric.closedBall (0 : Euc 5) (9 * R_q q / 10)) := fun q => by
    obtain ⟨χ_bq, h1, h2, h3, h4, h5, _⟩ :=
      chartBump (φ_q q) (hφq_sm q) (0 : Euc 5) (r₁ := 85 * R_q q / 100) (r₂ := 9 * R_q q / 10)
        (by have := hRq_pos q; positivity) (by linarith [hRq_pos q])
        ((Metric.closedBall_subset_closedBall (by linarith [hRq_pos q])).trans (hcbRq q))
    exact ⟨χ_bq, h1, h2, h3, h4, h5⟩
  choose χ_bq hχbq_sm hχbq_Icc hχbq_one hχbq_van hKbq_cpt using hχbq_ex
  let K_bi : Set (CappedInterior U) := φ_i.symm '' Metric.closedBall (0 : Euc 5) (9 * R_i / 10)
  let K_bq : Fin r → Set (CappedInterior U) := fun q =>
    (φ_q q).symm '' Metric.closedBall (0 : Euc 5) (9 * R_q q / 10)
  let K_a : Set (CappedInterior U) := K_bi ∪ ⋃ q : Fin r, K_bq q
  have hKa_cpt : IsCompact K_a := hKbi_cpt.union (isCompact_iUnion hKbq_cpt)
  have hKbi_Bi : K_bi ⊆ φ_i.symm '' Metric.closedBall (0 : Euc 5) R_i :=
    Set.image_mono (Metric.closedBall_subset_closedBall (by linarith))
  have hKbq_Bq : ∀ q, K_bq q ⊆ (φ_q q).symm '' Metric.closedBall (0 : Euc 5) (R_q q) := fun q =>
    Set.image_mono (Metric.closedBall_subset_closedBall (by linarith [hRq_pos q]))
  have hKbi_O1 : K_bi ⊆ O1 := hKbi_Bi.trans (hBi_sub.trans Set.inter_subset_left)
  have hKbq_O5 : ∀ q, K_bq q ⊆ O5 := fun q => (hKbq_Bq q).trans (hBq_O5 q)
  have hKa_O5 : K_a ⊆ O5 :=
    Set.union_subset (hKbi_O1.trans (hO1_O3.trans hO3_O5)) (Set.iUnion_subset hKbq_O5)
  have hKa_nw : ∀ (j : ℕ) (w : CappedInterior U), w ∈ K_a → δ_wall j < |r_sm w.1 - slabCut j| := by
    rintro j w (hw | hw)
    · exact hBi_nw j w (hKbi_Bi hw)
    · rcases Set.mem_iUnion.mp hw with ⟨q, hq⟩
      exact hBq_nw q j w (hKbq_Bq q hq)
  have hKbi_Kbq_disj : ∀ q, Disjoint K_bi (K_bq q) := fun q =>
    (hBi_Bq_disj q).mono hKbi_Bi (hKbq_Bq q)
  have hKbq_Kbq_disj : ∀ q₁ q₂ : Fin r, q₁ ≠ q₂ → Disjoint (K_bq q₁) (K_bq q₂) := fun q₁ q₂ hne =>
    (hBq_Bq_disj q₁ q₂ hne).mono (hKbq_Bq q₁) (hKbq_Bq q₂)
  let sumχ : CappedInterior U → ℝ := fun w => ∑ q : Fin r, χ_bq q w
  have hsumχ_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ sumχ := contMDiff_finSum_A5 hχbq_sm
  let sumXmq : SmoothVectorField 5 (CappedInterior U) :=
    finSumVF_A5 (fun q => (X_morse_q q).smul (χ_bq q) (hχbq_sm q))
  let X_a : SmoothVectorField 5 (CappedInterior U) :=
    ((X.smul (fun w => 1 - χ_bi w - sumχ w) ((contMDiff_const.sub hχbi_sm).sub hsumχ_sm)).add
      (X_morse_i.smul χ_bi hχbi_sm)).add sumXmq
  have hXa_toFun : ∀ w, X_a.toFun w =
      ((1 - χ_bi w - sumχ w) • X.toFun w + χ_bi w • X_morse_i.toFun w) +
        ∑ q : Fin r, χ_bq q w • (X_morse_q q).toFun w := fun w => by
    change ((1 - χ_bi w - sumχ w) • X.toFun w + χ_bi w • X_morse_i.toFun w) + sumXmq.toFun w = _
    rw [finSumVF_A5_toFun]; rfl
  have hXa_out : ∀ w ∉ K_a, X_a.toFun w = X.toFun w := fun w hw => by
    have h1 : χ_bi w = 0 := hχbi_van w (fun h => hw (Or.inl h))
    have h2 : ∀ q : Fin r, χ_bq q w = 0 := fun q =>
      hχbq_van q w (fun h => hw (Or.inr (Set.mem_iUnion.mpr ⟨q, h⟩)))
    have hsum0 : sumχ w = 0 := Finset.sum_eq_zero fun q _ => h2 q
    rw [hXa_toFun w, h1, hsum0]
    have hv0 : (∑ q : Fin r, χ_bq q w • (X_morse_q q).toFun w) = 0 :=
      Finset.sum_eq_zero fun q _ => by rw [h2 q, zero_smul]
    rw [hv0]; simp
  have hXa_eq_mi : ∀ w ∈ φ_i.symm '' Metric.closedBall (0 : Euc 5) (85 * R_i / 100),
      X_a.toFun w = X_morse_i.toFun w := fun w hw => by
    have h1 : χ_bi w = 1 := hχbi_one w hw
    have hw_bi : w ∈ K_bi := Set.image_mono (Metric.closedBall_subset_closedBall (by linarith)) hw
    have h2 : ∀ q : Fin r, χ_bq q w = 0 := fun q =>
      hχbq_van q w (Set.disjoint_left.mp (hKbi_Kbq_disj q) hw_bi)
    have hsum0 : sumχ w = 0 := Finset.sum_eq_zero fun q _ => h2 q
    rw [hXa_toFun w, h1, hsum0]
    have hv0 : (∑ q : Fin r, χ_bq q w • (X_morse_q q).toFun w) = 0 :=
      Finset.sum_eq_zero fun q _ => by rw [h2 q, zero_smul]
    rw [hv0]; simp
  have hXa_eq_mq : ∀ q, ∀ w ∈ (φ_q q).symm '' Metric.closedBall (0 : Euc 5) (85 * R_q q / 100),
      X_a.toFun w = (X_morse_q q).toFun w := fun q w hw => by
    have h1 : χ_bq q w = 1 := hχbq_one q w hw
    have hw_bq : w ∈ K_bq q := Set.image_mono (Metric.closedBall_subset_closedBall (by linarith [hRq_pos q])) hw
    have hbi0 : χ_bi w = 0 := hχbi_van w (Set.disjoint_right.mp (hKbi_Kbq_disj q) hw_bq)
    have hother0 : ∀ q' : Fin r, q' ≠ q → χ_bq q' w = 0 := fun q' hne =>
      hχbq_van q' w (Set.disjoint_left.mp (hKbq_Kbq_disj q q' hne.symm) hw_bq)
    have hsum1 : sumχ w = 1 := by
      dsimp only [sumχ]
      rw [Finset.sum_eq_single q (fun q' _ hne => hother0 q' hne) (fun h => (h (Finset.mem_univ q)).elim), h1]
    have hv : (∑ q' : Fin r, χ_bq q' w • (X_morse_q q').toFun w) = (X_morse_q q).toFun w := by
      rw [Finset.sum_eq_single q (fun q' _ hne => by rw [hother0 q' hne, zero_smul])
        (fun h => (h (Finset.mem_univ q)).elim), h1, one_smul]
    rw [hXa_toFun w, hbi0, hsum1, hv]; simp
  have hXa_lie : ∀ w, X_a.lieDeriv g w =
      (1 - χ_bi w - sumχ w) * X.lieDeriv g w + χ_bi w * X_morse_i.lieDeriv g w +
        ∑ q : Fin r, χ_bq q w * (X_morse_q q).lieDeriv g w := fun w => by
    dsimp only [X_a, sumXmq]
    rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_add,
      SmoothVectorField.lieDeriv_smul, SmoothVectorField.lieDeriv_smul, finSumVF_A5_lieDeriv]
    congr 1; exact Finset.sum_congr rfl fun q _ => SmoothVectorField.lieDeriv_smul _ _ _ _ _
  have hχ_sum_le : ∀ w, χ_bi w + sumχ w ≤ 1 := fun w => by
    by_cases h1 : w ∈ K_bi
    · have h0 : sumχ w = 0 := Finset.sum_eq_zero fun q _ =>
        hχbq_van q w (Set.disjoint_left.mp (hKbi_Kbq_disj q) h1)
      rw [h0, add_zero]; exact (hχbi_Icc w).2
    · rw [hχbi_van w h1, zero_add]
      by_cases h2 : ∃ q₀ : Fin r, w ∈ K_bq q₀
      · rcases h2 with ⟨q₀, hq₀⟩
        have hEq : sumχ w = χ_bq q₀ w :=
          Finset.sum_eq_single q₀
            (fun q' _ hne => hχbq_van q' w (Set.disjoint_left.mp (hKbq_Kbq_disj q₀ q' hne.symm) hq₀))
            (fun h => (h (Finset.mem_univ q₀)).elim)
        rw [hEq]; exact (hχbq_Icc q₀ w).2
      · push Not at h2
        have h0 : sumχ w = 0 := Finset.sum_eq_zero fun q _ => hχbq_van q w (h2 q)
        rw [h0]; norm_num
  have hXa_nn : ∀ w, 0 ≤ X_a.lieDeriv g w := fun w => by
    rw [hXa_lie w]
    exact add_nonneg (add_nonneg (mul_nonneg (by linarith [hχ_sum_le w]) (hX_nn w))
      (mul_nonneg (hχbi_Icc w).1 (hXmi_nn w)))
      (Finset.sum_nonneg fun q _ => mul_nonneg (hχbq_Icc q w).1 (hXmq_nn q w))
  have hXa_pos : ∀ w, 0 < X_a.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w := by
    intro w; constructor
    · intro hp hc; rw [← mfderivReal_eq_zero_iff 5] at hc
      have h0 : X_a.lieDeriv g w = 0 := by change mfderivReal 5 g w (X_a.toFun w) = 0; rw [hc]; rfl
      linarith
    · intro hreg
      have hXp := (hX_pos w).mpr hreg
      rw [hXa_lie w]
      by_cases h1 : χ_bi w ≠ 0
      · have hw_bi : w ∈ K_bi := by by_contra hnot; exact h1 (hχbi_van w hnot)
        rcases hw_bi with ⟨y, hy9, rfl⟩
        have hyt : y ∈ φ_i.target := hcbRi (Metric.closedBall_subset_closedBall (by linarith) hy9)
        have hne : φ_i.symm y ≠ p_i := fun hEq => hreg (hEq ▸ hpi_crit)
        have hy0 : y ≠ 0 := fun h0 => hne (by rw [h0, ← hφip, φ_i.left_inv hpi_src])
        have hXmi_p : 0 < X_morse_i.lieDeriv g (φ_i.symm y) := by
          rw [hXmi_lie _ (φ_i.map_target hyt), hχmi_one _ ⟨y, hy9, rfl⟩, one_mul, φ_i.right_inv hyt]
          have : 0 < ‖y‖ := norm_pos_iff.mpr hy0; positivity
        have hχp : 0 < χ_bi (φ_i.symm y) := lt_of_le_of_ne (hχbi_Icc _).1 (Ne.symm h1)
        have hnn1 : 0 ≤ (1 - χ_bi (φ_i.symm y) - sumχ (φ_i.symm y)) * X.lieDeriv g (φ_i.symm y) :=
          mul_nonneg (by linarith [hχ_sum_le (φ_i.symm y)]) hXp.le
        have hnn2 : 0 ≤ ∑ q : Fin r, χ_bq q (φ_i.symm y) * (X_morse_q q).lieDeriv g (φ_i.symm y) :=
          Finset.sum_nonneg fun q _ => mul_nonneg (hχbq_Icc q _).1 (hXmq_nn q _)
        linarith [mul_pos hχp hXmi_p]
      · push Not at h1
        by_cases h2 : ∃ q₀ : Fin r, χ_bq q₀ w ≠ 0
        · rcases h2 with ⟨q₀, hq₀⟩
          have hw_bq : w ∈ K_bq q₀ := by by_contra hnot; exact hq₀ (hχbq_van q₀ w hnot)
          rcases hw_bq with ⟨y, hy9, rfl⟩
          have hyt : y ∈ (φ_q q₀).target :=
            hcbRq q₀ (Metric.closedBall_subset_closedBall (by linarith [hRq_pos q₀]) hy9)
          have hne : (φ_q q₀).symm y ≠ Q q₀ := fun hEq => hreg (hEq ▸ hQq_crit q₀)
          have hy0 : y ≠ 0 := fun h0 => hne (by rw [h0, ← hφqp q₀, (φ_q q₀).left_inv (hQq_src q₀)])
          have hXmq_p : 0 < (X_morse_q q₀).lieDeriv g ((φ_q q₀).symm y) := by
            rw [hXmq_lie q₀ _ ((φ_q q₀).map_target hyt), hχmq_one q₀ _ ⟨y, hy9, rfl⟩, one_mul, (φ_q q₀).right_inv hyt]
            have : 0 < ‖y‖ := norm_pos_iff.mpr hy0; positivity
          have hχp : 0 < χ_bq q₀ ((φ_q q₀).symm y) := lt_of_le_of_ne (hχbq_Icc q₀ _).1 (Ne.symm hq₀)
          have hnn1 : 0 ≤ (1 - χ_bi ((φ_q q₀).symm y) - sumχ ((φ_q q₀).symm y)) * X.lieDeriv g ((φ_q q₀).symm y) :=
            mul_nonneg (by linarith [hχ_sum_le ((φ_q q₀).symm y)]) hXp.le
          have hnn2 : 0 ≤ χ_bi ((φ_q q₀).symm y) * X_morse_i.lieDeriv g ((φ_q q₀).symm y) :=
            mul_nonneg (hχbi_Icc _).1 (hXmi_nn _)
          have hle_sum : χ_bq q₀ ((φ_q q₀).symm y) * (X_morse_q q₀).lieDeriv g ((φ_q q₀).symm y) ≤
              ∑ q : Fin r, χ_bq q ((φ_q q₀).symm y) * (X_morse_q q).lieDeriv g ((φ_q q₀).symm y) :=
            Finset.single_le_sum (fun q _ => mul_nonneg (hχbq_Icc q _).1 (hXmq_nn q _)) (Finset.mem_univ q₀)
          linarith [mul_pos hχp hXmq_p]
        · push Not at h2
          have hsum0 : sumχ w = 0 := Finset.sum_eq_zero fun q _ => h2 q
          have hv0 : (∑ q : Fin r, χ_bq q w * (X_morse_q q).lieDeriv g w) = 0 :=
            Finset.sum_eq_zero fun q _ => by rw [h2 q, zero_mul]
          rw [h1, hsum0, hv0]; simpa using hXp
  have hXa_walls : HasAlternatingWallSigns r_sm slabCut δ_wall s X_a := by
    have heq : ∀ (j : ℕ) (w : CappedInterior U), |r_sm w.1 - slabCut j| ≤ δ_wall j →
        X_a.lieDeriv (r_sm ∘ Subtype.val) w = X.lieDeriv (r_sm ∘ Subtype.val) w := fun j w hw => by
      have hnot : w ∉ K_a := fun hK => not_lt_of_ge hw (hKa_nw j w hK)
      change mfderivReal 5 (r_sm ∘ Subtype.val) w (X_a.toFun w) = _; rw [hXa_out w hnot]; rfl
    exact ⟨fun j w hw => by rw [heq (2 * j) w hw]; exact hX_walls.1 j w hw,
      fun j w hw => by rw [heq (2 * j + 1) w hw]; exact hX_walls.2 j w hw⟩
  -- Step 2: Choose `δ > 0` below all gaps and Morse ball radii (`R_i` and all `R_q q`).
  have hδ_ex : ∃ δ > 0, 16 * δ ≤ g p_i - c ∧ 4 * δ ≤ c - a₀ ∧ 4 * δ ≤ b₀ - g p_i ∧
      δ ≤ η / 4 ∧ 16 * δ ≤ (8 * R_i / 10) ^ 2 ∧ ∀ q : Fin r, 16 * δ ≤ (8 * R_q q / 10) ^ 2 := by
    let δ₀ : ℝ :=
      min (min ((g p_i - c) / 16) (min ((c - a₀) / 4) ((b₀ - g p_i) / 4)))
        (min (η / 4) ((8 * R_i / 10) ^ 2 / 16))
    have hδ₀_pos : 0 < δ₀ :=
      lt_min (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
        (lt_min (by linarith) (by positivity))
    rcases (Finset.univ : Finset (Fin r)).eq_empty_or_nonempty with hemp | hne
    · refine ⟨δ₀, hδ₀_pos, ?_, ?_, ?_, ?_, ?_, fun q => (by have := Finset.mem_univ q; rw [hemp] at this; exact (Finset.notMem_empty _ this).elim)⟩
      · have : δ₀ ≤ (g p_i - c) / 16 := (min_le_left _ _).trans (min_le_left _ _); linarith
      · have : δ₀ ≤ (c - a₀) / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _); linarith
      · have : δ₀ ≤ (b₀ - g p_i) / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _); linarith
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · have : δ₀ ≤ (8 * R_i / 10) ^ 2 / 16 := (min_le_right _ _).trans (min_le_right _ _); linarith
    · obtain ⟨q_min, _, hq_min⟩ := Finset.exists_min_image Finset.univ (fun q : Fin r => (8 * R_q q / 10) ^ 2 / 16) hne
      have hqm_pos : 0 < (8 * R_q q_min / 10) ^ 2 / 16 := by have := hRq_pos q_min; positivity
      let δ : ℝ := min δ₀ ((8 * R_q q_min / 10) ^ 2 / 16)
      have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
      refine ⟨δ, lt_min hδ₀_pos hqm_pos, ?_, ?_, ?_, ?_, ?_, fun q => ?_⟩
      · have : δ₀ ≤ (g p_i - c) / 16 := (min_le_left _ _).trans (min_le_left _ _); linarith
      · have : δ₀ ≤ (c - a₀) / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _); linarith
      · have : δ₀ ≤ (b₀ - g p_i) / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _); linarith
      · exact hδ_le_δ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
      · have : δ₀ ≤ (8 * R_i / 10) ^ 2 / 16 := (min_le_right _ _).trans (min_le_right _ _); linarith
      · have : δ ≤ (8 * R_q q / 10) ^ 2 / 16 := (min_le_right _ _).trans (hq_min q (Finset.mem_univ q)); linarith
  obtain ⟨δ, hδ_pos', h16δ_gap, h4δ_a₀, h4δ_b₀, hδ_η, h16δ_Ri, h16δ_Rq⟩ := hδ_ex
  let a_mid : ℝ := c + 15 * δ / 8
  let c₁ : ℝ := c + 2 * δ
  let c₂ : ℝ := g p_i - 3 * δ
  let b_mid : ℝ := g p_i - δ / 2
  let K_mid : Set (CappedInterior U) := {w | w ∈ B5 ∧ a_mid ≤ g w ∧ g w ≤ b_mid}
  have hKmid_cpt : IsCompact K_mid := by
    have hEq : K_mid = {w | w ∈ B5 ∧ a_mid ≤ F w.1 ∧ F w.1 ≤ b_mid} := by
      ext w; simp only [Set.mem_ofPred_eq, K_mid, hFg]
    rw [hEq]
    exact isCompact_closedWallWindow_height_slab hr_cont hr_prop hF_cont hF_bot hF_top _ _
      (by dsimp [a_mid]; linarith) (by dsimp [b_mid]; linarith)
  have hKmid_pos : ∀ w ∈ K_mid, 0 < X_a.lieDeriv g w := fun w hw =>
    (hXa_pos w).mpr fun hc => by
      have hlo : c + 15 * δ / 8 ≤ g w := hw.2.1
      have hhi : g w ≤ g p_i - δ / 2 := hw.2.2
      rcases honly_crit w hw.1 (by linarith) (by linarith) hc with hg_eq | ⟨q, rfl⟩
      · linarith
      · have := hQ_lvl q; linarith
  obtain ⟨X₀_mid, W_mid, K_supp_mid, hWmid_open, hKmid_W, _, hKsmid_cpt, _, hX₀mid_van, hX₀mid_col, hX₀mid_g, hXa_pos_Wmid⟩ :=
    exists_compact_scalar_normalization_vf hg X_a hKmid_cpt isOpen_univ (Set.subset_univ _) hKmid_pos
  obtain ⟨Φ₀_mid, hΦ₀m0, hΦ₀m_add, _, hΦ₀m_sm, hΦ₀m_curve, hΦ₀m_deriv⟩ :=
    X₀_mid.exists_global_smooth_flow_compact_support hKsmid_cpt hX₀mid_van
  -- Step 3: Call `exists_wall_preserving_separating_flow_5d` on ALL `S_asc_q(2δ)` with `Q q ∈ O3` vs `S_desc_i(3δ)`!
  obtain ⟨R_ca, R_oa, hemi_a, hRca_pos, hRca_lt, hhemia_sm, hhemia_sph, hhemia_cov⟩ :=
    exists_smooth_sphere_hemisphere_cover (d := 5 - k) (by omega)
      (r := Real.sqrt (2 * δ)) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨R_cb, R_ob, hemi_b, hRcb_pos, hRcb_lt, hhemib_sm, hhemib_sph, hhemib_cov⟩ :=
    exists_smooth_sphere_hemisphere_cover (d := k) hk_pos
      (r := Real.sqrt (3 * δ)) (Real.sqrt_pos.mpr (by positivity))
  let Q3_idx := {q : Fin r // Q q ∈ O3}
  obtain ⟨A_cnt, ⟨eqA⟩⟩ : ∃ n : ℕ, Nonempty ((Q3_idx × (Fin (5 - k) × Bool)) ≃ Fin n) :=
    ⟨_, ⟨Fintype.equivFin _⟩⟩
  obtain ⟨B_cnt, ⟨eqB⟩⟩ : ∃ n : ℕ, Nonempty ((Fin k × Bool) ≃ Fin n) :=
    ⟨_, ⟨Fintype.equivFin _⟩⟩
  let α_f : Fin A_cnt → Euc ((5 - k) - 1) → CappedInterior U := fun a w =>
    (φ_q (eqA.symm a).1.1).symm (embPos5_wt k hk_le5 (hemi_a (eqA.symm a).2 w))
  let β_f : Fin B_cnt → Euc (k - 1) → CappedInterior U := fun b w =>
    φ_i.symm (embNeg5_wt k hk_le5 (hemi_b (eqB.symm b) w))
  have hα_ball8 : ∀ (a : Fin A_cnt) (w : Euc ((5 - k) - 1)), w ∈ Metric.ball 0 R_oa →
      embPos5_wt k hk_le5 (hemi_a (eqA.symm a).2 w) ∈
        Metric.closedBall (0 : Euc 5) (8 * R_q (eqA.symm a).1.1 / 10) := by
    intro a w hw
    have hsp := hhemia_sph (eqA.symm a).2 w hw; rw [Metric.mem_sphere, dist_zero_right] at hsp
    have hnp := embPos5_wt_neg_pos hk_le5 (hemi_a (eqA.symm a).2 w)
    have hnsq : ‖embPos5_wt k hk_le5 (hemi_a (eqA.symm a).2 w)‖ ^ 2 = 2 * δ := by
      have hs := negNormSq_add_posNormSq k 5 (embPos5_wt k hk_le5 (hemi_a (eqA.symm a).2 w))
      rw [hnp.1, hnp.2, hsp, Real.sq_sqrt (by positivity)] at hs; linarith
    have h16 := h16δ_Rq (eqA.symm a).1.1
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg (embPos5_wt k hk_le5 (hemi_a (eqA.symm a).2 w)), hRq_pos (eqA.symm a).1.1]
  have hβ_ball8 : ∀ (b : Fin B_cnt) (w : Euc (k - 1)), w ∈ Metric.ball 0 R_ob →
      embNeg5_wt k hk_le5 (hemi_b (eqB.symm b) w) ∈ Metric.closedBall (0 : Euc 5) (8 * R_i / 10) := by
    intro b w hw
    have hsp := hhemib_sph (eqB.symm b) w hw; rw [Metric.mem_sphere, dist_zero_right] at hsp
    have hnp := embNeg5_wt_neg_pos hk_le5 (hemi_b (eqB.symm b) w)
    have hnsq : ‖embNeg5_wt k hk_le5 (hemi_b (eqB.symm b) w)‖ ^ 2 = 3 * δ := by
      have hs := negNormSq_add_posNormSq k 5 (embNeg5_wt k hk_le5 (hemi_b (eqB.symm b) w))
      rw [hnp.1, hnp.2, hsp, Real.sq_sqrt (by positivity)] at hs; linarith
    rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg (embNeg5_wt k hk_le5 (hemi_b (eqB.symm b) w)), h16δ_Ri]
  have hα_tgt : ∀ a w, w ∈ Metric.ball 0 R_oa →
      embPos5_wt k hk_le5 (hemi_a (eqA.symm a).2 w) ∈ (φ_q (eqA.symm a).1.1).target := fun a w hw =>
    hcbRq (eqA.symm a).1.1 (Metric.closedBall_subset_closedBall (by linarith [hRq_pos (eqA.symm a).1.1]) (hα_ball8 a w hw))
  have hβ_tgt : ∀ b w, w ∈ Metric.ball 0 R_ob → embNeg5_wt k hk_le5 (hemi_b (eqB.symm b) w) ∈ φ_i.target :=
    fun b w hw => hcbRi (Metric.closedBall_subset_closedBall (by linarith) (hβ_ball8 b w hw))
  have hα_sm : ∀ a, ContMDiffOn (𝓘(ℝ, Euc ((5 - k) - 1))) (𝓘(ℝ, Euc 5)) ∞ (α_f a) (Metric.ball 0 R_oa) := fun a =>
    (hφqs_sm (eqA.symm a).1.1).comp ((embPos5_wt k hk_le5).contDiff.contDiffOn.comp (hhemia_sm (eqA.symm a).2)
      (fun _ _ => Set.mem_univ _)).contMDiffOn (hα_tgt a)
  have hβ_sm : ∀ b, ContMDiffOn (𝓘(ℝ, Euc (k - 1))) (𝓘(ℝ, Euc 5)) ∞ (β_f b) (Metric.ball 0 R_ob) := fun b =>
    hφis_sm.comp ((embNeg5_wt k hk_le5).contDiff.contDiffOn.comp (hhemib_sm (eqB.symm b))
      (fun _ _ => Set.mem_univ _)).contMDiffOn (hβ_tgt b)
  have hα_lvl : ∀ a w, w ∈ Metric.ball 0 R_oa → g (α_f a w) = c₁ := fun a w hw => by
    have hsp := hhemia_sph (eqA.symm a).2 w hw; rw [Metric.mem_sphere, dist_zero_right] at hsp
    have hnp := embPos5_wt_neg_pos hk_le5 (hemi_a (eqA.symm a).2 w)
    dsimp only [α_f, c₁]; rw [hquad_q _ _ (hα_tgt a w hw), morseQuad_eq_pos_sub_neg, hnp.1, hnp.2, hsp,
      Real.sq_sqrt (by positivity)]; ring
  have hβ_lvl : ∀ b w, w ∈ Metric.ball 0 R_ob → g (β_f b w) = c₂ := fun b w hw => by
    have hsp := hhemib_sph (eqB.symm b) w hw; rw [Metric.mem_sphere, dist_zero_right] at hsp
    have hnp := embNeg5_wt_neg_pos hk_le5 (hemi_b (eqB.symm b) w)
    dsimp only [β_f, c₂]; rw [hquad_i _ (hβ_tgt b w hw), morseQuad_eq_pos_sub_neg, hnp.1, hnp.2, hsp,
      Real.sq_sqrt (by positivity)]; ring
  have hX₀mid_walls_W :
      (∀ (j : ℕ) (w : CappedInterior U), w ∈ W_mid → |r_sm w.1 - slabCut (2 * j)| ≤ δ_wall (2 * j) →
        if s then 0 < X₀_mid.lieDeriv (r_sm ∘ Subtype.val) w else X₀_mid.lieDeriv (r_sm ∘ Subtype.val) w < 0) ∧
      (∀ (j : ℕ) (w : CappedInterior U), w ∈ W_mid → |r_sm w.1 - slabCut (2 * j + 1)| ≤ δ_wall (2 * j + 1) →
        if s then X₀_mid.lieDeriv (r_sm ∘ Subtype.val) w < 0 else 0 < X₀_mid.lieDeriv (r_sm ∘ Subtype.val) w) := by
    have hlie : ∀ w ∈ W_mid, X₀_mid.lieDeriv (r_sm ∘ Subtype.val) w =
        (X_a.lieDeriv g w)⁻¹ * X_a.lieDeriv (r_sm ∘ Subtype.val) w := fun w hw => by
      change mfderivReal 5 (r_sm ∘ Subtype.val) w (X₀_mid.toFun w) = _
      rw [hX₀mid_col w hw, map_smul, smul_eq_mul]; rfl
    constructor
    · intro j w hw hwall; rw [hlie w hw]; have hinv := inv_pos.mpr (hXa_pos_Wmid w hw); have h1 := hXa_walls.1 j w hwall
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢
      · exact mul_neg_of_pos_of_neg hinv h1
      · exact mul_pos hinv h1
    · intro j w hw hwall; rw [hlie w hw]; have hinv := inv_pos.mpr (hXa_pos_Wmid w hw); have h1 := hXa_walls.2 j w hwall
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢
      · exact mul_pos hinv h1
      · exact mul_neg_of_pos_of_neg hinv h1
  have hβ_O1_to_O3 : ∀ b y, y ∈ Metric.closedBall (0 : Euc (k - 1)) R_cb →
      Φ₀_mid ((c₁ + c₂) / 2 - c₂) (β_f b y) ∈ O3 ∧ β_f b y ∈ O3 := by
    intro b y hy
    have hyO : y ∈ Metric.ball 0 R_ob := Metric.closedBall_subset_ball hRcb_lt hy
    have hβ_O1 : β_f b y ∈ O1 :=
      (hBi_sub ⟨_, Metric.closedBall_subset_closedBall (by linarith) (hβ_ball8 b y hyO), rfl⟩).1
    have htr := wall_window_trapping_normalized_uIcc hr_int hslab_mono hδ_pos hg hΦ₀m0 hΦ₀m_add hΦ₀m_sm hΦ₀m_deriv
      hWmid_open hX₀mid_g hX₀mid_walls_W (a_lo := a_mid) (b_hi := b_mid) (fun w hw => hKmid_W ⟨hB3_B5 hw.1, hw.2⟩)
      hβ_O1 ⟨by rw [hβ_lvl b y hyO]; dsimp [a_mid, c₂]; linarith, by rw [hβ_lvl b y hyO]; dsimp [c₂, b_mid]; linarith⟩
      ⟨by rw [hβ_lvl b y hyO]; dsimp [a_mid, c₁, c₂]; linarith, by rw [hβ_lvl b y hyO]; dsimp [c₁, c₂, b_mid]; linarith⟩
      ((c₁ + c₂) / 2 - c₂) Set.right_mem_uIcc
    exact ⟨htr.1, hO1_O3 hβ_O1⟩
  obtain ⟨Y_tot, K_tw, Φ_sep, r_buf, hrbuf_pos, hrbuf_lt, hKtw_cpt, hKtw_O5, hYtot_van, hYtot_band,
      hYtot_g, hXnew_walls, hΦsep0, hΦsep_add, hΦsep_sm, hΦsep_curve, hΦsep_deriv, hdisj_sep⟩ :=
    exists_wall_preserving_separating_flow_5d hr_int hslab_step hδ_pos hδ_le
      (lo3 := expandLo lo₀) (hi3 := hi₀ + 1) (m₁ := (5 - k) - 1) (m₂ := k - 1) (by omega)
      hg hXa_walls hKsmid_cpt hX₀mid_van hΦ₀m0 hΦ₀m_add hΦ₀m_sm hΦ₀m_curve hΦ₀m_deriv
      (a := a_mid) (c₁ := c₁) (c₂ := c₂) (b := b_mid)
      (by dsimp [a_mid, c₁]; linarith) (by dsimp [c₁, c₂]; linarith) (by dsimp [c₂, b_mid]; linarith)
      hWmid_open hKmid_W hX₀mid_col hXa_pos_Wmid
      (α := α_f) (KA := fun _ => Metric.closedBall 0 R_ca) (UA := fun _ => Metric.ball 0 R_oa)
      (fun _ => isCompact_closedBall _ _) (fun _ => Metric.closedBall_subset_ball hRca_lt) hα_sm hα_lvl
      (fun a x hx => hBq_O3_of (eqA.symm a).1.1 (eqA.symm a).1.2
        ⟨_, Metric.closedBall_subset_closedBall (by linarith [hRq_pos (eqA.symm a).1.1])
          (hα_ball8 a x (Metric.closedBall_subset_ball hRca_lt hx)), rfl⟩)
      (β := β_f) (KB := fun _ => Metric.closedBall 0 R_cb) (UB := fun _ => Metric.ball 0 R_ob)
      (fun _ => isCompact_closedBall _ _) (fun _ => Metric.isOpen_ball)
      (fun _ => Metric.closedBall_subset_ball hRcb_lt) hβ_sm hβ_lvl hβ_O1_to_O3
  -- Un-normalize `Y_tot` back into ONE global wall-trapped gradient `X_new`!
  let X_sep : SmoothVectorField 5 (CappedInterior U) := X₀_mid.add Y_tot
  let X_new : SmoothVectorField 5 (CappedInterior U) :=
    X_a.add (Y_tot.smul (X_a.lieDeriv g) (X_a.contMDiff_lieDeriv hg))
  let K_x : Set (CappedInterior U) := K_a ∪ K_tw
  have hKx_cpt : IsCompact K_x := hKa_cpt.union hKtw_cpt
  have hKx_O5 : K_x ⊆ O5 := Set.union_subset hKa_O5 hKtw_O5
  have hXnew_out : ∀ w ∉ K_x, X_new.toFun w = X.toFun w := fun w hw => by
    change X_a.toFun w + X_a.lieDeriv g w • Y_tot.toFun w = X.toFun w
    rw [hYtot_van w (fun h => hw (Or.inr h)), smul_zero, add_zero, hXa_out w (fun h => hw (Or.inl h))]
  have hXnew_lie_g : ∀ w, X_new.lieDeriv g w = X_a.lieDeriv g w := fun w => by
    dsimp only [X_new]; rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul, hYtot_g w, mul_zero, add_zero]
  have hXnew_nn : ∀ w, 0 ≤ X_new.lieDeriv g w := fun w => by rw [hXnew_lie_g w]; exact hXa_nn w
  have hXnew_pos : ∀ w, 0 < X_new.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w := fun w => by rw [hXnew_lie_g w]; exact hXa_pos w
  have hXnew_eq_Xa_out : ∀ w, g w ∉ Set.Ioo (c₁ + r_buf) (c₂ - r_buf) → X_new.toFun w = X_a.toFun w := fun w hw => by
    change X_a.toFun w + X_a.lieDeriv g w • Y_tot.toFun w = X_a.toFun w
    rw [hYtot_band w hw, smul_zero, add_zero]
  have hXnew_eq_mi_hi : ∀ w ∈ φ_i.symm '' Metric.closedBall (0 : Euc 5) (85 * R_i / 100),
      c₂ - r_buf ≤ g w → X_new.toFun w = X_morse_i.toFun w := fun w hw hgw => by
    rw [hXnew_eq_Xa_out w (fun h => by linarith [h.2]), hXa_eq_mi w hw]
  have hXnew_eq_mq_lo : ∀ q, ∀ w ∈ (φ_q q).symm '' Metric.closedBall (0 : Euc 5) (85 * R_q q / 100),
      g w ≤ c₁ + r_buf → X_new.toFun w = (X_morse_q q).toFun w := fun q w hw hgw => by
    rw [hXnew_eq_Xa_out w (fun h => by linarith [h.1]), hXa_eq_mq q w hw]
  -- Step 4: Compute `c_hyp_q q ∈ (0, δ^2)` for EVERY `q : Fin r` so `L₁ := Φ_sep (c₁ - c₂) '' S_desc_i` is disjoint from ALL `C_q_cl q`!
  let S_asc_q : Fin r → Set (CappedInterior U) := fun q =>
    (fun u => (φ_q q).symm (embPos5_wt k hk_le5 u)) '' Metric.sphere (0 : Euc (5 - k)) (Real.sqrt (2 * δ))
  let S_desc_i : Set (CappedInterior U) :=
    (fun u => φ_i.symm (embNeg5_wt k hk_le5 u)) '' Metric.sphere (0 : Euc k) (Real.sqrt (3 * δ))
  have hSdesc_sub : S_desc_i ⊆ ⋃ b : Fin B_cnt, β_f b '' Metric.closedBall 0 R_cb := by
    rintro _ ⟨u, hu, rfl⟩; rcases Set.mem_iUnion.mp (hhemib_cov hu) with ⟨b₀', w, hw, hEq⟩
    refine Set.mem_iUnion.mpr ⟨eqB b₀', w, hw, ?_⟩
    change φ_i.symm (embNeg5_wt k hk_le5 (hemi_b (eqB.symm (eqB b₀')) w)) = _; rw [eqB.symm_apply_apply, hEq]
  have hSdesc_ball8 : ∀ u ∈ Metric.sphere (0 : Euc k) (Real.sqrt (3 * δ)),
      embNeg5_wt k hk_le5 u ∈ Metric.closedBall (0 : Euc 5) (8 * R_i / 10) := fun u hu => by
    rw [Metric.mem_sphere, dist_zero_right] at hu
    have hnp := embNeg5_wt_neg_pos hk_le5 u
    have hnsq : ‖embNeg5_wt k hk_le5 u‖ ^ 2 = 3 * δ := by
      have hs := negNormSq_add_posNormSq k 5 (embNeg5_wt k hk_le5 u)
      rw [hnp.1, hnp.2, hu, Real.sq_sqrt (by positivity)] at hs; linarith
    rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg (embNeg5_wt k hk_le5 u), h16δ_Ri]
  have hSdesc_cpt : IsCompact S_desc_i :=
    (isCompact_sphere _ _).image_of_continuousOn
      (hφis_sm.continuousOn.comp (embNeg5_wt k hk_le5).continuous.continuousOn
        fun u hu => hcbRi (Metric.closedBall_subset_closedBall (by linarith) (hSdesc_ball8 u hu)))
  have hSdesc_O1 : S_desc_i ⊆ O1 := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hBi_sub ⟨_, Metric.closedBall_subset_closedBall (by linarith) (hSdesc_ball8 u hu), rfl⟩).1
  have hSdesc_lvl : ∀ w ∈ S_desc_i, g w = c₂ := by
    rintro _ ⟨u, hu, rfl⟩; rw [Metric.mem_sphere, dist_zero_right] at hu
    have hnp := embNeg5_wt_neg_pos hk_le5 u
    rw [hquad_i _ (hcbRi (Metric.closedBall_subset_closedBall (by linarith)
        (hSdesc_ball8 u (by simpa [Metric.mem_sphere, dist_zero_right] using hu)))),
      morseQuad_eq_pos_sub_neg, hnp.1, hnp.2, hu, Real.sq_sqrt (by positivity)]; dsimp [c₂]; ring
  have hXsep_g : ∀ w ∈ W_mid, X_sep.lieDeriv g w = 1 := fun w hw => by
    dsimp only [X_sep]; rw [SmoothVectorField.lieDeriv_add, hX₀mid_g w hw, hYtot_g w, add_zero]
  have hXsep_walls_W :
      (∀ (j : ℕ) (w : CappedInterior U), w ∈ W_mid → |r_sm w.1 - slabCut (2 * j)| ≤ δ_wall (2 * j) →
        if s then 0 < X_sep.lieDeriv (r_sm ∘ Subtype.val) w else X_sep.lieDeriv (r_sm ∘ Subtype.val) w < 0) ∧
      (∀ (j : ℕ) (w : CappedInterior U), w ∈ W_mid → |r_sm w.1 - slabCut (2 * j + 1)| ≤ δ_wall (2 * j + 1) →
        if s then X_sep.lieDeriv (r_sm ∘ Subtype.val) w < 0 else 0 < X_sep.lieDeriv (r_sm ∘ Subtype.val) w) := by
    have hcol : ∀ w ∈ W_mid, X_sep.lieDeriv (r_sm ∘ Subtype.val) w =
        (X_a.lieDeriv g w)⁻¹ * X_new.lieDeriv (r_sm ∘ Subtype.val) w := fun w hw => by
      have hpos := hXa_pos_Wmid w hw
      have hXsep_r : X_sep.lieDeriv (r_sm ∘ Subtype.val) w =
          X₀_mid.lieDeriv (r_sm ∘ Subtype.val) w + Y_tot.lieDeriv (r_sm ∘ Subtype.val) w := by
        dsimp only [X_sep]; rw [SmoothVectorField.lieDeriv_add]
      have hXnew_r : X_new.lieDeriv (r_sm ∘ Subtype.val) w =
          X_a.lieDeriv (r_sm ∘ Subtype.val) w + X_a.lieDeriv g w * Y_tot.lieDeriv (r_sm ∘ Subtype.val) w := by
        dsimp only [X_new]; rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul]
      have hX₀r : X₀_mid.lieDeriv (r_sm ∘ Subtype.val) w = (X_a.lieDeriv g w)⁻¹ * X_a.lieDeriv (r_sm ∘ Subtype.val) w := by
        change mfderivReal 5 (r_sm ∘ Subtype.val) w (X₀_mid.toFun w) = _
        rw [hX₀mid_col w hw, map_smul, smul_eq_mul]; rfl
      rw [hXsep_r, hXnew_r, hX₀r, mul_add, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    constructor
    · intro j w hw hwall; rw [hcol w hw]; have hinv := inv_pos.mpr (hXa_pos_Wmid w hw); have h1 := hXnew_walls.1 j w hwall
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢
      · exact mul_neg_of_pos_of_neg hinv h1
      · exact mul_pos hinv h1
    · intro j w hw hwall; rw [hcol w hw]; have hinv := inv_pos.mpr (hXa_pos_Wmid w hw); have h1 := hXnew_walls.2 j w hwall
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢
      · exact mul_pos hinv h1
      · exact mul_neg_of_pos_of_neg hinv h1
  let L₁ : Set (CappedInterior U) := Φ_sep (c₁ - c₂) '' S_desc_i
  have hL₁_cpt : IsCompact L₁ := hSdesc_cpt.image (hΦsep_sm.continuous.comp (continuous_const.prodMk continuous_id))
  have hΦsep_Sdesc_trap : ∀ w ∈ S_desc_i, ∀ τ ∈ Set.uIcc 0 (c₁ - c₂),
      Φ_sep τ w ∈ O3 ∧ g (Φ_sep τ w) = c₂ + τ ∧ Φ_sep τ w ∈ W_mid := by
    intro w hw τ hτ
    have htr := wall_window_trapping_normalized_uIcc hr_int hslab_mono hδ_pos hg hΦsep0 hΦsep_add hΦsep_sm hΦsep_deriv
      hWmid_open hXsep_g hXsep_walls_W (a_lo := a_mid) (b_hi := b_mid) (fun z hz => hKmid_W ⟨hB3_B5 hz.1, hz.2⟩)
      (hSdesc_O1 hw) ⟨by rw [hSdesc_lvl w hw]; dsimp [a_mid, c₂]; linarith, by rw [hSdesc_lvl w hw]; dsimp [c₂, b_mid]; linarith⟩
      ⟨by rw [hSdesc_lvl w hw]; dsimp [a_mid, c₁, c₂]; linarith, by rw [hSdesc_lvl w hw]; dsimp [c₁, c₂, b_mid]; linarith⟩
      τ hτ
    rw [hSdesc_lvl w hw] at htr; exact htr
  have hL₁_O3 : L₁ ⊆ O3 := by
    rintro _ ⟨w, hw, rfl⟩; exact (hΦsep_Sdesc_trap w hw (c₁ - c₂) Set.right_mem_uIcc).1
  have hL₁_lvl : ∀ z ∈ L₁, g z = c₁ := by
    rintro _ ⟨w, hw, rfl⟩; have h1 := (hΦsep_Sdesc_trap w hw (c₁ - c₂) Set.right_mem_uIcc).2.1; linarith
  -- Disjointness `L₁` vs `S_asc_q q` for EVERY `q : Fin r` (both `Q q ∈ O3` and `Q q ∉ O3`!).
  have hdisj_spheres_q : ∀ q : Fin r, Disjoint L₁ (S_asc_q q) := fun q => by
    by_cases hqO3 : Q q ∈ O3
    · have hSasc_sub : S_asc_q q ⊆ ⋃ a : Fin A_cnt, α_f a '' Metric.closedBall 0 R_ca := by
        rintro _ ⟨u, hu, rfl⟩; rcases Set.mem_iUnion.mp (hhemia_cov hu) with ⟨a₀', w, hw, hEq⟩
        refine Set.mem_iUnion.mpr ⟨eqA (⟨q, hqO3⟩, a₀'), w, hw, ?_⟩
        change (φ_q (eqA.symm (eqA (⟨q, hqO3⟩, a₀'))).1.1).symm
          (embPos5_wt k hk_le5 (hemi_a (eqA.symm (eqA (⟨q, hqO3⟩, a₀'))).2 w)) = _
        rw [eqA.symm_apply_apply]; exact congrArg (fun v => (φ_q q).symm (embPos5_wt k hk_le5 v)) hEq
      rw [Set.disjoint_left]; rintro z ⟨w, hw_desc, rfl⟩ hz_asc
      exact Set.disjoint_left.mp hdisj_sep
        ⟨Φ_sep (c₁ - c₂) w, hSasc_sub hz_asc, by rw [hΦsep_add, show (c₂ - c₁) + (c₁ - c₂) = 0 by ring, hΦsep0]⟩
        (hSdesc_sub hw_desc)
    · rw [Set.disjoint_left]; rintro z hzL ⟨u, hu, rfl⟩
      rw [Metric.mem_sphere, dist_zero_right] at hu
      have hnp := embPos5_wt_neg_pos hk_le5 u
      have hnsq : ‖embPos5_wt k hk_le5 u‖ ^ 2 = 2 * δ := by
        have hs := negNormSq_add_posNormSq k 5 (embPos5_wt k hk_le5 u)
        rw [hnp.1, hnp.2, hu, Real.sq_sqrt (by positivity)] at hs; linarith
      have hmemB : (φ_q q).symm (embPos5_wt k hk_le5 u) ∈ (φ_q q).symm '' Metric.closedBall (0 : Euc 5) (R_q q) :=
        ⟨embPos5_wt k hk_le5 u, by
          rw [Metric.mem_closedBall, dist_zero_right]
          have h16 := h16δ_Rq q; nlinarith [norm_nonneg (embPos5_wt k hk_le5 u), hRq_pos q], rfl⟩
      exact Set.disjoint_left.mp (hBq_disj_O3_of q hqO3) hmemB (hL₁_O3 hzL)
  have hquad_k_cont : Continuous (morseQuad k 5) := by
    have hEq : morseQuad k 5 = fun y => posNormSq k 5 y - negNormSq k 5 y := funext (morseQuad_eq_pos_sub_neg k 5)
    rw [hEq]; exact ((contDiff_posNormSq k 5).sub (contDiff_negNormSq k 5)).continuous
  have hchyp_q_ex : ∀ q : Fin r, ∃ c_hyp > 0, c_hyp < δ ^ 2 ∧
      ∀ y ∈ Metric.closedBall (0 : Euc 5) (R_q q), morseQuad k 5 y = 2 * δ → (φ_q q).symm y ∈ L₁ →
        c_hyp ≤ morseHyperbolicProd k 5 y := fun q => by
    let D_q : Set (Euc 5) := {y ∈ Metric.closedBall (0 : Euc 5) (R_q q) | morseQuad k 5 y = 2 * δ ∧ (φ_q q).symm y ∈ L₁}
    have hDq_cpt : IsCompact D_q := by
      have hcl_L₁ : IsClosed (Metric.closedBall (0 : Euc 5) (R_q q) ∩ (φ_q q).symm ⁻¹' L₁) :=
        ((hφqs_sm q).continuousOn.mono (hcbRq q)).preimage_isClosed_of_isClosed isClosed_closedBall hL₁_cpt.isClosed
      have hEq : D_q = (Metric.closedBall (0 : Euc 5) (R_q q) ∩ (φ_q q).symm ⁻¹' L₁) ∩ {y : Euc 5 | morseQuad k 5 y = 2 * δ} := by
        ext y; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, h3⟩⟩
      rw [hEq]; exact (isCompact_closedBall _ _).of_isClosed_subset
        (hcl_L₁.inter (isClosed_eq hquad_k_cont continuous_const)) (fun _ h => h.1.1)
    have hδsq_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos'
    rcases D_q.eq_empty_or_nonempty with hDe | hDne
    · exact ⟨δ ^ 2 / 2, half_pos hδsq_pos, half_lt_self hδsq_pos,
        fun y h1 h2 h3 => by have hy : y ∈ D_q := ⟨h1, h2, h3⟩; rw [hDe] at hy; exact hy.elim⟩
    · obtain ⟨y₀, hy₀_D, hy₀_min⟩ := hDq_cpt.exists_isMinOn hDne (contDiff_morseHyperbolicProd k 5).continuous.continuousOn
      have hH_pos : 0 < morseHyperbolicProd k 5 y₀ := by
        have hnn : 0 ≤ morseHyperbolicProd k 5 y₀ :=
          mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        refine lt_of_le_of_ne hnn fun h0 => ?_
        have hpos_ge : 2 * δ ≤ posNormSq k 5 y₀ := by
          have := morseQuad_eq_pos_sub_neg k 5 y₀
          have : 0 ≤ negNormSq k 5 y₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
          linarith [hy₀_D.2.1]
        have hneg0 : negNormSq k 5 y₀ = 0 := (mul_eq_zero.mp h0.symm).resolve_right (by linarith)
        have hpos_eq : posNormSq k 5 y₀ = (Real.sqrt (2 * δ)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]; have := morseQuad_eq_pos_sub_neg k 5 y₀; linarith [hy₀_D.2.1]
        obtain ⟨u, hu_sph, hu_eq⟩ := mem_range_embPos5_wt_sphere hk_le5 (Real.sqrt_pos.mpr (by positivity)) hneg0 hpos_eq
        exact Set.disjoint_left.mp (hdisj_spheres_q q) hy₀_D.2.2 ⟨u, hu_sph, by dsimp only; rw [hu_eq]⟩
      exact ⟨min (δ ^ 2 / 2) (morseHyperbolicProd k 5 y₀), lt_min (half_pos hδsq_pos) hH_pos,
        lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδsq_pos),
        fun y h1 h2 h3 => (min_le_right _ _).trans (hy₀_min ⟨h1, h2, h3⟩)⟩
  choose c_hyp_q hchyp_pos hchyp_lt hchyp_Dq using hchyp_q_ex
  let C_q_cl : Fin r → Set (CappedInterior U) := fun q =>
    (φ_q q).symm '' {y : Euc 5 | ‖y‖ ≤ R_q q ∧ |morseQuad k 5 y| ≤ 2 * δ ∧
      morseHyperbolicProd k 5 y ≤ 3 * c_hyp_q q / 4}
  let C_q_op : Fin r → Set (CappedInterior U) := fun q =>
    (φ_q q).symm '' {y : Euc 5 | ‖y‖ < R_q q ∧ |morseQuad k 5 y| < 7 * δ / 4 ∧
      morseHyperbolicProd k 5 y < c_hyp_q q / 2}
  let C_all_cl : Set (CappedInterior U) := ⋃ q : Fin r, C_q_cl q
  let C_all_op : Set (CappedInterior U) := ⋃ q : Fin r, C_q_op q
  have hL₁_disj_Call : Disjoint L₁ C_all_cl := by
    rw [Set.disjoint_left]; intro z hzL hzC
    rcases Set.mem_iUnion.mp hzC with ⟨q, y, ⟨hyR, _, hyH⟩, rfl⟩
    have hgz := hL₁_lvl _ hzL
    have hyt : y ∈ (φ_q q).target := hcbRq q (by simpa [Metric.mem_closedBall, dist_zero_right] using hyR)
    rw [hquad_q q y hyt] at hgz
    have hle := hchyp_Dq q y (by simpa [Metric.mem_closedBall, dist_zero_right] using hyR)
      (by dsimp [c₁] at hgz; linarith) hzL
    linarith [hchyp_pos q]
  have hCall_cl_cpt : IsCompact C_all_cl := isCompact_iUnion fun q => by
    have hsub : IsCompact {y : Euc 5 | y ∈ Metric.closedBall (0 : Euc 5) (R_q q) ∧ |morseQuad k 5 y| ≤ 2 * δ ∧
        morseHyperbolicProd k 5 y ≤ 3 * c_hyp_q q / 4} :=
      (isCompact_closedBall _ _).of_isClosed_subset
        (isClosed_closedBall.inter ((isClosed_le (continuous_abs.comp hquad_k_cont) continuous_const).inter
          (isClosed_le (contDiff_morseHyperbolicProd k 5).continuous continuous_const))) (fun _ h => h.1)
    have hEq : {y : Euc 5 | ‖y‖ ≤ R_q q ∧ |morseQuad k 5 y| ≤ 2 * δ ∧ morseHyperbolicProd k 5 y ≤ 3 * c_hyp_q q / 4} =
        {y : Euc 5 | y ∈ Metric.closedBall (0 : Euc 5) (R_q q) ∧ |morseQuad k 5 y| ≤ 2 * δ ∧
        morseHyperbolicProd k 5 y ≤ 3 * c_hyp_q q / 4} := by ext y; simp [Metric.mem_closedBall, dist_zero_right]
    dsimp only [C_q_cl]; rw [hEq]; exact hsub.image_of_continuousOn ((hφqs_sm q).continuousOn.mono (by exact fun _ hy => hcbRq q hy.1))
  have hCall_op_open : IsOpen C_all_op := isOpen_iUnion fun q => by
    have hEq : C_q_op q = (φ_q q).source ∩ (φ_q q) ⁻¹' {y : Euc 5 | ‖y‖ < R_q q ∧ |morseQuad k 5 y| < 7 * δ / 4 ∧
        morseHyperbolicProd k 5 y < c_hyp_q q / 2} := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩
        have hyt : y ∈ (φ_q q).target := hcbRq q (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hy.1.le))
        exact ⟨(φ_q q).map_target hyt, by change ‖φ_q q ((φ_q q).symm y)‖ < _ ∧ _ ∧ _; rwa [(φ_q q).right_inv hyt]⟩
      · rintro ⟨hz, hy⟩; exact ⟨φ_q q z, hy, (φ_q q).left_inv hz⟩
    rw [hEq]; exact (φ_q q).continuousOn.isOpen_inter_preimage (φ_q q).open_source
      ((isOpen_lt continuous_norm continuous_const).inter
        ((isOpen_lt (continuous_abs.comp hquad_k_cont) continuous_const).inter
          (isOpen_lt (contDiff_morseHyperbolicProd k 5).continuous continuous_const)))
  -- Step 5: Normalize `X_new` ONCE on `K_dn := (B5 ∩ {a₀ - η/2 ≤ g ≤ g p_i - δ/2}) \ C_all_op`!
  let K_dn : Set (CappedInterior U) := {w | w ∈ B5 ∧ a₀ - η / 2 ≤ g w ∧ g w ≤ g p_i - δ / 2} \ C_all_op
  have hKdn_cpt : IsCompact K_dn := by
    have hEq : {w : CappedInterior U | w ∈ B5 ∧ a₀ - η / 2 ≤ g w ∧ g w ≤ g p_i - δ / 2} =
        {w | w ∈ B5 ∧ a₀ - η / 2 ≤ F w.1 ∧ F w.1 ≤ g p_i - δ / 2} := by
      ext w; simp only [Set.mem_ofPred_eq, hFg]
    exact (hEq ▸ isCompact_closedWallWindow_height_slab hr_cont hr_prop hF_cont hF_bot hF_top _ _
      (by linarith) (by linarith)).diff hCall_op_open
  have hKdn_pos : ∀ w ∈ K_dn, 0 < X_new.lieDeriv g w := fun w hw =>
    (hXnew_pos w).mpr fun hc => by
      rcases honly_crit w hw.1.1 (by linarith [hw.1.2.1]) (by linarith [hw.1.2.2]) hc with hg_eq | ⟨q, rfl⟩
      · linarith [hw.1.2.2]
      · apply hw.2
        refine Set.mem_iUnion.mpr ⟨q, 0, ⟨by simp [hRq_pos q], ?_, ?_⟩, by rw [← hφqp q, (φ_q q).left_inv (hQq_src q)]⟩
        · simp [morseQuad]; positivity
        · have h0 : negNormSq k 5 0 = 0 := Finset.sum_eq_zero fun _ _ => by simp
          rw [morseHyperbolicProd, h0, zero_mul]; exact half_pos (hchyp_pos q)
  obtain ⟨X_dn, W_dn, K_supp_dn, hWdn_open, hKdn_Wdn, _, hKsdn_cpt, _, hXdn_van, hXdn_col, hXdn_g, hXdn_pos⟩ :=
    exists_compact_scalar_normalization_vf hg X_new hKdn_cpt isOpen_univ (Set.subset_univ _) hKdn_pos
  obtain ⟨Φ_dn, hΦdn0, hΦdn_add, _, hΦdn_sm, hΦdn_curve, hΦdn_deriv⟩ :=
    X_dn.exists_global_smooth_flow_compact_support hKsdn_cpt hXdn_van
  have hXdn_walls_W :
      (∀ (j : ℕ) (w : CappedInterior U), w ∈ W_dn → |r_sm w.1 - slabCut (2 * j)| ≤ δ_wall (2 * j) →
        if s then 0 < X_dn.lieDeriv (r_sm ∘ Subtype.val) w else X_dn.lieDeriv (r_sm ∘ Subtype.val) w < 0) ∧
      (∀ (j : ℕ) (w : CappedInterior U), w ∈ W_dn → |r_sm w.1 - slabCut (2 * j + 1)| ≤ δ_wall (2 * j + 1) →
        if s then X_dn.lieDeriv (r_sm ∘ Subtype.val) w < 0 else 0 < X_dn.lieDeriv (r_sm ∘ Subtype.val) w) := by
    have hlie : ∀ w ∈ W_dn, X_dn.lieDeriv (r_sm ∘ Subtype.val) w =
        (X_new.lieDeriv g w)⁻¹ * X_new.lieDeriv (r_sm ∘ Subtype.val) w := fun w hw => by
      change mfderivReal 5 (r_sm ∘ Subtype.val) w (X_dn.toFun w) = _
      rw [hXdn_col w hw, map_smul, smul_eq_mul]; rfl
    constructor
    · intro j w hw hwall; rw [hlie w hw]; have hinv := inv_pos.mpr (hXdn_pos w hw); have h1 := hXnew_walls.1 j w hwall
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢
      · exact mul_neg_of_pos_of_neg hinv h1
      · exact mul_pos hinv h1
    · intro j w hw hwall; rw [hlie w hw]; have hinv := inv_pos.mpr (hXdn_pos w hw); have h1 := hXnew_walls.2 j w hwall
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢
      · exact mul_pos hinv h1
      · exact mul_neg_of_pos_of_neg hinv h1
  have hKmid_sub_Kdn : K_mid ⊆ K_dn := fun w hw => by
    have hlo : a_mid ≤ g w := hw.2.1
    have hhi : g w ≤ b_mid := hw.2.2
    dsimp only [a_mid, b_mid] at hlo hhi
    refine ⟨⟨hw.1, by linarith, by linarith⟩, ?_⟩
    intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨q, y, ⟨hyR, hyq, _⟩, rfl⟩
    have hyt : y ∈ (φ_q q).target := hcbRq q (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hyR.le))
    have h1 := hquad_q q y hyt; have h2 := (abs_lt.mp hyq).2
    linarith
  have hXdn_eq_Xsep : ∀ w ∈ W_mid, w ∈ W_dn → X_dn.toFun w = X_sep.toFun w := fun w hwM hwD => by
    rw [hXdn_col w hwD, hXnew_lie_g w]
    change (X_a.lieDeriv g w)⁻¹ • (X_a.toFun w + X_a.lieDeriv g w • Y_tot.toFun w) = X₀_mid.toFun w + Y_tot.toFun w
    rw [smul_add, smul_smul, inv_mul_cancel₀ (hXa_pos_Wmid w hwM).ne', one_smul, hX₀mid_col w hwM]
  have hΦdn_eq_Φsep_Sdesc : ∀ w ∈ S_desc_i, Φ_dn (c₁ - c₂) w = Φ_sep (c₁ - c₂) w := fun w hw =>
    flow_eq_of_vf_eq_on_Ioo_local_5d (p_lo := a_mid) (q_hi := b_mid)
      hg hΦsep0 hΦdn0 hΦsep_sm.continuous hΦsep_curve hΦdn_curve hΦsep_deriv
      (hWmid_open.inter hWdn_open) (fun z hz => hXsep_g z hz.1)
      (fun z hz _ => hXdn_eq_Xsep z hz.1 hz.2)
      ⟨by rw [hSdesc_lvl w hw]; dsimp [a_mid, c₂]; linarith, by rw [hSdesc_lvl w hw]; dsimp [c₂, b_mid]; linarith⟩
      ⟨by rw [hSdesc_lvl w hw]; dsimp [a_mid, c₁, c₂]; linarith, by rw [hSdesc_lvl w hw]; dsimp [c₁, c₂, b_mid]; linarith⟩
      (fun τ hτ => by
        have htr := hΦsep_Sdesc_trap w hw τ hτ
        have hIcc : τ ∈ Set.Icc (c₁ - c₂) 0 := by rwa [Set.uIcc_of_ge (by dsimp [c₁, c₂]; linarith)] at hτ
        refine ⟨htr.2.2, hKdn_Wdn (hKmid_sub_Kdn ⟨hB3_B5 (openWallWindow_subset_closed _ _ _ _ htr.1), ?_, ?_⟩)⟩
        · rw [htr.2.1]; dsimp [a_mid, c₁] at *; linarith [hIcc.1]
        · rw [htr.2.1]; dsimp [c₂, b_mid] at *; linarith [hIcc.2])
  -- Step 6: Choose `ε_hyp_i ∈ (0, δ^2)` so every `z ∈ C_p` with `g z ∈ [g p_i - 15δ/16, g p_i - 9δ/16]` lands in `C_all_clᶜ`!
  let W₀_i : Set (CappedInterior U) :=
    W_dn ∩ {w | c₂ - r_buf < g w} ∩ (φ_i.source ∩ φ_i ⁻¹' Metric.ball (0 : Euc 5) (85 * R_i / 100))
  have hW₀i_open : IsOpen W₀_i :=
    (hWdn_open.inter (isOpen_lt continuous_const hg.continuous)).inter
      (φ_i.continuousOn.isOpen_inter_preimage φ_i.open_source Metric.isOpen_ball)
  have hXdn_col_mi : ∀ w ∈ W₀_i, X_dn.toFun w = (X_morse_i.lieDeriv g w)⁻¹ • X_morse_i.toFun w := fun w hw => by
    have hw85 : w ∈ φ_i.symm '' Metric.closedBall (0 : Euc 5) (85 * R_i / 100) :=
      ⟨φ_i w, Metric.ball_subset_closedBall hw.2.2, φ_i.left_inv hw.2.1⟩
    have hEq := hXnew_eq_mi_hi w hw85 hw.1.2.le
    rw [hXdn_col w hw.1.1]
    have hlie : X_new.lieDeriv g w = X_morse_i.lieDeriv g w := by
      change mfderivReal 5 g w (X_new.toFun w) = _; rw [hEq]; rfl
    rw [hlie, hEq]
  have hXm_lie_ball_i : ∀ y ∈ Metric.closedBall (0 : Euc 5) (9 * R_i / 10),
      X_morse_i.lieDeriv g (φ_i.symm y) = 2 * ‖y‖ ^ 2 := fun y hy => by
    have hyt : y ∈ φ_i.target := hcbRi (Metric.closedBall_subset_closedBall (by linarith) hy)
    rw [hXmi_lie _ (φ_i.map_target hyt), hχmi_one _ ⟨y, hy, rfl⟩, one_mul, φ_i.right_inv hyt]
  have hcore_lands_L₁ : ∀ y : Euc 5, posNormSq k 5 y = 0 →
      9 * δ / 16 ≤ negNormSq k 5 y → negNormSq k 5 y ≤ 15 * δ / 16 →
      Φ_dn (c₁ - g (φ_i.symm y)) (φ_i.symm y) ∈ L₁ := by
    intro y hpos0 hneg_lo hneg_hi
    let r₀ : ℝ := negNormSq k 5 y
    have hy_norm_sq : ‖y‖ ^ 2 = r₀ := by have := negNormSq_add_posNormSq k 5 y; linarith
    have hy_tgt : y ∈ φ_i.target := hcbRi (Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]; nlinarith [norm_nonneg y, h16δ_Ri]))
    have hgy : g (φ_i.symm y) = g p_i - r₀ := by
      rw [hquad_i y hy_tgt, morseQuad_eq_pos_sub_neg, hpos0]; ring
    let τ_tgt : ℝ := c₂ - g (φ_i.symm y)
    have hτ_eq : r₀ - τ_tgt = 3 * δ := by dsimp [τ_tgt, c₂]; linarith
    let τ_lo : ℝ := τ_tgt - min (r_buf / 2) (δ / 4)
    let τ_hi : ℝ := δ / 16
    have hseg_W₀ : ∀ τ ∈ Set.Ioo τ_lo τ_hi, φ_i.symm (Real.sqrt ((r₀ - τ) / r₀) • y) ∈ W₀_i := by
      intro τ hτ
      have hr₀_lo : 9 * δ / 16 ≤ r₀ := hneg_lo
      have hr₀_hi : r₀ ≤ 15 * δ / 16 := hneg_hi
      have hpos_div : 0 < (r₀ - τ) / r₀ := div_pos (by dsimp [τ_hi] at hτ; linarith [hτ.2]) (by linarith)
      let yτ : Euc 5 := Real.sqrt ((r₀ - τ) / r₀) • y
      have hyτ_nsq : ‖yτ‖ ^ 2 = r₀ - τ := by
        dsimp only [yτ]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt hpos_div.le, hy_norm_sq, div_mul_cancel₀ _ (by linarith : r₀ ≠ 0)]
      have hyτ_lt8 : ‖yτ‖ < 85 * R_i / 100 := by
        have h1 : r₀ - τ < 16 * δ := by
          have : min (r_buf / 2) (δ / 4) ≤ δ / 4 := min_le_right _ _
          dsimp [τ_lo] at hτ; linarith [hτ.1]
        nlinarith [norm_nonneg yτ, h16δ_Ri]
      have hyτ_tgt : yτ ∈ φ_i.target := hcbRi (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith))
      have hgyτ : g (φ_i.symm yτ) = g p_i - (r₀ - τ) := by
        have hpτ : posNormSq k 5 yτ = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj0 : y j = 0 := sq_eq_zero_iff.mp (by
            have hle : (y j) ^ 2 ≤ posNormSq k 5 y :=
              Finset.single_le_sum (f := fun l : Fin 5 => (y l) ^ 2) (fun _ _ => sq_nonneg _) hj
            linarith [sq_nonneg (y j)])
          change (Real.sqrt ((r₀ - τ) / r₀) * y j) ^ 2 = 0; rw [hj0, mul_zero, zero_pow two_ne_zero]
        have hnτ : negNormSq k 5 yτ = r₀ - τ := by have := negNormSq_add_posNormSq k 5 yτ; linarith
        rw [hquad_i yτ hyτ_tgt, morseQuad_eq_pos_sub_neg, hpτ, hnτ]; ring
      have hO1_yτ : φ_i.symm yτ ∈ O1 :=
        (hBi_sub ⟨yτ, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith), rfl⟩).1
      have hrb : min (r_buf / 2) (δ / 4) ≤ r_buf / 2 := min_le_left _ _
      have hq4 : min (r_buf / 2) (δ / 4) ≤ δ / 4 := min_le_right _ _
      refine ⟨⟨hKdn_Wdn (hKmid_sub_Kdn ⟨openWallWindow_subset_closed _ _ _ _ (hO3_O5 (hO1_O3 hO1_yτ)),
        by rw [hgyτ]; dsimp [a_mid, c₂, τ_lo] at hτ ⊢; linarith [hτ.1],
        by rw [hgyτ]; dsimp [b_mid, τ_hi] at hτ ⊢; linarith [hτ.2]⟩),
        by change c₂ - r_buf < g (φ_i.symm yτ); rw [hgyτ]; dsimp [τ_lo] at hτ; linarith [hτ.1]⟩,
        φ_i.map_target hyτ_tgt,
        by change φ_i (φ_i.symm yτ) ∈ Metric.ball 0 (85 * R_i / 100)
           rw [φ_i.right_inv hyτ_tgt, Metric.mem_ball, dist_zero_right]; exact hyτ_lt8⟩
    have hr₀_lo : 9 * δ / 16 ≤ r₀ := hneg_lo
    have hr₀_hi : r₀ ≤ 15 * δ / 16 := hneg_hi
    have hrad := morse_desc_radial_flow_eq_wt hφi_sm hφis_sm hRi_pos hcbRi hXmi_cv hXm_lie_ball_i
      hΦdn0 hΦdn_curve hXdn_col_mi (by linarith : 0 < r₀) hpos0 rfl
      (τ_lo := τ_lo) (τ_hi := τ_hi) (τ_tgt := τ_tgt)
      ⟨by dsimp [τ_lo]; linarith [lt_min (half_pos hrbuf_pos) (by positivity : 0 < δ / 4)], by dsimp [τ_hi]; positivity⟩
      ⟨by dsimp [τ_lo]; linarith [lt_min (half_pos hrbuf_pos) (by positivity : 0 < δ / 4)], by dsimp [τ_hi]; linarith⟩
      (by dsimp [τ_hi]; linarith)
      (by have : min (r_buf / 2) (δ / 4) ≤ δ / 4 := min_le_right _ _; dsimp [τ_lo]; nlinarith [h16δ_Ri])
      hseg_W₀
    let y_s : Euc 5 := Real.sqrt ((r₀ - τ_tgt) / r₀) • y
    have hys_Sdesc : φ_i.symm y_s ∈ S_desc_i := by
      have hp0 : posNormSq k 5 y_s = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj0 : y j = 0 := sq_eq_zero_iff.mp (by
          have hle : (y j) ^ 2 ≤ posNormSq k 5 y :=
            Finset.single_le_sum (f := fun l : Fin 5 => (y l) ^ 2) (fun _ _ => sq_nonneg _) hj
          linarith [sq_nonneg (y j)])
        change (Real.sqrt ((r₀ - τ_tgt) / r₀) * y j) ^ 2 = 0; rw [hj0, mul_zero, zero_pow two_ne_zero]
      have hn : negNormSq k 5 y_s = (Real.sqrt (3 * δ)) ^ 2 := by
        have hnsq : ‖y_s‖ ^ 2 = 3 * δ := by
          dsimp only [y_s]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt (div_nonneg (by linarith) (by linarith)), hy_norm_sq, div_mul_cancel₀ _ (by linarith : r₀ ≠ 0), hτ_eq]
        rw [Real.sq_sqrt (by positivity)]; have := negNormSq_add_posNormSq k 5 y_s; linarith
      obtain ⟨u, hu_sph, hu_eq⟩ := mem_range_embNeg5_wt_sphere hk_le5 (Real.sqrt_pos.mpr (by positivity)) hn hp0
      exact ⟨u, hu_sph, by dsimp only; rw [hu_eq]⟩
    have hsplit : Φ_dn (c₁ - g (φ_i.symm y)) (φ_i.symm y) = Φ_dn (c₁ - c₂) (Φ_dn τ_tgt (φ_i.symm y)) := by
      rw [hΦdn_add]; congr 1; dsimp [τ_tgt]; ring
    rw [hsplit, hrad, hΦdn_eq_Φsep_Sdesc _ hys_Sdesc]
    exact ⟨φ_i.symm y_s, hys_Sdesc, rfl⟩
  let Bad_i : Set (Euc 5) := {y ∈ Metric.closedBall (0 : Euc 5) (8 * R_i / 10) |
    -(15 * δ / 16) ≤ morseQuad k 5 y ∧ morseQuad k 5 y ≤ -(9 * δ / 16) ∧
    Φ_dn (c₁ - g (φ_i.symm y)) (φ_i.symm y) ∈ C_all_cl}
  have hBadi_cpt : IsCompact Bad_i := by
    have hmap_cont : ContinuousOn (fun y : Euc 5 => Φ_dn (c₁ - g (φ_i.symm y)) (φ_i.symm y))
        (Metric.closedBall (0 : Euc 5) (8 * R_i / 10)) :=
      hΦdn_sm.continuous.comp_continuousOn
        ((continuousOn_const.sub (hg.continuous.comp_continuousOn
          (hφis_sm.continuousOn.mono ((Metric.closedBall_subset_closedBall (by linarith)).trans hcbRi)))).prodMk
          (hφis_sm.continuousOn.mono ((Metric.closedBall_subset_closedBall (by linarith)).trans hcbRi)))
    have hcl1 : IsClosed (Metric.closedBall (0 : Euc 5) (8 * R_i / 10) ∩
        (fun y => Φ_dn (c₁ - g (φ_i.symm y)) (φ_i.symm y)) ⁻¹' C_all_cl) :=
      hmap_cont.preimage_isClosed_of_isClosed isClosed_closedBall hCall_cl_cpt.isClosed
    have hEq : Bad_i = (Metric.closedBall (0 : Euc 5) (8 * R_i / 10) ∩
        (fun y => Φ_dn (c₁ - g (φ_i.symm y)) (φ_i.symm y)) ⁻¹' C_all_cl) ∩
        {y | -(15 * δ / 16) ≤ morseQuad k 5 y ∧ morseQuad k 5 y ≤ -(9 * δ / 16)} := by
      ext y; exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h4⟩, h2, h3⟩, fun ⟨⟨h1, h4⟩, h2, h3⟩ => ⟨h1, h2, h3, h4⟩⟩
    rw [hEq]; exact (isCompact_closedBall _ _).of_isClosed_subset
      (hcl1.inter ((isClosed_le continuous_const hquad_k_cont).inter (isClosed_le hquad_k_cont continuous_const)))
      (fun _ h => h.1.1)
  have hεi_ex : ∃ ε_hyp_i > 0, ε_hyp_i < δ ^ 2 ∧ ∀ y ∈ Bad_i, ε_hyp_i < morseHyperbolicProd k 5 y := by
    have hδsq_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos'
    rcases Bad_i.eq_empty_or_nonempty with hBe | hBne
    · exact ⟨δ ^ 2 / 2, half_pos hδsq_pos, half_lt_self hδsq_pos, fun y hy => by rw [hBe] at hy; exact hy.elim⟩
    · obtain ⟨y₀, hy₀_B, hy₀_min⟩ := hBadi_cpt.exists_isMinOn hBne (contDiff_morseHyperbolicProd k 5).continuous.continuousOn
      have hH_pos : 0 < morseHyperbolicProd k 5 y₀ := by
        have hnn : 0 ≤ morseHyperbolicProd k 5 y₀ :=
          mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        refine lt_of_le_of_ne hnn fun h0 => ?_
        have hdiff := morseQuad_eq_pos_sub_neg k 5 y₀
        have hneg_ge : 9 * δ / 16 ≤ negNormSq k 5 y₀ := by
          have : 0 ≤ posNormSq k 5 y₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _; linarith [hy₀_B.2.2.1]
        have hpos0 : posNormSq k 5 y₀ = 0 := (mul_eq_zero.mp h0.symm).resolve_left (by linarith)
        have hneg_le : negNormSq k 5 y₀ ≤ 15 * δ / 16 := by linarith [hy₀_B.2.1]
        exact Set.disjoint_left.mp hL₁_disj_Call (hcore_lands_L₁ y₀ hpos0 hneg_ge hneg_le) hy₀_B.2.2.2
      exact ⟨min (δ ^ 2 / 2) (morseHyperbolicProd k 5 y₀ / 2), lt_min (half_pos hδsq_pos) (half_pos hH_pos),
        lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδsq_pos),
        fun y hy => lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le (half_lt_self hH_pos) (hy₀_min hy))⟩
  obtain ⟨ε_hyp_i, hεi_pos, hεi_lt, hεi_bad⟩ := hεi_ex
  -- Step 7: Build `C_p`, `ρ_mid`, `T_up`, `T_dn`, and glue into `(T_r, ρ)`!
  let C_p : Set (CappedInterior U) := φ_i.symm '' {y : Euc 5 | ‖y‖ ≤ R_i ∧ |morseQuad k 5 y| ≤ 2 * δ ∧
    morseHyperbolicProd k 5 y ≤ ε_hyp_i}
  obtain ⟨ρ_mid, hCp_cpt, hpi_Cp, hCp_ball8, hCp_band, hρmid_sm, hρmid_Icc, hρmid_van, hρmid_one, hρmid_inv⟩ :=
    morse_cylinder_pack_local hg hpi_src hφip hφi_sm hφis_sm hquad_i (R := R_i) (δ := δ) (ε_hyp := ε_hyp_i)
      hRi_pos hδ_pos' hεi_pos hcbRi hεi_lt (by linarith) hXmi_inv
  have hCp_ball85 : C_p ⊆ φ_i.symm '' Metric.closedBall (0 : Euc 5) (85 * R_i / 100) :=
    hCp_ball8.trans (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith)))
  have hCp_Bi : C_p ⊆ φ_i.symm '' Metric.closedBall (0 : Euc 5) R_i :=
    hCp_ball8.trans (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith)))
  have hCp_O1 : C_p ⊆ O1 := hCp_Bi.trans (hBi_sub.trans Set.inter_subset_left)
  obtain ⟨T_up, ρ_up, ε_up, hTup_cpt, hTup_O3, hTup_band, hρup_sm, hρup_Icc, hρup_van,
      hXnew_up_inv, hεup_pos, hεup_δ8, hseam_up⟩ :=
    exists_wall_trapped_upper_tube_5d hr_cont hr_prop hr_int hslab_mono hδ_pos hF_cont hF_bot hF_top hFg hg
      hXnew_pos hXnew_walls (b₀ := b₀) hRi_pos hδ_pos' hη_pos hδ_η (by linarith) (by linarith) (by linarith) hcbRi
      (fun w hw hgw => hXnew_eq_mi_hi w hw (by dsimp [c₂]; linarith))
      (fun w hw hlo hhi hc => by
        rcases honly_crit w (hB3_B5 hw) (by linarith) (by linarith) hc with hg_eq | ⟨q, rfl⟩
        · linarith
        · have := hQ_lvl q; linarith)
      hCp_cpt hCp_ball8 hCp_O1 hρmid_sm hρmid_Icc hρmid_van hρmid_inv
  obtain ⟨hΦneg0, hΦneg_add, hΦneg_sm, hΦneg_deriv⟩ :=
    neg_vf_flow_props_5d hΦdn0 hΦdn_add hΦdn_sm hΦdn_deriv
  let W₀_q : Fin r → Set (CappedInterior U) := fun q =>
    W_dn ∩ {w | g w < c₁ + r_buf} ∩ ((φ_q q).source ∩ (φ_q q) ⁻¹' Metric.ball (0 : Euc 5) (85 * R_q q / 100))
  have hW₀q_open : ∀ q, IsOpen (W₀_q q) := fun q =>
    (hWdn_open.inter (isOpen_lt hg.continuous continuous_const)).inter
      ((φ_q q).continuousOn.isOpen_inter_preimage (φ_q q).open_source Metric.isOpen_ball)
  have hXdn_col_mq : ∀ q, ∀ w ∈ W₀_q q, X_dn.toFun w = ((X_morse_q q).lieDeriv g w)⁻¹ • (X_morse_q q).toFun w := fun q w hw => by
    have hw85 : w ∈ (φ_q q).symm '' Metric.closedBall (0 : Euc 5) (85 * R_q q / 100) :=
      ⟨φ_q q w, Metric.ball_subset_closedBall hw.2.2, (φ_q q).left_inv hw.2.1⟩
    have hEq := hXnew_eq_mq_lo q w hw85 hw.1.2.le
    rw [hXdn_col w hw.1.1]
    have hlie : X_new.lieDeriv g w = (X_morse_q q).lieDeriv g w := by
      change mfderivReal 5 g w (X_new.toFun w) = _; rw [hEq]; rfl
    rw [hlie, hEq]
  have hWall_sub_q : ∀ q : Fin r,
      ((φ_q q).symm '' {y : Euc 5 | ‖y‖ ≤ 8 * R_q q / 10 ∧ |morseQuad k 5 y| ≤ 2 * δ ∧
        c_hyp_q q / 2 ≤ morseHyperbolicProd k 5 y ∧ morseHyperbolicProd k 5 y ≤ c_hyp_q q}) ⊆ W₀_q q := fun q => by
    rintro _ ⟨y, ⟨hyR, hyq, hyHlo, _⟩, rfl⟩
    have hyt : y ∈ (φ_q q).target := hcbRq q (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith [hRq_pos q]))
    have hgy : g ((φ_q q).symm y) = c + morseQuad k 5 y := hquad_q q y hyt
    have hmemBq : (φ_q q).symm y ∈ (φ_q q).symm '' Metric.closedBall (0 : Euc 5) (R_q q) :=
      ⟨y, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith [hRq_pos q]), rfl⟩
    have hO5_y : (φ_q q).symm y ∈ O5 := hBq_O5 q hmemBq
    have hnot_op : (φ_q q).symm y ∉ C_all_op := by
      intro hmem
      rcases Set.mem_iUnion.mp hmem with ⟨q', y', ⟨hy'R, _, hy'H⟩, hEq⟩
      by_cases hqq' : q' = q
      · subst hqq'
        have hy't : y' ∈ (φ_q q').target := hcbRq q' (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hy'R.le))
        have hyy' : y' = y := by have := congrArg (φ_q q') hEq; rwa [(φ_q q').right_inv hy't, (φ_q q').right_inv hyt] at this
        rw [hyy'] at hy'H; linarith
      · have hmemBq' : (φ_q q).symm y ∈ (φ_q q').symm '' Metric.closedBall (0 : Euc 5) (R_q q') :=
          ⟨y', Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hy'R.le), hEq⟩
        exact Set.disjoint_left.mp (hBq_Bq_disj q q' (Ne.symm hqq')) hmemBq hmemBq'
    refine ⟨⟨hKdn_Wdn ⟨⟨openWallWindow_subset_closed _ _ _ _ hO5_y,
        by rw [hgy]; linarith [(abs_le.mp hyq).1], by rw [hgy]; linarith [(abs_le.mp hyq).2]⟩, hnot_op⟩,
      by change g ((φ_q q).symm y) < c₁ + r_buf; rw [hgy]; dsimp [c₁]; linarith [(abs_le.mp hyq).2]⟩,
      (φ_q q).map_target hyt,
      by change φ_q q ((φ_q q).symm y) ∈ Metric.ball 0 (85 * R_q q / 100)
         rw [(φ_q q).right_inv hyt, Metric.mem_ball, dist_zero_right]; linarith [hRq_pos q]⟩
  have hK₀dn_sub : C_p ∩ {w | (-g p_i) + δ / 2 ≤ -g w ∧ -g w ≤ (-g p_i) + δ} ⊆ W₀_i ∩ W_dn := by
    intro w ⟨hwCp, hlo, hhi⟩
    have hwW : w ∈ W_dn := hKdn_Wdn (hKmid_sub_Kdn ⟨openWallWindow_subset_closed _ _ _ _ (hO3_O5 (hO1_O3 (hCp_O1 hwCp))),
      by dsimp [a_mid]; linarith, by dsimp [b_mid]; linarith⟩)
    rcases hCp_ball8 hwCp with ⟨y, hy8, rfl⟩
    have hyt : y ∈ φ_i.target := hcbRi (Metric.closedBall_subset_closedBall (by linarith) hy8)
    exact ⟨⟨⟨hwW, by change c₂ - r_buf < g (φ_i.symm y); dsimp [c₂]; linarith⟩, φ_i.map_target hyt,
      by change φ_i (φ_i.symm y) ∈ Metric.ball 0 (85 * R_i / 100); rw [φ_i.right_inv hyt]; exact Metric.closedBall_subset_ball (by linarith) hy8⟩, hwW⟩
  have hXdn_morse_col : ∀ w ∈ W₀_i,
      X_dn.neg.toFun w = (X_morse_i.neg.lieDeriv (fun z => -g z) w)⁻¹ • X_morse_i.neg.toFun w := fun w hw => by
    rw [neg_vf_lieDeriv_neg_5d X_morse_i hg w]
    change (-1 : ℝ) • X_dn.toFun w = (X_morse_i.lieDeriv g w)⁻¹ • ((-1 : ℝ) • X_morse_i.toFun w)
    rw [hXdn_col_mi w hw, smul_comm]
  have hflow_dn_O5 : ∀ z ∈ C_p, (-g p_i) + 9 * δ / 16 ≤ -g z → -g z ≤ (-g p_i) + 15 * δ / 16 →
      ∀ t ∈ Set.Icc (-(δ / 16)) ((-a₀) - ((-g p_i) + 3 * δ / 4) + δ / 16), Φ_dn (-t) z ∈ O5 ∧ Φ_dn (-t) z ∈ W_dn := by
    intro z hzCp hlo hhi t ht
    by_cases ht0 : t ≤ 0
    · have h1 := wall_window_trapping_normalized_forward hr_int hslab_mono hδ_pos hg hΦdn0 hΦdn_sm.continuous
        hΦdn_deriv hWdn_open hXdn_g hXdn_walls_W (a_lo := g p_i - 15 * δ / 16) (b_hi := g p_i - δ / 2)
        (fun w hw => hKdn_Wdn (hKmid_sub_Kdn ⟨hB3_B5 hw.1, by dsimp [a_mid]; linarith [hw.2.1], by dsimp [b_mid]; linarith [hw.2.2]⟩))
        (hCp_O1 hzCp) (by linarith : g p_i - 15 * δ / 16 ≤ g z) (by linarith : 0 ≤ -t)
        (by linarith [ht.1]) (-t) ⟨by linarith, le_rfl⟩
      exact ⟨hO3_O5 h1.1, h1.2.2⟩
    · push Not at ht0
      have hphase1 : ∀ τ ∈ Set.Icc (c₁ - g z) 0, Φ_dn τ z ∈ O3 ∧ g (Φ_dn τ z) = g z + τ ∧ Φ_dn τ z ∈ W_dn := by
        have hraw := wall_window_trapping_normalized_backward hr_int hslab_mono hδ_pos hg hΦdn0 hΦdn_add hΦdn_sm hΦdn_deriv
          hWdn_open hXdn_g hXdn_walls_W (a_lo := c₁) (b_hi := g p_i - δ / 2)
          (fun w hw => hKdn_Wdn (hKmid_sub_Kdn ⟨hB3_B5 hw.1, by dsimp [a_mid, c₁] at *; linarith [hw.2.1], by dsimp [b_mid]; linarith [hw.2.2]⟩))
          (hCp_O1 hzCp) (by linarith : g z ≤ g p_i - δ / 2)
          (by dsimp [c₁]; linarith : 0 ≤ g z - c₁) (by linarith)
        intro τ hτ; exact hraw τ ⟨by linarith [hτ.1], hτ.2⟩
      by_cases hmid : c₁ - g z ≤ -t
      · have h1 := hphase1 (-t) ⟨hmid, by linarith⟩
        exact ⟨hO3_O5 h1.1, h1.2.2⟩
      · push Not at hmid
        let x₁ : CappedInterior U := Φ_dn (c₁ - g z) z
        have hx₁_p := hphase1 (c₁ - g z) ⟨le_rfl, by dsimp [c₁]; linarith⟩
        have hx₁_O3 : x₁ ∈ O3 := hx₁_p.1
        have hx₁_g : g x₁ = c + 2 * δ := by have := hx₁_p.2.1; dsimp [c₁] at this ⊢; linarith
        have hx₁_not_Call : x₁ ∉ C_all_cl := by
          intro hx₁_in
          rcases hzCp with ⟨y, ⟨hyR, hyq, hyH⟩, rfl⟩
          have hyt : y ∈ φ_i.target := hcbRi (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hyR))
          have hy8 : y ∈ Metric.closedBall (0 : Euc 5) (8 * R_i / 10) := by
            rcases hCp_ball8 ⟨y, ⟨hyR, hyq, hyH⟩, rfl⟩ with ⟨y', hy'8, hEq⟩
            have hy't : y' ∈ φ_i.target := hcbRi (Metric.closedBall_subset_closedBall (by linarith) hy'8)
            have hyy' : y' = y := by have := congrArg φ_i hEq; rwa [φ_i.right_inv hy't, φ_i.right_inv hyt] at this
            rwa [← hyy']
          have hy_bad : y ∈ Bad_i := ⟨hy8, by rw [hquad_i y hyt] at hhi; linarith, by rw [hquad_i y hyt] at hlo; linarith, hx₁_in⟩
          linarith [hεi_bad y hy_bad]
        have hphase2 := downward_flow_avoids_fin_hyperbolic_cores_A5 hr_int hslab_mono hδ_pos hg hφq_sm hφqs_sm hquad_q
          (R_q := R_q) (h_op := 7 * δ / 4) (h_j := 2 * δ) (c_hyp_q := c_hyp_q)
          (a_lo := a₀ - η / 2) (c_top := g p_i - δ / 2)
          (by linarith) (by positivity) hchyp_pos hcbRq
          (fun q => by have := hchyp_lt q; linarith)
          (fun q => by have := h16δ_Rq q; linarith)
          (by linarith)
          (fun q w hw => hXmq_inv q _ (contDiff_morseHyperbolicProd k 5)
            (fun y => by
              have h1 := (morse_hyperbolic_bump_invariant k 5 contDiff_id y).2
              simpa using h1) w hw)
          hΦdn0 hΦdn_add hΦdn_sm hΦdn_deriv hWdn_open hW₀q_open hXdn_g hXdn_col_mq hXdn_walls_W
          (fun w hw h1 h2 h3 => hKdn_Wdn ⟨⟨hw, h1, h2⟩, h3⟩) hWall_sub_q hx₁_O3 hx₁_g hx₁_not_Call
          (T_lo := -t - (c₁ - g z)) (by rw [hx₁_g]; dsimp [c₁]; linarith [ht.2, hδ_η]) (by linarith)
          (-t - (c₁ - g z)) ⟨le_rfl, by linarith⟩
        have hrew : Φ_dn (-t - (c₁ - g z)) x₁ = Φ_dn (-t) z := by
          dsimp only [x₁]; rw [hΦdn_add]; congr 1; ring
        rw [hrew] at hphase2
        exact ⟨hphase2.1, hphase2.2.2⟩
  have hUmid_neg_eq : {w : CappedInterior U | |(-g w) - (-g p_i)| < 2 * δ} = {w | |g w - g p_i| < 2 * δ} := by
    ext w; simp only [Set.mem_ofPred_eq]; rw [show (-g w) - (-g p_i) = -(g w - g p_i) by ring, abs_neg]
  obtain ⟨T_dn, ρ_dn, ε_dn, hTdn_cpt, hTdn_W, hTdn_band, hTdn_mem, hρdn_sm, hρdn_Icc, hρdn_van,
      _, hρdn_inv_neg, hεdn_pos, hεdn_δ8, hseam_dn_neg⟩ :=
    exists_half_tube_from_normalized_vf_local (f := fun w => -g w) hg.neg (p := p_i) (b₀ := -a₀)
      hδ_pos' hη_pos hδ_η (by linarith) hCp_cpt (by rwa [hUmid_neg_eq]) hρmid_Icc
      (fun w hw => hρmid_van w (by rwa [show (-g w) - (-g p_i) = -(g w - g p_i) by ring, abs_neg] at hw))
      (X_morse := X_morse_i.neg)
      (fun w hw => by
        change mfderivReal 5 ρ_mid w ((-1 : ℝ) • X_morse_i.toFun w) = 0
        rw [map_smul, smul_eq_mul, hρmid_inv w (by rwa [show (-g w) - (-g p_i) = -(g w - g p_i) by ring, abs_neg] at hw), mul_zero])
      (X_up := X_dn.neg) hWdn_open hW₀i_open hK₀dn_sub
      (fun w hw => by rw [neg_vf_lieDeriv_neg_5d X_dn hg w]; exact hXdn_g w hw)
      hXdn_morse_col hΦneg0 hΦneg_add hΦneg_sm hΦneg_deriv
      (fun z hz hlo hhi t ht => (hflow_dn_O5 z hz hlo hhi t ht).2)
  have hTdn_O5 : T_dn ⊆ O5 := fun x hx => by
    obtain ⟨z, hzCp, hlo, hhi, t, ht, rfl⟩ := hTdn_mem x hx; exact (hflow_dn_O5 z hzCp hlo hhi t ht).1
  have hXnew_dn_inv : ∀ w ∈ T_dn, g w ∈ Set.Ioo a₀ (g p_i - 3 * δ / 4) → X_new.lieDeriv ρ_dn w = 0 := by
    intro w hw hgw
    have h1 := hρdn_inv_neg w hw ⟨by linarith [hgw.2], by linarith [hgw.1]⟩
    unfold SmoothVectorField.neg at h1; rw [SmoothVectorField.lieDeriv_smul] at h1
    have h2 : X_dn.lieDeriv ρ_dn w = 0 := by linarith
    change mfderivReal 5 ρ_dn w (X_dn.toFun w) = 0 at h2
    rw [hXdn_col w (hTdn_W hw), map_smul, smul_eq_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (inv_ne_zero (hXdn_pos w (hTdn_W hw)).ne')
  obtain ⟨ρ, hTr_cpt, hTr_band, hpi_Tr, hρ_sm, hρ_Icc, hρ_van, hρ_one, hρ_inv⟩ :=
    glue_milnor_tube_and_bump_single_vf hg (X_glob := X_new) (a₀ := a₀) (b₀ := b₀) hδ_pos' hη_pos (by linarith) (by linarith)
      hCp_cpt hpi_Cp (fun w hw => ⟨by linarith [(abs_le.mp (hCp_band w hw)).1], by linarith [(abs_le.mp (hCp_band w hw)).2]⟩)
      hρmid_sm hρmid_Icc hρmid_van hρmid_one
      (fun w hwCp hgw => by
        rw [hXnew_eq_mi_hi w (hCp_ball85 hwCp) (by dsimp [c₂]; linarith [(abs_lt.mp hgw).1])]; exact hρmid_inv w hgw)
      hTup_cpt (fun w hw => ⟨by linarith [(hTup_band hw).1], by linarith [(hTup_band hw).2]⟩)
      hρup_sm hρup_Icc hρup_van hXnew_up_inv hεup_pos hεup_δ8 hseam_up
      hTdn_cpt (fun w hw => ⟨by linarith [(hTdn_band hw).2], by linarith [(hTdn_band hw).1]⟩)
      hρdn_sm hρdn_Icc hρdn_van hXnew_dn_inv hεdn_pos hεdn_δ8
      (fun w hgw => hseam_dn_neg w ⟨by linarith [hgw.2], by linarith [hgw.1]⟩)
  have hTr_O5 : T_dn ∪ C_p ∪ T_up ⊆ O5 :=
    Set.union_subset (Set.union_subset hTdn_O5 (hCp_O1.trans (hO1_O3.trans hO3_O5))) (hTup_O3.trans hO3_O5)
  have hother_not_Tr : ∀ w : CappedInterior U, IsCriticalPt 5 g w → w ≠ p_i → w ∉ T_dn ∪ C_p ∪ T_up := by
    intro w hcw hne hwTr
    rcases hwTr with (hwDn | hwCp) | hwUp
    · have h1 := hXdn_g w (hTdn_W hwDn)
      rw [← mfderivReal_eq_zero_iff 5] at hcw
      have h0 : X_dn.lieDeriv g w = 0 := by change mfderivReal 5 g w (X_dn.toFun w) = 0; rw [hcw]; rfl
      linarith
    · have hwB5 : w ∈ B5 := openWallWindow_subset_closed _ _ _ _ (hO3_O5 (hO1_O3 (hCp_O1 hwCp)))
      have hwS : w ∈ hB5_fin.toFinset := hB5_fin.mem_toFinset.mpr ⟨hcw, hwB5⟩
      exact hUi0_avoid w hwS hne (hBi_sub (hCp_Bi hwCp)).2
    · have hwB5 : w ∈ B5 := openWallWindow_subset_closed _ _ _ _ (hO3_O5 (hTup_O3 hwUp))
      have hw_band : g p_i + δ / 2 ≤ g w ∧ g w ≤ b₀ + η / 2 := hTup_band hwUp
      rcases honly_crit w hwB5 (by linarith) (by linarith) hcw with hg_eq | ⟨q, rfl⟩
      · linarith
      · have := hQ_lvl q; linarith
  exact ⟨X_new, K_x, T_dn ∪ C_p ∪ T_up, ρ, hKx_cpt, hKx_O5, hXnew_out, hXnew_nn, hXnew_pos, hXnew_walls,
    hTr_cpt, hTr_O5, hTr_band, hpi_Tr, hother_not_Tr, hρ_sm, hρ_Icc, hρ_van, hρ_one, fun w _ hgw => hρ_inv w hgw⟩

#print axioms exists_wall_trapped_multi_sameHeight_tube_A5

end Poincare4DModern.Outer
