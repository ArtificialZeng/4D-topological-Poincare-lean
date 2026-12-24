-- AUTO-GENERATED W4 V5 PORT from `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusTwoRoundS2_02A_TubeStretch.lean`
-- by AGY #60 (`../tmp/port_torus_v5.py`). Targets `P1AStage4TorusAttachments_v5_canon`.

import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusGuide4D_FreshDualHGeom_V5
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTwoRoundS2_01_PuncturedAssembly_V5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Two-Round Stage-2 — Compactly Supported 4D Tube Radial-Stretch Diffeomorphisms
(`BKKPR15_16Stage4_SwarmTorusTwoRoundS2_02A_TubeStretch`)

Pure differential-topology toolkit powering the **100% non-circular, zero-pre-budget** Round-2
contraction & fresh-dual closer in `BKKPR15_16Stage4_SwarmTorusTwoRoundS2_02_Round2Contraction`:

1. **`exists_smooth_bump_euc2`**:
   Explicit `C^∞` Urysohn bump `χ : Euc 2 → [0, 1]` equal to `1` on any compact `P ⊆ V` and
   vanishing outside a finite union of open balls `B_v ⊆ K_v ⊆ V` (`B_v` open, `K_v` compact).
2. **`exists_swarmTwoRound_tubeRadialStretch4D`**:
   Iterated `C^∞` global 4D diffeomorphism `Ξ : SmoothEucDiffeo 4` acting on `Euc 2 × Euc 2` by
   preserving the base `Euc 2` coordinate identically, never shrinking the normal `Euc 2` norm,
   fixing everything outside `B_v × ball 0 R_out`, acting linearly as `(v, u) ↦ (v, (R_mid / r_n) • u)`
   on `{χ v = 1} × closedBall 0 r_n`, and pushing every point with `χ v = 1` and `r_n / R_mid < ‖u‖`
   strictly past unit normal norm `1 < ‖euc4SndCLM (Ξ (v, u))‖`!
3. **`exists_smoothDiffeo4D_of_compact_supported`**:
   Lifts ANY `SmoothEucDiffeo 4` supported in an open set `B_dom ⊆ K_supp ⊆ U` (`K_supp` compact)
   through any `C^∞` regular injective chart `Φ : U → M` to a global `SmoothDiffeo4D M`.
4. **`swarmTwoRound_isCompact_subPatch_compl`**:
   For ANY `0 < r ≤ L.r_patch`, proves compactness of the off-subpatch complement
   `{q : SphereS2 | q.1 ∉ L.patch₀ '' ball 0 r}` directly from `L.hinv_cd` and
   `swarmGuide_isCompact_offPatch_sphere`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

/-! ## Section 1: Smooth 2D Urysohn Bump on `Euc 2` -/

section SmoothBump2D

private lemma contDiff_norm_sq_euc2 : ContDiff ℝ ∞ (fun v : Euc 2 => ‖v‖ ^ 2) := by
  have hEq : (fun v : Euc 2 => ‖v‖ ^ 2) = fun v => @inner ℝ (Euc 2) _ v v := by
    funext v; exact (real_inner_self_eq_norm_sq v).symm
  rw [hEq]
  exact contDiff_id.inner ℝ contDiff_id

private lemma hasFDerivAt_norm_sq_euc2 (u : Euc 2) :
    HasFDerivAt (fun v : Euc 2 => ‖v‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
  have hEq : (fun v : Euc 2 => ‖v‖ ^ 2) = fun v => @inner ℝ (Euc 2) _ v v := by
    funext v; exact (real_inner_self_eq_norm_sq v).symm
  rw [hEq]
  have h := (hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  simp [real_inner_comm u w]
  ring

/-- **Smooth 2D Urysohn Bump (`exists_smooth_bump_euc2`)**:
Given any compact `P ⊆ V` with `V` open in `Euc 2`, produces an open set `B_v`, a compact set
`K_v`, and a `C^∞` bump `χ : Euc 2 → ℝ` satisfying `P ⊆ B_v ⊆ K_v ⊆ V`, `0 ≤ χ ≤ 1`, `χ = 1` on `P`,
and `χ = 0` outside `B_v`. -/
theorem exists_smooth_bump_euc2 {P V : Set (Euc 2)} (hP : IsCompact P) (hV : IsOpen V)
    (hPV : P ⊆ V) :
    ∃ (B_v K_v : Set (Euc 2)) (χ : Euc 2 → ℝ),
      IsOpen B_v ∧ IsCompact K_v ∧ P ⊆ B_v ∧ B_v ⊆ K_v ∧ K_v ⊆ V ∧
      ContDiff ℝ ∞ χ ∧
      (∀ v, 0 ≤ χ v ∧ χ v ≤ 1) ∧
      (∀ v ∈ P, χ v = 1) ∧
      (∀ v, v ∉ B_v → χ v = 0) := by
  classical
  have hrad : ∀ c ∈ P, ∃ r : ℝ, 0 < r ∧ closedBall c r ⊆ V := fun c hc => by
    obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.mp hV c (hPV hc)
    exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hB⟩
  choose r hr_pos hr_sub using hrad
  have hcov : P ⊆ ⋃ c : P, ball c.1 (r c.1 c.2 / 2) := fun c hc =>
    mem_iUnion.mpr ⟨⟨c, hc⟩, mem_ball_self (half_pos (hr_pos c hc))⟩
  obtain ⟨s, hs⟩ := hP.elim_finite_subcover (fun c : P => ball c.1 (r c.1 c.2 / 2))
    (fun _ => isOpen_ball) hcov
  let b (c : P) (v : Euc 2) : ℝ :=
    Real.smoothTransition (((r c.1 c.2) ^ 2 - ‖v - c.1‖ ^ 2) / (3 * (r c.1 c.2) ^ 2 / 4))
  have hb_cd (c : P) : ContDiff ℝ ∞ (b c) := by
    unfold b
    have hnsq : ContDiff ℝ ∞ (fun v : Euc 2 => ‖v - c.1‖ ^ 2) :=
      contDiff_norm_sq_euc2.comp (contDiff_id.sub contDiff_const)
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hnsq).div_const _)
  have hb_bounds (c : P) (v : Euc 2) : 0 ≤ b c v ∧ b c v ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hb_one (c : P) {v : Euc 2} (hv : v ∈ ball c.1 (r c.1 c.2 / 2)) : b c v = 1 := by
    unfold b
    have hrp : 0 < r c.1 c.2 := hr_pos c.1 c.2
    have hnorm : ‖v - c.1‖ < r c.1 c.2 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hv
    have hsq : ‖v - c.1‖ ^ 2 ≤ (r c.1 c.2 / 2) ^ 2 := by nlinarith [norm_nonneg (v - c.1)]
    have hden : 0 < 3 * (r c.1 c.2) ^ 2 / 4 := by positivity
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ hden]
    nlinarith
  have hb_zero (c : P) {v : Euc 2} (hv : v ∉ ball c.1 (r c.1 c.2)) : b c v = 0 := by
    unfold b
    have hrp : 0 < r c.1 c.2 := hr_pos c.1 c.2
    have hnorm : r c.1 c.2 ≤ ‖v - c.1‖ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hv
    have hsq : (r c.1 c.2) ^ 2 ≤ ‖v - c.1‖ ^ 2 := by nlinarith [norm_nonneg (v - c.1)]
    have hden : 0 < 3 * (r c.1 c.2) ^ 2 / 4 := by positivity
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  let B_v : Set (Euc 2) := ⋃ c ∈ s, ball c.1 (r c.1 c.2)
  let K_v : Set (Euc 2) := ⋃ c ∈ s, closedBall c.1 (r c.1 c.2)
  let χ (v : Euc 2) : ℝ := 1 - ∏ c ∈ s, (1 - b c v)
  refine ⟨B_v, K_v, χ,
    isOpen_biUnion fun _ _ => isOpen_ball,
    s.isCompact_biUnion fun _ _ => isCompact_closedBall _ _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases mem_iUnion₂.mp (hs hv) with ⟨c, hcs, hvc⟩
    exact mem_iUnion₂.mpr ⟨c, hcs, ball_subset_ball (half_lt_self (hr_pos c.1 c.2)).le hvc⟩
  · exact iUnion₂_mono fun _ _ => ball_subset_closedBall
  · exact iUnion₂_subset fun c _ => hr_sub c.1 c.2
  · refine contDiff_const.sub ?_
    clear hs B_v K_v χ
    induction s using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Euc 2 => (1 : ℝ)))
    | @insert a t ha ih =>
      have hEq : (fun v : Euc 2 => ∏ c ∈ insert a t, (1 - b c v)) =
          fun v => (1 - b a v) * ∏ c ∈ t, (1 - b c v) := by
        funext v; exact Finset.prod_insert ha
      rw [hEq]
      exact (contDiff_const.sub (hb_cd a)).mul ih
  · intro v
    have hprod_bounds : 0 ≤ ∏ c ∈ s, (1 - b c v) ∧ ∏ c ∈ s, (1 - b c v) ≤ 1 := by
      clear hs B_v K_v χ
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha]
        have ha0 : 0 ≤ 1 - b a v := by linarith [(hb_bounds a v).2]
        have ha1 : 1 - b a v ≤ 1 := by linarith [(hb_bounds a v).1]
        exact ⟨mul_nonneg ha0 ih.1, by nlinarith⟩
    exact ⟨by linarith, by linarith⟩
  · intro v hv
    rcases mem_iUnion₂.mp (hs hv) with ⟨c, hcs, hvc⟩
    have hprod : ∏ c' ∈ s, (1 - b c' v) = 0 :=
      Finset.prod_eq_zero hcs (by rw [hb_one c hvc, sub_self])
    dsimp only [χ]; rw [hprod, sub_zero]
  · intro v hv
    have hprod : ∏ c ∈ s, (1 - b c v) = 1 :=
      Finset.prod_eq_one fun c hcs => by
        have hnot : v ∉ ball c.1 (r c.1 c.2) := fun h => hv (mem_iUnion₂.mpr ⟨c, hcs, h⟩)
        rw [hb_zero c hnot, sub_zero]
    dsimp only [χ]; rw [hprod, sub_self]

end SmoothBump2D

/-! ## Section 2: Iterated 4D Tube Radial-Stretch Diffeomorphism -/

section TubeRadialStretch4D

/-- `n`-fold iterate of a `SmoothEucDiffeo 4`. -/
def _root_.Poincare4DModern.Core.SmoothEucDiffeo.iterate4D_v5 (G : SmoothEucDiffeo 4) : ℕ → SmoothEucDiffeo 4
  | 0 =>
    { toEquiv := Equiv.refl Euc4
      contDiff_toFun := contDiff_id
      contDiff_invFun := contDiff_id }
  | n + 1 => G.trans (G.iterate4D_v5 n)

lemma _root_.Poincare4DModern.Core.SmoothEucDiffeo.iterate4D_apply_zero_v5 (G : SmoothEucDiffeo 4) (z : Euc4) :
    (G.iterate4D_v5 0).toEquiv z = z := rfl

lemma _root_.Poincare4DModern.Core.SmoothEucDiffeo.iterate4D_apply_succ_v5 (G : SmoothEucDiffeo 4) (n : ℕ) (z : Euc4) :
    (G.iterate4D_v5 (n + 1)).toEquiv z = (G.iterate4D_v5 n).toEquiv (G.toEquiv z) := rfl

private lemma bijective_euc4_of_lower_tri_stretch {L : Euc4 →L[ℝ] Euc4}
    (h1 : ∀ h : Euc4, euc4FstCLM (L h) = euc4FstCLM h)
    (h2 : Function.Bijective (fun w : Euc 2 => euc4SndCLM (L (euc2ProdToEuc4 (0, w))))) :
    Function.Bijective L := by
  have hinj : Injective L := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    have hf0 : euc4FstCLM h = 0 := by rw [← h1 h, hh, map_zero]
    have hsplit : h = euc2ProdToEuc4 (0, euc4SndCLM h) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]
      change euc2ProdToEuc4 (euc4FstCLM h, euc4SndCLM h) = euc2ProdToEuc4 (0, euc4SndCLM h)
      rw [hf0]
    have hs0 : euc4SndCLM h = 0 := h2.1 (by
      have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      change euc4SndCLM (L (euc2ProdToEuc4 (0, euc4SndCLM h))) = euc4SndCLM (L (euc2ProdToEuc4 (0, 0)))
      rw [← hsplit, hh, h00, map_zero, map_zero, map_zero])
    rw [hsplit, hs0]
    ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Iterated 4D Tube Radial-Stretch Diffeomorphism (`exists_swarmTwoRound_tubeRadialStretch4D`)**:
Given any smooth base bump `χ : Euc 2 → [0, 1]` vanishing outside `B_v`, any normal radii
`0 < R_mid < R_out`, and any threshold `r_req > 0`, constructs a global `SmoothEucDiffeo 4` `Ξ`
and `r_n ∈ (0, r_req]` such that:
1. `Ξ` preserves the base coordinate `euc4FstCLM` identically,
2. `Ξ` is the identity outside `B_v ×ˢ ball 0 R_out` (so supported inside any compact
   `K_v ×ˢ closedBall 0 R_out`),
3. `Ξ` never decreases the normal norm `‖euc4SndCLM z‖`,
4. Where `χ v = 1` and `‖u‖ ≤ r_n`, `Ξ (v, u) = (v, (R_mid / r_n) • u)` (exact linear scaling!),
5. Where `χ v = 1` and `r_n / R_mid < ‖u‖` (when `1 < R_mid`), `1 < ‖euc4SndCLM (Ξ (v, u))‖`! -/
theorem exists_swarmTwoRound_tubeRadialStretch4D
    {B_v : Set (Euc 2)} {χ : Euc 2 → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_bounds : ∀ v, 0 ≤ χ v ∧ χ v ≤ 1)
    (hχ_zero : ∀ v, v ∉ B_v → χ v = 0)
    {R_mid R_out r_req : ℝ}
    (hRmid : 0 < R_mid) (hRout : R_mid < R_out) (hr_req : 0 < r_req) :
    ∃ (Ξ : SmoothEucDiffeo 4) (r_n : ℝ),
      0 < r_n ∧ r_n ≤ r_req ∧
      (∀ z : Euc4, euc4FstCLM (Ξ.toEquiv z) = euc4FstCLM z) ∧
      (∀ z : Euc4, euc4FstCLM z ∉ B_v ∨ R_out ≤ ‖euc4SndCLM z‖ → Ξ.toEquiv z = z) ∧
      (∀ z : Euc4, ‖euc4SndCLM z‖ ≤ ‖euc4SndCLM (Ξ.toEquiv z)‖) ∧
      (∀ (v u : Euc 2), χ v = 1 → ‖u‖ ≤ r_n →
        Ξ.toEquiv (euc2ProdToEuc4 (v, u)) = euc2ProdToEuc4 (v, (R_mid / r_n) • u)) ∧
      (∀ (v u : Euc 2) (t : ℝ), χ v = 1 → 0 < t → t ≤ R_mid →
        (t / R_mid) * r_n < ‖u‖ → t < ‖euc4SndCLM (Ξ.toEquiv (euc2ProdToEuc4 (v, u)))‖) := by
  classical
  have hden : 0 < R_out ^ 2 - R_mid ^ 2 := by nlinarith
  let b (s : ℝ) : ℝ := Real.smoothTransition ((R_out ^ 2 - s) / (R_out ^ 2 - R_mid ^ 2))
  have hb_cd : ContDiff ℝ ∞ b :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hb_bounds (s : ℝ) : 0 ≤ b s ∧ b s ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hb_one {s : ℝ} (hs : s ≤ R_mid ^ 2) : b s = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ hden]; linarith
  have hb_zero {s : ℝ} (hs : R_out ^ 2 ≤ s) : b s = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  -- Uniform bound `M_b ≥ 0` on `|2 * s * deriv b s|` for ALL `s ≥ 0`:
  have hderiv_cont : Continuous (fun s : ℝ => 2 * s * deriv b s) :=
    (continuous_const.mul continuous_id).mul (hb_cd.continuous_deriv (by simp))
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R_out ^ 2)).exists_bound_of_continuousOn
    hderiv_cont.continuousOn
  let M_b : ℝ := max 0 M₀
  have hMb_nonneg : 0 ≤ M_b := le_max_left _ _
  have hMb_bound (s : ℝ) (hs0 : 0 ≤ s) : |2 * s * deriv b s| ≤ M_b := by
    by_cases hs : s ≤ R_out ^ 2
    · have h1 := hM₀ s ⟨hs0, hs⟩
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_right _ _)
    · push Not at hs
      have hev : b =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
        exact hb_zero (le_of_lt hx)
      have hd0 : deriv b s = 0 := by
        rw [hev.deriv_eq, deriv_const]
      rw [hd0, mul_zero, abs_zero]
      exact hMb_nonneg
  let ε : ℝ := 1 / (2 * (M_b + 1))
  have hε_pos : 0 < ε := by positivity
  have hε_Mb : ε * M_b ≤ 1 / 2 := by
    dsimp only [ε]
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  -- Single-step radial-stretch map `Gfun : Euc4 → Euc4`:
  let Gfun (z : Euc4) : Euc4 :=
    euc2ProdToEuc4 (euc4FstCLM z,
      (1 + ε * χ (euc4FstCLM z) * b (‖euc4SndCLM z‖ ^ 2)) • euc4SndCLM z)
  have hG_cd : ContDiff ℝ ∞ Gfun := by
    have hχz : ContDiff ℝ ∞ (fun z : Euc4 => χ (euc4FstCLM z)) := hχ_cd.comp euc4FstCLM.contDiff
    have hbz : ContDiff ℝ ∞ (fun z : Euc4 => b (‖euc4SndCLM z‖ ^ 2)) :=
      hb_cd.comp (contDiff_norm_sq_euc2.comp euc4SndCLM.contDiff)
    have hsc : ContDiff ℝ ∞ (fun z : Euc4 => 1 + ε * χ (euc4FstCLM z) * b (‖euc4SndCLM z‖ ^ 2)) :=
      contDiff_const.add ((contDiff_const.mul hχz).mul hbz)
    exact euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (hsc.smul euc4SndCLM.contDiff))
  have hG_fst (z : Euc4) : euc4FstCLM (Gfun z) = euc4FstCLM z := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hG_snd (z : Euc4) :
      euc4SndCLM (Gfun z) =
        (1 + ε * χ (euc4FstCLM z) * b (‖euc4SndCLM z‖ ^ 2)) • euc4SndCLM z := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  -- Radial profile `h_c r = r * (1 + c * b (r^2))` is strictly increasing for all `c ∈ [0, ε]`:
  have hRadial_mono {c : ℝ} (hc0 : 0 ≤ c) (hcε : c ≤ ε) :
      StrictMono (fun r : ℝ => r * (1 + c * b (r ^ 2))) := by
    apply strictMono_of_deriv_pos
    intro r
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hb_at : HasDerivAt (fun x : ℝ => b (x ^ 2)) (deriv b (r ^ 2) * (2 * r)) r := by
      have h1 := ((hb_cd.differentiable (by simp) (r ^ 2)).hasDerivAt).comp r hsq
      exact h1
    have hmul : HasDerivAt (fun x : ℝ => x * (1 + c * b (x ^ 2)))
        (1 * (1 + c * b (r ^ 2)) + r * (0 + c * (deriv b (r ^ 2) * (2 * r)))) r :=
      (hasDerivAt_id r).mul ((hasDerivAt_const r 1).add (hb_at.const_mul c))
    rw [hmul.deriv]
    have hterm : |2 * (r ^ 2) * deriv b (r ^ 2)| ≤ M_b := hMb_bound (r ^ 2) (sq_nonneg r)
    have hneg : -(c * M_b) ≤ c * (2 * r ^ 2 * deriv b (r ^ 2)) := by
      have h1 := (abs_le.mp hterm).1
      nlinarith
    have hcb : 0 ≤ c * b (r ^ 2) := mul_nonneg hc0 (hb_bounds _).1
    have hcM : c * M_b ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hcε hMb_nonneg).trans hε_Mb
    linarith
  -- Global bijectivity of `Gfun`:
  have hG_bij : Function.Bijective Gfun := by
    constructor
    · intro z₁ z₂ hEq
      have hf : euc4FstCLM z₁ = euc4FstCLM z₂ := by
        rw [← hG_fst z₁, hEq, hG_fst z₂]
      let c : ℝ := ε * χ (euc4FstCLM z₁)
      have hc0 : 0 ≤ c := mul_nonneg hε_pos.le (hχ_bounds _).1
      have hcε : c ≤ ε := mul_le_of_le_one_right hε_pos.le (hχ_bounds _).2
      have hs : (1 + c * b (‖euc4SndCLM z₁‖ ^ 2)) • euc4SndCLM z₁ =
          (1 + c * b (‖euc4SndCLM z₂‖ ^ 2)) • euc4SndCLM z₂ := by
        have h1 := congrArg euc4SndCLM hEq
        rw [hG_snd z₁, hG_snd z₂, ← hf] at h1
        exact h1
      have hpos1 : 0 < 1 + c * b (‖euc4SndCLM z₁‖ ^ 2) := by
        linarith [mul_nonneg hc0 (hb_bounds (‖euc4SndCLM z₁‖ ^ 2)).1]
      have hpos2 : 0 < 1 + c * b (‖euc4SndCLM z₂‖ ^ 2) := by
        linarith [mul_nonneg hc0 (hb_bounds (‖euc4SndCLM z₂‖ ^ 2)).1]
      have hnorm : ‖euc4SndCLM z₁‖ * (1 + c * b (‖euc4SndCLM z₁‖ ^ 2)) =
          ‖euc4SndCLM z₂‖ * (1 + c * b (‖euc4SndCLM z₂‖ ^ 2)) := by
        have := congrArg norm hs
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hpos1.le, Real.norm_of_nonneg hpos2.le] at this
        linarith
      have hneq : ‖euc4SndCLM z₁‖ = ‖euc4SndCLM z₂‖ := (hRadial_mono hc0 hcε).injective hnorm
      rw [hneq] at hs
      have hu : euc4SndCLM z₁ = euc4SndCLM z₂ := smul_right_injective (Euc 2) hpos2.ne' hs
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
      change euc2ProdToEuc4 (euc4FstCLM z₁, euc4SndCLM z₁) = euc2ProdToEuc4 (euc4FstCLM z₂, euc4SndCLM z₂)
      rw [hf, hu]
    · intro w
      let v := euc4FstCLM w
      let y := euc4SndCLM w
      let c : ℝ := ε * χ v
      have hc0 : 0 ≤ c := mul_nonneg hε_pos.le (hχ_bounds v).1
      let h (r : ℝ) : ℝ := r * (1 + c * b (r ^ 2))
      have hh_cont : Continuous h :=
        continuous_id.mul (continuous_const.add (continuous_const.mul
          (hb_cd.continuous.comp (continuous_pow 2))))
      have h0 : h 0 = 0 := by simp [h]
      have hy_le : ‖y‖ ≤ h ‖y‖ := by
        dsimp only [h]
        have hcb : 0 ≤ c * b (‖y‖ ^ 2) := mul_nonneg hc0 (hb_bounds _).1
        nlinarith [norm_nonneg y]
      have hmem : ‖y‖ ∈ Set.Icc (h 0) (h ‖y‖) := ⟨by rw [h0]; exact norm_nonneg y, hy_le⟩
      obtain ⟨r, ⟨hr0, _⟩, hhr⟩ := intermediate_value_Icc (norm_nonneg y) hh_cont.continuousOn hmem
      have hfac_pos : 0 < 1 + c * b (r ^ 2) := by
        linarith [mul_nonneg hc0 (hb_bounds (r ^ 2)).1]
      let u : Euc 2 := (1 + c * b (r ^ 2))⁻¹ • y
      have hu_norm : ‖u‖ = r := by
        dsimp only [u]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfac_pos.le), inv_mul_eq_div,
          div_eq_iff hfac_pos.ne']
        exact hhr.symm
      refine ⟨euc2ProdToEuc4 (v, u), ?_⟩
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod w]
      change Gfun (euc2ProdToEuc4 (v, u)) = euc2ProdToEuc4 (v, y)
      dsimp only [Gfun]
      have hf : euc4FstCLM (euc2ProdToEuc4 (v, u)) = v := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (v, u))).1 = v; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hs : euc4SndCLM (euc2ProdToEuc4 (v, u)) = u := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (v, u))).2 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hf, hs, hu_norm]
      congr 1
      refine Prod.ext rfl ?_
      dsimp only [u, c]
      rw [smul_smul, mul_inv_cancel₀ hfac_pos.ne', one_smul]
  -- Global bijectivity of `fderiv ℝ Gfun z` via lower-triangular inner-product coercivity:
  have hG_fderiv_bij (z : Euc4) : Function.Bijective (fderiv ℝ Gfun z) := by
    apply bijective_euc4_of_lower_tri_stretch
    · intro h
      have hcomp : euc4FstCLM ∘ Gfun = euc4FstCLM := funext hG_fst
      have hfd := (euc4FstCLM.hasFDerivAt.comp z (hG_cd.differentiable (by simp) z).hasFDerivAt).fderiv
      rw [hcomp, euc4FstCLM.fderiv] at hfd
      have := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L h) hfd.symm
      simpa using this
    · let v := euc4FstCLM z
      let u := euc4SndCLM z
      let c : ℝ := ε * χ v
      have hc0 : 0 ≤ c := mul_nonneg hε_pos.le (hχ_bounds v).1
      have hcε : c ≤ ε := mul_le_of_le_one_right hε_pos.le (hχ_bounds v).2
      let slice : Euc 2 → Euc 2 := fun y => (1 + c * b (‖y‖ ^ 2)) • y
      let inc : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ (Euc 2)))
      have hinc_apply (w : Euc 2) : inc w = euc2ProdToEuc4 (0, w) := rfl
      have hcomp_slice : (fun y : Euc 2 => euc4SndCLM (Gfun (euc2ProdToEuc4 (v, y)))) = slice := by
        funext y
        rw [hG_snd]
        have hf : euc4FstCLM (euc2ProdToEuc4 (v, y)) = v := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (v, y))).1 = v; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hs : euc4SndCLM (euc2ProdToEuc4 (v, y)) = y := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (v, y))).2 = y; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hf, hs]
      have haff : HasFDerivAt (fun y : Euc 2 => euc2ProdToEuc4 (v, y)) inc u := by
        have hEq : (fun y : Euc 2 => euc2ProdToEuc4 (v, y)) = fun y => euc2ProdToEuc4 (v, 0) + inc y := by
          funext y
          rw [hinc_apply]
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        rw [hEq]
        exact inc.hasFDerivAt.const_add _
      have hz_eq : euc2ProdToEuc4 (v, u) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      have hfd_slice : fderiv ℝ slice u = euc4SndCLM.comp ((fderiv ℝ Gfun z).comp inc) := by
        rw [← hcomp_slice]
        have h1 : HasFDerivAt Gfun (fderiv ℝ Gfun z) (euc2ProdToEuc4 (v, u)) := by
          rw [hz_eq]; exact (hG_cd.differentiable (by simp) z).hasFDerivAt
        exact (euc4SndCLM.hasFDerivAt.comp u (h1.comp u haff)).fderiv
      -- Explicit formula for `fderiv ℝ slice u`:
      have hb_fderiv : HasFDerivAt (fun y : Euc 2 => 1 + c * b (‖y‖ ^ 2))
          ((c * deriv b (‖u‖ ^ 2)) • ((2 : ℝ) • innerSL ℝ u)) u := by
        have hb1 : HasFDerivAt (b ∘ fun y : Euc 2 => ‖y‖ ^ 2)
            (deriv b (‖u‖ ^ 2) • ((2 : ℝ) • innerSL ℝ u)) u :=
          ((hb_cd.differentiable (by simp) (‖u‖ ^ 2)).hasDerivAt).comp_hasFDerivAt u
            (hasFDerivAt_norm_sq_euc2 u)
        have h2 := (hb1.const_mul c).const_add (1 : ℝ)
        refine h2.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
        simp [smul_eq_mul, mul_assoc]
      have hslice_fd : HasFDerivAt slice
          ((1 + c * b (‖u‖ ^ 2)) • ContinuousLinearMap.id ℝ (Euc 2) +
            ((c * deriv b (‖u‖ ^ 2)) • ((2 : ℝ) • innerSL ℝ u)).smulRight u) u :=
        hb_fderiv.smul (hasFDerivAt_id u)
      have hslice_inj : Injective (fderiv ℝ slice u) := by
        rw [injective_iff_map_eq_zero]
        intro w hw
        rw [hslice_fd.fderiv] at hw
        have hval : (1 + c * b (‖u‖ ^ 2)) • w + (c * deriv b (‖u‖ ^ 2) * (2 * ⟪u, w⟫)) • u = 0 := by
          simpa [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, mul_assoc] using hw
        have hinner : ⟪(1 + c * b (‖u‖ ^ 2)) • w + (c * deriv b (‖u‖ ^ 2) * (2 * ⟪u, w⟫)) • u, w⟫ = 0 := by
          rw [hval, inner_zero_left]
        rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq] at hinner
        simp only [conj_trivial] at hinner
        have hcs : ⟪u, w⟫ ^ 2 ≤ ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
          have h1 := abs_real_inner_le_norm u w
          have h2 : |⟪u, w⟫| ^ 2 ≤ (‖u‖ * ‖w‖) ^ 2 := by
            nlinarith [abs_nonneg ⟪u, w⟫, mul_nonneg (norm_nonneg u) (norm_nonneg w)]
          rw [sq_abs, mul_pow] at h2
          exact h2
        have hMb' : |2 * ‖u‖ ^ 2 * deriv b (‖u‖ ^ 2)| ≤ M_b := hMb_bound (‖u‖ ^ 2) (sq_nonneg _)
        have hbound : -(c * M_b * ‖w‖ ^ 2) ≤ c * deriv b (‖u‖ ^ 2) * (2 * ⟪u, w⟫) * ⟪u, w⟫ := by
          have h1 : c * deriv b (‖u‖ ^ 2) * (2 * ⟪u, w⟫) * ⟪u, w⟫ =
              c * (2 * deriv b (‖u‖ ^ 2)) * ⟪u, w⟫ ^ 2 := by ring
          rw [h1]
          have h2 : -(c * |2 * deriv b (‖u‖ ^ 2)| * (‖u‖ ^ 2 * ‖w‖ ^ 2)) ≤
              c * (2 * deriv b (‖u‖ ^ 2)) * ⟪u, w⟫ ^ 2 := by
            have ha := neg_abs_le (2 * deriv b (‖u‖ ^ 2))
            have h3 : -(|2 * deriv b (‖u‖ ^ 2)| * ⟪u, w⟫ ^ 2) ≤ (2 * deriv b (‖u‖ ^ 2)) * ⟪u, w⟫ ^ 2 := by
              nlinarith [sq_nonneg ⟪u, w⟫]
            have h4 : |2 * deriv b (‖u‖ ^ 2)| * ⟪u, w⟫ ^ 2 ≤ |2 * deriv b (‖u‖ ^ 2)| * (‖u‖ ^ 2 * ‖w‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
            nlinarith
          have h3 : |2 * deriv b (‖u‖ ^ 2)| * ‖u‖ ^ 2 = |2 * ‖u‖ ^ 2 * deriv b (‖u‖ ^ 2)| := by
            calc |2 * deriv b (‖u‖ ^ 2)| * ‖u‖ ^ 2
                = |2 * deriv b (‖u‖ ^ 2)| * |‖u‖ ^ 2| := by rw [abs_of_nonneg (sq_nonneg ‖u‖)]
              _ = |(2 * deriv b (‖u‖ ^ 2)) * ‖u‖ ^ 2| := (abs_mul _ _).symm
              _ = |2 * ‖u‖ ^ 2 * deriv b (‖u‖ ^ 2)| := by congr 1; ring
          have h4 : c * |2 * deriv b (‖u‖ ^ 2)| * (‖u‖ ^ 2 * ‖w‖ ^ 2) =
              c * |2 * ‖u‖ ^ 2 * deriv b (‖u‖ ^ 2)| * ‖w‖ ^ 2 := by
            rw [← h3]; ring
          rw [h4] at h2
          have h5 : c * |2 * ‖u‖ ^ 2 * deriv b (‖u‖ ^ 2)| * ‖w‖ ^ 2 ≤ c * M_b * ‖w‖ ^ 2 := by
            have := mul_le_mul_of_nonneg_left hMb' hc0
            exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
          linarith
        have hcM : c * M_b ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hcε hMb_nonneg).trans hε_Mb
        have hcb : 0 ≤ c * b (‖u‖ ^ 2) := mul_nonneg hc0 (hb_bounds _).1
        have hw0 : ‖w‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖w‖]
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg w])
      have hbij_slice : Function.Bijective (fderiv ℝ slice u) :=
        ⟨hslice_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hslice_inj⟩
      rw [hfd_slice] at hbij_slice
      exact hbij_slice
  -- Promote `Gfun` to `G : SmoothEucDiffeo 4` via `ContDiffAt.to_localInverse`:
  let eG : Euc4 ≃ Euc4 := Equiv.ofBijective Gfun hG_bij
  have heG_inv_cd : ContDiff ℝ ∞ eG.symm := by
    rw [contDiff_iff_contDiffAt]
    intro y
    let x := eG.symm y
    have hxy : Gfun x = y := eG.apply_symm_apply y
    let eL : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ Gfun x)
      (LinearMap.ker_eq_bot.mpr (hG_fderiv_bij x).1)
      (LinearMap.range_eq_top.mpr (hG_fderiv_bij x).2)
    have hsf : HasStrictFDerivAt Gfun (eL : Euc4 →L[ℝ] Euc4) x :=
      hG_cd.contDiffAt.hasStrictFDerivAt_fderiv (by simp)
    let loc := hsf.toOpenPartialHomeomorph Gfun
    have hloc_cd : ContDiffAt ℝ ∞ loc.symm (Gfun x) :=
      hG_cd.contDiffAt.to_localInverse hsf.hasFDerivAt (by simp)
    have hloc_ev : eG.symm =ᶠ[𝓝 (Gfun x)] loc.symm := by
      filter_upwards [loc.open_target.mem_nhds (loc.map_source hsf.mem_toOpenPartialHomeomorph_source)] with z hz
      exact eG.injective ((eG.apply_symm_apply z).trans (loc.right_inv hz).symm)
    rw [← hxy]
    exact hloc_cd.congr_of_eventuallyEq hloc_ev
  let G : SmoothEucDiffeo 4 := ⟨eG, hG_cd, heG_inv_cd⟩
  -- Pick `n : ℕ` so that `r_n := (1 + ε)⁻¹ ^ n * R_mid ≤ r_req`:
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hinv_lt : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hr_req hRmid) hinv_lt
  let r_n : ℝ := (1 + ε)⁻¹ ^ n * R_mid
  have hrn_pos : 0 < r_n := mul_pos (pow_pos (inv_pos.mpr h1ε_pos) n) hRmid
  have hrn_le : r_n ≤ r_req := by
    dsimp only [r_n]; exact ((lt_div_iff₀ hRmid).mp hn).le
  -- Prove all 5 inductive properties of `G.iterate4D_v5 m` for every `m : ℕ`:
  have hIter_fst : ∀ m z, euc4FstCLM ((G.iterate4D_v5 m).toEquiv z) = euc4FstCLM z := by
    intro m
    induction m with
    | zero => intro z; rfl
    | succ m ih =>
      intro z; rw [SmoothEucDiffeo.iterate4D_apply_succ_v5, ih]; exact hG_fst z
  have hIter_supp : ∀ m z, euc4FstCLM z ∉ B_v ∨ R_out ≤ ‖euc4SndCLM z‖ →
      (G.iterate4D_v5 m).toEquiv z = z := by
    have hstep : ∀ z, euc4FstCLM z ∉ B_v ∨ R_out ≤ ‖euc4SndCLM z‖ → G.toEquiv z = z := by
      intro z hz
      change Gfun z = z
      dsimp only [Gfun]
      rcases hz with hB | hR
      · rw [hχ_zero _ hB, mul_zero, zero_mul, add_zero, one_smul]
        exact euc2ProdToEuc4_euc4ToEuc2Prod z
      · have hsq : R_out ^ 2 ≤ ‖euc4SndCLM z‖ ^ 2 := by nlinarith [norm_nonneg (euc4SndCLM z)]
        rw [hb_zero hsq, mul_zero, add_zero, one_smul]
        exact euc2ProdToEuc4_euc4ToEuc2Prod z
    intro m
    induction m with
    | zero => intro z _; rfl
    | succ m ih =>
      intro z hz
      rw [SmoothEucDiffeo.iterate4D_apply_succ_v5, hstep z hz, ih z hz]
  have hIter_norm : ∀ m z, ‖euc4SndCLM z‖ ≤ ‖euc4SndCLM ((G.iterate4D_v5 m).toEquiv z)‖ := by
    have hstep : ∀ z, ‖euc4SndCLM z‖ ≤ ‖euc4SndCLM (G.toEquiv z)‖ := by
      intro z
      change ‖euc4SndCLM z‖ ≤ ‖euc4SndCLM (Gfun z)‖
      rw [hG_snd, norm_smul]
      have hcb : 0 ≤ ε * χ (euc4FstCLM z) * b (‖euc4SndCLM z‖ ^ 2) :=
        mul_nonneg (mul_nonneg hε_pos.le (hχ_bounds _).1) (hb_bounds _).1
      rw [Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg (euc4SndCLM z)]
    intro m
    induction m with
    | zero => intro z; exact le_rfl
    | succ m ih =>
      intro z
      rw [SmoothEucDiffeo.iterate4D_apply_succ_v5]
      exact (hstep z).trans (ih (G.toEquiv z))
  have hIter_lin : ∀ m (v u : Euc 2), χ v = 1 →
      ‖u‖ ≤ (1 + ε)⁻¹ ^ m * R_mid →
      (G.iterate4D_v5 m).toEquiv (euc2ProdToEuc4 (v, u)) = euc2ProdToEuc4 (v, ((1 + ε) ^ m) • u) := by
    intro m
    induction m with
    | zero =>
      intro v u _ _; simp [SmoothEucDiffeo.iterate4D_v5]
    | succ m ih =>
      intro v u hχ1 hu
      rw [SmoothEucDiffeo.iterate4D_apply_succ_v5]
      have hu_mid : ‖u‖ ≤ R_mid := hu.trans (mul_le_of_le_one_left hRmid.le
        (pow_le_one₀ (inv_nonneg.mpr h1ε_pos.le) hinv_lt.le))
      have hstep : G.toEquiv (euc2ProdToEuc4 (v, u)) = euc2ProdToEuc4 (v, (1 + ε) • u) := by
        change Gfun (euc2ProdToEuc4 (v, u)) = _
        dsimp only [Gfun]
        have hf : euc4FstCLM (euc2ProdToEuc4 (v, u)) = v := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (v, u))).1 = v; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hs : euc4SndCLM (euc2ProdToEuc4 (v, u)) = u := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (v, u))).2 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hf, hs, hχ1, mul_one, hb_one (by nlinarith [norm_nonneg u]), mul_one]
      rw [hstep]
      have hu' : ‖(1 + ε) • u‖ ≤ (1 + ε)⁻¹ ^ m * R_mid := by
        rw [norm_smul, Real.norm_of_nonneg h1ε_pos.le]
        have h1 : (1 + ε) * ((1 + ε)⁻¹ ^ (m + 1) * R_mid) = (1 + ε)⁻¹ ^ m * R_mid := by
          rw [pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h1ε_pos.ne', one_mul]
        nlinarith
      rw [ih v ((1 + ε) • u) hχ1 hu', smul_smul, pow_succ]
  have hIter_push : ∀ m (v u : Euc 2) (t : ℝ), χ v = 1 → 0 < t → t ≤ R_mid →
      (1 + ε)⁻¹ ^ m * t < ‖u‖ →
      t < ‖euc4SndCLM ((G.iterate4D_v5 m).toEquiv (euc2ProdToEuc4 (v, u)))‖ := by
    intro m
    induction m with
    | zero =>
      intro v u t _ _ _ hu
      simp only [pow_zero, one_mul] at hu
      simpa [SmoothEucDiffeo.iterate4D_v5, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hu
    | succ m ih =>
      intro v u t hχ1 ht0 ht_le hu
      rw [SmoothEucDiffeo.iterate4D_apply_succ_v5]
      have hG_pt : G.toEquiv (euc2ProdToEuc4 (v, u)) =
          euc2ProdToEuc4 (v, (1 + ε * b (‖u‖ ^ 2)) • u) := by
        change Gfun (euc2ProdToEuc4 (v, u)) = _
        dsimp only [Gfun]
        have hf : euc4FstCLM (euc2ProdToEuc4 (v, u)) = v := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (v, u))).1 = v; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hs : euc4SndCLM (euc2ProdToEuc4 (v, u)) = u := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (v, u))).2 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hf, hs, hχ1, mul_one]
      rw [hG_pt]
      apply ih v ((1 + ε * b (‖u‖ ^ 2)) • u) t hχ1 ht0 ht_le
      have hpos_fac : 0 < 1 + ε * b (‖u‖ ^ 2) := by linarith [mul_nonneg hε_pos.le (hb_bounds (‖u‖ ^ 2)).1]
      rw [norm_smul, Real.norm_of_nonneg hpos_fac.le]
      let r_lo : ℝ := (1 + ε)⁻¹ ^ (m + 1) * t
      have hrlo_le_mid : r_lo ≤ R_mid := by
        have hpow : (1 + ε)⁻¹ ^ (m + 1) ≤ 1 := pow_le_one₀ (inv_nonneg.mpr h1ε_pos.le) hinv_lt.le
        exact (mul_le_of_le_one_left ht0.le hpow).trans ht_le
      have hrlo_nonneg : 0 ≤ r_lo := mul_nonneg (pow_nonneg (inv_nonneg.mpr h1ε_pos.le) _) ht0.le
      have hstrict := hRadial_mono hε_pos.le le_rfl hu
      have hb_lo : b (r_lo ^ 2) = 1 := hb_one (by nlinarith)
      have hLHS : r_lo * (1 + ε * b (r_lo ^ 2)) = (1 + ε)⁻¹ ^ m * t := by
        rw [hb_lo, mul_one]
        dsimp only [r_lo]
        rw [pow_succ']
        field_simp [h1ε_pos.ne']
      change r_lo * (1 + ε * b (r_lo ^ 2)) < ‖u‖ * (1 + ε * b (‖u‖ ^ 2)) at hstrict
      rw [hLHS] at hstrict
      linarith
  refine ⟨G.iterate4D_v5 n, r_n, hrn_pos, hrn_le, hIter_fst n, hIter_supp n, hIter_norm n, ?_, ?_⟩
  · intro v u hχ1 hu
    have hratio : R_mid / r_n = (1 + ε) ^ n := by
      rw [div_eq_iff hrn_pos.ne']
      dsimp only [r_n]
      rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n h1ε_pos.ne'), one_mul]
    rw [hratio]
    exact hIter_lin n v u hχ1 hu
  · intro v u t hχ1 ht0 ht_le hu
    apply hIter_push n v u t hχ1 ht0 ht_le
    have hEq : (t / R_mid) * r_n = (1 + ε)⁻¹ ^ n * t := by
      dsimp only [r_n]; field_simp [hRmid.ne']
    rwa [← hEq]

end TubeRadialStretch4D

/-! ## Section 3: Compact-Support Chart Lift to `SmoothDiffeo4D M` -/

section CompactChartLift

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Lift ANY `SmoothEucDiffeo 4` fixing everything outside an open set `B_dom` (with compact
closure `B_dom ⊆ K_supp ⊆ U`) through an arbitrary `C^∞` regular injective chart `Φ : U → M` to a
global `SmoothDiffeo4D M` equal to `id` outside `Φ '' B_dom`. -/
theorem exists_smoothDiffeo4D_of_compact_supported
    {U B_dom K_supp : Set Euc4} {Φ : Euc4 → M}
    (hU_open : IsOpen U) (_hB_open : IsOpen B_dom) (hK_cpt : IsCompact K_supp)
    (hBK : B_dom ⊆ K_supp) (hKU : K_supp ⊆ U)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ U)
    (hΦ_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z))
    (hΦ_inj : Set.InjOn Φ U)
    (g : SmoothEucDiffeo 4) (hg_id : ∀ z, z ∉ B_dom → g.toEquiv z = z) :
    ∃ Ψ : SmoothDiffeo4D M,
      (∀ z ∈ K_supp, Ψ (Φ z) = Φ (g.toEquiv z)) ∧
      (∀ x : M, x ∉ Φ '' B_dom → Ψ x = x) ∧
      MapsTo Ψ (Φ '' B_dom) (Φ '' B_dom) := by
  classical
  obtain ⟨W, inv, hW_open, hK_W, hW_U, _, hΦW_open, hinv_cd, hleft, _⟩ :=
    exists_open_diffeo_of_compact_injOn hU_open hK_cpt hKU hΦ_cd hΦ_bij (hΦ_inj.mono hKU)
  have hg_B : ∀ z, z ∈ B_dom ↔ g.toEquiv z ∈ B_dom := fun z => by
    constructor
    · intro hz; by_contra hnot
      exact hnot ((g.toEquiv.injective (hg_id (g.toEquiv z) hnot)).symm ▸ hz)
    · intro hgz; by_contra hnot
      rw [hg_id z hnot] at hgz; exact hnot hgz
  have hgs_id : ∀ z, z ∉ B_dom → g.toEquiv.symm z = z := fun z hz =>
    g.toEquiv.symm_apply_eq.mpr (hg_id z hz).symm
  have hgs_B : ∀ z, z ∈ B_dom ↔ g.toEquiv.symm z ∈ B_dom := fun z => by
    conv_lhs => rw [← g.toEquiv.apply_symm_apply z]
    exact (hg_B (g.toEquiv.symm z)).symm
  let B_img : Set M := Φ '' B_dom
  let K_img : Set M := Φ '' K_supp
  have hK_img_cpt : IsCompact K_img := hK_cpt.image_of_continuousOn (hΦ_cd.continuousOn.mono hKU)
  have hB_sub_W : B_img ⊆ Φ '' W := Set.image_mono (hBK.trans hK_W)
  have hK_sub_W : K_img ⊆ Φ '' W := Set.image_mono hK_W
  let fwd : M → M := fun x => if x ∈ B_img then Φ (g.toEquiv (inv x)) else x
  let bwd : M → M := fun x => if x ∈ B_img then Φ (g.toEquiv.symm (inv x)) else x
  have hfwd_def : ∀ x : M, (if x ∈ Φ '' W then Φ (g.toEquiv (inv x)) else x) = fwd x := fun x => by
    dsimp only [fwd]
    by_cases hxB : x ∈ B_img
    · rw [ite_eq_left (hB_sub_W hxB), ite_eq_left hxB]
    · rw [ite_eq_right hxB]
      split_ifs with hxW
      · rcases hxW with ⟨z, hzW, rfl⟩
        rw [hleft z hzW, hg_id z (fun h => hxB ⟨z, h, rfl⟩)]
      · rfl
  have hfwd_on_W : ∀ z ∈ W, fwd (Φ z) = Φ (g.toEquiv z) := fun z hzW => by
    dsimp only [fwd]
    by_cases hzB : z ∈ B_dom
    · rw [ite_eq_left ⟨z, hzB, rfl⟩, hleft z hzW]
    · have hnot : Φ z ∉ B_img := by
        rintro ⟨w, hwB, hwEq⟩
        exact hzB ((hΦ_inj (hW_U hzW) (hKU (hBK hwB)) hwEq.symm) ▸ hwB)
      rw [ite_eq_right hnot, hg_id z hzB]
  have hbwd_on_W : ∀ z ∈ W, bwd (Φ z) = Φ (g.toEquiv.symm z) := fun z hzW => by
    dsimp only [bwd]
    by_cases hzB : z ∈ B_dom
    · rw [ite_eq_left ⟨z, hzB, rfl⟩, hleft z hzW]
    · have hnot : Φ z ∉ B_img := by
        rintro ⟨w, hwB, hwEq⟩
        exact hzB ((hΦ_inj (hW_U hzW) (hKU (hBK hwB)) hwEq.symm) ▸ hwB)
      rw [ite_eq_right hnot, hgs_id z hzB]
  have hfwd_maps : MapsTo fwd B_img B_img := by
    rintro _ ⟨z, hzB, rfl⟩
    rw [hfwd_on_W z (hK_W (hBK hzB))]
    exact ⟨g.toEquiv z, (hg_B z).mp hzB, rfl⟩
  have hleft_inv : LeftInverse bwd fwd := fun x => by
    by_cases hxB : x ∈ B_img
    · rcases hxB with ⟨z, hzB, rfl⟩
      rw [hfwd_on_W z (hK_W (hBK hzB)),
        hbwd_on_W (g.toEquiv z) (hK_W (hBK ((hg_B z).mp hzB))), g.toEquiv.symm_apply_apply]
    · simp only [fwd, bwd, ite_eq_right hxB]
  have hright_inv : RightInverse bwd fwd := fun x => by
    by_cases hxB : x ∈ B_img
    · rcases hxB with ⟨z, hzB, rfl⟩
      rw [hbwd_on_W z (hK_W (hBK hzB)),
        hfwd_on_W (g.toEquiv.symm z) (hK_W (hBK ((hgs_B z).mp hzB))), g.toEquiv.apply_symm_apply]
    · simp only [fwd, bwd, ite_eq_right hxB]
  have hfwd_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ fwd := by
    intro x
    by_cases hxW : x ∈ Φ '' W
    · have hev : fwd =ᶠ[𝓝 x] fun y => Φ (g.toEquiv (inv y)) := by
        filter_upwards [hΦW_open.mem_nhds hxW] with y hy
        exact (hfwd_def y).symm.trans (ite_eq_left hy)
      have hsm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun y => Φ (g.toEquiv (inv y))) x := by
        rcases hxW with ⟨z, hzW, rfl⟩
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (Φ z) :=
          hinv_cd.contMDiffAt (hΦW_open.mem_nhds ⟨z, hzW, rfl⟩)
        have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ g.toEquiv z :=
          g.contDiff_toFun.contMDiff.contMDiffAt
        have hgzU : g.toEquiv z ∈ U := by
          by_cases hzB : z ∈ B_dom
          · exact hKU (hBK ((hg_B z).mp hzB))
          · rw [hg_id z hzB]; exact hW_U hzW
        have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (g.toEquiv z) :=
          hΦ_cd.contMDiffAt (hU_open.mem_nhds hgzU)
        have h21 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (g.toEquiv ∘ inv) (Φ z) :=
          (hleft z hzW ▸ h2).comp (Φ z) h1
        exact (by rw [Function.comp_apply, hleft z hzW]; exact h3 :
          ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ ((g.toEquiv ∘ inv) (Φ z))).comp (Φ z) h21
      exact hsm.congr_of_eventuallyEq hev
    · have hxK : x ∉ K_img := fun h => hxW (hK_sub_W h)
      have hev : fwd =ᶠ[𝓝 x] id := by
        filter_upwards [hK_img_cpt.isClosed.isOpen_compl.mem_nhds hxK] with y hy
        exact ite_eq_right (fun hb => hy (Set.image_mono hBK hb))
      exact contMDiffAt_id.congr_of_eventuallyEq hev
  have hbwd_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ bwd := by
    intro x
    by_cases hxW : x ∈ Φ '' W
    · have hev : bwd =ᶠ[𝓝 x] fun y => Φ (g.toEquiv.symm (inv y)) := by
        filter_upwards [hΦW_open.mem_nhds hxW] with y hy
        rcases hy with ⟨z, hzW, rfl⟩
        rw [hbwd_on_W z hzW, hleft z hzW]
      have hsm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun y => Φ (g.toEquiv.symm (inv y))) x := by
        rcases hxW with ⟨z, hzW, rfl⟩
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (Φ z) :=
          hinv_cd.contMDiffAt (hΦW_open.mem_nhds ⟨z, hzW, rfl⟩)
        have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ g.toEquiv.symm z :=
          g.contDiff_invFun.contMDiff.contMDiffAt
        have hgzU : g.toEquiv.symm z ∈ U := by
          by_cases hzB : z ∈ B_dom
          · exact hKU (hBK ((hgs_B z).mp hzB))
          · rw [hgs_id z hzB]; exact hW_U hzW
        have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (g.toEquiv.symm z) :=
          hΦ_cd.contMDiffAt (hU_open.mem_nhds hgzU)
        have h21 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (g.toEquiv.symm ∘ inv) (Φ z) :=
          (hleft z hzW ▸ h2).comp (Φ z) h1
        exact (by rw [Function.comp_apply, hleft z hzW]; exact h3 :
          ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ ((g.toEquiv.symm ∘ inv) (Φ z))).comp (Φ z) h21
      exact hsm.congr_of_eventuallyEq hev
    · have hxK : x ∉ K_img := fun h => hxW (hK_sub_W h)
      have hev : bwd =ᶠ[𝓝 x] id := by
        filter_upwards [hK_img_cpt.isClosed.isOpen_compl.mem_nhds hxK] with y hy
        exact ite_eq_right (fun hb => hy (Set.image_mono hBK hb))
      exact contMDiffAt_id.congr_of_eventuallyEq hev
  let Ψ : SmoothDiffeo4D M :=
    { toHomeomorph :=
        { toFun := fwd
          invFun := bwd
          left_inv := hleft_inv
          right_inv := hright_inv
          continuous_toFun := hfwd_cd.continuous
          continuous_invFun := hbwd_cd.continuous }
      contMDiff_fwd := hfwd_cd
      contMDiff_bwd := hbwd_cd }
  exact ⟨Ψ, fun z hzK => hfwd_on_W z (hK_W hzK), fun x hxB => ite_eq_right hxB, hfwd_maps⟩

end CompactChartLift

/-! ## Section 4: Sub-Patch Complement Compactness -/

section SubPatchCompactness

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- For ANY `0 < r ≤ L.r_patch`, the complement `{q : SphereS2 | q.1 ∉ L.patch₀ '' ball 0 r}`
is compact in `SphereS2`. -/
theorem swarmTwoRound_isCompact_subPatch_compl
    {F_W : Euc4 → M} {x_q : Euc 2} {U_loc : Set M}
    {x₀ : SphereS2} {ρ_germ r_germ : ℝ} {γ_framed : Euc 3 × Euc 2 → M}
    (L : SwarmGermStraighteningData F_W x_q U_loc x₀ ρ_germ r_germ γ_framed)
    {K_ext : Set M} (D₀ : CInfFramedSphere M K_ext)
    (hD₀_reg : ∀ (q : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ
        (chartAt Euc4 (D₀.framing (q, v)) ∘ sphereLocalFramedMap4D D₀ q)
        (euc2ProdToEuc4 (sphereLocalCoord4D q, v.1))))
    (hρ_germ : 0 < ρ_germ) (hr_germ : 0 < r_germ)
    (hAgree : ∀ q ∈ ball x₀.1 ρ_germ, ∀ w ∈ ball (0 : Euc 2) r_germ,
      D₀.extMap (q, w) = γ_framed (q, w))
    (hK_disj : Disjoint (L.Φ '' L.W_Φ) K_ext)
    {r : ℝ} (_hr_pos : 0 < r) (hr_le : r ≤ L.r_patch) :
    IsCompact {q : SphereS2 | q.1 ∉ L.patch₀ '' ball (0 : Euc 2) r} := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hCpt_full : IsCompact {q : SphereS2 | q.1 ∉ L.patch₀ '' ball (0 : Euc 2) L.r_patch} :=
    swarmGuide_isCompact_offPatch_sphere L D₀ hD₀_reg hρ_germ hr_germ hAgree hK_disj
  have hOpen_full : IsOpen {q : SphereS2 | q.1 ∈ L.patch₀ '' ball (0 : Euc 2) L.r_patch} := by
    have hEq : {q : SphereS2 | q.1 ∈ L.patch₀ '' ball (0 : Euc 2) L.r_patch} =
        ({q : SphereS2 | q.1 ∉ L.patch₀ '' ball (0 : Euc 2) L.r_patch})ᶜ := by
      ext q; simp
    rw [hEq]
    exact hCpt_full.isClosed.isOpen_compl
  let U_patch : Set SphereS2 := {q : SphereS2 | q.1 ∈ L.patch₀ '' ball (0 : Euc 2) L.r_patch}
  let f : SphereS2 → M := fun q => L.Ψ (D₀.core q)
  have hf_cont : Continuous f := L.Ψ.continuous.comp D₀.core.continuous
  have hPatch_in_W : ∀ q ∈ U_patch, f q ∈ L.Φ '' L.W_Φ := by
    rintro q ⟨u, hu, hu_eq⟩
    have hu_cb : u ∈ closedBall (0 : Euc 2) L.r_patch := ball_subset_closedBall hu
    have hq_blend : q.1 ∈ ball x₀.1 (L.ρ_blend / 4) := hu_eq ▸ L.hpatch₀_in_blend u hu_cb
    have hq_germ : q.1 ∈ ball x₀.1 ρ_germ := by
      rw [mem_ball_iff_norm] at hq_blend ⊢; linarith [L.hρ_blend, L.hρ_lt_germ]
    have hcore_eq : D₀.core q = γ_framed (q.1, 0) := by
      change D₀.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _
      rw [← D₀.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩]
      exact hAgree q.1 hq_germ 0 (mem_ball_self hr_germ)
    dsimp only [f]
    rw [hcore_eq, ← hu_eq, L.hpatch₀_core u hu_cb]
    exact ⟨euc2ProdToEuc4 (0, u), L.hu_in_W u hu_cb, rfl⟩
  have hOpen_sub : IsOpen {q : SphereS2 | q.1 ∈ L.patch₀ '' ball (0 : Euc 2) r} := by
    have hEq : {q : SphereS2 | q.1 ∈ L.patch₀ '' ball (0 : Euc 2) r} =
        U_patch ∩ {q : SphereS2 | ‖euc4SndCLM (L.inv_Φ (f q))‖ < r} := by
      ext q
      constructor
      · rintro ⟨u, hu, hu_eq⟩
        have hu_full : u ∈ ball (0 : Euc 2) L.r_patch := ball_subset_ball hr_le hu
        have hu_cb : u ∈ closedBall (0 : Euc 2) L.r_patch := ball_subset_closedBall hu_full
        refine ⟨⟨u, hu_full, hu_eq⟩, ?_⟩
        have hq_blend : q.1 ∈ ball x₀.1 (L.ρ_blend / 4) := hu_eq ▸ L.hpatch₀_in_blend u hu_cb
        have hq_germ : q.1 ∈ ball x₀.1 ρ_germ := by
          rw [mem_ball_iff_norm] at hq_blend ⊢; linarith [L.hρ_blend, L.hρ_lt_germ]
        have hcore_eq : D₀.core q = γ_framed (q.1, 0) := by
          change D₀.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _
          rw [← D₀.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩]
          exact hAgree q.1 hq_germ 0 (mem_ball_self hr_germ)
        have hfq : f q = L.Φ (euc2ProdToEuc4 (0, u)) := by
          dsimp only [f]; rw [hcore_eq, ← hu_eq, L.hpatch₀_core u hu_cb]
        change ‖euc4SndCLM (L.inv_Φ (f q))‖ < r
        rw [hfq, L.hleft _ (L.hu_in_W u hu_cb)]
        change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (0, u))).2‖ < r
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        exact mem_ball_zero_iff.mp hu
      · rintro ⟨⟨u, hu_full, hu_eq⟩, hnorm⟩
        have hu_cb : u ∈ closedBall (0 : Euc 2) L.r_patch := ball_subset_closedBall hu_full
        have hq_blend : q.1 ∈ ball x₀.1 (L.ρ_blend / 4) := hu_eq ▸ L.hpatch₀_in_blend u hu_cb
        have hq_germ : q.1 ∈ ball x₀.1 ρ_germ := by
          rw [mem_ball_iff_norm] at hq_blend ⊢; linarith [L.hρ_blend, L.hρ_lt_germ]
        have hcore_eq : D₀.core q = γ_framed (q.1, 0) := by
          change D₀.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _
          rw [← D₀.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩]
          exact hAgree q.1 hq_germ 0 (mem_ball_self hr_germ)
        have hfq : f q = L.Φ (euc2ProdToEuc4 (0, u)) := by
          dsimp only [f]; rw [hcore_eq, ← hu_eq, L.hpatch₀_core u hu_cb]
        change ‖euc4SndCLM (L.inv_Φ (f q))‖ < r at hnorm
        rw [hfq, L.hleft _ (L.hu_in_W u hu_cb)] at hnorm
        change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (0, u))).2‖ < r at hnorm
        rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hnorm
        exact ⟨u, mem_ball_zero_iff.mpr hnorm, hu_eq⟩
    rw [hEq, isOpen_iff_mem_nhds]
    rintro q ⟨hqU, hqn⟩
    have hcont_at : ContinuousAt (fun x : SphereS2 => ‖euc4SndCLM (L.inv_Φ (f x))‖) q := by
      have hinv_at : ContinuousAt L.inv_Φ (f q) :=
        L.hinv_cd.continuousOn.continuousAt (L.hΦW_open.mem_nhds (hPatch_in_W q hqU))
      exact (euc4SndCLM.continuous.norm.continuousAt).comp (hinv_at.comp hf_cont.continuousAt)
    exact Filter.inter_mem (hOpen_full.mem_nhds hqU)
      (hcont_at.preimage_mem_nhds (isOpen_Iio.mem_nhds hqn))
  exact hOpen_sub.isClosed_compl.isCompact

end SubPatchCompactness



end SwarmV5

end Poincare4DModern.Core
