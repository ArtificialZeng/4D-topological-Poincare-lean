import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmEscape_Codim2Sep5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade02A_BirthAdapted5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade02B_HeightShift5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade04A_CancelCore

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Escape Core 5D (`SwarmEscape_Core5D`)

Core analytic, topological, and smooth-flow utilities for Frontier #6 Step 4 (`SwarmEscape`):
1. Reflection/reversal utilities and `W2SwarmEscapeGerm5D` (definitionally identical to
   `W2SwarmAdaptedGerm5D`), germ shift/congruence/reversal (`3 ↔ 2`), critical isolation,
   radial finiteness of critical sets on compact radial slabs, and `05B_CollarFinalize`
   Morse chart extraction (`w2_swarm_escape_morse_charts_of_germs_5d`).
2. `w2_swarm_escape_sep_flow_transit_5d`: integral-curve reparametrization of
   `W2SwarmEscapeGlobalSep5D` (with direct continuity proof via chart cutoff test).
3. `w2_swarm_escape_moat_shell_spread_5d`: universal moat-separated radial-shell spread bound.
4. Exact `morseFlow` dynamics, critical-approach trapping (`w2_swarm_escape_morse_crit_approach_5d`),
   forward/backward regular hitting, dichotomy, and Clean Escape-from-Avoidance.
5. Smooth hemisphere pushforward/pullback of local ascending/descending spheres (`S¹` and `S²`).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function MeasureTheory
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc4 := Euc 4
private abbrev Euc5 := Euc 5

open private neg_vf_lieDeriv_neg_5d from Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_BoundedSpreadExtAndFlow5D
open private isCriticalPt_and_isMorse_affine_5d from Submission.P4D.Poincare4DModern.Outer.WallTrappedSelfIndex5D

/-! ## Section 1 — Reflection, Reversal, Adapted Germs, Isolation & CollarFinalize Charts -/

section GermsAndReflection

/-- Height reflection `c - F` with negated vector field `X.neg` preserves `X.lieDeriv F`. -/
lemma w2_swarm_escape_reflect_lieDeriv_5d
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (X : SmoothVectorField 5 M) (c : ℝ) (x : M) :
    X.neg.lieDeriv (fun z => c - F z) x = X.lieDeriv F x := by
  have hs : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (fun z => c - F z) := contMDiff_const.sub hF
  have he : mfderivReal 5 (fun z => c - F z) x = mfderivReal 5 (fun z => -F z) x := by
    ext v
    rw [mfderivReal_eq_localRep ((hs x).mdifferentiableAt (by simp)),
      mfderivReal_eq_localRep ((hF.neg x).mdifferentiableAt (by simp))]
    have hloc : localRep 5 (fun z => c - F z) x = fun y => localRep 5 (fun z => -F z) x y + c := by
      funext y; simp [localRep]; ring
    rw [hloc, fderiv_add_const]
  unfold SmoothVectorField.lieDeriv
  rw [he]
  exact neg_vf_lieDeriv_neg_5d X hF x

/-- Height reflection `c - F` preserves critical points and `IsMorse 5`. -/
lemma w2_swarm_escape_reflect_crit_and_morse_5d
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F) (c : ℝ) :
    (∀ x : M, IsCriticalPt 5 (fun z => c - F z) x ↔ IsCriticalPt 5 F x) ∧
    (IsMorse 5 F → IsMorse 5 (fun z => c - F z)) := by
  have hEq : (fun z => c - F z) = fun z => (-1 : ℝ) * F z + c := funext fun z => by ring
  rw [hEq]
  exact isCriticalPt_and_isMorse_affine_5d hF (a := -1) (b := c) (by norm_num)

/-- Negating `X` preserves global uniform radial spread `R` on positive-collinear curves. -/
lemma w2_swarm_escape_neg_spread_5d
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {r_sm : M → ℝ} {X : SmoothVectorField 5 M} {R : ℝ}
    (hX_spread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R) :
    ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X.neg γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R := by
  intro a b hab γ hγ
  let γ_rev : ℝ → M := fun t => γ (a + b - t)
  have hrev_cont : ContinuousOn γ_rev (Set.Icc a b) :=
    hγ.1.comp (continuous_const.sub continuous_id).continuousOn fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hrev_col : IsPosCollinearCurve X γ_rev a b := by
    refine ⟨hrev_cont, ?_⟩
    intro t ht
    have ht' : a + b - t ∈ Set.Ioo a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨c, hc_pos, hder⟩ := hγ.2 (a + b - t) ht'
    refine ⟨c, hc_pos, fun e he hsrc => ?_⟩
    have hlin : HasDerivAt (fun τ : ℝ => a + b - τ) (-1 : ℝ) t := by
      simpa using (hasDerivAt_id' t).const_sub (a + b)
    have hcomp : HasDerivAt (fun τ => e (γ_rev τ))
        ((-1 : ℝ) • (c • chartVec e X.neg.toFun (e (γ (a + b - t))))) t :=
      (hder e he hsrc).scomp t hlin
    have hcv_neg : chartVec e X.neg.toFun (e (γ (a + b - t))) =
        -chartVec e X.toFun (e (γ (a + b - t))) := by
      unfold chartVec SmoothVectorField.neg SmoothVectorField.smul
      rw [e.left_inv hsrc, map_smul, map_smul, neg_one_smul]
    rw [hcv_neg, smul_neg, neg_one_smul, neg_neg] at hcomp
    exact hcomp
  have hsp := hX_spread a b hab γ_rev hrev_col
  have ha_eq : γ_rev a = γ b := by dsimp [γ_rev]; ring_nf
  have hb_eq : γ_rev b = γ a := by dsimp [γ_rev]; ring_nf
  rw [ha_eq, hb_eq, abs_sub_comm] at hsp
  exact hsp

/-- Reversing time turns an `X`-integral curve on `I` into an `X.neg`-integral curve on `-I`. -/
lemma w2_swarm_escape_isIntegralCurve_neg_reverse_5d
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X : SmoothVectorField 5 M} {γ : ℝ → M} {I : Set ℝ}
    (hγ : X.IsIntegralCurve γ I) :
    X.neg.IsIntegralCurve (fun t => γ (-t)) ((fun t => -t) ⁻¹' I) := by
  refine ⟨hγ.1.comp continuous_neg.continuousOn (fun _ ht => ht), fun t ht e he hsrc => ?_⟩
  have hder := hγ.2 (-t) ht e he hsrc
  have hcomp : HasDerivAt (fun τ => e (γ (-τ))) ((-1 : ℝ) • chartVec e X.toFun (e (γ (-t)))) t :=
    hder.scomp t (hasDerivAt_neg t)
  have hcv_neg : chartVec e X.neg.toFun (e (γ (-t))) = -chartVec e X.toFun (e (γ (-t))) := by
    unfold chartVec SmoothVectorField.neg SmoothVectorField.smul
    rw [e.left_inv hsrc, map_smul, map_smul, neg_one_smul]
  rw [hcv_neg, ← neg_one_smul ℝ]; exact hcomp

/-- Adapted `morseGrad2 k` germ at `p` (definitionally identical to `W2SwarmAdaptedGerm5D`). -/
abbrev W2SwarmEscapeGerm5D
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    (F : M → ℝ) (X : SmoothVectorField 5 M) (p : M) (k : ℕ) : Prop :=
  ∃ (φ : OpenPartialHomeomorph M Euc5) (R : ℝ),
    φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M ∧ p ∈ φ.source ∧ φ p = 0 ∧
    0 < R ∧ Metric.closedBall (0 : Euc5) R ⊆ φ.target ∧
    (∀ y ∈ Metric.closedBall (0 : Euc5) R, F (φ.symm y) = F p + morseQuad k 5 y) ∧
    (∀ y ∈ Metric.closedBall (0 : Euc5) R, chartVec φ X.toFun y = morseGrad2 k y)

/-- Adapted germs persist under local constant height shifts and local vector-field agreement. -/
theorem w2_swarm_escape_germ_shift_5d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F g : M → ℝ} {X Y : SmoothVectorField 5 M} {p : M} {k : ℕ} {c : ℝ}
    (h : W2SwarmEscapeGerm5D F X p k)
    (hF : g =ᶠ[𝓝 p] fun z => F z + c) (hX : Y.toFun =ᶠ[𝓝 p] X.toFun) :
    W2SwarmEscapeGerm5D g Y p k := by
  obtain ⟨φ, R, hφ, hs, h0, hR, hcb, hq, hgrad⟩ := h
  have h0t : (0 : Euc5) ∈ φ.target := hcb (Metric.mem_closedBall_self hR.le)
  have hp : φ.symm 0 = p := by rw [← h0, φ.left_inv hs]
  have hcont : ContinuousAt φ.symm 0 := φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds h0t)
  have hh : ∀ᶠ y in 𝓝 (0 : Euc5), g (φ.symm y) = F (φ.symm y) + c ∧
      Y.toFun (φ.symm y) = X.toFun (φ.symm y) :=
    (show Tendsto φ.symm (𝓝 (0 : Euc5)) (𝓝 p) by rw [← hp]; exact hcont).eventually (hF.and hX)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hh
  let s : ℝ := min R (r / 2)
  have hsp : 0 < s := lt_min hR (half_pos hr)
  have hsR : s ≤ R := min_le_left _ _
  have hsr : s < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)
  refine ⟨φ, s, hφ, hs, h0, hsp, (Metric.closedBall_subset_closedBall hsR).trans hcb, ?_, ?_⟩
  · intro y hy
    have he := hball (Metric.closedBall_subset_ball hsr hy)
    rw [he.1, hq y (Metric.closedBall_subset_closedBall hsR hy), hF.eq_of_nhds]; ring
  · intro y hy
    have he := hball (Metric.closedBall_subset_ball hsr hy)
    unfold chartVec
    rw [he.2]
    exact hgrad y (Metric.closedBall_subset_closedBall hsR hy)

theorem w2_swarm_escape_germ_congr_5d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F g : M → ℝ} {X Y : SmoothVectorField 5 M} {p : M} {k : ℕ}
    (h : W2SwarmEscapeGerm5D F X p k)
    (hF : g =ᶠ[𝓝 p] F) (hX : Y.toFun =ᶠ[𝓝 p] X.toFun) :
    W2SwarmEscapeGerm5D g Y p k :=
  w2_swarm_escape_germ_shift_5d h (c := 0) (by simpa using hF) hX

/-- Reversing `(F, X)` to `(c₀ - F, X.neg)` converts an index-3 adapted germ to an index-2 germ. -/
theorem w2_swarm_escape_germ_reverse_3_to_2_5d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {X : SmoothVectorField 5 M} {p : M} (c₀ : ℝ)
    (h : W2SwarmEscapeGerm5D F X p 3) :
    W2SwarmEscapeGerm5D (fun z => c₀ - F z) X.neg p 2 := by
  obtain ⟨φ₃, R, hφ₃, hs, h0, hR, hcb, hF, hX⟩ := h
  obtain ⟨φ₂, hφ₂, hs₂, h0₂, hcb₂, _, hF₂, hX₂, _⟩ :=
    w2_swarm_reverse_morseGrad2_3_to_2_5d (c₀ := c₀) hR hφ₃ hs h0 hcb hF hX
  exact ⟨φ₂, R, hφ₂, hs₂, h0₂, hR, hcb₂, hF₂, hX₂⟩

/-- Reversing `(F, X)` to `(c₀ - F, X.neg)` converts an index-2 adapted germ to an index-3 germ. -/
theorem w2_swarm_escape_germ_reverse_2_to_3_5d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {X : SmoothVectorField 5 M} {p : M} (c₀ : ℝ)
    (h : W2SwarmEscapeGerm5D F X p 2) :
    W2SwarmEscapeGerm5D (fun z => c₀ - F z) X.neg p 3 := by
  obtain ⟨φ₂, R, hφ₂, hs, h0, hR, hcb, hF, hX⟩ := h
  let P_fwd : Euc5 →ₗ[ℝ] Euc5 :=
    { toFun := fun z => mkEuc5 (z 2) (z 3) (z 4) (z 0) (z 1)
      map_add' := fun u v => by apply euc5_ext <;> simp
      map_smul' := fun s v => by apply euc5_ext <;> simp }
  let P_inv : Euc5 →ₗ[ℝ] Euc5 :=
    { toFun := fun z => mkEuc5 (z 3) (z 4) (z 0) (z 1) (z 2)
      map_add' := fun u v => by apply euc5_ext <;> simp
      map_smul' := fun s v => by apply euc5_ext <;> simp }
  let P : Euc5 ≃L[ℝ] Euc5 :=
    (LinearEquiv.ofLinearMap P_fwd P_inv
      (by ext z i; fin_cases i <;> simp [P_fwd, P_inv])
      (by ext z i; fin_cases i <;> simp [P_fwd, P_inv])).toContinuousLinearEquiv
  have hP_norm : ∀ z : Euc5, ‖P z‖ = ‖z‖ := fun z => by
    have hsq : ‖P z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [norm_sq_euc5, norm_sq_euc5]
      change z 2 ^ 2 + z 3 ^ 2 + z 4 ^ 2 + z 0 ^ 2 + z 1 ^ 2 = _; ring
    nlinarith [norm_nonneg (P z), norm_nonneg z]
  have hPs_norm : ∀ z : Euc5, ‖P.symm z‖ = ‖z‖ := fun z => by
    rw [← hP_norm (P.symm z), P.apply_symm_apply]
  let φ₃ := φ₂.trans P.toHomeomorph.toOpenPartialHomeomorph
  obtain ⟨hφ₃_ma, hφ₃_src, hφ₃_tgt, _, hφ₃_symm, hφ₃_cv⟩ :=
    compose_chart_cle_5d φ₂ hφ₂ P
  have hcb₃ : Metric.closedBall (0 : Euc5) R ⊆ φ₃.target := fun z hz => by
    rw [hφ₃_tgt]
    exact ⟨P.symm z, hcb (by simpa [Metric.mem_closedBall, dist_zero_right, hPs_norm] using hz),
      P.apply_symm_apply z⟩
  refine ⟨φ₃, R, hφ₃_ma, by rw [hφ₃_src]; exact hs,
    by change P (φ₂ p) = 0; rw [h0, map_zero], hR, hcb₃, ?_, ?_⟩
  · intro z hz
    dsimp only
    rw [hφ₃_symm z]
    have hPz : P.symm z ∈ Metric.closedBall (0 : Euc5) R := by
      simpa [Metric.mem_closedBall, dist_zero_right, hPs_norm] using hz
    rw [hF (P.symm z) hPz]
    have hmq : morseQuad 2 5 (P.symm z) = -morseQuad 3 5 z := by
      have hPs_app : P.symm z = mkEuc5 (z 3) (z 4) (z 0) (z 1) (z 2) := rfl
      rw [hPs_app]
      unfold morseQuad
      simp only [Finset.sum_filter, Fin.sum_univ_five, mkEuc5_zero, mkEuc5_one, mkEuc5_two,
        mkEuc5_three, mkEuc5_four]
      norm_num
    linarith
  · intro z hz
    have hPz : P.symm z ∈ Metric.closedBall (0 : Euc5) R := by
      simpa [Metric.mem_closedBall, dist_zero_right, hPs_norm] using hz
    rw [hφ₃_cv X.neg z (hcb₃ hz)]
    have hneg_cv : chartVec φ₂ X.neg.toFun (P.symm z) = -chartVec φ₂ X.toFun (P.symm z) := by
      unfold SmoothVectorField.neg chartVec SmoothVectorField.smul
      rw [map_smul, map_smul, neg_one_smul]
    rw [hneg_cv, hX (P.symm z) hPz, map_neg]
    have hP_app : ∀ w : Euc5, P w = mkEuc5 (w 2) (w 3) (w 4) (w 0) (w 1) := fun _ => rfl
    have hPs_app : ∀ w : Euc5, P.symm w = mkEuc5 (w 3) (w 4) (w 0) (w 1) (w 2) := fun _ => rfl
    rw [hP_app, hPs_app]
    apply euc5_ext <;>
      (simp only [PiLp.neg_apply, morseGrad2, morseGradVec,
        mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]; norm_num)

/-- Inside an adapted `morseGrad2 k` chart ball, `X.lieDeriv F (φ.symm y) = 4 * ‖y‖^2`. -/
lemma w2_swarm_escape_germ_lieDeriv_eq_5d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X : SmoothVectorField 5 M} {p : M} {k : ℕ}
    {φ : OpenPartialHomeomorph M Euc5} {R : ℝ}
    (hφ_ma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (_hR : 0 < R) (hcb : Metric.closedBall (0 : Euc5) R ⊆ φ.target)
    (hφ_F : ∀ y ∈ Metric.closedBall (0 : Euc5) R, F (φ.symm y) = F p + morseQuad k 5 y)
    (hφ_X : ∀ y ∈ Metric.closedBall (0 : Euc5) R, chartVec φ X.toFun y = morseGrad2 k y)
    {y : Euc5} (hy : y ∈ Metric.ball (0 : Euc5) R) :
    X.lieDeriv F (φ.symm y) = 4 * ‖y‖ ^ 2 := by
  have hy_tgt : y ∈ φ.target := hcb (Metric.ball_subset_closedBall hy)
  have hsrc : φ.symm y ∈ φ.source := φ.map_target hy_tgt
  have hloc : (fun z => F (φ.symm z)) =ᶠ[𝓝 y] fun z => F p + morseQuad k 5 z :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz =>
      hφ_F z (Metric.ball_subset_closedBall hz)
  have hfd_F : HasFDerivAt (fun z => F (φ.symm z))
      (∑ i : Fin 5, ((if i.1 < k then -(2 * y i) else 2 * y i) •
        (EuclideanSpace.proj (𝕜 := ℝ) i : Euc5 →L[ℝ] ℝ))) y := by
    have hsq : ∀ i : Fin 5, HasFDerivAt (fun z : Euc5 => z i ^ 2)
        ((2 * y i) • (EuclideanSpace.proj (𝕜 := ℝ) i : Euc5 →L[ℝ] ℝ)) y := fun i => by
      have h := ((EuclideanSpace.proj (𝕜 := ℝ) i : Euc5 →L[ℝ] ℝ).hasFDerivAt (x := y)).pow 2
      simpa [nsmul_eq_mul, pow_one] using h
    have hterm : ∀ i : Fin 5, HasFDerivAt
        (fun z : Euc5 => if i.1 < k then -(z i ^ 2) else z i ^ 2)
        ((if i.1 < k then -(2 * y i) else 2 * y i) •
          (EuclideanSpace.proj (𝕜 := ℝ) i : Euc5 →L[ℝ] ℝ)) y := fun i => by
      by_cases hi : i.1 < k
      · simp only [hi, ↓reduceIte, neg_smul]; exact (hsq i).neg
      · simp only [hi, ↓reduceIte]; exact hsq i
    have hq_eq : (fun z : Euc5 => F p + morseQuad k 5 z) =
        fun z => F p + ∑ i : Fin 5, (if i.1 < k then -(z i ^ 2) else z i ^ 2) := by
      funext z; unfold morseQuad
      congr 1
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 5 => i.1 < k)
        (fun i => if i.1 < k then -(z i ^ 2) else z i ^ 2)).symm
      rw [hpart]
      have h1 : ∑ x ∈ Finset.univ.filter (fun i : Fin 5 => i.1 < k),
          (if x.1 < k then -(z x ^ 2) else z x ^ 2) =
          -(∑ x ∈ Finset.univ.filter (fun i : Fin 5 => i.1 < k), z x ^ 2) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2]
      have h2 : ∑ x ∈ Finset.univ.filter (fun i : Fin 5 => ¬ i.1 < k),
          (if x.1 < k then -(z x ^ 2) else z x ^ 2) =
          ∑ x ∈ Finset.univ.filter (fun i : Fin 5 => k ≤ i.1), z x ^ 2 := by
        refine Finset.sum_congr (by ext x; simp [not_lt]) fun x hx => ?_
        have hnot : ¬ x.1 < k := not_lt.mpr (Finset.mem_filter.mp hx).2
        simp [hnot]
      rw [h1, h2]
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
    have hadd := (hasFDerivAt_const (F p) y).add hsum
    simp only [zero_add] at hadd
    exact hadd.congr_of_eventuallyEq (hloc.trans (Filter.EventuallyEq.of_eq hq_eq))
  have hlie_chart : X.lieDeriv F (φ.symm y) =
      fderiv ℝ (fun z => F (φ.symm z)) y (chartVec φ X.toFun y) :=
    X.lieDeriv_chart hF hφ_ma hy_tgt
  rw [hlie_chart, hfd_F.fderiv, hφ_X y (Metric.ball_subset_closedBall hy)]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    EuclideanSpace.proj, PiLp.proj_apply, PiLp.smul_apply, morseGrad2, morseGradVec]
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.1 < k
  · simp only [hi, ↓reduceIte, Real.norm_eq_abs, sq_abs]
    ring
  · simp only [hi, ↓reduceIte, Real.norm_eq_abs, sq_abs]
    ring

/-- Inside an adapted `morseGrad2 k` chart open ball `φ.symm '' ball 0 R`, `p` is the unique
critical point of `F`. -/
lemma w2_swarm_escape_crit_unique_in_ball_5d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X : SmoothVectorField 5 M}
    (hX_pos : ∀ x, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    {p : M} {k : ℕ} {φ : OpenPartialHomeomorph M Euc5} {R : ℝ}
    (hφ_ma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hp_src : p ∈ φ.source) (hp_0 : φ p = 0)
    (hR : 0 < R) (hcb : Metric.closedBall (0 : Euc5) R ⊆ φ.target)
    (hφ_F : ∀ y ∈ Metric.closedBall (0 : Euc5) R, F (φ.symm y) = F p + morseQuad k 5 y)
    (hφ_X : ∀ y ∈ Metric.closedBall (0 : Euc5) R, chartVec φ X.toFun y = morseGrad2 k y)
    {y : Euc5} (hy : y ∈ Metric.ball (0 : Euc5) R)
    (hcrit : IsCriticalPt 5 F (φ.symm y)) :
    φ.symm y = p := by
  have hlie := w2_swarm_escape_germ_lieDeriv_eq_5d hF hφ_ma hR hcb hφ_F hφ_X hy
  have hle : ¬ (0 < X.lieDeriv F (φ.symm y)) := mt (hX_pos _).mp (not_not.mpr hcrit)
  rw [hlie] at hle
  have hy0 : y = 0 := by
    by_contra hne
    have hpos : 0 < 4 * ‖y‖ ^ 2 := by positivity [norm_pos_iff.mpr hne]
    exact hle hpos
  rw [hy0, ← hp_0, φ.left_inv hp_src]

/-- Any compact set `K` in which every critical point has an adapted germ contains only finitely
many critical points of `F`. -/
lemma w2_swarm_escape_crit_finite_in_compact_5d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X : SmoothVectorField 5 M}
    (hX_pos : ∀ x, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    {K : Set M} (hK : IsCompact K)
    (hgerms : ∀ x ∈ K, IsCriticalPt 5 F x → ∃ k : ℕ, W2SwarmEscapeGerm5D F X x k) :
    {x ∈ K | IsCriticalPt 5 F x}.Finite := by
  let S : Set M := {x ∈ K | IsCriticalPt 5 F x}
  have hS_closed : IsClosed {x : M | IsCriticalPt 5 F x} := by
    have hEq : {x : M | IsCriticalPt 5 F x} = {x : M | X.lieDeriv F x ≤ 0} := by
      ext x; simp only [Set.mem_ofPred_eq, ← not_lt, hX_pos x, not_not]
    rw [hEq]
    exact isClosed_le (X.contMDiff_lieDeriv hF).continuous continuous_const
  have hS_cpt : IsCompact S := hK.inter_right hS_closed
  have hopen : ∀ x ∈ S, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ∩ S = {x} := by
    intro x hx
    obtain ⟨k, φ, R, hφ, hsrc, h0, hR, hcb, hφF, hφX⟩ := hgerms x hx.1 hx.2
    let U : Set M := φ.source ∩ φ ⁻¹' Metric.ball (0 : Euc5) R
    have hU_open : IsOpen U := φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
    have hxU : x ∈ U := ⟨hsrc, by change φ x ∈ Metric.ball 0 R; rw [h0]; exact Metric.mem_ball_self hR⟩
    refine ⟨U, hU_open, hxU, ?_⟩
    ext z; constructor
    · rintro ⟨⟨hzs, hzb⟩, _, hzc⟩
      have hEq := w2_swarm_escape_crit_unique_in_ball_5d hF hX_pos hφ hsrc h0 hR hcb hφF hφX hzb
        (by rwa [φ.left_inv hzs])
      rw [φ.left_inv hzs] at hEq
      exact hEq
    · rintro rfl; exact ⟨hxU, hx⟩
  choose U hU_open hxU hU_inter using fun x : S => hopen x.1 x.2
  have hcov : S ⊆ ⋃ x : S, U x := fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hxU ⟨z, hz⟩⟩
  obtain ⟨t, ht⟩ := hS_cpt.elim_finite_subcover U hU_open hcov
  refine (t.finite_toSet.image Subtype.val).subset fun z hz => ?_
  obtain ⟨x, hxt, hzx⟩ := Set.mem_iUnion₂.mp (ht hz)
  have heq : z = x.1 := by
    have : z ∈ U x ∩ S := ⟨hzx, hz⟩
    rw [hU_inter x] at this
    exact this
  exact ⟨x, hxt, heq.symm⟩

/-- Exact `05B_CollarFinalize` Morse chart builder from adapted germs (`W2SwarmEscapeGerm5D` /
`W2SwarmAdaptedGerm5D`). Restricting each maximal-atlas chart `φ` to `φ.symm '' ball 0 R` gives
`∀ y ∈ φ'.target, f (φ'.symm y) = f p + morseQuad k 5 y` and `C^1` regularity on full source/target. -/
theorem w2_swarm_escape_morse_charts_of_germs_5d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {f : M → ℝ} {X : SmoothVectorField 5 M}
    (hgerms : ∀ p : M, IsCriticalPt 5 f p →
      (f p = 2 ∧ W2SwarmEscapeGerm5D f X p 2) ∨
      (f p = 3 ∧ W2SwarmEscapeGerm5D f X p 3)) :
    ∀ p : M, IsCriticalPt 5 f p →
      ∃ (k : ℕ) (φ : OpenPartialHomeomorph M Euc5),
        (k = 2 ∨ k = 3) ∧ f p = (k : ℝ) ∧ p ∈ φ.source ∧ φ p = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 φ φ.source ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 φ.symm φ.target ∧
        (∀ y ∈ φ.target, f (φ.symm y) = f p + morseQuad k 5 y) := by
  intro p hp
  have hbuild : ∀ (k : ℕ), (k = 2 ∨ k = 3) → f p = (k : ℝ) → W2SwarmEscapeGerm5D f X p k →
      ∃ (φ' : OpenPartialHomeomorph M Euc5),
        p ∈ φ'.source ∧ φ' p = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 φ' φ'.source ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 φ'.symm φ'.target ∧
        (∀ y ∈ φ'.target, f (φ'.symm y) = f p + morseQuad k 5 y) := by
    intro k _ _ ⟨φ, R, hφ_ma, hp_src, hp_0, hR, hcb, hφ_F, _⟩
    let U : Set M := φ.source ∩ φ ⁻¹' Metric.ball (0 : Euc5) R
    have hU_open : IsOpen U := φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
    let φ' : OpenPartialHomeomorph M Euc5 := φ.restr U
    have hsrc' : φ'.source = U := by
      change φ.source ∩ interior U = U
      rw [hU_open.interior_eq]
      exact Set.inter_eq_right.mpr Set.inter_subset_left
    have htgt' : φ'.target = Metric.ball (0 : Euc5) R := by
      ext y; constructor
      · intro hy
        have h1 : y ∈ φ.target := hy.1
        have h2 : φ.symm y ∈ U := by
          have := hy.2; rwa [Set.mem_preimage, hU_open.interior_eq] at this
        have h3 : φ (φ.symm y) ∈ Metric.ball (0 : Euc5) R := h2.2
        rwa [φ.right_inv h1] at h3
      · intro hy
        have ht : y ∈ φ.target := hcb (Metric.ball_subset_closedBall hy)
        refine ⟨ht, ?_⟩
        rw [Set.mem_preimage, hU_open.interior_eq]
        refine ⟨φ.map_target ht, ?_⟩
        change φ (φ.symm y) ∈ Metric.ball (0 : Euc5) R
        rwa [φ.right_inv ht]
    have hφ_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 φ φ.source :=
      (contMDiffOn_of_mem_maximalAtlas hφ_ma).of_le (by simp)
    have hφs_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 φ.symm φ.target :=
      (contMDiffOn_symm_of_mem_maximalAtlas hφ_ma).of_le (by simp)
    refine ⟨φ', by rw [hsrc']; exact ⟨hp_src, by change φ p ∈ Metric.ball 0 R; rw [hp_0]; exact Metric.mem_ball_self hR⟩,
      hp_0,
      hφ_sm.mono (by rw [hsrc']; exact Set.inter_subset_left),
      hφs_sm.mono (by rw [htgt']; exact Metric.ball_subset_closedBall.trans hcb),
      fun y hy => ?_⟩
    rw [htgt'] at hy
    exact hφ_F y (Metric.ball_subset_closedBall hy)
  rcases hgerms p hp with ⟨h2, hg2⟩ | ⟨h3, hg3⟩
  · obtain ⟨φ', h1, h2', h3', h4', h5'⟩ := hbuild 2 (Or.inl rfl) (by norm_num; exact h2) hg2
    exact ⟨2, φ', Or.inl rfl, by norm_num; exact h2, h1, h2', h3', h4', h5'⟩
  · obtain ⟨φ', h1, h2', h3', h4', h5'⟩ := hbuild 3 (Or.inr rfl) (by norm_num; exact h3) hg3
    exact ⟨3, φ', Or.inr rfl, by norm_num; exact h3, h1, h2', h3', h4', h5'⟩

end GermsAndReflection

/-! ## Section 2 — Integral-Curve Reparametrization of `W2SwarmEscapeGlobalSep5D` -/

section SepFlowTransit

/-- Continuity of any curve `σ : Ioo a_lo b_hi → M` that is differentiable in every maximal-atlas
chart containing `σ s`, proved via a cutoff chart returning a constant displaced point outside `V`. -/
private lemma continuousAt_of_maximalAtlas_hasDerivAt_5d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {σ : ℝ → M} {s : ℝ}
    (hderiv : ∀ e' ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M, σ s ∈ e'.source →
      ∃ v : Euc5, HasDerivAt (fun τ => e' (σ τ)) v s) :
    ContinuousAt σ s := by
  rw [continuousAt_iff_continuous_left_right]
  -- Directly prove `Tendsto σ (𝓝 s) (𝓝 (σ s))` using open neighborhoods:
  suffices h : Tendsto σ (𝓝 s) (𝓝 (σ s)) from
    ⟨h.mono_left nhdsWithin_le_nhds, h.mono_left nhdsWithin_le_nhds⟩
  rw [(nhds_basis_opens (σ s)).tendsto_right_iff]
  intro U ⟨hσU, hU_open⟩
  let e := chartAt Euc5 (σ s)
  have he_ma : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M := IsManifold.chart_mem_maximalAtlas (σ s)
  let V : Set M := U ∩ e.source
  have hV_open : IsOpen V := hU_open.inter e.open_source
  have hσV : σ s ∈ V := ⟨hσU, mem_chart_source Euc5 (σ s)⟩
  let v₁ : Euc5 := mkEuc5 1 0 0 0 0
  have hv₁_norm : ‖v₁‖ = 1 := by
    have hsq : ‖v₁‖ ^ 2 = 1 := by rw [norm_sq_euc5]; simp [v₁]
    nlinarith [norm_nonneg v₁]
  let tgt : Set Euc5 := e.target ∩ e.symm ⁻¹' V
  have htgt_open : IsOpen tgt := e.continuousOn_symm.isOpen_inter_preimage e.open_target hV_open
  let e_V : OpenPartialHomeomorph M Euc5 :=
    { toFun := fun x => if x ∈ V then e x else e (σ s) + v₁
      invFun := e.symm
      source := V
      target := tgt
      map_source' := fun x hx => ⟨by rw [ite_eq_left hx]; exact e.map_source hx.2,
                                  by change e.symm (if x ∈ V then e x else _) ∈ V
                                     rw [ite_eq_left hx, e.left_inv hx.2]; exact hx⟩
      map_target' := fun y hy => hy.2
      left_inv' := fun x hx => by rw [ite_eq_left hx, e.left_inv hx.2]
      right_inv' := fun y hy => by
        rw [ite_eq_left (show e.symm y ∈ V from hy.2), e.right_inv hy.1]
      open_source := hV_open
      open_target := htgt_open
      continuousOn_toFun := (e.continuousOn.mono Set.inter_subset_right).congr fun x hx => ite_eq_left hx
      continuousOn_invFun := e.continuousOn_symm.mono Set.inter_subset_left }
  have heV_ma : e_V ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M := by
    have hto : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e_V e_V.source :=
      ((contMDiffOn_of_mem_maximalAtlas he_ma).mono Set.inter_subset_right).congr fun x hx => ite_eq_left hx
    have hinv : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e_V.symm e_V.target :=
      (contMDiffOn_symm_of_mem_maximalAtlas he_ma).mono Set.inter_subset_left
    exact mem_maximalAtlas_of_contMDiffOn e_V hto hinv
  obtain ⟨v, hd⟩ := hderiv e_V heV_ma hσV
  have hcont : ContinuousAt (fun τ => e_V (σ τ)) s := hd.continuousAt
  have hball : ∀ᶠ τ in 𝓝 s, dist (e_V (σ τ)) (e_V (σ s)) < 1 :=
    hcont.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1)))
  filter_upwards [hball] with τ hτ
  have hmemV : σ τ ∈ V := by
    by_contra hnot
    have h1 : e_V (σ τ) = e (σ s) + v₁ := ite_eq_right hnot
    have h2 : e_V (σ s) = e (σ s) := ite_eq_left hσV
    rw [h1, h2, dist_eq_norm, add_sub_cancel_left, hv₁_norm] at hτ
    exact lt_irrefl 1 hτ
  exact hmemV.1

/-- Reparametrizing a normalized positive-collinear curve from `W2SwarmEscapeGlobalSep5D` yields
an exact `S.X_sep.IsIntegralCurve` connecting `strip.Ψ (y, c₁)` to `strip.Ψ (S.Θ_tot y, c₂)`. -/
theorem w2_swarm_escape_sep_flow_transit_5d
    {M I J : Type*} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F r_sm : M → ℝ} {hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F}
    {X : SmoothVectorField 5 M} {a_lo c₁ c₂ b_hi : ℝ}
    {hreg : ∀ x : M, F x = (c₁ + c₂) / 2 → ¬ IsCriticalPt 5 F x}
    (strip : W2SwarmStripProduct5D F hF X a_lo ((c₁ + c₂) / 2) b_hi hreg)
    (hX_pos : ∀ x : M, a_lo < F x → F x < b_hi → 0 < X.lieDeriv F x)
    (hX_pos_crit : ∀ x : M, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    (ha_c₁ : a_lo < c₁) (hc₁_c₂ : c₁ < c₂) (hc₂_b : c₂ < b_hi)
    {m₁ m₂ : ℕ} {α : I → Euc m₁ → M} {KA : I → Set (Euc m₁)}
    {β : J → Euc m₂ → M} {KB : J → Set (Euc m₂)}
    (S : W2SwarmEscapeGlobalSep5D (r_sm := r_sm) strip α KA β KB)
    (y : {x : M // F x = (c₁ + c₂) / 2}) :
    ∃ (T : ℝ) (γ : ℝ → M) (I_dom : Set ℝ),
      0 < T ∧ IsOpen I_dom ∧ Set.Icc (0 : ℝ) T ⊆ I_dom ∧
      S.X_sep.IsIntegralCurve γ I_dom ∧
      γ 0 = strip.Ψ (y, c₁) ∧
      γ T = strip.Ψ (S.Θ_tot y, c₂) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, c₁ ≤ F (γ t) ∧ F (γ t) ≤ c₂ ∧ ¬ IsCriticalPt 5 F (γ t) := by
  classical
  let σ : ℝ → M := fun s => strip.Ψ (S.Φ_tot s y, s)
  have hσ_F : ∀ s ∈ Set.Ioo a_lo b_hi, F (σ s) = s := fun s hs => (strip.hΨ_inv _ s hs).2
  have hσ_contAt : ∀ s ∈ Set.Ioo a_lo b_hi, ContinuousAt σ s := fun s hs =>
    continuousAt_of_maximalAtlas_hasDerivAt_5d fun e' he' hsrc => ⟨_, S.hflow_deriv y s hs e' he' hsrc⟩
  have hσ_cont : ContinuousOn σ (Set.Ioo a_lo b_hi) := fun s hs => (hσ_contAt s hs).continuousWithinAt
  have hlie_pos : ∀ s ∈ Set.Ioo a_lo b_hi, 0 < S.X_sep.lieDeriv F (σ s) := fun s hs => by
    rw [S.hX_lie]
    exact hX_pos _ (by rw [hσ_F s hs]; exact hs.1) (by rw [hσ_F s hs]; exact hs.2)
  let a' : ℝ := (a_lo + c₁) / 2
  let b' : ℝ := (c₂ + b_hi) / 2
  have ha'_oo : a' ∈ Set.Ioo a_lo c₁ := ⟨by dsimp [a']; linarith, by dsimp [a']; linarith⟩
  have hb'_oo : b' ∈ Set.Ioo c₂ b_hi := ⟨by dsimp [b']; linarith, by dsimp [b']; linarith⟩
  have ha'_lt_b' : a' < b' := ha'_oo.2.trans (hc₁_c₂.trans hb'_oo.1)
  have hsub_cc : Set.Icc a' b' ⊆ Set.Ioo a_lo b_hi := fun s hs =>
    ⟨lt_of_lt_of_le ha'_oo.1 hs.1, lt_of_le_of_lt hs.2 hb'_oo.2⟩
  let g_inv : ℝ → ℝ := fun u => (S.X_sep.lieDeriv F (σ u))⁻¹
  have hg_cont : ContinuousOn g_inv (Set.Icc a' b') := by
    have h1 : ContinuousOn (fun u => S.X_sep.lieDeriv F (σ u)) (Set.Icc a' b') :=
      (S.X_sep.contMDiff_lieDeriv hF).continuous.comp_continuousOn (hσ_cont.mono hsub_cc)
    exact h1.inv₀ fun u hu => (hlie_pos u (hsub_cc hu)).ne'
  have hg_pos : ∀ u ∈ Set.Icc a' b', 0 < g_inv u := fun u hu => inv_pos.mpr (hlie_pos u (hsub_cc hu))
  let clamp : ℝ → ℝ := fun u => max a' (min b' u)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ u, clamp u ∈ Set.Icc a' b' := fun u =>
    ⟨le_max_left _ _, max_le ha'_lt_b'.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ u ∈ Set.Icc a' b', clamp u = u := fun u hu => by
    dsimp [clamp]; rw [min_eq_right hu.2, max_eq_right hu.1]
  let g_ext : ℝ → ℝ := fun u => g_inv (clamp u)
  have hgext_cont : Continuous g_ext := hg_cont.comp_continuous hclamp_cont hclamp_mem
  let t_of_s : ℝ → ℝ := fun s => ∫ u in c₁..s, g_ext u
  have ht_deriv_all : ∀ s : ℝ, HasDerivAt t_of_s (g_ext s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right
      (hgext_cont.intervalIntegrable (μ := volume) c₁ s)
      (hgext_cont.stronglyMeasurableAtFilter _ _)
      hgext_cont.continuousAt
  have ht_deriv : ∀ s ∈ Set.Ioo a' b', HasDerivAt t_of_s (g_inv s) s := fun s hs => by
    have h := ht_deriv_all s
    rwa [show g_ext s = g_inv s by dsimp [g_ext]; rw [hclamp_eq s (Set.Ioo_subset_Icc_self hs)]] at h
  have ht_cont : ContinuousOn t_of_s (Set.Icc a' b') :=
    (continuous_iff_continuousAt.mpr fun s => (ht_deriv_all s).continuousAt).continuousOn
  have ht_smono : StrictMonoOn t_of_s (Set.Icc a' b') :=
    strictMonoOn_of_deriv_pos (convex_Icc a' b') ht_cont fun s hs => by
      rw [interior_Icc] at hs
      rw [(ht_deriv s hs).deriv]
      exact hg_pos s (Set.Ioo_subset_Icc_self hs)
  have ht_c₁ : t_of_s c₁ = 0 := intervalIntegral.integral_same
  let T : ℝ := t_of_s c₂
  have hT_pos : 0 < T := by
    rw [← ht_c₁]
    exact ht_smono ⟨ha'_oo.2.le, hc₁_c₂.le.trans hb'_oo.1.le⟩
      ⟨ha'_oo.2.le.trans hc₁_c₂.le, hb'_oo.1.le⟩ hc₁_c₂
  let I_dom : Set ℝ := Set.Ioo (t_of_s a') (t_of_s b')
  have hI_open : IsOpen I_dom := isOpen_Ioo
  have h0T_sub : Set.Icc (0 : ℝ) T ⊆ I_dom := fun τ hτ => by
    have hlt_a : t_of_s a' < 0 := by
      rw [← ht_c₁]
      exact ht_smono ⟨le_rfl, by linarith [ha'_oo.2, hb'_oo.1]⟩
        ⟨ha'_oo.2.le, hc₁_c₂.le.trans hb'_oo.1.le⟩ ha'_oo.2
    have hlt_b : T < t_of_s b' :=
      ht_smono ⟨ha'_oo.2.le.trans hc₁_c₂.le, hb'_oo.1.le⟩
        ⟨by linarith [ha'_oo.2, hb'_oo.1], le_rfl⟩ hb'_oo.1
    exact ⟨lt_of_lt_of_le hlt_a hτ.1, lt_of_le_of_lt hτ.2 hlt_b⟩
  -- Inverse `s_of_t : ℝ → ℝ` on `I_dom` mapping `t_of_s s ↦ s`:
  have hsurj : ∀ τ ∈ I_dom, ∃ s ∈ Set.Ioo a' b', t_of_s s = τ := fun τ hτ => by
    obtain ⟨s, hs_cc, hst⟩ := intermediate_value_Icc (by linarith [ha'_oo.2, hb'_oo.1] : a' ≤ b')
      ht_cont ⟨hτ.1.le, hτ.2.le⟩
    have hs_oo : s ∈ Set.Ioo a' b' := ⟨lt_of_le_of_ne hs_cc.1 fun h => by rw [← h] at hst; linarith [hτ.1],
      lt_of_le_of_ne hs_cc.2 fun h => by rw [h] at hst; linarith [hτ.2]⟩
    exact ⟨s, hs_oo, hst⟩
  let s_of_t : ℝ → ℝ := fun τ => if h : τ ∈ I_dom then (hsurj τ h).choose else c₁
  have hs_mem : ∀ τ ∈ I_dom, s_of_t τ ∈ Set.Ioo a' b' := fun τ hτ => by
    dsimp only [s_of_t]; rw [dite_eq_left hτ]; exact (hsurj τ hτ).choose_spec.1
  have hs_right : ∀ τ ∈ I_dom, t_of_s (s_of_t τ) = τ := fun τ hτ => by
    dsimp only [s_of_t]; rw [dite_eq_left hτ]; exact (hsurj τ hτ).choose_spec.2
  have hs_left : ∀ s ∈ Set.Ioo a' b', s_of_t (t_of_s s) = s := fun s hs => by
    have hts : t_of_s s ∈ I_dom :=
      ⟨ht_smono ⟨le_rfl, by linarith [ha'_oo.2, hb'_oo.1]⟩ (Set.Ioo_subset_Icc_self hs) hs.1,
       ht_smono (Set.Ioo_subset_Icc_self hs) ⟨by linarith [ha'_oo.2, hb'_oo.1], le_rfl⟩ hs.2⟩
    exact ht_smono.injOn (Set.Ioo_subset_Icc_self (hs_mem _ hts)) (Set.Ioo_subset_Icc_self hs)
      (hs_right _ hts)
  have hs_smono : StrictMonoOn s_of_t I_dom := fun τ₁ h₁ τ₂ h₂ hlt => by
    by_contra hge; push Not at hge
    have hle := ht_smono.monotoneOn (Set.Ioo_subset_Icc_self (hs_mem τ₂ h₂))
      (Set.Ioo_subset_Icc_self (hs_mem τ₁ h₁)) hge
    rw [hs_right τ₁ h₁, hs_right τ₂ h₂] at hle; linarith
  have hs_contAt : ∀ τ ∈ I_dom, ContinuousAt s_of_t τ := fun τ hτ => by
    have hs := hs_mem τ hτ
    rw [Metric.continuousAt_iff]
    intro ε hε
    let s₁ := max a' (s_of_t τ - ε / 2)
    let s₂ := min b' (s_of_t τ + ε / 2)
    have hs₁_lt : s₁ < s_of_t τ := max_lt hs.1 (by linarith)
    have hs₂_gt : s_of_t τ < s₂ := lt_min hs.2 (by linarith)
    have ht₁_lt : t_of_s s₁ < τ := by
      rw [← hs_right τ hτ]
      exact ht_smono ⟨le_max_left _ _, (hs₁_lt.trans hs.2).le⟩ (Set.Ioo_subset_Icc_self hs) hs₁_lt
    have ht₂_gt : τ < t_of_s s₂ := by
      rw [← hs_right τ hτ]
      exact ht_smono (Set.Ioo_subset_Icc_self hs) ⟨(hs.1.trans hs₂_gt).le, min_le_left _ _⟩ hs₂_gt
    let δ := min (min (τ - t_of_s s₁) (t_of_s s₂ - τ)) (min (τ - t_of_s a') (t_of_s b' - τ))
    have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith [hτ.1]) (by linarith [hτ.2]))
    refine ⟨δ, hδ_pos, fun u hu => ?_⟩
    rw [Real.dist_eq, abs_lt] at hu
    have hu_dom : u ∈ I_dom := ⟨by have : δ ≤ τ - t_of_s a' := (min_le_right _ _).trans (min_le_left _ _); linarith,
      by have : δ ≤ t_of_s b' - τ := (min_le_right _ _).trans (min_le_right _ _); linarith⟩
    have hu_gt : t_of_s s₁ < u := by
      have : δ ≤ τ - t_of_s s₁ := (min_le_left _ _).trans (min_le_left _ _); linarith
    have hu_lt : u < t_of_s s₂ := by
      have : δ ≤ t_of_s s₂ - τ := (min_le_left _ _).trans (min_le_right _ _); linarith
    have hsu_gt : s₁ < s_of_t u := by
      by_contra hle; push Not at hle
      have := ht_smono.monotoneOn (Set.Ioo_subset_Icc_self (hs_mem u hu_dom))
        ⟨le_max_left _ _, (hs₁_lt.trans hs.2).le⟩ hle
      rw [hs_right u hu_dom] at this; linarith
    have hsu_lt : s_of_t u < s₂ := by
      by_contra hge; push Not at hge
      have := ht_smono.monotoneOn ⟨(hs.1.trans hs₂_gt).le, min_le_left _ _⟩
        (Set.Ioo_subset_Icc_self (hs_mem u hu_dom)) hge
      rw [hs_right u hu_dom] at this; linarith
    rw [Real.dist_eq, abs_lt]
    have h1 : s_of_t τ - ε / 2 ≤ s₁ := le_max_right _ _
    have h2 : s₂ ≤ s_of_t τ + ε / 2 := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  have hs_deriv : ∀ τ ∈ I_dom, HasDerivAt s_of_t (S.X_sep.lieDeriv F (σ (s_of_t τ))) τ := fun τ hτ => by
    have hs := hs_mem τ hτ
    have hd_t := ht_deriv (s_of_t τ) hs
    have hne : g_inv (s_of_t τ) ≠ 0 := (hg_pos _ (Set.Ioo_subset_Icc_self hs)).ne'
    have hinv_d : HasDerivAt s_of_t (g_inv (s_of_t τ))⁻¹ τ :=
      hd_t.of_local_left_inverse (hs_contAt τ hτ) hne
        (Filter.eventually_of_mem (hI_open.mem_nhds hτ) fun u hu => hs_right u hu)
    simpa [g_inv, inv_inv] using hinv_d
  let γ : ℝ → M := fun τ => σ (s_of_t τ)
  have hγ_curve : S.X_sep.IsIntegralCurve γ I_dom := by
    refine ⟨fun τ hτ => (hσ_contAt _ (hsub_cc (Set.Ioo_subset_Icc_self (hs_mem τ hτ)))).comp
        (hs_contAt τ hτ) |>.continuousWithinAt, ?_⟩
    intro τ hτ e' he' hsrc
    have hs_oo : s_of_t τ ∈ Set.Ioo a_lo b_hi := hsub_cc (Set.Ioo_subset_Icc_self (hs_mem τ hτ))
    have hd_σ := S.hflow_deriv y (s_of_t τ) hs_oo e' he' hsrc
    have hd_s := hs_deriv τ hτ
    have hcomp := hd_σ.scomp τ hd_s
    have hpos_lie : 0 < S.X_sep.lieDeriv F (γ τ) := hlie_pos _ hs_oo
    rw [smul_smul, mul_inv_cancel₀ hpos_lie.ne', one_smul] at hcomp
    exact hcomp
  have hs_0 : s_of_t 0 = c₁ := by
    rw [← ht_c₁]; exact hs_left c₁ ⟨ha'_oo.2, hc₁_c₂.trans hb'_oo.1⟩
  have hs_T : s_of_t T = c₂ := hs_left c₂ ⟨ha'_oo.2.trans hc₁_c₂, hb'_oo.1⟩
  have hγ_0 : γ 0 = strip.Ψ (y, c₁) := by
    change strip.Ψ (S.Φ_tot (s_of_t 0) y, s_of_t 0) = _
    rw [hs_0, S.hΦ_lo y c₁ (by linarith [S.hδ_pos])]
  have hγ_T : γ T = strip.Ψ (S.Θ_tot y, c₂) := by
    change strip.Ψ (S.Φ_tot (s_of_t T) y, s_of_t T) = _
    rw [hs_T, S.hΦ_hi y c₂ (by linarith [S.hδ_pos])]
  refine ⟨T, γ, I_dom, hT_pos, hI_open, h0T_sub, hγ_curve, hγ_0, hγ_T, fun τ hτ => ?_⟩
  have hτ_dom : τ ∈ I_dom := h0T_sub hτ
  have hs_oo : s_of_t τ ∈ Set.Ioo a_lo b_hi := hsub_cc (Set.Ioo_subset_Icc_self (hs_mem τ hτ_dom))
  have hs_ge : c₁ ≤ s_of_t τ := by
    rw [← hs_0]; exact hs_smono.monotoneOn (h0T_sub ⟨le_rfl, hT_pos.le⟩) hτ_dom hτ.1
  have hs_le : s_of_t τ ≤ c₂ := by
    rw [← hs_T]; exact hs_smono.monotoneOn hτ_dom (h0T_sub ⟨hT_pos.le, le_rfl⟩) hτ.2
  have hF_eq : F (γ τ) = s_of_t τ := hσ_F _ hs_oo
  refine ⟨by rw [hF_eq]; exact hs_ge, by rw [hF_eq]; exact hs_le, ?_⟩
  exact (hX_pos_crit (γ τ)).mp (by rw [← S.hX_lie]; exact hlie_pos _ hs_oo)

end SepFlowTransit

/-! ## Section 3 — Universal Moat-Separated Radial-Shell Spread Bound -/

section MoatShellSpread

/-- **Moat-Separated Radial-Shell Spread Lemma (`w2_swarm_escape_moat_shell_spread_5d`)**:
If `X_new` agrees with `X` outside a sequence of open radial shells `r_sm ⁻¹' Ioo (a_sh m) (b_sh m)`
of widths `≤ L_sh` separated by moats of width strictly greater than `R` (`b_sh m + R < a_sh (m + 1)`),
then ANY positive-collinear curve of `X_new` enters at most ONE shell and has radial spread
`≤ L_sh + 2 * R` (completely independent of what `X_new` does inside each shell)! -/
theorem w2_swarm_escape_moat_shell_spread_5d
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {r_sm : M → ℝ} (hr_cont : Continuous r_sm)
    {X X_new : SmoothVectorField 5 M} {R L_sh : ℝ}
    (hR_nn : 0 ≤ R) (hL_nn : 0 ≤ L_sh)
    (hX_spread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R)
    {a_sh b_sh : ℕ → ℝ}
    (hsh_le : ∀ m, a_sh m ≤ b_sh m)
    (hsh_width : ∀ m, b_sh m - a_sh m ≤ L_sh)
    (hsh_gap : ∀ m, b_sh m + R < a_sh (m + 1))
    (hX_out : ∀ x : M, (∀ m : ℕ, r_sm x ∉ Set.Ioo (a_sh m) (b_sh m)) → X_new.toFun x = X.toFun x) :
    ∀ t₁ t₂, t₁ ≤ t₂ → ∀ γ : ℝ → M, IsPosCollinearCurve X_new γ t₁ t₂ →
      |r_sm (γ t₂) - r_sm (γ t₁)| ≤ L_sh + 2 * R := by
  have ha_mono : Monotone a_sh := monotone_nat_of_le_succ fun m => by
    linarith [hsh_le m, hsh_gap m]
  have hb_mono : Monotone b_sh := monotone_nat_of_le_succ fun m => by
    linarith [hsh_le (m + 1), hsh_gap m]
  have hmoat_out : ∀ (m : ℕ) (x : M), b_sh m < r_sm x → r_sm x < a_sh (m + 1) →
      X_new.toFun x = X.toFun x := fun m x h1 h2 =>
    hX_out x fun k hk => by
      rcases le_or_gt k m with hkm | hkm
      · have := hb_mono hkm; linarith [hk.2]
      · have := ha_mono (Nat.succ_le_of_lt hkm); linarith [hk.1]
  intro t₁ t₂ ht₁₂ γ hγ
  have hrγ : ContinuousOn (fun t => r_sm (γ t)) (Set.Icc t₁ t₂) := hr_cont.comp_continuousOn hγ.1
  -- No curve can cross any moat `(b_sh m, a_sh (m + 1))` in either direction:
  have hno_cross : ∀ (m : ℕ) (s₁ s₂ : ℝ), s₁ ∈ Set.Icc t₁ t₂ → s₂ ∈ Set.Icc t₁ t₂ →
      r_sm (γ s₁) ≤ b_sh m → a_sh (m + 1) ≤ r_sm (γ s₂) → False := by
    intro m s₁ s₂ hs₁ hs₂ hr₁ hr₂
    have hlt_ab : b_sh m < a_sh (m + 1) := by linarith [hsh_gap m]
    rcases le_total s₁ s₂ with h12 | h21
    · -- Upward crossing on `[s₁, s₂]`:
      let S_hi : Set ℝ := {s ∈ Set.Icc s₁ s₂ | a_sh (m + 1) ≤ r_sm (γ s)}
      have hShi_ne : S_hi.Nonempty := ⟨s₂, ⟨h12, le_rfl⟩, hr₂⟩
      have hShi_cl : IsClosed S_hi :=
        (hrγ.mono (Set.Icc_subset_Icc hs₁.1 hs₂.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      let u₂ : ℝ := sInf S_hi
      have hu₂_mem : u₂ ∈ S_hi := hShi_cl.csInf_mem hShi_ne ⟨s₁, fun _ h => h.1.1⟩
      have hu₂_eq : r_sm (γ u₂) = a_sh (m + 1) := by
        apply le_antisymm _ hu₂_mem.2
        by_contra hgt; push Not at hgt
        have hs₁_lt : s₁ < u₂ := lt_of_le_of_ne hu₂_mem.1.1 fun hEq => by rw [← hEq] at hgt; linarith
        obtain ⟨c, hc, hceq⟩ := intermediate_value_Icc hs₁_lt.le
          (hrγ.mono (Set.Icc_subset_Icc hs₁.1 (hu₂_mem.1.2.trans hs₂.2))) ⟨by linarith, hgt.le⟩
        have hc_lt : c < u₂ := lt_of_le_of_ne hc.2 fun hEq => by rw [hEq] at hceq; linarith
        have hc_mem : c ∈ S_hi := ⟨⟨hc.1, hc.2.trans hu₂_mem.1.2⟩, by linarith⟩
        exact not_lt.mpr (csInf_le ⟨s₁, fun _ h => (by exact h.1.1)⟩ hc_mem) hc_lt
      let S_lo : Set ℝ := {s ∈ Set.Icc s₁ u₂ | r_sm (γ s) ≤ b_sh m}
      have hSlo_ne : S_lo.Nonempty := ⟨s₁, ⟨le_rfl, hu₂_mem.1.1⟩, hr₁⟩
      have hSlo_cl : IsClosed S_lo :=
        (hrγ.mono (Set.Icc_subset_Icc hs₁.1 (hu₂_mem.1.2.trans hs₂.2))).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Iic
      let u₁ : ℝ := sSup S_lo
      have hu₁_mem : u₁ ∈ S_lo := hSlo_cl.csSup_mem hSlo_ne ⟨u₂, fun _ h => h.1.2⟩
      have hu₁_lt : u₁ < u₂ := lt_of_le_of_ne hu₁_mem.1.2 fun hEq => by
        have h := hu₁_mem.2; rw [hEq, hu₂_eq] at h; linarith
      have hu₁_eq : r_sm (γ u₁) = b_sh m := by
        apply le_antisymm hu₁_mem.2
        by_contra hlt; push Not at hlt
        obtain ⟨c, hc, hceq⟩ := intermediate_value_Icc hu₁_lt.le
          (hrγ.mono (Set.Icc_subset_Icc (hs₁.1.trans hu₁_mem.1.1) (hu₂_mem.1.2.trans hs₂.2)))
          ⟨hlt.le, by rw [hu₂_eq]; linarith⟩
        have hc_gt : u₁ < c := lt_of_le_of_ne hc.1 fun hEq => by rw [← hEq] at hceq; linarith
        have hc_mem : c ∈ S_lo := ⟨⟨hu₁_mem.1.1.trans hc.1, hc.2⟩, by linarith⟩
        exact not_lt.mpr (le_csSup ⟨u₂, fun _ h => (by exact h.1.2)⟩ hc_mem) hc_gt
      have hX_seg : IsPosCollinearCurve X γ u₁ u₂ := by
        refine ⟨hγ.1.mono (Set.Icc_subset_Icc (hs₁.1.trans hu₁_mem.1.1) (hu₂_mem.1.2.trans hs₂.2)),
          fun t ht => ?_⟩
        have ht_oo : t ∈ Set.Ioo t₁ t₂ :=
          ⟨lt_of_le_of_lt (hs₁.1.trans hu₁_mem.1.1) ht.1, lt_of_lt_of_le ht.2 (hu₂_mem.1.2.trans hs₂.2)⟩
        have hgt_b : b_sh m < r_sm (γ t) := by
          by_contra hle; push Not at hle
          have : t ∈ S_lo := ⟨⟨hu₁_mem.1.1.trans ht.1.le, ht.2.le⟩, hle⟩
          exact not_lt.mpr (le_csSup ⟨u₂, fun _ h => (by exact h.1.2)⟩ this) ht.1
        have hlt_a : r_sm (γ t) < a_sh (m + 1) := by
          by_contra hge; push Not at hge
          have : t ∈ S_hi := ⟨⟨hu₁_mem.1.1.trans ht.1.le, ht.2.le.trans hu₂_mem.1.2⟩, hge⟩
          exact not_lt.mpr (csInf_le ⟨s₁, fun _ h => (by exact h.1.1)⟩ this) ht.2
        obtain ⟨c, hc_pos, hd⟩ := hγ.2 t ht_oo
        refine ⟨c, hc_pos, fun e he hsrc => ?_⟩
        have hcv : chartVec e X_new.toFun (e (γ t)) = chartVec e X.toFun (e (γ t)) := by
          unfold chartVec; rw [e.left_inv hsrc, hmoat_out m (γ t) hgt_b hlt_a]
        simpa only [hcv] using hd e he hsrc
      have hsp := hX_spread u₁ u₂ hu₁_lt.le γ hX_seg
      rw [hu₁_eq, hu₂_eq, abs_of_nonneg (by linarith)] at hsp
      linarith [hsh_gap m]
    · -- Downward crossing on `[s₂, s₁]`:
      let S_lo : Set ℝ := {s ∈ Set.Icc s₂ s₁ | r_sm (γ s) ≤ b_sh m}
      have hSlo_ne : S_lo.Nonempty := ⟨s₁, ⟨h21, le_rfl⟩, hr₁⟩
      have hSlo_cl : IsClosed S_lo :=
        (hrγ.mono (Set.Icc_subset_Icc hs₂.1 hs₁.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      let u₂ : ℝ := sInf S_lo
      have hu₂_mem : u₂ ∈ S_lo := hSlo_cl.csInf_mem hSlo_ne ⟨s₂, fun _ h => h.1.1⟩
      have hu₂_eq : r_sm (γ u₂) = b_sh m := by
        apply le_antisymm hu₂_mem.2
        by_contra hlt; push Not at hlt
        have hs₂_lt : s₂ < u₂ := lt_of_le_of_ne hu₂_mem.1.1 fun hEq => by rw [← hEq] at hlt; linarith
        obtain ⟨c, hc, hceq⟩ := intermediate_value_Icc' hs₂_lt.le
          (hrγ.mono (Set.Icc_subset_Icc hs₂.1 (hu₂_mem.1.2.trans hs₁.2))) ⟨hlt.le, by linarith⟩
        have hc_lt : c < u₂ := lt_of_le_of_ne hc.2 fun hEq => by rw [hEq] at hceq; linarith
        have hc_mem : c ∈ S_lo := ⟨⟨hc.1, hc.2.trans hu₂_mem.1.2⟩, by linarith⟩
        exact not_lt.mpr (csInf_le ⟨s₂, fun _ h => (by exact h.1.1)⟩ hc_mem) hc_lt
      let S_hi : Set ℝ := {s ∈ Set.Icc s₂ u₂ | a_sh (m + 1) ≤ r_sm (γ s)}
      have hShi_ne : S_hi.Nonempty := ⟨s₂, ⟨le_rfl, hu₂_mem.1.1⟩, hr₂⟩
      have hShi_cl : IsClosed S_hi :=
        (hrγ.mono (Set.Icc_subset_Icc hs₂.1 (hu₂_mem.1.2.trans hs₁.2))).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
      let u₁ : ℝ := sSup S_hi
      have hu₁_mem : u₁ ∈ S_hi := hShi_cl.csSup_mem hShi_ne ⟨u₂, fun _ h => h.1.2⟩
      have hu₁_lt : u₁ < u₂ := lt_of_le_of_ne hu₁_mem.1.2 fun hEq => by
        have h := hu₁_mem.2; rw [hEq, hu₂_eq] at h; linarith
      have hu₁_eq : r_sm (γ u₁) = a_sh (m + 1) := by
        apply le_antisymm _ hu₁_mem.2
        by_contra hgt; push Not at hgt
        obtain ⟨c, hc, hceq⟩ := intermediate_value_Icc' hu₁_lt.le
          (hrγ.mono (Set.Icc_subset_Icc (hs₂.1.trans hu₁_mem.1.1) (hu₂_mem.1.2.trans hs₁.2)))
          ⟨by rw [hu₂_eq]; linarith, hgt.le⟩
        have hc_gt : u₁ < c := lt_of_le_of_ne hc.1 fun hEq => by rw [← hEq] at hceq; linarith
        have hc_mem : c ∈ S_hi := ⟨⟨hu₁_mem.1.1.trans hc.1, hc.2⟩, by linarith⟩
        exact not_lt.mpr (le_csSup ⟨u₂, fun _ h => (by exact h.1.2)⟩ hc_mem) hc_gt
      have hX_seg : IsPosCollinearCurve X γ u₁ u₂ := by
        refine ⟨hγ.1.mono (Set.Icc_subset_Icc (hs₂.1.trans hu₁_mem.1.1) (hu₂_mem.1.2.trans hs₁.2)),
          fun t ht => ?_⟩
        have ht_oo : t ∈ Set.Ioo t₁ t₂ :=
          ⟨lt_of_le_of_lt (hs₂.1.trans hu₁_mem.1.1) ht.1, lt_of_lt_of_le ht.2 (hu₂_mem.1.2.trans hs₁.2)⟩
        have hgt_b : b_sh m < r_sm (γ t) := by
          by_contra hle; push Not at hle
          have : t ∈ S_lo := ⟨⟨hu₁_mem.1.1.trans ht.1.le, ht.2.le.trans hu₂_mem.1.2⟩, hle⟩
          exact not_lt.mpr (csInf_le ⟨s₂, fun _ h => (by exact h.1.1)⟩ this) ht.2
        have hlt_a : r_sm (γ t) < a_sh (m + 1) := by
          by_contra hge; push Not at hge
          have : t ∈ S_hi := ⟨⟨hu₁_mem.1.1.trans ht.1.le, ht.2.le⟩, hge⟩
          exact not_lt.mpr (le_csSup ⟨u₂, fun _ h => (by exact h.1.2)⟩ this) ht.1
        obtain ⟨c, hc_pos, hd⟩ := hγ.2 t ht_oo
        refine ⟨c, hc_pos, fun e he hsrc => ?_⟩
        have hcv : chartVec e X_new.toFun (e (γ t)) = chartVec e X.toFun (e (γ t)) := by
          unfold chartVec; rw [e.left_inv hsrc, hmoat_out m (γ t) hgt_b hlt_a]
        simpa only [hcv] using hd e he hsrc
      have hsp := hX_spread u₁ u₂ hu₁_lt.le γ hX_seg
      rw [hu₁_eq, hu₂_eq, abs_sub_comm, abs_of_nonneg (by linarith)] at hsp
      linarith [hsh_gap m]
  -- Now split on whether `γ` enters any open shell on `(t₁, t₂)`:
  by_cases hhit : ∃ (m : ℕ) (s : ℝ), s ∈ Set.Ioo t₁ t₂ ∧ r_sm (γ s) ∈ Set.Ioo (a_sh m) (b_sh m)
  · rcases hhit with ⟨m, s₀, hs₀, hrm₀⟩
    -- No other shell `k ≠ m` can be entered on `[t₁, t₂]`:
    have hunique : ∀ (k : ℕ), k ≠ m → ∀ s ∈ Set.Icc t₁ t₂, r_sm (γ s) ∉ Set.Ioo (a_sh k) (b_sh k) := by
      intro k hkm s hs hrk
      rcases lt_or_gt_of_ne hkm with hlt | hgt
      · have hle_b : r_sm (γ s) ≤ b_sh k := hrk.2.le
        have hge_a : a_sh (k + 1) ≤ r_sm (γ s₀) := (ha_mono (Nat.succ_le_of_lt hlt)).trans hrm₀.1.le
        exact hno_cross k s s₀ hs (Set.Ioo_subset_Icc_self hs₀) hle_b hge_a
      · have hle_b : r_sm (γ s₀) ≤ b_sh m := hrm₀.2.le
        have hge_a : a_sh (m + 1) ≤ r_sm (γ s) := (ha_mono (Nat.succ_le_of_lt hgt)).trans hrk.1.le
        exact hno_cross m s₀ s (Set.Ioo_subset_Icc_self hs₀) hs hle_b hge_a
    let E : Set ℝ := {s ∈ Set.Icc t₁ t₂ | r_sm (γ s) ∈ Set.Icc (a_sh m) (b_sh m)}
    have hE_ne : E.Nonempty := ⟨s₀, Set.Ioo_subset_Icc_self hs₀, hrm₀.1.le, hrm₀.2.le⟩
    have hE_cl : IsClosed E := hrγ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc
    let s_min : ℝ := sInf E
    let s_max : ℝ := sSup E
    have hsmin_E : s_min ∈ E := hE_cl.csInf_mem hE_ne ⟨t₁, fun _ h => h.1.1⟩
    have hsmax_E : s_max ∈ E := hE_cl.csSup_mem hE_ne ⟨t₂, fun _ h => h.1.2⟩
    have hleft_sp : |r_sm (γ s_min) - r_sm (γ t₁)| ≤ R := by
      have hX_l : IsPosCollinearCurve X γ t₁ s_min := by
        refine ⟨hγ.1.mono (Set.Icc_subset_Icc le_rfl hsmin_E.1.2), fun t ht => ?_⟩
        have ht_oo : t ∈ Set.Ioo t₁ t₂ := ⟨ht.1, lt_of_lt_of_le ht.2 hsmin_E.1.2⟩
        obtain ⟨c, hc_pos, hd⟩ := hγ.2 t ht_oo
        refine ⟨c, hc_pos, fun e he hsrc => ?_⟩
        have hout : ∀ k : ℕ, r_sm (γ t) ∉ Set.Ioo (a_sh k) (b_sh k) := fun k hk => by
          by_cases hkm : k = m
          · subst hkm
            have : t ∈ E := ⟨Set.Ioo_subset_Icc_self ht_oo, hk.1.le, hk.2.le⟩
            exact not_lt.mpr (csInf_le ⟨t₁, fun _ h => (by exact h.1.1)⟩ this) ht.2
          · exact hunique k hkm t (Set.Ioo_subset_Icc_self ht_oo) hk
        have hcv : chartVec e X_new.toFun (e (γ t)) = chartVec e X.toFun (e (γ t)) := by
          unfold chartVec; rw [e.left_inv hsrc, hX_out (γ t) hout]
        simpa only [hcv] using hd e he hsrc
      exact hX_spread t₁ s_min hsmin_E.1.1 γ hX_l
    have hright_sp : |r_sm (γ t₂) - r_sm (γ s_max)| ≤ R := by
      have hX_r : IsPosCollinearCurve X γ s_max t₂ := by
        refine ⟨hγ.1.mono (Set.Icc_subset_Icc hsmax_E.1.1 le_rfl), fun t ht => ?_⟩
        have ht_oo : t ∈ Set.Ioo t₁ t₂ := ⟨lt_of_le_of_lt hsmax_E.1.1 ht.1, ht.2⟩
        obtain ⟨c, hc_pos, hd⟩ := hγ.2 t ht_oo
        refine ⟨c, hc_pos, fun e he hsrc => ?_⟩
        have hout : ∀ k : ℕ, r_sm (γ t) ∉ Set.Ioo (a_sh k) (b_sh k) := fun k hk => by
          by_cases hkm : k = m
          · subst hkm
            have : t ∈ E := ⟨Set.Ioo_subset_Icc_self ht_oo, hk.1.le, hk.2.le⟩
            exact not_lt.mpr (le_csSup ⟨t₂, fun _ h => (by exact h.1.2)⟩ this) ht.1
          · exact hunique k hkm t (Set.Ioo_subset_Icc_self ht_oo) hk
        have hcv : chartVec e X_new.toFun (e (γ t)) = chartVec e X.toFun (e (γ t)) := by
          unfold chartVec; rw [e.left_inv hsrc, hX_out (γ t) hout]
        simpa only [hcv] using hd e he hsrc
      exact hX_spread s_max t₂ hsmax_E.1.2 γ hX_r
    have hmid_sp : |r_sm (γ s_max) - r_sm (γ s_min)| ≤ L_sh := by
      rw [abs_le]
      exact ⟨by linarith [hsmin_E.2.2, hsmax_E.2.1, hsh_width m],
        by linarith [hsmin_E.2.1, hsmax_E.2.2, hsh_width m]⟩
    have htri := abs_add_le (r_sm (γ t₂) - r_sm (γ s_max)) (r_sm (γ s_max) - r_sm (γ s_min))
    calc |r_sm (γ t₂) - r_sm (γ t₁)|
        = |(r_sm (γ t₂) - r_sm (γ s_max)) + (r_sm (γ s_max) - r_sm (γ s_min)) +
            (r_sm (γ s_min) - r_sm (γ t₁))| := by ring_nf
      _ ≤ |(r_sm (γ t₂) - r_sm (γ s_max)) + (r_sm (γ s_max) - r_sm (γ s_min))| +
            |r_sm (γ s_min) - r_sm (γ t₁)| := abs_add_le _ _
      _ ≤ |r_sm (γ t₂) - r_sm (γ s_max)| + |r_sm (γ s_max) - r_sm (γ s_min)| +
            |r_sm (γ s_min) - r_sm (γ t₁)| := by linarith
      _ ≤ R + L_sh + R := by linarith
      _ = L_sh + 2 * R := by ring
  · push Not at hhit
    have hX_all : IsPosCollinearCurve X γ t₁ t₂ := by
      refine ⟨hγ.1, fun t ht => ?_⟩
      obtain ⟨c, hc_pos, hd⟩ := hγ.2 t ht
      refine ⟨c, hc_pos, fun e he hsrc => ?_⟩
      have hcv : chartVec e X_new.toFun (e (γ t)) = chartVec e X.toFun (e (γ t)) := by
        unfold chartVec; rw [e.left_inv hsrc, hX_out (γ t) fun m => hhit m t ht]
      simpa only [hcv] using hd e he hsrc
    linarith [hX_spread t₁ t₂ ht₁₂ γ hX_all]

end MoatShellSpread

/-! ## Section 4 — Exact Morse Flow Dynamics, Critical Approach & Clean Escape -/

section MorseFlowAndEscape

/-- Exact `morseGrad2 k` Euclidean flow on `Euc 5`: negative coordinates contract as `exp (-2t)`,
positive coordinates expand as `exp (2t)`. -/
def w2SwarmMorseFlow (k : ℕ) (t : ℝ) (z : Euc5) : Euc5 :=
  WithLp.toLp 2 fun i : Fin 5 => if i.1 < k then z i * Real.exp (-2 * t) else z i * Real.exp (2 * t)

lemma w2SwarmMorseFlow_zero (k : ℕ) (z : Euc5) : w2SwarmMorseFlow k 0 z = z := by
  ext i; simp [w2SwarmMorseFlow]

lemma w2SwarmMorseFlow_add (k : ℕ) (s t : ℝ) (z : Euc5) :
    w2SwarmMorseFlow k s (w2SwarmMorseFlow k t z) = w2SwarmMorseFlow k (s + t) z := by
  ext i
  change (if i.1 < k then _ else _) = (if i.1 < k then _ else _)
  by_cases hi : i.1 < k
  · simp only [hi, ↓reduceIte, w2SwarmMorseFlow, mul_assoc, ← Real.exp_add]; congr 2; ring
  · simp only [hi, ↓reduceIte, w2SwarmMorseFlow, mul_assoc, ← Real.exp_add]; congr 2; ring

lemma w2SwarmMorseFlow_hasDerivAt (k : ℕ) (t : ℝ) (z : Euc5) :
    HasDerivAt (fun s => w2SwarmMorseFlow k s z) (morseGrad2 k (w2SwarmMorseFlow k t z)) t := by
  let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : HasDerivAt
      (fun s (i : Fin 5) => if i.1 < k then z i * Real.exp (-2 * s) else z i * Real.exp (2 * s))
      (fun i : Fin 5 => if i.1 < k then -2 * (z i * Real.exp (-2 * t)) else 2 * (z i * Real.exp (2 * t))) t := by
    rw [hasDerivAt_pi]; intro i
    by_cases hi : i.1 < k
    · simp only [hi, ↓reduceIte]
      have h1 : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by simpa using (hasDerivAt_id' t).const_mul (-2 : ℝ)
      have h2 := ((Real.hasDerivAt_exp (-2 * t)).comp t h1).const_mul (z i)
      have hval : z i * (Real.exp (-2 * t) * -2) = -2 * (z i * Real.exp (-2 * t)) := by ring
      rwa [hval] at h2
    · simp only [hi, ↓reduceIte]
      have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
      have h2 := ((Real.hasDerivAt_exp (2 * t)).comp t h1).const_mul (z i)
      have hval : z i * (Real.exp (2 * t) * 2) = 2 * (z i * Real.exp (2 * t)) := by ring
      rwa [hval] at h2
  have hcomp := toEuc.hasFDerivAt.comp_hasDerivAt t hpi
  refine hcomp.congr_deriv ?_
  ext i
  change (toEuc _) i = (morseGrad2 k (w2SwarmMorseFlow k t z)) i
  by_cases hi : i.1 < k <;> simp [toEuc, morseGrad2, morseGradVec, w2SwarmMorseFlow, hi]

/-- Negative-index squared norm `u_k(z) = ∑_{i < k} (z i)^2`. -/
def w2MorseNegSq (k : ℕ) (z : Euc5) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => i.1 < k), (z i) ^ 2

/-- Positive-index squared norm `v_k(z) = ∑_{k ≤ i} (z i)^2`. -/
def w2MorsePosSq (k : ℕ) (z : Euc5) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => k ≤ i.1), (z i) ^ 2

lemma w2MorseNegSq_nonneg (k : ℕ) (z : Euc5) : 0 ≤ w2MorseNegSq k z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma w2MorsePosSq_nonneg (k : ℕ) (z : Euc5) : 0 ≤ w2MorsePosSq k z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma w2MorseQuad_eq_pos_sub_neg (k : ℕ) (z : Euc5) :
    morseQuad k 5 z = w2MorsePosSq k z - w2MorseNegSq k z := by
  unfold morseQuad w2MorsePosSq w2MorseNegSq; ring

lemma w2NormSq_eq_neg_add_pos (k : ℕ) (z : Euc5) :
    ‖z‖ ^ 2 = w2MorseNegSq k z + w2MorsePosSq k z := by
  rw [EuclideanSpace.norm_sq_eq]
  have h1 : ∑ i : Fin 5, ‖z i‖ ^ 2 = ∑ i : Fin 5, (z i) ^ 2 :=
    Finset.sum_congr rfl fun _ _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 5 => i.1 < k)]
  unfold w2MorseNegSq w2MorsePosSq
  congr 1
  exact Finset.sum_congr (by ext i; simp [not_lt]) fun _ _ => rfl

lemma w2MorseNegSq_flow (k : ℕ) (t : ℝ) (z : Euc5) :
    w2MorseNegSq k (w2SwarmMorseFlow k t z) = w2MorseNegSq k z * Real.exp (-4 * t) := by
  unfold w2MorseNegSq
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hlt : i.1 < k := (Finset.mem_filter.mp hi).2
  simp only [w2SwarmMorseFlow, hlt, ↓reduceIte, mul_pow, ← Real.exp_nat_mul]
  have h4 : (2 : ℕ) * (-2 * t) = -4 * t := by ring
  rw [h4]

lemma w2MorsePosSq_flow (k : ℕ) (t : ℝ) (z : Euc5) :
    w2MorsePosSq k (w2SwarmMorseFlow k t z) = w2MorsePosSq k z * Real.exp (4 * t) := by
  unfold w2MorsePosSq
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hge : ¬ i.1 < k := not_lt.mpr (Finset.mem_filter.mp hi).2
  simp only [w2SwarmMorseFlow, hge, ↓reduceIte, mul_pow, ← Real.exp_nat_mul]
  have h4 : (2 : ℕ) * (2 * t) = 4 * t := by ring
  rw [h4]

lemma w2MorsePosSq_eq_zero_iff (k : ℕ) (z : Euc5) :
    w2MorsePosSq k z = 0 ↔ ∀ i : Fin 5, k ≤ i.1 → z i = 0 := by
  unfold w2MorsePosSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp

lemma w2MorseNegSq_eq_zero_iff (k : ℕ) (z : Euc5) :
    w2MorseNegSq k z = 0 ↔ ∀ i : Fin 5, i.1 < k → z i = 0 := by
  unfold w2MorseNegSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp

/-- Pulling `w2SwarmMorseFlow` back via `φ.symm` gives an exact `X`-integral curve whenever it stays
in `Metric.ball 0 r_m`. -/
lemma w2_swarm_escape_morseFlow_isIntegralCurve_5d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X : SmoothVectorField 5 M} {k : ℕ}
    {φ : OpenPartialHomeomorph M Euc5} {r_m : ℝ}
    (hφ_ma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb : Metric.closedBall (0 : Euc5) r_m ⊆ φ.target)
    (hφ_X : ∀ z ∈ Metric.closedBall (0 : Euc5) r_m, chartVec φ X.toFun z = morseGrad2 k z)
    {z : Euc5} {I : Set ℝ} (hI_open : IsOpen I)
    (hin : ∀ t ∈ I, w2SwarmMorseFlow k t z ∈ Metric.ball (0 : Euc5) r_m) :
    X.IsIntegralCurve (fun t => φ.symm (w2SwarmMorseFlow k t z)) I := by
  have hflow_cont : Continuous (fun t => w2SwarmMorseFlow k t z) :=
    continuous_iff_continuousAt.mpr fun t => (w2SwarmMorseFlow_hasDerivAt k t z).continuousAt
  have hcontM : ContinuousOn (fun t => φ.symm (w2SwarmMorseFlow k t z)) I :=
    φ.continuousOn_symm.comp hflow_cont.continuousOn fun t ht =>
      hcb (Metric.ball_subset_closedBall (hin t ht))
  refine ⟨hcontM, fun t ht e he hsrc => ?_⟩
  have hcb_t : w2SwarmMorseFlow k t z ∈ Metric.closedBall (0 : Euc5) r_m :=
    Metric.ball_subset_closedBall (hin t ht)
  have hd_φ : HasDerivAt (fun u => φ (φ.symm (w2SwarmMorseFlow k u z)))
      (chartVec φ X.toFun (φ (φ.symm (w2SwarmMorseFlow k t z)))) t := by
    have hev : (fun u => φ (φ.symm (w2SwarmMorseFlow k u z))) =ᶠ[𝓝 t] fun u => w2SwarmMorseFlow k u z :=
      Filter.eventually_of_mem (hI_open.mem_nhds ht) fun u hu =>
        φ.right_inv (hcb (Metric.ball_subset_closedBall (hin u hu)))
    rw [φ.right_inv (hcb hcb_t), hφ_X _ hcb_t]
    exact (w2SwarmMorseFlow_hasDerivAt k t z).congr_of_eventuallyEq hev
  exact X.hasDerivAt_chart_of_chart hφ_ma he (hcontM.continuousAt (hI_open.mem_nhds ht))
    (φ.map_target (hcb hcb_t)) hsrc hd_φ

/-- **Morse Critical-Approach Trapping (`w2_swarm_escape_morse_crit_approach_5d`)**:
If a complete monotone flow `(Y, Φ)` agrees with `X` on an open neighborhood `W` of the Morse chart
ball `φ.symm '' closedBall 0 r_m` around `q`, and `q` is a forward cluster point of `t ↦ Φ t x₀`
with `F x₀ < F q - η` (`0 < η`, `2 * η < (r_m / 2)^2`), then `Φ` hits `q`'s exact local descending
sphere `{w2MorsePosSq k z = 0, w2MorseNegSq k z = η}` at some time `T > 0`! -/
theorem w2_swarm_escape_morse_crit_approach_5d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X Y : SmoothVectorField 5 M} {Φ : ℝ → M → M}
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (_hΦsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ))
    (hΦcurve : ∀ x, Y.IsIntegralCurve (fun t => Φ t x) Set.univ)
    (hmono : ∀ x, Monotone (fun t => F (Φ t x)))
    {W : Set M} (hW_open : IsOpen W) (hYX : ∀ x ∈ W, Y.toFun x = X.toFun x)
    {q : M} {k : ℕ} {φ : OpenPartialHomeomorph M Euc5} {r_m : ℝ}
    (hφ_ma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hq_src : q ∈ φ.source) (hq_0 : φ q = 0)
    (hrm_pos : 0 < r_m) (hcb : Metric.closedBall (0 : Euc5) r_m ⊆ φ.target)
    (hball_W : φ.symm '' Metric.closedBall (0 : Euc5) r_m ⊆ W)
    (hφ_F : ∀ z ∈ Metric.closedBall (0 : Euc5) r_m, F (φ.symm z) = F q + morseQuad k 5 z)
    (hφ_X : ∀ z ∈ Metric.closedBall (0 : Euc5) r_m, chartVec φ X.toFun z = morseGrad2 k z)
    {η : ℝ} (hη_pos : 0 < η) (hη_small : 2 * η < (r_m / 2) ^ 2)
    {x₀ : M} (hx₀_lo : F x₀ < F q - η)
    (hclust : MapClusterPt q atTop (fun t => Φ t x₀)) :
    ∃ (T : ℝ) (z_hit : Euc5),
      0 < T ∧ z_hit ∈ Metric.closedBall (0 : Euc5) (r_m / 2) ∧
      Φ T x₀ = φ.symm z_hit ∧
      w2MorsePosSq k z_hit = 0 ∧ w2MorseNegSq k z_hit = η ∧
      F (Φ T x₀) = F q - η := by
  -- Monotone `t ↦ F (Φ t x₀)` with cluster point `q` implies `∀ t, F (Φ t x₀) ≤ F q`:
  have hF_le : ∀ t : ℝ, F (Φ t x₀) ≤ F q := fun t => by
    by_contra hgt; push Not at hgt
    have hopen : IsOpen {z : M | F z < F (Φ t x₀)} := isOpen_lt hF.continuous continuous_const
    have hfreq := mapClusterPt_iff_frequently.mp hclust _ (hopen.mem_nhds hgt)
    obtain ⟨t', ht'_lt, ht'_ge⟩ := (hfreq.and_eventually (eventually_ge_atTop t)).exists
    exact not_lt.mpr (hmono x₀ ht'_ge) ht'_lt
  -- `q` is fixed by `Φ`:
  have hq_cv0 : chartVec φ Y.toFun (φ q) = 0 := by
    have hq_W : q ∈ W := hball_W ⟨0, Metric.mem_closedBall_self hrm_pos.le, by rw [← hq_0, φ.left_inv hq_src]⟩
    have hcvY : chartVec φ Y.toFun (φ q) = chartVec φ X.toFun (φ q) := by
      unfold chartVec; rw [φ.left_inv hq_src, hYX q hq_W]
    rw [hcvY, hq_0, hφ_X 0 (Metric.mem_closedBall_self hrm_pos.le)]
    ext i; simp [morseGrad2, morseGradVec]
  have hq_fix : ∀ t : ℝ, Φ t q = q := fun t => by
    let l := min 0 t - 1; let u := max 0 t + 1
    have hc₁ : Y.IsIntegralCurve (fun _ => q) (Set.Ioo l u) :=
      ⟨continuousOn_const, fun s _ e he hs =>
        Y.hasDerivAt_chart_of_chart hφ_ma he continuousAt_const hq_src hs
          (by rw [hq_cv0]; exact hasDerivAt_const s (φ q))⟩
    have hc₂ : Y.IsIntegralCurve (fun s => Φ s q) (Set.Ioo l u) :=
      ⟨(hΦcurve q).1.mono (Set.subset_univ _), fun s _ => (hΦcurve q).2 s (Set.mem_univ s)⟩
    exact Y.integralCurve_unique_of_Ioo
      ⟨by dsimp [l]; linarith [min_le_left (0 : ℝ) t], by dsimp [u]; linarith [le_max_left (0 : ℝ) t]⟩
      hc₂ hc₁ (hΦ0 q) t
      ⟨by dsimp [l]; linarith [min_le_right (0 : ℝ) t], by dsimp [u]; linarith [le_max_right (0 : ℝ) t]⟩
  -- Pick `t₁ > 0` where `Φ t₁ x₀ ∈ φ.symm '' ball 0 (√(η / 2))`:
  let r_s : ℝ := Real.sqrt (η / 2)
  have hrs_pos : 0 < r_s := Real.sqrt_pos.mpr (by positivity)
  have hrs_sq : r_s ^ 2 = η / 2 := Real.sq_sqrt (by positivity)
  have hrs_lt : r_s < r_m / 2 := by nlinarith [hrs_sq, hη_small, hrs_pos, hrm_pos]
  let V_s : Set M := φ.source ∩ φ ⁻¹' Metric.ball (0 : Euc5) r_s
  have hVs_open : IsOpen V_s := φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
  have hq_Vs : q ∈ V_s := ⟨hq_src, by change φ q ∈ Metric.ball 0 r_s; rw [hq_0]; exact Metric.mem_ball_self hrs_pos⟩
  obtain ⟨t₁, ht₁_Vs, ht₁_pos⟩ := ((mapClusterPt_iff_frequently.mp hclust _ (hVs_open.mem_nhds hq_Vs)).and_eventually
    (eventually_gt_atTop (0 : ℝ))).exists
  let z₁ : Euc5 := φ (Φ t₁ x₀)
  have hz₁_ball : z₁ ∈ Metric.ball (0 : Euc5) r_s := ht₁_Vs.2
  have hz₁_symm : φ.symm z₁ = Φ t₁ x₀ := φ.left_inv ht₁_Vs.1
  have hz₁_norm_sq : ‖z₁‖ ^ 2 < η / 2 := by
    have hlt : ‖z₁‖ < r_s := by simpa [Metric.mem_ball, dist_zero_right] using hz₁_ball
    nlinarith [norm_nonneg z₁, hrs_sq]
  -- Step 1: `w2MorsePosSq k z₁ = 0`!
  have hv₁_zero : w2MorsePosSq k z₁ = 0 := by
    by_contra hne
    have hv₁_pos : 0 < w2MorsePosSq k z₁ := lt_of_le_of_ne (w2MorsePosSq_nonneg k z₁) (Ne.symm hne)
    have hv₁_lt : w2MorsePosSq k z₁ < η / 2 := by
      linarith [w2NormSq_eq_neg_add_pos k z₁, w2MorseNegSq_nonneg k z₁]
    let τ₀ : ℝ := Real.log (η / w2MorsePosSq k z₁) / 4
    have hτ₀_pos : 0 < τ₀ := by
      have hgt1 : 1 < η / w2MorsePosSq k z₁ := (one_lt_div hv₁_pos).mpr (by linarith)
      exact div_pos (Real.log_pos hgt1) (by norm_num)
    have hexp_τ₀ : w2MorsePosSq k z₁ * Real.exp (4 * τ₀) = η := by
      have h4 : 4 * τ₀ = Real.log (η / w2MorsePosSq k z₁) := by dsimp [τ₀]; ring
      rw [h4, Real.exp_log (div_pos hη_pos hv₁_pos), mul_div_cancel₀ _ hv₁_pos.ne']
    have hstay_Ioo : ∀ τ ∈ Set.Ioo (-1 : ℝ) (τ₀ + 1 / 16 * Real.log 2),
        w2SwarmMorseFlow k τ z₁ ∈ Metric.ball (0 : Euc5) r_m → True := fun _ _ _ => trivial
    -- Choose small margin `δ > 0` around `[0, τ₀]` so `w2SwarmMorseFlow k τ z₁ ∈ ball 0 r_m`:
    have hflow_cont : Continuous (fun τ => w2SwarmMorseFlow k τ z₁) :=
      continuous_iff_continuousAt.mpr fun τ => (w2SwarmMorseFlow_hasDerivAt k τ z₁).continuousAt
    let I_ok : Set ℝ := (fun τ => w2SwarmMorseFlow k τ z₁) ⁻¹' Metric.ball (0 : Euc5) r_m
    have hIok_open : IsOpen I_ok := Metric.isOpen_ball.preimage hflow_cont
    have hIcc_ok : Set.Icc (0 : ℝ) τ₀ ⊆ I_ok := fun τ hτ => by
      rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
      have hu_le : w2MorseNegSq k (w2SwarmMorseFlow k τ z₁) ≤ w2MorseNegSq k z₁ := by
        rw [w2MorseNegSq_flow]
        exact mul_le_of_le_one_right (w2MorseNegSq_nonneg k z₁)
          (Real.exp_le_one_iff.mpr (by linarith [hτ.1]))
      have hv_le : w2MorsePosSq k (w2SwarmMorseFlow k τ z₁) ≤ η := by
        rw [w2MorsePosSq_flow, ← hexp_τ₀]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hτ.2]))
          (w2MorsePosSq_nonneg k z₁)
      have hnsq : ‖w2SwarmMorseFlow k τ z₁‖ ^ 2 < r_m ^ 2 := by
        rw [w2NormSq_eq_neg_add_pos k]
        have hu₁_lt : w2MorseNegSq k z₁ < η / 2 := by
          linarith [w2NormSq_eq_neg_add_pos k z₁, w2MorsePosSq_nonneg k z₁]
        nlinarith [hη_small, hrm_pos]
      nlinarith [norm_nonneg (w2SwarmMorseFlow k τ z₁), hrm_pos]
    have hcurv := w2_swarm_escape_morseFlow_isIntegralCurve_5d hφ_ma hcb hφ_X hIok_open fun τ hτ => hτ
    have hag := w2_flow_agrees_on_segment_5d hW_open hYX Φ hΦ0 hΦcurve hIok_open hcurv
      (by rw [Set.uIcc_of_le hτ₀_pos.le]; exact hIcc_ok)
      (fun τ hτ => by
        rw [Set.uIcc_of_le hτ₀_pos.le] at hτ
        exact hball_W ⟨w2SwarmMorseFlow k τ z₁, Metric.ball_subset_closedBall (hIcc_ok hτ), rfl⟩)
      τ₀ Set.right_mem_uIcc
    rw [w2SwarmMorseFlow_zero, hz₁_symm, hΦadd] at hag
    have hF_hi : F (Φ (τ₀ + t₁) x₀) = F q + morseQuad k 5 (w2SwarmMorseFlow k τ₀ z₁) := by
      rw [hag]
      exact hφ_F _ (Metric.ball_subset_closedBall (hIcc_ok ⟨hτ₀_pos.le, le_rfl⟩))
    have hmq_pos : 0 < morseQuad k 5 (w2SwarmMorseFlow k τ₀ z₁) := by
      rw [w2MorseQuad_eq_pos_sub_neg, w2MorsePosSq_flow, hexp_τ₀, w2MorseNegSq_flow]
      have hu_le : w2MorseNegSq k z₁ * Real.exp (-4 * τ₀) ≤ w2MorseNegSq k z₁ :=
        mul_le_of_le_one_right (w2MorseNegSq_nonneg k z₁) (Real.exp_le_one_iff.mpr (by linarith))
      have hu₁_lt : w2MorseNegSq k z₁ < η / 2 := by
        linarith [w2NormSq_eq_neg_add_pos k z₁, w2MorsePosSq_nonneg k z₁]
      linarith
    linarith [hF_le (τ₀ + t₁)]
  -- Step 2: `0 < w2MorseNegSq k z₁ < η / 2`, so flow backward along `w2SwarmMorseFlow` to `w2MorseNegSq = η`!
  have hu₁_pos : 0 < w2MorseNegSq k z₁ := by
    by_contra hle; push Not at hle
    have hu0 : w2MorseNegSq k z₁ = 0 := le_antisymm hle (w2MorseNegSq_nonneg k z₁)
    have hz₁_0 : z₁ = 0 := by
      have hsq : ‖z₁‖ ^ 2 = 0 := by rw [w2NormSq_eq_neg_add_pos k, hu0, hv₁_zero, add_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hΦ_eq_q : Φ t₁ x₀ = q := by rw [← hz₁_symm, hz₁_0, ← hq_0, φ.left_inv hq_src]
    have hx₀_eq_q : x₀ = q := by
      have h1 := hq_fix (-t₁)
      rw [← hΦ_eq_q, hΦadd, neg_add_cancel, hΦ0] at h1
      exact h1.trans hΦ_eq_q
    rw [hx₀_eq_q] at hx₀_lo; linarith
  have hu₁_lt : w2MorseNegSq k z₁ < η / 2 := by
    linarith [w2NormSq_eq_neg_add_pos k z₁, hv₁_zero]
  let s₀ : ℝ := Real.log (η / w2MorseNegSq k z₁) / 4
  have hs₀_pos : 0 < s₀ := by
    have hgt1 : 1 < η / w2MorseNegSq k z₁ := (one_lt_div hu₁_pos).mpr (by linarith)
    exact div_pos (Real.log_pos hgt1) (by norm_num)
  have hexp_s₀ : w2MorseNegSq k z₁ * Real.exp (-4 * (-s₀)) = η := by
    have h4 : -4 * (-s₀) = Real.log (η / w2MorseNegSq k z₁) := by dsimp [s₀]; ring
    rw [h4, Real.exp_log (div_pos hη_pos hu₁_pos), mul_div_cancel₀ _ hu₁_pos.ne']
  have hflow_cont : Continuous (fun τ => w2SwarmMorseFlow k τ z₁) :=
    continuous_iff_continuousAt.mpr fun τ => (w2SwarmMorseFlow_hasDerivAt k τ z₁).continuousAt
  let I_ok : Set ℝ := (fun τ => w2SwarmMorseFlow k τ z₁) ⁻¹' Metric.ball (0 : Euc5) r_m
  have hIok_open : IsOpen I_ok := Metric.isOpen_ball.preimage hflow_cont
  have hIcc_ok : Set.Icc (-s₀) (0 : ℝ) ⊆ I_ok := fun τ hτ => by
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    have hv0 : w2MorsePosSq k (w2SwarmMorseFlow k τ z₁) = 0 := by rw [w2MorsePosSq_flow, hv₁_zero, zero_mul]
    have hu_le : w2MorseNegSq k (w2SwarmMorseFlow k τ z₁) ≤ η := by
      rw [w2MorseNegSq_flow, ← hexp_s₀]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hτ.1]))
        (w2MorseNegSq_nonneg k z₁)
    have hnsq : ‖w2SwarmMorseFlow k τ z₁‖ ^ 2 < r_m ^ 2 := by
      rw [w2NormSq_eq_neg_add_pos k, hv0, add_zero]; nlinarith [hη_small, hrm_pos]
    nlinarith [norm_nonneg (w2SwarmMorseFlow k τ z₁), hrm_pos]
  have hcurv := w2_swarm_escape_morseFlow_isIntegralCurve_5d hφ_ma hcb hφ_X hIok_open fun τ hτ => hτ
  have hag := w2_flow_agrees_on_segment_5d hW_open hYX Φ hΦ0 hΦcurve hIok_open hcurv
    (by rw [Set.uIcc_of_ge (by linarith : -s₀ ≤ 0)]; exact hIcc_ok)
    (fun τ hτ => by
      rw [Set.uIcc_of_ge (by linarith : -s₀ ≤ 0)] at hτ
      exact hball_W ⟨w2SwarmMorseFlow k τ z₁, Metric.ball_subset_closedBall (hIcc_ok hτ), rfl⟩)
    (-s₀) Set.right_mem_uIcc
  rw [w2SwarmMorseFlow_zero, hz₁_symm, hΦadd] at hag
  let z_hit : Euc5 := w2SwarmMorseFlow k (-s₀) z₁
  let T : ℝ := -s₀ + t₁
  have hzhit_v : w2MorsePosSq k z_hit = 0 := by dsimp [z_hit]; rw [w2MorsePosSq_flow, hv₁_zero, zero_mul]
  have hzhit_u : w2MorseNegSq k z_hit = η := by dsimp [z_hit]; rw [w2MorseNegSq_flow, hexp_s₀]
  have hzhit_cb : z_hit ∈ Metric.closedBall (0 : Euc5) (r_m / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z_hit‖ ^ 2 ≤ (r_m / 2) ^ 2 := by
      rw [w2NormSq_eq_neg_add_pos k, hzhit_u, hzhit_v, add_zero]; linarith [hη_small, hη_pos]
    nlinarith [norm_nonneg z_hit, hrm_pos]
  have hFT : F (Φ T x₀) = F q - η := by
    change F (Φ (-s₀ + t₁) x₀) = _
    rw [hag, hφ_F z_hit (Metric.closedBall_subset_closedBall (by linarith : r_m / 2 ≤ r_m) hzhit_cb),
      w2MorseQuad_eq_pos_sub_neg, hzhit_v, hzhit_u]; ring
  have hT_pos : 0 < T := by
    by_contra hle; push Not at hle
    have h1 : F (Φ T x₀) ≤ F (Φ 0 x₀) := hmono x₀ hle
    rw [hΦ0, hFT] at h1; linarith
  exact ⟨T, z_hit, hT_pos, hzhit_cb, hag, hzhit_v, hzhit_u, hFT⟩

/-- Forward critical-free hitting lemma for a complete nonnegative-rescaling cutoff flow `(Y, Φ)`
(forward twin of `exists_backward_hit_below_one_5d`). -/
theorem w2_swarm_escape_forward_regular_hit_5d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F r_sm : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X Y : SmoothVectorField 5 M}
    (hX_nn : ∀ x, 0 ≤ X.lieDeriv F x)
    (hX_pos : ∀ x, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    {R : ℝ} (hR_nn : 0 ≤ R)
    (hX_spread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R)
    {U_big : Set M} (hY_eq : ∀ x ∈ U_big, Y.toFun x = X.toFun x)
    {η : M → ℝ} (hη_rng : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hY_smul : ∀ x, Y.toFun x = η x • X.toFun x)
    {Φ : ℝ → M → M}
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ))
    (hΦcurve : ∀ x, Y.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {a_lo b_hi : ℝ} {x₀ : M}
    (ha_x₀ : a_lo ≤ F x₀) (hx₀_b : F x₀ < b_hi)
    (hK_cpt : IsCompact {x : M | a_lo ≤ F x ∧ F x ≤ b_hi ∧ r_sm x ≤ r_sm x₀ + R})
    (hK_Ubig : {x : M | a_lo ≤ F x ∧ F x ≤ b_hi ∧ r_sm x ≤ r_sm x₀ + R} ⊆ U_big)
    (hnocrit : ∀ x, F x₀ ≤ F x → F x ≤ b_hi → r_sm x ≤ r_sm x₀ + R → ¬ IsCriticalPt 5 F x) :
    ∃ T > 0, F (Φ T x₀) = b_hi ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, F x₀ ≤ F (Φ t x₀) ∧ F (Φ t x₀) ≤ b_hi ∧
        |r_sm (Φ t x₀) - r_sm x₀| ≤ R ∧ Φ t x₀ ∈ U_big := by
  have hY_nn : ∀ x, 0 ≤ Y.lieDeriv F x := fun x => by
    unfold SmoothVectorField.lieDeriv; rw [hY_smul x, map_smul, smul_eq_mul]
    exact mul_nonneg (hη_rng x).1 (hX_nn x)
  have hmono : ∀ x, Monotone (fun t => F (Φ t x)) := fun x =>
    monotone_of_deriv_nonneg
      (fun t => ((hΦcurve x).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).differentiableAt)
      (fun t => by rw [((hΦcurve x).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).deriv]; exact hY_nn _)
  have hspread : ∀ t ≥ 0, |r_sm (Φ t x₀) - r_sm x₀| ≤ R := fun t ht => by
    have h := w2_nonnegative_smul_flow_spread_5d η (fun z => (hη_rng z).1) hY_smul r_sm R hR_nn
      hX_spread Φ hΦ0 hΦadd hΦcurve x₀ 0 t ht
    simpa [hΦ0] using h
  have hex_above : ∃ t > 0, b_hi < F (Φ t x₀) := by
    by_contra hall; push Not at hall
    have htrap : ∀ t ≥ 0, Φ t x₀ ∈ {x : M | a_lo ≤ F x ∧ F x ≤ b_hi ∧ r_sm x ≤ r_sm x₀ + R} := fun t ht => by
      have hge : F x₀ ≤ F (Φ t x₀) := by simpa [hΦ0] using hmono x₀ ht
      have hle : F (Φ t x₀) ≤ b_hi := by
        rcases eq_or_lt_of_le ht with rfl | hpos
        · simp [hΦ0]; linarith
        · exact hall t hpos
      have hrad : r_sm (Φ t x₀) ≤ r_sm x₀ + R := by linarith [(abs_le.mp (hspread t ht)).2]
      exact ⟨ha_x₀.trans hge, hle, hrad⟩
    have he : ∀ᶠ t : ℝ in atTop, Φ t x₀ ∈ {x : M | a_lo ≤ F x ∧ F x ≤ b_hi ∧ r_sm x ≤ r_sm x₀ + R} :=
      (eventually_ge_atTop 0).mono htrap
    obtain ⟨p, hpK, hp⟩ := hK_cpt.exists_mapClusterPt_of_frequently he.frequently
    have hzero := w2_flow_cluster_lieDeriv_zero_5d Y F hF hY_nn Φ hΦ0 hΦadd
      (fun s => hΦsm.continuous.comp (continuous_const.prodMk continuous_id)) hΦcurve
      x₀ b_hi (fun t ht => (htrap t ht).2.1) p hp
    have hXp : X.lieDeriv F p = 0 := by
      unfold SmoothVectorField.lieDeriv at hzero ⊢; rwa [hY_eq p (hK_Ubig hpK)] at hzero
    have hFp_ge : F x₀ ≤ F p := by
      have hcl : IsClosed {z : M | F x₀ ≤ F z} := isClosed_le continuous_const hF.continuous
      exact hcl.mem_of_mapClusterPt hp ((eventually_ge_atTop 0).mono fun t ht => by
        show F x₀ ≤ F (Φ t x₀); simpa [hΦ0] using hmono x₀ ht)
    exact hnocrit p hFp_ge hpK.2.1 hpK.2.2 ((not_iff_not.mpr (hX_pos p)).mp (by linarith) |> not_not.mp)
  obtain ⟨t₁, ht₁_pos, ht₁_gt⟩ := hex_above
  have hcont_t : Continuous (fun t => F (Φ t x₀)) :=
    hF.continuous.comp (hΦsm.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨T, hT_Icc, hT_eq⟩ := intermediate_value_Icc ht₁_pos.le hcont_t.continuousOn
    ⟨by rw [hΦ0]; exact hx₀_b.le, ht₁_gt.le⟩
  change F (Φ T x₀) = b_hi at hT_eq
  have hT_pos : 0 < T := lt_of_le_of_ne hT_Icc.1 fun h0 => by rw [← h0, hΦ0] at hT_eq; linarith
  refine ⟨T, hT_pos, hT_eq, fun t ht => ?_⟩
  have hlo : F x₀ ≤ F (Φ t x₀) := by simpa [hΦ0] using hmono x₀ ht.1
  have hhi : F (Φ t x₀) ≤ b_hi := by rw [← hT_eq]; exact hmono x₀ ht.2
  have hrad := hspread t ht.1
  exact ⟨hlo, hhi, hrad, hK_Ubig ⟨ha_x₀.trans hlo, hhi, by linarith [(abs_le.mp hrad).2]⟩⟩

/-- **Forward Flow Dichotomy in a Compact Slab (`w2_swarm_escape_forward_dichotomy_5d`)**:
Starting at `x₀` with `a_lo ≤ F x₀ < b_hi` under a complete nonnegative-rescaling cutoff flow
`(Y, Φ)` agreeing with `X` on an open neighborhood `U_big` of `{a_lo ≤ F ≤ b_hi ∧ r_sm ≤ r_sm x₀ + R}`,
EITHER:
1. `Φ` hits `b_hi` at some `T > 0` staying in `U_big` with `|r_sm - r_sm x₀| ≤ R`, OR
2. `Φ` stays in `{F x₀ ≤ F ≤ b_hi ∧ r_sm ≤ r_sm x₀ + R}` for all `t ≥ 0` and has a critical forward
   cluster point `q` with `F x₀ ≤ F q ≤ b_hi` and `r_sm q ≤ r_sm x₀ + R`! -/
theorem w2_swarm_escape_forward_dichotomy_5d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F r_sm : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X Y : SmoothVectorField 5 M}
    (hX_nn : ∀ x, 0 ≤ X.lieDeriv F x)
    (hX_pos : ∀ x, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    {R : ℝ} (hR_nn : 0 ≤ R)
    (hX_spread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R)
    {U_big : Set M} (hY_eq : ∀ x ∈ U_big, Y.toFun x = X.toFun x)
    {η : M → ℝ} (hη_rng : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hY_smul : ∀ x, Y.toFun x = η x • X.toFun x)
    {Φ : ℝ → M → M}
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ))
    (hΦcurve : ∀ x, Y.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {a_lo b_hi : ℝ} {x₀ : M}
    (ha_x₀ : a_lo ≤ F x₀) (hx₀_b : F x₀ < b_hi)
    (hK_cpt : IsCompact {x : M | a_lo ≤ F x ∧ F x ≤ b_hi ∧ r_sm x ≤ r_sm x₀ + R})
    (hK_Ubig : {x : M | a_lo ≤ F x ∧ F x ≤ b_hi ∧ r_sm x ≤ r_sm x₀ + R} ⊆ U_big) :
    (∃ T > 0, F (Φ T x₀) = b_hi ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, F x₀ ≤ F (Φ t x₀) ∧ F (Φ t x₀) ≤ b_hi ∧
        |r_sm (Φ t x₀) - r_sm x₀| ≤ R ∧ Φ t x₀ ∈ U_big) ∨
    (∃ q : M, IsCriticalPt 5 F q ∧ F x₀ ≤ F q ∧ F q ≤ b_hi ∧ r_sm q ≤ r_sm x₀ + R ∧
      MapClusterPt q atTop (fun t => Φ t x₀)) := by
  have hY_nn : ∀ x, 0 ≤ Y.lieDeriv F x := fun x => by
    unfold SmoothVectorField.lieDeriv; rw [hY_smul x, map_smul, smul_eq_mul]
    exact mul_nonneg (hη_rng x).1 (hX_nn x)
  have hmono : ∀ x, Monotone (fun t => F (Φ t x)) := fun x =>
    monotone_of_deriv_nonneg
      (fun t => ((hΦcurve x).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).differentiableAt)
      (fun t => by rw [((hΦcurve x).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).deriv]; exact hY_nn _)
  have hspread : ∀ t ≥ 0, |r_sm (Φ t x₀) - r_sm x₀| ≤ R := fun t ht => by
    have h := w2_nonnegative_smul_flow_spread_5d η (fun z => (hη_rng z).1) hY_smul r_sm R hR_nn
      hX_spread Φ hΦ0 hΦadd hΦcurve x₀ 0 t ht
    simpa [hΦ0] using h
  by_cases hex : ∃ t > 0, b_hi ≤ F (Φ t x₀)
  · left
    obtain ⟨t₁, ht₁_pos, ht₁_ge⟩ := hex
    have hcont_t : Continuous (fun t => F (Φ t x₀)) :=
      hF.continuous.comp (hΦsm.continuous.comp (continuous_id.prodMk continuous_const))
    obtain ⟨T, hT_Icc, hT_eq⟩ := intermediate_value_Icc ht₁_pos.le hcont_t.continuousOn
      ⟨by rw [hΦ0]; exact hx₀_b.le, ht₁_ge⟩
    change F (Φ T x₀) = b_hi at hT_eq
    have hT_pos : 0 < T := lt_of_le_of_ne hT_Icc.1 fun h0 => by rw [← h0, hΦ0] at hT_eq; linarith
    refine ⟨T, hT_pos, hT_eq, fun t ht => ?_⟩
    have hlo : F x₀ ≤ F (Φ t x₀) := by simpa [hΦ0] using hmono x₀ ht.1
    have hhi : F (Φ t x₀) ≤ b_hi := by rw [← hT_eq]; exact hmono x₀ ht.2
    have hrad := hspread t ht.1
    exact ⟨hlo, hhi, hrad, hK_Ubig ⟨ha_x₀.trans hlo, hhi, by linarith [(abs_le.mp hrad).2]⟩⟩
  · right
    push Not at hex
    have htrap : ∀ t ≥ 0, Φ t x₀ ∈ {x : M | a_lo ≤ F x ∧ F x ≤ b_hi ∧ r_sm x ≤ r_sm x₀ + R} := fun t ht => by
      have hge : F x₀ ≤ F (Φ t x₀) := by simpa [hΦ0] using hmono x₀ ht
      have hle : F (Φ t x₀) ≤ b_hi := by
        rcases eq_or_lt_of_le ht with rfl | hpos
        · simp [hΦ0]; exact hx₀_b.le
        · exact (hex t hpos).le
      exact ⟨ha_x₀.trans hge, hle, by linarith [(abs_le.mp (hspread t ht)).2]⟩
    have he : ∀ᶠ t : ℝ in atTop, Φ t x₀ ∈ {x : M | a_lo ≤ F x ∧ F x ≤ b_hi ∧ r_sm x ≤ r_sm x₀ + R} :=
      (eventually_ge_atTop 0).mono htrap
    obtain ⟨q, hqK, hq⟩ := hK_cpt.exists_mapClusterPt_of_frequently he.frequently
    have hzero := w2_flow_cluster_lieDeriv_zero_5d Y F hF hY_nn Φ hΦ0 hΦadd
      (fun s => hΦsm.continuous.comp (continuous_const.prodMk continuous_id)) hΦcurve
      x₀ b_hi (fun t ht => (htrap t ht).2.1) q hq
    have hXq : X.lieDeriv F q = 0 := by
      unfold SmoothVectorField.lieDeriv at hzero ⊢; rwa [hY_eq q (hK_Ubig hqK)] at hzero
    have hFq_ge : F x₀ ≤ F q := by
      have hcl : IsClosed {z : M | F x₀ ≤ F z} := isClosed_le continuous_const hF.continuous
      exact hcl.mem_of_mapClusterPt hq ((eventually_ge_atTop 0).mono fun t ht => by
        show F x₀ ≤ F (Φ t x₀); simpa [hΦ0] using hmono x₀ ht)
    exact ⟨q, (not_iff_not.mpr (hX_pos q)).mp (by linarith) |> not_not.mp, hFq_ge, hqK.2.1, hqK.2.2, hq⟩

/-- **Regularity along a non-stationary trajectory segment**: if `Φ T x₀` is regular (or `x₀` is
regular) and `Φ t x₀ ∈ U_big` on `[0, T]`, then EVERY point `Φ t x₀` (`t ∈ [0, T]`) is regular! -/
lemma w2_swarm_escape_regular_along_segment_5d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (_hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X Y : SmoothVectorField 5 M} {Φ : ℝ → M → M}
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦcurve : ∀ x, Y.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {U_big : Set M} (hY_eq : ∀ x ∈ U_big, Y.toFun x = X.toFun x)
    (hgerms : ∀ q ∈ U_big, IsCriticalPt 5 F q → ∃ k : ℕ, W2SwarmEscapeGerm5D F X q k)
    {x₀ : M} {T : ℝ} (_hT : 0 ≤ T) (hF_ne : F (Φ T x₀) ≠ F x₀)
    (hstay : ∀ t ∈ Set.Icc (0 : ℝ) T, Φ t x₀ ∈ U_big) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ¬ IsCriticalPt 5 F (Φ t x₀) := by
  intro t ht hcrit
  obtain ⟨k, φ, r_m, hφ_ma, hq_src, hq_0, hrm_pos, hcb, _, hφ_X⟩ := hgerms _ (hstay t ht) hcrit
  have hcv0 : chartVec φ Y.toFun (φ (Φ t x₀)) = 0 := by
    have hcvY : chartVec φ Y.toFun (φ (Φ t x₀)) = chartVec φ X.toFun (φ (Φ t x₀)) := by
      unfold chartVec; rw [φ.left_inv hq_src, hY_eq _ (hstay t ht)]
    rw [hcvY, hq_0, hφ_X 0 (Metric.mem_closedBall_self hrm_pos.le)]
    ext i; simp [morseGrad2, morseGradVec]
  have hfix : ∀ s : ℝ, Φ s (Φ t x₀) = Φ t x₀ := fun s => by
    let l := min 0 s - 1; let u := max 0 s + 1
    have hc₁ : Y.IsIntegralCurve (fun _ => Φ t x₀) (Set.Ioo l u) :=
      ⟨continuousOn_const, fun τ _ e he hs =>
        Y.hasDerivAt_chart_of_chart hφ_ma he continuousAt_const hq_src hs
          (by rw [hcv0]; exact hasDerivAt_const τ (φ (Φ t x₀)))⟩
    have hc₂ : Y.IsIntegralCurve (fun τ => Φ τ (Φ t x₀)) (Set.Ioo l u) :=
      ⟨(hΦcurve _).1.mono (Set.subset_univ _), fun τ _ => (hΦcurve _).2 τ (Set.mem_univ τ)⟩
    exact Y.integralCurve_unique_of_Ioo
      ⟨by dsimp [l]; linarith [min_le_left (0 : ℝ) s], by dsimp [u]; linarith [le_max_left (0 : ℝ) s]⟩
      hc₂ hc₁ (hΦ0 _) s
      ⟨by dsimp [l]; linarith [min_le_right (0 : ℝ) s], by dsimp [u]; linarith [le_max_right (0 : ℝ) s]⟩
  have h1 : Φ T x₀ = Φ t x₀ := by have := hfix (T - t); rwa [hΦadd, sub_add_cancel] at this
  have h2 : x₀ = Φ t x₀ := by have := hfix (-t); rwa [hΦadd, neg_add_cancel, hΦ0] at this
  exact hF_ne (by rw [h1, ← h2])

end MorseFlowAndEscape

/-! ## Section 5 — Smooth Hemisphere Pushforward of Local Ascending/Descending Spheres -/

section SmoothSpherePushforward

/-- Embed `Euc 2` into the ascending coordinates `(0, 0, 0, w₀, w₁)` of `Euc 5` (for index 3). -/
def w2EmbedAsc3 (w : Euc 2) : Euc5 := mkEuc5 0 0 0 (w 0) (w 1)

/-- Embed `Euc 3` into the descending coordinates `(w₀, w₁, w₂, 0, 0)` of `Euc 5` (for index 3). -/
def w2EmbedDesc3 (w : Euc 3) : Euc5 := mkEuc5 (w 0) (w 1) (w 2) 0 0

/-- Embed `Euc 2` into the descending coordinates `(w₀, w₁, 0, 0, 0)` of `Euc 5` (for index 2). -/
def w2EmbedDesc2 (w : Euc 2) : Euc5 := mkEuc5 (w 0) (w 1) 0 0 0

/-- Embed `Euc 3` into the ascending coordinates `(0, 0, w₀, w₁, w₂)` of `Euc 5` (for index 2). -/
def w2EmbedAsc2 (w : Euc 3) : Euc5 := mkEuc5 0 0 (w 0) (w 1) (w 2)

lemma contDiff_w2EmbedAsc3 : ContDiff ℝ ∞ w2EmbedAsc3 := by
  let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  refine toEuc.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

lemma contDiff_w2EmbedDesc3 : ContDiff ℝ ∞ w2EmbedDesc3 := by
  let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  refine toEuc.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  · exact contDiff_const
  · exact contDiff_const

lemma contDiff_w2EmbedDesc2 : ContDiff ℝ ∞ w2EmbedDesc2 := by
  let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  refine toEuc.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

lemma contDiff_w2EmbedAsc2 : ContDiff ℝ ∞ w2EmbedAsc2 := by
  let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  refine toEuc.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff

lemma norm_w2EmbedAsc3 (w : Euc 2) : ‖w2EmbedAsc3 w‖ = ‖w‖ := by
  have hsq : ‖w2EmbedAsc3 w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [norm_sq_euc5, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [w2EmbedAsc3, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (w2EmbedAsc3 w), norm_nonneg w]

lemma norm_w2EmbedDesc3 (w : Euc 3) : ‖w2EmbedDesc3 w‖ = ‖w‖ := by
  have hsq : ‖w2EmbedDesc3 w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [norm_sq_euc5, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [w2EmbedDesc3, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (w2EmbedDesc3 w), norm_nonneg w]

lemma norm_w2EmbedDesc2 (w : Euc 2) : ‖w2EmbedDesc2 w‖ = ‖w‖ := by
  have hsq : ‖w2EmbedDesc2 w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [norm_sq_euc5, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [w2EmbedDesc2, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (w2EmbedDesc2 w), norm_nonneg w]

lemma norm_w2EmbedAsc2 (w : Euc 3) : ‖w2EmbedAsc2 w‖ = ‖w‖ := by
  have hsq : ‖w2EmbedAsc2 w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [norm_sq_euc5, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [w2EmbedAsc2, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (w2EmbedAsc2 w), norm_nonneg w]

/-- **Smooth Hemisphere Pushforward of a Radially Finite Family of Cleanly Escaping Spheres**:
Given any family `S_loc : I → Euc d → M` (`1 ≤ d`) of smooth maps on `Metric.sphere 0 (r i)` whose
images flow forward cleanly along `X` to level `c_tgt` inside a compact radial slab, constructs a
radially finite smooth family `α : (I × (Fin d × Bool)) → Euc (d - 1) → M` on open balls `UA`
containing compact balls `KA`, mapping into `F⁻¹(c_tgt)`, whose images cover the exact forward
pushforward of every `S_loc i '' Metric.sphere 0 (r i)` to level `c_tgt`! -/
theorem w2_swarm_escape_smooth_sphere_pushforward_5d
    {M I : Type*} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F r_sm : M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {X : SmoothVectorField 5 M}
    (hX_nn : ∀ x, 0 ≤ X.lieDeriv F x)
    {R : ℝ} (_hR_nn : 0 ≤ R)
    (hX_spread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R)
    {a_lo c_tgt b_hi : ℝ} (_ha_c : a_lo ≤ c_tgt) (_hc_b : c_tgt ≤ b_hi)
    (hK_cpt : ∀ s : ℝ, IsCompact {x : M | a_lo ≤ F x ∧ F x ≤ b_hi ∧ r_sm x ≤ s})
    {d : ℕ} (hd : 1 ≤ d)
    {r_rad : I → ℝ} (hr_pos : ∀ i, 0 < r_rad i)
    {S_loc : I → Euc d → M}
    (hS_sm : ∀ i, ∃ U_s : Set (Euc d), IsOpen U_s ∧ Metric.sphere (0 : Euc d) (r_rad i) ⊆ U_s ∧
      ContMDiffOn (𝓘(ℝ, Euc d)) (𝓘(ℝ, Euc5)) ∞ (S_loc i) U_s)
    (hS_fin : ∀ s : ℝ, {i : I | ∃ w ∈ Metric.sphere (0 : Euc d) (r_rad i), r_sm (S_loc i w) ≤ s}.Finite)
    -- Every point `S_loc i w` (`w ∈ sphere 0 (r_rad i)`) has an `X`-integral transit to `c_tgt`:
    (hS_esc : ∀ i, ∀ w ∈ Metric.sphere (0 : Euc d) (r_rad i),
      ∃ (T : ℝ) (γ : ℝ → M) (I_dom : Set ℝ),
        0 ≤ T ∧ IsOpen I_dom ∧ Set.Icc (0 : ℝ) T ⊆ I_dom ∧
        X.IsIntegralCurve γ I_dom ∧ γ 0 = S_loc i w ∧ F (γ T) = c_tgt ∧
        0 < X.lieDeriv F (γ T) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T, a_lo ≤ F (γ t) ∧ F (γ t) ≤ b_hi) :
    ∃ (α : I × (Fin d × Bool) → Euc (d - 1) → M)
      (KA UA : I × (Fin d × Bool) → Set (Euc (d - 1))),
      (∀ p, IsCompact (KA p)) ∧ (∀ p, IsOpen (UA p)) ∧ (∀ p, KA p ⊆ UA p) ∧
      (∀ p, ContMDiffOn (𝓘(ℝ, Euc (d - 1))) (𝓘(ℝ, Euc5)) ∞ (α p) (UA p)) ∧
      (∀ p, ∀ u ∈ UA p, F (α p u) = c_tgt) ∧
      (∀ s : ℝ, {p : I × (Fin d × Bool) | ∃ u ∈ KA p, r_sm (α p u) ≤ s}.Finite) ∧
      (∀ i, ∀ w ∈ Metric.sphere (0 : Euc d) (r_rad i),
        ∀ (T : ℝ) (γ : ℝ → M) (I_dom : Set ℝ),
          0 ≤ T → IsOpen I_dom → Set.Icc (0 : ℝ) T ⊆ I_dom →
          X.IsIntegralCurve γ I_dom → γ 0 = S_loc i w → F (γ T) = c_tgt →
          0 < X.lieDeriv F (γ T) →
          (∀ t ∈ Set.Icc (0 : ℝ) T, a_lo ≤ F (γ t) ∧ F (γ t) ≤ b_hi) →
          ∃ (a : Fin d × Bool) (u : Euc (d - 1)), u ∈ KA (i, a) ∧ α (i, a) u = γ T) := by
  classical
  -- For each `i : I`, build a single cutoff flow `(Y_i, Φ_i)` on a compact slab containing `S_loc i '' sphere`
  -- plus spread `R + 1`:
  have hpiece : ∀ i : I,
      ∃ (R_core R_open : ℝ) (hemi : Fin d × Bool → Euc (d - 1) → Euc d)
        (α_i : Fin d × Bool → Euc (d - 1) → M) (UA_i : Fin d × Bool → Set (Euc (d - 1))),
        0 < R_core ∧ R_core < R_open ∧
        (∀ a, IsOpen (UA_i a)) ∧
        (∀ a, Metric.closedBall (0 : Euc (d - 1)) R_core ⊆ UA_i a) ∧
        (∀ a, ContMDiffOn (𝓘(ℝ, Euc (d - 1))) (𝓘(ℝ, Euc5)) ∞ (α_i a) (UA_i a)) ∧
        (∀ a, ∀ u ∈ UA_i a, F (α_i a u) = c_tgt) ∧
        (∀ a, ∀ u ∈ Metric.closedBall (0 : Euc (d - 1)) R_core,
          ∃ w ∈ Metric.sphere (0 : Euc d) (r_rad i), |r_sm (α_i a u) - r_sm (S_loc i w)| ≤ R) ∧
        (∀ w ∈ Metric.sphere (0 : Euc d) (r_rad i),
          ∀ (T : ℝ) (γ : ℝ → M) (I_dom : Set ℝ),
            0 ≤ T → IsOpen I_dom → Set.Icc (0 : ℝ) T ⊆ I_dom →
            X.IsIntegralCurve γ I_dom → γ 0 = S_loc i w → F (γ T) = c_tgt →
            0 < X.lieDeriv F (γ T) →
            (∀ t ∈ Set.Icc (0 : ℝ) T, a_lo ≤ F (γ t) ∧ F (γ t) ≤ b_hi) →
            ∃ (a : Fin d × Bool) (u : Euc (d - 1)),
              u ∈ Metric.closedBall (0 : Euc (d - 1)) R_core ∧ α_i a u = γ T) := by
    intro i
    obtain ⟨R_core, R_open, hemi, hRc_pos, hRc_lt, hhemi_cd, hhemi_sph, hhemi_cov⟩ :=
      exists_smooth_sphere_hemisphere_cover hd (hr_pos i)
    obtain ⟨U_s, hUs_open, hsph_Us, hS_sm_i⟩ := hS_sm i
    have hS_cont : ContinuousOn (S_loc i) (Metric.sphere (0 : Euc d) (r_rad i)) :=
      hS_sm_i.continuousOn.mono hsph_Us
    have hsph_cpt : IsCompact (Metric.sphere (0 : Euc d) (r_rad i)) := isCompact_sphere 0 (r_rad i)
    have hsph_ne : (Metric.sphere (0 : Euc d) (r_rad i)).Nonempty := by
      let e0 : Euc d := WithLp.toLp 2 fun j : Fin d => if j.1 = 0 then r_rad i else 0
      refine ⟨e0, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖e0‖ ^ 2 = (r_rad i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        let j0 : Fin d := ⟨0, by omega⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
        have hrest : ∑ j ∈ Finset.univ.erase j0, ‖e0 j‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have hne : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            simp [e0, hne]
        rw [hrest, add_zero]
        simp [e0, j0, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg e0, hr_pos i]
    obtain ⟨w_max, _, hw_max⟩ := hsph_cpt.exists_isMaxOn hsph_ne (hr_cont.comp_continuousOn hS_cont)
    let M_rad : ℝ := r_sm (S_loc i w_max) + R + 1
    let K_i : Set M := {x : M | a_lo ≤ F x ∧ F x ≤ b_hi ∧ r_sm x ≤ M_rad}
    have hKi_cpt : IsCompact K_i := hK_cpt M_rad
    obtain ⟨Y_i, W_i, _, Φ_i, hWi_open, hKi_Wi, _, _, _, hYi_eq, _, ⟨η_i, _, hηi_Icc, hYi_smul⟩,
      hΦi_0, hΦi_add, hΦi_sm, hΦi_curv⟩ :=
      exists_w2_compact_cutoff_flow_5d X hKi_cpt isOpen_univ (Set.subset_univ K_i)
    have hYi_nn : ∀ z, 0 ≤ Y_i.lieDeriv F z := fun z => by
      unfold SmoothVectorField.lieDeriv; rw [hYi_smul z, map_smul, smul_eq_mul]
      exact mul_nonneg (hηi_Icc z).1 (hX_nn z)
    have hmono_i : ∀ z, Monotone (fun t => F (Φ_i t z)) := fun z =>
      monotone_of_deriv_nonneg
        (fun t => ((hΦi_curv z).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).differentiableAt)
        (fun t => by rw [((hΦi_curv z).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).deriv]; exact hYi_nn _)
    obtain ⟨hGi_open, τ_i, hτi_sm, hτi_hit, hτi_uniq, _⟩ :=
      w2_swarm_regular_hit_time_smooth_5d Y_i Φ_i hΦi_0 hΦi_add hΦi_sm hΦi_curv F hF hmono_i c_tgt
    let G_i : Set M := {x : M | ∃ t : ℝ, F (Φ_i t x) = c_tgt ∧ 0 < Y_i.lieDeriv F (Φ_i t x)}
    -- Any `X`-integral curve from `S_loc i w` hitting `c_tgt` agrees with `Φ_i` and certifies `S_loc i w ∈ G_i`:
    have hag_i : ∀ w ∈ Metric.sphere (0 : Euc d) (r_rad i),
        ∀ (T : ℝ) (γ : ℝ → M) (I_dom : Set ℝ),
          0 ≤ T → IsOpen I_dom → Set.Icc (0 : ℝ) T ⊆ I_dom →
          X.IsIntegralCurve γ I_dom → γ 0 = S_loc i w → F (γ T) = c_tgt →
          0 < X.lieDeriv F (γ T) →
          (∀ t ∈ Set.Icc (0 : ℝ) T, a_lo ≤ F (γ t) ∧ F (γ t) ≤ b_hi) →
          S_loc i w ∈ G_i ∧ Φ_i (τ_i (S_loc i w)) (S_loc i w) = γ T ∧
          |r_sm (γ T) - r_sm (S_loc i w)| ≤ R := by
      intro w hw T γ I_dom hT hI hsub hγ hγ0 hγT hposT hband
      have hcol : ∀ t ∈ Set.Icc (0 : ℝ) T, IsPosCollinearCurve X γ 0 t := fun t ht =>
        isPosCollinearCurve_of_isIntegralCurve
          (hγ.1.mono (fun s hs => hsub ⟨hs.1, hs.2.trans ht.2⟩))
          ⟨hγ.1.mono (fun s hs => hsub ⟨hs.1.le, hs.2.le.trans ht.2⟩),
           fun s hs => hγ.2 s (hsub ⟨hs.1.le, hs.2.le.trans ht.2⟩)⟩
      have hγ_Wi : ∀ t ∈ Set.Icc (0 : ℝ) T, γ t ∈ W_i := fun t ht => by
        have hsp := hX_spread 0 t ht.1 γ (hcol t ht)
        rw [hγ0] at hsp
        have hrm : r_sm (γ t) ≤ M_rad := by
          have hwle : r_sm (S_loc i w) ≤ r_sm (S_loc i w_max) := hw_max hw
          linarith [(abs_le.mp hsp).2]
        exact hKi_Wi ⟨(hband t ht).1, (hband t ht).2, hrm⟩
      have hΦ_eq := w2_flow_agrees_on_segment_5d hWi_open hYi_eq Φ_i hΦi_0 hΦi_curv hI hγ
        (by rw [Set.uIcc_of_le hT]; exact hsub)
        (by rw [Set.uIcc_of_le hT]; exact hγ_Wi)
      have hΦT : Φ_i T (S_loc i w) = γ T := by
        have h1 := hΦ_eq T Set.right_mem_uIcc; rwa [hγ0] at h1
      have hmemG : S_loc i w ∈ G_i := by
        refine ⟨T, by rw [hΦT]; exact hγT, ?_⟩
        rw [hΦT]; unfold SmoothVectorField.lieDeriv
        rw [hYi_eq (γ T) (hγ_Wi T ⟨hT, le_rfl⟩)]
        exact hposT
      have hτ_eq : τ_i (S_loc i w) = T := (hτi_uniq _ hmemG T (by rw [hΦT]; exact hγT)).symm
      have hspT := hX_spread 0 T hT γ (hcol T ⟨hT, le_rfl⟩)
      rw [hγ0] at hspT
      exact ⟨hmemG, by rw [hτ_eq, hΦT], hspT⟩
    have hS_G : ∀ w ∈ Metric.sphere (0 : Euc d) (r_rad i), S_loc i w ∈ G_i := fun w hw => by
      obtain ⟨T, γ, I_dom, hT, hI, hsub, hγ, h0, hFT, hpos, hband⟩ := hS_esc i w hw
      exact (hag_i w hw T γ I_dom hT hI hsub hγ h0 hFT hpos hband).1
    let push : M → M := fun z => Φ_i (τ_i z) z
    have hpush_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ push G_i :=
      hΦi_sm.comp_contMDiffOn (hτi_sm.prodMk contMDiffOn_id)
    -- Open neighborhood `S_open ⊆ U_s` of `sphere 0 (r_rad i)` landing in `G_i`:
    let S_open : Set (Euc d) := U_s ∩ S_loc i ⁻¹' G_i
    have hSo_open : IsOpen S_open := hS_sm_i.continuousOn.isOpen_inter_preimage hUs_open hGi_open
    have hsph_So : Metric.sphere (0 : Euc d) (r_rad i) ⊆ S_open := fun w hw => ⟨hsph_Us hw, hS_G w hw⟩
    let UA_i : Fin d × Bool → Set (Euc (d - 1)) := fun a =>
      Metric.ball (0 : Euc (d - 1)) R_open ∩ (hemi a) ⁻¹' S_open
    have hUA_open : ∀ a, IsOpen (UA_i a) := fun a =>
      (hhemi_cd a).continuousOn.isOpen_inter_preimage Metric.isOpen_ball hSo_open
    have hKA_sub : ∀ a, Metric.closedBall (0 : Euc (d - 1)) R_core ⊆ UA_i a := fun a u hu => by
      have hu_b : u ∈ Metric.ball (0 : Euc (d - 1)) R_open := Metric.closedBall_subset_ball hRc_lt hu
      exact ⟨hu_b, hsph_So (hhemi_sph a u hu_b)⟩
    let α_i : Fin d × Bool → Euc (d - 1) → M := fun a u => push (S_loc i (hemi a u))
    refine ⟨R_core, R_open, hemi, α_i, UA_i, hRc_pos, hRc_lt, hUA_open, hKA_sub, ?_, ?_, ?_, ?_⟩
    · intro a u hu
      have h1 : ContMDiffAt (𝓘(ℝ, Euc (d - 1))) (𝓘(ℝ, Euc d)) ∞ (hemi a) u :=
        ((hhemi_cd a).contDiffAt (Metric.isOpen_ball.mem_nhds hu.1)).contMDiffAt
      have h2 : ContMDiffAt (𝓘(ℝ, Euc d)) (𝓘(ℝ, Euc5)) ∞ (S_loc i) (hemi a u) :=
        hS_sm_i.contMDiffAt (hUs_open.mem_nhds hu.2.1)
      have h3 : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ push (S_loc i (hemi a u)) :=
        hpush_sm.contMDiffAt (hGi_open.mem_nhds hu.2.2)
      exact ((h3.comp (hemi a u) h2).comp u h1).contMDiffWithinAt
    · intro a u hu
      exact (hτi_hit _ hu.2.2).1
    · intro a u hu
      have hw : hemi a u ∈ Metric.sphere (0 : Euc d) (r_rad i) :=
        hhemi_sph a u (Metric.closedBall_subset_ball hRc_lt hu)
      obtain ⟨T, γ, I_dom, hT, hI, hsub, hγ, h0, hFT, hpos, hband⟩ := hS_esc i (hemi a u) hw
      have h1 := hag_i (hemi a u) hw T γ I_dom hT hI hsub hγ h0 hFT hpos hband
      refine ⟨hemi a u, hw, ?_⟩
      change |r_sm (push (S_loc i (hemi a u))) - r_sm (S_loc i (hemi a u))| ≤ R
      dsimp only [push]; rw [h1.2.1]; exact h1.2.2
    · intro w hw T γ I_dom hT hI hsub hγ h0 hFT hpos hband
      obtain ⟨a, u, hu, hwu⟩ := Set.mem_iUnion.mp (hhemi_cov hw)
      have h1 := hag_i w hw T γ I_dom hT hI hsub hγ h0 hFT hpos hband
      refine ⟨a, u, hu, ?_⟩
      change push (S_loc i (hemi a u)) = γ T
      rw [hwu]; exact h1.2.1
  choose R_core R_open hemi α_i UA_i hRc_pos hRc_lt hUA_open hKA_sub hα_sm hα_lvl hα_rad hα_cov
    using hpiece
  refine ⟨fun p => α_i p.1 p.2, fun p => Metric.closedBall (0 : Euc (d - 1)) (R_core p.1),
    fun p => UA_i p.1 p.2,
    fun p => isCompact_closedBall _ _, fun p => hUA_open p.1 p.2, fun p => hKA_sub p.1 p.2,
    fun p => hα_sm p.1 p.2, fun p => hα_lvl p.1 p.2, ?_, ?_⟩
  · intro s
    have hsub : {p : I × (Fin d × Bool) | ∃ u ∈ Metric.closedBall (0 : Euc (d - 1)) (R_core p.1),
        r_sm (α_i p.1 p.2 u) ≤ s} ⊆
        {i : I | ∃ w ∈ Metric.sphere (0 : Euc d) (r_rad i), r_sm (S_loc i w) ≤ s + R} ×ˢ
        (Set.univ : Set (Fin d × Bool)) := by
      rintro ⟨i, a⟩ ⟨u, hu, hru⟩
      obtain ⟨w, hw, hrad⟩ := hα_rad i a u hu
      exact ⟨⟨w, hw, by linarith [(abs_le.mp hrad).1]⟩, Set.mem_univ _⟩
    exact ((hS_fin (s + R)).prod Set.finite_univ).subset hsub
  · intro i w hw T γ I_dom hT hI hsub hγ h0 hFT hpos hband
    exact hα_cov i w hw T γ I_dom hT hI hsub hγ h0 hFT hpos hband

end SmoothSpherePushforward

#print axioms w2_swarm_escape_morse_charts_of_germs_5d
#print axioms w2_swarm_escape_sep_flow_transit_5d
#print axioms w2_swarm_escape_moat_shell_spread_5d
#print axioms w2_swarm_escape_morse_crit_approach_5d
#print axioms w2_swarm_escape_forward_regular_hit_5d
#print axioms w2_swarm_escape_forward_dichotomy_5d
#print axioms w2_swarm_escape_smooth_sphere_pushforward_5d

end Poincare4DModern.Outer
