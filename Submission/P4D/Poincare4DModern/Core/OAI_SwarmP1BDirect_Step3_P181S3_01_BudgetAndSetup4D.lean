import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_02_Prop181Interface4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Cap7GenPos4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_DualPre_01_NormalCompress4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_01_ChainAndGenPos4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_03B_PushOffAndDownToStage34D
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 (Prop. 18.1 Step 3) — Module 01:
# Half-2 Arithmetic Sanity Check, Positive-Side Open Rooms & Negative-Side Global General Position
(`OAI_SwarmP1BDirect_Step3_P181S3_01_BudgetAndSetup4D`)

Establishes the complete mixed-chain budget and global topological setup for BKKPR Prop. 18.1
Step 3 (`P1BStep3Prop181_Step3_Half2DualFMinusAndSeparate`):
1. **Section 1 — Half-2 Mixed-Chain Hop Budget & Arithmetic Sanity Check**:
   - `p1bStep3_p181s3_mixedRoom T6 k a b`: open mixed-chain ball around `anchor k` (`1 ≤ a ∨ 1 ≤ b`).
   - `p1bStep3_p181s3_half2_jump_36_120`: exact non-blowup hop jump
     `(12, 40) + (12, 40) + (12, 40) = (36, 120) ≤ (48, 499)`.
   - `p1bStep3_p181s3_half2_budget_sanity`: verifies `(3, 10) ≤ (36, 120) ≤ (48, 499)`,
     `2 * 36 ≤ 98`, `2 * 120 ≤ 1000`, and `HasControlDiameter r (p1bEpsInt ε)` for arbitrary
     non-constant `ε : ControlRadius`.
2. **Section 2 — Smooth Normal Clamp (`p1bStep3_p181s3_clamp2D`) & Open-Base Base-Disjoint Compression**:
   - `p1bStep3_p181s3_clamp2D`: odd `C^∞` diffeomorphism of `Euc2` equal to `id` on `‖v‖ ≤ 1/4`
     with `‖clamp2D v‖ < 1` everywhere (reused here AND in Module 02 collar restoration!).
   - `p1bStep3_p181s3_outletDisk_compressNormal_radius`: compresses normal fibers into `‖v‖ < δ`,
     preserving `core`, `discCoreMap4D`, `collar`, `balanced`, `transverse`, `no_triple`, `dp_open`.
   - `p1bStep3_p181s3_outletDisk_compressNormal_open_disj_base`: compresses any `SwarmLevel4OutletDisk`
     with `open_own` so its entire open-base framing `framing '' {p | p.1 ∈ OpenD2}` avoids `T6.baseCarrier`.
3. **Section 3 — Globally Pairwise-Disjoint Compact-Closure Open Rooms `V_pos_full`**:
   - Constructs open `V_pos_full a` containing `(P2.G7_pos₂ a.1 a.2).grope.carrier` whose closures
     are compact, globally pairwise disjoint, locally finite, contained in `mixedRoom P2.T6₂ a.1 3 10`,
     and disjoint from `OG.obstacleWExt`, foreign `(P2.T6₂ l).baseCarrier`, and all `P2.G7_neg` cores.
4. **Section 4 — Global Mutual General Position of `P2.G7_neg` (`G7_neg_gp`)**:
   - Compresses and perturbs `P2.G7_neg` via the `Cap7GenPos4D` `Nat.rec` collar-shear loop to
     achieve full global mutual transversality, finite double points, and zero triple points across
     all `(-)`-side caps with zero extra hop loss (`(12, 40)`).
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Half-2 Mixed-Chain Hop Budget & Arithmetic Sanity Check -/

section Half2MixedChainBudget

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Mixed-chain open ball of radius `(a, b)` around `(T6 k).collar.collarMap anchorCollarPt`. -/
def p1bStep3_p181s3_mixedRoom (T6 : ∀ k, P1BDirectRerootedSixLevel D H5.U k)
    (k : OG.κ) (a b : ℕ) : Set M :=
  {x : M | P1BStep3MixedChain r ε a b x ((T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt)}

lemma p1bStep3_p181s3_mixedRoom_isOpen (T6 : ∀ k, P1BDirectRerootedSixLevel D H5.U k)
    (k : OG.κ) {a b : ℕ} (hab : 1 ≤ a ∨ 1 ≤ b) :
    IsOpen (p1bStep3_p181s3_mixedRoom T6 k a b) :=
  p1bStep3_mixedChain_isOpen_left P.continuous_r hab _

lemma p1bStep3_p181s3_mixedRoom_mono (T6 : ∀ k, P1BDirectRerootedSixLevel D H5.U k)
    (k : OG.κ) {a₁ b₁ a₂ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    p1bStep3_p181s3_mixedRoom T6 k a₁ b₁ ⊆ p1bStep3_p181s3_mixedRoom T6 k a₂ b₂ :=
  fun _ hx => p1bStep3_mixedChain_mono ha hb hx

lemma p1bStep3_p181s3_H5U_sub_mixedRoom (T6 : ∀ k, P1BDirectRerootedSixLevel D H5.U k)
    (k : OG.κ) {a b : ℕ} (hb : 1 ≤ b) :
    H5.U k ⊆ p1bStep3_p181s3_mixedRoom T6 k a b := fun _ hx =>
  p1bStep3_mixedChain_mono (Nat.zero_le a) hb (p1bStep3_mixedChain_of_mem_H5U (T6 k) hx)

lemma p1bStep3_p181s3_baseCarrier_sub_mixedRoom (T6 : ∀ k, P1BDirectRerootedSixLevel D H5.U k)
    (k : OG.κ) {a b : ℕ} (hb : 1 ≤ b) :
    (T6 k).baseCarrier ⊆ p1bStep3_p181s3_mixedRoom T6 k a b := fun _ hx =>
  p1bStep3_mixedChain_mono (Nat.zero_le a) hb (p1bStep3_mixedChain_of_mem_baseCarrier (T6 k) hx)

/-- General non-blowup mixed-chain hop jump: if `C₀` (within `(a₁, b₁)` of `k`) intersects `G`
(within `(a₂, b₂)` of `l`), and `C_new ⊆ C_prev ∪ mixedRoom l a₂ b₂` with `C_prev` within
`(a₁ + 2 * a₂, b₁ + 2 * b₂)` of `k`, then `C_new` stays within `(a₁ + 2 * a₂, b₁ + 2 * b₂)` of `k`. -/
lemma p1bStep3_p181s3_mixedJump_update (T6 : ∀ k, P1BDirectRerootedSixLevel D H5.U k)
    {k l : OG.κ} {a₁ b₁ a₂ b₂ : ℕ} {C₀ G C_prev C_new : Set M}
    (hC₀ : C₀ ⊆ p1bStep3_p181s3_mixedRoom T6 k a₁ b₁)
    (hG : G ⊆ p1bStep3_p181s3_mixedRoom T6 l a₂ b₂)
    (hPrev : C_prev ⊆ p1bStep3_p181s3_mixedRoom T6 k (a₁ + 2 * a₂) (b₁ + 2 * b₂))
    (hHit : (C₀ ∩ G).Nonempty)
    (hNew : C_new ⊆ C_prev ∪ p1bStep3_p181s3_mixedRoom T6 l a₂ b₂) :
    C_new ⊆ p1bStep3_p181s3_mixedRoom T6 k (a₁ + 2 * a₂) (b₁ + 2 * b₂) := by
  intro y hy
  rcases hNew hy with hyP | hyR
  · exact hPrev hyP
  · obtain ⟨x, hxC, hxG⟩ := hHit
    have hjump := p1bStep3_mixedChain_jump (hC₀ hxC) (hG hxG) hyR
    have ha : a₂ + a₂ + a₁ = a₁ + 2 * a₂ := by omega
    have hb : b₂ + b₂ + b₁ = b₁ + 2 * b₂ := by omega
    rwa [ha, hb] at hjump

/-- Exact Half-2 hop-jump specialization: `(12, 40) + (12, 40) + (12, 40) = (36, 120) ≤ (48, 499)`. -/
lemma p1bStep3_p181s3_half2_jump_36_120 (T6 : ∀ k, P1BDirectRerootedSixLevel D H5.U k)
    {k l : OG.κ} {C₀ G C_prev C_new : Set M}
    (hC₀ : C₀ ⊆ p1bStep3_p181s3_mixedRoom T6 k 12 40)
    (hG : G ⊆ p1bStep3_p181s3_mixedRoom T6 l 12 40)
    (hPrev : C_prev ⊆ p1bStep3_p181s3_mixedRoom T6 k 36 120)
    (hHit : (C₀ ∩ G).Nonempty)
    (hNew : C_new ⊆ C_prev ∪ p1bStep3_p181s3_mixedRoom T6 l 12 40) :
    C_new ⊆ p1bStep3_p181s3_mixedRoom T6 k 36 120 :=
  p1bStep3_p181s3_mixedJump_update T6 hC₀ hG hPrev hHit hNew

/-- **Msg 18 §2.2 Arithmetic Sanity Check for BKKPR Prop. 18.1 Step 3 (Half 2)**:
Certifies every mixed-chain budget bound for arbitrary (possibly non-constant) `ε : ControlRadius`. -/
theorem p1bStep3_p181s3_half2_budget_sanity (T6 : ∀ k, P1BDirectRerootedSixLevel D H5.U k)
    (k : OG.κ) :
    (3 ≤ 12 ∧ 10 ≤ 40 ∧ 12 + 2 * 12 = 36 ∧ 40 + 2 * 40 = 120 ∧
      36 ≤ 48 ∧ 120 ≤ 499 ∧ 2 * 36 ≤ 98 ∧ 2 * 120 ≤ 1000) ∧
    HasControlDiameter r (p1bEpsInt ε) (p1bStep3_p181s3_mixedRoom T6 k 36 120) ∧
    p1bStep3_p181s3_mixedRoom T6 k 3 10 ⊆ p1bStep3_p181s3_mixedRoom T6 k 12 40 ∧
    p1bStep3_p181s3_mixedRoom T6 k 12 40 ⊆ p1bStep3_p181s3_mixedRoom T6 k 36 120 :=
  ⟨by omega,
   p1bStep3_mixedBall_hasControlDiam (ε := ε) (r := r) (m_eps := 36) (m_del := 120) (by omega) (by omega) _,
   p1bStep3_p181s3_mixedRoom_mono T6 k (by omega) (by omega),
   p1bStep3_p181s3_mixedRoom_mono T6 k (by omega) (by omega)⟩

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Any locally finite family intersects any compact set in finitely many indices. -/
lemma p1bStep3_p181s3_lf_inter_compact {α : Type*} {f : α → Set M}
    (hlf : LocallyFinite f) {S : Set M} (hS : IsCompact S) :
    {i : α | (f i ∩ S).Nonempty}.Finite := by
  have hcov : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ {i : α | (f i ∩ U).Nonempty}.Finite := by
    intro x
    obtain ⟨V, hVx, hfin⟩ := hlf x
    obtain ⟨U, hUV, hUo, hxU⟩ := _root_.mem_nhds_iff.mp hVx
    exact ⟨U, hUo, hxU, hfin.subset fun i hi => hi.mono (inter_subset_inter_right _ hUV)⟩
  choose U hUo hxU hfinU using hcov
  obtain ⟨t, _, ht_fin, ht_cov⟩ := hS.elim_finite_subcover_image (fun x _ => hUo x)
    (fun x hx => mem_biUnion hx (hxU x))
  refine (ht_fin.biUnion fun x _ => hfinU x).subset fun i ⟨y, hyf, hyS⟩ => ?_
  obtain ⟨x, hxt, hyU⟩ := mem_iUnion₂.mp (ht_cov hyS)
  exact mem_biUnion hxt ⟨y, hyf, hyU⟩

end Half2MixedChainBudget

/-! ## Section 2 — Smooth Bounded Normal Clamp & Open-Base Base-Disjoint Compression -/

section SmoothNormalClamp

private def p181s3_clampDeriv (t : ℝ) : ℝ :=
  let s := Real.smoothTransition ((t ^ 2 - (1 / 4 : ℝ) ^ 2) / ((3 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2))
  (1 - s) + s / (1 + 64 * t ^ 2)

private lemma p181s3_clampDeriv_contDiff : ContDiff ℝ ∞ p181s3_clampDeriv := by
  unfold p181s3_clampDeriv
  have hs : ContDiff ℝ ∞ (fun t : ℝ =>
      Real.smoothTransition ((t ^ 2 - (1 / 4 : ℝ) ^ 2) / ((3 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2))) :=
    Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)
  have hden : ContDiff ℝ ∞ (fun t : ℝ => (1 : ℝ) + 64 * t ^ 2) :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
  exact (contDiff_const.sub hs).add (hs.div hden fun t => by positivity)

private lemma p181s3_clampDeriv_even (t : ℝ) : p181s3_clampDeriv (-t) = p181s3_clampDeriv t := by
  simp [p181s3_clampDeriv]

private lemma p181s3_clampDeriv_pos_le_one (t : ℝ) :
    0 < p181s3_clampDeriv t ∧ p181s3_clampDeriv t ≤ 1 := by
  unfold p181s3_clampDeriv
  set s := Real.smoothTransition ((t ^ 2 - (1 / 4 : ℝ) ^ 2) / ((3 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2))
  have hs0 : 0 ≤ s := Real.smoothTransition.nonneg _
  have hs1 : s ≤ 1 := Real.smoothTransition.le_one _
  have hd_pos : 0 < (1 : ℝ) + 64 * t ^ 2 := by positivity
  have hinv_le : 1 / (1 + 64 * t ^ 2) ≤ 1 := (div_le_one hd_pos).mpr (by nlinarith [sq_nonneg t])
  constructor
  · by_cases hs' : s = 0
    · rw [hs']; norm_num
    · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs')
      linarith [sub_nonneg.mpr hs1, div_pos hs_pos hd_pos]
  · have hdiv : s / (1 + 64 * t ^ 2) ≤ s := by
      rw [div_eq_mul_one_div]; exact mul_le_of_le_one_right hs0 hinv_le
    linarith

private lemma p181s3_clampDeriv_eq_one {t : ℝ} (ht : |t| ≤ 1 / 4) : p181s3_clampDeriv t = 1 := by
  unfold p181s3_clampDeriv
  have hden : (0 : ℝ) < (3 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2 := by norm_num
  have hnum : t ^ 2 - (1 / 4 : ℝ) ^ 2 ≤ 0 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
  have hs : Real.smoothTransition ((t ^ 2 - (1 / 4 : ℝ) ^ 2) / ((3 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le)
  dsimp only; rw [hs]; ring

private lemma p181s3_clampDeriv_eq_tail {t : ℝ} (ht : 3 / 8 ≤ |t|) :
    p181s3_clampDeriv t = 1 / (1 + 64 * t ^ 2) := by
  unfold p181s3_clampDeriv
  have hden : (0 : ℝ) < (3 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2 := by norm_num
  have hge : 1 ≤ (t ^ 2 - (1 / 4 : ℝ) ^ 2) / ((3 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2) := by
    rw [one_le_div hden, ← sq_abs t]; nlinarith [abs_nonneg t]
  have hs : Real.smoothTransition ((t ^ 2 - (1 / 4 : ℝ) ^ 2) / ((3 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2)) = 1 :=
    Real.smoothTransition.one_of_one_le hge
  dsimp only; rw [hs]; ring

/-- Globally bounded odd `C^∞` 1D clamp: `|g(x)| ≤ 5/12`, `g(x) = x` on `|x| ≤ 1/4`, `g' > 0`. -/
def p1bStep3_p181s3_clamp1D (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, p181s3_clampDeriv t

lemma p1bStep3_p181s3_clamp1D_hasDerivAt (x : ℝ) :
    HasDerivAt p1bStep3_p181s3_clamp1D (p181s3_clampDeriv x) x := by
  have hc : Continuous p181s3_clampDeriv := p181s3_clampDeriv_contDiff.continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 x) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma p1bStep3_p181s3_clamp1D_contDiff : ContDiff ℝ ∞ p1bStep3_p181s3_clamp1D := by
  rw [contDiff_infty]; intro n
  cases n with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (p1bStep3_p181s3_clamp1D_hasDerivAt x).continuousAt)
  | succ k =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun x => (p1bStep3_p181s3_clamp1D_hasDerivAt x).differentiableAt, ?_⟩
    have hdeq : deriv p1bStep3_p181s3_clamp1D = p181s3_clampDeriv :=
      funext fun x => (p1bStep3_p181s3_clamp1D_hasDerivAt x).deriv
    rw [hdeq]
    exact ⟨fun h => absurd h (by simp), contDiff_infty.mp p181s3_clampDeriv_contDiff k⟩

lemma p1bStep3_p181s3_clamp1D_strictMono : StrictMono p1bStep3_p181s3_clamp1D :=
  strictMono_of_deriv_pos fun x => by
    rw [(p1bStep3_p181s3_clamp1D_hasDerivAt x).deriv]; exact (p181s3_clampDeriv_pos_le_one x).1

lemma p1bStep3_p181s3_clamp1D_neg (x : ℝ) :
    p1bStep3_p181s3_clamp1D (-x) = -p1bStep3_p181s3_clamp1D x := by
  unfold p1bStep3_p181s3_clamp1D
  have h := intervalIntegral.integral_comp_neg p181s3_clampDeriv (a := (0 : ℝ)) (b := x)
  simp only [neg_zero, p181s3_clampDeriv_even] at h
  rw [intervalIntegral.integral_symm 0 (-x)] at h; linarith

lemma p1bStep3_p181s3_clamp1D_eq_self {x : ℝ} (hx : |x| ≤ 1 / 4) :
    p1bStep3_p181s3_clamp1D x = x := by
  unfold p1bStep3_p181s3_clamp1D
  have hcon : EqOn p181s3_clampDeriv (fun _ => (1 : ℝ)) (uIcc (0 : ℝ) x) := by
    intro t ht; refine p181s3_clampDeriv_eq_one ?_
    rcases le_total 0 x with h0 | h0
    · rw [uIcc_of_le h0] at ht; rw [abs_of_nonneg ht.1]; exact ht.2.trans ((le_abs_self x).trans hx)
    · rw [uIcc_of_ge h0] at ht; rw [abs_of_nonpos ht.2]; linarith [ht.1, (neg_le_abs x).trans hx]
  rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]

lemma p1bStep3_p181s3_clamp1D_abs_le (x : ℝ) : |p1bStep3_p181s3_clamp1D x| ≤ 5 / 12 := by
  have hc : Continuous p181s3_clampDeriv := p181s3_clampDeriv_contDiff.continuous
  have hnonneg : ∀ y : ℝ, 0 ≤ y → 0 ≤ p1bStep3_p181s3_clamp1D y ∧ p1bStep3_p181s3_clamp1D y ≤ 5 / 12 := by
    intro y hy0
    have hge0 : 0 ≤ p1bStep3_p181s3_clamp1D y := by
      have hm := p1bStep3_p181s3_clamp1D_strictMono.monotone hy0
      simpa [p1bStep3_p181s3_clamp1D] using hm
    refine ⟨hge0, ?_⟩
    by_cases hy : y ≤ 3 / 8
    · have hle : p1bStep3_p181s3_clamp1D y ≤ ∫ _ in (0 : ℝ)..y, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hy0 (hc.intervalIntegrable 0 y) intervalIntegrable_const
          (fun t _ => (p181s3_clampDeriv_pos_le_one t).2)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hle; linarith
    · push Not at hy
      have hsplit : p1bStep3_p181s3_clamp1D y =
          (∫ t in (0 : ℝ)..(3 / 8 : ℝ), p181s3_clampDeriv t) +
          (∫ t in (3 / 8 : ℝ)..y, p181s3_clampDeriv t) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable 0 (3 / 8)) (hc.intervalIntegrable (3 / 8) y)).symm
      have h1 : (∫ t in (0 : ℝ)..(3 / 8 : ℝ), p181s3_clampDeriv t) ≤ 3 / 8 := by
        have hle : (∫ t in (0 : ℝ)..(3 / 8 : ℝ), p181s3_clampDeriv t) ≤ ∫ _ in (0 : ℝ)..(3 / 8 : ℝ), (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num)
            (hc.intervalIntegrable 0 (3 / 8)) intervalIntegrable_const
            (fun t _ => (p181s3_clampDeriv_pos_le_one t).2)
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hle; exact hle
      have hinv_int : IntervalIntegrable (fun t : ℝ => (1 / 64 : ℝ) * t ^ (-2 : ℤ)) volume (3 / 8) y := by
        refine (ContinuousOn.const_mul ?_ (1 / 64 : ℝ)).intervalIntegrable
        rw [uIcc_of_le hy.le]
        exact continuousOn_id.zpow₀ (-2) fun t ht => Or.inl (by change t ≠ 0; linarith [ht.1])
      have h2 : (∫ t in (3 / 8 : ℝ)..y, p181s3_clampDeriv t) ≤
          ∫ t in (3 / 8 : ℝ)..y, (1 / 64 : ℝ) * t ^ (-2 : ℤ) := by
        refine intervalIntegral.integral_mono_on hy.le (hc.intervalIntegrable (3 / 8) y) hinv_int fun t ht => ?_
        have htpos : 0 < t := by linarith [ht.1]
        rw [p181s3_clampDeriv_eq_tail (by rw [abs_of_pos htpos]; exact ht.1)]
        have hpow : (1 / 64 : ℝ) * t ^ (-2 : ℤ) = 1 / (64 * t ^ 2) := by
          rw [zpow_neg, zpow_two]; field_simp
        rw [hpow, one_div_le_one_div (by positivity) (by positivity)]; linarith
      have h3 : (∫ t in (3 / 8 : ℝ)..y, (1 / 64 : ℝ) * t ^ (-2 : ℤ)) ≤ 1 / 24 := by
        have hder : ∀ t ∈ uIcc (3 / 8 : ℝ) y,
            HasDerivAt (fun s : ℝ => -(1 / 64 : ℝ) / s) ((1 / 64 : ℝ) * t ^ (-2 : ℤ)) t := by
          intro t ht; rw [uIcc_of_le hy.le] at ht
          have htne : t ≠ 0 := by linarith [ht.1]
          have hd := (hasDerivAt_inv htne).const_mul (-(1 / 64 : ℝ))
          convert hd using 1
          · ext s; ring
          · rw [zpow_neg, zpow_two]; field_simp
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hinv_int]
        have hypos : 0 < y := by linarith
        have : -(1 / 64 : ℝ) / y < 0 := div_neg_of_neg_of_pos (by norm_num) hypos
        have hval : -(-(1 / 64 : ℝ) / (3 / 8 : ℝ)) = 1 / 24 := by norm_num
        linarith
      linarith
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (hnonneg x hx).1]; exact (hnonneg x hx).2
  · rw [← abs_neg, ← p1bStep3_p181s3_clamp1D_neg, abs_of_nonneg (hnonneg (-x) (by linarith)).1]
    exact (hnonneg (-x) (by linarith)).2

/-- Coordinatewise 2D clamp `Euc2 → Euc2`: `C^∞`, injective, bijective `fderiv`, `id` on `‖v‖ ≤ 1/4`,
`‖clamp2D v‖ < 1` everywhere. -/
def p1bStep3_p181s3_clamp2D (v : Euc2) : Euc2 :=
  WithLp.toLp 2 ![p1bStep3_p181s3_clamp1D (v 0), p1bStep3_p181s3_clamp1D (v 1)]

lemma p1bStep3_p181s3_clamp2D_zero : p1bStep3_p181s3_clamp2D 0 = 0 := by
  ext i; fin_cases i <;> simp [p1bStep3_p181s3_clamp2D, p1bStep3_p181s3_clamp1D]

lemma p1bStep3_p181s3_clamp2D_eq_self {v : Euc2} (hv : ‖v‖ ≤ 1 / 4) :
    p1bStep3_p181s3_clamp2D v = v := by
  ext i; fin_cases i
  · exact p1bStep3_p181s3_clamp1D_eq_self ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv)
  · exact p1bStep3_p181s3_clamp1D_eq_self ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv)

lemma p1bStep3_p181s3_clamp2D_norm_lt_one (v : Euc2) : ‖p1bStep3_p181s3_clamp2D v‖ < 1 := by
  have hsq : ‖p1bStep3_p181s3_clamp2D v‖ ^ 2 < 1 := by
    rw [euc2_norm_sq_expand]
    have h0 := sq_abs (p1bStep3_p181s3_clamp1D (v 0))
    have h1 := sq_abs (p1bStep3_p181s3_clamp1D (v 1))
    have ha0 := p1bStep3_p181s3_clamp1D_abs_le (v 0)
    have ha1 := p1bStep3_p181s3_clamp1D_abs_le (v 1)
    simp only [p1bStep3_p181s3_clamp2D, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [abs_nonneg (p1bStep3_p181s3_clamp1D (v 0)), abs_nonneg (p1bStep3_p181s3_clamp1D (v 1))]
  nlinarith [norm_nonneg (p1bStep3_p181s3_clamp2D v)]

lemma p1bStep3_p181s3_clamp2D_inj : Function.Injective p1bStep3_p181s3_clamp2D := by
  intro v₁ v₂ h
  ext i; fin_cases i
  · exact p1bStep3_p181s3_clamp1D_strictMono.injective (by simpa [p1bStep3_p181s3_clamp2D] using congrFun (congrArg WithLp.ofLp h) 0)
  · exact p1bStep3_p181s3_clamp1D_strictMono.injective (by simpa [p1bStep3_p181s3_clamp2D] using congrFun (congrArg WithLp.ofLp h) 1)

lemma p1bStep3_p181s3_clamp2D_contDiff : ContDiff ℝ ∞ p1bStep3_p181s3_clamp2D := by
  have hproj : ∀ i : Fin 2, ContDiff ℝ ∞ (fun v : Euc2 => v i) := fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) i).comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).contDiff
  have h1 : ContDiff ℝ ∞ (fun v : Euc2 => ![p1bStep3_p181s3_clamp1D (v 0), p1bStep3_p181s3_clamp1D (v 1)]) := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact p1bStep3_p181s3_clamp1D_contDiff.comp (hproj 0)
    · exact p1bStep3_p181s3_clamp1D_contDiff.comp (hproj 1)
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp h1

lemma p1bStep3_p181s3_clamp2D_bij_fderiv (v : Euc2) :
    Function.Bijective (fderiv ℝ p1bStep3_p181s3_clamp2D v) := by
  let hproj : ∀ i : Fin 2, ContinuousLinearMap (RingHom.id ℝ) Euc2 ℝ := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) i).comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  have hd0 : HasFDerivAt (fun w : Euc2 => p1bStep3_p181s3_clamp1D (w 0))
      ((p181s3_clampDeriv (v 0)) • hproj 0) v := by
    have hp0 : HasFDerivAt (fun w : Euc2 => w 0) (hproj 0) v := (hproj 0).hasFDerivAt
    exact (p1bStep3_p181s3_clamp1D_hasDerivAt (v 0)).comp_hasFDerivAt v hp0
  have hd1 : HasFDerivAt (fun w : Euc2 => p1bStep3_p181s3_clamp1D (w 1))
      ((p181s3_clampDeriv (v 1)) • hproj 1) v := by
    have hp1 : HasFDerivAt (fun w : Euc2 => w 1) (hproj 1) v := (hproj 1).hasFDerivAt
    exact (p1bStep3_p181s3_clamp1D_hasDerivAt (v 1)).comp_hasFDerivAt v hp1
  let L : Euc2 →L[ℝ] Euc2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        match i with | ⟨0, _⟩ => (p181s3_clampDeriv (v 0)) • hproj 0 | ⟨1, _⟩ => (p181s3_clampDeriv (v 1)) • hproj 1)
  have hfd : HasFDerivAt p1bStep3_p181s3_clamp2D L v := by
    have hpi : HasFDerivAt (fun w : Euc2 => fun i : Fin 2 => p1bStep3_p181s3_clamp1D (w i))
        (ContinuousLinearMap.pi fun i : Fin 2 =>
          match i with | ⟨0, _⟩ => (p181s3_clampDeriv (v 0)) • hproj 0 | ⟨1, _⟩ => (p181s3_clampDeriv (v 1)) • hproj 1) v := by
      rw [hasFDerivAt_pi]; intro i; fin_cases i
      · exact hd0
      · exact hd1
    have hcomp := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp v hpi
    convert hcomp using 1
    ext w i; fin_cases i <;> rfl
  rw [hfd.fderiv]
  have hinj : Function.Injective L := by
    intro w₁ w₂ hw
    ext i; fin_cases i
    · have h0 : p181s3_clampDeriv (v 0) * w₁ 0 = p181s3_clampDeriv (v 0) * w₂ 0 := by
        simpa [L, hproj] using congrFun (congrArg WithLp.ofLp hw) 0
      exact mul_left_cancel₀ (p181s3_clampDeriv_pos_le_one (v 0)).1.ne' h0
    · have h1 : p181s3_clampDeriv (v 1) * w₁ 1 = p181s3_clampDeriv (v 1) * w₂ 1 := by
        simpa [L, hproj] using congrFun (congrArg WithLp.ofLp hw) 1
      exact mul_left_cancel₀ (p181s3_clampDeriv_pos_le_one (v 1)).1.ne' h1
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **Radius-Bounded Normal Compression of a `SwarmLevel4OutletDisk`**:
Compresses normal fibers of `D` into `‖v‖ < δ`, preserving `core`, `discCoreMap4D`, `collar`,
`balanced`, `transverse`, `no_triple`, `dp_open`, `range framing`, and `openBase` monotonicity! -/
theorem p1bStep3_p181s3_outletDisk_compressNormal_radius
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {orient : SmoothOrientation4D M} {K : Set M} {g : FramedCircle} {ψ : complexTwoSpace → M}
    {D_o : ambientSelfMap} {U_mod : Set complexTwoSpace}
    (D : SwarmLevel4OutletDisk orient K g ψ D_o U_mod)
    {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ D' : SwarmLevel4OutletDisk orient K g ψ D_o U_mod,
      (∀ p : StandardHandle, ∃ v' : ClosedD2, ‖(v' : Euc2)‖ < δ ∧
        D'.disc.disc.framing p = D.disc.disc.framing (p.1, v')) ∧
      range D'.disc.disc.framing ⊆ range D.disc.disc.framing ∧
      D'.disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        D.disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      discCoreMap4D D'.disc.disc = discCoreMap4D D.disc.disc ∧
      (∀ u : ClosedD2, D'.disc.disc.core u = D.disc.disc.core u) := by
  let a : ℝ := min 1 δ
  have ha0 : 0 < a := lt_min zero_lt_one hδ0
  have ha1 : a ≤ 1 := min_le_left _ _
  have haδ : a ≤ δ := min_le_right _ _
  let G_a : Euc2 → Euc2 := fun v => a • p1bStep3_p181s3_clamp2D (a⁻¹ • v)
  have hGa_norm : ∀ v : Euc2, ‖G_a v‖ < a := fun v => by
    dsimp only [G_a]; rw [norm_smul, Real.norm_of_nonneg ha0.le]
    nlinarith [p1bStep3_p181s3_clamp2D_norm_lt_one (a⁻¹ • v)]
  have hGa_zero : G_a 0 = 0 := by simp [G_a, p1bStep3_p181s3_clamp2D_zero]
  have hGa_self : ∀ v : Euc2, ‖v‖ ≤ a / 4 → G_a v = v := fun v hv => by
    dsimp only [G_a]
    have h1 : ‖a⁻¹ • v‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha0.le), inv_mul_le_iff₀ ha0]; linarith
    rw [p1bStep3_p181s3_clamp2D_eq_self h1, smul_smul, mul_inv_cancel₀ ha0.ne', one_smul]
  have hGa_cd : ContDiff ℝ ∞ G_a :=
    (p1bStep3_p181s3_clamp2D_contDiff.comp (contDiff_id.const_smul a⁻¹)).const_smul a
  have hGa_inj : Injective G_a := fun v₁ v₂ h =>
    smul_right_injective Euc2 (inv_ne_zero ha0.ne')
      (p1bStep3_p181s3_clamp2D_inj (smul_right_injective Euc2 ha0.ne' h))
  let ψ4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, G_a (euc4ToEuc2Prod z).2)
  have hψ4_cd : ContDiff ℝ ∞ ψ4 :=
    contDiff_euc2ProdToEuc4.comp ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).prodMk
      (hGa_cd.comp (contDiff_snd.comp contDiff_euc4ToEuc2Prod)))
  have hψ4_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ ψ4 z) := fun z => by
    have hfd_Ga : HasFDerivAt G_a
        ((a • ContinuousLinearMap.id ℝ Euc2).comp
          ((fderiv ℝ p1bStep3_p181s3_clamp2D (a⁻¹ • (euc4ToEuc2Prod z).2)).comp
            (a⁻¹ • ContinuousLinearMap.id ℝ Euc2))) (euc4ToEuc2Prod z).2 := by
      have h1 : HasFDerivAt (fun w : Euc2 => a⁻¹ • w) (a⁻¹ • ContinuousLinearMap.id ℝ Euc2) (euc4ToEuc2Prod z).2 :=
        (hasFDerivAt_id _).const_smul a⁻¹
      have h2 := (p1bStep3_p181s3_clamp2D_contDiff.differentiable (by decide) _).hasFDerivAt.comp (euc4ToEuc2Prod z).2 h1
      have h3 := ((hasFDerivAt_id (p1bStep3_p181s3_clamp2D (a⁻¹ • (euc4ToEuc2Prod z).2))).const_smul a).comp (euc4ToEuc2Prod z).2 h2
      simpa [G_a, Function.comp_def] using h3
    have hGa_bij : Function.Bijective (fderiv ℝ G_a (euc4ToEuc2Prod z).2) := by
      rw [hfd_Ga.fderiv]
      have hbi1 : Function.Bijective (a⁻¹ • ContinuousLinearMap.id ℝ Euc2) :=
        ⟨fun x y h => smul_right_injective Euc2 (inv_ne_zero ha0.ne') h,
         fun y => ⟨a • y, by
           change a⁻¹ • (a • y) = y
           rw [smul_smul, inv_mul_cancel₀ ha0.ne', one_smul]⟩⟩
      have hbi2 : Function.Bijective (a • ContinuousLinearMap.id ℝ Euc2) :=
        ⟨fun x y h => smul_right_injective Euc2 ha0.ne' h,
         fun y => ⟨a⁻¹ • y, by
           change a • (a⁻¹ • y) = y
           rw [smul_smul, mul_inv_cancel₀ ha0.ne', one_smul]⟩⟩
      exact hbi2.comp ((p1bStep3_p181s3_clamp2D_bij_fderiv _).comp hbi1)
    have hfd_ψ4 : HasFDerivAt ψ4
        (euc2ProdToEuc4CLM.comp ((euc4FstCLM).prod ((fderiv ℝ G_a (euc4ToEuc2Prod z).2).comp euc4SndCLM))) z := by
      have h1 : HasFDerivAt (fun w : Euc4 => (euc4ToEuc2Prod w).1) euc4FstCLM z := euc4FstCLM.hasFDerivAt
      have h2 : HasFDerivAt (fun w : Euc4 => G_a (euc4ToEuc2Prod w).2)
          ((fderiv ℝ G_a (euc4ToEuc2Prod z).2).comp euc4SndCLM) z :=
        (hGa_cd.differentiable (by decide) _).hasFDerivAt.comp z euc4SndCLM.hasFDerivAt
      exact euc2ProdToEuc4CLM.hasFDerivAt.comp z (h1.prodMk h2)
    rw [hfd_ψ4.fderiv]
    have hinj : Function.Injective (euc2ProdToEuc4CLM.comp
        ((euc4FstCLM).prod ((fderiv ℝ G_a (euc4ToEuc2Prod z).2).comp euc4SndCLM))) := by
      intro w₁ w₂ hw
      have hpair : ((euc4ToEuc2Prod w₁).1, fderiv ℝ G_a (euc4ToEuc2Prod z).2 (euc4ToEuc2Prod w₁).2) =
          ((euc4ToEuc2Prod w₂).1, fderiv ℝ G_a (euc4ToEuc2Prod z).2 (euc4ToEuc2Prod w₂).2) := by
        simpa [euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg euc4ToEuc2Prod hw
      have h1 : (euc4ToEuc2Prod w₁).1 = (euc4ToEuc2Prod w₂).1 := (Prod.mk.inj hpair).1
      have h2 : (euc4ToEuc2Prod w₁).2 = (euc4ToEuc2Prod w₂).2 := hGa_bij.1 (Prod.mk.inj hpair).2
      have := congrArg euc2ProdToEuc4 (Prod.ext h1 h2)
      simpa [euc2ProdToEuc4_euc4ToEuc2Prod] using this
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let hMap : StandardHandle → StandardHandle := fun p =>
    (p.1, ⟨G_a p.2.1, mem_closedBall_zero_iff.mpr ((hGa_norm p.2.1).le.trans ha1)⟩)
  have hhMap_cont : Continuous hMap :=
    Continuous.prodMk continuous_fst
      (Continuous.subtype_mk (hGa_cd.continuous.comp (continuous_subtype_val.comp continuous_snd)) _)
  have hhMap_inj : Injective hMap := fun p₁ p₂ h =>
    Prod.ext (by simpa [hMap] using congrArg Prod.fst h)
      (Subtype.ext (hGa_inj (by simpa [hMap] using congrArg (fun q : StandardHandle => q.2.1) h)))
  let attMap : attachingRegion → attachingRegion := fun q => ⟨hMap q.1, q.2⟩
  have hatt_emb : Topology.IsEmbedding attMap := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace StandardHandle := inferInstance
    have : CompactSpace attachingRegion :=
      isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
    exact ((Continuous.subtype_mk (hhMap_cont.comp continuous_subtype_val) _).isClosedEmbedding
      (fun _ _ h => Subtype.ext (hhMap_inj (congrArg Subtype.val h)))).isEmbedding
  let b' : FramedDiskBoundary M K :=
    { map := D.b.map ∘ attMap
      isEmbedding := D.b.isEmbedding.comp hatt_emb
      disjoint_obstacle := D.b.disjoint_obstacle.mono_left (range_comp_subset_range _ _) }
  let disc' : CInfFramedDisc b' :=
    { framing := ContinuousMap.mk (fun p => D.disc.disc.framing (hMap p))
        (D.disc.disc.framing.continuous.comp hhMap_cont)
      locally_injective := fun p => by
        obtain ⟨U, hUp, hUinj⟩ := D.disc.disc.locally_injective (hMap p)
        exact ⟨hMap ⁻¹' U, hhMap_cont.continuousAt.preimage_mem_nhds hUp,
          fun a ha b hb hEq => hhMap_inj (hUinj ha hb hEq)⟩
      agrees_boundary := fun q => D.disc.disc.agrees_boundary (attMap q)
      disjoint_K := D.disc.disc.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨hMap p, rfl⟩)
      extMap := D.disc.disc.extMap ∘ ψ4
      contMDiff_extMap := D.disc.disc.contMDiff_extMap.comp hψ4_cd.contMDiff
      extMap_eq := fun p => by
        change D.disc.disc.extMap (ψ4 (handleToEuc4 p)) = D.disc.disc.framing (hMap p)
        have : ψ4 (handleToEuc4 p) = handleToEuc4 (hMap p) := by simp [ψ4, handleToEuc4, hMap]
        rw [this, D.disc.disc.extMap_eq] }
  let C' : SmoothCap4D b' :=
    { disc := disc'
      bij_fderiv := fun p => by
        let z := handleToEuc4 p
        have hz : ψ4 z = handleToEuc4 (hMap p) := by simp [ψ4, z, handleToEuc4, hMap]
        have hcomp : chartAt Euc4 (disc'.extMap z) ∘ disc'.extMap =
            (chartAt Euc4 (D.disc.disc.extMap (handleToEuc4 (hMap p))) ∘ D.disc.disc.extMap) ∘ ψ4 := by
          funext w; simp [disc', hz]
        rw [hcomp]
        have hd1 : DifferentiableAt ℝ
            (chartAt Euc4 (D.disc.disc.extMap (handleToEuc4 (hMap p))) ∘ D.disc.disc.extMap) (ψ4 z) := by
          rw [hz]
          exact (contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp
              (handleToEuc4 (hMap p)) D.disc.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
        rw [fderiv_comp z hd1 (hψ4_cd.differentiable (by decide) z), hz]
        exact (D.disc.bij_fderiv (hMap p)).comp (hψ4_bij z)
      open_disj_bdy := D.disc.open_disj_bdy.mono
        (by rintro _ ⟨p, hp, rfl⟩; exact ⟨hMap p, hp, rfl⟩)
        (range_comp_subset_range attMap D.b.map) }
  have hcm_eq : discCoreMap4D disc' = discCoreMap4D D.disc.disc := by
    funext u; change D.disc.disc.extMap (ψ4 (euc2ProdToEuc4 (u, 0))) = D.disc.disc.extMap (euc2ProdToEuc4 (u, 0))
    simp [ψ4, hGa_zero]
  have hcore_eq : ∀ u : ClosedD2, disc'.core u = D.disc.disc.core u := fun u => by
    change D.disc.disc.framing (u, ⟨G_a 0, _⟩) = D.disc.disc.framing (u, ⟨0, _⟩)
    congr 2; exact Subtype.ext hGa_zero
  have hcol : (ψ ∘ g.chart) =ᶠ[𝓝ˢ attachingCircle] (disc'.extMap ∘ complexTwoToEuc4CLE_A8) := by
    refine D.collar.trans ?_
    let O_col : Set complexTwoSpace := {w : complexTwoSpace | ‖w.2‖ < a / 4}
    have hO_open : IsOpen O_col := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
    have hatt_O : attachingCircle ⊆ O_col := fun w hw => by
      simp [O_col, (attachingCircle_iff.mp hw).2, ha0]
    filter_upwards [hO_open.mem_nhdsSet.mpr hatt_O] with w hw
    change D.disc.disc.extMap (complexTwoToEuc4CLE_A8 w) =
      D.disc.disc.extMap (ψ4 (complexTwoToEuc4CLE_A8 w))
    congr 1; simp only [ψ4, complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hGa_self _ (by rw [complexToEuc2CLE_A8_norm]; exact le_of_lt hw)]
  refine ⟨{
    b := b', disc := C',
    dp_open := by dsimp only [C']; rw [hcm_eq]; exact D.dp_open,
    transverse := by dsimp only [C']; rw [hcm_eq]; exact D.transverse,
    no_triple := by dsimp only [C']; rw [hcm_eq]; exact D.no_triple,
    balanced := by
      dsimp only [C']
      have hfun : (fun x : Euc2 => disc'.extMap (euc2ProdToEuc4 (x, 0))) =
          (fun x : Euc2 => D.disc.disc.extMap (euc2ProdToEuc4 (x, 0))) := hcm_eq
      have hbal : discSelfInterSignSum orient disc' = discSelfInterSignSum orient D.disc.disc := by
        classical
        exact congrArg (fun f : Euc2 → M =>
          if h : (orderedDPSet4D f).Finite then (∑ p ∈ h.toFinset, manifoldTransverseSign4D orient f f p.1 p.2) / 2
          else 0) hfun
      exact hbal.trans D.balanced,
    collar := hcol, D_diffeo := D.D_diffeo, D_germ := D.D_germ,
    model_open := D.model_open, model_disk := D.model_disk },
    fun p => ⟨⟨G_a p.2.1, mem_closedBall_zero_iff.mpr ((hGa_norm p.2.1).le.trans ha1)⟩,
      lt_of_lt_of_le (hGa_norm p.2.1) haδ, rfl⟩,
    by rintro _ ⟨p, rfl⟩; exact ⟨hMap p, rfl⟩,
    by rintro _ ⟨p, hp, rfl⟩; exact ⟨hMap p, hp, rfl⟩,
    hcm_eq, hcore_eq⟩

section OpenBaseDisjBase

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- **Stage-6 Nonnegative-Real-Normal Neighborhood (`p1bStep3_p181s3_stage6_nonnegRe_nbhd`)**:
For any Stage-6 `r₆ : TowerStage .partiallyCapped`, near its `.second` outlet circles `B_out`,
every point of `r₆.support` has `0 ≤ (e_r.symm y).2.re` (zero on `r₆.surface.image`, and
`1 - ‖z‖ ≥ 0` on `.first` caps `r₆.cap p` regardless of framing twist!). -/
private lemma p1bStep3_p181s3_stage6_nonnegRe_nbhd (r₆ : TowerStage .partiallyCapped)
    {W : Set complexTwoSpace} (hWo : IsOpen W) (hr₆_W : r₆.support ⊆ W) :
    ∃ (e_r : OpenPartialHomeomorph (r₆.surface.sites.ambientSurface × ℂ) complexTwoSpace)
      (U_surf : Set r₆.surface.sites.ambientSurface) (ρ_tube : ℝ) (V_supp : Set complexTwoSpace),
      r₆.surface.sites.zeroSection ⊆ e_r.source ∧
      (⇑e_r = r₆.surface.chart) ∧
      IsOpen U_surf ∧ r₆.surface.sites.surface ⊆ U_surf ∧ 0 < ρ_tube ∧
      U_surf ×ˢ ball (0 : ℂ) ρ_tube ⊆ e_r.source ∩ r₆.surface.chart ⁻¹' W ∧
      IsOpen V_supp ∧ r₆.surface.image ⊆ V_supp ∧
      V_supp ⊆ e_r '' (U_surf ×ˢ ball (0 : ℂ) (ρ_tube / 2)) ∧
      (∀ y ∈ V_supp, y ∈ r₆.support → 0 ≤ (e_r.symm y).2.re) := by
  classical
  obtain ⟨e_r, U_surf, _, _, ρ_tube, hzero_src, _, he_eq,
    hU_open, hU_sub, hρ_pos, htube_sub, _⟩ :=
    p1bStep3_oai_stage_openTube r₆.surface hWo (r₆.body.trans hr₆_W)
  let W_half : Set complexTwoSpace := e_r '' (U_surf ×ˢ ball (0 : ℂ) (ρ_tube / 2))
  have hWhalf_open : IsOpen W_half :=
    e_r.isOpen_image_of_subset_source (hU_open.prod isOpen_ball)
      ((Set.prod_mono Subset.rfl (ball_subset_ball (by linarith))).trans (htube_sub.trans inter_subset_left))
  have hSurf_Whalf : r₆.surface.image ⊆ W_half := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨(s, 0), ⟨hU_sub hs, mem_ball_self (by positivity)⟩, by rw [congrFun he_eq]; rfl⟩
  have hCap_split (p : r₆.surface.sites.sites) :
      ∃ K_in : Set complexTwoSpace, IsCompact K_in ∧ Disjoint K_in r₆.surface.image ∧
        ∀ y ∈ (r₆.cap p.1).image, y ∉ K_in → 0 ≤ (e_r.symm y).2.re := by
    have hgerm : SameBoundaryGerm (r₆.cap p.1).attachingBoundary.chart
        (r₆.surface.outgoingBoundary (p, .first)).chart := r₆.boundaryMatches rfl p
    obtain ⟨V_g, hVg_nhds, hVg_eq⟩ := Filter.eventually_iff_exists_mem.mp hgerm
    obtain ⟨V_g', hVg'_open, hVg'_sub, hVg'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVg_nhds
    obtain ⟨δ_g, hδg_pos, hδg_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hVg'_open hVg'_sub
    let δ : ℝ := min (δ_g / 2) (min (ρ_tube / 4) (1 / 2))
    have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    let K_in : Set complexTwoSpace :=
      (r₆.cap p.1).attachingBoundary.chart '' (closedBall (0 : ℂ) (1 - δ) ×ˢ ({(0 : ℂ)} : Set ℂ))
    have hKin_sub_int : K_in ⊆ (r₆.cap p.1).interiorImage := by
      rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      have hz_lt1 : ‖z‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by linarith)
      have hz_pd : z ∈ (r₆.cap p.1).sites.puncturedDisk := ⟨mem_closedUnitDisk_iff.mpr hz_lt1.le, by
        rw [HandleSites.puncturedPlane, (r₆.cap p.1).sites.remainingPlane_iff]
        intro q hq; rw [r₆.capsHaveNoSites rfl p.1 p.2] at hq; exact hq.elim⟩
      refine ⟨⟨(r₆.cap p.1).sites.planeInclusion z, (r₆.cap p.1).sites.plane_mem_surface hz_pd, rfl⟩, ?_⟩
      rintro ⟨u, hu, hEq⟩
      rcases attachingCircle_iff.mp hu with ⟨hu1, hu2⟩
      have hu_pd : u.1 ∈ (r₆.cap p.1).sites.puncturedDisk := ⟨mem_closedUnitDisk_iff.mpr hu1.le, by
        rw [HandleSites.puncturedPlane, (r₆.cap p.1).sites.remainingPlane_iff]
        intro q hq; rw [r₆.capsHaveNoSites rfl p.1 p.2] at hq; exact hq.elim⟩
      have hEq' : (r₆.cap p.1).parametrization ((r₆.cap p.1).sites.planeInclusion u.1) =
          (r₆.cap p.1).parametrization ((r₆.cap p.1).sites.planeInclusion z) := by
        have hEq0 : (r₆.cap p.1).chart ((r₆.cap p.1).sites.planeInclusion u.1, u.2) =
            (r₆.cap p.1).chart ((r₆.cap p.1).sites.planeInclusion z, 0) := hEq
        rwa [hu2] at hEq0
      have hpl := (r₆.cap p.1).embeddingOn_parametrization.injOn
        ((r₆.cap p.1).sites.plane_mem_surface hu_pd) ((r₆.cap p.1).sites.plane_mem_surface hz_pd) hEq'
      have hz_eq := (r₆.cap p.1).sites.diffeoOn_planeInclusion.injOn
        ((r₆.cap p.1).sites.puncturedDisk_subset_chart hu_pd)
        ((r₆.cap p.1).sites.puncturedDisk_subset_chart hz_pd) hpl
      rw [← hz_eq] at hz_lt1; linarith
    have hKin_cpt : IsCompact K_in := by
      have hcont : ContinuousOn (r₆.cap p.1).attachingBoundary.chart
          (closedBall (0 : ℂ) (1 - δ) ×ˢ ({(0 : ℂ)} : Set ℂ)) := by
        have heq : (r₆.cap p.1).attachingBoundary.chart = (r₆.cap p.1).chart ∘ (r₆.cap p.1).sites.thickenedBase := rfl
        rw [heq]
        refine (r₆.cap p.1).diffeoOn.cont.comp ((r₆.cap p.1).sites.thickenedBase_diffeoOn.cont.mono ?_) ?_
        · rintro ⟨z, w⟩ ⟨hz, hw⟩
          have hw0 : w = 0 := hw; subst hw0
          have hz_le : ‖z‖ ≤ 1 := (mem_closedBall_zero_iff.mp hz).trans (by linarith)
          exact ⟨⟨mem_closedUnitDisk_iff.mpr hz_le, by
            rw [HandleSites.puncturedPlane, (r₆.cap p.1).sites.remainingPlane_iff]
            intro q hq; rw [r₆.capsHaveNoSites rfl p.1 p.2] at hq; exact hq.elim⟩, rfl⟩
        · exact (r₆.cap p.1).sites.thickenedBase_maps.mono_left (by
            rintro ⟨z, w⟩ ⟨hz, hw⟩
            have hw0 : w = 0 := hw; subst hw0
            have hz_le : ‖z‖ ≤ 1 := (mem_closedBall_zero_iff.mp hz).trans (by linarith)
            exact ⟨⟨mem_closedUnitDisk_iff.mpr hz_le, by
              rw [HandleSites.puncturedPlane, (r₆.cap p.1).sites.remainingPlane_iff]
              intro q hq; rw [r₆.capsHaveNoSites rfl p.1 p.2] at hq; exact hq.elim⟩, rfl⟩)
      exact ((isCompact_closedBall (0 : ℂ) (1 - δ)).prod isCompact_singleton).image_of_continuousOn hcont
    refine ⟨K_in, hKin_cpt, (r₆.disjointFromSurface rfl p.1 p.2).symm.mono_left hKin_sub_int, fun y hy hy_n => ?_⟩
    rcases hy with ⟨s, hs, rfl⟩
    rcases (r₆.cap p.1).sites.mem_surface_iff.mp hs with ⟨z, hz_pd, rfl⟩ | ⟨q, hq, _, _, _⟩
    · have hz_le1 : ‖z‖ ≤ 1 := mem_closedUnitDisk_iff.mp hz_pd.1
      have hz_gt : 1 - δ < ‖z‖ := by
        by_contra hle; push Not at hle
        exact hy_n ⟨(z, 0), ⟨mem_closedBall_zero_iff.mpr hle, rfl⟩, rfl⟩
      have hzw_Vg : (z, (0 : ℂ)) ∈ V_g' := hδg_thick (Metric.mem_thickening_iff.mpr
        ⟨((radialDirection z).val, 0), attachingCircle_iff.mpr ⟨unitSphere.unit _, rfl⟩, by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
          have hsub : z - (radialDirection z).val = (‖z‖ - 1) • (radialDirection z).val := by
            rw [sub_smul, one_smul, scale_radialDirection]
          rw [hsub, norm_smul, Real.norm_eq_abs, unitSphere.unit _, mul_one, abs_of_nonpos (by linarith)]
          have hδg : δ ≤ δ_g / 2 := min_le_left _ _; linarith⟩)
      have hEq1 : (r₆.cap p.1).parametrization ((r₆.cap p.1).sites.planeInclusion z) =
          (r₆.surface.outgoingBoundary (p, .first)).chart (z, 0) :=
        hVg_eq (z, 0) (hVg'_mem hzw_Vg)
      have hEq2 : (r₆.surface.outgoingBoundary (p, .first)).chart (z, 0) =
          r₆.surface.chart (r₆.surface.sites.generatingCircle p.1 .first (radialDirection z),
            ((1 - ‖z‖ : ℝ) : ℂ)) := by
        rw [FramedSurface.outgoingBoundary_eq, Function.comp_apply, HandleSites.outletChart_base]
        rfl
      have hs_mem : r₆.surface.sites.generatingCircle p.1 .first (radialDirection z) ∈ r₆.surface.sites.surface :=
        (r₆.surface.sites.axisCircles_subset_interior
          (r₆.surface.sites.generatingCircle_axisCircles p.2 .first _)).1
      have hδ_tube : δ ≤ ρ_tube / 4 := (min_le_right _ _).trans (min_le_left _ _)
      have hw_norm : ‖((1 - ‖z‖ : ℝ) : ℂ)‖ < ρ_tube := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
      have hsrc : (r₆.surface.sites.generatingCircle p.1 .first (radialDirection z), ((1 - ‖z‖ : ℝ) : ℂ)) ∈ e_r.source :=
        (htube_sub ⟨hU_sub hs_mem, mem_ball_zero_iff.mpr hw_norm⟩).1
      rw [hEq1, hEq2, ← congrFun he_eq, e_r.left_inv hsrc]
      simp only [Complex.ofReal_re]; linarith
    · rw [r₆.capsHaveNoSites rfl p.1 p.2] at hq; exact hq.elim
  let _instS : Fintype r₆.surface.sites.sites := r₆.surface.sites.finite.fintype
  choose K_in hKin_cpt hKin_disj hKin_prop using hCap_split
  let V_supp : Set complexTwoSpace := W_half \ ⋃ p : r₆.surface.sites.sites, K_in p
  have hVsupp_o : IsOpen V_supp := hWhalf_open.sdiff (isCompact_iUnion hKin_cpt).isClosed
  have hSurf_Vsupp : r₆.surface.image ⊆ V_supp := fun y hy =>
    ⟨hSurf_Whalf hy, fun hU => by
      rcases mem_iUnion.mp hU with ⟨p, hp⟩
      exact Set.disjoint_left.mp (hKin_disj p) hp hy⟩
  refine ⟨e_r, U_surf, ρ_tube, V_supp, hzero_src, he_eq, hU_open, hU_sub, hρ_pos, htube_sub,
    hVsupp_o, hSurf_Vsupp, sdiff_subset, fun y hy hy_sup => ?_⟩
  rw [r₆.support_eq_caps_union rfl] at hy_sup
  rcases hy_sup with hyS | hyC
  · rcases hyS with ⟨s, hs, rfl⟩
    have hsrc : (s, (0 : ℂ)) ∈ e_r.source := (htube_sub ⟨hU_sub hs, mem_ball_self hρ_pos⟩).1
    have heq_e : r₆.surface.parametrization s = e_r (s, 0) := by rw [congrFun he_eq]; rfl
    rw [heq_e, e_r.left_inv hsrc]; simp
  · rcases mem_iUnion₂.mp hyC with ⟨p, hp, hyp⟩
    exact hKin_prop ⟨p, hp⟩ y hyp fun hK => hy.2 (mem_iUnion.mpr ⟨⟨p, hp⟩, hK⟩)

set_option maxHeartbeats 1600000 in
/-- **Open-Base `baseCarrier`-Disjoint Normal Compression**:
Given ANY `SwarmLevel4OutletDisk` `G` on `(T6 k)` at terminal `t` satisfying `open_own` (on the core
`v = 0`), compresses its normal fibers into a small radius so its ENTIRE open-base framing
`framing '' {p : StandardHandle | p.1 ∈ OpenD2}` is 100% disjoint from `(T6 k).baseCarrier`, while
preserving `core`, `discCoreMap4D`, `collar`, `balanced`, `transverse`, `no_triple`, and `dp_open`! -/
theorem p1bStep3_p181s3_outletDisk_compressNormal_open_disj_base
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (hCol : ∀ (dec' : SixLevelTowerDecomp T6.tower) (i₁ : dec'.r₁.Outlet),
      Disjoint (range T6.collar.collarMap ∪ T6.Φ '' T6.L) (T6.Φ '' (dec'.h₁ i₁).support))
    (t : T6.tower.Terminal)
    (G : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      (T6.tower.terminalBoundary t) T6.Φ (T6.D_o t) (T6.U_mod t))
    (hopen : ∀ u : Euc2, ‖u‖ < 1 →
      G.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ T6.baseCarrier) :
    ∃ G' : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      (T6.tower.terminalBoundary t) T6.Φ (T6.D_o t) (T6.U_mod t),
      range G'.disc.disc.framing ⊆ range G.disc.disc.framing ∧
      Disjoint (G'.disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) T6.baseCarrier ∧
      discCoreMap4D G'.disc.disc = discCoreMap4D G.disc.disc ∧
      (∀ u : ClosedD2, G'.disc.disc.core u = G.disc.disc.core u) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let σ := dec.terminalToSigma t
  let i₁ := σ.1.1; let i₂ := σ.1.2.1; let i₃ := σ.1.2.2.1; let i₄ := σ.1.2.2.2.1; let i₅ := σ.1.2.2.2.2
  let o := σ.2
  let r₆ := dec.r₆ i₁ i₂ i₃ i₄ i₅
  let g := r₆.outletCircle o
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have ha₄ : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible := dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
  have ha₅ : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible := dec.eq₅ i₁ i₂ i₃ i₄ ▸ ha₄.sub i₄
  have ha₆ : (Tower.attach r₆ (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible := dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ ha₅.sub i₅
  have htb_germ : SameBoundaryGerm (T6.tower.terminalBoundary t).chart g.chart := by
    have ht_eq : t = dec.terminalToSigma.symm σ := (dec.terminalToSigma.symm_apply_apply t).symm
    rw [ht_eq, dec.terminalBoundary_symm σ.1 o]
    exact ha₆.entry o
  have hcol : (T6.Φ ∘ g.chart) =ᶠ[𝓝ˢ attachingCircle] (G.disc.disc.extMap ∘ complexTwoToEuc4CLE_A8) :=
    (htb_germ.symm.fun_comp T6.Φ).trans G.collar
  -- Containment of `r₆.support` inside `T6.W` and isolation of `g.support` from rest of `T6.baseCarrier`.
  have hr6_sub_h5 : r₆.support ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).support := dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ Tower.stage _
  have hr6_sub_h4 : r₆.support ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support :=
    hr6_sub_h5.trans (dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.child_subset _ i₅)
  have hr6_sub_h3 : r₆.support ⊆ (dec.h₃ i₁ i₂ i₃).support :=
    hr6_sub_h4.trans (dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset _ i₄)
  have hr6_sub_h2 : r₆.support ⊆ (dec.h₂ i₁ i₂).support :=
    hr6_sub_h3.trans (dec.eq₃ i₁ i₂ ▸ Tower.child_subset _ i₃)
  have hr6_sub_h1 : r₆.support ⊆ (dec.h₁ i₁).support :=
    hr6_sub_h2.trans (dec.eq₂ i₁ ▸ Tower.child_subset _ i₂)
  have hr6_W : r₆.support ⊆ T6.W :=
    hr6_sub_h1.trans ((congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁).trans
      (subset_union_left.trans T6.base_sub))
  have hg_r6int : g.support ⊆ r₆.interiorSupport := r₆.tips o
  have hg_surf : g.support ⊆ r₆.surface.image := (r₆.surface.outgoingBoundary_subset_interior o.1).trans sdiff_subset
  have hg_h5int : g.support ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport := by
    rw [dec.eq₆ i₁ i₂ i₃ i₄ i₅]; exact hg_r6int.trans (Tower.stageInterior_subset _)
  have hg_h4int : g.support ⊆ (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport :=
    hg_h5int.trans (dec.eq₅ i₁ i₂ i₃ i₄ ▸ (dec.h₅ i₁ i₂ i₃ i₄ i₅).nostrict.trans (ha₅.inside i₅))
  have hg_h3int : g.support ⊆ (dec.h₃ i₁ i₂ i₃).interiorSupport :=
    hg_h4int.trans (dec.eq₄ i₁ i₂ i₃ ▸ (dec.h₄ i₁ i₂ i₃ i₄).nostrict.trans (ha₄.inside i₄))
  have hg_h2int : g.support ⊆ (dec.h₂ i₁ i₂).interiorSupport :=
    hg_h3int.trans (dec.eq₃ i₁ i₂ ▸ (dec.h₃ i₁ i₂ i₃).nostrict.trans (ha₃.inside i₃))
  have hg_h1int : g.support ⊆ (dec.h₁ i₁).interiorSupport :=
    hg_h2int.trans (dec.eq₂ i₁ ▸ (dec.h₂ i₁ i₂).nostrict.trans (ha₂.inside i₂))
  -- Every part of `T6.tower.support` outside `r₆.support` is a compact set disjoint from `g.support`!
  let K_rest_c : Set complexTwoSpace :=
    dec.r₁.support ∪ (⋃ i₁' : {x : dec.r₁.Outlet // x ≠ i₁}, (dec.h₁ i₁'.1).support) ∪
    (dec.r₂ i₁).support ∪ (⋃ i₂' : {x : (dec.r₂ i₁).Outlet // x ≠ i₂}, (dec.h₂ i₁ i₂'.1).support) ∪
    (dec.r₃ i₁ i₂).support ∪ (⋃ i₃' : {x : (dec.r₃ i₁ i₂).Outlet // x ≠ i₃}, (dec.h₃ i₁ i₂ i₃'.1).support) ∪
    (dec.r₄ i₁ i₂ i₃).support ∪ (⋃ i₄' : {x : (dec.r₄ i₁ i₂ i₃).Outlet // x ≠ i₄}, (dec.h₄ i₁ i₂ i₃ i₄'.1).support) ∪
    (dec.r₅ i₁ i₂ i₃ i₄).support ∪ (⋃ i₅' : {x : (dec.r₅ i₁ i₂ i₃ i₄).Outlet // x ≠ i₅}, (dec.h₅ i₁ i₂ i₃ i₄ i₅'.1).support) ∪
    T6.L
  have hKrest_sub : T6.tower.support ∪ T6.L ⊆ r₆.support ∪ K_rest_c := by
    rintro x (hxT | hxL)
    · rw [dec.eq₁] at hxT
      rcases hxT with h1 | h1c
      · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))))))))
      · rcases mem_iUnion.mp h1c with ⟨j₁, hj₁⟩
        by_cases h1e : j₁ = i₁
        · subst h1e; rw [dec.eq₂ i₁] at hj₁
          rcases hj₁ with h2 | h2c
          · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2)))))))))
          · rcases mem_iUnion.mp h2c with ⟨j₂, hj₂⟩
            by_cases h2e : j₂ = i₂
            · subst h2e; rw [dec.eq₃ i₁ i₂] at hj₂
              rcases hj₂ with h3 | h3c
              · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3)))))))
              · rcases mem_iUnion.mp h3c with ⟨j₃, hj₃⟩
                by_cases h3e : j₃ = i₃
                · subst h3e; rw [dec.eq₄ i₁ i₂ i₃] at hj₃
                  rcases hj₃ with h4 | h4c
                  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h4)))))
                  · rcases mem_iUnion.mp h4c with ⟨j₄, hj₄⟩
                    by_cases h4e : j₄ = i₄
                    · subst h4e; rw [dec.eq₅ i₁ i₂ i₃ i₄] at hj₄
                      rcases hj₄ with h5 | h5c
                      · exact Or.inr (Or.inl (Or.inl (Or.inr h5)))
                      · rcases mem_iUnion.mp h5c with ⟨j₅, hj₅⟩
                        by_cases h5e : j₅ = i₅
                        · subst h5e; rw [dec.eq₆ i₁ i₂ i₃ i₄ i₅] at hj₅
                          rcases hj₅ with h6 | h6c
                          · exact Or.inl h6
                          · rcases mem_iUnion.mp h6c with ⟨j₆, hj₆⟩
                            have hsub6 : (dec.h₆ i₁ i₂ i₃ i₄ i₅ j₆).support ⊆ r₆.support := by
                              rw [dec.leaf₆ i₁ i₂ i₃ i₄ i₅ j₆, Tower.support]
                              exact ((ha₆.entry j₆).framedCircle_image_eq ▸ (r₆.tips j₆).trans r₆.nostrict)
                            exact Or.inl (hsub6 hj₆)
                        · exact Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j₅, h5e⟩, hj₅⟩)))
                    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j₄, h4e⟩, hj₄⟩)))))
                · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j₃, h3e⟩, hj₃⟩)))))))
            · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j₂, h2e⟩, hj₂⟩)))))))))
        · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j₁, h1e⟩, hj₁⟩)))))))))))
    · exact Or.inr (Or.inr hxL)
  have hKrest_cpt : IsCompact K_rest_c := by
    let _ : Finite dec.r₁.Outlet := inferInstance
    let _ : Finite (dec.r₂ i₁).Outlet := inferInstance
    let _ : Finite (dec.r₃ i₁ i₂).Outlet := inferInstance
    let _ : Finite (dec.r₄ i₁ i₂ i₃).Outlet := inferInstance
    let _ : Finite (dec.r₅ i₁ i₂ i₃ i₄).Outlet := inferInstance
    dsimp only [K_rest_c]
    exact ((((((((((dec.r₁.compact_support.union
      (isCompact_iUnion fun j : {x : dec.r₁.Outlet // x ≠ i₁} => (dec.h₁ j.1).compact_support)).union
      (dec.r₂ i₁).compact_support).union
      (isCompact_iUnion fun j : {x : (dec.r₂ i₁).Outlet // x ≠ i₂} => (dec.h₂ i₁ j.1).compact_support)).union
      (dec.r₃ i₁ i₂).compact_support).union
      (isCompact_iUnion fun j : {x : (dec.r₃ i₁ i₂).Outlet // x ≠ i₃} => (dec.h₃ i₁ i₂ j.1).compact_support)).union
      (dec.r₄ i₁ i₂ i₃).compact_support).union
      (isCompact_iUnion fun j : {x : (dec.r₄ i₁ i₂ i₃).Outlet // x ≠ i₄} => (dec.h₄ i₁ i₂ i₃ j.1).compact_support)).union
      (dec.r₅ i₁ i₂ i₃ i₄).compact_support).union
      (isCompact_iUnion fun j : {x : (dec.r₅ i₁ i₂ i₃ i₄).Outlet // x ≠ i₅} => (dec.h₅ i₁ i₂ i₃ i₄ j.1).compact_support)).union
      T6.compactL)
  have hKrest_W : K_rest_c ⊆ T6.W := by
    have hT : T6.tower.support ⊆ T6.W := subset_union_left.trans T6.base_sub
    have h1 : (dec.h₁ i₁).support ⊆ T6.W := (congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁).trans hT
    have h2 : (dec.h₂ i₁ i₂).support ⊆ T6.W := (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset _ i₂).trans h1
    have h3 : (dec.h₃ i₁ i₂ i₃).support ⊆ T6.W := (congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.child_subset _ i₃).trans h2
    have h4 : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ T6.W := (congrArg Tower.support (dec.eq₄ i₁ i₂ i₃) ▸ Tower.child_subset _ i₄).trans h3
    refine union_subset (union_subset (union_subset (union_subset (union_subset
      (union_subset (union_subset (union_subset (union_subset (union_subset
        ((congrArg Tower.support dec.eq₁ ▸ Tower.stage _).trans hT)
        (iUnion_subset fun j => (congrArg Tower.support dec.eq₁ ▸ Tower.child_subset _ j.1).trans hT))
        ((congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.stage _).trans h1))
        (iUnion_subset fun j => (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset _ j.1).trans h1))
        ((congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.stage _).trans h2))
        (iUnion_subset fun j => (congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.child_subset _ j.1).trans h2))
        ((congrArg Tower.support (dec.eq₄ i₁ i₂ i₃) ▸ Tower.stage _).trans h3))
        (iUnion_subset fun j => (congrArg Tower.support (dec.eq₄ i₁ i₂ i₃) ▸ Tower.child_subset _ j.1).trans h3))
        ((congrArg Tower.support (dec.eq₅ i₁ i₂ i₃ i₄) ▸ Tower.stage _).trans h4))
        (iUnion_subset fun j => (congrArg Tower.support (dec.eq₅ i₁ i₂ i₃ i₄) ▸ Tower.child_subset _ j.1).trans h4))
      (subset_union_right.trans T6.base_sub)
  have hg_disj_Krest : Disjoint (T6.Φ '' g.support) (T6.Φ '' K_rest_c ∪ range T6.collar.collarMap) := by
    have hg_h1 : g.support ⊆ (dec.h₁ i₁).support := (hg_surf.trans r₆.body).trans hr6_sub_h1
    have hcol_disj : Disjoint (T6.Φ '' g.support) (range T6.collar.collarMap) :=
      ((hCol dec i₁).mono (subset_union_left) (image_mono hg_h1)).symm
    have hL_disj : Disjoint (T6.Φ '' g.support) (T6.Φ '' T6.L) :=
      ((hCol dec i₁).mono (subset_union_right) (image_mono hg_h1)).symm
    have hg_disj_c : Disjoint g.support (K_rest_c \ T6.L) := by
      rw [Set.disjoint_left]; intro x hxg ⟨hxK, hxnl⟩
      rcases hxK with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
      · exact Set.disjoint_left.mp (ha₁.interior_disjoint i₁) (hg_h1int hxg) h
      · rcases mem_iUnion.mp h with ⟨⟨j, hj⟩, hxj⟩
        exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint hj.symm) (hg_h1int hxg) hxj
      · exact Set.disjoint_left.mp (ha₂.interior_disjoint i₂) (hg_h2int hxg) h
      · rcases mem_iUnion.mp h with ⟨⟨j, hj⟩, hxj⟩
        exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint hj.symm) (hg_h2int hxg) hxj
      · exact Set.disjoint_left.mp (ha₃.interior_disjoint i₃) (hg_h3int hxg) h
      · rcases mem_iUnion.mp h with ⟨⟨j, hj⟩, hxj⟩
        exact Set.disjoint_left.mp (ha₃.sibling_interior_disjoint hj.symm) (hg_h3int hxg) hxj
      · exact Set.disjoint_left.mp (ha₄.interior_disjoint i₄) (hg_h4int hxg) h
      · rcases mem_iUnion.mp h with ⟨⟨j, hj⟩, hxj⟩
        exact Set.disjoint_left.mp (ha₄.sibling_interior_disjoint hj.symm) (hg_h4int hxg) hxj
      · exact Set.disjoint_left.mp (ha₅.interior_disjoint i₅) (hg_h5int hxg) h
      · rcases mem_iUnion.mp h with ⟨⟨j, hj⟩, hxj⟩
        exact Set.disjoint_left.mp (ha₅.sibling_interior_disjoint hj.symm) (hg_h5int hxg) hxj
      · exact hxnl h
    refine Disjoint.union_right ?_ hcol_disj
    rw [Set.disjoint_left]; rintro _ ⟨x, hxg, rfl⟩ ⟨y, hyK, hyEq⟩
    by_cases hyL : y ∈ T6.L
    · exact Set.disjoint_left.mp hL_disj ⟨x, hxg, rfl⟩ ⟨y, hyL, hyEq⟩
    · have hxy := T6.injective (hr6_W (r₆.body (hg_surf hxg))) (hKrest_W hyK) hyEq.symm
      exact Set.disjoint_left.mp hg_disj_c hxg ⟨hxy ▸ hyK, hxy ▸ hyL⟩
  have hKrestM_cl : IsClosed (T6.Φ '' K_rest_c ∪ range T6.collar.collarMap) := by
    have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
        IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
    exact ((hKrest_cpt.image_of_continuousOn (T6.smooth.continuousOn.mono hKrest_W)).union
      (isCompact_range T6.collar.isEmbedding.continuous)).isClosed
  obtain ⟨e_r, U_surf, ρ_tube, V_supp, _, he_eq, _, hU_sub, hρ_pos, htube_sub,
    hVsupp_o, hSurf_Vsupp, _, hVsupp_re⟩ :=
    p1bStep3_p181s3_stage6_nonnegRe_nbhd r₆ T6.openW hr6_W
  obtain ⟨V_c, hVc_nhds, hVc_eq⟩ := Filter.eventually_iff_exists_mem.mp hcol
  obtain ⟨V_c', hVc'_o, hatt_Vc', hVc'_sub⟩ := _root_.mem_nhdsSet_iff_exists.mp hVc_nhds
  obtain ⟨H_g, hHg_o, hatt_Hg, hHg_dif⟩ := g.diffeoOn.extends_to_open isCompact_attachingCircle
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  let W_ok : Set complexTwoSpace :=
    V_c' ∩ (H_g ∩ g.chart ⁻¹' (V_supp ∩ (T6.W ∩ T6.Φ ⁻¹' (T6.Φ '' K_rest_c ∪ range T6.collar.collarMap)ᶜ)))
  have hWok_o : IsOpen W_ok :=
    hVc'_o.inter (hHg_dif.cont.isOpen_inter_preimage hHg_o
      (hVsupp_o.inter (T6.smooth.continuousOn.isOpen_inter_preimage T6.openW hKrestM_cl.isOpen_compl)))
  have hatt_Wok : attachingCircle ⊆ W_ok := fun w hw =>
    ⟨hatt_Vc' hw, hatt_Hg hw, hSurf_Vsupp (hg_surf ⟨w, hw, rfl⟩),
      hr6_W (r₆.body (hg_surf ⟨w, hw, rfl⟩)),
      Set.disjoint_left.mp hg_disj_Krest ⟨_, ⟨w, hw, rfl⟩, rfl⟩⟩
  obtain ⟨δ_c, hδc0, hδc_th⟩ := isCompact_attachingCircle.exists_thickening_subset_open hWok_o hatt_Wok
  let δ₁ : ℝ := min (min (δ_c / 4) (ρ_tube / 4)) (min (δ_pt / 4) (1 / 4))
  have hδ₁0 : 0 < δ₁ := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by norm_num))
  have hδ₁_c : δ₁ ≤ δ_c / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₁_tube : δ₁ ≤ ρ_tube / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₁_pt : δ₁ ≤ δ_pt / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₁_4 : δ₁ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have ho_sec : o.1.2 = .second := by
    rcases o.2 with h1 | h2
    · exact absurd h1 (by decide)
    · exact h2
  have hrot1 : r₆.surface.outletRotation o.1 = 1 := r₆.freeFactorUntwisted o.1 o.2
  -- On the outer collar `1 - δ₁ < ‖u‖ < 1`, `‖v‖ < δ₁`, `extMap (u, v) ∉ T6.baseCarrier`!
  have hOuter_avoid : ∀ (u : ClosedD2) (v : ClosedD2), 1 - δ₁ < ‖(u : Euc2)‖ → ‖(u : Euc2)‖ < 1 →
      ‖(v : Euc2)‖ < δ₁ → G.disc.disc.extMap (euc2ProdToEuc4 (u.1, v.1)) ∉ T6.baseCarrier := by
    intro u v hu_lo hu_hi hv_lt hbase
    let z : ℂ := complexToEuc2CLE_A8.symm u.1
    let w : ℂ := complexToEuc2CLE_A8.symm v.1
    have hz_norm : ‖z‖ = ‖(u : Euc2)‖ := complexToEuc2CLE_A8_symm_norm u.1
    have hw_norm : ‖w‖ = ‖(v : Euc2)‖ := complexToEuc2CLE_A8_symm_norm v.1
    have hzw_in : (z, w) ∈ W_ok := hδc_th (Metric.mem_thickening_iff.mpr
      ⟨((radialDirection z).val, 0), attachingCircle_iff.mpr ⟨unitSphere.unit _, rfl⟩, by
        rw [Prod.dist_eq, dist_zero_right, dist_eq_norm]
        have hsub : z - (radialDirection z).val = (‖z‖ - 1) • (radialDirection z).val := by
          rw [sub_smul, one_smul, scale_radialDirection]
        rw [hsub, norm_smul, Real.norm_eq_abs, unitSphere.unit _, mul_one,
          abs_of_nonpos (by linarith : ‖z‖ - 1 ≤ 0)]
        exact max_lt (by linarith) (by linarith)⟩)
    have heq_col : G.disc.disc.extMap (euc2ProdToEuc4 (u.1, v.1)) = T6.Φ (g.chart (z, w)) := by
      have h1 := hVc_eq (z, w) (hVc'_sub hzw_in.1)
      have h2 : complexTwoToEuc4CLE_A8 (z, w) = euc2ProdToEuc4 (u.1, v.1) := by
        simp [z, w, complexTwoToEuc4CLE_A8_apply]
      rw [← h2]; exact h1.symm
    rw [heq_col] at hbase
    rcases hbase with ⟨y, hyTL, hyEq⟩ | hcol_m
    · rcases hKrest_sub hyTL with hy_r6 | hy_rest
      · have hgy_eq : g.chart (z, w) = y := T6.injective hzw_in.2.2.2.1 (hr6_W hy_r6) hyEq.symm
        have hre_ge : 0 ≤ (e_r.symm (g.chart (z, w))).2.re :=
          hVsupp_re (g.chart (z, w)) hzw_in.2.2.1 (hgy_eq ▸ hy_r6)
        have hg_ch : g.chart (z, w) = r₆.surface.chart (r₆.surface.sites.torusInclusion o.1.1.1
            (o.1.2.outletCoordinates (z, w)).1, (o.1.2.outletCoordinates (z, w)).2) := by
          change (r₆.surface.outgoingBoundary o.1).chart (z, w) = _
          rw [FramedSurface.outgoingBoundary_eq, hrot1]
          simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq]; rfl
        have hpt_in : (o.1.2.outletCoordinates (z, w)).1 ∈ puncturedTorus := by
          have hwre : |w.re| < δ_pt := by
            have := Complex.abs_re_le_norm w; linarith
          exact hδpt o.1.2 (radialDirection z) w.re hwre
        have hs_surf : r₆.surface.sites.torusInclusion o.1.1.1 (o.1.2.outletCoordinates (z, w)).1 ∈
            r₆.surface.sites.surface := r₆.surface.sites.torus_mem_surface o.1.1.2 _ hpt_in
        have hwn_lt : ‖(o.1.2.outletCoordinates (z, w)).2‖ < ρ_tube := by
          have h1 : ‖toComplex (o.1.2.signedDistance (1 - ‖z‖)) w.im‖ ≤
              |o.1.2.signedDistance (1 - ‖z‖)| + |w.im| := by
            have hsq : ‖toComplex (o.1.2.signedDistance (1 - ‖z‖)) w.im‖ ^ 2 ≤
                (|o.1.2.signedDistance (1 - ‖z‖)| + |w.im|) ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp
              nlinarith [sq_abs (o.1.2.signedDistance (1 - ‖z‖)), sq_abs w.im,
                abs_nonneg (o.1.2.signedDistance (1 - ‖z‖)), abs_nonneg w.im]
            nlinarith [norm_nonneg (toComplex (o.1.2.signedDistance (1 - ‖z‖)) w.im),
              abs_nonneg (o.1.2.signedDistance (1 - ‖z‖)), abs_nonneg w.im]
          have hsd : |o.1.2.signedDistance (1 - ‖z‖)| = 1 - ‖z‖ := by
            rw [ho_sec, TorusFactor.signedDistance, abs_neg, abs_of_nonneg (by linarith)]
          have hwim : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
          change ‖toComplex (o.1.2.signedDistance (1 - ‖z‖)) w.im‖ < ρ_tube
          linarith
        have hsrc : (r₆.surface.sites.torusInclusion o.1.1.1 (o.1.2.outletCoordinates (z, w)).1,
            (o.1.2.outletCoordinates (z, w)).2) ∈ e_r.source :=
          (htube_sub ⟨hU_sub hs_surf, mem_ball_zero_iff.mpr hwn_lt⟩).1
        rw [hg_ch, ← congrFun he_eq, e_r.left_inv hsrc] at hre_ge
        simp only [TorusFactor.outletCoordinates, toComplex_re, ho_sec, TorusFactor.signedDistance] at hre_ge
        linarith
      · exact hzw_in.2.2.2.2 (Or.inl ⟨y, hy_rest, hyEq⟩)
    · exact hzw_in.2.2.2.2 (Or.inr hcol_m)
  -- On compact inner disk `‖u‖ ≤ 1 - δ₁`, `p1bStep3_compact_avoid_closed` gives `δ₂ > 0`!
  let B_in : Set ClosedD2 := {u : ClosedD2 | ‖(u : Euc2)‖ ≤ 1 - δ₁}
  have : CompactSpace B_in := isCompact_iff_compactSpace.mp
    (isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact
  obtain ⟨δ₂, hδ₂0, hδ₂_avoid⟩ := p1bStep3_compact_avoid_closed
    (F := fun zv : B_in × Euc2 => G.disc.disc.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
    (G.disc.disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)))
    (p1bStep3_t6_baseCarrier_isCompact T6).isClosed
    (fun u => hopen u.1.1 (lt_of_le_of_lt u.2 (by linarith)))
  obtain ⟨G', hG'_rad, hG'_rng, _, hG'_cm, hG'_core⟩ :=
    p1bStep3_p181s3_outletDisk_compressNormal_radius G (lt_min hδ₁0 hδ₂0)
  refine ⟨G', hG'_rng, ?_, hG'_cm, hG'_core⟩
  rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hbase
  obtain ⟨v', hv'_lt, hEq⟩ := hG'_rad p
  rw [hEq, ← G.disc.disc.extMap_eq (p.1, v')] at hbase
  have hp_lt1 : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
  by_cases hlo : 1 - δ₁ < ‖(p.1 : Euc2)‖
  · exact hOuter_avoid p.1 v' hlo hp_lt1 (lt_of_lt_of_le hv'_lt (min_le_left _ _)) hbase
  · push Not at hlo
    exact hδ₂_avoid ⟨p.1, hlo⟩ v'.1 (lt_of_lt_of_le hv'_lt (min_le_right _ _)) hbase

end OpenBaseDisjBase

end SmoothNormalClamp

/-! ## Section 3 — Globally Pairwise-Disjoint Compact-Closure Open Rooms `V_pos_full` -/

section Step2PosRooms

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Global index type of all `(+)`-side terminals of `P2.T6₂`. -/
abbrev P1BStep3P181S3PosIdx (P2 : P1BStep3Prop181Step2Data D H5) : Type :=
  Σ k : OG.κ, {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true}

/-- Global index type of all `(-)`-side terminals of `P2.T6₂`. -/
abbrev P1BStep3P181S3NegIdx (P2 : P1BStep3Prop181Step2Data D H5) : Type :=
  Σ k : OG.κ, {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false}

lemma p1bStep3_p181s3_negIdx_countable (P2 : P1BStep3Prop181Step2Data D H5) :
    Countable (P1BStep3P181S3NegIdx P2) := by
  have : Countable OG.κ := p1bStep3_t6_kappa_countable P2.T6₂
  have : ∀ k : OG.κ, Countable {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false} :=
    fun _ => inferInstance
  infer_instance

lemma p1bStep3_p181s3_posIdx_countable (P2 : P1BStep3Prop181Step2Data D H5) :
    Countable (P1BStep3P181S3PosIdx P2) := by
  have : Countable OG.κ := p1bStep3_t6_kappa_countable P2.T6₂
  have : ∀ k : OG.κ, Countable {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true} :=
    fun _ => inferInstance
  infer_instance

lemma p1bStep3_p181s3_foreignBase_isClosed (T6 : ∀ k, P1BDirectRerootedSixLevel D H5.U k)
    (k : OG.κ) :
    IsClosed (⋃ l : {l : OG.κ // l ≠ k}, (T6 l.1).baseCarrier) := by
  have hBase_lf : LocallyFinite (fun l : OG.κ => (T6 l).baseCarrier) :=
    p1bStep3_t6_baseCarrier_locallyFinite T6
  have hlf : LocallyFinite (fun l : {l : OG.κ // l ≠ k} => (T6 l.1).baseCarrier) := fun x => by
    obtain ⟨U, hUx, hfin⟩ := hBase_lf x
    exact ⟨U, hUx, (hfin.preimage Subtype.val_injective.injOn).subset fun _ h => h⟩
  exact hlf.isClosed_iUnion fun l => (p1bStep3_t6_baseCarrier_isCompact (T6 l.1)).isClosed

lemma p1bStep3_p181s3_negCores_locallyFinite (P2 : P1BStep3Prop181Step2Data D H5) :
    LocallyFinite (fun b : P1BStep3P181S3NegIdx P2 => range (P2.G7_neg b.1 b.2).disc.disc.core) :=
  p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (m_eps := 12) (m_del := 40) (by omega) (by omega)
    (fun k t => range (P2.G7_neg k t).disc.disc.core) P2.G7_neg_mixed

lemma p1bStep3_p181s3_negCores_isClosed_iUnion (P2 : P1BStep3Prop181Step2Data D H5) :
    IsClosed (⋃ b : P1BStep3P181S3NegIdx P2, range (P2.G7_neg b.1 b.2).disc.disc.core) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact (p1bStep3_p181s3_negCores_locallyFinite P2).isClosed_iUnion fun b =>
    (isCompact_range (P2.G7_neg b.1 b.2).disc.disc.core.continuous).isClosed

/-- **Globally Pairwise-Disjoint Compact-Closure Open Rooms `V_pos_full` around `P2.G7_pos₂`**. -/
theorem p1bStep3_p181s3_build_pos_rooms (P2 : P1BStep3Prop181Step2Data D H5) :
    ∃ V_pos_full : P1BStep3P181S3PosIdx P2 → Set M,
      (∀ a, IsOpen (V_pos_full a)) ∧
      (∀ a, IsCompact (closure (V_pos_full a))) ∧
      (∀ a, (P2.G7_pos₂ a.1 a.2).grope.carrier ⊆ V_pos_full a) ∧
      (∀ a, closure (V_pos_full a) ⊆ p1bStep3_p181s3_mixedRoom P2.T6₂ a.1 3 10) ∧
      Pairwise (fun a b : P1BStep3P181S3PosIdx P2 =>
        Disjoint (closure (V_pos_full a)) (closure (V_pos_full b))) ∧
      (∀ a, Disjoint (closure (V_pos_full a)) OG.obstacleWExt) ∧
      (∀ a l, l ≠ a.1 → Disjoint (closure (V_pos_full a)) (P2.T6₂ l).baseCarrier) ∧
      (∀ a (b : P1BStep3P181S3NegIdx P2),
        Disjoint (closure (V_pos_full a)) (range (P2.G7_neg b.1 b.2).disc.disc.core)) ∧
      LocallyFinite (fun a => closure (V_pos_full a)) ∧
      IsClosed (⋃ a : P1BStep3P181S3PosIdx P2, closure (V_pos_full a)) := by
  classical
  let PosI := P1BStep3P181S3PosIdx P2
  let NegI := P1BStep3P181S3NegIdx P2
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hPos_cpt : ∀ a : PosI, IsCompact (P2.G7_pos₂ a.1 a.2).grope.carrier := fun a =>
    (SmoothModelGrope4D.isCompact_bodyCarrier (P2.G7_pos₂ a.1 a.2).grope).union
      (SmoothModelGrope4D.isCompact_capsCarrier (P2.G7_pos₂ a.1 a.2).grope)
  have hPos_pw : Pairwise fun a b : PosI =>
      Disjoint (P2.G7_pos₂ a.1 a.2).grope.carrier (P2.G7_pos₂ b.1 b.2).grope.carrier := by
    rintro ⟨k, t⟩ ⟨l, s⟩ hne
    by_cases hkl : k = l
    · subst hkl; exact P2.G7_pos_pw_same k (fun h => hne (by subst h; rfl))
    · exact P2.G7_pos_pw_cross k l hkl t s
  have hPos_lf : LocallyFinite (fun a : PosI => (P2.G7_pos₂ a.1 a.2).grope.carrier) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (m_eps := 3) (m_del := 10) (by omega) (by omega)
      (fun k t => (P2.G7_pos₂ k t).grope.carrier) P2.G7_pos_mixed
  obtain ⟨V0, hV0_o, hV0_sub, hV0_pw⟩ :=
    p1bStep3_lf_compact_disjoint_open_nbhds
      (fun a : PosI => (P2.G7_pos₂ a.1 a.2).grope.carrier) hPos_cpt hPos_pw hPos_lf
  have hNegU_cl : IsClosed (⋃ b : NegI, range (P2.G7_neg b.1 b.2).disc.disc.core) :=
    p1bStep3_p181s3_negCores_isClosed_iUnion P2
  let W_room (a : PosI) : Set M :=
    V0 a ∩ OG.obstacleWExtᶜ ∩
      (⋃ l : {l : OG.κ // l ≠ a.1}, (P2.T6₂ l.1).baseCarrier)ᶜ ∩
      (⋃ b : NegI, range (P2.G7_neg b.1 b.2).disc.disc.core)ᶜ ∩
      p1bStep3_p181s3_mixedRoom P2.T6₂ a.1 3 10
  have hW_open (a : PosI) : IsOpen (W_room a) :=
    ((((hV0_o a).inter OG.isClosed_obstacleWExt.isOpen_compl).inter
      (p1bStep3_p181s3_foreignBase_isClosed P2.T6₂ a.1).isOpen_compl).inter
      hNegU_cl.isOpen_compl).inter
      (p1bStep3_p181s3_mixedRoom_isOpen P2.T6₂ a.1 (Or.inl (by omega)))
  have hW_sub (a : PosI) : (P2.G7_pos₂ a.1 a.2).grope.carrier ⊆ W_room a := fun x hx =>
    ⟨⟨⟨⟨hV0_sub a hx, Set.disjoint_left.mp (P2.G7_pos₂ a.1 a.2).obs_clear hx⟩,
      fun hfb => by
        rcases mem_iUnion.mp hfb with ⟨⟨l, hlk⟩, hxl⟩
        exact Set.disjoint_left.mp (P2.G7_pos_foreign_base a.1 a.2 l hlk.symm) hx hxl⟩,
      fun hng => by
        rcases mem_iUnion.mp hng with ⟨b, hxb⟩
        exact Set.disjoint_left.mp (P2.G7_neg_disj_G7_pos b.1 b.2 a.1 a.2) hxb hx⟩,
      P2.G7_pos_mixed a.1 a.2 x hx⟩
  choose V_pos_full hV_open hV_car hV_cl_sub hV_cl_cpt using fun a : PosI =>
    exists_open_between_and_isCompact_closure (hPos_cpt a) (hW_open a) (hW_sub a)
  have hV_cl_lf : LocallyFinite (fun a : PosI => closure (V_pos_full a)) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (m_eps := 3) (m_del := 10) (by omega) (by omega)
      (fun k t => closure (V_pos_full ⟨k, t⟩)) (fun k t _ hx => (hV_cl_sub ⟨k, t⟩ hx).2)
  refine ⟨V_pos_full, hV_open, hV_cl_cpt, hV_car, fun a _ hx => (hV_cl_sub a hx).2,
    fun a b hab => (hV0_pw hab).mono (fun _ hx => (hV_cl_sub a hx).1.1.1.1) (fun _ hx => (hV_cl_sub b hx).1.1.1.1),
    fun a => Set.disjoint_left.mpr fun _ hx hobs => (hV_cl_sub a hx).1.1.1.2 hobs,
    fun a l hne => Set.disjoint_left.mpr fun _ hx hxl =>
      (hV_cl_sub a hx).1.1.2 (mem_iUnion.mpr ⟨⟨l, hne⟩, hxl⟩),
    fun a b => Set.disjoint_left.mpr fun _ hx hxb =>
      (hV_cl_sub a hx).1.2 (mem_iUnion.mpr ⟨b, hxb⟩),
    hV_cl_lf, hV_cl_lf.isClosed_iUnion fun a => isClosed_closure⟩

end Step2PosRooms

/-! ## Section 4 — Global Mutual General Position of `P2.G7_neg` (`G7_neg_gp`) -/

section Step2NegGlobalGenPos

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

private lemma p1bStep3_p181s3_neg_core_disj_other_bdy
    (P2 : P1BStep3Prop181Step2Data D H5)
    {a b : P1BStep3P181S3NegIdx P2} (hne : a ≠ b)
    (F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((P2.T6₂ a.1).tower.terminalBoundary a.2.1) (P2.T6₂ a.1).Φ
      ((P2.T6₂ a.1).D_o a.2.1) ((P2.T6₂ a.1).U_mod a.2.1))
    (hopen : ∀ u : Euc2, ‖u‖ < 1 →
      F.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ a.1).baseCarrier)
    (hfor : ∀ l, a.1 ≠ l → Disjoint (range F.disc.disc.core) (P2.T6₂ l).baseCarrier) :
    Disjoint (range F.disc.disc.core)
      ((P2.T6₂ b.1).Φ '' ((P2.T6₂ b.1).tower.terminalBoundary b.2.1).support) := by
  have hSb_base : (P2.T6₂ b.1).Φ '' ((P2.T6₂ b.1).tower.terminalBoundary b.2.1).support ⊆
      (P2.T6₂ b.1).baseCarrier :=
    (image_mono ((P2.T6₂ b.1).tower.outlet_subset b.2.1 |>.trans subset_union_left)).trans subset_union_left
  by_cases hk : a.1 = b.1
  · rcases a with ⟨k, ⟨t₁, ht₁⟩⟩; rcases b with ⟨l, ⟨t₂, ht₂⟩⟩; dsimp only at hk; subst hk
    have ht : t₁ ≠ t₂ := fun h => hne (by subst h; rfl)
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hSb
    by_cases hu : ‖(u : Euc2)‖ < 1
    · have hcore : F.disc.disc.core u = F.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
        (F.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      exact hopen u.1 hu (hcore ▸ hSb_base hSb)
    · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      have hSa : F.disc.disc.core u ∈ (P2.T6₂ k).Φ '' ((P2.T6₂ k).tower.terminalBoundary t₁).support := by
        rw [← p1bStep3_outletDisk_core_bdy_eq F]; exact ⟨u, hu1, rfl⟩
      rcases hSa with ⟨x, hx, hxEq⟩; rcases hSb with ⟨y, hy, hyEq⟩
      have hxW : x ∈ (P2.T6₂ k).W := (P2.T6₂ k).base_sub (Or.inl ((P2.T6₂ k).tower.outlet_subset t₁ hx))
      have hyW : y ∈ (P2.T6₂ k).W := (P2.T6₂ k).base_sub (Or.inl ((P2.T6₂ k).tower.outlet_subset t₂ hy))
      have hxy := (P2.T6₂ k).injective hxW hyW (hxEq.trans hyEq.symm)
      exact Set.disjoint_left.mp
        (p1bStep3_terminalBoundary_pw (P2.T6₂ k).admissible (P2.T6₂ k).levels (P2.T6₂ k).uncapped_nonempty ht)
        hx (hxy ▸ hy)
  · exact (hfor b.1 hk).mono_right hSb_base

private structure P181S3NegGPState
    (P2 : P1BStep3Prop181Step2Data D H5)
    (G0 : ∀ a : P1BStep3P181S3NegIdx P2,
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((P2.T6₂ a.1).tower.terminalBoundary a.2.1) (P2.T6₂ a.1).Φ
        ((P2.T6₂ a.1).D_o a.2.1) ((P2.T6₂ a.1).U_mod a.2.1))
    (R ρ : P1BStep3P181S3NegIdx P2 → ℝ)
    (hρ0 : ∀ a, 0 < ρ a) (hρ1 : ∀ a, ρ a ≤ 1)
    (enum : P1BStep3P181S3NegIdx P2 → ℕ) (n : ℕ) where
  disc : ∀ a : P1BStep3P181S3NegIdx P2, CInfFramedDisc (G0 a).b
  sub : ∀ a, range (disc a).framing ⊆ range (G0 a).disc.disc.framing
  thin_sub : ∀ a, range (p1bStep3_thinDisc (disc a) (hρ0 a) (hρ1 a)).framing ⊆
    range (p1bStep3_thinDisc (G0 a).disc.disc (hρ0 a) (hρ1 a)).framing
  openB_sub : ∀ a, (disc a).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
    (G0 a).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
  ext_eq : ∀ a (u v : Euc2), R a ≤ ‖u‖ →
    (disc a).extMap (euc2ProdToEuc4 (u, v)) = (G0 a).disc.disc.extMap (euc2ProdToEuc4 (u, v))
  bij : ∀ a (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((disc a).extMap (handleToEuc4 p)) ∘ (disc a).extMap) (handleToEuc4 p))
  self_central : ∀ a (x y : ClosedD2), x ≠ y → (disc a).core x = (disc a).core y →
    ‖x.1‖ < R a ∧ ‖y.1‖ < R a
  self_tr : ∀ a (x y : ClosedD2), x ≠ y → (disc a).core x = (disc a).core y →
    manifoldTransverseSign4D P.orient (discCoreMap4D (disc a)) (discCoreMap4D (disc a)) x.1 y.1 ≠ 0
  balanced : ∀ a, discSelfInterSignSum P.orient (disc a) = 0
  self_no3 : ∀ a (x₁ x₂ x₃ : ClosedD2), x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
    (disc a).core x₁ = (disc a).core x₂ → (disc a).core x₁ ≠ (disc a).core x₃
  pair_tr : ∀ a b, enum a < n → enum b < n → a ≠ b → ∀ x y : ClosedD2,
    (disc a).core x = (disc b).core y →
    manifoldTransverseSign4D P.orient (discCoreMap4D (disc a)) (discCoreMap4D (disc b)) x.1 y.1 ≠ 0
  no_triple : ∀ a b c (x y z : ClosedD2),
    enum a < n → enum b < n → enum c < n →
    (a, x) ≠ (b, y) → (a, x) ≠ (c, z) → (b, y) ≠ (c, z) →
    (disc a).core x = (disc b).core y → (disc a).core x ≠ (disc c).core z
  init_ge : ∀ a, n ≤ enum a → disc a = (G0 a).disc.disc

set_option maxHeartbeats 2400000 in
/-- **Global Mutual General Position of `P2.G7_neg` (`p1bStep3_p181s3_neg_global_genPos`)**:
Compresses and perturbs `P2.G7_neg` into a globally mutually transverse, finite-DP, triple-free
family `G7_neg_gp` of balanced `SwarmLevel4OutletDisk`s preserving `open_own`, `foreign_base`,
`obs_clear`, `Z_pos`-disjointness, and the exact `(12, 40)` mixed-chain radius! -/
theorem p1bStep3_p181s3_neg_global_genPos
    (P2 : P1BStep3Prop181Step2Data D H5)
    {Z_pos : Set M} (hZpos_cl : IsClosed Z_pos)
    (hZpos_disj : ∀ b : P1BStep3P181S3NegIdx P2,
      Disjoint (range (P2.G7_neg b.1 b.2).disc.disc.core) Z_pos) :
    ∃ G7_neg_gp : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false}),
        SwarmLevel4OutletDisk P.orient OG.obstacleWExt
          ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ
          ((P2.T6₂ k).D_o t.1) ((P2.T6₂ k).U_mod t.1),
      (∀ k t (u : Euc2), ‖u‖ < 1 →
        (G7_neg_gp k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ k).baseCarrier) ∧
      (∀ k t l, k ≠ l → Disjoint (range (G7_neg_gp k t).disc.disc.framing) (P2.T6₂ l).baseCarrier) ∧
      (∀ k t, Disjoint (range (G7_neg_gp k t).disc.disc.framing) OG.obstacleWExt) ∧
      (∀ k t, Disjoint (range (G7_neg_gp k t).disc.disc.framing) Z_pos) ∧
      (∀ k t, range (G7_neg_gp k t).disc.disc.framing ⊆ p1bStep3_p181s3_mixedRoom P2.T6₂ k 12 40) ∧
      (∀ (a b : P1BStep3P181S3NegIdx P2) (x y : ClosedD2),
        (a, x) ≠ (b, y) → (G7_neg_gp a.1 a.2).disc.disc.core x = (G7_neg_gp b.1 b.2).disc.disc.core y →
        ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
        manifoldTransverseSign4D P.orient
          (discCoreMap4D (G7_neg_gp a.1 a.2).disc.disc)
          (discCoreMap4D (G7_neg_gp b.1 b.2).disc.disc) x.1 y.1 ≠ 0) ∧
      (∀ (a b : P1BStep3P181S3NegIdx P2),
        {p : ClosedD2 × ClosedD2 | (a, p.1) ≠ (b, p.2) ∧
          (G7_neg_gp a.1 a.2).disc.disc.core p.1 = (G7_neg_gp b.1 b.2).disc.disc.core p.2}.Finite) ∧
      (∀ (a b c : P1BStep3P181S3NegIdx P2) (x y z : ClosedD2),
        (a, x) ≠ (b, y) → (a, x) ≠ (c, z) → (b, y) ≠ (c, z) →
        (G7_neg_gp a.1 a.2).disc.disc.core x = (G7_neg_gp b.1 b.2).disc.disc.core y →
        (G7_neg_gp a.1 a.2).disc.disc.core x ≠ (G7_neg_gp c.1 c.2).disc.disc.core z) := by
  classical
  let α := P1BStep3P181S3NegIdx P2
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
  have : Countable α := p1bStep3_p181s3_negIdx_countable P2
  obtain ⟨enum, henum_inj⟩ := exists_injective_nat α
  -- Step 0a: Normal-compress each `P2.G7_neg` into `(12, 40) \ (obs ∪ foreignBase ∪ Z_pos)`.
  let V_neg (a : α) : Set M :=
    p1bStep3_p181s3_mixedRoom P2.T6₂ a.1 12 40 ∩ OG.obstacleWExtᶜ ∩
      (⋃ l : {l : OG.κ // l ≠ a.1}, (P2.T6₂ l.1).baseCarrier)ᶜ ∩ Z_posᶜ
  have hVneg_o (a : α) : IsOpen (V_neg a) :=
    (((p1bStep3_p181s3_mixedRoom_isOpen P2.T6₂ a.1 (Or.inl (by omega))).inter
      OG.isClosed_obstacleWExt.isOpen_compl).inter
      (p1bStep3_p181s3_foreignBase_isClosed P2.T6₂ a.1).isOpen_compl).inter hZpos_cl.isOpen_compl
  have hVneg_sub (a : α) : range (P2.G7_neg a.1 a.2).disc.disc.core ⊆ V_neg a := fun x hx =>
    ⟨⟨⟨P2.G7_neg_mixed a.1 a.2 x hx, Set.disjoint_left.mp (P2.G7_neg_obs a.1 a.2) hx⟩,
      fun hfb => by
        rcases mem_iUnion.mp hfb with ⟨⟨l, hlk⟩, hxl⟩
        exact Set.disjoint_left.mp (P2.G7_neg_foreign_base a.1 a.2 l hlk.symm) hx hxl⟩,
      Set.disjoint_left.mp (hZpos_disj a) hx⟩
  choose G_pre hGpre_V _ _ _ hGpre_core using fun a : α =>
    p1bStep3_outletDisk_compressNormal_into_open (P2.G7_neg a.1 a.2) (hVneg_o a) (hVneg_sub a)
  have hGpre_open_own (a : α) (u : Euc2) (hu : ‖u‖ < 1) :
      (G_pre a).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ a.1).baseCarrier := by
    let ud : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu.le⟩
    have h1 : (G_pre a).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) = (G_pre a).disc.disc.core ud :=
      (G_pre a).disc.disc.extMap_eq (ud, ⟨0, mem_closedBall_self zero_le_one⟩)
    have h2 : (P2.G7_neg a.1 a.2).disc.disc.core ud =
        (P2.G7_neg a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) :=
      ((P2.G7_neg a.1 a.2).disc.disc.extMap_eq (ud, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    rw [h1, hGpre_core a ud, h2]; exact P2.G7_neg_open_own a.1 a.2 u hu
  -- Step 0b: Compress normal radius so the ENTIRE open-base framing avoids own `(P2.T6₂ a.1).baseCarrier`!
  choose G0 hG0_sub hG0_openB_base _ _ using fun a : α =>
    p1bStep3_p181s3_outletDisk_compressNormal_open_disj_base (P2.T6₂ a.1) (P2.dec₂ a.1)
      (P2.collar_L_shrunk₂ a.1) a.2.1 (G_pre a) (hGpre_open_own a)
  have hG0_V (a : α) : range (G0 a).disc.disc.framing ⊆ V_neg a := (hG0_sub a).trans (hGpre_V a)
  have hG0_open_own (a : α) (u : Euc2) (hu : ‖u‖ < 1) :
      (G0 a).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ a.1).baseCarrier := by
    let ud : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu.le⟩
    have h1 : (G0 a).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) =
        (G0 a).disc.disc.framing (ud, ⟨0, mem_closedBall_self zero_le_one⟩) :=
      (G0 a).disc.disc.extMap_eq (ud, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [h1]
    exact Set.disjoint_left.mp (hG0_openB_base a) ⟨(ud, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hu, rfl⟩
  have hG0_for (a : α) (l : OG.κ) (hne : a.1 ≠ l) :
      Disjoint (range (G0 a).disc.disc.core) (P2.T6₂ l).baseCarrier :=
    Set.disjoint_left.mpr fun _ hx hxl =>
      (hG0_V a ((G0 a).disc.disc.range_core_subset hx)).1.2 (mem_iUnion.mpr ⟨⟨l, hne.symm⟩, hxl⟩)
  have hlf : LocallyFinite (fun a : α => range (G0 a).disc.disc.framing) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (m_eps := 12) (m_del := 40) (by omega) (by omega)
      (fun k t => range (G0 ⟨k, t⟩).disc.disc.framing) (fun k t _ hx => (hG0_V ⟨k, t⟩ hx).1.1.1)
  let D₀ (a : α) : CInfFramedDisc (G0 a).b := (G0 a).disc.disc
  let S_bdy (a : α) : Set M := (P2.T6₂ a.1).Φ '' ((P2.T6₂ a.1).tower.terminalBoundary a.2.1).support
  have hS_cpt (a : α) : IsCompact (S_bdy a) :=
    ((P2.T6₂ a.1).tower.terminalBoundary a.2.1).isCompact_image.image_of_continuousOn
      ((P2.T6₂ a.1).smooth.continuousOn.mono
        (((P2.T6₂ a.1).tower.outlet_subset a.2.1).trans (subset_union_left.trans (P2.T6₂ a.1).base_sub)))
  have hSelf_sign (a : α) (x y : ClosedD2) (hne : x ≠ y) (hEq : (D₀ a).core x = (D₀ a).core y) :
      manifoldTransverseSign4D P.orient (discCoreMap4D (D₀ a)) (discCoreMap4D (D₀ a)) x.1 y.1 ≠ 0 := by
    have htr := (G0 a).transverse x.1 x.2 y.1 y.2 (fun h => hne (Subtype.ext h))
      (by rwa [discCoreMap4D_eq_core, discCoreMap4D_eq_core])
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
      (by rwa [discCoreMap4D_eq_core, discCoreMap4D_eq_core])).mpr htr
  have hSelf_fin (a : α) : (fab2DP (D₀ a)).Finite :=
    (p1bStep3_collar_stability_self P.orient (D₀ a) (G0 a).disc.bij_fderiv
      (fun x y hne hEq => (G0 a).dp_open x.1 x.2 y.1 y.2 (fun h => hne (Subtype.ext h))
        (by rwa [discCoreMap4D_eq_core, discCoreMap4D_eq_core]))
      (hSelf_sign a)).1
  -- Step 1: Choose `R a ∈ (1/2, 1)` isolating self-DPs and cross-hits inside `‖x‖ < R a`.
  have hR_ex : ∀ a : α, ∃ Ra : ℝ, 1 / 2 < Ra ∧ Ra < 1 ∧
      (∀ x y : ClosedD2, x ≠ y → (D₀ a).core x = (D₀ a).core y → ‖x.1‖ < Ra ∧ ‖y.1‖ < Ra) ∧
      (∀ b : α, b ≠ a → Disjoint ((D₀ a).core '' {x : ClosedD2 | Ra ≤ ‖(x : Euc2)‖}) (range (D₀ b).core)) := by
    intro a
    let N_a : Set α := {b : α | b ≠ a ∧ (range (D₀ b).framing ∩ range (D₀ a).framing).Nonempty}
    have hNa_fin : N_a.Finite :=
      (p1bStep3_p181s3_lf_inter_compact hlf (isCompact_range (D₀ a).framing.continuous)).subset fun _ hb => hb.2
    let B_a : Set ClosedD2 :=
      (Prod.fst '' fab2DP (D₀ a)) ∪ (⋃ b ∈ N_a, (D₀ a).core ⁻¹' range (D₀ b).core)
    have hBa_cpt : IsCompact B_a :=
      (((hSelf_fin a).image Prod.fst).isClosed.union
        (hNa_fin.isClosed_biUnion fun b _ =>
          (isCompact_range (D₀ b).core.continuous).isClosed.preimage (D₀ a).core.continuous)).isCompact
    have hBa_lt1 : ∀ x ∈ B_a, ‖x.1‖ < 1 := fun x hx => by
      rcases hx with ⟨p, hp, rfl⟩ | hxN
      · exact ((G0 a).dp_open p.1.1 p.1.2 p.2.1 p.2.2 (fun h => hp.1 (Subtype.ext h))
          (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hp.2)).1
      · rcases mem_iUnion₂.mp hxN with ⟨b, hbN, y, hyEq⟩
        by_contra hge
        have h1 : ‖x.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp x.2) (not_lt.mp hge)
        have hxSa : (D₀ a).core x ∈ S_bdy a := by
          dsimp only [S_bdy]; rw [← p1bStep3_outletDisk_core_bdy_eq (G0 a)]; exact ⟨x, h1, rfl⟩
        exact Set.disjoint_left.mp
          (p1bStep3_p181s3_neg_core_disj_other_bdy P2 hbN.1 (G0 b) (hG0_open_own b) (hG0_for b))
          ⟨y, hyEq⟩ hxSa
    have hr_ex : ∃ rm : ℝ, 1 / 2 ≤ rm ∧ rm < 1 ∧ ∀ x ∈ B_a, ‖x.1‖ ≤ rm := by
      by_cases hne : B_a.Nonempty
      · obtain ⟨xm, hxm, hmax⟩ := hBa_cpt.exists_isMaxOn hne continuous_subtype_val.norm.continuousOn
        exact ⟨max (1 / 2) ‖xm.1‖, le_max_left _ _, max_lt (by norm_num) (hBa_lt1 xm hxm),
          fun x hx => (hmax hx).trans (le_max_right _ _)⟩
      · exact ⟨1 / 2, le_rfl, by norm_num, fun x hx => False.elim (hne ⟨x, hx⟩)⟩
    obtain ⟨rm, hrm_ge, hrm_lt1, hrm_le⟩ := hr_ex
    refine ⟨(1 + rm) / 2, by linarith, by linarith, ?_, ?_⟩
    · intro x y hne hEq
      have hx : ‖x.1‖ ≤ rm := hrm_le x (Or.inl ⟨(x, y), ⟨hne, hEq⟩, rfl⟩)
      have hy : ‖y.1‖ ≤ rm := hrm_le y (Or.inl ⟨(y, x), ⟨hne.symm, hEq.symm⟩, rfl⟩)
      exact ⟨by linarith, by linarith⟩
    · intro b hba
      rw [Set.disjoint_left]; rintro _ ⟨x, hxR, rfl⟩ ⟨y, hyEq⟩
      have hbN : b ∈ N_a := ⟨hba, ⟨(D₀ a).core x, (D₀ b).range_core_subset ⟨y, hyEq⟩,
        (D₀ a).range_core_subset ⟨x, rfl⟩⟩⟩
      have hx_le : ‖x.1‖ ≤ rm := hrm_le x (Or.inr (mem_iUnion₂.mpr ⟨b, hbN, y, hyEq⟩))
      change (1 + rm) / 2 ≤ ‖x.1‖ at hxR; linarith
  choose R hR_gt hR_lt hR_self hR_core_disj using hR_ex
  -- Step 2: Two-stage normal thinning `0 < ρ a ≤ ρ₁ a ≤ 1`.
  have hρ₁_ex : ∀ a : α, ∃ ρ : ℝ, ∃ (h0 : 0 < ρ) (h1 : ρ ≤ 1),
      (∀ b : α, b ≠ a → Disjoint (range (p1bStep3_thinDisc (D₀ a) h0 h1).framing) (S_bdy b)) ∧
      (∀ b : α, b ≠ a → Disjoint (range (p1bStep3_thinDisc (D₀ a) h0 h1).framing)
        ((D₀ b).core '' {x : ClosedD2 | R b ≤ ‖(x : Euc2)‖})) := by
    intro a
    let N_a : Set α := {b : α | b ≠ a ∧ (range (D₀ b).framing ∩ range (D₀ a).framing).Nonempty}
    have hNa_fin : N_a.Finite :=
      (p1bStep3_p181s3_lf_inter_compact hlf (isCompact_range (D₀ a).framing.continuous)).subset fun _ hb => hb.2
    let Z_a : Set M := (⋃ b ∈ N_a, S_bdy b) ∪
      (⋃ b ∈ N_a, (D₀ b).core '' {x : ClosedD2 | R b ≤ ‖(x : Euc2)‖})
    have hZa_cl : IsClosed Z_a :=
      (hNa_fin.isClosed_biUnion fun b _ => (hS_cpt b).isClosed).union
        (hNa_fin.isClosed_biUnion fun b _ =>
          ((isClosed_le continuous_const continuous_subtype_val.norm).isCompact.image (D₀ b).core.continuous).isClosed)
    have hcore_disj : ∀ x : ClosedD2, (D₀ a).extMap (euc2ProdToEuc4 (x.1, 0)) ∉ Z_a := fun x hxZ => by
      change (D₀ a).extMap (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ Z_a at hxZ
      rw [(D₀ a).extMap_eq] at hxZ
      rcases hxZ with h1 | h2
      · rcases mem_iUnion₂.mp h1 with ⟨b, hbN, hSb⟩
        exact Set.disjoint_left.mp
          (p1bStep3_p181s3_neg_core_disj_other_bdy P2 hbN.1.symm (G0 a) (hG0_open_own a) (hG0_for a))
          ⟨x, rfl⟩ hSb
      · rcases mem_iUnion₂.mp h2 with ⟨b, hbN, hRb⟩
        exact Set.disjoint_left.mp (hR_core_disj b a hbN.1.symm) hRb ⟨x, rfl⟩
    obtain ⟨η, hη_pos, hη_spec⟩ := p1bStep3_compact_avoid_closed
      (F := fun zv : ClosedD2 × Euc2 => (D₀ a).extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
      ((D₀ a).contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
      hZa_cl hcore_disj
    let ρ : ℝ := min 1 (η / 2)
    have hρ0 : 0 < ρ := lt_min one_pos (half_pos hη_pos)
    have hρ1 : ρ ≤ 1 := min_le_left _ _
    have hAvoid_Za : Disjoint (range (p1bStep3_thinDisc (D₀ a) hρ0 hρ1).framing) Z_a := by
      rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hZ
      have hv_lt : ‖ρ • p.2.1‖ < η := by
        rw [norm_smul, Real.norm_of_nonneg hρ0.le]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, min_le_right (1 : ℝ) (η / 2), norm_nonneg p.2.1]
      have hEq : (p1bStep3_thinDisc (D₀ a) hρ0 hρ1).framing p = (D₀ a).extMap (euc2ProdToEuc4 (p.1.1, ρ • p.2.1)) := by
        rw [← (p1bStep3_thinDisc (D₀ a) hρ0 hρ1).extMap_eq p]
        change (D₀ a).extMap (scaleV4D ρ (handleToEuc4 p)) = _
        simp [scaleV4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hEq] at hZ; exact hη_spec p.1 (ρ • p.2.1) hv_lt hZ
    refine ⟨ρ, hρ0, hρ1, fun b hba => ?_, fun b hba => ?_⟩
    · rw [Set.disjoint_left]; intro y hy hySb
      have hbN : b ∈ N_a := by
        refine ⟨hba, ⟨y, ?_, p1bStep3_thinDisc_range_subset (D₀ a) hρ0 hρ1 hy⟩⟩
        dsimp only [S_bdy] at hySb
        rw [← p1bStep3_outletDisk_core_bdy_eq (G0 b)] at hySb
        rcases hySb with ⟨u, _, rfl⟩; exact (D₀ b).range_core_subset ⟨u, rfl⟩
      exact Set.disjoint_left.mp hAvoid_Za hy (Or.inl (mem_iUnion₂.mpr ⟨b, hbN, hySb⟩))
    · rw [Set.disjoint_left]; intro y hy hyRb
      have hbN : b ∈ N_a := by
        refine ⟨hba, ⟨y, ?_, p1bStep3_thinDisc_range_subset (D₀ a) hρ0 hρ1 hy⟩⟩
        rcases hyRb with ⟨u, _, rfl⟩; exact (D₀ b).range_core_subset ⟨u, rfl⟩
      exact Set.disjoint_left.mp hAvoid_Za hy (Or.inr (mem_iUnion₂.mpr ⟨b, hbN, hyRb⟩))
  choose ρ₁ hρ₁0 hρ₁1 hρ₁_bdy hρ₁_outer using hρ₁_ex
  have hρ_ex : ∀ a : α, ∃ ρ : ℝ, ∃ (h0 : 0 < ρ) (hle : ρ ≤ ρ₁ a),
      ∀ b : α, b ≠ a → Disjoint (range (p1bStep3_thinBoundary (G0 a).b h0 (hle.trans (hρ₁1 a))).map)
        (range (p1bStep3_thinDisc (D₀ b) (hρ₁0 b) (hρ₁1 b)).framing) := by
    intro a
    let N_a : Set α := {b : α | b ≠ a ∧ (range (D₀ b).framing ∩ range (D₀ a).framing).Nonempty}
    have hNa_fin : N_a.Finite :=
      (p1bStep3_p181s3_lf_inter_compact hlf (isCompact_range (D₀ a).framing.continuous)).subset fun _ hb => hb.2
    let W_a : Set M := ⋃ b ∈ N_a, range (p1bStep3_thinDisc (D₀ b) (hρ₁0 b) (hρ₁1 b)).framing
    have hWa_cl : IsClosed W_a :=
      hNa_fin.isClosed_biUnion fun b _ =>
        (isCompact_range (p1bStep3_thinDisc (D₀ b) (hρ₁0 b) (hρ₁1 b)).framing.continuous).isClosed
    have hdisj0 : ∀ u : BoundaryS1, (D₀ a).extMap (euc2ProdToEuc4 (u.1, 0)) ∉ W_a := fun u huW => by
      have hu_eq : (D₀ a).extMap (euc2ProdToEuc4 (u.1, 0)) = (D₀ a).core (boundaryS1ToD2 u) :=
        (D₀ a).extMap_eq (boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [hu_eq] at huW
      have huSa : (D₀ a).core (boundaryS1ToD2 u) ∈ S_bdy a := by
        dsimp only [S_bdy]; rw [← p1bStep3_outletDisk_core_bdy_eq (G0 a)]
        exact ⟨boundaryS1ToD2 u, mem_sphere_zero_iff_norm.mp u.2, rfl⟩
      rcases mem_iUnion₂.mp huW with ⟨b, hbN, hmem⟩
      exact Set.disjoint_left.mp (hρ₁_bdy b a hbN.1.symm) hmem huSa
    obtain ⟨η, hη_pos, hη_spec⟩ := p1bStep3_compact_avoid_closed
      (F := fun zv : BoundaryS1 × Euc2 => (D₀ a).extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
      ((D₀ a).contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
      hWa_cl hdisj0
    let ρ : ℝ := min (ρ₁ a) (η / 2)
    have hρ0 : 0 < ρ := lt_min (hρ₁0 a) (half_pos hη_pos)
    have hρ_le : ρ ≤ ρ₁ a := min_le_left _ _
    refine ⟨ρ, hρ0, hρ_le, fun b hba => ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hmem
    have hbN : b ∈ N_a := ⟨hba, ⟨_, p1bStep3_thinDisc_range_subset (D₀ b) (hρ₁0 b) (hρ₁1 b) hmem,
      by change (G0 a).b.map _ ∈ _; rw [← (D₀ a).agrees_boundary]; exact mem_range_self _⟩⟩
    have hEq : (p1bStep3_thinBoundary (G0 a).b hρ0 (hρ_le.trans (hρ₁1 a))).map p =
        (D₀ a).extMap (euc2ProdToEuc4 (p.1.1.1, ρ • p.1.2.1)) := by
      change (G0 a).b.map _ = _
      rw [← (D₀ a).agrees_boundary, ← (D₀ a).extMap_eq]; rfl
    rw [hEq] at hmem
    have hv_lt : ‖ρ • p.1.2.1‖ < η := by
      rw [norm_smul, Real.norm_of_nonneg hρ0.le]
      nlinarith [mem_closedBall_zero_iff.mp p.1.2.2, min_le_right (ρ₁ a) (η / 2), norm_nonneg p.1.2.1]
    exact hη_spec ⟨p.1.1.1, p.2⟩ (ρ • p.1.2.1) hv_lt (mem_iUnion₂.mpr ⟨b, hbN, hmem⟩)
  choose ρ hρ0 hρ_le_ρ₁ hρ_bdy_disj using hρ_ex
  have hρ1 (a : α) : ρ a ≤ 1 := (hρ_le_ρ₁ a).trans (hρ₁1 a)
  have hThin_sub_ρ₁ (a : α) : range (p1bStep3_thinDisc (D₀ a) (hρ0 a) (hρ1 a)).framing ⊆
      range (p1bStep3_thinDisc (D₀ a) (hρ₁0 a) (hρ₁1 a)).framing := by
    rintro _ ⟨p, rfl⟩
    let v' : ClosedD2 := ⟨(ρ a / ρ₁ a) • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg (hρ0 a).le (hρ₁0 a).le)]
      have hdiv : ρ a / ρ₁ a ≤ 1 := (div_le_one (hρ₁0 a)).mpr (hρ_le_ρ₁ a)
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩
    refine ⟨(p.1, v'), ?_⟩
    change (D₀ a).framing (p.1, ⟨ρ₁ a • ((ρ a / ρ₁ a) • p.2.1), _⟩) = (D₀ a).framing (p.1, ⟨ρ a • p.2.1, _⟩)
    congr 2; exact Subtype.ext (by dsimp only; rw [smul_smul, mul_div_cancel₀ _ (hρ₁0 a).ne'])
  have hPairCentral : ∀ {a b : α}, a ≠ b → ∀ (Da : CInfFramedDisc (G0 a).b) (Db : CInfFramedDisc (G0 b).b),
      range (p1bStep3_thinDisc Da (hρ0 a) (hρ1 a)).framing ⊆
        range (p1bStep3_thinDisc (D₀ a) (hρ0 a) (hρ1 a)).framing →
      range (p1bStep3_thinDisc Db (hρ0 b) (hρ1 b)).framing ⊆
        range (p1bStep3_thinDisc (D₀ b) (hρ0 b) (hρ1 b)).framing →
      (∀ u v, R a ≤ ‖u‖ → Da.extMap (euc2ProdToEuc4 (u, v)) = (D₀ a).extMap (euc2ProdToEuc4 (u, v))) →
      (∀ u v, R b ≤ ‖u‖ → Db.extMap (euc2ProdToEuc4 (u, v)) = (D₀ b).extMap (euc2ProdToEuc4 (u, v))) →
      ∀ x y : ClosedD2, Da.core x = Db.core y → ‖x.1‖ < R a ∧ ‖y.1‖ < R b := by
    intro a b hab Da Db hthinA hthinB hextA hextB x y hEq
    constructor
    · by_contra hge; push Not at hge
      have hx0 : Da.core x = (D₀ a).core x := by
        change Da.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) =
          (D₀ a).framing (x, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [← Da.extMap_eq, ← (D₀ a).extMap_eq]; exact hextA x.1 0 hge
      have hy_mem : Db.core y ∈ range (p1bStep3_thinDisc (D₀ b) (hρ₁0 b) (hρ₁1 b)).framing := by
        rw [← p1bStep3_thinDisc_core_eq Db (hρ0 b) (hρ1 b)]
        exact hThin_sub_ρ₁ b (hthinB ((p1bStep3_thinDisc Db (hρ0 b) (hρ1 b)).range_core_subset ⟨y, rfl⟩))
      exact Set.disjoint_left.mp (hρ₁_outer b a hab) hy_mem ⟨x, hge, hx0.symm.trans hEq⟩
    · by_contra hge; push Not at hge
      have hy0 : Db.core y = (D₀ b).core y := by
        change Db.framing (y, ⟨0, mem_closedBall_self zero_le_one⟩) =
          (D₀ b).framing (y, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [← Db.extMap_eq, ← (D₀ b).extMap_eq]; exact hextB y.1 0 hge
      have hx_mem : Da.core x ∈ range (p1bStep3_thinDisc (D₀ a) (hρ₁0 a) (hρ₁1 a)).framing := by
        rw [← p1bStep3_thinDisc_core_eq Da (hρ0 a) (hρ1 a)]
        exact hThin_sub_ρ₁ a (hthinA ((p1bStep3_thinDisc Da (hρ0 a) (hρ1 a)).range_core_subset ⟨x, rfl⟩))
      exact Set.disjoint_left.mp (hρ₁_outer a b hab.symm) hx_mem ⟨y, hge, hy0.symm.trans hEq.symm⟩
  -- Step 3: Deterministic `Nat.rec` step preserving all earlier `enum a < n`.
  let st₀ : P181S3NegGPState P2 G0 R ρ hρ0 hρ1 enum 0 := {
    disc := D₀, sub := fun _ => Subset.rfl, thin_sub := fun _ => Subset.rfl, openB_sub := fun _ => Subset.rfl,
    ext_eq := fun _ _ _ _ => rfl, bij := fun a => (G0 a).disc.bij_fderiv,
    self_central := hR_self, self_tr := hSelf_sign,
    balanced := fun a => (G0 a).balanced,
    self_no3 := fun a x₁ x₂ x₃ h12 h13 h23 hEq12 hEq13 => by
      rcases (G0 a).no_triple x₁.1 x₁.2 x₂.1 x₂.2 x₃.1 x₃.2
        (by rwa [discCoreMap4D_eq_core, discCoreMap4D_eq_core])
        (by rwa [discCoreMap4D_eq_core, discCoreMap4D_eq_core]) with h | h | h
      · exact h12 (Subtype.ext h)
      · exact h13 (Subtype.ext h)
      · exact h23 (Subtype.ext h),
    pair_tr := fun _ _ ha => absurd ha (Nat.not_lt_zero _),
    no_triple := fun _ _ _ _ _ _ ha => absurd ha (Nat.not_lt_zero _),
    init_ge := fun _ _ => rfl }
  have hStepEx : ∀ (n : ℕ) (st : P181S3NegGPState P2 G0 R ρ hρ0 hρ1 enum n),
      ∃ st' : P181S3NegGPState P2 G0 R ρ hρ0 hρ1 enum (n + 1), ∀ a, enum a < n → st'.disc a = st.disc a := by
    intro n st
    by_cases hex : ∃ a : α, enum a = n
    · obtain ⟨a₀, ha₀⟩ := hex
      have hDa₀_init : st.disc a₀ = D₀ a₀ := st.init_ge a₀ (le_of_eq ha₀.symm)
      let NE : Set α := {b : α | enum b < n ∧ (range (D₀ b).framing ∩ range (D₀ a₀).framing).Nonempty}
      have hNE_fin : NE.Finite :=
        (p1bStep3_p181s3_lf_inter_compact hlf (isCompact_range (D₀ a₀).framing.continuous)).subset fun _ hb => hb.2
      have : Fintype NE := hNE_fin.fintype
      let mE : ℕ := Fintype.card NE
      let eE : Fin mE ≃ NE := (Fintype.equivFin NE).symm
      have hNE_ne (j : Fin mE) : (eE j).1 ≠ a₀ := fun h => ne_of_lt (eE j).2.1 (by rw [h, ha₀])
      let E_orig (j : Fin mE) : CInfFramedDisc (G0 (eE j).1).b := st.disc (eE j).1
      let E_thin (j : Fin mE) := p1bStep3_thinDisc (E_orig j) (hρ0 (eE j).1) (hρ1 (eE j).1)
      let D_a₀_thin := p1bStep3_thinDisc (D₀ a₀) (hρ0 a₀) (hρ1 a₀)
      have hE_self_fin (j : Fin mE) : (fab2DP (E_orig j)).Finite :=
        (p1bStep3_collar_stability_self P.orient (E_orig j) (st.bij (eE j).1)
          (fun x y hne hEq => ⟨(st.self_central _ x y hne hEq).1.trans (hR_lt _),
            (st.self_central _ x y hne hEq).2.trans (hR_lt _)⟩)
          (st.self_tr (eE j).1)).1
      have hE_pair_fin (j₁ j₂ : Fin mE) (hne : j₁ ≠ j₂) :
          {p : ClosedD2 × ClosedD2 | (E_orig j₁).core p.1 = (E_orig j₂).core p.2}.Finite := by
        have hab : (eE j₁).1 ≠ (eE j₂).1 := fun h => hne (eE.injective (Subtype.ext h))
        exact (p1bStep3_collar_stability_disc P.orient (E_orig j₁) (st.bij (eE j₁).1) (E_orig j₂)
          (fun x y hEq =>
            have h := hPairCentral hab _ _ (st.thin_sub _) (st.thin_sub _) (st.ext_eq _) (st.ext_eq _) x y hEq
            ⟨h.1.trans (hR_lt _), h.2.trans (hR_lt _)⟩)
          (st.pair_tr _ _ (eE j₁).2.1 (eE j₂).2.1 hab)).1
      let Z_avoid : Set M :=
        (⋃ j : Fin mE, (fun p : ClosedD2 × ClosedD2 => (E_orig j).core p.1) '' fab2DP (E_orig j)) ∪
        (⋃ (j₁ : Fin mE) (j₂ : Fin mE) (_ : j₁ ≠ j₂),
          (fun p : ClosedD2 × ClosedD2 => (E_orig j₁).core p.1) ''
            {p : ClosedD2 × ClosedD2 | (E_orig j₁).core p.1 = (E_orig j₂).core p.2})
      have hZ_fin : Z_avoid.Finite :=
        (Set.finite_iUnion fun j => (hE_self_fin j).image _).union
          (Set.finite_iUnion fun j₁ => Set.finite_iUnion fun j₂ => Set.finite_iUnion fun hne =>
            (hE_pair_fin j₁ j₂ hne).image _)
      have hZ_central : ∀ x : ClosedD2, D_a₀_thin.core x ∈ Z_avoid → ‖x.1‖ < R a₀ := fun x hxZ => by
        rw [p1bStep3_thinDisc_core_eq] at hxZ
        rcases hxZ with h1 | h2
        · rcases mem_iUnion.mp h1 with ⟨j, p, _, hpEq⟩
          exact (hPairCentral (hNE_ne j).symm (D₀ a₀) (E_orig j) Subset.rfl (st.thin_sub _)
            (fun _ _ _ => rfl) (st.ext_eq _) x p.1 hpEq.symm).1
        · rcases mem_iUnion.mp h2 with ⟨j₁, h2⟩
          rcases mem_iUnion.mp h2 with ⟨j₂, h2⟩
          rcases mem_iUnion.mp h2 with ⟨_, p, _, hpEq⟩
          exact (hPairCentral (hNE_ne j₁).symm (D₀ a₀) (E_orig j₁) Subset.rfl (st.thin_sub _)
            (fun _ _ _ => rfl) (st.ext_eq _) x p.1 hpEq.symm).1
      obtain ⟨r₀, hr₀_pos, hr₀_lt, φ, hφ_cd, hφ_supp, hφ_bd, _,
          hD_tsh_selfC, hD_tsh_EC, _, hD_tsh_Z, ⟨e1_self, he1_self⟩, _, hD_tsh_E_tr⟩ :=
        swarmW09B_disc_make_transverse_to_discs_and_avoid_collar P.orient
          (K_S := (∅ : Set M)) (mS := 0) Fin.elim0 E_thin hZ_fin D_a₀_thin
          (by linarith [hR_gt a₀]) (hR_lt a₀).le (fun l => l.elim0)
          (p1bStep3_thinDisc_bij_fderiv (D₀ a₀) (hρ0 a₀) (hρ1 a₀) (G0 a₀).disc.bij_fderiv)
          (fun x y hne hEq => hR_self a₀ x y hne (by rwa [p1bStep3_thinDisc_core_eq] at hEq))
          (fun j x y hEq => by
            rw [p1bStep3_thinDisc_core_eq, p1bStep3_thinDisc_core_eq] at hEq
            have h := hPairCentral (hNE_ne j).symm (D₀ a₀) (E_orig j) Subset.rfl (st.thin_sub _)
              (fun _ _ _ => rfl) (st.ext_eq _) x y hEq
            exact ⟨h.1, h.2.trans (hR_lt _)⟩)
          (fun j => (hρ_bdy_disj (eE j).1 a₀ (hNE_ne j).symm).symm.mono_left (hThin_sub_ρ₁ a₀))
          hZ_central isClosed_empty (fun _ _ h => h)
          (fun x y hne hEq => by
            rw [p1bStep3_thinDisc_discCoreMap4D_eq]
            exact hSelf_sign a₀ x y hne (by rwa [p1bStep3_thinDisc_core_eq] at hEq))
          (fun l => l.elim0) zero_lt_one
      let φ' : Euc2 → Euc2 := fun u => ρ a₀ • φ u
      have hφ'_cd : ContDiff ℝ ∞ φ' := hφ_cd.const_smul (ρ a₀)
      have hφ'_supp : ∀ u : Euc2, r₀ < ‖u‖ → φ' u = 0 := fun u hu => by simp [φ', hφ_supp u hu]
      have hφ'_bd : ∀ u : Euc2, ‖φ' u‖ ≤ 1 / 4 := fun u => by
        dsimp only [φ']; rw [norm_smul, Real.norm_of_nonneg (hρ0 a₀).le]
        nlinarith [hφ_bd u, hρ1 a₀, norm_nonneg (φ u)]
      let D₁ : CInfFramedDisc (G0 a₀).b :=
        collarShearDisc (D₀ a₀) hr₀_pos hr₀_lt (hR_lt a₀).le φ' hφ'_cd hφ'_supp hφ'_bd (G0 a₀).disc.bij_fderiv
      let D_tsh := collarShearDisc D_a₀_thin hr₀_pos hr₀_lt (hR_lt a₀).le φ hφ_cd hφ_supp hφ_bd
        (p1bStep3_thinDisc_bij_fderiv (D₀ a₀) (hρ0 a₀) (hρ1 a₀) (G0 a₀).disc.bij_fderiv)
      obtain ⟨_, hD₁_thin_fr, hD₁_core_eq, hD₁_map_eq⟩ :=
        p1bStep3_thinDisc_collarShear_eq (D₀ a₀) (hρ0 a₀) (hρ1 a₀) (G0 a₀).disc.bij_fderiv
          hr₀_pos hr₀_lt (hR_lt a₀).le φ hφ_cd hφ_supp hφ_bd
      have hD₁_sub : range D₁.framing ⊆ range (D₀ a₀).framing :=
        collarShearDisc_range_subset (D₀ a₀) hr₀_pos hr₀_lt (hR_lt a₀).le φ' hφ'_cd hφ'_supp hφ'_bd _
      have hD₁_thin_sub : range (p1bStep3_thinDisc D₁ (hρ0 a₀) (hρ1 a₀)).framing ⊆ range D_a₀_thin.framing := by
        rw [hD₁_thin_fr]
        exact collarShearDisc_range_subset D_a₀_thin hr₀_pos hr₀_lt (hR_lt a₀).le φ hφ_cd hφ_supp hφ_bd _
      have hD₁_openB : D₁.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
          (D₀ a₀).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
        collarShearDisc_openBase_subset (D₀ a₀) hr₀_pos hr₀_lt (hR_lt a₀).le φ' hφ'_cd hφ'_supp hφ'_bd _
      have hD₁_ext : ∀ u v : Euc2, R a₀ ≤ ‖u‖ →
          D₁.extMap (euc2ProdToEuc4 (u, v)) = (D₀ a₀).extMap (euc2ProdToEuc4 (u, v)) := fun _ _ hu =>
        collarShearDisc_extMap_eq_of_norm_ge (D₀ a₀) hr₀_pos hr₀_lt (hR_lt a₀).le φ' hφ'_cd hφ'_supp hφ'_bd _ hu
      have hD₁_bij := collarShearDisc_bijective_fderiv (D₀ a₀) hr₀_pos hr₀_lt (hR_lt a₀).le φ' hφ'_cd hφ'_supp hφ'_bd
        (G0 a₀).disc.bij_fderiv
      have hD₁_selfC : ∀ x y : ClosedD2, x ≠ y → D₁.core x = D₁.core y → ‖x.1‖ < R a₀ ∧ ‖y.1‖ < R a₀ :=
        fun x y hne hEq => hD_tsh_selfC x y hne (by rwa [← hD₁_core_eq])
      have hD₁_EC : ∀ (j : Fin mE) (x y : ClosedD2), D₁.core x = (E_orig j).core y → ‖x.1‖ < R a₀ ∧ ‖y.1‖ < 1 :=
        fun j x y hEq => hD_tsh_EC j x y (by rw [← hD₁_core_eq, p1bStep3_thinDisc_core_eq]; exact hEq)
      have hD₁_avoid_bdyE : ∀ (j : Fin mE) (p : StandardHandle) (y : BoundaryS1),
          (p1bStep3_thinDisc D₁ (hρ0 a₀) (hρ1 a₀)).framing p ≠ (E_orig j).core (boundaryS1ToD2 y) := by
        intro j p y hEq
        have hy_orig : (E_orig j).core (boundaryS1ToD2 y) = (D₀ (eE j).1).core (boundaryS1ToD2 y) := by
          change (E_orig j).framing (boundaryS1ToD2 y, ⟨0, mem_closedBall_self zero_le_one⟩) =
            (D₀ (eE j).1).framing (boundaryS1ToD2 y, ⟨0, mem_closedBall_self zero_le_one⟩)
          rw [← (E_orig j).extMap_eq, ← (D₀ (eE j).1).extMap_eq]
          exact st.ext_eq (eE j).1 y.1 0 (by rw [mem_sphere_zero_iff_norm.mp y.2]; exact (hR_lt _).le)
        have hy_Sb : (E_orig j).core (boundaryS1ToD2 y) ∈ S_bdy (eE j).1 := by
          dsimp only [S_bdy]; rw [hy_orig, ← p1bStep3_outletDisk_core_bdy_eq (G0 (eE j).1)]
          exact ⟨boundaryS1ToD2 y, mem_sphere_zero_iff_norm.mp y.2, rfl⟩
        exact Set.disjoint_left.mp (hρ₁_bdy a₀ (eE j).1 (hNE_ne j))
          (hThin_sub_ρ₁ a₀ (hD₁_thin_sub ⟨p, rfl⟩)) (hEq ▸ hy_Sb)
      have hD₁_Z : Disjoint (range D₁.core) Z_avoid := by rw [hD₁_core_eq]; exact hD_tsh_Z
      let e1_self' : fab2DP (D₀ a₀) ≃ fab2DP D₁ :=
        (Equiv.subtypeEquivRight fun p => by
          change (p.1 ≠ p.2 ∧ (D₀ a₀).core p.1 = (D₀ a₀).core p.2) ↔
            (p.1 ≠ p.2 ∧ D_a₀_thin.core p.1 = D_a₀_thin.core p.2)
          dsimp only [D_a₀_thin]; rw [p1bStep3_thinDisc_core_eq]).trans
        (e1_self.trans (Equiv.subtypeEquivRight fun p => by
          change (p.1 ≠ p.2 ∧ D_tsh.core p.1 = D_tsh.core p.2) ↔ (p.1 ≠ p.2 ∧ D₁.core p.1 = D₁.core p.2)
          rw [hD₁_core_eq]))
      have he1_self' : ∀ p : fab2DP (D₀ a₀),
          manifoldTransverseSign4D P.orient (discCoreMap4D D₁) (discCoreMap4D D₁) (e1_self' p).1.1.1 (e1_self' p).1.2.1 =
          manifoldTransverseSign4D P.orient (discCoreMap4D (D₀ a₀)) (discCoreMap4D (D₀ a₀)) p.1.1.1 p.1.2.1 := fun p => by
        dsimp only [e1_self', Equiv.trans_apply, Equiv.subtypeEquivRight_apply]
        rw [hD₁_map_eq, ← p1bStep3_thinDisc_discCoreMap4D_eq (D₀ a₀) (hρ0 a₀) (hρ1 a₀)]
        exact he1_self ⟨p.1, p.2.1, by dsimp only [D_a₀_thin]; rw [p1bStep3_thinDisc_core_eq]; exact p.2.2⟩
      have hD₁_self_tr : ∀ x y : ClosedD2, x ≠ y → D₁.core x = D₁.core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D D₁) (discCoreMap4D D₁) x.1 y.1 ≠ 0 := fun x y hne hEq => by
        let q : fab2DP D₁ := ⟨(x, y), hne, hEq⟩
        have h := he1_self' (e1_self'.symm q)
        have hq : e1_self' (e1_self'.symm q) = q := e1_self'.apply_symm_apply q
        rw [hq] at h; rw [h]
        exact hSelf_sign a₀ _ _ (e1_self'.symm q).2.1 (e1_self'.symm q).2.2
      have hD₁_E_tr : ∀ (j : Fin mE) (x y : ClosedD2), D₁.core x = (E_orig j).core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D D₁) (discCoreMap4D (E_orig j)) x.1 y.1 ≠ 0 := fun j x y hEq => by
        rw [hD₁_map_eq, ← p1bStep3_thinDisc_discCoreMap4D_eq (E_orig j) (hρ0 (eE j).1) (hρ1 (eE j).1)]
        exact hD_tsh_E_tr j x y (by rw [← hD₁_core_eq, p1bStep3_thinDisc_core_eq]; exact hEq)
      obtain ⟨D₂, hD₂_sub, hD₂_thin_sub, _, hD₂_openB, hD₂_ext, hD₂_bij, hD₂_selfC, _, hD₂_Z,
          ⟨e2_self, he2_self⟩, hD₂_E_eq, hD₂_no3, hD₂_noE⟩ :=
        p1bStep3_eliminate_bad_self_dp_extMap P.orient E_orig hZ_fin D₁
          (by linarith [hR_gt a₀]) (hR_lt a₀).le (hρ0 a₀) (hρ1 a₀)
          hD₁_bij hD₁_selfC hD₁_EC hD₁_avoid_bdyE hD₁_Z hD₁_self_tr hD₁_E_tr
      have hD₂_self_tr : ∀ x y : ClosedD2, x ≠ y → D₂.core x = D₂.core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D D₂) (discCoreMap4D D₂) x.1 y.1 ≠ 0 := fun x y hne hEq => by
        let q : fab2DP D₂ := ⟨(x, y), hne, hEq⟩
        have h := he2_self (e2_self.symm q)
        have hq : e2_self (e2_self.symm q) = q := e2_self.apply_symm_apply q
        rw [hq] at h; rw [h]
        exact hD₁_self_tr _ _ (e2_self.symm q).2.1 (e2_self.symm q).2.2
      have hD₂_self_fin : (fab2DP D₂).Finite :=
        (p1bStep3_collar_stability_self P.orient D₂ hD₂_bij
          (fun x y hne hEq => ⟨(hD₂_selfC x y hne hEq).1.trans (hR_lt a₀), (hD₂_selfC x y hne hEq).2.trans (hR_lt a₀)⟩)
          hD₂_self_tr).1
      have hD₂_bal : discSelfInterSignSum P.orient D₂ = 0 := by
        have hbal := fab2_selfInterSignSum_eq_of_engine_equiv P.orient (hSelf_fin a₀) hD₂_self_fin
          (e1_self'.trans e2_self) (fun p => (he2_self (e1_self' p)).trans (he1_self' p))
        rw [← hbal]; exact (G0 a₀).balanced
      have hD₂_E_tr : ∀ (j : Fin mE) (x y : ClosedD2), D₂.core x = (E_orig j).core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D D₂) (discCoreMap4D (E_orig j)) x.1 y.1 ≠ 0 := fun j x y hEq => by
        obtain ⟨e2, he2⟩ := hD₂_E_eq j
        let q : {p : ClosedD2 × ClosedD2 | D₂.core p.1 = (E_orig j).core p.2} := ⟨(x, y), hEq⟩
        have h := he2 (e2.symm q)
        have hq : e2 (e2.symm q) = q := e2.apply_symm_apply q
        rw [hq] at h; rw [h]
        exact hD₁_E_tr j _ _ (e2.symm q).2
      let disc' : ∀ a : α, CInfFramedDisc (G0 a).b := fun a => if h : a = a₀ then h.symm ▸ D₂ else st.disc a
      have hda₀ : disc' a₀ = D₂ := by simp only [disc', ↓reduceDIte]
      have hdne (a : α) (hne : a ≠ a₀) : disc' a = st.disc a := by simp only [disc', hne, ↓reduceDIte]
      have hD₂_sub₀ : range D₂.framing ⊆ range (D₀ a₀).framing := hD₂_sub.trans hD₁_sub
      have hD₂_thin₀ : range (p1bStep3_thinDisc D₂ (hρ0 a₀) (hρ1 a₀)).framing ⊆ range D_a₀_thin.framing :=
        hD₂_thin_sub.trans hD₁_thin_sub
      have hD₂_openB₀ : D₂.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
          (D₀ a₀).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := hD₂_openB.trans hD₁_openB
      have hD₂_ext₀ : ∀ u v : Euc2, R a₀ ≤ ‖u‖ →
          D₂.extMap (euc2ProdToEuc4 (u, v)) = (D₀ a₀).extMap (euc2ProdToEuc4 (u, v)) :=
        fun u v hu => (hD₂_ext u v hu).trans (hD₁_ext u v hu)
      have hHit_in_NE : ∀ b : α, enum b < n → ∀ x y : ClosedD2, D₂.core x = (st.disc b).core y → b ∈ NE := by
        intro b hb x y hEq
        exact ⟨hb, ⟨D₂.core x, st.sub b ((st.disc b).range_core_subset ⟨y, hEq.symm⟩),
          hD₂_sub₀ (D₂.range_core_subset ⟨x, rfl⟩)⟩⟩
      refine ⟨{
        disc := disc',
        sub := fun a => by by_cases h : a = a₀
                           · subst a; rw [hda₀]; exact hD₂_sub₀
                           · rw [hdne a h]; exact st.sub a,
        thin_sub := fun a => by by_cases h : a = a₀
                                · subst a; rw [hda₀]; exact hD₂_thin₀
                                · rw [hdne a h]; exact st.thin_sub a,
        openB_sub := fun a => by by_cases h : a = a₀
                                 · subst a; rw [hda₀]; exact hD₂_openB₀
                                 · rw [hdne a h]; exact st.openB_sub a,
        ext_eq := fun a => by by_cases h : a = a₀
                              · subst a; rw [hda₀]; exact hD₂_ext₀
                              · rw [hdne a h]; exact st.ext_eq a,
        bij := fun a => by by_cases h : a = a₀
                           · subst a; rw [hda₀]; exact hD₂_bij
                           · rw [hdne a h]; exact st.bij a,
        self_central := fun a => by by_cases h : a = a₀
                                    · subst a; rw [hda₀]; exact hD₂_selfC
                                    · rw [hdne a h]; exact st.self_central a,
        self_tr := fun a => by by_cases h : a = a₀
                               · subst a; rw [hda₀]; exact hD₂_self_tr
                               · rw [hdne a h]; exact st.self_tr a,
        balanced := fun a => by by_cases h : a = a₀
                                · subst a; rw [hda₀]; exact hD₂_bal
                                · rw [hdne a h]; exact st.balanced a,
        self_no3 := fun a => by by_cases h : a = a₀
                                · subst a; rw [hda₀]; exact hD₂_no3
                                · rw [hdne a h]; exact st.self_no3 a,
        pair_tr := fun a b ha hb hab x y hEq => by
          by_cases ha' : a = a₀
          · subst a
            have hb_lt : enum b < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hb) (fun h => hab.symm (henum_inj (h.trans ha₀.symm)))
            rw [hda₀, hdne b hab.symm] at hEq ⊢
            let j : Fin mE := eE.symm ⟨b, hHit_in_NE b hb_lt x y hEq⟩
            have hj : (eE j).1 = b := by simp [j]
            exact hj ▸ hD₂_E_tr j x y (by dsimp [E_orig]; rwa [hj])
          · by_cases hb' : b = a₀
            · subst b
              have ha_lt : enum a < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) (fun h => ha' (henum_inj (h.trans ha₀.symm)))
              rw [hdne a ha', hda₀] at hEq ⊢
              let j : Fin mE := eE.symm ⟨a, hHit_in_NE a ha_lt y x hEq.symm⟩
              have hj : (eE j).1 = a := by simp [j]
              have htr := hD₂_E_tr j y x (by dsimp [E_orig]; rw [hj]; exact hEq.symm)
              have hsym := manifoldTransverseSign4D_symm P.orient (discCoreMap4D D₂) (discCoreMap4D (st.disc a)) y.1 x.1
                (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq.symm)
              have htr' : manifoldTransverseSign4D P.orient (discCoreMap4D D₂) (discCoreMap4D (st.disc a)) y.1 x.1 ≠ 0 := by
                dsimp [E_orig] at htr; rwa [hj] at htr
              rwa [hsym]
            · rw [hdne a ha', hdne b hb'] at hEq ⊢
              exact st.pair_tr a b
                (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) fun h => ha' (henum_inj (h.trans ha₀.symm)))
                (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hb) fun h => hb' (henum_inj (h.trans ha₀.symm)))
                hab x y hEq,
        no_triple := fun a b c x y z ha hb hc h12 h13 h23 hEq12 hEq13 => by
          have hlt_of_ne : ∀ d, enum d < n + 1 → d ≠ a₀ → enum d < n := fun d hd hne =>
            Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hd) fun h => hne (henum_inj (h.trans ha₀.symm))
          by_cases ha' : a = a₀
          · subst a
            by_cases hb' : b = a₀
            · subst b
              by_cases hc' : c = a₀
              · subst c; rw [hda₀] at hEq12 hEq13
                exact hD₂_no3 x y z (fun h => h12 (by rw [h])) (fun h => h13 (by rw [h])) (fun h => h23 (by rw [h])) hEq12 hEq13
              · rw [hda₀] at hEq12 hEq13; rw [hdne c hc'] at hEq13
                let j : Fin mE := eE.symm ⟨c, hHit_in_NE c (hlt_of_ne c hc hc') x z hEq13⟩
                have hj : (eE j).1 = c := by simp [j]
                exact hD₂_noE j x y z (fun h => h12 (by rw [h])) hEq12 (by dsimp [E_orig]; rwa [hj])
            · by_cases hc' : c = a₀
              · subst c; rw [hda₀] at hEq12 hEq13; rw [hdne b hb'] at hEq12
                let j : Fin mE := eE.symm ⟨b, hHit_in_NE b (hlt_of_ne b hb hb') x y hEq12⟩
                have hj : (eE j).1 = b := by simp [j]
                exact hD₂_noE j x z y (fun h => h13 (by rw [h])) hEq13 (by dsimp [E_orig]; rwa [hj])
              · rw [hda₀] at hEq12 hEq13; rw [hdne b hb'] at hEq12; rw [hdne c hc'] at hEq13
                let jb : Fin mE := eE.symm ⟨b, hHit_in_NE b (hlt_of_ne b hb hb') x y hEq12⟩
                let jc : Fin mE := eE.symm ⟨c, hHit_in_NE c (hlt_of_ne c hc hc') x z hEq13⟩
                have hjb : (eE jb).1 = b := by simp [jb]
                have hjc : (eE jc).1 = c := by simp [jc]
                apply Set.disjoint_left.mp hD₂_Z ⟨x, rfl⟩
                by_cases hbc : b = c
                · subst hbc
                  have hyz : y ≠ z := fun h => h23 (by rw [h])
                  left; exact mem_iUnion.mpr ⟨jb, (y, z), ⟨hyz, by dsimp [E_orig]; rw [hjb]; exact hEq12.symm.trans hEq13⟩,
                    by dsimp [E_orig]; rw [hjb]; exact hEq12.symm⟩
                · right
                  have hne_j : jb ≠ jc := fun h => hbc (by rw [← hjb, ← hjc, h])
                  exact mem_iUnion.mpr ⟨jb, mem_iUnion.mpr ⟨jc, mem_iUnion.mpr ⟨hne_j,
                    ⟨(y, z), by dsimp [E_orig]; rw [hjb, hjc]; exact hEq12.symm.trans hEq13,
                      by dsimp [E_orig]; rw [hjb]; exact hEq12.symm⟩⟩⟩⟩
          · by_cases hb' : b = a₀
            · subst b
              by_cases hc' : c = a₀
              · subst c; rw [hda₀] at hEq12 hEq13; rw [hdne a ha'] at hEq12 hEq13
                let j : Fin mE := eE.symm ⟨a, hHit_in_NE a (hlt_of_ne a ha ha') y x hEq12.symm⟩
                have hj : (eE j).1 = a := by simp [j]
                exact hD₂_noE j y z x (fun h => h23 (by rw [h])) (hEq12.symm.trans hEq13) (by dsimp [E_orig]; rw [hj]; exact hEq12.symm)
              · rw [hdne a ha'] at hEq12 hEq13; rw [hda₀] at hEq12; rw [hdne c hc'] at hEq13
                let ja : Fin mE := eE.symm ⟨a, hHit_in_NE a (hlt_of_ne a ha ha') y x hEq12.symm⟩
                let jc : Fin mE := eE.symm ⟨c, hHit_in_NE c (hlt_of_ne c hc hc') y z (hEq12.symm.trans hEq13)⟩
                have hja : (eE ja).1 = a := by simp [ja]
                have hjc : (eE jc).1 = c := by simp [jc]
                apply Set.disjoint_left.mp hD₂_Z ⟨y, rfl⟩
                by_cases hac : a = c
                · subst hac
                  have hxz : x ≠ z := fun h => h13 (by rw [h])
                  left; exact mem_iUnion.mpr ⟨ja, (x, z), ⟨hxz, by dsimp [E_orig]; rw [hja]; exact hEq13⟩,
                    by dsimp [E_orig]; rw [hja]; exact hEq12⟩
                · right
                  have hne_j : ja ≠ jc := fun h => hac (by rw [← hja, ← hjc, h])
                  exact mem_iUnion.mpr ⟨ja, mem_iUnion.mpr ⟨jc, mem_iUnion.mpr ⟨hne_j,
                    ⟨(x, z), by dsimp [E_orig]; rw [hja, hjc]; exact hEq13,
                      by dsimp [E_orig]; rw [hja]; exact hEq12⟩⟩⟩⟩
            · by_cases hc' : c = a₀
              · subst c; rw [hdne a ha'] at hEq12 hEq13; rw [hdne b hb'] at hEq12; rw [hda₀] at hEq13
                let ja : Fin mE := eE.symm ⟨a, hHit_in_NE a (hlt_of_ne a ha ha') z x hEq13.symm⟩
                let jb : Fin mE := eE.symm ⟨b, hHit_in_NE b (hlt_of_ne b hb hb') z y (hEq13.symm.trans hEq12)⟩
                have hja : (eE ja).1 = a := by simp [ja]
                have hjb : (eE jb).1 = b := by simp [jb]
                apply Set.disjoint_left.mp hD₂_Z ⟨z, rfl⟩
                by_cases hab : a = b
                · subst hab
                  have hxy : x ≠ y := fun h => h12 (by rw [h])
                  left; exact mem_iUnion.mpr ⟨ja, (x, y), ⟨hxy, by dsimp [E_orig]; rw [hja]; exact hEq12⟩,
                    by dsimp [E_orig]; rw [hja]; exact hEq13⟩
                · right
                  have hne_j : ja ≠ jb := fun h => hab (by rw [← hja, ← hjb, h])
                  exact mem_iUnion.mpr ⟨ja, mem_iUnion.mpr ⟨jb, mem_iUnion.mpr ⟨hne_j,
                    ⟨(x, y), by dsimp [E_orig]; rw [hja, hjb]; exact hEq12,
                      by dsimp [E_orig]; rw [hja]; exact hEq13⟩⟩⟩⟩
              · rw [hdne a ha'] at hEq12 hEq13; rw [hdne b hb'] at hEq12; rw [hdne c hc'] at hEq13
                exact st.no_triple a b c x y z (hlt_of_ne a ha ha') (hlt_of_ne b hb hb') (hlt_of_ne c hc hc')
                  h12 h13 h23 hEq12 hEq13,
        init_ge := fun a hge => by
          have hne : a ≠ a₀ := fun h => by rw [h, ha₀] at hge; omega
          rw [hdne a hne]; exact st.init_ge a (Nat.le_of_succ_le hge) },
        fun a ha => hdne a (fun h => by rw [h, ha₀] at ha; exact lt_irrefl _ ha)⟩
    · refine ⟨{
        disc := st.disc, sub := st.sub, thin_sub := st.thin_sub, openB_sub := st.openB_sub,
        ext_eq := st.ext_eq, bij := st.bij, self_central := st.self_central, self_tr := st.self_tr,
        balanced := st.balanced, self_no3 := st.self_no3,
        pair_tr := fun a b ha hb => st.pair_tr a b
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) fun h => hex ⟨a, h⟩)
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hb) fun h => hex ⟨b, h⟩),
        no_triple := fun a b c x y z ha hb hc => st.no_triple a b c x y z
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) fun h => hex ⟨a, h⟩)
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hb) fun h => hex ⟨b, h⟩)
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc) fun h => hex ⟨c, h⟩),
        init_ge := fun a hge => st.init_ge a (Nat.le_of_succ_le hge) },
        fun _ _ => rfl⟩
  let S : ∀ n : ℕ, P181S3NegGPState P2 G0 R ρ hρ0 hρ1 enum n :=
    Nat.rec st₀ fun n st => (hStepEx n st).choose
  have hS_stab : ∀ n a, enum a < n → (S (n + 1)).disc a = (S n).disc a :=
    fun n a ha => (hStepEx n (S n)).choose_spec a ha
  have hS_eq : ∀ n m a, enum a < n → n ≤ m → (S m).disc a = (S n).disc a := by
    intro n m a ha hnm
    induction m with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hnm with rfl | hlt
      · rfl
      · exact (hS_stab k a (lt_of_lt_of_le ha (Nat.le_of_lt_succ hlt))).trans (ih (Nat.le_of_lt_succ hlt))
  let D_fin (a : α) : CInfFramedDisc (G0 a).b := (S (enum a + 1)).disc a
  have hD_fin_eq : ∀ n a, enum a < n → D_fin a = (S n).disc a :=
    fun n a ha => (hS_eq (enum a + 1) n a (Nat.lt_succ_self _) ha).symm
  let G7_neg_gp : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false}),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ
        ((P2.T6₂ k).D_o t.1) ((P2.T6₂ k).U_mod t.1) := fun k t =>
    let a : α := ⟨k, t⟩
    let st := S (enum a + 1)
    { b := (G0 a).b, disc := ⟨D_fin a, st.bij a, (G0 a).disc.open_disj_bdy.mono_left (st.openB_sub a)⟩,
      dp_open := fun u hu v hv hne hEq => by
        have hc := st.self_central a ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Subtype.val h))
          (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core])
        exact ⟨hc.1.trans (hR_lt a), hc.2.trans (hR_lt a)⟩,
      transverse := fun u hu v hv hne hEq =>
        (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp
          (st.self_tr a ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Subtype.val h))
            (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core])),
      no_triple := fun u hu v hv w hw h12 h13 => by
        by_contra hnot; push Not at hnot
        exact st.self_no3 a ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩
          (fun h => hnot.1 (congrArg Subtype.val h))
          (fun h => hnot.2.1 (congrArg Subtype.val h))
          (fun h => hnot.2.2 (congrArg Subtype.val h))
          (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core])
          (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]),
      balanced := st.balanced a,
      collar := (G0 a).collar.trans (p1bStep3_collar_of_extMap_eq_norm_ge (hR_lt a) (st.ext_eq a)).symm,
      D_diffeo := (G0 a).D_diffeo, D_germ := (G0 a).D_germ,
      model_open := (G0 a).model_open, model_disk := (G0 a).model_disk }
  have hGlobal_tr : ∀ (a b : α) (x y : ClosedD2), (a, x) ≠ (b, y) →
      (D_fin a).core x = (D_fin b).core y →
      ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
      manifoldTransverseSign4D P.orient (discCoreMap4D (D_fin a)) (discCoreMap4D (D_fin b)) x.1 y.1 ≠ 0 := by
    intro a b x y hne hEq
    let N := max (enum a) (enum b) + 1
    have haN : enum a < N := Nat.lt_succ_of_le (le_max_left _ _)
    have hbN : enum b < N := Nat.lt_succ_of_le (le_max_right _ _)
    rw [hD_fin_eq N a haN, hD_fin_eq N b hbN] at hEq ⊢
    have hxy_lt : ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := by
      by_cases hab : a = b
      · subst hab
        have h := (S N).self_central a x y (fun h => hne (by rw [h])) hEq
        exact ⟨h.1.trans (hR_lt a), h.2.trans (hR_lt a)⟩
      · have h := hPairCentral hab _ _ ((S N).thin_sub a) ((S N).thin_sub b)
          ((S N).ext_eq a) ((S N).ext_eq b) x y hEq
        exact ⟨h.1.trans (hR_lt a), h.2.trans (hR_lt b)⟩
    have hsgn : manifoldTransverseSign4D P.orient (discCoreMap4D ((S N).disc a)) (discCoreMap4D ((S N).disc b)) x.1 y.1 ≠ 0 := by
      by_cases hab : a = b
      · subst hab; exact (S N).self_tr a x y (fun h => hne (by rw [h])) hEq
      · exact (S N).pair_tr a b haN hbN hab x y hEq
    exact ⟨hxy_lt.1, hxy_lt.2, hsgn⟩
  refine ⟨G7_neg_gp, ?_, ?_, ?_, ?_, ?_, hGlobal_tr, ?_, ?_⟩
  · intro k t u hu
    let ud : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu.le⟩
    have h1 : (G7_neg_gp k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) =
        (D_fin ⟨k, t⟩).framing (ud, ⟨0, mem_closedBall_self zero_le_one⟩) :=
      (D_fin ⟨k, t⟩).extMap_eq (ud, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [h1]
    exact Set.disjoint_left.mp (hG0_openB_base ⟨k, t⟩)
      ((S (enum ⟨k, t⟩ + 1)).openB_sub ⟨k, t⟩ ⟨(ud, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hu, rfl⟩)
  · intro k t l hkl
    exact Set.disjoint_left.mpr fun _ hx hxl =>
      (hG0_V ⟨k, t⟩ ((S (enum ⟨k, t⟩ + 1)).sub ⟨k, t⟩ hx)).1.2 (mem_iUnion.mpr ⟨⟨l, hkl.symm⟩, hxl⟩)
  · intro k t
    exact Set.disjoint_left.mpr fun _ hx hobs =>
      (hG0_V ⟨k, t⟩ ((S (enum ⟨k, t⟩ + 1)).sub ⟨k, t⟩ hx)).1.1.2 hobs
  · intro k t
    exact Set.disjoint_left.mpr fun _ hx hZ =>
      (hG0_V ⟨k, t⟩ ((S (enum ⟨k, t⟩ + 1)).sub ⟨k, t⟩ hx)).2 hZ
  · intro k t _ hx
    exact (hG0_V ⟨k, t⟩ ((S (enum ⟨k, t⟩ + 1)).sub ⟨k, t⟩ hx)).1.1.1
  · intro a b
    by_cases hab : a = b
    · subst hab
      have hfin := (p1bStep3_collar_stability_self P.orient (D_fin a) ((S (enum a + 1)).bij a)
        (fun x y hne hEq => ⟨(hGlobal_tr a a x y (fun h => hne (by simpa using h)) hEq).1,
          (hGlobal_tr a a x y (fun h => hne (by simpa using h)) hEq).2.1⟩)
        (fun x y hne hEq => (hGlobal_tr a a x y (fun h => hne (by simpa using h)) hEq).2.2)).1
      exact hfin.subset fun p hp => ⟨fun h => hp.1 (by rw [h]), hp.2⟩
    · have hfin := (p1bStep3_collar_stability_disc P.orient (D_fin a) ((S (enum a + 1)).bij a) (D_fin b)
        (fun x y hEq => ⟨(hGlobal_tr a b x y (fun h => hab (congrArg Prod.fst h)) hEq).1,
          (hGlobal_tr a b x y (fun h => hab (congrArg Prod.fst h)) hEq).2.1⟩)
        (fun x y hEq => (hGlobal_tr a b x y (fun h => hab (congrArg Prod.fst h)) hEq).2.2)).1
      exact hfin.subset fun p hp => hp.2
  · intro a b c x y z h12 h13 h23 hEq12
    let N := max (enum a) (max (enum b) (enum c)) + 1
    have haN : enum a < N := Nat.lt_succ_of_le (le_max_left _ _)
    have hbN : enum b < N := Nat.lt_succ_of_le ((le_max_left _ _).trans (le_max_right _ _))
    have hcN : enum c < N := Nat.lt_succ_of_le ((le_max_right _ _).trans (le_max_right _ _))
    change (D_fin a).core x = (D_fin b).core y at hEq12
    change (D_fin a).core x ≠ (D_fin c).core z
    rw [hD_fin_eq N a haN, hD_fin_eq N b hbN] at hEq12
    rw [hD_fin_eq N a haN, hD_fin_eq N c hcN]
    exact (S N).no_triple a b c x y z haN hbN hcN h12 h13 h23 hEq12

end Step2NegGlobalGenPos

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_p181s3_half2_budget_sanity
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_outletDisk_compressNormal_open_disj_base
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_build_pos_rooms
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_neg_global_genPos
