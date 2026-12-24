import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SmoothMorseLayerRegularStrip5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SmoothMorseLayerAnnularAndModel5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 2B Step 1 (Part C) — Wall-Free Adapted Index-2 Vector Field, Exact Morse-Ball Calculus,
and Global Obstacle-Avoiding Flow (`AdaptedMorse2StripData5D`, `ObstacleAvoidingFlow5D`)

This module constructs the dynamical core for unconditional wall-trapped 5D Morse index-2 handle
layer extraction on ANY smooth metrizable second-countable 5-manifold `X`, using ONLY standard
foundations (`propext`, `Classical.choice`, `Quot.sound`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

/-! ## Part 1 — General Wall-Free Slab Adaptation (`AdaptedMorse2StripData5D`) -/

section WallFreeSlabAdaptationGen5D

/-- Open wall-free slab `n : ℕ` on an arbitrary space `X` relative to `(r_sm, slabCut, δ_wall)`. -/
def wallFreeSlabOn {X : Type*} (r_sm : X → ℝ) (slabCut δ_wall : ℕ → ℝ) : ℕ → Set X
  | 0 => {w | r_sm w < slabCut 0 - δ_wall 0}
  | m + 1 => {w | slabCut m + δ_wall m < r_sm w ∧ r_sm w < slabCut (m + 1) - δ_wall (m + 1)}

lemma isOpen_wallFreeSlabOn {X : Type*} [TopologicalSpace X] {r_sm : X → ℝ}
    (hr_cont : Continuous r_sm) (slabCut δ_wall : ℕ → ℝ) (n : ℕ) :
    IsOpen (wallFreeSlabOn r_sm slabCut δ_wall n) := by
  cases n with
  | zero => exact isOpen_lt hr_cont continuous_const
  | succ m =>
    exact (isOpen_lt continuous_const hr_cont).inter (isOpen_lt hr_cont continuous_const)

lemma wallFreeSlabOn_lt_slabCut {X : Type*} {r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ}
    (hδ_pos : ∀ k, 0 < δ_wall k) {n : ℕ} {w : X}
    (hw : w ∈ wallFreeSlabOn r_sm slabCut δ_wall n) :
    r_sm w < slabCut n := by
  cases n with
  | zero =>
    have h1 : r_sm w < slabCut 0 - δ_wall 0 := hw
    linarith [hδ_pos 0]
  | succ m =>
    have h1 : r_sm w < slabCut (m + 1) - δ_wall (m + 1) := hw.2
    linarith [hδ_pos (m + 1)]

lemma wallFreeSlabOn_gt_slabCut {X : Type*} {r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ}
    (hδ_pos : ∀ k, 0 < δ_wall k) {m : ℕ} {w : X}
    (hw : w ∈ wallFreeSlabOn r_sm slabCut δ_wall (m + 1)) :
    slabCut m < r_sm w := by
  have h1 : slabCut m + δ_wall m < r_sm w := hw.1
  linarith [hδ_pos m]

lemma pairwise_disjoint_wallFreeSlabOn {X : Type*} {r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut) (hδ_pos : ∀ k, 0 < δ_wall k) :
    Pairwise (Disjoint on wallFreeSlabOn r_sm slabCut δ_wall) := by
  intro n₁ n₂ hne
  wlog hlt : n₁ < n₂ generalizing n₁ n₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  change Disjoint (wallFreeSlabOn r_sm slabCut δ_wall n₁) (wallFreeSlabOn r_sm slabCut δ_wall n₂)
  rw [Set.disjoint_left]
  intro w hw1 hw2
  have h1 : r_sm w < slabCut n₁ := wallFreeSlabOn_lt_slabCut hδ_pos hw1
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n₂ ≠ 0) with ⟨m, rfl⟩
  have h2 : slabCut m + δ_wall m < r_sm w := hw2.1
  have h3 : slabCut n₁ ≤ slabCut m := hslab_mono.monotone (by omega)
  linarith [hδ_pos m]

lemma wallFreeSlabOn_disjoint_wall {X : Type*} {r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut) (hδ_pos : ∀ k, 0 < δ_wall k)
    (hδ_sep : ∀ k, slabCut k + δ_wall k < slabCut (k + 1) - δ_wall (k + 1))
    {n k : ℕ} {w : X} (hw : w ∈ wallFreeSlabOn r_sm slabCut δ_wall n) :
    δ_wall k < |r_sm w - slabCut k| := by
  have hmono_lo : ∀ i j, i < j → slabCut i + δ_wall i < slabCut j - δ_wall j := by
    intro i j hij
    induction hij with
    | refl => exact hδ_sep i
    | @step m hm ih =>
      have h1 := hδ_sep m
      linarith [hδ_pos m]
  by_cases hkn : k < n
  · rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
    have hkm : k ≤ m := by omega
    have h1 : slabCut m + δ_wall m < r_sm w := hw.1
    have h2 : slabCut k + δ_wall k ≤ slabCut m + δ_wall m := by
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · exact le_rfl
      · linarith [hmono_lo k m hlt, hδ_pos m]
    rw [abs_of_pos (by linarith [hδ_pos k])]
    linarith
  · have hnk : n ≤ k := not_lt.mp hkn
    have h1 : r_sm w < slabCut n - δ_wall n := by
      cases n with
      | zero => exact hw
      | succ m => exact hw.2
    have h2 : slabCut n - δ_wall n ≤ slabCut k - δ_wall k := by
      rcases eq_or_lt_of_le hnk with rfl | hlt
      · exact le_rfl
      · linarith [hmono_lo n k hlt, hδ_pos n]
    rw [abs_of_neg (by linarith [hδ_pos k])]
    linarith

lemma exists_wallFreeSlabOn_of_no_wall {X : Type*} {r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ}
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    {w : X} (hnowall : ∀ k, δ_wall k < |r_sm w - slabCut k|) :
    ∃ n : ℕ, w ∈ wallFreeSlabOn r_sm slabCut δ_wall n := by
  classical
  have hex : ∃ n : ℕ, r_sm w < slabCut n := by
    obtain ⟨N, hN⟩ := hslab_unbdd w
    exact ⟨2 * N + 2, hN⟩
  let n₀ : ℕ := Nat.find hex
  have hlt : r_sm w < slabCut n₀ := Nat.find_spec hex
  have hlt_sub : r_sm w < slabCut n₀ - δ_wall n₀ := by
    have hnw := hnowall n₀
    rw [abs_of_neg (by linarith)] at hnw
    linarith
  cases hn_eq : n₀ with
  | zero =>
    refine ⟨0, ?_⟩
    rw [hn_eq] at hlt_sub
    exact hlt_sub
  | succ m =>
    refine ⟨m + 1, ?_, ?_⟩
    · have hnot : ¬ r_sm w < slabCut m := Nat.find_min hex (by omega)
      have hge : slabCut m ≤ r_sm w := not_lt.mp hnot
      have hnw := hnowall m
      rw [abs_of_nonneg (by linarith)] at hnw
      linarith
    · rw [hn_eq] at hlt_sub
      exact hlt_sub

/-- Canonical subtype of critical points of `F` in the strip `F⁻¹([a, b])`. -/
abbrev CritInStrip5D {X : Type*} [TopologicalSpace X] [ChartedSpace Euc5 X]
    [IsManifold (𝓘(ℝ, Euc5)) ∞ X] (F : X → ℝ) (a b : ℝ) : Type _ :=
  {p : X // a ≤ F p ∧ F p ≤ b ∧ IsCriticalPt 5 F p}

private lemma contDiff_morseGradVec_2_5 : ContDiff ℝ ∞ (morseGradVec 2 5) := by
  let L : Euc5 →ₗ[ℝ] Euc5 :=
    { toFun := morseGradVec 2 5
      map_add' := fun x y => by ext i; unfold morseGradVec; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c x => by
        ext i; unfold morseGradVec; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  exact L.toContinuousLinearMap.contDiff

private lemma chartVec_pushforwardChart_gen5d
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    (φ : OpenPartialHomeomorph X Euc5)
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ φ.source)
    (hφs_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ.symm φ.target)
    (v : Euc5 → Euc5) (hv_sm : ContDiff ℝ ∞ v)
    (χ : X → ℝ) (hχ_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ χ)
    (K_supp : Set X) (hK_closed : IsClosed K_supp) (hK_sub : K_supp ⊆ φ.source)
    (hχ_van : ∀ x ∉ K_supp, χ x = 0)
    {y : Euc5} (hy : y ∈ φ.target) :
    chartVec φ (SmoothVectorField.pushforwardChart φ hφ_sm hφs_sm v hv_sm χ hχ_sm K_supp
      hK_closed hK_sub hχ_van).toFun y = χ (φ.symm y) • v y := by
  classical
  have hsrc : φ.symm y ∈ φ.source := φ.map_target hy
  have hright : φ (φ.symm y) = y := φ.right_inv hy
  have hcast : ∀ {w₁ w₂ : X} (h : w₁ = w₂) (u : TangentSpace (𝓘(ℝ, Euc5)) w₁),
      mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ w₂ (h ▸ u) =
        mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ w₁ u := by
    intro w₁ w₂ h; subst h; intro u; rfl
  unfold chartVec
  change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ (φ.symm y)
    (if hxe : φ.symm y ∈ φ.source then
        χ (φ.symm y) • (φ.left_inv hxe ▸
          (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ.symm (φ (φ.symm y)) (v (φ (φ.symm y))) :
            TangentSpace (𝓘(ℝ, Euc5)) (φ.symm (φ (φ.symm y)))))
      else 0) = _
  simp only [hsrc, ↓reduceDIte, map_smul]
  congr 1
  rw [hcast (φ.left_inv hsrc), hright]
  have hφ_diff : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ (φ.symm y) :=
    (hφ_sm.contMDiffAt (φ.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
  have hφs_diff : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ.symm y :=
    (hφs_sm.contMDiffAt (φ.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc5)) (I' := 𝓘(ℝ, Euc5)) (I'' := 𝓘(ℝ, Euc5)) y hφ_diff hφs_diff
  have h1 : (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (φ ∘ φ.symm) y (v y) : Euc5) =
      (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ (φ.symm y)
        (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ.symm y (v y)) : Euc5) :=
    congrArg (fun L => L (v y)) hcomp
  have hev : (φ ∘ φ.symm) =ᶠ[𝓝 y] id := by
    filter_upwards [φ.open_target.mem_nhds hy] with z hz; exact φ.right_inv hz
  have hmf_eq_fd : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (φ ∘ φ.symm) y =
      fderiv ℝ (φ ∘ φ.symm) y := by
    have hm : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (φ ∘ φ.symm) y :=
      hφ_diff.comp y hφs_diff
    ext w
    simp [mfderiv, hm, writtenInExtChartAt, extChartAt, fderivWithin_univ]
    rfl
  have hfd_id : fderiv ℝ (φ ∘ φ.symm) y = ContinuousLinearMap.id ℝ Euc5 := by
    rw [hev.fderiv_eq, (hasFDerivAt_id y).fderiv]
  change (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ (φ.symm y)
    (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ.symm y (v y)) : Euc5) = v y
  rw [← h1]
  exact congrArg (fun L : Euc5 →L[ℝ] Euc5 => L (v y)) (hmf_eq_fd.trans hfd_id)

private lemma exists_pairwise_disjoint_open_nhds_fin_gen {α : Type*} [MetricSpace α]
    {N : ℕ} {q : Fin N → α} (hq : Function.Injective q) :
    ∃ V : Fin N → Set α, (∀ i, IsOpen (V i)) ∧ (∀ i, q i ∈ V i) ∧ Pairwise (Disjoint on V) := by
  by_cases hN : N ≤ 1
  · refine ⟨fun _ => Set.univ, fun _ => isOpen_univ, fun _ => Set.mem_univ _, fun i j hij => ?_⟩
    exact absurd (Fin.ext (by omega)) hij
  · let pairs : Finset (Fin N × Fin N) := Finset.univ.filter fun p => p.1 ≠ p.2
    have hp_ne : pairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairs]⟩
    let d_min : ℝ := pairs.inf' hp_ne fun p => dist (q p.1) (q p.2)
    have hd_pos : 0 < d_min := (Finset.lt_inf'_iff hp_ne).mpr fun p hp =>
      dist_pos.mpr (fun heq => (Finset.mem_filter.mp hp).2 (hq heq))
    refine ⟨fun i => Metric.ball (q i) (d_min / 3), fun _ => Metric.isOpen_ball,
      fun i => Metric.mem_ball_self (by positivity), fun i j hij => ?_⟩
    change Disjoint (Metric.ball (q i) (d_min / 3)) (Metric.ball (q j) (d_min / 3))
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hle : d_min ≤ dist (q i) (q j) :=
      Finset.inf'_le (fun p : Fin N × Fin N => dist (q p.1) (q p.2))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
    have htr := dist_triangle (q i) x (q j)
    rw [Metric.mem_ball, dist_comm] at hxi
    rw [Metric.mem_ball] at hxj
    linarith

/-- **Global Adapted Index-2 Wall-Trapped Strip Data (`AdaptedMorse2StripData5D`)**:
Bundles the globally smooth wall-trapped Morse-adapted vector field `X_glob`, pairwise disjoint
wall-free Morse balls `(φ p, R p)` around every critical point `p : CritInStrip5D F a b`, and
uniform-neighborhood handle radii `ε p > 0` satisfying `ε p ≤ R q ^ 2 / 1000` for all reachable
critical points `q` (`slabOf q ≤ slabOf p + 4`)! -/
structure AdaptedMorse2StripData5D
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    (F r_sm : X → ℝ) (slabCut δ_wall : ℕ → ℝ) (a v b : ℝ) where
  X_glob : SmoothVectorField 5 X
  X_glob_walls : HasAlternatingWallSignsOn r_sm slabCut δ_wall true X_glob
  X_glob_nonneg : ∀ w, a ≤ F w → F w ≤ b → 0 ≤ X_glob.lieDeriv F w
  X_glob_pos_iff : ∀ w, a ≤ F w → F w ≤ b → (0 < X_glob.lieDeriv F w ↔ ¬ IsCriticalPt 5 F w)
  slabOf : CritInStrip5D F a b → ℕ
  slabOf_mem : ∀ p, p.1 ∈ wallFreeSlabOn r_sm slabCut δ_wall (slabOf p)
  slabOf_fin : ∀ m : ℕ, {p : CritInStrip5D F a b | slabOf p ≤ m}.Finite
  φ : CritInStrip5D F a b → OpenPartialHomeomorph X Euc5
  φ_src : ∀ p, p.1 ∈ (φ p).source
  φ_zero : ∀ p, φ p p.1 = 0
  φ_sm : ∀ p, ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (φ p) (φ p).source
  φ_symm_sm : ∀ p, ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (φ p).symm (φ p).target
  φ_quad : ∀ p, ∀ y ∈ (φ p).target, F ((φ p).symm y) = v + morseQuad 2 5 y
  R : CritInStrip5D F a b → ℝ
  R_pos : ∀ p, 0 < R p
  R_sq_lt : ∀ p, R p ^ 2 < min (v - a) (b - v) / 4
  cbR_sub_tgt : ∀ p, Metric.closedBall (0 : Euc5) (R p) ⊆ (φ p).target
  BR_sub_slab : ∀ p, (φ p).symm '' Metric.closedBall (0 : Euc5) (R p) ⊆
    wallFreeSlabOn r_sm slabCut δ_wall (slabOf p)
  BR_disj : Pairwise (fun p₁ p₂ : CritInStrip5D F a b =>
    Disjoint ((φ p₁).symm '' Metric.closedBall (0 : Euc5) (R p₁))
      ((φ p₂).symm '' Metric.closedBall (0 : Euc5) (R p₂)))
  X_glob_morse : ∀ p, ∀ y ∈ Metric.closedBall (0 : Euc5) (R p / 2),
    chartVec (φ p) X_glob.toFun y = morseGradVec 2 5 y
  ε : CritInStrip5D F a b → ℝ
  ε_pos : ∀ p, 0 < ε p
  ε_le_gap : ∀ p, ε p ≤ min (v - a) (b - v) / 4000
  ε_le_near : ∀ p q, slabOf q ≤ slabOf p + 4 → ε p ≤ R q ^ 2 / 1000

lemma AdaptedMorse2StripData5D.ε_le_R
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) (p : CritInStrip5D F a b) :
    D.ε p ≤ D.R p ^ 2 / 1000 :=
  D.ε_le_near p p (by omega)

lemma AdaptedMorse2StripData5D.BR_sub_int_strip
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b) {y : Euc5} (hy : y ∈ Metric.closedBall (0 : Euc5) (D.R p)) :
    a < F ((D.φ p).symm y) ∧ F ((D.φ p).symm y) < b := by
  have hy_tgt : y ∈ (D.φ p).target := D.cbR_sub_tgt p hy
  rw [D.φ_quad p y hy_tgt, morseQuad_eq_pos_sub_neg]
  have hny : ‖y‖ ≤ D.R p := mem_closedBall_zero_iff.mp hy
  have hysq : ‖y‖ ^ 2 ≤ D.R p ^ 2 := by nlinarith [norm_nonneg y, D.R_pos p]
  have hsum : negNormSq 2 5 y + posNormSq 2 5 y = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
    simp [negNormSq, posNormSq, Finset.sum_filter, Fin.sum_univ_five, Real.norm_eq_abs]
    ring
  have hneg_nn : 0 ≤ negNormSq 2 5 y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpos_nn : 0 ≤ posNormSq 2 5 y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hRlt := D.R_sq_lt p
  have h1 : D.R p ^ 2 < (v - a) / 4 := lt_of_lt_of_le hRlt (by linarith [min_le_left (v - a) (b - v)])
  have h2 : D.R p ^ 2 < (b - v) / 4 := lt_of_lt_of_le hRlt (by linarith [min_le_right (v - a) (b - v)])
  constructor <;> linarith

set_option maxHeartbeats 1200000 in
/-- **Unconditional Construction of `AdaptedMorse2StripData5D`** on ANY smooth metrizable
second-countable 5-manifold `X` with wall-free same-level index-2 critical points in `[a, b]`. -/
theorem exists_adapted_morse2_strip_data_5d
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    (hδ_sep : ∀ k, slabCut k + δ_wall k < slabCut (k + 1) - δ_wall (k + 1))
    {X_vf : SmoothVectorField 5 X}
    (hX_walls : HasAlternatingWallSignsOn r_sm slabCut δ_wall true X_vf)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    (hX_nn : ∀ w, a ≤ F w → F w ≤ b → 0 ≤ X_vf.lieDeriv F w)
    (hX_pos : ∀ w, a ≤ F w → F w ≤ b → (0 < X_vf.lieDeriv F w ↔ ¬ IsCriticalPt 5 F w))
    (hcrit_val : ∀ p : X, a ≤ F p → F p ≤ b → IsCriticalPt 5 F p → F p = v)
    (hcrit_wallFree : ∀ p : X, a ≤ F p → F p ≤ b → IsCriticalPt 5 F p →
      ∀ k : ℕ, δ_wall k < |r_sm p - slabCut k|)
    (hcrit_fin : ∀ k : ℕ, {p : X | r_sm p ≤ slabCut k ∧ a ≤ F p ∧ F p ≤ b ∧ IsCriticalPt 5 F p}.Finite)
    (hcrit_morse2 : ∀ p : X, a ≤ F p → F p ≤ b → IsCriticalPt 5 F p →
      ∃ φ : OpenPartialHomeomorph X Euc5,
        p ∈ φ.source ∧ φ p = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.target, F (φ.symm y) = F p + morseQuad 2 5 y) :
    Nonempty (AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) := by
  classical
  have hgap_pos : 0 < min (v - a) (b - v) := lt_min (by linarith) (by linarith)
  let critInSlab : ℕ → Set X := fun n =>
    {p | a ≤ F p ∧ F p ≤ b ∧ IsCriticalPt 5 F p ∧ p ∈ wallFreeSlabOn r_sm slabCut δ_wall n}
  have hcritSlab_fin : ∀ n : ℕ, (critInSlab n).Finite := fun n =>
    (hcrit_fin n).subset fun p hp =>
      ⟨(wallFreeSlabOn_lt_slabCut hδ_pos hp.2.2.2).le, hp.1, hp.2.1, hp.2.2.1⟩
  have hslab_build : ∀ n : ℕ,
      ∃ (X_n : SmoothVectorField 5 X) (K_n : Set X)
        (φ_n : critInSlab n → OpenPartialHomeomorph X Euc5) (R_n : critInSlab n → ℝ),
        IsCompact K_n ∧ K_n ⊆ wallFreeSlabOn r_sm slabCut δ_wall n ∧
        (∀ w ∉ K_n, X_n.toFun w = X_vf.toFun w) ∧
        (∀ w, a ≤ F w → F w ≤ b → 0 ≤ X_n.lieDeriv F w) ∧
        (∀ w, a ≤ F w → F w ≤ b → (0 < X_n.lieDeriv F w ↔ ¬ IsCriticalPt 5 F w)) ∧
        (∀ p : critInSlab n, p.1 ∈ (φ_n p).source ∧ φ_n p p.1 = 0 ∧
          ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (φ_n p) (φ_n p).source ∧
          ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (φ_n p).symm (φ_n p).target ∧
          (∀ y ∈ (φ_n p).target, F ((φ_n p).symm y) = v + morseQuad 2 5 y) ∧
          0 < R_n p ∧ R_n p ^ 2 < min (v - a) (b - v) / 4 ∧
          Metric.closedBall (0 : Euc5) (R_n p) ⊆ (φ_n p).target ∧
          (φ_n p).symm '' Metric.closedBall (0 : Euc5) (R_n p) ⊆ wallFreeSlabOn r_sm slabCut δ_wall n ∧
          ∀ y ∈ Metric.closedBall (0 : Euc5) (R_n p / 2),
            chartVec (φ_n p) X_n.toFun y = morseGradVec 2 5 y) ∧
        Pairwise (fun p₁ p₂ : critInSlab n =>
          Disjoint ((φ_n p₁).symm '' Metric.closedBall (0 : Euc5) (R_n p₁))
            ((φ_n p₂).symm '' Metric.closedBall (0 : Euc5) (R_n p₂))) := by
    intro n
    let Ffin : Finset X := (hcritSlab_fin n).toFinset
    let N : ℕ := Ffin.card
    let eFin : Fin N ≃ critInSlab n :=
      (Ffin.equivFin.symm).trans (Equiv.subtypeEquivRight fun x => (hcritSlab_fin n).mem_toFinset)
    let q : Fin N → X := fun i => (eFin i).1
    have hq_inj : Function.Injective q := fun i j h => eFin.injective (Subtype.ext h)
    have hchart_ex : ∀ i : Fin N,
        ∃ φ : OpenPartialHomeomorph X Euc5,
          q i ∈ φ.source ∧ φ (q i) = 0 ∧
          ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ φ.source ∧
          ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ.symm φ.target ∧
          ∀ y ∈ φ.target, F (φ.symm y) = v + morseQuad 2 5 y := by
      intro i
      have hp := (eFin i).2
      obtain ⟨φ, hsrc, hφ0, hφ_sm, hφs_sm, hquad⟩ := hcrit_morse2 (q i) hp.1 hp.2.1 hp.2.2.1
      have hval : F (q i) = v := hcrit_val (q i) hp.1 hp.2.1 hp.2.2.1
      exact ⟨φ, hsrc, hφ0, hφ_sm, hφs_sm, fun y hy => by rw [hquad y hy, hval]⟩
    choose φ hφ_src hφ_zero hφ_sm hφs_sm hquad using hchart_ex
    obtain ⟨V_sep, hVsep_open, hq_Vsep, hVsep_disj⟩ :=
      exists_pairwise_disjoint_open_nhds_fin_gen hq_inj
    have hR_ex : ∀ i : Fin N, ∃ R : ℝ, 0 < R ∧ R ^ 2 < min (v - a) (b - v) / 4 ∧
        Metric.closedBall (0 : Euc5) R ⊆ (φ i).target ∧
        (φ i).symm '' Metric.closedBall (0 : Euc5) R ⊆ wallFreeSlabOn r_sm slabCut δ_wall n ∩ V_sep i := by
      intro i
      let Vi : Set X := wallFreeSlabOn r_sm slabCut δ_wall n ∩ V_sep i
      have hVi_open : IsOpen Vi := (isOpen_wallFreeSlabOn hr_sm.continuous slabCut δ_wall n).inter (hVsep_open i)
      have hopen_tgt : IsOpen ((φ i).target ∩ (φ i).symm ⁻¹' Vi) :=
        (φ i).continuousOn_symm.isOpen_inter_preimage (φ i).open_target hVi_open
      have h0_mem : (0 : Euc5) ∈ (φ i).target ∩ (φ i).symm ⁻¹' Vi :=
        ⟨by rw [← hφ_zero i]; exact (φ i).map_source (hφ_src i), by
          rw [Set.mem_preimage, ← hφ_zero i, (φ i).left_inv (hφ_src i)]
          exact ⟨(eFin i).2.2.2.2, hq_Vsep i⟩⟩
      obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hopen_tgt 0 h0_mem
      let R : ℝ := min (r₀ / 2) (Real.sqrt (min (v - a) (b - v) / 8))
      have hR_pos : 0 < R := lt_min (half_pos hr₀_pos) (Real.sqrt_pos.mpr (by positivity))
      have hR_lt_r0 : R < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos)
      have hR_sq : R ^ 2 < min (v - a) (b - v) / 4 := by
        have h1 : R ≤ Real.sqrt (min (v - a) (b - v) / 8) := min_le_right _ _
        have h2 : R ^ 2 ≤ min (v - a) (b - v) / 8 := by
          have := Real.sq_sqrt (show (0 : ℝ) ≤ min (v - a) (b - v) / 8 by positivity)
          nlinarith [hR_pos, Real.sqrt_nonneg (min (v - a) (b - v) / 8)]
        linarith
      refine ⟨R, hR_pos, hR_sq,
        (Metric.closedBall_subset_ball hR_lt_r0).trans (hr₀_sub.trans Set.inter_subset_left), ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact (hr₀_sub (Metric.closedBall_subset_ball hR_lt_r0 hy)).2
    choose R hR_pos hR_sq hcbR hBR_Vi using hR_ex
    let χ_data := fun i : Fin N =>
      chartBump (φ i) (hφ_sm i) (0 : Euc5) (r₁ := R i / 2) (r₂ := 3 * R i / 4)
        (half_pos (hR_pos i)) (by linarith [hR_pos i])
        ((Metric.closedBall_subset_closedBall (by linarith [hR_pos i])).trans (hcbR i))
    let χm_data := fun i : Fin N =>
      chartBump (φ i) (hφ_sm i) (0 : Euc5) (r₁ := 4 * R i / 5) (r₂ := 9 * R i / 10)
        (by linarith [hR_pos i]) (by linarith [hR_pos i])
        ((Metric.closedBall_subset_closedBall (by linarith [hR_pos i])).trans (hcbR i))
    let χ : Fin N → X → ℝ := fun i => (χ_data i).1
    let χm : Fin N → X → ℝ := fun i => (χm_data i).1
    let K_i : Fin N → Set X := fun i => (φ i).symm '' Metric.closedBall (0 : Euc5) (3 * R i / 4)
    let Km_i : Fin N → Set X := fun i => (φ i).symm '' Metric.closedBall (0 : Euc5) (9 * R i / 10)
    have hBR_disj : Pairwise (fun i₁ i₂ : Fin N =>
        Disjoint ((φ i₁).symm '' Metric.closedBall (0 : Euc5) (R i₁))
          ((φ i₂).symm '' Metric.closedBall (0 : Euc5) (R i₂))) := fun i₁ i₂ hne =>
      (hVsep_disj hne).mono ((hBR_Vi i₁).trans Set.inter_subset_right)
        ((hBR_Vi i₂).trans Set.inter_subset_right)
    have hKm_sub_BR : ∀ i, Km_i i ⊆ (φ i).symm '' Metric.closedBall (0 : Euc5) (R i) := fun i =>
      Set.image_mono (Metric.closedBall_subset_closedBall (by linarith [hR_pos i]))
    have hK_sub_Km : ∀ i, K_i i ⊆ Km_i i := fun i =>
      Set.image_mono (Metric.closedBall_subset_closedBall (by linarith [hR_pos i]))
    have hK_disj : Pairwise (Disjoint on K_i) := fun i₁ i₂ hne =>
      (hBR_disj hne).mono ((hK_sub_Km i₁).trans (hKm_sub_BR i₁)) ((hK_sub_Km i₂).trans (hKm_sub_BR i₂))
    let X_morse : Fin N → SmoothVectorField 5 X := fun i =>
      SmoothVectorField.pushforwardChart (φ i) (hφ_sm i) (hφs_sm i)
        (morseGradVec 2 5) contDiff_morseGradVec_2_5
        (χm i) (χm_data i).2.1 (Km_i i) (χm_data i).2.2.2.2.2.1.isClosed (χm_data i).2.2.2.2.2.2
        (χm_data i).2.2.2.2.1
    let χ_tot : X → ℝ := fun w => ∑ i : Fin N, χ i w
    have hχtot_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ χ_tot :=
      ContMDiff.sum fun i _ => (χ_data i).2.1
    let X_a : SmoothVectorField 5 X :=
      (X_vf.smul (fun w => 1 - χ_tot w) (contMDiff_const.sub hχtot_sm)).add
        (SmoothVectorField.finSum Finset.univ fun i => (X_morse i).smul (χ i) (χ_data i).2.1)
    have hXm_lie : ∀ (i : Fin N) (w : X), w ∈ K_i i →
        (X_morse i).lieDeriv F w = 2 * ‖φ i w‖ ^ 2 := by
      intro i w hw
      have hw_src : w ∈ (φ i).source := (χ_data i).2.2.2.2.2.2 hw
      have hw_χm : χm i w = 1 :=
        (χm_data i).2.2.2.1 w
          (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith [hR_pos i])) hw)
      rw [SmoothVectorField.lieDeriv_pushforwardChart _ _ _ _ _ _ _ _ _ _ _ hF_sm hw_src, hw_χm, one_mul]
      have hev : (F ∘ (φ i).symm) =ᶠ[𝓝 (φ i w)] fun y => v + morseQuad 2 5 y := by
        filter_upwards [(φ i).open_target.mem_nhds ((φ i).map_source hw_src)] with y hy
        exact hquad i y hy
      rw [hev.fderiv_eq]
      have hq_diff : DifferentiableAt ℝ (morseQuad 2 5) (φ i w) := by
        have hEq : morseQuad 2 5 = fun y => posNormSq 2 5 y - negNormSq 2 5 y :=
          funext (morseQuad_eq_pos_sub_neg 2 5)
        rw [hEq]
        exact ((hasFDerivAt_posNormSq 2 5 (φ i w)).sub (hasFDerivAt_negNormSq 2 5 (φ i w))).differentiableAt
      rw [(hq_diff.hasFDerivAt.const_add v).fderiv, fderiv_morseQuad_morseGradVec]
    have hXa_out : ∀ w : X, (∀ i, w ∉ K_i i) → X_a.toFun w = X_vf.toFun w := by
      intro w hw
      have hχ0 : ∀ i, χ i w = 0 := fun i => (χ_data i).2.2.2.2.1 w (hw i)
      have htot0 : χ_tot w = 0 := Finset.sum_eq_zero fun i _ => hχ0 i
      change (1 - χ_tot w) • X_vf.toFun w + ∑ i : Fin N, χ i w • (X_morse i).toFun w = X_vf.toFun w
      rw [htot0, sub_zero, one_smul]
      have hsum0 : (∑ i : Fin N, χ i w • (X_morse i).toFun w) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hχ0 i, zero_smul]
      rw [hsum0, add_zero]
    have hXa_in : ∀ (i : Fin N) (w : X), w ∈ K_i i →
        X_a.toFun w = (1 - χ i w) • X_vf.toFun w + χ i w • (X_morse i).toFun w := by
      intro i w hw
      have hother : ∀ j : Fin N, j ≠ i → χ j w = 0 := fun j hji =>
        (χ_data j).2.2.2.2.1 w fun hwj => Set.disjoint_left.mp (hK_disj hji) hwj hw
      have htot : χ_tot w = χ i w := by
        dsimp only [χ_tot]
        rw [Finset.sum_eq_single i]
        · intro j _ hji; exact hother j hji
        · intro h; exact (h (Finset.mem_univ i)).elim
      have hsum : (∑ j : Fin N, χ j w • (X_morse j).toFun w) = χ i w • (X_morse i).toFun w := by
        rw [Finset.sum_eq_single i]
        · intro j _ hji; rw [hother j hji, zero_smul]
        · intro h; exact (h (Finset.mem_univ i)).elim
      change (1 - χ_tot w) • X_vf.toFun w + ∑ j : Fin N, χ j w • (X_morse j).toFun w = _
      rw [htot, hsum]
    have hXa_lie_in : ∀ (i : Fin N) (w : X), w ∈ K_i i →
        X_a.lieDeriv F w = (1 - χ i w) * X_vf.lieDeriv F w + χ i w * (2 * ‖φ i w‖ ^ 2) := by
      intro i w hw
      change mfderivReal 5 F w (X_a.toFun w) = _
      rw [hXa_in i w hw, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      change (1 - χ i w) * X_vf.lieDeriv F w + χ i w * (X_morse i).lieDeriv F w = _
      rw [hXm_lie i w hw]
    have hcrit_chart : ∀ (i : Fin N) (w : X), w ∈ (φ i).source → (IsCriticalPt 5 F w ↔ φ i w = 0) := by
      intro i w hw_src
      have hmax : φ i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ X :=
        mem_maximalAtlas_of_contMDiffOn (φ i) (hφ_sm i) (hφs_sm i)
      rw [isCriticalPt_iff_chart hmax hw_src ((hF_sm w).of_le (by norm_num))]
      have hev : F ∘ (φ i).symm =ᶠ[𝓝 (φ i w)] fun z => v + (posNormSq 2 5 z - negNormSq 2 5 z) := by
        filter_upwards [(φ i).open_target.mem_nhds ((φ i).map_source hw_src)] with z hz
        rw [← morseQuad_eq_pos_sub_neg]; exact hquad i z hz
      rw [hev.fderiv_eq]
      have hd := ((hasFDerivAt_posNormSq 2 5 (φ i w)).sub (hasFDerivAt_negNormSq 2 5 (φ i w))).const_add v
      change fderiv ℝ (fun x => v + (posNormSq 2 5 - negNormSq 2 5) x) (φ i w) = 0 ↔ φ i w = 0
      rw [hd.fderiv]
      constructor
      · intro h0
        have heval := congrArg (fun L : Euc5 →L[ℝ] ℝ => L (morseGradVec 2 5 (φ i w))) h0
        have hfd_mq : fderiv ℝ (fun z => v + morseQuad 2 5 z) (φ i w) (morseGradVec 2 5 (φ i w)) =
            2 * ‖φ i w‖ ^ 2 := by
          have hq_d : DifferentiableAt ℝ (morseQuad 2 5) (φ i w) := by
            have hEq : morseQuad 2 5 = fun y => posNormSq 2 5 y - negNormSq 2 5 y :=
              funext (morseQuad_eq_pos_sub_neg 2 5)
            rw [hEq]
            exact ((hasFDerivAt_posNormSq 2 5 (φ i w)).sub (hasFDerivAt_negNormSq 2 5 (φ i w))).differentiableAt
          rw [(hq_d.hasFDerivAt.const_add v).fderiv, fderiv_morseQuad_morseGradVec]
        have heq_f : (fun x => v + (posNormSq 2 5 - negNormSq 2 5) x) = fun z => v + morseQuad 2 5 z :=
          funext fun z => by change v + (posNormSq 2 5 z - negNormSq 2 5 z) = _; rw [morseQuad_eq_pos_sub_neg]
        rw [← hd.fderiv, heq_f, hfd_mq] at heval
        simp only [_root_.zero_apply] at heval
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (φ i w)])
      · intro h0; rw [h0]; ext u; simp
    let K_n : Set X := ⋃ i : Fin N, K_i i
    refine ⟨X_a, K_n, fun p => φ (eFin.symm p), fun p => R (eFin.symm p),
      isCompact_iUnion fun i => (χ_data i).2.2.2.2.2.1,
      Set.iUnion_subset fun i => ((hK_sub_Km i).trans (hKm_sub_BR i)).trans
        ((hBR_Vi i).trans Set.inter_subset_left),
      fun w hw => hXa_out w fun i hi => hw (Set.mem_iUnion.mpr ⟨i, hi⟩), ?_, ?_, ?_, ?_⟩
    · intro w hwa hwb
      by_cases hex : ∃ i : Fin N, w ∈ K_i i
      · rcases hex with ⟨i, hwi⟩
        rw [hXa_lie_in i w hwi]
        have hχ0 : 0 ≤ χ i w := ((χ_data i).2.2.1 w).1
        have hχ1 : χ i w ≤ 1 := ((χ_data i).2.2.1 w).2
        nlinarith [hX_nn w hwa hwb, sq_nonneg ‖φ i w‖]
      · push Not at hex
        change 0 ≤ mfderivReal 5 F w (X_a.toFun w)
        rw [hXa_out w hex]
        exact hX_nn w hwa hwb
    · intro w hwa hwb
      by_cases hex : ∃ i : Fin N, w ∈ K_i i
      · rcases hex with ⟨i, hwi⟩
        rw [hXa_lie_in i w hwi]
        have hχ0 : 0 ≤ χ i w := ((χ_data i).2.2.1 w).1
        have hχ1 : χ i w ≤ 1 := ((χ_data i).2.2.1 w).2
        have hsrc : w ∈ (φ i).source := (χ_data i).2.2.2.2.2.2 hwi
        rw [hcrit_chart i w hsrc]
        constructor
        · intro hpos h0
          have hcrit : IsCriticalPt 5 F w := (hcrit_chart i w hsrc).mpr h0
          have hX0 : X_vf.lieDeriv F w = 0 := by
            have hle : ¬ 0 < X_vf.lieDeriv F w := fun h => ((hX_pos w hwa hwb).mp h) hcrit
            linarith [hX_nn w hwa hwb]
          rw [hX0, h0, norm_zero] at hpos; norm_num at hpos
        · intro hne
          have hXpos : 0 < X_vf.lieDeriv F w :=
            (hX_pos w hwa hwb).mpr fun hc => hne ((hcrit_chart i w hsrc).mp hc)
          have hnorm_pos : 0 < 2 * ‖φ i w‖ ^ 2 := by
            have : 0 < ‖φ i w‖ := norm_pos_iff.mpr hne
            positivity
          by_cases hχz : χ i w = 0
          · rw [hχz]; linarith
          · have hχp : 0 < χ i w := lt_of_le_of_ne hχ0 (Ne.symm hχz)
            nlinarith
      · push Not at hex
        have hEq : X_a.lieDeriv F w = X_vf.lieDeriv F w := by
          change mfderivReal 5 F w (X_a.toFun w) = mfderivReal 5 F w (X_vf.toFun w)
          rw [hXa_out w hex]
        rw [hEq]; exact hX_pos w hwa hwb
    · intro p
      set i : Fin N := eFin.symm p
      have hqi : q i = p.1 := by simp [q, i]
      refine ⟨hqi ▸ hφ_src i, hqi ▸ hφ_zero i, hφ_sm i, hφs_sm i,
        hquad i, hR_pos i, hR_sq i, hcbR i, (hBR_Vi i).trans Set.inter_subset_left, ?_⟩
      intro y hy
      have hy34 : y ∈ Metric.closedBall (0 : Euc5) (3 * R i / 4) :=
        Metric.closedBall_subset_closedBall (by linarith [hR_pos i]) hy
      have hy_tgt : y ∈ (φ i).target := hcbR i (Metric.closedBall_subset_closedBall (by linarith [hR_pos i]) hy)
      have hw_K : (φ i).symm y ∈ K_i i := ⟨y, hy34, rfl⟩
      have hχ1 : χ i ((φ i).symm y) = 1 := (χ_data i).2.2.2.1 _ ⟨y, hy, rfl⟩
      have hχm1 : χm i ((φ i).symm y) = 1 :=
        (χm_data i).2.2.2.1 _ ⟨y, Metric.closedBall_subset_closedBall (by linarith [hR_pos i]) hy, rfl⟩
      have hvec : X_a.toFun ((φ i).symm y) = (X_morse i).toFun ((φ i).symm y) := by
        rw [hXa_in i _ hw_K, hχ1, sub_self, zero_smul, one_smul, zero_add]
      have hch_eq : chartVec (φ i) X_a.toFun y = chartVec (φ i) (X_morse i).toFun y := by
        unfold chartVec; rw [hvec]
      rw [hch_eq, chartVec_pushforwardChart_gen5d _ _ _ _ _ _ _ _ _ _ _ hy_tgt, hχm1, one_smul]
    · intro p₁ p₂ hne
      exact hBR_disj fun h => hne (eFin.symm.injective h)
  choose X_n K_n φ_n R_n hKn_cpt hKn_sub hXn_out hXn_nn hXn_pos hφn_prop hBn_disj using hslab_build
  let raw_glob : ∀ w : X, TangentSpace (𝓘(ℝ, Euc5)) w := fun w =>
    if h : ∃ n : ℕ, w ∈ wallFreeSlabOn r_sm slabCut δ_wall n then (X_n h.choose).toFun w else X_vf.toFun w
  have hraw_on_slab : ∀ (n : ℕ) (w : X), w ∈ wallFreeSlabOn r_sm slabCut δ_wall n →
      raw_glob w = (X_n n).toFun w := by
    intro n w hw
    have hex : ∃ m : ℕ, w ∈ wallFreeSlabOn r_sm slabCut δ_wall m := ⟨n, hw⟩
    simp only [raw_glob, hex, ↓reduceDIte]
    have heq : hex.choose = n := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwise_disjoint_wallFreeSlabOn hslab_mono hδ_pos hne) hex.choose_spec hw
    rw [heq]
  have hraw_out_all : ∀ w : X, (∀ n : ℕ, w ∉ K_n n) → raw_glob w = X_vf.toFun w := by
    intro w hw
    by_cases hex : ∃ n : ℕ, w ∈ wallFreeSlabOn r_sm slabCut δ_wall n
    · rw [hraw_on_slab hex.choose w hex.choose_spec, hXn_out hex.choose w (hw hex.choose)]
    · simp only [raw_glob, hex, ↓reduceDIte]
  have hraw_smooth : ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ X,
      ContDiffOn ℝ ∞ (chartVec e raw_glob) e.target := by
    intro e he y hy
    let w : X := e.symm y
    by_cases hex : ∃ n : ℕ, w ∈ wallFreeSlabOn r_sm slabCut δ_wall n
    · obtain ⟨n, hwn⟩ := hex
      let V : Set Euc5 := e.target ∩ e.symm ⁻¹' wallFreeSlabOn r_sm slabCut δ_wall n
      have hV_open : IsOpen V :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target
          (isOpen_wallFreeSlabOn hr_sm.continuous slabCut δ_wall n)
      have hev : chartVec e raw_glob =ᶠ[𝓝 y] chartVec e (X_n n).toFun := by
        filter_upwards [hV_open.mem_nhds ⟨hy, hwn⟩] with z hz
        unfold chartVec; rw [hraw_on_slab n (e.symm z) hz.2]
      exact (((X_n n).smooth_chartVec e he).contDiffAt (e.open_target.mem_nhds hy) |>.congr_of_eventuallyEq
        hev).contDiffWithinAt
    · obtain ⟨N₀, hN₀⟩ := hslab_unbdd w
      let M : ℕ := 2 * N₀ + 2
      let K_fin : Set X := ⋃ n ∈ Finset.range (M + 1), K_n n
      have hKfin_closed : IsClosed K_fin :=
        (Finset.range (M + 1)).isCompact_biUnion (fun n _ => hKn_cpt n) |>.isClosed
      let O_w : Set X := {z | r_sm z < slabCut M} \ K_fin
      have hOw_open : IsOpen O_w :=
        (isOpen_lt hr_sm.continuous continuous_const).sdiff hKfin_closed
      have hw_Ow : w ∈ O_w := by
        refine ⟨hN₀, fun hwK => ?_⟩
        obtain ⟨n, _, hwn⟩ := Set.mem_iUnion₂.mp hwK
        exact hex ⟨n, hKn_sub n hwn⟩
      have hOw_out : ∀ z ∈ O_w, ∀ n : ℕ, z ∉ K_n n := by
        intro z hz n hzn
        by_cases hle : n ≤ M
        · exact hz.2 (Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (by omega), hzn⟩)
        · rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
          have hz1 : r_sm z < slabCut M := hz.1
          have hzm : slabCut m + δ_wall m < r_sm z := (hKn_sub (m + 1) hzn).1
          have hsc : slabCut M ≤ slabCut m := hslab_mono.monotone (by omega)
          linarith [hz1, hδ_pos m]
      let V : Set Euc5 := e.target ∩ e.symm ⁻¹' O_w
      have hV_open : IsOpen V := e.continuousOn_symm.isOpen_inter_preimage e.open_target hOw_open
      have hev : chartVec e raw_glob =ᶠ[𝓝 y] chartVec e X_vf.toFun := by
        filter_upwards [hV_open.mem_nhds ⟨hy, hw_Ow⟩] with z hz
        unfold chartVec; rw [hraw_out_all (e.symm z) (hOw_out (e.symm z) hz.2)]
      exact ((X_vf.smooth_chartVec e he).contDiffAt (e.open_target.mem_nhds hy) |>.congr_of_eventuallyEq
        hev).contDiffWithinAt
  let X_glob : SmoothVectorField 5 X := ⟨raw_glob, hraw_smooth⟩
  let slabOf : CritInStrip5D F a b → ℕ := fun p =>
    (exists_wallFreeSlabOn_of_no_wall hslab_unbdd (hcrit_wallFree p.1 p.2.1 p.2.2.1 p.2.2.2)).choose
  have hslabOf_mem : ∀ p : CritInStrip5D F a b,
      p.1 ∈ wallFreeSlabOn r_sm slabCut δ_wall (slabOf p) := fun p =>
    (exists_wallFreeSlabOn_of_no_wall hslab_unbdd (hcrit_wallFree p.1 p.2.1 p.2.2.1 p.2.2.2)).choose_spec
  have hslabOf_crit : ∀ p : CritInStrip5D F a b, p.1 ∈ critInSlab (slabOf p) := fun p =>
    ⟨p.2.1, p.2.2.1, p.2.2.2, hslabOf_mem p⟩
  have hslabOf_fin : ∀ m : ℕ, {p : CritInStrip5D F a b | slabOf p ≤ m}.Finite := fun m => by
    have hsub : Subtype.val '' {p : CritInStrip5D F a b | slabOf p ≤ m} ⊆
        {x : X | r_sm x ≤ slabCut m ∧ a ≤ F x ∧ F x ≤ b ∧ IsCriticalPt 5 F x} := by
      rintro _ ⟨p, hp, rfl⟩
      have h1 : r_sm p.1 < slabCut (slabOf p) := wallFreeSlabOn_lt_slabCut hδ_pos (hslabOf_mem p)
      exact ⟨h1.le.trans (hslab_mono.monotone hp), p.2.1, p.2.2.1, p.2.2.2⟩
    exact ((hcrit_fin m).subset hsub).of_finite_image (Subtype.val_injective.injOn)
  let φ_p : CritInStrip5D F a b → OpenPartialHomeomorph X Euc5 :=
    fun p => φ_n (slabOf p) ⟨p.1, hslabOf_crit p⟩
  let R_p : CritInStrip5D F a b → ℝ := fun p => R_n (slabOf p) ⟨p.1, hslabOf_crit p⟩
  -- Define uniform-neighborhood `ε p := min (min (v-a) (b-v) / 4000) (inf_{q, slabOf q ≤ slabOf p + 4} R_p q ^ 2 / 1000)`!
  let nearFin : ℕ → Finset (CritInStrip5D F a b) := fun m => (hslabOf_fin (m + 4)).toFinset
  let ε_slab : ℕ → ℝ := fun m =>
    if h : (nearFin m).Nonempty then
      min (min (v - a) (b - v) / 4000) ((nearFin m).inf' h fun q => R_p q ^ 2 / 1000)
    else min (v - a) (b - v) / 4000
  let ε_p : CritInStrip5D F a b → ℝ := fun p => ε_slab (slabOf p)
  have hε_pos : ∀ p, 0 < ε_p p := fun p => by
    dsimp only [ε_p, ε_slab]
    split_ifs with h
    · refine lt_min (by positivity) ((Finset.lt_inf'_iff h).mpr fun q _ => ?_)
      have hR : 0 < R_p q := (hφn_prop (slabOf q) ⟨q.1, hslabOf_crit q⟩).2.2.2.2.2.1
      positivity
    · positivity
  have hε_gap : ∀ p, ε_p p ≤ min (v - a) (b - v) / 4000 := fun p => by
    dsimp only [ε_p, ε_slab]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hε_near : ∀ p q, slabOf q ≤ slabOf p + 4 → ε_p p ≤ R_p q ^ 2 / 1000 := fun p q hle => by
    have hq_mem : q ∈ nearFin (slabOf p) := (hslabOf_fin (slabOf p + 4)).mem_toFinset.mpr hle
    have hne : (nearFin (slabOf p)).Nonempty := ⟨q, hq_mem⟩
    dsimp only [ε_p, ε_slab]
    simp only [hne, ↓reduceDIte]
    exact (min_le_right _ _).trans (Finset.inf'_le (fun r => R_p r ^ 2 / 1000) hq_mem)
  have hXglob_walls : HasAlternatingWallSignsOn r_sm slabCut δ_wall true X_glob := by
    have hwall_out : ∀ (k : ℕ) (w : X), |r_sm w - slabCut k| ≤ δ_wall k → ∀ n, w ∉ K_n n := by
      intro k w hwal n hwn
      have hgt := wallFreeSlabOn_disjoint_wall hslab_mono hδ_pos hδ_sep (k := k) (hKn_sub n hwn)
      linarith
    constructor
    · intro k w hwal
      change 0 < mfderivReal 5 r_sm w (raw_glob w)
      rw [hraw_out_all w (hwall_out (2 * k) w hwal)]
      exact hX_walls.1 k w hwal
    · intro k w hwal
      change mfderivReal 5 r_sm w (raw_glob w) < 0
      rw [hraw_out_all w (hwall_out (2 * k + 1) w hwal)]
      exact hX_walls.2 k w hwal
  have hXglob_nn : ∀ w, a ≤ F w → F w ≤ b → 0 ≤ X_glob.lieDeriv F w := fun w hwa hwb => by
    by_cases hex : ∃ n : ℕ, w ∈ wallFreeSlabOn r_sm slabCut δ_wall n
    · obtain ⟨n, hwn⟩ := hex
      change 0 ≤ mfderivReal 5 F w (raw_glob w)
      rw [hraw_on_slab n w hwn]
      exact hXn_nn n w hwa hwb
    · change 0 ≤ mfderivReal 5 F w (raw_glob w)
      rw [hraw_out_all w fun n hwn => hex ⟨n, hKn_sub n hwn⟩]
      exact hX_nn w hwa hwb
  have hXglob_pos : ∀ w, a ≤ F w → F w ≤ b → (0 < X_glob.lieDeriv F w ↔ ¬ IsCriticalPt 5 F w) :=
    fun w hwa hwb => by
      by_cases hex : ∃ n : ℕ, w ∈ wallFreeSlabOn r_sm slabCut δ_wall n
      · obtain ⟨n, hwn⟩ := hex
        change 0 < mfderivReal 5 F w (raw_glob w) ↔ _
        rw [hraw_on_slab n w hwn]
        exact hXn_pos n w hwa hwb
      · change 0 < mfderivReal 5 F w (raw_glob w) ↔ _
        rw [hraw_out_all w fun n hwn => hex ⟨n, hKn_sub n hwn⟩]
        exact hX_pos w hwa hwb
  have hBR_disj_all : Pairwise (fun p₁ p₂ : CritInStrip5D F a b =>
      Disjoint ((φ_p p₁).symm '' Metric.closedBall (0 : Euc5) (R_p p₁))
        ((φ_p p₂).symm '' Metric.closedBall (0 : Euc5) (R_p p₂))) := by
    intro p₁ p₂ hne
    by_cases hslab : slabOf p₁ = slabOf p₂
    · let q₁ : critInSlab (slabOf p₁) := ⟨p₁.1, hslabOf_crit p₁⟩
      let q₂ : critInSlab (slabOf p₁) := ⟨p₂.1, hslab ▸ hslabOf_crit p₂⟩
      have hqne : q₁ ≠ q₂ := fun h => hne (Subtype.ext (congrArg (Subtype.val : critInSlab (slabOf p₁) → X) h))
      have hd := hBn_disj (slabOf p₁) hqne
      have h2eq : (φ_p p₂).symm '' Metric.closedBall (0 : Euc5) (R_p p₂) =
          (φ_n (slabOf p₁) q₂).symm '' Metric.closedBall (0 : Euc5) (R_n (slabOf p₁) q₂) := by
        dsimp only [φ_p, R_p, q₂]
        generalize_proofs h1 h2
        revert h1 h2
        rw [hslab]
        intro _ _; rfl
      rw [h2eq]
      exact hd
    · exact (pairwise_disjoint_wallFreeSlabOn hslab_mono hδ_pos hslab).mono
        (hφn_prop (slabOf p₁) ⟨p₁.1, hslabOf_crit p₁⟩).2.2.2.2.2.2.2.2.1
        (hφn_prop (slabOf p₂) ⟨p₂.1, hslabOf_crit p₂⟩).2.2.2.2.2.2.2.2.1
  exact ⟨{
    X_glob := X_glob
    X_glob_walls := hXglob_walls
    X_glob_nonneg := hXglob_nn
    X_glob_pos_iff := hXglob_pos
    slabOf := slabOf
    slabOf_mem := hslabOf_mem
    slabOf_fin := hslabOf_fin
    φ := φ_p
    φ_src := fun p => (hφn_prop (slabOf p) ⟨p.1, hslabOf_crit p⟩).1
    φ_zero := fun p => (hφn_prop (slabOf p) ⟨p.1, hslabOf_crit p⟩).2.1
    φ_sm := fun p => (hφn_prop (slabOf p) ⟨p.1, hslabOf_crit p⟩).2.2.1
    φ_symm_sm := fun p => (hφn_prop (slabOf p) ⟨p.1, hslabOf_crit p⟩).2.2.2.1
    φ_quad := fun p => (hφn_prop (slabOf p) ⟨p.1, hslabOf_crit p⟩).2.2.2.2.1
    R := R_p
    R_pos := fun p => (hφn_prop (slabOf p) ⟨p.1, hslabOf_crit p⟩).2.2.2.2.2.1
    R_sq_lt := fun p => (hφn_prop (slabOf p) ⟨p.1, hslabOf_crit p⟩).2.2.2.2.2.2.1
    cbR_sub_tgt := fun p => (hφn_prop (slabOf p) ⟨p.1, hslabOf_crit p⟩).2.2.2.2.2.2.2.1
    BR_sub_slab := fun p => (hφn_prop (slabOf p) ⟨p.1, hslabOf_crit p⟩).2.2.2.2.2.2.2.2.1
    BR_disj := hBR_disj_all
    X_glob_morse := fun p y hy => by
      have hprop := hφn_prop (slabOf p) ⟨p.1, hslabOf_crit p⟩
      have hmem_slab : (φ_p p).symm y ∈ wallFreeSlabOn r_sm slabCut δ_wall (slabOf p) :=
        hprop.2.2.2.2.2.2.2.2.1 ⟨y, Metric.closedBall_subset_closedBall (by linarith [hprop.2.2.2.2.2.1]) hy, rfl⟩
      have heq_vec : X_glob.toFun ((φ_p p).symm y) = (X_n (slabOf p)).toFun ((φ_p p).symm y) :=
        hraw_on_slab (slabOf p) ((φ_p p).symm y) hmem_slab
      unfold chartVec
      rw [heq_vec]
      exact hprop.2.2.2.2.2.2.2.2.2 y hy
    ε := ε_p
    ε_pos := hε_pos
    ε_le_gap := hε_gap
    ε_le_near := hε_near }⟩

end WallFreeSlabAdaptationGen5D

/-! ## Part 2 — Exact Normalized Morse-Ball Trajectory Calculus -/

section NormalizedMorseBallCalculus

/-- Scaling a vector field scales `chartVec` pointwise. -/
lemma chartVec_smul_gen5d
    {X : Type*} [TopologicalSpace X] [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    (φ : OpenPartialHomeomorph X Euc5) (c : X → ℝ)
    (v : ∀ w : X, TangentSpace (𝓘(ℝ, Euc5)) w) (y : Euc5) :
    chartVec φ (fun w => c w • v w) y = c (φ.symm y) • chartVec φ v y := by
  unfold chartVec
  exact (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ (φ.symm y)).map_smul (c (φ.symm y)) (v (φ.symm y))

/-- `morseQuad 2 5 (prodEucIso 2 3 p) = morseModel 2 3 p`. -/
lemma morseQuad_prodEucIso_23 (p : Euc 2 × Euc 3) :
    morseQuad 2 5 (prodEucIso 2 3 p) = morseModel 2 3 p := by
  rw [morseQuad_eq_pos_sub_neg]
  unfold posNormSq negNormSq morseModel
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Finset.sum_filter, Fin.sum_univ_five, Fin.sum_univ_two, Fin.sum_univ_three,
    Fin.isValue, prodEucIso, Real.norm_eq_abs, sq_abs]
  simp [Fin.addCases]
  ring

/-- `(prodEucIso 2 3).symm (morseGradVec 2 5 (prodEucIso 2 3 (u, v))) = (-u, v)`. -/
lemma prodEucIso_symm_morseGradVec_23 (u : Euc 2) (v : Euc 3) :
    (prodEucIso 2 3).symm (morseGradVec 2 5 (prodEucIso 2 3 (u, v))) = (-u, v) := by
  apply Prod.ext
  · ext i; fin_cases i <;>
      simp [prodEucIso, morseGradVec]
  · ext i; fin_cases i <;>
      simp [prodEucIso, morseGradVec]

/-- On `closedBall 0 (R / 2)` inside a Morse chart `φ`, the Lie derivative of `F` along `X_glob`
is identically `2 * ‖y‖²`. -/
lemma AdaptedMorse2StripData5D.lieDeriv_eq_two_norm_sq
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b) {y : Euc5} (hy : y ∈ Metric.closedBall (0 : Euc5) (D.R p / 2)) :
    D.X_glob.lieDeriv F ((D.φ p).symm y) = 2 * ‖y‖ ^ 2 := by
  have hy_tgt : y ∈ (D.φ p).target :=
    D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) hy)
  set z : X := (D.φ p).symm y
  have hsrc : z ∈ (D.φ p).source := (D.φ p).map_target hy_tgt
  have hright : (D.φ p) z = y := (D.φ p).right_inv hy_tgt
  have hF_diff : MDifferentiableAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) F z :=
    (hF_sm z).mdifferentiableAt (by simp)
  have hφ_diff : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (D.φ p) z :=
    ((D.φ_sm p).contMDiffAt ((D.φ p).open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
  have hφs_diff : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (D.φ p).symm (D.φ p z) := by
    rw [hright]
    exact ((D.φ_symm_sm p).contMDiffAt ((D.φ p).open_target.mem_nhds hy_tgt)).mdifferentiableAt (by simp)
  have hcomp_id : (F ∘ (D.φ p).symm) ∘ D.φ p =ᶠ[𝓝 z] F := by
    filter_upwards [(D.φ p).open_source.mem_nhds hsrc] with w hw
    simp only [Function.comp_apply, (D.φ p).left_inv hw]
  have hF_val_eq : ((F ∘ (D.φ p).symm) ∘ D.φ p) z = F z := by
    simp only [Function.comp_apply, (D.φ p).left_inv hsrc]
  have hcomp_mfd : mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ((F ∘ (D.φ p).symm) ∘ D.φ p) z =
      (mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) (F ∘ (D.φ p).symm) (D.φ p z)).comp
        (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (D.φ p) z) :=
    mfderiv_comp (I := 𝓘(ℝ, Euc5)) (I' := 𝓘(ℝ, Euc5)) (I'' := 𝓘(ℝ, ℝ)) z
      (by
        have hF' : MDifferentiableAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) F ((D.φ p).symm (D.φ p z)) := by
          rw [(D.φ p).left_inv hsrc]; exact hF_diff
        exact hF'.comp (D.φ p z) hφs_diff)
      hφ_diff
  have heq_apply : (mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) F z (D.X_glob.toFun z) : ℝ) =
      (mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) (F ∘ (D.φ p).symm) (D.φ p z)
        (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (D.φ p) z (D.X_glob.toFun z)) : ℝ) := by
    have h1 := congrArg (fun L => (L (D.X_glob.toFun z) : ℝ)) (hcomp_id.mfderiv_eq (I := 𝓘(ℝ, Euc5)) (I' := 𝓘(ℝ, ℝ)))
    -- Note `tangentSpaceCast 𝓘(ℝ, ℝ)` on `ℝ` is literally the identity map!
    change (mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ((F ∘ (D.φ p).symm) ∘ D.φ p) z (D.X_glob.toFun z) : ℝ) =
      (mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) F z (D.X_glob.toFun z) : ℝ) at h1
    rw [← h1, hcomp_mfd, ContinuousLinearMap.comp_apply]
  have hmf_to_fd : ∀ w : Euc5, w ∈ (D.φ p).target →
      mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) (F ∘ (D.φ p).symm) w = fderiv ℝ (F ∘ (D.φ p).symm) w := by
    intro w hw
    have hm : MDifferentiableAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) (F ∘ (D.φ p).symm) w :=
      ((hF_sm ((D.φ p).symm w)).mdifferentiableAt (by simp)).comp w
        (((D.φ_symm_sm p).contMDiffAt ((D.φ p).open_target.mem_nhds hw)).mdifferentiableAt (by simp))
    ext u
    simp [mfderiv, hm, writtenInExtChartAt, extChartAt, fderivWithin_univ]
    rfl
  have hev : (F ∘ (D.φ p).symm) =ᶠ[𝓝 y] fun w => v + morseQuad 2 5 w := by
    filter_upwards [(D.φ p).open_target.mem_nhds hy_tgt] with w hw
    exact D.φ_quad p w hw
  have hq_diff : DifferentiableAt ℝ (morseQuad 2 5) y := by
    rw [show morseQuad 2 5 = fun w => posNormSq 2 5 w - negNormSq 2 5 w from
      funext (morseQuad_eq_pos_sub_neg 2 5)]
    exact ((hasFDerivAt_posNormSq 2 5 y).sub (hasFDerivAt_negNormSq 2 5 y)).differentiableAt
  change (mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) F z (D.X_glob.toFun z) : ℝ) = 2 * ‖y‖ ^ 2
  rw [heq_apply, hmf_to_fd (D.φ p z) (hright.symm ▸ hy_tgt), hright, hev.fderiv_eq,
    (hq_diff.hasFDerivAt.const_add v).fderiv]
  change fderiv ℝ (morseQuad 2 5) y (chartVec (D.φ p) D.X_glob.toFun y) = 2 * ‖y‖ ^ 2
  rw [D.X_glob_morse p y hy, fderiv_morseQuad_morseGradVec]

/-- **Exact Normalized Morse-Ball Trajectory Calculus (15-Line `is_const_of_deriv_eq_zero`)**:
For ANY curve `y : ℝ → Euc5` on `[t₁, t₂]` satisfying the normalized Morse-2 ODE
`y'(s) = (2 * ‖y s‖²)⁻¹ • morseGradVec 2 5 (y s)` with `y s ≠ 0`:
writing `(u s, v s) := (prodEucIso 2 3).symm (y s)`:
1. `‖u s‖² * ‖v s‖²` is constant on `[t₁, t₂]`,
2. `‖u s‖²` is antitone and `‖v s‖²` is monotone on `[t₁, t₂]`,
3. If `v t₁ ≠ 0`, then `∀ s ∈ [t₁, t₂]`, `0 < ‖v s‖²` and with `r := ‖v s‖² / ‖v t₁‖²`:
   `u s = (1 / √r) • u t₁` and `v s = √r • v t₁`! -/
lemma normalized_morse23_ode_exact
    {y : ℝ → Euc5} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hne : ∀ s ∈ Set.Icc t₁ t₂, y s ≠ 0)
    (hd : ∀ s ∈ Set.Icc t₁ t₂, HasDerivAt y ((2 * ‖y s‖ ^ 2)⁻¹ • morseGradVec 2 5 (y s)) s) :
    let u : ℝ → Euc 2 := fun s => ((prodEucIso 2 3).symm (y s)).1
    let v : ℝ → Euc 3 := fun s => ((prodEucIso 2 3).symm (y s)).2
    (∀ s ∈ Set.Icc t₁ t₂, ‖u s‖ ^ 2 * ‖v s‖ ^ 2 = ‖u t₁‖ ^ 2 * ‖v t₁‖ ^ 2) ∧
    (∀ s₁ ∈ Set.Icc t₁ t₂, ∀ s₂ ∈ Set.Icc t₁ t₂, s₁ ≤ s₂ →
      ‖u s₂‖ ^ 2 ≤ ‖u s₁‖ ^ 2 ∧ ‖v s₁‖ ^ 2 ≤ ‖v s₂‖ ^ 2) ∧
    (v t₁ ≠ 0 → ∀ s ∈ Set.Icc t₁ t₂,
      0 < ‖v s‖ ^ 2 ∧
      u s = (1 / Real.sqrt (‖v s‖ ^ 2 / ‖v t₁‖ ^ 2)) • u t₁ ∧
      v s = Real.sqrt (‖v s‖ ^ 2 / ‖v t₁‖ ^ 2) • v t₁) := by
  intro u v
  let P1 : Euc5 →L[ℝ] Euc 2 :=
    (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 3)).comp (prodEucIso 2 3).symm.toContinuousLinearMap
  let P2 : Euc5 →L[ℝ] Euc 3 :=
    (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 3)).comp (prodEucIso 2 3).symm.toContinuousLinearMap
  have hu_d : ∀ s ∈ Set.Icc t₁ t₂, HasDerivAt u (-(2 * ‖y s‖ ^ 2)⁻¹ • u s) s := fun s hs => by
    have h1 := P1.hasFDerivAt.comp_hasDerivAt s (hd s hs)
    have hval : P1 ((2 * ‖y s‖ ^ 2)⁻¹ • morseGradVec 2 5 (y s)) = -(2 * ‖y s‖ ^ 2)⁻¹ • u s := by
      rw [map_smul]
      have hpair := prodEucIso_symm_morseGradVec_23 (u s) (v s)
      have hys : prodEucIso 2 3 (u s, v s) = y s := (prodEucIso 2 3).apply_symm_apply (y s)
      rw [hys] at hpair
      have hfst : P1 (morseGradVec 2 5 (y s)) = -u s := congrArg Prod.fst hpair
      rw [hfst, smul_neg, neg_smul]
    rwa [hval] at h1
  have hv_d : ∀ s ∈ Set.Icc t₁ t₂, HasDerivAt v ((2 * ‖y s‖ ^ 2)⁻¹ • v s) s := fun s hs => by
    have h1 := P2.hasFDerivAt.comp_hasDerivAt s (hd s hs)
    have hval : P2 ((2 * ‖y s‖ ^ 2)⁻¹ • morseGradVec 2 5 (y s)) = (2 * ‖y s‖ ^ 2)⁻¹ • v s := by
      rw [map_smul]
      have hpair := prodEucIso_symm_morseGradVec_23 (u s) (v s)
      have hys : prodEucIso 2 3 (u s, v s) = y s := (prodEucIso 2 3).apply_symm_apply (y s)
      rw [hys] at hpair
      have hsnd : P2 (morseGradVec 2 5 (y s)) = v s := by
        simpa [P2] using congrArg Prod.snd hpair
      rw [hsnd]
    rwa [hval] at h1
  -- Norm-squared derivatives: `d/ds ‖u‖² = -(‖y‖²)⁻¹ ‖u‖²`, `d/ds ‖v‖² = +(‖y‖²)⁻¹ ‖v‖²`!
  have hun_d : ∀ s ∈ Set.Icc t₁ t₂,
      HasDerivAt (fun τ => ‖u τ‖ ^ 2) (-(‖y s‖ ^ 2)⁻¹ * ‖u s‖ ^ 2) s := fun s hs => by
    have h1 := (hu_d s hs).norm_sq
    have hinner : @inner ℝ (Euc 2) _ (u s) (-(2 * ‖y s‖ ^ 2)⁻¹ • u s) =
        -(2 * ‖y s‖ ^ 2)⁻¹ * ‖u s‖ ^ 2 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
    have h2 : (2 : ℝ) * @inner ℝ (Euc 2) _ (u s) (-(2 * ‖y s‖ ^ 2)⁻¹ • u s) =
        -(‖y s‖ ^ 2)⁻¹ * ‖u s‖ ^ 2 := by
      rw [hinner]; field_simp [(norm_pos_iff.mpr (hne s hs)).ne']
    rwa [h2] at h1
  have hvn_d : ∀ s ∈ Set.Icc t₁ t₂,
      HasDerivAt (fun τ => ‖v τ‖ ^ 2) ((‖y s‖ ^ 2)⁻¹ * ‖v s‖ ^ 2) s := fun s hs => by
    have h1 := (hv_d s hs).norm_sq
    have hinner : @inner ℝ (Euc 3) _ (v s) ((2 * ‖y s‖ ^ 2)⁻¹ • v s) =
        (2 * ‖y s‖ ^ 2)⁻¹ * ‖v s‖ ^ 2 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
    have h2 : (2 : ℝ) * @inner ℝ (Euc 3) _ (v s) ((2 * ‖y s‖ ^ 2)⁻¹ • v s) =
        (‖y s‖ ^ 2)⁻¹ * ‖v s‖ ^ 2 := by
      rw [hinner]; field_simp [(norm_pos_iff.mpr (hne s hs)).ne']
    rwa [h2] at h1
  -- 1. Product conservation `‖u s‖² * ‖v s‖² = const`!
  have hprod_const : ∀ s ∈ Set.Icc t₁ t₂, ‖u s‖ ^ 2 * ‖v s‖ ^ 2 = ‖u t₁‖ ^ 2 * ‖v t₁‖ ^ 2 := by
    have hzero : ∀ s ∈ Set.Icc t₁ t₂, HasDerivAt (fun τ => ‖u τ‖ ^ 2 * ‖v τ‖ ^ 2) 0 s := fun s hs => by
      have hm := (hun_d s hs).mul (hvn_d s hs)
      have h0 : -(‖y s‖ ^ 2)⁻¹ * ‖u s‖ ^ 2 * ‖v s‖ ^ 2 + ‖u s‖ ^ 2 * ((‖y s‖ ^ 2)⁻¹ * ‖v s‖ ^ 2) = 0 := by
        ring
      rwa [h0] at hm
    intro s hs
    rcases eq_or_lt_of_le ht with rfl | hlt
    · have hst : s = t₁ := le_antisymm hs.2 hs.1
      rw [hst]
    · exact (convex_Icc t₁ t₂).is_const_of_fderivWithin_eq_zero
        (fun τ hτ => (hzero τ hτ).differentiableAt.differentiableWithinAt)
        (fun τ hτ => by
          rw [(hzero τ hτ).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hlt τ hτ)]
          ext; simp)
        hs ⟨le_rfl, ht⟩
  -- 2. Monotonicity of `‖u‖²` and `‖v‖²`!
  have hmono : ∀ s₁ ∈ Set.Icc t₁ t₂, ∀ s₂ ∈ Set.Icc t₁ t₂, s₁ ≤ s₂ →
      ‖u s₂‖ ^ 2 ≤ ‖u s₁‖ ^ 2 ∧ ‖v s₁‖ ^ 2 ≤ ‖v s₂‖ ^ 2 := by
    have hu_anti : AntitoneOn (fun τ => ‖u τ‖ ^ 2) (Set.Icc t₁ t₂) :=
      antitoneOn_of_deriv_nonpos (convex_Icc t₁ t₂)
        (fun τ hτ => (hun_d τ hτ).continuousAt.continuousWithinAt)
        (fun τ hτ => (hun_d τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
        (fun τ hτ => by
          rw [(hun_d τ (interior_subset hτ)).deriv]
          have : 0 ≤ (‖y τ‖ ^ 2)⁻¹ * ‖u τ‖ ^ 2 := by positivity
          linarith)
    have hv_mono : MonotoneOn (fun τ => ‖v τ‖ ^ 2) (Set.Icc t₁ t₂) :=
      monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂)
        (fun τ hτ => (hvn_d τ hτ).continuousAt.continuousWithinAt)
        (fun τ hτ => (hvn_d τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
        (fun τ hτ => by
          rw [(hvn_d τ (interior_subset hτ)).deriv]
          positivity)
    intro s₁ hs₁ s₂ hs₂ hle
    exact ⟨hu_anti hs₁ hs₂ hle, hv_mono hs₁ hs₂ hle⟩
  refine ⟨hprod_const, hmono, ?_⟩
  -- 3. Ray conservation when `v t₁ ≠ 0`!
  intro hv1_ne
  have hv1_pos : 0 < ‖v t₁‖ ^ 2 := by have := norm_pos_iff.mpr hv1_ne; positivity
  have hvs_pos : ∀ s ∈ Set.Icc t₁ t₂, 0 < ‖v s‖ ^ 2 := fun s hs =>
    lt_of_lt_of_le hv1_pos (hmono t₁ ⟨le_rfl, ht⟩ s hs hs.1).2
  have hsqrt_v_d : ∀ s ∈ Set.Icc t₁ t₂,
      HasDerivAt (fun τ => Real.sqrt (‖v τ‖ ^ 2)) ((2 * ‖y s‖ ^ 2)⁻¹ * Real.sqrt (‖v s‖ ^ 2)) s :=
    fun s hs => by
      have h1 := (Real.hasDerivAt_sqrt (hvs_pos s hs).ne').comp s (hvn_d s hs)
      have hsne : Real.sqrt (‖v s‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hvs_pos s hs)).ne'
      have hsq : Real.sqrt (‖v s‖ ^ 2) ^ 2 = ‖v s‖ ^ 2 := Real.sq_sqrt (hvs_pos s hs).le
      have hval : 1 / (2 * Real.sqrt (‖v s‖ ^ 2)) * ((‖y s‖ ^ 2)⁻¹ * ‖v s‖ ^ 2) =
          (2 * ‖y s‖ ^ 2)⁻¹ * Real.sqrt (‖v s‖ ^ 2) := by
        have hyne : ‖y s‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mpr (hne s hs)).ne'
        have hstep : 1 / (2 * Real.sqrt (‖v s‖ ^ 2)) * ((‖y s‖ ^ 2)⁻¹ * (Real.sqrt (‖v s‖ ^ 2) ^ 2)) =
            (2 * ‖y s‖ ^ 2)⁻¹ * Real.sqrt (‖v s‖ ^ 2) := by
          field_simp [hsne, hyne]
        rwa [hsq] at hstep
      rwa [hval] at h1
  have hinv_sqrt_v_d : ∀ s ∈ Set.Icc t₁ t₂,
      HasDerivAt (fun τ => (Real.sqrt (‖v τ‖ ^ 2))⁻¹)
        (-(2 * ‖y s‖ ^ 2)⁻¹ * (Real.sqrt (‖v s‖ ^ 2))⁻¹) s := fun s hs => by
    have hsne : Real.sqrt (‖v s‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hvs_pos s hs)).ne'
    have h1 := (hasDerivAt_inv hsne).comp s (hsqrt_v_d s hs)
    have hval : -(Real.sqrt (‖v s‖ ^ 2) ^ 2)⁻¹ * ((2 * ‖y s‖ ^ 2)⁻¹ * Real.sqrt (‖v s‖ ^ 2)) =
        -(2 * ‖y s‖ ^ 2)⁻¹ * (Real.sqrt (‖v s‖ ^ 2))⁻¹ := by
      field_simp [hsne, (norm_pos_iff.mpr (hne s hs)).ne']
    rwa [hval] at h1
  have hu_ray_zero : ∀ s ∈ Set.Icc t₁ t₂,
      HasDerivAt (fun τ => Real.sqrt (‖v τ‖ ^ 2) • u τ) 0 s := fun s hs => by
    have h1 := (hsqrt_v_d s hs).smul (hu_d s hs)
    have h0 : Real.sqrt (‖v s‖ ^ 2) • (-(2 * ‖y s‖ ^ 2)⁻¹ • u s) +
        ((2 * ‖y s‖ ^ 2)⁻¹ * Real.sqrt (‖v s‖ ^ 2)) • u s = 0 := by
      rw [smul_smul, ← add_smul]
      convert zero_smul ℝ (u s)
      ring
    rwa [h0] at h1
  have hv_ray_zero : ∀ s ∈ Set.Icc t₁ t₂,
      HasDerivAt (fun τ => (Real.sqrt (‖v τ‖ ^ 2))⁻¹ • v τ) 0 s := fun s hs => by
    have h1 := (hinv_sqrt_v_d s hs).smul (hv_d s hs)
    have h0 : (Real.sqrt (‖v s‖ ^ 2))⁻¹ • ((2 * ‖y s‖ ^ 2)⁻¹ • v s) +
        (-(2 * ‖y s‖ ^ 2)⁻¹ * (Real.sqrt (‖v s‖ ^ 2))⁻¹) • v s = 0 := by
      rw [smul_smul, ← add_smul]
      convert zero_smul ℝ (v s)
      ring
    rwa [h0] at h1
  intro s hs
  rcases eq_or_lt_of_le ht with rfl | hlt
  · have hst : s = t₁ := le_antisymm hs.2 hs.1
    subst hst
    refine ⟨hv1_pos, ?_, ?_⟩
    · rw [div_self hv1_pos.ne', Real.sqrt_one, div_one, one_smul]
    · rw [div_self hv1_pos.ne', Real.sqrt_one, one_smul]
  · have hu_eq : Real.sqrt (‖v s‖ ^ 2) • u s = Real.sqrt (‖v t₁‖ ^ 2) • u t₁ :=
      (convex_Icc t₁ t₂).is_const_of_fderivWithin_eq_zero
        (fun τ hτ => (hu_ray_zero τ hτ).differentiableAt.differentiableWithinAt)
        (fun τ hτ => by
          rw [(hu_ray_zero τ hτ).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hlt τ hτ)]
          ext w; simp)
        hs ⟨le_rfl, ht⟩
    have hv_eq : (Real.sqrt (‖v s‖ ^ 2))⁻¹ • v s = (Real.sqrt (‖v t₁‖ ^ 2))⁻¹ • v t₁ :=
      (convex_Icc t₁ t₂).is_const_of_fderivWithin_eq_zero
        (fun τ hτ => (hv_ray_zero τ hτ).differentiableAt.differentiableWithinAt)
        (fun τ hτ => by
          rw [(hv_ray_zero τ hτ).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hlt τ hτ)]
          ext w; simp)
        hs ⟨le_rfl, ht⟩
    have hsne : Real.sqrt (‖v s‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hvs_pos s hs)).ne'
    have h1ne : Real.sqrt (‖v t₁‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hv1_pos).ne'
    have hratio : Real.sqrt (‖v s‖ ^ 2 / ‖v t₁‖ ^ 2) = Real.sqrt (‖v s‖ ^ 2) / Real.sqrt (‖v t₁‖ ^ 2) :=
      Real.sqrt_div (hvs_pos s hs).le _
    refine ⟨hvs_pos s hs, ?_, ?_⟩
    · have h := congrArg (fun w : Euc 2 => (Real.sqrt (‖v s‖ ^ 2))⁻¹ • w) hu_eq
      rw [smul_smul, inv_mul_cancel₀ hsne, one_smul, smul_smul] at h
      rw [h, hratio]
      congr 1; field_simp [hsne, h1ne]
    · have h := congrArg (fun w : Euc 3 => Real.sqrt (‖v s‖ ^ 2) • w) hv_eq
      rw [smul_smul, mul_inv_cancel₀ hsne, one_smul, smul_smul] at h
      rw [hratio]
      refine h.trans (congrArg (· • v t₁) ?_)
      field_simp [hsne, h1ne]

/-- Algebraic identification of the ratio `‖v t₂‖² / ‖v t₁‖²` with `morse23FlowFactor`! -/
lemma morse23_ratio_eq_flowFactor {ε c_hi : ℝ} (hε : 0 < ε) (hc : 0 < c_hi)
    {u₁ u₂ : Euc 2} {v₁ v₂ : Euc 3}
    (hv₁ : ‖v₁‖ ^ 2 = ε) (hprod : ‖u₂‖ ^ 2 * ‖v₂‖ ^ 2 = ‖u₁‖ ^ 2 * ‖v₁‖ ^ 2)
    (hmod : -‖u₂‖ ^ 2 + ‖v₂‖ ^ 2 = c_hi) (hv₂_pos : 0 < ‖v₂‖ ^ 2) :
    ‖v₂‖ ^ 2 / ‖v₁‖ ^ 2 = morse23FlowFactor ε c_hi u₁ := by
  set s := ‖v₂‖ ^ 2 / ε
  have hs_pos : 0 < s := div_pos hv₂_pos hε
  have hv₂_eq : ‖v₂‖ ^ 2 = ε * s := by dsimp only [s]; field_simp [hε.ne']
  have hu₂_eq : ‖u₂‖ ^ 2 = ‖u₁‖ ^ 2 / s := by
    rw [hv₁, hv₂_eq] at hprod
    have hmul : ‖u₂‖ ^ 2 * s = ‖u₁‖ ^ 2 := mul_left_cancel₀ hε.ne' (by linarith)
    rw [eq_div_iff hs_pos.ne']; exact hmul
  have hquad : ε * s ^ 2 - c_hi * s - ‖u₁‖ ^ 2 = 0 := by
    rw [hu₂_eq, hv₂_eq] at hmod
    have hmul := congrArg (· * s) hmod
    field_simp [hs_pos.ne'] at hmul
    linarith
  have hsq_eq : (2 * ε * s - c_hi) ^ 2 = Real.sqrt (c_hi ^ 2 + 4 * ε * ‖u₁‖ ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [hquad]
  have hpos_lhs : 0 < 2 * ε * s - c_hi := by
    have : 0 ≤ ‖u₁‖ ^ 2 / s := by positivity
    rw [hu₂_eq, hv₂_eq] at hmod
    nlinarith [hε, hs_pos]
  have hlin : 2 * ε * s - c_hi = Real.sqrt (c_hi ^ 2 + 4 * ε * ‖u₁‖ ^ 2) := by
    nlinarith [Real.sqrt_nonneg (c_hi ^ 2 + 4 * ε * ‖u₁‖ ^ 2)]
  rw [hv₁]
  change s = (c_hi + Real.sqrt (c_hi ^ 2 + 4 * ε * ‖u₁‖ ^ 2)) / (2 * ε)
  rw [eq_div_iff (by positivity)]
  linarith

end NormalizedMorseBallCalculus

/-! ## Part 3 — Single Global Obstacle-Avoiding Wall-Trapped Flow (`ObstacleAvoidingFlow5D`) -/

section ObstacleAvoidingFlow5D

/-- Open obstacle union `⋃ p, (φ p).symm '' ball 0 (√(ε p / 4))` containing every critical point
in `[a, b]` and strictly contained in the interior of every standard 2-handle `H2_raw p`. -/
def obsSet
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) : Set X :=
  ⋃ p : CritInStrip5D F a b, (D.φ p).symm '' Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4))

/-- Closed obstacle union `⋃ p, (φ p).symm '' closedBall 0 (√(ε p / 4))`. -/
def clObsSet
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) : Set X :=
  ⋃ p : CritInStrip5D F a b, (D.φ p).symm '' Metric.closedBall (0 : Euc5) (Real.sqrt (D.ε p / 4))

lemma obsSet_subset_clObsSet
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) :
    obsSet D ⊆ clObsSet D :=
  Set.iUnion_mono fun _ => Set.image_mono Metric.ball_subset_closedBall

lemma sqrt_eps_div_four_lt_half_R
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) (p : CritInStrip5D F a b) :
    Real.sqrt (D.ε p / 4) < D.R p / 2 := by
  have hsq : Real.sqrt (D.ε p / 4) ^ 2 < (D.R p / 2) ^ 2 := by
    rw [Real.sq_sqrt (by linarith [D.ε_pos p])]
    have hR := D.ε_le_R p
    have hRp := D.R_pos p
    nlinarith
  nlinarith [Real.sqrt_nonneg (D.ε p / 4), D.R_pos p]

lemma isOpen_obsSet
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) :
    IsOpen (obsSet D) := by
  refine isOpen_iUnion fun p => ?_
  have hsub : Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4)) ⊆ (D.φ p).target :=
    (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [sqrt_eps_div_four_lt_half_R D p, D.R_pos p]))).trans
      (D.cbR_sub_tgt p)
  have hEq : (D.φ p).symm '' Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4)) =
      (D.φ p).source ∩ (D.φ p) ⁻¹' Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(D.φ p).map_target (hsub hy), by rw [Set.mem_preimage, (D.φ p).right_inv (hsub hy)]; exact hy⟩
    · rintro ⟨hx, hφx⟩
      exact ⟨D.φ p x, hφx, (D.φ p).left_inv hx⟩
  rw [hEq]
  exact (D.φ p).continuousOn.isOpen_inter_preimage (D.φ p).open_source Metric.isOpen_ball

lemma locallyFinite_BR
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k) {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) :
    LocallyFinite (fun p : CritInStrip5D F a b => (D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p)) := by
  intro x
  obtain ⟨N, hN⟩ := hslab_unbdd x
  refine ⟨{w : X | r_sm w < slabCut (2 * N + 2)},
    (isOpen_lt hr_cont continuous_const).mem_nhds hN, ?_⟩
  refine (D.slabOf_fin (2 * N + 2)).subset ?_
  intro p hp
  rcases hp with ⟨w, hwB, hwr⟩
  have hwslab := D.BR_sub_slab p hwB
  by_contra hgt
  have hgt' : 2 * N + 2 < D.slabOf p := Nat.lt_of_not_ge hgt
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : D.slabOf p ≠ 0) with ⟨m, hm⟩
  rw [hm] at hwslab
  have h1 : slabCut m < r_sm w := wallFreeSlabOn_gt_slabCut hδ_pos hwslab
  have h2 : slabCut (2 * N + 2) ≤ slabCut m := hslab_mono.monotone (by omega)
  have h3 : r_sm w < slabCut (2 * N + 2) := hwr
  linarith

lemma isClosed_clObsSet
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k) {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) :
    IsClosed (clObsSet D) := by
  have hlf : LocallyFinite (fun p : CritInStrip5D F a b =>
      (D.φ p).symm '' Metric.closedBall (0 : Euc5) (Real.sqrt (D.ε p / 4))) :=
    (locallyFinite_BR hr_cont hslab_mono hslab_unbdd hδ_pos D).subset fun p =>
      Set.image_mono (Metric.closedBall_subset_closedBall
        (by linarith [sqrt_eps_div_four_lt_half_R D p, D.R_pos p]))
  refine hlf.isClosed_iUnion fun p => ?_
  have hsub : Metric.closedBall (0 : Euc5) (Real.sqrt (D.ε p / 4)) ⊆ (D.φ p).target :=
    (Metric.closedBall_subset_closedBall
      (by linarith [sqrt_eps_div_four_lt_half_R D p, D.R_pos p])).trans (D.cbR_sub_tgt p)
  exact ((isCompact_closedBall (0 : Euc5) _).image_of_continuousOn
    ((D.φ p).continuousOn_symm.mono hsub)).isClosed

lemma crit_mem_obsSet
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    {x : X} (ha : a ≤ F x) (hb : F x ≤ b) (hc : IsCriticalPt 5 F x) :
    x ∈ obsSet D := by
  let p : CritInStrip5D F a b := ⟨x, ha, hb, hc⟩
  refine Set.mem_iUnion.mpr ⟨p, 0, Metric.mem_ball_self (Real.sqrt_pos.mpr (by linarith [D.ε_pos p])), ?_⟩
  rw [← D.φ_zero p, (D.φ p).left_inv (D.φ_src p)]

/-- **Single Global Obstacle-Avoiding Wall-Trapped Flow Package (`ObstacleAvoidingFlow5D`)**:
Constructs ONE global normalized collinear flow `Φ_ext` built from compact-exhaustion `C^∞` flows
`Φ_N` on `W \ obsSet D`, together with exact 3-slab trapping, local `C^∞` agreement, and the
exact Morse-ball trajectory calculus! -/
structure ObstacleAvoidingFlow5D
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) where
  X_N : ℕ → SmoothVectorField 5 X
  W_N : ℕ → Set X
  Φ_N : ℕ → ℝ → X → X
  WN_open : ∀ N, IsOpen (W_N N)
  KN_sub : ∀ (N : ℕ) (w : X), r_sm w ≤ slabCut (2 * N + 4) → a ≤ F w → F w ≤ b →
    w ∉ obsSet D → w ∈ W_N N
  XN_col : ∀ (N : ℕ) (w : X), w ∈ W_N N →
    (X_N N).toFun w = (D.X_glob.lieDeriv F w)⁻¹ • D.X_glob.toFun w
  XN_F : ∀ (N : ℕ) (w : X), w ∈ W_N N → (X_N N).lieDeriv F w = 1
  ΦN_zero : ∀ N w, Φ_N N 0 w = w
  ΦN_add : ∀ N s t w, Φ_N N s (Φ_N N t w) = Φ_N N (s + t) w
  ΦN_sm : ∀ N, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry (Φ_N N))
  ΦN_curve : ∀ N w, (X_N N).IsIntegralCurve (fun t => Φ_N N t w) Set.univ
  ΦN_deriv : ∀ N (h : X → ℝ), ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ h →
    ∀ t w, HasDerivAt (fun τ => h (Φ_N N τ w)) ((X_N N).lieDeriv h (Φ_N N t w)) t
  trap_N : ∀ (N : ℕ) (z : X) (t : ℝ),
    r_sm z < slabCut (2 * N + 2) → a ≤ F z → F z ≤ b → a ≤ F z + t → F z + t ≤ b →
    (∀ τ ∈ Set.uIcc 0 t, Φ_N N τ z ∉ obsSet D) →
    ∀ τ ∈ Set.uIcc 0 t,
      r_sm (Φ_N N τ z) < slabCut (2 * N + 3) ∧ F (Φ_N N τ z) = F z + τ ∧ Φ_N N τ z ∈ W_N N
  trap_slab_reach : ∀ (N : ℕ) (p : CritInStrip5D F a b) (z : X) (t : ℝ),
    z ∈ wallFreeSlabOn r_sm slabCut δ_wall (D.slabOf p) →
    r_sm z < slabCut (2 * N + 2) → a ≤ F z → F z ≤ b → a ≤ F z + t → F z + t ≤ b →
    (∀ τ ∈ Set.uIcc 0 t, Φ_N N τ z ∉ obsSet D) →
    ∀ τ ∈ Set.uIcc 0 t, ∀ q : CritInStrip5D F a b,
      Φ_N N τ z ∈ wallFreeSlabOn r_sm slabCut δ_wall (D.slabOf q) →
      D.slabOf q ≤ D.slabOf p + 4 ∧ D.slabOf p ≤ D.slabOf q + 4
  agree_N : ∀ (N₁ N₂ : ℕ) (z : X) (t : ℝ),
    r_sm z < slabCut (2 * N₁ + 2) → r_sm z < slabCut (2 * N₂ + 2) →
    a ≤ F z → F z ≤ b → a ≤ F z + t → F z + t ≤ b →
    (∀ τ ∈ Set.uIcc 0 t, Φ_N N₁ τ z ∉ obsSet D) →
    ∀ τ ∈ Set.uIcc 0 t, Φ_N N₁ τ z = Φ_N N₂ τ z
  Φ_ext : ℝ → X → X
  Φ_ext_eq_N : ∀ (N : ℕ) (z : X) (t : ℝ),
    r_sm z < slabCut (2 * N + 2) → a ≤ F z → F z ≤ b → a ≤ F z + t → F z + t ≤ b →
    (∀ τ ∈ Set.uIcc 0 t, Φ_N N τ z ∉ obsSet D) →
    ∀ τ ∈ Set.uIcc 0 t, Φ_ext τ z = Φ_N N τ z

set_option maxHeartbeats 1200000 in
/-- **Unconditional Construction of `ObstacleAvoidingFlow5D`** for any `AdaptedMorse2StripData5D`! -/
theorem exists_obstacle_avoiding_flow_5d
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ}
    (hK_cpt : ∀ k : ℕ, IsCompact {x : X | r_sm x ≤ slabCut k ∧ a ≤ F x ∧ F x ≤ b})
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) :
    Nonempty (ObstacleAvoidingFlow5D D) := by
  classical
  let U_pos : Set X := {x : X | 0 < D.X_glob.lieDeriv F x}
  have hUpos_open : IsOpen U_pos :=
    isOpen_lt continuous_const (D.X_glob.contMDiff_lieDeriv hF_sm).continuous
  have hflow_N : ∀ N : ℕ,
      ∃ (X_N : SmoothVectorField 5 X) (W_N : Set X) (Φ_N : ℝ → X → X),
        IsOpen W_N ∧
        (∀ w : X, r_sm w ≤ slabCut (2 * N + 4) → a ≤ F w → F w ≤ b → w ∉ obsSet D → w ∈ W_N) ∧
        (∀ w ∈ W_N, X_N.toFun w = (D.X_glob.lieDeriv F w)⁻¹ • D.X_glob.toFun w) ∧
        (∀ w ∈ W_N, X_N.lieDeriv F w = 1) ∧
        (∀ w, Φ_N 0 w = w) ∧
        (∀ s t w, Φ_N s (Φ_N t w) = Φ_N (s + t) w) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ_N) ∧
        (∀ w, X_N.IsIntegralCurve (fun t => Φ_N t w) Set.univ) ∧
        (∀ (h : X → ℝ), ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ h →
          ∀ t w, HasDerivAt (fun τ => h (Φ_N τ w)) (X_N.lieDeriv h (Φ_N t w)) t) := by
    intro N
    let K_N : Set X := {x : X | r_sm x ≤ slabCut (2 * N + 4) ∧ a ≤ F x ∧ F x ≤ b} \ obsSet D
    have hKN_cpt : IsCompact K_N := (hK_cpt (2 * N + 4)).diff (isOpen_obsSet D)
    have hKU : K_N ⊆ U_pos := fun x hx =>
      (D.X_glob_pos_iff x hx.1.2.1 hx.1.2.2).mpr fun hc => hx.2 (crit_mem_obsSet D hx.1.2.1 hx.1.2.2 hc)
    obtain ⟨X_N, W_N, _, Φ_N, hW_open, hKW, _, _, _, _, hXn_col, hXn_F, hΦ0, hΦ_add, _, hΦ_sm,
      hΦ_curve, hΦ_deriv⟩ :=
      exists_compact_normalized_collinear_flow_5d hF_sm D.X_glob hKN_cpt hUpos_open hKU fun _ hw => hw
    exact ⟨X_N, W_N, Φ_N, hW_open, fun w hr h1 h2 hno => hKW ⟨⟨hr, h1, h2⟩, hno⟩,
      hXn_col, hXn_F, hΦ0, hΦ_add, hΦ_sm, hΦ_curve, hΦ_deriv⟩
  choose X_N W_N Φ_N hWN_open hKN_sub hXN_col hXN_F hΦN0 hΦN_add hΦN_sm hΦN_curve hΦN_deriv
    using hflow_N
  have hΦN_cont : ∀ N, Continuous (Function.uncurry (Φ_N N)) := fun N => (hΦN_sm N).continuous
  have hXN_even : ∀ (N k : ℕ) (w : X), w ∈ W_N N →
      |r_sm w - slabCut (2 * k)| ≤ δ_wall (2 * k) → w ∈ U_pos → 0 < (X_N N).lieDeriv r_sm w := by
    intro N k w hw hwal hwU
    have hpos : 0 < mfderivReal 5 r_sm w (D.X_glob.toFun w) := by
      simpa [SmoothVectorField.lieDeriv] using D.X_glob_walls.1 k w hwal
    change 0 < mfderivReal 5 r_sm w ((X_N N).toFun w)
    rw [hXN_col N w hw, map_smul, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hwU) hpos
  have hXN_odd : ∀ (N k : ℕ) (w : X), w ∈ W_N N →
      |r_sm w - slabCut (2 * k + 1)| ≤ δ_wall (2 * k + 1) → w ∈ U_pos → (X_N N).lieDeriv r_sm w < 0 := by
    intro N k w hw hwal hwU
    have hneg : mfderivReal 5 r_sm w (D.X_glob.toFun w) < 0 := by
      simpa [SmoothVectorField.lieDeriv] using D.X_glob_walls.2 k w hwal
    change mfderivReal 5 r_sm w ((X_N N).toFun w) < 0
    rw [hXN_col N w hw, map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hwU) hneg
  -- General backward & forward window-trapping helpers for `Φ_N N` whenever `γ` avoids `obsSet D`:
  have hwindow_bwd : ∀ (N : ℕ) (lo : Option ℕ) (hi : ℕ) (z : X) (t : ℝ),
      hi ≤ 2 * N + 4 → (∀ j, lo = some j → Odd j) → Even hi →
      z ∈ openWallWindowOn r_sm slabCut lo hi →
      t ≤ 0 → a ≤ F z → F z ≤ b → a ≤ F z + t →
      (∀ τ ∈ Set.Icc t 0, Φ_N N τ z ∉ obsSet D) →
      ∀ τ ∈ Set.Icc t 0,
        Φ_N N τ z ∈ openWallWindowOn r_sm slabCut lo hi ∧ F (Φ_N N τ z) = F z + τ ∧ Φ_N N τ z ∈ W_N N := by
    intro N lo hi z t hhi hlo_odd hhi_even hz_win ht0 _ hzb hta havoid τ hτ
    let WN' : Set X := W_N N ∩ U_pos
    have hWN'_open : IsOpen WN' := (hWN_open N).inter hUpos_open
    have hWN'_F : ∀ w ∈ WN', (X_N N).lieDeriv F w = 1 := fun w hw => hXN_F N w hw.1
    rcases hhi_even with ⟨k_hi, hk_hi⟩
    have hk_hi' : hi = 2 * k_hi := by omega
    have hback := selfTrappingWindowOn_backward_avoiding hr_sm hδ_pos hF_sm
      (hΦN0 N) (hΦN_cont N) (hΦN_deriv N) hWN'_open hWN'_F
      (lo := lo) (hi := hi)
      (fun w hw hwal => hXN_even N k_hi w hw.1 (by rwa [← hk_hi']) hw.2)
      (fun l hl w hw hwal => by
        rcases hlo_odd l hl with ⟨k_lo, hk_lo⟩
        exact hXN_odd N k_lo w hw.1 (by rwa [← hk_lo]) hw.2)
      (a_lo := a) (b_hi := b)
      (fun w hcl h1 h2 hno => by
        have hr : r_sm w ≤ slabCut (2 * N + 4) := by
          have hle : r_sm w ≤ slabCut hi := by cases lo <;> [exact hcl; exact hcl.2]
          exact hle.trans (hslab_mono.monotone hhi)
        exact ⟨hKN_sub N w hr h1 h2 hno,
          (D.X_glob_pos_iff w h1 h2).mpr fun hc => hno (crit_mem_obsSet D h1 h2 hc)⟩)
      (z := z) hz_win hzb ht0 hta (Obs := obsSet D) havoid τ hτ
    exact ⟨hback.1, hback.2.1, hback.2.2.1⟩
  have hwindow_fwd : ∀ (N : ℕ) (lo : Option ℕ) (hi : ℕ) (z : X) (t : ℝ),
      hi ≤ 2 * N + 4 → (∀ j, lo = some j → Even j) → Odd hi →
      z ∈ openWallWindowOn r_sm slabCut lo hi →
      0 ≤ t → a ≤ F z → F z ≤ b → F z + t ≤ b →
      (∀ τ ∈ Set.Icc 0 t, Φ_N N τ z ∉ obsSet D) →
      ∀ τ ∈ Set.Icc 0 t,
        Φ_N N τ z ∈ openWallWindowOn r_sm slabCut lo hi ∧ F (Φ_N N τ z) = F z + τ ∧ Φ_N N τ z ∈ W_N N := by
    intro N lo hi z t hhi hlo_even hhi_odd hz_win ht0 hza _ htb havoid τ hτ
    let WN' : Set X := W_N N ∩ U_pos
    have hWN'_open : IsOpen WN' := (hWN_open N).inter hUpos_open
    have hWN'_F : ∀ w ∈ WN', (X_N N).lieDeriv F w = 1 := fun w hw => hXN_F N w hw.1
    rcases hhi_odd with ⟨k_hi, hk_hi⟩
    have hfwd := selfTrappingWindowOn_forward_avoiding hr_sm hδ_pos hF_sm
      (hΦN0 N) (hΦN_cont N) (hΦN_deriv N) hWN'_open hWN'_F
      (lo := lo) (hi := hi)
      (fun w hw hwal => hXN_odd N k_hi w hw.1 (by rwa [← hk_hi]) hw.2)
      (fun l hl w hw hwal => by
        rcases hlo_even l hl with ⟨k_lo, hk_lo⟩
        have hk_lo' : l = 2 * k_lo := by omega
        exact hXN_even N k_lo w hw.1 (by rwa [← hk_lo']) hw.2)
      (a_lo := a) (b_hi := b)
      (fun w hcl h1 h2 hno => by
        have hr : r_sm w ≤ slabCut (2 * N + 4) := by
          have hle : r_sm w ≤ slabCut hi := by cases lo <;> [exact hcl; exact hcl.2]
          exact hle.trans (hslab_mono.monotone hhi)
        exact ⟨hKN_sub N w hr h1 h2 hno,
          (D.X_glob_pos_iff w h1 h2).mpr fun hc => hno (crit_mem_obsSet D h1 h2 hc)⟩)
      (z := z) hz_win hza ht0 htb (Obs := obsSet D) havoid τ hτ
    exact ⟨hfwd.1, hfwd.2.1, hfwd.2.2.1⟩
  have htrap_N : ∀ (N : ℕ) (z : X) (t : ℝ),
      r_sm z < slabCut (2 * N + 2) → a ≤ F z → F z ≤ b → a ≤ F z + t → F z + t ≤ b →
      (∀ τ ∈ Set.uIcc 0 t, Φ_N N τ z ∉ obsSet D) →
      ∀ τ ∈ Set.uIcc 0 t,
        r_sm (Φ_N N τ z) < slabCut (2 * N + 3) ∧ F (Φ_N N τ z) = F z + τ ∧ Φ_N N τ z ∈ W_N N := by
    intro N z t hzr hza hzb hta htb havoid τ hτ
    by_cases ht0 : t ≤ 0
    · have hτ' : τ ∈ Set.Icc t 0 := by rwa [Set.uIcc_of_ge ht0] at hτ
      have hav' : ∀ s ∈ Set.Icc t 0, Φ_N N s z ∉ obsSet D := fun s hs =>
        havoid s (by rwa [Set.uIcc_of_ge ht0])
      have h := hwindow_bwd N none (2 * N + 2) z t (by omega)
        (fun _ h => by cases h) ⟨N + 1, by omega⟩ hzr ht0 hza hzb hta hav' τ hτ'
      exact ⟨lt_trans h.1 (hslab_mono (by omega)), h.2.1, h.2.2⟩
    · have ht0' : 0 ≤ t := le_of_not_ge ht0
      have hτ' : τ ∈ Set.Icc 0 t := by rwa [Set.uIcc_of_le ht0'] at hτ
      have hav' : ∀ s ∈ Set.Icc 0 t, Φ_N N s z ∉ obsSet D := fun s hs =>
        havoid s (by rwa [Set.uIcc_of_le ht0'])
      have h := hwindow_fwd N none (2 * N + 3) z t (by omega)
        (fun _ h => by cases h) ⟨N + 1, by omega⟩
        (lt_trans hzr (hslab_mono (by omega))) ht0' hza hzb htb hav' τ hτ'
      exact ⟨h.1, h.2.1, h.2.2⟩
  -- Exact slab-reachability: `slabOf q ≤ slabOf p + 4 ∧ slabOf p ≤ slabOf q + 4`!
  have htrap_reach : ∀ (N : ℕ) (p : CritInStrip5D F a b) (z : X) (t : ℝ),
      z ∈ wallFreeSlabOn r_sm slabCut δ_wall (D.slabOf p) →
      r_sm z < slabCut (2 * N + 2) → a ≤ F z → F z ≤ b → a ≤ F z + t → F z + t ≤ b →
      (∀ τ ∈ Set.uIcc 0 t, Φ_N N τ z ∉ obsSet D) →
      ∀ τ ∈ Set.uIcc 0 t, ∀ q : CritInStrip5D F a b,
        Φ_N N τ z ∈ wallFreeSlabOn r_sm slabCut δ_wall (D.slabOf q) →
        D.slabOf q ≤ D.slabOf p + 4 ∧ D.slabOf p ≤ D.slabOf q + 4 := by
    intro N p z t hz_slab hzr hza hzb hta htb havoid τ hτ q hq_slab
    have hlt_p : r_sm z < slabCut (D.slabOf p) := wallFreeSlabOn_lt_slabCut hδ_pos hz_slab
    have hupper : r_sm (Φ_N N τ z) < slabCut (D.slabOf p + 2) := by
      by_cases hpN : D.slabOf p ≤ 2 * N + 2
      · by_cases ht0 : t ≤ 0
        · have hτ' : τ ∈ Set.Icc t 0 := by rwa [Set.uIcc_of_ge ht0] at hτ
          have hav' : ∀ s ∈ Set.Icc t 0, Φ_N N s z ∉ obsSet D := fun s hs =>
            havoid s (by rwa [Set.uIcc_of_ge ht0])
          let hi : ℕ := if Even (D.slabOf p) then D.slabOf p else D.slabOf p + 1
          have hhi_even : Even hi := by
            dsimp only [hi]; split_ifs with h
            · exact h
            · rw [Nat.not_even_iff_odd] at h; exact h.add_odd odd_one
          have hhi_le : hi ≤ 2 * N + 4 := by dsimp only [hi]; split_ifs <;> omega
          have hhi_ge : D.slabOf p ≤ hi := by dsimp only [hi]; split_ifs <;> omega
          have hhi_le2 : hi ≤ D.slabOf p + 2 := by dsimp only [hi]; split_ifs <;> omega
          have h := hwindow_bwd N none hi z t hhi_le (fun _ h => by cases h) hhi_even
            (lt_of_lt_of_le hlt_p (hslab_mono.monotone hhi_ge)) ht0 hza hzb hta hav' τ hτ'
          exact lt_of_lt_of_le h.1 (hslab_mono.monotone hhi_le2)
        · have ht0' : 0 ≤ t := le_of_not_ge ht0
          have hτ' : τ ∈ Set.Icc 0 t := by rwa [Set.uIcc_of_le ht0'] at hτ
          have hav' : ∀ s ∈ Set.Icc 0 t, Φ_N N s z ∉ obsSet D := fun s hs =>
            havoid s (by rwa [Set.uIcc_of_le ht0'])
          let hi : ℕ := if Odd (D.slabOf p) then D.slabOf p else D.slabOf p + 1
          have hhi_odd : Odd hi := by
            dsimp only [hi]; split_ifs with h
            · exact h
            · rw [Nat.not_odd_iff_even] at h; exact h.add_odd odd_one
          have hhi_le : hi ≤ 2 * N + 4 := by dsimp only [hi]; split_ifs <;> omega
          have hhi_ge : D.slabOf p ≤ hi := by dsimp only [hi]; split_ifs <;> omega
          have hhi_le2 : hi ≤ D.slabOf p + 2 := by dsimp only [hi]; split_ifs <;> omega
          have h := hwindow_fwd N none hi z t hhi_le (fun _ h => by cases h) hhi_odd
            (lt_of_lt_of_le hlt_p (hslab_mono.monotone hhi_ge)) ht0' hza hzb htb hav' τ hτ'
          exact lt_of_lt_of_le h.1 (hslab_mono.monotone hhi_le2)
      · exact lt_of_lt_of_le (htrap_N N z t hzr hza hzb hta htb havoid τ hτ).1
          (hslab_mono.monotone (by omega))
    have hq_le : D.slabOf q ≤ D.slabOf p + 4 := by
      by_contra hgt
      have hgt' : D.slabOf p + 4 < D.slabOf q := Nat.lt_of_not_ge hgt
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : D.slabOf q ≠ 0) with ⟨mq, hmq⟩
      rw [hmq] at hq_slab
      have h1 : slabCut mq < r_sm (Φ_N N τ z) := wallFreeSlabOn_gt_slabCut hδ_pos hq_slab
      have h2 : slabCut (D.slabOf p + 2) ≤ slabCut mq := hslab_mono.monotone (by omega)
      linarith
    have hp_le : D.slabOf p ≤ D.slabOf q + 4 := by
      by_cases hp2 : D.slabOf p ≤ 3
      · omega
      · rcases Nat.exists_eq_succ_of_ne_zero (by omega : D.slabOf p ≠ 0) with ⟨m, hm⟩
        rw [hm] at hz_slab
        have hgt_m : slabCut m < r_sm z := wallFreeSlabOn_gt_slabCut hδ_pos hz_slab
        have hlower : slabCut (m - 1) < r_sm (Φ_N N τ z) := by
          by_cases ht0 : t ≤ 0
          · have hτ' : τ ∈ Set.Icc t 0 := by rwa [Set.uIcc_of_ge ht0] at hτ
            have hav' : ∀ s ∈ Set.Icc t 0, Φ_N N s z ∉ obsSet D := fun s hs =>
              havoid s (by rwa [Set.uIcc_of_ge ht0])
            let lo : ℕ := if Odd m then m else m - 1
            have hlo_odd : Odd lo := by
              dsimp only [lo]; split_ifs with h
              · exact h
              · rw [Nat.not_odd_iff_even] at h
                rcases h with ⟨k, hk⟩
                exact ⟨k - 1, by omega⟩
            have hlo_le : lo ≤ m := by dsimp only [lo]; split_ifs <;> omega
            have hlo_ge : m - 1 ≤ lo := by dsimp only [lo]; split_ifs <;> omega
            have h := hwindow_bwd N (some lo) (2 * N + 2) z t (by omega)
              (fun j hj => by cases hj; exact hlo_odd) ⟨N + 1, by omega⟩
              ⟨lt_of_le_of_lt (hslab_mono.monotone hlo_le) hgt_m, hzr⟩
              ht0 hza hzb hta hav' τ hτ'
            exact lt_of_le_of_lt (hslab_mono.monotone hlo_ge) h.1.1
          · have ht0' : 0 ≤ t := le_of_not_ge ht0
            have hτ' : τ ∈ Set.Icc 0 t := by rwa [Set.uIcc_of_le ht0'] at hτ
            have hav' : ∀ s ∈ Set.Icc 0 t, Φ_N N s z ∉ obsSet D := fun s hs =>
              havoid s (by rwa [Set.uIcc_of_le ht0'])
            let lo : ℕ := if Even m then m else m - 1
            have hlo_even : Even lo := by
              dsimp only [lo]; split_ifs with h
              · exact h
              · rw [Nat.not_even_iff_odd] at h
                rcases h with ⟨k, hk⟩
                exact ⟨k, by omega⟩
            have hlo_le : lo ≤ m := by dsimp only [lo]; split_ifs <;> omega
            have hlo_ge : m - 1 ≤ lo := by dsimp only [lo]; split_ifs <;> omega
            have h := hwindow_fwd N (some lo) (2 * N + 3) z t (by omega)
              (fun j hj => by cases hj; exact hlo_even) ⟨N + 1, by omega⟩
              ⟨lt_of_le_of_lt (hslab_mono.monotone hlo_le) hgt_m,
                lt_trans hzr (hslab_mono (by omega))⟩
              ht0' hza hzb htb hav' τ hτ'
            exact lt_of_le_of_lt (hslab_mono.monotone hlo_ge) h.1.1
        have hq_lt : r_sm (Φ_N N τ z) < slabCut (D.slabOf q) := wallFreeSlabOn_lt_slabCut hδ_pos hq_slab
        by_contra hgt
        have hgt' : D.slabOf q + 4 < D.slabOf p := Nat.lt_of_not_ge hgt
        have hsc : slabCut (D.slabOf q) ≤ slabCut (m - 1) := hslab_mono.monotone (by omega)
        linarith
    exact ⟨hq_le, hp_le⟩
  -- Clean uniqueness lemma using `SmoothVectorField.integralCurve_unique_of_Ioo`:
  have hagree_of_in_both : ∀ (N₁ N₂ : ℕ) (z : X) (t : ℝ),
      (∀ τ ∈ Set.uIcc 0 t, Φ_N N₁ τ z ∈ W_N N₁ ∩ W_N N₂) →
      ∀ τ ∈ Set.uIcc 0 t, Φ_N N₁ τ z = Φ_N N₂ τ z := by
    intro N₁ N₂ z t hI_sub_V τ hτ
    let V_open : Set ℝ := (fun s => Φ_N N₁ s z) ⁻¹' (W_N N₁ ∩ W_N N₂)
    have hV_open : IsOpen V_open :=
      ((hWN_open N₁).inter (hWN_open N₂)).preimage
        ((hΦN_cont N₁).comp (continuous_id.prodMk continuous_const))
    have hex_r : ∀ s : Set.uIcc 0 t, ∃ r : ℝ, 0 < r ∧ Metric.ball s.1 r ⊆ V_open :=
      fun s => Metric.isOpen_iff.mp hV_open s.1 (hI_sub_V s.1 s.2)
    choose r_pt hr_pos hr_sub using hex_r
    have hcov : Set.uIcc 0 t ⊆ ⋃ s : Set.uIcc 0 t, Metric.ball s.1 (r_pt s / 2) := fun s hs =>
      Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨s, hs⟩))⟩
    obtain ⟨S_fin, hS_cov⟩ := isCompact_uIcc.elim_finite_subcover
      (fun s : Set.uIcc 0 t => Metric.ball s.1 (r_pt s / 2)) (fun _ => Metric.isOpen_ball) hcov
    have hS_ne : S_fin.Nonempty := by
      obtain ⟨s, hs, _⟩ := Set.mem_iUnion₂.mp (hS_cov (Set.left_mem_uIcc : (0 : ℝ) ∈ Set.uIcc 0 t))
      exact ⟨s, hs⟩
    let η : ℝ := S_fin.inf' hS_ne (fun s => r_pt s / 2)
    have hη_pos : 0 < η := (Finset.lt_inf'_iff hS_ne).mpr fun s _ => half_pos (hr_pos s)
    let loI : ℝ := min 0 t - η
    let hiI : ℝ := max 0 t + η
    have hIoo_sub : Set.Ioo loI hiI ⊆ V_open := by
      intro s hs
      let s₀ : ℝ := max (min 0 t) (min (max 0 t) s)
      have hs₀_mem : s₀ ∈ Set.uIcc 0 t := ⟨le_max_left _ _, max_le min_le_max (min_le_left _ _)⟩
      have hdist_s₀ : dist s s₀ < η := by
        rw [Real.dist_eq, abs_lt]
        dsimp only [s₀, loI, hiI] at hs ⊢
        rcases lt_or_ge s (min 0 t) with hlt | hge
        · rw [min_eq_right (hlt.le.trans min_le_max), max_eq_left hlt.le]
          exact ⟨by linarith [hs.1], by linarith⟩
        · rcases le_or_gt s (max 0 t) with hle2 | hgt2
          · rw [min_eq_right hle2, max_eq_right hge]; exact ⟨by linarith, by linarith⟩
          · rw [min_eq_left hgt2.le, max_eq_right min_le_max]; exact ⟨by linarith, by linarith [hs.2]⟩
      obtain ⟨u, huS, hu_ball⟩ := Set.mem_iUnion₂.mp (hS_cov hs₀_mem)
      have hη_le : η ≤ r_pt u / 2 := Finset.inf'_le (fun w => r_pt w / 2) huS
      have hdist_u : dist s u.1 < r_pt u := by
        have htr := dist_triangle s s₀ u.1
        rw [Metric.mem_ball] at hu_ball
        linarith
      exact hr_sub u (Metric.mem_ball.mpr hdist_u)
    have hcurve1 : (X_N N₂).IsIntegralCurve (fun s => Φ_N N₁ s z) (Set.Ioo loI hiI) := by
      refine ⟨((hΦN_cont N₁).comp (continuous_id.prodMk continuous_const)).continuousOn, ?_⟩
      intro s hs e he hsrc
      have hV : Φ_N N₁ s z ∈ W_N N₁ ∩ W_N N₂ := hIoo_sub hs
      have hvec_eq : (X_N N₂).toFun (Φ_N N₁ s z) = (X_N N₁).toFun (Φ_N N₁ s z) := by
        rw [hXN_col N₂ _ hV.2, hXN_col N₁ _ hV.1]
      have hch_eq : chartVec e (X_N N₂).toFun (e (Φ_N N₁ s z)) =
          chartVec e (X_N N₁).toFun (e (Φ_N N₁ s z)) := by
        unfold chartVec; rw [e.left_inv hsrc, hvec_eq]
      rw [hch_eq]
      exact (hΦN_curve N₁ z).2 s (Set.mem_univ s) e he hsrc
    have hcurve2 : (X_N N₂).IsIntegralCurve (fun s => Φ_N N₂ s z) (Set.Ioo loI hiI) :=
      ⟨((hΦN_cont N₂).comp (continuous_id.prodMk continuous_const)).continuousOn,
       fun s _ e he hsrc => (hΦN_curve N₂ z).2 s (Set.mem_univ s) e he hsrc⟩
    have h0I : (0 : ℝ) ∈ Set.Ioo loI hiI :=
      ⟨by dsimp only [loI]; linarith [min_le_left (0 : ℝ) t],
       by dsimp only [hiI]; linarith [le_max_left (0 : ℝ) t]⟩
    have hτI : τ ∈ Set.Ioo loI hiI :=
      ⟨by dsimp only [loI]; linarith [hτ.1], by dsimp only [hiI]; linarith [hτ.2]⟩
    exact SmoothVectorField.integralCurve_unique_of_Ioo (X_N N₂) h0I hcurve1 hcurve2
      (by rw [hΦN0 N₁, hΦN0 N₂]) τ hτI
  have hagree_N : ∀ (N₁ N₂ : ℕ) (z : X) (t : ℝ),
      r_sm z < slabCut (2 * N₁ + 2) → r_sm z < slabCut (2 * N₂ + 2) →
      a ≤ F z → F z ≤ b → a ≤ F z + t → F z + t ≤ b →
      (∀ τ ∈ Set.uIcc 0 t, Φ_N N₁ τ z ∉ obsSet D) →
      ∀ τ ∈ Set.uIcc 0 t, Φ_N N₁ τ z = Φ_N N₂ τ z := by
    intro N₁ N₂ z t hr1 hr2 hza hzb hta htb havoid τ hτ
    let M : ℕ := max N₁ N₂
    have h1M : ∀ s ∈ Set.uIcc 0 t, Φ_N N₁ s z = Φ_N M s z :=
      hagree_of_in_both N₁ M z t fun s hs => by
        have h1 := htrap_N N₁ z t hr1 hza hzb hta htb havoid s hs
        have hr : r_sm (Φ_N N₁ s z) ≤ slabCut (2 * M + 4) :=
          h1.1.le.trans (hslab_mono.monotone (by omega))
        have hFa : a ≤ F (Φ_N N₁ s z) := by
          rw [h1.2.1]; rcases Set.mem_uIcc.mp hs with ⟨h0, h1'⟩ | ⟨h1', h0⟩ <;> linarith
        have hFb : F (Φ_N N₁ s z) ≤ b := by
          rw [h1.2.1]; rcases Set.mem_uIcc.mp hs with ⟨h0, h1'⟩ | ⟨h1', h0⟩ <;> linarith
        exact ⟨h1.2.2, hKN_sub M _ hr hFa hFb (havoid s hs)⟩
    have havoidM : ∀ s ∈ Set.uIcc 0 t, Φ_N M s z ∉ obsSet D := fun s hs => by
      rw [← h1M s hs]; exact havoid s hs
    have hrM : ∀ s ∈ Set.uIcc 0 t, r_sm (Φ_N M s z) < slabCut (2 * N₂ + 3) ∧
        F (Φ_N M s z) = F z + s ∧ Φ_N M s z ∈ W_N M := fun s hs => by
      by_cases ht0 : t ≤ 0
      · have hs' : s ∈ Set.Icc t 0 := by rwa [Set.uIcc_of_ge ht0] at hs
        have hav' : ∀ u ∈ Set.Icc t 0, Φ_N M u z ∉ obsSet D := fun u hu =>
          havoidM u (by rwa [Set.uIcc_of_ge ht0])
        have h := hwindow_bwd M none (2 * N₂ + 2) z t (by omega)
          (fun _ h => by cases h) ⟨N₂ + 1, by omega⟩ hr2 ht0 hza hzb hta hav' s hs'
        exact ⟨lt_trans h.1 (hslab_mono (by omega)), h.2.1, h.2.2⟩
      · have ht0' : 0 ≤ t := le_of_not_ge ht0
        have hs' : s ∈ Set.Icc 0 t := by rwa [Set.uIcc_of_le ht0'] at hs
        have hav' : ∀ u ∈ Set.Icc 0 t, Φ_N M u z ∉ obsSet D := fun u hu =>
          havoidM u (by rwa [Set.uIcc_of_le ht0'])
        have h := hwindow_fwd M none (2 * N₂ + 3) z t (by omega)
          (fun _ h => by cases h) ⟨N₂ + 1, by omega⟩
          (lt_trans hr2 (hslab_mono (by omega))) ht0' hza hzb htb hav' s hs'
        exact ⟨h.1, h.2.1, h.2.2⟩
    have hM2 : ∀ s ∈ Set.uIcc 0 t, Φ_N M s z = Φ_N N₂ s z :=
      hagree_of_in_both M N₂ z t fun s hs => by
        have h1 := hrM s hs
        have hr : r_sm (Φ_N M s z) ≤ slabCut (2 * N₂ + 4) :=
          h1.1.le.trans (hslab_mono.monotone (by omega))
        have hFa : a ≤ F (Φ_N M s z) := by
          rw [h1.2.1]; rcases Set.mem_uIcc.mp hs with ⟨h0, h1'⟩ | ⟨h1', h0⟩ <;> linarith
        have hFb : F (Φ_N M s z) ≤ b := by
          rw [h1.2.1]; rcases Set.mem_uIcc.mp hs with ⟨h0, h1'⟩ | ⟨h1', h0⟩ <;> linarith
        exact ⟨h1.2.2, hKN_sub N₂ _ hr hFa hFb (havoidM s hs)⟩
    exact (h1M τ hτ).trans (hM2 τ hτ)
  let N_of : X → ℕ := fun z => (hslab_unbdd z).choose
  have hN_of_lt : ∀ z : X, r_sm z < slabCut (2 * N_of z + 2) := fun z => (hslab_unbdd z).choose_spec
  let Φ_ext : ℝ → X → X := fun t z => Φ_N (N_of z) t z
  exact ⟨{
    X_N := X_N
    W_N := W_N
    Φ_N := Φ_N
    WN_open := hWN_open
    KN_sub := hKN_sub
    XN_col := hXN_col
    XN_F := hXN_F
    ΦN_zero := hΦN0
    ΦN_add := hΦN_add
    ΦN_sm := hΦN_sm
    ΦN_curve := hΦN_curve
    ΦN_deriv := hΦN_deriv
    trap_N := htrap_N
    trap_slab_reach := htrap_reach
    agree_N := hagree_N
    Φ_ext := Φ_ext
    Φ_ext_eq_N := fun N z t hzr hza hzb hta htb havoid τ hτ =>
      (hagree_N N (N_of z) z t hzr (hN_of_lt z) hza hzb hta htb havoid τ hτ).symm }⟩

/-- Bridge lemma: if a segment `[s₁, s₂]` of `τ ↦ F_flow.Φ_N N τ z` stays in `W_N N` and inside
`(D.φ p).symm '' (closedBall 0 (D.R p / 2) \ {0})`, then `y τ := D.φ p (F_flow.Φ_N N τ z)`
satisfies the exact normalized Morse-2 ODE hypotheses of `normalized_morse23_ode_exact`! -/
lemma ObstacleAvoidingFlow5D.morse23_exact_on_segment
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D)
    {N : ℕ} {z : X} {p : CritInStrip5D F a b} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (hW : ∀ τ ∈ Set.Icc s₁ s₂, O.Φ_N N τ z ∈ O.W_N N)
    (hin : ∀ τ ∈ Set.Icc s₁ s₂,
      O.Φ_N N τ z ∈ (D.φ p).symm '' (Metric.closedBall (0 : Euc5) (D.R p / 2) \ {0})) :
    let y : ℝ → Euc5 := fun τ => D.φ p (O.Φ_N N τ z)
    let u : ℝ → Euc 2 := fun τ => ((prodEucIso 2 3).symm (y τ)).1
    let v_vec : ℝ → Euc 3 := fun τ => ((prodEucIso 2 3).symm (y τ)).2
    (∀ τ ∈ Set.Icc s₁ s₂, ‖u τ‖ ^ 2 * ‖v_vec τ‖ ^ 2 = ‖u s₁‖ ^ 2 * ‖v_vec s₁‖ ^ 2) ∧
    (∀ τ₁ ∈ Set.Icc s₁ s₂, ∀ τ₂ ∈ Set.Icc s₁ s₂, τ₁ ≤ τ₂ →
      ‖u τ₂‖ ^ 2 ≤ ‖u τ₁‖ ^ 2 ∧ ‖v_vec τ₁‖ ^ 2 ≤ ‖v_vec τ₂‖ ^ 2) ∧
    (v_vec s₁ ≠ 0 → ∀ τ ∈ Set.Icc s₁ s₂,
      0 < ‖v_vec τ‖ ^ 2 ∧
      u τ = (1 / Real.sqrt (‖v_vec τ‖ ^ 2 / ‖v_vec s₁‖ ^ 2)) • u s₁ ∧
      v_vec τ = Real.sqrt (‖v_vec τ‖ ^ 2 / ‖v_vec s₁‖ ^ 2) • v_vec s₁) := by
  intro y u v_vec
  have hmax : D.φ p ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ X :=
    mem_maximalAtlas_of_contMDiffOn (D.φ p) (D.φ_sm p) (D.φ_symm_sm p)
  have hmem : ∀ τ ∈ Set.Icc s₁ s₂, y τ ∈ Metric.closedBall (0 : Euc5) (D.R p / 2) ∧ y τ ≠ 0 ∧
      O.Φ_N N τ z ∈ (D.φ p).source := fun τ hτ => by
    obtain ⟨w, ⟨hw_cb, hw_ne⟩, hw_eq⟩ := hin τ hτ
    have hw_tgt : w ∈ (D.φ p).target :=
      D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) hw_cb)
    have hyw : y τ = w := by dsimp only [y]; rw [← hw_eq, (D.φ p).right_inv hw_tgt]
    refine ⟨hyw ▸ hw_cb, hyw ▸ hw_ne, hw_eq ▸ (D.φ p).map_target hw_tgt⟩
  have hderiv : ∀ τ ∈ Set.Icc s₁ s₂,
      HasDerivAt y ((2 * ‖y τ‖ ^ 2)⁻¹ • morseGradVec 2 5 (y τ)) τ := fun τ hτ => by
    have h1 := (O.ΦN_curve N z).2 τ (Set.mem_univ τ) (D.φ p) hmax (hmem τ hτ).2.2
    have hsymm : (D.φ p).symm (y τ) = O.Φ_N N τ z := (D.φ p).left_inv (hmem τ hτ).2.2
    have hch : chartVec (D.φ p) (O.X_N N).toFun (y τ) =
        (2 * ‖y τ‖ ^ 2)⁻¹ • morseGradVec 2 5 (y τ) := by
      unfold chartVec
      rw [hsymm, O.XN_col N _ (hW τ hτ), map_smul, ← hsymm, D.lieDeriv_eq_two_norm_sq hF_sm p (hmem τ hτ).1]
      change (2 * ‖y τ‖ ^ 2)⁻¹ • chartVec (D.φ p) D.X_glob.toFun (y τ) = _
      rw [D.X_glob_morse p (y τ) (hmem τ hτ).1]
    rwa [hch] at h1
  exact normalized_morse23_ode_exact hs (fun τ hτ => (hmem τ hτ).2.1) hderiv

end ObstacleAvoidingFlow5D

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.exists_adapted_morse2_strip_data_5d
#print axioms Poincare4DModern.Outer.normalized_morse23_ode_exact
#print axioms Poincare4DModern.Outer.exists_obstacle_avoiding_flow_5d

