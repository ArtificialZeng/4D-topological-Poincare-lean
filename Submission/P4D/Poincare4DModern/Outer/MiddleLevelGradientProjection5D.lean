import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.WallTrappedMorseSmaleUnconditional5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Unconditional 5D Wall-Trapped Global Morse Gradient Projection `CappedInterior U \ Z → M_{5/2}`

This module closes the remaining geometric ingredient needed for 100% unconditional controlled
`1`-connectedness of the 4D middle level `M_{5/2} = S.intermediateLevel 2` on `CappedCylinder U`
(using ONLY standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Part 1 — Global Slab-by-Slab Wall-Free Morse Gradient Adaptation (`exists_global_adapted_morse_vf_5d`)**:
   - Decomposes the wall-free region of `CappedInterior U` into pairwise disjoint open wall-free
     slabs `wallFreeSlab S n` (`n : ℕ`), each containing only finitely many critical points of
     `S.F_self ∘ Subtype.val` and strictly separated from every wall `|r_sm - slabCut k| ≤ δ_wall k`.
   - Adapts `S.X_self` independently inside each `wallFreeSlab S n` on pairwise disjoint Morse balls
     around every critical point `p` to equal the exact linear Morse gradient `morseGradVec (S.critIdx p).1 5`
     on `(φ p).symm '' closedBall 0 (R p / 2)`, pasting into ONE global `C^∞` vector field
     `X_glob : SmoothVectorField 5 (CappedInterior U)` preserving `HasAlternatingWallSigns`,
     `0 ≤ X_glob.lieDeriv g`, and `0 < X_glob.lieDeriv g ↔ ¬ IsCriticalPt 5 g`.

2. **Part 2 — Factored Wall-Trapping, Annulus Energy Jump, & Morse-Ball Dichotomy Lemmas**:
   - `wall_avoid_upper_of_neg_deriv`: general barrier theorem avoiding an upper wall whenever the
     derivative is strictly negative on the wall.
   - `morse_annulus_jump_fwd` & `morse_annulus_jump_bwd`: explicit `(R_p / 4)^2` Lyapunov jump for
     every crossing between `ball 0 (R_p / 4)` and `closedBall 0 (R_p / 2)` inside a Morse ball.
   - `morse_bounded_forward_pos_eq_zero` & `morse_bounded_backward_neg_eq_zero`: linear ODE
     instability forcing every bounded forward/backward trajectory inside a Morse ball to lie on the
     local stable/unstable linear subspace.

3. **Part 3 — Unconditional Global Continuous Wall-Trapped Gradient Projection (`exists_wallTrapped_gradient_projection_middleLevel_5d`)**:
   - Defines the open reaching set `U_reach` and its closed complement `Z := U_reachᶜ ⊆ CappedInterior U`.
   - Proves `Z` is closed, disjoint from `S.intermediateLevel 2`, and covered by countably many
     `MDifferentiableOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc 5))` images (definitionally equal to
     `IsSmooth2DTrace5D Z`!).
   - Constructs the globally continuous projection `π : {w : CappedInterior U // w ∉ Z} → S.intermediateLevel 2`
     fixing `S.intermediateLevel 2` pointwise with uniform control displacement `≤ 5`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function MeasureTheory
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

section WallFreeSlabAdaptation5D

variable {P : Type} [MetricSpace P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- Open wall-free slab `n : ℕ` strictly inside `S.openSlab n` and strictly outside EVERY wall band
`|S.r_sm w - S.slabCut k| ≤ S.δ_wall k`! -/
def wallFreeSlab
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) : ℕ → Set (CappedInterior U)
  | 0 => {w | S.r_sm w.1 < S.slabCut 0 - S.δ_wall 0}
  | m + 1 => {w | S.slabCut m + S.δ_wall m < S.r_sm w.1 ∧
      S.r_sm w.1 < S.slabCut (m + 1) - S.δ_wall (m + 1)}

lemma isOpen_wallFreeSlab
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (n : ℕ) :
    IsOpen (wallFreeSlab S n) := by
  cases n with
  | zero => exact isOpen_lt S.r_sm_smooth_int.continuous continuous_const
  | succ m =>
    exact (isOpen_lt continuous_const S.r_sm_smooth_int.continuous).inter
      (isOpen_lt S.r_sm_smooth_int.continuous continuous_const)

lemma wallFreeSlab_le_slabCut
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) {n : ℕ} {w : CappedInterior U}
    (hw : w ∈ wallFreeSlab S n) : S.r_sm w.1 < S.slabCut n := by
  cases n with
  | zero =>
    have hδ := (S.δ_wall_bounds 0).1
    have h1 : S.r_sm w.1 < S.slabCut 0 - S.δ_wall 0 := hw
    linarith
  | succ m =>
    have hδ := (S.δ_wall_bounds (m + 1)).1
    have h1 : S.r_sm w.1 < S.slabCut (m + 1) - S.δ_wall (m + 1) := hw.2
    linarith

lemma pairwise_disjoint_wallFreeSlab
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) :
    Pairwise (Disjoint on wallFreeSlab S) := by
  intro n₁ n₂ hne
  wlog hlt : n₁ < n₂ generalizing n₁ n₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  change Disjoint (wallFreeSlab S n₁) (wallFreeSlab S n₂)
  rw [Set.disjoint_left]
  intro w hw1 hw2
  have h1 : S.r_sm w.1 < S.slabCut n₁ := wallFreeSlab_le_slabCut S hw1
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n₂ ≠ 0) with ⟨m, rfl⟩
  have hle : n₁ ≤ m := by omega
  have h2 : S.slabCut m + S.δ_wall m < S.r_sm w.1 := hw2.1
  have h3 : S.slabCut n₁ ≤ S.slabCut m := S.slabCut_strictMono.monotone hle
  have hδ : 0 < S.δ_wall m := (S.δ_wall_bounds m).1
  linarith

lemma wallFreeSlab_no_wall
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) {n : ℕ} {w : CappedInterior U}
    (hw : w ∈ wallFreeSlab S n) (k : ℕ) :
    S.δ_wall k < |S.r_sm w.1 - S.slabCut k| := by
  have hstep_le : ∀ {i j : ℕ}, i < j → S.slabCut i + 1 / 4 ≤ S.slabCut j := by
    intro i j hij
    have h1 := S.slabCut_step i
    have h2 : S.slabCut (i + 1) ≤ S.slabCut j := S.slabCut_strictMono.monotone hij
    linarith
  have hδk : S.δ_wall k ≤ 1 / 16 := (S.δ_wall_bounds k).2
  cases n with
  | zero =>
    have hw0 : S.r_sm w.1 < S.slabCut 0 - S.δ_wall 0 := hw
    rcases k with _ | m
    · rw [abs_of_neg (by linarith [(S.δ_wall_bounds 0).1])]; linarith
    · have hsc := hstep_le (Nat.zero_lt_succ m)
      have hδ0 := (S.δ_wall_bounds 0).1
      rw [abs_of_neg (by linarith)]; linarith
  | succ m =>
    have hw1 : S.slabCut m + S.δ_wall m < S.r_sm w.1 := hw.1
    have hw2 : S.r_sm w.1 < S.slabCut (m + 1) - S.δ_wall (m + 1) := hw.2
    by_cases hkm : k < m
    · have hsc := hstep_le hkm
      have hδm := (S.δ_wall_bounds m).1
      rw [abs_of_pos (by linarith)]; linarith
    · by_cases hkeq : k = m
      · subst hkeq; rw [abs_of_pos (by linarith [(S.δ_wall_bounds k).1])]; linarith
      · by_cases hk1 : k = m + 1
        · subst hk1; rw [abs_of_neg (by linarith [(S.δ_wall_bounds (m + 1)).1])]; linarith
        · have hgt : m + 1 < k := by omega
          have hsc := hstep_le hgt
          have hδm1 := (S.δ_wall_bounds (m + 1)).1
          rw [abs_of_neg (by linarith)]; linarith

lemma exists_wallFreeSlab_of_crit
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) {p : CappedInterior U}
    (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p) :
    ∃ n : ℕ, p ∈ wallFreeSlab S n := by
  classical
  have hex : ∃ m : ℕ, S.r_sm p.1 < S.slabCut m := by
    let m : ℕ := Nat.ceil (max 0 (S.r_sm p.1))
    refine ⟨m, ?_⟩
    have h1 : S.r_sm p.1 ≤ (m : ℝ) := (le_max_right 0 (S.r_sm p.1)).trans (Nat.le_ceil _)
    have h2 : (m : ℝ) + 3 / 4 < S.slabCut m := (S.slabCut_Ioo m).1
    linarith
  let n : ℕ := Nat.find hex
  have hn_lt : S.r_sm p.1 < S.slabCut n := Nat.find_spec hex
  have hnw := S.crit_no_wall p hp n
  have hlt_sub : S.r_sm p.1 < S.slabCut n - S.δ_wall n := by
    rw [abs_of_neg (by linarith)] at hnw; linarith
  cases hn_eq : n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [hn_eq] at hlt_sub
    exact hlt_sub
  | succ m =>
    refine ⟨m + 1, ?_, ?_⟩
    · have hnot : ¬ S.r_sm p.1 < S.slabCut m := Nat.find_min hex (by omega)
      have hge : S.slabCut m ≤ S.r_sm p.1 := not_lt.mp hnot
      have hmw := S.crit_no_wall p hp m
      rw [abs_of_nonneg (by linarith)] at hmw
      linarith
    · rw [hn_eq] at hlt_sub; exact hlt_sub

/-- Smoothness of `morseGradVec k 5 : Euc 5 → Euc 5` (linear map!). -/
private lemma contDiff_morseGradVec_5d_proj (k : ℕ) : ContDiff ℝ ∞ (morseGradVec k 5) := by
  let L : Euc5 →ₗ[ℝ] Euc5 :=
    { toFun := morseGradVec k 5
      map_add' := fun x y => by
        ext i; unfold morseGradVec
        simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c x => by
        ext i; unfold morseGradVec
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  exact L.toContinuousLinearMap.contDiff

/-- `chartVec φ (pushforwardChart φ ... v χ ...) y = χ (φ.symm y) • v y` inside `φ.target`! -/
private lemma chartVec_pushforwardChart_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    (φ : OpenPartialHomeomorph M Euc5)
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ φ.source)
    (hφs_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ.symm φ.target)
    (v : Euc5 → Euc5) (hv_sm : ContDiff ℝ ∞ v)
    (χ : M → ℝ) (hχ_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ χ)
    (K_supp : Set M) (hK_closed : IsClosed K_supp) (hK_sub : K_supp ⊆ φ.source)
    (hχ_van : ∀ x ∉ K_supp, χ x = 0)
    {y : Euc5} (hy : y ∈ φ.target) :
    chartVec φ (SmoothVectorField.pushforwardChart φ hφ_sm hφs_sm v hv_sm χ hχ_sm K_supp
      hK_closed hK_sub hχ_van).toFun y = χ (φ.symm y) • v y := by
  classical
  have hsrc : φ.symm y ∈ φ.source := φ.map_target hy
  have hright : φ (φ.symm y) = y := φ.right_inv hy
  have hcast : ∀ {w₁ w₂ : M} (h : w₁ = w₂) (u : TangentSpace (𝓘(ℝ, Euc5)) w₁),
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

/-- Pairwise disjoint open neighborhoods of finitely many distinct points in a metric space. -/
private lemma exists_pairwise_disjoint_open_nhds_fin_metric {α : Type*} [MetricSpace α]
    {N : ℕ} {q : Fin N → α} (hq : Function.Injective q) :
    ∃ V : Fin N → Set α, (∀ i, IsOpen (V i)) ∧ (∀ i, q i ∈ V i) ∧ Pairwise (Disjoint on V) := by
  by_cases hN : N ≤ 1
  · refine ⟨fun _ => Set.univ, fun _ => isOpen_univ, fun _ => Set.mem_univ _, fun i j hij => ?_⟩
    exact absurd (Fin.ext (by omega)) hij
  · let pairs : Finset (Fin N × Fin N) := Finset.univ.filter fun p => p.1 ≠ p.2
    have hp_ne : pairs.Nonempty := by
      refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
      simp [pairs]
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

/-- **MAIN PART-1 THEOREM — UNCONDITIONAL GLOBAL WALL-TRAPPED MORSE-ADAPTED GRADIENT VECTOR FIELD**:
On EVERY `S : WallTrappedSelfIndexedStructure hU D eU δ`, constructs ONE globally smooth vector
field `X_glob : SmoothVectorField 5 (CappedInterior U)` preserving all wall signs and strict
Lyapunov positivity outside `Crit(S.F_self ∘ Subtype.val)`, together with a pairwise disjoint
family of wall-free Morse balls `(φ_p, R_p)` around **EVERY** critical point `p` in `CappedInterior U`
where `chartVec φ_p X_glob.toFun y = morseGradVec (S.critIdx p).1 5 y` on `closedBall 0 (R_p / 2)`! -/
theorem exists_global_adapted_morse_vf_5d
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) :
    let g : CappedInterior U → ℝ := S.F_self ∘ Subtype.val
    ∃ (X_glob : SmoothVectorField 5 (CappedInterior U))
      (φ_p : {p : CappedInterior U // IsCriticalPt 5 g p} →
        OpenPartialHomeomorph (CappedInterior U) Euc5)
      (R_p : {p : CappedInterior U // IsCriticalPt 5 g p} → ℝ),
      (∀ w, 0 ≤ X_glob.lieDeriv g w) ∧
      (∀ w, 0 < X_glob.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w) ∧
      HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true X_glob ∧
      (∀ p, p.1 ∈ (φ_p p).source) ∧
      (∀ p, φ_p p p.1 = 0) ∧
      (∀ p, ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (φ_p p) (φ_p p).source) ∧
      (∀ p, ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (φ_p p).symm (φ_p p).target) ∧
      (∀ p, ∀ y ∈ (φ_p p).target, g ((φ_p p).symm y) = g p.1 + morseQuad (S.critIdx p.1).1 5 y) ∧
      (∀ p, 0 < R_p p) ∧
      (∀ p, Metric.closedBall (0 : Euc5) (R_p p) ⊆ (φ_p p).target) ∧
      Pairwise (fun p₁ p₂ => Disjoint ((φ_p p₁).symm '' Metric.closedBall (0 : Euc5) (R_p p₁))
        ((φ_p p₂).symm '' Metric.closedBall (0 : Euc5) (R_p p₂))) ∧
      (∀ p, ∀ y ∈ Metric.closedBall (0 : Euc5) (R_p p / 2),
        chartVec (φ_p p) X_glob.toFun y = morseGradVec (S.critIdx p.1).1 5 y) := by
  classical
  intro g
  have hg : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g := S.F_self_smooth_int
  let critInSlab : ℕ → Set (CappedInterior U) := fun n =>
    {p | IsCriticalPt 5 g p ∧ p ∈ wallFreeSlab S n}
  have hcritSlab_fin : ∀ n : ℕ, (critInSlab n).Finite := fun n =>
    (S.crit_in_sublevel_finite n).subset fun p hp => ⟨hp.1, (wallFreeSlab_le_slabCut S hp.2).le⟩
  have hslab_build : ∀ n : ℕ,
      ∃ (X_n : SmoothVectorField 5 (CappedInterior U))
        (K_n : Set (CappedInterior U))
        (φ_n : critInSlab n → OpenPartialHomeomorph (CappedInterior U) Euc5)
        (R_n : critInSlab n → ℝ),
        IsCompact K_n ∧ K_n ⊆ wallFreeSlab S n ∧
        (∀ w ∉ K_n, X_n.toFun w = S.X_self.toFun w) ∧
        (∀ w, 0 ≤ X_n.lieDeriv g w) ∧
        (∀ w, 0 < X_n.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w) ∧
        (∀ p : critInSlab n, p.1 ∈ (φ_n p).source ∧ φ_n p p.1 = 0 ∧
          ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (φ_n p) (φ_n p).source ∧
          ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (φ_n p).symm (φ_n p).target ∧
          (∀ y ∈ (φ_n p).target, g ((φ_n p).symm y) = g p.1 + morseQuad (S.critIdx p.1).1 5 y) ∧
          0 < R_n p ∧ Metric.closedBall (0 : Euc5) (R_n p) ⊆ (φ_n p).target ∧
          (φ_n p).symm '' Metric.closedBall (0 : Euc5) (R_n p) ⊆ wallFreeSlab S n ∧
          ∀ y ∈ Metric.closedBall (0 : Euc5) (R_n p / 2),
            chartVec (φ_n p) X_n.toFun y = morseGradVec (S.critIdx p.1).1 5 y) ∧
        Pairwise (fun p₁ p₂ : critInSlab n =>
          Disjoint ((φ_n p₁).symm '' Metric.closedBall (0 : Euc5) (R_n p₁))
            ((φ_n p₂).symm '' Metric.closedBall (0 : Euc5) (R_n p₂))) := by
    intro n
    let Ffin : Finset (CappedInterior U) := (hcritSlab_fin n).toFinset
    let N : ℕ := Ffin.card
    let eFin : Fin N ≃ critInSlab n :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe Ffin)).symm.trans
        (Equiv.subtypeEquivRight fun x => Set.Finite.mem_toFinset (hcritSlab_fin n))
    let q : Fin N → CappedInterior U := fun i => (eFin i).1
    have hq_inj : Function.Injective q := fun i j h => eFin.injective (Subtype.ext h)
    have hchart_ex : ∀ i : Fin N,
        ∃ φ : OpenPartialHomeomorph (CappedInterior U) Euc5,
          q i ∈ φ.source ∧ φ (q i) = 0 ∧
          ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ φ.source ∧
          ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ.symm φ.target ∧
          ∀ y ∈ φ.target, g (φ.symm y) = g (q i) + morseQuad (S.critIdx (q i)).1 5 y := by
      intro i
      have hcrit : IsCriticalPt 5 g (q i) := (eFin i).2.1
      obtain ⟨idx, hidx5, φ, hsrc, hφ0, hφ_sm, hφs_sm, hquad⟩ :=
        exists_smooth_morse_chart hg S.F_self_isMorse (q i) hcrit
      have hidx_eq : idx = (S.critIdx (q i)).1 :=
        S.critIdx_unique (q i) hcrit idx hidx5 φ hsrc hφ0
          (hφ_sm.of_le (by simp)) (hφs_sm.of_le (by simp)) hquad
      subst hidx_eq
      exact ⟨φ, hsrc, hφ0, hφ_sm, hφs_sm, hquad⟩
    choose φ hφ_src hφ_zero hφ_sm hφs_sm hquad using hchart_ex
    obtain ⟨V_sep, hVsep_open, hq_Vsep, hVsep_disj⟩ :=
      exists_pairwise_disjoint_open_nhds_fin_metric hq_inj
    have hR_ex : ∀ i : Fin N, ∃ R : ℝ, 0 < R ∧
        Metric.closedBall (0 : Euc5) R ⊆ (φ i).target ∧
        (φ i).symm '' Metric.closedBall (0 : Euc5) R ⊆ wallFreeSlab S n ∩ V_sep i := by
      intro i
      let Vi : Set (CappedInterior U) := wallFreeSlab S n ∩ V_sep i
      have hVi_open : IsOpen Vi := (isOpen_wallFreeSlab S n).inter (hVsep_open i)
      have hopen_tgt : IsOpen ((φ i).target ∩ (φ i).symm ⁻¹' Vi) :=
        (φ i).continuousOn_symm.isOpen_inter_preimage (φ i).open_target hVi_open
      have h0_mem : (0 : Euc5) ∈ (φ i).target ∩ (φ i).symm ⁻¹' Vi :=
        ⟨by rw [← hφ_zero i]; exact (φ i).map_source (hφ_src i), by
          rw [Set.mem_preimage, ← hφ_zero i, (φ i).left_inv (hφ_src i)]
          exact ⟨(eFin i).2.2, hq_Vsep i⟩⟩
      obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hopen_tgt 0 h0_mem
      refine ⟨r₀ / 2, half_pos hr₀_pos,
        (Metric.closedBall_subset_ball (half_lt_self hr₀_pos)).trans (hr₀_sub.trans Set.inter_subset_left), ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact (hr₀_sub (Metric.closedBall_subset_ball (half_lt_self hr₀_pos) hy)).2
    choose R hR_pos hcbR hBR_Vi using hR_ex
    let χ_data := fun i : Fin N =>
      chartBump (φ i) (hφ_sm i) (0 : Euc5) (r₁ := R i / 2) (r₂ := 3 * R i / 4)
        (half_pos (hR_pos i)) (by linarith [hR_pos i])
        ((Metric.closedBall_subset_closedBall (by linarith [hR_pos i])).trans (hcbR i))
    let χm_data := fun i : Fin N =>
      chartBump (φ i) (hφ_sm i) (0 : Euc5) (r₁ := 4 * R i / 5) (r₂ := 9 * R i / 10)
        (by linarith [hR_pos i]) (by linarith [hR_pos i])
        ((Metric.closedBall_subset_closedBall (by linarith [hR_pos i])).trans (hcbR i))
    let χ : Fin N → CappedInterior U → ℝ := fun i => (χ_data i).1
    let χm : Fin N → CappedInterior U → ℝ := fun i => (χm_data i).1
    let K_i : Fin N → Set (CappedInterior U) := fun i =>
      (φ i).symm '' Metric.closedBall (0 : Euc5) (3 * R i / 4)
    let Km_i : Fin N → Set (CappedInterior U) := fun i =>
      (φ i).symm '' Metric.closedBall (0 : Euc5) (9 * R i / 10)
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
    let X_morse : Fin N → SmoothVectorField 5 (CappedInterior U) := fun i =>
      SmoothVectorField.pushforwardChart (φ i) (hφ_sm i) (hφs_sm i)
        (morseGradVec (S.critIdx (q i)).1 5) (contDiff_morseGradVec_5d_proj (S.critIdx (q i)).1)
        (χm i) (χm_data i).2.1 (Km_i i) (χm_data i).2.2.2.2.2.1.isClosed (χm_data i).2.2.2.2.2.2
        (χm_data i).2.2.2.2.1
    let χ_tot : CappedInterior U → ℝ := fun w => ∑ i : Fin N, χ i w
    have hχtot_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ χ_tot :=
      ContMDiff.sum fun i _ => (χ_data i).2.1
    let X_a : SmoothVectorField 5 (CappedInterior U) :=
      (S.X_self.smul (fun w => 1 - χ_tot w) (contMDiff_const.sub hχtot_sm)).add
        (SmoothVectorField.finSum Finset.univ fun i => (X_morse i).smul (χ i) (χ_data i).2.1)
    have hXm_lie : ∀ (i : Fin N) (w : CappedInterior U), w ∈ K_i i →
        (X_morse i).lieDeriv g w = 2 * ‖φ i w‖ ^ 2 := by
      intro i w hw
      have hw_src : w ∈ (φ i).source := (χ_data i).2.2.2.2.2.2 hw
      have hw_χm : χm i w = 1 :=
        (χm_data i).2.2.2.1 w
          (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith [hR_pos i])) hw)
      rw [SmoothVectorField.lieDeriv_pushforwardChart _ _ _ _ _ _ _ _ _ _ _ hg hw_src, hw_χm, one_mul]
      have hev : (g ∘ (φ i).symm) =ᶠ[𝓝 (φ i w)] fun y => g (q i) + morseQuad (S.critIdx (q i)).1 5 y := by
        filter_upwards [(φ i).open_target.mem_nhds ((φ i).map_source hw_src)] with y hy
        exact hquad i y hy
      rw [hev.fderiv_eq]
      have hq_diff : DifferentiableAt ℝ (morseQuad (S.critIdx (q i)).1 5) (φ i w) := by
        have hEq : morseQuad (S.critIdx (q i)).1 5 =
            fun y => posNormSq (S.critIdx (q i)).1 5 y - negNormSq (S.critIdx (q i)).1 5 y :=
          funext (morseQuad_eq_pos_sub_neg (S.critIdx (q i)).1 5)
        rw [hEq]
        exact ((hasFDerivAt_posNormSq (S.critIdx (q i)).1 5 (φ i w)).sub
          (hasFDerivAt_negNormSq (S.critIdx (q i)).1 5 (φ i w))).differentiableAt
      rw [(hq_diff.hasFDerivAt.const_add (g (q i))).fderiv, fderiv_morseQuad_morseGradVec]
    have hXa_out : ∀ w : CappedInterior U, (∀ i, w ∉ K_i i) → X_a.toFun w = S.X_self.toFun w := by
      intro w hw
      have hχ0 : ∀ i, χ i w = 0 := fun i => (χ_data i).2.2.2.2.1 w (hw i)
      have htot0 : χ_tot w = 0 := Finset.sum_eq_zero fun i _ => hχ0 i
      change (1 - χ_tot w) • S.X_self.toFun w + ∑ i : Fin N, χ i w • (X_morse i).toFun w = S.X_self.toFun w
      rw [htot0, sub_zero, one_smul]
      have hsum0 : (∑ i : Fin N, χ i w • (X_morse i).toFun w) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hχ0 i, zero_smul]
      rw [hsum0, add_zero]
    have hXa_in : ∀ (i : Fin N) (w : CappedInterior U), w ∈ K_i i →
        X_a.toFun w = (1 - χ i w) • S.X_self.toFun w + χ i w • (X_morse i).toFun w := by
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
      change (1 - χ_tot w) • S.X_self.toFun w + ∑ j : Fin N, χ j w • (X_morse j).toFun w = _
      rw [htot, hsum]
    have hXa_lie_in : ∀ (i : Fin N) (w : CappedInterior U), w ∈ K_i i →
        X_a.lieDeriv g w = (1 - χ i w) * S.X_self.lieDeriv g w + χ i w * (2 * ‖φ i w‖ ^ 2) := by
      intro i w hw
      change mfderivReal 5 g w (X_a.toFun w) = _
      rw [hXa_in i w hw, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      change (1 - χ i w) * S.X_self.lieDeriv g w + χ i w * (X_morse i).lieDeriv g w = _
      rw [hXm_lie i w hw]
    have hcrit_chart : ∀ (i : Fin N) (w : CappedInterior U), w ∈ (φ i).source →
        (IsCriticalPt 5 g w ↔ φ i w = 0) := by
      intro i w hw_src
      have hmax : φ i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U) :=
        mem_maximalAtlas_of_contMDiffOn (φ i) (hφ_sm i) (hφs_sm i)
      rw [isCriticalPt_iff_chart hmax hw_src ((hg w).of_le (by norm_num))]
      have hev : g ∘ (φ i).symm =ᶠ[𝓝 (φ i w)]
          fun z => g (q i) + (posNormSq (S.critIdx (q i)).1 5 z - negNormSq (S.critIdx (q i)).1 5 z) := by
        filter_upwards [(φ i).open_target.mem_nhds ((φ i).map_source hw_src)] with z hz
        rw [← morseQuad_eq_pos_sub_neg]; exact hquad i z hz
      rw [hev.fderiv_eq]
      have hd := ((hasFDerivAt_posNormSq (S.critIdx (q i)).1 5 (φ i w)).sub
        (hasFDerivAt_negNormSq (S.critIdx (q i)).1 5 (φ i w))).const_add (g (q i))
      change fderiv ℝ (fun x => g (q i) +
        (posNormSq (S.critIdx (q i)).1 5 - negNormSq (S.critIdx (q i)).1 5) x) (φ i w) = 0 ↔
        φ i w = 0
      rw [hd.fderiv]
      constructor
      · intro h0
        have heval := congrArg (fun L : Euc5 →L[ℝ] ℝ => L (morseGradVec (S.critIdx (q i)).1 5 (φ i w))) h0
        have hfd_mq : fderiv ℝ (fun z => g (q i) + morseQuad (S.critIdx (q i)).1 5 z) (φ i w)
            (morseGradVec (S.critIdx (q i)).1 5 (φ i w)) = 2 * ‖φ i w‖ ^ 2 := by
          have hq_d : DifferentiableAt ℝ (morseQuad (S.critIdx (q i)).1 5) (φ i w) := by
            have hEq : morseQuad (S.critIdx (q i)).1 5 =
                fun y => posNormSq (S.critIdx (q i)).1 5 y - negNormSq (S.critIdx (q i)).1 5 y :=
              funext (morseQuad_eq_pos_sub_neg (S.critIdx (q i)).1 5)
            rw [hEq]
            exact ((hasFDerivAt_posNormSq (S.critIdx (q i)).1 5 (φ i w)).sub
              (hasFDerivAt_negNormSq (S.critIdx (q i)).1 5 (φ i w))).differentiableAt
          rw [(hq_d.hasFDerivAt.const_add (g (q i))).fderiv, fderiv_morseQuad_morseGradVec]
        have heq_f : (fun x => g (q i) +
            (posNormSq (S.critIdx (q i)).1 5 - negNormSq (S.critIdx (q i)).1 5) x) =
            (fun z => g (q i) + morseQuad (S.critIdx (q i)).1 5 z) := funext fun z => by
          change g (q i) + (posNormSq _ 5 z - negNormSq _ 5 z) = _; rw [morseQuad_eq_pos_sub_neg]
        rw [← hd.fderiv, heq_f, hfd_mq] at heval
        simp only [_root_.zero_apply] at heval
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (φ i w)])
      · intro h0; rw [h0]; ext v; simp
    let K_n : Set (CappedInterior U) := ⋃ i : Fin N, K_i i
    refine ⟨X_a, K_n, fun p => φ (eFin.symm p), fun p => R (eFin.symm p),
      isCompact_iUnion fun i => (χ_data i).2.2.2.2.2.1,
      Set.iUnion_subset fun i => ((hK_sub_Km i).trans (hKm_sub_BR i)).trans
        ((hBR_Vi i).trans Set.inter_subset_left),
      fun w hw => hXa_out w fun i hi => hw (Set.mem_iUnion.mpr ⟨i, hi⟩), ?_, ?_, ?_, ?_⟩
    · intro w
      by_cases hex : ∃ i : Fin N, w ∈ K_i i
      · rcases hex with ⟨i, hwi⟩
        rw [hXa_lie_in i w hwi]
        have hχ0 : 0 ≤ χ i w := ((χ_data i).2.2.1 w).1
        have hχ1 : χ i w ≤ 1 := ((χ_data i).2.2.1 w).2
        nlinarith [S.X_self_nn w, sq_nonneg ‖φ i w‖]
      · push Not at hex
        change 0 ≤ mfderivReal 5 g w (X_a.toFun w)
        rw [hXa_out w hex]
        exact S.X_self_nn w
    · intro w
      by_cases hex : ∃ i : Fin N, w ∈ K_i i
      · rcases hex with ⟨i, hwi⟩
        rw [hXa_lie_in i w hwi]
        have hχ0 : 0 ≤ χ i w := ((χ_data i).2.2.1 w).1
        have hχ1 : χ i w ≤ 1 := ((χ_data i).2.2.1 w).2
        have hsrc : w ∈ (φ i).source := (χ_data i).2.2.2.2.2.2 hwi
        rw [hcrit_chart i w hsrc]
        constructor
        · intro hpos h0
          have hcrit : IsCriticalPt 5 g w := (hcrit_chart i w hsrc).mpr h0
          have hX0 : S.X_self.lieDeriv g w = 0 := by
            have hle : ¬ 0 < S.X_self.lieDeriv g w := fun h => ((S.X_self_pos w).mp h) hcrit
            linarith [S.X_self_nn w]
          rw [hX0, h0, norm_zero] at hpos; norm_num at hpos
        · intro hne
          have hXpos : 0 < S.X_self.lieDeriv g w :=
            (S.X_self_pos w).mpr fun hc => hne ((hcrit_chart i w hsrc).mp hc)
          have hnorm_pos : 0 < 2 * ‖φ i w‖ ^ 2 := by
            have : 0 < ‖φ i w‖ := norm_pos_iff.mpr hne
            positivity
          by_cases hχz : χ i w = 0
          · rw [hχz]; linarith
          · have hχp : 0 < χ i w := lt_of_le_of_ne hχ0 (Ne.symm hχz)
            nlinarith
      · push Not at hex
        have hEq : X_a.lieDeriv g w = S.X_self.lieDeriv g w := by
          change mfderivReal 5 g w (X_a.toFun w) = mfderivReal 5 g w (S.X_self.toFun w)
          rw [hXa_out w hex]
        rw [hEq]; exact S.X_self_pos w
    · intro p
      set i : Fin N := eFin.symm p
      have hqi : q i = p.1 := by simp [q, i]
      refine ⟨hqi ▸ hφ_src i, hqi ▸ hφ_zero i, hφ_sm i, hφs_sm i,
        fun y hy => by rw [← hqi]; exact hquad i y hy,
        hR_pos i, hcbR i, (hBR_Vi i).trans Set.inter_subset_left, ?_⟩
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
      rw [hch_eq, chartVec_pushforwardChart_5d _ _ _ _ _ _ _ _ _ _ _ hy_tgt, hχm1, one_smul, hqi]
    · intro p₁ p₂ hne
      exact hBR_disj fun h => hne (eFin.symm.injective h)
  choose X_n K_n φ_n R_n hKn_cpt hKn_sub hXn_out hXn_nn hXn_pos hφn_prop hBn_disj using hslab_build
  let raw_glob : ∀ w : CappedInterior U, TangentSpace (𝓘(ℝ, Euc5)) w := fun w =>
    if h : ∃ n : ℕ, w ∈ wallFreeSlab S n then (X_n h.choose).toFun w else S.X_self.toFun w
  have hraw_on_slab : ∀ (n : ℕ) (w : CappedInterior U), w ∈ wallFreeSlab S n →
      raw_glob w = (X_n n).toFun w := by
    intro n w hw
    have hex : ∃ m : ℕ, w ∈ wallFreeSlab S m := ⟨n, hw⟩
    simp only [raw_glob, hex, ↓reduceDIte]
    have heq : hex.choose = n := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwise_disjoint_wallFreeSlab S hne) hex.choose_spec hw
    rw [heq]
  have hraw_out_all : ∀ w : CappedInterior U, (∀ n : ℕ, w ∉ K_n n) →
      raw_glob w = S.X_self.toFun w := by
    intro w hw
    by_cases hex : ∃ n : ℕ, w ∈ wallFreeSlab S n
    · rw [hraw_on_slab hex.choose w hex.choose_spec, hXn_out hex.choose w (hw hex.choose)]
    · simp only [raw_glob, hex, ↓reduceDIte]
  have hraw_smooth : ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U),
      ContDiffOn ℝ ∞ (chartVec e raw_glob) e.target := by
    intro e he y hy
    let w : CappedInterior U := e.symm y
    by_cases hex : ∃ n : ℕ, w ∈ wallFreeSlab S n
    · obtain ⟨n, hwn⟩ := hex
      let V : Set Euc5 := e.target ∩ e.symm ⁻¹' wallFreeSlab S n
      have hV_open : IsOpen V := e.continuousOn_symm.isOpen_inter_preimage e.open_target (isOpen_wallFreeSlab S n)
      have hev : chartVec e raw_glob =ᶠ[𝓝 y] chartVec e (X_n n).toFun := by
        filter_upwards [hV_open.mem_nhds ⟨hy, hwn⟩] with z hz
        unfold chartVec; rw [hraw_on_slab n (e.symm z) hz.2]
      exact (((X_n n).smooth_chartVec e he).contDiffAt (e.open_target.mem_nhds hy) |>.congr_of_eventuallyEq
        hev).contDiffWithinAt
    · let M : ℕ := Nat.ceil (max 0 (S.r_sm w.1)) + 1
      have hwM : S.r_sm w.1 < S.slabCut M := by
        have h1 : S.r_sm w.1 ≤ (Nat.ceil (max 0 (S.r_sm w.1)) : ℝ) :=
          (le_max_right 0 (S.r_sm w.1)).trans (Nat.le_ceil _)
        have h2 : (M : ℝ) + 3 / 4 < S.slabCut M := (S.slabCut_Ioo M).1
        dsimp only [M] at h2 ⊢; push_cast at h2; linarith
      let K_fin : Set (CappedInterior U) := ⋃ n ∈ Finset.range (M + 1), K_n n
      have hKfin_closed : IsClosed K_fin :=
        (Finset.range (M + 1)).isCompact_biUnion (fun n _ => hKn_cpt n) |>.isClosed
      let O_w : Set (CappedInterior U) := {z | S.r_sm z.1 < S.slabCut M} \ K_fin
      have hOw_open : IsOpen O_w :=
        (isOpen_lt S.r_sm_smooth_int.continuous continuous_const).sdiff hKfin_closed
      have hw_Ow : w ∈ O_w := by
        refine ⟨hwM, fun hwK => ?_⟩
        obtain ⟨n, _, hwn⟩ := Set.mem_iUnion₂.mp hwK
        exact hex ⟨n, hKn_sub n hwn⟩
      have hOw_out : ∀ z ∈ O_w, ∀ n : ℕ, z ∉ K_n n := by
        intro z hz n hzn
        by_cases hle : n ≤ M
        · exact hz.2 (Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (by omega), hzn⟩)
        · rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
          have hz1 : S.r_sm z.1 < S.slabCut M := hz.1
          have hzm : S.slabCut m + S.δ_wall m < S.r_sm z.1 := (hKn_sub (m + 1) hzn).1
          have hsc : S.slabCut M ≤ S.slabCut m := S.slabCut_strictMono.monotone (by omega)
          linarith [hz1, (S.δ_wall_bounds m).1]
      let V : Set Euc5 := e.target ∩ e.symm ⁻¹' O_w
      have hV_open : IsOpen V := e.continuousOn_symm.isOpen_inter_preimage e.open_target hOw_open
      have hev : chartVec e raw_glob =ᶠ[𝓝 y] chartVec e S.X_self.toFun := by
        filter_upwards [hV_open.mem_nhds ⟨hy, hw_Ow⟩] with z hz
        unfold chartVec; rw [hraw_out_all (e.symm z) (hOw_out (e.symm z) hz.2)]
      exact ((S.X_self.smooth_chartVec e he).contDiffAt (e.open_target.mem_nhds hy) |>.congr_of_eventuallyEq
        hev).contDiffWithinAt
  let X_glob : SmoothVectorField 5 (CappedInterior U) := ⟨raw_glob, hraw_smooth⟩
  let slabOf : {p : CappedInterior U // IsCriticalPt 5 g p} → ℕ :=
    fun p => (exists_wallFreeSlab_of_crit S p.2).choose
  have hslabOf_mem : ∀ p : {p : CappedInterior U // IsCriticalPt 5 g p},
      p.1 ∈ critInSlab (slabOf p) := fun p => ⟨p.2, (exists_wallFreeSlab_of_crit S p.2).choose_spec⟩
  let φ_p : {p : CappedInterior U // IsCriticalPt 5 g p} →
      OpenPartialHomeomorph (CappedInterior U) Euc5 :=
    fun p => φ_n (slabOf p) ⟨p.1, hslabOf_mem p⟩
  let R_p : {p : CappedInterior U // IsCriticalPt 5 g p} → ℝ :=
    fun p => R_n (slabOf p) ⟨p.1, hslabOf_mem p⟩
  refine ⟨X_glob, φ_p, R_p, ?_, ?_, ?_,
    fun p => (hφn_prop (slabOf p) ⟨p.1, hslabOf_mem p⟩).1,
    fun p => (hφn_prop (slabOf p) ⟨p.1, hslabOf_mem p⟩).2.1,
    fun p => (hφn_prop (slabOf p) ⟨p.1, hslabOf_mem p⟩).2.2.1,
    fun p => (hφn_prop (slabOf p) ⟨p.1, hslabOf_mem p⟩).2.2.2.1,
    fun p => (hφn_prop (slabOf p) ⟨p.1, hslabOf_mem p⟩).2.2.2.2.1,
    fun p => (hφn_prop (slabOf p) ⟨p.1, hslabOf_mem p⟩).2.2.2.2.2.1,
    fun p => (hφn_prop (slabOf p) ⟨p.1, hslabOf_mem p⟩).2.2.2.2.2.2.1, ?_, ?_⟩
  · intro w
    by_cases hex : ∃ n : ℕ, w ∈ wallFreeSlab S n
    · obtain ⟨n, hwn⟩ := hex
      change 0 ≤ mfderivReal 5 g w (raw_glob w)
      rw [hraw_on_slab n w hwn]
      exact hXn_nn n w
    · change 0 ≤ mfderivReal 5 g w (raw_glob w)
      rw [hraw_out_all w fun n hKn => hex ⟨n, hKn_sub n hKn⟩]
      exact S.X_self_nn w
  · intro w
    by_cases hex : ∃ n : ℕ, w ∈ wallFreeSlab S n
    · obtain ⟨n, hwn⟩ := hex
      change 0 < mfderivReal 5 g w (raw_glob w) ↔ _
      rw [hraw_on_slab n w hwn]
      exact hXn_pos n w
    · change 0 < mfderivReal 5 g w (raw_glob w) ↔ _
      rw [hraw_out_all w fun n hKn => hex ⟨n, hKn_sub n hKn⟩]
      exact S.X_self_pos w
  · have hwall_eq : ∀ (k : ℕ) (w : CappedInterior U),
        |S.r_sm w.1 - S.slabCut k| ≤ S.δ_wall k → raw_glob w = S.X_self.toFun w := by
      intro k w hwal
      refine hraw_out_all w fun n hKn => ?_
      linarith [wallFreeSlab_no_wall S (hKn_sub n hKn) k]
    constructor
    · intro m w hwal
      change 0 < mfderivReal 5 (S.r_sm ∘ Subtype.val) w (raw_glob w)
      rw [hwall_eq (2 * m) w hwal]
      exact S.X_self_walls.1 m w hwal
    · intro m w hwal
      change mfderivReal 5 (S.r_sm ∘ Subtype.val) w (raw_glob w) < 0
      rw [hwall_eq (2 * m + 1) w hwal]
      exact S.X_self_walls.2 m w hwal
  · intro p₁ p₂ hne
    by_cases hs : slabOf p₁ = slabOf p₂
    · have hp_ne : (⟨p₁.1, hslabOf_mem p₁⟩ : critInSlab (slabOf p₁)) ≠
          ⟨p₂.1, hs ▸ hslabOf_mem p₂⟩ := fun h =>
        hne (Subtype.ext (congrArg (Subtype.val : critInSlab (slabOf p₁) → CappedInterior U) h))
      have hEq_ball : ∀ (s₁ s₂ : ℕ) (h : s₁ = s₂) (h1 : p₂.1 ∈ critInSlab s₁) (h2 : p₂.1 ∈ critInSlab s₂),
          (φ_n s₁ ⟨p₂.1, h1⟩).symm '' Metric.closedBall 0 (R_n s₁ ⟨p₂.1, h1⟩) =
          (φ_n s₂ ⟨p₂.1, h2⟩).symm '' Metric.closedBall 0 (R_n s₂ ⟨p₂.1, h2⟩) := by
        intro s₁ s₂ h; subst h; intro _ _; rfl
      change Disjoint ((φ_n (slabOf p₁) ⟨p₁.1, hslabOf_mem p₁⟩).symm '' Metric.closedBall 0 (R_n (slabOf p₁) ⟨p₁.1, hslabOf_mem p₁⟩))
        ((φ_n (slabOf p₂) ⟨p₂.1, hslabOf_mem p₂⟩).symm '' Metric.closedBall 0 (R_n (slabOf p₂) ⟨p₂.1, hslabOf_mem p₂⟩))
      rw [← hEq_ball (slabOf p₁) (slabOf p₂) hs (hs ▸ hslabOf_mem p₂) (hslabOf_mem p₂)]
      exact hBn_disj (slabOf p₁) hp_ne
    · exact (pairwise_disjoint_wallFreeSlab S hs).mono
        (hφn_prop (slabOf p₁) ⟨p₁.1, hslabOf_mem p₁⟩).2.2.2.2.2.2.2.1
        (hφn_prop (slabOf p₂) ⟨p₂.1, hslabOf_mem p₂⟩).2.2.2.2.2.2.2.1
  · intro p y hy
    have hprop := hφn_prop (slabOf p) ⟨p.1, hslabOf_mem p⟩
    have hyR : y ∈ Metric.closedBall (0 : Euc5) (R_p p) :=
      Metric.closedBall_subset_closedBall (by linarith [hprop.2.2.2.2.2.1]) hy
    have hmem_slab : (φ_p p).symm y ∈ wallFreeSlab S (slabOf p) :=
      hprop.2.2.2.2.2.2.2.1 ⟨y, hyR, rfl⟩
    change chartVec (φ_p p) raw_glob y = _
    have hch_eq : chartVec (φ_p p) raw_glob y = chartVec (φ_p p) (X_n (slabOf p)).toFun y := by
      unfold chartVec; rw [hraw_on_slab (slabOf p) ((φ_p p).symm y) hmem_slab]
    rw [hch_eq]
    exact hprop.2.2.2.2.2.2.2.2 y hy

end WallFreeSlabAdaptation5D

/-! ## Part 2 — Factored Barrier, Annulus Jump, & Linear-ODE Stability Helpers -/

section FactoredMorseHelpers5D

/-- Isometric linear embedding of the first `k` coordinates `Euc k →L[ℝ] Euc 5` (zeros on `i ≥ k`). -/
private def negEucEmb (k : ℕ) : Euc k →L[ℝ] Euc5 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun i : Fin 5 => if h : i.1 < k then u ⟨i.1, h⟩ else 0
      map_add' := fun u₁ u₂ => by ext i; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c u => by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }

private lemma negEucEmb_norm {k : ℕ} (hk : k ≤ 5) (u : Euc k) : ‖negEucEmb k u‖ = ‖u‖ := by
  have hsq : ‖negEucEmb k u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin 5)))
      (p := fun i : Fin 5 => i.1 < k) (f := fun i => ‖negEucEmb k u i‖ ^ 2)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => ¬ i.1 < k), ‖negEucEmb k u i‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hni := (Finset.mem_filter.mp hi).2
        change ‖(if h : i.1 < k then u ⟨i.1, h⟩ else 0)‖ ^ 2 = 0
        simp [hni]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
      (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun i hi => by
        have hlt := (Finset.mem_filter.mp hi).2
        change ‖(if h : i.1 < k then u ⟨i.1, h⟩ else 0)‖ ^ 2 = ‖u ⟨i.1, hlt⟩‖ ^ 2
        simp [hlt])
  nlinarith [norm_nonneg (negEucEmb k u), norm_nonneg u]

/-- Isometric linear embedding of the last `5 - k` coordinates `Euc (5 - k) →L[ℝ] Euc 5` (zeros on `i < k`). -/
private def posEucEmb (k : ℕ) : Euc (5 - k) →L[ℝ] Euc5 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i : Fin 5 => if h : i.1 < k then 0 else v ⟨i.1 - k, by omega⟩
      map_add' := fun v₁ v₂ => by ext i; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c v => by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }

private lemma posEucEmb_norm {k : ℕ} (hk : k ≤ 5) (v : Euc (5 - k)) : ‖posEucEmb k v‖ = ‖v‖ := by
  have hsq : ‖posEucEmb k v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin 5)))
      (p := fun i : Fin 5 => i.1 < k) (f := fun i => ‖posEucEmb k v i‖ ^ 2)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => i.1 < k), ‖posEucEmb k v i‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hlt := (Finset.mem_filter.mp hi).2
        change ‖(if h : i.1 < k then 0 else v ⟨i.1 - k, by omega⟩)‖ ^ 2 = 0
        simp [hlt]
    rw [hzero, zero_add]
    refine Finset.sum_bij (fun i hi => ⟨i.1 - k, by have := (Finset.mem_filter.mp hi).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => by
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hval : a.1 - k = b.1 - k := congrArg Fin.val h
        exact Fin.ext (by omega))
      (fun j _ => ⟨⟨k + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show ¬ (k + j.1 < k) by omega⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun i hi => by
        have hni := (Finset.mem_filter.mp hi).2
        change ‖(if h : i.1 < k then 0 else v ⟨i.1 - k, by omega⟩)‖ ^ 2 = _
        simp [hni])
  nlinarith [norm_nonneg (posEucEmb k v), norm_nonneg v]

/-- Surjective linear projection `Euc 2 →L[ℝ] Euc d` for any `d ≤ 2`! -/
private def projEucOfLe {d : ℕ} (hd : d ≤ 2) : Euc 2 →L[ℝ] Euc d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i : Fin d => v ⟨i.1, by omega⟩
      map_add' := fun _ _ => by ext i; rfl
      map_smul' := fun _ _ => by ext i; rfl }

private lemma projEucOfLe_surjective {d : ℕ} (hd : d ≤ 2) : Function.Surjective (projEucOfLe hd) := by
  intro u
  refine ⟨WithLp.toLp 2 fun j : Fin 2 => if h : j.1 < d then u ⟨j.1, h⟩ else 0, ?_⟩
  ext i
  change (if h : i.1 < d then u ⟨i.1, h⟩ else 0) = u i
  simp [i.2]

/-- General 1D barrier lemma: if `f : ℝ → ℝ` is continuous on `[0, T]`, starts strictly below `c`,
and satisfies `f'(s) < 0` at every `s ∈ [0, T]` with `f s = c`, then `f τ < c` for ALL `τ ∈ [0, T]`! -/
private lemma barrier_lt_of_neg_deriv {f f' : ℝ → ℝ} {T c : ℝ} (_hT : 0 ≤ T)
    (hf_cont : Continuous f) (h0 : f 0 < c)
    (hderiv : ∀ s ∈ Set.Icc 0 T, f s = c → HasDerivAt f (f' s) s ∧ f' s < 0) :
    ∀ τ ∈ Set.Icc 0 T, f τ < c := by
  intro τ hτ
  by_contra hnot; push Not at hnot
  let Bad : Set ℝ := {s ∈ Set.Icc 0 T | c ≤ f s}
  have hBad_ne : Bad.Nonempty := ⟨τ, hτ, hnot⟩
  have hBad_bdd : BddBelow Bad := ⟨0, fun s hs => hs.1.1⟩
  have hBad_closed : IsClosed Bad := isClosed_Icc.inter (isClosed_le continuous_const hf_cont)
  let s0 : ℝ := sInf Bad
  have hs0_mem : s0 ∈ Bad := hBad_closed.csInf_mem hBad_ne hBad_bdd
  have hs0_pos : 0 < s0 := lt_of_le_of_ne hs0_mem.1.1 fun h0_eq => by
    have : c ≤ f 0 := h0_eq ▸ hs0_mem.2; linarith
  have hs0_eq : f s0 = c := by
    refine le_antisymm ?_ hs0_mem.2
    by_contra hgt; push Not at hgt
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt continuous_const hf_cont).mem_nhds hgt)
    let s1 : ℝ := max 0 (s0 - ε / 2)
    have hs1_lt : s1 < s0 := max_lt hs0_pos (by linarith)
    have hs1_ball : s1 ∈ Metric.ball s0 ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
      dsimp only [s1]; linarith [le_max_right (0 : ℝ) (s0 - ε / 2)]
    linarith [csInf_le hBad_bdd ⟨⟨le_max_left _ _, hs1_lt.le.trans hs0_mem.1.2⟩, (hball hs1_ball).le⟩]
  obtain ⟨hd, hneg⟩ := hderiv s0 hs0_mem.1 hs0_eq
  have hlt_slope : ∀ᶠ s in 𝓝[<] s0, c < f s := by
    have htend := hd.tendsto_slope_zero_left
    have hneg_ev : ∀ᶠ h in 𝓝[<] (0 : ℝ), h⁻¹ * (f (s0 + h) - f s0) < 0 :=
      htend.eventually (gt_mem_nhds hneg)
    have hmap : Tendsto (fun s : ℝ => s - s0) (𝓝[<] s0) (𝓝[<] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun s (hs : s < s0) => Set.mem_Iio.mpr (sub_neg.mpr hs)⟩
      have hc : ContinuousAt (fun s : ℝ => s - s0) s0 := (continuous_id.sub continuous_const).continuousAt
      have hsub : s0 - s0 = 0 := sub_self s0
      simpa [hsub] using hc.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hmap.eventually hneg_ev, self_mem_nhdsWithin] with s hs_slope hs_lt
    have hneg_s : s - s0 < 0 := sub_neg.mpr hs_lt
    have hrew : s0 + (s - s0) = s := by ring
    rw [hrew, hs0_eq] at hs_slope
    have hinv_neg : (s - s0)⁻¹ < 0 := inv_neg''.mpr hneg_s
    have hpos_num : 0 < f s - c := by nlinarith
    linarith
  have hpos_ev : ∀ᶠ s in 𝓝[<] s0, 0 < s :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hs0_pos)
  obtain ⟨s1, ⟨hs1_gt, hs1_pos⟩, hs1_lt⟩ := ((hlt_slope.and hpos_ev).and self_mem_nhdsWithin).exists
  linarith [csInf_le hBad_bdd ⟨⟨hs1_pos.le, hs1_lt.le.trans hs0_mem.1.2⟩, hs1_gt.le⟩]

/-- Helper: if `f : ℝ → ℝ` has `f'(t) ≥ 0` on `ℝ`, then `f` is monotone nondecreasing. -/
private lemma monotone_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt f (f' t) t) (hnn : ∀ t, 0 ≤ f' t) : Monotone f :=
  monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) (fun t => by rw [(hd t).deriv]; exact hnn t)

/-- Helper: if `y : ℝ → Euc 5` satisfies `y'(t) = morseGradVec k 5 (y t)` for all `t ≥ 0` and stays
bounded (`‖y t‖ ≤ R`) for all `t ≥ 0`, then `y 0 i = 0` for all `i ≥ k`! -/
private lemma morse_bounded_forward_pos_eq_zero {k : ℕ} {R : ℝ} {y : ℝ → Euc5}
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt y (morseGradVec k 5 (y t)) t)
    (hbdd : ∀ t : ℝ, 0 ≤ t → ‖y t‖ ≤ R) :
    ∀ i : Fin 5, k ≤ i.1 → y 0 i = 0 := by
  intro i hi
  let yi : ℝ → ℝ := fun t => y t i
  have hdi : ∀ t : ℝ, 0 ≤ t → HasDerivAt yi (yi t) t := fun t ht => by
    have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) i : Euc5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hd t ht)
    have hval : morseGradVec k 5 (y t) i = yi t := by
      unfold morseGradVec; simp only [not_lt.mpr hi, ↓reduceIte]; rfl
    simpa [yi, Function.comp_def, hval] using hcomp
  let h : ℝ → ℝ := fun t => Real.exp (-t) * yi t
  have hdh : ∀ t : ℝ, 0 ≤ t → HasDerivAt h 0 t := fun t ht => by
    have h1 : HasDerivAt (fun τ => Real.exp (-τ)) (-Real.exp (-t)) t := by
      have := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      simpa [Function.comp_def] using this
    convert h1.mul (hdi t ht) using 1; ring
  have hconst : ∀ t : ℝ, 0 ≤ t → h t = h 0 := fun t ht => by
    by_cases ht0 : t = 0
    · rw [ht0]
    · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) htp
        (fun s hs => (hdh s hs.1).continuousAt.continuousWithinAt)
        (fun s hs => hdh s hs.1.le)
      have : h t - h 0 = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right (by linarith)
      linarith
  by_contra hne0
  have habs_pos : 0 < |yi 0| := abs_pos.mpr hne0
  let t₀ : ℝ := max 0 (Real.log ((|R| + 1) / |yi 0|)) + 1
  have ht₀_nn : 0 ≤ t₀ := by dsimp only [t₀]; linarith [le_max_left (0 : ℝ) (Real.log ((|R| + 1) / |yi 0|))]
  have hEq : Real.exp (-t₀) * yi t₀ = yi 0 := by simpa [h] using hconst t₀ ht₀_nn
  have hyi_t0 : yi t₀ = Real.exp t₀ * yi 0 := by
    calc yi t₀ = Real.exp t₀ * (Real.exp (-t₀) * yi t₀) := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ = Real.exp t₀ * yi 0 := by rw [hEq]
  have hcoord_le : |yi t₀| ≤ R := (PiLp.norm_apply_le (y t₀) i).trans (hbdd t₀ ht₀_nn)
  have hexp_gt : (|R| + 1) / |yi 0| < Real.exp t₀ := by
    have hpos_arg : 0 < (|R| + 1) / |yi 0| := div_pos (by linarith [abs_nonneg R]) habs_pos
    rw [← Real.exp_log hpos_arg]
    exact Real.exp_lt_exp.mpr (by dsimp only [t₀]; linarith [le_max_right (0 : ℝ) (Real.log ((|R| + 1) / |yi 0|))])
  have hbig : |R| + 1 < |yi t₀| := by
    rw [hyi_t0, abs_mul, abs_of_pos (Real.exp_pos t₀)]
    exact (div_lt_iff₀ habs_pos).mp hexp_gt
  linarith [le_abs_self R]

/-- Dual helper: if `y : ℝ → Euc 5` satisfies `y'(t) = morseGradVec k 5 (y t)` for all `t ≤ 0` and
stays bounded (`‖y t‖ ≤ R`) for all `t ≤ 0`, then `y 0 i = 0` for all `i < k`! -/
private lemma morse_bounded_backward_neg_eq_zero {k : ℕ} {R : ℝ} {y : ℝ → Euc5}
    (hd : ∀ t : ℝ, t ≤ 0 → HasDerivAt y (morseGradVec k 5 (y t)) t)
    (hbdd : ∀ t : ℝ, t ≤ 0 → ‖y t‖ ≤ R) :
    ∀ i : Fin 5, i.1 < k → y 0 i = 0 := by
  intro i hi
  let yi : ℝ → ℝ := fun t => y (-t) i
  have hdi : ∀ t : ℝ, 0 ≤ t → HasDerivAt yi (yi t) t := fun t ht => by
    have h1 : HasDerivAt (fun τ => y (-τ)) ((-1 : ℝ) • morseGradVec k 5 (y (-t))) t :=
      HasDerivAt.scomp t (hd (-t) (by linarith)) (hasDerivAt_neg t)
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i : Euc5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h1
    have hval : (EuclideanSpace.proj (𝕜 := ℝ) i : Euc5 →L[ℝ] ℝ)
        ((-1 : ℝ) • morseGradVec k 5 (y (-t))) = yi t := by
      rw [map_smul, smul_eq_mul]
      change (-1 : ℝ) * morseGradVec k 5 (y (-t)) i = y (-t) i
      unfold morseGradVec; simp [hi]
    rw [← hval]; exact h2
  let h : ℝ → ℝ := fun t => Real.exp (-t) * yi t
  have hdh : ∀ t : ℝ, 0 ≤ t → HasDerivAt h 0 t := fun t ht => by
    have h1 : HasDerivAt (fun τ => Real.exp (-τ)) (-Real.exp (-t)) t := by
      have := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      simpa [Function.comp_def] using this
    convert h1.mul (hdi t ht) using 1; ring
  have hconst : ∀ t : ℝ, 0 ≤ t → h t = h 0 := fun t ht => by
    by_cases ht0 : t = 0
    · rw [ht0]
    · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) htp
        (fun s hs => (hdh s hs.1).continuousAt.continuousWithinAt)
        (fun s hs => hdh s hs.1.le)
      have : h t - h 0 = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right (by linarith)
      linarith
  by_contra hne0
  have h0_eq : yi 0 = y 0 i := by simp [yi]
  have habs_pos : 0 < |yi 0| := abs_pos.mpr (h0_eq.symm ▸ hne0)
  let t₀ : ℝ := max 0 (Real.log ((|R| + 1) / |yi 0|)) + 1
  have ht₀_nn : 0 ≤ t₀ := by dsimp only [t₀]; linarith [le_max_left (0 : ℝ) (Real.log ((|R| + 1) / |yi 0|))]
  have hEq : Real.exp (-t₀) * yi t₀ = yi 0 := by simpa [h] using hconst t₀ ht₀_nn
  have hyi_t0 : yi t₀ = Real.exp t₀ * yi 0 := by
    calc yi t₀ = Real.exp t₀ * (Real.exp (-t₀) * yi t₀) := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ = Real.exp t₀ * yi 0 := by rw [hEq]
  have hcoord_le : |yi t₀| ≤ R := (PiLp.norm_apply_le (y (-t₀)) i).trans (hbdd (-t₀) (by linarith))
  have hexp_gt : (|R| + 1) / |yi 0| < Real.exp t₀ := by
    have hpos_arg : 0 < (|R| + 1) / |yi 0| := div_pos (by linarith [abs_nonneg R]) habs_pos
    rw [← Real.exp_log hpos_arg]
    exact Real.exp_lt_exp.mpr (by dsimp only [t₀]; linarith [le_max_right (0 : ℝ) (Real.log ((|R| + 1) / |yi 0|))])
  have hbig : |R| + 1 < |yi t₀| := by
    rw [hyi_t0, abs_mul, abs_of_pos (Real.exp_pos t₀)]
    exact (div_lt_iff₀ habs_pos).mp hexp_gt
  linarith [le_abs_self R]

/-- Helper: `‖morseGradVec k 5 y‖ = ‖y‖` for EVERY `y : Euc 5`! -/
private lemma norm_morseGradVec_eq (k : ℕ) (y : Euc5) : ‖morseGradVec k 5 y‖ = ‖y‖ := by
  have hsq : ‖morseGradVec k 5 y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold morseGradVec; simp only [Real.norm_eq_abs]; split_ifs <;> simp
  nlinarith [norm_nonneg (morseGradVec k 5 y), norm_nonneg y]

/-- Exponential decay along bounded forward Morse trajectories (`y t = exp (-t) • y 0` for `t ≥ 0`)! -/
private lemma morse_bounded_forward_decay {k : ℕ} {R : ℝ} {y : ℝ → Euc5}
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt y (morseGradVec k 5 (y t)) t)
    (hbdd : ∀ t : ℝ, 0 ≤ t → ‖y t‖ ≤ R) :
    ∀ t : ℝ, 0 ≤ t → y t = Real.exp (-t) • y 0 := by
  have hpos_zero := morse_bounded_forward_pos_eq_zero hd hbdd
  intro t ht
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul]
  by_cases hi : i.1 < k
  · let h : ℝ → ℝ := fun τ => Real.exp τ * y τ i
    have hdh : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt h 0 τ := fun τ hτ => by
      have hdy := (EuclideanSpace.proj (𝕜 := ℝ) i : Euc5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt τ (hd τ hτ)
      have hval : morseGradVec k 5 (y τ) i = -(y τ i) := by unfold morseGradVec; simp [hi]
      have hdy' : HasDerivAt (fun τ => y τ i) (-(y τ i)) τ := by simpa [Function.comp_def, hval] using hdy
      convert (Real.hasDerivAt_exp τ).mul hdy' using 1; ring
    have hEq : h t = h 0 := by
      by_cases ht0 : t = 0
      · rw [ht0]
      · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) htp
          (fun s hs => (hdh s hs.1).continuousAt.continuousWithinAt) (fun s hs => hdh s hs.1.le)
        have : h t - h 0 = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right (by linarith)
        linarith
    have hEq' : Real.exp t * y t i = y 0 i := by simpa [h] using hEq
    calc y t i = Real.exp (-t) * (Real.exp t * y t i) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (-t) * y 0 i := by rw [hEq']
  · push Not at hi
    have h0i : y 0 i = 0 := hpos_zero i hi
    let h : ℝ → ℝ := fun τ => Real.exp (-τ) * y τ i
    have hdh : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt h 0 τ := fun τ hτ => by
      have hdy := (EuclideanSpace.proj (𝕜 := ℝ) i : Euc5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt τ (hd τ hτ)
      have hval : morseGradVec k 5 (y τ) i = y τ i := by unfold morseGradVec; simp [not_lt.mpr hi]
      have hdy' : HasDerivAt (fun τ => y τ i) (y τ i) τ := by simpa [Function.comp_def, hval] using hdy
      have he : HasDerivAt (fun τ => Real.exp (-τ)) (-Real.exp (-τ)) τ := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-τ)).comp τ (hasDerivAt_neg τ)
      convert he.mul hdy' using 1; ring
    have hEq : h t = h 0 := by
      by_cases ht0 : t = 0
      · rw [ht0]
      · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) htp
          (fun s hs => (hdh s hs.1).continuousAt.continuousWithinAt) (fun s hs => hdh s hs.1.le)
        have : h t - h 0 = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right (by linarith)
        linarith
    have hEq' : Real.exp (-t) * y t i = 0 := by simpa [h, h0i] using hEq
    have hyti : y t i = 0 := (mul_eq_zero.mp hEq').resolve_left (Real.exp_pos (-t)).ne'
    rw [hyti, h0i, mul_zero]

/-- Exponential decay along bounded backward Morse trajectories (`y t = exp t • y 0` for `t ≤ 0`)! -/
private lemma morse_bounded_backward_decay {k : ℕ} {R : ℝ} {y : ℝ → Euc5}
    (hd : ∀ t : ℝ, t ≤ 0 → HasDerivAt y (morseGradVec k 5 (y t)) t)
    (hbdd : ∀ t : ℝ, t ≤ 0 → ‖y t‖ ≤ R) :
    ∀ t : ℝ, t ≤ 0 → y t = Real.exp t • y 0 := by
  have hneg_zero := morse_bounded_backward_neg_eq_zero hd hbdd
  intro t ht
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul]
  by_cases hi : i.1 < k
  · have h0i : y 0 i = 0 := hneg_zero i hi
    let h : ℝ → ℝ := fun τ => Real.exp τ * y τ i
    have hdh : ∀ τ : ℝ, τ ≤ 0 → HasDerivAt h 0 τ := fun τ hτ => by
      have hdy := (EuclideanSpace.proj (𝕜 := ℝ) i : Euc5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt τ (hd τ hτ)
      have hval : morseGradVec k 5 (y τ) i = -(y τ i) := by unfold morseGradVec; simp [hi]
      have hdy' : HasDerivAt (fun τ => y τ i) (-(y τ i)) τ := by simpa [Function.comp_def, hval] using hdy
      convert (Real.hasDerivAt_exp τ).mul hdy' using 1; ring
    have hEq : h t = h 0 := by
      by_cases ht0 : t = 0
      · rw [ht0]
      · have htn : t < 0 := lt_of_le_of_ne ht ht0
        obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) htn
          (fun s hs => (hdh s hs.2).continuousAt.continuousWithinAt) (fun s hs => hdh s hs.2.le)
        have : h 0 - h t = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right (by linarith)
        linarith
    have hEq' : Real.exp t * y t i = 0 := by simpa [h, h0i] using hEq
    have hyti : y t i = 0 := (mul_eq_zero.mp hEq').resolve_left (Real.exp_pos t).ne'
    rw [hyti, h0i, mul_zero]
  · push Not at hi
    let h : ℝ → ℝ := fun τ => Real.exp (-τ) * y τ i
    have hdh : ∀ τ : ℝ, τ ≤ 0 → HasDerivAt h 0 τ := fun τ hτ => by
      have hdy := (EuclideanSpace.proj (𝕜 := ℝ) i : Euc5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt τ (hd τ hτ)
      have hval : morseGradVec k 5 (y τ) i = y τ i := by unfold morseGradVec; simp [not_lt.mpr hi]
      have hdy' : HasDerivAt (fun τ => y τ i) (y τ i) τ := by simpa [Function.comp_def, hval] using hdy
      have he : HasDerivAt (fun τ => Real.exp (-τ)) (-Real.exp (-τ)) τ := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-τ)).comp τ (hasDerivAt_neg τ)
      convert he.mul hdy' using 1; ring
    have hEq : h t = h 0 := by
      by_cases ht0 : t = 0
      · rw [ht0]
      · have htn : t < 0 := lt_of_le_of_ne ht ht0
        obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) htn
          (fun s hs => (hdh s hs.2).continuousAt.continuousWithinAt) (fun s hs => hdh s hs.2.le)
        have : h 0 - h t = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right (by linarith)
        linarith
    have hEq' : Real.exp (-t) * y t i = y 0 i := by simpa [h] using hEq
    calc y t i = Real.exp t * (Real.exp (-t) * y t i) := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ = Real.exp t * y 0 i := by rw [hEq']

/-- Factored forward annulus-exit energy jump inside ANY Morse ball `B_p`! -/
private lemma morse_annulus_jump_fwd
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g)
    {X : SmoothVectorField 5 M} {γ : ℝ → M}
    (hγ_cont : Continuous γ) (hγ_curve : X.IsIntegralCurve γ Set.univ)
    (hγ_deriv : ∀ t, HasDerivAt (fun τ => g (γ τ)) (X.lieDeriv g (γ t)) t)
    (hγ_mono : Monotone (fun τ => g (γ τ)))
    {k : ℕ} {p : M} {φ : OpenPartialHomeomorph M Euc5} {R : ℝ} (hR : 0 < R)
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ φ.source)
    (hφs_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ.symm φ.target)
    (hR_tgt : Metric.closedBall (0 : Euc5) R ⊆ φ.target)
    (hquad : ∀ y ∈ φ.target, g (φ.symm y) = g p + morseQuad k 5 y)
    {t₁ t₂ : ℝ} (ht12 : t₁ < t₂)
    (hX_morse : ∀ s ∈ Set.Icc t₁ t₂, ∀ y ∈ Metric.closedBall (0 : Euc5) (R / 2),
      φ.symm y = γ s → chartVec φ X.toFun y = morseGradVec k 5 y)
    (h_in : γ t₁ ∈ φ.symm '' Metric.ball (0 : Euc5) (R / 4))
    (h_out : γ t₂ ∉ φ.symm '' Metric.closedBall (0 : Euc5) (R / 2)) :
    (R / 4) ^ 2 ≤ g (γ t₂) - g (γ t₁) := by
  let B2 : Set M := φ.symm '' Metric.closedBall (0 : Euc5) (R / 2)
  have hB2_sub_tgt : Metric.closedBall (0 : Euc5) (R / 2) ⊆ φ.target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hR_tgt
  have hB2_cpt : IsCompact B2 :=
    (isCompact_closedBall 0 (R / 2)).image_of_continuousOn (φ.continuousOn_symm.mono hB2_sub_tgt)
  let OutSet : Set ℝ := {s ∈ Set.Icc t₁ t₂ | γ s ∉ B2}
  have hOut_ne : OutSet.Nonempty := ⟨t₂, ⟨ht12.le, le_rfl⟩, h_out⟩
  have hOut_bdd : BddBelow OutSet := ⟨t₁, fun s hs => hs.1.1⟩
  let s₂ : ℝ := sInf OutSet
  have hs₂_mem_Icc : s₂ ∈ Set.Icc t₁ t₂ :=
    ⟨le_csInf hOut_ne fun s hs => hs.1.1, csInf_le hOut_bdd ⟨⟨ht12.le, le_rfl⟩, h_out⟩⟩
  have hseg_in_B2 : ∀ s ∈ Set.Ico t₁ s₂, γ s ∈ B2 := fun s hs => by
    by_contra hnot
    have hle : s₂ ≤ s := csInf_le hOut_bdd ⟨⟨hs.1, hs.2.le.trans hs₂_mem_Icc.2⟩, hnot⟩
    linarith [hs.2]
  let V2 : Set M := φ.symm '' Metric.ball (0 : Euc5) (R / 2)
  have hV2_open : IsOpen V2 := by
    have hEq : V2 = φ.source ∩ φ ⁻¹' Metric.ball (0 : Euc5) (R / 2) := by
      ext w; constructor
      · rintro ⟨y, hy, rfl⟩
        have hyt := hB2_sub_tgt (Metric.ball_subset_closedBall hy)
        exact ⟨φ.map_target hyt, by simpa [φ.right_inv hyt] using hy⟩
      · rintro ⟨hw, hball⟩; exact ⟨φ w, hball, φ.left_inv hw⟩
    rw [hEq]; exact φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
  have ht1_V2 : γ t₁ ∈ V2 := by
    obtain ⟨y, hy, hyEq⟩ := h_in
    exact ⟨y, Metric.ball_subset_ball (by linarith) hy, hyEq⟩
  have ht1_lt_s2 : t₁ < s₂ := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ((hV2_open.preimage hγ_cont).mem_nhds ht1_V2)
    have hpos_m : 0 < min (ε / 2) ((t₂ - t₁) / 2) := lt_min (by positivity) (by linarith)
    refine lt_of_lt_of_le (by linarith : t₁ < t₁ + min (ε / 2) ((t₂ - t₁) / 2)) ?_
    refine le_csInf hOut_ne fun s hs => ?_
    by_contra hlt; push Not at hlt
    have hs_ball : s ∈ Metric.ball t₁ ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1.1)]
      linarith [min_le_left (ε / 2) ((t₂ - t₁) / 2)]
    exact hs.2 (Set.image_mono Metric.ball_subset_closedBall (hball hs_ball))
  have hs2_in_B2 : γ s₂ ∈ B2 := by
    have hmem_cl : s₂ ∈ closure (Set.Ico t₁ s₂) := by
      rw [closure_Ico ht1_lt_s2.ne]; exact ⟨ht1_lt_s2.le, le_rfl⟩
    have himg : γ s₂ ∈ closure (γ '' Set.Ico t₁ s₂) :=
      image_closure_subset_closure_image hγ_cont ⟨s₂, hmem_cl, rfl⟩
    exact hB2_cpt.isClosed.closure_eq ▸ closure_mono (by rintro _ ⟨s, hs, rfl⟩; exact hseg_in_B2 s hs) himg
  have hall_B2 : ∀ s ∈ Set.Icc t₁ s₂, γ s ∈ B2 := fun s hs => by
    rcases lt_or_eq_of_le hs.2 with hlt | rfl
    · exact hseg_in_B2 s ⟨hs.1, hlt⟩
    · exact hs2_in_B2
  have hs2_not_V2 : γ s₂ ∉ V2 := by
    intro hs2_V2
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ((hV2_open.preimage hγ_cont).mem_nhds hs2_V2)
    obtain ⟨s, hsOut, hs_lt⟩ := Real.lt_sInf_add_pos hOut_ne hε
    have hs_ball : s ∈ Metric.ball s₂ ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hOut_bdd hsOut))]
      linarith
    exact hsOut.2 (Set.image_mono Metric.ball_subset_closedBall (hball hs_ball))
  let y : ℝ → Euc5 := fun s => φ (γ s)
  have hy_in_cb : ∀ s ∈ Set.Icc t₁ s₂, y s ∈ Metric.closedBall (0 : Euc5) (R / 2) ∧ γ s ∈ φ.source := by
    intro s hs
    obtain ⟨v, hv, hvEq⟩ := hall_B2 s hs
    have hsrc : γ s ∈ φ.source := hvEq ▸ φ.map_target (hB2_sub_tgt hv)
    have hyv : y s = v := by dsimp only [y]; rw [← hvEq, φ.right_inv (hB2_sub_tgt hv)]
    exact ⟨hyv.symm ▸ hv, hsrc⟩
  have hy_cont : ContinuousOn y (Set.Icc t₁ s₂) :=
    φ.continuousOn.comp hγ_cont.continuousOn (fun s hs => (hy_in_cb s hs).2)
  have hnorm_s2 : ‖y s₂‖ = R / 2 := by
    refine le_antisymm (mem_closedBall_zero_iff.mp (hy_in_cb s₂ ⟨ht1_lt_s2.le, le_rfl⟩).1) ?_
    by_contra hlt; push Not at hlt
    exact hs2_not_V2 ⟨y s₂, by simpa [Metric.mem_ball, dist_zero_right] using hlt,
      φ.left_inv (hy_in_cb s₂ ⟨ht1_lt_s2.le, le_rfl⟩).2⟩
  have hnorm_t1 : ‖y t₁‖ < R / 4 := by
    obtain ⟨v, hv, hvEq⟩ := h_in
    have hyt := hB2_sub_tgt (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hv))
    have hyv : y t₁ = v := by dsimp only [y]; rw [← hvEq, φ.right_inv hyt]
    rw [hyv]; simpa [Metric.mem_ball, dist_zero_right] using hv
  let In4 : Set ℝ := {s ∈ Set.Icc t₁ s₂ | ‖y s‖ ≤ R / 4}
  have hIn4_ne : In4.Nonempty := ⟨t₁, ⟨le_rfl, ht1_lt_s2.le⟩, hnorm_t1.le⟩
  have hIn4_bdd : BddAbove In4 := ⟨s₂, fun s hs => hs.1.2⟩
  have hIn4_closed : IsClosed In4 := hy_cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let s₁ : ℝ := sSup In4
  have hs₁_mem : s₁ ∈ In4 := hIn4_closed.csSup_mem hIn4_ne hIn4_bdd
  have hs1_lt_s2 : s₁ < s₂ := lt_of_le_of_ne hs₁_mem.1.2 fun heq => by
    have := hs₁_mem.2; rw [heq, hnorm_s2] at this; linarith
  have hnorm_s1 : ‖y s₁‖ = R / 4 := by
    refine le_antisymm hs₁_mem.2 ?_
    by_contra hlt; push Not at hlt
    have hev := (hy_cont.norm.continuousWithinAt hs₁_mem.1).eventually (gt_mem_nhds hlt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hprop⟩ := hev
    let s' : ℝ := min s₂ (s₁ + ε / 2)
    have hs1_lt_s' : s₁ < s' := lt_min hs1_lt_s2 (by linarith)
    have hs'_Icc : s' ∈ Set.Icc t₁ s₂ := ⟨hs₁_mem.1.1.trans hs1_lt_s'.le, min_le_left _ _⟩
    have hs'_dist : dist s' s₁ < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs1_lt_s')]; linarith [min_le_right s₂ (s₁ + ε / 2)]
    linarith [le_csSup hIn4_bdd ⟨hs'_Icc, (hprop hs'_dist hs'_Icc).le⟩]
  have hann_norm : ∀ s ∈ Set.Icc s₁ s₂, R / 4 ≤ ‖y s‖ ∧ ‖y s‖ ≤ R / 2 := fun s hs => by
    have hs_big : s ∈ Set.Icc t₁ s₂ := ⟨hs₁_mem.1.1.trans hs.1, hs.2⟩
    refine ⟨?_, mem_closedBall_zero_iff.mp (hy_in_cb s hs_big).1⟩
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · rw [hnorm_s1]
    · by_contra hle; push Not at hle
      exact absurd (le_csSup hIn4_bdd ⟨hs_big, hle.le⟩) (not_le.mpr hlt)
  have hφ_max : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M :=
    mem_maximalAtlas_of_contMDiffOn φ hφ_sm hφs_sm
  have hy_deriv : ∀ s ∈ Set.Icc s₁ s₂, HasDerivAt y (morseGradVec k 5 (y s)) s := fun s hs => by
    have hs_big : s ∈ Set.Icc t₁ t₂ := ⟨hs₁_mem.1.1.trans hs.1, hs.2.trans hs₂_mem_Icc.2⟩
    have hcb := hy_in_cb s ⟨hs₁_mem.1.1.trans hs.1, hs.2⟩
    have hcurve := hγ_curve.2 s (Set.mem_univ s) φ hφ_max hcb.2
    rwa [hX_morse s hs_big (y s) hcb.1 (φ.left_inv hcb.2)] at hcurve
  have htime_ge : (1 / 2 : ℝ) ≤ s₂ - s₁ := by
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := y) (s := Set.Icc s₁ s₂)
      (fun s hs => (hy_deriv s hs).differentiableAt)
      (fun s hs => by rw [(hy_deriv s hs).deriv, norm_morseGradVec_eq]; exact (hann_norm s hs).2)
      (convex_Icc s₁ s₂) ⟨le_rfl, hs1_lt_s2.le⟩ ⟨hs1_lt_s2.le, le_rfl⟩
    have hdiff_norm : R / 4 ≤ ‖y s₂ - y s₁‖ := by
      have h1 := norm_sub_norm_le (y s₂) (y s₁); rw [hnorm_s2, hnorm_s1] at h1; linarith
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hs1_lt_s2.le)] at hmvt
    nlinarith
  have hg_deriv_ge : ∀ s ∈ Set.Icc s₁ s₂, 2 * (R / 4) ^ 2 ≤ X.lieDeriv g (γ s) := fun s hs => by
    have hcb := hy_in_cb s ⟨hs₁_mem.1.1.trans hs.1, hs.2⟩
    have hq_comp : HasDerivAt (fun τ => g p + morseQuad k 5 (y τ)) (2 * ‖y s‖ ^ 2) s := by
      have hq_diff : DifferentiableAt ℝ (morseQuad k 5) (y s) := by
        rw [show morseQuad k 5 = fun v => posNormSq k 5 v - negNormSq k 5 v from funext (morseQuad_eq_pos_sub_neg k 5)]
        exact ((hasFDerivAt_posNormSq k 5 (y s)).sub (hasFDerivAt_negNormSq k 5 (y s))).differentiableAt
      have h1 := hq_diff.hasFDerivAt.comp_hasDerivAt s (hy_deriv s hs)
      rw [fderiv_morseQuad_morseGradVec] at h1
      exact h1.const_add (g p)
    have hev : (fun τ => g (γ τ)) =ᶠ[𝓝 s] (fun τ => g p + morseQuad k 5 (y τ)) := by
      filter_upwards [(φ.open_source.preimage hγ_cont).mem_nhds hcb.2] with τ hτ
      have hq := hquad (φ (γ τ)) (φ.map_source hτ); rwa [φ.left_inv hτ] at hq
    rw [((hγ_deriv s).congr_of_eventuallyEq hev.symm).unique hq_comp]
    have hlo := (hann_norm s hs).1; nlinarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ => g (γ τ))
    (fun τ => X.lieDeriv g (γ τ)) hs1_lt_s2 (hg.continuous.comp hγ_cont).continuousOn (fun s _ => hγ_deriv s)
  have hstep_g : 2 * (R / 4) ^ 2 * (s₂ - s₁) ≤ g (γ s₂) - g (γ s₁) := by
    have hpos_dt : 0 < s₂ - s₁ := sub_pos.mpr hs1_lt_s2
    have hmul : X.lieDeriv g (γ c) * (s₂ - s₁) = g (γ s₂) - g (γ s₁) := by
      rw [hslope, div_mul_cancel₀ _ hpos_dt.ne']
    nlinarith [hg_deriv_ge c ⟨hc.1.le, hc.2.le⟩]
  have hmono1 : g (γ t₁) ≤ g (γ s₁) := hγ_mono hs₁_mem.1.1
  have hmono2 : g (γ s₂) ≤ g (γ t₂) := hγ_mono hs₂_mem_Icc.2
  nlinarith [sq_nonneg (R / 4)]

/-- Factored backward annulus-exit energy jump inside ANY Morse ball `B_p`! -/
private lemma morse_annulus_jump_bwd
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g)
    {X : SmoothVectorField 5 M} {γ : ℝ → M}
    (hγ_cont : Continuous γ) (hγ_curve : X.IsIntegralCurve γ Set.univ)
    (hγ_deriv : ∀ t, HasDerivAt (fun τ => g (γ τ)) (X.lieDeriv g (γ t)) t)
    (hγ_mono : Monotone (fun τ => g (γ τ)))
    {k : ℕ} {p : M} {φ : OpenPartialHomeomorph M Euc5} {R : ℝ} (hR : 0 < R)
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ φ.source)
    (hφs_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ.symm φ.target)
    (hR_tgt : Metric.closedBall (0 : Euc5) R ⊆ φ.target)
    (hquad : ∀ y ∈ φ.target, g (φ.symm y) = g p + morseQuad k 5 y)
    {t₂ t₁ : ℝ} (ht21 : t₂ < t₁)
    (hX_morse : ∀ s ∈ Set.Icc t₂ t₁, ∀ y ∈ Metric.closedBall (0 : Euc5) (R / 2),
      φ.symm y = γ s → chartVec φ X.toFun y = morseGradVec k 5 y)
    (h_in : γ t₁ ∈ φ.symm '' Metric.ball (0 : Euc5) (R / 4))
    (h_out : γ t₂ ∉ φ.symm '' Metric.closedBall (0 : Euc5) (R / 2)) :
    (R / 4) ^ 2 ≤ g (γ t₁) - g (γ t₂) := by
  let B2 : Set M := φ.symm '' Metric.closedBall (0 : Euc5) (R / 2)
  have hB2_sub_tgt : Metric.closedBall (0 : Euc5) (R / 2) ⊆ φ.target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hR_tgt
  have hB2_cpt : IsCompact B2 :=
    (isCompact_closedBall 0 (R / 2)).image_of_continuousOn (φ.continuousOn_symm.mono hB2_sub_tgt)
  let OutSet : Set ℝ := {s ∈ Set.Icc t₂ t₁ | γ s ∉ B2}
  have hOut_ne : OutSet.Nonempty := ⟨t₂, ⟨le_rfl, ht21.le⟩, h_out⟩
  have hOut_bdd : BddAbove OutSet := ⟨t₁, fun s hs => hs.1.2⟩
  let s₂ : ℝ := sSup OutSet
  have hs₂_mem_Icc : s₂ ∈ Set.Icc t₂ t₁ :=
    ⟨le_csSup hOut_bdd ⟨⟨le_rfl, ht21.le⟩, h_out⟩, csSup_le hOut_ne fun s hs => hs.1.2⟩
  have hseg_in_B2 : ∀ s ∈ Set.Ioc s₂ t₁, γ s ∈ B2 := fun s hs => by
    by_contra hnot
    have hle : s ≤ s₂ := le_csSup hOut_bdd ⟨⟨hs₂_mem_Icc.1.trans hs.1.le, hs.2⟩, hnot⟩
    linarith [hs.1]
  let V2 : Set M := φ.symm '' Metric.ball (0 : Euc5) (R / 2)
  have hV2_open : IsOpen V2 := by
    have hEq : V2 = φ.source ∩ φ ⁻¹' Metric.ball (0 : Euc5) (R / 2) := by
      ext w; constructor
      · rintro ⟨y, hy, rfl⟩
        have hyt := hB2_sub_tgt (Metric.ball_subset_closedBall hy)
        exact ⟨φ.map_target hyt, by simpa [φ.right_inv hyt] using hy⟩
      · rintro ⟨hw, hball⟩; exact ⟨φ w, hball, φ.left_inv hw⟩
    rw [hEq]; exact φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
  have ht1_V2 : γ t₁ ∈ V2 := by
    obtain ⟨y, hy, hyEq⟩ := h_in
    exact ⟨y, Metric.ball_subset_ball (by linarith) hy, hyEq⟩
  have hs2_lt_t1 : s₂ < t₁ := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ((hV2_open.preimage hγ_cont).mem_nhds ht1_V2)
    have hpos_m : 0 < min (ε / 2) ((t₁ - t₂) / 2) := lt_min (by positivity) (by linarith)
    refine lt_of_le_of_lt ?_ (by linarith : t₁ - min (ε / 2) ((t₁ - t₂) / 2) < t₁)
    refine csSup_le hOut_ne fun s hs => ?_
    by_contra hgt; push Not at hgt
    have hs_ball : s ∈ Metric.ball t₁ ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.1.2)]
      linarith [min_le_left (ε / 2) ((t₁ - t₂) / 2)]
    exact hs.2 (Set.image_mono Metric.ball_subset_closedBall (hball hs_ball))
  have hs2_in_B2 : γ s₂ ∈ B2 := by
    have hmem_cl : s₂ ∈ closure (Set.Ioc s₂ t₁) := by
      rw [closure_Ioc hs2_lt_t1.ne]; exact ⟨le_rfl, hs2_lt_t1.le⟩
    have himg : γ s₂ ∈ closure (γ '' Set.Ioc s₂ t₁) :=
      image_closure_subset_closure_image hγ_cont ⟨s₂, hmem_cl, rfl⟩
    exact hB2_cpt.isClosed.closure_eq ▸ closure_mono (by rintro _ ⟨s, hs, rfl⟩; exact hseg_in_B2 s hs) himg
  have hall_B2 : ∀ s ∈ Set.Icc s₂ t₁, γ s ∈ B2 := fun s hs => by
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · exact hs2_in_B2
    · exact hseg_in_B2 s ⟨hlt, hs.2⟩
  have hs2_not_V2 : γ s₂ ∉ V2 := by
    intro hs2_V2
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ((hV2_open.preimage hγ_cont).mem_nhds hs2_V2)
    obtain ⟨s, hsOut, hs_gt⟩ := (lt_csSup_iff hOut_bdd hOut_ne).mp (by linarith : s₂ - ε < s₂)
    have hs_ball : s ∈ Metric.ball s₂ ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hOut_bdd hsOut))]
      linarith
    exact hsOut.2 (Set.image_mono Metric.ball_subset_closedBall (hball hs_ball))
  let y : ℝ → Euc5 := fun s => φ (γ s)
  have hy_in_cb : ∀ s ∈ Set.Icc s₂ t₁, y s ∈ Metric.closedBall (0 : Euc5) (R / 2) ∧ γ s ∈ φ.source := by
    intro s hs
    obtain ⟨v, hv, hvEq⟩ := hall_B2 s hs
    have hsrc : γ s ∈ φ.source := hvEq ▸ φ.map_target (hB2_sub_tgt hv)
    have hyv : y s = v := by dsimp only [y]; rw [← hvEq, φ.right_inv (hB2_sub_tgt hv)]
    exact ⟨hyv.symm ▸ hv, hsrc⟩
  have hy_cont : ContinuousOn y (Set.Icc s₂ t₁) :=
    φ.continuousOn.comp hγ_cont.continuousOn (fun s hs => (hy_in_cb s hs).2)
  have hnorm_s2 : ‖y s₂‖ = R / 2 := by
    refine le_antisymm (mem_closedBall_zero_iff.mp (hy_in_cb s₂ ⟨le_rfl, hs2_lt_t1.le⟩).1) ?_
    by_contra hlt; push Not at hlt
    exact hs2_not_V2 ⟨y s₂, by simpa [Metric.mem_ball, dist_zero_right] using hlt,
      φ.left_inv (hy_in_cb s₂ ⟨le_rfl, hs2_lt_t1.le⟩).2⟩
  have hnorm_t1 : ‖y t₁‖ < R / 4 := by
    obtain ⟨v, hv, hvEq⟩ := h_in
    have hyt := hB2_sub_tgt (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hv))
    have hyv : y t₁ = v := by dsimp only [y]; rw [← hvEq, φ.right_inv hyt]
    rw [hyv]; simpa [Metric.mem_ball, dist_zero_right] using hv
  let In4 : Set ℝ := {s ∈ Set.Icc s₂ t₁ | ‖y s‖ ≤ R / 4}
  have hIn4_ne : In4.Nonempty := ⟨t₁, ⟨hs2_lt_t1.le, le_rfl⟩, hnorm_t1.le⟩
  have hIn4_bdd : BddBelow In4 := ⟨s₂, fun s hs => hs.1.1⟩
  have hIn4_closed : IsClosed In4 := hy_cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let s₁ : ℝ := sInf In4
  have hs₁_mem : s₁ ∈ In4 := hIn4_closed.csInf_mem hIn4_ne hIn4_bdd
  have hs2_lt_s1 : s₂ < s₁ := lt_of_le_of_ne hs₁_mem.1.1 fun heq => by
    have := hs₁_mem.2; rw [← heq, hnorm_s2] at this; linarith
  have hnorm_s1 : ‖y s₁‖ = R / 4 := by
    refine le_antisymm hs₁_mem.2 ?_
    by_contra hlt; push Not at hlt
    have hev := (hy_cont.norm.continuousWithinAt hs₁_mem.1).eventually (gt_mem_nhds hlt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hprop⟩ := hev
    let s' : ℝ := max s₂ (s₁ - ε / 2)
    have hs'_lt_s1 : s' < s₁ := max_lt hs2_lt_s1 (by linarith)
    have hs'_Icc : s' ∈ Set.Icc s₂ t₁ := ⟨le_max_left _ _, hs'_lt_s1.le.trans hs₁_mem.1.2⟩
    have hs'_dist : dist s' s₁ < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs'_lt_s1)]; dsimp only [s']; linarith [le_max_right s₂ (s₁ - ε / 2)]
    linarith [csInf_le hIn4_bdd ⟨hs'_Icc, (hprop hs'_dist hs'_Icc).le⟩]
  have hann_norm : ∀ s ∈ Set.Icc s₂ s₁, R / 4 ≤ ‖y s‖ ∧ ‖y s‖ ≤ R / 2 := fun s hs => by
    have hs_big : s ∈ Set.Icc s₂ t₁ := ⟨hs.1, hs.2.trans hs₁_mem.1.2⟩
    refine ⟨?_, mem_closedBall_zero_iff.mp (hy_in_cb s hs_big).1⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · rw [hnorm_s1]
    · by_contra hle; push Not at hle
      exact absurd (csInf_le hIn4_bdd ⟨hs_big, hle.le⟩) (not_le.mpr hlt)
  have hφ_max : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M :=
    mem_maximalAtlas_of_contMDiffOn φ hφ_sm hφs_sm
  have hy_deriv : ∀ s ∈ Set.Icc s₂ s₁, HasDerivAt y (morseGradVec k 5 (y s)) s := fun s hs => by
    have hs_big : s ∈ Set.Icc t₂ t₁ := ⟨hs₂_mem_Icc.1.trans hs.1, hs.2.trans hs₁_mem.1.2⟩
    have hcb := hy_in_cb s ⟨hs.1, hs.2.trans hs₁_mem.1.2⟩
    have hcurve := hγ_curve.2 s (Set.mem_univ s) φ hφ_max hcb.2
    rwa [hX_morse s hs_big (y s) hcb.1 (φ.left_inv hcb.2)] at hcurve
  have htime_ge : (1 / 2 : ℝ) ≤ s₁ - s₂ := by
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := y) (s := Set.Icc s₂ s₁)
      (fun s hs => (hy_deriv s hs).differentiableAt)
      (fun s hs => by rw [(hy_deriv s hs).deriv, norm_morseGradVec_eq]; exact (hann_norm s hs).2)
      (convex_Icc s₂ s₁) ⟨le_rfl, hs2_lt_s1.le⟩ ⟨hs2_lt_s1.le, le_rfl⟩
    have hdiff_norm : R / 4 ≤ ‖y s₁ - y s₂‖ := by
      have h1 := norm_sub_norm_le (y s₂) (y s₁); rw [norm_sub_rev, hnorm_s2, hnorm_s1] at h1; linarith
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hs2_lt_s1.le)] at hmvt
    nlinarith
  have hg_deriv_ge : ∀ s ∈ Set.Icc s₂ s₁, 2 * (R / 4) ^ 2 ≤ X.lieDeriv g (γ s) := fun s hs => by
    have hcb := hy_in_cb s ⟨hs.1, hs.2.trans hs₁_mem.1.2⟩
    have hq_comp : HasDerivAt (fun τ => g p + morseQuad k 5 (y τ)) (2 * ‖y s‖ ^ 2) s := by
      have hq_diff : DifferentiableAt ℝ (morseQuad k 5) (y s) := by
        rw [show morseQuad k 5 = fun v => posNormSq k 5 v - negNormSq k 5 v from funext (morseQuad_eq_pos_sub_neg k 5)]
        exact ((hasFDerivAt_posNormSq k 5 (y s)).sub (hasFDerivAt_negNormSq k 5 (y s))).differentiableAt
      have h1 := hq_diff.hasFDerivAt.comp_hasDerivAt s (hy_deriv s hs)
      rw [fderiv_morseQuad_morseGradVec] at h1
      exact h1.const_add (g p)
    have hev : (fun τ => g (γ τ)) =ᶠ[𝓝 s] (fun τ => g p + morseQuad k 5 (y τ)) := by
      filter_upwards [(φ.open_source.preimage hγ_cont).mem_nhds hcb.2] with τ hτ
      have hq := hquad (φ (γ τ)) (φ.map_source hτ); rwa [φ.left_inv hτ] at hq
    rw [((hγ_deriv s).congr_of_eventuallyEq hev.symm).unique hq_comp]
    have hlo := (hann_norm s hs).1; nlinarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ => g (γ τ))
    (fun τ => X.lieDeriv g (γ τ)) hs2_lt_s1 (hg.continuous.comp hγ_cont).continuousOn (fun s _ => hγ_deriv s)
  have hstep_g : 2 * (R / 4) ^ 2 * (s₁ - s₂) ≤ g (γ s₁) - g (γ s₂) := by
    have hpos_dt : 0 < s₁ - s₂ := sub_pos.mpr hs2_lt_s1
    have hmul : X.lieDeriv g (γ c) * (s₁ - s₂) = g (γ s₁) - g (γ s₂) := by
      rw [hslope, div_mul_cancel₀ _ hpos_dt.ne']
    nlinarith [hg_deriv_ge c ⟨hc.1.le, hc.2.le⟩]
  have hmono1 : g (γ t₂) ≤ g (γ s₂) := hγ_mono hs₂_mem_Icc.1
  have hmono2 : g (γ s₁) ≤ g (γ t₁) := hγ_mono hs₁_mem.1.2
  nlinarith [sq_nonneg (R / 4)]

/-- Factored ODE-uniqueness agreement lemma for two flows agreeing on open `W₁ ∩ W₂`! -/
private lemma flow_agree_on_open_inter
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X₁ X₂ : SmoothVectorField 5 M} {W₁ W₂ : Set M} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hX_eq : ∀ w ∈ W₁ ∩ W₂, X₁.toFun w = X₂.toFun w)
    {Φ₁ Φ₂ : ℝ → M → M} (hΦ10 : ∀ w, Φ₁ 0 w = w) (hΦ20 : ∀ w, Φ₂ 0 w = w)
    (hΦ1_cont : Continuous (Function.uncurry Φ₁)) (hΦ2_cont : Continuous (Function.uncurry Φ₂))
    (hΦ1_curve : ∀ w, X₁.IsIntegralCurve (fun τ => Φ₁ τ w) Set.univ)
    (hΦ2_curve : ∀ w, X₂.IsIntegralCurve (fun τ => Φ₂ τ w) Set.univ)
    {z : M} {t : ℝ} (hstay : ∀ τ ∈ Set.uIcc 0 t, Φ₁ τ z ∈ W₁ ∩ W₂) :
    Φ₁ t z = Φ₂ t z := by
  let V_open : Set ℝ := (fun τ => Φ₁ τ z) ⁻¹' (W₁ ∩ W₂)
  have hV_open : IsOpen V_open :=
    (hW₁.inter hW₂).preimage (hΦ1_cont.comp (continuous_id.prodMk continuous_const))
  have hex_r : ∀ s : Set.uIcc 0 t, ∃ r : ℝ, 0 < r ∧ Metric.ball s.1 r ⊆ V_open :=
    fun s => Metric.isOpen_iff.mp hV_open s.1 (hstay s.1 s.2)
  choose r_pt hr_pos hr_sub using hex_r
  obtain ⟨S_fin, hS_cov⟩ := isCompact_uIcc.elim_finite_subcover
    (fun s : Set.uIcc 0 t => Metric.ball s.1 (r_pt s / 2)) (fun _ => Metric.isOpen_ball)
    (fun s hs => Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨s, hs⟩))⟩)
  have hS_ne : S_fin.Nonempty := by
    obtain ⟨s, hs, _⟩ := Set.mem_iUnion₂.mp (hS_cov (Set.left_mem_uIcc (a := (0 : ℝ)) (b := t)))
    exact ⟨s, hs⟩
  let η : ℝ := S_fin.inf' hS_ne fun s => r_pt s / 2
  have hη_pos : 0 < η := (Finset.lt_inf'_iff hS_ne).mpr fun s _ => half_pos (hr_pos s)
  let loI : ℝ := min 0 t - η
  let hiI : ℝ := max 0 t + η
  have hIoo_sub : Set.Ioo loI hiI ⊆ V_open := by
    intro τ hτ
    let s₀ : ℝ := max (min 0 t) (min (max 0 t) τ)
    have hs₀_mem : s₀ ∈ Set.uIcc 0 t := ⟨le_max_left _ _, max_le min_le_max (min_le_left _ _)⟩
    have hdist_s₀ : dist τ s₀ < η := by
      rw [Real.dist_eq, abs_lt]
      dsimp only [s₀, loI, hiI] at hτ ⊢
      rcases lt_or_ge τ (min 0 t) with hlt | hge
      · rw [min_eq_right (hlt.le.trans min_le_max), max_eq_left hlt.le]; exact ⟨by linarith [hτ.1], by linarith⟩
      · rcases le_or_gt τ (max 0 t) with hle2 | hgt2
        · rw [min_eq_right hle2, max_eq_right hge]; exact ⟨by linarith, by linarith⟩
        · rw [min_eq_left hgt2.le, max_eq_right min_le_max]; exact ⟨by linarith, by linarith [hτ.2]⟩
    obtain ⟨s, hsS, hs₀_ball⟩ := Set.mem_iUnion₂.mp (hS_cov hs₀_mem)
    have htr := dist_triangle τ s₀ s.1; rw [Metric.mem_ball] at hs₀_ball
    exact hr_sub s (Metric.mem_ball.mpr (by linarith [Finset.inf'_le (fun u => r_pt u / 2) hsS]))
  have hcurve1 : X₂.IsIntegralCurve (fun τ => Φ₁ τ z) (Set.Ioo loI hiI) := by
    refine ⟨(hΦ1_cont.comp (continuous_id.prodMk continuous_const)).continuousOn, ?_⟩
    intro τ hτ e he hsrc
    have hch : chartVec e X₂.toFun (e (Φ₁ τ z)) = chartVec e X₁.toFun (e (Φ₁ τ z)) := by
      unfold chartVec; rw [e.left_inv hsrc, hX_eq _ (hIoo_sub hτ)]
    rw [hch]; exact (hΦ1_curve z).2 τ (Set.mem_univ τ) e he hsrc
  have hcurve2 : X₂.IsIntegralCurve (fun τ => Φ₂ τ z) (Set.Ioo loI hiI) :=
    ⟨(hΦ2_cont.comp (continuous_id.prodMk continuous_const)).continuousOn,
      fun τ _ e he hsrc => (hΦ2_curve z).2 τ (Set.mem_univ τ) e he hsrc⟩
  exact SmoothVectorField.integralCurve_unique_of_Ioo X₂ (a := loI) (b := hiI) (t₀ := 0)
    ⟨by dsimp only [loI]; linarith [min_le_left (0 : ℝ) t],
     by dsimp only [hiI]; linarith [le_max_left (0 : ℝ) t]⟩
    hcurve1 hcurve2 (by rw [hΦ10, hΦ20]) t
    ⟨by dsimp only [loI]; linarith [min_le_right (0 : ℝ) t],
     by dsimp only [hiI]; linarith [le_max_right (0 : ℝ) t]⟩

end FactoredMorseHelpers5D

/-! ## Part 3 — Unconditional Global Continuous Wall-Trapped Gradient Projection `π_mid` -/

section GradientProjectionMiddleLevel5D

variable {P : Type} [MetricSpace P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- Factored forward Morse-ball dichotomy for a single slab flow `Φ_N`! -/
private lemma morse_forward_dichotomy_slab
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {X_glob X_N : SmoothVectorField 5 (CappedInterior U)}
    {W_N K_N : Set (CappedInterior U)} {aN : ℝ} {N : ℕ}
    (hKN_cpt : IsCompact K_N) (hKN_WN : K_N ⊆ W_N)
    (hKN_r : ∀ w ∈ K_N, S.r_sm w.1 ≤ S.slabCut (2 * N + 4))
    (hXN_eq : ∀ w ∈ W_N, X_N.toFun w = X_glob.toFun w)
    (hXg_pos : ∀ w, 0 < X_glob.lieDeriv (S.F_self ∘ Subtype.val) w ↔ ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w)
    {φ_p : {p : CappedInterior U // IsCriticalPt 5 (S.F_self ∘ Subtype.val) p} →
      OpenPartialHomeomorph (CappedInterior U) Euc5}
    {R_p : {p : CappedInterior U // IsCriticalPt 5 (S.F_self ∘ Subtype.val) p} → ℝ}
    (hφp_src : ∀ p, p.1 ∈ (φ_p p).source) (hφp_zero : ∀ p, φ_p p p.1 = 0)
    (hφp_sm : ∀ p, ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (φ_p p) (φ_p p).source)
    (hφps_sm : ∀ p, ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (φ_p p).symm (φ_p p).target)
    (hφp_quad : ∀ p, ∀ y ∈ (φ_p p).target,
      (S.F_self ∘ Subtype.val) ((φ_p p).symm y) = (S.F_self ∘ Subtype.val) p.1 + morseQuad (S.critIdx p.1).1 5 y)
    (hRp_pos : ∀ p, 0 < R_p p)
    (hRp_tgt : ∀ p, Metric.closedBall (0 : Euc5) (R_p p) ⊆ (φ_p p).target)
    (hXg_morse : ∀ p, ∀ y ∈ Metric.closedBall (0 : Euc5) (R_p p / 2),
      chartVec (φ_p p) X_glob.toFun y = morseGradVec (S.critIdx p.1).1 5 y)
    {Φ_N : ℝ → CappedInterior U → CappedInterior U}
    (hΦ0 : ∀ w, Φ_N 0 w = w) (hΦ_cont : Continuous (Function.uncurry Φ_N))
    (hΦ_curve : ∀ w, X_N.IsIntegralCurve (fun t => Φ_N t w) Set.univ)
    (hΦ_deriv : ∀ t w, HasDerivAt (fun τ => (S.F_self ∘ Subtype.val) (Φ_N τ w))
      (X_N.lieDeriv (S.F_self ∘ Subtype.val) (Φ_N t w)) t)
    (hg_mono : ∀ w, Monotone (fun τ => (S.F_self ∘ Subtype.val) (Φ_N τ w)))
    (haN_lt : aN < 5 / 2)
    {z : CappedInterior U} (hz_a : aN ≤ (S.F_self ∘ Subtype.val) z) (hz_lt : (S.F_self ∘ Subtype.val) z < 5 / 2)
    (hstay_KN : (∀ t : ℝ, 0 ≤ t → (S.F_self ∘ Subtype.val) (Φ_N t z) < 5 / 2) →
      ∀ t : ℝ, 0 ≤ t → Φ_N t z ∈ K_N) :
    (∃ t : ℝ, 0 < t ∧ (S.F_self ∘ Subtype.val) (Φ_N t z) = 5 / 2) ∨
    (∃ (p : {p : CappedInterior U // IsCriticalPt 5 (S.F_self ∘ Subtype.val) p})
      (M : ℕ) (u : Euc (S.critIdx p.1).1),
      (S.critIdx p.1).1 ≤ 2 ∧ ‖u‖ ≤ R_p p / 2 ∧
      Φ_N (M : ℝ) z = (φ_p p).symm (negEucEmb (S.critIdx p.1).1 u)) := by
  classical
  let g : CappedInterior U → ℝ := S.F_self ∘ Subtype.val
  have hg : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g := S.F_self_smooth_int
  by_cases hhit : ∃ t : ℝ, 0 < t ∧ 5 / 2 ≤ g (Φ_N t z)
  · left
    obtain ⟨T, hT_pos, hT_ge⟩ := hhit
    have hcont : ContinuousOn (fun τ => g (Φ_N τ z)) (Set.Icc 0 T) :=
      (hg.continuous.comp (hΦ_cont.comp (continuous_id.prodMk continuous_const))).continuousOn
    obtain ⟨t, htIcc, hteq⟩ := intermediate_value_Icc hT_pos.le hcont
      (by rw [hΦ0 z]; exact ⟨hz_lt.le, hT_ge⟩)
    exact ⟨t, lt_of_le_of_ne htIcc.1 fun h0 => by
      dsimp only at hteq; rw [← h0, hΦ0 z] at hteq
      change S.F_self z.1 = 5 / 2 at hteq; change S.F_self z.1 < 5 / 2 at hz_lt; linarith, hteq⟩
  · right
    push Not at hhit
    have hall_lt : ∀ t : ℝ, 0 ≤ t → g (Φ_N t z) < 5 / 2 := fun t ht => by
      rcases eq_or_lt_of_le ht with rfl | htp
      · rwa [hΦ0 z]
      · exact hhit t htp
    have hall_KN : ∀ t : ℝ, 0 ≤ t → Φ_N t z ∈ K_N := hstay_KN hall_lt
    let CritN_set : Set (CappedInterior U) := {p | IsCriticalPt 5 g p ∧ p ∈ K_N}
    have hCritN_fin : CritN_set.Finite :=
      (S.crit_in_sublevel_finite (2 * N + 4)).subset fun p hp => ⟨hp.1, hKN_r p hp.2⟩
    let CritN_fin : Finset (CappedInterior U) := hCritN_fin.toFinset
    let V4 : {p : CappedInterior U // IsCriticalPt 5 g p} → Set (CappedInterior U) :=
      fun p => (φ_p p).symm '' Metric.ball (0 : Euc5) (R_p p / 4)
    have hV4_open : ∀ p, IsOpen (V4 p) := fun p => by
      have hsub : Metric.ball (0 : Euc5) (R_p p / 4) ⊆ (φ_p p).target :=
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith [hRp_pos p]))).trans (hRp_tgt p)
      have hEq : V4 p = (φ_p p).source ∩ (φ_p p) ⁻¹' Metric.ball (0 : Euc5) (R_p p / 4) := by
        ext w; constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨(φ_p p).map_target (hsub hy), by simpa [(φ_p p).right_inv (hsub hy)] using hy⟩
        · rintro ⟨hw, hball⟩; exact ⟨φ_p p w, hball, (φ_p p).left_inv hw⟩
      rw [hEq]; exact (φ_p p).continuousOn.isOpen_inter_preimage (φ_p p).open_source Metric.isOpen_ball
    let K_out : Set (CappedInterior U) :=
      K_N \ ⋃ (p : {p : CappedInterior U // IsCriticalPt 5 g p}) (_ : p.1 ∈ CritN_fin), V4 p
    have hKout_cpt : IsCompact K_out :=
      hKN_cpt.diff (isOpen_iUnion fun p => isOpen_iUnion fun _ => hV4_open p)
    have hKout_pos : ∀ w ∈ K_out, 0 < X_glob.lieDeriv g w := fun w hw =>
      (hXg_pos w).mpr fun hcrit => hw.2 <|
        Set.mem_iUnion.mpr ⟨⟨w, hcrit⟩, Set.mem_iUnion.mpr ⟨(Set.Finite.mem_toFinset hCritN_fin).mpr ⟨hcrit, hw.1⟩,
          ⟨0, Metric.mem_ball_self (by linarith [hRp_pos ⟨w, hcrit⟩]), by
            rw [← hφp_zero ⟨w, hcrit⟩, (φ_p ⟨w, hcrit⟩).left_inv (hφp_src ⟨w, hcrit⟩)]⟩⟩⟩
    have hvisit_V4 : ∀ T : ℝ, 0 ≤ T →
        ∃ t ≥ T, ∃ p : {p : CappedInterior U // IsCriticalPt 5 g p},
          p.1 ∈ CritN_fin ∧ Φ_N t z ∈ V4 p := by
      intro T hT
      by_contra hall_out; push Not at hall_out
      have hne : K_out.Nonempty := ⟨Φ_N T z, hall_KN T hT, fun hmem => by
        obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hmem
        obtain ⟨hpfin, hpV⟩ := Set.mem_iUnion.mp hp
        exact hall_out T le_rfl p hpfin hpV⟩
      obtain ⟨w0, hw0, hw0_min⟩ := hKout_cpt.exists_isMinOn hne (X_glob.contMDiff_lieDeriv hg).continuous.continuousOn
      let c0 : ℝ := X_glob.lieDeriv g w0
      have hc0_pos : 0 < c0 := hKout_pos w0 hw0
      let T2 : ℝ := T + (5 / 2 - aN + 1) / c0
      have hT2_gt : T < T2 := by
        dsimp only [T2]; linarith [div_pos (by linarith : 0 < 5 / 2 - aN + 1) hc0_pos]
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ => g (Φ_N τ z))
        (fun τ => X_N.lieDeriv g (Φ_N τ z)) hT2_gt
        (hg.continuous.comp (hΦ_cont.comp (continuous_id.prodMk continuous_const))).continuousOn
        (fun s _ => hΦ_deriv s z)
      have hc_out : Φ_N c z ∈ K_out := ⟨hall_KN c (hT.trans hc.1.le), fun hmem => by
        obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hmem
        obtain ⟨hpfin, hpV⟩ := Set.mem_iUnion.mp hp
        exact hall_out c hc.1.le p hpfin hpV⟩
      have hc_ge : c0 ≤ X_N.lieDeriv g (Φ_N c z) := by
        change c0 ≤ mfderivReal 5 g (Φ_N c z) (X_N.toFun (Φ_N c z))
        rw [hXN_eq _ (hKN_WN hc_out.1)]; exact hw0_min hc_out
      have hpos_dt : 0 < T2 - T := sub_pos.mpr hT2_gt
      have hmul : X_N.lieDeriv g (Φ_N c z) * (T2 - T) = g (Φ_N T2 z) - g (Φ_N T z) := by
        rw [hslope, div_mul_cancel₀ _ hpos_dt.ne']
      have hmul_eq : c0 * (T2 - T) = 5 / 2 - aN + 1 := by dsimp only [T2]; field_simp [hc0_pos.ne']; ring
      have hgt : aN ≤ g (Φ_N T z) := by
        have h1 : g (Φ_N 0 z) ≤ g (Φ_N T z) := hg_mono z hT
        rw [hΦ0] at h1; exact le_trans hz_a h1
      have hdiff_ge : c0 * (T2 - T) ≤ g (Φ_N T2 z) - g (Φ_N T z) := by nlinarith
      linarith [hall_lt T2 (hT.trans hT2_gt.le)]
    obtain ⟨_, _, p_init, hp_init_fin, _⟩ := hvisit_V4 0 le_rfl
    have hCrit_ne : CritN_fin.Nonempty := ⟨p_init.1, hp_init_fin⟩
    let r_min : ℝ := CritN_fin.inf' hCrit_ne fun q =>
      if hq : IsCriticalPt 5 g q then (R_p ⟨q, hq⟩ / 4) ^ 2 else 1
    have hrmin_pos : 0 < r_min := (Finset.lt_inf'_iff hCrit_ne).mpr fun q _ => by
      split_ifs with hq
      · exact sq_pos_of_pos (by linarith [hRp_pos ⟨q, hq⟩])
      · exact zero_lt_one
    have htrap_ball : ∃ (p : {p : CappedInterior U // IsCriticalPt 5 g p}) (T₀ : ℝ),
        0 ≤ T₀ ∧ ∀ t ≥ T₀, Φ_N t z ∈ (φ_p p).symm '' Metric.closedBall (0 : Euc5) (R_p p / 2) := by
      by_contra hno_trap; push Not at hno_trap
      have hstep : ∀ k : ℕ, ∃ t : ℝ, 0 ≤ t ∧ aN + (k : ℝ) * r_min ≤ g (Φ_N t z) := by
        intro k
        induction k with
        | zero => exact ⟨0, le_rfl, by rw [Nat.cast_zero, zero_mul, add_zero, hΦ0]; exact hz_a⟩
        | succ k ih =>
          obtain ⟨tk, htk0, hgk⟩ := ih
          obtain ⟨t1, ht1_ge, p, hp_fin, ht1_V4⟩ := hvisit_V4 tk htk0
          obtain ⟨t2, ht2_ge, ht2_out⟩ := hno_trap p t1 (htk0.trans ht1_ge)
          have ht12 : t1 < t2 := lt_of_le_of_ne ht2_ge fun heq =>
            ht2_out (heq ▸ Set.image_mono (Metric.ball_subset_closedBall.trans
              (Metric.closedBall_subset_closedBall (by linarith [hRp_pos p]))) ht1_V4)
          have hjump : (R_p p / 4) ^ 2 ≤ g (Φ_N t2 z) - g (Φ_N t1 z) :=
            morse_annulus_jump_fwd hg (hΦ_cont.comp (continuous_id.prodMk continuous_const))
              (hΦ_curve z) (fun s => hΦ_deriv s z) (hg_mono z) (hRp_pos p) (hφp_sm p) (hφps_sm p)
              (hRp_tgt p) (hφp_quad p) ht12 (fun s hs y hy hyEq => by
                dsimp only [Function.comp_def, Function.uncurry, id] at hyEq
                have h1 : chartVec (φ_p p) X_N.toFun y = chartVec (φ_p p) X_glob.toFun y := by
                  unfold chartVec
                  rw [hyEq, hXN_eq _ (hKN_WN (hall_KN s ((htk0.trans ht1_ge).trans hs.1)))]
                rw [h1]; exact hXg_morse p y hy) ht1_V4 ht2_out
          have hr_le : r_min ≤ (R_p p / 4) ^ 2 := by
            have hinf := Finset.inf'_le (fun q => if hq : IsCriticalPt 5 g q then (R_p ⟨q, hq⟩ / 4) ^ 2 else 1) hp_fin
            simpa [p.2] using hinf
          refine ⟨t2, (htk0.trans ht1_ge).trans ht12.le, ?_⟩
          rw [Nat.cast_succ, add_mul, one_mul]; linarith [hg_mono z ht1_ge]
      obtain ⟨K_big, hK_big⟩ := exists_nat_gt ((5 / 2 - aN) / r_min)
      obtain ⟨tK, htK0, hgK⟩ := hstep K_big
      linarith [(div_lt_iff₀ hrmin_pos).mp hK_big, hall_lt tK htK0]
    obtain ⟨p, T₀, hT₀, hstay⟩ := htrap_ball
    let M : ℕ := Nat.ceil T₀
    have hM_ge : T₀ ≤ (M : ℝ) := Nat.le_ceil T₀
    have hstayM : ∀ t : ℝ, 0 ≤ t →
        Φ_N ((M : ℝ) + t) z ∈ (φ_p p).symm '' Metric.closedBall (0 : Euc5) (R_p p / 2) :=
      fun t ht => hstay ((M : ℝ) + t) (by linarith)
    let y : ℝ → Euc5 := fun t => φ_p p (Φ_N ((M : ℝ) + t) z)
    have hB2_tgt : Metric.closedBall (0 : Euc5) (R_p p / 2) ⊆ (φ_p p).target :=
      (Metric.closedBall_subset_closedBall (by linarith [hRp_pos p])).trans (hRp_tgt p)
    have hy_cb : ∀ t : ℝ, 0 ≤ t → y t ∈ Metric.closedBall (0 : Euc5) (R_p p / 2) ∧
        Φ_N ((M : ℝ) + t) z ∈ (φ_p p).source := fun t ht => by
      obtain ⟨v, hv, hvEq⟩ := hstayM t ht
      have hsrc := hvEq ▸ (φ_p p).map_target (hB2_tgt hv)
      have hyv : y t = v := by dsimp only [y]; rw [← hvEq, (φ_p p).right_inv (hB2_tgt hv)]
      exact ⟨hyv.symm ▸ hv, hsrc⟩
    have hφp_max : φ_p p ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U) :=
      mem_maximalAtlas_of_contMDiffOn (φ_p p) (hφp_sm p) (hφps_sm p)
    have hy_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt y (morseGradVec (S.critIdx p.1).1 5 (y t)) t := by
      intro t ht
      have hcb := hy_cb t ht
      have hcurve := (hΦ_curve z).2 ((M : ℝ) + t) (Set.mem_univ _) (φ_p p) hφp_max hcb.2
      have hadd : HasDerivAt (fun τ : ℝ => (M : ℝ) + τ) 1 t := (hasDerivAt_id t).const_add (M : ℝ)
      have hcomp := HasDerivAt.scomp t hcurve hadd
      have hKN_pt := hall_KN ((M : ℝ) + t) (by linarith [Nat.cast_nonneg (α := ℝ) M])
      have hch : chartVec (φ_p p) X_N.toFun (y t) = morseGradVec (S.critIdx p.1).1 5 (y t) := by
        have h1 : chartVec (φ_p p) X_N.toFun (y t) = chartVec (φ_p p) X_glob.toFun (y t) := by
          unfold chartVec; rw [(φ_p p).left_inv hcb.2, hXN_eq _ (hKN_WN hKN_pt)]
        rw [h1]; exact hXg_morse p (y t) hcb.1
      simpa [y, Function.comp_def, hch] using hcomp
    have hpos_zero := morse_bounded_forward_pos_eq_zero hy_deriv
      (fun t ht => mem_closedBall_zero_iff.mp (hy_cb t ht).1)
    have hdecay := morse_bounded_forward_decay hy_deriv
      (fun t ht => mem_closedBall_zero_iff.mp (hy_cb t ht).1)
    have hidx_le2 : (S.critIdx p.1).1 ≤ 2 := by
      have hgp_le : g p.1 ≤ 5 / 2 := by
        by_contra hgt; push Not at hgt
        let ε : ℝ := g p.1 - 5 / 2
        have hε : 0 < ε := sub_pos.mpr hgt
        let T_big : ℝ := max 0 (Real.log ((‖y 0‖ ^ 2 + 1) / ε)) + 1
        have hTbig_nn : 0 ≤ T_big := by
          dsimp only [T_big]; linarith [le_max_left (0 : ℝ) (Real.log ((‖y 0‖ ^ 2 + 1) / ε))]
        have hnorm_sq_lt : ‖y T_big‖ ^ 2 < ε := by
          rw [hdecay T_big hTbig_nn, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
          have h1 : Real.exp (-T_big) ^ 2 ≤ Real.exp (-T_big) := by
            have hle1 : Real.exp (-T_big) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            nlinarith [Real.exp_pos (-T_big)]
          have hgt_e : (‖y 0‖ ^ 2 + 1) / ε < Real.exp T_big := by
            rw [← Real.exp_log (div_pos (by positivity) hε)]
            exact Real.exp_lt_exp.mpr (by dsimp only [T_big]; linarith [le_max_right (0 : ℝ) (Real.log ((‖y 0‖ ^ 2 + 1) / ε))])
          have hle_exp : Real.exp (-T_big) * (‖y 0‖ ^ 2 + 1) < ε := by
            rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos T_big)]
            have := (div_lt_iff₀ hε).mp hgt_e; linarith
          nlinarith [sq_nonneg ‖y 0‖, Real.exp_pos (-T_big)]
        have hcb_big := hy_cb T_big hTbig_nn
        have hquad_big := hφp_quad p (y T_big) (hB2_tgt hcb_big.1)
        rw [(φ_p p).left_inv hcb_big.2] at hquad_big
        change g (Φ_N ((M : ℝ) + T_big) z) = g p.1 + morseQuad (S.critIdx p.1).1 5 (y T_big) at hquad_big
        have hmq := morseQuad_eq_pos_sub_neg (S.critIdx p.1).1 5 (y T_big)
        have hsum := negNormSq_add_posNormSq (S.critIdx p.1).1 5 (y T_big)
        have hpos_nn : 0 ≤ posNormSq (S.critIdx p.1).1 5 (y T_big) := Finset.sum_nonneg fun _ _ => sq_nonneg _
        dsimp only [ε] at hnorm_sq_lt
        linarith [hall_lt ((M : ℝ) + T_big) (by linarith [Nat.cast_nonneg (α := ℝ) M]), hquad_big, hmq, hsum, hpos_nn]
      have hsi := (S.self_indexed p.1 p.2).1
      by_contra hgt; push Not at hgt
      have hge3 : (3 : ℝ) ≤ ((S.critIdx p.1).1 : ℝ) := by exact_mod_cast (by omega : 3 ≤ (S.critIdx p.1).1)
      change ((S.critIdx p.1).1 : ℝ) - 1 / 4 < g p.1 at hsi; linarith
    let u : Euc (S.critIdx p.1).1 := WithLp.toLp 2 fun j => y 0 ⟨j.1, by omega⟩
    have hu_emb : negEucEmb (S.critIdx p.1).1 u = y 0 := by
      ext i; unfold negEucEmb
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
      split_ifs with hi
      · rfl
      · exact (hpos_zero i (not_lt.mp hi)).symm
    have hu_norm : ‖u‖ ≤ R_p p / 2 := by
      rw [← negEucEmb_norm (by omega : (S.critIdx p.1).1 ≤ 5) u, hu_emb]
      exact mem_closedBall_zero_iff.mp (hy_cb 0 le_rfl).1
    refine ⟨p, M, u, hidx_le2, hu_norm, ?_⟩
    rw [hu_emb]
    have h0 := hy_cb 0 le_rfl; rw [add_zero] at h0
    have hy0 : y 0 = φ_p p (Φ_N (M : ℝ) z) := by simp [y]
    rw [hy0]; exact ((φ_p p).left_inv h0.2).symm

/-- Factored backward Morse-ball dichotomy for a single slab flow `Φ_N`! -/
private lemma morse_backward_dichotomy_slab
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {X_glob X_N : SmoothVectorField 5 (CappedInterior U)}
    {W_N K_N : Set (CappedInterior U)} {bN : ℝ} {N : ℕ}
    (hKN_cpt : IsCompact K_N) (hKN_WN : K_N ⊆ W_N)
    (hKN_r : ∀ w ∈ K_N, S.r_sm w.1 ≤ S.slabCut (2 * N + 4))
    (hXN_eq : ∀ w ∈ W_N, X_N.toFun w = X_glob.toFun w)
    (hXg_pos : ∀ w, 0 < X_glob.lieDeriv (S.F_self ∘ Subtype.val) w ↔ ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w)
    {φ_p : {p : CappedInterior U // IsCriticalPt 5 (S.F_self ∘ Subtype.val) p} →
      OpenPartialHomeomorph (CappedInterior U) Euc5}
    {R_p : {p : CappedInterior U // IsCriticalPt 5 (S.F_self ∘ Subtype.val) p} → ℝ}
    (hφp_src : ∀ p, p.1 ∈ (φ_p p).source) (hφp_zero : ∀ p, φ_p p p.1 = 0)
    (hφp_sm : ∀ p, ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (φ_p p) (φ_p p).source)
    (hφps_sm : ∀ p, ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (φ_p p).symm (φ_p p).target)
    (hφp_quad : ∀ p, ∀ y ∈ (φ_p p).target,
      (S.F_self ∘ Subtype.val) ((φ_p p).symm y) = (S.F_self ∘ Subtype.val) p.1 + morseQuad (S.critIdx p.1).1 5 y)
    (hRp_pos : ∀ p, 0 < R_p p)
    (hRp_tgt : ∀ p, Metric.closedBall (0 : Euc5) (R_p p) ⊆ (φ_p p).target)
    (hXg_morse : ∀ p, ∀ y ∈ Metric.closedBall (0 : Euc5) (R_p p / 2),
      chartVec (φ_p p) X_glob.toFun y = morseGradVec (S.critIdx p.1).1 5 y)
    {Φ_N : ℝ → CappedInterior U → CappedInterior U}
    (hΦ0 : ∀ w, Φ_N 0 w = w) (hΦ_cont : Continuous (Function.uncurry Φ_N))
    (hΦ_curve : ∀ w, X_N.IsIntegralCurve (fun t => Φ_N t w) Set.univ)
    (hΦ_deriv : ∀ t w, HasDerivAt (fun τ => (S.F_self ∘ Subtype.val) (Φ_N τ w))
      (X_N.lieDeriv (S.F_self ∘ Subtype.val) (Φ_N t w)) t)
    (hg_mono : ∀ w, Monotone (fun τ => (S.F_self ∘ Subtype.val) (Φ_N τ w)))
    (hbN_gt : 5 / 2 < bN)
    {z : CappedInterior U} (hz_gt : 5 / 2 < (S.F_self ∘ Subtype.val) z) (hz_b : (S.F_self ∘ Subtype.val) z ≤ bN)
    (hstay_KN : (∀ t : ℝ, t ≤ 0 → 5 / 2 < (S.F_self ∘ Subtype.val) (Φ_N t z)) →
      ∀ t : ℝ, t ≤ 0 → Φ_N t z ∈ K_N) :
    (∃ t : ℝ, t < 0 ∧ (S.F_self ∘ Subtype.val) (Φ_N t z) = 5 / 2) ∨
    (∃ (q : {p : CappedInterior U // IsCriticalPt 5 (S.F_self ∘ Subtype.val) p})
      (M : ℕ) (v : Euc (5 - (S.critIdx q.1).1)),
      5 - (S.critIdx q.1).1 ≤ 2 ∧ ‖v‖ ≤ R_p q / 2 ∧
      Φ_N (-(M : ℝ)) z = (φ_p q).symm (posEucEmb (S.critIdx q.1).1 v)) := by
  classical
  let g : CappedInterior U → ℝ := S.F_self ∘ Subtype.val
  have hg : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g := S.F_self_smooth_int
  by_cases hhit : ∃ t : ℝ, t < 0 ∧ g (Φ_N t z) ≤ 5 / 2
  · left
    obtain ⟨T, hT_neg, hT_le⟩ := hhit
    have hcont : ContinuousOn (fun τ => g (Φ_N τ z)) (Set.Icc T 0) :=
      (hg.continuous.comp (hΦ_cont.comp (continuous_id.prodMk continuous_const))).continuousOn
    obtain ⟨t, htIcc, hteq⟩ := intermediate_value_Icc hT_neg.le hcont
      (by rw [hΦ0 z]; exact ⟨hT_le, hz_gt.le⟩)
    exact ⟨t, lt_of_le_of_ne htIcc.2 fun h0 => by
      dsimp only at hteq; rw [h0, hΦ0 z] at hteq
      change S.F_self z.1 = 5 / 2 at hteq; change 5 / 2 < S.F_self z.1 at hz_gt; linarith, hteq⟩
  · right
    push Not at hhit
    have hall_gt : ∀ t : ℝ, t ≤ 0 → 5 / 2 < g (Φ_N t z) := fun t ht => by
      rcases eq_or_lt_of_le ht with rfl | htn
      · rwa [hΦ0 z]
      · exact hhit t htn
    have hall_KN : ∀ t : ℝ, t ≤ 0 → Φ_N t z ∈ K_N := hstay_KN hall_gt
    let CritN_set : Set (CappedInterior U) := {p | IsCriticalPt 5 g p ∧ p ∈ K_N}
    have hCritN_fin : CritN_set.Finite :=
      (S.crit_in_sublevel_finite (2 * N + 4)).subset fun p hp => ⟨hp.1, hKN_r p hp.2⟩
    let CritN_fin : Finset (CappedInterior U) := hCritN_fin.toFinset
    let V4 : {p : CappedInterior U // IsCriticalPt 5 g p} → Set (CappedInterior U) :=
      fun p => (φ_p p).symm '' Metric.ball (0 : Euc5) (R_p p / 4)
    have hV4_open : ∀ p, IsOpen (V4 p) := fun p => by
      have hsub : Metric.ball (0 : Euc5) (R_p p / 4) ⊆ (φ_p p).target :=
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith [hRp_pos p]))).trans (hRp_tgt p)
      have hEq : V4 p = (φ_p p).source ∩ (φ_p p) ⁻¹' Metric.ball (0 : Euc5) (R_p p / 4) := by
        ext w; constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨(φ_p p).map_target (hsub hy), by simpa [(φ_p p).right_inv (hsub hy)] using hy⟩
        · rintro ⟨hw, hball⟩; exact ⟨φ_p p w, hball, (φ_p p).left_inv hw⟩
      rw [hEq]; exact (φ_p p).continuousOn.isOpen_inter_preimage (φ_p p).open_source Metric.isOpen_ball
    let K_out : Set (CappedInterior U) :=
      K_N \ ⋃ (p : {p : CappedInterior U // IsCriticalPt 5 g p}) (_ : p.1 ∈ CritN_fin), V4 p
    have hKout_cpt : IsCompact K_out :=
      hKN_cpt.diff (isOpen_iUnion fun p => isOpen_iUnion fun _ => hV4_open p)
    have hKout_pos : ∀ w ∈ K_out, 0 < X_glob.lieDeriv g w := fun w hw =>
      (hXg_pos w).mpr fun hcrit => hw.2 <|
        Set.mem_iUnion.mpr ⟨⟨w, hcrit⟩, Set.mem_iUnion.mpr ⟨(Set.Finite.mem_toFinset hCritN_fin).mpr ⟨hcrit, hw.1⟩,
          ⟨0, Metric.mem_ball_self (by linarith [hRp_pos ⟨w, hcrit⟩]), by
            rw [← hφp_zero ⟨w, hcrit⟩, (φ_p ⟨w, hcrit⟩).left_inv (hφp_src ⟨w, hcrit⟩)]⟩⟩⟩
    have hvisit_V4 : ∀ T : ℝ, T ≤ 0 →
        ∃ t ≤ T, ∃ q : {p : CappedInterior U // IsCriticalPt 5 g p},
          q.1 ∈ CritN_fin ∧ Φ_N t z ∈ V4 q := by
      intro T hT
      by_contra hall_out; push Not at hall_out
      have hne : K_out.Nonempty := ⟨Φ_N T z, hall_KN T hT, fun hmem => by
        obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hmem
        obtain ⟨hqfin, hqV⟩ := Set.mem_iUnion.mp hq
        exact hall_out T le_rfl q hqfin hqV⟩
      obtain ⟨w0, hw0, hw0_min⟩ := hKout_cpt.exists_isMinOn hne (X_glob.contMDiff_lieDeriv hg).continuous.continuousOn
      let c0 : ℝ := X_glob.lieDeriv g w0
      have hc0_pos : 0 < c0 := hKout_pos w0 hw0
      let T2 : ℝ := T - (bN - 5 / 2 + 1) / c0
      have hT2_lt : T2 < T := by
        dsimp only [T2]; linarith [div_pos (by linarith : 0 < bN - 5 / 2 + 1) hc0_pos]
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ => g (Φ_N τ z))
        (fun τ => X_N.lieDeriv g (Φ_N τ z)) hT2_lt
        (hg.continuous.comp (hΦ_cont.comp (continuous_id.prodMk continuous_const))).continuousOn
        (fun s _ => hΦ_deriv s z)
      have hc_out : Φ_N c z ∈ K_out := ⟨hall_KN c (hc.2.le.trans hT), fun hmem => by
        obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hmem
        obtain ⟨hqfin, hqV⟩ := Set.mem_iUnion.mp hq
        exact hall_out c hc.2.le q hqfin hqV⟩
      have hc_ge : c0 ≤ X_N.lieDeriv g (Φ_N c z) := by
        change c0 ≤ mfderivReal 5 g (Φ_N c z) (X_N.toFun (Φ_N c z))
        rw [hXN_eq _ (hKN_WN hc_out.1)]; exact hw0_min hc_out
      have hpos_dt : 0 < T - T2 := sub_pos.mpr hT2_lt
      have hmul : X_N.lieDeriv g (Φ_N c z) * (T - T2) = g (Φ_N T z) - g (Φ_N T2 z) := by
        rw [hslope, div_mul_cancel₀ _ hpos_dt.ne']
      have hmul_eq : c0 * (T - T2) = bN - 5 / 2 + 1 := by dsimp only [T2]; field_simp [hc0_pos.ne']; ring
      have hle_b : g (Φ_N T z) ≤ bN := (hg_mono z hT).trans (by simpa [hΦ0] using hz_b)
      have hdiff_ge : c0 * (T - T2) ≤ g (Φ_N T z) - g (Φ_N T2 z) := by nlinarith
      linarith [hall_gt T2 (hT2_lt.le.trans hT)]
    obtain ⟨_, _, q_init, hq_init_fin, _⟩ := hvisit_V4 0 le_rfl
    have hCrit_ne : CritN_fin.Nonempty := ⟨q_init.1, hq_init_fin⟩
    let r_min : ℝ := CritN_fin.inf' hCrit_ne fun q =>
      if hq : IsCriticalPt 5 g q then (R_p ⟨q, hq⟩ / 4) ^ 2 else 1
    have hrmin_pos : 0 < r_min := (Finset.lt_inf'_iff hCrit_ne).mpr fun q _ => by
      split_ifs with hq
      · exact sq_pos_of_pos (by linarith [hRp_pos ⟨q, hq⟩])
      · exact zero_lt_one
    have htrap_ball : ∃ (q : {p : CappedInterior U // IsCriticalPt 5 g p}) (T₀ : ℝ),
        T₀ ≤ 0 ∧ ∀ t ≤ T₀, Φ_N t z ∈ (φ_p q).symm '' Metric.closedBall (0 : Euc5) (R_p q / 2) := by
      by_contra hno_trap; push Not at hno_trap
      have hstep : ∀ k : ℕ, ∃ t : ℝ, t ≤ 0 ∧ g (Φ_N t z) ≤ bN - (k : ℝ) * r_min := by
        intro k
        induction k with
        | zero => exact ⟨0, le_rfl, by rw [Nat.cast_zero, zero_mul, sub_zero, hΦ0]; exact hz_b⟩
        | succ k ih =>
          obtain ⟨tk, htk0, hgk⟩ := ih
          obtain ⟨t1, ht1_le, q, hq_fin, ht1_V4⟩ := hvisit_V4 tk htk0
          obtain ⟨t2, ht2_le, ht2_out⟩ := hno_trap q t1 (ht1_le.trans htk0)
          have ht21 : t2 < t1 := lt_of_le_of_ne ht2_le fun heq =>
            ht2_out (heq ▸ Set.image_mono (Metric.ball_subset_closedBall.trans
              (Metric.closedBall_subset_closedBall (by linarith [hRp_pos q]))) ht1_V4)
          have hjump : (R_p q / 4) ^ 2 ≤ g (Φ_N t1 z) - g (Φ_N t2 z) :=
            morse_annulus_jump_bwd hg (hΦ_cont.comp (continuous_id.prodMk continuous_const))
              (hΦ_curve z) (fun s => hΦ_deriv s z) (hg_mono z) (hRp_pos q) (hφp_sm q) (hφps_sm q)
              (hRp_tgt q) (hφp_quad q) ht21 (fun s hs y hy hyEq => by
                dsimp only [Function.comp_def, Function.uncurry, id] at hyEq
                have h1 : chartVec (φ_p q) X_N.toFun y = chartVec (φ_p q) X_glob.toFun y := by
                  unfold chartVec
                  rw [hyEq, hXN_eq _ (hKN_WN (hall_KN s (hs.2.trans (ht1_le.trans htk0))))]
                rw [h1]; exact hXg_morse q y hy) ht1_V4 ht2_out
          have hr_le : r_min ≤ (R_p q / 4) ^ 2 := by
            have hinf := Finset.inf'_le (fun q => if hq : IsCriticalPt 5 g q then (R_p ⟨q, hq⟩ / 4) ^ 2 else 1) hq_fin
            simpa [q.2] using hinf
          refine ⟨t2, ht21.le.trans (ht1_le.trans htk0), ?_⟩
          rw [Nat.cast_succ, add_mul, one_mul]; linarith [hg_mono z ht1_le]
      obtain ⟨K_big, hK_big⟩ := exists_nat_gt ((bN - 5 / 2) / r_min)
      obtain ⟨tK, htK0, hgK⟩ := hstep K_big
      linarith [(div_lt_iff₀ hrmin_pos).mp hK_big, hall_gt tK htK0]
    obtain ⟨q, T₀, hT₀, hstay⟩ := htrap_ball
    let M : ℕ := Nat.ceil (-T₀)
    have hM_le : -(M : ℝ) ≤ T₀ := by linarith [Nat.le_ceil (-T₀)]
    have hstayM : ∀ t : ℝ, t ≤ 0 →
        Φ_N (-(M : ℝ) + t) z ∈ (φ_p q).symm '' Metric.closedBall (0 : Euc5) (R_p q / 2) :=
      fun t ht => hstay (-(M : ℝ) + t) (by linarith)
    let y : ℝ → Euc5 := fun t => φ_p q (Φ_N (-(M : ℝ) + t) z)
    have hB2_tgt : Metric.closedBall (0 : Euc5) (R_p q / 2) ⊆ (φ_p q).target :=
      (Metric.closedBall_subset_closedBall (by linarith [hRp_pos q])).trans (hRp_tgt q)
    have hy_cb : ∀ t : ℝ, t ≤ 0 → y t ∈ Metric.closedBall (0 : Euc5) (R_p q / 2) ∧
        Φ_N (-(M : ℝ) + t) z ∈ (φ_p q).source := fun t ht => by
      obtain ⟨v, hv, hvEq⟩ := hstayM t ht
      have hsrc := hvEq ▸ (φ_p q).map_target (hB2_tgt hv)
      have hyv : y t = v := by dsimp only [y]; rw [← hvEq, (φ_p q).right_inv (hB2_tgt hv)]
      exact ⟨hyv.symm ▸ hv, hsrc⟩
    have hφq_max : φ_p q ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U) :=
      mem_maximalAtlas_of_contMDiffOn (φ_p q) (hφp_sm q) (hφps_sm q)
    have hy_deriv : ∀ t : ℝ, t ≤ 0 → HasDerivAt y (morseGradVec (S.critIdx q.1).1 5 (y t)) t := by
      intro t ht
      have hcb := hy_cb t ht
      have hcurve := (hΦ_curve z).2 (-(M : ℝ) + t) (Set.mem_univ _) (φ_p q) hφq_max hcb.2
      have hadd : HasDerivAt (fun τ : ℝ => -(M : ℝ) + τ) 1 t := (hasDerivAt_id t).const_add (-(M : ℝ))
      have hcomp := HasDerivAt.scomp t hcurve hadd
      have hKN_pt := hall_KN (-(M : ℝ) + t) (by linarith [Nat.cast_nonneg (α := ℝ) M])
      have hch : chartVec (φ_p q) X_N.toFun (y t) = morseGradVec (S.critIdx q.1).1 5 (y t) := by
        have h1 : chartVec (φ_p q) X_N.toFun (y t) = chartVec (φ_p q) X_glob.toFun (y t) := by
          unfold chartVec; rw [(φ_p q).left_inv hcb.2, hXN_eq _ (hKN_WN hKN_pt)]
        rw [h1]; exact hXg_morse q (y t) hcb.1
      simpa [y, Function.comp_def, hch] using hcomp
    have hneg_zero := morse_bounded_backward_neg_eq_zero hy_deriv
      (fun t ht => mem_closedBall_zero_iff.mp (hy_cb t ht).1)
    have hdecay := morse_bounded_backward_decay hy_deriv
      (fun t ht => mem_closedBall_zero_iff.mp (hy_cb t ht).1)
    have hidx_ge3 : 5 - (S.critIdx q.1).1 ≤ 2 := by
      have hgq_ge : 5 / 2 ≤ g q.1 := by
        by_contra hlt; push Not at hlt
        let ε : ℝ := 5 / 2 - g q.1
        have hε : 0 < ε := sub_pos.mpr hlt
        let T_big : ℝ := max 0 (Real.log ((‖y 0‖ ^ 2 + 1) / ε)) + 1
        have hTbig_nn : 0 ≤ T_big := by
          dsimp only [T_big]; linarith [le_max_left (0 : ℝ) (Real.log ((‖y 0‖ ^ 2 + 1) / ε))]
        have hnorm_sq_lt : ‖y (-T_big)‖ ^ 2 < ε := by
          rw [hdecay (-T_big) (by linarith), norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
          have h1 : Real.exp (-T_big) ^ 2 ≤ Real.exp (-T_big) := by
            have hle1 : Real.exp (-T_big) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            nlinarith [Real.exp_pos (-T_big)]
          have hgt_e : (‖y 0‖ ^ 2 + 1) / ε < Real.exp T_big := by
            rw [← Real.exp_log (div_pos (by positivity) hε)]
            exact Real.exp_lt_exp.mpr (by dsimp only [T_big]; linarith [le_max_right (0 : ℝ) (Real.log ((‖y 0‖ ^ 2 + 1) / ε))])
          have hle_exp : Real.exp (-T_big) * (‖y 0‖ ^ 2 + 1) < ε := by
            rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos T_big)]
            have := (div_lt_iff₀ hε).mp hgt_e; linarith
          nlinarith [sq_nonneg ‖y 0‖, Real.exp_pos (-T_big)]
        have hcb_big := hy_cb (-T_big) (by linarith)
        have hquad_big := hφp_quad q (y (-T_big)) (hB2_tgt hcb_big.1)
        rw [(φ_p q).left_inv hcb_big.2] at hquad_big
        change g (Φ_N (-(M : ℝ) + -T_big) z) = g q.1 + morseQuad (S.critIdx q.1).1 5 (y (-T_big)) at hquad_big
        have hmq := morseQuad_eq_pos_sub_neg (S.critIdx q.1).1 5 (y (-T_big))
        have hsum := negNormSq_add_posNormSq (S.critIdx q.1).1 5 (y (-T_big))
        have hneg_nn : 0 ≤ negNormSq (S.critIdx q.1).1 5 (y (-T_big)) := Finset.sum_nonneg fun _ _ => sq_nonneg _
        dsimp only [ε] at hnorm_sq_lt
        linarith [hall_gt (-(M : ℝ) + -T_big) (by linarith [Nat.cast_nonneg (α := ℝ) M]), hquad_big, hmq, hsum, hneg_nn]
      have hsi := (S.self_indexed q.1 q.2).2
      by_contra hgt; push Not at hgt
      have hle2 : ((S.critIdx q.1).1 : ℝ) ≤ 2 := by exact_mod_cast (by omega : (S.critIdx q.1).1 ≤ 2)
      change g q.1 < ((S.critIdx q.1).1 : ℝ) + 1 / 4 at hsi; linarith
    let v : Euc (5 - (S.critIdx q.1).1) := WithLp.toLp 2 fun j => y 0 ⟨(S.critIdx q.1).1 + j.1, by omega⟩
    have hv_emb : posEucEmb (S.critIdx q.1).1 v = y 0 := by
      ext i; unfold posEucEmb
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
      split_ifs with hi
      · exact (hneg_zero i hi).symm
      · dsimp only [v]
        exact congrArg (fun j : Fin 5 => y 0 j) (Fin.ext (by dsimp; omega))
    have hv_norm : ‖v‖ ≤ R_p q / 2 := by
      rw [← posEucEmb_norm (by omega : (S.critIdx q.1).1 ≤ 5) v, hv_emb]
      exact mem_closedBall_zero_iff.mp (hy_cb 0 le_rfl).1
    refine ⟨q, M, v, hidx_ge3, hv_norm, ?_⟩
    rw [hv_emb]
    have h0 := hy_cb 0 le_rfl; rw [add_zero] at h0
    have hy0 : y 0 = φ_p q (Φ_N (-(M : ℝ)) z) := by simp [y]
    rw [hy0]; exact ((φ_p q).left_inv h0.2).symm

/-- **MAIN THEOREM — UNCONDITIONAL WALL-TRAPPED GRADIENT PROJECTION `CappedInterior U \ Z → M_{5/2}`**:
On EVERY `S : WallTrappedSelfIndexedStructure hU D eU δ`, constructs:
1. A CLOSED subset `Z : Set (CappedInterior U)` disjoint from `S.intermediateLevel 2`,
2. A countable `MDifferentiableOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc5))` cover of `Z` (definitionally equal to
   `IsSmooth2DTrace5D Z`!), AND
3. A globally CONTINUOUS projection `π : {w : CappedInterior U // w ∉ Z} → S.intermediateLevel 2`
   fixing `S.intermediateLevel 2` pointwise with uniform control displacement
   `dist (S.Wctrl.r (π w).1.1) (S.Wctrl.r w.1.1) ≤ 5`! -/
theorem exists_wallTrapped_gradient_projection_middleLevel_5d
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) :
    ∃ (Z : Set (CappedInterior U)) (_ : IsClosed Z)
      (hZ_disj : ∀ x : S.intermediateLevel 2, x.1 ∉ Z)
      (π : {w : CappedInterior U // w ∉ Z} → S.intermediateLevel 2),
      (∃ (ι : Type) (_ : Countable ι) (s : ι → Set (Euc 2)) (φ : ι → Euc 2 → CappedInterior U),
        (∀ i, MDifferentiableOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc5)) (φ i) (s i)) ∧
        Z ⊆ ⋃ i : ι, φ i '' s i) ∧
      Continuous π ∧
      (∀ x : S.intermediateLevel 2, π ⟨x.1, hZ_disj x⟩ = x) ∧
      (∀ w : {w : CappedInterior U // w ∉ Z},
        dist (S.Wctrl.r (π w).1.1) (S.Wctrl.r w.1.1) ≤ 5) := by
  classical
  let g : CappedInterior U → ℝ := S.F_self ∘ Subtype.val
  have hg : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g := S.F_self_smooth_int
  have hr_int : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (S.r_sm ∘ Subtype.val : CappedInterior U → ℝ) :=
    S.r_sm_smooth_int
  obtain ⟨X_glob, φ_p, R_p, hXg_nn, hXg_pos, hXg_walls, hφp_src, hφp_zero, hφp_sm, hφps_sm,
    hφp_quad, hRp_pos, hRp_tgt, _, hXg_morse⟩ := exists_global_adapted_morse_vf_5d S
  have hIoo_int : ∀ w : CappedCylinder U, -(1 / 2 : ℝ) < S.F_self w → S.F_self w < 11 / 2 →
      w ∈ CappedInterior U := fun w hlo hhi => by
    by_contra hnot
    rcases w with ⟨⟨x, t⟩, hw⟩
    change ¬ (0 < (t : ℝ) ∧ (t : ℝ) < 1) at hnot
    by_cases ht0 : (t : ℝ) = 0
    · have hEq : (⟨(x, t), hw⟩ : CappedCylinder U) = cappedBottom U x :=
        Subtype.ext (Prod.ext rfl (Subtype.ext ht0))
      rw [hEq, S.F_self_bot x] at hlo; linarith
    · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      have ht1 : (t : ℝ) = 1 := le_antisymm t.2.2 (not_lt.mp fun hlt => hnot ⟨ht_pos, hlt⟩)
      have hxU : x ∈ U := by
        rcases hw with hlt | hUmem
        · have hlt' : (t : ℝ) < 1 := hlt; linarith
        · exact hUmem
      have hEq : (⟨(x, t), hw⟩ : CappedCylinder U) = cappedTop U ⟨x, hxU⟩ :=
        Subtype.ext (Prod.ext rfl (Subtype.ext ht1))
      rw [hEq, S.F_self_top ⟨x, hxU⟩] at hhi; linarith
  -- Slab-truncated flows `(X_N, W_N, Φ_N)`!
  let a_N : ℕ → ℝ := fun N => -(1 / 2 : ℝ) + 1 / ((N : ℝ) + 4)
  let b_N : ℕ → ℝ := fun N => (11 / 2 : ℝ) - 1 / ((N : ℝ) + 4)
  have haN_bounds : ∀ N : ℕ, -(1 / 2 : ℝ) < a_N N ∧ a_N N ≤ -(1 / 4 : ℝ) := fun N => by
    have hpos : (0 : ℝ) < (N : ℝ) + 4 := by positivity
    have hinv_le : 1 / ((N : ℝ) + 4) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) N])
    dsimp only [a_N]; exact ⟨by linarith [one_div_pos.mpr hpos], by linarith⟩
  have hbN_bounds : ∀ N : ℕ, (21 / 4 : ℝ) ≤ b_N N ∧ b_N N < (11 / 2 : ℝ) := fun N => by
    have hpos : (0 : ℝ) < (N : ℝ) + 4 := by positivity
    have hinv_le : 1 / ((N : ℝ) + 4) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) N])
    dsimp only [b_N]; exact ⟨by linarith, by linarith [one_div_pos.mpr hpos]⟩
  have haN_anti : ∀ {N₁ N₂ : ℕ}, N₁ ≤ N₂ → a_N N₂ ≤ a_N N₁ := fun {N₁ N₂} h => by
    dsimp only [a_N]
    have hle : (N₁ : ℝ) + 4 ≤ (N₂ : ℝ) + 4 := by exact_mod_cast Nat.add_le_add_right h 4
    linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (N₁ : ℝ) + 4) hle]
  have hbN_mono : ∀ {N₁ N₂ : ℕ}, N₁ ≤ N₂ → b_N N₁ ≤ b_N N₂ := fun {N₁ N₂} h => by
    dsimp only [b_N]
    have hle : (N₁ : ℝ) + 4 ≤ (N₂ : ℝ) + 4 := by exact_mod_cast Nat.add_le_add_right h 4
    linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (N₁ : ℝ) + 4) hle]
  let K_N : ℕ → Set (CappedInterior U) := fun N =>
    {w | S.r_sm w.1 ≤ S.slabCut (2 * N + 4) ∧ a_N N ≤ g w ∧ g w ≤ b_N N}
  have hKN_cpt : ∀ N : ℕ, IsCompact (K_N N) := fun N => by
    let K_cyl : Set (CappedCylinder U) :=
      S.r_sm ⁻¹' Set.Iic (S.slabCut (2 * N + 4)) ∩ {w | a_N N ≤ S.F_self w ∧ S.F_self w ≤ b_N N}
    have hKcyl_cpt : IsCompact K_cyl :=
      (S.sublevel_compact (2 * N + 4)).inter_right
        ((isClosed_le continuous_const S.F_self_continuous).inter
          (isClosed_le S.F_self_continuous continuous_const))
    have hsub : K_cyl ⊆ Set.range (Subtype.val : CappedInterior U → CappedCylinder U) := fun w hw =>
      ⟨⟨w, hIoo_int w (lt_of_lt_of_le (haN_bounds N).1 hw.2.1) (lt_of_le_of_lt hw.2.2 (hbN_bounds N).2)⟩, rfl⟩
    have hEq : (Subtype.val : CappedInterior U → CappedCylinder U) '' K_N N = K_cyl :=
      Set.image_preimage_eq_iff.mpr hsub
    exact (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr (by rwa [hEq])
  have hflow_N : ∀ N : ℕ,
      ∃ (X_N : SmoothVectorField 5 (CappedInterior U)) (W_N : Set (CappedInterior U))
        (Φ_N : ℝ → CappedInterior U → CappedInterior U),
        IsOpen W_N ∧ K_N N ⊆ W_N ∧
        (∀ w ∈ W_N, X_N.toFun w = X_glob.toFun w) ∧
        (∀ w, 0 ≤ X_N.lieDeriv g w) ∧
        (∀ w, Φ_N 0 w = w) ∧
        (∀ s t w, Φ_N s (Φ_N t w) = Φ_N (s + t) w) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ_N) ∧
        (∀ w, X_N.IsIntegralCurve (fun t => Φ_N t w) Set.univ) ∧
        (∀ (h : CappedInterior U → ℝ), ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ h →
          ∀ t w, HasDerivAt (fun τ => h (Φ_N τ w)) (X_N.lieDeriv h (Φ_N t w)) t) := by
    intro N
    obtain ⟨η, W_N, K_supp, hW_open, hKW, _, hKsupp_cpt, _, hη_sm, hη_rng, hη_one, hη_zero⟩ :=
      exists_smooth_bump_on_compact_in_open (n := 5) (hKN_cpt N) isOpen_univ (Set.subset_univ (K_N N))
    let X_N : SmoothVectorField 5 (CappedInterior U) := X_glob.smul η hη_sm
    have hXn_van : ∀ w ∉ K_supp, X_N.toFun w = 0 := fun w hw => by
      change η w • X_glob.toFun w = 0; rw [hη_zero w hw, zero_smul]
    obtain ⟨Φ_N, hΦ0, hΦ_add, _, hΦ_sm, hΦ_curve, hΦ_deriv⟩ :=
      X_N.exists_global_smooth_flow_compact_support hKsupp_cpt hXn_van
    refine ⟨X_N, W_N, Φ_N, hW_open, hKW,
      fun w hw => by change η w • X_glob.toFun w = X_glob.toFun w; rw [hη_one w hw, one_smul],
      fun w => by rw [SmoothVectorField.lieDeriv_smul]; exact mul_nonneg (hη_rng w).1 (hXg_nn w),
      hΦ0, hΦ_add, hΦ_sm, hΦ_curve, hΦ_deriv⟩
  choose X_N W_N Φ_N hWN_open hKN_WN hXN_eq hXN_nn hΦN0 hΦN_add hΦN_sm hΦN_curve hΦN_deriv using hflow_N
  have hΦN_cont : ∀ N, Continuous (Function.uncurry (Φ_N N)) := fun N => (hΦN_sm N).continuous
  have hg_mono : ∀ (N : ℕ) (z : CappedInterior U), Monotone (fun τ => g (Φ_N N τ z)) := fun N z =>
    monotone_of_hasDerivAt_nonneg (fun τ => hΦN_deriv N g hg τ z) (fun τ => hXN_nn N _)
  -- All 4 wall-trapping lemmas in 6 lines each via `barrier_lt_of_neg_deriv`!
  have hfwd_odd_wall : ∀ (N m : ℕ) (z : CappedInterior U) (t : ℝ),
      2 * m + 1 ≤ 2 * N + 4 → 0 ≤ t →
      S.r_sm z.1 < S.slabCut (2 * m + 1) → a_N N ≤ g z → g (Φ_N N t z) ≤ b_N N →
      ∀ τ ∈ Set.Icc 0 t, S.r_sm (Φ_N N τ z).1 < S.slabCut (2 * m + 1) := fun N m z t hm ht hz ha hb =>
    barrier_lt_of_neg_deriv ht
      (hr_int.continuous.comp ((hΦN_cont N).comp (continuous_id.prodMk continuous_const)))
      (by rwa [hΦN0]) fun s hs heq => by
        refine ⟨hΦN_deriv N (S.r_sm ∘ Subtype.val) hr_int s z, ?_⟩
        have hsK : Φ_N N s z ∈ K_N N :=
          ⟨heq.le.trans (S.slabCut_strictMono.monotone hm),
            ha.trans (by simpa [hΦN0] using hg_mono N z hs.1), (hg_mono N z hs.2).trans hb⟩
        change mfderivReal 5 (S.r_sm ∘ Subtype.val) (Φ_N N s z) ((X_N N).toFun (Φ_N N s z)) < 0
        rw [hXN_eq N _ (hKN_WN N hsK)]
        exact hXg_walls.2 m _ (by rw [heq, sub_self, abs_zero]; exact (S.δ_wall_bounds _).1.le)
  have hfwd_even_wall : ∀ (N m : ℕ) (z : CappedInterior U) (t : ℝ),
      2 * m ≤ 2 * N + 4 → 0 ≤ t →
      S.slabCut (2 * m) < S.r_sm z.1 → a_N N ≤ g z → g (Φ_N N t z) ≤ b_N N →
      ∀ τ ∈ Set.Icc 0 t, S.slabCut (2 * m) < S.r_sm (Φ_N N τ z).1 := fun N m z t hm ht hz ha hb τ hτ => by
    have h := barrier_lt_of_neg_deriv (f := fun s => -S.r_sm (Φ_N N s z).1)
      (f' := fun s => -(X_N N).lieDeriv (S.r_sm ∘ Subtype.val) (Φ_N N s z))
      (c := -S.slabCut (2 * m)) ht
      (hr_int.continuous.comp ((hΦN_cont N).comp (continuous_id.prodMk continuous_const))).neg
      (by rw [hΦN0]; linarith) fun s hs heq => by
        have heq' : S.r_sm (Φ_N N s z).1 = S.slabCut (2 * m) := by linarith
        refine ⟨(hΦN_deriv N (S.r_sm ∘ Subtype.val) hr_int s z).neg, ?_⟩
        have hsK : Φ_N N s z ∈ K_N N :=
          ⟨heq'.le.trans (S.slabCut_strictMono.monotone hm),
            ha.trans (by simpa [hΦN0] using hg_mono N z hs.1), (hg_mono N z hs.2).trans hb⟩
        have hpos : 0 < (X_N N).lieDeriv (S.r_sm ∘ Subtype.val) (Φ_N N s z) := by
          change 0 < mfderivReal 5 (S.r_sm ∘ Subtype.val) (Φ_N N s z) ((X_N N).toFun (Φ_N N s z))
          rw [hXN_eq N _ (hKN_WN N hsK)]
          exact hXg_walls.1 m _ (by rw [heq', sub_self, abs_zero]; exact (S.δ_wall_bounds _).1.le)
        linarith
    linarith [h τ hτ]
  have hbwd_even_wall : ∀ (N m : ℕ) (z : CappedInterior U) (t : ℝ),
      2 * m ≤ 2 * N + 4 → t ≤ 0 →
      S.r_sm z.1 < S.slabCut (2 * m) → a_N N ≤ g (Φ_N N t z) → g z ≤ b_N N →
      ∀ τ ∈ Set.Icc t 0, S.r_sm (Φ_N N τ z).1 < S.slabCut (2 * m) := fun N m z t hm ht hz ha hb τ hτ => by
    have h := barrier_lt_of_neg_deriv (f := fun s => S.r_sm (Φ_N N (-s) z).1)
      (f' := fun s => -(X_N N).lieDeriv (S.r_sm ∘ Subtype.val) (Φ_N N (-s) z))
      (c := S.slabCut (2 * m)) (by linarith : 0 ≤ -t)
      (hr_int.continuous.comp ((hΦN_cont N).comp (continuous_neg.prodMk continuous_const)))
      (by rwa [neg_zero, hΦN0]) fun s hs heq => by
        refine ⟨by simpa [Function.comp_def] using (hΦN_deriv N (S.r_sm ∘ Subtype.val) hr_int (-s) z).comp s (hasDerivAt_neg s), ?_⟩
        have hsK : Φ_N N (-s) z ∈ K_N N :=
          ⟨heq.le.trans (S.slabCut_strictMono.monotone hm),
            ha.trans (hg_mono N z (show t ≤ -s by linarith [hs.2])),
            (hg_mono N z (show -s ≤ 0 by linarith [hs.1])).trans (by simpa [hΦN0] using hb)⟩
        have hpos : 0 < (X_N N).lieDeriv (S.r_sm ∘ Subtype.val) (Φ_N N (-s) z) := by
          change 0 < mfderivReal 5 (S.r_sm ∘ Subtype.val) (Φ_N N (-s) z) ((X_N N).toFun (Φ_N N (-s) z))
          rw [hXN_eq N _ (hKN_WN N hsK)]
          exact hXg_walls.1 m _ (by rw [heq, sub_self, abs_zero]; exact (S.δ_wall_bounds _).1.le)
        linarith
    simpa using h (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hbwd_odd_wall : ∀ (N m : ℕ) (z : CappedInterior U) (t : ℝ),
      2 * m + 1 ≤ 2 * N + 4 → t ≤ 0 →
      S.slabCut (2 * m + 1) < S.r_sm z.1 → a_N N ≤ g (Φ_N N t z) → g z ≤ b_N N →
      ∀ τ ∈ Set.Icc t 0, S.slabCut (2 * m + 1) < S.r_sm (Φ_N N τ z).1 := fun N m z t hm ht hz ha hb τ hτ => by
    have h := barrier_lt_of_neg_deriv (f := fun s => -S.r_sm (Φ_N N (-s) z).1)
      (f' := fun s => (X_N N).lieDeriv (S.r_sm ∘ Subtype.val) (Φ_N N (-s) z))
      (c := -S.slabCut (2 * m + 1)) (by linarith : 0 ≤ -t)
      (hr_int.continuous.comp ((hΦN_cont N).comp (continuous_neg.prodMk continuous_const))).neg
      (by rw [neg_zero, hΦN0]; linarith) fun s hs heq => by
        have heq' : S.r_sm (Φ_N N (-s) z).1 = S.slabCut (2 * m + 1) := by linarith
        refine ⟨by
          have h1 := (hΦN_deriv N (S.r_sm ∘ Subtype.val) hr_int (-s) z).comp s (hasDerivAt_neg s)
          have h2 := (hasDerivAt_neg (S.r_sm (Φ_N N (-s) z).1)).comp s h1
          simpa [Function.comp_def] using h2, ?_⟩
        have hsK : Φ_N N (-s) z ∈ K_N N :=
          ⟨heq'.le.trans (S.slabCut_strictMono.monotone hm),
            ha.trans (hg_mono N z (show t ≤ -s by linarith [hs.2])),
            (hg_mono N z (show -s ≤ 0 by linarith [hs.1])).trans (by simpa [hΦN0] using hb)⟩
        change mfderivReal 5 (S.r_sm ∘ Subtype.val) (Φ_N N (-s) z) ((X_N N).toFun (Φ_N N (-s) z)) < 0
        rw [hXN_eq N _ (hKN_WN N hsK)]
        exact hXg_walls.2 m _ (by rw [heq', sub_self, abs_zero]; exact (S.δ_wall_bounds _).1.le)
    have hres := h (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    simp only [neg_neg] at hres; linarith
  -- Displacement bounds `≤ 5`!
  have hdisp_fwd : ∀ (N : ℕ) (z : CappedInterior U) (t : ℝ), 0 ≤ t →
      S.r_sm z.1 < S.slabCut (2 * N + 3) → a_N N ≤ g z → g (Φ_N N t z) ≤ b_N N →
      dist (S.Wctrl.r (Φ_N N t z).1) (S.Wctrl.r z.1) ≤ 5 := by
    intro N z t ht0 hz_lt ha_z hb_t
    have h2N3 : 2 * (N + 1) + 1 = 2 * N + 3 := by omega
    have hex_m : ∃ m : ℕ, S.r_sm z.1 < S.slabCut (2 * m + 1) := ⟨N + 1, h2N3 ▸ hz_lt⟩
    let m : ℕ := Nat.find hex_m
    have hm_lt : S.r_sm z.1 < S.slabCut (2 * m + 1) := Nat.find_spec hex_m
    have hm_le_N : m ≤ N + 1 := Nat.find_min' hex_m (h2N3 ▸ hz_lt)
    have hhi := hfwd_odd_wall N m z t (by omega) ht0 hm_lt ha_z hb_t t ⟨ht0, le_rfl⟩
    have hdiff_rsm : |S.r_sm (Φ_N N t z).1 - S.r_sm z.1| ≤ 4 := by
      cases hm_eq : m with
      | zero =>
        have hz0 : S.r_sm z.1 < S.slabCut 1 := by simpa [hm_eq] using hm_lt
        have hf0 : S.r_sm (Φ_N N t z).1 < S.slabCut 1 := by simpa [hm_eq] using hhi
        have h1 : S.slabCut 1 < (1 : ℝ) + 5 / 4 := by simpa using (S.slabCut_Ioo 1).2
        have hz_lo : -(1 / 8 : ℝ) < S.r_sm z.1 := by linarith [(abs_lt.mp (S.r_sm_close z.1)).1, (S.Wctrl.r z.1).2]
        have hf_lo : -(1 / 8 : ℝ) < S.r_sm (Φ_N N t z).1 := by
          linarith [(abs_lt.mp (S.r_sm_close (Φ_N N t z).1)).1, (S.Wctrl.r (Φ_N N t z).1).2]
        rw [abs_le]; constructor <;> linarith
      | succ m' =>
        have hge : S.slabCut (2 * m' + 1) ≤ S.r_sm z.1 := not_lt.mp (Nat.find_min hex_m (by omega))
        have hlo := hfwd_even_wall N m' z t (by omega) ht0
          (lt_of_lt_of_le (S.slabCut_strictMono (by omega)) hge) ha_z hb_t t ⟨ht0, le_rfl⟩
        have hsc_step : S.slabCut (2 * m') < S.slabCut (2 * m' + 1) := S.slabCut_strictMono (by omega)
        have hsc_lo := (S.slabCut_Ioo (2 * m')).1
        have hsc_hi := (S.slabCut_Ioo (2 * (m' + 1) + 1)).2
        rw [hm_eq] at hm_lt hhi; push_cast at hsc_lo hsc_hi
        rw [abs_le]; constructor <;> linarith
    have hcl1 := abs_lt.mp (S.r_sm_close (Φ_N N t z).1)
    have hcl2 := abs_lt.mp (S.r_sm_close z.1)
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]; rw [abs_le] at hdiff_rsm
    constructor <;> linarith
  have hdisp_bwd : ∀ (N : ℕ) (z : CappedInterior U) (t : ℝ), t ≤ 0 →
      S.r_sm z.1 < S.slabCut (2 * N + 2) → a_N N ≤ g (Φ_N N t z) → g z ≤ b_N N →
      dist (S.Wctrl.r (Φ_N N t z).1) (S.Wctrl.r z.1) ≤ 5 := by
    intro N z t ht0 hz_lt ha_t hb_z
    have h2N2 : 2 * (N + 1) = 2 * N + 2 := by omega
    have hex_m : ∃ m : ℕ, S.r_sm z.1 < S.slabCut (2 * m) := ⟨N + 1, h2N2 ▸ hz_lt⟩
    let m : ℕ := Nat.find hex_m
    have hm_lt : S.r_sm z.1 < S.slabCut (2 * m) := Nat.find_spec hex_m
    have hm_le_N : m ≤ N + 1 := Nat.find_min' hex_m (h2N2 ▸ hz_lt)
    have hhi := hbwd_even_wall N m z t (by omega) ht0 hm_lt ha_t hb_z t ⟨le_rfl, ht0⟩
    have hdiff_rsm : |S.r_sm (Φ_N N t z).1 - S.r_sm z.1| ≤ 4 := by
      cases hm_eq : m with
      | zero =>
        have hz0 : S.r_sm z.1 < S.slabCut 0 := by simpa [hm_eq] using hm_lt
        have hf0 : S.r_sm (Φ_N N t z).1 < S.slabCut 0 := by simpa [hm_eq] using hhi
        have h1 : S.slabCut 0 < 5 / 4 := by simpa using (S.slabCut_Ioo 0).2
        have hz_lo : -(1 / 8 : ℝ) < S.r_sm z.1 := by linarith [(abs_lt.mp (S.r_sm_close z.1)).1, (S.Wctrl.r z.1).2]
        have hf_lo : -(1 / 8 : ℝ) < S.r_sm (Φ_N N t z).1 := by
          linarith [(abs_lt.mp (S.r_sm_close (Φ_N N t z).1)).1, (S.Wctrl.r (Φ_N N t z).1).2]
        rw [abs_le]; constructor <;> linarith
      | succ m' =>
        have hge : S.slabCut (2 * m') ≤ S.r_sm z.1 := not_lt.mp (Nat.find_min hex_m (by omega))
        cases m' with
        | zero =>
          have hz0 : S.r_sm z.1 < S.slabCut 2 := by simpa [hm_eq] using hm_lt
          have hf0 : S.r_sm (Φ_N N t z).1 < S.slabCut 2 := by simpa [hm_eq] using hhi
          have h1 : S.slabCut 2 < (2 : ℝ) + 5 / 4 := by simpa using (S.slabCut_Ioo 2).2
          have hz_lo : -(1 / 8 : ℝ) < S.r_sm z.1 := by linarith [(abs_lt.mp (S.r_sm_close z.1)).1, (S.Wctrl.r z.1).2]
          have hf_lo : -(1 / 8 : ℝ) < S.r_sm (Φ_N N t z).1 := by
            linarith [(abs_lt.mp (S.r_sm_close (Φ_N N t z).1)).1, (S.Wctrl.r (Φ_N N t z).1).2]
          rw [abs_le]; constructor <;> linarith
        | succ m'' =>
          have hlo := hbwd_odd_wall N m'' z t (by omega) ht0
            (lt_of_lt_of_le (S.slabCut_strictMono (by omega)) hge) ha_t hb_z t ⟨le_rfl, ht0⟩
          have hsc_step : S.slabCut (2 * m'' + 1) < S.slabCut (2 * (m'' + 1)) := S.slabCut_strictMono (by omega)
          have hsc_lo := (S.slabCut_Ioo (2 * m'' + 1)).1
          have hsc_hi := (S.slabCut_Ioo (2 * (m'' + 2))).2
          rw [hm_eq] at hm_lt hhi; push_cast at hsc_lo hsc_hi
          rw [abs_le]; constructor <;> linarith
    have hcl1 := abs_lt.mp (S.r_sm_close (Φ_N N t z).1)
    have hcl2 := abs_lt.mp (S.r_sm_close z.1)
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]; rw [abs_le] at hdiff_rsm
    constructor <;> linarith
  -- Canonical index `N_of z`!
  have hN_ex : ∀ z : CappedInterior U, ∃ N : ℕ,
      S.r_sm z.1 < S.slabCut (2 * N + 2) ∧ a_N N < g z ∧ g z < b_N N := by
    intro z
    have hzb : -(1 / 2 : ℝ) < g z ∧ g z < 11 / 2 := S.F_self_int_bounds z
    obtain ⟨N1, hN1⟩ := exists_nat_gt (max 0 (S.r_sm z.1))
    obtain ⟨N2, hN2⟩ := exists_nat_gt (1 / (g z + 1 / 2))
    obtain ⟨N3, hN3⟩ := exists_nat_gt (1 / (11 / 2 - g z))
    let N : ℕ := max N1 (max N2 N3)
    refine ⟨N, ?_, ?_, ?_⟩
    · have h1 : S.r_sm z.1 < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _)
        (lt_of_lt_of_le hN1 (Nat.cast_le.mpr (le_max_left _ _)))
      have h2 := (S.slabCut_Ioo (2 * N + 2)).1
      push_cast at h2; linarith [Nat.cast_nonneg (α := ℝ) N]
    · have hpos : 0 < g z + 1 / 2 := by linarith [hzb.1]
      have hgt : 1 / (g z + 1 / 2) < (N : ℝ) + 4 := lt_of_lt_of_le hN2
        (by have : (N2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)); linarith)
      have hinv : 1 / ((N : ℝ) + 4) < g z + 1 / 2 := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 4)]
        linarith [(div_lt_iff₀ hpos).mp hgt]
      dsimp only [a_N]; linarith
    · have hpos : 0 < 11 / 2 - g z := by linarith [hzb.2]
      have hgt : 1 / (11 / 2 - g z) < (N : ℝ) + 4 := lt_of_lt_of_le hN3
        (by have : (N3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)); linarith)
      have hinv : 1 / ((N : ℝ) + 4) < 11 / 2 - g z := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 4)]
        linarith [(div_lt_iff₀ hpos).mp hgt]
      dsimp only [b_N]; linarith
  choose N_of hN_of_r hN_of_a hN_of_b using hN_ex
  -- Strict crossing at `M_{5/2}`, `hΦ_stay_KN`, `hΦ_hit_agree`, & `hhit_unique`!
  have hcross_52 : ∀ (N : ℕ) (w : CappedInterior U), w ∈ K_N N → g w = 5 / 2 →
      ∀ ε > 0, ∃ η ∈ Set.Ioo 0 ε, g (Φ_N N (-η) w) < 5 / 2 ∧ 5 / 2 < g (Φ_N N η w) := by
    intro N w hwK hgw ε hε
    have hreg : ¬ IsCriticalPt 5 g w := S.regular_five_levels 2 w (by norm_num; exact hgw)
    have hpos : 0 < (X_N N).lieDeriv g w := by
      change 0 < mfderivReal 5 g w ((X_N N).toFun w)
      rw [hXN_eq N w (hKN_WN N hwK)]; exact (hXg_pos w).mpr hreg
    have hd := hΦN_deriv N g hg 0 w; rw [hΦN0 N w] at hd
    have hpos_r : ∀ᶠ h in 𝓝[>] (0 : ℝ), 5 / 2 < g (Φ_N N h w) := by
      filter_upwards [hd.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with h hh hpos_h
      rw [zero_add, hΦN0 N w, hgw, smul_eq_mul] at hh
      have hinv : 0 < h⁻¹ := inv_pos.mpr hpos_h
      have : 0 < g (Φ_N N h w) - 5 / 2 := by nlinarith
      linarith
    have hneg_l : ∀ᶠ h in 𝓝[>] (0 : ℝ), g (Φ_N N (-h) w) < 5 / 2 := by
      have hmap : Tendsto (fun h : ℝ => -h) (𝓝[>] (0 : ℝ)) (𝓝[<] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        have hc : ContinuousAt (fun h : ℝ => -h) 0 := continuous_neg.continuousAt
        exact ⟨by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun h (hh : 0 < h) => Set.mem_Iio.mpr (neg_lt_zero.mpr hh)⟩
      filter_upwards [hmap.eventually (hd.tendsto_slope_zero_left.eventually (lt_mem_nhds hpos)),
        self_mem_nhdsWithin] with h hh hpos_h
      rw [zero_add, hΦN0 N w, hgw, smul_eq_mul] at hh
      have hneg_inv : (-h)⁻¹ < 0 := inv_neg''.mpr (neg_lt_zero.mpr hpos_h)
      have : g (Φ_N N (-h) w) - 5 / 2 < 0 := by nlinarith
      linarith
    have hlt_eps : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < ε := eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hε)
    obtain ⟨η, ⟨⟨hη_r, hη_l⟩, hη_eps⟩, hη_pos⟩ := (((hpos_r.and hneg_l).and hlt_eps).and self_mem_nhdsWithin).exists
    exact ⟨η, ⟨hη_pos, hη_eps⟩, hη_l, hη_r⟩
  have hΦ_stay_KN : ∀ (N : ℕ) (w : CappedInterior U) (t : ℝ),
      S.r_sm w.1 < S.slabCut (2 * N + 2) → a_N N ≤ g w → g w ≤ b_N N → g (Φ_N N t w) = 5 / 2 →
      ∀ τ ∈ Set.uIcc 0 t, Φ_N N τ w ∈ K_N N := by
    intro N w t hwr hwa hwb hgt τ hτ
    rcases le_total 0 t with ht0 | ht0
    · have hτ' : τ ∈ Set.Icc 0 t := by rwa [Set.uIcc_of_le ht0] at hτ
      have hb : g (Φ_N N t w) ≤ b_N N := by rw [hgt]; linarith [(hbN_bounds N).1]
      have hr_lt := hfwd_odd_wall N (N + 1) w t (by omega) ht0
        (lt_trans hwr (S.slabCut_strictMono (by omega))) hwa hb τ hτ'
      exact ⟨hr_lt.le.trans (S.slabCut_strictMono.monotone (by omega)),
        hwa.trans (by simpa [hΦN0] using hg_mono N w hτ'.1), (hg_mono N w hτ'.2).trans hb⟩
    · have hτ' : τ ∈ Set.Icc t 0 := by rwa [Set.uIcc_of_ge ht0] at hτ
      have ha : a_N N ≤ g (Φ_N N t w) := by rw [hgt]; linarith [(haN_bounds N).2]
      have h2N2 : 2 * (N + 1) = 2 * N + 2 := by omega
      have hr_lt := hbwd_even_wall N (N + 1) w t (by omega) ht0 (h2N2 ▸ hwr) ha hwb τ hτ'
      exact ⟨hr_lt.le.trans (S.slabCut_strictMono.monotone (by omega)),
        ha.trans (hg_mono N w hτ'.1), (hg_mono N w hτ'.2).trans (by simpa [hΦN0] using hwb)⟩
  have hΦ_hit_agree : ∀ (N₁ N₂ : ℕ) (w : CappedInterior U) (t : ℝ),
      S.r_sm w.1 < S.slabCut (2 * N₁ + 2) → a_N N₁ ≤ g w → g w ≤ b_N N₁ →
      S.r_sm w.1 < S.slabCut (2 * N₂ + 2) → a_N N₂ ≤ g w → g w ≤ b_N N₂ →
      g (Φ_N N₁ t w) = 5 / 2 → Φ_N N₁ t w = Φ_N N₂ t w := by
    intro N₁ N₂ w t h1r h1a h1b h2r h2a h2b hgt1
    let Nmax := max N₁ N₂
    have hK1 := hΦ_stay_KN N₁ w t h1r h1a h1b hgt1
    have hK_sub1 : K_N N₁ ⊆ K_N Nmax := fun x hx =>
      ⟨hx.1.trans (S.slabCut_strictMono.monotone (by omega)),
        (haN_anti (le_max_left N₁ N₂)).trans hx.2.1, hx.2.2.trans (hbN_mono (le_max_left N₁ N₂))⟩
    have hM : Φ_N N₁ t w = Φ_N Nmax t w :=
      flow_agree_on_open_inter (hWN_open N₁) (hWN_open Nmax)
        (fun x hx => by rw [hXN_eq N₁ x hx.1, hXN_eq Nmax x hx.2])
        (hΦN0 N₁) (hΦN0 Nmax) (hΦN_cont N₁) (hΦN_cont Nmax) (hΦN_curve N₁) (hΦN_curve Nmax)
        (fun τ hτ => ⟨hKN_WN N₁ (hK1 τ hτ), hKN_WN Nmax (hK_sub1 (hK1 τ hτ))⟩)
    have hgt_max : g (Φ_N Nmax t w) = 5 / 2 := hM ▸ hgt1
    have hK_small : ∀ τ ∈ Set.uIcc 0 t, Φ_N Nmax τ w ∈ K_N N₂ := by
      intro τ hτ
      have hle2 : N₂ ≤ Nmax := le_max_right N₁ N₂
      rcases le_total 0 t with ht0 | ht0
      · have hτ' : τ ∈ Set.Icc 0 t := by rwa [Set.uIcc_of_le ht0] at hτ
        have hb_b : g (Φ_N Nmax t w) ≤ b_N Nmax := by rw [hgt_max]; linarith [(hbN_bounds Nmax).1]
        have hr_lt := hfwd_odd_wall Nmax (N₂ + 1) w t (by omega) ht0
          (lt_trans h2r (S.slabCut_strictMono (by omega))) ((haN_anti hle2).trans h2a) hb_b τ hτ'
        exact ⟨hr_lt.le.trans (S.slabCut_strictMono.monotone (by omega)),
          h2a.trans (by simpa [hΦN0] using hg_mono Nmax w hτ'.1),
          (hg_mono Nmax w hτ'.2).trans (by change g (Φ_N Nmax t w) ≤ b_N N₂; rw [hgt_max]; linarith [(hbN_bounds N₂).1])⟩
      · have hτ' : τ ∈ Set.Icc t 0 := by rwa [Set.uIcc_of_ge ht0] at hτ
        have ha_b : a_N Nmax ≤ g (Φ_N Nmax t w) := by rw [hgt_max]; linarith [(haN_bounds Nmax).2]
        have h2N2 : 2 * (N₂ + 1) = 2 * N₂ + 2 := by omega
        have hr_lt := hbwd_even_wall Nmax (N₂ + 1) w t (by omega) ht0 (h2N2 ▸ h2r) ha_b (h2b.trans (hbN_mono hle2)) τ hτ'
        exact ⟨hr_lt.le.trans (S.slabCut_strictMono.monotone (by omega)),
          (by linarith [(haN_bounds N₂).2] : a_N N₂ ≤ 5 / 2).trans (hgt_max ▸ hg_mono Nmax w hτ'.1),
          (hg_mono Nmax w hτ'.2).trans (by simpa [hΦN0] using h2b)⟩
    have hK_sub2 : K_N N₂ ⊆ K_N Nmax := fun x hx =>
      ⟨hx.1.trans (S.slabCut_strictMono.monotone (by omega)),
        (haN_anti (le_max_right N₁ N₂)).trans hx.2.1, hx.2.2.trans (hbN_mono (le_max_right N₁ N₂))⟩
    have hM2 : Φ_N Nmax t w = Φ_N N₂ t w :=
      flow_agree_on_open_inter (hWN_open Nmax) (hWN_open N₂)
        (fun x hx => by rw [hXN_eq Nmax x hx.1, hXN_eq N₂ x hx.2])
        (hΦN0 Nmax) (hΦN0 N₂) (hΦN_cont Nmax) (hΦN_cont N₂) (hΦN_curve Nmax) (hΦN_curve N₂)
        (fun τ hτ => ⟨hKN_WN Nmax (hK_sub2 (hK_small τ hτ)), hKN_WN N₂ (hK_small τ hτ)⟩)
    exact hM.trans hM2
  have hhit_unique : ∀ (N : ℕ) (w : CappedInterior U) {t₁ t₂ : ℝ},
      S.r_sm w.1 < S.slabCut (2 * N + 2) → a_N N ≤ g w → g w ≤ b_N N →
      g (Φ_N N t₁ w) = 5 / 2 → g (Φ_N N t₂ w) = 5 / 2 → t₁ = t₂ := by
    intro N w t₁ t₂ hwr hwa hwb h1 h2
    by_contra hne
    wlog hlt : t₁ < t₂ generalizing t₁ t₂
    · exact this h2 h1 (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hK1 := hΦ_stay_KN N w t₁ hwr hwa hwb h1 t₁ Set.right_mem_uIcc
    obtain ⟨η, ⟨_, hη_lt⟩, _, hgt⟩ := hcross_52 N (Φ_N N t₁ w) hK1 h1 (t₂ - t₁) (sub_pos.mpr hlt)
    rw [hΦN_add N η t₁ w] at hgt
    linarith [hg_mono N w (by linarith : η + t₁ ≤ t₂)]
  -- Open `U_reach`, closed `Z := U_reachᶜ`, and globally continuous projection `π`!
  let U_reach : Set (CappedInterior U) := {w | ∃ t : ℝ, g (Φ_N (N_of w) t w) = 5 / 2}
  have hU_open_and_loc : ∀ (w : CappedInterior U) (hw : w ∈ U_reach) (ε : ℝ), 0 < ε →
      ∃ O : Set (CappedInterior U), IsOpen O ∧ w ∈ O ∧ O ⊆ U_reach ∧
        ∀ w' ∈ O, ∃ t' : ℝ, |t' - Classical.choose hw| < ε ∧
          g (Φ_N (N_of w) t' w') = 5 / 2 ∧
          Φ_N (N_of w') t' w' = Φ_N (N_of w) t' w' := by
    intro w hw ε hε
    let N : ℕ := N_of w
    let t_w : ℝ := Classical.choose hw
    have htw : g (Φ_N N t_w w) = 5 / 2 := Classical.choose_spec hw
    have hKw := hΦ_stay_KN N w t_w (hN_of_r w) (hN_of_a w).le (hN_of_b w).le htw t_w Set.right_mem_uIcc
    obtain ⟨η, ⟨hη0, hη_eps⟩, hlt_m, hgt_p⟩ := hcross_52 N (Φ_N N t_w w) hKw htw ε hε
    rw [hΦN_add N (-η) t_w w] at hlt_m
    rw [hΦN_add N η t_w w] at hgt_p
    let O : Set (CappedInterior U) :=
      {w' | S.r_sm w'.1 < S.slabCut (2 * N + 2) ∧ a_N N < g w' ∧ g w' < b_N N ∧
        g (Φ_N N (-η + t_w) w') < 5 / 2 ∧ 5 / 2 < g (Φ_N N (η + t_w) w')}
    have hO_open : IsOpen O :=
      (isOpen_lt hr_int.continuous continuous_const).inter
      ((isOpen_lt continuous_const hg.continuous).inter
      ((isOpen_lt hg.continuous continuous_const).inter
      ((isOpen_lt (hg.continuous.comp ((hΦN_cont N).comp (continuous_const.prodMk continuous_id))) continuous_const).inter
       (isOpen_lt continuous_const (hg.continuous.comp ((hΦN_cont N).comp (continuous_const.prodMk continuous_id)))))))
    have hO_prop : ∀ w' ∈ O, ∃ t' : ℝ, |t' - t_w| < ε ∧
        g (Φ_N N t' w') = 5 / 2 ∧ Φ_N (N_of w') t' w' = Φ_N N t' w' := by
      intro w' hw'
      have hcont : ContinuousOn (fun τ => g (Φ_N N τ w')) (Set.Icc (-η + t_w) (η + t_w)) :=
        (hg.continuous.comp ((hΦN_cont N).comp (continuous_id.prodMk continuous_const))).continuousOn
      obtain ⟨t', ht'Icc, ht'eq⟩ := intermediate_value_Icc (by linarith : -η + t_w ≤ η + t_w) hcont
        ⟨hw'.2.2.2.1.le, hw'.2.2.2.2.le⟩
      have hdist_lt : |t' - t_w| < ε := by rw [abs_lt]; constructor <;> linarith [ht'Icc.1, ht'Icc.2, hη_eps]
      have hagree := hΦ_hit_agree N (N_of w') w' t' hw'.1 hw'.2.1.le hw'.2.2.1.le
        (hN_of_r w') (hN_of_a w').le (hN_of_b w').le ht'eq
      exact ⟨t', hdist_lt, ht'eq, hagree.symm⟩
    refine ⟨O, hO_open, ⟨hN_of_r w, hN_of_a w, hN_of_b w, hlt_m, hgt_p⟩, fun w' hw' => ?_, hO_prop⟩
    obtain ⟨t', _, ht'eq, hagree⟩ := hO_prop w' hw'
    exact ⟨t', hagree ▸ ht'eq⟩
  have hU_open : IsOpen U_reach := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    obtain ⟨O, hO_open, hwO, hO_sub, _⟩ := hU_open_and_loc w hw 1 zero_lt_one
    exact Filter.mem_of_superset (hO_open.mem_nhds hwO) hO_sub
  let Z : Set (CappedInterior U) := U_reachᶜ
  have hZ_closed : IsClosed Z := hU_open.isClosed_compl
  have hZ_disj : ∀ x : S.intermediateLevel 2, x.1 ∉ Z := fun x hZ => hZ ⟨0, by
    rw [hΦN0]; change S.F_self x.1.1 = 5 / 2; have := x.2; norm_num at this; exact this⟩
  have hnotZ_reach : ∀ w : {w : CappedInterior U // w ∉ Z}, w.1 ∈ U_reach := fun w => not_not.mp w.2
  let hitTime : {w : CappedInterior U // w ∉ Z} → ℝ := fun w => Classical.choose (hnotZ_reach w)
  have hhitTime_spec : ∀ w : {w : CappedInterior U // w ∉ Z},
      g (Φ_N (N_of w.1) (hitTime w) w.1) = 5 / 2 := fun w => Classical.choose_spec (hnotZ_reach w)
  let π : {w : CappedInterior U // w ∉ Z} → S.intermediateLevel 2 := fun w =>
    ⟨Φ_N (N_of w.1) (hitTime w) w.1, by
      change S.F_self (Φ_N (N_of w.1) (hitTime w) w.1).1 = ((2 : Fin 5).1 : ℝ) + 1 / 2
      norm_num; exact hhitTime_spec w⟩
  have hπ_cont : Continuous π := by
    refine continuous_induced_rng.mpr ?_
    rw [continuous_iff_continuousAt]
    intro w
    let N : ℕ := N_of w.1
    obtain ⟨O1, hO1_open, hwO1, _, hO1_prop⟩ := hU_open_and_loc w.1 (hnotZ_reach w) 1 zero_lt_one
    have hT_cont : ContinuousAt hitTime w := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨O, hO_open, hwO, _, hO_prop⟩ := hU_open_and_loc w.1 (hnotZ_reach w) ε hε
      obtain ⟨δu, hδu, hball⟩ := Metric.mem_nhds_iff.mp ((hO_open.preimage continuous_subtype_val).mem_nhds hwO)
      refine ⟨δu, hδu, fun w' hw' => ?_⟩
      obtain ⟨t', ht'_dist, ht'_eq, hagree⟩ := hO_prop w'.1 (hball hw')
      have ht'_unique : hitTime w' = t' :=
        hhit_unique (N_of w'.1) w'.1 (hN_of_r w'.1) (hN_of_a w'.1).le (hN_of_b w'.1).le
          (hhitTime_spec w') (hagree ▸ ht'_eq)
      rw [ht'_unique, Real.dist_eq]; exact ht'_dist
    have hev : (fun w' : {w : CappedInterior U // w ∉ Z} => (π w').1) =ᶠ[𝓝 w]
        fun w' => Φ_N N (hitTime w') w'.1 := by
      filter_upwards [(hO1_open.preimage continuous_subtype_val).mem_nhds hwO1] with w' hw'
      obtain ⟨t', _, ht'_eq, hagree⟩ := hO1_prop w'.1 hw'
      have ht'_unique : hitTime w' = t' :=
        hhit_unique (N_of w'.1) w'.1 (hN_of_r w'.1) (hN_of_a w'.1).le (hN_of_b w'.1).le
          (hhitTime_spec w') (hagree ▸ ht'_eq)
      change Φ_N (N_of w'.1) (hitTime w') w'.1 = Φ_N N (hitTime w') w'.1
      rw [ht'_unique]; exact hagree
    change ContinuousAt (fun w' : {w : CappedInterior U // w ∉ Z} => (π w').1) w
    rw [continuousAt_congr hev]
    exact (hΦN_cont N).continuousAt.comp (hT_cont.prodMk continuous_subtype_val.continuousAt)
  have hπ_fix : ∀ x : S.intermediateLevel 2, π ⟨x.1, hZ_disj x⟩ = x := fun x => by
    apply Subtype.ext
    have hgx : g x.1 = 5 / 2 := by change S.F_self x.1.1 = 5 / 2; have := x.2; norm_num at this; exact this
    have ht0 : hitTime ⟨x.1, hZ_disj x⟩ = 0 :=
      hhit_unique (N_of x.1) x.1 (hN_of_r x.1) (hN_of_a x.1).le (hN_of_b x.1).le
        (hhitTime_spec ⟨x.1, hZ_disj x⟩) (by rwa [hΦN0])
    change Φ_N (N_of x.1) (hitTime ⟨x.1, hZ_disj x⟩) x.1 = x.1
    rw [ht0, hΦN0]
  have hπ_disp : ∀ w : {w : CappedInterior U // w ∉ Z},
      dist (S.Wctrl.r (π w).1.1) (S.Wctrl.r w.1.1) ≤ 5 := fun w => by
    change dist (S.Wctrl.r (Φ_N (N_of w.1) (hitTime w) w.1).1) (S.Wctrl.r w.1.1) ≤ 5
    rcases le_total 0 (hitTime w) with ht0 | ht0
    · exact hdisp_fwd (N_of w.1) w.1 (hitTime w) ht0
        (lt_trans (hN_of_r w.1) (S.slabCut_strictMono (by omega)))
        (hN_of_a w.1).le (by rw [hhitTime_spec w]; linarith [(hbN_bounds (N_of w.1)).1])
    · exact hdisp_bwd (N_of w.1) w.1 (hitTime w) ht0 (hN_of_r w.1)
        (by rw [hhitTime_spec w]; linarith [(haN_bounds (N_of w.1)).2]) (hN_of_b w.1).le
  -- Countable `MDifferentiableOn (Euc 2 → CappedInterior U)` cover of `Z`!
  let CritAll := {p : CappedInterior U // IsCriticalPt 5 g p}
  have hCritAll_cnt : Countable CritAll := by
    have hset : {p : CappedInterior U | IsCriticalPt 5 g p} =
        ⋃ k : ℕ, {p : CappedInterior U | IsCriticalPt 5 g p ∧ S.r_sm p.1 ≤ S.slabCut k} := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hp
        let k : ℕ := Nat.ceil (max 0 (S.r_sm p.1))
        refine ⟨k, hp, ?_⟩
        have h1 : S.r_sm p.1 ≤ (k : ℝ) := (le_max_right 0 (S.r_sm p.1)).trans (Nat.le_ceil _)
        linarith [(S.slabCut_Ioo k).1]
      · rintro ⟨_, hp, _⟩; exact hp
    have hcnt : ({p : CappedInterior U | IsCriticalPt 5 g p}).Countable := by
      rw [hset]; exact Set.countable_iUnion fun k => (S.crit_in_sublevel_finite k).countable
    exact hcnt.to_subtype
  let IdxFwd := {t : ℕ × CritAll × ℕ // (S.critIdx t.2.1.1).1 ≤ 2}
  let IdxBwd := {t : ℕ × CritAll × ℕ // 5 - (S.critIdx t.2.1.1).1 ≤ 2}
  let Idx := IdxFwd ⊕ IdxBwd
  have hIdx_cnt : Countable Idx := inferInstance
  let sMap : Idx → Set (Euc 2)
    | Sum.inl ⟨⟨_, p, _⟩, hp⟩ => {v : Euc 2 | ‖projEucOfLe hp v‖ < R_p p}
    | Sum.inr ⟨⟨_, q, _⟩, hq⟩ => {v : Euc 2 | ‖projEucOfLe hq v‖ < R_p q}
  let φMap : Idx → Euc 2 → CappedInterior U
    | Sum.inl ⟨⟨N, p, M⟩, hp⟩ => fun v =>
        Φ_N N (-(M : ℝ)) ((φ_p p).symm (negEucEmb (S.critIdx p.1).1 (projEucOfLe hp v)))
    | Sum.inr ⟨⟨N, q, M⟩, hq⟩ => fun v =>
        Φ_N N (M : ℝ) ((φ_p q).symm (posEucEmb (S.critIdx q.1).1 (projEucOfLe hq v)))
  have hφMap_md : ∀ i : Idx, MDifferentiableOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc5)) (φMap i) (sMap i) := by
    rintro (⟨⟨N, p, M⟩, hp⟩ | ⟨⟨N, q, M⟩, hq⟩)
    · have hflow_md : MDifferentiable (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (fun w => Φ_N N (-(M : ℝ)) w) :=
        ((hΦN_sm N).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
      have hlin_md : MDifferentiable (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc5))
          (fun v => negEucEmb (S.critIdx p.1).1 (projEucOfLe hp v)) :=
        mdifferentiable_iff_differentiable.mpr ((negEucEmb (S.critIdx p.1).1).comp (projEucOfLe hp)).differentiable
      intro v hv
      have hmem_tgt : negEucEmb (S.critIdx p.1).1 (projEucOfLe hp v) ∈ (φ_p p).target := by
        apply hRp_tgt p; rw [mem_closedBall_zero_iff, negEucEmb_norm (by omega)]; exact le_of_lt hv
      have hφs_at := ((hφps_sm p).contMDiffAt ((φ_p p).open_target.mem_nhds hmem_tgt)).mdifferentiableAt (by simp)
      exact ((hflow_md _).comp v (hφs_at.comp v (hlin_md v))).mdifferentiableWithinAt
    · have hflow_md : MDifferentiable (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (fun w => Φ_N N (M : ℝ) w) :=
        ((hΦN_sm N).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
      have hlin_md : MDifferentiable (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc5))
          (fun v => posEucEmb (S.critIdx q.1).1 (projEucOfLe hq v)) :=
        mdifferentiable_iff_differentiable.mpr ((posEucEmb (S.critIdx q.1).1).comp (projEucOfLe hq)).differentiable
      intro v hv
      have hmem_tgt : posEucEmb (S.critIdx q.1).1 (projEucOfLe hq v) ∈ (φ_p q).target := by
        apply hRp_tgt q; rw [mem_closedBall_zero_iff, posEucEmb_norm (by omega)]; exact le_of_lt hv
      have hφs_at := ((hφps_sm q).contMDiffAt ((φ_p q).open_target.mem_nhds hmem_tgt)).mdifferentiableAt (by simp)
      exact ((hflow_md _).comp v (hφs_at.comp v (hlin_md v))).mdifferentiableWithinAt
  have hZ_cov : Z ⊆ ⋃ i : Idx, φMap i '' sMap i := by
    intro w hwZ
    have hnot_reach : ¬ ∃ t : ℝ, g (Φ_N (N_of w) t w) = 5 / 2 := hwZ
    rcases lt_trichotomy (g w) (5 / 2) with hlt | heq | hgt
    · have hdich := morse_forward_dichotomy_slab S (hKN_cpt (N_of w)) (hKN_WN (N_of w))
        (fun x hx => hx.1) (hXN_eq (N_of w)) hXg_pos hφp_src hφp_zero hφp_sm hφps_sm hφp_quad
        hRp_pos hRp_tgt hXg_morse (hΦN0 (N_of w)) (hΦN_cont (N_of w)) (hΦN_curve (N_of w))
        (hΦN_deriv (N_of w) g hg) (hg_mono (N_of w)) (by linarith [(haN_bounds (N_of w)).2])
        (hN_of_a w).le hlt fun hall t ht => by
          have hb : g (Φ_N (N_of w) t w) ≤ b_N (N_of w) := by linarith [hall t ht, (hbN_bounds (N_of w)).1]
          have hr_lt := hfwd_odd_wall (N_of w) (N_of w + 1) w t (by omega) ht
            (lt_trans (hN_of_r w) (S.slabCut_strictMono (by omega))) (hN_of_a w).le hb t ⟨ht, le_rfl⟩
          exact ⟨hr_lt.le.trans (S.slabCut_strictMono.monotone (by omega)),
            (hN_of_a w).le.trans (by simpa [hΦN0] using hg_mono (N_of w) w ht), hb⟩
      rcases hdich with ⟨t, _, ht⟩ | ⟨p, M, u, hp, hu_norm, hu_eq⟩
      · exact False.elim (hnot_reach ⟨t, ht⟩)
      · obtain ⟨v, hv_eq⟩ := projEucOfLe_surjective hp u
        refine Set.mem_iUnion.mpr ⟨Sum.inl ⟨(N_of w, p, M), hp⟩, v, ?_, ?_⟩
        · change ‖projEucOfLe hp v‖ < R_p p; rw [hv_eq]; linarith [hRp_pos p]
        · change Φ_N (N_of w) (-(M : ℝ)) ((φ_p p).symm (negEucEmb (S.critIdx p.1).1 (projEucOfLe hp v))) = w
          rw [hv_eq, ← hu_eq, hΦN_add, neg_add_cancel, hΦN0]
    · exact False.elim (hnot_reach ⟨0, by rwa [hΦN0]⟩)
    · have hdich := morse_backward_dichotomy_slab S (hKN_cpt (N_of w)) (hKN_WN (N_of w))
        (fun x hx => hx.1) (hXN_eq (N_of w)) hXg_pos hφp_src hφp_zero hφp_sm hφps_sm hφp_quad
        hRp_pos hRp_tgt hXg_morse (hΦN0 (N_of w)) (hΦN_cont (N_of w)) (hΦN_curve (N_of w))
        (hΦN_deriv (N_of w) g hg) (hg_mono (N_of w)) (by linarith [(hbN_bounds (N_of w)).1])
        hgt (hN_of_b w).le fun hall t ht => by
          have ha : a_N (N_of w) ≤ g (Φ_N (N_of w) t w) := by linarith [hall t ht, (haN_bounds (N_of w)).2]
          have h2N2 : 2 * (N_of w + 1) = 2 * N_of w + 2 := by omega
          have hr_lt := hbwd_even_wall (N_of w) (N_of w + 1) w t (by omega) ht
            (h2N2 ▸ hN_of_r w) ha (hN_of_b w).le t ⟨le_rfl, ht⟩
          exact ⟨hr_lt.le.trans (S.slabCut_strictMono.monotone (by omega)), ha,
            (hg_mono (N_of w) w ht).trans (by simpa [hΦN0] using (hN_of_b w).le)⟩
      rcases hdich with ⟨t, _, ht⟩ | ⟨q, M, u, hq, hu_norm, hu_eq⟩
      · exact False.elim (hnot_reach ⟨t, ht⟩)
      · obtain ⟨v, hv_eq⟩ := projEucOfLe_surjective hq u
        refine Set.mem_iUnion.mpr ⟨Sum.inr ⟨(N_of w, q, M), hq⟩, v, ?_, ?_⟩
        · change ‖projEucOfLe hq v‖ < R_p q; rw [hv_eq]; linarith [hRp_pos q]
        · change Φ_N (N_of w) (M : ℝ) ((φ_p q).symm (posEucEmb (S.critIdx q.1).1 (projEucOfLe hq v))) = w
          rw [hv_eq, ← hu_eq, hΦN_add, add_neg_cancel, hΦN0]
  exact ⟨Z, hZ_closed, hZ_disj, π, ⟨Idx, hIdx_cnt, sMap, φMap, hφMap_md, hZ_cov⟩,
    hπ_cont, hπ_fix, hπ_disp⟩

end GradientProjectionMiddleLevel5D

end Poincare4DModern.Outer
