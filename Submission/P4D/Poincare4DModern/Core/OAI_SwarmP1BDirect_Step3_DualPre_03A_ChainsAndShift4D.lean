import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_DualPre_02_ModeLifts4D
import Submission.P4D.OAI.DifferentialTopology.Handles.ParallelHeights
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Chain Arithmetic & OAI Parallel Tower Shift
(`OAI_SwarmP1BDirect_Step3_DualPre_03A_ChainsAndShift4D`)

Unconditional infrastructure directly discharging `3A-1` (`P1BStep3Sub1A_PrecontractAndDuals`):
1. **`P1BStep3SymEps1Chain` algebra** (`symm`, `trans`, `mono`, `of_diam`, and
   `p1bStep3_compact_open_hasControlDiameter` via `generalized_tube_lemma`), plus
   `p1bStep3_deltaOut_le_eps1_div` (`p1bDeltaOut ε x ≤ p1bEps1 ε x / 20736`).
2. **`p1bStep3_tower_parallel_heightShift`**: wraps OAI's
   `Tower.Admissible.exists_adapted_translation` + `HeightTranslation.TranslatesNear.extend` +
   `HeightTranslation.TranslatesNear.separate` to push ANY admissible OAI sub-tower `x`'s surface
   skeleton `x.attachingCircles` strictly off `x.support ∪ Z_other` (even past twisted `r₆.cap p`!)
   by an arbitrarily small `s ≠ 0`, smoothly, injectively, with bijective `fderiv`, pairwise disjoint
   across distinct `s₁ ≠ s₂`, and agreeing with exact imaginary normal translation
   `w ↦ w + Complex.I * s` near `x.attachingBoundary` and EVERY `x.terminalBoundary t`!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Symmetric `p1bEps1` Chain Algebra & Compact Open Thickening -/

section ChainAlgebra

variable {M : Type} {r : M → HalfLine}

lemma p1bStep3_chain_refl (ε : ControlRadius) (x : M) :
    P1BStep3SymEps1Chain r ε 0 x x :=
  ⟨fun _ => x, rfl, rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

lemma p1bStep3_chain_of_diam {ε : ControlRadius} {S : Set M}
    (hS : HasControlDiameter r (p1bEps1 ε) S) {x y : M} (hx : x ∈ S) (hy : y ∈ S) :
    P1BStep3SymEps1Chain r ε 1 x y := by
  refine ⟨![x, y], rfl, rfl, fun i => ?_, fun i => ?_⟩ <;> fin_cases i
  · exact hS x hx y hy
  · exact hS y hy x hx

lemma p1bStep3_chain_symm {ε : ControlRadius} {m : ℕ} {x y : M}
    (h : P1BStep3SymEps1Chain r ε m x y) :
    P1BStep3SymEps1Chain r ε m y x := by
  obtain ⟨p, hp0, hpm, h1, h2⟩ := h
  refine ⟨fun j => p j.rev, ?_, ?_, fun i => ?_, fun i => ?_⟩
  · simpa [Fin.rev] using hpm
  · simpa [Fin.rev] using hp0
  · let i' : Fin m := ⟨m - 1 - i.1, by omega⟩
    have ha : i.castSucc.rev = i'.succ := Fin.ext (by simp [Fin.rev, i']; omega)
    have hb : i.succ.rev = i'.castSucc := Fin.ext (by simp [Fin.rev, i']; omega)
    dsimp only; rw [ha, hb]; exact h2 i'
  · let i' : Fin m := ⟨m - 1 - i.1, by omega⟩
    have ha : i.castSucc.rev = i'.succ := Fin.ext (by simp [Fin.rev, i']; omega)
    have hb : i.succ.rev = i'.castSucc := Fin.ext (by simp [Fin.rev, i']; omega)
    dsimp only; rw [ha, hb]; exact h1 i'

lemma p1bStep3_chain_trans {ε : ControlRadius} {m₁ m₂ : ℕ} {x y z : M}
    (h₁ : P1BStep3SymEps1Chain r ε m₁ x y) (h₂ : P1BStep3SymEps1Chain r ε m₂ y z) :
    P1BStep3SymEps1Chain r ε (m₁ + m₂) x z := by
  classical
  obtain ⟨p, hp0, hpm, hp1, hp2⟩ := h₁
  obtain ⟨q, hq0, hqm, hq1, hq2⟩ := h₂
  let f : Fin (m₁ + m₂ + 1) → M := fun j =>
    if hj : j.1 ≤ m₁ then p ⟨j.1, by omega⟩ else q ⟨j.1 - m₁, by omega⟩
  have hf_le : ∀ (j : Fin (m₁ + m₂ + 1)) (h : j.1 ≤ m₁), f j = p ⟨j.1, by omega⟩ := fun j h => by
    simp [f, h]
  have hf_gt : ∀ (j : Fin (m₁ + m₂ + 1)) (h : ¬ j.1 ≤ m₁), f j = q ⟨j.1 - m₁, by omega⟩ := fun j h => by
    simp [f, h]
  refine ⟨f, ?_, ?_, fun i => ?_, fun i => ?_⟩
  · simpa [hf_le 0 (Nat.zero_le _)] using hp0
  · by_cases hm2 : m₂ = 0
    · subst hm2
      rw [hf_le ⟨m₁ + 0, Nat.lt_succ_self _⟩ (by dsimp only; omega)]
      have : p ⟨m₁ + 0, by omega⟩ = y := hpm
      exact this.trans (hq0.symm.trans hqm)
    · rw [hf_gt ⟨m₁ + m₂, Nat.lt_succ_self _⟩ (by dsimp only; omega)]
      have hidx : (⟨m₁ + m₂ - m₁, by omega⟩ : Fin (m₂ + 1)) = ⟨m₂, Nat.lt_succ_self m₂⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]; exact hqm
  · by_cases hi : i.1 < m₁
    · rw [hf_le i.castSucc (by simp; omega), hf_le i.succ (by simp; omega)]
      exact hp1 ⟨i.1, hi⟩
    · by_cases heq : i.1 = m₁
      · rw [hf_le i.castSucc (by simp; omega), hf_gt i.succ (by simp; omega)]
        have h1 : (⟨i.castSucc.1, by simp; omega⟩ : Fin (m₁ + 1)) = ⟨m₁, Nat.lt_succ_self m₁⟩ :=
          Fin.ext (by simp [heq])
        have h2 : (⟨i.succ.1 - m₁, by simp; omega⟩ : Fin (m₂ + 1)) = (⟨0, by omega⟩ : Fin m₂).succ :=
          Fin.ext (by simp [heq])
        rw [h1, h2, hpm, ← hq0]; exact hq1 ⟨0, by omega⟩
      · rw [hf_gt i.castSucc (by simp; omega), hf_gt i.succ (by simp; omega)]
        have h1 : (⟨i.castSucc.1 - m₁, by simp; omega⟩ : Fin (m₂ + 1)) =
            (⟨i.1 - m₁, by omega⟩ : Fin m₂).castSucc := Fin.ext (by simp)
        have h2 : (⟨i.succ.1 - m₁, by simp; omega⟩ : Fin (m₂ + 1)) =
            (⟨i.1 - m₁, by omega⟩ : Fin m₂).succ := Fin.ext (by simp; omega)
        rw [h1, h2]; exact hq1 ⟨i.1 - m₁, by omega⟩
  · by_cases hi : i.1 < m₁
    · rw [hf_le i.castSucc (by simp; omega), hf_le i.succ (by simp; omega)]
      exact hp2 ⟨i.1, hi⟩
    · by_cases heq : i.1 = m₁
      · rw [hf_le i.castSucc (by simp; omega), hf_gt i.succ (by simp; omega)]
        have h1 : (⟨i.castSucc.1, by simp; omega⟩ : Fin (m₁ + 1)) = ⟨m₁, Nat.lt_succ_self m₁⟩ :=
          Fin.ext (by simp [heq])
        have h2 : (⟨i.succ.1 - m₁, by simp; omega⟩ : Fin (m₂ + 1)) = (⟨0, by omega⟩ : Fin m₂).succ :=
          Fin.ext (by simp [heq])
        rw [h1, h2, hpm, ← hq0]; exact hq2 ⟨0, by omega⟩
      · rw [hf_gt i.castSucc (by simp; omega), hf_gt i.succ (by simp; omega)]
        have h1 : (⟨i.castSucc.1 - m₁, by simp; omega⟩ : Fin (m₂ + 1)) =
            (⟨i.1 - m₁, by omega⟩ : Fin m₂).castSucc := Fin.ext (by simp)
        have h2 : (⟨i.succ.1 - m₁, by simp; omega⟩ : Fin (m₂ + 1)) =
            (⟨i.1 - m₁, by omega⟩ : Fin m₂).succ := Fin.ext (by simp; omega)
        rw [h1, h2]; exact hq2 ⟨i.1 - m₁, by omega⟩

lemma p1bStep3_chain_mono {ε : ControlRadius} {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) {x y : M}
    (h : P1BStep3SymEps1Chain r ε m₁ x y) :
    P1BStep3SymEps1Chain r ε m₂ x y := by
  have hpad : P1BStep3SymEps1Chain r ε (m₂ - m₁) y y :=
    ⟨fun _ => y, rfl, rfl, fun _ => by simp [(p1bEps1 ε).pos], fun _ => by simp [(p1bEps1 ε).pos]⟩
  have hm : m₁ + (m₂ - m₁) = m₂ := by omega
  exact hm ▸ p1bStep3_chain_trans h hpad

/-- Every compact set with `HasControlDiameter r ε_c C` admits an **open** neighborhood `U ⊇ C`
with the **exact same** `HasControlDiameter r ε_c U`! -/
theorem p1bStep3_compact_open_hasControlDiameter
    [TopologicalSpace M] (hr : Continuous r) (ε_c : ControlRadius) {C : Set M}
    (hC : IsCompact C) (hd : HasControlDiameter r ε_c C) :
    ∃ U : Set M, IsOpen U ∧ C ⊆ U ∧ HasControlDiameter r ε_c U := by
  let W : Set (M × M) := {p | dist (r p.1) (r p.2) < ε_c (r p.1)}
  have hW_open : IsOpen W :=
    isOpen_lt ((hr.comp continuous_fst).dist (hr.comp continuous_snd))
      (ε_c.continuous_toFun.comp (hr.comp continuous_fst))
  have hsub : C ×ˢ C ⊆ W := fun p hp => hd p.1 hp.1 p.2 hp.2
  obtain ⟨U₁, U₂, hU₁, hU₂, hCU₁, hCU₂, hprod⟩ := generalized_tube_lemma hC hC hW_open hsub
  exact ⟨U₁ ∩ U₂, hU₁.inter hU₂, subset_inter hCU₁ hCU₂,
    fun x hx y hy => hprod (show (x, y) ∈ U₁ ×ˢ U₂ from ⟨hx.1, hy.2⟩)⟩

/-- Quantitative scale gap: `p1bDeltaOut ε x ≤ p1bEps1 ε x / 30720`. -/
lemma p1bStep3_deltaOut_le_eps1_div (ε : ControlRadius) (x : HalfLine) :
    p1bDeltaOut ε x ≤ p1bEps1 ε x / 30720 := by
  have h1 : p1bDeltaOut ε x ≤ p1bEta0 ε x / 8 := by
    have h := chainControlRadius_le (p1bEta0 ε) (N := 2) (by omega) x
    simpa [p1bDeltaOut, show (4 : ℝ) * 2 = 8 by norm_num] using h
  have h2 : p1bEta0 ε x ≤ chainControlRadius (p1bEtaFill ε) 3 (by omega) x / 20 := by
    have h := chainControlRadius_le (chainControlRadius (p1bEtaFill ε) 3 (by omega))
      (N := 5) (by omega) x
    simpa [p1bEta0, show (4 : ℝ) * 5 = 20 by norm_num] using h
  have h3 : chainControlRadius (p1bEtaFill ε) 3 (by omega) x ≤ p1bEtaFill ε x / 12 := by
    have h := chainControlRadius_le (p1bEtaFill ε) (N := 3) (by omega) x
    simpa [show (4 : ℝ) * 3 = 12 by norm_num] using h
  have h4 : p1bEtaFill ε x ≤ p1bEps1 ε x / 16 := by
    have h := chainControlRadius_le (p1bEps1 ε) (N := 4) (by omega) x
    simpa [p1bEtaFill, show (4 : ℝ) * 4 = 16 by norm_num] using h
  linarith

end ChainAlgebra

/-! ## Section 2 — OAI Parallel Height-Translation Push-Off of Any Admissible Sub-Tower -/

section ParallelTowerShift

/-- Helper: if `f : ℝ × E → E` is `C^∞` with `f (0, y) = y` for all `y`, then near any compact
`K ⊆ E` there exist `s₀ > 0` and open `U₀ ⊇ K` such that for every `|s| < s₀`, `f (s, ·)` is
injective and has bijective `fderiv` on `U₀`. -/
private lemma p1bStep3_isotopy_inj_and_bij_near_compact
    (f : ℝ × complexTwoSpace → complexTwoSpace)
    (hf_cd : ContDiff ℝ ∞ f)
    (hf0 : ∀ y, f (0, y) = y)
    {K : Set complexTwoSpace} (hK : IsCompact K) :
    ∃ (s₀ : ℝ) (U₀ : Set complexTwoSpace),
      0 < s₀ ∧ IsOpen U₀ ∧ K ⊆ U₀ ∧
      (∀ s, |s| < s₀ → Set.InjOn (fun y => f (s, y)) U₀) ∧
      (∀ s, |s| < s₀ → ∀ y ∈ U₀, Function.Bijective (fderiv ℝ (fun x => f (s, x)) y)) := by
  classical
  -- Step 1: `fderiv ℝ (fun x => f (s, x)) y` is continuous in `(s, y)` and equals `id` at `s = 0`.
  have hfd_eq (s : ℝ) (y : complexTwoSpace) :
      fderiv ℝ (fun x => f (s, x)) y =
        (fderiv ℝ f (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ complexTwoSpace) := by
    have hc := (hf_cd.differentiable (by decide) (s, y)).hasFDerivAt.comp y
      ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y))
    change fderiv ℝ (f ∘ fun x => (s, x)) y = _
    rw [hc.fderiv]
    ext v <;> simp
  have hfd_zero (y : complexTwoSpace) :
      (fderiv ℝ f (0, y)).comp (ContinuousLinearMap.inr ℝ ℝ complexTwoSpace) =
        ContinuousLinearMap.id ℝ complexTwoSpace := by
    rw [← hfd_eq 0 y]
    have hfun : (fun x => f (0, x)) = id := funext hf0
    rw [hfun, fderiv_id]
  have hfd_cont : Continuous (fun p : ℝ × complexTwoSpace =>
      (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ ℝ complexTwoSpace)) := by
    have h1 : Continuous (fderiv ℝ f) := hf_cd.continuous_fderiv (by decide)
    exact ((ContinuousLinearMap.compL ℝ complexTwoSpace (ℝ × complexTwoSpace) complexTwoSpace).flip
      (ContinuousLinearMap.inr ℝ ℝ complexTwoSpace)).continuous.comp h1
  let G_bij : Set (ℝ × complexTwoSpace) :=
    {p | ‖(fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ ℝ complexTwoSpace) -
      ContinuousLinearMap.id ℝ complexTwoSpace‖ < 1 / 2}
  have hGbij_open : IsOpen G_bij :=
    isOpen_lt (hfd_cont.sub continuous_const).norm continuous_const
  have hGbij_sub : ({(0 : ℝ)} : Set ℝ) ×ˢ K ⊆ G_bij := by
    rintro ⟨s, y⟩ ⟨hs, _⟩
    have hs0 : s = 0 := hs; subst hs0
    simp [G_bij, hfd_zero y]
  obtain ⟨I₁, U₁, hI₁_o, hU₁_o, h0_I₁, hK_U₁, hIU₁⟩ :=
    generalized_tube_lemma isCompact_singleton hK hGbij_open hGbij_sub
  -- Step 2: `F(s, y) = (s, f(s, y))` has bijective `fderiv` at `(0, y)`, hence is locally injective.
  let F : ℝ × complexTwoSpace → ℝ × complexTwoSpace := fun p => (p.1, f p)
  have hF_cd : ContDiff ℝ ∞ F := contDiff_fst.prodMk hf_cd
  have hF_locInj : ∀ x ∈ K, ∃ V ∈ 𝓝 ((0 : ℝ), x), Set.InjOn F V := by
    intro x _
    have hstr : HasStrictFDerivAt F (fderiv ℝ F (0, x)) (0, x) :=
      hF_cd.contDiffAt.hasStrictFDerivAt_fderiv (by decide)
    have hbij : Function.Bijective (fderiv ℝ F (0, x)) := by
      have hfdF : fderiv ℝ F (0, x) =
          (ContinuousLinearMap.fst ℝ ℝ complexTwoSpace).prod (fderiv ℝ f (0, x)) :=
        ((ContinuousLinearMap.fst ℝ ℝ complexTwoSpace).hasFDerivAt.prodMk
          (hf_cd.differentiable (by decide) (0, x)).hasFDerivAt).fderiv
      have hinj : Function.Injective (fderiv ℝ F (0, x)).toLinearMap := by
        intro v₁ v₂ hv
        have hz : fderiv ℝ F (0, x) (v₁ - v₂) = 0 := by rw [map_sub, sub_eq_zero]; exact hv
        set v := v₁ - v₂
        rw [hfdF] at hz
        have hv1 : v.1 = 0 := congrArg Prod.fst hz
        have hv2_raw : fderiv ℝ f (0, x) (0, v.2) = 0 := by
          have : v = (0, v.2) := Prod.ext hv1 rfl
          rw [← this]; exact congrArg Prod.snd hz
        have hv2 : v.2 = 0 := by
          have := congrArg (fun L : complexTwoSpace →L[ℝ] complexTwoSpace => L v.2) (hfd_zero x)
          simpa using this.symm.trans hv2_raw
        exact sub_eq_zero.mp (Prod.ext hv1 hv2)
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ F (0, x))
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
    have hstr' : HasStrictFDerivAt F (e : (ℝ × complexTwoSpace) →L[ℝ] (ℝ × complexTwoSpace)) (0, x) :=
      hstr
    let hloc := hstr'.toOpenPartialHomeomorph F
    refine ⟨hloc.source, hloc.open_source.mem_nhds hstr'.mem_toOpenPartialHomeomorph_source, hloc.injOn⟩
  -- Step 3: Cover `K ×ˢ K` by open pairs preventing `f(s, x) = f(s, y)` with `x ≠ y`.
  let Bad : Set (ℝ × (complexTwoSpace × complexTwoSpace)) :=
    {t | t.2.1 ≠ t.2.2 → f (t.1, t.2.1) ≠ f (t.1, t.2.2)}
  have hGood_nhd : ∀ p ∈ K ×ˢ K, ∃ W ∈ 𝓝 ((0 : ℝ), p), W ⊆ Bad := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨V, hV, hV_inj⟩ := hF_locInj x hx
      rw [nhds_prod_eq] at hV
      obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.mp hV
      refine ⟨A ×ˢ (B ×ˢ B), prod_mem_nhds hA (prod_mem_nhds hB hB), ?_⟩
      rintro ⟨s, u, v⟩ ⟨hs, hu, hv⟩ huv heq
      have hFeq : F (s, u) = F (s, v) := Prod.ext rfl heq
      exact huv (congrArg Prod.snd (hV_inj (hAB ⟨hs, hu⟩) (hAB ⟨hs, hv⟩) hFeq))
    · have hcont : Continuous (fun t : ℝ × (complexTwoSpace × complexTwoSpace) =>
          f (t.1, t.2.1) - f (t.1, t.2.2)) :=
        (hf_cd.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).sub
          (hf_cd.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
      have hne : f (0, x) - f (0, y) ≠ 0 := by rw [hf0 x, hf0 y]; exact sub_ne_zero.mpr hxy
      have hW : {t : ℝ × (complexTwoSpace × complexTwoSpace) | f (t.1, t.2.1) - f (t.1, t.2.2) ≠ 0} ∈
          𝓝 ((0 : ℝ), (x, y)) :=
        (isOpen_ne.preimage hcont).mem_nhds hne
      exact ⟨_, hW, fun t ht _ heq => ht (sub_eq_zero.mpr heq)⟩
  -- Use open set `G_inj := interior Bad` containing `{0} ×ˢ (K ×ˢ K)`.
  have hGinj_sub : ({(0 : ℝ)} : Set ℝ) ×ˢ (K ×ˢ K) ⊆ interior Bad := by
    rintro ⟨s, p⟩ ⟨hs, hp⟩
    have hs0 : s = 0 := hs; subst hs0
    obtain ⟨W, hW, hWB⟩ := hGood_nhd p hp
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset hW hWB)
  obtain ⟨I₂, P₂, hI₂_o, hP₂_o, h0_I₂, hKK_P₂, hIP₂⟩ :=
    generalized_tube_lemma isCompact_singleton (hK.prod hK) isOpen_interior hGinj_sub
  obtain ⟨U₂, U₃, hU₂_o, hU₃_o, hK_U₂, hK_U₃, hU₂₃⟩ :=
    generalized_tube_lemma hK hK hP₂_o hKK_P₂
  obtain ⟨s₀, hs₀_pos, hs₀_sub⟩ := Metric.isOpen_iff.mp (hI₁_o.inter hI₂_o) 0 ⟨h0_I₁ rfl, h0_I₂ rfl⟩
  let U₀ : Set complexTwoSpace := U₁ ∩ (U₂ ∩ U₃)
  refine ⟨s₀, U₀, hs₀_pos, hU₁_o.inter (hU₂_o.inter hU₃_o),
    subset_inter hK_U₁ (subset_inter hK_U₂ hK_U₃), ?_, ?_⟩
  · intro s hs x hx y hy heq
    by_contra hne
    have hs_mem : s ∈ I₁ ∩ I₂ := hs₀_sub (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
    have hmem_bad : (s, (x, y)) ∈ Bad :=
      interior_subset (hIP₂ (show (s, (x, y)) ∈ I₂ ×ˢ P₂ from ⟨hs_mem.2, hU₂₃ ⟨hx.2.1, hy.2.2⟩⟩))
    exact hmem_bad hne heq
  · intro s hs y hy
    have hs_mem : s ∈ I₁ ∩ I₂ := hs₀_sub (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
    have hnorm : ‖fderiv ℝ (fun x => f (s, x)) y - ContinuousLinearMap.id ℝ complexTwoSpace‖ < 1 / 2 := by
      rw [hfd_eq s y]; exact hIU₁ ⟨hs_mem.1, hy.1⟩
    have hinj : Function.Injective (fderiv ℝ (fun x => f (s, x)) y).toLinearMap := by
      intro w₁ w₂ hw
      have hz : fderiv ℝ (fun x => f (s, x)) y (w₁ - w₂) = 0 := by rw [map_sub, sub_eq_zero]; exact hw
      set w := w₁ - w₂
      have hle := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (fun x => f (s, x)) y - ContinuousLinearMap.id ℝ complexTwoSpace) w
      simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply, hz,
        zero_sub, norm_neg] at hle
      have hw0 : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
      exact sub_eq_zero.mp (norm_eq_zero.mp hw0)
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **Unconditional Parallel Height-Translation Push-Off (`p1bStep3_tower_parallel_heightShift`)**:
Given ANY admissible OAI sub-tower `x : Tower`, open `W ⊇ x.attachingCircles`, and closed `Z_other`
disjoint from `x.attachingCircles`, yields a global `C^∞` `HeightTranslation` `q`, `s_max > 0`, and
open `W_base ⊇ x.attachingCircles` such that:
- `q.shift 0 = id`, `ContDiff ℝ ∞ q.flow`;
- for every `s` with `|s| < s_max`: `q.shift s` maps `W_base` into `W`, is injective on `W_base`,
  and has bijective `fderiv` at every `y ∈ W_base`;
- for every `s ≠ 0` with `|s| < s_max`: there exists an open `W_s ⊇ x.attachingCircles` (`W_s ⊆ W_base`)
  with **`Disjoint (q.shift s '' W_s) (x.support ∪ Z_other)`** (strictly avoiding even twisted `r₆.cap p`!);
- for distinct `s₁ ≠ s₂` with `|s₁|, |s₂| < s_max`:
  `Disjoint (q.shift s₁ '' x.attachingCircles) (q.shift s₂ '' x.attachingCircles)`;
- near `x.attachingBoundary` and EVERY `x.terminalBoundary t`, `q.shift s` agrees with the exact
  imaginary normal translation `(z, w) ↦ (z, w + Complex.I * s)`. -/
theorem p1bStep3_tower_parallel_heightShift
    (x : Tower) (hx_adm : x.Admissible)
    {W Z_other : Set complexTwoSpace}
    (hW_o : IsOpen W) (hW_sub : x.attachingCircles ⊆ W)
    (hZ_cl : IsClosed Z_other) (hZ_disj : Disjoint x.attachingCircles Z_other) :
    ∃ (q : HeightTranslation) (s_max : ℝ) (W_base : Set complexTwoSpace),
      0 < s_max ∧ IsOpen W_base ∧ x.attachingCircles ⊆ W_base ∧
      ContDiff ℝ ∞ q.flow ∧
      (∀ y, q.shift 0 y = y) ∧
      (∀ s, |s| < s_max → q.shift s '' W_base ⊆ W ∧
        Set.InjOn (q.shift s) W_base ∧
        ∀ y ∈ W_base, Function.Bijective (fderiv ℝ (q.shift s) y)) ∧
      (∀ s, |s| < s_max → s ≠ 0 → ∃ W_s : Set complexTwoSpace,
        IsOpen W_s ∧ x.attachingCircles ⊆ W_s ∧ W_s ⊆ W_base ∧
        Disjoint (q.shift s '' W_s) (x.support ∪ Z_other)) ∧
      (∀ s₁ s₂, |s₁| < s_max → |s₂| < s_max → s₁ ≠ s₂ →
        Disjoint (q.shift s₁ '' x.attachingCircles) (q.shift s₂ '' x.attachingCircles)) ∧
      (∀ᶠ p : ℝ × complexTwoSpace in 𝓝ˢ ({(0 : ℝ)} ×ˢ attachingCircle),
        q.shift p.1 (x.attachingBoundary.chart p.2) =
          x.attachingBoundary.chart (p.2.1, p.2.2 + Complex.I * p.1)) ∧
      (∀ t : x.Terminal, ∀ᶠ p : ℝ × complexTwoSpace in 𝓝ˢ ({(0 : ℝ)} ×ˢ attachingCircle),
        q.shift p.1 ((x.terminalBoundary t).chart p.2) =
          (x.terminalBoundary t).chart (p.2.1, p.2.2 + Complex.I * p.1)) := by
  classical
  have hKcpt : IsCompact x.attachingCircles := x.compact_sheets
  obtain ⟨q₀, hq0_tr, hq0_in, hq0_out⟩ := hx_adm.exists_adapted_translation
  obtain ⟨q, hq_tr, hq_germ, hq_glob⟩ := hq0_tr.extend hKcpt
  have hq_cd : ContDiff ℝ ∞ q.flow := contDiff_iff_contDiffAt.mpr fun z => by
    have hs : SmoothAt q.flow z := hq_glob.smoothAt z
    unfold SmoothAt at hs
    rw [ambientMap_vector] at hs
    exact hs.contDiffAt
  obtain ⟨s₀, U₀, hs₀_pos, hU₀_o, hK_U₀, hU₀_inj, hU₀_bij⟩ :=
    p1bStep3_isotopy_inj_and_bij_near_compact q.flow hq_cd hq_glob.initial hKcpt
  -- Open tube `I_W ×ˢ U_W ⊆ q.flow ⁻¹' (W ∩ Z_otherᶜ)` around `{0} ×ˢ x.attachingCircles`.
  have hWZ_sub : ({(0 : ℝ)} : Set ℝ) ×ˢ x.attachingCircles ⊆ q.flow ⁻¹' (W ∩ Z_otherᶜ) := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    have hs0 : s = 0 := hs; subst hs0
    change q.flow (0, y) ∈ W ∩ Z_otherᶜ
    rw [hq_glob.initial y]
    exact ⟨hW_sub hy, Set.disjoint_left.mp hZ_disj hy⟩
  obtain ⟨I_W, U_W, hIW_o, hUW_o, h0_IW, hK_UW, hIUW⟩ :=
    generalized_tube_lemma isCompact_singleton hKcpt
      ((hW_o.inter hZ_cl.isOpen_compl).preimage hq_cd.continuous) hWZ_sub
  -- Pairwise disjointness from `x.support` (taking `A = attachingCircles, B = support`).
  have hSep := hq_tr.separate hq_glob hKcpt x.compact_support
    x.attachingCircles_in Subset.rfl inter_subset_left
  rw [show (0 : ℝ × ℝ) = (0, 0) from rfl, nhds_prod_eq] at hSep
  obtain ⟨B₁, hB₁, B₂, hB₂, hBsep⟩ := mem_prod_iff.mp hSep
  have hNhd0 : I_W ∩ (B₁ ∩ B₂) ∈ 𝓝 (0 : ℝ) :=
    inter_mem (hIW_o.mem_nhds (h0_IW rfl)) (inter_mem hB₁ hB₂)
  obtain ⟨s₁, hs₁_pos, hs₁_sub⟩ := Metric.mem_nhds_iff.mp hNhd0
  let s_max : ℝ := min s₀ s₁
  have hsmax_pos : 0 < s_max := lt_min hs₀_pos hs₁_pos
  let W_base : Set complexTwoSpace := U₀ ∩ U_W
  have hmem_s : ∀ s, |s| < s_max → s ∈ I_W ∩ (B₁ ∩ B₂) := fun s hs =>
    hs₁_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact lt_of_lt_of_le hs (min_le_right _ _))
  have h0_mem : (0 : ℝ) ∈ I_W ∩ (B₁ ∩ B₂) := hmem_s 0 (by simpa using hsmax_pos)
  have hq_in : q.AdaptedCircle x.attachingBoundary :=
    hq0_in.replace (hq_germ.mono x.inlet_subset_sheets)
  have hq_out : ∀ t : x.Terminal, q.AdaptedCircle (x.terminalBoundary t) := fun t =>
    (hq0_out t).replace (hq_germ.mono (x.outlet_subset_sheets t))
  refine ⟨q, s_max, W_base, hsmax_pos, hU₀_o.inter hUW_o, subset_inter hK_U₀ hK_UW,
    hq_cd, hq_glob.initial, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hs0 : |s| < s₀ := lt_of_lt_of_le hs (min_le_left _ _)
    have hsm := hmem_s s hs
    exact ⟨by rintro _ ⟨y, hy, rfl⟩; exact (hIUW ⟨hsm.1, hy.2⟩).1,
      (hU₀_inj s hs0).mono inter_subset_left,
      fun y hy => hU₀_bij s hs0 y hy.1⟩
  · intro s hs hsne
    have hsm := hmem_s s hs
    have hdisj_sup : Disjoint (q.shift s '' x.attachingCircles) x.support := by
      have h := @hBsep (s, 0) ⟨hsm.2.1, h0_mem.2.2⟩ hsne
      simpa [hq_glob.step_zero] using h
    have hdisj_Z : Disjoint (q.shift s '' x.attachingCircles) Z_other :=
      Set.disjoint_left.mpr fun _ ⟨y, hy, hyEq⟩ => hyEq ▸ (hIUW ⟨hsm.1, hK_UW hy⟩).2
    let W_s : Set complexTwoSpace :=
      W_base ∩ (q.shift s) ⁻¹' (x.support ∪ Z_other)ᶜ
    have hWs_o : IsOpen W_s :=
      (hU₀_o.inter hUW_o).inter
        ((x.compact_support.isClosed.union hZ_cl).isOpen_compl.preimage
          (hq_cd.continuous.comp (continuous_const.prodMk continuous_id)))
    refine ⟨W_s, hWs_o, fun y hy => ⟨⟨hK_U₀ hy, hK_UW hy⟩, ?_⟩, inter_subset_left,
      Set.disjoint_left.mpr fun _ ⟨y, hy, hyEq⟩ hmem => hy.2 (hyEq ▸ hmem)⟩
    rintro (h1 | h2)
    · exact Set.disjoint_left.mp hdisj_sup ⟨y, hy, rfl⟩ h1
    · exact Set.disjoint_left.mp hdisj_Z ⟨y, hy, rfl⟩ h2
  · intro s₁' s₂' h1 h2 hne
    have hm1 := hmem_s s₁' h1
    have hm2 := hmem_s s₂' h2
    exact (@hBsep (s₁', s₂') ⟨hm1.2.1, hm2.2.2⟩ hne).mono_right (image_mono x.attachingCircles_in)
  · rw [eventually_nhdsSet_iff_forall]
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    have hs0 : s = 0 := hs; subst hs0
    exact (hq_in z hz).intertwinesTranslations
  · intro t
    rw [eventually_nhdsSet_iff_forall]
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    have hs0 : s = 0 := hs; subst hs0
    exact (hq_out t z hz).intertwinesTranslations

end ParallelTowerShift

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_compact_open_hasControlDiameter
#print axioms Poincare4DModern.Core.p1bStep3_deltaOut_le_eps1_div
#print axioms Poincare4DModern.Core.p1bStep3_tower_parallel_heightShift
