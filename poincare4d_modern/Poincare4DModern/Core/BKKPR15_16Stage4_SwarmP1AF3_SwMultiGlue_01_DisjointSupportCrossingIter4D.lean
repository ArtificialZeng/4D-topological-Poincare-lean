/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_01A_SupportBandsAndDonorPairs4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_01B_GuardedExitPathClear4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_FramedSelfRim4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_07A_ControlledDistinctBBTransfer4D

/-!
# Frontier #3 Path Alpha — `SwMultiGlue_01`: Finite `Fin N` Disjoint-Support Multi-Crossing Induction & `V3B` Preservation
(`BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_01_DisjointSupportCrossingIter4D`)

Compact (<28 KB) finite multi-crossing induction module uniting `SwMultiGlue_01A` (disjoint support
balls in `{‖u‖ < 1/2}`, `#233`/`#235` exterior radial bands, reserved donor pairs `(D_{p,+}, D_{p,-})`)
and `SwMultiGlue_01B` (guarded local-exit & convex `hPath_clear`):

1. `swMultiGlue_patch_one_ball`: splices one regular localized framed-disc replacement `W_loc` into
   `W_cur` inside `ball u r ⊂ ball 0 (1/2)` across the open collar `{r_in < ‖fst z - u‖ < r}`
   (covering BOTH global ambient diffeos AND chart-local self-hit / 2-hit finger pushes!).
2. `swMultiGlue_fin_crossing_induction`: finite `Fin N` induction composing `N` localized crossing
   updates (A–A, A–B, B–B, distinct `x ≠ y`, AND self-hit `x = y` simultaneously!), preserving
   `{1/2 ≤ ‖u‖}` identically (`#237`), fixing all retained partner sheets outside `⋃ i, closedBall (u i) (r_in i)`,
   and agreeing verbatim with `W_step i` inside `ball (u i) (r i)`.
3. `swMultiGlue_fin_crossing_induction_of_diffeos`: 1-call specialization to localized `SmoothDiffeo4D M` steps.
4. `swMultiGlue_fin_crossing_invariants`: proves `Z_fixed`-clearance, `{1/2 ≤ ‖u‖ < 1}` `K_bB`-clearance
   (`hOuter_clear`), `K_bB` confinement to isolated interior boxes `B_box i ⊆ ball (u i) (r_in i)`,
   global `hFiber_iff`, simultaneous distinct + self-hit crossing deletion on `W_N.core`, AND
   regular source-rim annuli via compiled `CdxAstra25_FramedSelfRim4D.cdxAstra25_regular_self_source_annulus`.
5. `swMultiGlue_fin_crossing_v3b_package`: 1-call master bundle combining `swMultiGlue_fin_crossing_induction`,
   `swMultiGlue_fin_crossing_invariants`, and `swMultiGlue_fin_crossing_hPath_clear_of_localExit`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical unitInterval

section MultiCrossingInduction

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Splices one regular localized framed-disc replacement `W_loc` into `W_cur` inside `ball u r`,
given that `W_loc` and `W_cur` agree on `{r_in ≤ ‖fst z - u‖ < r}` (`r_in < r`) and
`closedBall u r ⊆ ball 0 (1/2)`. Works identically for both ambient diffeos AND chart-local
self-hit / 2-hit finger pushes. -/
def swMultiGlue_patch_one_ball {K : Set M} {b : FramedDiskBoundary M K}
    (W_cur W_loc : CInfFramedDisc b)
    (hCur_bij : ∀ p : StandardHandle, Bijective
      (fderiv ℝ (chartAt Euc4 (W_cur.extMap (handleToEuc4 p)) ∘ W_cur.extMap) (handleToEuc4 p)))
    (hLoc_bij : ∀ p : StandardHandle, Bijective
      (fderiv ℝ (chartAt Euc4 (W_loc.extMap (handleToEuc4 p)) ∘ W_loc.extMap) (handleToEuc4 p)))
    (u : Euc 2) {r_in r : ℝ} (hr_lt : r_in < r)
    (hBall_half : closedBall u r ⊆ ball (0 : Euc 2) (1 / 2))
    (hOverlap : ∀ z : Euc4, r_in ≤ ‖(euc4ToEuc2Prod z).1 - u‖ →
      ‖(euc4ToEuc2Prod z).1 - u‖ < r → W_loc.extMap z = W_cur.extMap z) :
    { W_next : CInfFramedDisc b //
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1 - u‖ < r → W_next.extMap z = W_loc.extMap z) ∧
      (∀ z : Euc4, r_in ≤ ‖(euc4ToEuc2Prod z).1 - u‖ → W_next.extMap z = W_cur.extMap z) ∧
      (∀ p : StandardHandle, Bijective
        (fderiv ℝ (chartAt Euc4 (W_next.extMap (handleToEuc4 p)) ∘ W_next.extMap) (handleToEuc4 p))) } := by
  classical
  let extN : Euc4 → M := fun z =>
    if ‖(euc4ToEuc2Prod z).1 - u‖ < r then W_loc.extMap z else W_cur.extMap z
  have hIn : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1 - u‖ < r → extN z = W_loc.extMap z :=
    fun z hz => if_pos hz
  have hOut : ∀ z : Euc4, r_in ≤ ‖(euc4ToEuc2Prod z).1 - u‖ → extN z = W_cur.extMap z := fun z hz => by
    dsimp only [extN]
    split_ifs with hlt
    · exact hOverlap z hz hlt
    · rfl
  let U_in : Set Euc4 := {z | ‖euc4FstCLM z - u‖ < r}
  let U_out : Set Euc4 := {z | r_in < ‖euc4FstCLM z - u‖}
  have hUin_open : IsOpen U_in := isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const
  have hUout_open : IsOpen U_out := isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm
  have hEv_in : ∀ z ∈ U_in, extN =ᶠ[𝓝 z] W_loc.extMap := fun z hz =>
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U_in, hUin_open.mem_nhds hz, fun w hw => hIn w hw⟩
  have hEv_out : ∀ z ∈ U_out, extN =ᶠ[𝓝 z] W_cur.extMap := fun z hz =>
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U_out, hUout_open.mem_nhds hz, fun w hw => hOut w (le_of_lt hw)⟩
  have hCD : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extN := fun z => by
    by_cases hz : ‖euc4FstCLM z - u‖ < r
    · exact W_loc.contMDiff_extMap.contMDiffAt.congr_of_eventuallyEq (hEv_in z hz)
    · have hout : z ∈ U_out := by change r_in < ‖euc4FstCLM z - u‖; linarith
      exact W_cur.contMDiff_extMap.contMDiffAt.congr_of_eventuallyEq (hEv_out z hout)
  let framN : C(StandardHandle, M) := ⟨fun p => extN (handleToEuc4 p),
    hCD.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  have hAtt_out : ∀ p : attachingRegion, r ≤ ‖(p.1.1 : Euc 2) - u‖ := fun p => by
    by_contra hlt; push Not at hlt
    have hlt_half : ‖(p.1.1 : Euc 2)‖ < 1 / 2 :=
      mem_ball_zero_iff.mp (hBall_half (mem_closedBall_iff_norm.mpr hlt.le))
    linarith [mem_sphere_zero_iff_norm.mp p.2]
  have hLocInj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, InjOn framN U := fun p => by
    by_cases hp : ‖(p.1 : Euc 2) - u‖ < r
    · obtain ⟨V, hV, hinj⟩ := W_loc.locally_injective p
      let Wset : Set StandardHandle := {q | ‖(q.1 : Euc 2) - u‖ < r}
      have hWopen : IsOpen Wset :=
        isOpen_lt ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm continuous_const
      refine ⟨V ∩ Wset, Filter.inter_mem hV (hWopen.mem_nhds hp), fun a ha b hb hab => ?_⟩
      apply hinj ha.1 hb.1
      have ha' : framN a = W_loc.framing a := by
        change extN (handleToEuc4 a) = _
        rw [hIn _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using ha.2), W_loc.extMap_eq]
      have hb' : framN b = W_loc.framing b := by
        change extN (handleToEuc4 b) = _
        rw [hIn _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hb.2), W_loc.extMap_eq]
      rwa [ha', hb'] at hab
    · have hp_out : r_in < ‖(p.1 : Euc 2) - u‖ := by linarith
      obtain ⟨V, hV, hinj⟩ := W_cur.locally_injective p
      let Wset : Set StandardHandle := {q | r_in < ‖(q.1 : Euc 2) - u‖}
      have hWopen : IsOpen Wset :=
        isOpen_lt continuous_const ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
      refine ⟨V ∩ Wset, Filter.inter_mem hV (hWopen.mem_nhds hp_out), fun a ha b hb hab => ?_⟩
      apply hinj ha.1 hb.1
      have ha' : framN a = W_cur.framing a := by
        change extN (handleToEuc4 a) = _
        rw [hOut _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using ha.2.le), W_cur.extMap_eq]
      have hb' : framN b = W_cur.framing b := by
        change extN (handleToEuc4 b) = _
        rw [hOut _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hb.2.le), W_cur.extMap_eq]
      rwa [ha', hb'] at hab
  have hDisjK : Disjoint (Set.range framN) K := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hxK
    change extN (handleToEuc4 p) ∈ K at hxK
    by_cases hp : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - u‖ < r
    · rw [hIn _ hp, W_loc.extMap_eq] at hxK
      exact Set.disjoint_left.mp W_loc.disjoint_K ⟨p, rfl⟩ hxK
    · rw [hOut _ (by linarith), W_cur.extMap_eq] at hxK
      exact Set.disjoint_left.mp W_cur.disjoint_K ⟨p, rfl⟩ hxK
  have hBij : ∀ p : StandardHandle, Bijective
      (fderiv ℝ (chartAt Euc4 (extN (handleToEuc4 p)) ∘ extN) (handleToEuc4 p)) := fun p => by
    let z := handleToEuc4 p
    by_cases hz : ‖euc4FstCLM z - u‖ < r
    · have hev := hEv_in z hz
      have hval : extN z = W_loc.extMap z := hev.self_of_nhds
      have hcomp : (chartAt Euc4 (extN z) ∘ extN) =ᶠ[𝓝 z] (chartAt Euc4 (W_loc.extMap z) ∘ W_loc.extMap) := by
        rw [hval]; exact hev.fun_comp (chartAt Euc4 (W_loc.extMap z))
      rw [hcomp.fderiv_eq]; exact hLoc_bij p
    · have hout : z ∈ U_out := by change r_in < ‖euc4FstCLM z - u‖; linarith
      have hev := hEv_out z hout
      have hval : extN z = W_cur.extMap z := hev.self_of_nhds
      have hcomp : (chartAt Euc4 (extN z) ∘ extN) =ᶠ[𝓝 z] (chartAt Euc4 (W_cur.extMap z) ∘ W_cur.extMap) := by
        rw [hval]; exact hev.fun_comp (chartAt Euc4 (W_cur.extMap z))
      rw [hcomp.fderiv_eq]; exact hCur_bij p
  let W_next : CInfFramedDisc b :=
    { framing := framN
      agrees_boundary := fun p => by
        change extN (handleToEuc4 p.1) = b.map p
        have hp : r_in ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1 - u‖ := by
          rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hAtt_out p]
        rw [hOut _ hp, W_cur.extMap_eq, W_cur.agrees_boundary p]
      disjoint_K := hDisjK
      locally_injective := hLocInj
      extMap := extN
      contMDiff_extMap := hCD
      extMap_eq := fun _ => rfl }
  exact ⟨W_next, hIn, hOut, hBij⟩

/-- **Finite `Fin N` Disjoint-Support Multi-Crossing Induction (`swMultiGlue_fin_crossing_induction`)**:
Iteratively composes `N` arbitrary localized regular framed-disc updates `W_step : Fin N → CInfFramedDisc b`
supported inside pairwise-disjoint interior balls `closedBall (u i) (r i) ⊆ ball 0 (1/2)` (handling
A–A, A–B, B–B, distinct `x ≠ y`, AND self-hit `x = y` simultaneously!). Preserves `{1/2 ≤ ‖u‖}`
identically (`#237`), fixes all retained partner sheets outside `⋃ i, closedBall (u i) (r_in i)`,
and matches `W_step i` verbatim inside `ball (u i) (r i)`. -/
theorem swMultiGlue_fin_crossing_induction {K : Set M} {b : FramedDiskBoundary M K}
    (W₀ : CInfFramedDisc b)
    (hW₀_bij : ∀ p : StandardHandle, Bijective
      (fderiv ℝ (chartAt Euc4 (W₀.extMap (handleToEuc4 p)) ∘ W₀.extMap) (handleToEuc4 p)))
    {N : ℕ} (u : Fin N → Euc 2) (r_in r : Fin N → ℝ)
    (hr_lt : ∀ i, r_in i < r i)
    (hBall_half : ∀ i, closedBall (u i) (r i) ⊆ ball (0 : Euc 2) (1 / 2))
    (hDisj : Pairwise fun i j => Disjoint (closedBall (u i) (r i)) (closedBall (u j) (r j)))
    (W_step : Fin N → CInfFramedDisc b)
    (hStep_bij : ∀ i (p : StandardHandle), Bijective
      (fderiv ℝ (chartAt Euc4 ((W_step i).extMap (handleToEuc4 p)) ∘ (W_step i).extMap) (handleToEuc4 p)))
    (hStep_eq : ∀ i (z : Euc4), r_in i ≤ ‖(euc4ToEuc2Prod z).1 - u i‖ →
      (W_step i).extMap z = W₀.extMap z) :
    ∃ W_N : CInfFramedDisc b,
      (∀ p : StandardHandle, Bijective
        (fderiv ℝ (chartAt Euc4 (W_N.extMap (handleToEuc4 p)) ∘ W_N.extMap) (handleToEuc4 p))) ∧
      (∀ i (z : Euc4), ‖(euc4ToEuc2Prod z).1 - u i‖ < r i → W_N.extMap z = (W_step i).extMap z) ∧
      (∀ z : Euc4, (∀ i, r_in i ≤ ‖(euc4ToEuc2Prod z).1 - u i‖) → W_N.extMap z = W₀.extMap z) ∧
      (∀ z : Euc4, (1 / 2 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1‖ → W_N.extMap z = W₀.extMap z) ∧
      (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → W_N.framing p = W₀.framing p) := by
  suffices hInd : ∀ (k : ℕ) (hk : k ≤ N),
      ∃ W_k : CInfFramedDisc b,
        (∀ p : StandardHandle, Bijective
          (fderiv ℝ (chartAt Euc4 (W_k.extMap (handleToEuc4 p)) ∘ W_k.extMap) (handleToEuc4 p))) ∧
        (∀ (i : Fin N), i.val < k → ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1 - u i‖ < r i →
          W_k.extMap z = (W_step i).extMap z) ∧
        (∀ z : Euc4, (∀ (i : Fin N), i.val < k → r_in i ≤ ‖(euc4ToEuc2Prod z).1 - u i‖) →
          W_k.extMap z = W₀.extMap z) by
    obtain ⟨W_N, hbij, hin, hout⟩ := hInd N le_rfl
    have hHalf : ∀ z : Euc4, (1 / 2 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1‖ → W_N.extMap z = W₀.extMap z := by
      intro z hz
      apply hout z
      intro i _
      by_contra hlt; push Not at hlt
      have hmem : (euc4ToEuc2Prod z).1 ∈ closedBall (u i) (r i) :=
        mem_closedBall_iff_norm.mpr (hlt.le.trans (hr_lt i).le)
      linarith [mem_ball_zero_iff.mp (hBall_half i hmem)]
    refine ⟨W_N, hbij, fun i => hin i i.isLt, fun z hz => hout z (fun i _ => hz i), hHalf, fun p hp => ?_⟩
    rw [← W_N.extMap_eq p, ← W₀.extMap_eq p]
    exact hHalf (handleToEuc4 p) (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp)
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨W₀, hW₀_bij, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨W_k, hWk_bij, hWk_in, hWk_out⟩ := ih (Nat.le_of_succ_le hk)
    let ik : Fin N := ⟨k, hk⟩
    have hOverlap : ∀ z : Euc4, r_in ik ≤ ‖(euc4ToEuc2Prod z).1 - u ik‖ →
        ‖(euc4ToEuc2Prod z).1 - u ik‖ < r ik → (W_step ik).extMap z = W_k.extMap z := by
      intro z hz_ge hz_lt
      rw [hStep_eq ik z hz_ge, hWk_out z]
      intro j hj
      by_contra hlt; push Not at hlt
      have hne : j ≠ ik := fun h => by subst h; exact Nat.lt_irrefl _ hj
      exact Set.disjoint_left.mp (hDisj hne)
        (mem_closedBall_iff_norm.mpr (hlt.le.trans (hr_lt j).le))
        (mem_closedBall_iff_norm.mpr hz_lt.le)
    obtain ⟨W_next, hN_in, hN_out, hN_bij⟩ :=
      swMultiGlue_patch_one_ball W_k (W_step ik) hWk_bij (hStep_bij ik) (u ik)
        (hr_lt ik) (hBall_half ik) hOverlap
    refine ⟨W_next, hN_bij, fun i hi z hz => ?_, fun z hz => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · have hne : i ≠ ik := fun h => by subst h; exact Nat.lt_irrefl _ hlt
        have hout_ik : r_in ik ≤ ‖(euc4ToEuc2Prod z).1 - u ik‖ := by
          by_contra hlt'; push Not at hlt'
          exact Set.disjoint_left.mp (hDisj hne)
            (mem_closedBall_iff_norm.mpr hz.le)
            (mem_closedBall_iff_norm.mpr (hlt'.le.trans (hr_lt ik).le))
        rw [hN_out z hout_ik, hWk_in i hlt z hz]
      · have hieq : i = ik := Fin.ext heq; subst hieq; exact hN_in z hz
    · rw [hN_out z (hz ik (Nat.lt_succ_self k)), hWk_out z (fun j hj => hz j (Nat.lt_succ_of_lt hj))]

/-- 1-call specialization of `swMultiGlue_fin_crossing_induction` when each step `i : Fin N` is
given by a localized ambient `SmoothDiffeo4D M` (`Ψ i`) fixing `W₀.extMap z` whenever
`r_in i ≤ ‖(euc4ToEuc2Prod z).1 - u i‖`. -/
theorem swMultiGlue_fin_crossing_induction_of_diffeos {K : Set M} {b : FramedDiskBoundary M K}
    (W₀ : CInfFramedDisc b)
    (hW₀_bij : ∀ p : StandardHandle, Bijective
      (fderiv ℝ (chartAt Euc4 (W₀.extMap (handleToEuc4 p)) ∘ W₀.extMap) (handleToEuc4 p)))
    {N : ℕ} (u : Fin N → Euc 2) (r_in r : Fin N → ℝ)
    (hr_lt : ∀ i, r_in i < r i)
    (hBall_half : ∀ i, closedBall (u i) (r i) ⊆ ball (0 : Euc 2) (1 / 2))
    (hDisj : Pairwise fun i j => Disjoint (closedBall (u i) (r i)) (closedBall (u j) (r j)))
    (Ψ : Fin N → SmoothDiffeo4D M)
    (hΨ_K : ∀ i, Disjoint (Ψ i '' Set.range W₀.framing) K)
    (hΨ_out : ∀ i (z : Euc4), r_in i ≤ ‖(euc4ToEuc2Prod z).1 - u i‖ → Ψ i (W₀.extMap z) = W₀.extMap z) :
    ∃ W_N : CInfFramedDisc b,
      (∀ p : StandardHandle, Bijective
        (fderiv ℝ (chartAt Euc4 (W_N.extMap (handleToEuc4 p)) ∘ W_N.extMap) (handleToEuc4 p))) ∧
      (∀ i (z : Euc4), ‖(euc4ToEuc2Prod z).1 - u i‖ < r i → W_N.extMap z = Ψ i (W₀.extMap z)) ∧
      (∀ z : Euc4, (∀ i, r_in i ≤ ‖(euc4ToEuc2Prod z).1 - u i‖) → W_N.extMap z = W₀.extMap z) ∧
      (∀ z : Euc4, (1 / 2 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1‖ → W_N.extMap z = W₀.extMap z) ∧
      (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → W_N.framing p = W₀.framing p) := by
  have hb_fix : ∀ i (p : attachingRegion), Ψ i (b.map p) = b.map p := fun i p => by
    rw [← W₀.agrees_boundary p, ← W₀.extMap_eq p.1]
    apply hΨ_out i (handleToEuc4 p.1)
    rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    by_contra hlt; push Not at hlt
    have hmem : (p.1.1 : Euc 2) ∈ closedBall (u i) (r i) :=
      mem_closedBall_iff_norm.mpr (hlt.le.trans (hr_lt i).le)
    linarith [mem_ball_zero_iff.mp (hBall_half i hmem), mem_sphere_zero_iff_norm.mp p.2]
  let pushed (i : Fin N) :=
    sub25BInj_cinfFramedDisc_mapDiffeoRel W₀ hW₀_bij (Ψ i) (hΨ_K i) (hb_fix i)
  have hExt (i : Fin N) (z : Euc4) : (pushed i).1.extMap z = Ψ i (W₀.extMap z) := rfl
  obtain ⟨W_N, hbij, hin, hout, hhalf, hfr⟩ :=
    swMultiGlue_fin_crossing_induction W₀ hW₀_bij u r_in r hr_lt hBall_half hDisj
      (fun i => (pushed i).1) (fun i => (pushed i).2.2.2.2.2)
      (fun i z hz => (hExt i z).trans (hΨ_out i z hz))
  exact ⟨W_N, hbij, fun i z hz => (hin i z hz).trans (hExt i z), hout, hhalf, hfr⟩

/-- **Global `hFiber_iff`, `hOuter_clear (1/2)`, `Z_fixed`-Clearance, Distinct+Self-Hit Crossing
Deletion, & Regular Source-Rim Annuli** for the `Fin N` composite framed disc `W_N`. -/
theorem swMultiGlue_fin_crossing_invariants {K : Set M} {b : FramedDiskBoundary M K}
    (W₀ W_N : CInfFramedDisc b)
    (hWN_bij : ∀ p : StandardHandle, Bijective
      (fderiv ℝ (chartAt Euc4 (W_N.extMap (handleToEuc4 p)) ∘ W_N.extMap) (handleToEuc4 p)))
    {N : ℕ} (u : Fin N → Euc 2) (r_in r : Fin N → ℝ)
    (hr_lt : ∀ i, r_in i < r i)
    (hBall_half : ∀ i, closedBall (u i) (r i) ⊆ ball (0 : Euc 2) (1 / 2))
    (W_step : Fin N → CInfFramedDisc b)
    (hWN_in : ∀ i (z : Euc4), ‖(euc4ToEuc2Prod z).1 - u i‖ < r i → W_N.extMap z = (W_step i).extMap z)
    (hWN_out : ∀ z : Euc4, (∀ i, r_in i ≤ ‖(euc4ToEuc2Prod z).1 - u i‖) → W_N.extMap z = W₀.extMap z)
    {Z_fixed K_bB : Set M}
    (hW₀_Z : Disjoint (Set.range W₀.core) Z_fixed)
    (hStep_Z : ∀ i, Disjoint (Set.range (W_step i).core) Z_fixed)
    (B_box : Fin N → Set (Euc 2))
    (hBox_sub : ∀ i, B_box i ⊆ ball (u i) (r_in i))
    (hW₀_bB : ∀ (w : Euc 2) (v : ClosedD2), ‖w‖ < 1 → W₀.extMap (euc2ProdToEuc4 (w, v.1)) ∉ K_bB)
    (hStep_bB_out : ∀ i (w : Euc 2) (v : ClosedD2), ‖w‖ < 1 → w ∉ B_box i →
      (W_step i).extMap (euc2ProdToEuc4 (w, v.1)) ∉ K_bB)
    (hStep_fiber : ∀ i (w : Euc 2), w ∈ B_box i → ∀ v : ClosedD2,
      (W_step i).extMap (euc2ProdToEuc4 (w, v.1)) ∈ K_bB ↔
      (W_step i).extMap (euc2ProdToEuc4 (w, 0)) ∈ K_bB) :
    Disjoint (Set.range W_N.core) Z_fixed ∧
    (∀ (w : Euc 2) (v : ClosedD2), (1 / 2 : ℝ) ≤ ‖w‖ → ‖w‖ < 1 →
      W_N.extMap (euc2ProdToEuc4 (w, v.1)) ∉ K_bB) ∧
    (∀ (w : Euc 2) (v : ClosedD2), ‖w‖ < 1 →
      W_N.extMap (euc2ProdToEuc4 (w, v.1)) ∈ K_bB → ∃ i, w ∈ B_box i) ∧
    (∀ (w : Euc 2), ‖w‖ < 1 → ∀ v : ClosedD2,
      W_N.extMap (euc2ProdToEuc4 (w, v.1)) ∈ K_bB ↔
      W_N.extMap (euc2ProdToEuc4 (w, 0)) ∈ K_bB) ∧
    (∀ (i : Fin N) (d q : ℝ), 0 < d → 2 * d < r i → 0 < q → q ≤ 1 / 2 →
      InjOn (W_step i).framing (cdxAstra25_selfSourceBand (u i) d q) →
      ∃ A : Cdx25B2RegularAnnulus M,
        A.F = W_N.extMap ∘ affDisc4D (u i) d ∘ scaleV4D q ∧
        A.F '' cdx25B_annulus ⊆ W_N.framing '' cdxAstra25_selfSourceBand (u i) d q) := by
  have hZ : Disjoint (Set.range W_N.core) Z_fixed := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, rfl⟩ hz
    rw [← W_N.extMap_eq (w, ⟨0, mem_closedBall_self zero_le_one⟩)] at hz
    by_cases hmem : ∃ i, ‖w.1 - u i‖ < r_in i
    · obtain ⟨i, hi⟩ := hmem
      have hlt : ‖(euc4ToEuc2Prod (handleToEuc4 (w, ⟨0, mem_closedBall_self zero_le_one⟩))).1 - u i‖ < r i := by
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hi.trans (hr_lt i)
      rw [hWN_in i _ hlt, (W_step i).extMap_eq] at hz
      exact Set.disjoint_left.mp (hStep_Z i) ⟨w, rfl⟩ hz
    · push Not at hmem
      rw [hWN_out _ (fun i => by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hmem i),
        W₀.extMap_eq] at hz
      exact Set.disjoint_left.mp hW₀_Z ⟨w, rfl⟩ hz
  have hConf : ∀ (w : Euc 2) (v : ClosedD2), ‖w‖ < 1 →
      W_N.extMap (euc2ProdToEuc4 (w, v.1)) ∈ K_bB → ∃ i, w ∈ B_box i := by
    intro w v hw hmem
    by_cases hin : ∃ i, ‖w - u i‖ < r_in i
    · obtain ⟨i, hi⟩ := hin
      rw [hWN_in i _ (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hi.trans (hr_lt i))] at hmem
      by_contra hnot; push Not at hnot
      exact hStep_bB_out i w v hw (hnot i) hmem
    · push Not at hin
      rw [hWN_out _ (fun i => by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hin i)] at hmem
      exact absurd hmem (hW₀_bB w v hw)
  have hOut : ∀ (w : Euc 2) (v : ClosedD2), (1 / 2 : ℝ) ≤ ‖w‖ → ‖w‖ < 1 →
      W_N.extMap (euc2ProdToEuc4 (w, v.1)) ∉ K_bB := fun w v hhalf hw hmem => by
    obtain ⟨i, hi⟩ := hConf w v hw hmem
    have hlt : ‖w - u i‖ < r_in i := mem_ball_iff_norm.mp (hBox_sub i hi)
    linarith [mem_ball_zero_iff.mp (hBall_half i (mem_closedBall_iff_norm.mpr (hlt.le.trans (hr_lt i).le)))]
  have hFib : ∀ (w : Euc 2), ‖w‖ < 1 → ∀ v : ClosedD2,
      W_N.extMap (euc2ProdToEuc4 (w, v.1)) ∈ K_bB ↔
      W_N.extMap (euc2ProdToEuc4 (w, 0)) ∈ K_bB := by
    intro w hw v
    by_cases hbox : ∃ i, w ∈ B_box i
    · obtain ⟨i, hi⟩ := hbox
      have hlt : ‖w - u i‖ < r i := (mem_ball_iff_norm.mp (hBox_sub i hi)).trans (hr_lt i)
      rw [hWN_in i _ (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hlt),
        hWN_in i _ (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hlt)]
      exact hStep_fiber i w hi v
    · have h0 : W_N.extMap (euc2ProdToEuc4 (w, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1)) ∉ K_bB :=
        fun hm => hbox (hConf w ⟨0, mem_closedBall_self zero_le_one⟩ hw hm)
      have hv : W_N.extMap (euc2ProdToEuc4 (w, v.1)) ∉ K_bB := fun hm => hbox (hConf w v hw hm)
      exact iff_of_false hv h0
  refine ⟨hZ, hOut, hConf, hFib, fun i d q hd h2d hq hq2 hinj => ?_⟩
  have hr_pos : 0 < r i := by linarith
  have hu_in : ‖u i‖ + 2 * d < 1 := by
    let e₀ : Euc 2 := WithLp.toLp 2 ![1, 0]
    have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
    let dir : Euc 2 := if u i = 0 then e₀ else ‖u i‖⁻¹ • u i
    have hdir : ‖dir‖ = 1 := by
      dsimp only [dir]
      split_ifs with h0
      · exact he₀
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
    have hmem : u i + r i • dir ∈ closedBall (u i) (r i) := by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr_pos.le, hdir, mul_one]
    have hsum : ‖u i + r i • dir‖ = ‖u i‖ + r i := by
      dsimp only [dir]
      split_ifs with h0
      · rw [h0, zero_add, norm_zero, zero_add, norm_smul, Real.norm_of_nonneg hr_pos.le, he₀, mul_one]
      · have hpos : 0 < ‖u i‖ := norm_pos_iff.mpr h0
        have heq : u i + r i • (‖u i‖⁻¹ • u i) = (1 + r i * ‖u i‖⁻¹) • u i := by
          rw [smul_smul, add_smul, one_smul]
        rw [heq, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
          mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
    have hlt_half : ‖u i‖ + r i < 1 / 2 := hsum ▸ mem_ball_zero_iff.mp (hBall_half i hmem)
    linarith
  have hWN_inj : InjOn W_N.framing (cdxAstra25_selfSourceBand (u i) d q) := by
    intro a ha b hb hab
    have ha_lt : ‖(euc4ToEuc2Prod (handleToEuc4 a)).1 - u i‖ < r i := by
      simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using ha.2.1.trans_lt h2d
    have hb_lt : ‖(euc4ToEuc2Prod (handleToEuc4 b)).1 - u i‖ < r i := by
      simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hb.2.1.trans_lt h2d
    apply hinj ha hb
    rw [← (W_step i).extMap_eq a, ← (W_step i).extMap_eq b, ← hWN_in i _ ha_lt, ← hWN_in i _ hb_lt,
      W_N.extMap_eq a, W_N.extMap_eq b]
    exact hab
  exact cdxAstra25_regular_self_source_annulus W_N (u i) hd hu_in hq hq2 hWN_bij hWN_inj

/-- **1-Call Multi-Crossing `V3B` Base Package (`swMultiGlue_fin_crossing_v3b_package`)**:
Unifies `swMultiGlue_fin_crossing_induction`, `swMultiGlue_fin_crossing_invariants`, crossing
deletion against retained sets (distinct + self-hit), and `swMultiGlue_fin_crossing_hPath_clear_of_localExit`
into a single ready-to-plug theorem for Cluster A (`SwBBPush_02`, `Sub24_07B`, `Sub24Seal_03`, `CdxAstraV3B`)! -/
theorem swMultiGlue_fin_crossing_v3b_package {K : Set M} {b : FramedDiskBoundary M K}
    (W₀ : CInfFramedDisc b)
    (hW₀_bij : ∀ p : StandardHandle, Bijective
      (fderiv ℝ (chartAt Euc4 (W₀.extMap (handleToEuc4 p)) ∘ W₀.extMap) (handleToEuc4 p)))
    {g N : ℕ}
    (p : Fin g → Euc 2) (δ R_p : Fin g → ℝ)
    (hδ_lt : ∀ j, δ j < R_p j)
    (hP_in : ∀ j, closedBall (p j) (R_p j) ⊆ ball (0 : Euc 2) 1)
    (hP_disj : Pairwise fun j₁ j₂ => Disjoint (closedBall (p j₁) (R_p j₁)) (closedBall (p j₂) (R_p j₂)))
    (u : Fin N → Euc 2) (r_in r : Fin N → ℝ)
    (hr_lt : ∀ i, r_in i < r i)
    (hBall_half : ∀ i, closedBall (u i) (r i) ⊆ ball (0 : Euc 2) (1 / 2))
    (hU_disj : Pairwise fun i₁ i₂ => Disjoint (closedBall (u i₁) (r i₁)) (closedBall (u i₂) (r i₂)))
    (hPU_disj : ∀ j i, Disjoint (closedBall (p j) (R_p j)) (closedBall (u i) (r i)))
    (W_step : Fin N → CInfFramedDisc b)
    (hStep_bij : ∀ i (q : StandardHandle), Bijective
      (fderiv ℝ (chartAt Euc4 ((W_step i).extMap (handleToEuc4 q)) ∘ (W_step i).extMap) (handleToEuc4 q)))
    (hStep_eq : ∀ i (z : Euc4), r_in i ≤ ‖(euc4ToEuc2Prod z).1 - u i‖ →
      (W_step i).extMap z = W₀.extMap z)
    {Z_fixed K_bB : Set M}
    (hW₀_Z : Disjoint (Set.range W₀.core) Z_fixed)
    (hStep_Z : ∀ i, Disjoint (Set.range (W_step i).core) Z_fixed)
    (B_box : Fin N → Set (Euc 2))
    (hBox_sub : ∀ i, B_box i ⊆ ball (u i) (r_in i))
    (hW₀_bB : ∀ (w : Euc 2) (v : ClosedD2), ‖w‖ < 1 → W₀.extMap (euc2ProdToEuc4 (w, v.1)) ∉ K_bB)
    (hStep_bB_out : ∀ i (w : Euc 2) (v : ClosedD2), ‖w‖ < 1 → w ∉ B_box i →
      (W_step i).extMap (euc2ProdToEuc4 (w, v.1)) ∉ K_bB)
    (hStep_fiber : ∀ i (w : Euc 2), w ∈ B_box i → ∀ v : ClosedD2,
      (W_step i).extMap (euc2ProdToEuc4 (w, v.1)) ∈ K_bB ↔
      (W_step i).extMap (euc2ProdToEuc4 (w, 0)) ∈ K_bB)
    (hLocalExit : ∀ i, ∀ w ∈ ball (u i) (r i), (W_step i).extMap (euc2ProdToEuc4 (w, 0)) ∉ K_bB →
      ∃ y ∈ sphere (u i) (r i),
        JoinedIn (closedBall (u i) (r i) \ {z ∈ ball (u i) (r i) | (W_step i).extMap (euc2ProdToEuc4 (z, 0)) ∈ K_bB}) w y) :
    ∃ W_N : CInfFramedDisc b,
      (∀ q : StandardHandle, Bijective
        (fderiv ℝ (chartAt Euc4 (W_N.extMap (handleToEuc4 q)) ∘ W_N.extMap) (handleToEuc4 q))) ∧
      (∀ i (z : Euc4), ‖(euc4ToEuc2Prod z).1 - u i‖ < r i → W_N.extMap z = (W_step i).extMap z) ∧
      (∀ z : Euc4, (∀ i, r_in i ≤ ‖(euc4ToEuc2Prod z).1 - u i‖) → W_N.extMap z = W₀.extMap z) ∧
      (∀ q : StandardHandle, (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖ → W_N.framing q = W₀.framing q) ∧
      Disjoint (Set.range W_N.core) Z_fixed ∧
      (∀ (w : Euc 2) (v : ClosedD2), (1 / 2 : ℝ) ≤ ‖w‖ → ‖w‖ < 1 →
        W_N.extMap (euc2ProdToEuc4 (w, v.1)) ∉ K_bB) ∧
      (∀ (w : Euc 2), ‖w‖ < 1 → ∀ v : ClosedD2,
        W_N.extMap (euc2ProdToEuc4 (w, v.1)) ∈ K_bB ↔
        W_N.extMap (euc2ProdToEuc4 (w, 0)) ∈ K_bB) ∧
      (∀ w₀ w₁ : Euc 2, ‖w₀‖ < 1 → ‖w₁‖ < 1 →
        (∀ j, δ j < ‖w₀ - p j‖) → (∀ j, δ j < ‖w₁ - p j‖) →
        W_N.extMap (euc2ProdToEuc4 (w₀, 0)) ∉ K_bB →
        W_N.extMap (euc2ProdToEuc4 (w₁, 0)) ∉ K_bB →
        ∃ α : C(unitInterval, Euc 2), α 0 = w₀ ∧ α 1 = w₁ ∧
          ∀ s : unitInterval, ‖α s‖ < 1 ∧ (∀ j, δ j < ‖α s - p j‖) ∧
            W_N.extMap (euc2ProdToEuc4 (α s, 0)) ∉ K_bB) := by
  obtain ⟨W_N, hWN_bij, hWN_in, hWN_out, _, hWN_half⟩ :=
    swMultiGlue_fin_crossing_induction W₀ hW₀_bij u r_in r hr_lt hBall_half hU_disj
      W_step hStep_bij hStep_eq
  obtain ⟨hZ, hOut, hConf, hFib, _⟩ :=
    swMultiGlue_fin_crossing_invariants W₀ W_N hWN_bij u r_in r hr_lt hBall_half W_step
      hWN_in hWN_out hW₀_Z hStep_Z B_box hBox_sub hW₀_bB hStep_bB_out hStep_fiber
  have hU_in : ∀ i, closedBall (u i) (r i) ⊆ ball (0 : Euc 2) 1 := fun i =>
    (hBall_half i).trans (ball_subset_ball (by norm_num))
  have hConf_ball : ∀ w : Euc 2, ‖w‖ < 1 → W_N.extMap (euc2ProdToEuc4 (w, 0)) ∈ K_bB →
      ∃ i, w ∈ ball (u i) (r i) := fun w hw hhit => by
    obtain ⟨i, hi⟩ := hConf w ⟨0, mem_closedBall_self zero_le_one⟩ hw hhit
    exact ⟨i, (ball_subset_ball (hr_lt i).le) (hBox_sub i hi)⟩
  have hExit_WN : ∀ i, ∀ w ∈ ball (u i) (r i), W_N.extMap (euc2ProdToEuc4 (w, 0)) ∉ K_bB →
      ∃ y ∈ sphere (u i) (r i),
        JoinedIn (closedBall (u i) (r i) \ {z ∈ ball (u i) (r i) | W_N.extMap (euc2ProdToEuc4 (z, 0)) ∈ K_bB}) w y := by
    intro i w hw hwbB
    have hEq_set : {z ∈ ball (u i) (r i) | W_N.extMap (euc2ProdToEuc4 (z, 0)) ∈ K_bB} =
        {z ∈ ball (u i) (r i) | (W_step i).extMap (euc2ProdToEuc4 (z, 0)) ∈ K_bB} := by
      ext z; constructor
      · rintro ⟨hz, hm⟩
        rw [hWN_in i _ (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using mem_ball_iff_norm.mp hz)] at hm
        exact ⟨hz, hm⟩
      · rintro ⟨hz, hm⟩
        refine ⟨hz, ?_⟩
        rwa [hWN_in i _ (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using mem_ball_iff_norm.mp hz)]
    rw [hEq_set]
    apply hLocalExit i w hw
    rwa [← hWN_in i _ (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using mem_ball_iff_norm.mp hw)]
  refine ⟨W_N, hWN_bij, hWN_in, hWN_out, hWN_half, hZ, hOut, hFib,
    fun w₀ w₁ hw₀ hw₁ hwp₀ hwp₁ hwb₀ hwb₁ =>
      swMultiGlue_fin_crossing_hPath_clear_of_localExit W_N p δ R_p hδ_lt hP_in hP_disj
        u r hU_in hU_disj hPU_disj hConf_ball hExit_WN hw₀ hw₁ hwp₀ hwp₁ hwb₀ hwb₁⟩

end MultiCrossingInduction

#print axioms swMultiGlue_patch_one_ball
#print axioms swMultiGlue_fin_crossing_induction
#print axioms swMultiGlue_fin_crossing_induction_of_diffeos
#print axioms swMultiGlue_fin_crossing_invariants
#print axioms swMultiGlue_fin_crossing_v3b_package

end Poincare4DModern.Core
