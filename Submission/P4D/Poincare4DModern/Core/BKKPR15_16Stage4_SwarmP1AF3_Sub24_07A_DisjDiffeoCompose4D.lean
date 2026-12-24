import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_07A_ControlledDistinctBBTransfer4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pairwise-Disjoint Localized 4D Diffeomorphism Composition & V3B-Preserving Base-Cap Push
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_07A_DisjDiffeoCompose4D`)

Compact (<12 KB) utility module for Cluster A (`V3B` Path Alpha):
1. `sub24_07A_compose_disj_diffeos`: composes any finite family `φ : Fin m → SmoothDiffeo4D M`
   supported in pairwise-disjoint sets `U : Fin m → Set M` into a single global `SmoothDiffeo4D M`
   acting as `φ i` on `U i` and as `id` outside `⋃ i, U i`.
2. `sub24_07A_smoothCap_mapDiffeoRel`: functorial push-forward of a literal `SmoothCap4D b` along
   a global `SmoothDiffeo4D M` fixing `b.map`.
3. `sub24_07A_multiCrossing_baseCap_of_localPushes`: simultaneously applies `m` pairwise-disjoint
   localized pushes inside a controlled room `N_room`, returning ONE literal `SmoothCap4D b` with
   controlled diameter, exact outside/inside formulas, and preserved injectivity on any punctured domain.
4. `sub24_07A_multiCrossing_baseCap_v3b_preserve`: preserves outer-collar `K_bB`-avoidance on
   `{R_src ≤ ‖u‖ < 1}` and fiberwise `hFiber_iff` across all `m` localized pushes.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Any bijection fixing `Uᶜ` maps `U` bijectively onto `U`. -/
lemma sub24_07A_diffeo_mem_support_iff (φ : SmoothDiffeo4D M) {U : Set M}
    (hFix : ∀ x : M, x ∉ U → φ x = x) (x : M) :
    φ x ∈ U ↔ x ∈ U := by
  constructor
  · intro hφx
    by_contra hx
    rw [hFix x hx] at hφx
    exact hx hφx
  · intro hx
    by_contra hφx
    have hEq : φ (φ x) = φ x := hFix (φ x) hφx
    have hfx : φ x = x := φ.injective hEq
    rw [hfx] at hφx
    exact hφx hx

/-- Finite composition of pairwise-disjoint localized `SmoothDiffeo4D M` moves acts as `φ i`
on each `U i` and as the identity outside `⋃ i, U i`. -/
theorem sub24_07A_compose_disj_diffeos :
    ∀ (m : ℕ) (φ : Fin m → SmoothDiffeo4D M) (U : Fin m → Set M),
      Pairwise (fun i j => Disjoint (U i) (U j)) →
      (∀ i x, x ∉ U i → φ i x = x) →
      ∃ Φ : SmoothDiffeo4D M,
        (∀ x, (∀ i, x ∉ U i) → Φ x = x) ∧
        (∀ i x, x ∈ U i → Φ x = φ i x) ∧
        (∀ i, Φ '' U i = U i)
  | 0, _, _, _, _ =>
      ⟨SmoothDiffeo4D.refl M, fun _ _ => rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | m + 1, φ, U, hPw, hFix => by
      obtain ⟨Φ_init, hInit_out, hInit_in, _⟩ :=
        sub24_07A_compose_disj_diffeos m (fun i => φ i.castSucc) (fun i => U i.castSucc)
          (fun i j hij => hPw (Fin.castSucc_injective m |>.ne hij))
          (fun i x hx => hFix i.castSucc x hx)
      let Φ : SmoothDiffeo4D M := Φ_init.trans (φ (Fin.last m))
      have hLast_not_init : ∀ (i : Fin m) (x : M), x ∈ U i.castSucc → x ∉ U (Fin.last m) :=
        fun i x hx => Set.disjoint_left.mp (hPw (Fin.castSucc_lt_last i).ne) hx
      have hOut : ∀ x : M, (∀ i : Fin (m + 1), x ∉ U i) → Φ x = x := fun x hx => by
        change φ (Fin.last m) (Φ_init x) = x
        rw [hInit_out x (fun i => hx i.castSucc), hFix (Fin.last m) x (hx (Fin.last m))]
      have hIn : ∀ (i : Fin (m + 1)) (x : M), x ∈ U i → Φ x = φ i x := fun i x hx => by
        refine Fin.lastCases ?_ ?_ i hx
        · intro hxL
          change φ (Fin.last m) (Φ_init x) = φ (Fin.last m) x
          rw [hInit_out x (fun j => Set.disjoint_right.mp (hPw (Fin.castSucc_lt_last j).ne) hxL)]
        · intro j hxj
          change φ (Fin.last m) (Φ_init x) = φ j.castSucc x
          rw [hInit_in j x hxj]
          have hmem : φ j.castSucc x ∈ U j.castSucc :=
            (sub24_07A_diffeo_mem_support_iff (φ j.castSucc) (hFix j.castSucc) x).mpr hxj
          exact hFix (Fin.last m) _ (hLast_not_init j _ hmem)
      refine ⟨Φ, hOut, hIn, fun i => ?_⟩
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hIn i x hx]
        exact (sub24_07A_diffeo_mem_support_iff (φ i) (hFix i) x).mpr hx
      · intro hy
        let x := (φ i).toHomeomorph.symm y
        have hfx : φ i x = y := (φ i).toHomeomorph.apply_symm_apply y
        have hx : x ∈ U i :=
          (sub24_07A_diffeo_mem_support_iff (φ i) (hFix i) x).mp (hfx.symm ▸ hy)
        exact ⟨x, hx, (hIn i x hx).trans hfx⟩

/-- Functorial push-forward of a literal `SmoothCap4D b` along a global `SmoothDiffeo4D M` fixing `b.map`. -/
def sub24_07A_smoothCap_mapDiffeoRel
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (φ : SmoothDiffeo4D M)
    (hK : Disjoint (φ '' Set.range C.disc.framing) K_obs)
    (hb : ∀ p : attachingRegion, φ (b.map p) = b.map p) :
    { C' : SmoothCap4D b //
      (∀ p : StandardHandle, C'.disc.framing p = φ (C.disc.framing p)) ∧
      (∀ u : ClosedD2, C'.disc.core u = φ (C.disc.core u)) ∧
      Set.range C'.disc.framing = φ '' Set.range C.disc.framing ∧
      Set.range C'.disc.core = φ '' Set.range C.disc.core ∧
      ∀ z : Euc4, C'.disc.extMap z = φ (C.disc.extMap z) } := by
  let W_sub := sub25BInj_cinfFramedDisc_mapDiffeoRel C.disc C.bij_fderiv φ hK hb
  let C' : SmoothCap4D b :=
    { disc := W_sub.val
      bij_fderiv := W_sub.property.2.2.2.2
      open_disj_bdy := by
        rw [Set.disjoint_left]
        rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
        rw [W_sub.property.1 p] at hq
        have hEq : C.disc.framing p = b.map q := φ.injective (hq.symm.trans (hb q).symm)
        exact Set.disjoint_left.mp C.open_disj_bdy ⟨p, hp, rfl⟩ ⟨q, hEq.symm⟩ }
  exact ⟨C', W_sub.property.1, W_sub.property.2.1, W_sub.property.2.2.1, W_sub.property.2.2.2.1,
    fun _ => rfl⟩

/-- **Multi-Crossing Localized Base-Cap Surgery Composer**:
Applies `m` pairwise-disjoint compactly-supported smooth diffeomorphisms `φ : Fin m → SmoothDiffeo4D M`
simultaneously to `C : SmoothCap4D b`, producing ONE literal `SmoothCap4D b` with exact controlled
diameter, exact local action inside each `U i`, exact identity outside `⋃ i, U i`, and preserved
injectivity on any punctured domain `S`. -/
theorem sub24_07A_multiCrossing_baseCap_of_localPushes
    {r : M → HalfLine} {η_room : ControlRadius}
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b)
    (m : ℕ) (φ : Fin m → SmoothDiffeo4D M) (U : Fin m → Set M)
    (hU_pw : Pairwise fun i j => Disjoint (U i) (U j))
    (hFix : ∀ i x, x ∉ U i → φ i x = x)
    (hU_disj_K : ∀ i, Disjoint (U i) K_obs)
    (hU_disj_b : ∀ i, Disjoint (U i) (Set.range b.map))
    {N_room : Set M} (hRoom_small : HasControlDiameter r η_room N_room)
    (hC_in_room : Set.range C.disc.framing ⊆ N_room)
    (hU_in_room : ∀ i, U i ⊆ N_room) :
    ∃ C' : SmoothCap4D b,
      HasControlDiameter r η_room (Set.range C'.disc.framing) ∧
      Set.range C'.disc.framing ⊆ Set.range C.disc.framing ∪ ⋃ i : Fin m, U i ∧
      (∀ p : StandardHandle, (∀ i, C.disc.framing p ∉ U i) → C'.disc.framing p = C.disc.framing p) ∧
      (∀ i (p : StandardHandle), C.disc.framing p ∈ U i → C'.disc.framing p = φ i (C.disc.framing p)) ∧
      (∀ S : Set Euc4, Set.InjOn C.disc.extMap S → Set.InjOn C'.disc.extMap S) := by
  obtain ⟨Φ, hOut, hIn, hIm⟩ := sub24_07A_compose_disj_diffeos m φ U hU_pw hFix
  have hSub : Φ '' Set.range C.disc.framing ⊆ Set.range C.disc.framing ∪ ⋃ i : Fin m, U i := by
    rintro _ ⟨y, hy, rfl⟩
    by_cases hU : ∃ i, y ∈ U i
    · rcases hU with ⟨i, hi⟩
      right
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      rw [← hIm i]; exact ⟨y, hi, rfl⟩
    · push Not at hU
      left; rw [hOut y hU]; exact hy
  have hK : Disjoint (Φ '' Set.range C.disc.framing) K_obs :=
    (C.disc.disjoint_K.union_left (Set.disjoint_iUnion_left.mpr hU_disj_K)).mono_left hSub
  have hb : ∀ p : attachingRegion, Φ (b.map p) = b.map p := fun p =>
    hOut (b.map p) (fun i hi => Set.disjoint_left.mp (hU_disj_b i) hi ⟨p, rfl⟩)
  let C'_sub := sub24_07A_smoothCap_mapDiffeoRel C Φ hK hb
  refine ⟨C'_sub.val, ?_, ?_, ?_, ?_, ?_⟩
  · refine hRoom_small.mono ?_
    rw [C'_sub.property.2.2.1]
    exact hSub.trans (Set.union_subset hC_in_room (Set.iUnion_subset hU_in_room))
  · rw [C'_sub.property.2.2.1]; exact hSub
  · intro p hp; rw [C'_sub.property.1 p, hOut _ hp]
  · intro i p hp; rw [C'_sub.property.1 p, hIn i _ hp]
  · intro S hInj z₁ hz₁ z₂ hz₂ hEq
    rw [C'_sub.property.2.2.2.2 z₁, C'_sub.property.2.2.2.2 z₂] at hEq
    exact hInj hz₁ hz₂ (Φ.injective hEq)

/-- **Outer-Collar & Fiberwise `V3B` Preservation Across Disjoint Local Pushes**:
If each push `φ i` (supported in `U i`) avoids `C`'s outer collar `{R_src ≤ ‖u‖ < 1}` and is
fiber-saturated on the punctured base (each fiber `{u} × D²` either lies completely outside
`⋃ i, U i` or completely inside one `U i` where `φ i` satisfies `hFiber_iff`), then the composed
`C'` preserves BOTH `hOuter_clear` on `{R_src ≤ ‖u‖ < 1}` AND `hFiber_iff` everywhere! -/
theorem sub24_07A_multiCrossing_baseCap_v3b_preserve
    {K_obs K_bB : Set M} {b : FramedDiskBoundary M K_obs}
    (C C' : SmoothCap4D b)
    (m : ℕ) (φ : Fin m → SmoothDiffeo4D M) (U : Fin m → Set M)
    (hOut : ∀ p : StandardHandle, (∀ i, C.disc.framing p ∉ U i) → C'.disc.framing p = C.disc.framing p)
    (hIn : ∀ i (p : StandardHandle), C.disc.framing p ∈ U i → C'.disc.framing p = φ i (C.disc.framing p))
    {R_src : ℝ}
    (hOuter_C : ∀ (u : Euc 2) (v : ClosedD2), R_src ≤ ‖u‖ → ‖u‖ < 1 →
      C.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ K_bB)
    (hOuter_disj_U : ∀ (i : Fin m) (u : Euc 2) (v : ClosedD2), R_src ≤ ‖u‖ → ‖u‖ < 1 →
      C.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ U i)
    {P_ok : Euc 2 → Prop}
    (hFiber_C : ∀ (u : Euc 2), ‖u‖ < 1 → P_ok u →
      (∀ i (v : ClosedD2), C.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ U i) →
      ∀ v : ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∈ K_bB ↔
        C.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB)
    (hFiber_sat : ∀ (u : Euc 2), ‖u‖ < 1 → P_ok u →
      (∀ i (v : ClosedD2), C.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ U i) ∨
      ∃ i : Fin m, (∀ v : ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∈ U i) ∧
        (∀ v : ClosedD2, φ i (C.disc.extMap (euc2ProdToEuc4 (u, v.1))) ∈ K_bB ↔
          φ i (C.disc.extMap (euc2ProdToEuc4 (u, 0))) ∈ K_bB)) :
    (∀ (u : Euc 2) (v : ClosedD2), R_src ≤ ‖u‖ → ‖u‖ < 1 →
      C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ K_bB) ∧
    (∀ (u : Euc 2), ‖u‖ < 1 → P_ok u → ∀ v : ClosedD2,
      C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∈ K_bB ↔
      C'.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB) := by
  have hExt_eq : ∀ (D : SmoothCap4D b) (u : Euc 2) (hu : ‖u‖ < 1) (v : ClosedD2),
      D.disc.extMap (euc2ProdToEuc4 (u, v.1)) =
      D.disc.framing (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v) := fun D u hu v =>
    D.disc.extMap_eq (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v)
  constructor
  · intro u v hu_ge hu_lt
    rw [hExt_eq C' u hu_lt v,
      hOut (⟨u, mem_closedBall_zero_iff.mpr hu_lt.le⟩, v) (fun i => by
        rw [← hExt_eq C u hu_lt v]; exact hOuter_disj_U i u v hu_ge hu_lt),
      ← hExt_eq C u hu_lt v]
    exact hOuter_C u v hu_ge hu_lt
  · intro u hu_lt hu_ok v
    let p_v : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_lt.le⟩, v)
    let p_0 : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_lt.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hExt_eq C' u hu_lt v, hExt_eq C' u hu_lt ⟨0, mem_closedBall_self zero_le_one⟩]
    rcases hFiber_sat u hu_lt hu_ok with hAllOut | ⟨i, hAllIn, hFib_i⟩
    · rw [hOut p_v (fun i => by rw [← hExt_eq C u hu_lt v]; exact hAllOut i v),
          hOut p_0 (fun i => by rw [← hExt_eq C u hu_lt ⟨0, mem_closedBall_self zero_le_one⟩]; exact hAllOut i _),
          ← hExt_eq C u hu_lt v, ← hExt_eq C u hu_lt ⟨0, mem_closedBall_self zero_le_one⟩]
      exact hFiber_C u hu_lt hu_ok hAllOut v
    · rw [hIn i p_v (by rw [← hExt_eq C u hu_lt v]; exact hAllIn v),
          hIn i p_0 (by rw [← hExt_eq C u hu_lt ⟨0, mem_closedBall_self zero_le_one⟩]; exact hAllIn _),
          ← hExt_eq C u hu_lt v, ← hExt_eq C u hu_lt ⟨0, mem_closedBall_self zero_le_one⟩]
      exact hFib_i v

#print axioms sub24_07A_compose_disj_diffeos
#print axioms sub24_07A_smoothCap_mapDiffeoRel
#print axioms sub24_07A_multiCrossing_baseCap_of_localPushes
#print axioms sub24_07A_multiCrossing_baseCap_v3b_preserve

end Poincare4DModern.Core
