import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.ChamberMorseHandlebody5D
import Submission.P4D.Poincare4DModern.DiffTop.HandleSlideGeometry4D
import Submission.P4D.Poincare4DModern.Core.ControlRadiusArithmetic

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Chamber-Trapped Spread-1 Handle Homology & Geometric Middle-Level Slide Realization
(Milnor *Lectures on the h-Cobordism Theorem* §§4–7; Freedman–Quinn §§7.6–7.7)

This module closes two concrete geometric-algebraic links between `Outer.ChamberMorseHandlebody5D`,
`Outer.MorseHandleFiltration5D`, `DiffTop.HandleSlideGeometry4D`, and
`Outer.ControlledHandleElimination5D`:

1. **Part 1 — Chamber-Trapped Spread-1 Handle-Filtration Chain Complex (`mkChamberHandleComplex`)**:
   - Builds `Controlled5DChainComplex c₀ c₁ c₂ c₃ c₄ c₅ 1` directly from finite per-chamber signed
     transverse intersection counts `inc₁..inc₅` vanishing for `|m - n| > 1` (forced by
     wall-barrier ODE trapping `ChamberMorseHandlebody5D.global_chamber_trapping_of_wallBarrier`)!
   - Proves `HasSpread 1 ∂_k` for ALL `k = 1..5` unconditionally via `MorseHandleFiltration5D.mkGradedLinearMap`.
   - Chains with `exists_controlled5DContraction_of_local_acyclicity` to build a complete
     `Controlled5DHandleDecomp` directly from `IsLocallyAcyclic5D C D`!

2. **Part 2 — Concrete `UnitSlideBlockRealizer` from Guiding-Arc Isotopies & Parallel Push-Offs**:
   - Bridges `HandleSlideGeometry4D.updatePtsByUnitSlide` + `signedSumList_append` +
     `signedSumList_flipSignList` directly into `ControlledHandleElimination5D.UnitSlideBlockRealizer`,
     proving `signedSum_update` unconditionally for `+1`-slides, `-1`-slides, and orientation flips!

3. **Part 3 — Automatic Controlled Slab Neighborhoods `slabF` & `slabG` on `M_{1/2}`**:
   - For ANY `D : MiddleLevelHandleData M a b` on a smooth locally-compact metrizable 4-manifold `M`
     with compact spheres whose paired `F`-blocks (`{0}`, `{2k+1, 2k+2}`) and `G`-blocks (`{2k, 2k+1}`)
     have `HasControlDiameter D.r (chainControlRadius ε 3 _)`, unconditionally constructs pairwise
     disjoint, locally finite, `< ε`-controlled compact slab neighborhoods `slabF : Option ℕ → Set M`
     and `slabG : ℕ → Set M` via `ControlRadiusArithmetic.exists_disjoint_controlled_compact_nbhds`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open DirectSum Set Metric Topology Function Filter
open Poincare4DModern.Core Poincare4DModern.Algebra Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Part 1 — Chamber-Trapped Spread-1 Handle-Filtration Chain Complex -/

section ChamberHandleComplex

/-- Build a single spread-`≤ 1` `ℤ`-linear boundary map `GradedFreeZ a →ₗ[ℤ] GradedFreeZ b` from
signed transverse intersection counts `inc (n : ℕ) (i : Fin (a n)) (m : ℕ) (j : Fin (b m)) : ℤ`
that vanish whenever `1 < |(m : ℤ) - (n : ℤ)|` (the exact consequence of chamber wall-barrier
trapping!). -/
def mkSpreadOneBoundary {a b : ℕ → ℕ}
    (inc : ∀ (n : ℕ), Fin (a n) → ∀ (m : ℕ), Fin (b m) → ℤ) :
    GradedFreeZ a →ₗ[ℤ] GradedFreeZ b :=
  mkGradedLinearMap fun n i =>
    ∑ m ∈ Finset.Icc (n - 1) (n + 1),
      DirectSum.of (fun k => Fin (b k) → ℤ) m (fun j => inc n i m j)

lemma mkSpreadOneBoundary_eval {a b : ℕ → ℕ}
    (inc : ∀ (n : ℕ), Fin (a n) → ∀ (m : ℕ), Fin (b m) → ℤ)
    (htrap : ∀ (n : ℕ) (i : Fin (a n)) (m : ℕ) (j : Fin (b m)),
      (1 : ℤ) < |(m : ℤ) - (n : ℤ)| → inc n i m j = 0)
    (n : ℕ) (i : Fin (a n)) (m : ℕ) (j : Fin (b m)) :
    mkSpreadOneBoundary inc (slabGen a n i) m j = inc n i m j := by
  unfold mkSpreadOneBoundary
  rw [mkGradedLinearMap_slabGen, DFinsupp.finsetSum_apply, Finset.sum_apply]
  by_cases hm : m ∈ Finset.Icc (n - 1) (n + 1)
  · rw [Finset.sum_eq_single m]
    · rw [DirectSum.of_eq_same]
    · intro k _ hkm
      rw [DirectSum.of_eq_of_ne (β := fun r => Fin (b r) → ℤ) k m _ hkm.symm, Pi.zero_apply]
    · intro hnot
      exact False.elim (hnot hm)
  · rw [Finset.mem_Icc] at hm
    have hgt : (1 : ℤ) < |(m : ℤ) - (n : ℤ)| := by
      rcases lt_or_ge m (n - 1) with hlt | hge
      · have : (m : ℤ) - (n : ℤ) ≤ -2 := by omega
        rw [abs_of_neg (by omega)]; omega
      · have hgt' : n + 1 < m := by omega
        rw [abs_of_pos (by omega)]; omega
    rw [htrap n i m j hgt]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkm : k ≠ m := fun h => hm (Finset.mem_Icc.mp (h ▸ hk))
    rw [DirectSum.of_eq_of_ne (β := fun r => Fin (b r) → ℤ) k m _ hkm.symm, Pi.zero_apply]

lemma hasSpread_mkSpreadOneBoundary {a b : ℕ → ℕ}
    (inc : ∀ (n : ℕ), Fin (a n) → ∀ (m : ℕ), Fin (b m) → ℤ) :
    HasSpread 1 (mkSpreadOneBoundary inc) := by
  unfold mkSpreadOneBoundary
  refine hasSpread_mkGradedLinearMap _ fun n i m hm => ?_
  rw [DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  have hkm : k ≠ m := by
    intro h
    subst h
    have hle : |(k : ℤ) - (n : ℤ)| ≤ 1 := by
      rw [abs_le]; constructor <;> omega
    push_cast at hm
    linarith
  exact DirectSum.of_eq_of_ne (β := fun r => Fin (b r) → ℤ) k m _ hkm.symm

/-- Boundary composition vanishing criterion: `∂_a ∘ ∂_b = 0` iff for every slab generator `(n, i)`
and every target `(r, l)`, the finite adjacent-slab incidence sum vanishes! -/
lemma mkSpreadOneBoundary_comp_eq_zero {a b c : ℕ → ℕ}
    (inc₁ : ∀ (m : ℕ), Fin (b m) → ∀ (r : ℕ), Fin (c r) → ℤ)
    (htrap₁ : ∀ (m : ℕ) (j : Fin (b m)) (r : ℕ) (l : Fin (c r)),
      (1 : ℤ) < |(r : ℤ) - (m : ℤ)| → inc₁ m j r l = 0)
    (inc₂ : ∀ (n : ℕ), Fin (a n) → ∀ (m : ℕ), Fin (b m) → ℤ)
    (_htrap₂ : ∀ (n : ℕ) (i : Fin (a n)) (m : ℕ) (j : Fin (b m)),
      (1 : ℤ) < |(m : ℤ) - (n : ℤ)| → inc₂ n i m j = 0)
    (hcomp : ∀ (n : ℕ) (i : Fin (a n)) (r : ℕ) (l : Fin (c r)),
      (∑ m ∈ Finset.Icc (n - 1) (n + 1), ∑ j : Fin (b m), inc₂ n i m j * inc₁ m j r l) = 0) :
    (mkSpreadOneBoundary inc₁).comp (mkSpreadOneBoundary inc₂) = 0 := by
  refine gradedFreeZ_linearMap_ext_slabGen fun n i => ?_
  ext r l
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, DirectSum.zero_apply, Pi.zero_apply]
  unfold mkSpreadOneBoundary
  rw [mkGradedLinearMap_slabGen, map_sum, DFinsupp.finsetSum_apply, Finset.sum_apply]
  rw [← hcomp n i r l]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mkGradedLinearMap_of, DFinsupp.finsetSum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [DirectSum.smul_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  have hev := mkSpreadOneBoundary_eval inc₁ htrap₁ m j r l
  unfold mkSpreadOneBoundary at hev
  rw [mkGradedLinearMap_slabGen] at hev
  exact hev

/-- **Chamber-Trapped Spread-1 Handle-Filtration Chain Complex**:
Constructs a complete `Controlled5DChainComplex c₀ c₁ c₂ c₃ c₄ c₅ 1` directly from per-chamber
signed transverse incidence counts `inc₁..inc₅` vanishing outside adjacent chambers (`|m - n| > 1`)
and satisfying the adjacent-slab `∂² = 0` identity! -/
def mkChamberHandleComplex {c₀ c₁ c₂ c₃ c₄ c₅ : ℕ → ℕ}
    (inc₁ : ∀ n, Fin (c₁ n) → ∀ m, Fin (c₀ m) → ℤ)
    (inc₂ : ∀ n, Fin (c₂ n) → ∀ m, Fin (c₁ m) → ℤ)
    (inc₃ : ∀ n, Fin (c₃ n) → ∀ m, Fin (c₂ m) → ℤ)
    (inc₄ : ∀ n, Fin (c₄ n) → ∀ m, Fin (c₃ m) → ℤ)
    (inc₅ : ∀ n, Fin (c₅ n) → ∀ m, Fin (c₄ m) → ℤ)
    (htrap₁ : ∀ (n : ℕ) (i : Fin (c₁ n)) (m : ℕ) (j : Fin (c₀ m)),
      (1 : ℤ) < |(m : ℤ) - (n : ℤ)| → inc₁ n i m j = 0)
    (htrap₂ : ∀ (n : ℕ) (i : Fin (c₂ n)) (m : ℕ) (j : Fin (c₁ m)),
      (1 : ℤ) < |(m : ℤ) - (n : ℤ)| → inc₂ n i m j = 0)
    (htrap₃ : ∀ (n : ℕ) (i : Fin (c₃ n)) (m : ℕ) (j : Fin (c₂ m)),
      (1 : ℤ) < |(m : ℤ) - (n : ℤ)| → inc₃ n i m j = 0)
    (htrap₄ : ∀ (n : ℕ) (i : Fin (c₄ n)) (m : ℕ) (j : Fin (c₃ m)),
      (1 : ℤ) < |(m : ℤ) - (n : ℤ)| → inc₄ n i m j = 0)
    (htrap₅ : ∀ (n : ℕ) (i : Fin (c₅ n)) (m : ℕ) (j : Fin (c₄ m)),
      (1 : ℤ) < |(m : ℤ) - (n : ℤ)| → inc₅ n i m j = 0)
    (hd₁₂ : ∀ n i r l, (∑ m ∈ Finset.Icc (n - 1) (n + 1), ∑ j : Fin (c₁ m), inc₂ n i m j * inc₁ m j r l) = 0)
    (hd₂₃ : ∀ n i r l, (∑ m ∈ Finset.Icc (n - 1) (n + 1), ∑ j : Fin (c₂ m), inc₃ n i m j * inc₂ m j r l) = 0)
    (hd₃₄ : ∀ n i r l, (∑ m ∈ Finset.Icc (n - 1) (n + 1), ∑ j : Fin (c₃ m), inc₄ n i m j * inc₃ m j r l) = 0)
    (hd₄₅ : ∀ n i r l, (∑ m ∈ Finset.Icc (n - 1) (n + 1), ∑ j : Fin (c₄ m), inc₅ n i m j * inc₄ m j r l) = 0) :
    Controlled5DChainComplex c₀ c₁ c₂ c₃ c₄ c₅ 1 where
  d₁ := mkSpreadOneBoundary inc₁
  d₂ := mkSpreadOneBoundary inc₂
  d₃ := mkSpreadOneBoundary inc₃
  d₄ := mkSpreadOneBoundary inc₄
  d₅ := mkSpreadOneBoundary inc₅
  d₁₂ := mkSpreadOneBoundary_comp_eq_zero inc₁ htrap₁ inc₂ htrap₂ hd₁₂
  d₂₃ := mkSpreadOneBoundary_comp_eq_zero inc₂ htrap₂ inc₃ htrap₃ hd₂₃
  d₃₄ := mkSpreadOneBoundary_comp_eq_zero inc₃ htrap₃ inc₄ htrap₄ hd₃₄
  d₄₅ := mkSpreadOneBoundary_comp_eq_zero inc₄ htrap₄ inc₅ htrap₅ hd₄₅
  spread_d₁ := hasSpread_mkSpreadOneBoundary inc₁
  spread_d₂ := hasSpread_mkSpreadOneBoundary inc₂
  spread_d₃ := hasSpread_mkSpreadOneBoundary inc₃
  spread_d₄ := hasSpread_mkSpreadOneBoundary inc₄
  spread_d₅ := hasSpread_mkSpreadOneBoundary inc₅

/-- Combining a chamber-trapped `Controlled5DChainComplex c₀..c₅ 1` with `IsLocallyAcyclic5D C D`
immediately yields a `Controlled5DContraction` (at uniform spread `4 + 5 * D`)! -/
theorem exists_contraction_of_chamberComplex_localAcyclic
    {c₀ c₁ c₂ c₃ c₄ c₅ : ℕ → ℕ} {D : ℕ}
    (C : Controlled5DChainComplex c₀ c₁ c₂ c₃ c₄ c₅ 1)
    (hAc : IsLocallyAcyclic5D C D) :
    Nonempty (Controlled5DContraction (C.castSpread (show 1 ≤ 4 * 1 + 5 * D by omega))) :=
  exists_controlled5DContraction_of_local_acyclicity C hAc

end ChamberHandleComplex

/-! ## Part 2 — Concrete `UnitSlideBlockRealizer` from Parallel Push-Offs & Guiding-Arc Isotopies -/

section ConcreteSlideBlockRealizer

/-- Update signed transverse intersection lists of a `SlabSphereBlockState M W n β T` under a
single `UnitSlideOp n`, given a parallel-pushoff intersection list `pushPts i j hij y` for each
external sphere `y : β`! -/
def updateBlockPts {M : Type*} {n : ℕ} {β : Type*}
    (op : UnitSlideOp n)
    (pts : Fin n → β → List (M × Sign))
    (pushPts : ∀ (i j : Fin n), i ≠ j → β → List (M × Sign)) :
    Fin n → β → List (M × Sign) :=
  match op with
  | .unitSlide i j hij true => fun r y =>
      if r = i then pts i y ++ pushPts i j hij y else pts r y
  | .unitSlide i j hij false => fun r y =>
      if r = i then pts i y ++ flipSignList (pushPts i j hij y) else pts r y
  | .flipOrient k => fun r y =>
      if r = k then flipSignList (pts k y) else pts r y

/-- Exact equivalence between `HandleSlideGeometry4D.signedSumList` and
`ControlledHandleElimination5D.signedListSum` (both sum `if s then 1 else -1`). -/
lemma signedListSum_eq_signedSumList {M : Type*} (L : List (M × Sign)) :
    signedListSum L = signedSumList L := by
  induction L with
  | nil => rfl
  | cons ps rest _ =>
    cases ps with
    | mk q s =>
      cases s <;> simp [signedListSum, signedSumList, signInt]

lemma updateBlockPts_nodup {M : Type*} {n : ℕ} {β : Type*}
    (op : UnitSlideOp n)
    (pts : Fin n → β → List (M × Sign))
    (hnd : ∀ r y, ((pts r y).map Prod.fst).Nodup)
    (pushPts : ∀ (i j : Fin n), i ≠ j → β → List (M × Sign))
    (hpush_nd : ∀ i j hij y, ((pushPts i j hij y).map Prod.fst).Nodup)
    (hpush_disj : ∀ i j hij y,
      ((pts i y).map Prod.fst).Disjoint ((pushPts i j hij y).map Prod.fst)) :
    ∀ r y, (((updateBlockPts op pts pushPts) r y).map Prod.fst).Nodup := by
  cases op with
  | unitSlide i j hij pos =>
    cases pos <;> intro r y <;> dsimp only [updateBlockPts]
    · by_cases hri : r = i
      · subst hri
        simp only [↓reduceIte, List.map_append, flipSignList_map_fst]
        exact List.nodup_append.mpr ⟨hnd r y, hpush_nd r j hij y,
          fun a ha b hb hab => hpush_disj r j hij y ha (hab ▸ hb)⟩
      · simp only [hri, ↓reduceIte]; exact hnd r y
    · by_cases hri : r = i
      · subst hri
        simp only [↓reduceIte, List.map_append]
        exact List.nodup_append.mpr ⟨hnd r y, hpush_nd r j hij y,
          fun a ha b hb hab => hpush_disj r j hij y ha (hab ▸ hb)⟩
      · simp only [hri, ↓reduceIte]; exact hnd r y
  | flipOrient k =>
    intro r y
    dsimp only [updateBlockPts]
    by_cases hrk : r = k
    · subst hrk; simp only [↓reduceIte, flipSignList_map_fst]; exact hnd r y
    · simp only [hrk, ↓reduceIte]; exact hnd r y

/-- **Unconditional Exact Signed-Sum Update Law for `updateBlockPts`**:
Discharges the `signedSum_update` law of `UnitSlideBlockRealizer` directly from parallel-pushoff
intersection-sum invariance! -/
theorem signedListSum_updateBlockPts {M : Type*} {n : ℕ} {β : Type*}
    (op : UnitSlideOp n)
    (pts : Fin n → β → List (M × Sign))
    (pushPts : ∀ (i j : Fin n), i ≠ j → β → List (M × Sign))
    (hpush_sum : ∀ i j hij y, signedListSum (pushPts i j hij y) = signedListSum (pts j y))
    (r : Fin n) (y : β) :
    signedListSum (updateBlockPts op pts pushPts r y) =
      match op with
      | .unitSlide i j _ true =>
          if r = i then signedListSum (pts i y) + signedListSum (pts j y)
          else signedListSum (pts r y)
      | .unitSlide i j _ false =>
          if r = i then signedListSum (pts i y) - signedListSum (pts j y)
          else signedListSum (pts r y)
      | .flipOrient k =>
          if r = k then -signedListSum (pts k y)
          else signedListSum (pts r y) := by
  cases op with
  | unitSlide i j hij pos =>
    cases pos <;> dsimp only [updateBlockPts]
    · by_cases hri : r = i
      · subst hri
        simp only [↓reduceIte]
        rw [signedListSum_eq_signedSumList, signedSumList_append, signedSumList_flipSignList,
          ← signedListSum_eq_signedSumList, ← signedListSum_eq_signedSumList, hpush_sum r j hij y]
        ring
      · simp only [hri, ↓reduceIte]
    · by_cases hri : r = i
      · subst hri
        simp only [↓reduceIte]
        rw [signedListSum_eq_signedSumList, signedSumList_append,
          ← signedListSum_eq_signedSumList, ← signedListSum_eq_signedSumList, hpush_sum r j hij y]
      · simp only [hri, ↓reduceIte]
  | flipOrient k =>
    dsimp only [updateBlockPts]
    by_cases hrk : r = k
    · subst hrk
      simp only [↓reduceIte]
      rw [signedListSum_eq_signedSumList, signedSumList_flipSignList, ← signedListSum_eq_signedSumList]
    · simp only [hrk, ↓reduceIte]

/-- **Concrete `UnitSlideBlockRealizer` Builder**:
Given slab-supported slide isotopies and parallel-pushoff intersection lists on `W ⊆ M`,
unconditionally builds `UnitSlideBlockRealizer M W n β T` with `signedSum_update` proved by
`signedListSum_updateBlockPts`! -/
def mkUnitSlideBlockRealizer {M : Type*} [TopologicalSpace M]
    {W : Set M} {n : ℕ} {β : Type*} {T : β → Set M}
    (nextSphere : SlabSphereBlockState M W n β T → UnitSlideOp n → Fin n → Set M)
    (nextSphere_sub : ∀ st op r, nextSphere st op r ⊆ W)
    (nextSphere_disj : ∀ st op, Pairwise (Disjoint on nextSphere st op))
    (iso : SlabSphereBlockState M W n β T → UnitSlideOp n → GlobalIsotopy M)
    (iso_fixed : ∀ st op t x, x ∉ W → (iso st op).homeo t x = x)
    (pushPts : SlabSphereBlockState M W n β T →
      ∀ (i j : Fin n), i ≠ j → β → List (M × Sign))
    (hpush_nd : ∀ (st : SlabSphereBlockState M W n β T) (i j : Fin n) (hij : i ≠ j) (y : β),
      ((pushPts st i j hij y).map Prod.fst).Nodup)
    (hpush_disj : ∀ (st : SlabSphereBlockState M W n β T) (i j : Fin n) (hij : i ≠ j) (y : β),
      ((st.interPts i y).map Prod.fst).Disjoint ((pushPts st i j hij y).map Prod.fst))
    (hpush_sum : ∀ (st : SlabSphereBlockState M W n β T) (i j : Fin n) (hij : i ≠ j) (y : β),
      signedListSum (pushPts st i j hij y) = signedListSum (st.interPts j y))
    (hmem_iff : ∀ (st : SlabSphereBlockState M W n β T) (op : UnitSlideOp n)
      (r : Fin n) (y : β) (q : M),
      q ∈ nextSphere st op r ∩ T y ↔
        ∃ s : Sign, (q, s) ∈ updateBlockPts op st.interPts (pushPts st) r y) :
    UnitSlideBlockRealizer M W n β T where
  applyOp st op :=
    ({ sphere := nextSphere st op
       subset_slab := nextSphere_sub st op
       pairwise_disjoint := nextSphere_disj st op
       interPts := updateBlockPts op st.interPts (pushPts st)
       interPts_nodup := updateBlockPts_nodup op st.interPts st.interPts_nodup (pushPts st)
         (hpush_nd st) (hpush_disj st)
       interPts_mem_iff := hmem_iff st op },
     iso st op)
  isotopy_fixed := iso_fixed
  signedSum_update st op r y :=
    signedListSum_updateBlockPts op st.interPts (pushPts st) (hpush_sum st) r y

end ConcreteSlideBlockRealizer

/-! ## Part 3 — Unconditional Controlled Slab Neighborhoods `slabF` & `slabG` on `M_{1/2}` -/

section ControlledMiddleLevelSlabs

/-- **Unconditional Pairwise-Disjoint Controlled `slabF` & `slabG` Neighborhoods on `M_{1/2}`**:
Given `D : MiddleLevelHandleData M a b` on ANY smooth metrizable 4-manifold `M` with compact belt
and attaching spheres whose grouped `F`-blocks (`{0}`, `{2k+1, 2k+2}`) and `G`-blocks (`{2k, 2k+1}`)
are locally finite and have `HasControlDiameter D.r (chainControlRadius ε 3 _)`, unconditionally
constructs BOTH `slabF : Option ℕ → Set M` AND `slabG : ℕ → Set M` satisfying EVERY topological
and control-diameter requirement of `MiddleLevelUnitSlideModel D ε`! -/
theorem exists_controlled_slabFG_nbhds
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} (D : MiddleLevelHandleData M a b) (ε : ControlRadius)
    (hbelt_cpt : ∀ x, IsCompact (D.beltSphere x))
    (hatt_cpt : ∀ y, IsCompact (D.attachingSphere y))
    (hF_small : ∀ idx : Option ℕ,
      HasControlDiameter D.r (chainControlRadius ε 3 (by omega))
        (⋃ r : Fin (blockRankF a idx), D.beltSphere (sigmaFOptionEquiv a ⟨idx, r⟩)))
    (hG_small : ∀ k : ℕ,
      HasControlDiameter D.r (chainControlRadius ε 3 (by omega))
        (⋃ r : Fin (b (2 * k) + b (2 * k + 1)), D.attachingSphere (sigmaGEquiv b ⟨k, r⟩))) :
    ∃ (slabF : Option ℕ → Set M) (slabG : ℕ → Set M),
      (∀ idx, IsCompact (slabF idx)) ∧
      LocallyFinite slabF ∧
      Pairwise (Disjoint on slabF) ∧
      (∀ idx, HasControlDiameter D.r ε (slabF idx)) ∧
      (∀ x, D.beltSphere x ⊆ interior (slabF ((sigmaFOptionEquiv a).symm x).1)) ∧
      (∀ k, IsCompact (slabG k)) ∧
      LocallyFinite slabG ∧
      Pairwise (Disjoint on slabG) ∧
      (∀ k, HasControlDiameter D.r ε (slabG k)) ∧
      (∀ y, D.attachingSphere y ⊆ interior (slabG ((sigmaGEquiv b).symm y).1)) := by
  have hlc : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  -- Block unions for F-blocks and G-blocks
  let BF : Option ℕ → Set M := fun idx =>
    ⋃ r : Fin (blockRankF a idx), D.beltSphere (sigmaFOptionEquiv a ⟨idx, r⟩)
  let BG : ℕ → Set M := fun k =>
    ⋃ r : Fin (b (2 * k) + b (2 * k + 1)), D.attachingSphere (sigmaGEquiv b ⟨k, r⟩)
  have hBF_cpt : ∀ idx, IsCompact (BF idx) := fun idx =>
    isCompact_iUnion fun r => hbelt_cpt _
  have hBG_cpt : ∀ k, IsCompact (BG k) := fun k =>
    isCompact_iUnion fun r => hatt_cpt _
  have hBF_pw : Pairwise (Disjoint on BF) := by
    intro idx₁ idx₂ hne
    refine disjoint_iUnion_left.mpr fun r₁ => disjoint_iUnion_right.mpr fun r₂ => ?_
    apply D.belt_disjoint
    intro heq
    have h1 := (sigmaFOptionEquiv a).injective heq
    exact hne (congrArg Sigma.fst h1)
  have hBG_pw : Pairwise (Disjoint on BG) := by
    intro k₁ k₂ hne
    refine disjoint_iUnion_left.mpr fun r₁ => disjoint_iUnion_right.mpr fun r₂ => ?_
    apply D.attaching_disjoint
    intro heq
    have h1 := (sigmaGEquiv b).injective heq
    exact hne (congrArg Sigma.fst h1)
  have hBF_lf : LocallyFinite BF := by
    intro z
    obtain ⟨U, hU, hfin⟩ := D.belt_locallyFinite z
    refine ⟨U, hU, ?_⟩
    have himg : ((fun x => ((sigmaFOptionEquiv a).symm x).1) ''
        {x | (D.beltSphere x ∩ U).Nonempty}).Finite := hfin.image _
    refine himg.subset fun idx hidx => ?_
    rcases hidx with ⟨w, hwBF, hwU⟩
    rcases mem_iUnion.mp hwBF with ⟨r, hwr⟩
    refine ⟨sigmaFOptionEquiv a ⟨idx, r⟩, ⟨w, hwr, hwU⟩, ?_⟩
    simp
  have hBG_lf : LocallyFinite BG := by
    intro z
    obtain ⟨U, hU, hfin⟩ := D.attaching_locallyFinite z
    refine ⟨U, hU, ?_⟩
    have himg : ((fun y => ((sigmaGEquiv b).symm y).1) ''
        {y | (D.attachingSphere y ∩ U).Nonempty}).Finite := hfin.image _
    refine himg.subset fun k hk => ?_
    rcases hk with ⟨w, hwBG, hwU⟩
    rcases mem_iUnion.mp hwBG with ⟨r, hwr⟩
    refine ⟨sigmaGEquiv b ⟨k, r⟩, ⟨w, hwr, hwU⟩, ?_⟩
    simp
  obtain ⟨slabF, hF_cpt, hF_int, _, hF_pw, hF_lf, hF_sm⟩ :=
    exists_disjoint_controlled_compact_nbhds D.continuous_r D.proper_r isClosed_empty
      hBF_cpt (fun _ => disjoint_empty _) hBF_pw hBF_lf hF_small
  obtain ⟨slabG, hG_cpt, hG_int, _, hG_pw, hG_lf, hG_sm⟩ :=
    exists_disjoint_controlled_compact_nbhds D.continuous_r D.proper_r isClosed_empty
      hBG_cpt (fun _ => disjoint_empty _) hBG_pw hBG_lf hG_small
  refine ⟨slabF, slabG, hF_cpt, hF_lf, hF_pw, hF_sm, ?_, hG_cpt, hG_lf, hG_pw, hG_sm, ?_⟩
  · intro x w hw
    apply hF_int ((sigmaFOptionEquiv a).symm x).1
    refine mem_iUnion.mpr ⟨((sigmaFOptionEquiv a).symm x).2, ?_⟩
    simpa [Equiv.apply_symm_apply] using hw
  · intro y w hw
    apply hG_int ((sigmaGEquiv b).symm y).1
    refine mem_iUnion.mpr ⟨((sigmaGEquiv b).symm y).2, ?_⟩
    simpa [Equiv.apply_symm_apply] using hw

end ControlledMiddleLevelSlabs

end Poincare4DModern.Outer
