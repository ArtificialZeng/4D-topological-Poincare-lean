import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.MilnorMorseBoundaryFormula5D
import Submission.P4D.Poincare4DModern.Outer.UnconditionalCappedCylinderProduct5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pure Index-2/3 Wall-Trapped 5D Morse Diagonalization (`Pure23MorseDiagonalization5D`)

After 5D handle trading eliminates all index-`0, 1, 4, 5` critical points of a wall-trapped
self-indexed Morse structure `S : WallTrappedSelfIndexedStructure hU D eU δ` on `CappedCylinder U`
(`∀ w, IsCriticalPt → S.critIdx w = 2 ∨ S.critIdx w = 3`), the 6-term controlled Morse chain complex
collapses directly to a **SINGLE bounded-spread isomorphism**
`∂₃ : GradedFreeZ (S.slabCount 3) ≃ₗ[ℤ] GradedFreeZ (S.slabCount 2)`
whose matrix entries are **LITERALLY** the Milnor Morse boundary incidences `topMorseInc S 2`
(signed transverse intersection numbers of index-3 attaching 2-spheres and index-2 belt 2-spheres
on the middle level `M_{5/2} = {S.F_self = 5/2}` — with ZERO chain-folding summands from
indices `0, 1, 4, 5`!).

This module provides the exact algebraic-to-geometric bridge connecting Pillar 2A
(`MilnorMorseBoundaryFormula5D`), Step 1B (`0/1/4/5`-free handle trading), Step 1A (index-2/3
regular handle layer extraction), and Step 2 (middle-level annular handle slides to Kronecker delta):

1. **Exact Basis Preservation of Coarse Rebinning (`rebinEquiv_symm_single`, `rebinEquiv_single`,
   `pairingMatrixEntry_rebin_to_spreadOneIso`)**:
   Proves that `ControlledChainFolding.rebinEquiv` sends each fine slab basis vector
   `DirectSum.of _ n (Pi.single i 1)` to the exact coarse basis vector indexed by
   `(rebinSigmaEquiv D hD a).symm ⟨n, i⟩`, so the matrix entries of `rebin_to_spreadOneIso` equal
   the original fine-slab matrix entries verbatim!
2. **Bounded-Spread Matrix Transpose & Per-Sphere Sign Conjugation (`gradedTransposeEquiv`,
   `gradedSignEquiv`)**:
   Transposes any spread-`≤ d` `LinearEquiv` `GradedFreeZ a ≃ₗ[ℤ] GradedFreeZ b` into an exact
   spread-`≤ d` `LinearEquiv` `GradedFreeZ b ≃ₗ[ℤ] GradedFreeZ a`, and conjugates by arbitrary
   `±1` per-sphere orientation signs `σ₂, σ₃` at spread `0`.
3. **Pure-2/3 Wall-Trapped Morse Diagonalization (`exists_pure23_morse_diagonalization_5d` and
   `exists_pure23_morse_diagonalization_and_doubleScale_5d`)**:
   For ANY contractible smooth 4-manifold `P`, ANY small-scale (`≤ 1/8`) `L₀`-controlled
   `0/1/4/5`-free `S : WallTrappedSelfIndexedStructure hU D eU δ`, and ANY `±1` per-handle
   orientation signs `σ₂, σ₃`:
   - produces BOTH direct (`C₃ → C₂`) and transposed (`C₂ → C₃`) `SpreadOneIso`s matching
     `topMorseInc S 2` verbatim via `rebinSigmaEquiv`,
   - extracts BOTH parallel bounded-spread handle-slide diagonalizations `(U₂, V₃, perm₃₂)` and
     `(U₃, V₂, perm₂₃)` reducing the matrix to exact Kronecker delta,
   - establishes uniform `Wctrl.r`-diameter bounds on all coarse slide blocks and matched pairs,
     and pairs them with `exists_unconditional_middleLevel_doubleScale_and_collar_5d`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function DirectSum
open Poincare4DModern.Algebra Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

/-! ## Part 1 — Exact Basis Preservation of `rebinEquiv` & `rebin_to_spreadOneIso` -/

section RebinBasisPreservation

lemma rangeBlockEquiv_single (f : ℕ → ℕ) :
    ∀ (m : ℕ) (j : Fin m) (r : Fin (f j.1)),
      rangeBlockEquiv f m
        (Pi.single (M := fun k : Fin m => Fin (f k.1) → ℤ) j (Pi.single r (1 : ℤ))) =
        Pi.single (rangeSigmaEquiv f m ⟨j, r⟩) (1 : ℤ)
  | 0, j, _ => Fin.elim0 j
  | m + 1, j, r => by
    refine Fin.lastCases (motive := fun j => ∀ r : Fin (f j.1),
      rangeBlockEquiv f (m + 1)
        (Pi.single (M := fun k : Fin (m + 1) => Fin (f k.1) → ℤ) j (Pi.single r (1 : ℤ))) =
        Pi.single (rangeSigmaEquiv f (m + 1) ⟨j, r⟩) (1 : ℤ)) ?_ ?_ j r
    · intro r'
      have hrhs : rangeSigmaEquiv f (m + 1) ⟨Fin.last m, r'⟩ =
          finCongr (Finset.sum_range_succ f m).symm (finSumFinEquiv (Sum.inr r')) := by
        simp [rangeSigmaEquiv]
      rw [hrhs]
      change castFun (Finset.sum_range_succ f m).symm
        (prodFinEquiv (∑ k ∈ Finset.range m, f k) (f m)
          (rangeBlockEquiv f m (fun k : Fin m =>
            Pi.single (M := fun k : Fin (m + 1) => Fin (f k.1) → ℤ)
              (Fin.last m) (Pi.single r' (1 : ℤ)) k.castSucc),
          Pi.single (M := fun k : Fin (m + 1) => Fin (f k.1) → ℤ)
            (Fin.last m) (Pi.single r' (1 : ℤ)) (Fin.last m))) = _
      have hzero : (fun k : Fin m =>
          Pi.single (M := fun k : Fin (m + 1) => Fin (f k.1) → ℤ)
            (Fin.last m) (Pi.single r' (1 : ℤ)) k.castSucc) = 0 := by
        funext k
        exact Pi.single_eq_of_ne (Fin.castSucc_ne_last k) _
      rw [hzero, map_zero, Pi.single_eq_same, prodFinEquiv_single_right, castFun_single]
    · intro j' r'
      have hrhs : rangeSigmaEquiv f (m + 1) ⟨j'.castSucc, r'⟩ =
          finCongr (Finset.sum_range_succ f m).symm
            (finSumFinEquiv (Sum.inl (rangeSigmaEquiv f m ⟨j', r'⟩))) := by
        simp [rangeSigmaEquiv]
      rw [hrhs]
      change castFun (Finset.sum_range_succ f m).symm
        (prodFinEquiv (∑ k ∈ Finset.range m, f k) (f m)
          (rangeBlockEquiv f m (fun k : Fin m =>
            Pi.single (M := fun k : Fin (m + 1) => Fin (f k.1) → ℤ)
              j'.castSucc (Pi.single r' (1 : ℤ)) k.castSucc),
          Pi.single (M := fun k : Fin (m + 1) => Fin (f k.1) → ℤ)
            j'.castSucc (Pi.single r' (1 : ℤ)) (Fin.last m))) = _
      have hleft : (fun k : Fin m =>
          Pi.single (M := fun k : Fin (m + 1) => Fin (f k.1) → ℤ)
            j'.castSucc (Pi.single r' (1 : ℤ)) k.castSucc) =
          Pi.single (M := fun k : Fin m => Fin (f k.1) → ℤ) j' (Pi.single r' (1 : ℤ)) := by
        funext k
        by_cases hk : k = j'
        · subst hk; simp only [Pi.single_eq_same]
        · have hne : k.castSucc ≠ j'.castSucc := fun h => hk (Fin.castSucc_inj.mp h)
          rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hk]
      have hlast : Pi.single (M := fun k : Fin (m + 1) => Fin (f k.1) → ℤ)
          j'.castSucc (Pi.single r' (1 : ℤ)) (Fin.last m) = 0 :=
        Pi.single_eq_of_ne (Fin.castSucc_ne_last j').symm _
      rw [hleft, hlast, rangeBlockEquiv_single f m j' r', prodFinEquiv_single_left, castFun_single]

lemma rebinOutBlock_single (D : ℕ) (a : ℕ → ℕ) (k : ℕ) (r : Fin D) (i : Fin (rebinRank D a k)) :
    let p := (rangeSigmaEquiv (fun j => a (k * D + j)) D).symm i
    rebinOutBlock D a k r (Pi.single i (1 : ℤ)) =
      if h : r = p.1 then
        castFun (congrArg (fun q : Fin D => a (k * D + q.1)) h.symm) (Pi.single p.2 (1 : ℤ))
      else 0 := by
  intro p
  have hi_eq : Pi.single i (1 : ℤ) =
      rangeBlockEquiv (fun j => a (k * D + j)) D
        (Pi.single (M := fun q : Fin D => Fin (a (k * D + q.1)) → ℤ) p.1 (Pi.single p.2 (1 : ℤ))) := by
    rw [rangeBlockEquiv_single, Equiv.apply_symm_apply]
  unfold rebinOutBlock
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hi_eq, LinearEquiv.symm_apply_apply,
    LinearMap.proj_apply]
  split_ifs with h
  · subst h; simp only [Pi.single_eq_same, castFun_self]
  · exact Pi.single_eq_of_ne h _

lemma rebinEquiv_symm_single (D : ℕ) (hD : 0 < D) (a : ℕ → ℕ)
    (k : ℕ) (i : Fin (rebinRank D a k)) :
    (rebinEquiv D hD a).symm
        (DirectSum.of (fun j => Fin (rebinRank D a j) → ℤ) k (Pi.single i (1 : ℤ))) =
      DirectSum.of (fun m => Fin (a m) → ℤ)
        (rebinSigmaEquiv D hD a ⟨k, i⟩).1
        (Pi.single (rebinSigmaEquiv D hD a ⟨k, i⟩).2 (1 : ℤ)) := by
  rw [rebinEquiv_symm_of]
  set p := (rangeSigmaEquiv (fun j => a (k * D + j)) D).symm i with hp_def
  rw [Finset.sum_eq_single p.1]
  · rw [rebinOutBlock_single]
    simp only [← hp_def, ↓reduceDIte, castFun_self]
    rfl
  · intro r _ hr
    rw [rebinOutBlock_single]
    simp only [← hp_def, hr, ↓reduceDIte, map_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ p.1))

lemma rebinEquiv_single (D : ℕ) (hD : 0 < D) (a : ℕ → ℕ) (n : ℕ) (i : Fin (a n)) :
    rebinEquiv D hD a (DirectSum.of (fun m => Fin (a m) → ℤ) n (Pi.single i (1 : ℤ))) =
      DirectSum.of (fun k => Fin (rebinRank D a k) → ℤ)
        ((rebinSigmaEquiv D hD a).symm ⟨n, i⟩).1
        (Pi.single ((rebinSigmaEquiv D hD a).symm ⟨n, i⟩).2 (1 : ℤ)) := by
  apply (rebinEquiv D hD a).symm.injective
  rw [LinearEquiv.symm_apply_apply, rebinEquiv_symm_single, Equiv.apply_symm_apply]

/-- **Exact Matrix-Entry Formula for `rebin_to_spreadOneIso`**:
Coarse rebinning preserves EVERY matrix entry verbatim under `rebinSigmaEquiv`! -/
theorem pairingMatrixEntry_rebin_to_spreadOneIso {a b : ℕ → ℕ} {D : ℕ} (hD : 0 < D)
    (E : GradedFreeZ a ≃ₗ[ℤ] GradedFreeZ b)
    (hfwd : HasSpread D E.toLinearMap) (hinv : HasSpread D E.symm.toLinearMap)
    (x : Σ k : ℕ, Fin (rebinRank D a k)) (y : Σ m : ℕ, Fin (rebinRank D b m)) :
    pairingMatrixEntry (rebin_to_spreadOneIso hD E hfwd hinv).equiv.toLinearMap x y =
      pairingMatrixEntry E.toLinearMap
        (rebinSigmaEquiv D hD a x) (rebinSigmaEquiv D hD b y) := by
  rcases x with ⟨k, i⟩
  rcases y with ⟨m, j⟩
  unfold pairingMatrixEntry rebin_to_spreadOneIso
  dsimp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]
  rw [rebinEquiv_symm_single D hD a k i]
  set v : GradedFreeZ b :=
    E (DirectSum.of (fun n => Fin (a n) → ℤ)
      (rebinSigmaEquiv D hD a ⟨k, i⟩).1
      (Pi.single (rebinSigmaEquiv D hD a ⟨k, i⟩).2 (1 : ℤ)))
  have hv_sum : v = ∑ q ∈ v.support, DirectSum.of (fun n => Fin (b n) → ℤ) q (v q) :=
    (DFinsupp.sum_single (f := v)).symm
  have hsingle : ∀ (q : ℕ) (w : Fin (b q) → ℤ),
      rebinEquiv D hD b (DirectSum.of (fun n => Fin (b n) → ℤ) q w) m j =
        ∑ r : Fin (b q), w r *
          (if (rebinSigmaEquiv D hD b).symm ⟨q, r⟩ = ⟨m, j⟩ then (1 : ℤ) else 0) := by
    intro q w
    have hw : w = ∑ r : Fin (b q), w r • Pi.single r (1 : ℤ) := by
      funext r₀
      rw [Finset.sum_apply, Finset.sum_eq_single r₀]
      · simp
      · intro r _ hr; simp [Pi.single_eq_of_ne (Ne.symm hr)]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ r₀))
    conv_lhs => rw [hw]
    rw [← DirectSum.lof_eq_of ℤ, map_sum, map_sum, DFinsupp.finsetSum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, map_smul, DirectSum.smul_apply, Pi.smul_apply, smul_eq_mul,
      DirectSum.lof_eq_of, rebinEquiv_single D hD b q r]
    congr 1
    set p := (rebinSigmaEquiv D hD b).symm ⟨q, r⟩
    by_cases hp1 : p.1 = m
    · rcases p with ⟨p1, p2⟩
      dsimp only at hp1
      subst hp1
      rw [DirectSum.of_eq_same, Pi.single_apply]
      by_cases hp2 : j = p2
      · subst hp2; simp
      · simp [hp2, Ne.symm hp2]
    · rw [DirectSum.of_eq_of_ne (β := fun t => Fin (rebinRank D b t) → ℤ) p.1 m _ (Ne.symm hp1),
        Pi.zero_apply]
      have hne : p ≠ ⟨m, j⟩ := fun h => hp1 (congrArg Sigma.fst h)
      simp [hne]
  conv_lhs => rw [hv_sum, map_sum, DFinsupp.finsetSum_apply, Finset.sum_apply]
  simp_rw [hsingle]
  set tgt := rebinSigmaEquiv D hD b ⟨m, j⟩
  have htgt_iff : ∀ (q : ℕ) (r : Fin (b q)),
      ((rebinSigmaEquiv D hD b).symm ⟨q, r⟩ = ⟨m, j⟩) ↔ (⟨q, r⟩ = tgt) := by
    intro q r
    constructor
    · intro h
      have h2 := congrArg (rebinSigmaEquiv D hD b) h
      simpa [tgt] using h2
    · intro h
      rw [h]; exact Equiv.symm_apply_apply _ _
  simp_rw [htgt_iff]
  by_cases hsupp : tgt.1 ∈ v.support
  · rw [Finset.sum_eq_single tgt.1]
    · rw [Finset.sum_eq_single tgt.2]
      · simp
      · intro r _ hr
        have hne : (⟨tgt.1, r⟩ : Σ n, Fin (b n)) ≠ tgt := by
          intro h; apply hr
          rcases tgt with ⟨t1, t2⟩
          exact eq_of_heq (Sigma.mk.inj h).2
        simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ tgt.2))
    · intro q _ hq
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : (⟨q, r⟩ : Σ n, Fin (b n)) ≠ tgt := fun h => hq (congrArg Sigma.fst h)
      simp [hne]
    · intro hnot; exact False.elim (hnot hsupp)
  · have hv0 : v tgt.1 = 0 := by
      by_contra hne
      exact hsupp (DFinsupp.mem_support_iff.mpr hne)
    rw [hv0, Pi.zero_apply]
    refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun r _ => ?_
    have hqne : q ≠ tgt.1 := fun h => hsupp (h ▸ hq)
    have hne : (⟨q, r⟩ : Σ n, Fin (b n)) ≠ tgt := fun h => hqne (congrArg Sigma.fst h)
    simp [hne]

end RebinBasisPreservation

/-! ## Part 2 — Bounded-Spread Matrix Transpose & Per-Handle Sign Conjugation -/

section TransposeAndSignConjugation

lemma pairingMatrixEntry_eq_zero_of_spread {a b : ℕ → ℕ} {s : ℕ}
    {L : GradedFreeZ a →ₗ[ℤ] GradedFreeZ b} (hL : HasSpread s L)
    (n : ℕ) (i : Fin (a n)) (m : ℕ) (j : Fin (b m))
    (hfar : (s : ℤ) < |(m : ℤ) - (n : ℤ)|) :
    pairingMatrixEntry L ⟨n, i⟩ ⟨m, j⟩ = 0 := by
  unfold pairingMatrixEntry
  rw [hL n m (Pi.single i 1) hfar, Pi.zero_apply]

/-- Exact matrix transpose of a spread-`≤ s` linear map `L : GradedFreeZ a →ₗ[ℤ] GradedFreeZ b`. -/
def gradedTranspose (s : ℕ) {a b : ℕ → ℕ} (L : GradedFreeZ a →ₗ[ℤ] GradedFreeZ b) :
    GradedFreeZ b →ₗ[ℤ] GradedFreeZ a :=
  mkBoundedSpreadBoundary s (fun m j n i => pairingMatrixEntry L ⟨n, i⟩ ⟨m, j⟩)

lemma hasSpread_gradedTranspose (s : ℕ) {a b : ℕ → ℕ} (L : GradedFreeZ a →ₗ[ℤ] GradedFreeZ b) :
    HasSpread s (gradedTranspose s L) :=
  hasSpread_mkBoundedSpreadBoundary s _

lemma pairingMatrixEntry_gradedTranspose (s : ℕ) {a b : ℕ → ℕ}
    {L : GradedFreeZ a →ₗ[ℤ] GradedFreeZ b} (hL : HasSpread s L)
    (y : Σ m : ℕ, Fin (b m)) (x : Σ n : ℕ, Fin (a n)) :
    pairingMatrixEntry (gradedTranspose s L) y x = pairingMatrixEntry L x y := by
  rcases x with ⟨n, i⟩
  rcases y with ⟨m, j⟩
  have htrap : ∀ (m' : ℕ) (j' : Fin (b m')) (n' : ℕ) (i' : Fin (a n')),
      (s : ℤ) < |(n' : ℤ) - (m' : ℤ)| → pairingMatrixEntry L ⟨n', i'⟩ ⟨m', j'⟩ = 0 := by
    intro m' j' n' i' hfar
    apply pairingMatrixEntry_eq_zero_of_spread hL
    rwa [abs_sub_comm]
  exact mkBoundedSpreadBoundary_eval s _ htrap m j n i

lemma pairingMatrixEntry_comp_of_spread {a b c : ℕ → ℕ} {s₁ s₂ : ℕ}
    {L₁ : GradedFreeZ a →ₗ[ℤ] GradedFreeZ b} (hL₁ : HasSpread s₁ L₁)
    {L₂ : GradedFreeZ b →ₗ[ℤ] GradedFreeZ c} (_hL₂ : HasSpread s₂ L₂)
    (x : Σ n : ℕ, Fin (a n)) (z : Σ r : ℕ, Fin (c r)) :
    pairingMatrixEntry (L₂.comp L₁) x z =
      ∑ m ∈ Finset.Icc (x.1 - s₁) (x.1 + s₁), ∑ j : Fin (b m),
        pairingMatrixEntry L₁ x ⟨m, j⟩ * pairingMatrixEntry L₂ ⟨m, j⟩ z := by
  rcases x with ⟨n, i⟩
  rcases z with ⟨r, l⟩
  unfold pairingMatrixEntry
  simp only [LinearMap.comp_apply]
  set v : GradedFreeZ b := L₁ (DirectSum.of (fun k => Fin (a k) → ℤ) n (Pi.single i 1))
  have hv_icc : v = ∑ m ∈ Finset.Icc (n - s₁) (n + s₁),
      DirectSum.of (fun k => Fin (b k) → ℤ) m (v m) := by
    ext m j
    rw [DFinsupp.finsetSum_apply, Finset.sum_apply]
    by_cases hm : m ∈ Finset.Icc (n - s₁) (n + s₁)
    · rw [Finset.sum_eq_single m]
      · rw [DirectSum.of_eq_same]
      · intro k _ hkm
        rw [DirectSum.of_eq_of_ne (β := fun t => Fin (b t) → ℤ) k m _ hkm.symm, Pi.zero_apply]
      · intro hnot; exact False.elim (hnot hm)
    · rw [Finset.mem_Icc] at hm
      have hfar : (s₁ : ℤ) < |(m : ℤ) - (n : ℤ)| := by
        rcases lt_or_ge m (n - s₁) with hlt | hge
        · rw [abs_of_neg (by omega)]; omega
        · rw [abs_of_pos (by omega)]; omega
      have hv0 : v m = 0 := hL₁ n m (Pi.single i 1) hfar
      rw [hv0, Pi.zero_apply]
      symm
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkm : k ≠ m := fun h => hm (Finset.mem_Icc.mp (h ▸ hk))
      rw [DirectSum.of_eq_of_ne (β := fun t => Fin (b t) → ℤ) k m _ hkm.symm, Pi.zero_apply]
  conv_lhs => rw [hv_icc, map_sum, DFinsupp.finsetSum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hvm : v m = ∑ j : Fin (b m), v m j • Pi.single j (1 : ℤ) := by
    funext j₀
    rw [Finset.sum_apply, Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ j₀))
  conv_lhs => rw [hvm, ← DirectSum.lof_eq_of ℤ, map_sum, map_sum, DFinsupp.finsetSum_apply,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, DirectSum.smul_apply, Pi.smul_apply, smul_eq_mul, DirectSum.lof_eq_of]

/-- Exact matrix transpose of a bounded-spread linear equivalence `E : GradedFreeZ a ≃ₗ[ℤ] GradedFreeZ b`. -/
def gradedTransposeEquiv (d : ℕ) {a b : ℕ → ℕ}
    (E : GradedFreeZ a ≃ₗ[ℤ] GradedFreeZ b)
    (hfwd : HasSpread d E.toLinearMap) (hinv : HasSpread d E.symm.toLinearMap) :
    GradedFreeZ b ≃ₗ[ℤ] GradedFreeZ a := by
  refine LinearEquiv.ofLinearMap (gradedTranspose d E.toLinearMap)
    (gradedTranspose d E.symm.toLinearMap) ?_ ?_
  · refine gradedFreeZ_linearMap_ext_slabGen fun n i => ?_
    ext r l
    have hcomp : pairingMatrixEntry ((gradedTranspose d E.toLinearMap).comp
        (gradedTranspose d E.symm.toLinearMap)) ⟨n, i⟩ ⟨r, l⟩ =
        pairingMatrixEntry (LinearMap.id : GradedFreeZ a →ₗ[ℤ] GradedFreeZ a) ⟨n, i⟩ ⟨r, l⟩ := by
      rw [pairingMatrixEntry_comp_of_spread (hasSpread_gradedTranspose d E.symm.toLinearMap)
        (hasSpread_gradedTranspose d E.toLinearMap)]
      have hid : pairingMatrixEntry (E.symm.toLinearMap.comp E.toLinearMap) ⟨r, l⟩ ⟨n, i⟩ =
          pairingMatrixEntry (LinearMap.id : GradedFreeZ a →ₗ[ℤ] GradedFreeZ a) ⟨r, l⟩ ⟨n, i⟩ := by
        simp [pairingMatrixEntry]
      rw [pairingMatrixEntry_comp_of_spread hfwd hinv] at hid
      have hsum_eq :
          (∑ m ∈ Finset.Icc (n - d) (n + d), ∑ j : Fin (b m),
            pairingMatrixEntry (gradedTranspose d E.symm.toLinearMap) ⟨n, i⟩ ⟨m, j⟩ *
              pairingMatrixEntry (gradedTranspose d E.toLinearMap) ⟨m, j⟩ ⟨r, l⟩) =
          (∑ m ∈ Finset.Icc (r - d) (r + d), ∑ j : Fin (b m),
            pairingMatrixEntry E.toLinearMap ⟨r, l⟩ ⟨m, j⟩ *
              pairingMatrixEntry E.symm.toLinearMap ⟨m, j⟩ ⟨n, i⟩) := by
        simp_rw [pairingMatrixEntry_gradedTranspose d hinv, pairingMatrixEntry_gradedTranspose d hfwd,
          mul_comm (pairingMatrixEntry E.symm.toLinearMap _ _)]
        let U := Finset.Icc (n - d) (n + d) ∪ Finset.Icc (r - d) (r + d)
        have h1 : ∀ m ∈ U, m ∉ Finset.Icc (n - d) (n + d) →
            (∑ j : Fin (b m), pairingMatrixEntry E.toLinearMap ⟨r, l⟩ ⟨m, j⟩ *
              pairingMatrixEntry E.symm.toLinearMap ⟨m, j⟩ ⟨n, i⟩) = 0 := by
          intro m _ hm
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [Finset.mem_Icc] at hm
          have hfar : (d : ℤ) < |(n : ℤ) - (m : ℤ)| := by
            rcases lt_or_ge m (n - d) with hlt | hge
            · rw [abs_of_pos (by omega)]; omega
            · rw [abs_of_neg (by omega)]; omega
          rw [pairingMatrixEntry_eq_zero_of_spread hinv m j n i hfar, mul_zero]
        have h2 : ∀ m ∈ U, m ∉ Finset.Icc (r - d) (r + d) →
            (∑ j : Fin (b m), pairingMatrixEntry E.toLinearMap ⟨r, l⟩ ⟨m, j⟩ *
              pairingMatrixEntry E.symm.toLinearMap ⟨m, j⟩ ⟨n, i⟩) = 0 := by
          intro m _ hm
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [Finset.mem_Icc] at hm
          have hfar : (d : ℤ) < |(m : ℤ) - (r : ℤ)| := by
            rcases lt_or_ge m (r - d) with hlt | hge
            · rw [abs_of_neg (by omega)]; omega
            · rw [abs_of_pos (by omega)]; omega
          rw [pairingMatrixEntry_eq_zero_of_spread hfwd r l m j hfar, zero_mul]
        rw [Finset.sum_subset Finset.subset_union_left h1,
          ← Finset.sum_subset Finset.subset_union_right h2]
      rw [hsum_eq, hid]
      unfold pairingMatrixEntry
      simp only [LinearMap.id_apply]
      by_cases hnr : n = r
      · subst hnr
        rw [DirectSum.of_eq_same, DirectSum.of_eq_same, Pi.single_apply, Pi.single_apply]
        by_cases hil : i = l
        · subst hil; simp
        · simp [hil, Ne.symm hil]
      · rw [DirectSum.of_eq_of_ne (β := fun k => Fin (a k) → ℤ) r n _ hnr,
          DirectSum.of_eq_of_ne (β := fun k => Fin (a k) → ℤ) n r _ (Ne.symm hnr)]
        rfl
    exact hcomp
  · refine gradedFreeZ_linearMap_ext_slabGen fun m j => ?_
    ext s k
    have hcomp : pairingMatrixEntry ((gradedTranspose d E.symm.toLinearMap).comp
        (gradedTranspose d E.toLinearMap)) ⟨m, j⟩ ⟨s, k⟩ =
        pairingMatrixEntry (LinearMap.id : GradedFreeZ b →ₗ[ℤ] GradedFreeZ b) ⟨m, j⟩ ⟨s, k⟩ := by
      rw [pairingMatrixEntry_comp_of_spread (hasSpread_gradedTranspose d E.toLinearMap)
        (hasSpread_gradedTranspose d E.symm.toLinearMap)]
      have hid : pairingMatrixEntry (E.toLinearMap.comp E.symm.toLinearMap) ⟨s, k⟩ ⟨m, j⟩ =
          pairingMatrixEntry (LinearMap.id : GradedFreeZ b →ₗ[ℤ] GradedFreeZ b) ⟨s, k⟩ ⟨m, j⟩ := by
        simp [pairingMatrixEntry]
      rw [pairingMatrixEntry_comp_of_spread hinv hfwd] at hid
      have hsum_eq :
          (∑ n ∈ Finset.Icc (m - d) (m + d), ∑ i : Fin (a n),
            pairingMatrixEntry (gradedTranspose d E.toLinearMap) ⟨m, j⟩ ⟨n, i⟩ *
              pairingMatrixEntry (gradedTranspose d E.symm.toLinearMap) ⟨n, i⟩ ⟨s, k⟩) =
          (∑ n ∈ Finset.Icc (s - d) (s + d), ∑ i : Fin (a n),
            pairingMatrixEntry E.symm.toLinearMap ⟨s, k⟩ ⟨n, i⟩ *
              pairingMatrixEntry E.toLinearMap ⟨n, i⟩ ⟨m, j⟩) := by
        simp_rw [pairingMatrixEntry_gradedTranspose d hfwd, pairingMatrixEntry_gradedTranspose d hinv,
          mul_comm (pairingMatrixEntry E.toLinearMap _ _)]
        let U := Finset.Icc (m - d) (m + d) ∪ Finset.Icc (s - d) (s + d)
        have h1 : ∀ n ∈ U, n ∉ Finset.Icc (m - d) (m + d) →
            (∑ i : Fin (a n), pairingMatrixEntry E.symm.toLinearMap ⟨s, k⟩ ⟨n, i⟩ *
              pairingMatrixEntry E.toLinearMap ⟨n, i⟩ ⟨m, j⟩) = 0 := by
          intro n _ hn
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [Finset.mem_Icc] at hn
          have hfar : (d : ℤ) < |(m : ℤ) - (n : ℤ)| := by
            rcases lt_or_ge n (m - d) with hlt | hge
            · rw [abs_of_pos (by omega)]; omega
            · rw [abs_of_neg (by omega)]; omega
          rw [pairingMatrixEntry_eq_zero_of_spread hfwd n i m j hfar, mul_zero]
        have h2 : ∀ n ∈ U, n ∉ Finset.Icc (s - d) (s + d) →
            (∑ i : Fin (a n), pairingMatrixEntry E.symm.toLinearMap ⟨s, k⟩ ⟨n, i⟩ *
              pairingMatrixEntry E.toLinearMap ⟨n, i⟩ ⟨m, j⟩) = 0 := by
          intro n _ hn
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [Finset.mem_Icc] at hn
          have hfar : (d : ℤ) < |(n : ℤ) - (s : ℤ)| := by
            rcases lt_or_ge n (s - d) with hlt | hge
            · rw [abs_of_neg (by omega)]; omega
            · rw [abs_of_pos (by omega)]; omega
          rw [pairingMatrixEntry_eq_zero_of_spread hinv s k n i hfar, zero_mul]
        rw [Finset.sum_subset Finset.subset_union_left h1,
          ← Finset.sum_subset Finset.subset_union_right h2]
      rw [hsum_eq, hid]
      unfold pairingMatrixEntry
      simp only [LinearMap.id_apply]
      by_cases hms : m = s
      · subst hms
        rw [DirectSum.of_eq_same, DirectSum.of_eq_same, Pi.single_apply, Pi.single_apply]
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk, Ne.symm hjk]
      · rw [DirectSum.of_eq_of_ne (β := fun r => Fin (b r) → ℤ) s m _ hms,
          DirectSum.of_eq_of_ne (β := fun r => Fin (b r) → ℤ) m s _ (Ne.symm hms)]
        rfl
    exact hcomp

lemma hasSpread_gradedTransposeEquiv_fwd (d : ℕ) {a b : ℕ → ℕ}
    (E : GradedFreeZ a ≃ₗ[ℤ] GradedFreeZ b)
    (hfwd : HasSpread d E.toLinearMap) (hinv : HasSpread d E.symm.toLinearMap) :
    HasSpread d (gradedTransposeEquiv d E hfwd hinv).toLinearMap :=
  hasSpread_gradedTranspose d E.toLinearMap

lemma hasSpread_gradedTransposeEquiv_inv (d : ℕ) {a b : ℕ → ℕ}
    (E : GradedFreeZ a ≃ₗ[ℤ] GradedFreeZ b)
    (hfwd : HasSpread d E.toLinearMap) (hinv : HasSpread d E.symm.toLinearMap) :
    HasSpread d (gradedTransposeEquiv d E hfwd hinv).symm.toLinearMap :=
  hasSpread_gradedTranspose d E.symm.toLinearMap

lemma pairingMatrixEntry_gradedTransposeEquiv (d : ℕ) {a b : ℕ → ℕ}
    (E : GradedFreeZ a ≃ₗ[ℤ] GradedFreeZ b)
    (hfwd : HasSpread d E.toLinearMap) (hinv : HasSpread d E.symm.toLinearMap)
    (y : Σ m : ℕ, Fin (b m)) (x : Σ n : ℕ, Fin (a n)) :
    pairingMatrixEntry (gradedTransposeEquiv d E hfwd hinv).toLinearMap y x =
      pairingMatrixEntry E.toLinearMap x y :=
  pairingMatrixEntry_gradedTranspose d hfwd y x

private def signFiberLinearMap {a : ℕ → ℕ} (σ : (Σ n : ℕ, Fin (a n)) → ℤ) (n : ℕ) :
    (Fin (a n) → ℤ) →ₗ[ℤ] (Fin (a n) → ℤ) where
  toFun := fun v i => σ ⟨n, i⟩ * v i
  map_add' := fun u v => by funext i; simp [mul_add]
  map_smul' := fun c v => by funext i; simp [mul_left_comm]

/-- Spread-0 diagonal `±1` sign-flip linear equivalence on `GradedFreeZ a`. -/
def gradedSignEquiv {a : ℕ → ℕ} (σ : (Σ n : ℕ, Fin (a n)) → ℤ)
    (hσ : ∀ x, σ x * σ x = 1) : GradedFreeZ a ≃ₗ[ℤ] GradedFreeZ a := by
  let F : GradedFreeZ a →ₗ[ℤ] GradedFreeZ a :=
    DirectSum.toModule ℤ ℕ (GradedFreeZ a) fun n =>
      (DirectSum.lof ℤ ℕ (fun k => Fin (a k) → ℤ) n).comp (signFiberLinearMap σ n)
  refine LinearEquiv.ofLinearMap F F ?_ ?_ <;>
  · apply DirectSum.linearMap_ext; intro n; apply LinearMap.ext; intro v
    simp only [F, LinearMap.comp_apply, LinearMap.id_apply, DirectSum.toModule_lof,
      signFiberLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    funext i
    rw [← mul_assoc, hσ ⟨n, i⟩, one_mul]

lemma gradedSignEquiv_of {a : ℕ → ℕ} (σ : (Σ n : ℕ, Fin (a n)) → ℤ)
    (hσ : ∀ x, σ x * σ x = 1) (n : ℕ) (v : Fin (a n) → ℤ) :
    gradedSignEquiv σ hσ (DirectSum.of (fun k => Fin (a k) → ℤ) n v) =
      DirectSum.of (fun k => Fin (a k) → ℤ) n (fun i => σ ⟨n, i⟩ * v i) := by
  rw [← DirectSum.lof_eq_of ℤ]
  change (DirectSum.toModule ℤ ℕ (GradedFreeZ a) fun k =>
      (DirectSum.lof ℤ ℕ (fun r => Fin (a r) → ℤ) k).comp (signFiberLinearMap σ k))
      (DirectSum.lof ℤ ℕ (fun r => Fin (a r) → ℤ) n v) = _
  rw [DirectSum.toModule_lof]
  rfl

lemma gradedSignEquiv_apply {a : ℕ → ℕ} (σ : (Σ n : ℕ, Fin (a n)) → ℤ)
    (hσ : ∀ x, σ x * σ x = 1) (v : GradedFreeZ a) (m : ℕ) (j : Fin (a m)) :
    (gradedSignEquiv σ hσ v) m j = σ ⟨m, j⟩ * v m j := by
  have hv : v = ∑ q ∈ v.support, DirectSum.of (fun k => Fin (a k) → ℤ) q (v q) :=
    (DFinsupp.sum_single (f := v)).symm
  conv_lhs => rw [hv, map_sum, DFinsupp.finsetSum_apply, Finset.sum_apply]
  simp_rw [gradedSignEquiv_of]
  by_cases hm : m ∈ v.support
  · rw [Finset.sum_eq_single m]
    · rw [DirectSum.of_eq_same]
    · intro q _ hqm
      rw [DirectSum.of_eq_of_ne (β := fun k => Fin (a k) → ℤ) q m _ (Ne.symm hqm), Pi.zero_apply]
    · intro hnot; exact False.elim (hnot hm)
  · have hv0 : v m = 0 := by
      by_contra hne; exact hm (DFinsupp.mem_support_iff.mpr hne)
    rw [hv0, Pi.zero_apply, mul_zero]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hqm : q ≠ m := fun h => hm (h ▸ hq)
    rw [DirectSum.of_eq_of_ne (β := fun k => Fin (a k) → ℤ) q m _ (Ne.symm hqm), Pi.zero_apply]

lemma hasSpread_gradedSignEquiv {a : ℕ → ℕ} (σ : (Σ n : ℕ, Fin (a n)) → ℤ)
    (hσ : ∀ x, σ x * σ x = 1) (d : ℕ) :
    HasSpread d (gradedSignEquiv σ hσ).toLinearMap := by
  intro n m v hfar
  have hnm : m ≠ n := by
    intro h; subst h; simp at hfar; omega
  rw [LinearEquiv.coe_toLinearMap, gradedSignEquiv_of,
    DirectSum.of_eq_of_ne (β := fun k => Fin (a k) → ℤ) n m _ hnm]

lemma hasSpread_comp_of_sign {a b : ℕ → ℕ} {d : ℕ}
    (E : GradedFreeZ a ≃ₗ[ℤ] GradedFreeZ b)
    (hE : HasSpread d E.toLinearMap)
    (σa : (Σ n : ℕ, Fin (a n)) → ℤ) (hσa : ∀ x, σa x * σa x = 1)
    (σb : (Σ m : ℕ, Fin (b m)) → ℤ) (hσb : ∀ y, σb y * σb y = 1) :
    HasSpread d (((gradedSignEquiv σa hσa).trans E).trans (gradedSignEquiv σb hσb)).toLinearMap := by
  intro n m v hfar
  ext j
  change (gradedSignEquiv σb hσb (E.toLinearMap (gradedSignEquiv σa hσa
    (DirectSum.of (fun k => Fin (a k) → ℤ) n v)))) m j = 0
  rw [gradedSignEquiv_apply, gradedSignEquiv_of, hE n m _ hfar, Pi.zero_apply, mul_zero]

lemma pairingMatrixEntry_signConj {a b : ℕ → ℕ}
    (E : GradedFreeZ a ≃ₗ[ℤ] GradedFreeZ b)
    (σa : (Σ n : ℕ, Fin (a n)) → ℤ) (hσa : ∀ x, σa x * σa x = 1)
    (σb : (Σ m : ℕ, Fin (b m)) → ℤ) (hσb : ∀ y, σb y * σb y = 1)
    (x : Σ n : ℕ, Fin (a n)) (y : Σ m : ℕ, Fin (b m)) :
    pairingMatrixEntry
      (((gradedSignEquiv σa hσa).trans E).trans (gradedSignEquiv σb hσb)).toLinearMap x y =
      σa x * σb y * pairingMatrixEntry E.toLinearMap x y := by
  rcases x with ⟨n, i⟩
  rcases y with ⟨m, j⟩
  unfold pairingMatrixEntry
  change (gradedSignEquiv σb hσb (E (gradedSignEquiv σa hσa
    (DirectSum.of (fun k => Fin (a k) → ℤ) n (Pi.single i 1))))) m j = _
  rw [gradedSignEquiv_apply, gradedSignEquiv_of]
  have hsingle : (fun r : Fin (a n) =>
        σa ⟨n, r⟩ * Pi.single (M := fun _ : Fin (a n) => ℤ) i (1 : ℤ) r) =
      σa ⟨n, i⟩ • Pi.single (M := fun _ : Fin (a n) => ℤ) i (1 : ℤ) := by
    funext r
    by_cases hr : r = i
    · subst hr; simp
    · simp [Pi.single_eq_of_ne hr]
  rw [hsingle, ← DirectSum.lof_eq_of ℤ, map_smul, map_smul, DirectSum.smul_apply, Pi.smul_apply,
    smul_eq_mul, DirectSum.lof_eq_of]
  simp only [LinearEquiv.coe_toLinearMap]
  ring

end TransposeAndSignConjugation

/-! ## Part 3 — Pure Index-2/3 Wall-Trapped 5D Morse Diagonalization -/

section Pure23MorseDiagonalization

/-- If a `Controlled5DChainComplex` has `c₁ = 0` and `c₄ = 0`, any `Controlled5DContraction`
exhibits `C.d₃ : GradedFreeZ c₃ ≃ₗ[ℤ] GradedFreeZ c₂` directly as a spread-`≤ d` isomorphism! -/
def pure23_d3_linearEquiv_of_contraction {c₀ c₁ c₂ c₃ c₄ c₅ : ℕ → ℕ} {d : ℕ}
    {C : Controlled5DChainComplex c₀ c₁ c₂ c₃ c₄ c₅ d}
    (contr : Controlled5DContraction C)
    (hc₁ : ∀ n, c₁ n = 0) (hc₄ : ∀ n, c₄ n = 0) :
    GradedFreeZ c₃ ≃ₗ[ℤ] GradedFreeZ c₂ := by
  have hzero₁ : ∀ v : GradedFreeZ c₁, v = 0 := fun v => by
    ext n i; exact Fin.elim0 (by rw [hc₁ n] at i; exact i)
  have hzero₄ : ∀ v : GradedFreeZ c₄, v = 0 := fun v => by
    ext n i; exact Fin.elim0 (by rw [hc₄ n] at i; exact i)
  refine LinearEquiv.ofLinearMap C.d₃ contr.s₂ ?_ ?_
  · refine LinearMap.ext fun x => ?_
    have h2 := congrFun (congrArg DFunLike.coe contr.h₂) x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h2 ⊢
    rw [hzero₁ (C.d₂ x), map_zero, add_zero] at h2
    exact h2
  · refine LinearMap.ext fun x => ?_
    have h3 := congrFun (congrArg DFunLike.coe contr.h₃) x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h3 ⊢
    rw [hzero₄ (contr.s₃ x), map_zero, zero_add] at h3
    exact h3

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

omit [SecondCountableTopology P] in
/-- A `0/1/4/5`-free `WallTrappedSelfIndexedStructure` has identically zero `slabCount` in
indices `0, 1, 4, 5`. -/
lemma WallTrappedSelfIndexedStructure.slabCount_eq_zero_of_only23
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hOnly23 : ∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
      S.critIdx w = 2 ∨ S.critIdx w = 3)
    {j : Fin 6} (hj2 : j ≠ 2) (hj3 : j ≠ 3) (k : ℕ) :
    S.slabCount j k = 0 := by
  unfold WallTrappedSelfIndexedStructure.slabCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rw [Set.Finite.mem_toFinset] at hw
  have hcrit : IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ S.critIdx w = j := by
    cases k with
    | zero => exact ⟨hw.1, hw.2.1⟩
    | succ _ => exact ⟨hw.1, hw.2.1⟩
  rcases hOnly23 w hcrit.1 with h2 | h3
  · exact hj2 (hcrit.2.symm.trans h2)
  · exact hj3 (hcrit.2.symm.trans h3)

omit [SecondCountableTopology P] in
/-- Fine-slab `Wctrl.r` coordinate bound from `S.slabCut_Ioo` and `S.r_sm_close`:
points with `S.r_sm ∈ [S.slabCut (k_lo - 1), S.slabCut k_hi]` (or `≤ S.slabCut k_hi` when `k_lo = 0`)
have `S.Wctrl.r`-distance `≤ (k_hi - k_lo) + 3`! -/
lemma WallTrappedSelfIndexedStructure.wctrl_dist_le_of_r_sm_le_slabCut
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {k_lo k_hi : ℕ} {p q : CappedCylinder U}
    (hp_lo : k_lo = 0 ∨ S.slabCut (k_lo - 1) ≤ S.r_sm p) (hp_hi : S.r_sm p ≤ S.slabCut k_hi)
    (hq_lo : k_lo = 0 ∨ S.slabCut (k_lo - 1) ≤ S.r_sm q) (hq_hi : S.r_sm q ≤ S.slabCut k_hi) :
    dist (S.Wctrl.r p) (S.Wctrl.r q) ≤ ((k_hi - k_lo : ℕ) : ℝ) + 3 := by
  have hrp : |S.r_sm p - (S.Wctrl.r p).1| < 1 / 8 := S.r_sm_close p
  have hrq : |S.r_sm q - (S.Wctrl.r q).1| < 1 / 8 := S.r_sm_close q
  have hhi_bound : S.slabCut k_hi < (k_hi : ℝ) + 5 / 4 := (S.slabCut_Ioo k_hi).2
  have hlo_bound : ∀ (w : CappedCylinder U),
      (k_lo = 0 ∨ S.slabCut (k_lo - 1) ≤ S.r_sm w) →
      (k_lo : ℝ) - 1 / 2 ≤ (S.Wctrl.r w).1 := by
    intro w hw
    have hrw := abs_lt.mp (S.r_sm_close w)
    by_cases hk0 : k_lo = 0
    · subst hk0
      have h0 : (0 : ℝ) ≤ (S.Wctrl.r w).1 := (S.Wctrl.r w).2
      simp only [Nat.cast_zero]
      linarith
    · have hge : S.slabCut (k_lo - 1) ≤ S.r_sm w := hw.resolve_left hk0
      have hk1 : 1 ≤ k_lo := Nat.pos_of_ne_zero hk0
      have hlo_cut : ((k_lo - 1 : ℕ) : ℝ) + 3 / 4 < S.slabCut (k_lo - 1) :=
        (S.slabCut_Ioo (k_lo - 1)).1
      have hcast : ((k_lo - 1 : ℕ) : ℝ) = (k_lo : ℝ) - 1 := by
        rw [Nat.cast_sub hk1]; norm_num
      linarith [hrw.2]
  have hlo_p : (k_lo : ℝ) - 1 / 2 ≤ (S.Wctrl.r p).1 := hlo_bound p hp_lo
  have hlo_q : (k_lo : ℝ) - 1 / 2 ≤ (S.Wctrl.r q).1 := hlo_bound q hq_lo
  have hhi_p : (S.Wctrl.r p).1 ≤ (k_hi : ℝ) + 11 / 8 := by linarith [(abs_lt.mp hrp).1]
  have hhi_q : (S.Wctrl.r q).1 ≤ (k_hi : ℝ) + 11 / 8 := by linarith [(abs_lt.mp hrq).1]
  have hdist : dist (S.Wctrl.r p) (S.Wctrl.r q) = |(S.Wctrl.r p).1 - (S.Wctrl.r q).1| := rfl
  rw [hdist, abs_le]
  by_cases hle : k_lo ≤ k_hi
  · have hcast : ((k_hi - k_lo : ℕ) : ℝ) = (k_hi : ℝ) - (k_lo : ℝ) := Nat.cast_sub hle
    rw [hcast]
    constructor <;> linarith
  · have hdiff0 : k_hi - k_lo = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hle)
    have hkl : (k_hi : ℝ) ≤ (k_lo : ℝ) := by exact_mod_cast (le_of_not_ge hle)
    rw [hdiff0, Nat.cast_zero]
    constructor <;> linarith

/-- **HEADLINE THEOREM 1 (`exists_pure23_morse_diagonalization_5d`)**:
For ANY contractible smooth 4-manifold `P`, ANY small-scale (`≤ 1/8`) `L₀`-controlled
`0/1/4/5`-free `S : WallTrappedSelfIndexedStructure hU D eU δ`, and ANY `±1` per-handle
orientation signs `σ₂, σ₃`:
1. Extracts `D_bin > 0` (`D_bin = 4 * 2 + 5 * retraction.acycSpread`),
2. Builds BOTH the direct `C₃ → C₂` `SpreadOneIso` `S_32` and the transposed `C₂ → C₃`
   `SpreadOneIso` `S_23` whose matrix entries equal `σ₃ * σ₂ * topMorseInc S 2` verbatim under
   `rebinSigmaEquiv`,
3. Produces BOTH parallel bounded-spread handle-slide diagonalizations `(U₂, V₃, perm₃₂)` and
   `(U₃, V₂, perm₂₃)` reducing the matrix to the exact Kronecker delta! -/
theorem exists_pure23_morse_diagonalization_5d [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hδ_small : ∀ t : HalfLine, δ t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
        δ (S.Wctrl.r (cappedBottom U (L₀ (t, x)))))
    (hOnly23 : ∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
      S.critIdx w = 2 ∨ S.critIdx w = 3)
    (σ₂ : (Σ n : ℕ, Fin (S.slabCount 2 n)) → ℤ) (hσ₂ : ∀ x, σ₂ x * σ₂ x = 1)
    (σ₃ : (Σ m : ℕ, Fin (S.slabCount 3 m)) → ℤ) (hσ₃ : ∀ y, σ₃ y * σ₃ y = 1) :
    ∃ (D_bin : ℕ) (hD_pos : 0 < D_bin),
      let c₂ := S.slabCount 2
      let c₃ := S.slabCount 3
      let a₂ := rebinRank D_bin c₂
      let a₃ := rebinRank D_bin c₃
      let e₂ := rebinSigmaEquiv D_bin hD_pos c₂
      let e₃ := rebinSigmaEquiv D_bin hD_pos c₃
      (∃ (S_32 : SpreadOneIso a₃ a₂)
         (U₂ : BlockElementaryG a₂) (V₃ : BlockElementaryF a₃)
         (perm₃₂ : (Σ k : ℕ, Fin (a₃ k)) ≃ (Σ m : ℕ, Fin (a₂ m))),
         (∀ x y, pairingMatrixEntry S_32.equiv.toLinearMap x y =
           σ₃ (e₃ x) * σ₂ (e₂ y) * topMorseInc S 2 (e₃ x).1 (e₃ x).2 (e₂ y).1 (e₂ y).2) ∧
         (∀ (k : ℕ) (i : Fin (a₃ k)), |((perm₃₂ ⟨k, i⟩).1 : ℤ) - (k : ℤ)| ≤ 2) ∧
         (∀ x y, pairingMatrixEntry
           ((U₂.toLinearEquiv.toLinearMap.comp S_32.equiv.toLinearMap).comp V₃.toLinearEquiv.toLinearMap)
           x y = if perm₃₂ x = y then 1 else 0)) ∧
      (∃ (S_23 : SpreadOneIso a₂ a₃)
         (U₃ : BlockElementaryG a₃) (V₂ : BlockElementaryF a₂)
         (perm₂₃ : (Σ k : ℕ, Fin (a₂ k)) ≃ (Σ m : ℕ, Fin (a₃ m))),
         (∀ x y, pairingMatrixEntry S_23.equiv.toLinearMap x y =
           σ₂ (e₂ x) * σ₃ (e₃ y) * topMorseInc S 2 (e₃ y).1 (e₃ y).2 (e₂ x).1 (e₂ x).2) ∧
         (∀ (k : ℕ) (i : Fin (a₂ k)), |((perm₂₃ ⟨k, i⟩).1 : ℤ) - (k : ℤ)| ≤ 2) ∧
         (∀ x y, pairingMatrixEntry
           ((U₃.toLinearEquiv.toLinearMap.comp S_23.equiv.toLinearMap).comp V₂.toLinearEquiv.toLinearMap)
           x y = if perm₂₃ x = y then 1 else 0)) := by
  let sk := realizingTraceSkeleton_5d S hδ_small
  obtain ⟨B⟩ := exists_interiorMorseHandleHomologyBridge_5d S hδ_small
  let traces := wallTrappedMorseTraceData_of_interiorHandleHomologyBridge sk B
  obtain ⟨retraction⟩ := exists_retraction_of_interiorHandleHomologyBridge sk B
    (interiorMorseWindowFiltration_retraction_vanishes S hδ_small L₀ hL₀_track)
  let D_bin : ℕ := 4 * 2 + 5 * retraction.acycSpread
  have hD_pos : 0 < D_bin := by dsimp only [D_bin]; omega
  obtain ⟨contr⟩ := exists_contraction_of_boundedSpreadComplex_localAcyclic
    traces.morseComplex retraction.isLocallyAcyclic5D
  have hc₁ : ∀ n, S.slabCount 1 n = 0 :=
    S.slabCount_eq_zero_of_only23 hOnly23 (by decide) (by decide)
  have hc₄ : ∀ n, S.slabCount 4 n = 0 :=
    S.slabCount_eq_zero_of_only23 hOnly23 (by decide) (by decide)
  let E_raw : GradedFreeZ (S.slabCount 3) ≃ₗ[ℤ] GradedFreeZ (S.slabCount 2) :=
    pure23_d3_linearEquiv_of_contraction contr hc₁ hc₄
  have hE_raw_fwd : HasSpread D_bin E_raw.toLinearMap :=
    (traces.morseComplex.castSpread (show 2 ≤ 4 * 2 + 5 * retraction.acycSpread by omega)).spread_d₃
  have hE_raw_inv : HasSpread D_bin E_raw.symm.toLinearMap := contr.spread_s₂
  have hE_raw_entry : ∀ (x : Σ n : ℕ, Fin (S.slabCount 3 n)) (y : Σ m : ℕ, Fin (S.slabCount 2 m)),
      pairingMatrixEntry E_raw.toLinearMap x y = topMorseInc S 2 x.1 x.2 y.1 y.2 := by
    intro ⟨n, i⟩ ⟨m, j⟩
    have h1 : pairingMatrixEntry E_raw.toLinearMap ⟨n, i⟩ ⟨m, j⟩ = traces.morseInc 2 n i m j := by
      change (mkBoundedSpreadBoundary 2 (traces.morseInc 2) (slabGen (S.slabCount 3) n i)) m j =
        traces.morseInc 2 n i m j
      exact mkBoundedSpreadBoundary_eval 2 (traces.morseInc 2)
        (traces.morseInc_eq_zero_of_spread_gt_two 2) n i m j
    have h2 : traces.morseInc 2 n i m j = sk.morseIncEntry 2 n i m j := rfl
    rw [h1, h2]
    exact realizingTraceSkeleton_5d_morseIncEntry S hδ_small 2 n i m j
  -- Sign-conjugated direct equivalence `C₃ ≃ₗ C₂`
  let E_32 : GradedFreeZ (S.slabCount 3) ≃ₗ[ℤ] GradedFreeZ (S.slabCount 2) :=
    ((gradedSignEquiv σ₃ hσ₃).trans E_raw).trans (gradedSignEquiv σ₂ hσ₂)
  have hE_32_fwd : HasSpread D_bin E_32.toLinearMap :=
    hasSpread_comp_of_sign E_raw hE_raw_fwd σ₃ hσ₃ σ₂ hσ₂
  have hE_32_inv : HasSpread D_bin E_32.symm.toLinearMap := by
    have hsymm : E_32.symm =
        ((gradedSignEquiv σ₂ hσ₂).trans E_raw.symm).trans (gradedSignEquiv σ₃ hσ₃) := by
      refine LinearEquiv.ext fun v => ?_
      change (gradedSignEquiv σ₃ hσ₃).symm (E_raw.symm ((gradedSignEquiv σ₂ hσ₂).symm v)) =
        gradedSignEquiv σ₃ hσ₃ (E_raw.symm (gradedSignEquiv σ₂ hσ₂ v))
      rfl
    rw [hsymm]
    exact hasSpread_comp_of_sign E_raw.symm hE_raw_inv σ₂ hσ₂ σ₃ hσ₃
  let S_32 : SpreadOneIso (rebinRank D_bin (S.slabCount 3)) (rebinRank D_bin (S.slabCount 2)) :=
    rebin_to_spreadOneIso hD_pos E_32 hE_32_fwd hE_32_inv
  obtain ⟨U₂, V₃, perm₃₂, hsp₃₂, hdiag₃₂⟩ := controlled_handle_slides_to_delta S_32
  -- Transposed sign-conjugated equivalence `C₂ ≃ₗ C₃`
  let E_23 : GradedFreeZ (S.slabCount 2) ≃ₗ[ℤ] GradedFreeZ (S.slabCount 3) :=
    gradedTransposeEquiv D_bin E_32 hE_32_fwd hE_32_inv
  have hE_23_fwd : HasSpread D_bin E_23.toLinearMap :=
    hasSpread_gradedTransposeEquiv_fwd D_bin E_32 hE_32_fwd hE_32_inv
  have hE_23_inv : HasSpread D_bin E_23.symm.toLinearMap :=
    hasSpread_gradedTransposeEquiv_inv D_bin E_32 hE_32_fwd hE_32_inv
  let S_23 : SpreadOneIso (rebinRank D_bin (S.slabCount 2)) (rebinRank D_bin (S.slabCount 3)) :=
    rebin_to_spreadOneIso hD_pos E_23 hE_23_fwd hE_23_inv
  obtain ⟨U₃, V₂, perm₂₃, hsp₂₃, hdiag₂₃⟩ := controlled_handle_slides_to_delta S_23
  refine ⟨D_bin, hD_pos, ?_, ?_⟩
  · refine ⟨S_32, U₂, V₃, perm₃₂, fun x y => ?_, hsp₃₂, hdiag₃₂⟩
    rw [pairingMatrixEntry_rebin_to_spreadOneIso hD_pos E_32 hE_32_fwd hE_32_inv x y,
      pairingMatrixEntry_signConj E_raw σ₃ hσ₃ σ₂ hσ₂, hE_raw_entry]
  · refine ⟨S_23, U₃, V₂, perm₂₃, fun x y => ?_, hsp₂₃, hdiag₂₃⟩
    rw [pairingMatrixEntry_rebin_to_spreadOneIso hD_pos E_23 hE_23_fwd hE_23_inv x y,
      pairingMatrixEntry_gradedTransposeEquiv D_bin E_32 hE_32_fwd hE_32_inv,
      pairingMatrixEntry_signConj E_raw σ₃ hσ₃ σ₂ hσ₂, hE_raw_entry]
    ring

/-- **HEADLINE THEOREM 2 (`exists_pure23_morse_diagonalization_and_doubleScale_5d`)**:
Simultaneously provides `exists_pure23_morse_diagonalization_5d` AND
`exists_unconditional_middleLevel_doubleScale_and_collar_5d` calibrated to band width
`C_band = 3 * (D_bin : ℝ) + 8`, so EVERY coarse slide block and EVERY matched `(2,3)`-handle pair
has `< δ_circ` control diameter on `M_{5/2}` and double-scale `IsDeltaEtaOneConnected` holds on
`M_{5/2}` and on EVERY locally finite punctured complement `M_{5/2} \ Set.range p`! -/
theorem exists_pure23_morse_diagonalization_and_doubleScale_5d [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hδ_small : ∀ t : HalfLine, δ t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
        δ (S.Wctrl.r (cappedBottom U (L₀ (t, x)))))
    (hOnly23 : ∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
      S.critIdx w = 2 ∨ S.critIdx w = 3)
    (σ₂ : (Σ n : ℕ, Fin (S.slabCount 2 n)) → ℤ) (hσ₂ : ∀ x, σ₂ x * σ₂ x = 1)
    (σ₃ : (Σ m : ℕ, Fin (S.slabCount 3 m)) → ℤ) (hσ₃ : ∀ y, σ₃ y * σ₃ y = 1)
    (δ_det : ControlRadius) :
    ∃ (D_bin : ℕ) (hD_pos : 0 < D_bin),
      let c₂ := S.slabCount 2
      let c₃ := S.slabCount 3
      let a₂ := rebinRank D_bin c₂
      let a₃ := rebinRank D_bin c₃
      let e₂ := rebinSigmaEquiv D_bin hD_pos c₂
      let e₃ := rebinSigmaEquiv D_bin hD_pos c₃
      let M52 := {w : CappedInterior U // S.F_self w.1 = 5 / 2}
      let δ_circ : ControlRadius := chainControlRadius δ_det 2 (by omega)
      (∃ (S_32 : SpreadOneIso a₃ a₂)
         (U₂ : BlockElementaryG a₂) (V₃ : BlockElementaryF a₃)
         (perm₃₂ : (Σ k : ℕ, Fin (a₃ k)) ≃ (Σ m : ℕ, Fin (a₂ m))),
         (∀ x y, pairingMatrixEntry S_32.equiv.toLinearMap x y =
           σ₃ (e₃ x) * σ₂ (e₂ y) * topMorseInc S 2 (e₃ x).1 (e₃ x).2 (e₂ y).1 (e₂ y).2) ∧
         (∀ (k : ℕ) (i : Fin (a₃ k)), |((perm₃₂ ⟨k, i⟩).1 : ℤ) - (k : ℤ)| ≤ 2) ∧
         (∀ x y, pairingMatrixEntry
           ((U₂.toLinearEquiv.toLinearMap.comp S_32.equiv.toLinearMap).comp V₃.toLinearEquiv.toLinearMap)
           x y = if perm₃₂ x = y then 1 else 0)) ∧
      (∃ (S_23 : SpreadOneIso a₂ a₃)
         (U₃ : BlockElementaryG a₃) (V₂ : BlockElementaryF a₂)
         (perm₂₃ : (Σ k : ℕ, Fin (a₂ k)) ≃ (Σ m : ℕ, Fin (a₃ m))),
         (∀ x y, pairingMatrixEntry S_23.equiv.toLinearMap x y =
           σ₂ (e₂ x) * σ₃ (e₃ y) * topMorseInc S 2 (e₃ y).1 (e₃ y).2 (e₂ x).1 (e₂ x).2) ∧
         (∀ (k : ℕ) (i : Fin (a₂ k)), |((perm₂₃ ⟨k, i⟩).1 : ℤ) - (k : ℤ)| ≤ 2) ∧
         (∀ x y, pairingMatrixEntry
           ((U₃.toLinearEquiv.toLinearMap.comp S_23.equiv.toLinearMap).comp V₂.toLinearEquiv.toLinearMap)
           x y = if perm₂₃ x = y then 1 else 0)) ∧
      Nonempty (CobordismMiddleCollar (CappedCylinder U) M52) ∧
      (∃ φ : HalfLine ≃ₜ HalfLine,
        let r_mid : M52 → HalfLine := fun x => φ.symm (S.Wctrl.r x.1.1)
        Continuous r_mid ∧
        Filter.Tendsto r_mid (Filter.cocompact M52) (Filter.cocompact HalfLine) ∧
        (∀ A : Set M52,
          (∀ x ∈ A, ∀ y ∈ A, dist (S.Wctrl.r x.1.1) (S.Wctrl.r y.1.1) ≤ 3 * (D_bin : ℝ) + 8) →
          HasControlDiameter r_mid δ_circ A) ∧
        IsDeltaEtaOneConnected r_mid δ_circ δ_det ∧
        (∀ ρ : ControlRadius, (∀ t : HalfLine, δ_det t ≤ chainControlRadius ρ 2 (by omega) t) →
          IsDeltaEtaOneConnected r_mid (chainControlRadius ρ 2 (by omega)) ρ) ∧
        (∀ {J : Type} (p : J → M52), LocallyFinite (fun j => ({p j} : Set M52)) →
          IsDeltaEtaOneConnected (fun x : ((Set.range p)ᶜ : Set M52) => r_mid x.1) δ_circ δ_det ∧
          ∀ ρ : ControlRadius, (∀ t : HalfLine, δ_det t ≤ chainControlRadius ρ 2 (by omega) t) →
            IsDeltaEtaOneConnected (fun x : ((Set.range p)ᶜ : Set M52) => r_mid x.1)
              (chainControlRadius ρ 2 (by omega)) ρ)) := by
  obtain ⟨D_bin, hD_pos, h32, h23⟩ :=
    exists_pure23_morse_diagonalization_5d S hδ_small L₀ hL₀_track hOnly23 σ₂ hσ₂ σ₃ hσ₃
  have hCband : (0 : ℝ) < 3 * (D_bin : ℝ) + 8 := by positivity
  obtain ⟨hCol, φ, h1, h2, h3, h4, h5, h6⟩ :=
    exists_unconditional_middleLevel_doubleScale_and_collar_5d.{0} S hδ_small δ_det hCband
  exact ⟨D_bin, hD_pos, h32, h23, hCol, ⟨φ, h1, h2, h3, h4, h5, fun p hp => h6 p hp⟩⟩

end Pure23MorseDiagonalization

/-! ## Part 4 — Concrete Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-vacuity witness on a non-diagonal `2 × 2` unimodular block (`[[1, 1], [0, 1]]`)
verifying `pairingMatrixEntry_rebin_to_spreadOneIso`, `gradedTransposeEquiv`, and `gradedSignEquiv`. -/
theorem nonvacuity_pure23_rebin_transpose_and_signConj :
    let a : ℕ → ℕ := fun n => if n = 0 then 2 else 0
    ∃ (E : GradedFreeZ a ≃ₗ[ℤ] GradedFreeZ a)
      (hfwd : HasSpread 2 E.toLinearMap) (hinv : HasSpread 2 E.symm.toLinearMap),
      let S_rebin := rebin_to_spreadOneIso (by omega : 0 < 2)
        (gradedTransposeEquiv 2 E hfwd hinv)
        (hasSpread_gradedTransposeEquiv_fwd 2 E hfwd hinv)
        (hasSpread_gradedTransposeEquiv_inv 2 E hfwd hinv)
      pairingMatrixEntry S_rebin.equiv.toLinearMap
        ((rebinSigmaEquiv 2 (by omega) a).symm ⟨0, ⟨1, by simp [a]⟩⟩)
        ((rebinSigmaEquiv 2 (by omega) a).symm ⟨0, ⟨0, by simp [a]⟩⟩) = 1 := by
  intro a
  let shear0 : (Fin (a 0) → ℤ) ≃ₗ[ℤ] (Fin (a 0) → ℤ) :=
    { toFun := fun v i => if i.1 = 0 then v ⟨0, by simp [a]⟩ else v ⟨0, by simp [a]⟩ + v ⟨1, by simp [a]⟩
      invFun := fun v i => if i.1 = 0 then v ⟨0, by simp [a]⟩ else v ⟨1, by simp [a]⟩ - v ⟨0, by simp [a]⟩
      left_inv := fun v => by
        funext i
        rcases i with ⟨idx, hi⟩
        have hlt : idx < 2 := by simpa [a] using hi
        interval_cases idx <;> simp
      right_inv := fun v => by
        funext i
        rcases i with ⟨idx, hi⟩
        have hlt : idx < 2 := by simpa [a] using hi
        interval_cases idx <;> simp
      map_add' := fun u v => by
        funext i; by_cases h : i.1 = 0 <;> simp [h] <;> ring
      map_smul' := fun c v => by
        funext i; by_cases h : i.1 = 0 <;> simp [h] <;> ring }
  let Ffwd : GradedFreeZ a →ₗ[ℤ] GradedFreeZ a :=
    DirectSum.toModule ℤ ℕ (GradedFreeZ a) fun n =>
      if h : n = 0 then
        (DirectSum.lof ℤ ℕ (fun k => Fin (a k) → ℤ) 0).comp
          (shear0.toLinearMap.comp (castFun (congrArg a h)).toLinearMap)
      else DirectSum.lof ℤ ℕ (fun k => Fin (a k) → ℤ) n
  let Finv : GradedFreeZ a →ₗ[ℤ] GradedFreeZ a :=
    DirectSum.toModule ℤ ℕ (GradedFreeZ a) fun n =>
      if h : n = 0 then
        (DirectSum.lof ℤ ℕ (fun k => Fin (a k) → ℤ) 0).comp
          (shear0.symm.toLinearMap.comp (castFun (congrArg a h)).toLinearMap)
      else DirectSum.lof ℤ ℕ (fun k => Fin (a k) → ℤ) n
  let E : GradedFreeZ a ≃ₗ[ℤ] GradedFreeZ a :=
    LinearEquiv.ofLinearMap Ffwd Finv
      (by
        apply DirectSum.linearMap_ext; intro n; apply LinearMap.ext; intro v
        simp only [Ffwd, Finv, LinearMap.comp_apply, LinearMap.id_apply, DirectSum.toModule_lof]
        split_ifs with h
        · subst h
          simp only [LinearMap.comp_apply, DirectSum.toModule_lof, ↓reduceDIte,
            LinearEquiv.coe_toLinearMap, castFun_self, LinearEquiv.apply_symm_apply]
        · simp [h])
      (by
        apply DirectSum.linearMap_ext; intro n; apply LinearMap.ext; intro v
        simp only [Ffwd, Finv, LinearMap.comp_apply, LinearMap.id_apply, DirectSum.toModule_lof]
        split_ifs with h
        · subst h
          simp only [LinearMap.comp_apply, DirectSum.toModule_lof, ↓reduceDIte,
            LinearEquiv.coe_toLinearMap, castFun_self, LinearEquiv.symm_apply_apply]
        · simp [h])
  have hfwd : HasSpread 2 E.toLinearMap := by
    intro n m v hfar
    have hnm : m ≠ n := by intro h; subst h; simp at hfar
    change Ffwd (DirectSum.lof ℤ ℕ (fun k => Fin (a k) → ℤ) n v) m = 0
    by_cases h : n = 0
    · subst h
      have hev : Ffwd (DirectSum.lof ℤ ℕ (fun k => Fin (a k) → ℤ) 0 v) =
          DirectSum.of (fun k => Fin (a k) → ℤ) 0 (shear0 v) := by
        dsimp only [Ffwd]; rw [DirectSum.toModule_lof]; simp [DirectSum.lof_eq_of]
      rw [hev]
      exact DirectSum.of_eq_of_ne (β := fun k => Fin (a k) → ℤ) 0 m _ hnm
    · have hev : Ffwd (DirectSum.lof ℤ ℕ (fun k => Fin (a k) → ℤ) n v) =
          DirectSum.of (fun k => Fin (a k) → ℤ) n v := by
        dsimp only [Ffwd]; rw [DirectSum.toModule_lof]; simp [h, DirectSum.lof_eq_of]
      rw [hev]
      exact DirectSum.of_eq_of_ne (β := fun k => Fin (a k) → ℤ) n m _ hnm
  have hinv : HasSpread 2 E.symm.toLinearMap := by
    intro n m v hfar
    have hnm : m ≠ n := by intro h; subst h; simp at hfar
    change Finv (DirectSum.lof ℤ ℕ (fun k => Fin (a k) → ℤ) n v) m = 0
    by_cases h : n = 0
    · subst h
      have hev : Finv (DirectSum.lof ℤ ℕ (fun k => Fin (a k) → ℤ) 0 v) =
          DirectSum.of (fun k => Fin (a k) → ℤ) 0 (shear0.symm v) := by
        dsimp only [Finv]; rw [DirectSum.toModule_lof]; simp [DirectSum.lof_eq_of]
      rw [hev]
      exact DirectSum.of_eq_of_ne (β := fun k => Fin (a k) → ℤ) 0 m _ hnm
    · have hev : Finv (DirectSum.lof ℤ ℕ (fun k => Fin (a k) → ℤ) n v) =
          DirectSum.of (fun k => Fin (a k) → ℤ) n v := by
        dsimp only [Finv]; rw [DirectSum.toModule_lof]; simp [h, DirectSum.lof_eq_of]
      rw [hev]
      exact DirectSum.of_eq_of_ne (β := fun k => Fin (a k) → ℤ) n m _ hnm
  refine ⟨E, hfwd, hinv, ?_⟩
  dsimp only
  rw [pairingMatrixEntry_rebin_to_spreadOneIso, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    pairingMatrixEntry_gradedTransposeEquiv]
  unfold pairingMatrixEntry
  have hev : E.toLinearMap (DirectSum.of (fun k => Fin (a k) → ℤ) 0
      (Pi.single ⟨0, by simp [a]⟩ (1 : ℤ))) =
      DirectSum.of (fun k => Fin (a k) → ℤ) 0 (shear0 (Pi.single ⟨0, by simp [a]⟩ (1 : ℤ))) := by
    rw [← DirectSum.lof_eq_of ℤ]
    change Ffwd (DirectSum.lof ℤ ℕ (fun k => Fin (a k) → ℤ) 0
      (Pi.single ⟨0, by simp [a]⟩ (1 : ℤ))) = _
    dsimp only [Ffwd]; rw [DirectSum.toModule_lof]; simp [DirectSum.lof_eq_of]
  rw [hev, DirectSum.of_eq_same]
  change (shear0 (Pi.single ⟨0, by simp [a]⟩ (1 : ℤ))) ⟨1, by simp [a]⟩ = 1
  simp [shear0]

end NonVacuity

end Poincare4DModern.Outer
