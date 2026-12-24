import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_UnconditionalStep3Bridge5D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace

/-- Partition the nondistinguished crossings into opposite-sign excess pairs,
for an arbitrary prescribed positive diagonal. -/
theorem extract_excess_pairs_of_kronecker_delta_at_given_diagonal_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {ι₁ ι₂ : Type} [DecidableEq ι₂]
    (belt : ι₁ → AnnularCInfFramedSphere M ∅)
    (att : ι₂ → AnnularCInfFramedSphere M ∅)
    (hbelt_inj : ∀ i, Function.Injective (belt i).core)
    (hatt_inj : ∀ j, Function.Injective (att j).core)
    (perm : ι₁ ≃ ι₂)
    (hfin : ∀ i j, {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att j).core q.2}.Finite)
    (htrans : ∀ i j (q : SphereS2 × SphereS2), (belt i).core q.1 = (att j).core q.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (belt i) q.1)
        (annularSphereLocalCoreMap4D (att j) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0)
    (hkronecker : ∀ i j,
      letI : Fintype {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att j).core q.2} :=
        (hfin i j).fintype
      (∑ q : {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att j).core q.2},
        manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (belt i) q.1.1)
          (annularSphereLocalCoreMap4D (att j) q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) =
        if perm i = j then 1 else 0)
    (θ_S θ_T : ι₁ → SphereS2) (p : ι₁ → M)
    (hp_S : ∀ i, (belt i).core (θ_S i) = p i)
    (hp_T : ∀ i, (att (perm i)).core (θ_T i) = p i)
    (hdiag_given : ∀ i, manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D (belt i) (θ_S i))
      (annularSphereLocalCoreMap4D (att (perm i)) (θ_T i))
      (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)) = 1) :
    ∃ (χ : Type) (pairX : χ → ι₁) (pairY : χ → ι₂)
      (posS posT negS negT : χ → SphereS2) (posPt negPt : χ → M),
      (∀ k : χ, (belt (pairX k)).core (posS k) = posPt k ∧
                (att (pairY k)).core (posT k) = posPt k ∧
                manifoldTransverseSign4D orient
                  (annularSphereLocalCoreMap4D (belt (pairX k)) (posS k))
                  (annularSphereLocalCoreMap4D (att (pairY k)) (posT k))
                  (sphereLocalCoord4D (posS k)) (sphereLocalCoord4D (posT k)) = 1) ∧
      (∀ k : χ, (belt (pairX k)).core (negS k) = negPt k ∧
                (att (pairY k)).core (negT k) = negPt k ∧
                manifoldTransverseSign4D orient
                  (annularSphereLocalCoreMap4D (belt (pairX k)) (negS k))
                  (annularSphereLocalCoreMap4D (att (pairY k)) (negT k))
                  (sphereLocalCoord4D (negS k)) (sphereLocalCoord4D (negT k)) = -1) ∧
      (∀ k : χ, posPt k ≠ negPt k) ∧
      (∀ (k : χ) (i : ι₁), perm i = pairY k → pairX k = i → posPt k ≠ p i ∧ negPt k ≠ p i) ∧
      (∀ i j m, m ∈ Set.range (att j).core ∩ Set.range (belt i).core →
        ¬ (perm i = j ∧ m = p i) →
        ∃ k : χ, pairX k = i ∧ pairY k = j ∧ (m = posPt k ∨ m = negPt k)) := by
  classical
  let S : ι₁ → ι₂ → Set (SphereS2 × SphereS2) := fun i j =>
    {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att j).core q.2}
  let sgnInt : ∀ i j, S i j → ℤ := fun i j q =>
    manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D (belt i) q.1.1)
      (annularSphereLocalCoreMap4D (att j) q.1.2)
      (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)
  let sgnBool : ∀ i j, S i j → Bool := fun i j q => decide (0 < sgnInt i j q)
  have hsgn_eq : ∀ i j (q : S i j), signToInt (sgnBool i j q) = sgnInt i j q := fun i j q => by
    rcases manifoldTransverseSign4D_eq_pm_one_s3b orient (htrans i j q.1 q.2) with h | h
    · simp only [sgnBool, sgnInt, h]; decide
    · simp only [sgnBool, sgnInt, h]; decide
  -- The prescribed positive crossing may be removed; the sum on the remaining finite set is zero.
  let p₀ (i : ι₁) : S i (perm i) := ⟨(θ_S i, θ_T i), (hp_S i).trans (hp_T i).symm⟩
  have hp₀_pos : ∀ i, sgnBool i (perm i) (p₀ i) = true := by
    intro i
    simp only [sgnBool, sgnInt, p₀, hdiag_given]
    decide
  have hdiag : ∀ i : ι₁,
      letI : Fintype (S i (perm i)) := (hfin i (perm i)).fintype
      ∃ inv : {q : S i (perm i) // q ≠ p₀ i} → {q : S i (perm i) // q ≠ p₀ i},
        Function.Involutive inv ∧
        (∀ q, inv q ≠ q) ∧
        (∀ q, sgnBool i (perm i) (inv q).1 = !(sgnBool i (perm i) q.1)) := by
    intro i
    letI : Fintype (S i (perm i)) := (hfin i (perm i)).fintype
    have hsum : (∑ q : S i (perm i), signToInt (sgnBool i (perm i) q)) = 1 := by
      have h1 := hkronecker i (perm i)
      simp only [↓reduceIte] at h1
      convert h1 using 1
      refine Finset.sum_congr rfl fun q _ => hsgn_eq i (perm i) q
    let R : Set (S i (perm i)) := {q : S i (perm i) | q ≠ p₀ i}
    have hsum_R : (∑ q : R, signToInt (sgnBool i (perm i) q.1)) = 0 := by
      have hsplit : (∑ q : S i (perm i), signToInt (sgnBool i (perm i) q)) =
          signToInt (sgnBool i (perm i) (p₀ i)) +
            ∑ q ∈ Finset.univ.erase (p₀ i), signToInt (sgnBool i (perm i) q) :=
        (Finset.add_sum_erase Finset.univ (fun q : S i (perm i) => signToInt (sgnBool i (perm i) q))
          (Finset.mem_univ (p₀ i))).symm
      have hsub : ∑ q ∈ Finset.univ.erase (p₀ i), signToInt (sgnBool i (perm i) q) =
          ∑ q : R, signToInt (sgnBool i (perm i) q.1) := by
        let eR : {q : S i (perm i) // q ∈ Finset.univ.erase (p₀ i)} ≃ R :=
          { toFun := fun q => ⟨q.1, (Finset.mem_erase.mp q.2).1⟩
            invFun := fun q => ⟨q.1, Finset.mem_erase.mpr ⟨q.2, Finset.mem_univ _⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Finset.sum_attach (Finset.univ.erase (p₀ i))]
        exact Fintype.sum_equiv eR (fun q => signToInt (sgnBool i (perm i) q.1))
          (fun q => signToInt (sgnBool i (perm i) q.1)) (fun _ => rfl)
      have h1 : signToInt (sgnBool i (perm i) (p₀ i)) = 1 := by simp [signToInt, hp₀_pos i]
      linarith
    exact exists_signReversing_involution_of_sum_zero (S := R)
      (fun q => sgnBool i (perm i) q.1) hsum_R
  choose invD hinvD_invol hinvD_nofix hinvD_opp using hdiag
  -- Off-diagonal `j ≠ perm i`: extract sign-reversing involution on ALL crossings!
  have hoff : ∀ (i : ι₁) (j : ι₂), perm i ≠ j →
      letI : Fintype (S i j) := (hfin i j).fintype
      ∃ inv : S i j → S i j,
        Function.Involutive inv ∧
        (∀ q, inv q ≠ q) ∧
        (∀ q, sgnBool i j (inv q) = !(sgnBool i j q)) := by
    intro i j hne
    letI : Fintype (S i j) := (hfin i j).fintype
    have hsum : (∑ q : S i j, signToInt (sgnBool i j q)) = 0 := by
      have h1 := hkronecker i j
      simp only [hne, ↓reduceIte] at h1
      convert h1 using 1
      refine Finset.sum_congr rfl fun q _ => hsgn_eq i j q
    exact exists_signReversing_involution_of_sum_zero (sgnBool i j) hsum
  choose invO hinvO_invol hinvO_nofix hinvO_opp using hoff
  -- Define excess-pair index type `χ` as the disjoint union of positive excess crossings!
  let χD : Type := Σ i : ι₁, {q : {q : S i (perm i) // q ≠ p₀ i} // sgnBool i (perm i) q.1 = true}
  let χO : Type := Σ i : ι₁, Σ j : ι₂, Σ _hne : PLift (perm i ≠ j), {q : S i j // sgnBool i j q = true}
  let χ : Type := χD ⊕ χO
  let pairX : χ → ι₁ := Sum.elim (fun k => k.1) (fun k => k.1)
  let pairY : χ → ι₂ := Sum.elim (fun k => perm k.1) (fun k => k.2.1)
  let posS : χ → SphereS2 := Sum.elim (fun k => k.2.1.1.1.1) (fun k => k.2.2.2.1.1.1)
  let posT : χ → SphereS2 := Sum.elim (fun k => k.2.1.1.1.2) (fun k => k.2.2.2.1.1.2)
  let negS : χ → SphereS2 := Sum.elim (fun k => (invD k.1 k.2.1).1.1.1) (fun k => (invO k.1 k.2.1 k.2.2.1.down k.2.2.2.1).1.1)
  let negT : χ → SphereS2 := Sum.elim (fun k => (invD k.1 k.2.1).1.1.2) (fun k => (invO k.1 k.2.1 k.2.2.1.down k.2.2.2.1).1.2)
  let posPt : χ → M := fun k => (belt (pairX k)).core (posS k)
  let negPt : χ → M := fun k => (belt (pairX k)).core (negS k)
  have hsgn_true : ∀ {i j} {q : S i j}, sgnBool i j q = true → sgnInt i j q = 1 := fun {i j q} h => by
    have := hsgn_eq i j q; rw [h] at this; simpa [signToInt] using this.symm
  have hsgn_false : ∀ {i j} {q : S i j}, sgnBool i j q = false → sgnInt i j q = -1 := fun {i j q} h => by
    have := hsgn_eq i j q; rw [h] at this; simpa [signToInt] using this.symm
  refine ⟨χ, pairX, pairY, posS, posT, negS, negT, posPt, negPt, ?_, ?_, ?_, ?_, ?_⟩
  · -- Positive crossing properties
    intro k; cases k with
    | inl k =>
      exact ⟨rfl, k.2.1.1.2.symm, hsgn_true k.2.2⟩
    | inr k =>
      exact ⟨rfl, k.2.2.2.1.2.symm, hsgn_true k.2.2.2.2⟩
  · -- Negative crossing properties
    intro k; cases k with
    | inl k =>
      have hf : sgnBool k.1 (perm k.1) (invD k.1 k.2.1).1 = false := by
        rw [hinvD_opp k.1 k.2.1, k.2.2]; rfl
      exact ⟨rfl, (invD k.1 k.2.1).1.2.symm, hsgn_false hf⟩
    | inr k =>
      have hf : sgnBool k.1 k.2.1 (invO k.1 k.2.1 k.2.2.1.down k.2.2.2.1) = false := by
        rw [hinvO_opp k.1 k.2.1 k.2.2.1.down k.2.2.2.1, k.2.2.2.2]; rfl
      exact ⟨rfl, (invO k.1 k.2.1 k.2.2.1.down k.2.2.2.1).2.symm, hsgn_false hf⟩
  · -- `posPt k ≠ negPt k` (distinct points, since signs are `+1 ≠ -1` and `belt`/`att` are injective!)
    intro k hEq
    cases k with
    | inl k =>
      have h1 : k.2.1.1.1.1 = (invD k.1 k.2.1).1.1.1 := hbelt_inj k.1 hEq
      have h2 : k.2.1.1.1.2 = (invD k.1 k.2.1).1.1.2 :=
        hatt_inj (perm k.1) (k.2.1.1.2.symm.trans (hEq.trans (invD k.1 k.2.1).1.2))
      have hpair : invD k.1 k.2.1 = k.2.1 :=
        Subtype.ext (Subtype.ext (Prod.ext h1.symm h2.symm))
      exact hinvD_nofix k.1 k.2.1 hpair
    | inr k =>
      have h1 : k.2.2.2.1.1.1 = (invO k.1 k.2.1 k.2.2.1.down k.2.2.2.1).1.1 := hbelt_inj k.1 hEq
      have h2 : k.2.2.2.1.1.2 = (invO k.1 k.2.1 k.2.2.1.down k.2.2.2.1).1.2 :=
        hatt_inj k.2.1 (k.2.2.2.1.2.symm.trans (hEq.trans (invO k.1 k.2.1 k.2.2.1.down k.2.2.2.1).2))
      have hpair : invO k.1 k.2.1 k.2.2.1.down k.2.2.2.1 = k.2.2.2.1 :=
        Subtype.ext (Prod.ext h1.symm h2.symm)
      exact hinvO_nofix k.1 k.2.1 k.2.2.1.down k.2.2.2.1 hpair
  · -- Neither `posPt k` nor `negPt k` equals `p i`
    intro k i hpy hpx
    cases k with
    | inl k =>
      dsimp only [pairX] at hpx; subst hpx
      refine ⟨fun hEq => ?_, fun hEq => ?_⟩
      · have h1 : k.2.1.1.1.1 = (p₀ k.1).1.1 := hbelt_inj k.1 (hEq.trans (hp_S k.1).symm)
        have h2 : k.2.1.1.1.2 = (p₀ k.1).1.2 :=
          hatt_inj (perm k.1) (k.2.1.1.2.symm.trans (hEq.trans (hp_T k.1).symm))
        exact k.2.1.2 (Subtype.ext (Prod.ext h1 h2))
      · have h1 : (invD k.1 k.2.1).1.1.1 = (p₀ k.1).1.1 := hbelt_inj k.1 (hEq.trans (hp_S k.1).symm)
        have h2 : (invD k.1 k.2.1).1.1.2 = (p₀ k.1).1.2 :=
          hatt_inj (perm k.1) ((invD k.1 k.2.1).1.2.symm.trans (hEq.trans (hp_T k.1).symm))
        exact (invD k.1 k.2.1).2 (Subtype.ext (Prod.ext h1 h2))
    | inr k =>
      dsimp only [pairX, pairY] at hpx hpy
      subst hpx; exact False.elim (k.2.2.1.down hpy)
  · -- Every excess intersection point is covered!
    intro i j m ⟨⟨wT, hwT⟩, ⟨wS, hwS⟩⟩ hnot
    let q : S i j := ⟨(wS, wT), hwS.trans hwT.symm⟩
    by_cases hij : perm i = j
    · subst hij
      have hq_ne : q ≠ p₀ i := fun hEq => hnot ⟨rfl, by
        have h1 : wS = θ_S i := congrArg (fun z : S i (perm i) => z.1.1) hEq
        rw [← hwS, h1]; exact hp_S i⟩
      let q' : {x : S i (perm i) // x ≠ p₀ i} := ⟨q, hq_ne⟩
      cases hsb : sgnBool i (perm i) q with
      | true =>
        refine ⟨Sum.inl ⟨i, ⟨q', hsb⟩⟩, rfl, rfl, Or.inl hwS.symm⟩
      | false =>
        have hinv_pos : sgnBool i (perm i) (invD i q').1 = true := by
          rw [hinvD_opp i q', hsb]; rfl
        refine ⟨Sum.inl ⟨i, ⟨invD i q', hinv_pos⟩⟩, rfl, rfl, Or.inr ?_⟩
        change m = (belt i).core (invD i (invD i q')).1.1.1
        rw [hinvD_invol i q']; exact hwS.symm
    · cases hsb : sgnBool i j q with
      | true =>
        refine ⟨Sum.inr ⟨i, j, PLift.up hij, ⟨q, hsb⟩⟩, rfl, rfl, Or.inl hwS.symm⟩
      | false =>
        have hinv_pos : sgnBool i j (invO i j hij q) = true := by
          rw [hinvO_opp i j hij q, hsb]; rfl
        refine ⟨Sum.inr ⟨i, j, PLift.up hij, ⟨invO i j hij q, hinv_pos⟩⟩, rfl, rfl, Or.inr ?_⟩
        change m = (belt i).core (invO i j hij (invO i j hij q)).1.1
        rw [hinvO_invol i j hij q]; exact hwS.symm


#print axioms extract_excess_pairs_of_kronecker_delta_at_given_diagonal_4d

end Poincare4DModern.Outer
