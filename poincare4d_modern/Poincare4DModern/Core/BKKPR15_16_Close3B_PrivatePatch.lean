import Poincare4DModern.Core.BKKPR15_16Stage4PieceCrossPrepared4D

/-!
# Exact private-hit patch on the separated retained base

The patch is selected before any new torus or upper-stage geometry.
In particular, it uses no injectivity on a deleted puncture.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Q : P1APreparedStage3Output_piece η P}
  {C : ∀ k : Q.S.κ, P1APunctureChoice_piece Q k}
  {δ : ∀ k : Q.S.κ, (C k).Sizes}
  (B : P1ASeparatedBaseFamilies_piece Q C δ)
  (ρ : ∀ k : Q.S.κ, (B.base k).Thinning)

/-- The actual thinned chart fixes the zero section, even at the deleted
points. -/
theorem close3b_base_core_eq (k : Q.S.κ) (x : ClosedD2) :
    (B.base k).F (ρ k) (euc2ProdToEuc4 (x.1, 0)) =
      (Q.S.whitney k).core x := by
  unfold P1ABaseFamily_piece.F
  rw [Function.comp_apply, preparedThinMap_product_eq_v3, smul_zero]
  exact (Q.S.whitney k).extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)

/-- Positive room for the entire private product patch, uniformly
inside the retained central base. -/
theorem close3b_exists_private_radius (k : Q.S.κ) :
    ∃ (x : ClosedD2) (s : ℝ),
      (Q.S.whitney k).core x = Q.q k ∧
      0 < s ∧ 0 < ‖(x : Euc2)‖ ∧ ‖(x : Euc2)‖ + s < Q.bandStart k ∧
      (∀ j, (δ k).1 j + s < ‖(x : Euc2) - (C k).u j‖) := by
  classical
  obtain ⟨x, hx, hxpos, hxroom, _⟩ := Q.private_hit_room k
  have hgap (j : Fin (C k).g) :
      (δ k).1 j < ‖(x : Euc2) - (C k).u j‖ :=
    ((δ k).2 j).2.trans_lt ((C k).private_hit_clear x hx j)
  let I := Finset.univ (α := Fin (C k).g)
  have hI : I.Nonempty := ⟨⟨0, Nat.lt_of_succ_le (C k).hg⟩, Finset.mem_univ _⟩
  let d (j : Fin (C k).g) := ‖(x : Euc2) - (C k).u j‖ - (δ k).1 j
  obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image I d hI
  have hd : 0 < d j₀ := sub_pos.mpr (hgap j₀)
  let s := min (Q.bandStart k - ‖(x : Euc2)‖) (d j₀) / 2
  have hs : 0 < s := half_pos (lt_min (sub_pos.mpr hxroom) hd)
  have hs₁ : s < Q.bandStart k - ‖(x : Euc2)‖ := by
    have h := min_le_left (Q.bandStart k - ‖(x : Euc2)‖) (d j₀)
    dsimp only [s] at hs ⊢
    linarith only [hs, h]
  have hs₂ (j : Fin (C k).g) : s < d j := by
    have h := min_le_right (Q.bandStart k - ‖(x : Euc2)‖) (d j₀)
    have h' := hmin j (Finset.mem_univ j)
    dsimp only [s] at hs ⊢
    linarith only [hs, h, h']
  refine ⟨x,s,hx,hs,hxpos,by linarith only [hs₁],?_⟩
  intro j
  have h := hs₂ j
  dsimp only [d] at h
  linarith only [h]

/-- Product parameters at an interior disk with positive margin from all
punctures. This elementary lemma does not unfold the prepared packet. -/
theorem close3b_product_parameter {g : ℕ} (c : Fin g → Euc2) (d : Fin g → ℝ)
    (a : ℝ) (ha : a ≤ 1) (x : ClosedD2) (s : ℝ) (hs : 0 < s)
    (hroom : ‖(x : Euc2)‖ + s < a)
    (hsep : ∀ j, d j + s < ‖(x : Euc2) - c j‖)
    (u v : ClosedD2) :
    ∃ p : StandardHandle,
      (p.1 : Euc2) = x.1 + s • v.1 ∧ p.2 = u ∧
      ‖(p.1 : Euc2)‖ < a ∧
      (∀ j, d j < ‖(p.1 : Euc2) - c j‖) := by
  have hv : ‖s • v.1‖ ≤ s := by
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_le_of_le_one_right hs.le (mem_closedBall_zero_iff.mp v.2)
  have hp : ‖x.1 + s • v.1‖ < a :=
    ((norm_add_le x.1 (s • v.1)).trans (add_le_add (le_refl ‖(x : Euc2)‖) hv)).trans_lt hroom
  let p : StandardHandle :=
    (⟨x.1 + s • v.1,mem_closedBall_zero_iff.mpr (hp.le.trans ha)⟩,u)
  refine ⟨p,rfl,rfl,hp,?_⟩
  intro j
  have htri := norm_sub_le (x.1 + s • v.1 - c j) (s • v.1)
  rw [sub_right_comm, add_sub_cancel_right] at htri
  change d j < ‖x.1 + s • v.1 - c j‖
  linarith only [htri, hv, hsep j]

/-- Any retained parameter strictly below the protected half-band has
its entire framing point outside every full outer collar. The own inner
collar exclusion uses injectivity on the retained base, not on the hole. -/
theorem close3b_central_retained_avoids_collars (k l : Q.S.κ)
    (p : StandardHandle)
    (hp : ‖(p.1 : Euc2)‖ < 1/2)
    (hret : ∀ j, (δ k).1 j ≤ ‖(p.1 : Euc2) - (C k).u j‖) :
    (B.base k).F (ρ k) (handleToEuc4 p) ∉ range (Q.S.outerCollar l).collarMap := by
  classical
  by_cases hkl : k = l
  · subst l
    rintro ⟨q, hq⟩
    by_cases hq₀ : ‖(q.1.1 : Euc2)‖ ≤ 1/2
    · let p' := preparedInnerHandle q hq₀
      have hnorm : (1/2 : ℝ) ≤ ‖(p'.1 : Euc2)‖ := by
        change (1/2 : ℝ) ≤ ‖(2 : ℝ) • (q.1.1 : Euc2)‖
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have h := q.2
        change (1/4 : ℝ) ≤ ‖(q.1.1 : Euc2)‖ at h
        linarith only [h]
      have hret' : ∀ j, (δ k).1 j ≤ ‖(p'.1 : Euc2) - (C k).u j‖ := by
        intro j
        have ht' := norm_add_le ((p'.1 : Euc2) - (C k).u j) ((C k).u j)
        rw [sub_add_cancel] at ht'
        linarith only [hnorm, ht', (C k).size_half (δ k) j]
      have hm := (B.base k).closed_inward_match (ρ k) (B.a_room k).2 q hq₀
      change (Q.S.outerCollar k).collarMap q =
        (B.base k).F (ρ k) (handleToEuc4 p') at hm
      have heq := (B.base k).chartOK (ρ k) |>.2.2.2.2.1
        (show handleToEuc4 p' ∈ _ from ⟨p',hret',rfl⟩)
        (show handleToEuc4 p ∈ _ from ⟨p,hret,rfl⟩) (hm.symm.trans hq)
      have heq' := isEmbedding_handleToEuc4.injective heq
      exact (not_le_of_gt hp) (heq' ▸ hnorm)
    · have hq₁ : q ∈ outerCollarClosedHalf := (le_of_not_ge hq₀)
      exact ((B.base k).collarOK (ρ k).1 (ρ k).2.1 (ρ k).2.2).1 p
        (hp.trans (by norm_num)) ⟨q,hq₁,hq⟩
  · exact ((B.base k).collarOK (ρ k).1 (ρ k).2.1 (ρ k).2.2).2 l hkl p

#print axioms close3b_base_core_eq
#print axioms close3b_exists_private_radius
#print axioms close3b_product_parameter
#print axioms close3b_central_retained_avoids_collars

end Poincare4DModern.Core
