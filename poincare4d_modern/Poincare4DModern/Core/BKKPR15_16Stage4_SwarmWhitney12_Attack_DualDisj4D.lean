import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_Attack_DualDisj_Bundle4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_Attack_DualDisj_Model2C_4D

/-!
# AGY #58 — Compiled Refutation of `SwarmW12WhitneyDualDisjointHyp` (`¬ SwarmW12WhitneyDualDisjointHyp`)

Assembles the `Fin 3` smooth framed Casson linking configuration `(atkDETInput, atkCassonData)` on
`M = Euc4` with `r = shellControlAt 250`, `K = ∅`:
- Discs `F 0 = witnessDisc0`, `F 1 = witnessDisc1` intersect transversely at two opposite-sign
  double points `{xPosEuc4, xNegEuc4}` (`+1, -1`), with round dual spheres `G 0, G 1`.
- Linking dual 2-sphere `G 2 = {x₁ = 1/4, x₀² + (x₂ + 100)² + x₃² = (999/10)²}` links EVERY
  Whitney circle on `F 0 ∪ F 1` with linking number `±1`, and is pierced transversely at a single
  point `(0, 1/4, -1999/10, 0)` by the flat dual disc `F 2`.

Combining this `TwoScaleGenuineSmoothCInfDETInput` + `Stage3CassonGeometricData` witness with the
collar-to-Whitney-circle discrete winding obstruction from
`BKKPR15_16Stage4_SwarmWhitney12_Attack_DualDisj_Winding4D` yields the literal refutation:

```lean
theorem swarmW12_not_whitneyDualDisjointHyp :
    ¬ Poincare4DModern.Core.SwarmW12WhitneyDualDisjointHyp
```

All exported theorems use strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section FullRefutation

set_option maxHeartbeats 800000 in
/-- Concrete `Fin 3` smooth `C^∞` multi-scale DET input on `Euc4` realizing the linked Whitney pair
`(witnessDisc0, witnessDisc1)` together with the linking dual 2-sphere `atkDual2`. -/
def atkDETInput (δ : ControlRadius) :
    TwoScaleGenuineSmoothCInfDETInput (shellControlAt atkR) δ (∅ : Set Euc4) (Fin 3) where
  K_closed := ∅
  isClosed_K_closed := isClosed_empty
  K_closed_subset := Subset.rfl
  orient := atkOrientEuc4
  proper_r := proper_shellControlAt atkR
  continuous_r := continuous_shellControlAt atkR
  boundary := atkBoundary
  isClosed_K_union_bdy := by
    rw [empty_union]
    have hcptAtt : CompactSpace attachingRegion := by
      have hsub : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
        isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
      exact isCompact_iff_compactSpace.mp hsub.isCompact
    exact isClosed_iUnion_of_finite fun l => (isCompact_range (atkBoundary l).isEmbedding.continuous).isClosed
  pairwise_disjoint_boundary := atkBoundary_pairwise_disjoint
  one_connected_all := fun ρ _ =>
    isDeltaEtaOneConnected_mono (isDeltaOneConnected_shellControlAt atkR atkR_pos
      (chainControlRadius ρ 2 (by omega))) (fun _ => le_rfl) (fun t => chainControlRadius_le_self ρ (by omega) t)
  one_connected_compl_all := fun ρ _ => atk_one_connected_compl_all ρ
  discCInf := atkDisc
  disc_small := fun i => hasControlDiameter_shellControlAt_of_subset_closedBall δ (atkDisc_subset_ball250 i)
  disc_bijective_fderiv := atkDisc_bijective_fderiv
  disc_dp_open := fun i x y hne hEq => False.elim (hne (atkDisc_core_injective i hEq))
  disc_finite_dp := fun i => Set.finite_empty.subset (by
    rintro ⟨x, y⟩ ⟨hne, hEq⟩; exact False.elim (hne (atkDisc_core_injective i hEq)))
  disc_disjoint_bdy_ne := atkDisc_disjoint_bdy_ne
  disc_int_disjoint_bdy := atkDisc_int_disjoint_bdy
  dualCInf := atkDual
  dual_small := fun i => hasControlDiameter_shellControlAt_of_subset_closedBall δ (atkDual_subset_ball250 i)
  dual_disjoint_bdy := atkDual_disjoint_bdy
  dual_bijective_fderiv := atkDual_bijective_fderiv
  locally_finite := locallyFinite_of_finite _
  diag_dual := fun i =>
    { points := {p : ClosedD2 × SphereS2 | (atkDisc i).core p.1 = (atkDual i).core p.2}
      finite := ({(atkHitD2 i, atkHitS2 i)} : Set (ClosedD2 × SphereS2)).toFinite.subset (by
        rintro ⟨u, y⟩ huy; rcases (atk_diag_unique i u y).mp huy with ⟨rfl, rfl⟩; rfl)
      eq_coincidence := rfl
      sign := fun _ => true
      distinguished := ⟨(atkHitD2 i, atkHitS2 i), (atk_diag_unique i _ _).mpr ⟨rfl, rfl⟩⟩
      distinguished_pos := rfl
      restInvolution := fun p => False.elim (by
        apply p.2; apply Subtype.ext; rcases p with ⟨⟨⟨u, y⟩, huy⟩, _⟩
        rcases (atk_diag_unique i u y).mp huy with ⟨rfl, rfl⟩; rfl)
      rest_involutive := fun p => False.elim (by
        apply p.2; apply Subtype.ext; rcases p with ⟨⟨⟨u, y⟩, huy⟩, _⟩
        rcases (atk_diag_unique i u y).mp huy with ⟨rfl, rfl⟩; rfl)
      rest_no_fixed := fun p => False.elim (by
        apply p.2; apply Subtype.ext; rcases p with ⟨⟨⟨u, y⟩, huy⟩, _⟩
        rcases (atk_diag_unique i u y).mp huy with ⟨rfl, rfl⟩; rfl)
      rest_opposite_sign := fun p => False.elim (by
        apply p.2; apply Subtype.ext; rcases p with ⟨⟨⟨u, y⟩, huy⟩, _⟩
        rcases (atk_diag_unique i u y).mp huy with ⟨rfl, rfl⟩; rfl)
      rest_whitney := fun p => False.elim (by
        apply p.2; apply Subtype.ext; rcases p with ⟨⟨⟨u, y⟩, huy⟩, _⟩
        rcases (atk_diag_unique i u y).mp huy with ⟨rfl, rfl⟩; rfl) }
  off_diag_trivial := fun i j hij => signedDeltaAlgebraicallyTrivial_of_disjoint (atk_off_diag_core_disjoint i j hij)
  dual_off_diag_trivial := fun i j hij =>
    signedDeltaAlgebraicallyTrivial_of_disjoint (atk_dual_off_diag_core_disjoint i j hij)
  dual_self_trivial := fun i =>
    { finite_self := Set.finite_empty.subset (by
        rintro ⟨x, y⟩ ⟨hne, hEq⟩; exact False.elim (hne (atkDual_core_injective i hEq)))
      sign := fun p => False.elim (p.2.1 (atkDual_core_injective i p.2.2))
      inv := fun p => False.elim (p.2.1 (atkDual_core_injective i p.2.2))
      involutive := fun p => False.elim (p.2.1 (atkDual_core_injective i p.2.2))
      no_fixed := fun p => False.elim (p.2.1 (atkDual_core_injective i p.2.2))
      opposite_sign := fun p => False.elim (p.2.1 (atkDual_core_injective i p.2.2))
      controlled_whitney := fun p => False.elim (p.2.1 (atkDual_core_injective i p.2.2)) }
  diag_sign_eq := fun i p => by
    rcases p with ⟨⟨u, y⟩, huy⟩
    rcases (atk_diag_unique i u y).mp huy with ⟨rfl, rfl⟩
    change signToInt true = manifoldTransverseSign4D atkOrientEuc4
      (discCoreMap4D (atkDisc i)) (sphereLocalCoreMap4D (atkDual i) (atkHitS2 i))
      (atkHitD2 i).1 (sphereLocalCoord4D (atkHitS2 i))
    rw [atk_diag_sign_eq_one i]; rfl
  off_diag_sign_eq := fun _ _ _ p => False.elim p.2
  dual_off_diag_sign_eq := fun _ _ _ p => False.elim p.2
  dual_self_sign_eq := fun i p => False.elim (p.2.1 (atkDual_core_injective i p.2.2))
  diag_charts := fun i p =>
    let hp1 : p.1.1 = atkHitD2 i := ((atk_diag_unique i p.1.1 p.1.2).mp p.2).1
    let T := Classical.choice (atk_exists_diagChart δ i)
    { chart := T.chart
      center_eq := by rw [T.center_eq, hp1]
      scale_four := T.scale_four
      imgBall_small := T.imgBall_small
      planeA_subset := T.planeA_subset
      planeB_subset := T.planeB_subset }
  off_diag_charts := fun _ _ _ p => False.elim p.2
  dual_off_diag_charts := fun _ _ _ p => False.elim p.2
  dual_self_charts := fun i p => False.elim (p.2.1 (atkDual_core_injective i p.2.2))

private lemma atk_no_triple (a b c : SheetDom (Fin 3)) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hEq_ab : sheetCore atkDisc atkDual a = sheetCore atkDisc atkDual b) :
    sheetCore atkDisc atkDual a ≠ sheetCore atkDisc atkDual c := by
  intro hEq_ac
  have hdp_ne_hit : ∀ x : ClosedD2, x = xPosEuc4 ∨ x = xNegEuc4 → x ≠ witnessHitD2 := fun x hx hEq => by
    rcases hx with rfl | rfl
    · have := congrArg (fun u : ClosedD2 => (u : Euc 2) 0) hEq; simp [xPosEuc4, witnessHitD2] at this
    · have := congrArg (fun u : ClosedD2 => (u : Euc 2) 0) hEq; simp [xNegEuc4, witnessHitD2] at this
  -- Any two distinct sheets with the same point cannot both be duals; and if one is a dual `G i`,
  -- the other must be `F i` at `(atkHitD2 i, atkHitS2 i)`.
  have hno_dual_dual : ∀ (i j : Fin 3) (y z : SphereS2), (i, y) ≠ (j, z) →
      (atkDual i).core y ≠ (atkDual j).core z := fun i j y z hne hEq => by
    by_cases hij : i = j
    · subst hij; exact hne (congrArg (Prod.mk i) (atkDual_core_injective i hEq))
    · exact Set.disjoint_left.mp (atk_dual_off_diag_core_disjoint i j hij) ⟨y, rfl⟩ ⟨z, hEq.symm⟩
  have hFG_eq : ∀ (i j : Fin 3) (u : ClosedD2) (y : SphereS2),
      (atkDisc i).core u = (atkDual j).core y → i = j ∧ u = atkHitD2 i ∧ y = atkHitS2 i := fun i j u y hEq => by
    by_cases hij : i = j
    · subst hij; exact ⟨rfl, (atk_diag_unique i u y).mp hEq⟩
    · exact False.elim (Set.disjoint_left.mp (atk_off_diag_core_disjoint i j hij) ⟨u, rfl⟩ ⟨y, hEq.symm⟩)
  have hFF_eq : ∀ (i j : Fin 3) (u v : ClosedD2), (i, u) ≠ (j, v) →
      (atkDisc i).core u = (atkDisc j).core v →
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) ∧ ((u = xPosEuc4 ∧ v = xPosEuc4) ∨ (u = xNegEuc4 ∧ v = xNegEuc4)) := by
    intro i j u v hne hEq
    by_cases hij : i = j
    · subst hij; exact False.elim (hne (congrArg (Prod.mk i) (atkDisc_core_injective i hEq)))
    · fin_cases i <;> fin_cases j <;> dsimp only at hij hEq ⊢
      · exact False.elim (hij rfl)
      · exact ⟨Or.inl ⟨rfl, rfl⟩, (witnessDisc0_inter_witnessDisc1_exact u v).mp hEq⟩
      · exact False.elim (Set.disjoint_left.mp atkDisc2_core_disjoint_disc0 ⟨v, rfl⟩ ⟨u, hEq⟩)
      · exact ⟨Or.inr ⟨rfl, rfl⟩, by
          rcases (witnessDisc0_inter_witnessDisc1_exact v u).mp hEq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩⟩
      · exact False.elim (hij rfl)
      · exact False.elim (Set.disjoint_left.mp atkDisc2_core_disjoint_disc1 ⟨v, rfl⟩ ⟨u, hEq⟩)
      · exact False.elim (Set.disjoint_left.mp atkDisc2_core_disjoint_disc0 ⟨u, rfl⟩ ⟨v, hEq.symm⟩)
      · exact False.elim (Set.disjoint_left.mp atkDisc2_core_disjoint_disc1 ⟨u, rfl⟩ ⟨v, hEq.symm⟩)
      · exact False.elim (hij rfl)
  -- Helper: cannot have two distinct discs `F i u = F j v` AND a dual `G k y` at the same point!
  have hno_FFG : ∀ (i j k : Fin 3) (u v : ClosedD2) (y : SphereS2), (i, u) ≠ (j, v) →
      (atkDisc i).core u = (atkDisc j).core v → (atkDisc i).core u = (atkDual k).core y → False := by
    intro i j k u v y hne hFF hFG
    obtain ⟨hij01, hdp⟩ := hFF_eq i j u v hne hFF
    obtain ⟨_, hu_hit, _⟩ := hFG_eq i k u y hFG
    have hu_w : u = witnessHitD2 := by
      rcases hij01 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hu_hit
    rcases hdp with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hdp_ne_hit xPosEuc4 (Or.inl rfl) hu_w
    · exact hdp_ne_hit xNegEuc4 (Or.inr rfl) hu_w
  -- Helper: cannot have three pairwise distinct discs hitting the same point!
  have hno_FFF : ∀ (i j k : Fin 3) (u v w : ClosedD2),
      (i, u) ≠ (j, v) → (i, u) ≠ (k, w) → (j, v) ≠ (k, w) →
      (atkDisc i).core u = (atkDisc j).core v → (atkDisc i).core u = (atkDisc k).core w → False := by
    intro i j k u v w hij hik hjk h1 h2
    obtain ⟨h01, _⟩ := hFF_eq i j u v hij h1
    obtain ⟨h01', _⟩ := hFF_eq i k u w hik h2
    obtain ⟨h01'', _⟩ := hFF_eq j k v w hjk (h1.symm.trans h2)
    rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h01' with ⟨_, rfl⟩ | ⟨h1, _⟩
      · rcases h01'' with ⟨h2, _⟩ | ⟨_, h2⟩ <;> exact absurd h2 (by decide)
      · exact absurd h1 (by decide)
    · rcases h01' with ⟨h1, _⟩ | ⟨_, rfl⟩
      · exact absurd h1 (by decide)
      · rcases h01'' with ⟨_, h2⟩ | ⟨h2, _⟩ <;> exact absurd h2 (by decide)
  rcases a with ⟨ia, xa⟩ | ⟨ia, ya⟩ <;> rcases b with ⟨ib, xb⟩ | ⟨ib, yb⟩ <;>
    rcases c with ⟨ic, xc⟩ | ⟨ic, yc⟩ <;> simp only [sheetCore] at hEq_ab hEq_ac
  · exact hno_FFF ia ib ic xa xb xc (fun h => hab (congrArg Sum.inl h))
      (fun h => hac (congrArg Sum.inl h)) (fun h => hbc (congrArg Sum.inl h)) hEq_ab hEq_ac
  · exact hno_FFG ia ib ic xa xb yc (fun h => hab (congrArg Sum.inl h)) hEq_ab hEq_ac
  · exact hno_FFG ia ic ib xa xc yb (fun h => hac (congrArg Sum.inl h)) hEq_ac hEq_ab
  · exact hno_dual_dual ib ic yb yc (fun h => hbc (congrArg Sum.inr h)) (hEq_ab.symm.trans hEq_ac)
  · exact hno_FFG ib ic ia xb xc ya (fun h => hbc (congrArg Sum.inl h)) (hEq_ab.symm.trans hEq_ac) hEq_ab.symm
  · exact hno_dual_dual ia ic ya yc (fun h => hac (congrArg Sum.inr h)) hEq_ac
  · exact hno_dual_dual ia ib ya yb (fun h => hab (congrArg Sum.inr h)) hEq_ab
  · exact hno_dual_dual ia ib ya yb (fun h => hab (congrArg Sum.inr h)) hEq_ab

set_option maxHeartbeats 800000 in
/-- Concrete `Fin 3` Stage 3 Casson geometric datum on `Euc4` atop `atkDETInput`. -/
def atkCassonData (δ_geom δ_casson : ControlRadius) :
    Stage3CassonGeometricData (atkDETInput δ_geom) δ_casson where
  F := atkDisc
  G := atkDual
  F_small := fun i => hasControlDiameter_shellControlAt_of_subset_closedBall δ_casson (atkDisc_subset_ball250 i)
  G_small := fun i => hasControlDiameter_shellControlAt_of_subset_closedBall δ_casson (atkDual_subset_ball250 i)
  FG_lf := locallyFinite_of_finite _
  F_int_disj_bdy := atkDisc_int_disjoint_bdy
  F_disj_bdy_ne := atkDisc_disjoint_bdy_ne
  G_disj_bdy := atkDual_disjoint_bdy
  F_bij := atkDisc_bijective_fderiv
  G_bij := atkDual_bijective_fderiv
  F_dp_open := fun i x y hne hEq => False.elim (hne (atkDisc_core_injective i hEq))
  diag := fun i => ⟨atkHitD2 i, atkHitS2 i, (atk_diag_unique i _ _).mpr ⟨rfl, rfl⟩⟩
  diag_unique := fun i x₁ x₂ u₁ u₂ h1 h2 => by
    rcases (atk_diag_unique i x₁ u₁).mp h1 with ⟨rfl, rfl⟩
    rcases (atk_diag_unique i x₂ u₂).mp h2 with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  off_diag := atk_off_diag_core_disjoint
  FG_transv := fun i j x u hEq => by
    by_cases hij : i = j
    · subst hij
      rcases (atk_diag_unique i x u).mp hEq with ⟨rfl, rfl⟩
      change manifoldTransverseSign4D atkOrientEuc4 (discCoreMap4D (atkDisc i))
        (sphereLocalCoreMap4D (atkDual i) (atkHitS2 i)) (atkHitD2 i).1 (sphereLocalCoord4D (atkHitS2 i)) ≠ 0
      rw [atk_diag_sign_eq_one i]; norm_num
    · exact False.elim (Set.disjoint_left.mp (atk_off_diag_core_disjoint i j hij) ⟨x, rfl⟩ ⟨u, hEq.symm⟩)
  FF_ne_balanced := fun i j hij => by
    have hpair : ∀ (sgn : ClosedD2 × ClosedD2 → ℤ),
        sgn (xPosEuc4, xPosEuc4) = 1 → sgn (xNegEuc4, xNegEuc4) = -1 →
        IsAlgebraicallyBalanced
          ({(xPosEuc4, xPosEuc4), (xNegEuc4, xNegEuc4)} : Set (ClosedD2 × ClosedD2)) sgn := by
      intro sgn hpos hneg
      refine ⟨Set.toFinite _, ?_, ⟨?_⟩⟩
      · rintro p (rfl | rfl); exact Or.inl hpos; exact Or.inr hneg
      · exact
          { toFun := fun _ => ⟨(xNegEuc4, xNegEuc4), Or.inr rfl, hneg⟩
            invFun := fun _ => ⟨(xPosEuc4, xPosEuc4), Or.inl rfl, hpos⟩
            left_inv := fun ⟨p, hp, hs⟩ => by
              apply Subtype.ext; rcases hp with rfl | rfl; rfl; rw [hneg] at hs; norm_num at hs
            right_inv := fun ⟨p, hp, hs⟩ => by
              apply Subtype.ext; rcases hp with rfl | rfl; rw [hpos] at hs; norm_num at hs; rfl }
    have hemp_of_disj : ∀ (f g : C(ClosedD2, Euc4)), Disjoint (Set.range f) (Set.range g) →
        {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} = ∅ := fun f g hd => by
      ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h; exact Set.disjoint_left.mp hd ⟨x, rfl⟩ ⟨y, h.symm⟩
    have hbal_empty : ∀ {S : Set (ClosedD2 × ClosedD2)} {sgn : ClosedD2 × ClosedD2 → ℤ},
        S = ∅ → IsAlgebraicallyBalanced S sgn := fun h => h ▸ IsAlgebraicallyBalanced.empty _
    fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢
    · exact False.elim (hij rfl)
    · have hset : {p : ClosedD2 × ClosedD2 | (atkDisc 0).core p.1 = (atkDisc 1).core p.2} =
          {(xPosEuc4, xPosEuc4), (xNegEuc4, xNegEuc4)} := by
        ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
        exact witnessDisc0_inter_witnessDisc1_exact x y
      change IsAlgebraicallyBalanced {p : ClosedD2 × ClosedD2 | (atkDisc 0).core p.1 = (atkDisc 1).core p.2} _
      rw [hset]; exact hpair _ atk_disc0_disc1_signs.1 atk_disc0_disc1_signs.2.1
    · exact hbal_empty (hemp_of_disj _ _ atkDisc2_core_disjoint_disc0.symm)
    · have hset : {p : ClosedD2 × ClosedD2 | (atkDisc 1).core p.1 = (atkDisc 0).core p.2} =
          {(xPosEuc4, xPosEuc4), (xNegEuc4, xNegEuc4)} := by
        ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
        constructor
        · intro h; rcases (witnessDisc0_inter_witnessDisc1_exact y x).mp h.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ((witnessDisc0_inter_witnessDisc1_exact xPosEuc4 xPosEuc4).mpr (Or.inl ⟨rfl, rfl⟩)).symm
          · exact ((witnessDisc0_inter_witnessDisc1_exact xNegEuc4 xNegEuc4).mpr (Or.inr ⟨rfl, rfl⟩)).symm
      change IsAlgebraicallyBalanced {p : ClosedD2 × ClosedD2 | (atkDisc 1).core p.1 = (atkDisc 0).core p.2} _
      rw [hset]; exact hpair _ atk_disc0_disc1_signs.2.2.1 atk_disc0_disc1_signs.2.2.2
    · exact False.elim (hij rfl)
    · exact hbal_empty (hemp_of_disj _ _ atkDisc2_core_disjoint_disc1.symm)
    · exact hbal_empty (hemp_of_disj _ _ atkDisc2_core_disjoint_disc0)
    · exact hbal_empty (hemp_of_disj _ _ atkDisc2_core_disjoint_disc1)
    · exact False.elim (hij rfl)
  FF_self_balanced := fun i => by
    have hemp : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (atkDisc i).core p.1 = (atkDisc i).core p.2} = ∅ := by
      ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hne hEq; exact hne (atkDisc_core_injective i hEq)
    exact hemp ▸ IsAlgebraicallyBalanced.empty _
  GG_ne_balanced := fun i j hij => by
    have hemp : {p : SphereS2 × SphereS2 | (atkDual i).core p.1 = (atkDual j).core p.2} = ∅ := by
      ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hEq; exact Set.disjoint_left.mp (atk_dual_off_diag_core_disjoint i j hij) ⟨x, rfl⟩ ⟨y, hEq.symm⟩
    rw [hemp]; exact IsAlgebraicallyBalanced.empty _
  GG_self_balanced := fun i => by
    have hemp : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (atkDual i).core p.1 = (atkDual i).core p.2} = ∅ := by
      ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hne hEq; exact hne (atkDual_core_injective i hEq)
    rw [hemp]; exact IsAlgebraicallyBalanced.empty _
  no_triple := atk_no_triple

/-- **HEADLINE REFUTATION (`swarmW12_not_whitneyDualDisjointHyp`)**:
`Poincare4DModern.Core.SwarmW12WhitneyDualDisjointHyp` is **FALSE** as typed.

*Proof*: Instantiate at `η_fill = 1`, `M = Euc4`, `r = shellControlAt 250`, `K = ∅`, `ι = Fin 3`,
`P = atkDETInput (p1aPieceInputRadius η_fill)`, and
`A = atkCassonData (p1aPieceInputRadius η_fill) (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))`.
Any `B : SwarmW12PreparedStage3Bundle η_fill P A` produces a Whitney disc `B.S3.S.whitney l` whose
boundary is homotopic inside `interior (B.setup.C.F.N k) ⊆ Euc4 \ range (A.G 2).core` to a Whitney
circle on `witnessDisc0.core ∪ witnessDisc1.core` linking `A.G 2` nontrivially (`±2π` winding under
`swarmW12LinkMap`), forcing `range (B.S3.S.whitney l).core ∩ range (A.G 2).core ≠ ∅`. -/
theorem swarmW12_not_whitneyDualDisjointHyp :
    ¬ Poincare4DModern.Core.SwarmW12WhitneyDualDisjointHyp := by
  intro hHyp
  let η : ControlRadius := constControlRadius 1 one_pos
  let P := atkDETInput (p1aPieceInputRadius η)
  let A := atkCassonData (p1aPieceInputRadius η) (p1aPreparedCassonRadius (stage4PieceRadius_A3 η))
  obtain ⟨B, hWG⟩ := hHyp η P A
  exact swarmW12_no_dualDisjoint_bundle_of_linking_model
    rfl rfl (atkDisc_core_injective 2) atkDisc2_core_disjoint_disc0 atkDisc2_core_disjoint_disc1
    atkDual2_range_core_eq B hWG

end FullRefutation

end Poincare4DModern.Core
