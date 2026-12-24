import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PiecePrepared4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

namespace P1APreparedStage3Output_piece

/-- All distinct preimages on a selected Whitney disc which meet another
point of the locally finite Whitney family (including its own other sheets). -/
def whitneyBad (Q : P1APreparedStage3Output_piece η_fill P) (k : Q.S.κ) : Set ClosedD2 :=
  {x | ∃ l : Q.S.κ, ∃ y : ClosedD2, (k,x) ≠ (l,y) ∧
    (Q.S.whitney k).core x = (Q.S.whitney l).core y}

/-- Cross-family transversality, together with the already-proved self-point
finiteness and local finiteness, makes the Whitney surgery sites finite on
each component. This requires genuine cross-transversality; it is not a
consequence of the frozen self-intersection field. -/
theorem finite_whitneyBad (Q : P1APreparedStage3Output_piece η_fill P)
    (hCross : ∀ k l : Q.S.κ, k ≠ l → ∀ x y : ClosedD2,
      IsManifoldTransverseAt 4 (discCoreMap4D (Q.S.whitney k))
        (discCoreMap4D (Q.S.whitney l)) x.1 y.1)
    (k : Q.S.κ) : (Q.whitneyBad k).Finite := by
  have hsm (i : Q.S.κ) : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
      (discCoreMap4D (Q.S.whitney i)) :=
    (Q.S.whitney i).contMDiff_extMap.comp
      (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  let A (i : Q.S.κ) := Set.range (Q.S.whitney i).framing
  let J : Set Q.S.κ := {l | (A l ∩ A k).Nonempty}
  have hJ : J.Finite := Q.S.whitney_lf.finite_nonempty_inter_compact
    (isCompact_range (Q.S.whitney k).framing.continuous)
  let D (l : Q.S.κ) : Set (ClosedD2 × ClosedD2) :=
    {p | (k,p.1) ≠ (l,p.2) ∧ (Q.S.whitney k).core p.1 = (Q.S.whitney l).core p.2}
  have hD (l : Q.S.κ) : (D l).Finite := by
    by_cases h : k = l
    · subst l
      simpa [D] using Q.S.whitney_finite_dp k
    · have hfin : {p : Euc 2 × Euc 2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧
          discCoreMap4D (Q.S.whitney k) p.1 =
          discCoreMap4D (Q.S.whitney l) p.2}.Finite :=
        finite_manifold_transverse_intersections (by norm_num)
          (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _)
          (hsm k).contMDiffOn
          (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _)
          (hsm l).contMDiffOn
          (fun x hx y hy => hCross k l h ⟨x,hx⟩ ⟨y,hy⟩)
      let f : ClosedD2 × ClosedD2 → Euc 2 × Euc 2 :=
        fun p => (p.1.1,p.2.1)
      have hf : Function.Injective f := by
        intro p q hpq
        exact Prod.ext (Subtype.ext (congrArg Prod.fst hpq))
          (Subtype.ext (congrArg Prod.snd hpq))
      refine (hfin.preimage hf.injOn).subset ?_
      intro p hp
      change (p.1.1 : Euc 2) ∈ ClosedD2 ∧ (p.2.1 : Euc 2) ∈ ClosedD2 ∧
        discCoreMap4D (Q.S.whitney k) p.1.1 =
          discCoreMap4D (Q.S.whitney l) p.2.1
      exact ⟨p.1.2,p.2.2,
        (discCoreMap4D_eq_core (Q.S.whitney k) p.1).trans
          (hp.2.trans (discCoreMap4D_eq_core (Q.S.whitney l) p.2).symm)⟩
  refine (hJ.biUnion (fun l _ => (hD l).image Prod.fst)).subset ?_
  rintro x ⟨l,y,hne,heq⟩
  have hl : l ∈ J := by
    refine ⟨(Q.S.whitney k).core x,
      (Q.S.whitney l).range_core_subset ⟨y,heq.symm⟩,
      (Q.S.whitney k).range_core_subset ⟨x,rfl⟩⟩
  exact mem_biUnion hl ⟨(x,y),⟨hne,heq⟩,rfl⟩

/-- Puncture radii can be chosen at a finite set of distinct parameter
points, with a strict gap between every pair of closed puncture discs and
with prescribed positive upper bounds on their radii. -/
private theorem finite_center_radii {X : Type*} [MetricSpace X] {A : Set X}
    (hA : A.Finite) (r₀ : A → ℝ) (hr₀ : ∀ a : A, 0 < r₀ a) :
    ∃ ρ : A → ℝ, (∀ a, 0 < ρ a) ∧ (∀ a, ρ a ≤ r₀ a) ∧
      Pairwise (fun a b : A => ρ a + ρ b < dist a.1 b.1) := by
  classical
  have : Fintype A := hA.fintype
  let ρ : A → ℝ := fun a =>
    let others : Finset A := Finset.univ.filter fun b => b ≠ a
    if h : others.Nonempty then
      min (r₀ a) ((others.inf' h fun b => dist a.1 b.1) / 3)
    else r₀ a
  have hρpos : ∀ a : A, 0 < ρ a := fun a => by
    dsimp only [ρ]
    split_ifs with h
    · refine lt_min (hr₀ a) (div_pos ((Finset.lt_inf'_iff h).mpr fun b hb => ?_) (by norm_num))
      exact dist_pos.mpr fun heq => (Finset.mem_filter.mp hb).2 (Subtype.ext heq.symm)
    · exact hr₀ a
  have hρle : ∀ a : A, ρ a ≤ r₀ a := fun a => by
    dsimp only [ρ]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  refine ⟨ρ,hρpos,hρle,?_⟩
  intro a b hab
  have ha_mem : b ∈ Finset.univ.filter fun c : A => c ≠ a :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ b,hab.symm⟩
  have hb_mem : a ∈ Finset.univ.filter fun c : A => c ≠ b :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ a,hab⟩
  have hra : ρ a ≤ dist a.1 b.1 / 3 := by
    dsimp only [ρ]
    rw [dite_eq_left ⟨b,ha_mem⟩]
    exact (min_le_right _ _).trans
      (div_le_div_of_nonneg_right (Finset.inf'_le _ ha_mem) (by norm_num))
  have hrb : ρ b ≤ dist b.1 a.1 / 3 := by
    dsimp only [ρ]
    rw [dite_eq_left ⟨a,hb_mem⟩]
    exact (min_le_right _ _).trans
      (div_le_div_of_nonneg_right (Finset.inf'_le _ hb_mem) (by norm_num))
  rw [dist_comm b.1 a.1] at hrb
  have hpos : 0 < dist a.1 b.1 := dist_pos.mpr fun h => hab (Subtype.ext h)
  linarith

/-- The puncture choices for the selected Whitney body, conditional only
on its cross-genericity and on having placed all surgery sites strictly in
the central half of its parameter disc. In addition to providing the
Stage1PuncturedTubing radius/containment/gap conditions, this removes every
Whitney coincidence from the retained core and preserves the entire
prescribed open inner collar in the original framing. The extra dummy
centre 0 permits genus at least one even if no surgery sites exist.
This is a puncture-selection theorem, not yet a realization of the
punctured-torus tubing or its thickening. -/
theorem exists_whitney_punctures (Q : P1APreparedStage3Output_piece η_fill P)
    (hCross : ∀ k l : Q.S.κ, k ≠ l → ∀ x y : ClosedD2,
      IsManifoldTransverseAt 4 (discCoreMap4D (Q.S.whitney k))
        (discCoreMap4D (Q.S.whitney l)) x.1 y.1)
    (k : Q.S.κ)
    (hAway : ∀ x ∈ Q.whitneyBad k, ‖(x : Euc 2)‖ < 1 / 2) :
    ∃ (g : ℕ) (u : Fin g → Euc 2) (δ : Fin g → ℝ),
      1 ≤ g ∧ (∀ j, 0 < δ j) ∧
      (∀ j, ‖u j‖ + δ j < 1 / 2) ∧
      Pairwise (fun i j => δ i + δ j < ‖u i - u j‖) ∧
      (∀ x ∈ Q.whitneyBad k, ∃ j, u j = (x : Euc 2)) ∧
      (∀ x : ClosedD2, (Q.S.whitney k).core x = Q.q k →
        ∀ j, δ j < ‖(x : Euc 2) - u j‖) ∧
      (∀ (x : ClosedD2) (l : Q.S.κ) (y : ClosedD2),
        (∀ j, δ j ≤ ‖(x : Euc 2) - u j‖) →
        (Q.S.whitney k).core x = (Q.S.whitney l).core y → (k,x) = (l,y)) ∧
      (Q.S.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        (Q.S.whitney k).framing '' (handleInterior ∩
          {p : StandardHandle | ∀ j, δ j < ‖(p.1 : Euc 2) - u j‖}) := by
  classical
  let A : Set (Euc 2) := Subtype.val '' Q.whitneyBad k ∪ {0}
  have hA : A.Finite :=
    ((Q.finite_whitneyBad hCross k).image Subtype.val).union (Set.finite_singleton _)
  have hAhalf (a : A) : ‖a.1‖ < (1 / 2 : ℝ) := by
    rcases a.2 with ⟨x,hx,hxa⟩ | hz
    · rw [← hxa]
      exact hAway x hx
    · rw [Set.mem_singleton_iff.mp hz]
      norm_num
  letI : Fintype A := hA.fintype
  letI : Nonempty A := ⟨⟨0, Or.inr (Set.mem_singleton 0)⟩⟩
  let g := Fintype.card A
  let e : Fin g ≃ A := (Fintype.equivFin A).symm
  obtain ⟨x₀,hx₀,hx₀pos,hx₀lt,hx₀unique⟩ := Q.private_hit_room k
  have hx₀Not : (x₀ : Euc 2) ∉ A := by
    intro h
    rcases h with ⟨x,hx,heq⟩ | hz
    · have ex : x = x₀ := Subtype.ext heq
      subst x
      obtain ⟨l,y,hne,heq⟩ := hx
      exact hne ((hx₀unique l y (heq.symm.trans hx₀)).symm)
    · have hz' : (x₀ : Euc 2) = 0 := Set.mem_singleton_iff.mp hz
      rw [hz',norm_zero] at hx₀pos
      exact (lt_irrefl _ hx₀pos)
  have hdist (a : A) : 0 < ‖(x₀:Euc 2) - a.1‖ := by
    apply norm_pos_iff.mpr
    intro hz
    exact hx₀Not ((sub_eq_zero.mp hz).symm ▸ a.2)
  let r₀ : A → ℝ := fun a => min ((1 / 2 - ‖a.1‖) / 2) (‖(x₀:Euc 2)-a.1‖ / 2)
  have hr₀ (a : A) : 0 < r₀ a := by
    exact lt_min (by linarith [hAhalf a]) (by linarith [hdist a])
  obtain ⟨ρ,hρpos,hρle,hρgap⟩ := finite_center_radii hA r₀ hr₀
  let u : Fin g → Euc 2 := fun j => (e j).1
  let δ : Fin g → ℝ := fun j => ρ (e j)
  have hg : 1 ≤ g := Fintype.card_pos
  have hhalf (j : Fin g) : ‖u j‖ + δ j < 1 / 2 := by
    have hle := hρle (e j)
    have hlt := hAhalf (e j)
    dsimp [u,δ]
    have hle' := hle.trans (min_le_left _ _)
    linarith
  have hgap : Pairwise (fun i j : Fin g => δ i + δ j < ‖u i - u j‖) := by
    intro i j hij
    have h := hρgap (e.injective.ne hij)
    simpa [dist_eq_norm,u,δ] using h
  have hhit : ∀ x ∈ Q.whitneyBad k, ∃ j, u j = (x : Euc 2) := by
    intro x hx
    let a : A := ⟨x.1, Or.inl ⟨x,hx,rfl⟩⟩
    exact ⟨e.symm a, by simp [u,a]⟩
  refine ⟨g,u,δ,hg,fun j => hρpos _,hhalf,hgap,hhit,?_,?_,?_⟩
  · intro x hx j
    have ex : x = x₀ := congrArg Prod.snd (hx₀unique k x hx)
    subst x
    have hle := (hρle (e j)).trans (min_le_right _ _)
    change ρ (e j) < ‖(x₀:Euc 2) - (e j).1‖
    linarith [hdist (e j)]
  · intro x l y hret heq
    by_contra hne
    obtain ⟨j,hj⟩ := hhit x ⟨l,y,hne,heq⟩
    have h := hret j
    rw [hj,sub_self,norm_zero] at h
    exact (not_le_of_gt (hρpos (e j))) h
  · rintro z ⟨p,hp,rfl⟩
    have hle : ‖(p.1.1 : Euc 2)‖ ≤ 1 / 2 := hp.2.1.le
    let q := preparedInnerHandle p hle
    have hnorm : ‖(q.1 : Euc 2)‖ = 2 * ‖(p.1.1 : Euc 2)‖ := by
      change ‖(2 : ℝ) • (p.1.1 : Euc 2)‖ = _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    refine ⟨q,⟨⟨?_,?_⟩,?_⟩,(Q.inner_match k p hle).symm⟩
    · rw [mem_ball_zero_iff,hnorm]
      linarith [hp.2.1]
    · exact mem_ball_zero_iff.mpr hp.2.2
    · intro j
      have htri : ‖(q.1 : Euc 2)‖ ≤ ‖(q.1 : Euc 2) - u j‖ + ‖u j‖ := by
        simpa using norm_add_le ((q.1 : Euc 2) - u j) (u j)
      rw [hnorm] at htri
      linarith [hp.1,hhalf j]

end P1APreparedStage3Output_piece

#print axioms P1APreparedStage3Output_piece.finite_whitneyBad
#print axioms P1APreparedStage3Output_piece.exists_whitney_punctures

end Poincare4DModern.Core
