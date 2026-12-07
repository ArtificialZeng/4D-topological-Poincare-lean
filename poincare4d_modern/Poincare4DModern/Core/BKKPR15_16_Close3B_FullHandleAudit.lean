import Poincare4DModern.Core.BKKPR15_16_Close3B_PrivatePatch

/-!
# Why the full-handle local-fill argument is not a proof of crossPrepared

The separation theorem applies to retained bases. Extending it to full
Whitney handles would erase the very intersections that the punctures
were introduced to remove. This file proves the exact incompatibility.
It is not a refutation of the torus target, whose tori may leave the
deleted handle neighborhoods.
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

/-- No positive normal thinning removes an original self coincidence
on the entire handle, including the deleted disks. -/
theorem close3b_full_handle_not_inj (k : Q.S.κ) {x y : ClosedD2}
    (hne : x ≠ y) (heq : (Q.S.whitney k).core x = (Q.S.whitney k).core y) :
    ¬ InjOn ((B.base k).F (ρ k)) (range handleToEuc4) := by
  intro h
  let p : StandardHandle := (x,⟨0,mem_closedBall_self zero_le_one⟩)
  let q : StandardHandle := (y,⟨0,mem_closedBall_self zero_le_one⟩)
  have he : (B.base k).F (ρ k) (handleToEuc4 p) =
      (B.base k).F (ρ k) (handleToEuc4 q) :=
    (close3b_base_core_eq B ρ k x).trans (heq.trans (close3b_base_core_eq B ρ k y).symm)
  exact hne (congrArg Prod.fst (isEmbedding_handleToEuc4.injective
    (h ⟨p,rfl⟩ ⟨q,rfl⟩ he)))

/-- Distinct meeting cores still meet in the full positive-width handle
images, even when the retained bases have been separated. -/
theorem close3b_full_handle_images_meet (k l : Q.S.κ) (x y : ClosedD2)
    (heq : (Q.S.whitney k).core x = (Q.S.whitney l).core y) :
    (((B.base k).F (ρ k) '' range handleToEuc4) ∩
      ((B.base l).F (ρ l) '' range handleToEuc4)).Nonempty := by
  refine ⟨(Q.S.whitney k).core x,?_,?_⟩
  · exact ⟨_,⟨(x,⟨0,mem_closedBall_self zero_le_one⟩),rfl⟩,close3b_base_core_eq B ρ k x⟩
  · exact ⟨_,⟨(y,⟨0,mem_closedBall_self zero_le_one⟩),rfl⟩,
      (close3b_base_core_eq B ρ l y).trans heq.symm⟩

/-- Exact necessary condition for filling all punctures using a family
of injective, pairwise separated full Whitney handle charts: there are
no Whitney bad points at all. The actual crossPrepared assumptions
permit them and only prove injectivity and separation after deletion. -/
theorem close3b_no_bad_of_separated_full_handles
    (hInj : ∀ k, InjOn ((B.base k).F (ρ k)) (range handleToEuc4))
    (hPW : Pairwise (fun k l => Disjoint ((B.base k).F (ρ k) '' range handleToEuc4)
      ((B.base l).F (ρ l) '' range handleToEuc4))) :
    ∀ k, Q.whitneyBad k = ∅ := by
  intro k
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨l,y,hne,heq⟩
  by_cases hkl : k = l
  · subst l
    exact close3b_full_handle_not_inj B ρ k (fun hxy => hne (Prod.ext rfl hxy)) heq (hInj k)
  · obtain ⟨z,hz,hw⟩ := close3b_full_handle_images_meet B ρ k l x y heq
    exact Set.disjoint_left.mp (hPW hkl) hz hw

#print axioms close3b_full_handle_not_inj
#print axioms close3b_full_handle_images_meet
#print axioms close3b_no_bad_of_separated_full_handles
end Poincare4DModern.Core
