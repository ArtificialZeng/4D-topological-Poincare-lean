import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CrossPairing4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ModelMoves4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- The preimages on one disc of all disc-disc double points, including self
intersections. The tagged inequality excludes the identical source point. -/
def Stage2BalancedDETData.discIntraPoints (S : Stage2BalancedDETData P δ)
    (i : ι) : Set ClosedD2 :=
  {x | ∃ j : ι, ∃ y : ClosedD2, (i,x) ≠ (j,y) ∧ (S.F₁ i).core x = (S.F₁ j).core y}

/-- The preimages on one sphere of all sphere-sphere double points. -/
def Stage2BalancedDETData.sphereIntraPoints (S : Stage2BalancedDETData P δ)
    (i : ι) : Set SphereS2 :=
  {x | ∃ j : ι, ∃ y : SphereS2, (i,x) ≠ (j,y) ∧ (S.G₁ i).core x = (S.G₁ j).core y}

/-- Local finiteness and the exact finite signed sets give a finite set of
all intrafamily double-point preimages on each disc. -/
lemma Stage2BalancedDETData.finite_discIntraPoints (S : Stage2BalancedDETData P δ)
    (i : ι) : (S.discIntraPoints i).Finite := by
  let A (k : ι) := Set.range (S.F₁ k).framing ∪ Set.range (S.G₁ k).framing
  let J : Set ι := {j | (A j ∩ A i).Nonempty}
  have hJ : J.Finite := S.FG_lf.finite_nonempty_inter_compact
    ((isCompact_range (S.F₁ i).framing.continuous).union
      (isCompact_range (S.G₁ i).framing.continuous))
  let Q (j : ι) : Set (ClosedD2 × ClosedD2) :=
    {p | (i,p.1) ≠ (j,p.2) ∧ (S.F₁ i).core p.1 = (S.F₁ j).core p.2}
  have hQ (j : ι) : (Q j).Finite := by
    by_cases h : i = j
    · subst j
      simpa [Q] using (S.FF_self_balanced i).1
    · have heq : Q j = {p : ClosedD2 × ClosedD2 | (S.F₁ i).core p.1 = (S.F₁ j).core p.2} := by
        ext p
        constructor
        · exact fun hp => hp.2
        · exact fun hp => ⟨fun hpq => h (congrArg Prod.fst hpq), hp⟩
      rw [heq]
      exact (S.FF_ne_balanced i j h).1
  refine (hJ.biUnion (fun j _ => (hQ j).image Prod.fst)).subset ?_
  rintro x ⟨j, y, hne, heq⟩
  have hj : j ∈ J := by
    refine ⟨(S.F₁ i).core x, Or.inl ((S.F₁ j).range_core_subset ⟨y, heq.symm⟩), ?_⟩
    exact Or.inl ((S.F₁ i).range_core_subset ⟨x, rfl⟩)
  exact mem_biUnion hj ⟨(x,y), ⟨hne,heq⟩, rfl⟩

lemma Stage2BalancedDETData.finite_sphereIntraPoints (S : Stage2BalancedDETData P δ)
    (i : ι) : (S.sphereIntraPoints i).Finite := by
  let A (k : ι) := Set.range (S.F₁ k).framing ∪ Set.range (S.G₁ k).framing
  let J : Set ι := {j | (A j ∩ A i).Nonempty}
  have hJ : J.Finite := S.FG_lf.finite_nonempty_inter_compact
    ((isCompact_range (S.F₁ i).framing.continuous).union
      (isCompact_range (S.G₁ i).framing.continuous))
  let Q (j : ι) : Set (SphereS2 × SphereS2) :=
    {p | (i,p.1) ≠ (j,p.2) ∧ (S.G₁ i).core p.1 = (S.G₁ j).core p.2}
  have hQ (j : ι) : (Q j).Finite := by
    by_cases h : i = j
    · subst j
      simpa [Q] using (S.dual_self_balanced i).1
    · have heq : Q j = {p : SphereS2 × SphereS2 | (S.G₁ i).core p.1 = (S.G₁ j).core p.2} := by
        ext p
        constructor
        · exact fun hp => hp.2
        · exact fun hp => ⟨fun hpq => h (congrArg Prod.fst hpq), hp⟩
      rw [heq]
      exact (S.dual_off_diag_balanced i j h).1
  refine (hJ.biUnion (fun j _ => (hQ j).image Prod.fst)).subset ?_
  rintro x ⟨j, y, hne, heq⟩
  have hj : j ∈ J := by
    refine ⟨(S.G₁ i).core x, Or.inr ((S.G₁ j).range_core_subset ⟨y, heq.symm⟩), ?_⟩
    exact Or.inr ((S.G₁ i).range_core_subset ⟨x, rfl⟩)
  exact mem_biUnion hj ⟨(x,y), ⟨hne,heq⟩, rfl⟩

/-- Forbidden points for mixed Whitney arcs on discs: all intrafamily
intersections and the single dual point which is to be retained. -/
def Stage2BalancedDETData.discCrossBad (S : Stage2BalancedDETData P δ)
    (i : ι) : Set (Euc 2) :=
  Subtype.val '' S.discIntraPoints i ∪ {((S.diag_dual_pt i).1.1 : Euc 2)}

/-- The analogous forbidden set on spheres. -/
def Stage2BalancedDETData.sphereCrossBad (S : Stage2BalancedDETData P δ)
    (i : ι) : Set SphereS2 :=
  S.sphereIntraPoints i ∪ {(S.diag_dual_pt i).1.2}

lemma Stage2BalancedDETData.finite_discCrossBad (S : Stage2BalancedDETData P δ)
    (i : ι) : (S.discCrossBad i).Finite :=
  ((S.finite_discIntraPoints i).image Subtype.val).union (Set.finite_singleton _)

lemma Stage2BalancedDETData.finite_sphereCrossBad (S : Stage2BalancedDETData P δ)
    (i : ι) : (S.sphereCrossBad i).Finite :=
  (S.finite_sphereIntraPoints i).union (Set.finite_singleton _)

lemma Stage3CrossWhitneyPair.discPoint_not_bad {S : Stage2BalancedDETData P δ}
    (p : Stage3CrossWhitneyPair S) (s : Bool) :
    (p.discPoint s : Euc 2) ∉ S.discCrossBad p.disc := by
  intro h
  rcases h with ⟨x, ⟨j, y, hne, heq⟩, hx⟩ | hdiag
  · have hxp : x = p.discPoint s := Subtype.ext hx
    subst x
    exact S.no_triple (Sum.inl (p.disc,p.discPoint s)) (Sum.inl (j,y))
      (Sum.inr (p.sphere,p.spherePoint s)) (fun h => hne (Sum.inl.inj h))
      (by simp) (by simp) heq (p.same_image s)
  · exact p.disc_away_diag s (Subtype.ext (Set.mem_singleton_iff.mp hdiag))

lemma Stage3CrossWhitneyPair.spherePoint_not_bad {S : Stage2BalancedDETData P δ}
    (p : Stage3CrossWhitneyPair S) (s : Bool) :
    p.spherePoint s ∉ S.sphereCrossBad p.sphere := by
  intro h
  rcases h with ⟨j, y, hne, heq⟩ | hdiag
  · exact S.no_triple (Sum.inr (p.sphere,p.spherePoint s)) (Sum.inr (j,y))
      (Sum.inl (p.disc,p.discPoint s)) (fun h => hne (Sum.inr.inj h))
      (by simp) (by simp) heq (p.same_image s).symm
  · exact p.sphere_away_diag s (Set.mem_singleton_iff.mp hdiag)

/-- Select disjoint smooth Whitney arc strips on a single disc, avoiding every
intrinsic double-point parameter and the retained dual point. Labels enumerate
the fiber on that disc. -/
theorem exists_stage3_cross_disc_arcs {S : Stage2BalancedDETData P δ}
    {κ : Type} (pair : κ → Stage3CrossWhitneyPair S)
    (hinj : Function.Injective (fun p : κ × Bool => ((pair p.1).disc, (pair p.1).discPoint p.2)))
    (i : ι) (hfin : {k : κ | (pair k).disc = i}.Finite) :
    ∃ (m : ℕ) (e : Fin m ≃ {k : κ // (pair k).disc = i})
      (Ψ : Euc 2 ≃ₜ Euc 2) (y_arc : Fin m → ℝ) (d : ℝ),
      0 < d ∧ ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ Ψ.symm ∧
      (∀ u, ‖u‖ ≥ 1 → Ψ u = u ∧ Ψ.symm u = u) ∧
      (∀ k, Ψ (WithLp.toLp 2 ![-(1 / 4 : ℝ), y_arc k]) =
        ((pair (e k).1).discPoint false : Euc 2)) ∧
      (∀ k, Ψ (WithLp.toLp 2 ![(1 / 4 : ℝ), y_arc k]) =
        ((pair (e k).1).discPoint true : Euc 2)) ∧
      (∀ k (u : Euc 2), |u 0| ≤ 1 / 4 + d → |u 1 - y_arc k| ≤ d →
        Ψ u ∈ OpenD2 ∧ Ψ u ∉ S.discCrossBad i) ∧
      (∀ k l, k ≠ l → 2 * d < |y_arc k - y_arc l|) := by
  classical
  letI : Finite {k : κ // (pair k).disc = i} := hfin.to_subtype
  letI : Fintype {k : κ // (pair k).disc = i} := Fintype.ofFinite _
  let m := Fintype.card {k : κ // (pair k).disc = i}
  let e : Fin m ≃ {k : κ // (pair k).disc = i} := (Fintype.equivFin _).symm
  let a (k : Fin m) := ((pair (e k).1).discPoint false : Euc 2)
  let b (k : Fin m) := ((pair (e k).1).discPoint true : Euc 2)
  have htag (k l : Fin m) (s t : Bool)
      (heq : ((pair (e k).1).discPoint s : Euc 2) = ((pair (e l).1).discPoint t : Euc 2)) :
      k = l ∧ s = t := by
    have hh : ((e k).1, s) = ((e l).1, t) := hinj (show ((pair (e k).1).disc,(pair (e k).1).discPoint s) =
        ((pair (e l).1).disc,(pair (e l).1).discPoint t) from
        Prod.ext ((e k).2.trans (e l).2.symm) (Subtype.ext heq))
    exact ⟨e.injective (Subtype.ext (congrArg (fun p : κ × Bool => p.1) hh)),
      congrArg (fun p : κ × Bool => p.2) hh⟩
  have haZ (k : Fin m) : a k ∉ S.discCrossBad i := by
    simpa only [(e k).2] using (pair (e k).1).discPoint_not_bad false
  have hbZ (k : Fin m) : b k ∉ S.discCrossBad i := by
    simpa only [(e k).2] using (pair (e k).1).discPoint_not_bad true
  obtain ⟨Ψ, y, d, hΨ⟩ := exists_pairwiseDisjoint_arcs_in_openD2 a b
    (S.finite_discCrossBad i) (fun k => (pair (e k).1).disc_interior false)
    (fun k => (pair (e k).1).disc_interior true) haZ hbZ
    (by intro k l h; exact (htag k l false false h).1)
    (by intro k l h; exact (htag k l true true h).1)
    (fun k l h => Bool.false_ne_true (htag k l false true h).2)
  exact ⟨m,e,Ψ,y,d,hΨ⟩

/-- Select the analogous disjoint arcs on a dual sphere via stereographic
coordinates, avoiding all sphere-sphere double points and the retained
diagonal intersection. -/
theorem exists_stage3_cross_sphere_arcs {S : Stage2BalancedDETData P δ}
    {κ : Type} (pair : κ → Stage3CrossWhitneyPair S)
    (hinj : Function.Injective (fun p : κ × Bool => ((pair p.1).sphere, (pair p.1).spherePoint p.2)))
    (i : ι) (hfin : {k : κ | (pair k).sphere = i}.Finite) :
    ∃ (m : ℕ) (e : Fin m ≃ {k : κ // (pair k).sphere = i})
      (p_north : SphereS2) (R : ℝ) (Ψ : Euc 2 ≃ₜ Euc 2)
      (y_arc : Fin m → ℝ) (d : ℝ),
      0 < R ∧ 0 < d ∧ ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ Ψ.symm ∧
      (∀ u, ‖u‖ ≥ 1 → Ψ u = u ∧ Ψ.symm u = u) ∧
      (∀ k, sphereReflectTo p_north (sphereS2HemispherePlus
        (R • Ψ (WithLp.toLp 2 ![-(1 / 4 : ℝ), y_arc k]))) =
          ((pair (e k).1).spherePoint false).1) ∧
      (∀ k, sphereReflectTo p_north (sphereS2HemispherePlus
        (R • Ψ (WithLp.toLp 2 ![(1 / 4 : ℝ), y_arc k]))) =
          ((pair (e k).1).spherePoint true).1) ∧
      (∀ k (u : Euc 2), |u 0| ≤ 1 / 4 + d → |u 1 - y_arc k| ≤ d →
        (⟨sphereReflectTo p_north (sphereS2HemispherePlus (R • Ψ u)),
          sphereReflectTo_mem_sphere p_north (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2)
          ∉ S.sphereCrossBad i) ∧
      (∀ k l, k ≠ l → 2 * d < |y_arc k - y_arc l|) := by
  classical
  letI : Finite {k : κ // (pair k).sphere = i} := hfin.to_subtype
  letI : Fintype {k : κ // (pair k).sphere = i} := Fintype.ofFinite _
  let m := Fintype.card {k : κ // (pair k).sphere = i}
  let e : Fin m ≃ {k : κ // (pair k).sphere = i} := (Fintype.equivFin _).symm
  let a (k : Fin m) := (pair (e k).1).spherePoint false
  let b (k : Fin m) := (pair (e k).1).spherePoint true
  have htag (k l : Fin m) (s t : Bool)
      (heq : (pair (e k).1).spherePoint s = (pair (e l).1).spherePoint t) :
      k = l ∧ s = t := by
    have hh : ((e k).1, s) = ((e l).1, t) := hinj (show ((pair (e k).1).sphere,(pair (e k).1).spherePoint s) =
        ((pair (e l).1).sphere,(pair (e l).1).spherePoint t) from
        Prod.ext ((e k).2.trans (e l).2.symm) heq)
    exact ⟨e.injective (Subtype.ext (congrArg (fun p : κ × Bool => p.1) hh)),
      congrArg (fun p : κ × Bool => p.2) hh⟩
  have haZ (k : Fin m) : a k ∉ S.sphereCrossBad i := by
    simpa only [(e k).2] using (pair (e k).1).spherePoint_not_bad false
  have hbZ (k : Fin m) : b k ∉ S.sphereCrossBad i := by
    simpa only [(e k).2] using (pair (e k).1).spherePoint_not_bad true
  obtain ⟨n,R,Ψ,y,d,hΨ⟩ := exists_pairwiseDisjoint_arcs_in_sphereS2 a b (S.finite_sphereCrossBad i)
    haZ hbZ (by intro k l h; exact (htag k l false false h).1)
    (by intro k l h; exact (htag k l true true h).1)
    (fun k l h => Bool.false_ne_true (htag k l false true h).2)
  exact ⟨m,e,n,R,Ψ,y,d,hΨ⟩

#print axioms exists_stage3_cross_disc_arcs
#print axioms exists_stage3_cross_sphere_arcs
end Poincare4DModern.Core
