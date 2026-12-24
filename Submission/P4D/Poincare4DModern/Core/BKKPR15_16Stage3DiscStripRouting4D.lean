import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3DiscArcs4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3AmbientWhitneyArcs4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Both sides of every actual disc-disc Whitney pair are routed at once
on their respective parametrizing discs. This includes both sides of a
self-intersection on a single disc. The retained dual hit is avoided. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

theorem Stage3CassonGeometricData.finite_disc_double_preimages
    (A : Stage3CassonGeometricData P δ) (i : ι) :
    {x : ClosedD2 | ∃ j : ι, ∃ y : ClosedD2, (i,x) ≠ (j,y) ∧
      (A.F i).core x = (A.F j).core y}.Finite := by
  let E (i : ι) := Set.range (A.F i).framing ∪ Set.range (A.G i).framing
  let J : Set ι := {j | (E j ∩ E i).Nonempty}
  have hJ : J.Finite := A.FG_lf.finite_nonempty_inter_compact
    ((isCompact_range (A.F i).framing.continuous).union
      (isCompact_range (A.G i).framing.continuous))
  let Q (j : ι) : Set (ClosedD2 × ClosedD2) :=
    {p | (i,p.1) ≠ (j,p.2) ∧ (A.F i).core p.1 = (A.F j).core p.2}
  have hQ (j : ι) : (Q j).Finite := by
    by_cases h : i = j
    · subst j
      simpa [Q] using (A.FF_self_balanced i).1
    · exact (A.FF_ne_balanced i j h).1.subset fun p hp => hp.2
  refine (hJ.biUnion (fun j _ => (hQ j).image Prod.fst)).subset ?_
  rintro x ⟨j,y,hne,heq⟩
  have hj : j ∈ J :=
    ⟨(A.F i).core x, Or.inl ((A.F j).range_core_subset ⟨y,heq.symm⟩),
      Or.inl ((A.F i).range_core_subset ⟨x,rfl⟩)⟩
  exact mem_biUnion hj ⟨(x,y),⟨hne,heq⟩,rfl⟩

theorem Stage3CassonGeometricData.disc_double_interior
    (A : Stage3CassonGeometricData P δ) {i j : ι} {x y : ClosedD2}
    (hne : (i,x) ≠ (j,y)) (heq : (A.F i).core x = (A.F j).core y) :
    (x : Euc 2) ∈ OpenD2 := by
  by_cases hij : i = j
  · subst j
    exact mem_ball_zero_iff.mpr (A.F_dp_open i x y (fun h => hne (by rw [h])) heq).1
  · apply mem_ball_zero_iff.mpr
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.2) fun h => ?_
    let p : attachingRegion := ⟨(x, ⟨0,mem_closedBall_self zero_le_one⟩),
      mem_sphere_zero_iff_norm.mpr h⟩
    exact Set.disjoint_left.mp (A.F_disj_bdy_ne j i (fun h => hij h.symm))
      (heq ▸ (A.F j).range_core_subset ⟨y,rfl⟩)
      ⟨p,(A.F i).agrees_boundary p |>.symm⟩

def Stage3CassonGeometricData.dualPreimage (A : Stage3CassonGeometricData P δ) (i : ι) :
    ClosedD2 := (A.diag i).choose

lemma Stage3CassonGeometricData.double_away_dual
    (A : Stage3CassonGeometricData P δ) {p q : ι × ClosedD2}
    (hne : p ≠ q) (heq : (A.F p.1).core p.2 = (A.F q.1).core q.2) :
    p.2 ≠ A.dualPreimage p.1 := by
  intro h
  let u : SphereS2 := (A.diag p.1).choose_spec.choose
  have hu : (A.F p.1).core (A.dualPreimage p.1) = (A.G p.1).core u :=
    (A.diag p.1).choose_spec.choose_spec
  apply A.no_triple (Sum.inl p) (Sum.inl q) (Sum.inr (p.1,u))
    (fun h => hne (Sum.inl.inj h)) (by simp) (by simp) heq
  change (A.F p.1).core p.2 = (A.G p.1).core u
  rw [h]
  exact hu

section Routing
variable (A : Stage3CassonGeometricData P δ) {κ : Type}
  (pair : κ → Stage3WhitneyDoublePointPair P A.F)
  (hinj : Function.Injective (fun z : κ × Bool × Bool => (pair z.1).endpoint z.2.1 z.2.2))

abbrev pairArcIndex (z : κ × Bool) : ι := ((pair z.1).endpoint z.2 false).1

lemma pairArcIndex_sign_independent (z : κ × Bool) (s : Bool) :
    ((pair z.1).endpoint z.2 s).1 = pairArcIndex A pair z := by
  rcases z with ⟨k,b⟩
  cases b <;> rfl

lemma pairArc_endpoint_partner (z : κ × Bool) (s : Bool) :
    (pair z.1).endpoint z.2 s ≠ (pair z.1).endpoint (!z.2) s ∧
    (A.F ((pair z.1).endpoint z.2 s).1).core ((pair z.1).endpoint z.2 s).2 =
      (A.F ((pair z.1).endpoint (!z.2) s).1).core ((pair z.1).endpoint (!z.2) s).2 := by
  cases h : z.2
  · simpa [Stage3WhitneyDoublePointPair.endpoint,h,ne_comm] using
      And.intro ((pair z.1).distinct s).symm ((pair z.1).same_image s).symm
  · simpa [Stage3WhitneyDoublePointPair.endpoint,h] using
      And.intro ((pair z.1).distinct s) ((pair z.1).same_image s)

include hinj in
theorem finite_pairArc_fiber (i : ι) :
    {z : κ × Bool | pairArcIndex A pair z = i}.Finite := by
  let Q : Set ClosedD2 := {x | ∃ j : ι, ∃ y : ClosedD2, (i,x) ≠ (j,y) ∧
    (A.F i).core x = (A.F j).core y}
  let f : κ × Bool → ClosedD2 := fun z => ((pair z.1).endpoint z.2 false).2
  have hfi : Set.InjOn f {z | pairArcIndex A pair z = i} := by
    intro z hz w hw h
    have hE : (pair z.1).endpoint z.2 false = (pair w.1).endpoint w.2 false :=
      Prod.ext (hz.trans hw.symm) h
    have he : (z.1,z.2,false) = (w.1,w.2,false) := hinj hE
    exact Prod.ext (congrArg (fun z : κ × Bool × Bool => z.1) he) (congrArg (fun z : κ × Bool × Bool => z.2.1) he)
  refine Set.Finite.of_injOn ?_ hfi (A.finite_disc_double_preimages i)
  intro z hz
  have h := pairArc_endpoint_partner A pair z false
  let p := (pair z.1).endpoint z.2 false
  let q := (pair z.1).endpoint (!z.2) false
  change p.1 = i at hz
  change p.2 ∈ Q
  refine ⟨q.1,q.2, ?_, ?_⟩
  · rw [← hz, Prod.mk.eta]
    exact h.1
  · rw [← hz]
    exact h.2

include hinj in
/-- The two arc sides are indexed together. The previously protected
diagonal dual parameter is excluded from every strip. -/
theorem exists_stage3_disc_pair_strips (i : ι) :
    ∃ (m : ℕ) (e : Fin m ≃ {z : κ × Bool // pairArcIndex A pair z = i})
      (Ψ : Euc 2 ≃ₜ Euc 2) (y : Fin m → ℝ) (d : ℝ),
      0 < d ∧ ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ Ψ.symm ∧
      (∀ u, ‖u‖ ≥ 1 → Ψ u = u ∧ Ψ.symm u = u) ∧
      (∀ k, Ψ (WithLp.toLp 2 ![-(1/4 : ℝ), y k]) =
        (((pair (e k).1.1).endpoint (e k).1.2 false).2 : Euc 2)) ∧
      (∀ k, Ψ (WithLp.toLp 2 ![(1/4 : ℝ), y k]) =
        (((pair (e k).1.1).endpoint (e k).1.2 true).2 : Euc 2)) ∧
      (∀ k (u : Euc 2), |u 0| ≤ 1/4 + d → |u 1 - y k| ≤ d →
        Ψ u ∈ OpenD2 ∧ Ψ u ∉ ({(A.dualPreimage i : Euc 2)} : Set (Euc 2))) ∧
      (∀ k l, k ≠ l → 2*d < |y k - y l|) := by
  classical
  have hfin := finite_pairArc_fiber A pair hinj i
  letI : Finite {z : κ × Bool // pairArcIndex A pair z = i} := hfin.to_subtype
  letI : Fintype {z : κ × Bool // pairArcIndex A pair z = i} := Fintype.ofFinite _
  let m := Fintype.card {z : κ × Bool // pairArcIndex A pair z = i}
  let e : Fin m ≃ {z : κ × Bool // pairArcIndex A pair z = i} := (Fintype.equivFin _).symm
  let p (k : Fin m) (s : Bool) := (pair (e k).1.1).endpoint (e k).1.2 s
  have hi (k : Fin m) (s : Bool) : (p k s).1 = i :=
    (pairArcIndex_sign_independent A pair (e k).1 s).trans (e k).2
  have hopen (k : Fin m) (s : Bool) : ((p k s).2 : Euc 2) ∈ OpenD2 := by
    have h := pairArc_endpoint_partner A pair (e k).1 s
    exact A.disc_double_interior h.1 h.2
  have hbad (k : Fin m) (s : Bool) : ((p k s).2 : Euc 2) ∉ ({(A.dualPreimage i : Euc 2)} : Set (Euc 2)) := by
    have h := pairArc_endpoint_partner A pair (e k).1 s
    intro he
    exact A.double_away_dual h.1 h.2
      (by rw [hi]; exact Subtype.ext (Set.mem_singleton_iff.mp he))
  have htag (k l : Fin m) (s t : Bool)
      (he : ((p k s).2 : Euc 2) = ((p l t).2 : Euc 2)) : k = l ∧ s = t := by
    have hp : p k s = p l t := Prod.ext ((hi k s).trans (hi l t).symm) (Subtype.ext he)
    have hz : ((e k).1.1,(e k).1.2,s) = ((e l).1.1,(e l).1.2,t) := hinj hp
    exact ⟨e.injective (Subtype.ext (Prod.ext
      (congrArg (fun z : κ × Bool × Bool => z.1) hz) (congrArg (fun z : κ × Bool × Bool => z.2.1) hz))),
      congrArg (fun z : κ × Bool × Bool => z.2.2) hz⟩
  obtain ⟨Ψ,y,d,hΨ⟩ := exists_pairwiseDisjoint_arcs_in_openD2
    (fun k => ((p k false).2 : Euc 2)) (fun k => ((p k true).2 : Euc 2))
    (Set.finite_singleton _) (fun k => hopen k false) (fun k => hopen k true)
    (fun k => hbad k false) (fun k => hbad k true)
    (fun k l h => (htag k l false false h).1)
    (fun k l h => (htag k l true true h).1)
    (fun k l h => Bool.false_ne_true ((htag k l false true h).2))
  exact ⟨m,e,Ψ,y,d,hΨ⟩

end Routing

#print axioms Stage3CassonGeometricData.finite_disc_double_preimages
#print axioms finite_pairArc_fiber
#print axioms exists_stage3_disc_pair_strips
end Poincare4DModern.Core
