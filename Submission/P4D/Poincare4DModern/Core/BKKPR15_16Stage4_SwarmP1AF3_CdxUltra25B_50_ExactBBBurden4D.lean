import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellPreferredSelection4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A selection accounts for each geometric double point exactly once.
The optimal number of undesirable punctures is not a choice artifact:
for preferred selection it is precisely the cardinality of the ambient
intersection points between two undesirable endpoints. This also handles
self-double points without counting ordered pairs twice. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {Idx : Type} {K_obs : Set M}
  {b : Idx → FramedDiskBoundary M K_obs}
  {C₀ : ∀ x : Idx, SmoothCap4D (b x)}
  {orient : SmoothOrientation4D M}
  {Z_open : Set M} {Z_core : Idx → Set M}
  (G : Extra05EGenericCapFamily b C₀ orient Z_open Z_core)
  (bad : Idx → Bool)

/-- The points themselves, rather than either of their two orderings. -/
def cdxUltra25B_doublePointSet : Set M :=
  {m | ∃ (x y : Idx) (u v : ClosedD2), bad x = true ∧ bad y = true ∧
       (x,u) ≠ (y,v) ∧ (G.C x).disc.core u = m ∧
       (G.C y).disc.core v = m}

variable {G}

abbrev CdxUltra25BBadPuncture (S : Extra05EPunctureSelection G)
    (bad : Idx → Bool) :=
  {p : (Σ x : Idx, {u : ClosedD2 // u ∈ S.P x}) //
    bad (S.partner p.1 p.2).1 = true}

def cdxUltra25B_puncturePoint (S : Extra05EPunctureSelection G)
    (p : Σ x : Idx, {u : ClosedD2 // u ∈ S.P x}) : M :=
  (G.C p.1).disc.core p.2.1

/-- A single puncture per ambient double point, not merely per branch. -/
theorem cdxUltra25B_puncturePoint_injective (S : Extra05EPunctureSelection G) :
    Function.Injective (cdxUltra25B_puncturePoint S) := by
  rintro ⟨x,u⟩ ⟨y,v⟩ he
  change (G.C x).disc.core u.1 = (G.C y).disc.core v.1 at he
  rcases S.partner_unique x u y v.1 ((S.partner_hit x u).symm.trans he) with h | h
  · have hxy : y = x := congrArg Prod.fst h
    subst y
    have huv : v = u := Subtype.ext (congrArg Prod.snd h)
    subst v
    rfl
  · have hm := S.partner_not_P x u
    rw [← h] at hm
    exact (hm v.2).elim

theorem cdxUltra25B_doublePoint_has_bad_puncture
    (S : Extra05EPunctureSelection G) {m : M}
    (hm : m ∈ cdxUltra25B_doublePointSet G bad) :
    ∃ p : CdxUltra25BBadPuncture S bad,
      cdxUltra25B_puncturePoint S p.1 = m := by
  classical
  obtain ⟨x,y,u,v,hx,hy,hne,hu,hv⟩ := hm
  have hEq : (G.C x).disc.core u = (G.C y).disc.core v := hu.trans hv.symm
  have hOne : u ∈ S.P x ∨ v ∈ S.P y := by
    by_contra! hOff
    by_cases hxy : x = y
    · subst y
      exact S.self_inj_off_P x u v hOff.1 hOff.2 (fun h => hne (Prod.ext rfl h)) hEq
    · exact S.pair_disj_off_P x y hxy u v hOff.1 hOff.2 hEq
  rcases hOne with hU | hV
  · let u' : {p // p ∈ S.P x} := ⟨u,hU⟩
    have hpart : (y,v) = S.partner x u' := by
      rcases S.partner_unique x u' y v ((S.partner_hit x u').symm.trans hEq) with h | h
      · exact (hne h.symm).elim
      · exact h
    refine ⟨⟨⟨x,u'⟩,?_⟩,hu⟩
    rw [← hpart]
    exact hy
  · let v' : {p // p ∈ S.P y} := ⟨v,hV⟩
    have hpart : (x,u) = S.partner y v' := by
      rcases S.partner_unique y v' x u ((S.partner_hit y v').symm.trans hEq.symm) with h | h
      · exact (hne h).elim
      · exact h
    refine ⟨⟨⟨y,v'⟩,?_⟩,hv⟩
    rw [← hpart]
    exact hx

/-- Every selection includes the same compulsory geometric bad-bad
points among its bad-partner punctures. -/
theorem cdxUltra25B_doublePoint_subset_badPunctureImage
    (S : Extra05EPunctureSelection G) :
    cdxUltra25B_doublePointSet G bad ⊆
      Set.range (fun p : CdxUltra25BBadPuncture S bad =>
        cdxUltra25B_puncturePoint S p.1) := by
  intro m hm
  exact cdxUltra25B_doublePoint_has_bad_puncture bad S hm

/-- And for a preferred selection there are exactly those points.
This is an equality, even for a noncompact ambient with infinitely
many caps. -/
theorem cdxUltra25B_preferred_badPunctureImage_eq
    (S : Extra05EPunctureSelection G)
    (hPref : ∀ x (u : S.P x),
      bad (S.partner x u).1 = true → bad x = true) :
    Set.range (fun p : CdxUltra25BBadPuncture S bad =>
      cdxUltra25B_puncturePoint S p.1) = cdxUltra25B_doublePointSet G bad := by
  apply Set.Subset.antisymm ?_ (cdxUltra25B_doublePoint_subset_badPunctureImage bad S)
  rintro m ⟨⟨⟨x,u⟩,hp⟩,rfl⟩
  exact ⟨x,(S.partner x u).1,u.1,(S.partner x u).2,hPref x u hp,hp,
    S.partner_ne x u,rfl,(S.partner_hit x u).symm⟩

/-- The exact cardinality certificate: for the optimal preference,
the bad-partner puncture set is equivalent to the bad-bad image set,
via the actual image point. No finiteness assumption is needed. -/
theorem cdxUltra25B_exists_optimal_badPunctureEquiv :
    ∃ S : Extra05EPunctureSelection G,
      ∃ e : CdxUltra25BBadPuncture S bad ≃ cdxUltra25B_doublePointSet G bad,
        ∀ p, (e p).1 = cdxUltra25B_puncturePoint S p.1 := by
  obtain ⟨S,hPref⟩ := cdxUltra25_preferred_puncture_selection_exists G bad
  let f : CdxUltra25BBadPuncture S bad → cdxUltra25B_doublePointSet G bad :=
    fun p => ⟨cdxUltra25B_puncturePoint S p.1,
      (cdxUltra25B_preferred_badPunctureImage_eq bad S hPref) ▸
        (show cdxUltra25B_puncturePoint S p.1 ∈
          Set.range (fun q : CdxUltra25BBadPuncture S bad =>
            cdxUltra25B_puncturePoint S q.1) from ⟨p,rfl⟩)⟩
  have hFi : Function.Injective f := by
    intro p q h
    exact Subtype.ext (cdxUltra25B_puncturePoint_injective S (congrArg Subtype.val h))
  have hFs : Function.Surjective f := by
    intro m
    obtain ⟨p,hp⟩ := cdxUltra25B_doublePoint_has_bad_puncture bad S m.2
    exact ⟨p,Subtype.ext hp⟩
  exact ⟨S, Equiv.ofBijective f ⟨hFi,hFs⟩,fun _ => rfl⟩

#print axioms cdxUltra25B_doublePointSet
#print axioms cdxUltra25B_puncturePoint_injective
#print axioms cdxUltra25B_doublePoint_has_bad_puncture
#print axioms cdxUltra25B_doublePoint_subset_badPunctureImage
#print axioms cdxUltra25B_preferred_badPunctureImage_eq
#print axioms cdxUltra25B_exists_optimal_badPunctureEquiv
end Poincare4DModern.Core
