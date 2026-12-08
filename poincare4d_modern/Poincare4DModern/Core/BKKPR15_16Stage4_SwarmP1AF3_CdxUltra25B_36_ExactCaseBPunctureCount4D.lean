import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_33_FiniteBBCrossingPersistence4D

/-! Every geometric B-B hit contributes precisely one B-to-B puncture,
regardless of the selection. Choosing the preferred selector makes these
all the Case-B targets. Thus the exact minimum number of Case-B targets
is intrinsic to the chosen generic family. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {I : Type} {K : Set M} {b : I → FramedDiskBoundary M K}
  {C₀ : ∀ x : I, SmoothCap4D (b x)} {orient : SmoothOrientation4D M}
  {Zo : Set M} {Zc : I → Set M}
  {G : Extra05EGenericCapFamily b C₀ orient Zo Zc}
  (S : Extra05EPunctureSelection G) (bad : I → Bool)

def CdxUltra25BDoubleBadPunctures :=
  {a : Σ x, S.P x // bad a.1 = true ∧ bad (S.partner a.1 a.2).1 = true}

def CdxUltra25BTargetBadPunctures :=
  {a : Σ x, S.P x // bad (S.partner a.1 a.2).1 = true}

/-- The actual puncture image provides the map from B-to-B punctures
to geometric B-B intersections. -/
def cdxUltra25B_doubleBadPunctureImage (a : CdxUltra25BDoubleBadPunctures S bad) :
    cdxUltra25B_geometricHits (fun x => (G.C x).disc.core) bad :=
  ⟨(G.C a.1.1).disc.core a.1.2.1,
    ⟨a.1.1,(S.partner a.1.1 a.1.2).1,a.1.2.1,(S.partner a.1.1 a.1.2).2,
      a.2.1,a.2.2,S.partner_ne a.1.1 a.1.2,rfl,(S.partner_hit a.1.1 a.1.2).symm⟩⟩

/-- The unpunctured partner property makes the geometric hit map
injective. The same collision cannot contribute two selected endpoints. -/
theorem cdxUltra25B_doubleBadPunctureImage_inj :
    Injective (cdxUltra25B_doubleBadPunctureImage S bad) := by
  rintro ⟨⟨x,u⟩,hx⟩ ⟨⟨y,v⟩,hy⟩ hEq
  have he : (G.C x).disc.core u.1 = (G.C y).disc.core v.1 := congrArg Subtype.val hEq
  rcases S.partner_unique x u y v.1 ((S.partner_hit x u).symm.trans he) with h | h
  · have hyx : y = x := congrArg Prod.fst h
    subst y
    have hvu : v = u := Subtype.ext (congrArg Prod.snd h)
    subst v
    rfl
  · exact (S.partner_not_P x u (by rw [← h]; exact v.2)).elim

/-- Every geometric B-B intersection forces one endpoint into the
selected puncture sets, since both endpoints cannot be off the sets. -/
theorem cdxUltra25B_doubleBadPunctureImage_surj :
    Surjective (cdxUltra25B_doubleBadPunctureImage S bad) := by
  rintro ⟨p,x,y,u,v,hx,hy,hne,hu,hv⟩
  have he : (G.C x).disc.core u = (G.C y).disc.core v := hu.trans hv.symm
  have hSel : u ∈ S.P x ∨ v ∈ S.P y := by
    by_contra! hn
    by_cases hxy : x = y
    · subst y
      exact S.self_inj_off_P x u v hn.1 hn.2 (fun h => hne (Prod.ext rfl h)) he
    · exact S.pair_disj_off_P x y hxy u v hn.1 hn.2 he
  rcases hSel with hSu | hSv
  · let u' : S.P x := ⟨u,hSu⟩
    have hPart : (y,v) = S.partner x u' :=
      (S.partner_unique x u' y v ((S.partner_hit x u').symm.trans he)).resolve_left
        (fun e => hne e.symm)
    refine ⟨⟨⟨x,u'⟩,hx,?_⟩,?_⟩
    · rw [← hPart]
      exact hy
    · exact Subtype.ext hu
  · let v' : S.P y := ⟨v,hSv⟩
    have hPart : (x,u) = S.partner y v' :=
      (S.partner_unique y v' x u ((S.partner_hit y v').symm.trans he.symm)).resolve_left hne
    refine ⟨⟨⟨y,v'⟩,hy,?_⟩,?_⟩
    · rw [← hPart]
      exact hx
    · exact Subtype.ext hv

/-- Exact bijection for every possible puncture selection. -/
def cdxUltra25B_geometricHitsEquivDoubleBad :
    CdxUltra25BDoubleBadPunctures S bad ≃
      cdxUltra25B_geometricHits (fun x => (G.C x).disc.core) bad :=
  Equiv.ofBijective (cdxUltra25B_doubleBadPunctureImage S bad)
    ⟨cdxUltra25B_doubleBadPunctureImage_inj S bad,
      cdxUltra25B_doubleBadPunctureImage_surj S bad⟩

/-- Preferred selections attain the lower bound exactly, including
for infinite families. No change to any cap or invariant is made. -/
def cdxUltra25B_preferredTargetEquivGeometricHits
    (hPref : ∀ x (u : S.P x), bad (S.partner x u).1 = true → bad x = true) :
    CdxUltra25BTargetBadPunctures S bad ≃
      cdxUltra25B_geometricHits (fun x => (G.C x).disc.core) bad :=
  (show CdxUltra25BTargetBadPunctures S bad ≃ CdxUltra25BDoubleBadPunctures S bad from
    { toFun := fun a => ⟨a.1,hPref a.1.1 a.1.2 a.2,a.2⟩
      invFun := fun a => ⟨a.1,a.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans (cdxUltra25B_geometricHitsEquivDoubleBad S bad)

/-- Every selection contains at least as many Case-B targets as there
are geometric B-B collision images. -/
def cdxUltra25B_geometricHits_embed_targets :
    cdxUltra25B_geometricHits (fun x => (G.C x).disc.core) bad ↪
      CdxUltra25BTargetBadPunctures S bad :=
  { toFun := fun p => let a := (cdxUltra25B_geometricHitsEquivDoubleBad S bad).symm p
                      ⟨a.1,a.2.2⟩
    inj' := by
      intro p q h
      apply (cdxUltra25B_geometricHitsEquivDoubleBad S bad).symm.injective
      apply Subtype.ext
      exact congrArg (fun a : CdxUltra25BTargetBadPunctures S bad => a.1) h }

/-- The exactly minimal unwanted-target count is realized by one
preferred selection on every generic family. -/
theorem cdxUltra25B_exists_preferred_exact_target_count :
    ∃ S : Extra05EPunctureSelection G,
      Nonempty (CdxUltra25BTargetBadPunctures S bad ≃
        cdxUltra25B_geometricHits (fun x => (G.C x).disc.core) bad) := by
  obtain ⟨S,hS⟩ := cdxUltra25_preferred_puncture_selection_exists G bad
  exact ⟨S,⟨cdxUltra25B_preferredTargetEquivGeometricHits S bad hS⟩⟩

/-- The quantitative stability result for geometric hits yields the
same lower bound for Case-B targets of EVERY new selection, even
if the new generic cap family changes the starting carriers. -/
theorem cdxUltra25B_finite_caseB_targets_persist
    {J : Type} [Finite J]
    (p : J → M) (hp : Injective p)
    (hHit : ∀ j, p j ∈ cdxUltra25B_geometricHits (fun x => (G.C x).disc.core) bad) :
    ∃ ε > 0, ∀ {C₀' : ∀ x : I, SmoothCap4D (b x)} {Zo' : Set M} {Zc' : I → Set M}
      (G' : Extra05EGenericCapFamily b C₀' orient Zo' Zc')
      (S' : Extra05EPunctureSelection G'),
      (∀ x u, bad x = true → dist ((G.C x).disc.core u) ((G'.C x).disc.core u) < ε) →
      Nonempty (J ↪ CdxUltra25BTargetBadPunctures S' bad) := by
  obtain ⟨ε,hε,H⟩ := cdxUltra25B_finite_geometricHits_persist G bad p hp hHit
  refine ⟨ε,hε,?_⟩
  intro C₀' Zo' Zc' G' S' hNear
  obtain ⟨q,hq,hqmem⟩ := H (fun x => (G'.C x).disc.core) hNear
  let e : J ↪ cdxUltra25B_geometricHits (fun x => (G'.C x).disc.core) bad :=
    ⟨fun j => ⟨q j,hqmem j⟩,fun _ _ h => hq (congrArg Subtype.val h)⟩
  exact ⟨e.trans (cdxUltra25B_geometricHits_embed_targets S' bad)⟩

#print axioms CdxUltra25BDoubleBadPunctures
#print axioms CdxUltra25BTargetBadPunctures
#print axioms cdxUltra25B_doubleBadPunctureImage
#print axioms cdxUltra25B_doubleBadPunctureImage_inj
#print axioms cdxUltra25B_doubleBadPunctureImage_surj
#print axioms cdxUltra25B_geometricHitsEquivDoubleBad
#print axioms cdxUltra25B_preferredTargetEquivGeometricHits
#print axioms cdxUltra25B_geometricHits_embed_targets
#print axioms cdxUltra25B_exists_preferred_exact_target_count
#print axioms cdxUltra25B_finite_caseB_targets_persist

end Poincare4DModern.Core
