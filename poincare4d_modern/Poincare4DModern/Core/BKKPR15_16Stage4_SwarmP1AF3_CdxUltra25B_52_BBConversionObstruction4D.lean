import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_50_ExactBBBurden4D

/-! An obstruction to reclassifying a bad-bad intersection as a preferred
intersection by moving other caps. Genericity excludes a third preimage
at the double point. More generally, a common ambient injection and
individual reparametrizations of the bad caps transport their entire
double-point set exactly, irrespective of what happens to the other caps. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {Idx : Type} {K_obs K_obs' : Set M}
  {b : Idx → FramedDiskBoundary M K_obs}
  {b' : Idx → FramedDiskBoundary M K_obs'}
  {C₀ : ∀ x : Idx, SmoothCap4D (b x)}
  {C₀' : ∀ x : Idx, SmoothCap4D (b' x)}
  {orient : SmoothOrientation4D M}
  {Z_open Z_open' : Set M} {Z_core Z_core' : Idx → Set M}
  (G : Extra05EGenericCapFamily b C₀ orient Z_open Z_core)
  (G' : Extra05EGenericCapFamily b' C₀' orient Z_open' Z_core')
  (bad : Idx → Bool)

/-- A retained bad-bad hit cannot also be a preferred-side hit:
it would give three distinct parameter points. -/
theorem cdxUltra25B_doublePoint_disj_preferredCore
    (a : Idx) (ha : bad a = false) :
    Disjoint (cdxUltra25B_doublePointSet G bad) (Set.range (G.C a).disc.core) := by
  rw [Set.disjoint_left]
  rintro m ⟨x,y,u,v,hx,hy,hne,hu,hv⟩ ⟨w,hw⟩
  have hxa : (x,u) ≠ (a,w) := by
    intro he
    have h := congrArg (fun p : Idx × ClosedD2 => bad p.1) he
    change bad x = bad a at h
    simp [hx,ha] at h
  have hya : (y,v) ≠ (a,w) := by
    intro he
    have h := congrArg (fun p : Idx × ClosedD2 => bad p.1) he
    change bad y = bad a at h
    simp [hy,ha] at h
  exact G.no_triple x y a u v w hne hxa hya (hu.trans hv.symm) (hu.trans hw.symm)

/-- This includes arbitrary simultaneous ambient coordinate changes and
arbitrary changes of disk parameter on every bad cap. There is no
assumption on the preferred cap maps. -/
theorem cdxUltra25B_doublePointSet_transport
    (F : M → M) (hF : Function.Injective F) (e : Idx → ClosedD2 ≃ ClosedD2)
    (hTransport : ∀ x (u : ClosedD2), bad x = true →
      (G'.C x).disc.core (e x u) = F ((G.C x).disc.core u)) :
    cdxUltra25B_doublePointSet G' bad = F '' cdxUltra25B_doublePointSet G bad := by
  let E : Idx × ClosedD2 ≃ Idx × ClosedD2 :=
    { toFun := fun p => (p.1,e p.1 p.2)
      invFun := fun p => (p.1,(e p.1).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  ext m
  constructor
  · rintro ⟨x,y,u,v,hx,hy,hne,hu,hv⟩
    let a := (e x).symm u
    let c := (e y).symm v
    have hA : F ((G.C x).disc.core a) = m := by
      rw [← hTransport x a hx]
      simpa [a] using hu
    have hC : F ((G.C y).disc.core c) = m := by
      rw [← hTransport y c hy]
      simpa [c] using hv
    refine ⟨(G.C x).disc.core a,
      ⟨x,y,a,c,hx,hy,?_,rfl,hF (hC.trans hA.symm)⟩,hA⟩
    exact fun he => hne (E.symm.injective he)
  · rintro ⟨n,⟨x,y,u,v,hx,hy,hne,hu,hv⟩,rfl⟩
    exact ⟨x,y,e x u,e y v,hx,hy,fun he => hne (E.injective he),
      (hTransport x u hx).trans (congrArg F hu),
      (hTransport y v hy).trans (congrArg F hv)⟩

/-- Changing only preferred caps leaves the entire compulsory
bad-bad point set fixed, not just its emptiness or cardinality. -/
theorem cdxUltra25B_doublePointSet_of_bad_core_fixed
    (hFixed : ∀ x (u : ClosedD2), bad x = true →
      (G'.C x).disc.core u = (G.C x).disc.core u) :
    cdxUltra25B_doublePointSet G' bad = cdxUltra25B_doublePointSet G bad := by
  simpa using cdxUltra25B_doublePointSet_transport G G' bad id
    Function.injective_id (fun _ => Equiv.refl _) hFixed

/-- In particular any move of the preferred caps that leaves the bad
maps fixed cannot convert even one old bad-bad point into a
preferred intersection of a new generic family. -/
theorem cdxUltra25B_no_conversion_to_preferred
    (hFixed : ∀ x (u : ClosedD2), bad x = true →
      (G'.C x).disc.core u = (G.C x).disc.core u)
    {m : M} (hm : m ∈ cdxUltra25B_doublePointSet G bad) :
    (∀ a : Idx, bad a = false → m ∉ Set.range (G'.C a).disc.core) ∧
    (∀ S : Extra05EPunctureSelection G',
      ∃ p : CdxUltra25BBadPuncture S bad,
        cdxUltra25B_puncturePoint S p.1 = m) := by
  have hm' : m ∈ cdxUltra25B_doublePointSet G' bad :=
    (cdxUltra25B_doublePointSet_of_bad_core_fixed G G' bad hFixed).symm ▸ hm
  exact ⟨fun a ha hmA => Set.disjoint_left.mp
    (cdxUltra25B_doublePoint_disj_preferredCore G' bad a ha) hm' hmA,
    fun S => cdxUltra25B_doublePoint_has_bad_puncture bad S hm'⟩

#print axioms cdxUltra25B_doublePoint_disj_preferredCore
#print axioms cdxUltra25B_doublePointSet_transport
#print axioms cdxUltra25B_doublePointSet_of_bad_core_fixed
#print axioms cdxUltra25B_no_conversion_to_preferred
end Poincare4DModern.Core
