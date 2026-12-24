import Submission.P4D.Port436
import Submission.P4D.RegularGermSSet
import Mathlib.Topology.OpenPartialHomeomorph.Composition

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Source-chart transport of the original regular spatial germs.
The family is precomposed on a true open source; total regularity follows
from the product of the chart's actual open embedding with the parameter.
Lashof, Aarhus notes, pp. 292–300 (coordinate invariance of germ complexes). -/
noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory
open scoped ContinuousMap
open LashofHandleContract (RegularFamily AgreeNear)

namespace LashofRegularSourceChart

universe u
variable {P P' : Type*} {N M Q : Type u} [TopologicalSpace P] [TopologicalSpace P']
  [TopologicalSpace N] [TopologicalSpace M] [TopologicalSpace Q]
  {X : Set N} {Y : Set M}

def domain (e : OpenPartialHomeomorph N M) (U : TopologicalSpace.Opens M) :
    TopologicalSpace.Opens N :=
  ⟨e.source ∩ e ⁻¹' U,
    e.continuousOn.isOpen_inter_preimage e.open_source U.isOpen⟩

def chartMap (e : OpenPartialHomeomorph N M) (U : TopologicalSpace.Opens M) :
    C(domain e U, U) where
  toFun x := ⟨e x.val,x.property.2⟩
  continuous_toFun :=
    (e.continuousOn.comp_continuous continuous_subtype_val
      (fun x => x.property.1)).subtype_mk _

theorem chartMap_isOpenEmbedding (e : OpenPartialHomeomorph N M)
    (U : TopologicalSpace.Opens M) : IsOpenEmbedding (chartMap e U) := by
  let j : domain e U → e.source := fun x => ⟨x.val,x.property.1⟩
  have hj : IsOpenEmbedding j :=
    e.open_source.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isOpenEmbedding_of_comp
      (domain e U).isOpen.isOpenEmbedding_subtypeVal (by fun_prop)
  have h := e.isOpenEmbedding_restrict.comp hj
  exact U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isOpenEmbedding_of_comp
    h (chartMap e U).continuous

def family (e : OpenPartialHomeomorph N M) {U : TopologicalSpace.Opens M}
    (f : RegularFamily P U Q) : RegularFamily P (domain e U) Q where
  eval := f.eval.comp ⟨fun z => (z.1,chartMap e U z.2),by fun_prop⟩
  regular := f.regular.comp
    ((Homeomorph.refl P).isOpenEmbedding.prodMap (chartMap_isOpenEmbedding e U)).isLocalHomeomorph

def pullbackRepresentative (e : OpenPartialHomeomorph N M)
    (hX : X ⊆ e.source) (hXY : MapsTo e X Y)
    (f : LashofRegularGerms.Representative P M Q Y) :
    LashofRegularGerms.Representative P N Q X where
  domain := domain e f.domain
  contains := fun _ hx => ⟨hX hx,f.contains (hXY hx)⟩
  family := family e f.family

theorem pullback_agrees (e : OpenPartialHomeomorph N M)
    (hX : X ⊆ e.source) (hXY : MapsTo e X Y)
    {f g : LashofRegularGerms.Representative P M Q Y}
    (h : AgreeNear Y f.family.eval g.family.eval) :
    AgreeNear X (pullbackRepresentative e hX hXY f).family.eval
      (pullbackRepresentative e hX hXY g).family.eval := by
  obtain ⟨W,hYW,hWf,hWg,he⟩ := h
  refine ⟨domain e W,fun x hx => ⟨hX hx,hYW (hXY hx)⟩,
    fun x hx => ⟨hx.1,hWf hx.2⟩,fun x hx => ⟨hx.1,hWg hx.2⟩,?_⟩
  intro p x
  exact he p (chartMap e W x)

def pullbackTo (e : OpenPartialHomeomorph N M)
    (hX : X ⊆ e.source) (hXY : MapsTo e X Y)
    (f : LashofRegularGerms.Germ P M Q Y) : LashofRegularGerms.Germ P N Q X :=
  Quotient.map (pullbackRepresentative e hX hXY)
    (fun _ _ h => pullback_agrees e hX hXY h) f

@[simp] theorem pullbackTo_germ (e : OpenPartialHomeomorph N M)
    (hX : X ⊆ e.source) (hXY : MapsTo e X Y)
    (f : LashofRegularGerms.Representative P M Q Y) :
    pullbackTo e hX hXY (LashofRegularGerms.germ f) =
      LashofRegularGerms.germ (pullbackRepresentative e hX hXY f) := rfl

theorem pullbackTo_reparam (e : OpenPartialHomeomorph N M)
    (hX : X ⊆ e.source) (hXY : MapsTo e X Y)
    (f : LashofRegularGerms.Germ P M Q Y) (a : C(P',P)) :
    pullbackTo e hX hXY (LashofRegularGerms.reparam f a) =
      LashofRegularGerms.reparam (pullbackTo e hX hXY f) a := by
  induction f using Quotient.inductionOn with
  | h f =>
    apply Quotient.sound
    exact ⟨domain e f.domain,(pullbackRepresentative e hX hXY f).contains,
      le_rfl,le_rfl,fun _ _ => rfl⟩

def pullbackMap (e : OpenPartialHomeomorph N M)
    (hX : X ⊆ e.source) (hXY : MapsTo e X Y) :
    LashofRegularGermSSet.regular M Q Y ⟶ LashofRegularGermSSet.regular N Q X where
  app _ := ↾fun f => pullbackTo e hX hXY f
  naturality _ _ a := by
    ext f
    exact pullbackTo_reparam e hX hXY f (LashofRegularGermSSet.parameterMap a.unop)

/-- A chart and its actual inverse give inverse spatial-germ transports.
The smaller source is constructed, rather than postulating an inverse law. -/
theorem pullbackTo_symm (e : OpenPartialHomeomorph N M)
    (hX : X ⊆ e.source) (hY : Y ⊆ e.target)
    (hXY : MapsTo e X Y) (hYX : MapsTo e.symm Y X)
    (f : LashofRegularGerms.Germ P N Q X) :
    pullbackTo e hX hXY (pullbackTo e.symm hY hYX f) = f := by
  induction f using Quotient.inductionOn with
  | h f =>
    apply Quotient.sound
    let g := pullbackRepresentative e hX hXY (pullbackRepresentative e.symm hY hYX f)
    have hgf : g.domain ≤ f.domain := by
      intro x hx
      have h : e.symm (e x) ∈ f.domain := hx.2.2
      rwa [e.left_inv hx.1] at h
    refine ⟨g.domain,g.contains,le_rfl,hgf,?_⟩
    intro p x
    change f.family.eval (p,⟨e.symm (e x.val),_⟩) = f.family.eval (p,⟨x.val,_⟩)
    congr 1
    exact Prod.ext rfl (Subtype.ext (e.left_inv x.property.1))

/-- An actual isomorphism of the original regular germ simplicial sets,
valid for any spatial subsets related by the chart and its inverse. -/
def chartIso (e : OpenPartialHomeomorph N M)
    (hX : X ⊆ e.source) (hY : Y ⊆ e.target)
    (hXY : MapsTo e X Y) (hYX : MapsTo e.symm Y X) :
    LashofRegularGermSSet.regular M Q Y ≅ LashofRegularGermSSet.regular N Q X where
  hom := pullbackMap e hX hXY
  inv := pullbackMap e.symm hY hYX
  hom_inv_id := by
    ext n f
    exact pullbackTo_symm e.symm hY hX hYX hXY f
  inv_hom_id := by
    ext n f
    exact pullbackTo_symm e hX hY hXY hYX f

#print axioms pullbackRepresentative
#print axioms pullback_agrees
#print axioms pullbackTo_reparam
#print axioms pullbackMap
#print axioms pullbackTo_symm
#print axioms chartIso

end LashofRegularSourceChart
