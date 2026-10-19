import Poincare4D.FiniteChildCollarAbsorption
import Poincare4D.FiniteKinkMarkedAttachment
import Mathlib.Topology.Homeomorph.Lemmas

/-! Actual collars and marked mapping-cylinder absorption on a whole finite
family of independently sized children. The target remains their disjoint
union; no equivalence to the connected attached parent is asserted. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteChildrenCollarAbsorption
open Set Topology ContinuousMap Function unitInterval
open DifferentialGeometry.Topology
open FiniteKinkMarkedAttachment (Trace Children childMark)
variable {ι:Type*} {count:ι→ℕ}

def distribute (count:ι→ℕ):Trace count×I≃ₜΣk:ι,FiniteKinkPorts.OuterTorus (count k)×I:=
  Homeomorph.sigmaProdDistrib

def familyCollar (sign:∀k,Fin (count k)→Bool):
    (Σk:ι,FiniteKinkPorts.OuterTorus (count k)×I)→Children sign:=
  fun p=>⟨p.1,FiniteChildOuterCollar.collar (sign p.1) p.2⟩

theorem continuous_familyCollar (sign:∀k,Fin (count k)→Bool):Continuous (familyCollar sign):=
  continuous_sigma fun k=>continuous_sigmaMk.comp (FiniteChildOuterCollar.isClosedEmbedding_collar (sign k)).continuous

theorem injective_familyCollar (sign:∀k,Fin (count k)→Bool):Injective (familyCollar sign):=by
  rintro ⟨k,p⟩ ⟨j,q⟩ h
  have hkj:k=j:=congrArg Sigma.fst h
  subst j
  exact congrArg (Sigma.mk k) ((FiniteChildOuterCollar.isClosedEmbedding_collar (sign k)).injective
    (eq_of_heq (Sigma.mk.inj h).2))

theorem isClosedEmbedding_familyCollar [Finite ι] (sign:∀k,Fin (count k)→Bool):
    IsClosedEmbedding (familyCollar sign):=
  (continuous_familyCollar sign).isClosedEmbedding (injective_familyCollar sign)

def productCollar (sign:∀k,Fin (count k)→Bool):C(Trace count×I,Children sign):=
  ⟨familyCollar sign ∘ distribute count,(continuous_familyCollar sign).comp (distribute count).continuous⟩

theorem isClosedEmbedding_productCollar [Finite ι] (sign:∀k,Fin (count k)→Bool):
    IsClosedEmbedding (productCollar sign):=
  (isClosedEmbedding_familyCollar sign).comp (distribute count).isClosedEmbedding

theorem productCollar_zero (sign:∀k,Fin (count k)→Bool) (a:Trace count):
    productCollar sign (a,0)=childMark sign a:=by
  change (⟨a.1,FiniteChildOuterCollar.collar (sign a.1) (a.2,0)⟩:Children sign)=_
  rw [FiniteChildOuterCollar.collar_zero]
  rfl

def outerBand (sign:∀k,Fin (count k)→Bool):Set (Children sign):=
  {p|p.2∈range (FiniteKinkPlumbing.outerOpenMap (sign p.1))}

theorem isOpen_outerBand (sign:∀k,Fin (count k)→Bool):IsOpen (outerBand sign):=
  isOpen_sigma_iff.mpr fun k=>(FiniteKinkPlumbing.isOpenEmbedding_outerOpenMap (sign k)).isOpen_range

theorem image_initial_strip (sign:∀k,Fin (count k)→Bool):
    productCollar sign '' {p|(p.2:ℝ)<1}=outerBand sign:=by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    change FiniteChildOuterCollar.collar (sign q.1.1) (q.1.2,q.2)∈
      range (FiniteKinkPlumbing.outerOpenMap (sign q.1.1))
    rw [←FiniteChildOuterCollar.image_initial_strip]
    exact ⟨(q.1.2,q.2),hq,rfl⟩
  · rcases p with ⟨k,p⟩
    intro hp
    change p∈range (FiniteKinkPlumbing.outerOpenMap (sign k)) at hp
    rw [←FiniteChildOuterCollar.image_initial_strip] at hp
    obtain ⟨⟨a,t⟩,ht,he⟩:=hp
    exact ⟨(⟨k,a⟩,t),ht,congrArg (Sigma.mk k) he⟩

theorem isOpen_image_initial_strip (sign:∀k,Fin (count k)→Bool):
    IsOpen (productCollar sign '' {p|(p.2:ℝ)<1}):=by
  rw [image_initial_strip]
  exact isOpen_outerBand sign

def outerMap (sign:∀k,Fin (count k)→Bool):C(Trace count,Children sign):=
  ⟨childMark sign,FiniteKinkMarkedAttachment.continuous_childMark sign⟩

theorem exists_absorption [Finite ι] (sign:∀k,Fin (count k)→Bool):
    ∃h:MappingCylinder (outerMap sign)≃ₜChildren sign,
      ∀p:Trace count×I,h (mappingCylinderProduct (outerMap sign) p)=
        productCollar sign (p.1,FiniteChildCollarAbsorption.inwardTime p.2):=by
  obtain ⟨h,_,hp⟩:=Collar.exists_attachment_homeomorph (outerMap sign)
    (ε:=1) (δ:=1) (a:=1/4) (by norm_num) (by norm_num) le_rfl
    (productCollar sign) (isClosedEmbedding_productCollar sign).isEmbedding
    (productCollar_zero sign) (isOpen_image_initial_strip sign)
  exact ⟨h,hp⟩

def absorption [Finite ι] (sign:∀k,Fin (count k)→Bool):MappingCylinder (outerMap sign)≃ₜChildren sign:=
  (exists_absorption sign).choose

theorem absorption_product [Finite ι] (sign:∀k,Fin (count k)→Bool) (p:Trace count×I):
    absorption sign (mappingCylinderProduct (outerMap sign) p)=
      productCollar sign (p.1,FiniteChildCollarAbsorption.inwardTime p.2):=
  (exists_absorption sign).choose_spec p

theorem absorption_free_end [Finite ι] (sign:∀k,Fin (count k)→Bool) (a:Trace count):
    absorption sign (mappingCylinderProduct (outerMap sign) (a,1))=childMark sign a:=by
  rw [absorption_product]
  have ht:FiniteChildCollarAbsorption.inwardTime 1=0:=Subtype.ext (by norm_num [FiniteChildCollarAbsorption.inwardTime])
  rw [ht,productCollar_zero]
end Poincare4D.FiniteChildrenCollarAbsorption
