import Poincare4D.FiniteChildOuterCollar
import DifferentialGeometry.Topology.Collar.Attachment

/-! Relative mapping-cylinder absorption from the constructed actual finite
child collar. The free end is exactly the original whole outer marking. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteChildCollarAbsorption
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open FiniteKinkPorts (OuterTorus)
variable {n:ℕ}

def outerMap (sign:Fin n→Bool):C(OuterTorus n,FiniteKinkPlumbing.Space sign):=
  ⟨FiniteKinkPlumbing.outerMark sign,(FiniteKinkPlumbing.isClosedEmbedding_outerMark sign).continuous⟩

def inwardTime (t:I):I:=⟨(1/4:ℝ)*(1-(t:ℝ)),by constructor <;> linarith [t.2.1,t.2.2]⟩

theorem exists_absorption (sign:Fin n→Bool):
    ∃h:MappingCylinder (outerMap sign)≃ₜFiniteKinkPlumbing.Space sign,
      ∀p:OuterTorus n×I,h (mappingCylinderProduct (outerMap sign) p)=
        FiniteChildOuterCollar.collar sign (p.1,inwardTime p.2):=by
  obtain ⟨h,_,hp⟩:=Collar.exists_attachment_homeomorph (outerMap sign)
    (ε:=1) (δ:=1) (a:=1/4) (by norm_num) (by norm_num) le_rfl
    (FiniteChildOuterCollar.productCollar sign)
    (FiniteChildOuterCollar.isClosedEmbedding_collar sign).isEmbedding
    (FiniteChildOuterCollar.collar_zero sign) (FiniteChildOuterCollar.isOpen_image_initial_strip sign)
  exact ⟨h,hp⟩

def absorption (sign:Fin n→Bool):MappingCylinder (outerMap sign)≃ₜFiniteKinkPlumbing.Space sign:=
  (exists_absorption sign).choose

theorem absorption_product (sign:Fin n→Bool) (p:OuterTorus n×I):
    absorption sign (mappingCylinderProduct (outerMap sign) p)=
      FiniteChildOuterCollar.collar sign (p.1,inwardTime p.2):=
  (exists_absorption sign).choose_spec p

theorem absorption_free_end (sign:Fin n→Bool) (p:OuterTorus n):
    absorption sign (mappingCylinderProduct (outerMap sign) (p,1))=FiniteKinkPlumbing.outerMark sign p:=by
  rw [absorption_product]
  have ht:inwardTime 1=0:=Subtype.ext (by norm_num [inwardTime])
  rw [ht,FiniteChildOuterCollar.collar_zero]
end Poincare4D.FiniteChildCollarAbsorption
