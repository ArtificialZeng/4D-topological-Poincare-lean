import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorLocalCutSquare
import Poincare4D.StandardJoiningCylinder
import DifferentialGeometry.Topology.Attachment.Homeomorph

/-! The actual cut local piece and the two ENTIRE original child disks,
glued along their specified upper semicircles, form one complete disk.
No classification of surfaces is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorCentralCompression
open Set Metric Topology
open DifferentialGeometry.Topology
open GeneratorAnnulusCut GeneratorLocalCutSquare GeneratorCapSquare
variable {r : ℝ}

abbrev Caps := Bool×GeneratorRadiusChange.HandleDisk
abbrev Seams := Bool×unitInterval

def localAttach (negative : Bool) (hr0 : 0<r) (hr : r<ExplicitProtectedTube.radius negative)
    (a : Seams) : LocalKept negative hr := localSeam negative hr0 hr a.1 a.2

def capAttach (a : Seams) : Caps := (a.1,capUpper a.2)

abbrev Central (negative : Bool) (hr0 : 0<r) (hr : r<ExplicitProtectedTube.radius negative) :=
  AdjunctionSpace (localAttach negative hr0 hr) capAttach

def capCoordinates : Caps≃ₜStandardJoiningCylinder.Feet unitInterval :=
  (Homeomorph.refl Bool).prodCongr (capSquare.trans (Homeomorph.prodComm _ _))

theorem capCoordinates_attach (a : Seams) : capCoordinates (capAttach a)=StandardJoiningCylinder.footAttachment unitInterval a := by
  apply Prod.ext
  · rfl
  · change (capSquare (capUpper a.2)).swap=(1,a.2)
    rw [capSquare_upper]
    rfl

/-- Both original caps, including their whole interiors and all original
upper-half-circle parameters, are retained by the same homeomorphism. -/
def centralHomeomorph (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    Central negative hr0 hr ≃ₜ StandardJoiningCylinder.LongCylinder unitInterval :=
  (adjunctionHomeomorph (localAttach negative hr0 hr) capAttach
    (StandardJoiningCylinder.endInclusion unitInterval) (StandardJoiningCylinder.footAttachment unitInterval)
    (Equiv.refl Seams) (localSquare negative hr0 hr hstrip) capCoordinates
    (fun a=>localSquare_seam negative hr0 hr hstrip a.1 a.2) capCoordinates_attach).trans
      (StandardJoiningCylinder.homeomorph unitInterval)

theorem centralHomeomorph_local (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (p : LocalKept negative hr) :
    centralHomeomorph negative hr0 hr hstrip (adjunctionCell (localAttach negative hr0 hr) capAttach p)=
      StandardJoiningCylinder.tubeMap unitInterval (localSquare negative hr0 hr hstrip p) := rfl

theorem centralHomeomorph_cap (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (p : Caps) :
    centralHomeomorph negative hr0 hr hstrip (adjunctionLower (i:=localAttach negative hr0 hr) capAttach p)=
      StandardJoiningCylinder.feetMap unitInterval (capCoordinates p) := rfl

/-- The central actual quotient is a full square, rather than just an
embedded open chart or a pair of cap germs. -/
def centralSquare (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    Central negative hr0 hr ≃ₜ (unitInterval×unitInterval) :=
  (centralHomeomorph negative hr0 hr hstrip).trans
    ((show Icc (0:ℝ) 3≃ₜunitInterval from {
      toFun := fun t=>⟨(t:ℝ)/3,by constructor <;> linarith [t.property.1,t.property.2]⟩
      invFun := fun t=>⟨3*(t:ℝ),by constructor <;> linarith [t.property.1,t.property.2]⟩
      left_inv := by intro t; apply Subtype.ext; dsimp; ring
      right_inv := by intro t; apply Subtype.ext; dsimp; ring
      continuous_toFun := by apply Continuous.subtype_mk; fun_prop
      continuous_invFun := by apply Continuous.subtype_mk; fun_prop }).prodCongr (Homeomorph.refl unitInterval))

end Poincare4D.CoreFramedTubeBridge.GeneratorCentralCompression
