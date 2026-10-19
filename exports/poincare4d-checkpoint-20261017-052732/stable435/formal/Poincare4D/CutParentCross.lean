import Poincare4D.NormalizedCutCross
import Poincare4D.HalfOutsideCollar
import Mathlib.Topology.Homeomorph.Quotient

/-! Actual cut-open parent absorption. The actual half-outside collars are
transported with their entire inner torus unchanged, then absorbed by the
concrete physical long arms. No ball or framing comparison is assumed. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutParentCross
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing KinkyPlumbing
open ActualParentKirbyBridge ParentHalfOutsideCollar

def halfSigma : Arms ≃ₜ CutOutside where
  toFun p := ⟨p.1,halfCollarHomeomorph p.1 p.2⟩
  invFun p := ⟨p.1,(halfCollarHomeomorph p.1).symm p.2⟩
  left_inv p := by rcases p with ⟨b,p⟩; simp
  right_inv p := by rcases p with ⟨b,p⟩; simp
  continuous_toFun := continuous_sigma fun b =>
    continuous_sigmaMk.comp (halfCollarHomeomorph b).continuous
  continuous_invFun := continuous_sigma fun b =>
    continuous_sigmaMk.comp (halfCollarHomeomorph b).symm.continuous

@[simp] theorem halfSigma_port (a : Ports) :
    halfSigma (cylinderPorts a) = cutOutsidePorts a :=
  halfCollarHomeomorph_zero_sigma a

@[simp] theorem halfSigma_symm_port (a : Ports) :
    halfSigma.symm (cutOutsidePorts a) = cylinderPorts a := by
  rw [← halfSigma_port,Homeomorph.symm_apply_apply]

/-- The actual collar substitution, including the whole normal disk on
both gluing faces, rather than an abstract collar existence premise. -/
def collarSubstitution (negative : Bool) : NormalizedCutSpace negative ≃ₜ CutSpace negative :=
  Homeomorph.Quot.congr ((Homeomorph.refl (LocalPatch negative)).sumCongr halfSigma)
    (fun x y => by
      let e := (Homeomorph.refl (LocalPatch negative)).sumCongr halfSigma
      constructor
      · rintro ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
        · exact ⟨a,Or.inl ⟨rfl,congrArg Sum.inr (halfSigma_port a)⟩⟩
        · exact ⟨a,Or.inr ⟨rfl,congrArg Sum.inr (halfSigma_port a)⟩⟩
      · rintro ⟨a,⟨hx,hy⟩|⟨hx,hy⟩⟩
        · exact ⟨a,Or.inl ⟨e.injective hx,
            e.injective (hy.trans (congrArg Sum.inr (halfSigma_port a).symm))⟩⟩
        · exact ⟨a,Or.inr ⟨e.injective hx,
            e.injective (hy.trans (congrArg Sum.inr (halfSigma_port a).symm))⟩⟩)

@[simp] theorem collarSubstitution_local (negative : Bool) (p : LocalPatch negative) :
    collarSubstitution negative (adjunctionCell (localPorts negative) cylinderPorts p) =
      cutLocal negative p := rfl

@[simp] theorem collarSubstitution_arm (negative : Bool) (p : Arms) :
    collarSubstitution negative (adjunctionLower (i:=localPorts negative) cylinderPorts p) =
      cutLower negative (halfSigma p) := rfl

/-- The whole genuine cut parent is the extended physical crossing. -/
def cutCrossHomeomorph (negative : Bool) : CutSpace negative ≃ₜ ExtendedCross :=
  (collarSubstitution negative).symm.trans (normalizedHomeomorph negative)

@[simp] theorem cutCrossHomeomorph_local (negative : Bool) (p : LocalPatch negative) :
    cutCrossHomeomorph negative (cutLocal negative p) = localMap negative p := by
  change normalizedHomeomorph negative ((collarSubstitution negative).symm
    (collarSubstitution negative (adjunctionCell (localPorts negative) cylinderPorts p))) = _
  rw [Homeomorph.symm_apply_apply,normalizedHomeomorph_local]

@[simp] theorem cutCrossHomeomorph_collar (negative b : Bool) (p : Arm) :
    cutCrossHomeomorph negative (cutLower negative ⟨b,halfCollarHomeomorph b p⟩) =
      armChart negative ⟨b,p⟩ := by
  change normalizedHomeomorph negative ((collarSubstitution negative).symm
    (collarSubstitution negative (adjunctionLower (i:=localPorts negative) cylinderPorts ⟨b,p⟩))) = _
  rw [Homeomorph.symm_apply_apply,normalizedHomeomorph_arm]

theorem cutCrossHomeomorph_collar_coordinates (negative b : Bool) (p : Arm) :
    (cutCrossHomeomorph negative
      (cutLower negative ⟨b,halfCollarHomeomorph b p⟩) : Ambient) =
      if b then signedSwap negative ((1+3*(p.2:ℝ)) • (p.1.1:Plane),(p.1.2:Plane))
      else ((1+3*(p.2:ℝ)) • (p.1.1:Plane),(p.1.2:Plane)) := by
  rw [cutCrossHomeomorph_collar]
  rfl

end Poincare4D.CutParentCross
