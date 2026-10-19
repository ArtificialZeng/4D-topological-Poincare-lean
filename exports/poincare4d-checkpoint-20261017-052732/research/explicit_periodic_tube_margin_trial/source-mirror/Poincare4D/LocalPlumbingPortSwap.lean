import Poincare4D.GlobalPlumbingBoundaryDefs

/-! The signed physical interchange induces a genuine self-homeomorphism
of the actual closed local plumbing quotient. It exchanges its two ports
without changing either of the port's original torus parameters. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.LocalPlumbingPortSwap
open Set Metric Topology Function GlobalSelfPlumbing

theorem signedSwap_mem_closedCross (negative:Bool) (r R:ℝ) (z:KinkyPlumbing.Ambient)
    (hz:z∈KinkyPlumbing.closedCrossSet r R):
    KinkyPlumbing.signedSwap negative z∈KinkyPlumbing.closedCrossSet r R:=by
  rcases hz with hz|hz
  · exact Or.inr ⟨by simpa using hz.2,by simpa using hz.1⟩
  · exact Or.inl ⟨by simpa using hz.2,by simpa using hz.1⟩

def closedCrossSwap (negative:Bool) (r R:ℝ):
    KinkyPlumbing.closedCrossSet r R ≃ₜ KinkyPlumbing.closedCrossSet r R where
  toFun z:=⟨KinkyPlumbing.signedSwap negative z,signedSwap_mem_closedCross negative r R z z.2⟩
  invFun z:=⟨KinkyPlumbing.signedSwap negative z,signedSwap_mem_closedCross negative r R z z.2⟩
  left_inv z:=Subtype.ext (KinkyPlumbing.signedSwap_involutive negative z)
  right_inv z:=Subtype.ext (KinkyPlumbing.signedSwap_involutive negative z)
  continuous_toFun:=((KinkyPlumbing.signedSwap negative).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun:=((KinkyPlumbing.signedSwap negative).continuous.comp continuous_subtype_val).subtype_mk _

def localPortSwap (negative:Bool):LocalPatch negative≃ₜLocalPatch negative:=
  (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num :normalRadius≤portRadius)).trans
    ((closedCrossSwap negative normalRadius portRadius).trans
      (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num :normalRadius≤portRadius)).symm)

theorem localPortSwap_realization (negative:Bool) (q:LocalPatch negative):
    KinkyPlumbing.closedRealization negative (by norm_num :normalRadius≤portRadius) (localPortSwap negative q)=
      KinkyPlumbing.signedSwap negative (KinkyPlumbing.closedRealization negative (by norm_num) q):=by
  change ((KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num :normalRadius≤portRadius))
    ((KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num :normalRadius≤portRadius)).symm
      (closedCrossSwap negative normalRadius portRadius
        (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num) q))):KinkyPlumbing.Ambient)=_
  rw [Homeomorph.apply_symm_apply]
  rfl

theorem localPortSwap_involutive (negative:Bool):Function.Involutive (localPortSwap negative):=by
  intro q
  apply GlobalPlumbingCore.injective_closedRealization negative
  rw [localPortSwap_realization,localPortSwap_realization,KinkyPlumbing.signedSwap_involutive]

theorem localPortSwap_ports (negative b:Bool) (p:Torus):
    localPortSwap negative (localPorts negative (b,p))=localPorts negative (!b,p):=by
  apply GlobalPlumbingCore.injective_closedRealization negative
  rw [localPortSwap_realization,GlobalPlumbingCore.localPorts_realization,GlobalPlumbingCore.localPorts_realization]
  cases b
  · rfl
  · exact KinkyPlumbing.signedSwap_involutive negative _

theorem localPortSwap_mem_localGood_iff (negative:Bool) (q:LocalPatch negative):
    localPortSwap negative q∈GlobalPlumbingInterior.localGood negative ↔
      q∈GlobalPlumbingInterior.localGood negative:=by
  change _<normalRadius ∨ _<normalRadius ↔ _<normalRadius ∨ _<normalRadius
  rw [localPortSwap_realization]
  simp only [KinkyPlumbing.signedSwap_apply,KinkyPlumbing.norm_planeTwist]
  exact or_comm

theorem localPortSwap_mem_localBoundary_iff (negative:Bool) (q:LocalPatch negative):
    localPortSwap negative q∈GlobalPlumbingBoundaryDefs.localBoundary negative ↔
      q∈GlobalPlumbingBoundaryDefs.localBoundary negative:=
  not_congr (localPortSwap_mem_localGood_iff negative q)


theorem localPortSwap_axis (negative b:Bool) (z:GlobalPlumbingCore.SmallDisk):
    localPortSwap negative (GlobalPlumbingCore.localAxis negative b z)=
      GlobalPlumbingCore.localAxis negative (!b) z:=by
  apply GlobalPlumbingCore.injective_closedRealization negative
  rw [localPortSwap_realization,GlobalPlumbingCore.localAxis_realization,GlobalPlumbingCore.localAxis_realization]
  cases b
  · rfl
  · exact KinkyPlumbing.signedSwap_involutive negative _

theorem localPortSwap_mem_localAxes_iff (negative:Bool) (q:LocalPatch negative):
    localPortSwap negative q∈GlobalPlumbingCore.localAxes negative ↔
      q∈GlobalPlumbingCore.localAxes negative:=by
  change _=0 ∨ _=0 ↔ _=0 ∨ _=0
  rw [localPortSwap_realization]
  have hz (z:Plane):KinkyPlumbing.planeTwist negative z=0 ↔ z=0:=by
    constructor
    · intro h
      apply (KinkyPlumbing.planeTwist negative).injective
      simpa only [map_zero] using h
    · rintro rfl
      exact map_zero _
  simp only [KinkyPlumbing.signedSwap_apply,hz]
  exact or_comm

theorem preimage_localBoundary (negative:Bool):
    localPortSwap negative ⁻¹' GlobalPlumbingBoundaryDefs.localBoundary negative=
      GlobalPlumbingBoundaryDefs.localBoundary negative:=by
  ext q
  exact localPortSwap_mem_localBoundary_iff negative q

theorem preimage_localAxes (negative:Bool):
    localPortSwap negative ⁻¹' GlobalPlumbingCore.localAxes negative=
      GlobalPlumbingCore.localAxes negative:=by
  ext q
  exact localPortSwap_mem_localAxes_iff negative q
end Poincare4D.LocalPlumbingPortSwap
