import IdealHandleTargets

set_option autoImplicit false

open Set
open Poincare4D.BingShrinking.Whitehead (Ambient)

namespace Poincare4D.IdealHandleModel

#check @AddCircle.openPartialHomeomorphCoe
#check @AddCircle.partialHomeomorphCoe
#check AddCircle.openPartialHomeomorphCoe_source
#check AddCircle.openPartialHomeomorphCoe_apply
#check AddCircle.coe_openPartialHomeomorphCoe
#check Real.Angle.coe_toReal
#check Real.Angle.toReal
#check Real.Angle.coe_toReal
#check Real.two_pi_pos
#check OpenPartialHomeomorph.prod
#check OpenPartialHomeomorph.prod_source
#check OpenPartialHomeomorph.prod_apply
#check OpenPartialHomeomorph.trans
#check OpenPartialHomeomorph.trans_source
#check Homeomorph.toOpenPartialHomeomorph_source
#check Homeomorph.toOpenPartialHomeomorph
#check Homeomorph.prodAssoc
#check Complex.equivRealProdCLM
#check Complex.equivRealProdCLM.symm
#check ContinuousLinearEquiv.toHomeomorph
#check Homeomorph.prodCongr
#check Homeomorph.refl
#check IsOpenMap.secondCountableTopology
#check QuotientAddGroup.isOpenMap_coe
#check QuotientAddGroup.mk_surjective
#check Real.Angle

example : SecondCountableTopology (Real.Angle × ℝ × ℂ) := by infer_instance

example : SecondCountableTopology Real.Angle := by
  unfold Real.Angle
  infer_instance

end Poincare4D.IdealHandleModel
