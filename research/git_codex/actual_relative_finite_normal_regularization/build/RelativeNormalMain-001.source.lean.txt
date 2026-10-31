import RelativeNormalFinite

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRelativeFiniteNormalRegularization
open Set Function Filter Metric Topology
open scoped ContDiff Manifold

theorem relativeFiniteNormalRegularizationTarget_holds :
    relativeFiniteNormalRegularizationTarget := by
  intro h0 beta hh hb hbeta K hK hprotected epsilon hepsilon
  obtain ⟨v,hv,hreg⟩ := exists_small_regular_parameter h0 beta hh hb K hprotected epsilon hepsilon
  have hs := perturbation_smooth h0 beta hh hb v
  refine ⟨v,hv,hs,?_,?_,?_,?_⟩
  · intro z hz
    exact perturbation_protected h0 beta v z hz
  · intro z
    have hd := perturbation_uniform_distance h0 beta hbeta v z
    exact ⟨hd,hd.trans_lt hv⟩
  · intro z hzK hz
    exact derivative_det_ne_zero _ (hreg z hzK hz)
  · exact compact_zero_finite (fieldPerturbation h0 beta v) hs K hK hreg

end Poincare4D.ActualRelativeFiniteNormalRegularization
#print axioms Poincare4D.ActualRelativeFiniteNormalRegularization.relativeFiniteNormalRegularizationTarget_holds
