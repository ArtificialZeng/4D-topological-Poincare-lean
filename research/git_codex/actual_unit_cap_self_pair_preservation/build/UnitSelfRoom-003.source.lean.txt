import UnitSelfPairTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapSelfPairPreservation
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalSameCapBoundaryFrame

theorem unitSelfCollarRoomTarget_holds : unitSelfCollarRoomTarget := by
  intro X _ _ _ _ cap hc c theta0 beta a U ha hU hpoint hsource hunique
  let B : Set ℂ := {z | |‖z‖-1|<a ∧ (z,beta)∈c.source}
  have hn : Continuous (fun z : ℂ=>|‖z‖-1|) := by fun_prop
  have hB : IsOpen B := (isOpen_lt hn continuous_const).inter
    (c.open_source.preimage (continuous_id.prodMk continuous_const))
  have htheta : (theta0 : ℂ)∈B :=
    ⟨by simpa only [Circle.norm_coe,sub_self,abs_zero] using ha,hsource⟩
  let K : Set ℂ := disk \ B
  have hD : IsCompact disk := isCompact_closedBall (0 : ℂ) 1
  have hK : IsCompact K := hD.inter_right hB.isClosed_compl
  have hclosed : IsClosed (cap '' K) :=
    (hK.image_of_continuousOn (hc.mono sdiff_subset)).isClosed
  have havoid : cap (theta0 : ℂ)∉cap '' K := by
    rintro ⟨z,⟨hzd,hzn⟩,hz⟩
    have he := hunique z hzd hz
    exact hzn (he.symm ▸ htheta)
  let U0 : Set X := U ∩ (cap '' K)ᶜ
  refine ⟨{
    U0 := U0
    open_U0 := hU.inter hclosed.isOpen_compl
    subset_U := inter_subset_left
    contains_anchor := ⟨hpoint,havoid⟩
    source_isolated := ?_ }⟩
  intro z hzd hz
  have hzB : z∈B := by
    by_contra hn
    exact hz.2 ⟨z,⟨hzd,hn⟩,rfl⟩
  exact hzB
end Poincare4D.ActualUnitCapSelfPairPreservation
#print axioms Poincare4D.ActualUnitCapSelfPairPreservation.unitSelfCollarRoomTarget_holds
