import PolarLocalIFT

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitBoundaryPolarRoom
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm

lemma baseline_norm (theta0 : Circle) (u v : ℝ) (hv : |v|<1/2) :
    ‖(theta0 : ℂ)*Complex.exp (Complex.I*((u : ℂ)-1/2))*(1-(v : ℂ))‖=1-v := by
  have hp : 0≤1-v := by have h := (abs_lt.mp hv).2; linarith
  have hn : ‖Complex.exp (Complex.I*((u : ℂ)-1/2))‖=1 := by
    simp [Complex.norm_exp]
  have hr : (1-(v : ℂ))=((1-v : ℝ) : ℂ) := by push_cast;rfl
  rw [norm_mul,norm_mul,Circle.norm_coe,hn,one_mul,one_mul,hr]
  exact Complex.norm_of_nonneg hp

lemma unitBoundaryPolarRoomTarget_holds : unitBoundaryPolarRoomTarget := by
  intro X _ _ _ _ cap c theta0 beta a U ha hc hU hU0 hcollar
  let V := c.source ∩ c ⁻¹' U
  have hV : IsOpen V := c.toOpenPartialHomeomorph.isOpen_inter_preimage hU
  have hV0 : ((theta0 : ℂ),beta)∈V := ⟨hc,hU0⟩
  obtain ⟨P,hP0,hP,hPV,hclock⟩ := polar_partial_room theta0 beta a ha V hV hV0
  let C := P.trans c
  have hC0 : nativeCenter∈C.source := by
    change nativeCenter∈P.source ∧ P nativeCenter∈c.source
    refine ⟨hP0,?_⟩
    rw [hP,polar_center]
    exact hc
  have hformula : ∀ q,C q=c (polarParam theta0 beta q) := by
    intro q
    change c (P q)=c (polarParam theta0 beta q)
    rw [hP]
  have hsource : ∀ q∈C.source,P q∈V := fun q hq => hPV q hq.1
  have hvalue : ∀ q∈C.source,C q∈U := by
    intro q hq
    exact (hsource q hq).2
  have htarget : C.target⊆U := by
    intro x hx
    have h := hvalue (C.symm x) (C.toOpenPartialHomeomorph.map_target hx)
    have heq : C (C.symm x)=x := C.toOpenPartialHomeomorph.right_inv hx
    rwa [heq] at h
  refine ⟨{ polar := P
            polar_formula := hP
            chart := C
            chart_eq := rfl
            center_source := hC0
            center_coordinates := by rw [hP,polar_center]
            center_value := ?_
            source_coordinates := ?_
            formula := hformula
            source_clock := fun q hq => hclock q hq.1
            target_in := htarget
            source_values := hvalue
            baseline := ?_
            prescribed_ray := ?_ }⟩
  · rw [hformula,polar_center]
    exact (hcollar theta0 (by simpa using ha)).symm
  · intro q hq
    rw [← hP]
    exact (hsource q hq).1
  · intro u v huv
    have hv := hclock ![u,0,v,0] huv.1
    have hva : |v|<a/2 := (lt_min_iff.mp hv).1
    have hvhalf : |v|<1/2 := (lt_min_iff.mp hv).2
    have ha' : |v|<a := by linarith
    have hn := baseline_norm theta0 u v hvhalf
    have hcollar' := hcollar
      ((theta0 : ℂ)*Complex.exp (Complex.I*((u : ℂ)-1/2))*(1-(v : ℂ))) (by
        rw [hn]
        simpa only [sub_sub_cancel_left,abs_neg] using ha')
    rw [hformula]
    simpa [polarParam] using hcollar'.symm
  · intro u r _
    rw [hformula]
    simp [polarParam]
end Poincare4D.ActualUnitBoundaryPolarRoom
#print axioms Poincare4D.ActualUnitBoundaryPolarRoom.unitBoundaryPolarRoomTarget_holds
