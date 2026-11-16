import SBA5R4CompatShapes
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare4D.SBA5.R4
open SmoothStageLead ThreeStageSmoothAtlas
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open InteriorHalfSpace (E4)
variable {n : ℕ} {sign : Fin n → Bool}

def literalOuterCoordinates (η α : ℝ) (hη : η < 1/16) (e : SBase.Chart sign)
    (he : SBase.Formula sign (SBase.outerDomain η) (SBase.outerCoord n α) (SBase.OutsideRep sign) e) :
    SBase.OutsideCoordinates sign e where
  F := SBase.outerF n α
  G := SBase.outerG n α
  inverse u hu := he.2.1 u (he.1 ▸ hu)
  forward o ho := by
    have hi : ∀ u ∈ e.target, SBase.OutsideRep sign (SBase.outerF n α u.val) (e.symm u) :=
      fun u hu => he.2.1 u (he.1 ▸ hu)
    rw [SBase.outside_inverse_info sign e _ hi o ho]
    exact (SBase.outerG_F η α hη ⟨e (FiniteKinkPlumbing.outsideInclusion sign o),he.1 ▸ e.map_source ho⟩).symm
  smooth_inverse y _ _ := by
    have hc := contDiff_expI
    unfold SBase.outerF
    fun_prop
  smooth_forward o ho := by
    have hi : ∀ u ∈ e.target, SBase.OutsideRep sign (SBase.outerF n α u.val) (e.symm u) :=
      fun u hu => he.2.1 u (he.1 ▸ hu)
    let u : SBase.outerDomain η := ⟨e (FiniteKinkPlumbing.outsideInclusion sign o),he.1 ▸ e.map_source ho⟩
    have hc := SBase.outside_inverse_info sign e _ hi o ho
    change SBase.outsideCoords o = SBase.outerF n α u.val.val at hc
    have hr : 0 < FiniteKinkPorts.outerRadius n-u.val.val 0 := by linarith [u.property.1,SBase.radius_ge_four n]
    have hz : (SBase.outsideCoords o).1 ≠ 0 := by rw [hc]; exact smul_ne_zero hr.ne' (Circle.coe_ne_zero _)
    have hs : (SBase.outsideCoords o).1*(Circle.exp (-α) : ℂ) ∈ Complex.slitPlane := by
      rw [hc]
      exact SBase.polar_slit hr (by simpa using u.property.2.1)
    have hn : ContDiffAt ℝ ∞ (fun z : Ambient => ‖z.1‖) (SBase.outsideCoords o) := (contDiffAt_norm ℝ hz).comp _ contDiffAt_fst
    have ha : ContDiffAt ℝ ∞ (fun z : Ambient => argNear α z.1) (SBase.outsideCoords o) := (cda_argAt α hs).comp _ contDiffAt_fst
    apply (contDiffAt_piLp 2).mpr
    intro i
    fin_cases i
    · exact contDiffAt_const.sub hn
    · exact ha.sub contDiffAt_const
    · exact Complex.reCLM.contDiff.contDiffAt.comp _ contDiffAt_snd
    · exact Complex.imCLM.contDiff.contDiffAt.comp _ contDiffAt_snd

theorem outside_coordinates_plumbing_disjoint (c e : SBase.Chart sign) (A : SBase.OutsideCoordinates sign c)
    (k : Fin n) (σ η α β : ℝ)
    (he : SBase.Formula sign (SBase.plumbingDomain σ η) (SBase.plumbingCoord α β) (SBase.LocalRep sign k) e) :
    Disjoint c.source e.source := by
  apply disjoint_left.mpr
  intro x hx hxe
  obtain ⟨o,_,hxo⟩ := A.inverse (c x) (c.map_source hx)
  rw [c.left_inv hx] at hxo
  let u : SBase.plumbingDomain σ η := ⟨e x,he.1 ▸ e.map_source hxe⟩
  obtain ⟨p,hp,hxp⟩ := he.2.1 (e x) u.property
  rw [e.left_inv hxe] at hxp
  have h1 : ‖(KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius) p).1‖ < portRadius := by
    rw [hp,(SBase.plumbingCoord_norms σ η α β u).1]
    exact u.property.2.2.2.2.2.1
  have h2 : ‖(KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius) p).2‖ < portRadius := by
    rw [hp,(SBase.plumbingCoord_norms σ η α β u).2]
    exact u.property.2.2.2.2.2.2.2
  exact cell_ne_lower sign k p h1 h2 o (hxp.symm.trans hxo)

theorem outside_coordinates_compat_shape (c e : SBase.Chart sign) (A : SBase.OutsideCoordinates sign c)
    (hface : ∀ o : FiniteKinkPorts.Outside n, FiniteKinkPlumbing.outsideInclusion sign o ∈ c.source →
      ‖(o.1 : ℂ)‖ < FiniteKinkPorts.outerRadius n) (he : R2.A1Shape sign e) : Compat c e := by
  rcases he with ⟨d,φ,η,hη,hηs,hN⟩ | ⟨k,σ,α,β,η,hη,hP⟩ |
    ⟨α,η,hη,hηs,hO⟩ | ⟨α,β,η,hη,hηs,hR⟩ | ⟨b,d,φ,η,hη,hηs,hPort⟩
  · exact SBase.outside_coordinates_compat sign A (SBase.normalOutsideCoordinates sign d φ η hηs e hN.1 hN.2.1)
  · exact compat_of_disjoint (outside_coordinates_plumbing_disjoint c e A k σ η α β hP)
  · exact SBase.outside_coordinates_compat sign A (literalOuterCoordinates η α hηs e hO)
  · exact (R3.rim_formula_compat_face sign η α β hηs e hR c A hface).symm
  · exact (SBase.port_outside_compat sign b (literalPortCoordinates b d φ η hηs e hPort) A).symm
end Poincare4D.SBA5.R4
