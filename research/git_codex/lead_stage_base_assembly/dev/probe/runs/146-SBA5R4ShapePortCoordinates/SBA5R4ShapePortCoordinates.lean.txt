import SBA5R4ShapePortRep
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare4D.SBA5.R4
open SmoothStageLead ThreeStageSmoothAtlas
open GlobalSelfPlumbing (Ambient normalRadius)
open InteriorHalfSpace (E4)
variable {n : ℕ} {sign : Fin n → Bool}

def literalPortCoordinates (a : FiniteKinkPorts.Label n) (c : ℂ) (θ η : ℝ) (hη : η < normalRadius)
    (e : SBase.Chart sign)
    (he : SBase.Formula sign (SBase.portDomain a c η) (SBase.normalCoord θ) (SBase.PortRep sign a) e) :
    SBase.FullPortCoordinates sign a e where
  F := SBase.normalF θ
  G := SBase.normalG θ
  inverse := port_formula_full_inverse a c θ η hη e he
  forward p hp := by
    have hi := port_formula_full_inverse a c θ η hη e he
    have hu := e.map_source hp
    have ht : e (SBase.fullPortMap sign a p) ∈ SBase.portDomain a c η := he.1 ▸ hu
    rw [SBase.fullPort_inverse_info sign a e (SBase.normalF θ) hi p hp]
    exact (SBase.polar_normal_inverse θ η hη _ ht.1 ht.2.2.2.2).symm
  smooth_inverse y _ _ := by
    have hs := contDiff_expI
    unfold SBase.normalF
    fun_prop
  smooth_forward p hp := by
    have hi := port_formula_full_inverse a c θ η hη e he
    let u : SBase.portDomain a c η := ⟨e (SBase.fullPortMap sign a p),he.1 ▸ e.map_source hp⟩
    have heval : p.val = SBase.normalF θ u.val.val := SBase.fullPort_inverse_info sign a e _ hi p hp
    have hr : 0 < normalRadius-u.val.val 0 := sub_pos.mpr (u.property.1.trans hη)
    have hz : p.val.2 ≠ 0 := by rw [heval]; exact smul_ne_zero hr.ne' (Circle.coe_ne_zero _)
    have hs : p.val.2*(Circle.exp (-θ) : ℂ) ∈ Complex.slitPlane := by
      rw [heval]
      exact SBase.polar_slit hr (by simpa using u.property.2.2.2.2)
    have hn : ContDiffAt ℝ ∞ (fun z : Ambient => ‖z.2‖) p.val := (contDiffAt_norm ℝ hz).comp _ contDiffAt_snd
    have ha : ContDiffAt ℝ ∞ (fun z : Ambient => argNear θ z.2) p.val := (cda_argAt θ hs).comp _ contDiffAt_snd
    apply (contDiffAt_piLp 2).mpr
    intro i
    fin_cases i
    · exact contDiffAt_const.sub hn
    · exact Complex.reCLM.contDiff.contDiffAt.comp _ contDiffAt_fst
    · exact Complex.imCLM.contDiff.contDiffAt.comp _ contDiffAt_fst
    · exact ha.sub contDiffAt_const
end Poincare4D.SBA5.R4
