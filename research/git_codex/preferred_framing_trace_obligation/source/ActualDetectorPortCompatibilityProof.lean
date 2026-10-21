import ActualDetectorSeam

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.PreferredFramingTraceObligation
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing FramingInvariant unitInterval

theorem rimBase_ne_zero (p : PortRim) : (p.1 : Plane) ≠ 0 := by
  intro h
  have hn := mem_sphere_zero_iff_norm.mp p.1.property
  rw [h,norm_zero] at hn
  norm_num [portRadius] at hn

theorem rimNormal_ne_zero (p : PortRim) : (p.2 : Plane) ≠ 0 := by
  intro h
  have hn := mem_sphere_zero_iff_norm.mp p.2.property
  rw [h,norm_zero] at hn
  norm_num [normalRadius] at hn

def rimBasePhase (p : PortRim) : Circle := phase (p.1 : Plane) (rimBase_ne_zero p)
def rimNormalPhase (p : PortRim) : Circle := phase (p.2 : Plane) (rimNormal_ne_zero p)

theorem rimBase_scaled (p : PortRim) :
    (portRadius : ℂ) * (rimBasePhase p : Plane) = (p.1 : Plane) := by
  change (portRadius : ℂ) * ((p.1 : Plane)/(‖(p.1 : Plane)‖ : ℂ)) = _
  rw [mem_sphere_zero_iff_norm.mp p.1.property]
  exact mul_div_cancel₀ _ (by norm_num [portRadius])

theorem phase_planeTwist (s : Bool) (z : Plane) (hz : z ≠ 0) :
    phase (KinkyPlumbing.planeTwist s z)
      (fun h => hz ((KinkyPlumbing.planeTwist s).injective (by simpa using h))) =
      (phase z hz) ^ signExponent s := by
  cases s
  · simp [KinkyPlumbing.planeTwist,signExponent]
  · apply Subtype.ext
    change starRingEnd ℂ z / (‖starRingEnd ℂ z‖ : ℂ) =
      ((phase z hz) ^ (-1 : ℤ) : Circle)
    rw [zpow_neg_one,Circle.coe_inv_eq_conj]
    simp [phase_coe]

theorem planeTwist_phase (s : Bool) (c : Circle) :
    KinkyPlumbing.planeTwist s (c : Plane) = ((c ^ signExponent s : Circle) : Plane) := by
  cases s
  · simp [signExponent,KinkyPlumbing.planeTwist]
  · change (starRingEnd ℂ) (c : Plane) = ((c ^ (-1 : ℤ) : Circle) : Plane)
    rw [zpow_neg_one,Circle.coe_inv_eq_conj]

theorem localPhysical_leftPort (s : Bool) (p : PortRim) :
    localPhysical s (localPortRim s false p) = ((p.1 : Plane),(p.2 : Plane)) := rfl

theorem localPhysical_rightPort (s : Bool) (p : PortRim) :
    localPhysical s (localPortRim s true p) =
      (KinkyPlumbing.planeTwist s (p.2 : Plane),KinkyPlumbing.planeTwist s (p.1 : Plane)) := rfl

theorem localClock_leftPort (s : Bool) (p : PortRim) :
    localClock s (localPortRim s false p) = 0 := by
  apply Subtype.ext
  change (portRadius-‖(localPhysical s (localPortRim s false p)).1‖+
    ‖(localPhysical s (localPortRim s false p)).2‖-normalRadius)/(2*(portRadius-normalRadius)) = 0
  rw [localPhysical_leftPort]
  simp [mem_sphere_zero_iff_norm.mp p.1.property,mem_sphere_zero_iff_norm.mp p.2.property]

theorem localClock_rightPort (s : Bool) (p : PortRim) :
    localClock s (localPortRim s true p) = 1 := by
  apply Subtype.ext
  change (portRadius-‖(localPhysical s (localPortRim s true p)).1‖+
    ‖(localPhysical s (localPortRim s true p)).2‖-normalRadius)/(2*(portRadius-normalRadius)) = 1
  rw [localPhysical_rightPort]
  norm_num [KinkyPlumbing.norm_planeTwist,mem_sphere_zero_iff_norm.mp p.1.property,
    mem_sphere_zero_iff_norm.mp p.2.property,normalRadius,portRadius]

theorem localFirstPhase_leftPort (s : Bool) (p : PortRim) :
    localFirstPhase s (localPortRim s false p) = rimBasePhase p := rfl

theorem localSecondPhase_leftPort (s : Bool) (p : PortRim) :
    localSecondPhase s (localPortRim s false p) = rimNormalPhase p := rfl

theorem localFirstPhase_rightPort (s : Bool) (p : PortRim) :
    localFirstPhase s (localPortRim s true p) = (rimNormalPhase p)^signExponent s :=
  phase_planeTwist s (p.2 : Plane) (rimNormal_ne_zero p)

theorem localSecondPhase_rightPort (s : Bool) (p : PortRim) :
    localSecondPhase s (localPortRim s true p) = (rimBasePhase p)^signExponent s :=
  phase_planeTwist s (p.1 : Plane) (rimBase_ne_zero p)

theorem phaseCoordinate_zero : FiniteOuterTorusTwist.phaseCoordinate 0 = 1 := by
  simp [FiniteOuterTorusTwist.phaseCoordinate,AddCircle.homeomorphCircle_apply]

theorem phaseCoordinate_half : FiniteOuterTorusTwist.phaseCoordinate ((1/2 : ℝ) : loopCircle) = -1 := by
  rw [FiniteOuterTorusTwist.phaseCoordinate,AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_apply_mk]
  apply Subtype.ext
  change ((Circle.exp (2*Real.pi/(1:ℝ)*(1/2:ℝ)) : Circle) : ℂ) = -1
  have h : 2*Real.pi/(1:ℝ)*(1/2:ℝ) = Real.pi := by ring
  rw [h,Circle.coe_exp,Complex.exp_pi_mul_I]

theorem bridgeValue_leftPort (s : Bool) (p : PortRim) :
    bridgeValue s (localPortRim s false p) = 2 + (p.1 : Plane) := by
  have ht : ((localClock s (localPortRim s false p) : I) : ℝ) = 0 :=
    congrArg Subtype.val (localClock_leftPort s p)
  have hm : bridgeMain s (localPortRim s false p) = 2 := by
    change (2 : ℂ) * (FiniteOuterTorusTwist.phaseCoordinate
      ((((localClock s (localPortRim s false p) : I) : ℝ)/2 : ℝ) : loopCircle) : Circle) = 2
    rw [ht]
    simp [phaseCoordinate_zero]
  have hp : bridgePerturbation s (localPortRim s false p) = (p.1 : Plane) := by
    change (portRadius : ℂ) *
      ((((1-((localClock s (localPortRim s false p) : I) : ℝ) : ℝ) : ℂ) *
          (localFirstPhase s (localPortRim s false p) : Circle)) +
        ((((localClock s (localPortRim s false p) : I) : ℝ) : ℂ) *
          KinkyPlumbing.planeTwist s (localSecondPhase s (localPortRim s false p) : Circle))) = _
    rw [ht]
    simpa only [sub_zero,Complex.ofReal_one,one_mul,Complex.ofReal_zero,zero_mul,add_zero,
      localFirstPhase_leftPort] using rimBase_scaled p
  exact congrArg₂ (· + ·) hm hp

theorem bridgeValue_rightPort (s : Bool) (p : PortRim) :
    bridgeValue s (localPortRim s true p) = -2 + (p.1 : Plane) := by
  have ht : ((localClock s (localPortRim s true p) : I) : ℝ) = 1 :=
    congrArg Subtype.val (localClock_rightPort s p)
  have hm : bridgeMain s (localPortRim s true p) = -2 := by
    change (2 : ℂ) * (FiniteOuterTorusTwist.phaseCoordinate
      ((((localClock s (localPortRim s true p) : I) : ℝ)/2 : ℝ) : loopCircle) : Circle) = -2
    rw [ht,phaseCoordinate_half]
    simp
  have hp : bridgePerturbation s (localPortRim s true p) = (p.1 : Plane) := by
    change (portRadius : ℂ) *
      ((((1-((localClock s (localPortRim s true p) : I) : ℝ) : ℝ) : ℂ) *
          (localFirstPhase s (localPortRim s true p) : Circle)) +
        ((((localClock s (localPortRim s true p) : I) : ℝ) : ℂ) *
          KinkyPlumbing.planeTwist s (localSecondPhase s (localPortRim s true p) : Circle))) = _
    rw [ht]
    simp only [sub_self,Complex.ofReal_zero,zero_mul,Complex.ofReal_one,one_mul,zero_add,
      localSecondPhase_rightPort]
    rw [planeTwist_phase]
    have hpow : ((rimBasePhase p)^signExponent s)^signExponent s = rimBasePhase p := by
      cases s <;> simp [signExponent]
    rw [hpow,rimBase_scaled]
  exact congrArg₂ (· + ·) hm hp

def rimOtherPhase (b : Bool) (p : PortRim) : Circle :=
  basePortPhase ((0 : Fin 1),!b)
    (FiniteKinkPorts.outsidePort ⟨((0 : Fin 1),b),rimParameter p⟩).1

theorem basePortPhase_samePort (b : Bool) (p : PortRim) :
    basePortPhase ((0 : Fin 1),b)
      (FiniteKinkPorts.outsidePort ⟨((0 : Fin 1),b),rimParameter p⟩).1 = rimBasePhase p := by
  apply Subtype.ext
  change ((FiniteKinkPorts.center ((0 : Fin 1),b)+(p.1 : Plane))-
      FiniteKinkPorts.center ((0 : Fin 1),b)) /
      (‖(FiniteKinkPorts.center ((0 : Fin 1),b)+(p.1 : Plane))-
        FiniteKinkPorts.center ((0 : Fin 1),b)‖ : ℂ) = _
  simp only [add_sub_cancel_left]
  rfl

theorem bridgePhase_leftPort (s : Bool) (p : PortRim) :
    bridgePhase s (localPortRim s false p) = rimOtherPhase false p := by
  apply Subtype.ext
  change bridgeValue s (localPortRim s false p) /
      (‖bridgeValue s (localPortRim s false p)‖ : ℂ) =
    ((FiniteKinkPorts.center ((0 : Fin 1),false)+(p.1 : Plane))-
      FiniteKinkPorts.center ((0 : Fin 1),true)) /
      (‖(FiniteKinkPorts.center ((0 : Fin 1),false)+(p.1 : Plane))-
        FiniteKinkPorts.center ((0 : Fin 1),true)‖ : ℂ)
  rw [bridgeValue_leftPort]
  have h : (FiniteKinkPorts.center ((0 : Fin 1),false)+(p.1 : Plane))-
      FiniteKinkPorts.center ((0 : Fin 1),true) = 2+(p.1 : Plane) := by
    norm_num [FiniteKinkPorts.center,FiniteKinkPorts.centerReal]
    ring
  rw [h]

theorem bridgePhase_rightPort (s : Bool) (p : PortRim) :
    bridgePhase s (localPortRim s true p) = rimOtherPhase true p := by
  apply Subtype.ext
  change bridgeValue s (localPortRim s true p) /
      (‖bridgeValue s (localPortRim s true p)‖ : ℂ) =
    ((FiniteKinkPorts.center ((0 : Fin 1),true)+(p.1 : Plane))-
      FiniteKinkPorts.center ((0 : Fin 1),false)) /
      (‖(FiniteKinkPorts.center ((0 : Fin 1),true)+(p.1 : Plane))-
        FiniteKinkPorts.center ((0 : Fin 1),false)‖ : ℂ)
  rw [bridgeValue_rightPort]
  have h : (FiniteKinkPorts.center ((0 : Fin 1),true)+(p.1 : Plane))-
      FiniteKinkPorts.center ((0 : Fin 1),false) = -2+(p.1 : Plane) := by
    norm_num [FiniteKinkPorts.center,FiniteKinkPorts.centerReal]
    ring
  rw [h]

theorem outsideDetector_portRim (s b : Bool) (p : PortRim) :
    outsideDetector s (outsidePortRim s b p) =
      rimNormalPhase p * (rimBasePhase p * rimOtherPhase b p)^signExponent s := by
  change rimNormalPhase p *
    (basePortPhase ((0 : Fin 1),false)
        (FiniteKinkPorts.outsidePort ⟨((0 : Fin 1),b),rimParameter p⟩).1 *
      basePortPhase ((0 : Fin 1),true)
        (FiniteKinkPorts.outsidePort ⟨((0 : Fin 1),b),rimParameter p⟩).1)^signExponent s = _
  cases b
  · rw [basePortPhase_samePort]
    rfl
  · rw [basePortPhase_samePort]
    change rimNormalPhase p * (rimOtherPhase true p * rimBasePhase p)^signExponent s = _
    rw [mul_comm (rimOtherPhase true p)]

/-- Both signs and both ENTIRE actual port tori: equality of detector values,
not only equality of the underlying geometric seam maps. -/
theorem actual_detector_port_compatibility (s : Bool) : ActualDetectorPortCompatibility s := by
  intro b p
  rw [outsideDetector_portRim]
  cases b
  · change (localFirstPhase s (localPortRim s false p))^signExponent s *
      localSecondPhase s (localPortRim s false p) *
        (bridgePhase s (localPortRim s false p))^signExponent s = _
    rw [localFirstPhase_leftPort,localSecondPhase_leftPort,bridgePhase_leftPort,mul_zpow]
    ac_rfl
  · change (localFirstPhase s (localPortRim s true p))^signExponent s *
      localSecondPhase s (localPortRim s true p) *
        (bridgePhase s (localPortRim s true p))^signExponent s = _
    rw [localFirstPhase_rightPort,localSecondPhase_rightPort,bridgePhase_rightPort,mul_zpow]
    have h : ((rimNormalPhase p)^signExponent s)^signExponent s = rimNormalPhase p := by
      cases s <;> simp [signExponent]
    rw [h]
    ac_rfl

end Poincare4D.PreferredFramingTraceObligation
