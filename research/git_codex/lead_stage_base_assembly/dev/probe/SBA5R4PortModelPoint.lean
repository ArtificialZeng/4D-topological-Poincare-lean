import SBA5R4ConePinning
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
namespace Poincare4D.SBA5.R4
open SmoothStageLead ThreeStageSmoothAtlas ParentCollarLead
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
variable {n : ℕ} {sign : Fin n → Bool}

theorem fullPortRep_unique (a : FiniteKinkPorts.Label n) {y : Ambient} {x x' : SBase.Block sign}
    (h : SBase.FullPortRep sign a y x) (h' : SBase.FullPortRep sign a y x') : x = x' := by
  obtain ⟨p,hp,hx⟩ := h
  obtain ⟨p',hp',hx'⟩ := h'
  have he : p = p' := Subtype.ext (hp.trans hp'.symm)
  rw [hx,hx',he]

theorem port_model_at_boundary (a : FiniteKinkPorts.Label n) (p : cReg a)
    (hn : ‖p.val.2‖ = normalRadius) (hb : dist p.val.1 (FiniteKinkPorts.center a) ≤ portRadius) :
    ∃ (c : ℂ) (θ η : ℝ) (hc : dist c (FiniteKinkPorts.center a) = portRadius)
      (hp : 0 < η) (hs : η < normalRadius),
      cdisk sign a p ∈ (SBase.portChart sign a c θ η hc hp hs).source := by
  obtain ⟨c,η,hc,hp,hs,hd⟩ := port_center_window a p.val.1 p.property.1 hb
  let θ := argNear 0 p.val.2
  let u : H4 := ⟨!₂[(0:ℝ),p.val.1.re,p.val.1.im,0],by simp⟩
  have hu : u ∈ SBase.portDomain a c η := ⟨hp,by simpa [u] using hd,
    p.property.1,p.property.2.1,by simpa [u] using Real.pi_pos⟩
  let e := SBase.portChart sign a c θ η hc hp hs
  have hut : u ∈ e.target := (SBase.portChart_topology sign a c θ η hc hp hs).1 ▸ hu
  have hf : SBase.normalF θ u.val = p.val := by
    apply Prod.ext
    · apply Complex.ext <;> rfl
    · change (normalRadius-0) • expI (θ+0) = p.val.2
      simpa [← hn,θ,argNear,expI,argAt] using norm_smul_argAt 0 p.val.2
  have hi := SBase.port_inverse sign a c θ η hc hp hs u hut
  rw [hf] at hi
  have he : e.symm u = cdisk sign a p := fullPortRep_unique a hi (cdisk_fullPortRep a p)
  exact ⟨c,θ,η,hc,hp,hs,he ▸ e.map_target hut⟩

theorem common_from_fullPort_record {k : Fin n} {N : ℕ} (P : ParentCollarR2 sign k N) (τ : ℝ)
    (e : SBase.Chart sign) (he : R2.A1Shape sign e) (a : FiniteKinkPorts.Label n)
    (p : cReg a) (hn : ‖p.val.2‖ = normalRadius)
    (U : Set (SBase.Block sign)) (hU : IsOpen U) (hxU : cdisk sign a p ∈ U)
    (hx : cdisk sign a p ∈ (rawParentChart P τ).source)
    (A : SBase.FullPortCoordinates sign a ((rawParentChart P τ).restr U)) :
    HasCommonBoundaryChart P τ e (cdisk sign a p) := by
  by_cases hb : dist p.val.1 (FiniteKinkPorts.center a) ≤ portRadius
  · obtain ⟨c,θ,η,hc,hp,hs,hm⟩ := port_model_at_boundary a p hn hb
    exact common_from_model_neighborhood P τ _ e _ hx hm U hU hxU
      (SBase.fullPort_coordinates_compat sign a A (SBase.portCoordinates sign a c θ η hc hp hs))
      (port_compat_shape a c θ η hc hp hs e he)
  · have hdist : portRadius < dist p.val.1 (FiniteKinkPorts.center a) := lt_of_not_ge hb
    let o : FiniteKinkPorts.Outside n :=
      (⟨p.val.1,outside_mem hdist.le p.property.2.1⟩,⟨p.val.2,mem_closedBall_zero_iff.mpr p.property.2.2⟩)
    have hout : cdisk sign a p = FiniteKinkPlumbing.outsideInclusion sign o := cdisk_out sign a p hdist.le
    have hfree := port_outside_base_free a p.val.1 hdist p.property.2.1
    obtain ⟨θ,η,hp,hs,hm⟩ := SBase.normal_sheet_coverage sign o hfree hn
    let c := SBase.normalChart sign o.1 θ η hfree hp hs
    have hc := SBase.normalChart_topology sign o.1 θ η hfree hp hs
    let B := SBase.normalOutsideCoordinates sign o.1 θ η hs c hc.1 hc.2
    exact common_from_model_neighborhood P τ c e _ hx (hout ▸ hm) U hU hxU
      (SBase.port_outside_compat sign a A B) (outside_compat_shape o.1 θ η hfree hp hs e he)
end Poincare4D.SBA5.R4
