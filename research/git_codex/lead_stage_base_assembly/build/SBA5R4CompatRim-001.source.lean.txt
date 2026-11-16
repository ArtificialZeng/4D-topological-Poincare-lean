import SBA5R4CompatModel
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare4D.SBA5.R4
open SmoothStageLead
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open FiniteKinkPorts (outerRadius bandRadius)
variable {n : ℕ} {sign : Fin n → Bool}

theorem normal_model_compat_rim_formula (c : ℂ) (θ ε : ℝ) (hc : c ∈ FiniteKinkAtlas.freeBase n)
    (hp : 0 < ε) (hs : ε < normalRadius) (η α β : ℝ) (hη : η < normalRadius)
    (e : SBase.Chart sign) (he : SBase.Formula sign (SBase.rimDomain η)
      (SBase.rimCoord n α β) (SBase.OutsideRep sign) e) :
    Compat (SBase.normalChart sign c θ ε hc hp hs) e := by
  let f := SBase.normalChart sign c θ ε hc hp hs
  have hf := SBase.normalChart_topology sign c θ ε hc hp hs
  let A := SBase.normalOutsideCoordinates sign c θ ε hs f hf.1 hf.2
  apply Compat.symm
  apply R3.rim_formula_compat_face sign η α β hη e he f A
  intro o ho
  have hu : f (FiniteKinkPlumbing.outsideInclusion sign o) ∈ SBase.normalDomain (n := n) c ε := hf.1 ▸ f.map_source ho
  have hi := SBase.outside_inverse_info sign f (SBase.normalF θ) A.inverse o ho
  have hi' := congrArg Prod.fst hi
  change (o.1 : ℂ) = (⟨(f (FiniteKinkPlumbing.outsideInclusion sign o)).val 1,
    (f (FiniteKinkPlumbing.outsideInclusion sign o)).val 2⟩ : ℂ) at hi'
  rw [hi']
  exact hu.2.2.1.1

theorem port_model_compat_rim_formula (a : FiniteKinkPorts.Label n) (c : ℂ) (θ ε : ℝ)
    (hc : dist c (FiniteKinkPorts.center a) = portRadius) (hp : 0 < ε) (hs : ε < normalRadius)
    (η α β : ℝ) (hη : η < normalRadius) (e : SBase.Chart sign)
    (he : SBase.Formula sign (SBase.rimDomain η) (SBase.rimCoord n α β) (SBase.OutsideRep sign) e) :
    Compat (SBase.portChart sign a c θ ε hc hp hs) e := by
  apply compat_of_disjoint
  apply disjoint_left.mpr
  intro x hx hx'
  rw [SBase.portChart,SBase.chartFrom_source] at hx
  obtain ⟨u,hu⟩ := hx
  let p := SBase.portToClosed a c θ ε hs u
  have hpmap : SBase.portDiskMap sign a p = x := hu
  obtain ⟨o,ho,hxo⟩ := R3.outside_formula_source sign e _ _ he hx'
  let v : SBase.rimDomain η := ⟨e x,he.1 ▸ e.map_source hx'⟩
  have hnorm := (R3.rim_norms (n := n) hη α β v).1
  have hb : bandRadius n < ‖(o.1 : ℂ)‖ := by
    change SBase.outsideCoords o = SBase.rimF n α β v.val.val at ho
    have hi := congrArg (fun q : Ambient => ‖q.1‖) ho
    rw [hnorm] at hi
    have hv := v.property.1
    change bandRadius n < ‖(SBase.outsideCoords o).1‖
    rw [hi]
    norm_num [bandRadius,outerRadius,normalRadius] at hη ⊢
    linarith
  exact SBase.portDiskMap_ne_outer sign a p o hb (hpmap.trans hxo)
end Poincare4D.SBA5.R4
