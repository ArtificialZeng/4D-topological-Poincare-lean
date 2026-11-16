import SBA5R4ShapePortGeometry
import SBA5R4CompatModel
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare4D.SBA5.R4
open SmoothStageLead ThreeStageSmoothAtlas
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
variable {n : ℕ} {sign : Fin n → Bool}

theorem literal_port_source_point (a : FiniteKinkPorts.Label n) (c : ℂ) (θ η : ℝ)
    (hs : η < normalRadius) (e : SBase.Chart sign)
    (he : SBase.Formula sign (SBase.portDomain a c η) (SBase.normalCoord θ) (SBase.PortRep sign a) e)
    (x : SBase.Block sign) (hx : x ∈ e.source) :
    ∃ p : SBase.closedPortSource a, x = SBase.portDiskMap sign a p ∧ p.val = SBase.normalF θ (e x).val := by
  let u : SBase.portDomain a c η := ⟨e x,he.1 ▸ e.map_source hx⟩
  let p := SBase.portToClosed a c θ η hs u
  refine ⟨p,?_,rfl⟩
  have h := portRep_diskMap a p (e.symm (e x)) (he.2.1 (e x) u.property)
  rwa [e.left_inv hx] at h

theorem port_inner_standard_at_boundary (a : FiniteKinkPorts.Label n) (c : ℂ) (θ η : ℝ)
    (hs : η < normalRadius) (e : SBase.Chart sign)
    (he : SBase.Formula sign (SBase.portDomain a c η) (SBase.normalCoord θ) (SBase.PortRep sign a) e)
    (x : SBase.Block sign) (hx : x ∈ e.source) (hb : x ∈ FiniteKinkBoundary.boundarySet sign)
    (hd : dist (SBase.normalF θ (e x).val).1 (FiniteKinkPorts.center a) ≤ portRadius) :
    ∃ i : SBase.BaseIndex sign, x ∈ (SBase.baseChart sign i).source ∧ Compat e (SBase.baseChart sign i) := by
  let u := e x
  have hu : u ∈ SBase.portDomain a c η := he.1 ▸ e.map_source hx
  let b : ℂ := ⟨u.val 1,u.val 2⟩
  have hl : normalRadius < dist b (FiniteKinkPorts.center a) := hu.2.2.1
  obtain ⟨c',r,hc',hr,hrr,hbc⟩ := port_center_window a b hl hd
  let f := SBase.portChart sign a c' θ r hc' hr hrr
  have hf := SBase.portChart_topology sign a c' θ r hc' hr hrr
  have hz : u.val 0 = 0 := (he.2.2.1 x hx).mp hb
  have hw : u ∈ SBase.portDomain a c' r :=
    ⟨by rw [hz]; exact hr,hbc,hu.2.2⟩
  have ht : u ∈ f.target := hf.1.symm ▸ hw
  let p := SBase.portToClosed a c θ η hs ⟨u,hu⟩
  have hinv : f.symm u = e.symm u := portRep_unique a p _ _ (hf.2 u hw) (he.2.1 u hu)
  have hsrc := f.map_target ht
  rw [hinv,e.left_inv hx] at hsrc
  refine ⟨.port a c' θ r hc' hr hrr,hsrc,?_⟩
  exact SBase.fullPort_coordinates_compat sign a (literalPortCoordinates a c θ η hs e he)
    (SBase.portCoordinates sign a c' θ r hc' hr hrr)

theorem port_model_compat_port_formula (a b : FiniteKinkPorts.Label n) (c : ℂ) (θ ε : ℝ)
    (hc : dist c (FiniteKinkPorts.center a) = portRadius) (hp : 0 < ε) (hs : ε < normalRadius)
    (d : ℂ) (φ η : ℝ) (hη : η < normalRadius) (e : SBase.Chart sign)
    (he : SBase.Formula sign (SBase.portDomain b d η) (SBase.normalCoord φ) (SBase.PortRep sign b) e) :
    Compat (SBase.portChart sign a c θ ε hc hp hs) e := by
  by_cases hab : a = b
  · subst b
    exact SBase.fullPort_coordinates_compat sign a (SBase.portCoordinates sign a c θ ε hc hp hs)
      (literalPortCoordinates a d φ η hη e he)
  · apply compat_of_disjoint
    apply disjoint_left.mpr
    intro x hx hx'
    rw [SBase.portChart,SBase.chartFrom_source] at hx
    obtain ⟨u,hu⟩ := hx
    obtain ⟨p',hp',_⟩ := literal_port_source_point b d φ η hη e he x hx'
    let p := SBase.portToClosed a c θ ε hs u
    have hmap : SBase.portDiskMap sign a p = x := hu
    exact hab (SBase.portDiskMap_collision_label sign a b p p' (hmap.trans hp'))

theorem plumbing_model_compat_port_formula (k : Fin n) (σ ε α β : ℝ)
    (hσ : |σ| < portRadius-normalRadius) (hp : 0 < ε)
    (a : FiniteKinkPorts.Label n) (c : ℂ) (θ η : ℝ) (hη : η < normalRadius) (e : SBase.Chart sign)
    (he : SBase.Formula sign (SBase.portDomain a c η) (SBase.normalCoord θ) (SBase.PortRep sign a) e) :
    Compat (SBase.plumbingChart sign k σ ε α β hσ hp) e := by
  apply model_compat_of_boundary_windows (.plumbing k σ ε α β hσ hp) e he.2.2
  intro x hx hx' hb
  obtain ⟨p,hxp,hval⟩ := literal_port_source_point a c θ η hη e he x hx'
  have hd : dist p.val.1 (FiniteKinkPorts.center a) < portRadius := by
    by_contra h
    change x ∈ (SBase.plumbingChart sign k σ ε α β hσ hp).source at hx
    rw [SBase.plumbingChart_source] at hx
    obtain ⟨u,hu⟩ := hx
    have hmap : SBase.plumbingBlock sign k σ ε α β u = SBase.portDiskMap sign a p := hu.trans hxp
    rw [SBase.portDiskMap_out sign a p (le_of_not_gt h)] at hmap
    exact SBase.plumbingBlock_ne_outside sign k σ ε α β u _ hmap
  apply port_inner_standard_at_boundary a c θ η hη e he x hx' hb
  rw [← hval]
  exact hd.le
end Poincare4D.SBA5.R4
