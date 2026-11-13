import SBA5R4ShapeWindows
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric
namespace Poincare4D.SBA5.R4
open SmoothStageLead ThreeStageSmoothAtlas
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open SBase (closedPortSource portDiskMap)
variable {n : ℕ} {sign : Fin n → Bool}

theorem portRep_diskMap (a : FiniteKinkPorts.Label n) (p : closedPortSource a) (x : SBase.Block sign)
    (hx : SBase.PortRep sign a p.val x) : x = portDiskMap sign a p := by
  rcases hx with hx | ⟨q,hq,hx⟩
  · obtain ⟨o,ho,hx⟩ := hx
    have hd : portRadius ≤ dist p.val.1 (FiniteKinkPorts.center a) := by
      rw [← ho]
      by_contra h
      exact o.1.property.2 (mem_iUnion.mpr ⟨a,mem_ball.mpr (lt_of_not_ge h)⟩)
    apply outsideRep_unique (show SBase.OutsideRep sign p.val x from ⟨o,ho,hx⟩)
    exact ⟨_,rfl,SBase.portDiskMap_out sign a p hd⟩
  · have hd : dist p.val.1 (FiniteKinkPorts.center a) ≤ portRadius := by
      rw [← hq]
      exact diskPoint_dist sign a q
    have he : portDiskMap sign a p = FiniteKinkPlumbing.localInclusion sign a.1 q := by
      rw [SBase.portDiskMap_le sign a p hd]
      congr 1
      apply (homeo sign a.1).injective
      rw [Homeomorph.apply_symm_apply]
      apply Subtype.ext
      change patchCoord sign a p.val = (homeo sign a.1 q).val
      rw [← hq,patchCoord_diskPoint]
    exact hx.trans he.symm

theorem portRep_unique (a : FiniteKinkPorts.Label n) (p : closedPortSource a) (x x' : SBase.Block sign)
    (hx : SBase.PortRep sign a p.val x) (hx' : SBase.PortRep sign a p.val x') : x = x' :=
  (portRep_diskMap a p x hx).trans (portRep_diskMap a p x' hx').symm

theorem port_formula_full_inverse (a : FiniteKinkPorts.Label n) (c : ℂ) (θ η : ℝ)
    (hη : η < normalRadius) (e : SBase.Chart sign)
    (he : SBase.Formula sign (SBase.portDomain a c η) (SBase.normalCoord θ) (SBase.PortRep sign a) e) :
    ∀ u ∈ e.target, SBase.FullPortRep sign a (SBase.normalF θ u.val) (e.symm u) := by
  intro u hu
  have ht : u ∈ SBase.portDomain a c η := he.1 ▸ hu
  have hp : 0 < normalRadius-u.val 0 := sub_pos.mpr (ht.1.trans hη)
  have hn : ‖(SBase.normalCoord θ u).2‖ ≤ normalRadius := by
    simp only [SBase.normalCoord,norm_smul,Real.norm_eq_abs,abs_of_pos hp,SBase.cis,Circle.norm_coe,mul_one]
    linarith [u.property]
  let p : closedPortSource a := ⟨SBase.normalCoord θ u,ht.2.2.2.1,hn,ht.2.2.1⟩
  refine ⟨⟨p.val,p.property.1,p.property.2.1⟩,rfl,?_⟩
  exact (portRep_diskMap a p (e.symm u) (he.2.1 u ht)).trans (SBase.fullPortMap_closed sign a p).symm
end Poincare4D.SBA5.R4
