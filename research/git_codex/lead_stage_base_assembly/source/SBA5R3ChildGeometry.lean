import SBA5R3ChartTools
import SBaseBlockChartsFamily
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open DifferentialGeometry.Topology
namespace Poincare4D.SBA5.R3
open GlobalSelfPlumbing (Ambient normalRadius)
open SmoothStageLead
open FiniteKinkPorts (retainedBand bandRadius outerRadius)
variable {n : ℕ}

theorem local_ne_retained (sign : Fin n → Bool) (k : Fin n) (p : GlobalSelfPlumbing.LocalPatch (sign k))
    (o : FiniteKinkPorts.Outside n) (ho : o ∈ retainedBand n) :
    FiniteKinkPlumbing.localInclusion sign k p ≠ FiniteKinkPlumbing.outsideInclusion sign o := by
  intro he
  obtain ⟨a,_,ha⟩ := (adjunction_cell_eq_lower_iff (FiniteKinkPlumbing.localPorts sign)
    FiniteKinkPorts.outsidePort (FiniteKinkPorts.injective_outsidePort n) ⟨k,p⟩ o).mp he
  exact disjoint_left.mp (FiniteKinkPorts.disjoint_ports_retainedBand n) ⟨a,ha⟩ ho

theorem child_source_retained (sign : Fin n → Bool) {δ ε : ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε : ε < 1/16) (τ θ : ℝ)
    {x : SBase.Block sign} (hx : x ∈ (SBase.childChart sign hδ hε0 hε τ θ).source) :
    ∃ o : FiniteKinkPorts.Outside n, o ∈ retainedBand n ∧ x = FiniteKinkPlumbing.outsideInclusion sign o := by
  rw [SBase.childChart_source] at hx
  obtain ⟨q,hq,rfl⟩ := hx
  have hc := (SBase.piece_positive hq).1.1
  refine ⟨SBase.childOutside _ hδ hε q hc,?_,SBase.childMap_eq sign hδ hε0 hε q hc⟩
  have hb : bandRadius n < ‖((SBase.childOutside (n := n) (FiniteCorrectedOuterMark.correction sign) hδ hε q hc).1 : ℂ)‖ :=
    SBase.childOutside_outerOpen _ hδ hε q hc
  exact hb.le

theorem child_source_base_lt (sign : Fin n → Bool) {δ ε : ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε : ε < 1/16) (τ θ : ℝ)
    (o : FiniteKinkPorts.Outside n) (ho : FiniteKinkPlumbing.outsideInclusion sign o ∈
      (SBase.childChart sign hδ hε0 hε τ θ).source) : ‖(o.1 : ℂ)‖ < outerRadius n := by
  obtain ⟨q,hq,hcoords,_⟩ := SBase.child_outside_info sign hδ hε0 hε τ θ o ho
  have hc := SBase.piece_positive hq
  have hb : (o.1 : ℂ) = (outerRadius n-q.1.im) • eArg q.1.re := congrArg Prod.fst hcoords
  rw [hb,norm_smul,show ‖eArg q.1.re‖ = 1 from Circle.norm_coe _,mul_one,
    Real.norm_of_nonneg (sub_pos.mpr (SBase.child_R_bound hε hc.1.1)).le]
  have hp : 0 < q.1.im := hc.1.2
  linarith

theorem child_local_formula_disjoint (sign : Fin n → Bool) {δ ε : ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε : ε < 1/16) (τ θ : ℝ)
    (k : Fin n) (V : Set H4) (F : H4 → Ambient) (e : SBase.Chart sign)
    (he : SBase.Formula sign V F (SBase.LocalRep sign k) e) :
    Compat (SBase.childChart sign hδ hε0 hε τ θ) e := by
  apply compat_of_disjoint
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨o,ho,hxo⟩ := child_source_retained sign hδ hε0 hε τ θ hx
  obtain ⟨p,_,hxp⟩ := he.2.1 (e x) (he.1 ▸ e.map_source hx')
  rw [e.left_inv hx'] at hxp
  exact local_ne_retained sign k p o ho (hxp.symm.trans hxo)

theorem child_port_formula_disjoint (sign : Fin n → Bool) {δ ε : ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε : ε < 1/16) (τ θ : ℝ)
    (a : FiniteKinkPorts.Label n) (c : ℂ) (α η : ℝ) (e : SBase.Chart sign)
    (he : SBase.Formula sign (SBase.portDomain a c η) (SBase.normalCoord α) (SBase.PortRep sign a) e) :
    Compat (SBase.childChart sign hδ hε0 hε τ θ) e := by
  apply compat_of_disjoint
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨o,ho,hxo⟩ := child_source_retained sign hδ hε0 hε τ θ hx
  have hu : e x ∈ SBase.portDomain a c η := he.1 ▸ e.map_source hx'
  rcases he.2.1 (e x) hu with hout | hlocal
  · obtain ⟨o',hcoords,hrep⟩ := hout
    rw [e.left_inv hx'] at hrep
    have hoo := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective (hxo.symm.trans hrep)
    subst o'
    have hb : (o.1 : ℂ) = (⟨(e x).val 1,(e x).val 2⟩ : ℂ) := congrArg Prod.fst hcoords
    have hd : dist (o.1 : ℂ) (FiniteKinkPorts.center a) < 1/2 := by rw [hb]; exact hu.2.2.2.1
    have hn := dist_triangle (o.1 : ℂ) (FiniteKinkPorts.center a) 0
    rw [dist_zero_right,dist_zero_right] at hn
    have hc := FiniteKinkPorts.norm_center_le a
    change bandRadius n ≤ ‖(o.1 : ℂ)‖ at ho
    norm_num [bandRadius,outerRadius] at ho
    linarith
  · obtain ⟨p,_,hxp⟩ := hlocal
    rw [e.left_inv hx'] at hxp
    exact local_ne_retained sign a.1 p o ho (hxp.symm.trans hxo)
end Poincare4D.SBA5.R3
