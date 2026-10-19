import Poincare4D.TwoKinkAtlas
import Poincare4D.PlumbingBoundaryCompatibleAtlas
import Poincare4D.MarkedAdjunctionBoundary
import Poincare4D.BoundaryChartTransport

/-! Literal retained boundary pieces of the two-kink quotient. Their entire
trace predicates agree, and all quotient representatives are accounted for. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkBoundary
open Set Metric Topology Function DifferentialGeometry.Topology GlobalSelfPlumbing

abbrev Model:=EuclideanHalfSpace 4

def localBoundary (sign:Bool→Bool):Set (TwoKinkPlumbing.LocalPatches sign):=
  {q | q.2∈GlobalPlumbingBoundaryDefs.localBoundary (sign q.1)}

def outsideGood:Set TwoKinkPorts.Outside:=
  {p | ‖(p.1:Plane)‖<3 ∧ ‖(p.2:Plane)‖<normalRadius}

def outsideBoundary:Set TwoKinkPorts.Outside:=outsideGoodᶜ

def traceBoundary:Set TwoKinkPorts.Trace:={a | ‖(a.2.2:Plane)‖=normalRadius}

def boundarySet (sign:Bool→Bool):Set (TwoKinkPlumbing.Space sign):=
  MarkedAdjunctionBoundary.quotientSet (TwoKinkPlumbing.localPorts sign)
    TwoKinkPorts.outsidePort (localBoundary sign) outsideBoundary

abbrev BoundarySpace (sign:Bool→Bool):=boundarySet sign

theorem localBoundary_iff (sign:Bool→Bool) (q:TwoKinkPlumbing.LocalPatches sign):
    q∈localBoundary sign ↔
      normalRadius≤‖(KinkyPlumbing.closedRealization (sign q.1) (by norm_num) q.2).1‖ ∧
      normalRadius≤‖(KinkyPlumbing.closedRealization (sign q.1) (by norm_num) q.2).2‖:=by
  change ¬(_<normalRadius ∨ _<normalRadius) ↔ _
  simp only [not_or,not_lt]

theorem isClosed_localBoundary (sign:Bool→Bool):IsClosed (localBoundary sign):=by
  apply isClosed_sigma_iff.mpr
  intro k
  exact GlobalPlumbingBoundaryDefs.isClosed_localBoundary (sign k)

theorem isClosed_outsideBoundary:IsClosed outsideBoundary:=
  ((isOpen_lt (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
    (isOpen_lt (continuous_subtype_val.comp continuous_snd).norm continuous_const)).isClosed_compl

theorem outsideBoundary_iff (p:TwoKinkPorts.Outside):
    p∈outsideBoundary ↔ ‖(p.1:Plane)‖=3 ∨ ‖(p.2:Plane)‖=normalRadius:=by
  have hb:=mem_closedBall_zero_iff.mp p.1.2.1
  have hn:=mem_closedBall_zero_iff.mp p.2.2
  change ¬(‖(p.1:Plane)‖<3 ∧ ‖(p.2:Plane)‖<normalRadius) ↔ _
  constructor
  · intro h
    by_cases hbase:‖(p.1:Plane)‖=3
    · exact Or.inl hbase
    · exact Or.inr (le_antisymm hn (le_of_not_gt (fun hnormal=>h ⟨lt_of_le_of_ne hb hbase,hnormal⟩)))
  · rintro (h|h) ⟨hbase,hnormal⟩
    · exact (ne_of_lt hbase) h
    · exact (ne_of_lt hnormal) h

theorem localPorts_mem_boundary_iff (sign:Bool→Bool) (a:TwoKinkPorts.Trace):
    TwoKinkPlumbing.localPorts sign a∈localBoundary sign ↔ a∈traceBoundary:=by
  change ¬(GlobalSelfPlumbing.localPorts (sign a.1.1) (a.1.2,a.2)∈
    GlobalPlumbingInterior.localGood (sign a.1.1)) ↔ _
  rw [GlobalPlumbingInterior.localGood_port]
  have hn:=mem_closedBall_zero_iff.mp a.2.2.2
  change ¬‖(a.2.2:Plane)‖<normalRadius ↔ ‖(a.2.2:Plane)‖=normalRadius
  exact ⟨fun h=>le_antisymm hn (le_of_not_gt h),fun h=>by rw [h]; exact lt_irrefl _⟩

theorem outsidePort_mem_boundary_iff (a:TwoKinkPorts.Trace):
    TwoKinkPorts.outsidePort a∈outsideBoundary ↔ a∈traceBoundary:=by
  rw [outsideBoundary_iff]
  have hb:=TwoKinkPorts.port_base_norm_le a.1 a.2.1
  change ‖TwoKinkPorts.center a.1+(a.2.1:Plane)‖=3 ∨ ‖(a.2.2:Plane)‖=normalRadius ↔ _
  have hne:‖TwoKinkPorts.center a.1+(a.2.1:Plane)‖≠3:=by linarith
  simp only [hne,false_or]
  rfl

theorem localsInclusion_mem_iff (sign:Bool→Bool) (q:TwoKinkPlumbing.LocalPatches sign):
    TwoKinkPlumbing.localsInclusion sign q∈boundarySet sign ↔ q∈localBoundary sign:=
  MarkedAdjunctionBoundary.cell_mem_iff _ _ (TwoKinkPlumbing.injective_localPorts sign)
    TwoKinkPorts.injective_outsidePort _ _ traceBoundary
    (localPorts_mem_boundary_iff sign) outsidePort_mem_boundary_iff q

theorem localInclusion_mem_iff (sign:Bool→Bool) (k:Bool) (q:LocalPatch (sign k)):
    TwoKinkPlumbing.localInclusion sign k q∈boundarySet sign ↔
      q∈GlobalPlumbingBoundaryDefs.localBoundary (sign k):=
  localsInclusion_mem_iff sign ⟨k,q⟩

theorem outsideInclusion_mem_iff (sign:Bool→Bool) (p:TwoKinkPorts.Outside):
    TwoKinkPlumbing.outsideInclusion sign p∈boundarySet sign ↔ p∈outsideBoundary:=
  MarkedAdjunctionBoundary.lower_mem_iff _ _ (TwoKinkPlumbing.injective_localPorts sign)
    TwoKinkPorts.injective_outsidePort _ _ traceBoundary
    (localPorts_mem_boundary_iff sign) outsidePort_mem_boundary_iff p

theorem preimage_boundarySet (sign:Bool→Bool):
    adjunctionMk (TwoKinkPlumbing.localPorts sign) TwoKinkPorts.outsidePort ⁻¹' boundarySet sign=
      Sum.inl '' localBoundary sign ∪ Sum.inr '' outsideBoundary:=
  MarkedAdjunctionBoundary.preimage_quotientSet _ _ (TwoKinkPlumbing.injective_localPorts sign)
    TwoKinkPorts.injective_outsidePort _ _ traceBoundary
    (localPorts_mem_boundary_iff sign) outsidePort_mem_boundary_iff

theorem seam_mem_iff (sign:Bool→Bool) (a:TwoKinkPorts.Trace):
    TwoKinkPlumbing.outsideInclusion sign (TwoKinkPorts.outsidePort a)∈boundarySet sign ↔
      ‖(a.2.2:Plane)‖=normalRadius:=
  (outsideInclusion_mem_iff sign _).trans (outsidePort_mem_boundary_iff a)

theorem isClosed_boundarySet (sign:Bool→Bool):IsClosed (boundarySet sign):=
  MarkedAdjunctionBoundary.isClosed_quotientSet _ _ (TwoKinkPlumbing.injective_localPorts sign)
    TwoKinkPorts.injective_outsidePort _ _ traceBoundary
    (localPorts_mem_boundary_iff sign) outsidePort_mem_boundary_iff
    (isClosed_localBoundary sign) isClosed_outsideBoundary
end Poincare4D.TwoKinkBoundary
