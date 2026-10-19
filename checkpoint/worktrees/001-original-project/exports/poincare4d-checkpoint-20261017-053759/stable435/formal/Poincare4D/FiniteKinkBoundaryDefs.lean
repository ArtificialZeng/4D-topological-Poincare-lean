import Poincare4D.FiniteKinkAtlas
import Poincare4D.PlumbingBoundaryCompatibleAtlas
import Poincare4D.MarkedAdjunctionBoundary
import Poincare4D.BoundaryChartTransport

/-! Literal retained boundary pieces for any finite kink count, including zero. Their entire
trace predicates agree, and all quotient representatives are accounted for. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkBoundary
open Set Metric Topology Function DifferentialGeometry.Topology GlobalSelfPlumbing
variable {n:ℕ}

abbrev Model:=EuclideanHalfSpace 4

def localBoundary (sign:Fin n→Bool):Set (FiniteKinkPlumbing.LocalPatches sign):=
  {q | q.2∈GlobalPlumbingBoundaryDefs.localBoundary (sign q.1)}

def outsideGood:Set (FiniteKinkPorts.Outside n):=
  {p | ‖(p.1:Plane)‖<FiniteKinkPorts.outerRadius n ∧ ‖(p.2:Plane)‖<normalRadius}

def outsideBoundary:Set (FiniteKinkPorts.Outside n):=outsideGoodᶜ

def traceBoundary:Set (FiniteKinkPorts.Trace n):={a | ‖(a.2.2:Plane)‖=normalRadius}

def boundarySet (sign:Fin n→Bool):Set (FiniteKinkPlumbing.Space sign):=
  MarkedAdjunctionBoundary.quotientSet (FiniteKinkPlumbing.localPorts sign)
    FiniteKinkPorts.outsidePort (localBoundary sign) outsideBoundary

abbrev BoundarySpace (sign:Fin n→Bool):=boundarySet sign

theorem localBoundary_iff (sign:Fin n→Bool) (q:FiniteKinkPlumbing.LocalPatches sign):
    q∈localBoundary sign ↔
      normalRadius≤‖(KinkyPlumbing.closedRealization (sign q.1) (by norm_num) q.2).1‖ ∧
      normalRadius≤‖(KinkyPlumbing.closedRealization (sign q.1) (by norm_num) q.2).2‖:=by
  change ¬(_<normalRadius ∨ _<normalRadius) ↔ _
  simp only [not_or,not_lt]

theorem isClosed_localBoundary (sign:Fin n→Bool):IsClosed (localBoundary sign):=by
  apply isClosed_sigma_iff.mpr
  intro k
  exact GlobalPlumbingBoundaryDefs.isClosed_localBoundary (sign k)

theorem isClosed_outsideBoundary:IsClosed (outsideBoundary (n:=n)):=
  ((isOpen_lt (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
    (isOpen_lt (continuous_subtype_val.comp continuous_snd).norm continuous_const)).isClosed_compl

theorem outsideBoundary_iff (p:FiniteKinkPorts.Outside n):
    p∈outsideBoundary ↔ ‖(p.1:Plane)‖=FiniteKinkPorts.outerRadius n ∨ ‖(p.2:Plane)‖=normalRadius:=by
  have hb:=mem_closedBall_zero_iff.mp p.1.2.1
  have hn:=mem_closedBall_zero_iff.mp p.2.2
  change ¬(‖(p.1:Plane)‖<FiniteKinkPorts.outerRadius n ∧ ‖(p.2:Plane)‖<normalRadius) ↔ _
  constructor
  · intro h
    by_cases hbase:‖(p.1:Plane)‖=FiniteKinkPorts.outerRadius n
    · exact Or.inl hbase
    · exact Or.inr (le_antisymm hn (le_of_not_gt (fun hnormal=>h ⟨lt_of_le_of_ne hb hbase,hnormal⟩)))
  · rintro (h|h) ⟨hbase,hnormal⟩
    · exact (ne_of_lt hbase) h
    · exact (ne_of_lt hnormal) h

theorem localPorts_mem_boundary_iff (sign:Fin n→Bool) (a:FiniteKinkPorts.Trace n):
    FiniteKinkPlumbing.localPorts sign a∈localBoundary sign ↔ a∈traceBoundary:=by
  change ¬(GlobalSelfPlumbing.localPorts (sign a.1.1) (a.1.2,a.2)∈
    GlobalPlumbingInterior.localGood (sign a.1.1)) ↔ _
  rw [GlobalPlumbingInterior.localGood_port]
  have hn:=mem_closedBall_zero_iff.mp a.2.2.2
  change ¬‖(a.2.2:Plane)‖<normalRadius ↔ ‖(a.2.2:Plane)‖=normalRadius
  exact ⟨fun h=>le_antisymm hn (le_of_not_gt h),fun h=>by rw [h]; exact lt_irrefl _⟩

theorem outsidePort_mem_boundary_iff (a:FiniteKinkPorts.Trace n):
    FiniteKinkPorts.outsidePort a∈outsideBoundary ↔ a∈traceBoundary:=by
  rw [outsideBoundary_iff]
  have hb:=FiniteKinkPorts.port_base_norm_le a.1 a.2.1
  change ‖FiniteKinkPorts.center a.1+(a.2.1:Plane)‖=FiniteKinkPorts.outerRadius n ∨ ‖(a.2.2:Plane)‖=normalRadius ↔ _
  have hne:‖FiniteKinkPorts.center a.1+(a.2.1:Plane)‖≠FiniteKinkPorts.outerRadius n:=by
    dsimp [FiniteKinkPorts.outerRadius]
    linarith
  simp only [hne,false_or]
  rfl

theorem localsInclusion_mem_iff (sign:Fin n→Bool) (q:FiniteKinkPlumbing.LocalPatches sign):
    FiniteKinkPlumbing.localsInclusion sign q∈boundarySet sign ↔ q∈localBoundary sign:=
  MarkedAdjunctionBoundary.cell_mem_iff _ _ (FiniteKinkPlumbing.injective_localPorts sign)
    (FiniteKinkPorts.injective_outsidePort n) _ _ traceBoundary
    (localPorts_mem_boundary_iff sign) outsidePort_mem_boundary_iff q

theorem localInclusion_mem_iff (sign:Fin n→Bool) (k:Fin n) (q:LocalPatch (sign k)):
    FiniteKinkPlumbing.localInclusion sign k q∈boundarySet sign ↔
      q∈GlobalPlumbingBoundaryDefs.localBoundary (sign k):=
  localsInclusion_mem_iff sign ⟨k,q⟩

theorem outsideInclusion_mem_iff (sign:Fin n→Bool) (p:FiniteKinkPorts.Outside n):
    FiniteKinkPlumbing.outsideInclusion sign p∈boundarySet sign ↔ p∈outsideBoundary:=
  MarkedAdjunctionBoundary.lower_mem_iff _ _ (FiniteKinkPlumbing.injective_localPorts sign)
    (FiniteKinkPorts.injective_outsidePort n) _ _ traceBoundary
    (localPorts_mem_boundary_iff sign) outsidePort_mem_boundary_iff p

theorem preimage_boundarySet (sign:Fin n→Bool):
    adjunctionMk (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort ⁻¹' boundarySet sign=
      Sum.inl '' localBoundary sign ∪ Sum.inr '' outsideBoundary:=
  MarkedAdjunctionBoundary.preimage_quotientSet _ _ (FiniteKinkPlumbing.injective_localPorts sign)
    (FiniteKinkPorts.injective_outsidePort n) _ _ traceBoundary
    (localPorts_mem_boundary_iff sign) outsidePort_mem_boundary_iff

theorem seam_mem_iff (sign:Fin n→Bool) (a:FiniteKinkPorts.Trace n):
    FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkPorts.outsidePort a)∈boundarySet sign ↔
      ‖(a.2.2:Plane)‖=normalRadius:=
  (outsideInclusion_mem_iff sign _).trans (outsidePort_mem_boundary_iff a)

theorem isClosed_boundarySet (sign:Fin n→Bool):IsClosed (boundarySet sign):=
  MarkedAdjunctionBoundary.isClosed_quotientSet _ _ (FiniteKinkPlumbing.injective_localPorts sign)
    (FiniteKinkPorts.injective_outsidePort n) _ _ traceBoundary
    (localPorts_mem_boundary_iff sign) outsidePort_mem_boundary_iff
    (isClosed_localBoundary sign) isClosed_outsideBoundary
end Poincare4D.FiniteKinkBoundary
