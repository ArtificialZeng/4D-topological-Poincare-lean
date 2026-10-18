import Poincare4D.Freedman.Casson.TreeRealization.QuotientEnds
import Mathlib.Topology.Connected.TotallyDisconnected

/-! When the actual defining regions are connected, the branch intersections
are exactly the connected components of the limit set. This is an additional
natural geometric hypothesis, not a point-fiber or recognition assumption. -/
noncomputable section
set_option autoImplicit false
namespace CassonDecompositionEnds.Regions
open Set Metric Topology Function
universe u
variable {width : ℕ→ℕ}
variable {parent : ∀ n,Fin (width (n+1))→Fin (width n)}
variable {H : Type u} [TopologicalSpace H] [T2Space H] [CompactSpace H]
variable (S : Regions parent H)

theorem isConnected_branchFiber (hconn : ∀ n v,IsConnected (S.region n v))
    (b : Branch parent) : IsConnected (S.branchFiber b) := by
  refine ⟨S.nonempty_branchFiber b,?_⟩
  have hclosed : IsClosed (S.branchFiber b) :=
    isClosed_iInter fun n=>(S.compact n (b.val n)).isClosed
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hclosed]
  intro a c ha hc hcover hdisj
  obtain ⟨U,V,hU,hV,haU,hcV,hUV⟩:=normal_separation ha hc hdisj
  obtain ⟨n,hn⟩:=S.exists_region_subset_of_open b (hU.union hV)
    (hcover.trans (union_subset_union haU hcV))
  rcases IsPreconnected.subset_or_subset hU hV hUV hn (hconn n (b.val n)).isPreconnected with h|h
  · left
    intro x hx
    exact (hcover hx).resolve_right fun hxc=>disjoint_left.mp hUV
      (h (mem_iInter.mp hx n)) (hcV hxc)
  · right
    intro x hx
    exact (hcover hx).resolve_left fun hxa=>disjoint_left.mp hUV
      (haU hxa) (h (mem_iInter.mp hx n))

def branchLabel (x : S.limitSet) : Branch parent :=
  S.endHomeomorph.symm ⟨S.quotientMap x,⟨x,x.property,rfl⟩⟩

theorem continuous_branchLabel : Continuous S.branchLabel :=
  S.endHomeomorph.symm.continuous.comp
    ((S.continuous_quotientMap.comp continuous_subtype_val).subtype_mk _)

theorem quotientMap_branchLabel (x : S.limitSet) :
    S.endPoint (S.branchLabel x)=S.quotientMap x :=
  congrArg Subtype.val (S.endHomeomorph.apply_symm_apply
    ⟨S.quotientMap x,⟨x,x.property,rfl⟩⟩)

/-- The quotient collapses the literal connected components of the defining
limit, provided the finite defining regions really are connected. -/
theorem branchFiber_eq_connectedComponentIn
    (hconn : ∀ n v,IsConnected (S.region n v)) (b : Branch parent) :
    S.branchFiber b=connectedComponentIn S.limitSet (S.branchPoint b) := by
  apply Subset.antisymm
  · exact (S.isConnected_branchFiber hconn b).isPreconnected.subset_connectedComponentIn
      (S.branchPoint_mem b) (S.branchFiber_subset_limit b)
  · intro y hy
    have hp : S.branchPoint b∈S.limitSet:=S.branchFiber_subset_limit b (S.branchPoint_mem b)
    rw [connectedComponentIn_eq_image hp] at hy
    obtain ⟨z,hz,rfl⟩:=hy
    have he : S.branchLabel z=S.branchLabel ⟨S.branchPoint b,hp⟩ := by
      have hpre : IsPreconnected (connectedComponent (⟨S.branchPoint b,hp⟩ : S.limitSet)) :=
        isPreconnected_connectedComponent
      have hsub := (hpre.image S.branchLabel S.continuous_branchLabel.continuousOn).subsingleton
      exact hsub ⟨z,hz,rfl⟩ ⟨⟨S.branchPoint b,hp⟩,mem_connectedComponent,rfl⟩
    apply (S.related_branchPoint_iff b z).mp
    apply (S.quotientMap_eq_iff _ _).mp
    rw [←S.quotientMap_branchLabel z,he,S.quotientMap_branchLabel]

end CassonDecompositionEnds.Regions
