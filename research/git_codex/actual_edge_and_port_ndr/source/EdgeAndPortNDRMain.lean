import EdgeAndPortLocal

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualEdgeAndPortNDR
open Set Metric Topology Function ContinuousMap unitInterval
open GlobalSelfPlumbing ActualReembeddingContract ActualAttachingCoreNDR
open RelativeMappingCylinderCollapse ActualMultiportCoreNDR ActualCornerEdgeNDR
open ActualStageSpineRelativeCollapse

theorem actualEdgeAndPortNDRTarget_holds : actualEdgeAndPortNDRTarget := by
  classical
  intro n sign
  choose R hR hs using (fun k : Fin n=>exists_original_larger_radius sign k)
  let A : Option (Fin n) → Set (PositiveBoundary sign)
    | none => edge sign
    | some k => originalCore sign k
  let L : ∀ i,LocalNDR (PositiveBoundary sign) (A i)
    | none => edgeLocalNDR sign
    | some k => portData sign k (R k) (hR k) (hs k)
  have hd : Pairwise (fun i j=>Disjoint (L i).region (L j).region) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some k => exact edge_port_regions_disjoint sign k (R k) (hR k) (hs k)
    | some k =>
      cases j with
      | none => exact (edge_port_regions_disjoint sign k (R k) (hR k) (hs k)).symm
      | some j =>
        exact wideCharts_disjoint sign (fun h=>hij (congrArg some h))
          (R k) (R j) (hs k) (hs j)
  have hA : {b | ∃ i,b∈A i}=edgeAndPorts sign := by
    ext b
    constructor
    · rintro ⟨i,hi⟩
      cases i with
      | none => exact Or.inl hi
      | some k => exact Or.inr ⟨k,hi⟩
    · rintro (hb | ⟨k,hk⟩)
      · exact ⟨none,hb⟩
      · exact ⟨some k,hk⟩
  exact ⟨hA ▸ familyNDR L hd⟩

#print axioms actualEdgeAndPortNDRTarget_holds
end Poincare4D.ActualEdgeAndPortNDR
