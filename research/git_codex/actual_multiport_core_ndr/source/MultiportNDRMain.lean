import MultiportNDRPorts

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualMultiportCoreNDR
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualAttachingCoreNDR RelativeMappingCylinderCollapse
open ActualStageSpineRelativeCollapse

theorem actualMultiportCoreNDRTarget_holds : actualMultiportCoreNDRTarget := by
  classical
  intro n sign
  choose R hR hscope using (fun k : Fin n => exists_original_larger_radius sign k)
  let L := fun k => portData sign k (R k) (hR k) (hscope k)
  have hd : Pairwise (fun i j => Disjoint (L i).region (L j).region) := by
    intro i j hij
    exact wideCharts_disjoint sign hij (R i) (R j) (hscope i) (hscope j)
  let D := familyNDR L hd
  let K := fun k => portSupport sign k (R k) (hR k) (hscope k)
  refine ⟨D,?_,?_,⋃ k, K k,?_,?_,?_⟩
  · intro k t z w
    change familyMotion L (t,originalPositiveTube sign k (z,w)) = _
    rw [familyMotion_region L hd k t _ (originalTube_mem_region sign k (R k) (hR k) (hscope k) z w)]
    exact port_motion sign k (R k) (hR k) (hscope k) t z w
  · intro k z w
    change (familyDistance L (originalPositiveTube sign k (z,w)) : ℝ) = _
    rw [familyDistance_region L hd k _ (originalTube_mem_region sign k (R k) (hR k) (hscope k) z w)]
    exact port_distance sign k (R k) (hR k) (hscope k) z w
  · exact isCompact_iUnion (fun k => compact_portSupport sign k (R k) (hR k) (hscope k))
  · rw [disjoint_left]
    rintro b hb hc
    obtain ⟨k,hk⟩ := mem_iUnion.mp hb
    exact disjoint_left.mp (portSupport_disjoint_collar sign k (R k) (hR k) (hscope k)) hk hc
  · intro t b hb
    apply listMotion_fixed_of
    intro k _
    apply portMotion_support sign k (R k) (hR k) (hscope k) t b
    exact fun hk => hb (mem_iUnion.mpr ⟨k,hk⟩)

#print axioms actualMultiportCoreNDRTarget_holds
end Poincare4D.ActualMultiportCoreNDR
