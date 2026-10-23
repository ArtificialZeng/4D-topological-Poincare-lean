import EdgeAndPortBlockMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualEdgeAndPortNDR
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualAttachingCoreNDR RelativeMappingCylinderCollapse
open ActualKinkyBlockMappingCylinder ActualMultiportCoreNDR
open DifferentialGeometry.Topology.Homotopy (StrongDeformationRetract)

/-- The actual original block SDR simultaneously fixes the whole incoming solid
face and every outgoing original port-core ray. -/
theorem exists_original_joint_fixed (n : ℕ) (sign : Fin n → Bool) :
    ∃ R : StrongDeformationRetract (edgeAndPortSpine sign),
      (∀ (s : I) (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n))
        (w : GlobalPlumbingPushOff.NormalDisk),
        R.homotopy (s,FiniteCorrectedOuterMark.correctedMark sign (z,w))=
          FiniteCorrectedOuterMark.correctedMark sign (z,w)) ∧
      (∀ (k : Fin n) (s : I) (z : loopCircle) (t : I),
        R.homotopy (s,blockRay sign (originalPositiveTube sign k
          (z,ExplicitFiniteGeneratorTubes.center sign k),t))=
          blockRay sign (originalPositiveTube sign k
            (z,ExplicitFiniteGeneratorTubes.center sign k),t)) := by
  obtain ⟨_,H,R,_,_,_,hn,hp,_,hR,_⟩ := actualEdgeAndPortBlockTarget_holds n sign
  have hv (s : I) (x : Block sign) : R.homotopy (s,x)=H (s,x) :=
    congrArg (fun f : C(I × Block sign,Block sign)=>f (s,x)) hR
  exact ⟨R,fun s z w=>(hv s _).trans (hn s z w),
    fun k s z t=>(hv s _).trans (hp k s z t)⟩

/-- A real two-port signed block calibrates the joint NDR on both outgoing
centres, while retaining the entire incoming edge as its zero set. -/
theorem two_port_joint_resident :
    ∃ D : NDRData (PositiveBoundary (fun i : Fin 2=>decide (i=0)))
        (edgeAndPorts (fun i : Fin 2=>decide (i=0))),
      (∀ b,b∈edge (fun i : Fin 2=>decide (i=0)) → D.distance b=0) ∧
      (∀ k : Fin 2,D.distance
        (originalPositiveTube (fun i : Fin 2=>decide (i=0)) k
          (0,ExplicitFiniteGeneratorTubes.center (fun i : Fin 2=>decide (i=0)) k))=0) := by
  obtain ⟨D⟩ := actualEdgeAndPortNDRTarget_holds 2 (fun i=>decide (i=0))
  exact ⟨D,fun b hb=>(D.zero_iff b).mpr (Or.inl hb),
    fun k=>(D.zero_iff _).mpr (Or.inr ⟨k,0,rfl⟩)⟩

#print axioms exists_original_joint_fixed
#print axioms two_port_joint_resident
end Poincare4D.ActualEdgeAndPortNDR
