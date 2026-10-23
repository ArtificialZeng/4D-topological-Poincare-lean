import EdgeAndPortNDRTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualEdgeAndPortNDR
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualAttachingCoreNDR RelativeMappingCylinderCollapse
open ActualKinkyBlockMappingCylinder ActualMultiportCoreNDR ActualBlockNegativeFaceCollapse
variable {n : ℕ}

/-- The original block presentation identifies exactly the full joint fixed set. -/
theorem joint_relativeCore_realization (sign : Fin n → Bool) :
    (blockPresentation sign).realization ''
      relativeCore (blockProjection sign) (edgeAndPorts sign)=edgeAndPortSpine sign := by
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    rcases hp with ⟨c,rfl⟩ | ⟨⟨b,t⟩,⟨hb,_⟩,rfl⟩
    · exact Or.inl (Or.inl (by rw [realization_core]; exact c.property))
    · rcases hb with hb | ⟨k,z,rfl⟩
      · exact Or.inl ((Set.ext_iff.mp (relativeCore_realization sign) _).mp
          ⟨_,Or.inr ⟨(b,t),⟨hb,mem_univ _⟩,rfl⟩,rfl⟩)
      · exact Or.inr ⟨k,z,t,(realization_ray sign _ t).symm⟩
  · rintro x (hx | ⟨k,z,t,rfl⟩)
    · obtain ⟨p,hp,hpx⟩ := (Set.ext_iff.mp (relativeCore_realization sign) x).mpr hx
      refine ⟨p,?_,hpx⟩
      rcases hp with ⟨c,rfl⟩ | ⟨⟨b,t⟩,⟨hb,_⟩,rfl⟩
      · exact Or.inl ⟨c,rfl⟩
      · exact Or.inr ⟨(b,t),⟨Or.inl hb,mem_univ _⟩,rfl⟩
    · refine ⟨mappingCylinderProduct (blockProjection sign)
        (originalPositiveTube sign k (z,ExplicitFiniteGeneratorTubes.center sign k),t),?_,
        realization_ray sign _ t⟩
      exact Or.inr ⟨_,⟨Or.inr ⟨k,z,rfl⟩,mem_univ _⟩,rfl⟩

#print axioms joint_relativeCore_realization
end Poincare4D.ActualEdgeAndPortNDR
