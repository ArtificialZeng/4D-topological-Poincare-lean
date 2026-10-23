import CornerEdgeNDRMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualCornerEdgeNDR
open Set Metric Topology unitInterval
open ActualReembeddingContract GlobalSelfPlumbing

theorem ndr_cast_distance {B : Type*} [TopologicalSpace B] {A A' : Set B}
    (h : A=A') (D : RelativeMappingCylinderCollapse.NDRData B A) :
    (h ▸ D).distance=D.distance := by
  subst A'
  rfl

theorem ndr_cast_motion {B : Type*} [TopologicalSpace B] {A A' : Set B}
    (h : A=A') (D : RelativeMappingCylinderCollapse.NDRData B A) :
    (h ▸ D).motion=D.motion := by
  subst A'
  rfl

/-- Literal collar-coordinate distance for the actual whole edge NDR. -/
theorem actualEdgeNDR_distance (n : ℕ) (sign : Fin n → Bool) (p : Rim n × I) :
    (actualEdgeNDR n sign).distance (edgeCollar sign p)=depthDistance p.2 := by
  simpa [actualEdgeNDR,ndr_cast_distance,ndrOfClosedCollar] using
    collarDistance_chart (edgeCollar sign) (isClosedEmbedding_edgeCollar sign) p

/-- Literal collar motion, with the original normal-rim and outer-base coordinates retained. -/
theorem actualEdgeNDR_motion (n : ℕ) (sign : Fin n → Bool) (s : I) (p : Rim n × I) :
    (actualEdgeNDR n sign).motion (s,edgeCollar sign p)=
      edgeCollar sign (p.1,depthMotion (s,p.2)) := by
  simpa [actualEdgeNDR,ndr_cast_motion,ndrOfClosedCollar] using
    collarMotion_chart (edgeCollar sign) (isClosedEmbedding_edgeCollar sign) s p

/-- No motion occurs outside the closed initial three-quarter collar. -/
theorem actualEdgeNDR_fixed_off_support (n : ℕ) (sign : Fin n → Bool) (s : I)
    (b : PositiveBoundary sign) (hb : b∉collarSupport (edgeCollar sign)) :
    (actualEdgeNDR n sign).motion (s,b)=b := by
  simpa [actualEdgeNDR,ndr_cast_motion,ndrOfClosedCollar] using
    collarMotion_far (edgeCollar sign) (isClosedEmbedding_edgeCollar sign) s b hb

/-- Every original finite signed block has a real corner point, even for zero kinks. -/
theorem actual_edge_nonempty (n : ℕ) (sign : Fin n → Bool) : (edge sign).Nonempty := by
  let p : FiniteKinkPorts.OuterTorus n :=
    (⟨(FiniteKinkPorts.outerRadius n:ℂ),by
        rw [mem_sphere_zero_iff_norm]
        simpa using Complex.norm_of_nonneg (FiniteKinkPorts.outerRadius_pos n).le⟩,
      ⟨(normalRadius:ℂ),by
        rw [mem_closedBall_zero_iff]
        norm_num [normalRadius]⟩)
  have hp : p∈FiniteCorrectedOuterMark.torusBoundary n := by
    change ‖(normalRadius:ℂ)‖=normalRadius
    norm_num [normalRadius]
  rw [←edgeCollar_zero_range sign]
  exact ⟨_,mem_range_self (⟨p,hp⟩ : Rim n)⟩

/-- A resident one-kink signed block carries the actual NDR and an actual fixed edge point. -/
theorem one_kink_resident : ∃ D : RelativeMappingCylinderCollapse.NDRData
    (PositiveBoundary (fun _ : Fin 1=>false)) (edge (fun _ : Fin 1=>false)),
    ∃ b, b∈edge (fun _ : Fin 1=>false) ∧ ∀ t, D.motion (t,b)=b := by
  obtain ⟨b,hb⟩ := actual_edge_nonempty 1 (fun _=>false)
  exact ⟨actualEdgeNDR 1 (fun _=>false),b,hb,fun t=>(actualEdgeNDR 1 (fun _=>false)).fixed t b hb⟩

#print axioms actualEdgeNDR_motion
#print axioms one_kink_resident
end Poincare4D.ActualCornerEdgeNDR
