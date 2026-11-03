import ActualReadMaps
import RelativeImageZero

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalCellularReadNormalization
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualOriginalUpperSelectedRead ActualOriginalSelectedCellCollapse
open ActualOriginalCommonDeepPair ActualOriginalTwoCoreRelativeRead
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ρ : ℝ} {N : Set (CappedCylinder (U:Set P))}

theorem differentCore_read_infty [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (C : ReadGeometry F A a)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (q : InteriorAt (g:=g) (u:=u) (v:=v) c) (hᵩ : F.interior.k q.val=2)
    (hqp : q≠p) (K : MarkedSourceCore F A a q hᵩ) (z : ClosedCell 2) :
    actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous (K.map z)=OnePoint.infty := by
  rw [K.point_formula]
  apply (actualUpperSelectedRead_infty_iff A.cut a p h₂ C.smooth.continuous _).mpr
  refine ⟨selectedPoint A.cut q hᵩ (z,⟨0,by simp⟩),Or.inr ?_,rfl⟩
  refine ⟨.inl q,?_,selectedCellParameters F q hᵩ (z,⟨0,by simp⟩),rfl⟩
  intro he
  exact hqp (Sum.inl.inj he)

/-- The transported-pair reading of an ENTIRE different selected2cell is zero. -/
theorem differentCore_transport_pair_zero [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (C : ReadGeometry F A a)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (q : InteriorAt (g:=g) (u:=u) (v:=v) c) (hᵩ : F.interior.k q.val=2)
    (hqp : q≠p) (K : MarkedSourceCore F A a q hᵩ)
    (hR : MapsTo (actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous)
      (transportedLowerCut F A a) targetPoint) :
    (integralRelativeHomologyMap 2
      (actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous) hR).comp
      (integralRelativeHomologyMap 2 K.map K.boundary_maps)=0 := by
  have hz := relativeHomologyMap_zero_of_image_subspace 2
    ((actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous).comp K.map)
    (hR.comp K.boundary_maps) (fun z=>differentCore_read_infty F A a C p h₂ q hᵩ hqp K z)
  exact (integralRelativeHomologyMap_comp 2 K.map
    (actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous) K.boundary_maps hR).symm.trans hz

/-- The same canonical common-deep comparison is used for EVERY cell. -/
theorem literal_read_core_composition
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (C : ReadGeometry F A a)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (q : InteriorAt (g:=g) (u:=u) (v:=v) c) (hᵩ : F.interior.k q.val=2)
    (K : MarkedSourceCore F A a q hᵩ)
    (hR : MapsTo (actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous)
      (transportedLowerCut F A a) targetPoint) :
    (readOnLiteral F A a C p h₂ hR).comp (sourceCoreOnLiteral F A a C q hᵩ K)=
      (integralRelativeHomologyMap 2
        (actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous) hR).comp
        (integralRelativeHomologyMap 2 K.map K.boundary_maps) := by
  apply LinearMap.ext
  intro z
  change integralRelativeHomologyMap 2
      (actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous) hR
      ((literalTransportEquiv F A a C) ((literalTransportEquiv F A a C).symm
        (integralRelativeHomologyMap 2 K.map K.boundary_maps z)))=_
  rw [(literalTransportEquiv F A a C).apply_symm_apply]
  rfl

theorem differentCore_literal_pair_zero
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (C : ReadGeometry F A a)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (q : InteriorAt (g:=g) (u:=u) (v:=v) c) (hᵩ : F.interior.k q.val=2)
    (hqp : q≠p) (K : MarkedSourceCore F A a q hᵩ)
    (hR : MapsTo (actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous)
      (transportedLowerCut F A a) targetPoint) :
    (readOnLiteral F A a C p h₂ hR).comp (sourceCoreOnLiteral F A a C q hᵩ K)=0 := by
  rw [literal_read_core_composition]
  exact differentCore_transport_pair_zero F A a C p h₂ q hᵩ hqp K hR

end Poincare4D.ActualOriginalCellularReadNormalization
