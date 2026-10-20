import ActualBandAmbientBelt
import ActualNativeBeltNeighborhood

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualTubeParallelAmbientIsotopy
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres ProperJointHandles
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport OriginalSmoothSphereTubes
open FramedSphereTransport TransverseSphereIntersections NormalTubeParallelTransversality

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {a b : ℝ}
  {R : RegularBand U g a b} {c : ℝ}
  (D : MorseChart 5 2 two_le_five c fiveModel g)
  (hs : c+(handleRadius D)^2/2∈Icc a b)
  (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t∈Icc a b)

omit [T2Space P] in
/-- Actual native-interior geometry of the original tube implies that the
SAME transported compact core misses BOTH physical ends. -/
theorem actualBandAmbientCore_avoids_ends
    (hD : ∀w : NormalSphereProduct (handleRadius D),nativeModel.IsInteriorPoint (beltTubeMap D w).val) :
    let _ := bandLevelChartedSpace R hg (c+(handleRadius D)^2/2) hs
    let _ := bandLevelChartedSpace R hg t ht
    ∀y∈tubeCore (transportedTubeOpen (B.maps _ hs t ht) (beltTubeOpen U g D))
      (bandBeltTube D hs B t ht),
      y.val∉range (bottom (U:Set P)) ∪ range (top (U:Set P)) := by
  let _ := bandLevelChartedSpace R hg (c+(handleRadius D)^2/2) hs
  let _ := bandLevelChartedSpace R hg t ht
  change ∀y∈tubeCore (transportedTubeOpen (B.maps _ hs t ht) (beltTubeOpen U g D))
    (bandBeltTube D hs B t ht),y.val∉range (bottom (U:Set P)) ∪ range (top (U:Set P))
  rintro y ⟨w,_hw,rfl⟩ hends
  have hnot : (beltTubeMap D w).val∉range (bottom (U:Set P)) ∪ range (top (U:Set P)) := by
    rw [←CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]
    exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint _).mp (hD w)
  have hh := bandBeltTube_ends D hs B t ht w
  rcases hends with hb|htop
  · exact hnot (Or.inl (hh.1.mp hb))
  · exact hnot (Or.inr (hh.2.mp htop))

/-- The actual ambient isotopy fixes both original physical ends POINTWISE,
when original tube interior geometry is given; no desired support input. -/
theorem actualBandAmbientBelt_fixes_ends
    (hD : ∀w : NormalSphereProduct (handleRadius D),nativeModel.IsInteriorPoint (beltTubeMap D w).val)
    (a' : NormalBall (handleRadius D)) (τ : ℝ) (x : FullLevel U g t)
    (hx : x.val∈range (bottom (U:Set P)) ∪ range (top (U:Set P))) :
    let _ := bandLevelChartedSpace R hg t ht
    actualBandAmbientBeltDiffeomorph D hs B t ht a' τ x=x := by
  let _ := bandLevelChartedSpace R hg (c+(handleRadius D)^2/2) hs
  let _ := bandLevelChartedSpace R hg t ht
  exact actualTubeAmbientDiffeomorph_stationary
    (transportedTubeOpen (B.maps _ hs t ht) (beltTubeOpen U g D))
    (bandBeltTube D hs B t ht) (beltNormalRadius_pos D) a'.val x
    (fun h=>actualBandAmbientCore_avoids_ends D hs B t ht hD x h hx) τ

section ActualJoint
omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- Real reindexing preserves the original native-interior tube statement. -/
theorem indexTwoChart_tube_native {k : ℕ} {hk : k≤5}
    (D₀ : MorseChart 5 k hk c fiveModel g)
    (hD : ∀w : BeltTubeDomain D₀,nativeModel.IsInteriorPoint (beltTubeMap D₀ w).val)
    (hindex : k=2) (w : NormalSphereProduct (handleRadius (indexTwoChart D₀ hindex))) :
    nativeModel.IsInteriorPoint (beltTubeMap (indexTwoChart D₀ hindex) w).val := by
  subst k
  exact hD w

variable {f₀ : P→ℝ} {f₁ : U→ℝ} {l u : ℝ} {N : Set (CappedCylinder (U:Set P))}
  (F : JointFamily U g f₀ f₁ l u N)
  (p : {x : CappedCylinder (U:Set P) | g x∈Icc l u ∧ IsCriticalPointAt nativeModel g x})
  (hindex : F.interior.k p=2)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- The actual original joint family supplies all native-interior geometry;
there is no caller-supplied protected-support/ambient-fixing certificate. -/
theorem joint_indexTwo_tube_native
    (w : NormalSphereProduct (handleRadius (indexTwoChart (F.interior.D p) hindex))) :
    nativeModel.IsInteriorPoint (beltTubeMap (indexTwoChart (F.interior.D p) hindex) w).val :=
  indexTwoChart_tube_native (F.interior.D p) (jointBeltTube_native_interior F p) hindex w

/-- Physical-end protection for the exact original family/index-two chart,
supplied internally from actual F.interior.interior and SAME band maps. -/
theorem actualJointBandAmbientBelt_fixes_ends
    (hs' : g p.val+(handleRadius (indexTwoChart (F.interior.D p) hindex))^2/2∈Icc a b)
    (a' : NormalBall (handleRadius (indexTwoChart (F.interior.D p) hindex)))
    (τ : ℝ) (x : FullLevel U g t)
    (hx : x.val∈range (bottom (U:Set P)) ∪ range (top (U:Set P))) :
    let _ := bandLevelChartedSpace R hg t ht
    actualBandAmbientBeltDiffeomorph (indexTwoChart (F.interior.D p) hindex) hs' B t ht a' τ x=x :=
  actualBandAmbientBelt_fixes_ends (indexTwoChart (F.interior.D p) hindex) hs' B t ht
    (joint_indexTwo_tube_native F p hindex) a' τ x hx

end ActualJoint
end Poincare4D.ActualTubeParallelAmbientIsotopy
