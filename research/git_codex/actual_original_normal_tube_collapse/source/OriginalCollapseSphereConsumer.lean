import OriginalNormalCollapseGeometry
import NormalDiskSphereHomeomorph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalNormalTubeCollapse
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualWhitneyMeetingEndpointSignComparison

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {s : ℝ}

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- The literal metric-source original slice and native original slice have the SAME full physical range. -/
theorem metric_original_slice_range (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q) (b : NormalBall s) :
    range (sliceMap Q S b)=range (normalSlice Q S b) := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨cellSphereDiffeomorph.symm z,rfl⟩
  · rintro ⟨u,rfl⟩
    exact ⟨sourceSphere u,sliceMap_source Q S b u⟩

/-- Actual geometric incidence map on the SAME arbitrary original input sphere. -/
def collapsedSheetMap (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (f : C(CleanSphereArcs.SphereTwo,X)) : C(CleanSphereArcs.SphereTwo,OnePoint (NormalBall s)) :=
  ⟨normalTubeCollapse Q S ∘ f,(normalTubeCollapse_continuous Q S).comp f.continuous⟩

/-- Genuine S²-valued geometric map, with a real sphere homeomorphism output internally. -/
def collapsedSphereMap (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (e : OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo)
    (f : C(CleanSphereArcs.SphereTwo,X)) : C(CleanSphereArcs.SphereTwo,CleanSphereArcs.SphereTwo) :=
  ⟨e ∘ collapsedSheetMap Q S f,e.continuous.comp (collapsedSheetMap Q S f).continuous⟩

omit [IsManifold JFour ∞ X] in
/-- COMPLETE source preimage of the original normal value, with no injectivity/finite/rank success assumption. -/
theorem collapsedSphereMap_fibre (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (e : OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo)
    (f : C(CleanSphereArcs.SphereTwo,X)) (b : NormalBall s) :
    collapsedSphereMap Q S e f ⁻¹' {e (b : OnePoint (NormalBall s))}=
      {z | f z∈range (sliceMap Q S b)} := by
  ext z
  change e (normalTubeCollapse Q S (f z))=e (b : OnePoint (NormalBall s)) ↔ _
  rw [e.injective.eq_iff]
  change f z∈normalTubeCollapse Q S ⁻¹' {(b : OnePoint (NormalBall s))} ↔ _
  rw [normalTubeCollapse_fibre,metric_original_slice_range]
  rfl

omit [IsManifold JFour ∞ X] in
/-- SAME whole physical intersection set is the image of the actual incidence-map fibre. -/
theorem collapsedSphereMap_physical_intersection (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (e : OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo)
    (f : C(CleanSphereArcs.SphereTwo,X)) (b : NormalBall s) :
    range f ∩ range (sliceMap Q S b)=
      f '' (collapsedSphereMap Q S e f ⁻¹' {e (b : OnePoint (NormalBall s))}) := by
  rw [collapsedSphereMap_fibre]
  ext x
  constructor
  · rintro ⟨⟨z,rfl⟩,hg⟩
    exact ⟨z,hg,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,rfl⟩,hz⟩

omit [IsManifold JFour ∞ X] in
/-- The true sphere target and both continuous source maps are produced from original data only. -/
theorem original_collapsed_sphere_consumer (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q) (b : NormalBall s) :
    ∃ e : OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo,
      ∀ f : C(CleanSphereArcs.SphereTwo,X),
      ∃ (F : C(CleanSphereArcs.SphereTwo,OnePoint (NormalBall s)))
        (G : C(CleanSphereArcs.SphereTwo,CleanSphereArcs.SphereTwo)),
        (∀ z,F z=normalTubeCollapse Q S (f z)) ∧
        (∀ z,G z=e (F z)) ∧
        G ⁻¹' {e (b : OnePoint (NormalBall s))}={z | f z∈range (sliceMap Q S b)} ∧
        range f ∩ range (sliceMap Q S b)=f '' (G ⁻¹' {e (b : OnePoint (NormalBall s))}) := by
  have hs : 0<s := lt_of_le_of_lt (norm_nonneg b.val) b.property
  let e := normalDiskOnePointSphere s hs
  refine ⟨e,?_⟩
  intro f
  exact ⟨collapsedSheetMap Q S f,collapsedSphereMap Q S e f,fun _=>rfl,fun _=>rfl,
    collapsedSphereMap_fibre Q S e f b,collapsedSphereMap_physical_intersection Q S e f b⟩

end Poincare4D.ActualOriginalNormalTubeCollapse
#print axioms Poincare4D.ActualOriginalNormalTubeCollapse.original_collapsed_sphere_consumer
