import MovingUpperIsolation
import CollarIsolationCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualOriginalFamilyProtectedQ
open ActualOriginalCollarSheetIsolation
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open OpenEqOnWhitneyCollar ActualTransverseSphereCornerChart PrescribedLocalCornerPatch
open SameRichCollarGenericDisk ActualCollarImmersionBridge CollarFillingInsertion CleanSphereArcs
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The lower boundary equation cannot hold at an interior lens point. -/
theorem interior_lens_second_ne_upper {z : Plane} (hz : z ∈ interior lens) : z.2 ≠ z.1*(1-z.1) := by
  intro he
  have hf := (lens_frontier_iff ⟨z,interior_subset hz⟩).mpr (Or.inr he)
  exact hf.2 hz

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {gammaL gammaR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A gammaL gammaR}
  (W : OpenWholeCollar O T Q S a b E) {F : C(Lens,X)} {N : Set Plane}
  (B : ProtectedGenericDisk W.collar F N)

theorem original_upper_moving_avoidance (t : unitInterval) :
    ∀ᶠ z : Plane in 𝓝 (upper t),
      z ∈ interior lens → B.beta (planeCoordinates.symm z) ∉ range (normalSlice Q S b) := by
  have hp : upper t ∈ frontier lens :=
    (lens_frontier_iff (lensUpper t)).mpr (Or.inr rfl)
  filter_upwards [original_upper_moving_sheet_eventually W t.property,
    isOpen_interior.mem_nhds (B.frontier_K hp)] with z hz hK hzin hhit
  have he : B.beta (planeCoordinates.symm z) = W.collar.map z := B.eq_open hK
  rw [he] at hhit
  exact interior_lens_second_ne_upper hzin (hz.mp hhit)

/-- Opposite open arc avoidance concerns the WHOLE selected first sphere,
not only a finite point list or a tangent plane. -/
theorem original_lower_value_avoids_moving
    (f g : C(CleanSphereArcs.SphereTwo,X))
    (hg : ∀ u, g u = normalSlice Q S b (cellBoundary3Sphere.symm u))
    (hA : SphereSheetArcConclusion f g (A.arcs.leftExtension 0)
      (A.arcs.leftExtension 1) A.arcs.pair)
    (t : unitInterval) (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    B.beta (planeCoordinates.symm (WholeWhitneyCollar.diam t)) ∉ range (normalSlice Q S b) := by
  rw [B.left t,←A.arcs.left_agrees t]
  rcases hA with ⟨_,_,_,_,hlf,_,ha,_⟩
  intro hhit
  obtain ⟨q,hq⟩ := hhit
  apply ha t ht0 ht1
  refine ⟨hlf t,⟨cellBoundary3Sphere q,?_⟩⟩
  rw [hg]
  simpa only [Homeomorph.symm_apply_apply] using hq

theorem original_lower_moving_avoidance
    (f g : C(CleanSphereArcs.SphereTwo,X))
    (hg : ∀ u, g u = normalSlice Q S b (cellBoundary3Sphere.symm u))
    (hA : SphereSheetArcConclusion f g (A.arcs.leftExtension 0)
      (A.arcs.leftExtension 1) A.arcs.pair)
    (t : unitInterval) :
    ∀ᶠ z : Plane in 𝓝 (WholeWhitneyCollar.diam t),
      z ∈ interior lens → B.beta (planeCoordinates.symm z) ∉ range (normalSlice Q S b) := by
  by_cases ht0 : t = 0
  · subst t
    simpa [upper,WholeWhitneyCollar.diam] using original_upper_moving_avoidance W B 0
  by_cases ht1 : t = 1
  · subst t
    simpa [upper,WholeWhitneyCollar.diam] using original_upper_moving_avoidance W B 1
  have hv := original_lower_value_avoids_moving W B f g hg hA t ht0 ht1
  have hc : Continuous (fun z : Plane => B.beta (planeCoordinates.symm z)) :=
    B.smooth.continuous.comp planeCoordinates.symm.continuous
  have ho := (normalSlice_closedEmbedding Q S b).isClosed_range.isOpen_compl.preimage hc
  filter_upwards [ho.mem_nhds hv] with z hz _
  exact hz

/-- A genuine open boundary germ whose interior avoids the entire moving sphere. -/
theorem original_moving_collar_isolation
    (f g : C(CleanSphereArcs.SphereTwo,X))
    (hg : ∀ u, g u = normalSlice Q S b (cellBoundary3Sphere.symm u))
    (hA : SphereSheetArcConclusion f g (A.arcs.leftExtension 0)
      (A.arcs.leftExtension 1) A.arcs.pair) :
    ∃ G : Set ℂ, IsOpen G ∧ (planeCoordinates⁻¹'frontier lens)⊆G ∧
      G⊆planeCoordinates⁻¹'interior B.K ∧
      ∀ z∈G, planeCoordinates z∈interior lens → B.beta z∉range (normalSlice Q S b) := by
  let good : Set Plane := {z | z ∈ interior lens →
    B.beta (planeCoordinates.symm z) ∉ range (normalSlice Q S b)}
  have hgood : frontier lens ⊆ interior good := by
    intro p hp
    apply mem_interior_iff_mem_nhds.mpr
    obtain ⟨t,ht|ht⟩ := frontier_lens_edges hp
    · rw [ht]
      exact original_lower_moving_avoidance W B f g hg hA t
    · rw [ht]
      exact original_upper_moving_avoidance W B t
  refine ⟨planeCoordinates ⁻¹' (interior B.K ∩ interior good),
    (isOpen_interior.inter isOpen_interior).preimage planeCoordinates.continuous,?_,?_,?_⟩
  · intro z hz
    exact ⟨B.frontier_K hz,hgood hz⟩
  · intro z hz
    exact hz.1
  · intro z hz hzin
    have hg := (interior_subset hz.2) hzin
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hg

#print axioms original_moving_collar_isolation
end Poincare4D.ActualOriginalFamilyProtectedQ
