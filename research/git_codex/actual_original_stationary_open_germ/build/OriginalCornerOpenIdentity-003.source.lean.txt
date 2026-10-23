import OriginalStationaryOpenGermTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualOriginalStationaryOpenGerm
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open NormalTubeParallelTransversality ActualNativeStartData PrescribedLocalCornerPatch
open ActualOriginalStationarySourceChart ActualHalfDiskLensCoordinates
open ActualHalfDiskSmoothDomainExtension WhitneyBoundaryRealization
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b}

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- Both endpoint extensions come from the actual two-sided corner patches,
not from a continuity extrapolation of the closed edge identity. -/
theorem collar_left_expanded (C : WholeCollar O T Q S a b A) :
    ∃ η : ℝ, 0 < η ∧ ∀ t ∈ Ioo (-η) (1+η),
      C.map (diam t) = A.arcs.leftExtension t := by
  rcases C.corners with ⟨⟨C0,e0,d0,K0,hd0,he0,hP0,_,_,h0⟩,
    ⟨C1,e1,d1,K1,hd1,he1,hP1,_,_,h1⟩⟩
  refine ⟨min d0 d1, lt_min hd0 hd1, ?_⟩
  intro t ht
  have hm0 := min_le_left d0 d1
  have hm1 := min_le_right d0 d1
  by_cases ht0 : t < 0
  · have hz : (t,0) ∈ openSquare d0 := by
      change t ∈ Ioo (-2*d0) (2*d0) ∧ (0:ℝ) ∈ Ioo (-2*d0) (2*d0)
      constructor <;> constructor <;> linarith [ht.1]
    have he := hP0.first_edge t (by rw [abs_of_neg ht0]; linarith [ht.1])
    have hc : C.map (diam t) = K0 (t,0) := by
      simpa [cornerSourceZero, WholeWhitneyCollar.diam] using h0 (t,0) hz
    exact hc.trans he
  · by_cases ht1 : t ≤ 1
    · exact C.left t ⟨le_of_not_gt ht0,ht1⟩
    · have hn : 1-t < 0 := by linarith
      have hz : (1-t,0) ∈ openSquare d1 := by
        change 1-t ∈ Ioo (-2*d1) (2*d1) ∧ (0:ℝ) ∈ Ioo (-2*d1) (2*d1)
        constructor <;> constructor <;> linarith [ht.2]
      have he := hP1.first_edge (1-t) (by rw [abs_of_neg hn]; linarith [ht.2])
      have hc : C.map (diam t) = K1 (1-t,0) := by
        simpa [cornerSourceOne, WholeWhitneyCollar.diam] using h1 (1-t,0) hz
      simpa only [sub_sub_cancel] using hc.trans he

/-- The same protected beta inherits the open extension by its actual K germ. -/
theorem beta_left_open (C : WholeCollar O T Q S a b A)
    {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}
    (B : ProtectedGenericDisk C F N) :
    ∃ U : Set ℝ, IsOpen U ∧ Icc (0:ℝ) 1 ⊆ U ∧
      ∀ t ∈ U, B.beta (planeCoordinates.symm (diam t)) = A.arcs.leftExtension t := by
  obtain ⟨η,hη,hcoll⟩ := collar_left_expanded C
  let U : Set ℝ := Ioo (-η) (1+η) ∩ diam ⁻¹' interior B.K
  have hU : IsOpen U := isOpen_Ioo.inter
    (isOpen_interior.preimage (continuous_id.prodMk continuous_const))
  refine ⟨U,hU,?_,?_⟩
  · intro t ht
    refine ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
    exact B.frontier_K ((CollarFillingInsertion.lens_frontier_iff (lensDiam ⟨t,ht⟩)).mpr (Or.inl rfl))
  · intro t ht
    exact (B.eq_open ht.2).trans (hcoll t ht.1)

end Poincare4D.ActualOriginalStationaryOpenGerm
