import CompressionProfileJets

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualIncomingJointCollar
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open CoreReembedding.WhitneyGeneralPosition (Ambient)
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualRoundedCompressionProfiles ActualIncomingImmersedCap

/-- The entire cap hemisphere lies in the previously proved rank region of D,
including the rounded overlap beyond the old unit disk. -/
theorem capCoord_in_rank_region {ε a b:ℝ} (hε:0<ε) (hab:a<b) (hb:0<b) (hbh:b<1/2)
    (hm:∀ h,|h|≤b → |radialProfile a b h*Real.sqrt (1-h^2)-1|<ε/4)
    (p:CellBoundary 3) (hp:b≤|CompressionSphere.sh p|) :
    CompressionSphere.capCoord p∈closedBall (0:ℂ) 1 ∪ compactSourceCollar (ε/4) := by
  have hmb:=hm b (abs_of_pos hb).le
  rw [radialProfile_outer hab (abs_of_pos hb).ge] at hmb
  have hn:‖CompressionSphere.capCoord p‖≤capScale*Real.sqrt (1-b^2) := by
    change ‖capScale • CompressionSphere.sxy p‖≤_
    rw [norm_smul,Real.norm_of_nonneg capScale_pos.le,sphere_horizontal_radius]
    apply mul_le_mul_of_nonneg_left ?_ capScale_pos.le
    apply Real.sqrt_le_sqrt
    have hh:=sq_abs (CompressionSphere.sh p)
    have ha:=abs_nonneg (CompressionSphere.sh p)
    nlinarith
  by_cases hz:‖CompressionSphere.capCoord p‖≤1
  · exact Or.inl (mem_closedBall_zero_iff.mpr hz)
  · apply Or.inr
    change |‖CompressionSphere.capCoord p‖-1|≤ε/4
    rw [abs_of_pos (by linarith)]
    have hh:capScale*Real.sqrt (1-b^2)-1<ε/4 := lt_of_le_of_lt (le_abs_self _) hmb
    linarith

theorem roundedCompression_lower_mark {X:Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (c:PartialDiffeomorph ICoord JFour Ambient X ∞) (d:ℂ→X) (ε δ:ℝ) (β:Circle)
    {a b:ℝ} (hab:a<b) (hb:0<b) (p:CellBoundary 3) (hp:CompressionSphere.sh p≤-b) :
    roundedCompressionMap c d ε β (phaseClock δ b) (radialProfile a b) p=
      jointCap c d ε β (δ,CompressionSphere.capCoord p) := by
  rw [roundedCompressionMap,phaseClock_low δ hb hp,
    radialProfile_outer hab (by linarith [neg_le_abs (CompressionSphere.sh p)])]
  rfl

theorem roundedCompression_upper_mark {X:Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (c:PartialDiffeomorph ICoord JFour Ambient X ∞) (d:ℂ→X) (ε δ:ℝ) (β:Circle)
    {a b:ℝ} (hab:a<b) (hb:0<b) (p:CellBoundary 3) (hp:b≤CompressionSphere.sh p) :
    roundedCompressionMap c d ε β (phaseClock δ b) (radialProfile a b) p=
      jointCap c d ε β (2*Real.pi-δ,CompressionSphere.capCoord p) := by
  rw [roundedCompressionMap,phaseClock_high δ hb hp,
    radialProfile_outer hab (hp.trans (le_abs_self _))]
  rfl

theorem roundedCompression_middle_mark {X:Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (c:PartialDiffeomorph ICoord JFour Ambient X ∞) (d:ℂ→X) {ε δ:ℝ} (hε:0<ε) (β:Circle)
    {a b:ℝ} (hab:a<b) (hbh:b<1/2) (p:CellBoundary 3) (hp:|CompressionSphere.sh p|≤a) :
    roundedCompressionMap c d ε β (phaseClock δ b) (radialProfile a b) p=
      c.toPartialEquiv ((CompressionSphere.cylDir p:ℂ),(β:ℂ)*phase (phaseClock δ b (CompressionSphere.sh p))) := by
  have hr:0<Real.sqrt (1-(CompressionSphere.sh p)^2):=radius_pos hbh (hp.trans hab.le)
  have hs:CompressionSphere.sxy p≠0 := by
    apply norm_pos_iff.mp
    rw [sphere_horizontal_radius]
    exact hr
  have he:radialProfile a b (CompressionSphere.sh p) • CompressionSphere.sxy p=
      (CompressionSphere.cylDir p:ℂ) := by
    rw [radialProfile_inner hab hp,←sphere_horizontal_radius]
    simp [CompressionSphere.cylDir,hs,TorusNeighborhood.unitDir,div_eq_mul_inv,mul_comm]
  rw [roundedCompressionMap,he,jointCap_plateau c hε β d _ (by simp;positivity)]
end Poincare4D.ActualIncomingJointCollar
