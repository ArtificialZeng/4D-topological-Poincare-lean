import RetainedTorusTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRetainedCylinderGeometry
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualRoundedRetainedTorus ManifoldRelativeImmersion
open CanonicalSphereArcNormal ActualCompressionHemisphereRank
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

theorem window_abs_lt {a : ℝ} (h : heightWindow a) : |h.val|<a := by
  exact abs_lt.mpr h.property

theorem cylinder_radius_pos {a : ℝ} (ha : a<1) (q : Circle × heightWindow a) :
    0<Real.sqrt (1-q.2.val^2) := by
  apply Real.sqrt_pos.mpr
  have h := (window_abs_lt q.2).trans ha
  have hn := abs_nonneg q.2.val
  nlinarith [sq_abs q.2.val]

theorem cylinderPoint_height (a : ℝ) (ha : a<1) (q : Circle × heightWindow a) :
    CompressionSphere.sh (cylinderPoint a ha q)=q.2.val := rfl

theorem cylinderPoint_horizontal (a : ℝ) (ha : a<1) (q : Circle × heightWindow a) :
    CompressionSphere.sxy (cylinderPoint a ha q)=
      (Real.sqrt (1-q.2.val^2) : ℝ) • (q.1 : ℂ) := by
  apply Complex.ext <;> simp [CompressionSphere.sxy,CompressionSphere.sx,CompressionSphere.sy,
    cylinderPoint,cylinderVector,Complex.real_smul]

theorem cylinderPoint_direction (a : ℝ) (ha : a<1/2) (q : Circle × heightWindow a) :
    CompressionSphere.cylDir (cylinderPoint a (by linarith) q)=q.1 := by
  have hp : |CompressionSphere.sh (cylinderPoint a (by linarith) q)|≤1/2 := by
    rw [cylinderPoint_height]
    exact ((window_abs_lt q.2).trans ha).le
  rw [CompressionSphere.cylDir_eq hp]
  exact TorusNeighborhood.unitDir_eq _ _ _ (cylinder_radius_pos (by linarith) q)
    q.1 (cylinderPoint_horizontal a (by linarith) q)

/-- The actual original inverse on the literal open sphere band. -/
def bandInverse (a : ℝ) (p : sphereBand a) : Circle × heightWindow a :=
  (CompressionSphere.cylDir p.val,⟨CompressionSphere.sh p.val,abs_lt.mp p.property⟩)

def bandPoint (a : ℝ) (ha : a<1) (q : Circle × heightWindow a) : sphereBand a :=
  ⟨cylinderPoint a ha q,by
    change |CompressionSphere.sh (cylinderPoint a ha q)|<a
    rw [cylinderPoint_height]
    exact window_abs_lt q.2⟩

theorem bandInverse_bandPoint (a : ℝ) (ha : a<1/2) (q : Circle × heightWindow a) :
    bandInverse a (bandPoint a (by linarith) q)=q := by
  apply Prod.ext
  · exact cylinderPoint_direction a ha q
  · apply Subtype.ext
    exact cylinderPoint_height a (by linarith) q

/-- Surjectivity onto the actual band reuses the original C0 cylinder uniqueness
producer, with equality of height giving equality of the original cylinder phase. -/
theorem bandPoint_bandInverse (a : ℝ) (ha : a<1/2) (p : sphereBand a) :
    bandPoint a (by linarith) (bandInverse a p)=p := by
  apply Subtype.ext
  apply CompressionSphere.cylinder_injective (1 : Circle)
  · change |CompressionSphere.sh p.val|<1/2
    exact p.property.trans ha
  · exact p.property.trans ha
  · exact cylinderPoint_direction a ha (bandInverse a p)
  · unfold CompressionSphere.cylPhase
    rfl

end Poincare4D.ActualRetainedCylinderGeometry
#print axioms Poincare4D.ActualRetainedCylinderGeometry.bandPoint_bandInverse
