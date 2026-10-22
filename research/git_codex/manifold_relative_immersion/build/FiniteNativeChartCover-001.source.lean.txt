import ChartSupportedReplacement
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ManifoldRelativeImmersion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- A Euclidean coordinate inverse lands in the GENUINE interior of X.
Only the coordinate space is boundaryless; no such instance is assumed for X. -/
theorem inverse_chart_interior
    (e : PartialDiffeomorph JFour ICoord X CoreReembedding.WhitneyGeneralPosition.Ambient ∞)
    {v : CoreReembedding.WhitneyGeneralPosition.Ambient} (hv : v∈e.target) :
    JFour.IsInteriorPoint (e.symm v) := by
  exact ((e.symm.isLocalDiffeomorphAt ICoord JFour ∞ hv).isInteriorPoint_iff
    (by simp : (∞:ℕ∞ω)≠0)).mp BoundarylessManifold.isInteriorPoint

/-- Actual finite SOURCE cover from the original continuous map, compactness,
open source room, and genuine interior working image. Every selected chart is
native to X. The radius-three compact patch maps into that chart's source and
into the genuine manifold interior. Empty N is permitted, without Nonempty.
This is not yet the finite analytic replacement induction. -/
theorem finite_native_chart_cover (δ : ℂ→X) (hδ : Continuous δ)
    {N U : Set ℂ} (hN : IsCompact N) (hU : IsOpen U) (hNU : N⊆U)
    (hinterior : ∀ z∈N, JFour.IsInteriorPoint (δ z)) :
    ∃ (r : N→ℝ) (F : Finset N), (∀ z, 0<r z) ∧
      N⊆⋃ z∈F, ball (z:ℂ) (r z) ∧
      ∀ z : N, IsCompact (closedBall (z:ℂ) (3*r z)) ∧
        closedBall (z:ℂ) (3*r z)⊆U ∧
        MapsTo δ (closedBall (z:ℂ) (3*r z))
          ((chartAt (EuclideanHalfSpace 4) (δ z)).source ∩ JFour.interior X) := by
  have hi : IsOpen (JFour.interior X) := JFour.isOpen_interior (n:=∞) (by simp)
  have hsmall : ∀ z : N, ∃ r : ℝ, 0<r ∧
      closedBall (z:ℂ) (3*r)⊆ U ∩ δ ⁻¹'
        ((chartAt (EuclideanHalfSpace 4) (δ z)).source ∩ JFour.interior X) := by
    intro z
    let O := U ∩ δ ⁻¹' ((chartAt (EuclideanHalfSpace 4) (δ z)).source ∩ JFour.interior X)
    have hO : IsOpen O := hU.inter (((chartAt (EuclideanHalfSpace 4) (δ z)).open_source.inter hi).preimage hδ)
    have hzO : (z:ℂ)∈O := ⟨hNU z.2,mem_chart_source (EuclideanHalfSpace 4) (δ z),hinterior z z.2⟩
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hzO)
    refine ⟨ε/4,by positivity,?_⟩
    intro y hy
    apply hball
    change dist y (z:ℂ)<ε
    have hy' : dist y (z:ℂ)≤3*(ε/4) := hy
    linarith
  choose r hr hsub using hsmall
  obtain ⟨F,hF⟩ := hN.elim_finite_subcover (fun z : N=>ball (z:ℂ) (r z))
    (fun _=>isOpen_ball) (fun z hz=>mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hr ⟨z,hz⟩)⟩)
  refine ⟨r,F,hr,hF,?_⟩
  intro z
  exact ⟨isCompact_closedBall _ _,fun y hy=>(hsub z hy).1,fun y hy=>(hsub z hy).2⟩

/-- Concrete nested supports on every chosen source patch, with strict room
between the new compact core and open modification patch. -/
theorem nested_source_balls (z : ℂ) {r : ℝ} (hr : 0<r) :
    IsCompact (closedBall z r) ∧ IsOpen (ball z (2*r)) ∧
      closedBall z r⊆ball z (2*r) ∧ ball z (2*r)⊆closedBall z (2*r) ∧
      IsCompact (closedBall z (2*r)) ∧ closedBall z (2*r)⊆ball z (3*r) := by
  refine ⟨isCompact_closedBall _ _,isOpen_ball,?_,ball_subset_closedBall,isCompact_closedBall _ _,?_⟩
  · exact closedBall_subset_ball (by linarith)
  · exact closedBall_subset_ball (by linarith)

end Poincare4D.ManifoldRelativeImmersion
