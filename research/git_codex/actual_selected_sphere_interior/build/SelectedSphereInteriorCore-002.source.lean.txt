import SelectedSphereInteriorLiteral
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSelectedSphereInterior

open Set Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (ICoord JFour)
open ActualIncomingJointCollar ActualPhaseLiftCompression
open ActualMaskedTwoCapSphere (maskedTwoCapSphere)
open ActualMaskedCapSphereFeet (selectedSphere)

theorem jointSphereInteriorTarget_holds : jointSphereInteriorTarget := by
  intro X _ _ _ _ c cap κ Rchart β hκ hκR hSource hCap
  have hJoint (q : ℝ × ℂ) : JFour.IsInteriorPoint (jointCap c cap κ β q) := by
    by_cases hq : |‖q.2‖ - 1| < κ
    · have hMem : turnedArgument κ β q ∈ c.source := by
        apply hSource
        refine ⟨hq.trans hκR, ?_⟩
        simpa only [turnedArgument, norm_mul, Circle.norm_coe, phase_norm,
          one_mul, sub_self, abs_zero] using hκ.trans hκR
      have hLocal := PartialDiffeomorph.isLocalDiffeomorphAt ICoord JFour ∞ c hMem
      rw [jointCap, ite_eq_left hq]
      exact (hLocal.isInteriorPoint_iff (by simp)).mp BoundarylessManifold.isInteriorPoint
    · rw [jointCap, ite_eq_right hq]
      exact hCap q.2
  refine ⟨hJoint, ?_⟩
  intro θ ell p
  unfold twoLiftCompressionMap
  split <;> exact hJoint _

theorem selectedSphereInteriorTarget_holds : selectedSphereInteriorTarget := by
  intro X _ _ _ _ cap P G χ c κ Rchart β δ η a b etaSign
    hκ hκR hSource hCap hFixed hSign hSignEta
  obtain ⟨_, hTwoLift⟩ := jointSphereInteriorTarget_holds X c cap κ Rchart β hκ hκR hSource hCap
  obtain ⟨_, _, _, hJoint, hZero, _⟩ := hFixed
  let v0 : ball (0 : ℂ) η := ⟨0, mem_ball_self (hSign.trans hSignEta)⟩
  let F : ball (0 : ℂ) η × CellBoundary 3 → X :=
    fun q => selectedSphere c G χ κ β δ a b q.1.val q.2
  let O : Set (ball (0 : ℂ) η × CellBoundary 3) := F ⁻¹' JFour.interior X
  have hContinuous : Continuous F := hJoint
  have hOpen : IsOpen O :=
    hContinuous.isOpen_preimage _ (JFour.isOpen_interior (n := ∞) (by simp))
  have hAtZero : ({v0} : Set (ball (0 : ℂ) η)) ×ˢ (univ : Set (CellBoundary 3)) ⊆ O := by
    rintro ⟨v,p⟩ ⟨hv,_⟩
    have hv0 : v = v0 := Set.mem_singleton_iff.mp hv
    change JFour.IsInteriorPoint (selectedSphere c G χ κ β δ a b v.val p)
    rw [hv0]
    change JFour.IsInteriorPoint (maskedTwoCapSphere c G χ κ β δ a b 0 p)
    rw [hZero]
    exact hTwoLift _ _ p
  obtain ⟨W, V, hWOpen, _, hWZero, hV, hWV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hOpen hAtZero
  obtain ⟨d, hd, hdW⟩ := Metric.mem_nhds_iff.mp (hWOpen.mem_nhds (hWZero (mem_singleton v0)))
  let ν := min (d / 2) (etaSign / 2)
  have hν : 0 < ν := lt_min (by positivity) (by positivity)
  have hνSign : ν < etaSign := (min_le_right _ _).trans_lt (by linarith)
  have hνd : ν < d := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨ν, hν, hνSign, ?_⟩
  intro v hv p
  let w : ball (0 : ℂ) η := ⟨v, ball_subset_ball (hνSign.trans hSignEta).le hv⟩
  have hw : w ∈ ball v0 d := by
    change dist v (0 : ℂ) < d
    exact (mem_ball.mp hv).trans hνd
  change (w,p) ∈ O
  exact hWV ⟨hdW hw, hV (mem_univ p)⟩

end Poincare4D.ActualSelectedSphereInterior

#print axioms Poincare4D.ActualSelectedSphereInterior.jointSphereInteriorTarget_holds
#print axioms Poincare4D.ActualSelectedSphereInterior.selectedSphereInteriorTarget_holds
