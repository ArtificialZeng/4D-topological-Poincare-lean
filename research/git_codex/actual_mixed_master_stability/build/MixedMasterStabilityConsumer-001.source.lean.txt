import MixedMasterStability
import FinitePatchAlgebra

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMixedMasterStability
open ManifoldRelativeImmersion ActualFixedSheetTransverseStep DifferentialGeometry.Topology

theorem original_mixed_stability_literal_raw_consumer :
  ∀ (P:Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (X:Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f:P→ℂ→X) (g:CellBoundary 3→X) (C:Set ℂ),
    IsCompact C → ContMDiff SphereModel JFour ∞ g →
    (∀ z∈C, ContMDiffAt (𝓘(ℝ,P).prod IPlane) JFour 1 (uncurry f) ((0:P),z)) →
    NativeMixedSurjectiveOn (f 0) g (C ×ˢ univ) →
    ∀ᶠ v in 𝓝 (0:P), NativeMixedSurjectiveOn (f v) g (C ×ˢ univ) := by
  exact mixedMasterStabilityTarget_holds

theorem original_mixed_open_gate_literal_raw_consumer :
  ∀ (P:Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (X:Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f:P→ℂ→X) (g:CellBoundary 3→X) (C:Set ℂ),
    IsCompact C → ContMDiff SphereModel JFour ∞ g →
    (∀ z∈C, ContMDiffAt (𝓘(ℝ,P).prod IPlane) JFour 1 (uncurry f) ((0:P),z)) →
    NativeMixedSurjectiveOn (f 0) g (C ×ˢ univ) →
    ∃ (V:Set P),IsOpen V ∧ (0:P)∈V ∧
      ∀ v∈V, NativeMixedSurjectiveOn (f v) g (C ×ˢ univ) := by
  exact mixedMasterOpenGateTarget_holds

open FiniteNativePatchFamily CoreReembedding.WhitneyGeneralPosition

/-- Concrete SAME actual ordered finite-family consumer. Zero really equals the
original d, and the returned radius stays inside the given smooth family ball.
There is no successful future mixed parameter among its inputs. -/
theorem finite_master_mixed_stability_ball
    (n:ℕ) (X:Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d:ℂ→X) (g:CellBoundary 3→X)
    (e:Fin n→PartialDiffeomorph JFour ICoord X Ambient ∞)
    (ρ:Fin n→ℂ→ℝ) (C:Set ℂ) (hC:IsCompact C)
    (hg:ContMDiff SphereModel JFour ∞ g) (r:ℝ) (hr:0<r)
    (hjoint:ContMDiffOn (JointModel n) JFour ∞
      (uncurry (masterFamily e ρ d)) (ball 0 r ×ˢ univ))
    (hreg:NativeMixedSurjectiveOn d g (C ×ˢ univ)) :
    ∃η:ℝ,0<η ∧ η≤r ∧ ∀v:Parameters n,‖v‖<η →
      NativeMixedSurjectiveOn (masterFamily e ρ d v) g (C ×ˢ univ) := by
  have hzero:masterFamily e ρ d 0=d:=ordered_zero e ρ d (List.finRange n)
  have hat:∀z∈C,ContMDiffAt (𝓘(ℝ,Parameters n).prod IPlane) JFour 1
      (uncurry (masterFamily e ρ d)) ((0:Parameters n),z) := by
    intro z _
    rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact (hjoint.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨by simpa only [mem_ball,dist_self] using hr,mem_univ z⟩)).of_le
      (by norm_num : (1:ℕ∞ω)≤∞)
  have hinit:NativeMixedSurjectiveOn (masterFamily e ρ d 0) g (C ×ˢ univ) := by
    rw [hzero];exact hreg
  obtain ⟨η,hη,hall⟩:=mixed_stability_ball (Parameters n) X (masterFamily e ρ d) g C hC hg hat hinit
  exact ⟨min η r,lt_min hη hr,min_le_right _ _,fun v hv=>hall v (hv.trans_le (min_le_left _ _))⟩
end Poincare4D.ActualMixedMasterStability
#print axioms Poincare4D.ActualMixedMasterStability.original_mixed_stability_literal_raw_consumer
#print axioms Poincare4D.ActualMixedMasterStability.original_mixed_open_gate_literal_raw_consumer
#print axioms Poincare4D.ActualMixedMasterStability.finite_master_mixed_stability_ball
