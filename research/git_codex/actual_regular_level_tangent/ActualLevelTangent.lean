import AmbientLevelTangent
import BoundaryTangentRightInverse

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularLevelTangent
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open ActualRegularMiddleLevelSmooth
open DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
  (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (c : ℝ)
  (hrI : ∀ w : FullLevel U g c, nativeModel.IsInteriorPoint w.val →
    ¬IsCriticalPointAt nativeModel g w.val)
  (hrB : ∀ p : P, g (bottom (U : Set P) p)=c →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P => g (bottom (U : Set P) x)) p)
  (hrT : ∀ p : U, g (top (U : Set P) p)=c →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U => g (top (U : Set P) x)) p)

/-- Original-data immersion theorem on the SAME full-level atlas. The
linear left inverse is built by actual level chart formulas, not assumed. -/
theorem actualFullLevel_inclusion_derivative_injective (w : FullLevel U g c) :
    let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
    Injective (mfderiv (𝓡∂ 4) nativeModel
      (Subtype.val : FullLevel U g c → CappedCylinder (U : Set P)) w) :=
  inclusion_derivative_injective nativeModel (fun x => g x=c) (actualEnds U)
    (fullLevelSmoothChartData U g hg c hrI hrB hrT) w

/-- Differentiating the actual original level identity gives the zero
composition dg∘dι. -/
theorem actualFullLevel_derivative_comp_inclusion (w : FullLevel U g c) :
    let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
    (mfderiv nativeModel 𝓘(ℝ,ℝ) g w.val).comp
      (mfderiv (𝓡∂ 4) nativeModel
        (Subtype.val : FullLevel U g c → CappedCylinder (U : Set P)) w) = 0 := by
  let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
  change (mfderiv nativeModel 𝓘(ℝ,ℝ) g w.val).comp
      (mfderiv (𝓡∂ 4) nativeModel
        (Subtype.val : FullLevel U g c → CappedCylinder (U : Set P)) w) = 0
  have hi := (actualFullLevel_native_inclusion_smooth U g hg c hrI hrB hrT).mdifferentiableAt (by simp) (x := w)
  have hc := mfderiv_comp w (hg.contMDiffAt.mdifferentiableAt (by simp)) hi
  have heq : g ∘ (Subtype.val : FullLevel U g c → CappedCylinder (U : Set P)) =
      fun _ : FullLevel U g c => c := funext (fun y => y.property)
  rw [heq,mfderiv_const] at hc
  exact hc.symm

/-- Real range containment in the native original differential's kernel. -/
theorem actualFullLevel_inclusion_range_le_ker (w : FullLevel U g c) :
    let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
    (mfderiv (𝓡∂ 4) nativeModel
      (Subtype.val : FullLevel U g c → CappedCylinder (U : Set P)) w).range ≤
      (mfderiv nativeModel 𝓘(ℝ,ℝ) g w.val).ker := by
  let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
  change (mfderiv (𝓡∂ 4) nativeModel
    (Subtype.val : FullLevel U g c → CappedCylinder (U : Set P)) w).range ≤ _
  intro v hv
  obtain ⟨u,rfl⟩ := hv
  change (mfderiv nativeModel 𝓘(ℝ,ℝ) g w.val)
    ((mfderiv (𝓡∂ 4) nativeModel
      (Subtype.val : FullLevel U g c → CappedCylinder (U : Set P)) w) u)=0
  exact congrArg (fun L => L u) (actualFullLevel_derivative_comp_inclusion U g hg c hrI hrB hrT w)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
include hg hrI hrB hrT in
/-- Nonzero ambient derivative at every actual level point, including both
physical ends. Boundary regularity is consumed via the already-proved real
end tangent right inverses; whole-W boundarylessness is not assumed. -/
theorem actualFullLevel_native_derivative_ne_zero (w : FullLevel U g c) :
    mfderiv nativeModel 𝓘(ℝ,ℝ) g w.val ≠ 0 := by
  rcases nativeModel.isInteriorPoint_or_isBoundaryPoint w.val with hi|hb
  · exact hrI w hi
  · have he : actualEnds U w.val := by
      change w.val ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P))
      rw [← CappedBoundary.boundary_eq_ends (E := Euclidean4) U]
      exact hb
    rcases he with ⟨p,hp⟩|⟨p,hp⟩
    · have hc : g (bottom (U : Set P) p)=c := by rw [hp];exact w.property
      obtain ⟨R,hR,_⟩ := ActualBoundaryPreservingLevelFlow.bottom_tangent_rightInverse
        U g hg p (hrB p hc)
      intro hz
      have hzero : mfderiv nativeModel 𝓘(ℝ,ℝ) g (bottom (U : Set P) p)=0 := by rw [hp];exact hz
      rw [hzero,ContinuousLinearMap.zero_comp] at hR
      have hh : (0 : ℝ)=1 := congrArg (fun L => L (1 : ℝ)) hR
      exact (zero_ne_one : (0 : ℝ)≠1) hh
    · have hc : g (top (U : Set P) p)=c := by rw [hp];exact w.property
      obtain ⟨R,hR,_⟩ := ActualBoundaryPreservingLevelFlow.top_tangent_rightInverse
        U g hg p (hrT p hc)
      intro hz
      have hzero : mfderiv nativeModel 𝓘(ℝ,ℝ) g (top (U : Set P) p)=0 := by rw [hp];exact hz
      rw [hzero,ContinuousLinearMap.zero_comp] at hR
      have hh : (0 : ℝ)=1 := congrArg (fun L => L (1 : ℝ)) hR
      exact (zero_ne_one : (0 : ℝ)≠1) hh

end Poincare4D.ActualRegularLevelTangent
