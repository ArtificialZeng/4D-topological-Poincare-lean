import ActualProtectedCrossing

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualCriticalBarrierFlow
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalShellField ActualCriticalBeltBarrier
open ProperCobordism NativeComparisonTransport ActualSmoothMorseNormalProducts
open ActualCriticalSafeSlab ActualRadialExteriorPatch CountableMorseSupplier
open ProperJointHandles OriginalSmoothSphereTubes

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- Actual original data supplies the safe-set field, the true complete flow,
and protected original critical crossing. Only genuine original singleton and
whole-window physical-end regularity remain. No field, flow, no-entry or
trajectory-agreement certificate is a final input. -/
theorem exists_joint_protected_critical_flow (D₀ : OriginalMorseData U g f₀ f₁)
    (J : JointFamily U g f₀ f₁ a b N)
    (q : {x : CappedCylinder (U:Set P) | g x∈Icc a b ∧ IsCriticalPointAt nativeModel g x})
    (hq : J.interior.k q=2) {ρ : ℝ} (hρ : 0<ρ)
    (hρr : ρ<handleRadius (indexTwoChart (J.interior.D q) hq))
    (hOnly : ∀x∈criticalSlab (indexTwoChart (J.interior.D q) hq),
      IsCriticalPointAt nativeModel g x → x=q.val)
    (hB : ∀x:P, f₀ x∈Icc
      (g q.val-handleHeight (indexTwoChart (J.interior.D q) hq))
      (g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2) →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT : ∀x:U, f₁ x∈Icc
      (g q.val-handleHeight (indexTwoChart (J.interior.D q) hq))
      (g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2) →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    let Dq := indexTwoChart (J.interior.D q) hq
    let ell := g q.val-handleHeight Dq
    let upper := g q.val+handleHeight Dq/2
    ∃F : ActualRadialExteriorField Dq (safeSlab Dq ρ) (matchingAnnulus Dq ρ),
      ∃Φ : ActualRadialExteriorFlow F,
        ∀x, g x=ell → x∉closedChartBall Dq (barrierRadius Dq ρ) →
          (∀t∈Icc (0:ℝ) (upper-ell),
            Φ.flow x t∉closedChartBall Dq (barrierRadius Dq ρ) ∧
            Φ.flow x t∈safeSlab Dq ρ ∧ g (Φ.flow x t)=g x+t) ∧
          g (Φ.flow x (upper-ell))=g q.val+(handleRadius Dq)^2/2 := by
  obtain ⟨F⟩ := exists_joint_safe_slab_field D₀ J q hq hρ hρr hOnly hB hT
  obtain ⟨Φ⟩ := F.has_complete_flow
  refine ⟨F,Φ,?_⟩
  intro x hx hav
  constructor
  · intro t ht
    exact ⟨flow_avoids_closed_barrier Φ D₀ hρ hρr x hx hav ht,
      flow_mem_safeSlab Φ D₀ hρ hρr x hx hav ht,
      flow_original_height_eq Φ D₀ hρ hρr x hx hav ht⟩
  · exact flow_reaches_original_outgoing Φ D₀ hρ hρr x hx hav

end Poincare4D.ActualCriticalBarrierFlow
