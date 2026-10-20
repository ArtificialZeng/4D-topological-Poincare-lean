import ActualComplementHomeomorph

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualCriticalComplementInverse
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalShellField ActualCriticalBeltBarrier
open ProperCobordism NativeComparisonTransport ActualSmoothMorseNormalProducts
open ActualCriticalSafeSlab ActualRadialExteriorPatch CountableMorseSupplier ActualCriticalBarrierFlow
open ProperJointHandles OriginalSmoothSphereTubes

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- SAME original J/q data internally constructs the field, complete flow
and actual inverse homeomorphism of ORIGINAL ambient level complements.
Original singleton/end-window assumptions remain explicit. No field, flow,
backward safety or desired homeomorphism certificate is a final input. -/
theorem exists_joint_original_complement_homeomorph (D₀ : OriginalMorseData U g f₀ f₁)
    (J : JointFamily U g f₀ f₁ a b N)
    (q : {x : CappedCylinder (U:Set P) | g x∈Icc a b ∧ IsCriticalPointAt nativeModel g x})
    (hq : J.interior.k q=2) {ρ:ℝ} (hρ:0<ρ)
    (hρr:ρ<handleRadius (indexTwoChart (J.interior.D q) hq))
    (hOnly:∀x∈criticalSlab (indexTwoChart (J.interior.D q) hq),
      IsCriticalPointAt nativeModel g x → x=q.val)
    (hB:∀x:P,f₀ x∈Icc
      (g q.val-handleHeight (indexTwoChart (J.interior.D q) hq))
      (g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2) →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT:∀x:U,f₁ x∈Icc
      (g q.val-handleHeight (indexTwoChart (J.interior.D q) hq))
      (g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2) →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    let Dq := indexTwoChart (J.interior.D q) hq
    let ell := g q.val-handleHeight Dq
    let upper := g q.val+handleHeight Dq/2
    ∃F : ActualRadialExteriorField Dq (safeSlab Dq ρ) (matchingAnnulus Dq ρ),
      ∃Φ : ActualRadialExteriorFlow F,
        ∃E : originalLevelComplement Dq ρ ell ≃ₜ originalLevelComplement Dq ρ upper,
          (∀x,(E x).val=Φ.flow x.val (upper-ell)) ∧
          (∀y,(E.symm y).val=Φ.flow y.val (-(upper-ell))) ∧
          (∀x,((E x).val∈range (bottom (U:Set P)) ↔ x.val∈range (bottom (U:Set P))) ∧
            ((E x).val∈range (top (U:Set P)) ↔ x.val∈range (top (U:Set P)))) ∧
          (∀y,((E.symm y).val∈range (bottom (U:Set P)) ↔ y.val∈range (bottom (U:Set P))) ∧
            ((E.symm y).val∈range (top (U:Set P)) ↔ y.val∈range (top (U:Set P)))) := by
  obtain ⟨F⟩ := exists_joint_safe_slab_field D₀ J q hq hρ hρr hOnly hB hT
  obtain ⟨Φ⟩ := F.has_complete_flow
  refine ⟨F,Φ,protectedComplementHomeomorph Φ D₀ hρ hρr,?_,?_,?_,?_⟩
  · intro x
    rfl
  · intro y
    rfl
  · exact protectedComplementHomeomorph_ends Φ D₀ hρ hρr
  · exact protectedComplementHomeomorph_symm_ends Φ D₀ hρ hρr

end Poincare4D.ActualCriticalComplementInverse
