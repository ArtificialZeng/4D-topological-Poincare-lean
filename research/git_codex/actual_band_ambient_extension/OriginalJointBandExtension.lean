import ActualBandCobordismExtension

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology TopologicalSpace
open scoped Classical Manifold ContDiff

namespace Poincare4D.ActualBandAmbientExtension
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres ProperJointHandles
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport OriginalSmoothSphereTubes
open FramedSphereTransport TransverseSphereIntersections NormalTubeParallelTransversality
open ActualTubeParallelAmbientIsotopy CountableMorseSupplier

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {l u : ℝ} {N : Set (CappedCylinder (U:Set P))}
  (O : OriginalMorseData U g f₀ f₁) (J : JointFamily U g f₀ f₁ l u N)
  (p : {x : CappedCylinder (U:Set P) | g x∈Icc l u ∧ IsCriticalPointAt nativeModel g x})
  (hindex : J.interior.k p=2) {a b : ℝ}

/-- ORIGINAL-DATA terminal. The actual regular-band flow is produced from O;
the actual original JointFamily supplies all tube-interior/end protection.
No desired ambient map, complete flow, cutoff, support or end-fixing proof is
an input. The original smooth structure and three-stratum regular band remain
honest hypotheses, not a new smoothing or critical-crossing theorem. -/
theorem exists_original_joint_band_belt_extension
    (hreg : ∀x,g x∈Icc a b→¬IsCriticalPointAt nativeModel g x)
    (hBreg : ∀x,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg : ∀x,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x)
    (hs : g p.val+(handleRadius (indexTwoChart (J.interior.D p) hindex))^2/2∈Icc a b)
    (t : ℝ) (ht : t∈Ioo a b)
    (a' : NormalBall (handleRadius (indexTwoChart (J.interior.D p) hindex)))
    (ha' : ‖a'.val‖<handleRadius (indexTwoChart (J.interior.D p) hindex)/4) :
    let R := originalRegularBand O hreg hBreg hTreg
    ∃ B : SmoothTransportFamily U g O.smooth a b R,
      let _ := bandLevelChartedSpace R O.smooth t ⟨ht.1.le,ht.2.le⟩
      ∃G : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P),
        ∃C : Set (CappedCylinder (U:Set P)),
          IsCompact C ∧ C⊆g ⁻¹' Ioo a b ∧
          (∀x,x∉C→G x=x) ∧ (∀x,g (G x)=g x) ∧
          (∀x : FullLevel U g t,
            G x.val=(actualBandAmbientBeltDiffeomorph
              (indexTwoChart (J.interior.D p) hindex) hs B t ⟨ht.1.le,ht.2.le⟩ a' 1 x).val) ∧
          (∀v : CellBoundary 3,
            G (bandBeltSphere (indexTwoChart (J.interior.D p) hindex) hs B t ⟨ht.1.le,ht.2.le⟩ v).val=
              (actualBandParallelBeltSphere (indexTwoChart (J.interior.D p) hindex)
                hs B t ⟨ht.1.le,ht.2.le⟩ a' v).val) ∧
          ∀x,x∈range (bottom (U:Set P)) ∪ range (top (U:Set P))→G x=x := by
  obtain ⟨B⟩ := exists_original_morse_smooth_level_transport O hreg hBreg hTreg
  refine ⟨B,?_⟩
  exact exists_actual_band_belt_extension (indexTwoChart (J.interior.D p) hindex) hs B t
    ⟨ht.1.le,ht.2.le⟩ ht (joint_indexTwo_tube_native J p hindex) a' ha'

end Poincare4D.ActualBandAmbientExtension
