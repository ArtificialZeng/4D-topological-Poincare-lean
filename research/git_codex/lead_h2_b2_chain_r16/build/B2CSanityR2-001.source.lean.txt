import B2CStatementsR2
import B2CProductSeedR2
import B2CSeedObstruction
import B2SOriginalDualBoundary

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem productAdmissibleR2 : AdmissibleInput productTriadR2 productBoundaryR2 :=
  ⟨productLower_nonempty, productUpper_nonempty, fun x _ => productDescentR2 x,
    fun x _ => productDescentR2 x⟩

theorem productSeedExistsR2 : Nonempty (MorseState productBoundaryR2) := ⟨productSeedR2⟩

theorem productNonvacuityR2 :
    ∃ (Z : RelTriad productCapR2) (D : BoundaryData Z),
      AdmissibleInput Z D ∧ Nonempty (MorseState D) ∧
      Z.lower.Nonempty ∧ Z.upper.Nonempty ∧ (interior Z.carrier).Nonempty := by
  obtain ⟨p,hp⟩ := productLower_nonempty
  refine ⟨productTriadR2, productBoundaryR2, productAdmissibleR2, productSeedExistsR2,
    productLower_nonempty, productUpper_nonempty, ⟨p, ?_⟩⟩
  change p ∈ interior (univ : Set (W productCapR2))
  simp

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {Z : RelTriad U}

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- This excludes the exact triad and prescription used in the old seed
counterexample, for every choice of its resident. -/
theorem singletonSeed_not_admissibleR2 [T2Space P] (p : W U) :
    ¬ AdmissibleInput (singletonSeedTriad p) (singletonSeedBoundary p) :=
  fun h => Set.not_nonempty_empty h.lower_nonempty

theorem frontier_regularR2 (D : BoundaryData Z) (hA : AdmissibleInput Z D)
    {x : W U} (hx : x ∈ frontier Z.carrier) : ¬ IsCriticalPointAt nativeModel D.base x := by
  intro h
  unfold IsCriticalPointAt at h
  have hr := hA.frontier_descent x hx
  have he : toFiveField (toNativeField D.Vref) = D.Vref :=
    funext (toFiveField_toNativeField D.Vref)
  rw [← he, toFiveField_rate D.base D.smooth, h, zero_apply, map_zero] at hr
  exact (lt_irrefl 0) hr

theorem b2s7R2_holds [T2Space P] (D : BoundaryData Z) : B2S7R2 D := by
  intro S C X h
  exact original_pairRemoval_of_cleared_defect_and_survivor_centers X h.hclear h.hOld h.hmark

theorem b2s1R2_of_old (D : BoundaryData Z) (h : B2S1 D) : B2S1R2 D := fun _ => h

theorem b2s7R2_of_old (D : BoundaryData Z) (h : B2S7 D) : B2S7R2 D :=
  fun S C X _ => h S C X

/-- The old lower leaf may still be used if its stronger cancellation input
has also been established. The repaired cancellation by itself is weaker. -/
theorem b2s3R2_of_old (D : BoundaryData Z) (h : B2S3 D) (hc : B2S7 D) : B2S3R2 D :=
  fun _ _ => h hc

theorem b2s6R2_of_old (D : BoundaryData Z) (h : B2S6 D) (hc : B2S7 D) : B2S6R2 D :=
  fun _ h4 h5 _ => h h4 h5 hc

theorem b2s8R2_of_old (D : BoundaryData Z) (h : B2S8 D)
    (h3 : B2S3 D) (h6 : B2S6 D) (hc : B2S7 D) : B2S8R2 D := by
  intro _
  refine ⟨h.1, ?_⟩
  intro h2 _ h4 h5 _ _
  exact h.2 h2 h3 h4 h5 h6 hc

/-- The compatibility adapter keeps the original endpoint result. -/
theorem b2R2_of_old (D : BoundaryData Z) (h1 : B2S1 D) (h2 : B2S2 D) (h3 : B2S3 D)
    (h4 : B2S4) (h5 : B2S5) (h6 : B2S6 D) (h7 : B2S7 D) (h8 : B2S8 D) : B2R2 D :=
  b2R2_of_leaves D (b2s1R2_of_old D h1) h2 (b2s3R2_of_old D h3 h7) h4 h5
    (b2s6R2_of_old D h6 h7) (b2s7R2_of_old D h7) (b2s8R2_of_old D h8 h3 h6 h7)

end Poincare4D.B2S
