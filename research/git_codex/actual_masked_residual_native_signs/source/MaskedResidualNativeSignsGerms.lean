import MaskedResidualNativeSignsTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMaskedResidualNativeSigns
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualOriginalFiniteMixedPlumbing ActualSameGMixedHitContinuation
open ActualMaskedCapSphereFeet ActualTwoCapCompressionSphere
open ActualCompressionHemisphereRank
open ActualCapCoordHemisphereIdentification

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual pointwise lower cap formulas on an OPEN height/norm room give the
true source neighborhood germ required by the native cap-sign dictionary. -/
theorem selectedSphere_lower_germ {cap : ℂ → X}
    {P : IsolatedDoublePointPacket cap sourceDisk}
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (G : CompatiblePlumbingData cap sourceDisk P) (χ : ℂ → ℝ)
    (ao κ : ℝ) (hao : 0<ao) (hκ : 0<κ) (hκao : κ<ao/2)
    (β : Circle) (δ a b : ℝ) (hP : fixedProfileFacts κ δ a b)
    (v : ℂ) (p : CellBoundary 3) (hp : CompressionSphere.sh p < -(1/2:ℝ))
    (hz : ‖CompressionSphere.capCoord p‖<1-ao) :
    selectedSphere c G χ κ β δ a b v =ᶠ[𝓝 p]
      (maskedParallel G χ v) ∘ CompressionSphere.capCoord := by
  have ho : IsOpen {q : CellBoundary 3 |
      CompressionSphere.sh q < -(1/2:ℝ) ∧ ‖CompressionSphere.capCoord q‖<1-ao} :=
    (isOpen_lt original_sh_smooth.continuous continuous_const).inter
      (isOpen_lt original_capCoord_smooth.continuous.norm continuous_const)
  filter_upwards [ho.mem_nhds ⟨hp,hz⟩] with q hq
  exact selectedSphere_lower_value c G χ ao κ hao hκ hκao β δ a b hP v q hq.1 hq.2

/-- The upper source germ uses the ACTUAL negative-parameter cap, with no
identification of reflected lower physical endpoints. -/
theorem selectedSphere_upper_germ {cap : ℂ → X}
    {P : IsolatedDoublePointPacket cap sourceDisk}
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (G : CompatiblePlumbingData cap sourceDisk P) (χ : ℂ → ℝ)
    (ao κ : ℝ) (hao : 0<ao) (hκ : 0<κ) (hκao : κ<ao/2)
    (β : Circle) (δ a b : ℝ) (hP : fixedProfileFacts κ δ a b)
    (v : ℂ) (p : CellBoundary 3) (hp : (1/2:ℝ)<CompressionSphere.sh p)
    (hz : ‖CompressionSphere.capCoord p‖<1-ao) :
    selectedSphere c G χ κ β δ a b v =ᶠ[𝓝 p]
      (maskedParallel G χ (-v)) ∘ CompressionSphere.capCoord := by
  have ho : IsOpen {q : CellBoundary 3 |
      (1/2:ℝ)<CompressionSphere.sh q ∧ ‖CompressionSphere.capCoord q‖<1-ao} :=
    (isOpen_lt continuous_const original_sh_smooth.continuous).inter
      (isOpen_lt original_capCoord_smooth.continuous.norm continuous_const)
  filter_upwards [ho.mem_nhds ⟨hp,hz⟩] with q hq
  exact selectedSphere_upper_value c G χ ao κ hao hκ hκao β δ a b hP v q hq.1 hq.2

omit [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X] in
/-- Exact true inverse-source coordinates and strict heights, supplied from
an actual interior disk foot. This reuses the full original hemisphere cover. -/
theorem actual_inverse_sources {cap g : ℂ → X} {C : Set ℂ} {η : ℝ}
    {f : ball (0:ℂ) η → ℂ → X}
    (e : ∀ v : ball (0:ℂ) η,oldMixed cap g C ≃ MixedPairs (f v) g sourceDisk C)
    (v : ball (0:ℂ) η) (j : oldMixed cap g C)
    (hl : ‖(e v j).val.1‖<1) (hu : ‖(e (negParameter v) j).val.1‖<1) :
    CompressionSphere.capCoord (lowerSource e v j)=(e v j).val.1 ∧
    CompressionSphere.capCoord (upperSource e v j)=(e (negParameter v) j).val.1 ∧
    CompressionSphere.sh (lowerSource e v j) < -(1/2:ℝ) ∧
    (1/2:ℝ)<CompressionSphere.sh (upperSource e v j) := by
  let foot (v : ball (0:ℂ) η) : disk := ⟨(e v j).val.1,(e v j).property.1⟩
  have hli : (foot v).val∈interior disk :=
    ball_subset_interior_closedBall (mem_ball_zero_iff.mpr hl)
  have hui : (foot (negParameter v)).val∈interior disk :=
    ball_subset_interior_closedBall (mem_ball_zero_iff.mpr hu)
  exact ⟨lowerHomeomorph_inverse_coordinate (foot v),
    upperHomeomorph_inverse_coordinate (foot (negParameter v)),
    (hemisphere_inverse_strict (foot v) hli).1,
    (hemisphere_inverse_strict (foot (negParameter v)) hui).2⟩

end Poincare4D.ActualMaskedResidualNativeSigns
#print axioms Poincare4D.ActualMaskedResidualNativeSigns.selectedSphere_lower_germ
#print axioms Poincare4D.ActualMaskedResidualNativeSigns.selectedSphere_upper_germ
#print axioms Poincare4D.ActualMaskedResidualNativeSigns.actual_inverse_sources
