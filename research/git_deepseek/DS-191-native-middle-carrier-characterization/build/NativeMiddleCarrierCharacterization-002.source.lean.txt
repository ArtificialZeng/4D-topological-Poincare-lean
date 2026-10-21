import NativeMiddleField
import NativeMiddleCarrierCharacterizationTarget

/-!
# DS191: actual middle-carrier characterization

On the ACTUAL oriented tube of an ACTUAL middle field, the EXISTING closed flow
carrier is exactly the closed height slab together with the closed `ζ`-normal
ball.  Both directions use `≤`, so the endpoint `‖c.ζ x‖ = c.δ'` belongs to the
carrier.  No compactness, successful-member or `ζ`-lower-bound input is used:
the only inputs are the raw numerical/regular-domain `c.Parameters` fields and
the actual smooth `g`.

The forward (carrier → norm bound) direction opens the carrier witness in
`CancelMiddleTube.qTubeCoordinates`, uses the chart left inverse to identify it
with `nativeTransverseCoordinates F hq c.c₂ x`, and converts the quadratic
`morseNorm` bound through the honest normal identity
`morseNorm 5 w ^ 2 = 2 * ‖c.ζ x‖ ^ 2 + 2 * c.ν`.

The reverse (bounds → carrier) direction uses the actual chart witness
`w = nativeTransverseCoordinates F hq c.c₂ x`, `TransverseField.tube_w_spec`
and the signed orientation from `c.orientedTube`, then squares the closed
norm bound.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeRelativeCriticalSwap.NativeMiddleCarrierCharacterization
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets CancelModel NativeMiddleField
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- CP1: the honest normal identity on the actual quotient chart, derived from
the actual level equation and the split of `morseNorm` into negative and
positive parts.  No assumed normal equality. -/
private theorem morseNorm_sq_coordinates
    {crit : Finset (CappedCylinder (U:Set P))}
    (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D)
    {q : CappedCylinder (U:Set P)} (hq : q∈crit)
    (c : Parameters D F hq) (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {x : CappedCylinder (U:Set P)} (hx : x∈c.orientedTube) :
    morseNorm 5 (nativeTransverseCoordinates F hq c.c₂ x)^2 = 2*‖c.ζ x‖^2+2*c.ν := by
  have hs := TransverseField.normSq_negPart_w F hq hg c.hc₂ c.hreg c.hc₂ab hx.1
  rw [morseNorm_sq_eq_negPart_add_posPart (D.chart q hq).hk, hs]
  change ‖c.ζ x‖^2+2*c.ν+‖c.ζ x‖^2 = 2*‖c.ζ x‖^2+2*c.ν
  ring

/-- CP2: actual carrier membership gives the closed `ζ`-normal bound.  The
carrier witness in `qTubeCoordinates` is identified with the actual transverse
coordinate by the chart left inverse. -/
private theorem norm_ζ_le_of_mem_carrier
    {crit : Finset (CappedCylinder (U:Set P))}
    (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D)
    {q : CappedCylinder (U:Set P)} (hq : q∈crit)
    (c : Parameters D F hq) (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {x : CappedCylinder (U:Set P)} (hmem : x∈c.carrier) (hx : x∈c.orientedTube) :
    ‖c.ζ x‖≤c.δ' := by
  have hmem' : x∈CancelMiddleTube.closedFlowTube F hq c.hkq
      (c.c₁-c.η/2) (c.c₂+c.η/2) c.c₂ c.δ' c.ν c.σ := hmem
  obtain ⟨-, y, hy, hyx⟩ := hmem'
  change (D.chart q hq).χ y = F.π c.c₂ x at hyx
  have hyrm := CancelMiddleTube.morseNorm_lt_rm_of_mem_qTubeCoordinates hq
    c.hkq c.hwidth hy
  have hw : nativeTransverseCoordinates F hq c.c₂ x = y := by
    unfold nativeTransverseCoordinates
    rw [← hyx,
      (D.chart q hq).χ.left_inv ((D.chart q hq).hsrc y (hyrm.le.trans (D.hrm q hq).2))]
  have hquad : morseNorm 5 (nativeTransverseCoordinates F hq c.c₂ x)^2
      ≤ 2*c.δ'^2+2*c.ν := by
    rw [hw]
    exact hy.1
  have hid := morseNorm_sq_coordinates D F hq c hg hx
  have h2 : ‖c.ζ x‖^2≤c.δ'^2 := by linarith
  have h3 := Real.sqrt_le_sqrt h2
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq c.δ'_pos.le] at h3

/-- CP3: the closed height slab and the closed `ζ`-normal bound put the actual
point in the EXISTING closed flow carrier, using the actual chart witness. -/
private theorem mem_carrier_of_bounds
    {crit : Finset (CappedCylinder (U:Set P))}
    (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D)
    {q : CappedCylinder (U:Set P)} (hq : q∈crit)
    (c : Parameters D F hq) (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {x : CappedCylinder (U:Set P)}
    (hght : g x∈Icc (c.c₁-c.η/2) (c.c₂+c.η/2))
    (hζ : ‖c.ζ x‖≤c.δ') (hx : x∈c.orientedTube) : x∈c.carrier := by
  have hspec := TransverseField.tube_w_spec F hq hx.1
  have hid := morseNorm_sq_coordinates D F hq c hg hx
  have hsq : morseNorm 5 (nativeTransverseCoordinates F hq c.c₂ x)^2
      ≤ 2*c.δ'^2+2*c.ν := by
    rw [hid]
    have h2 : ‖c.ζ x‖^2≤c.δ'^2 := pow_le_pow_left₀ (norm_nonneg _) hζ 2
    linarith
  exact ⟨hght, nativeTransverseCoordinates F hq c.c₂ x, ⟨hsq, hx.2.le⟩, hspec.2⟩

/-- On the ACTUAL oriented tube, the existing closed flow carrier is exactly
the closed height slab together with the closed `ζ`-normal ball. -/
theorem mem_carrier_iff_of_mem_orientedTube [_instT2 : T2Space P]
    {crit : Finset (CappedCylinder (U:Set P))}
    (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D)
    {q : CappedCylinder (U:Set P)} (hq : q∈crit)
    (c : Parameters D F hq) (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (x : CappedCylinder (U:Set P)) (hx : x∈c.orientedTube) :
    (x∈c.carrier ↔
      g x∈Icc (c.c₁-c.η/2) (c.c₂+c.η/2) ∧ ‖c.ζ x‖≤c.δ') := by
  constructor
  · intro hmem
    exact ⟨hmem.1, norm_ζ_le_of_mem_carrier D F hq c hg hmem hx⟩
  · rintro ⟨hght, hζ⟩
    exact mem_carrier_of_bounds D F hq c hg hght hζ hx

end Poincare4D.NativeRelativeCriticalSwap.NativeMiddleCarrierCharacterization

namespace Poincare4D.NativeRelativeCriticalSwap.NativeMiddleCarrierCharacterizationTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- The exact frozen target, proved from the actual closed-carrier
characterization (both implications use `≤`). -/
theorem nativeMiddleCarrierCharacterizationTarget_proof [T2Space P] :
    nativeMiddleCarrierCharacterizationTarget (P := P) (U := U) (g := g) (a := a) (b := b) := by
  intro crit D F q hq c hg x hx
  exact Poincare4D.NativeRelativeCriticalSwap.NativeMiddleCarrierCharacterization.mem_carrier_iff_of_mem_orientedTube
    D F hq c hg x hx

end Poincare4D.NativeRelativeCriticalSwap.NativeMiddleCarrierCharacterizationTargets
