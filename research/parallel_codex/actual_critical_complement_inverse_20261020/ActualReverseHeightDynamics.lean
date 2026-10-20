import ActualMovedBeltCriticalCrossing

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualCriticalComplementInverse
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalShellField ActualCriticalBeltBarrier
open ProperCobordism NativeComparisonTransport ActualSmoothMorseNormalProducts
open ActualCriticalSafeSlab ActualRadialExteriorPatch CountableMorseSupplier ActualCriticalBarrierFlow

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {c ρ : ℝ}
  {Dq : MorseChart 5 2 two_le_five c fiveModel g}
  {F : ActualRadialExteriorField Dq (safeSlab Dq ρ) (matchingAnnulus Dq ρ)}
  (Φ : ActualRadialExteriorFlow F)

omit [T2Space P] in
/-- Real negative-time bounds follow from the SAME actual global height
monotonicity and height-minus-time antitonicity. -/
theorem height_backward_bounds (D₀ : OriginalMorseData U g f₀ f₁)
    (x : CappedCylinder (U:Set P)) {t:ℝ} (ht:t≤0) :
    g x+t≤g (Φ.flow x t) ∧ g (Φ.flow x t)≤g x := by
  have hu := Φ.height_monotone D₀ x ht
  have hl := Φ.height_sub_time_antitone D₀ x ht
  change g (Φ.flow x t)≤g (Φ.flow x 0) at hu
  change g (Φ.flow x 0)-0≤g (Φ.flow x t)-t at hl
  rw [Φ.initial] at hu hl
  exact ⟨by linarith,hu⟩

omit [T2Space P] in
theorem height_mem_reverse_crossing_slab (D₀ : OriginalMorseData U g f₀ f₁)
    (x : CappedCylinder (U:Set P)) (hx:g x=c+handleHeight Dq/2)
    {t:ℝ} (ht:t∈Icc (-((c+handleHeight Dq/2)-(c-handleHeight Dq))) 0) :
    Φ.flow x t∈criticalSlab Dq := by
  have hb := height_backward_bounds Φ D₀ x ht.2
  rw [hx] at hb
  exact ⟨by linarith [hb.1,ht.1],hb.2⟩

omit [T2Space P] in
/-- The actual radius derivative remains zero under the REVERSE clock. -/
theorem hasDerivAt_reverse_radius_zero
    (hρ:0<ρ) (hρr:ρ<handleRadius Dq) (x:CappedCylinder (U:Set P)) {t:ℝ}
    (ht:Φ.flow x (-t)∈matchingAnnulus Dq ρ) :
    HasDerivAt (fun s => actualRadiusSq Dq (Φ.flow x (-s))) 0 t := by
  change HasDerivAt ((fun s => actualRadiusSq Dq (Φ.flow x s)) ∘ Neg.neg) 0 t
  have h := (hasDerivAt_radiusSq_flow_zero Φ hρ hρr x ht).comp t (hasDerivAt_id t).neg
  simpa only [zero_mul] using h

omit [T2Space P] in
theorem reverse_radius_constant_on_interval
    (hρ:0<ρ) (hρr:ρ<handleRadius Dq) (x:CappedCylinder (U:Set P))
    {u v:ℝ} (huv:u≤v)
    (hregion:∀s∈Icc u v,Φ.flow x (-s)∈openShellAnnulus Dq ρ ∩ criticalSlab Dq) :
    actualRadiusSq Dq (Φ.flow x (-v))=actualRadiusSq Dq (Φ.flow x (-u)) := by
  have hd : ∀s∈Icc u v,
      HasDerivAt (fun z => actualRadiusSq Dq (Φ.flow x (-z))) 0 s :=
    fun s hs => hasDerivAt_reverse_radius_zero Φ hρ hρr x
      (openShellAnnulus_slab_subset_matching Dq (hregion s hs))
  exact constant_of_has_deriv_right_zero
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s ⟨hs.1,hs.2.le⟩).hasDerivWithinAt) v ⟨huv,le_rfl⟩

end Poincare4D.ActualCriticalComplementInverse
