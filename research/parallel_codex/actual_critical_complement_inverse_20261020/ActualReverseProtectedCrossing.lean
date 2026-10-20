import ActualReverseBarrierNoEntry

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
open DifferentialGeometry.Analysis.ODE

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {c ρ : ℝ}
  {Dq : MorseChart 5 2 two_le_five c fiveModel g}
  {F : ActualRadialExteriorField Dq (safeSlab Dq ρ) (matchingAnnulus Dq ρ)}
  (Φ : ActualRadialExteriorFlow F)

theorem reverse_flow_mem_safeSlab (D₀ : OriginalMorseData U g f₀ f₁)
    (hρ:0<ρ) (hρr:ρ<handleRadius Dq)
    (x:CappedCylinder (U:Set P)) (hx:g x=c+handleHeight Dq/2)
    (havoid:x∉closedChartBall Dq (barrierRadius Dq ρ))
    {t:ℝ} (ht:t∈Icc (-((c+handleHeight Dq/2)-(c-handleHeight Dq))) 0) :
    Φ.flow x t∈safeSlab Dq ρ :=
  ⟨height_mem_reverse_crossing_slab Φ D₀ x hx ht,
    fun ho => reverse_flow_avoids_closed_barrier Φ D₀ hρ hρr x hx havoid ht
      (openChartBall_subset_closedChartBall Dq _ ho)⟩

/-- True backward safety has been proved before dg=1 is used; the actual
negative-time height therefore equals original height plus actual time. -/
theorem reverse_flow_original_height_eq (D₀ : OriginalMorseData U g f₀ f₁)
    (hρ:0<ρ) (hρr:ρ<handleRadius Dq)
    (x:CappedCylinder (U:Set P)) (hx:g x=c+handleHeight Dq/2)
    (havoid:x∉closedChartBall Dq (barrierRadius Dq ρ))
    {t:ℝ} (ht:t∈Icc (-((c+handleHeight Dq/2)-(c-handleHeight Dq))) 0) :
    g (Φ.flow x t)=g x+t := by
  have hd : ∀s∈Icc t (0:ℝ),HasDerivAt (fun z => g (Φ.flow x z)-z) 0 s := by
    intro s hs
    have hsafe := reverse_flow_mem_safeSlab Φ D₀ hρ hρr x hx havoid ⟨ht.1.trans hs.1,hs.2⟩
    have hbase : HasDerivAt (g ∘ Φ.flow x) (1:ℝ) s := by
      have hb := hasDerivAt_df_comp_integralCurve g D₀.smooth F.V (Φ.integral x) s
      have hr : (mfderiv nativeModel 𝓘(ℝ,ℝ) g (Φ.flow x s) (F.V (Φ.flow x s)) : ℝ)=1 :=
        F.rate _ hsafe
      rw [hr] at hb
      exact hb
    change HasDerivAt ((g ∘ Φ.flow x)-id) 0 s
    simpa only [sub_self] using hbase.sub (hasDerivAt_id s)
  have hconst := constant_of_has_deriv_right_zero
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s ⟨hs.1,hs.2.le⟩).hasDerivWithinAt) 0 ⟨ht.2,le_rfl⟩
  rw [Φ.initial,sub_zero] at hconst
  linarith

theorem reverse_flow_reaches_original_incoming (D₀ : OriginalMorseData U g f₀ f₁)
    (hρ:0<ρ) (hρr:ρ<handleRadius Dq)
    (x:CappedCylinder (U:Set P)) (hx:g x=c+handleHeight Dq/2)
    (havoid:x∉closedChartBall Dq (barrierRadius Dq ρ)) :
    g (Φ.flow x (-((c+handleHeight Dq/2)-(c-handleHeight Dq))))=c-handleHeight Dq := by
  have hT : 0≤(c+handleHeight Dq/2)-(c-handleHeight Dq) := by
    linarith [attachingHeight_pos Dq]
  have heq := reverse_flow_original_height_eq Φ D₀ hρ hρr x hx havoid
    ⟨le_rfl,neg_nonpos.mpr hT⟩
  rw [hx] at heq
  linarith

end Poincare4D.ActualCriticalComplementInverse
