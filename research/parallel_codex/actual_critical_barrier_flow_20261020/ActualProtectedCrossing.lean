import ActualBarrierNoEntry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualCriticalBarrierFlow
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalShellField ActualCriticalBeltBarrier
open ProperCobordism NativeComparisonTransport ActualSmoothMorseNormalProducts
open ActualCriticalSafeSlab ActualRadialExteriorPatch CountableMorseSupplier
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

/-- Protected membership is now a conclusion from actual closed-ball
no-entry and original height bounds, rather than a trajectory input. -/
theorem flow_mem_safeSlab (D₀ : OriginalMorseData U g f₀ f₁)
    (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)
    (x : CappedCylinder (U:Set P)) (hx : g x=c-handleHeight Dq)
    (havoid : x∉closedChartBall Dq (barrierRadius Dq ρ))
    {t : ℝ} (ht : t∈Icc (0:ℝ) ((c+handleHeight Dq/2)-(c-handleHeight Dq))) :
    Φ.flow x t∈safeSlab Dq ρ :=
  ⟨Φ.height_mem_crossing_slab D₀ x hx ht,
    fun ho => flow_avoids_closed_barrier Φ D₀ hρ hρr x hx havoid ht
      (openChartBall_subset_closedChartBall Dq _ ho)⟩

/-- The actual protected trajectory has original dg=1 at EVERY time through
the original asymmetric crossing duration, including both endpoints. -/
theorem flow_original_height_eq (D₀ : OriginalMorseData U g f₀ f₁)
    (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)
    (x : CappedCylinder (U:Set P)) (hx : g x=c-handleHeight Dq)
    (havoid : x∉closedChartBall Dq (barrierRadius Dq ρ))
    {t : ℝ} (ht : t∈Icc (0:ℝ) ((c+handleHeight Dq/2)-(c-handleHeight Dq))) :
    g (Φ.flow x t)=g x+t := by
  have hd : ∀s∈Icc (0:ℝ) t,HasDerivAt (fun z => g (Φ.flow x z)-z) 0 s := by
    intro s hs
    have hsafe := flow_mem_safeSlab Φ D₀ hρ hρr x hx havoid ⟨hs.1,hs.2.trans ht.2⟩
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
    (fun s hs => (hd s ⟨hs.1,hs.2.le⟩).hasDerivWithinAt) t ⟨ht.1,le_rfl⟩
  rw [Φ.initial,sub_zero] at hconst
  linarith

/-- Genuine original outgoing level, with the actual duration upper-ell.
This is a pointwise crossing statement, not an attachment diffeomorphism. -/
theorem flow_reaches_original_outgoing (D₀ : OriginalMorseData U g f₀ f₁)
    (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)
    (x : CappedCylinder (U:Set P)) (hx : g x=c-handleHeight Dq)
    (havoid : x∉closedChartBall Dq (barrierRadius Dq ρ)) :
    g (Φ.flow x ((c+handleHeight Dq/2)-(c-handleHeight Dq)))=
      c+(handleRadius Dq)^2/2 := by
  have hT : 0≤(c+handleHeight Dq/2)-(c-handleHeight Dq) := by
    linarith [attachingHeight_pos Dq]
  have heq := flow_original_height_eq Φ D₀ hρ hρr x hx havoid ⟨hT,le_rfl⟩
  rw [hx] at heq
  rw [←handleHeight_eq_radius_sq Dq]
  linarith

end Poincare4D.ActualCriticalBarrierFlow
