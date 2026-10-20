import ActualReverseHeightDynamics

noncomputable section
set_option autoImplicit false
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualCriticalComplementInverse
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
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

/-- Genuine reverse-clock no-entry for the SAME original CLOSED chart ball.
Negative height confinement, actual sign-reversed radius derivative and a
constructed first-contact time replace any backward safety assumption. -/
theorem reverse_flow_avoids_closed_barrier (D₀ : OriginalMorseData U g f₀ f₁)
    (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)
    (x : CappedCylinder (U:Set P)) (hx : g x=c+handleHeight Dq/2)
    (havoid : x∉closedChartBall Dq (barrierRadius Dq ρ))
    {t : ℝ} (ht : t∈Icc (-((c+handleHeight Dq/2)-(c-handleHeight Dq))) 0) :
    Φ.flow x t∉closedChartBall Dq (barrierRadius Dq ρ) := by
  intro hhit
  have hγ : Continuous (fun s:ℝ => Φ.flow x (-s)) :=
    Φ.smooth.continuous.comp (continuous_neg.prodMk continuous_const)
  have hbr := (barrierRadius_lt_chart_radii Dq hρ hρr).1
  obtain ⟨s,hs,hsC,hsO,hbefore⟩ := exists_first_closed_contact
    (closedChartBall Dq (barrierRadius Dq ρ)) (openChartBall Dq (barrierRadius Dq ρ))
    (closedChartBall_closed Dq hbr.le) (isOpen_openChartBall Dq hbr.le)
    (openChartBall_subset_closedChartBall Dq _) (fun s:ℝ => Φ.flow x (-s)) hγ
    (by simpa only [neg_zero,Φ.initial] using havoid) (neg_nonneg.mpr ht.2)
    (by simpa only [neg_neg] using hhit)
  have hcontact := closed_barrier_contact_coordinates Dq hρ hρr hsC hsO
  have hN : (fun z:ℝ => Φ.flow x (-z)) ⁻¹' openShellAnnulus Dq ρ ∈ 𝓝 s :=
    ((isOpen_openShellAnnulus Dq hρ hρr).preimage hγ).mem_nhds hcontact.1
  obtain ⟨l,hl,hsub⟩ := exists_Ioc_subset_of_mem_nhds' hN hs.1
  let u : ℝ := (l+s)/2
  have hu0 : 0≤u := by dsimp [u];linarith [hl.1,hs.1]
  have hus : u<s := by dsimp [u];linarith [hl.2]
  have hlu : l<u := by dsimp [u];linarith [hl.2]
  have hsT : s≤(c+handleHeight Dq/2)-(c-handleHeight Dq) := by linarith [hs.2,ht.1]
  have hregion : ∀z∈Icc u s,
      Φ.flow x (-z)∈openShellAnnulus Dq ρ ∩ criticalSlab Dq := by
    intro z hz
    refine ⟨hsub ⟨hlu.trans_le hz.1,hz.2⟩,?_⟩
    exact height_mem_reverse_crossing_slab Φ D₀ x hx
      ⟨by linarith [hz.2,hsT],by linarith [hu0,hz.1]⟩
  have hconst := reverse_radius_constant_on_interval Φ hρ hρr x hus.le hregion
  have hQu : actualRadiusSq Dq (Φ.flow x (-u))=(barrierRadius Dq ρ)^2 :=
    hconst.symm.trans hcontact.2
  obtain ⟨y,hy,hye⟩ := (hregion u ⟨le_rfl,hus.le⟩).1
  have hysource := Dq.closedBall_subset_source y
    (hy.2.le.trans (outerShellRadius_lt_chartRadii Dq hρ hρr).1.le)
  have hysq : morseNorm 5 y^2=(barrierRadius Dq ρ)^2 := by
    rw [←hye] at hQu
    simpa only [actualRadiusSq,Dq.χ.left_inv hysource] using hQu
  have hyr : morseNorm 5 y≤barrierRadius Dq ρ := by
    nlinarith [show 0≤morseNorm 5 y from norm_nonneg _,barrierRadius_pos Dq ρ]
  exact hbefore u ⟨hu0,hus⟩ ⟨y,hyr,hye⟩

end Poincare4D.ActualCriticalComplementInverse
