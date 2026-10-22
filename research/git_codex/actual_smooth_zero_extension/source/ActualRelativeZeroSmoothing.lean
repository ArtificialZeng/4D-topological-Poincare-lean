import ActualZeroCoefficient

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualSmoothZeroExtension
open DifferentialGeometry.Topology ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualNormalQuotientBundle ActualSmoothNormalQuotientBundle ActualSmoothNormalTrivialization
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualIntegerFramingObstruction ActualWholeWhitneyBoundarySection ActualWholeBoundaryInteger
open ActualSmoothPrescribedBoundaryGerm WholeWhitneyCollar
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Smooth relative nonzero extension from a REAL continuous collar adjustment.
The final raw target does not accept f; integer zero produces it internally. -/
theorem relative_smooth_nonzero_coefficient
    (K B U : Set ℂ) (hK : IsCompact K) (hne : K.Nonempty)
    (hB : IsCompact B) (hBK : B⊆K) (hU : IsOpen U) (hBU : B⊆U)
    (f : C(K,ℂ)) (hn : ∀ z : K,f z≠0)
    (g : ℂ→ℂ) (hg : ContMDiffOn IPlane IPlane ∞ g U)
    (hb : ∀ z, ∀ hz : z∈B,f ⟨z,hBK hz⟩=g z) :
    ∃ h : ℂ→ℂ, ContMDiff IPlane IPlane ∞ h ∧ (∀ z∈K,h z≠0) ∧
      ∃ V : Set ℂ,IsOpen V ∧ B⊆V ∧ closure V⊆U ∧ EqOn h g (closure V) := by
  obtain ⟨F,hFn,V,hV,hBV,hVU,hFg⟩ :=
    continuous_collar_adjustment K B U hK hne hB hBK hU hBU f hn g hg.continuousOn hb
  obtain ⟨δ,hδ,hmargin⟩ := compact_coefficient_margin K hK hne F hFn
  obtain ⟨h,hh,hfix,hclose⟩ := ActualRelativeNormalCoordinates.smooth_relative_approximation
    (closure V) U isClosed_closure hU hVU F g F.continuous hg hFg δ hδ
  refine ⟨h,hh,?_,V,hV,hBV,hVU,hfix⟩
  intro z hz he
  have hc := hclose z
  rw [he,dist_zero_left] at hc
  linarith [hmargin z hz]

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {hd : ContMDiff IPlane JFour ∞ d}
  {e : Lens ≃ₜ ClosedDisk} {sigma : ActualBoundarySection d complexLens (sameSourceDiskHomeo e)}

/-- Actual original-source coefficient producer, preserving a genuine OPEN room
of the ENTIRE physical frontier. Integer zero is explicit and is actually used. -/
theorem actual_zero_smooth_relative_coefficient
    (he : BoundaryComparison e)
    (D : ActualIntegerFramingData d hd complexLens (sameSourceDiskHomeo e) sigma)
    (u : ∀ z : ℂ,TangentSpace JFour (d z))
    (U : Set ℂ) (hU : IsOpen U)
    (hfront : ∀ p : Frontier,(frontierBase p : ℂ)∈U)
    (hu : ContMDiffOn IPlane JFour.tangent ∞
      (fun z => (⟨d z,u z⟩ : TangentBundle JFour X)) U)
    (hb : ∀ w : Circle,
      (Submodule.Quotient.mk (u (boundaryBase (sameSourceDiskHomeo e) w)) :
        DiskNormalQuotient d (boundaryBase (sameSourceDiskHomeo e) w))=sigma.value w)
    (hz : integerWinding D.loop=0) :
    ∃ h : ℂ→ℂ,ContMDiff IPlane IPlane ∞ h ∧ (∀ z∈complexLens,h z≠0) ∧
      ∃ V : Set ℂ,IsOpen V ∧ (∀ p : Frontier,(frontierBase p : ℂ)∈V) ∧
        closure V⊆U∩(D.coordinates.room.omega : Set ℂ) ∧
        EqOn h (originalCoefficient D.coordinates u) (closure V) := by
  obtain ⟨f,hfn,hfb⟩ := actual_zero_continuous_coefficient he D u hb hz
  let U₀ : Set ℂ := U∩(D.coordinates.room.omega : Set ℂ)
  have hU₀ : IsOpen U₀ := hU.inter D.coordinates.room.omega.isOpen
  have hBU₀ : physicalBoundary⊆U₀ := by
    rintro z ⟨p,rfl⟩
    exact ⟨hfront p,D.coordinates.room.contains (frontierBase p).property⟩
  let g := originalCoefficient D.coordinates u
  have hg : ContMDiffOn IPlane IPlane ∞ g U₀ := by
    intro z hz
    exact (originalCoefficient_contMDiffAt D.coordinates u (z:=⟨z,hz.2⟩)
      (hu.contMDiffAt (hU.mem_nhds hz.1))).contMDiffWithinAt
  have hfb' : ∀ z,∀ hzb : z∈physicalBoundary,
      f ⟨z,physicalBoundary_subset hzb⟩=g z := by
    rintro z ⟨p,rfl⟩
    exact hfb p
  obtain ⟨h,hh,hn,V,hV,hBV,hVU,hfix⟩ := relative_smooth_nonzero_coefficient
    complexLens physicalBoundary U₀ (fullLens_compact e) fullLens_nonempty
    physicalBoundary_compact physicalBoundary_subset hU₀ hBU₀ f hfn g hg hfb'
  exact ⟨h,hh,hn,V,hV,(fun p => hBV ⟨p,rfl⟩),hVU,hfix⟩

end Poincare4D.ActualSmoothZeroExtension
