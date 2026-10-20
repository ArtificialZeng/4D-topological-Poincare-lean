import ClosedFirstContact

noncomputable section
set_option autoImplicit false
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualCriticalBarrierFlow
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalShellField ActualCriticalBeltBarrier
open ProperCobordism NativeComparisonTransport ActualSmoothMorseNormalProducts
open ActualCriticalSafeSlab ActualRadialExteriorPatch CountableMorseSupplier
open DifferentialGeometry.Analysis.ODE

/-- The existing integral-curve chain rule only needs differentiability of
the scalar observable at the actual current point, not global smoothness. -/
theorem hasDerivAt_local_observable
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) (f : M → ℝ)
    (v : (x:M) → TangentSpace I x) {γ : ℝ → M} (hγ : IsMIntegralCurve γ v)
    (t : ℝ) (hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f (γ t)) :
    HasDerivAt (f ∘ γ) (mfderiv I 𝓘(ℝ,ℝ) f (γ t) (v (γ t))) t := by
  have hfd : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (f ∘ γ) t
      ((mfderiv I 𝓘(ℝ,ℝ) f (γ t)).comp ((1:ℝ →L[ℝ] ℝ).smulRight (v (γ t)))) :=
    hf.hasMFDerivAt.comp t (hγ t)
  have hd : HasFDerivAt (f ∘ γ)
      ((mfderiv I 𝓘(ℝ,ℝ) f (γ t)).comp ((1:ℝ →L[ℝ] ℝ).smulRight (v (γ t)))) t :=
    hasMFDerivAt_iff_hasFDerivAt.mp hfd
  let a : ℝ := mfderiv I 𝓘(ℝ,ℝ) f (γ t) (v (γ t))
  have heq : (mfderiv I 𝓘(ℝ,ℝ) f (γ t)).comp
      ((1:ℝ →L[ℝ] ℝ).smulRight (v (γ t))) =
      ContinuousLinearMap.toSpanSingleton ℝ a := by
    apply ContinuousLinearMap.ext
    intro r
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self]
    change (mfderiv I 𝓘(ℝ,ℝ) f (γ t)) (r • v (γ t))=r • a
    rw [map_smul]
    rfl
  exact hasDerivAt_iff_hasFDerivAt.mpr (hd.congr_fderiv heq)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {c ρ : ℝ}

/-- A genuinely OPEN original chart annulus surrounding the original rb sphere. -/
def openShellAnnulus (Dq : MorseChart 5 2 two_le_five c fiveModel g) (ρ : ℝ) :
    Set (CappedCylinder (U:Set P)) :=
  Dq.χ '' {y | innerShellRadius Dq ρ<morseNorm 5 y ∧ morseNorm 5 y<outerShellRadius Dq ρ}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem isOpen_openShellAnnulus (Dq : MorseChart 5 2 two_le_five c fiveModel g)
    (hρ : 0<ρ) (hρr : ρ<handleRadius Dq) : IsOpen (openShellAnnulus Dq ρ) := by
  have hcont : Continuous (morseNorm 5) := continuous_norm.comp (PiLp.continuous_toLp 2 _)
  exact (Dq.χ.isOpen_image_iff_of_subset_source
    (fun y hy => Dq.closedBall_subset_source y
      (hy.2.le.trans (outerShellRadius_lt_chartRadii Dq hρ hρr).1.le))).mpr
    ((isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const))

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem openShellAnnulus_slab_subset_matching
    (Dq : MorseChart 5 2 two_le_five c fiveModel g) :
    openShellAnnulus Dq ρ ∩ criticalSlab Dq ⊆ matchingAnnulus Dq ρ := by
  rintro x ⟨⟨y,hy,rfl⟩,hh⟩
  exact ⟨⟨y,⟨hy.1.le,hy.2.le⟩,rfl⟩,hh⟩

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem closed_barrier_contact_coordinates
    (Dq : MorseChart 5 2 two_le_five c fiveModel g)
    (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)
    {x : CappedCylinder (U:Set P)}
    (hx : x∈closedChartBall Dq (barrierRadius Dq ρ))
    (hxo : x∉openChartBall Dq (barrierRadius Dq ρ)) :
    x∈openShellAnnulus Dq ρ ∧ actualRadiusSq Dq x=(barrierRadius Dq ρ)^2 := by
  obtain ⟨y,hy,rfl⟩ := hx
  have he : morseNorm 5 y=barrierRadius Dq ρ := by
    apply le_antisymm hy
    exact le_of_not_gt (fun hz => hxo ⟨y,hz,rfl⟩)
  have hs := Dq.closedBall_subset_source y
    (hy.trans (barrierRadius_lt_chart_radii Dq hρ hρr).1.le)
  have ho := shellRadii_order Dq hρ hρr
  refine ⟨⟨y,?_,rfl⟩,?_⟩
  · change innerShellRadius Dq ρ<morseNorm 5 y ∧ morseNorm 5 y<outerShellRadius Dq ρ
    rw [he]
    exact ⟨ho.2.1,ho.2.2.1⟩
  · unfold actualRadiusSq
    rw [Dq.χ.left_inv hs,he]

variable {Dq : MorseChart 5 2 two_le_five c fiveModel g}
  {F : ActualRadialExteriorField Dq (safeSlab Dq ρ) (matchingAnnulus Dq ρ)}
  (Φ : ActualRadialExteriorFlow F)

omit [T2Space P] in
theorem hasDerivAt_radiusSq_flow_zero
    (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)
    (x : CappedCylinder (U:Set P)) {t : ℝ}
    (ht : Φ.flow x t∈matchingAnnulus Dq ρ) :
    HasDerivAt (fun s => actualRadiusSq Dq (Φ.flow x s)) 0 t := by
  have hs := matchingAnnulus_subset_actualShell Dq hρ hρr ht
  have hQ : ContDiff ℝ ∞ (fun y:MorseModel 5 => morseNorm 5 y^2) := by
    simp_rw [morseNorm_sq_eq_negPart_add_posPart two_le_five]
    exact ((negPartCLM two_le_five).contDiff.norm_sq ℝ).add
      ((posPartCLM two_le_five).contDiff.norm_sq ℝ)
  have hlocal : MDifferentiableAt nativeModel 𝓘(ℝ,ℝ) (actualRadiusSq Dq) (Φ.flow x t) :=
    (hQ.contMDiff.contMDiffAt.comp (Φ.flow x t)
      (native_contMDiffAt_inverseChart Dq hs)).mdifferentiableAt (by simp)
  have h := hasDerivAt_local_observable nativeModel (actualRadiusSq Dq) F.V (Φ.integral x) t hlocal
  rw [F.radius_rate_shell _ ht] at h
  exact h

omit [T2Space P] in
/-- On an actual time interval contained in the true open chart annulus and
literal physical slab, the original inverse-chart radius is constant. -/
theorem radiusSq_flow_constant_on_interval
    (hρ : 0<ρ) (hρr : ρ<handleRadius Dq) (x : CappedCylinder (U:Set P))
    {u v : ℝ} (huv : u≤v)
    (hregion : ∀s∈Icc u v,Φ.flow x s∈openShellAnnulus Dq ρ ∩ criticalSlab Dq) :
    actualRadiusSq Dq (Φ.flow x v)=actualRadiusSq Dq (Φ.flow x u) := by
  have hd : ∀s∈Icc u v,HasDerivAt (fun z => actualRadiusSq Dq (Φ.flow x z)) 0 s :=
    fun s hs => hasDerivAt_radiusSq_flow_zero Φ hρ hρr x
      (openShellAnnulus_slab_subset_matching Dq (hregion s hs))
  exact constant_of_has_deriv_right_zero
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s ⟨hs.1,hs.2.le⟩).hasDerivWithinAt) v ⟨huv,le_rfl⟩

end Poincare4D.ActualCriticalBarrierFlow
