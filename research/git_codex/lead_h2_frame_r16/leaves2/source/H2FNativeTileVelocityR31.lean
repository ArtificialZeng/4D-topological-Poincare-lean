import H2FMorseTileInvariantR31

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

namespace Poincare4D.H2F
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts B2S

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z} {S : MorseState D}

local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Native squared product radius on the actual Morse chart used by B2. -/
def nativeTileInvariantR31 (p : Crit S) : W U → ℝ :=
  let c := S.chart p.val p.property.1 p.property.2
  nativeProductRadiusSqR31 c.hk ∘ c.χ.symm

/-- The exact ascent field of the native state preserves the proposed
collar wall throughout the region where its normal model is specified. -/
theorem nativeTileInvariant_derivative_R31 (p : Crit S) (y : Fin 5 → ℝ) (speed : ℝ) :
    let c := S.chart p.val p.property.1 p.property.2
    y ∈ c.χ.source → ‖y‖ < c.r₀ →
    mfderiv fiveModel 𝓘(ℝ,ℝ) (nativeTileInvariantR31 p) (c.χ y) (speed • S.V (c.χ y)) = 0 := by
  dsimp only
  let c := S.chart p.val p.property.1 p.property.2
  intro hy hr
  have hb : y ∈ Metric.ball (0 : Fin 5 → ℝ) c.R' := by
    rw [Metric.mem_ball,dist_zero_right]
    linarith [c.hr₀,c.hr₀R,c.hRR']
  have hy' : c.χ y ∈ c.χ '' Metric.ball 0 c.R' := mem_image_of_mem _ hb
  have hχ0 := c.hχsymm.contMDiffAt (c.isOpen_image_ball.mem_nhds hy')
  have hχ := hχ0.mdifferentiableAt (by simp)
  have hF : ContDiff ℝ ∞ (nativeProductRadiusSqR31 c.hk) := by
    let N := ModelField.negPartL c.hk
    let P := ModelField.posPartL c.hk
    have he : nativeProductRadiusSqR31 c.hk =
        (fun z => ‖N z‖^2) * (fun z => ‖P z‖^2) := by
      funext z
      simp [nativeProductRadiusSqR31,N,P]
    rw [he]
    have hN : ContDiff ℝ ∞ (fun z : Fin 5 → ℝ => ‖N z‖^2) := ContDiff.norm_sq ℝ N.contDiff
    have hP : ContDiff ℝ ∞ (fun z : Fin 5 → ℝ => ‖P z‖^2) := ContDiff.norm_sq ℝ P.contDiff
    exact hN.mul hP
  have hm := (hF.contMDiff.contMDiffAt (x := c.χ.symm (c.χ y))).mdifferentiableAt (by simp)
  change mfderiv fiveModel 𝓘(ℝ,ℝ) (nativeProductRadiusSqR31 c.hk ∘ c.χ.symm)
    (c.χ y) (speed • S.V (c.χ y)) = _
  rw [mfderiv_comp_apply (c.χ y) hm hχ]
  change mfderiv 𝓘(ℝ,Fin 5 → ℝ) 𝓘(ℝ,ℝ) (nativeProductRadiusSqR31 c.hk)
    (c.χ.symm (c.χ y)) ((mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) c.χ.symm (c.χ y))
      (speed • S.V (c.χ y))) = 0
  rw [map_smul]
  have hModel := S.model p.val p.property.1 p.property.2 y hr
  change mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) c.χ.symm (c.χ y) (S.V (c.χ y)) =
    ModelField.modelField c.k c.r₀ y at hModel
  rw [hModel,mfderiv_eq_fderiv]
  change (fderiv ℝ (nativeProductRadiusSqR31 c.hk) (c.χ.symm (c.χ y)))
    (speed • ModelField.modelField c.k c.r₀ y) = 0
  rw [c.χ.left_inv hy]
  exact nativeProductRadiusSq_deriv_R31 c.hk c.r₀ y speed

end Poincare4D.H2F
