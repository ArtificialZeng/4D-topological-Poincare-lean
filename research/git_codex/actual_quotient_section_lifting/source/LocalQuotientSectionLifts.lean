import QuotientSectionLiftingTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualQuotientSectionLifting
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionNormalFrame ActualNormalQuotientCoordinates

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem chartPatch_open {d : ℂ → X} {x : ℂ} (C : ImmersionChart d x) (S : Set ℂ) :
    IsOpen (chartPatch C S) :=
  isOpen_ball.preimage (continuous_subtype_val.sub continuous_const)

theorem chartQuotientCoordinates_symm_apply {d : ℂ → X} {x : ℂ}
    (hd : ContMDiff IPlane JFour ∞ d) (C : ImmersionChart d x)
    (z : ℂ) (hz : z-x ∈ ball 0 C.radius) (w : ℂ) :
    (chartQuotientCoordinates hd C z hz).symm w =
      Submodule.Quotient.mk (chartSplitting C z hz (0,w)) := by
  let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour d z
  let E : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) := chartSplitting C z hz
  have hE : ∀ a, E (a,0)=A a := chartSplitting_tangent hd C z hz
  exact canonicalNormalQuotientEquiv_symm_apply A E hE w

/-- Joint actual normal lifting over a chart. Continuity will be in the actual
pullback tangent bundle, not in an assumed globally constant tangent model. -/
def chartNormalLift {d : ℂ → X} {x : ℂ} (C : ImmersionChart d x) (S : Set ℂ)
    (p : chartPatch C S ×ˢ (univ : Set ℂ)) : NativePullback d S :=
  ⟨p.val.1,chartSplitting C p.val.1 p.property.1 (0,p.val.2)⟩

theorem chartNormalLift_continuous {d : ℂ → X} {x : ℂ}
    (hd : ContMDiff IPlane JFour ∞ d) (C : ImmersionChart d x) (S : Set ℂ) :
    Continuous (chartNormalLift C S) := by
  let T := chartPatch C S ×ˢ (univ : Set ℂ)
  have hb : Continuous (fun p : T => p.val.1) := continuous_fst.comp continuous_subtype_val
  have hc : Continuous (fun p : T => C.chart (d p.val.1)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (C.chart.contMDiffOn.contMDiffAt
      (C.chart.open_source.mem_nhds (chartPoint_mem C p.property.1))).continuousAt.comp_of_eq
        (hd.continuous.comp (continuous_subtype_val.comp hb)).continuousAt rfl
  let τ : T → TangentBundle ICoord (ℂ × ℂ) :=
    fun p => ⟨C.chart (d p.val.1),(0,p.val.2)⟩
  have hτ : Continuous τ := by
    convert! (tangentBundleModelSpaceHomeomorph ICoord).symm.continuous.comp
      (hc.prodMk (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val))) using 1
  have hmap : Continuous (fun p : T => tangentMap ICoord JFour C.chart.symm (τ p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hs := C.chart.symm.contMDiffOn.contMDiffAt
      (C.chart.open_target.mem_nhds (C.chart.map_source (chartPoint_mem C p.property.1)))
    exact (hs.continuousAt_tangentMap (by simp)).comp_of_eq hτ.continuousAt rfl
  apply (inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin 4))
    (TangentSpace JFour) (fun z : S => d z)).continuous_iff.mpr
  refine hb.prodMk (hmap.congr ?_)
  intro p
  apply TotalSpace.ext (C.chart.left_inv (chartPoint_mem C p.property.1))
  rfl

/-- The locally constructed lift is extended by zero as a function. Its unweighted
extension need not be globally continuous; the subordinate PoU will handle that. -/
def localSection {d : ℂ → X} {x : ℂ} (hd : ContMDiff IPlane JFour ∞ d)
    (C : ImmersionChart d x) (S : Set ℂ) (σ : ∀ z : S, DiskNormalQuotient d z)
    (z : S) : TangentSpace JFour (d z) :=
  if hz : z∈chartPatch C S then
    chartSplitting C z hz (0,chartQuotientCoordinates hd C z hz (σ z)) else 0

theorem localSection_quotient {d : ℂ → X} {x : ℂ} (hd : ContMDiff IPlane JFour ∞ d)
    (C : ImmersionChart d x) (S : Set ℂ) (σ : ∀ z : S, DiskNormalQuotient d z)
    (z : S) (hz : z∈chartPatch C S) :
    (Submodule.Quotient.mk (localSection hd C S σ z) : DiskNormalQuotient d z) = σ z := by
  calc
    Submodule.Quotient.mk (localSection hd C S σ z) =
        (chartQuotientCoordinates hd C z hz).symm (chartQuotientCoordinates hd C z hz (σ z)) := by
      rw [chartQuotientCoordinates_symm_apply]
      simp only [localSection,dite_eq_left hz]
    _ = σ z := (chartQuotientCoordinates hd C z hz).symm_apply_apply (σ z)

theorem localSection_continuousOn {d : ℂ → X} {x : ℂ} (hd : ContMDiff IPlane JFour ∞ d)
    (C : ImmersionChart d x) (S : Set ℂ) (σ : ∀ z : S, DiskNormalQuotient d z)
    (hσ : Continuous (fun z : chartPatch C S =>
      chartQuotientCoordinates hd C z.val z.property (σ z.val))) :
    ContinuousOn (fun z : S => (⟨z,localSection hd C S σ z⟩ : NativePullback d S))
      (chartPatch C S) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let κ : chartPatch C S → chartPatch C S ×ˢ (univ : Set ℂ) :=
    fun z => ⟨(z.val,chartQuotientCoordinates hd C z.val z.property (σ z.val)),z.property,mem_univ _⟩
  have hκ : Continuous κ :=
    (continuous_subtype_val.prodMk hσ).subtype_mk _
  have hh := (chartNormalLift_continuous hd C S).comp hκ
  convert! hh using 1
  funext z
  change (⟨z.val,localSection hd C S σ z.val⟩ : NativePullback d S) =
    ⟨z.val,chartSplitting C z.val z.property
      (0,chartQuotientCoordinates hd C z.val z.property (σ z.val))⟩
  simp only [localSection,dite_eq_left z.property]

end Poincare4D.ActualQuotientSectionLifting
