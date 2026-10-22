import ImmersionFrameTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersionNormalFrame
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ManifoldRelativeCompletion ActualDoublePointNormalForm
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual source-faithful tube map; the supplied equivalence is only an internal
linear-algebra input, discharged by CD's complementary-plane producer at the raw theorem. -/
def immersionTube (d : ℂ → X) (x : ℂ) (E : Ambient ≃L[ℝ] Ambient) : Ambient → Ambient :=
  fun z => nativeInteriorChart (d x) (d (x+z.1)) + E (0,z.2)

theorem immersion_chart_from_linear_extension
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (x : ℂ)
    (hint : JFour.IsInteriorPoint (d x)) (E : Ambient ≃L[ℝ] Ambient)
    (hE : ∀ u, E (u,0) = fderiv ℝ ((nativeInteriorChart (d x)) ∘ d) x u) :
    Nonempty (ImmersionChart d x) := by
  let e := nativeInteriorChart (d x)
  let F := immersionTube d x E
  let V : Set Ambient := {z | d (x+z.1) ∈ e.source}
  have he : d x ∈ e.source := mem_nativeInteriorChart_source (d x) hint
  have hleft : ContMDiff ICoord JFour ∞ (fun z : Ambient => d (x+z.1)) :=
    hd.comp (contDiff_const.add contDiff_fst).contMDiff
  have hVo : IsOpen V := e.open_source.preimage hleft.continuous
  have hV0 : (0 : Ambient) ∈ V := by simpa [V] using he
  have hF0 : F 0=e (d x) := by simp [F,immersionTube,e]
  have hFs : ContDiffOn ℝ ∞ F V := by
    intro z hz
    have hc := ((e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hz)).comp z (hleft z)).contDiffAt
    exact (hc.add ((E.contDiff.comp (contDiff_const.prodMk contDiff_snd)).contDiffAt)).contDiffWithinAt
  have ha : ContDiffAt ℝ ∞ (e ∘ d) x :=
    ((e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds he)).comp x (hd x)).contDiffAt
  let A := fderiv ℝ (e ∘ d) x
  have had : HasFDerivAt (fun z : Ambient => e (d (x+z.1)))
      (A.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) 0 := by
    have ha' : HasFDerivAt (e ∘ d) A (x+(0 : Ambient).1) := by
      simpa using (ha.differentiableAt (by simp)).hasFDerivAt
    convert! ha'.comp (0 : Ambient)
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : Ambient))).const_add x) using 1
  have hbd : HasFDerivAt (fun z : Ambient => E (0,z.2))
      (E.toContinuousLinearMap.comp
        ((ContinuousLinearMap.inr ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) 0 := by
    convert! E.hasFDerivAt.comp (0 : Ambient)
      ((ContinuousLinearMap.inr ℝ ℂ ℂ).hasFDerivAt.comp (0 : Ambient) hasFDerivAt_snd) using 1
  have heder : A.comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
      E.toContinuousLinearMap.comp
        ((ContinuousLinearMap.inr ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) = E := by
    apply ContinuousLinearMap.ext
    intro z
    change A z.1 + E (0,z.2) = E z
    rw [← hE,← map_add]
    simp
  have hFD : (fderiv ℝ F 0).IsInvertible := by
    refine ⟨E,?_⟩
    exact heder.symm.trans (had.add hbd).fderiv.symm
  obtain ⟨P,hP0,hPF⟩ := smooth_inverse_on_open F V hVo hV0 hFs hFD
  let c := e.trans P.symm
  have hPq : e (d x) ∈ P.target := hF0 ▸ (hPF 0 ▸ P.map_source hP0)
  have hPinv : P.symm (e (d x))=0 := by
    rw [← hF0,← hPF 0]
    exact P.left_inv hP0
  let U : Set ℂ := {u | (u,(0 : ℂ))∈P.source ∧ d (x+u)∈e.source}
  have hfl : Continuous (fun u : ℂ => d (x+u)) := hd.continuous.comp (continuous_const.add continuous_id)
  have hU : IsOpen U :=
    (P.open_source.preimage (continuous_id.prodMk continuous_const)).inter
      (e.open_source.preimage hfl)
  have hU0 : (0 : ℂ) ∈ U := ⟨hP0,by simpa using he⟩
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hU0)
  have hFl (u : ℂ) : P (u,0)=e (d (x+u)) := by
    rw [hPF]
    simp [F,immersionTube,e]
  have hm : ∀ u∈ball (0 : ℂ) r, d (x+u)∈c.source := by
    intro u hu
    refine ⟨(hball hu).2,?_⟩
    change e (d (x+u))∈P.target
    rw [← hFl]
    exact P.map_source (hball hu).1
  have haxis : ∀ u∈ball (0 : ℂ) r, c (d (x+u))=(u,0) := by
    intro u hu
    change P.symm (e (d (x+u)))=(u,0)
    rw [← hFl]
    exact P.left_inv (hball hu).1
  refine ⟨{
    chart := c
    center_mem := ⟨he,hPq⟩
    center_eq := hPinv
    radius := r
    radius_pos := hr
    source_mem := hm
    axis := haxis
    target_mem := fun u hu => haxis u hu ▸ c.map_source (hm u hu)
    inverse_axis := ?_
    interior_on := fun u hu => nativeInteriorChart_source_interior (d x) (hball hu).2 }⟩
  intro u hu
  rw [← haxis u hu]
  exact c.left_inv (hm u hu)
end Poincare4D.ActualImmersionNormalFrame
