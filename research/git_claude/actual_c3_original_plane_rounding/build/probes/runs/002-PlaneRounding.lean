import PlaneRoundingTarget

/-! # CL-RESUME-C3-ORIGINAL-PLANE-ROUNDING: the proof

- **The chart.** `planeChart = collarChart m true hx` (my genuine local smooth inverse of the ORIGINAL
  `originalSourceCollar`, `ed67abec0`), restricted by `restrOpen` to the open `readoutRect`. So `e.source ⊆ readoutRect`,
  and `e = originalSourceCollar` and `e.symm = collarChart.symm` hold by rfl.
- **The germ.** `j = g ∘ e.symm`, where `g` is root's `roundedNativeTarget_holds` map (`95c27c997`):
  `g x = lChartDiffeo (readoutIndex) (creaseMap (smoothCrease ε) x + readoutShift)` for EVERY `x`, with
  `ContMDiffAt`/`MDifferentiableAt`/injective `mfderiv` at every `x ∈ readoutRect`. Root's rank and containment are
  CONSUMED, not recomputed.
- **Smoothness of `e.symm`.** On `e.target ⊆ collarChart.target` it follows from `contDiffAt_symm` with the
  derivative equivalence `hasFDerivAt_equiv`.
- **Rank of `e.symm`.** `e ∘ e.symm = id` near `z`, so `fderiv e (e.symm z) ∘ fderiv e.symm z = id`, and
  `fderiv e.symm z` is injective.
- **Chain rule.** `mfderiv j z = mfderiv g (e.symm z) ∘ fderiv e.symm z` is injective.
- **Collar identity.** `j (collar y) = g (e.symm (e y)) = g y` on the source.

The core `planeRounding_core` holds for EVERY `ε > 0`; the frozen target is its `ε = 1/1024` instance. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualC3OriginalPlaneRounding
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (JFour)
open ActualC3NativeRadiusReadout (readoutRect isOpen_readoutRect)
open ActualC3NegativeNativeReadout (readoutIndex readoutShift)
open ActualC3SmoothCrease (creaseMap smoothCrease)
open ActualOriginalC3TransverseAssembly (originalSourceCollar)
open ActualC3SourceSmoothInverse (collarChart collarChart_source originalSourceCollar_contDiff hasFDerivAt_equiv)

/-- My collar chart, restricted to the original readout rectangle. -/
def planeChart (m : ℕ) {x : ℝ × ℝ} (hx : -1 < x.1) : OpenPartialHomeomorph (ℝ × ℝ) ℂ :=
  (collarChart m true hx).restrOpen readoutRect isOpen_readoutRect

theorem planeChart_source (m : ℕ) {x : ℝ × ℝ} (hx : -1 < x.1) :
    (planeChart m hx).source = (collarChart m true hx).source ∩ readoutRect :=
  OpenPartialHomeomorph.restrOpen_source _ _ _

theorem collarChart_mem (m : ℕ) {x : ℝ × ℝ} (hx : -1 < x.1) : x ∈ (collarChart m true hx).source := by
  rw [collarChart_source]
  exact ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _, hx⟩

/-- The inverse is smooth at every target point (my derivative equivalence, Mathlib's `contDiffAt_symm`). -/
theorem planeChart_symm_contDiffAt (m : ℕ) {x : ℝ × ℝ} (hx : -1 < x.1) {z : ℂ} (hz : z ∈ (planeChart m hx).target) :
    ContDiffAt ℝ ∞ (planeChart m hx).symm z := by
  have hz0 : z ∈ (collarChart m true hx).target := hz.1
  have hs : (collarChart m true hx).symm z ∈ (collarChart m true hx).source := (collarChart m true hx).map_target hz0
  have hpos : -1 < ((collarChart m true hx).symm z).1 := by
    rw [collarChart_source] at hs
    exact hs.2
  exact (collarChart m true hx).contDiffAt_symm hz0 (hasFDerivAt_equiv m true hpos)
    ((originalSourceCollar_contDiff m true).contDiffAt)

/-- The derivative of the inverse is injective: `e ∘ e.symm = id` near `z`. -/
theorem planeChart_symm_fderiv_injective (m : ℕ) {x : ℝ × ℝ} (hx : -1 < x.1) {z : ℂ}
    (hz : z ∈ (planeChart m hx).target) : Injective (fderiv ℝ (planeChart m hx).symm z) := by
  let e := planeChart m hx
  have hsd : DifferentiableAt ℝ e.symm z := (planeChart_symm_contDiffAt m hx hz).differentiableAt (by simp)
  have hed : DifferentiableAt ℝ e (e.symm z) :=
    (originalSourceCollar_contDiff m true).differentiable (by simp) _
  have hid : (e ∘ e.symm) =ᶠ[𝓝 z] id := by
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    exact e.right_inv hw
  have hcomp : (fderiv ℝ e (e.symm z)).comp (fderiv ℝ e.symm z) = ContinuousLinearMap.id ℝ ℂ := by
    rw [← fderiv_comp z hed hsd, hid.fderiv_eq, fderiv_id]
  intro a b hab
  have h := congrArg (fderiv ℝ e (e.symm z)) hab
  have ha := congrArg (fun L : ℂ →L[ℝ] ℂ => L a) hcomp
  have hb := congrArg (fun L : ℂ →L[ℝ] ℂ => L b) hcomp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
  rw [← ha, ← hb, h]

/-- **The core, for every `ε > 0`.** -/
theorem planeRounding_core (T : LevelTree) (w : Vertex T 2) (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true)
    (eps : ℝ) (heps : 0 < eps) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ x ∈ readoutRect,
      ∃ (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (j : ℂ → ieSet T (T.children 1 w).1),
        x ∈ e.source ∧ e.source ⊆ readoutRect ∧
        (∀ y ∈ e.source, e y = originalSourceCollar (T.kinkCount 2 w) true y) ∧
        (∀ z ∈ e.target, j z = (lChartDiffeo (ieFamily T (T.children 1 w).1) (readoutIndex T w hk)).toPartialEquiv
          (creaseMap (smoothCrease eps) (e.symm z) + readoutShift T w)) ∧
        (∀ z ∈ e.target, ContMDiffAt 𝓘(ℝ, ℂ) JFour ∞ j z ∧ MDifferentiableAt 𝓘(ℝ, ℂ) JFour j z ∧
          Injective (mfderiv 𝓘(ℝ, ℂ) JFour j z)) ∧
        (∀ y ∈ e.source, j (originalSourceCollar (T.kinkCount 2 w) true y) =
          (lChartDiffeo (ieFamily T (T.children 1 w).1) (readoutIndex T w hk)).toPartialEquiv
            (creaseMap (smoothCrease eps) y + readoutShift T w)) := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  intro x hx
  obtain ⟨g, hg, -, -, hrank⟩ := ActualC3RoundingNative.roundedNativeTarget_holds T w hk eps heps
  have hx1 : -1 < x.1 := by linarith [hx.1.1]
  let e := planeChart (T.kinkCount 2 w) hx1
  have hsrc : e.source ⊆ readoutRect := by
    intro y hy
    rw [planeChart_source] at hy
    exact hy.2
  refine ⟨e, g ∘ e.symm, ?_, hsrc, fun y _ => rfl, fun z _ => hg _, ?_, ?_⟩
  · rw [planeChart_source]
    exact ⟨collarChart_mem _ hx1, hx⟩
  · intro z hz
    have hy : e.symm z ∈ readoutRect := hsrc (e.map_target hz)
    obtain ⟨hgc, hgm, hgi⟩ := hrank _ hy
    have hsc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ e.symm z := (planeChart_symm_contDiffAt _ hx1 hz).contMDiffAt
    have hsm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) e.symm z := hsc.mdifferentiableAt (by simp)
    refine ⟨hgc.comp z hsc, hgm.comp z hsm, ?_⟩
    rw [mfderiv_comp z hgm hsm, mfderiv_eq_fderiv]
    exact hgi.comp (planeChart_symm_fderiv_injective _ hx1 hz)
  · intro y hy
    change g (e.symm (e y)) = _
    rw [e.left_inv hy]
    exact hg y

/-- **The frozen target holds** (the `ε = 1/1024` instance). -/
theorem originalPlaneRoundingTarget_holds : originalPlaneRoundingTarget :=
  fun T w hk => planeRounding_core T w hk (1/1024) (by norm_num)

/-- The frozen literal raw consumer, applied to the real producer. -/
theorem originalPlaneRounding_exact : originalPlaneRoundingTarget :=
  originalPlaneRoundingExactRaw originalPlaneRoundingTarget_holds

end Poincare4D.ActualC3OriginalPlaneRounding
#print axioms Poincare4D.ActualC3OriginalPlaneRounding.originalPlaneRoundingTarget_holds
