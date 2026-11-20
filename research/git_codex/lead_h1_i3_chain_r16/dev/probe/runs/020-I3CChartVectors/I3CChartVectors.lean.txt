import H1I3OriginalMarkedNormalField
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
open Set Filter Function Topology TopologicalSpace Bundle
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I3MarkedAmbient

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

theorem smooth_forward_chart_tangent (x : M) :
    ContMDiffOn I.tangent (𝓘(ℝ,E)).tangent ∞ (tangentMap I 𝓘(ℝ,E) (extChartAt I x))
      {q : TangentBundle I M | q.1 ∈ (extChartAt I x).source} := by
  have ho := isOpen_extChartAt_source (I := I) x
  have H : ContMDiffOn I 𝓘(ℝ,E) ∞ (extChartAt I x) (extChartAt I x).source :=
    by simpa only [extChartAt_source] using
      (contMDiffOn_extChartAt (I := I) (n := ∞) (x := x))
  apply (H.contMDiffOn_tangentMapWithin (m := ∞) (by simp) ho.uniqueMDiffOn).congr
  intro q hq
  change (⟨extChartAt I x q.1,mfderiv I 𝓘(ℝ,E) (extChartAt I x) q.1 q.2⟩ :
      TangentBundle 𝓘(ℝ,E) E) =
    ⟨extChartAt I x q.1,mfderivWithin I 𝓘(ℝ,E) (extChartAt I x)
      (extChartAt I x).source q.1 q.2⟩
  rw [mfderivWithin_of_mem_nhds (ho.mem_nhds hq)]

/-- Write a smooth full-coordinate vector read back in the original
manifold. The inverse derivative is taken within the exact model range. -/
theorem smooth_reverse_chart_vector (x : M) {B : E → E} {O : Set E}
    (hB : ContDiffOn ℝ ∞ B O) {W : Set M}
    (hW : W ⊆ (extChartAt I x).source) (hmap : MapsTo (extChartAt I x) W O) :
    ContMDiffOn I I.tangent ∞
      (fun y => (⟨y,mfderivWithin 𝓘(ℝ,E) I (extChartAt I x).symm (range I)
        (extChartAt I x y) (B (extChartAt I x y))⟩ : TangentBundle I M)) W := by
  let e := extChartAt I x
  let F (y : E) : TangentBundle 𝓘(ℝ,E) E := ⟨y,B y⟩
  have hF : ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ F O :=
    contMDiffOn_vectorSpace_iff_contDiffOn.mpr hB
  have hD : UniqueMDiffOn 𝓘(ℝ,E) e.target :=
    (uniqueDiffOn_extChartAt_target (I := I) x).uniqueMDiffOn
  have hG := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x)
    |>.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hD
  have he : ContMDiffOn I 𝓘(ℝ,E) ∞ e W :=
    (show ContMDiffOn I 𝓘(ℝ,E) ∞ e e.source from by
      simpa only [e,extChartAt_source] using (contMDiffOn_extChartAt (I := I) (n := ∞) (x := x))).mono hW
  have hP : ContMDiffOn I (𝓘(ℝ,E)).tangent ∞ (F ∘ e) W :=
    hF.comp he hmap
  apply (hG.comp hP (fun y hy => show e y ∈ e.target from e.map_source (hW hy))).congr
  intro y hy
  have hz : e y ∈ e.target := e.map_source (hW hy)
  have hd : mfderivWithin 𝓘(ℝ,E) I e.symm e.target (e y) =
      mfderivWithin 𝓘(ℝ,E) I e.symm (range I) (e y) :=
    (mdifferentiableWithinAt_extChartAt_symm (I := I) hz).mfderivWithin_mono (hD _ hz)
      (extChartAt_target_subset_range x)
  change (⟨y,mfderivWithin 𝓘(ℝ,E) I e.symm (range I) (e y) (B (e y))⟩ :
      TangentBundle I M) =
    ⟨e.symm (e y),mfderivWithin 𝓘(ℝ,E) I e.symm e.target (e y) (B (e y))⟩
  rw [hd]
  exact Bundle.TotalSpace.ext (e.left_inv (hW hy)).symm HEq.rfl

theorem reverse_forward_chart_vector (x : M) {y : M} (hy : y ∈ (extChartAt I x).source)
    (v : TangentSpace I y) :
    mfderivWithin 𝓘(ℝ,E) I (extChartAt I x).symm (range I) (extChartAt I x y)
      (mfderiv I 𝓘(ℝ,E) (extChartAt I x) y v) = v := by
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) hy
  exact congrArg (fun L : E →L[ℝ] E => L v) h

end Poincare4D.H1.Handle.I3MarkedAmbient
