import H2KMarkTouchingFootprints
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff RealInnerProductSpace

namespace Poincare4D.H2K.CoordinateFootprint
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport DifferentialGeometry.Topology

variable {D : Type} [TopologicalSpace D] [T2Space D] [ChartedSpace Euclidean4 D]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ D]

def markFootprintDepth (B : H2L.CoordinateFootprint D) (p : D) : ℝ :=
  B.radius^2 - ‖chartAt Euclidean4 B.centre p - chartAt Euclidean4 B.centre B.centre‖^2

theorem markFootprintDepth_smooth (B : H2L.CoordinateFootprint D) :
    ContMDiffOn 𝓘(ℝ,Euclidean4) 𝓘(ℝ) ∞ (markFootprintDepth B)
      (chartAt Euclidean4 B.centre).source := by
  let e := chartAt Euclidean4 B.centre
  have hsm : ContMDiffOn 𝓘(ℝ,Euclidean4) 𝓘(ℝ,Euclidean4) ∞ e e.source :=
    contMDiffOn_chart
  have hg : ContDiff ℝ ∞ (fun q : Euclidean4 => ‖q‖^2) := contDiff_norm_sq ℝ
  exact contMDiffOn_const.sub (hg.contMDiff.comp_contMDiffOn (hsm.sub contMDiffOn_const))

theorem markFootprintDepth_read (B : H2L.CoordinateFootprint D) {p : D}
    (hp : p ∈ (chartAt Euclidean4 B.centre).source) :
    p ∈ B.carrier ↔ 0 ≤ markFootprintDepth B p := by
  let e := chartAt Euclidean4 B.centre
  let c := e B.centre
  have h(z : Euclidean4) : z ∈ Metric.closedBall c B.radius ↔ 0 ≤ B.radius^2-‖z-c‖^2 := by
    rw [Metric.mem_closedBall,dist_eq_norm,sub_nonneg, sq_le_sq₀ (norm_nonneg _) B.positive.le]
  change p ∈ e.symm '' Metric.closedBall c B.radius ↔ 0 ≤ B.radius^2-‖e p-c‖^2
  rw [← h]
  constructor
  · intro hp'
    rw [← mark_footprint_image B]
    exact mem_image_of_mem _ hp'
  · exact fun h' => ⟨e p,h',e.left_inv hp⟩

theorem markFootprintDepth_positive_interior (B : H2L.CoordinateFootprint D) {p : D}
    (hp : p ∈ (chartAt Euclidean4 B.centre).source) (hd : 0 < markFootprintDepth B p) :
    p ∈ interior B.carrier := by
  have hs := (markFootprintDepth_smooth B).contMDiffAt
    ((chartAt Euclidean4 B.centre).open_source.mem_nhds hp)
  apply mem_interior_iff_mem_nhds.2
  filter_upwards [(chartAt Euclidean4 B.centre).open_source.mem_nhds hp,
    hs.continuousAt.eventually (lt_mem_nhds hd)] with q hq hdq
  exact (markFootprintDepth_read B hq).2 hdq.le

theorem markFootprintDepth_zero (B : H2L.CoordinateFootprint D) {p : D}
    (hp : p ∈ frontier B.carrier) :
    markFootprintDepth B p = 0 := by
  have hS := B.compact.isClosed.frontier_subset hp
  have hsrc := mark_footprint_source B hS
  exact le_antisymm (le_of_not_gt (fun h => hp.2 (markFootprintDepth_positive_interior B hsrc h)))
    ((markFootprintDepth_read B hsrc).1 hS)

theorem markFootprintDepth_regular (B : H2L.CoordinateFootprint D) {p : D}
    (hp : p ∈ frontier B.carrier) :
    mvfderiv 𝓘(ℝ,Euclidean4) (markFootprintDepth B) p ≠ 0 := by
  let I := 𝓘(ℝ,Euclidean4)
  let e := chartAt Euclidean4 B.centre
  let u := e p
  let v := u-e B.centre
  let F := fun q : Euclidean4 => B.radius^2 - ‖q-e B.centre‖^2
  let d := markFootprintDepth B
  have hs := mark_footprint_source B (B.compact.isClosed.frontier_subset hp)
  have ht : u ∈ e.target := e.map_source hs
  have hj : e.symm u = p := e.left_inv hs
  have hh : d ∘ e.symm =ᶠ[𝓝 u] F := by
    filter_upwards [e.open_target.mem_nhds ht] with q hq
    change B.radius^2-‖e (e.symm q)-e B.centre‖^2 = B.radius^2-‖q-e B.centre‖^2
    rw [e.right_inv hq]
  have hf : HasFDerivAt F ((0 : Euclidean4 →L[ℝ] ℝ) -
      (2 • innerSL ℝ v).comp (ContinuousLinearMap.id ℝ Euclidean4)) u := by
    exact (hasFDerivAt_const _ _).sub
      (((hasFDerivAt_id u).sub_const (e B.centre)).norm_sq)
  have hnorm : ‖v‖ = B.radius := by
    have he : B.radius^2 - ‖v‖^2 = 0 := markFootprintDepth_zero B hp
    nlinarith [norm_nonneg v, B.positive]
  have hF : fderiv ℝ F u v ≠ 0 := by
    rw [hf.fderiv]
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.add_apply,
      innerSL_apply_apply,two_smul,real_inner_self_eq_norm_sq,hnorm]
    nlinarith [sq_pos_of_pos B.positive]
  intro hzero
  apply hF
  have hd := ((markFootprintDepth_smooth B).contMDiffAt (e.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
  have hi' : ContMDiffAt I I ∞ e.symm u :=
    (contMDiffOn_chart_symm (I := I) (x := B.centre)).contMDiffAt (e.open_target.mem_nhds ht)
  have hi := hi'.mdifferentiableAt (by simp)
  change mvfderiv I d p = 0 at hzero
  have hf' : mvfderiv I (d ∘ e.symm) u = mvfderiv I F u := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun L : Euclidean4 →L[ℝ] ℝ => L v)
      (hh.mfderiv_eq (I := I) (I' := 𝓘(ℝ)))
  have hd' : MDifferentiableAt I 𝓘(ℝ) d (e.symm u) := hj.symm ▸ hd
  have hzero' : mvfderiv I F u = 0 := by
    rw [← hf',mvfderiv_comp u hd' hi,hj,hzero]
    rfl
  rw [mvfderiv_eq_fderiv] at hzero'
  exact congrArg (fun L : Euclidean4 →L[ℝ] ℝ => L v) hzero' 

end Poincare4D.H2K.CoordinateFootprint
