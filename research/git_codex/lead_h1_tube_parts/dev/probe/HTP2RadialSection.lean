import HTPRadialPatch
import HTPCenterNormal
import HLFGlue
import HLFLocalBase

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap Classical
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold

/-- A locally smooth Euclidean coordinate map has a globally smooth representative near a. -/
theorem htp2_smooth_representative {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) {A : Set E} (hA : IsOpen A) (hf : ContDiffOn ℝ ∞ f A)
    {a : E} (ha : a ∈ A) : ∃ g : E → F, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 a] f := by
  obtain ⟨d, hd, hdA⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hA.mem_nhds ha)
  let b : ContDiffBump a :=
    { rIn := d / 2, rOut := d, rIn_pos := half_pos hd, rIn_lt_rOut := half_lt_self hd }
  have hbA : tsupport (b : E → ℝ) ⊆ A := by rw [b.tsupport_eq]; exact hdA
  refine ⟨fun x => b x • f x, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport (b : E → ℝ)
    · exact b.contDiffAt.smul ((hf x (hbA hx)).contDiffAt (hA.mem_nhds (hbA hx)))
    · apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (b : E → ℝ)).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  · filter_upwards [b.eventuallyEq_one] with x hx
    rw [show b x = 1 from hx, one_smul]

section Pullback
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ F H}
variable [IsManifold I ∞ M]

/-- A smooth Euclidean field pulls back to a smooth tangent section on a coordinate source. -/
theorem htp2_pullback_section (d : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
    (v : E → E) (hv : ContDiff ℝ ∞ v) :
    ContMDiffOn I I.tangent ∞ (fun y =>
      (⟨y, _root_.VectorField.mpullback I 𝓘(ℝ, E) d v y⟩ : TangentBundle I M)) d.source := by
  have hV : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
      (fun z => (⟨z,v z⟩ : TangentBundle 𝓘(ℝ, E) E)) := by
    intro z
    apply Bundle.contMDiffAt_totalSpace.mpr
    refine ⟨contMDiffAt_id, ?_⟩
    simpa using hv.contDiffAt.contMDiffAt
  exact DifferentialGeometry.VectorField.contMDiffOn_mpullback_partialDiffeomorph d
    (by simp) hV.contMDiffOn
/-- The chart pullback preserves the exact tangent value of an immersed parametrization. -/
theorem htp2_pullback_value {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (d : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (c : D → M) {x u : D}
    (hc : MDifferentiableAt 𝓘(ℝ, D) I c x) (hx : c x ∈ d.source)
    (f : D → E) (heq : f =ᶠ[𝓝 x] d ∘ c) (v : E → E)
    (hv : v (d (c x)) = fderiv ℝ f x u) :
    _root_.VectorField.mpullback I 𝓘(ℝ, E) d v (c x) = mfderiv 𝓘(ℝ, D) I c x u := by
  have hdf : fderiv ℝ f x u = mfderiv I 𝓘(ℝ, E) d (c x)
      (mfderiv 𝓘(ℝ, D) I c x u) := by
    have h := DFunLike.congr_fun
      (heq.mfderiv_eq.trans (mfderiv_comp x (d.mdifferentiableAt (by simp) hx) hc)) u
    rw [mfderiv_eq_fderiv] at h
    convert! h using 1
  change (mfderiv I 𝓘(ℝ, E) d (c x)).inverse (v (d (c x))) = _
  rw [hv, hdf]
  obtain ⟨L,hL⟩ := DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
    d (by simp) hx
  erw [← hL, ContinuousLinearMap.inverse_equiv]
  exact L.symm_apply_apply _
end Pullback

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem htp2_coreDom {X : Set (W U)} {N : NeatFrontier U X} (S : HandleSiteR2 X N .attach) :
    coreDom S.placement S.k = closedBall 0 1 := by
  cases hp : S.placement with
  | interior => rfl
  | half s => rfl
  | mixed s => exact (S.placement_ne_mixed s hp).elim

theorem htp2_disk_compact {X : Set (W U)} {N : NeatFrontier U X} (S : HandleSiteR2 X N .attach) :
    IsCompact S.disk := by
  unfold HandleSiteR2.disk
  rw [htp2_coreDom S]
  exact (isCompact_closedBall (0 : Disk S.k) 1).image S.smooth.continuous

/-- The precise local section interface consumed by the finite radial assembly.
Agreement is on every point of the compact core whose image is in O. -/
def HTP2LocalRadial {X : Set (W U)} {N : NeatFrontier U X} (S : HandleSiteR2 X N .attach) : Prop :=
  ∀ w ∈ S.disk, ∃ O : Set (W U), IsOpen O ∧ w ∈ O ∧
    ∃ V : (y : W U) → TangentSpace nativeModel y,
      ContMDiffOn nativeModel nativeModel.tangent ∞
        (fun y => (⟨y,V y⟩ : TangentBundle nativeModel (W U))) O ∧
      (∀ y ∈ O, y ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P)) →
        haD (haHeight U) y (V y) = 0) ∧
      ∀ x ∈ closedBall (0 : Disk S.k) 1, S.core x ∈ O →
        V (S.core x) = mfderiv 𝓘(ℝ, Disk S.k) nativeModel S.core x (-x)

end Poincare4D.H1.Handle
