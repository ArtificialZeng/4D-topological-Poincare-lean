import H2JInwardField
import CappedNativeCompleteness
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2F
open NativeComparisonTransport DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

structure NativeFlowFamily (V : NativeField U) where
  flow : ℝ × W U → W U
  zero : ∀ x, flow (0,x) = x
  add : ∀ s t x, flow (s+t,x) = flow (s,flow (t,x))
  integral : ∀ x, IsMIntegralCurve (I := nativeModel) (fun t => flow (t,x)) V
  fixed : ∀ x ∉ tsupport V, ∀ t, flow (t,x) = x
  smooth_near_zero : ∀ x, ∃ G : Set (ℝ × W U), IsOpen G ∧ (0,x) ∈ G ∧
    ContMDiffOn (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞ flow G

/-- The same complete native flow supplies both the group law and the
jointly continuous germ used in the variable-time formula. -/
theorem nativeFlowFamily_exists (V : NativeField U)
    (hV : ContMDiff nativeModel nativeModel.tangent ∞ (fun x => (⟨x,V x⟩ : TangentBundle nativeModel (W U))))
    (hK : IsCompact (tsupport V)) (haway : Disjoint (tsupport V) (cylinderBoundary U)) :
    Nonempty (NativeFlowFamily V) := by
  have htan : NativeFlow.TangentToEnds U V := by
    intro x hx
    have hz : V x = 0 := by
      by_contra hn
      exact disjoint_left.1 haway (subset_closure hn) hx
    rw [hz,map_zero,map_zero]
  obtain ⟨Φ,h0,hi,ha,_,hfix,hnear⟩ :=
    NativeBoundaryFlow.exists_capped_complete_solution_family U V hV htan hK
  refine ⟨⟨fun p => Φ p.2 p.1,h0,fun s t x => ha x t s,hi,hfix,?_⟩⟩
  intro x
  obtain ⟨G,hG,hx,r,hr,hs⟩ := hnear x
  exact ⟨Ioo (-r) r ×ˢ G,isOpen_Ioo.prod hG,⟨⟨by linarith,hr⟩,hx⟩,hs⟩

namespace NativeFlowFamily
variable {V : NativeField U} (F : NativeFlowFamily V)

/-- Compactness gives one time and an open neighborhood with both uniform
joint continuity and confinement in the region where calibration holds. -/
theorem uniformConfinement {K R : Set (W U)} (hK : IsCompact K) (hR : IsOpen R) (hKR : K ⊆ R) :
    ∃ δ > (0:ℝ), ∃ G : Set (W U), IsOpen G ∧ K ⊆ G ∧
      ContinuousOn F.flow (Icc (-δ) δ ×ˢ G) ∧ MapsTo F.flow (Icc (-δ) δ ×ˢ G) R := by
  choose D hD hDx hDs using F.smooth_near_zero
  let J := ⋃ x, D x
  have hJ : IsOpen J := isOpen_iUnion hD
  have hC : ContinuousOn F.flow J := by
    intro q hq
    obtain ⟨x,hqx⟩ := mem_iUnion.1 hq
    exact ((hDs x).continuousOn.continuousAt ((hD x).mem_nhds hqx)).continuousWithinAt
  let A := J ∩ F.flow ⁻¹' R
  have hA : IsOpen A := hC.isOpen_inter_preimage hJ hR
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ A := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    have htz : t = 0 := ht
    subst t
    exact ⟨mem_iUnion.2 ⟨x,hDx x⟩,by change F.flow (0,x) ∈ R; rw [F.zero]; exact hKR hx⟩
  obtain ⟨T,G,hT,hG,hz,hKG,hTG⟩ := generalized_tube_lemma isCompact_singleton hK hA hsub
  obtain ⟨a,ha,hball⟩ := Metric.isOpen_iff.mp hT 0 (hz (by simp))
  have hTime : Icc (-(a/2)) (a/2) ⊆ T := by
    intro t ht
    apply hball
    change dist t 0 < a
    rw [Real.dist_eq,sub_zero]
    exact (abs_le.2 ht).trans_lt (by linarith)
  have hsmall : Icc (-(a/2)) (a/2) ×ˢ G ⊆ A := (prod_mono hTime (Subset.rfl)).trans hTG
  exact ⟨a/2,by positivity,G,hG,hKG,hC.mono (hsmall.trans inter_subset_left),fun _ h => (hsmall h).2⟩

private theorem scalarDeriv (x : W U) (t : ℝ) {f : W U → ℝ}
    (hf : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ f) :
    HasDerivAt (fun s => f (F.flow (s,x)))
      (mvfderiv nativeModel f (F.flow (t,x)) (V (F.flow (t,x)))) t := by
  let L := mfderiv nativeModel 𝓘(ℝ,ℝ) f (F.flow (t,x))
  let v := V (F.flow (t,x))
  let velocity : ℝ := L v
  have hL : L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v) =
      ContinuousLinearMap.toSpanSingleton ℝ velocity := by
    apply ContinuousLinearMap.ext
    intro r
    change L (((1 : ℝ →L[ℝ] ℝ) r) • v) = r • velocity
    rw [map_smul]
    rfl
  have hd := ((hf (F.flow (t,x))).mdifferentiableAt (by simp)).hasMFDerivAt.comp t (F.integral x t)
  have hr := hasMFDerivAt_iff_hasFDerivAt.1 hd
  exact hasDerivAt_iff_hasFDerivAt.mpr (hr.congr_fderiv hL)

/-- The affine condition on the field becomes exact translation for
any whole orbit segment inside the calibrated region. -/
theorem translateOn {f g : W U → ℝ} (hf : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ f)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) {K : Set (W U)}
    (hV : ∀ x ∈ K, V x ∈ inwardDirections f g x) {x : W U} {δ : ℝ} (hδ : 0 < δ)
    (hStay : ∀ t ∈ Icc (-δ) δ, F.flow (t,x) ∈ K) :
    ∀ t ∈ Icc (-δ) δ, (f (F.flow (t,x)),g (F.flow (t,x))) = (f x+t,g x+t) := by
  have one_fn (a : W U → ℝ) (ha : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ a)
      (hD : ∀ y ∈ K, mvfderiv nativeModel a y (V y) = 1) :
      ∀ t ∈ Icc (-δ) δ, a (F.flow (t,x)) = a x+t := by
    let u := fun s : ℝ => a (F.flow (s,x))-s
    have hd (s : ℝ) : HasDerivAt (fun t => a (F.flow (t,x)))
        (mvfderiv nativeModel a (F.flow (s,x)) (V (F.flow (s,x)))) s := F.scalarDeriv x s ha
    have hc : Continuous u := (continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt).sub continuous_id
    have he : ∀ s ∈ Icc (-δ) δ, u s = u (-δ) := constant_of_has_deriv_right_zero hc.continuousOn
      (fun s hs => by
        have hh := (hd s).sub (hasDerivAt_id s)
        rw [hD _ (hStay s ⟨hs.1,hs.2.le⟩),sub_self] at hh
        exact hh.hasDerivWithinAt)
    intro t ht
    have h := (he t ht).trans (he 0 ⟨by linarith,hδ.le⟩).symm
    change a (F.flow (t,x))-t = a (F.flow (0,x))-0 at h
    rw [F.zero] at h
    linarith
  intro t ht
  exact Prod.ext (one_fn f hf (fun y hy => (hV y hy).1) t ht)
    (one_fn g hg (fun y hy => (hV y hy).2) t ht)

end NativeFlowFamily
end Poincare4D.H2J
