import HTAFieldSupply
import HTAFieldCoords

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {X : Set (W U)} {N : NeatFrontier U X} {S : HandleSiteR2 X N .attach}
  {G : Set (W U)} (T : HAUnadaptedTube S G) (D : HTAAdaptFieldData T)
  (F : HTAFlow (htaNormalizedField T D.b))

theorem hta_field_support_image : tsupport (htaNormalizedField T D.b) ⊆
    T.tube '' modelOpen S.placement S.k :=
  ((htaNormalizedField_support T D.b).trans D.support).trans inter_subset_left

theorem hta_flow_image {w : W U} (hw : w ∈ T.tube '' modelOpen S.placement S.k) (t : ℝ) :
    F.map w t ∈ T.tube '' modelOpen S.placement S.k :=
  F.in_set (hta_field_support_image T D) hw t

theorem hta_normalized_inv {w : W U} (hw : w ∈ T.tube '' modelOpen S.placement S.k) :
    mfderiv nativeModel 𝓘(ℝ, MS S.k) T.inv w (htaNormalizedField T D.b w) =
      (D.b w / htaRadialRate T w) • ((T.inv w).1, 0) := by
  dsimp only [htaNormalizedField]
  rw [map_smul, htaPushRadial_inv T hw]

theorem hta_flow_inv_deriv {w : W U} (hw : w ∈ T.tube '' modelOpen S.placement S.k) (t : ℝ) :
    HasDerivAt (fun t : ℝ => T.inv (F.map w t))
      ((D.b (F.map w t) / htaRadialRate T (F.map w t)) • ((T.inv (F.map w t)).1, 0)) t := by
  have hft := hta_flow_image T D F hw t
  have hi := (T.inv_smooth _ hft).contMDiffAt (T.isOpen_image.mem_nhds hft)
  have hc : HasFDerivAt (T.inv ∘ F.map w) (_ : ℝ →L[ℝ] MS S.k) t :=
    hasMFDerivAt_iff_hasFDerivAt.mp
      ((hi.mdifferentiableAt (by simp)).hasMFDerivAt.comp t (F.curve w t))
  have hd := hc.hasDerivAt
  change HasDerivAt (fun t : ℝ => T.inv (F.map w t)) _ t at hd
  apply hd.congr_deriv
  change mfderiv nativeModel 𝓘(ℝ, MS S.k) T.inv (F.map w t)
    ((1 : ℝ) • htaNormalizedField T D.b (F.map w t)) = _
  rw [one_smul, hta_normalized_inv T D hft]

/-- The normal coordinate is a first integral of the global adaptation flow. -/
theorem hta_flow_normal {w : W U} (hw : w ∈ T.tube '' modelOpen S.placement S.k) (t : ℝ) :
    (T.inv (F.map w t)).2 = (T.inv w).2 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (T.inv (F.map w t)).2) 0 t := by
    intro t
    simpa using (hta_flow_inv_deriv T D F hw t).hasFDerivAt.snd.hasDerivAt
  have he := IsOpen.is_const_of_deriv_eq_zero (f := fun t : ℝ => (T.inv (F.map w t)).2)
    isOpen_univ isPreconnected_univ
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    (fun t _ => (hd t).deriv) (mem_univ t) (mem_univ 0)
  simpa only [F.zero] using he

theorem hta_positive_x_ne_zero {w : W U} (hw : w ∈ htaPositiveRegion T) : (T.inv w).1 ≠ 0 := by
  intro hz
  have hr : htaRadialRate T w = 0 := by
    dsimp only [htaRadialRate, htaPushRadial, haD]
    rw [show ((T.inv w).1, (0 : Disk (5 - S.k))) = (0 : MS S.k) by simp [hz], map_zero, map_zero]
  exact (ne_of_gt hw.2) hr

theorem hta_flow_x_ne_zero {w : W U} (hw : (T.inv w).1 ≠ 0) (t : ℝ) :
    (T.inv (F.map w t)).1 ≠ 0 := by
  intro hz
  have hp : F.map w t ∉ htaPositiveRegion T := fun h => hta_positive_x_ne_zero T h hz
  have hs : F.map w t ∉ tsupport (htaNormalizedField T D.b) :=
    fun h => hp (((htaNormalizedField_support T D.b).trans D.support) h)
  have he : F.map w t = w := (F.stationary _ hs (-t)).symm.trans (F.cancel w t)
  exact hw (by rwa [he] at hz)

/-- Radial motion has constant unit direction. -/
theorem hta_radial_direction_deriv {k : ℕ} {x : ℝ → Disk k} {t a : ℝ}
    (hx : HasDerivAt x (a • x t) t) (hne : x t ≠ 0) :
    HasDerivAt (fun t : ℝ => ‖x t‖⁻¹ • x t) 0 t := by
  have hn := (hx.differentiableAt.norm ℝ hne).hasDerivAt
  have hsq : HasDerivAt (fun t : ℝ => ‖x t‖ ^ 2) (2 * (a * ‖x t‖ ^ 2)) t := by
    simpa [inner_smul_right, real_inner_self_eq_norm_sq] using hx.norm_sq
  have he := (hn.pow 2).unique hsq
  norm_num at he
  have hnorm : ‖x t‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hv : deriv (fun t : ℝ => ‖x t‖) t = a * ‖x t‖ := by
    have hp : (2 * ‖x t‖) * (deriv (fun t : ℝ => ‖x t‖) t - a * ‖x t‖) = 0 := by
      nlinarith [he]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (mul_ne_zero (by norm_num) hnorm))
  rw [hv] at hn
  have hd := (hn.inv hnorm).smul hx
  have hz : ‖x t‖⁻¹ * a + -(a * ‖x t‖) / ‖x t‖ ^ 2 = 0 := by
    field_simp
    <;> ring
  change HasDerivAt (fun t : ℝ => ‖x t‖⁻¹ • x t) _ t at hd
  simpa only [Pi.inv_apply, smul_smul, ← add_smul, hz, zero_smul] using hd

theorem hta_flow_direction {w : W U} (hw : w ∈ T.tube '' modelOpen S.placement S.k)
    (hne : (T.inv w).1 ≠ 0) (t : ℝ) :
    ‖(T.inv (F.map w t)).1‖⁻¹ • (T.inv (F.map w t)).1 = ‖(T.inv w).1‖⁻¹ • (T.inv w).1 := by
  have hd : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => ‖(T.inv (F.map w t)).1‖⁻¹ • (T.inv (F.map w t)).1) 0 t := by
    intro t
    have hx := (hta_flow_inv_deriv T D F hw t).hasFDerivAt.fst.hasDerivAt
    apply hta_radial_direction_deriv (x := fun t : ℝ => (T.inv (F.map w t)).1)
      (a := D.b (F.map w t) / htaRadialRate T (F.map w t))
    · simpa using hx
    · exact hta_flow_x_ne_zero T D F hne t
  have he := IsOpen.is_const_of_deriv_eq_zero
    (f := fun t : ℝ => ‖(T.inv (F.map w t)).1‖⁻¹ • (T.inv (F.map w t)).1)
    isOpen_univ isPreconnected_univ
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    (fun t _ => (hd t).deriv) (mem_univ t) (mem_univ 0)
  simpa only [F.zero] using he

end Poincare4D.H1.Handle
