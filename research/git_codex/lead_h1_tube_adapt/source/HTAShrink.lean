import HTAShrinkCore
import HTAShrinkGeometry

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

theorem hta_modelOpen_subset (p : Placement) (k : ℕ) :
    modelOpen p k ⊆ modelRegion p k :=
  fun _ h => ⟨h.1, h.2.1.le, h.2.2.le⟩

/-- The explicit flow-and-chart formula supplies the unadapted tube. -/
def hta_shrinkTube {X : Set (W U)} {N : NeatFrontier U X}
    {S : HandleSiteR2 X N .attach} {G : Set (W U)}
    (C : HACenterChart S G) (R : HARadialField S G) (F : HTAFlow R.R)
    {s : ℝ} (hs : 0 < s) (har : Real.exp (-s) * 40 < C.r) :
    HAUnadaptedTube S G := by
  let a := Real.exp (-s)
  have ha : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)
  have har' : a * 40 < C.r := har
  have ha_r : a < C.r := by nlinarith
  let f : MS S.k → W U := fun w => F.map (C.chart (a • w)) (-s)
  have hscale := hta_scaled_region (k := S.k) S.placement ha har'
  have hAs : ContMDiff 𝓘(ℝ, MS S.k) 𝓘(ℝ, MS S.k) ∞ (fun w : MS S.k => a • w) :=
    contMDiff_iff_contDiff.mpr (contDiff_id.const_smul a)
  have hAi : ContMDiff 𝓘(ℝ, MS S.k) 𝓘(ℝ, MS S.k) ∞ (fun w : MS S.k => a⁻¹ • w) :=
    contMDiff_iff_contDiff.mpr (contDiff_id.const_smul a⁻¹)
  have hcancel (w : MS S.k) : F.map (f w) s = C.chart (a • w) := by
    simpa only [neg_neg] using F.cancel (C.chart (a • w)) (-s)
  have hmap : MapsTo (fun y => F.map y s) (f '' modelOpen S.placement S.k)
      (C.chart '' haBox S.placement S.k C.r) := by
    rintro y ⟨w, hw, rfl⟩
    change F.map (f w) s ∈ C.chart '' haBox S.placement S.k C.r
    rw [hcancel]
    exact ⟨a • w, hscale (hta_modelOpen_subset _ _ hw), rfl⟩
  refine {
    tube := f
    smooth := (F.fixed_smooth (-s)).comp_contMDiffOn
      (C.smooth.comp hAs.contMDiffOn hscale)
    isOpen_image := ?_
    inv := fun y => a⁻¹ • C.inv (F.map y s)
    inv_smooth := ?_
    left_inv := ?_
    core := ?_
    face := ?_
    off_face := ?_
    in_V := ?_ }
  · have heq : f '' modelOpen S.placement S.k =
        (F.homeomorph (-s)) '' (C.chart '' haBox S.placement S.k (a * 40)) := by
      rw [← hta_scaled_open S.placement ha, image_image, image_image]
      rfl
    rw [heq]
    exact (F.homeomorph (-s)).isOpen_image.mpr (C.small_image_open har'.le)
  · exact hAi.comp_contMDiffOn (C.inv_smooth.comp (F.fixed_smooth s).contMDiffOn hmap)
  · intro w hw
    rw [hcancel, C.left_inv _ (hscale hw), inv_smul_smul₀ ha.ne']
  · intro x hx
    have hxball : x ∈ closedBall (0 : Disk S.k) 1 := by
      cases hp : S.placement with
      | interior => simpa only [hp, coreDom] using hx
      | half e => simpa only [hp, coreDom] using hx
      | mixed e => exact False.elim (S.placement_ne_mixed e hp)
    have hxnorm : ‖x‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hxball
    have hax : ‖a • x‖ < C.r := by
      rw [hta_norm_smul ha]
      exact (mul_le_mul_of_nonneg_left hxnorm ha.le).trans_lt (by simpa using ha_r)
    change F.map (C.chart (a • (x, 0))) (-s) = S.core x
    have hpair : a • (x, (0 : Disk (5 - S.k))) = (a • x, 0) := by simp
    rw [hpair]
    rw [C.core _ hax]
    exact hta_shrink_core R F hxnorm hs
  · intro e hp
    rcases hp with hp | hp
    · rintro y ⟨w, hw, rfl⟩
      exact (F.strata _ (-s) e).mpr
        (C.face e hp ⟨a • w, ⟨hscale hw.1, (hta_face_smul _ ha w).mpr hw.2⟩, rfl⟩)
    · exact False.elim (S.placement_ne_mixed e hp)
  · rintro y ⟨w, hw, rfl⟩
    exact (F.interior _ (-s)).mpr (C.off_face
      ⟨a • w, ⟨hscale hw.1, fun h => hw.2 ((hta_face_smul _ ha w).mp h)⟩, rfl⟩)
  · rintro y ⟨w, hw, rfl⟩
    exact F.in_set R.support (C.in_G ⟨a • w, hscale hw, rfl⟩) (-s)

/-- T3, with exactly the frozen target type. T1 is an explicit input. -/
theorem ha_shrinkTubeTarget_holds : ha_shrinkTubeTarget U := by
  intro hflow X N S G _ C R
  obtain ⟨F⟩ := hta_flow_exists hflow R.smooth R.tangent R.compact
  let a : ℝ := min C.r 1 / 80
  have ha : 0 < a := div_pos (lt_min C.r_pos zero_lt_one) (by norm_num)
  have ha1 : a < 1 := by
    have h := min_le_right C.r (1 : ℝ)
    dsimp [a]
    linarith
  have har : a * 40 < C.r := by
    have h := min_le_left C.r (1 : ℝ)
    dsimp [a]
    linarith [C.r_pos]
  have hs : 0 < -Real.log a := neg_pos.mpr (Real.log_neg ha ha1)
  have he : Real.exp (-(-Real.log a)) = a := by rw [neg_neg, Real.exp_log ha]
  exact ⟨hta_shrinkTube C R F hs (by rwa [he])⟩

end Poincare4D.H1.Handle
