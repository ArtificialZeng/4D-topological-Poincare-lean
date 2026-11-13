import HTAFieldCore
import HTAFieldGeometry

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
  {G : Set (W U)} (T : HAUnadaptedTube S G)

theorem HAUnadaptedTube.right_inv {w : W U}
    (hw : w ∈ T.tube '' modelRegion S.placement S.k) : T.tube (T.inv w) = w := by
  obtain ⟨u, hu, rfl⟩ := hw
  rw [T.left_inv u hu]

theorem HAUnadaptedTube.inv_mem {w : W U}
    (hw : w ∈ T.tube '' modelOpen S.placement S.k) :
    T.inv w ∈ modelRegion S.placement S.k := by
  obtain ⟨u, hu, rfl⟩ := hw
  rw [T.left_inv u (hta_modelOpen_subset _ _ hu)]
  exact hta_modelOpen_subset _ _ hu

/-- The pushed radial coordinate field, before cutoff and rate normalisation. -/
def htaPushRadial (w : W U) : TangentSpace nativeModel w :=
  mfderivWithin 𝓘(ℝ, MS S.k) nativeModel T.tube (modelRegion S.placement S.k)
    (T.inv w) ((T.inv w).1, 0)

/-- Smoothness of the pushed field through the physical boundary. -/
theorem htaPushRadial_smooth : ContMDiffOn nativeModel nativeModel.tangent ∞
    (fun w => (⟨w, htaPushRadial T w⟩ : TangentBundle nativeModel (W U)))
    (T.tube '' modelOpen S.placement S.k) := by
  have hu := (hta_modelRegion_uniqueDiff S.le_two S.placement S.placement_ne_mixed).uniqueMDiffOn
  have ht := T.smooth.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hu
  have hr : ContMDiff 𝓘(ℝ, MS S.k) (𝓘(ℝ, MS S.k)).tangent ∞
      (fun u : MS S.k => (⟨u, (u.1, 0)⟩ : TangentBundle 𝓘(ℝ, MS S.k) (MS S.k))) :=
    contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_fst.prodMk contDiff_const)
  have hc := ht.comp (hr.comp_contMDiffOn T.inv_smooth) (by
    intro w hw
    exact T.inv_mem hw)
  apply hc.congr
  intro w hw
  have hi := T.right_inv ((image_mono (hta_modelOpen_subset _ _)) hw)
  dsimp only [Function.comp_apply, tangentMapWithin, htaPushRadial]
  congr 1
  exact hi.symm

/-- The defining function's derivative along the pushed radial field. -/
def htaRadialRate (w : W U) : ℝ := haD N.ρ w (htaPushRadial T w)

theorem htaRadialRate_smooth : ContMDiffOn nativeModel 𝓘(ℝ) ∞ (htaRadialRate T)
    (T.tube '' modelOpen S.placement S.k) := by
  have ht := N.smooth.contMDiff_tangentMap (m := ∞) (by simp)
  have hc := ht.comp_contMDiffOn (htaPushRadial_smooth T)
  exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp_contMDiffOn hc

theorem hta_plane_modelOpen {x : Disk S.k} (hx : ‖x‖ < 40) :
    (x, (0 : Disk (5 - S.k))) ∈ modelOpen S.placement S.k := by
  refine ⟨?_, hx, by simp⟩
  cases hp : S.placement with
  | interior => simp [hp, modelDomain]
  | half e => simp [hp, modelDomain, fc]
  | mixed e => exact False.elim (S.placement_ne_mixed e hp)

/-- Coordinate formula for the ambient rate, including points on a half-space face. -/
theorem htaRadialRate_tube {w : MS S.k} (hw : w ∈ modelRegion S.placement S.k) :
    htaRadialRate T (T.tube w) =
      fderivWithin ℝ (N.ρ ∘ T.tube) (modelRegion S.placement S.k) w (w.1, 0) := by
  have hu := (hta_modelRegion_uniqueDiff S.le_two S.placement S.placement_ne_mixed).uniqueMDiffOn
  have hc := mfderivWithin_comp w
    ((N.smooth.mdifferentiableAt (by simp)).mdifferentiableWithinAt (s := univ))
    (T.smooth.mdifferentiableOn (by simp) w hw) (mapsTo_univ _ _) (hu w hw)
  rw [mfderivWithin_univ, mfderivWithin_eq_fderivWithin] at hc
  have he := congrArg (fun L : MS S.k →L[ℝ] ℝ => L (w.1, 0)) hc
  dsimp only [htaRadialRate, haD, htaPushRadial]
  rw [T.left_inv w hw]
  exact he.symm

/-- The ambient radial rate is positive at every actual attaching point. -/
theorem htaRadialRate_core_pos {x : Disk S.k} (hx : x ∈ attachArc S.placement S.k) :
    0 < htaRadialRate T (T.tube (x, 0)) := by
  have hxs : x ∈ sphere (0 : Disk S.k) 1 := by
    cases hp : S.placement with
    | interior => simpa only [hp, attachArc] using hx
    | half e => simpa only [hp, attachArc] using hx
    | mixed e => exact False.elim (S.placement_ne_mixed e hp)
  have hxn : ‖x‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hxs
  have hxb : x ∈ ball (0 : Disk S.k) 40 := by
    simp [mem_ball, dist_zero_right, hxn]
  have hp : ContDiff ℝ ∞ (fun y : Disk S.k => (y, (0 : Disk (5 - S.k)))) :=
    contDiff_id.prodMk contDiff_const
  have hg := (N.smooth.comp_contMDiffOn T.smooth).contDiffOn.differentiableOn (by simp)
  have hmap : MapsTo (fun y : Disk S.k => (y, (0 : Disk (5 - S.k))))
      (ball 0 40) (modelRegion S.placement S.k) := by
    intro y hy
    apply hta_modelOpen_subset
    exact hta_plane_modelOpen (by simpa [mem_ball, dist_zero_right] using hy)
  have hux := isOpen_ball.uniqueDiffWithinAt (𝕜 := ℝ) hxb
  have hc := fderivWithin_comp x (hg (x, 0) (hmap hxb))
    ((hp.differentiable (by simp) x).differentiableWithinAt) hmap hux
  change fderivWithin ℝ (fun y : Disk S.k => N.ρ (T.tube (y, 0))) (ball 0 40) x = _ at hc
  have ht := ((hta_coreHeight_smooth T) x hxb).contDiffAt (isOpen_ball.mem_nhds hxb)
  rw [(ht.differentiableAt (by simp)).fderivWithin hux,
    (hp.differentiable (by simp) x).fderivWithin hux] at hc
  have he := congrArg (fun L : Disk S.k →L[ℝ] ℝ => L x) hc
  rw [(hasFDerivAt_prodMk_left x (0 : Disk (5 - S.k))).fderiv] at he
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at he
  rw [htaRadialRate_tube T (hmap hxb)]
  change 0 < fderivWithin ℝ (N.ρ ∘ T.tube) (modelRegion S.placement S.k) (x, 0) (x, 0)
  rw [← he]
  exact hta_core_radial_pos T hx

end Poincare4D.H1.Handle
