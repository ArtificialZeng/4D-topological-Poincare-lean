import HTAField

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

theorem hta_slice_modelRegion {w : MS S.k} (hw : w ∈ modelOpen S.placement S.k)
    {x : Disk S.k} (hx : ‖x‖ < 40) : (x, w.2) ∈ modelRegion S.placement S.k := by
  refine ⟨?_, hx.le, hw.2.2.le⟩
  cases hp : S.placement with
  | interior => exact mem_univ _
  | half e => simpa [hp, modelDomain] using hw.1
  | mixed e => exact False.elim (S.placement_ne_mixed e hp)

theorem hta_slice_smooth (f : W U → ℝ) (hf : ContMDiff nativeModel 𝓘(ℝ) ∞ f)
    {w : MS S.k} (hw : w ∈ modelOpen S.placement S.k) :
    ContDiffOn ℝ ∞ (fun x : Disk S.k => f (T.tube (x, w.2))) (ball 0 40) := by
  have hp : ContMDiff 𝓘(ℝ, Disk S.k) 𝓘(ℝ, MS S.k) ∞ (fun x : Disk S.k => (x, w.2)) :=
    contMDiff_iff_contDiff.mpr (contDiff_id.prodMk contDiff_const)
  apply contMDiffOn_iff_contDiffOn.mp
  exact (hf.comp_contMDiffOn T.smooth).comp hp.contMDiffOn (fun x hx =>
    hta_slice_modelRegion hw (by simpa [mem_ball, dist_zero_right] using hx))

/-- The ambient radial derivative is the ordinary derivative along the x-slice. -/
theorem htaPushRadial_slice (f : W U → ℝ) (hf : ContMDiff nativeModel 𝓘(ℝ) ∞ f)
    {w : MS S.k} (hw : w ∈ modelOpen S.placement S.k) :
    haD f (T.tube w) (htaPushRadial T (T.tube w)) =
      fderiv ℝ (fun x : Disk S.k => f (T.tube (x, w.2))) w.1 w.1 := by
  have hwr := hta_modelOpen_subset _ _ hw
  have hu := (hta_modelRegion_uniqueDiff S.le_two S.placement S.placement_ne_mixed).uniqueMDiffOn
  have hchain := mfderivWithin_comp w
    ((hf.mdifferentiableAt (by simp)).mdifferentiableWithinAt (s := univ))
    (T.smooth.mdifferentiableOn (by simp) w hwr) (mapsTo_univ _ _) (hu w hwr)
  rw [mfderivWithin_univ, mfderivWithin_eq_fderivWithin] at hchain
  have hval := congrArg (fun L : MS S.k →L[ℝ] ℝ => L (w.1, 0)) hchain
  have hxb : w.1 ∈ ball (0 : Disk S.k) 40 := by
    simpa [mem_ball, dist_zero_right] using hw.2.1
  have hp : ContDiff ℝ ∞ (fun x : Disk S.k => (x, w.2)) :=
    contDiff_id.prodMk contDiff_const
  have hmap : MapsTo (fun x : Disk S.k => (x, w.2)) (ball 0 40)
      (modelRegion S.placement S.k) := fun x hx =>
    hta_slice_modelRegion hw (by simpa [mem_ball, dist_zero_right] using hx)
  have hc := fderivWithin_comp w.1
    ((hf.comp_contMDiffOn T.smooth).contDiffOn.differentiableOn (by simp) w hwr)
    ((hp.differentiable (by simp) w.1).differentiableWithinAt) hmap
    (isOpen_ball.uniqueDiffWithinAt (𝕜 := ℝ) hxb)
  change fderivWithin ℝ (fun x : Disk S.k => f (T.tube (x, w.2))) (ball 0 40) w.1 = _ at hc
  have hs := ((hta_slice_smooth T f hf hw) w.1 hxb).contDiffAt (isOpen_ball.mem_nhds hxb)
  have hux := isOpen_ball.uniqueDiffWithinAt (𝕜 := ℝ) hxb
  rw [(hs.differentiableAt (by simp)).fderivWithin hux,
    (hp.differentiable (by simp) w.1).fderivWithin hux,
    (hasFDerivAt_prodMk_left w.1 w.2).fderiv] at hc
  have he := congrArg (fun L : Disk S.k →L[ℝ] ℝ => L w.1) hc
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at he
  dsimp only [haD, htaPushRadial]
  rw [T.left_inv w hwr]
  exact hval.symm.trans he.symm

theorem htaPushRadial_height_face {w : MS S.k}
    (hw : w ∈ modelOpen S.placement S.k) (hface : w ∈ modelFace S.placement S.k) :
    haD (haHeight U) (T.tube w) (htaPushRadial T (T.tube w)) = 0 := by
  rw [htaPushRadial_slice T (haHeight U) haHeight_smooth hw]
  cases hp : S.placement with
  | interior => simpa [hp, modelFace] using hface
  | mixed e => exact False.elim (S.placement_ne_mixed e hp)
  | half e =>
    let c : ℝ := match e with | .bottom => 0 | .top => 1
    have heq : (fun x : Disk S.k => haHeight U (T.tube (x, w.2))) =ᶠ[𝓝 w.1] (fun _ => c) := by
      have hxb : w.1 ∈ ball (0 : Disk S.k) 40 := by
        simpa [mem_ball, dist_zero_right] using hw.2.1
      filter_upwards [isOpen_ball.mem_nhds hxb] with x hx
      have hs : T.tube (x, w.2) ∈ sideSet U e := T.face e (Or.inl hp)
        ⟨(x, w.2), ⟨hta_slice_modelRegion hw (by simpa [mem_ball, dist_zero_right] using hx),
          by simpa [hp, modelFace] using hface⟩, rfl⟩
      cases e with
      | bottom =>
        change T.tube (x, w.2) ∈ range (bottom (U : Set P)) at hs
        rw [ha_range_bottom] at hs
        exact hs
      | top =>
        change T.tube (x, w.2) ∈ range (top (U : Set P)) at hs
        rw [ha_range_top] at hs
        exact hs
    rw [heq.fderiv_eq]
    simp

/-- At every physical end point in the tube, the pushed radial field is height-horizontal. -/
theorem htaPushRadial_height_zero {w : W U}
    (hw : w ∈ T.tube '' modelOpen S.placement S.k)
    (he : w ∈ sideSet U .bottom ∪ sideSet U .top) :
    haD (haHeight U) w (htaPushRadial T w) = 0 := by
  obtain ⟨u, hu, rfl⟩ := hw
  have hf : u ∈ modelFace S.placement S.k := by
    by_contra hn
    have hi := T.off_face ⟨u, ⟨hta_modelOpen_subset _ _ hu, hn⟩, rfl⟩
    exact hi he
  exact htaPushRadial_height_face T hu hf

end Poincare4D.H1.Handle
