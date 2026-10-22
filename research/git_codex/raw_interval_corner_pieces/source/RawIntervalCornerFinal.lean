import RawIntervalNormalFrame

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.RawIntervalCorner
open DifferentialGeometry.Topology
open Poincare4D.ActualSmoothMorseNormalProducts Poincare4D.NormalTubeParallelTransversality
open Poincare4D.TransverseSphereIntersections Poincare4D.ActualTransverseSphereCornerChart
open Poincare4D.PrescribedLocalCornerPatch Poincare4D.PrescribedCornerImmersion
open Poincare4D.PrescribedCornerNormalFrame Poincare4D.WholeWhitneyCollar
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- Original actual two-tube patch and quotient frame from ENDPOINT regularity
alone. All map formulas refer to the unchanged original real extensions. -/
theorem exists_actual_local_corner_normal_frame
    (u v : CellBoundary 3)
    (h : normalSlice O T a u=normalSlice Q S b v)
    (ht : MeetTransverseAt (normalSlice O T a) (normalSlice Q S b) u v h)
    (A B : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    (hA0 : A 0=normalSlice O T a u) (hB0 : B 0=normalSlice O T a u)
    (hAf : ∀t,A t∈range (normalSlice O T a))
    (hBs : ∀t,B t∈range (normalSlice Q S b))
    (hAv : mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A 0 (1:ℝ)≠0)
    (hBv : mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) B 0 (1:ℝ)≠0) :
    ∃ C : ActualCornerChart O T Q S a b (normalSlice O T a u),
      ∃ε : ℝ,0<ε ∧ ∃H : Plane→X,
        PrescribedPatchData O T Q S a b C A B ε H ∧
          Nonempty (ContinuousNormalFrameOn H (openSquare ε)) := by
  obtain ⟨C⟩ := exists_actual_corner_chart O T Q S a b u v h ht
  have hAsrc : A 0∈C.chart.source := by rw [hA0]; exact C.mem_source
  have hBsrc : B 0∈C.chart.source := by rw [hB0]; exact C.mem_source
  have hCA := ((C.smooth (A 0) hAsrc).contMDiffAt
    (C.chart.open_source.mem_nhds hAsrc)).comp 0 (hA 0)
  have hCB := ((C.smooth (B 0) hBsrc).contMDiffAt
    (C.chart.open_source.mem_nhds hBsrc)).comp 0 (hB 0)
  have hFA : ContDiffAt ℝ ∞ (fun t : ℝ=>(C.chart (A t)).2) 0 := hCA.contDiffAt.snd
  have hFB : ContDiffAt ℝ ∞ (fun t : ℝ=>(C.chart (B t)).1) 0 := hCB.contDiffAt.fst
  have hnA := first_curve_coordinate_velocity_ne_zero O T Q S a b C A hA hAf
    (C.chart.open_source.preimage hA.continuous) (fun t ht=>ht) hAsrc hAv
  have hnB := second_curve_coordinate_velocity_ne_zero O T Q S a b C B hB hBs
    (C.chart.open_source.preimage hB.continuous) (fun t ht=>ht) hBsrc hBv
  obtain ⟨UA,hUA,hUAi,hUAv⟩ := curve_local_injective_velocity _ hFA hnA
  obtain ⟨UB,hUB,hUBi,hUBv⟩ := curve_local_injective_velocity _ hFB hnB
  have hAi : InjOn A UA := by
    intro x hx y hy he
    exact hUAi hx hy (congrArg (fun z=>(C.chart z).2) he)
  have hBi : InjOn B UB := by
    intro x hx y hy he
    exact hUBi hx hy (congrArg (fun z=>(C.chart z).1) he)
  obtain ⟨ε,hε,H,hH,hsub⟩ := exists_prescribed_local_corner_patch_local
    O T Q S a b C A B hA hB UA UB hUA hUB hAi hBi hA0 hB0 hAf hBs
  refine ⟨C,ε,hε,H,hH,⟨?_⟩⟩
  exact actualPrescribedCornerNormalFrame_local O T Q S a b C A B hA hB H hH
    (fun t ht=>hUAv t (hsub ht).1) (fun t ht=>hUBv t (hsub ht).2)


theorem curve_reverse_regular_at (α : ℝ→X)
    (hsm : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ α)
    (t : ℝ) (hreg : Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) α (1-t))) :
    Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (fun x=>α (1-x)) t) := by
  let f : ℝ→ℝ := fun x=>1-x
  have hs : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ f := contMDiff_const.sub contMDiff_id
  have hd : HasFDerivAt f (-ContinuousLinearMap.id ℝ ℝ) t := by
    have H : HasFDerivAt ((fun _ : ℝ=>(1:ℝ))-id)
        ((0 : ℝ→L[ℝ]ℝ)-ContinuousLinearMap.id ℝ ℝ) t :=
      (hasFDerivAt_const (1:ℝ) t).sub (hasFDerivAt_id t)
    have he : ((fun _ : ℝ=>(1:ℝ))-id)=f := rfl
    rw [he,zero_sub] at H
    exact H
  have hi : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) f t) := by
    apply PrescribedCornerImmersion.normed_mfderiv_injective_of_fderiv_injective
    rw [hd.fderiv]
    exact neg_injective
  change Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (α ∘ f) t)
  rw [mfderiv_comp t (hsm.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))]
  exact hreg.comp hi


theorem velocity_ne_zero_at (α : ℝ→X) (t : ℝ)
    (hreg : Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) α t)) :
    mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) α t (1:ℝ)≠0 := by
  intro h
  have he : (1:ℝ)=0 := hreg (h.trans (map_zero _).symm)
  norm_num at he

/-- Frozen RAW target: no global extension injectivity or regularity is added. -/
theorem rawIntervalCornerTarget_holds : rawIntervalCornerTarget O T Q S a b := by
  intro A
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨C₀,ε₀,hε₀,K₀,hK₀,⟨F₀⟩⟩ :=
    exists_actual_local_corner_normal_frame O T Q S a b A.u₀ A.v₀
      A.meet₀ A.transverse₀ A.arcs.leftExtension A.arcs.rightExtension
      A.arcs.left_smooth A.arcs.right_smooth A.left_zero
      (A.right_zero.trans A.meet₀.symm) A.left_sheet A.right_sheet
      (velocity_ne_zero_at _ 0 (A.arcs.left_regular 0 h0))
      (velocity_ne_zero_at _ 0 (A.arcs.right_regular 0 h0))
  have hL1 : Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
      (fun t=>A.arcs.leftExtension (1-t)) 0) := by
    apply curve_reverse_regular_at _ A.arcs.left_smooth 0
    exact A.arcs.left_regular (1-0) (by constructor <;> norm_num)
  have hR1 : Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
      (fun t=>A.arcs.rightExtension (1-t)) 0) := by
    apply curve_reverse_regular_at _ A.arcs.right_smooth 0
    exact A.arcs.right_regular (1-0) (by constructor <;> norm_num)
  obtain ⟨C₁,ε₁,hε₁,K₁,hK₁,⟨F₁⟩⟩ :=
    exists_actual_local_corner_normal_frame O T Q S a b A.u₁ A.v₁
      A.meet₁ A.transverse₁ (fun t=>A.arcs.leftExtension (1-t))
      (fun t=>A.arcs.rightExtension (1-t))
      (A.arcs.left_smooth.comp (contMDiff_const.sub contMDiff_id))
      (A.arcs.right_smooth.comp (contMDiff_const.sub contMDiff_id))
      (by simpa only [sub_zero] using A.left_one)
      (by simpa only [sub_zero] using A.right_one.trans A.meet₁.symm)
      (fun t=>A.left_sheet (1-t)) (fun t=>A.right_sheet (1-t))
      (velocity_ne_zero_at _ 0 hL1) (velocity_ne_zero_at _ 0 hR1)
  refine ⟨⟨{
    chart := C₀
    radius := ε₀
    radius_pos := hε₀
    map := K₀
    patch := hK₀
    frame := F₀
    width := min ε₀ (1/8)
    width_pos := lt_min hε₀ (by norm_num)
    width_le_radius := min_le_left _ _
    width_le_eighth := min_le_right _ _
    source_image_open := (source_corner_images_open (min_le_right ε₀ (1/8))).1 }⟩,
    ⟨{
    chart := C₁
    radius := ε₁
    radius_pos := hε₁
    map := K₁
    patch := hK₁
    frame := F₁
    width := min ε₁ (1/8)
    width_pos := lt_min hε₁ (by norm_num)
    width_le_radius := min_le_left _ _
    width_le_eighth := min_le_right _ _
    source_image_open := (source_corner_images_open (min_le_right ε₁ (1/8))).2 }⟩⟩

end Poincare4D.RawIntervalCorner
