import CornerPiecesTarget
import C4TubeRibbonConsumer

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.WholeWhitneyCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open PrescribedLocalCornerPatch PrescribedCornerNormalFrame
open SmoothSignedWhitneyBoundaries
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

theorem curve_velocity_ne_zero (α : ℝ→X)
    (hreg : ∀ t, Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) α t)) (t : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) α t (1:ℝ)≠0 := by
  intro h
  have he : (1:ℝ)=0 := hreg t (h.trans (map_zero _).symm)
  norm_num at he

theorem curve_reverse_regular (α : ℝ→X)
    (hsm : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ α)
    (hreg : ∀ t, Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) α t)) (t : ℝ) :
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
  exact (hreg (f t)).comp hi

variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- Both actual two-tube corner producers are called on the SAME original
arc extensions (reversed only at vertex one). Their entire original immersed
patches and genuine quotient frames are retained. This does not glue them. -/
theorem twoCornerPiecesTarget_holds : twoCornerPiecesTarget O T Q S a b := by
  intro A hLi hRi hLr hRr
  obtain ⟨C₀,ε₀,hε₀,K₀,hK₀,F₀,_⟩ :=
    exists_actual_two_tube_prescribed_corner_normal_frame O T Q S a b A.u₀ A.v₀
      A.meet₀ A.transverse₀ A.arcs.leftExtension A.arcs.rightExtension
      A.arcs.left_smooth A.arcs.right_smooth hLi hRi A.left_zero
      (A.right_zero.trans A.meet₀.symm) A.left_sheet A.right_sheet
      (curve_velocity_ne_zero _ hLr) (curve_velocity_ne_zero _ hRr)
  have hrev : Injective (fun t : ℝ=>1-t) := by intro x y h; linarith
  obtain ⟨C₁,ε₁,hε₁,K₁,hK₁,F₁,_⟩ :=
    exists_actual_two_tube_prescribed_corner_normal_frame O T Q S a b A.u₁ A.v₁
      A.meet₁ A.transverse₁ (fun t=>A.arcs.leftExtension (1-t))
      (fun t=>A.arcs.rightExtension (1-t))
      (A.arcs.left_smooth.comp (contMDiff_const.sub contMDiff_id))
      (A.arcs.right_smooth.comp (contMDiff_const.sub contMDiff_id))
      (hLi.comp hrev) (hRi.comp hrev)
      (by simpa only [sub_zero] using A.left_one)
      (by simpa only [sub_zero] using A.right_one.trans A.meet₁.symm)
      (fun t=>A.left_sheet (1-t)) (fun t=>A.right_sheet (1-t))
      (curve_velocity_ne_zero _ (curve_reverse_regular _ A.arcs.left_smooth hLr))
      (curve_velocity_ne_zero _ (curve_reverse_regular _ A.arcs.right_smooth hRr))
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

/-- The stronger real-line facts are read from the ACTUAL retained C4
networks. They are not new rank/immersion success certificates for a disk. -/
theorem retained_C4_two_corner_pieces
    {I J : Type} {f g : C(CleanSphereArcs.SphereTwo,X)}
    {e : I⊕I→X} {d : J⊕J→X}
    (L : LiftedSheetNetwork (J:=𝓡∂ 4) I f e)
    (R : LiftedSheetNetwork (J:=𝓡∂ 4) J g d)
    (i : I) (j : J) (A : TubeArcData O T Q S a b)
    (hL : A.arcs.leftExtension=L.network.extension i)
    (hR : A.arcs.rightExtension=R.network.extension j) :
    Nonempty (CornerPiece O T Q S a b (normalSlice O T a A.u₀)
      A.arcs.leftExtension A.arcs.rightExtension cornerSourceZero) ∧
    Nonempty (CornerPiece O T Q S a b (normalSlice O T a A.u₁)
      (fun t=>A.arcs.leftExtension (1-t)) (fun t=>A.arcs.rightExtension (1-t)) cornerSourceOne) := by
  apply twoCornerPiecesTarget_holds O T Q S a b A
  · rw [hL]; exact L.network.injective i
  · rw [hR]; exact R.network.injective j
  · rw [hL]; exact L.network.regular i
  · rw [hR]; exact R.network.regular j

end Poincare4D.WholeWhitneyCollar
