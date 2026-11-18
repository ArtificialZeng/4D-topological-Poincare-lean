import ActualSpineSeamStraighten
import ActualSpineCofibrationReduction

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Metric Topology ContinuousMap unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open GlobalSelfPlumbing (Ambient)
open DifferentialGeometry.Topology.Homotopy (StrongDeformationRetract)

private def seamProjection (q : Ambient) : Ambient := ((q.1.im:ℂ)*Complex.I,0)

private theorem seamProjection_norm_le (q : Ambient) : ‖seamProjection q‖ ≤ ‖q‖ := by
  rw [Prod.norm_def,Prod.norm_def]
  change max ‖((q.1.im:ℂ)*Complex.I)‖ ‖(0:ℂ)‖ ≤ max ‖q.1‖ ‖q.2‖
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,norm_zero,max_eq_left (abs_nonneg _)]
  exact (Complex.abs_im_le_norm _).trans (le_max_left _ _)

private theorem seamProjection_memAxis (q : Ambient) : seamProjection q ∈ seamAxis := by
  simp [seamProjection,seamAxis]

private theorem seamProjection_fixed {q : Ambient} (hq : q ∈ seamAxis) : seamProjection q = q := by
  apply Prod.ext
  · apply Complex.ext
    · simp [seamProjection,hq.1]
    · simp [seamProjection]
  · exact hq.2.symm

private theorem seamProjection_continuous : Continuous seamProjection := by
  unfold seamProjection
  fun_prop

private def transportSDR {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (A : Set X) (B : Set Y) (he : ∀ x, e x ∈ B ↔ x ∈ A)
    (D : StrongDeformationRetract A) : StrongDeformationRetract B := by
  let r : C(Y,B) := ⟨fun y => ⟨e (D.retraction (e.symm y)).val,(he _).mpr
    (D.retraction (e.symm y)).property⟩, (e.continuous.comp
      (continuous_subtype_val.comp (D.retraction.continuous.comp e.symm.continuous))).subtype_mk _⟩
  let F : C(I × Y,Y) := ⟨fun p => e (D.homotopy (p.1,e.symm p.2)),e.continuous.comp
    (D.homotopy.continuous.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))⟩
  refine { retraction := r, homotopy := { toHomotopy := ⟨F,?_,?_⟩, prop' := ?_ }}
  · intro y
    change e (D.homotopy (0,e.symm y)) = y
    rw [D.homotopy.apply_zero]
    exact e.apply_symm_apply y
  · intro y
    change e (D.homotopy (1,e.symm y)) = _
    rw [D.homotopy.apply_one]
    rfl
  · intro t y hy
    change e (D.homotopy (t,e.symm y)) = y
    have hx : e.symm y ∈ A := (he _).mp (by simpa using hy)
    exact (congrArg e (D.homotopy.prop' t _ hx)).trans (e.apply_symm_apply y)

private def seamBallSDR (r : ℝ) :
    StrongDeformationRetract {q : Metric.ball (0:Ambient) r | q.val ∈ seamAxis} := by
  let B := Metric.ball (0:Ambient) r
  have hpB (q : B) : seamProjection q.val ∈ B := by
    change seamProjection q.val ∈ Metric.ball (0:Ambient) r
    rw [mem_ball_zero_iff]
    exact (seamProjection_norm_le _).trans_lt (mem_ball_zero_iff.mp q.property)
  let p : C(B,B) := ⟨fun q => ⟨seamProjection q.val,hpB q⟩,
    (seamProjection_continuous.comp continuous_subtype_val).subtype_mk hpB⟩
  let ret : C(B,{q : B | q.val ∈ seamAxis}) :=
    ⟨fun q => ⟨p q,seamProjection_memAxis q.val⟩,p.continuous.subtype_mk _⟩
  let F : C(I × B,B) := ⟨fun q =>
    ⟨AffineMap.lineMap q.2.val (p q.2).val (q.1:ℝ),
      (convex_ball (0:Ambient) r).lineMap_mem q.2.property (p q.2).property q.1.property⟩,
    by
      apply Continuous.subtype_mk
      simp only [AffineMap.lineMap_apply_module]
      have hp := continuous_subtype_val.comp (p.continuous.comp (continuous_snd : Continuous (fun q : I × B => q.2)))
      have hq := continuous_subtype_val.comp (continuous_snd : Continuous (fun q : I × B => q.2))
      have htime := continuous_subtype_val.comp (continuous_fst : Continuous (fun q : I × B => q.1))
      exact (continuous_const.sub htime).smul hq |>.add (htime.smul hp)⟩
  refine { retraction := ret, homotopy := { toHomotopy := ⟨F,?_,?_⟩, prop' := ?_ }}
  · intro q
    exact Subtype.ext (AffineMap.lineMap_apply_zero _ _)
  · intro q
    exact Subtype.ext (AffineMap.lineMap_apply_one _ _)
  · intro t q hq
    apply Subtype.ext
    change AffineMap.lineMap q.val (seamProjection q.val) (t:ℝ) = q.val
    rw [seamProjection_fixed hq]
    simp

/-- The genuine open seam neighborhood retracts strongly to exactly its
intersection with the original graph, entirely off the physical boundary. -/
theorem firstSeam_actual_neighborhood_SDR (T : LevelTree) (v : Vertex T 6)
    (w : BranchVertex T v 1) :
    ∃ U : Set (Branch T v 1), IsOpen U ∧
      firstSuccessorComplexMap T v (firstSeamGraphPoint T v w) ∈ U ∧
      (∀ x : U, x.val.val ∉ PlacementContractR3.physicalBoundary T 7) ∧
      Nonempty (StrongDeformationRetract {x : U | x.val ∈ range (firstSuccessorComplexMap T v)}) := by
  obtain ⟨r,hr,_,F,hF,_,hzero,hline,hboundary⟩ := firstSeam_exact_line_neighborhood T v w
  let U := range F
  let e : Metric.ball (0:Ambient) r ≃ₜ U := hF.isEmbedding.toHomeomorph
  let z : Metric.ball (0:Ambient) r := ⟨0,mem_ball_self hr⟩
  have h : firstSuccessorComplexMap T v (firstSeamGraphPoint T v w) ∈ U :=
    ⟨z,hzero z rfl⟩
  refine ⟨U,hF.isOpen_range,h,?_,⟨transportSDR e _ _ hline (seamBallSDR r)⟩⟩
  rintro ⟨y,⟨q,rfl⟩⟩
  exact hboundary q

end Poincare4D.ActualMitosis
