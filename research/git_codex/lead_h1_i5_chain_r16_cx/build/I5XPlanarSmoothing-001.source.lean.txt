import I5XRadialSigns
import I5XPairedProgram

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport PlanarJordan

/-- Boundary-image conclusion of the smooth planar Schoenflies theorem.
The actual input embedding is supplied by `planar_innermost_topological_disk`. -/
def smoothPlaneSchoenfliesLeaf : Prop :=
  ∀ (γ : AddCircle (1 : ℝ) → Disk 2)
    (_ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Disk 2) ∞ γ),
      ∃ Φ : Disk 2 ≃ₘ[ℝ] Disk 2, Φ '' sphere 0 1 = range γ

private theorem planar_diffeomorph_derivative_inverse (Φ : Disk 2 ≃ₘ[ℝ] Disk 2) (z : Disk 2) :
    (fderiv ℝ Φ.symm (Φ z)).comp (fderiv ℝ Φ z) = ContinuousLinearMap.id ℝ (Disk 2) := by
  have hΦ := Φ.contMDiff.contDiff.differentiable (by simp) z
  have hΦ' := Φ.symm.contMDiff.contDiff.differentiable (by simp) (Φ z)
  rw [← fderiv_comp z hΦ' hΦ]
  have heq : (Φ.symm : Disk 2 → Disk 2) ∘ Φ = id := funext Φ.symm_apply_apply
  rw [heq, fderiv_id]

private theorem planar_diffeomorph_derivative_bijective (Φ : Disk 2 ≃ₘ[ℝ] Disk 2) (z : Disk 2) :
    Bijective (fderiv ℝ Φ z) := by
  have h := planar_diffeomorph_derivative_inverse Φ z
  have h' : (fderiv ℝ Φ (Φ.symm (Φ z))).comp (fderiv ℝ Φ.symm (Φ z)) =
      ContinuousLinearMap.id ℝ (Disk 2) := planar_diffeomorph_derivative_inverse Φ.symm (Φ z)
  rw [Φ.symm_apply_apply] at h'
  refine ⟨fun x y hxy => ?_, fun y => ⟨fderiv ℝ Φ.symm (Φ z) y, ?_⟩⟩
  · have hl (v : Disk 2) := DFunLike.congr_fun h v
    exact (hl x).symm.trans ((congrArg (fderiv ℝ Φ.symm (Φ z)) hxy).trans (hl y))
  · exact DFunLike.congr_fun h' y

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem innermostSubdiskLeaf_of_smoothPlaneSchoenflies (hSmooth : smoothPlaneSchoenfliesLeaf) :
    I5C.InnermostSubdiskLeaf U := by
  intro X N B D hL
  obtain ⟨γ, F, V, hγ, hF, hV, hVbox, hFV, hVlevel⟩ := planar_innermost_topological_disk D hL
  obtain ⟨Φ, hΦ⟩ := hSmooth γ hγ
  let e : Disk 2 → Disk 2 := Φ
  have heb : e '' sphere 0 1 = F '' sphere 0 1 := hΦ.trans hF.symm
  have hedisk : e '' closedBall 0 1 = F '' closedBall 0 1 := by
    exact image_closedBall_eq_of_image_sphere_eq Φ.toHomeomorph F 0 0 zero_lt_one zero_lt_one heb
  have heV : e '' closedBall 0 1 ⊆ V := hedisk.symm ▸ hFV
  have hpre : closedBall (0 : Disk 2) 1 ⊆ e ⁻¹' V := fun z hz => heV (mem_image_of_mem _ hz)
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_closedBall (0 : Disk 2) 1).exists_thickening_subset_open
    (hV.preimage Φ.continuous) hpre
  rw [thickening_closedBall hδ zero_le_one] at hthick
  let R := δ + 1
  have hR : 1 < R := by dsimp [R]; linarith
  let V' := e '' ball 0 R
  have hV' : IsOpen V' := Φ.toHomeomorph.isOpenMap _ isOpen_ball
  have hV'V : V' ⊆ V := by rintro _ ⟨z,hz,rfl⟩; exact hthick hz
  have hcover : e '' closedBall 0 1 ⊆ V' := image_mono (closedBall_subset_ball hR)
  have hSphere : e '' sphere 0 1 ⊆ I5C.interiorMeet X D := by
    rw [hΦ, ← hVlevel]
    exact inter_subset_right
  let f : Disk 2 → ℝ := N.ρ ∘ D.map
  let g : Disk 2 → ℝ := fun v => f (e v) - N.c
  have hf : ContDiff ℝ ∞ f := (N.smooth.comp D.smooth).contDiff
  have he : ContDiff ℝ ∞ e := Φ.contMDiff.contDiff
  have hg : ContDiff ℝ ∞ g := (hf.comp he).sub contDiff_const
  have hDeriv (z : Disk 2) : fderiv ℝ g z = fderiv ℝ (f ∘ e) z :=
    ((hf.comp he).differentiable (by simp) z |>.hasFDerivAt.sub_const N.c).fderiv
  have hzero (z : Disk 2) (hz : z ∈ ball 0 R) : g z = 0 ↔ z ∈ sphere 0 1 := by
    have hV'ez : e z ∈ V := hV'V (mem_image_of_mem _ hz)
    constructor
    · intro hv
      have hlevel : D.map (e z) ∈ frontier X :=
        (Set.ext_iff.mp (neat_frontier_eq N) _).mpr (sub_eq_zero.mp hv)
      have hi : e z ∈ V ∩ I5C.interiorMeet X D := ⟨hV'ez, hVbox hV'ez, hlevel⟩
      rw [hVlevel, ← hΦ] at hi
      obtain ⟨w, hw, hwz⟩ := hi
      exact Φ.injective hwz ▸ hw
    · intro hv
      have hlevel := (hSphere (mem_image_of_mem _ hv)).2
      exact sub_eq_zero.mpr ((Set.ext_iff.mp (neat_frontier_eq N) _).mp hlevel)
  have hreg (z : Disk 2) (hz : z ∈ sphere 0 1) : fderiv ℝ g z ≠ 0 := by
    have hLz := hSphere (mem_image_of_mem e hz)
    have hFz := D.transverse_level (e z) (ball_subset_closedBall hLz.1) hLz.2
    rw [hDeriv, fderiv_comp z (hf.differentiable (by simp) _) (he.differentiable (by simp) _)]
    intro h
    apply hFz
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := (planar_diffeomorph_derivative_bijective Φ z).2 v
    exact DFunLike.congr_fun h w
  have hneg (z : Disk 2) (hz : g z < 0) : D.map (e z) ∈ Xᶜ := by
    intro hm
    exact (not_le.mpr (sub_neg.mp hz)) ((Set.ext_iff.mp N.eq _).mp hm)
  have hpos (z : Disk 2) (hz : 0 < g z) : D.map (e z) ∈ interior X := by
    rw [neat_interior_eq N]
    exact sub_pos.mp hz
  have hout (w : Disk 2) (hw : w ∈ V' \ e '' closedBall 0 1) :
      ∃ z ∈ ball 0 R \ closedBall 0 1, e z = w := by
    obtain ⟨z, hz, hz'⟩ := hw.1
    exact ⟨z, ⟨hz, fun hm => hw.2 ⟨z,hm,hz'⟩⟩, hz'⟩
  obtain ⟨hin, hcollar, hTrans⟩ | ⟨hin, hcollar, hTrans⟩ := radial_signs_of_regular_circle hR hg hzero hreg
  · refine ⟨.subtract, e, V', Φ.contMDiff, Φ.injective.injOn,
      (fun z _ => (planar_diffeomorph_derivative_bijective Φ z).1),
      heV.trans hVbox, hV', hV'V.trans hVbox, hcover, hSphere, ?_, ?_, ?_⟩
    · rintro _ ⟨_, ⟨z,hz,rfl⟩, rfl⟩
      exact hpos z (hin z hz)
    · intro z hz
      change fderiv ℝ (f ∘ e) z z < 0
      rw [← hDeriv]
      exact hTrans z hz
    · rintro _ ⟨w,hw,rfl⟩
      obtain ⟨z,hz,rfl⟩ := hout w hw
      exact hneg z (hcollar z hz)
  · refine ⟨.attach, e, V', Φ.contMDiff, Φ.injective.injOn,
      (fun z _ => (planar_diffeomorph_derivative_bijective Φ z).1),
      heV.trans hVbox, hV', hV'V.trans hVbox, hcover, hSphere, ?_, ?_, ?_⟩
    · rintro _ ⟨_, ⟨z,hz,rfl⟩, rfl⟩
      exact hneg z (hin z hz)
    · intro z hz
      change 0 < fderiv ℝ (f ∘ e) z z
      rw [← hDeriv]
      exact hTrans z hz
    · rintro _ ⟨w,hw,rfl⟩
      obtain ⟨z,hz,rfl⟩ := hout w hw
      exact hpos z (hcollar z hz)

theorem rankCostAtLeastTwo_of_smoothPlaneSchoenflies (hSmooth : smoothPlaneSchoenfliesLeaf) :
    rankedTradeCostAtLeastTwoTarget U :=
  rankCostAtLeastTwo_of_paired_subdisk (innermostSubdiskLeaf_of_smoothPlaneSchoenflies hSmooth)

theorem i5GeometryW_of_disk_approximation_and_smoothPlaneSchoenflies
    (R : OriginalRealization U) (hDisks : I5C.TransverseDiskApproximationLeaf U)
    (hSmooth : smoothPlaneSchoenfliesLeaf) : i5GeometryW R :=
  i5GeometryW_of_paired_disk_leaves R hDisks (innermostSubdiskLeaf_of_smoothPlaneSchoenflies hSmooth)

end Poincare4D.H1.Handle.I5X
