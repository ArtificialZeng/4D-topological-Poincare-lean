import I5XRegularSublevel
import I5XLocalSmoothExtension
import I5XContourReduction

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Function Topology TopologicalSpace Metric
open scoped ContDiff Manifold

namespace Poincare4D.H1.Handle.I5X

open DifferentialGeometry.Topology.PlanarJordan
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

/-- A smooth parametrization just near the source ball for a compact regular
sublevel disk. Topological disk recognition is an input. The smooth inverse and
the exterior of the disk are not part of the conclusion. -/
def regularSublevelDiskCarrierLeaf : Prop :=
  ∀ (f : Disk 2 → ℝ), ContDiff ℝ ∞ f → IsCompact {x | f x ≤ 1/2} →
    (∀ x, f x = 0 → fderiv ℝ f x ≠ 0) →
    ∀ F : Disk 2 ≃ₜ Disk 2,
      {x | f x ≤ 0} = F '' closedBall 0 1 → {x | f x = 0} = F '' sphere 0 1 →
      ∃ (R : ℝ) (e : Disk 2 → Disk 2), 1 < R ∧ ContDiffOn ℝ ∞ e (ball 0 R) ∧
        InjOn e (closedBall 0 1) ∧
        (∀ z ∈ closedBall 0 1, Injective (fderiv ℝ e z)) ∧
        e '' sphere 0 1 ⊆ {x | f x = 0} ∧ e '' ball 0 1 ⊆ {x | f x < 0}

/-- The recognition input of the sublevel leaf is supplied by the real scalar
contour, via `scalar_contour_as_regular_sublevel`. -/
theorem strictSublevel_eq_ball_image {f : Disk 2 → ℝ} {F : Disk 2 ≃ₜ Disk 2}
    (hK : {x | f x ≤ 0} = F '' closedBall 0 1)
    (hC : {x | f x = 0} = F '' sphere 0 1) :
    {x | f x < 0} = F '' ball 0 1 := by
  ext x
  constructor
  · intro h
    have hx : f x < 0 := h
    have hmem : x ∈ F '' closedBall 0 1 := by
      rw [← hK]
      exact hx.le
    obtain ⟨w, hw, rfl⟩ := hmem
    refine ⟨w, ?_, rfl⟩
    rcases (mem_closedBall_zero_iff.mp hw).lt_or_eq with hlt | heq
    · exact mem_ball_zero_iff.mpr hlt
    · have hz : F w ∈ F '' sphere 0 1 := mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr heq)
      have hzero : F w ∈ {x | f x = 0} := by
        rw [hC]
        exact hz
      exact (hx.ne hzero).elim
  · rintro ⟨w, hw, rfl⟩
    have h : F w ∈ {x | f x ≤ 0} := hK.symm ▸ mem_image_of_mem _ (ball_subset_closedBall hw)
    change f (F w) < 0
    refine lt_of_le_of_ne h ?_
    intro he
    have hm : F w ∈ F '' sphere 0 1 := hC ▸ (he : F w ∈ {x | f x = 0})
    obtain ⟨z, hz, hzw⟩ := hm
    exact (mem_ball_zero_iff.mp hw).ne (F.injective hzw ▸ mem_sphere_zero_iff_norm.mp hz)

theorem innermostContourLeaf_of_regularSublevelDiskCarrier (h : regularSublevelDiskCarrierLeaf) :
    innermostContourLeaf := by
  intro g hg hc hn hr
  obtain ⟨F, f, hf, hcompact, hreg, hK, hC, hbox, hlevel, hdisj⟩ :=
    scalar_contour_as_regular_sublevel g hg hc hn hr
  obtain ⟨R,e,hR,he,hei,hed,heb,heball⟩ := h f hf hcompact hreg F hK hC
  have heIn : e '' ball 0 1 ⊆ F '' ball 0 1 := (strictSublevel_eq_ball_image hK hC) ▸ heball
  have heB : e '' sphere 0 1 ⊆ F '' sphere 0 1 := hC ▸ heb
  have heK : e '' closedBall 0 1 ⊆ F '' closedBall 0 1 := by
    have hsplit : closedBall (0 : Disk 2) 1 = ball 0 1 ∪ sphere 0 1 := by
      ext z
      simp [le_iff_lt_or_eq]
    conv_lhs => rw [hsplit, image_union]
    exact union_subset (heIn.trans (image_mono ball_subset_closedBall))
      (heB.trans (image_mono sphere_subset_closedBall))
  obtain ⟨E,hE,hgerm⟩ := extendSmoothNearClosedDisk hR he
  have hEq : EqOn E e (closedBall 0 1) := fun _ hx => (hgerm _ hx).eq_of_nhds
  have hEB : E '' ball (0 : Disk 2) 1 = e '' ball 0 1 := image_congr (hEq.mono ball_subset_closedBall)
  have hES : E '' sphere (0 : Disk 2) 1 = e '' sphere 0 1 := image_congr (hEq.mono sphere_subset_closedBall)
  have hEK : E '' closedBall (0 : Disk 2) 1 = e '' closedBall 0 1 := image_congr hEq
  refine ⟨E,hE,?_,?_,hEK.symm ▸ heK.trans hbox,hES.symm ▸ heB.trans hlevel,?_⟩
  · intro x hx y hy h
    exact hei hx hy ((hEq hx).symm.trans (h.trans (hEq hy)))
  · intro z hz
    rw [(hgerm z hz).fderiv_eq]
    exact hed z hz
  · rw [hEB]
    exact hdisj.mono_left heIn

/-- The older full-plane provider would suffice. The sublevel leaf isolates
its only remaining use in the new proof. -/
theorem regularSublevelDiskCarrierLeaf_of_smoothPlaneSchoenflies (h : smoothPlaneSchoenfliesLeaf) :
    regularSublevelDiskCarrierLeaf := by
  intro f hf _ hr F hK hC
  have hcompact : IsCompact {z : Disk 2 | z ∈ (univ : Set (Disk 2)) ∧ f z = 0} := by
    simp only [mem_univ, true_and]
    rw [hC]
    exact (isCompact_sphere (0 : Disk 2) 1).image F.continuous
  have hconn : IsConnected {z : Disk 2 | z ∈ (univ : Set (Disk 2)) ∧ f z = 0} := by
    simp only [mem_univ, true_and]
    rw [hC]
    have hsp : IsPathConnected (sphere (0 : Disk 2) 1) :=
      isPathConnected_iff_pathConnectedSpace.mpr (inferInstanceAs (PathConnectedSpace CircleSource))
    exact hsp.isConnected.image _ F.continuous.continuousOn
  obtain ⟨γ,hγ,hΓ⟩ := exists_circle_embedding_of_isCompact_isConnected_regular_level
    (by simp [Disk]) isOpen_univ hf.contDiffOn hcompact hconn (fun z _ hz => hr z hz)
  simp only [mem_univ, true_and] at hΓ
  obtain ⟨Φ,hΦ⟩ := h γ hγ
  have hb : Φ '' sphere (0 : Disk 2) 1 = F '' sphere 0 1 := hΦ.trans (hΓ.trans hC)
  have hbo : Φ '' ball (0 : Disk 2) 1 = F '' ball 0 1 := by
    have hΦ' := image_ball_eq_inside_image_sphere Φ.toHomeomorph 0 zero_lt_one
    have hF' := image_ball_eq_inside_image_sphere F 0 zero_lt_one
    change Φ '' ball (0 : Disk 2) 1 = Schoenflies.inside (Φ '' sphere 0 1) at hΦ'
    rw [hΦ', hb, hF']
  have he : ContDiff ℝ ∞ (Φ : Disk 2 → Disk 2) := Φ.contMDiff.contDiff
  refine ⟨2,Φ,by norm_num,he.contDiffOn,Φ.injective.injOn,?_ ,by rw [hΦ,hΓ],?_⟩
  · intro z _
    have he' := Φ.symm.contMDiff.contDiff.differentiable (by simp)
    have hd := fderiv_comp z (g := (Φ.symm : Disk 2 → Disk 2)) (f := (Φ : Disk 2 → Disk 2))
      (he' (Φ z)) (he.differentiable (by simp) z)
    have hcomp : (Φ.symm : Disk 2 → Disk 2) ∘ Φ = id := funext Φ.symm_apply_apply
    rw [hcomp, fderiv_id] at hd
    intro x y hxy
    have hh := congrArg (fderiv ℝ Φ.symm (Φ z)) hxy
    have hx := DFunLike.congr_fun hd x
    have hy := DFunLike.congr_fun hd y
    exact hx.trans (hh.trans hy.symm)
  · rw [hbo, ← strictSublevel_eq_ball_image hK hC]

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

theorem i5GeometryW_of_disk_approximation_and_regularSublevelDiskCarrier
    (R : OriginalRealization U) (hDisks : I5C.TransverseDiskApproximationLeaf U)
    (hCarrier : regularSublevelDiskCarrierLeaf) : i5GeometryW R :=
  i5GeometryW_of_disk_approximation_and_innermostContour R hDisks
    (innermostContourLeaf_of_regularSublevelDiskCarrier hCarrier)

end Poincare4D.H1.Handle.I5X
