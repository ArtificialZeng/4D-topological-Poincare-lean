import I5XSublevelCarrier

noncomputable section
set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped ContDiff

namespace Poincare4D.H1.Handle.I5X

open DifferentialGeometry.Topology.PlanarJordan

/-- The open image of a regular closed carrier lies in the bounded side of the
Jordan circle that contains its boundary image. -/
theorem carrier_open_image_subset_inside {C : Set (Disk 2)}
    (hC : Schoenflies.IsJordanCurve C)
    {e : Disk 2 → Disk 2} (he : ContDiff ℝ ∞ e)
    (hed : ∀ z ∈ closedBall 0 1, Injective (fderiv ℝ e z))
    (hbd : e '' sphere 0 1 ⊆ C) (hin : Disjoint (e '' ball 0 1) C) :
    e '' ball 0 1 ⊆ Schoenflies.inside C := by
  let V := e '' ball (0 : Disk 2) 1
  have hVopen : IsOpen V := by
    obtain ⟨R, hR, h⟩ := planar_open_enlargement he hed isOpen_univ (subset_univ _)
    exact (h 1 hR.le).1
  have hclosed : IsCompact (e '' closedBall (0 : Disk 2) 1) :=
    (isCompact_closedBall 0 1).image he.continuous
  have hcl : closure V ⊆ e '' closedBall 0 1 :=
    closure_minimal (image_mono ball_subset_closedBall) hclosed.isClosed
  let O := Schoenflies.outside C
  have hsep := Schoenflies.jordan_curve_theorem hC
  have hOV : Disjoint O V := by
    apply disjoint_left.mpr
    intro x hx hxV
    have hclV : closure V ∩ O ⊆ V := by
      rintro y ⟨hy, hyO⟩
      obtain ⟨w, hw, rfl⟩ := hcl hy
      rcases (mem_closedBall_zero_iff.mp hw).lt_or_eq with hlt | heq
      · exact mem_image_of_mem _ (mem_ball_zero_iff.mpr hlt)
      · exact (hyO.1 (hbd (mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr heq)))).elim
    have hcontained : O ⊆ V := hsep.isConnected_outside.isPreconnected
      |>.subset_of_closure_inter_subset hVopen ⟨x,hx,hxV⟩ hclV
    exact hsep.not_isBounded_outside (hclosed.isBounded.subset (hcontained.trans
      (image_mono ball_subset_closedBall)))
  intro x hx
  have hxC : x ∈ Cᶜ := fun hc => disjoint_left.mp hin hx hc
  rw [← Schoenflies.inside_union_outside] at hxC
  exact hxC.resolve_right fun hxo => disjoint_left.mp hOV hxo hx

/-- A compact planar set fits strictly into the unit disk after a linear
dilation about the origin. -/
private theorem exists_planar_dilation {K : Set (Disk 2)} (hK : IsCompact K) :
    ∃ S : Disk 2 ≃L[ℝ] Disk 2, S '' K ⊆ ball 0 1 := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_ball (0 : Disk 2)).mp hK.isBounded
  let R := max r 1 + 1
  have hR : 0 < R := by
    have := le_max_right r (1 : ℝ)
    dsimp [R]
    linarith
  let S : Disk 2 ≃L[ℝ] Disk 2 :=
    (LinearEquiv.smulOfNeZero ℝ (Disk 2) R⁻¹ (inv_pos.mpr hR).ne').toContinuousLinearEquiv
  refine ⟨S, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have hzr := mem_ball_zero_iff.mp (hr hz)
  rw [mem_ball_zero_iff]
  change ‖R⁻¹ • z‖ < 1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← div_eq_inv_mul]
  apply (div_lt_iff₀ hR).mpr
  have hrR : r ≤ max r 1 := le_max_left _ _
  dsimp [R]
  linarith

/-- A normalized regular sublevel disk gives an instance of the contour leaf
after dilation. Compactness of the supplied carrier selects the bounded side. -/
theorem regularSublevelDiskCarrierLeaf_of_innermostContour (h : innermostContourLeaf) :
    regularSublevelDiskCarrierLeaf := by
  intro f hf _ hr F hK hC
  obtain ⟨S,hS⟩ := exists_planar_dilation ((isCompact_closedBall (0 : Disk 2) 1).image F.continuous)
  let G := F.trans S.toHomeomorph
  let g : Disk 2 → ℝ := f ∘ S.symm
  have hg : ContDiff ℝ ∞ g := hf.comp S.symm.toContinuousLinearMap.contDiff
  have hgs : g ∘ S = f := by
    funext z
    change f (S.symm (S z)) = f z
    rw [S.symm_apply_apply]
  have hlevels : contourLevel g = G '' sphere (0 : Disk 2) 1 := by
    ext z
    constructor
    · rintro ⟨_,hz⟩
      have hz₁ : S.symm z ∈ {x | f x = 0} := hz
      rw [hC] at hz₁
      obtain ⟨w,hw,heq⟩ := hz₁
      exact ⟨w,hw,by change S (F w) = z; rw [heq,S.apply_symm_apply]⟩
    · rintro ⟨w,hw,rfl⟩
      refine ⟨hS ⟨F w,mem_image_of_mem F (sphere_subset_closedBall hw),rfl⟩,?_⟩
      change f (S.symm (S (F w))) = 0
      rw [S.symm_apply_apply]
      have hm : F w ∈ {x | f x = 0} := by rw [hC]; exact mem_image_of_mem F hw
      exact hm
  have hgC : IsCompact (contourLevel g) := by
    rw [hlevels]
    exact (isCompact_sphere (0 : Disk 2) 1).image G.continuous
  have hgN : (contourLevel g).Nonempty := by
    rw [hlevels]
    exact ((isJordanCurve_image_sphere G 0 zero_lt_one).nonempty)
  have hgR : ∀ z ∈ contourLevel g, fderiv ℝ g z ≠ 0 := by
    intro z hz hzero
    have hz₁ : f (S.symm z) = 0 := hz.2
    apply hr _ hz₁
    have hd := fderiv_comp (S.symm z) (g := g) (f := S)
      (hg.differentiable (by simp) (S (S.symm z))) S.differentiableAt
    rw [hgs,S.apply_symm_apply,hzero,ContinuousLinearMap.zero_comp] at hd
    exact hd
  obtain ⟨e,he,hei,hed,_,hbd,hin⟩ := h g hg hgC hgN hgR
  rw [hlevels] at hbd hin
  have hinn := carrier_open_image_subset_inside (isJordanCurve_image_sphere G 0 zero_lt_one)
    he hed hbd hin
  rw [← image_ball_eq_inside_image_sphere G 0 zero_lt_one] at hinn
  let E : Disk 2 → Disk 2 := S.symm ∘ e
  refine ⟨2,E,by norm_num,(S.symm.toContinuousLinearMap.contDiff.comp he).contDiffOn,
    fun x hx y hy hxy => hei hx hy (S.symm.injective hxy),?_,?_,?_⟩
  · intro z hz
    have hD := fderiv_comp z (g := S.symm) (f := e) S.symm.differentiableAt
      (he.differentiable (by simp) z)
    change Injective (fderiv ℝ (S.symm ∘ e) z)
    rw [hD]
    change Injective ((fderiv ℝ S.symm.toContinuousLinearMap (e z)).comp (fderiv ℝ e z))
    rw [S.symm.toContinuousLinearMap.fderiv]
    exact S.symm.injective.comp (hed z hz)
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨w,hw,hwx⟩ := hbd (mem_image_of_mem e hx)
    change S (F w) = e x at hwx
    change S.symm (e x) ∈ {y | f y = 0}
    rw [hC,← hwx,S.symm_apply_apply]
    exact mem_image_of_mem F hw
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨w,hw,hwx⟩ := hinn (mem_image_of_mem e hx)
    change S (F w) = e x at hwx
    change S.symm (e x) ∈ {y | f y < 0}
    rw [strictSublevel_eq_ball_image hK hC,← hwx,S.symm_apply_apply]
    exact mem_image_of_mem F hw

theorem innermostContourLeaf_iff_regularSublevelDiskCarrier :
    innermostContourLeaf ↔ regularSublevelDiskCarrierLeaf :=
  ⟨regularSublevelDiskCarrierLeaf_of_innermostContour,
    innermostContourLeaf_of_regularSublevelDiskCarrier⟩

end Poincare4D.H1.Handle.I5X
