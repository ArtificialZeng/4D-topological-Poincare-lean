import OpenEdgeWhitneyTarget

noncomputable section
set_option autoImplicit false
open Set Function
namespace Poincare4D.ActualOpenEdgeWhitney
open ActualSmoothMorseNormalProducts WholeWhitneyCollar

/-- The computed actual normal derivative detects precisely the radial
disk coordinate, hence its kernel inside the disk is the boundary line. -/
theorem actual_edge_tangent_intersection
    (D : Plane →L[ℝ] VFour) (N : VFour →L[ℝ] E2) {ν : E2}
    (hν : ν ≠ 0) (hσ : N (D (1,0)) = ν) (hτ : N (D (0,1)) = 0) :
    D.range ⊓ N.ker = ℝ ∙ (D (0,1)) := by
  have hread (z : Plane) : N (D z) = z.1 • ν := by
    have hz : z = z.1 • (1,0) + z.2 • (0,1) := by ext <;> simp
    conv_lhs => rw [hz]
    simp only [map_add,map_smul,hσ,hτ,smul_zero,add_zero]
  ext v
  constructor
  · rintro ⟨⟨z,rfl⟩,hz⟩
    have hzero : z.1 = 0 := by
      have he : z.1 • ν = 0 := (hread z).symm.trans hz
      exact (smul_eq_zero.mp he).resolve_right hν
    apply Submodule.mem_span_singleton.mpr
    refine ⟨z.2,?_⟩
    have he : z = z.2 • (0,1) := by ext <;> simp [hzero]
    exact (D.map_smul z.2 (0,1)).symm.trans (congrArg D he.symm)
  · intro hv
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    refine ⟨⟨c • (0,1),D.map_smul c (0,1)⟩,?_⟩
    change N (c • D (0,1)) = 0
    simp [hτ]

/-- The sheet image is genuinely ONE dimensional in the native disk
quotient. This uses actual sheet rank and the proved intersection, rather
than declaring the projected original normal 2-plane to be a line. -/
theorem quotient_sheet_image_finrank
    (D : Plane →L[ℝ] VFour) (L : Submodule ℝ VFour)
    (hL : Module.finrank ℝ L = 2) (hτ : D (0,1) ≠ 0)
    (hinter : D.range ⊓ L = ℝ ∙ (D (0,1))) :
    Module.finrank ℝ (quotientSheetImage D L) = 1 := by
  let q := D.range.mkQ.domRestrict L
  have hmap : q.ker.map L.subtype = D.range ⊓ L := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨?_,w.property⟩
      exact (Submodule.Quotient.mk_eq_zero D.range).mp hw
    · rintro ⟨hv,hvL⟩
      refine ⟨⟨v,hvL⟩,?_,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero D.range).mpr hv
  have hk : Module.finrank ℝ q.ker = 1 := by
    rw [←Submodule.finrank_map_subtype_eq L q.ker,hmap,hinter]
    exact finrank_span_singleton hτ
  have hr := q.finrank_range_add_finrank_ker
  rw [hk,hL] at hr
  have hqr : q.range = quotientSheetImage D L := by
    ext v
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨w,w.property,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨⟨w,hw⟩,rfl⟩
  rw [hqr] at hr
  omega

end Poincare4D.ActualOpenEdgeWhitney
