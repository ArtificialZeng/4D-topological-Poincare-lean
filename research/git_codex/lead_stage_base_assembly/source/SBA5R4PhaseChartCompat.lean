import SBA5R4CommonLocality
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace Poincare4D.SBA5.R4
open ParentCollarLead SmoothStageLead
open GlobalSelfPlumbing (Ambient)
open InteriorHalfSpace (E4)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

def phaseShift (z : ℤ) (y : E4) : E4 := !₂[y 0,y 1+(z : ℝ),y 2,y 3]

theorem contDiff_phaseShift (z : ℤ) : ContDiff ℝ ∞ (phaseShift z) := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun y : E4 => y 0)
    fun_prop
  · change ContDiff ℝ ∞ (fun y : E4 => y 1+(z : ℝ))
    fun_prop
  · change ContDiff ℝ ∞ (fun y : E4 => y 2)
    fun_prop
  · change ContDiff ℝ ∞ (fun y : E4 => y 3)
    fun_prop

theorem phaseShift_neg (z : ℤ) (y : E4) : phaseShift (-z) (phaseShift z y) = y := by
  ext i
  fin_cases i <;> simp [phaseShift]

theorem phase_lift_unique {τ φ a b a' b' : ℝ} {z w : ℤ}
    (ha : |a-τ|<1/4) (hb : |b-φ|<1/4) (ha' : |a'-τ|<1/4) (hb' : |b'-φ|<1/4)
    (hz : b = a+z) (hw : b' = a'+w) : z = w := by
  have ha0 := abs_lt.mp ha
  have hb0 := abs_lt.mp hb
  have ha1 := abs_lt.mp ha'
  have hb1 := abs_lt.mp hb'
  have hzw : (z : ℝ) < (w : ℝ)+1 := by linarith
  have hwz : (w : ℝ) < (z : ℝ)+1 := by linarith
  have izw : z < w+1 := by exact_mod_cast hzw
  have iwz : w < z+1 := by exact_mod_cast hwz
  omega

theorem raw_parent_phase_shift (P : ParentCollarR2 sign k N) (τ φ : ℝ)
    (x : SBase.Block sign) (hx : x ∈ (rawParentChart P τ).source)
    (hy : x ∈ (rawParentChart P φ).source) :
    ∃ z : ℤ, ∀ y ∈ (rawParentChart P τ).source, y ∈ (rawParentChart P φ).source →
      ((rawParentChart P φ) y).val = phaseShift z (((rawParentChart P τ) y).val) := by
  rw [rawParentChart_source] at hx hy
  obtain ⟨q,hq,hqx⟩ := hx
  obtain ⟨r,hr,hrx⟩ := hy
  obtain ⟨_,_,z,hz⟩ := P.inj q ⟨hq.1.1,RevPC.parentPiece_im hq.1⟩
    r ⟨hr.1.1,RevPC.parentPiece_im hr.1⟩ (hqx.trans hrx.symm)
  refine ⟨z,?_⟩
  intro y hys hyt
  rw [rawParentChart_source] at hys hyt
  obtain ⟨q',hq',hqy⟩ := hys
  obtain ⟨r',hr',hry⟩ := hyt
  obtain ⟨hζ,hi,w,hw⟩ := P.inj q' ⟨hq'.1.1,RevPC.parentPiece_im hq'.1⟩
    r' ⟨hr'.1.1,RevPC.parentPiece_im hr'.1⟩ (hqy.trans hry.symm)
  have he : z = w := phase_lift_unique hq.2 hr.2 hq'.2 hr'.2 hz hw
  subst w
  have he1 : ((rawParentChart P τ) y).val = parentCoords q' := by
    rw [← hqy,rawParentChart_apply P τ q' hq']
    rfl
  have he2 : ((rawParentChart P φ) y).val = parentCoords r' := by
    rw [← hry,rawParentChart_apply P φ r' hr']
    rfl
  rw [he1,he2]
  ext i
  fin_cases i <;> simp [parentCoords,phaseShift,hζ,hi,hw]

theorem rawParentChart_phase_compat (P : ParentCollarR2 sign k N) (τ φ : ℝ) :
    Compat (rawParentChart P τ) (rawParentChart P φ) := by
  let e := rawParentChart P τ
  let f := rawParentChart P φ
  by_cases h : ∃ x, x ∈ e.source ∧ x ∈ f.source
  · obtain ⟨x,hx,hy⟩ := h
    obtain ⟨z,hz⟩ := raw_parent_phase_shift P τ φ x hx hy
    have hfwd : ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ (e.symm ≫ₕ f) ∘ (𝓡∂ 4).symm)
        ((𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ f).source ∩ range (𝓡∂ 4)) := by
      apply (contDiff_phaseShift z).contDiffOn.congr
      intro y hy
      have hu := hy.1
      rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hu
      have hv : ((𝓡∂ 4).symm y).val = y := (𝓡∂ 4).right_inv hy.2
      change (f (e.symm ((𝓡∂ 4).symm y))).val = phaseShift z y
      rw [hz _ (e.map_target hu.1) hu.2,e.right_inv hu.1,hv]
    have hbwd : ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ (f.symm ≫ₕ e) ∘ (𝓡∂ 4).symm)
        ((𝓡∂ 4).symm ⁻¹' (f.symm ≫ₕ e).source ∩ range (𝓡∂ 4)) := by
      apply (contDiff_phaseShift (-z)).contDiffOn.congr
      intro y hy
      have hu := hy.1
      rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hu
      have hv : ((𝓡∂ 4).symm y).val = y := (𝓡∂ 4).right_inv hy.2
      have heq := hz _ hu.2 (f.map_target hu.1)
      change (f (f.symm ((𝓡∂ 4).symm y))).val = phaseShift z ((e (f.symm ((𝓡∂ 4).symm y))).val) at heq
      rw [f.right_inv hu.1,hv] at heq
      change (e (f.symm ((𝓡∂ 4).symm y))).val = phaseShift (-z) y
      calc
        _ = phaseShift (-z) (phaseShift z ((e (f.symm ((𝓡∂ 4).symm y))).val)) := (phaseShift_neg z _).symm
        _ = phaseShift (-z) y := congrArg (phaseShift (-z)) heq.symm
    apply mem_groupoid_of_pregroupoid.mpr
    refine ⟨hfwd,?_⟩
    change ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ (e.symm ≫ₕ f).symm ∘ (𝓡∂ 4).symm)
      ((𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ f).target ∩ range (𝓡∂ 4))
    rw [← OpenPartialHomeomorph.symm_source,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm]
    exact hbwd
  · apply compat_of_disjoint
    exact disjoint_left.mpr (by intro x hx hy; exact h ⟨x,hx,hy⟩)
theorem common_boundary_change_phase (P : ParentCollarR2 sign k N) (τ φ : ℝ)
    (e : SBase.Chart sign) (x : SBase.Block sign) (hx : x ∈ (rawParentChart P φ).source)
    (h : HasCommonBoundaryChart P φ e x) : HasCommonBoundaryChart P τ e x := by
  obtain ⟨c,hc,hpc,hce⟩ := h
  let U := (rawParentChart P φ).source
  have hU : IsOpen U := (rawParentChart P φ).open_source
  refine ⟨c.restr U,?_,?_,compat_restr_left hce U hU⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ hU]
    exact ⟨hc,hx⟩
  · apply Compat.symm
    apply compat_trans_of_source_subset (compat_restr_left hpc.symm U hU) (rawParentChart_phase_compat P φ τ)
    intro y hy
    rw [OpenPartialHomeomorph.restr_source' _ _ hU] at hy
    exact hy.2

theorem common_boundary_from_centered_phase (P : ParentCollarR2 sign k N) (τ : ℝ)
    (e : SBase.Chart sign) (q : Ambient)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε)
    (h : HasCommonBoundaryChart P q.1.re e (P.G q)) : HasCommonBoundaryChart P τ e (P.G q) := by
  apply common_boundary_change_phase P τ q.1.re e (P.G q) _ h
  rw [rawParentChart_source]
  exact ⟨q,⟨hq,by simp [phaseWindow]⟩,rfl⟩
end Poincare4D.SBA5.R4
