import H6CModelReference
noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Handle
namespace Poincare4D.Section10H6
namespace RefGeometry

theorem disk2_norm_le (c : Disk 2) : ‖c.val‖ ≤ 1 := by
  have h := c.property
  change dist c.val 0 ≤ 1 at h
  rwa [dist_zero_right] at h

def cap : C(Disk 2,cyl) where
  toFun c := ⟨(0,c.val),le_rfl,zero_le_one,disk2_norm_le c⟩
  continuous_toFun := (continuous_const.prodMk continuous_subtype_val).subtype_mk _

def coScale (c : Disk 2) : ℝ := max (1/2) ‖c.val‖
theorem coScale_pos (c : Disk 2) : 0 < coScale c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
theorem coScale_le (c : Disk 2) : coScale c ≤ 1 := max_le (by norm_num) (disk2_norm_le c)
theorem coScale_half (c : Disk 2) : (1/2:ℝ) ≤ coScale c := le_max_left _ _
theorem coScale_continuous : Continuous coScale := continuous_const.max continuous_subtype_val.norm

def coCap : C(Disk 2,cyl) where
  toFun c := ⟨(2-2*coScale c,(coScale c)⁻¹ • c.val),by
    refine ⟨by linarith [coScale_le c],by linarith [coScale_half c],?_⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 (coScale_pos c))]
    exact (inv_mul_le_iff₀ (coScale_pos c)).2 (by simpa only [mul_one,coScale] using le_max_right (1/2:ℝ) ‖c.val‖)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_const.sub (continuous_const.mul coScale_continuous)).prodMk
      ((coScale_continuous.inv₀ (fun c => (coScale_pos c).ne')).smul continuous_subtype_val)

theorem coCap_left (c : Disk 2) : (1-(coCap c).val.1/2) • (coCap c).val.2 = c.val := by
  change (1-(2-2*coScale c)/2) • ((coScale c)⁻¹ • c.val) = c.val
  rw [show 1-(2-2*coScale c)/2 = coScale c by ring,smul_smul,
    mul_inv_cancel₀ (coScale_pos c).ne',one_smul]

theorem coCap_injective : Injective coCap := by
  intro c d h
  apply Subtype.ext
  rw [← coCap_left c,← coCap_left d,h]

theorem coCap_surface (c : Disk 2) : (coCap c).val.1 = 1 ∨ ‖(coCap c).val.2‖ = 1 := by
  by_cases hc : ‖c.val‖ ≤ 1/2
  · left
    change 2-2*max (1/2:ℝ) ‖c.val‖ = 1
    rw [max_eq_left hc]; norm_num
  · right
    have hp : 0 < ‖c.val‖ := lt_trans (by norm_num) (lt_of_not_ge hc)
    change ‖(max (1/2:ℝ) ‖c.val‖)⁻¹ • c.val‖ = 1
    rw [max_eq_right (le_of_not_ge hc),norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hp),inv_mul_cancel₀ hp.ne']

theorem coCap_seam (c : Disk 2) (hc : ‖c.val‖ = 1) : cap c = coCap c := by
  apply Subtype.ext
  change (0,c.val) = (2-2*max (1/2:ℝ) ‖c.val‖,(max (1/2:ℝ) ‖c.val‖)⁻¹ • c.val)
  rw [hc]; norm_num

theorem cap_coCap_glue (c d : Disk 2) (h : cap c = coCap d) : ‖c.val‖ = 1 ∧ d = c := by
  have ht : 2-2*coScale d = 0 := (congrArg (fun x : cyl => x.val.1) h).symm
  have hm : coScale d = 1 := by linarith
  have hd : ‖d.val‖ = 1 := by
    unfold coScale at hm
    rcases max_cases (1/2:ℝ) ‖d.val‖ with ⟨hmax,_⟩ | ⟨hmax,_⟩
    · rw [hmax] at hm; norm_num at hm
    · exact hmax.symm.trans hm
  have heq : d = c := by
    apply Subtype.ext
    have hl := coCap_left d
    rw [← h] at hl
    simpa only [cap,ContinuousMap.coe_mk,sub_zero,zero_div,one_smul] using hl.symm
  exact ⟨heq ▸ hd,heq⟩

theorem coCap_cover (y : cyl) (hy : y.val.1 = 1 ∨ ‖y.val.2‖ = 1) : y ∈ range coCap := by
  let a : ℝ := 1-y.val.1/2
  have ha : 0 < a := by dsimp [a]; linarith [y.property.2.1]
  have ha1 : a ≤ 1 := by dsimp [a]; linarith [y.property.1]
  let c : Disk 2 := ⟨a • y.val.2,by
    change dist _ 0 ≤ 1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left y.property.2.2 ha.le).trans (by simpa using ha1)⟩
  have hn : ‖c.val‖ = a * ‖y.val.2‖ := by
    change ‖a • y.val.2‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
  have hm : coScale c = a := by
    unfold coScale
    rcases hy with ht | hv
    · have he : a = 1/2 := by dsimp [a]; rw [ht]; norm_num
      rw [he,hn,he,max_eq_left (by nlinarith [y.property.2.2])]
    · rw [hn,hv,mul_one,max_eq_right (by dsimp [a]; linarith [y.property.2.1])]
  refine ⟨c,Subtype.ext (Prod.ext ?_ ?_)⟩
  · change 2-2*coScale c = y.val.1
    rw [hm]; dsimp [a]; ring
  · change (coScale c)⁻¹ • (a • y.val.2) = y.val.2
    rw [hm,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]

def slope : C(Disk 2,cone3) where
  toFun c := ⟨(c.val,1-‖c.val‖),by linarith [disk2_norm_le c],by linarith⟩
  continuous_toFun := (continuous_subtype_val.prodMk
    (continuous_const.sub continuous_subtype_val.norm)).subtype_mk _
def bottom : C(Disk 2,cone3) where
  toFun c := ⟨(c.val,0),le_rfl,by simpa only [add_zero] using disk2_norm_le c⟩
  continuous_toFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _

def spherePatch {B : Type} [TopologicalSpace B] (e : B ≃ₜ ClosedCell 3)
    (f : C(Disk 2,B)) (hf : ∀ c, ‖(e (f c)).val‖ = 1) : C(Disk 2,S2) where
  toFun c := ⟨(e (f c)).val,by change dist _ 0 = 1; rw [dist_zero_right]; exact hf c⟩
  continuous_toFun := (continuous_subtype_val.comp (e.continuous.comp f.continuous)).subtype_mk _

def tameFromCell {B : Type} [TopologicalSpace B] (e : B ≃ₜ ClosedCell 3)
    (f g : C(Disk 2,B)) (hf : Injective f) (hg : Injective g)
    (hfn : ∀ c, ‖(e (f c)).val‖ = 1) (hgn : ∀ c, ‖(e (g c)).val‖ = 1)
    (hcover : ∀ y : B, ‖(e y).val‖ = 1 → y ∈ range f ∪ range g)
    (hseam : ∀ c, ‖c.val‖ = 1 → f c = g c)
    (hglue : ∀ c d, f c = g d → ‖c.val‖ = 1 ∧ d = c) : TameSpherePair where
  first := spherePatch e f hfn
  second := spherePatch e g hgn
  first_embedding := ((spherePatch e f hfn).continuous.isClosedEmbedding (by
    intro c d h; apply hf; apply e.injective; apply Subtype.ext; exact congrArg (fun s : S2 => s.val) h)).isEmbedding
  second_embedding := ((spherePatch e g hgn).continuous.isClosedEmbedding (by
    intro c d h; apply hg; apply e.injective; apply Subtype.ext; exact congrArg (fun s : S2 => s.val) h)).isEmbedding
  cover := by
    apply eq_univ_of_forall
    intro s
    let b : ClosedCell 3 := ⟨s.val,by
      have h := s.property
      change dist s.val 0 = 1 at h
      rw [dist_zero_right] at h
      exact h.le⟩
    have hn : ‖(e (e.symm b)).val‖ = 1 := by
      rw [e.apply_symm_apply]
      have h := s.property
      change dist s.val 0 = 1 at h
      rwa [dist_zero_right] at h
    rcases hcover _ hn with ⟨c,hc⟩ | ⟨c,hc⟩
    · left; exact ⟨c,Subtype.ext (by change (e (f c)).val = s.val; rw [hc,e.apply_symm_apply])⟩
    · right; exact ⟨c,Subtype.ext (by change (e (g c)).val = s.val; rw [hc,e.apply_symm_apply])⟩
  seam c hc := Subtype.ext (congrArg (fun y => (e y).val) (hseam c hc))
  glue c d h := hglue c d (e.injective (Subtype.ext (congrArg (fun s : S2 => s.val) h)))

def referenceAlong : TameSpherePair := tameFromCell cylBall cap coCap
  (by intro c d h; exact Subtype.ext (congrArg (fun y : cyl => y.val.2) h)) coCap_injective
  (fun c => (cylBall_boundary (cap c)).1 ⟨(cap c).property,Or.inl rfl⟩)
  (fun c => (cylBall_boundary (coCap c)).1 ⟨(coCap c).property,Or.inr (coCap_surface c)⟩)
  (by
    intro y hy
    have hb := ((cylBall_boundary y).2 hy).2
    rcases hb with ht | ht | hv
    · left; exact ⟨⟨y.val.2,by change dist _ 0 ≤ 1; rw [dist_zero_right]; exact y.property.2.2⟩,
        Subtype.ext (Prod.ext ht.symm rfl)⟩
    · right; exact coCap_cover y (Or.inl ht)
    · right; exact coCap_cover y (Or.inr hv)) coCap_seam cap_coCap_glue

def referenceAcross : TameSpherePair := tameFromCell coneBall slope bottom
  (by intro c d h; exact Subtype.ext (congrArg (fun y : cone3 => y.val.1) h))
  (by intro c d h; exact Subtype.ext (congrArg (fun y : cone3 => y.val.1) h))
  (fun c => (coneBall_boundary (slope c)).1 ⟨(slope c).property,Or.inr (by dsimp [slope]; ring)⟩)
  (fun c => (coneBall_boundary (bottom c)).1 ⟨(bottom c).property,Or.inl rfl⟩)
  (by
    intro y hy
    have hb := ((coneBall_boundary y).2 hy).2
    have hc : ‖y.val.1‖ ≤ 1 := by linarith [y.property.1,y.property.2]
    let c : Disk 2 := ⟨y.val.1,by change dist _ 0 ≤ 1; rwa [dist_zero_right]⟩
    rcases hb with ht | ht
    · right; exact ⟨c,Subtype.ext (Prod.ext rfl ht.symm)⟩
    · left; exact ⟨c,Subtype.ext (Prod.ext rfl (by dsimp [slope]; linarith))⟩)
  (by
    intro c hc
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change 1-‖c.val‖=0; rw [hc]; ring)
  (by
    intro c d h
    have h1 := congrArg (fun y : cone3 => y.val.1) h
    have h2 := congrArg (fun y : cone3 => y.val.2) h
    exact ⟨by change 1-‖c.val‖=0 at h2; linarith,Subtype.ext h1.symm⟩)
end RefGeometry
end Poincare4D.Section10H6
