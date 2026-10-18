import Poincare4D.Freedman.Casson.FiniteCancellation.SphereProductExtension
import DifferentialGeometry.Topology.Homeomorph.Graph

/-! A genuine planar move of the actual interior profile center to zero,
compactly supported INSIDE the same normal unit disk. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CassonTorusPair
open Set Metric Topology
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane)

private theorem exists_axis_center_move {h : ℝ} (hh : 0≤h) (hh1 : h<1) :
    ∃F : Plane≃ₜPlane, ∃K : Set Plane, IsCompact K ∧ K⊆ball (0:Plane) 1 ∧
      EqOn F id Kᶜ ∧ F ⟨0,-h⟩=0 := by
  let m := (1+h)/2
  let δ := (1-m)/2
  have hm : 0<m := by dsimp [m]; linarith
  have hm1 : m<1 := by dsimp [m]; linarith
  have hhm : h<m := by dsimp [m]; linarith
  have hδ : 0<δ := by dsimp [δ]; linarith
  have hdm : δ^2+m^2<1 := by
    dsimp [δ]
    nlinarith [mul_pos (sub_pos.mpr hm1) (show 0<3+5*m by linarith)]
  let β : ℝ→ℝ := fun x=>max 0 (1-|x|/δ)
  have hβ : Continuous β := continuous_const.max (continuous_const.sub (continuous_abs.div_const δ))
  let f : ℝ→ℝ := fun x=> -h*β x
  have hf : Continuous f := continuous_const.mul hβ
  have hfb (x : ℝ) : f x∈Ioo (-m) m := by
    have hl : 0≤β x := le_max_left _ _
    have hu : β x≤1 := max_le (by norm_num) (by have hp:=div_nonneg (abs_nonneg x) hδ.le; linarith)
    dsimp [f]
    constructor <;> nlinarith
  let A := Homeomorph.graphShift hf (neg_lt_zero.mpr hm) hm hfb
  let e := Complex.equivRealProdCLM.toHomeomorph
  let G : Plane≃ₜPlane := (e.trans A).trans e.symm
  let K : Set Plane := e.symm '' (closedBall (0:ℝ) δ ×ˢ Icc (-m) m)
  have hK : IsCompact K := ((isCompact_closedBall (0:ℝ) δ).prod isCompact_Icc).image e.symm.continuous
  have hKt : K⊆ball (0:Plane) 1 := by
    rintro _ ⟨p,hp,rfl⟩
    rw [mem_ball_zero_iff]
    have hx : |p.1|≤δ := by simpa only [mem_closedBall_zero_iff,Real.norm_eq_abs] using hp.1
    have hy : |p.2|≤m := abs_le.mpr hp.2
    have hx2 : p.1^2≤δ^2 := by nlinarith [abs_le.mp hx]
    have hy2 : p.2^2≤m^2 := by nlinarith [abs_le.mp hy]
    have hn : ‖e.symm p‖^2<1 := by
      change ‖Complex.mk p.1 p.2‖^2<1
      rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      nlinarith
    nlinarith [norm_nonneg (e.symm p)]
  have hG : EqOn G id Kᶜ := by
    intro z hz
    have hout : e z∉closedBall (0:ℝ) δ ×ˢ Icc (-m) m :=
      fun h=>hz ⟨e z,h,e.symm_apply_apply z⟩
    have hA : A (e z)=e z := by
      by_cases hx : (e z).1∈closedBall (0:ℝ) δ
      · apply Homeomorph.graphShift_eq_self_of_notMem_Ioo hf (neg_lt_zero.mpr hm) hm hfb
        intro hy
        exact hout ⟨hx,hy.1.le,hy.2.le⟩
      · apply Homeomorph.graphShift_eq_self_of_eq_zero hf (neg_lt_zero.mpr hm) hm hfb
        change -h*β (e z).1=0
        have hδx : δ≤|(e z).1| := (not_le.mp (fun h=>hx (mem_closedBall_zero_iff.mpr (by simpa only [Real.norm_eq_abs] using h)))).le
        have hb : β (e z).1=0 := max_eq_left (by
          have hdv : 1≤|(e z).1|/δ := (le_div_iff₀ hδ).mpr (by simpa using hδx)
          linarith)
        rw [hb,mul_zero]
    change e.symm (A (e z))=z
    rw [hA,e.symm_apply_apply]
  have hG0 : G 0=⟨0,-h⟩ := by
    change e.symm (A (0,0))=⟨0,-h⟩
    rw [Homeomorph.graphShift_apply_zero]
    have hb0 : β 0=1 := by simp [β]
    change Complex.mk 0 (-h*β 0)=_
    rw [hb0,mul_one]
  refine ⟨G.symm,K,hK,hKt,?_,?_⟩
  · intro z hz
    apply G.injective
    rw [G.apply_symm_apply]
    exact (hG hz).symm
  · rw [←hG0,G.symm_apply_apply]

/-- The actual profile center is moved to zero without touching any point
outside a compact subset of the SAME normal unit disk. -/
theorem exists_profile_center_move (c : Plane) (hc : ‖c‖<1) :
    ∃F : Plane≃ₜPlane, ∃K : Set Plane, IsCompact K ∧ K⊆ball (0:Plane) 1 ∧
      EqOn F id Kᶜ ∧ F c=0 := by
  by_cases hc0 : c=0
  · refine ⟨Homeomorph.refl _,∅,isCompact_empty,empty_subset _,?_,?_⟩
    · intro _ _; rfl
    · exact hc0
  obtain ⟨F,K,hK,hKt,hfix,hF⟩:=exists_axis_center_move (norm_nonneg c) hc
  let γ : Circle := FramingInvariant.phase (Complex.I*c) (mul_ne_zero Complex.I_ne_zero hc0)
  let R : Plane≃ₜPlane := Homeomorph.mulLeft₀ (γ:Plane) γ.coe_ne_zero
  have hRn (z : Plane) : ‖R z‖=‖z‖ := by
    change ‖(γ:Plane)*z‖=‖z‖
    rw [norm_mul,Circle.norm_coe,one_mul]
  have hR : R ⟨0,-‖c‖⟩=c := by
    change (γ:Plane)*Complex.mk 0 (-‖c‖)=c
    rw [show Complex.mk 0 (-‖c‖)=-(‖c‖:Plane)*Complex.I by apply Complex.ext <;> simp]
    change FramingInvariant.phase (Complex.I*c) _ * _=c
    rw [FramingInvariant.phase_coe,norm_mul,Complex.norm_I,one_mul]
    field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc0)]
    simp
  let B : Plane≃ₜPlane := (R.symm.trans F).trans R
  refine ⟨B,R '' K,hK.image R.continuous,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact mem_ball_zero_iff.mpr ((hRn z).trans_lt (mem_ball_zero_iff.mp (hKt hz)))
  · intro z hz
    have hn : R.symm z∉K := fun h=>hz ⟨R.symm z,h,R.apply_symm_apply z⟩
    change R (F (R.symm z))=z
    rw [hfix hn,id_eq,R.apply_symm_apply]
  · change R (F (R.symm c))=0
    rw [←hR,R.symm_apply_apply,hF]
    change (γ:Plane)*0=0
    exact mul_zero _

end Poincare4D.CassonTorusPair
