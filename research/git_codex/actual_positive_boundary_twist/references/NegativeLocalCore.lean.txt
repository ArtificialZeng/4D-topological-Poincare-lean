import NegativeLocalEstimate
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology unitInterval
open scoped Classical
namespace Poincare4D.ActualNegativeLocalWinding
open ActualIntegerFramingObstruction ActualFramingCoordinateNaturality

theorem positive_radius_interpolation (r : ℝ) (hr : 0<r) (t : I) :
    0<(1-(t:ℝ))*r+(t:ℝ) := by
  by_cases ht : (t:ℝ)=0
  · simp [ht,hr]
  · have hp : 0<(t:ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht)
    have hprod := mul_nonneg (sub_nonneg.mpr t.property.2) hr.le
    linarith

theorem negativeLocalCircleTarget_holds : negativeLocalCircleTarget := by
  intro f p R A hR hcont hz hd hdet
  obtain ⟨δ,hδ,herr⟩ := derivative_error_radius f p A hz hd
  let ε : ℝ := min R δ/2
  have hmR := min_le_left R δ
  have hmδ := min_le_right R δ
  have hmpos : 0<min R δ := lt_min hR hδ
  have hepos : 0<ε := by dsimp [ε]; positivity
  have heR : ε<R := by dsimp [ε]; linarith
  refine ⟨ε,hepos,heR,?_⟩
  intro r hr hre
  have hrR : r<R := hre.trans heR
  have hrδ : r<δ := by dsimp [ε] at hre; linarith
  let g : Circle→ℂ := fun z=>p+(r:ℂ)*(z:ℂ)
  have hg : Continuous g := by unfold g; fun_prop
  have hgR : ∀ z, g z∈ball p R := by
    intro z
    rw [mem_ball,dist_eq_norm]
    simpa [g,abs_of_pos hr] using hrR
  have hfc : Continuous (fun z : Circle=>f (g z)) := hcont.comp_continuous hg hgR
  have he : ∀ z : Circle, ‖f (g z)-A ((r:ℂ)*(z:ℂ))‖<‖A ((r:ℂ)*(z:ℂ))‖ := by
    intro z
    apply herr
    · rw [radial_norm r hr]; exact hr
    · rw [radial_norm r hr]; exact hrδ
  have hfn : ∀ z : Circle, f (g z)≠0 := by
    intro z
    simpa using straight_nonzero (A ((r:ℂ)*(z:ℂ))) (f (g z)-A ((r:ℂ)*(z:ℂ))) (he z) (0:I)
  have hAn : ∀ z : Circle, A ((r:ℂ)*(z:ℂ))≠0 := by
    intro z heq
    have hv := A.injective (heq.trans (map_zero A).symm)
    have hn := radial_norm r hr z
    rw [hv,norm_zero] at hn
    linarith
  let c : C(Circle,Punctured) := ⟨fun z=>⟨f (g z),hfn z⟩,hfc.subtype_mk _⟩
  let l : C(Circle,Punctured) := ⟨fun z=>⟨A ((r:ℂ)*(z:ℂ)),hAn z⟩,by
    apply Continuous.subtype_mk
    exact A.continuous.comp (by fun_prop)⟩
  let H0 : c.Homotopy l := {
    toFun := fun q=>⟨(1-(q.1:ℝ)) • (f (g q.2)-A ((r:ℂ)*(q.2:ℂ)))+A ((r:ℂ)*(q.2:ℂ)),
      straight_nonzero _ _ (he q.2) q.1⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      have hfg : Continuous (fun q : I×Circle=>f (g q.2)) := hfc.comp continuous_snd
      have ha : Continuous (fun q : I×Circle=>A ((r:ℂ)*(q.2:ℂ))) := A.continuous.comp (by fun_prop)
      have hcoef : Continuous (fun q : I×Circle=>(1-(q.1:ℝ))) := by fun_prop
      exact (hcoef.smul (hfg.sub ha)).add ha
    map_zero_left := by intro z; apply Subtype.ext; simp [c]
    map_one_left := by intro z; apply Subtype.ext; simp [l]
  }
  let H1 : l.Homotopy (linearLoop A (standardTwist 1)) := {
    toFun := fun q=>⟨A (((1-(q.1:ℝ))*r+(q.1:ℝ)) • (q.2:ℂ)),by
      intro heq
      have hv := A.injective (heq.trans (map_zero A).symm)
      exact (smul_ne_zero (positive_radius_interpolation r hr q.1).ne' q.2.coe_ne_zero) hv⟩
    continuous_toFun := by apply Continuous.subtype_mk; apply A.continuous.comp; fun_prop
    map_zero_left := by intro z; apply Subtype.ext; simp [l,Complex.real_smul]
    map_one_left := by intro z; apply Subtype.ext; rw [linear_standard_value]; simp
  }
  have hh : c.Homotopic (linearLoop A (standardTwist 1)) := ⟨H0.trans H1⟩
  refine ⟨c,(fun _=>rfl),hh,?_⟩
  calc
    integerWinding c=integerWinding (linearLoop A (standardTwist 1)) := integerWinding_homotopy hh
    _= -integerWinding (standardTwist 1) := integerWinding_real_linear_negative A hdet _
    _= -1 := by rw [integerWinding_standardTwist]
end Poincare4D.ActualNegativeLocalWinding
