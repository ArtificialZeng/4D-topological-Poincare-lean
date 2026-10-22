import FrequencyGeometry
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ActualIntegerFrequencyTwistPatch
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch

theorem sine_one_cos_zero {t : ℝ} (hs : Real.sin t=1) : Real.cos t=0 := by
  have h := Real.sin_sq_add_cos_sq t
  rw [hs] at h
  nlinarith [sq_nonneg (Real.cos t)]

theorem multi_crossing_value (m : ℤ) {u : ℝ} (hs : Real.sin (angle_m m u)=1) :
    multiPatch m (u,1/2)=![u,1/2,0,0] := by
  have hc := sine_one_cos_zero hs
  ext i
  fin_cases i <;> norm_num [multiPatch,amplitude_low (by norm_num : (1/2:ℝ)≤1/2),hs,hc]

theorem multi_sheet_incidence (m : ℤ) (u v : ℝ) (hv : 0≤v) :
    multiPatch m (u,v)∈sheet ↔ v=0 ∨ (v=1/2 ∧ Real.sin (angle_m m u)=1) := by
  constructor
  · intro hh
    change v+amplitude v*(Real.cos (angle_m m u)-1)=0 ∧
      -amplitude v*Real.sin (angle_m m u)/2+v*amplitude v*(1-Real.cos (angle_m m u))=0 at hh
    by_cases hz : v=0
    · exact Or.inl hz
    have hvp : 0<v := lt_of_le_of_ne hv (Ne.symm hz)
    have hp : amplitude v≠0 := by
      intro he
      apply hz
      simpa [he] using hh.1
    have hm : 1-Real.cos (angle_m m u)≠0 := by
      intro he
      have hc : Real.cos (angle_m m u)=1 := by linarith
      apply hz
      simpa [hc] using hh.1
    have hs : Real.sin (angle_m m u)=2*v*(1-Real.cos (angle_m m u)) := by
      have he : amplitude v*(Real.sin (angle_m m u)-2*v*(1-Real.cos (angle_m m u)))=0 := by nlinarith [hh.2]
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hp)
    have hk : cutoff v*(1-Real.cos (angle_m m u))=1 := by
      have he : v*(cutoff v*(1-Real.cos (angle_m m u))-1)=0 := by
        dsimp [amplitude] at hh; nlinarith [hh.1]
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hz)
    have htr := Real.sin_sq_add_cos_sq (angle_m m u)
    have he : 4*v^2*(1-Real.cos (angle_m m u))=1+Real.cos (angle_m m u) := by
      have hf : (1-Real.cos (angle_m m u))*(4*v^2*(1-Real.cos (angle_m m u))-(1+Real.cos (angle_m m u)))=0 := by
        rw [hs] at htr
        nlinarith [htr]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left hm)
    have hk2 : 1+4*v^2=2*cutoff v := by
      nlinarith [congrArg (fun x : ℝ=>cutoff v*x) he,hk]
    have hvl : v≤1/2 := by have := (cutoff_bounds v).2; nlinarith [sq_nonneg (v-1/2)]
    have hk1 := cutoff_one hvl
    rw [hk1] at hk2 hk
    have hve : v=1/2 := by nlinarith
    have hc : Real.cos (angle_m m u)=0 := by nlinarith [hk]
    have hs1 : Real.sin (angle_m m u)=1 := by rw [hve,hc] at hs; norm_num at hs; exact hs
    exact Or.inr ⟨hve,hs1⟩
  · rintro (rfl|⟨rfl,hs⟩)
    · simp [multi_bottom,sheet]
    · rw [multi_crossing_value m hs]; simp [sheet]

theorem added_source_eq (m : ℤ) : addedSource m =
    {q | q∈rectangle ∧ q.2=1/2 ∧ Real.sin (angle_m m q.1)=1} := by
  ext q
  constructor
  · rintro ⟨hq,hv,hh⟩
    rcases (multi_sheet_incidence m q.1 q.2 hq.2.1).mp hh with hz | hh
    · exact False.elim (hv.ne' hz)
    · exact ⟨hq,hh⟩
  · rintro ⟨hq,hv,hs⟩
    refine ⟨hq,?_,(multi_sheet_incidence m q.1 q.2 hq.2.1).mpr (Or.inr ⟨hv,hs⟩)⟩
    rw [hv]; norm_num

theorem sine_one_frequency_and_clock (m : ℤ) {u : ℝ} (hs : Real.sin (angle_m m u)=1) :
    m≠0 ∧ 1/4<u ∧ u<3/4 ∧ 0<deriv flatTime u := by
  have hm : m≠0 := by intro hm; subst m; simp [angle_m] at hs
  have hu : 1/4<u := by
    by_contra hn
    have ht := flatTime_left (le_of_not_gt hn)
    simp [angle_m,ht] at hs
  have hu1 : u<3/4 := by
    by_contra hn
    have ht := flatTime_right (le_of_not_gt hn)
    have hz := (integer_phase m).1
    simp only [angle_m,ht,mul_one] at hs
    rw [hz] at hs
    norm_num at hs
  exact ⟨hm,hu,hu1,flatTime_deriv_pos hu hu1⟩

theorem multi_sheet_fderiv (m : ℤ) (q w : Plane) : fderiv ℝ (multiSheetReading m) q w =
    ((fderiv ℝ (multiPatch m) q w) 2,(fderiv ℝ (multiPatch m) q w) 3) := by
  have h := normalProjection.hasFDerivAt.comp q (multi_hasFDerivAt m q)
  change HasFDerivAt (multiSheetReading m) _ q at h
  rw [h.fderiv,(multi_hasFDerivAt m q).fderiv]
  rfl

theorem multi_crossing_derivative (m : ℤ) {u : ℝ} (hs : Real.sin (angle_m m u)=1) (a b : ℝ) :
    fderiv ℝ (multiSheetReading m) (u,1/2) (a,b)=
      (-Real.pi*(m:ℝ)*deriv flatTime u*a,Real.pi*(m:ℝ)*deriv flatTime u*a/2+b/2) := by
  have hc := sine_one_cos_zero hs
  rw [multi_sheet_fderiv,multi_fderiv]
  dsimp
  rw [amplitude_low (by norm_num : (1/2:ℝ)≤1/2),amplitude_deriv_low_closed (by norm_num : (1/2:ℝ)≤1/2),hs,hc]
  apply Prod.ext <;> ring

theorem multi_crossing_bijective (m : ℤ) {u : ℝ} (hs : Real.sin (angle_m m u)=1) :
    Bijective (fderiv ℝ (multiSheetReading m) (u,1/2)) := by
  have hdata := sine_one_frequency_and_clock m hs
  have hm : (m:ℝ)≠0 := by exact_mod_cast hdata.1
  have hp : Real.pi*(m:ℝ)*deriv flatTime u≠0 :=
    mul_ne_zero (mul_ne_zero Real.pi_ne_zero hm) (ne_of_gt hdata.2.2.2)
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ he
    rw [multi_crossing_derivative m hs,multi_crossing_derivative m hs] at he
    have he1 := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    dsimp at he1 he2
    have hac : a=c := by apply (mul_left_cancel₀ hp); nlinarith
    apply Prod.ext hac
    nlinarith
  · rintro ⟨a,b⟩
    refine ⟨(-a/(Real.pi*(m:ℝ)*deriv flatTime u),2*b+a),?_⟩
    rw [multi_crossing_derivative m hs]
    apply Prod.ext
    all_goals dsimp
    all_goals field_simp [ne_of_gt hdata.2.2.2]
    all_goals ring
#print axioms multi_sheet_incidence
#print axioms multi_crossing_bijective
end Poincare4D.ActualIntegerFrequencyTwistPatch
