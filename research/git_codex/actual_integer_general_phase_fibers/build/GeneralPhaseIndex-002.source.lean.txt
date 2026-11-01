import GeneralPhaseClock

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualIntegerGeneralPhaseFibers
open Set Function Filter Metric Topology
open ActualIntegerFrequencyTwistPatch EndpointFlatTwistStrip

theorem fin_frequency_ne_zero (m : ℤ) (i : Fin m.natAbs) : m≠0 := by
  intro hm
  subst m
  exact Fin.elim0 i

def signedLevel (m : ℤ) (i : Fin m.natAbs) : ℤ :=
  if 0<m then (i.val : ℤ) else -(i.val : ℤ)-1

theorem signed_clock_bounds (m : ℤ) {phi : ℝ} (hp : 0<phi) (hpt : phi<2*Real.pi)
    (i : Fin m.natAbs) : 0<signedPhaseClock m phi i ∧ signedPhaseClock m phi i<1 := by
  have hf := phase_fraction_bounds hp hpt
  have hi0 : 0≤(i.val : ℝ) := by positivity
  have hi1 : (i.val : ℝ)+1≤(m.natAbs : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr i.isLt)
  by_cases hm : 0<m
  · have hmr : 0<(m : ℝ) := by exact_mod_cast hm
    have hn : (m.natAbs : ℝ)=(m : ℝ) := by rw [Nat.cast_natAbs,abs_of_pos hm]
    rw [hn] at hi1
    simp only [signedPhaseClock,ite_eq_left hm]
    exact ⟨div_pos (by linarith) hmr,(div_lt_one hmr).mpr (by linarith)⟩
  · have hm0 := fin_frequency_ne_zero m i
    have hmn : m<0 := by omega
    have hmr : 0<(-(m : ℝ)) := by exact_mod_cast (neg_pos.mpr hmn)
    have hn : (m.natAbs : ℝ)=-(m : ℝ) := by
      simp only [Nat.cast_natAbs,abs_of_neg hmn,Int.cast_neg]
    rw [hn] at hi1
    simp only [signedPhaseClock,ite_eq_right hm]
    exact ⟨div_pos (by linarith) hmr,(div_lt_one hmr).mpr (by linarith)⟩

theorem signed_clock_level (m : ℤ) (phi : ℝ) (i : Fin m.natAbs) :
    (m : ℝ)*signedPhaseClock m phi i=(signedLevel m i : ℝ)+phi/(2*Real.pi) := by
  have hm0 := fin_frequency_ne_zero m i
  have hmr : (m : ℝ)≠0 := by exact_mod_cast hm0
  have ht : 2*Real.pi≠0 := by positivity
  by_cases hm : 0<m
  · simp only [signedPhaseClock,signedLevel,ite_eq_left hm,Int.cast_natCast]
    field_simp [hmr,ht]
  · simp only [signedPhaseClock,signedLevel,ite_eq_right hm,Int.cast_sub,Int.cast_neg,
      Int.cast_natCast,Int.cast_one]
    field_simp [hmr,ht]; ring

/-- The canonical integer level of an actual fibre point is its real floor. -/
def fibreLevel (m : ℤ) {phi : ℝ} (x : phaseClockFibre m phi) : ℤ :=
  ⌊(m : ℝ)*flatTime x.val⌋

theorem fibre_level_bounds (m : ℤ) {phi : ℝ} (hp : 0<phi) (hpt : phi<2*Real.pi)
    (x : phaseClockFibre m phi) :
    (0<m → 0≤fibreLevel m x ∧ fibreLevel m x<m) ∧
    (m<0 → m≤fibreLevel m x ∧ fibreLevel m x<0) := by
  have h := fibre_floor_level m hp hpt x.property.2
  change (m : ℝ)*flatTime x.val=(fibreLevel m x : ℝ)+phi/(2*Real.pi) at h
  have hf := phase_fraction_bounds hp hpt
  have hb := flatTime_bounds x.val
  constructor
  · intro hm
    have hmr : 0<(m : ℝ) := by exact_mod_cast hm
    have hl := mul_nonneg hmr.le hb.1
    have hu := mul_le_of_le_one_right hmr.le hb.2
    have hkl : (-1 : ℝ)<(fibreLevel m x : ℝ) := by linarith
    have hku : (fibreLevel m x : ℝ)<(m : ℝ) := by linarith
    have hklz : (-1 : ℤ)<fibreLevel m x := by exact_mod_cast hkl
    have hkuz : fibreLevel m x<m := by exact_mod_cast hku
    omega
  · intro hm
    have hmr : (m : ℝ)<0 := by exact_mod_cast hm
    have hl : (m : ℝ)≤(m : ℝ)*flatTime x.val := by nlinarith
    have hu : (m : ℝ)*flatTime x.val≤0 := mul_nonpos_of_nonpos_of_nonneg hmr.le hb.1
    have hkl : (m : ℝ)-1<(fibreLevel m x : ℝ) := by linarith
    have hku : (fibreLevel m x : ℝ)<0 := by linarith
    have hklz : m-1<fibreLevel m x := by exact_mod_cast hkl
    have hkuz : fibreLevel m x<0 := by exact_mod_cast hku
    omega

def fibreIndex (m : ℤ) {phi : ℝ} (hp : 0<phi) (hpt : phi<2*Real.pi)
    (x : phaseClockFibre m phi) : Fin m.natAbs :=
  ⟨if 0<m then (fibreLevel m x).toNat else (-fibreLevel m x-1).toNat,by
    have hb := fibre_level_bounds m hp hpt x
    by_cases hm : 0<m
    · rw [ite_eq_left hm]
      have hn : (m.natAbs : ℤ)=m := by rw [Int.natCast_natAbs,abs_of_pos hm]
      have hh := hb.1 hm
      omega
    · rw [ite_eq_right hm]
      have hm0 := (general_phase_inner m hp hpt x.property.2).1
      have hmn : m<0 := by omega
      have hn : (m.natAbs : ℤ)=-m := by rw [Int.natCast_natAbs,abs_of_neg hmn]
      have hh := hb.2 hmn
      omega⟩

theorem fibre_index_level (m : ℤ) {phi : ℝ} (hp : 0<phi) (hpt : phi<2*Real.pi)
    (x : phaseClockFibre m phi) : signedLevel m (fibreIndex m hp hpt x)=fibreLevel m x := by
  have hb := fibre_level_bounds m hp hpt x
  by_cases hm : 0<m
  · simp only [signedLevel,fibreIndex,ite_eq_left hm]
    exact Int.toNat_of_nonneg (hb.1 hm).1
  · have hm0 := (general_phase_inner m hp hpt x.property.2).1
    have hmn : m<0 := by omega
    have hh := hb.2 hmn
    simp only [signedLevel,fibreIndex,ite_eq_right hm]
    omega

theorem fibre_index_clock (m : ℤ) {phi : ℝ} (hp : 0<phi) (hpt : phi<2*Real.pi)
    (x : phaseClockFibre m phi) :
    signedPhaseClock m phi (fibreIndex m hp hpt x)=flatTime x.val := by
  have hm0 := (general_phase_inner m hp hpt x.property.2).1
  have hmr : (m : ℝ)≠0 := by exact_mod_cast hm0
  apply mul_left_cancel₀ hmr
  rw [signed_clock_level,fibre_index_level]
  exact (fibre_floor_level m hp hpt x.property.2).symm

theorem signed_level_injective (m : ℤ) : Injective (signedLevel m) := by
  intro i j h
  apply Fin.ext
  by_cases hm : 0<m
  · simp only [signedLevel,ite_eq_left hm] at h
    exact_mod_cast h
  · simp only [signedLevel,ite_eq_right hm] at h
    omega
end Poincare4D.ActualIntegerGeneralPhaseFibers
#print axioms Poincare4D.ActualIntegerGeneralPhaseFibers.signed_clock_bounds
#print axioms Poincare4D.ActualIntegerGeneralPhaseFibers.fibre_index_clock
