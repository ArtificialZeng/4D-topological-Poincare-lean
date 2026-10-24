import JunctionSmoothGraph
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualJunctionTrackPieceCover
open Set Metric Function Filter Topology
open scoped ContDiff
open ThreeStageSmoothAtlas

def middleWeight (A : ℝ) : ℝ := 1-Real.smoothTransition (2*Real.cos A/Real.sin A)

def localAngles : Set ℝ := {A | 0 < Real.cos A ∧ Real.sin A < 2*Real.cos A}
def middleAngles : Set ℝ := Ioo 0 Real.pi
def outsideAngles : Set ℝ := {A | Real.cos A < 0}

theorem isOpen_localAngles : IsOpen localAngles :=
  (isOpen_lt continuous_const Real.continuous_cos).inter
    (isOpen_lt Real.continuous_sin (continuous_const.mul Real.continuous_cos))
theorem isOpen_middleAngles : IsOpen middleAngles := isOpen_Ioo
theorem isOpen_outsideAngles : IsOpen outsideAngles := isOpen_lt Real.continuous_cos continuous_const

theorem closed_angles_covered {A : ℝ} (hA : A ∈ Icc (0 : ℝ) Real.pi) :
    A ∈ localAngles ∨ A ∈ middleAngles ∨ A ∈ outsideAngles := by
  by_cases h0 : A = 0
  · left; simp [h0,localAngles]
  by_cases hπ : A = Real.pi
  · right; right; simp [hπ,outsideAngles]
  exact Or.inr (Or.inl ⟨lt_of_le_of_ne hA.1 (Ne.symm h0),lt_of_le_of_ne hA.2 hπ⟩)

theorem contDiffOn_middleWeight : ContDiffOn ℝ ∞ middleWeight middleAngles := by
  intro A hA
  have hs : Real.sin A ≠ 0 := (Real.sin_pos_of_mem_Ioo hA).ne'
  exact (contDiffAt_const.sub (Real.smoothTransition.contDiff.contDiffAt.comp A
    ((contDiffAt_const.mul Real.contDiff_cos.contDiffAt).div Real.contDiff_sin.contDiffAt hs))).contDiffWithinAt

theorem blow_side (j : Bool) (R A : ℝ) (ζ : ℂ) :
    jSide j*((blowSource j (⟨R,A⟩,ζ)).1.re-jTau j) = R*Real.cos A := by
  cases j <;> simp [blowSource,jSide] <;> ring

theorem blowPolar_zero_eq (negative j : Bool) (wgt : ℝ → ℝ) (A : ℝ) (ζ : ℂ)
    (hζ : |ζ.re| < 1/16) :
    blowPolar negative j wgt (⟨0,A⟩,ζ) = jPolarC negative j (blowSource j (⟨0,A⟩,ζ)) := by
  rw [blowSource_zero,blowPolar_slice negative j wgt A ζ hζ,jPolarC_slice negative j hζ]
  exact (jLocal_slice negative j ζ (by rw [gap_val]; linarith)).symm

theorem local_sector_agree (negative j : Bool) (R A : ℝ) (ζ : ℂ)
    (hR : 0 ≤ R) (hA : A ∈ localAngles) (hζ : |ζ.re| < 1/16) :
    blowPolar negative j (fun _ => 0) (⟨R,A⟩,ζ) =
      jPolarC negative j (blowSource j (⟨R,A⟩,ζ)) := by
  rcases hR.eq_or_lt with hR | hR
  · subst R; exact blowPolar_zero_eq negative j _ A ζ hζ
  have hx : 0 < jSide j*((blowSource j (⟨R,A⟩,ζ)).1.re-jTau j) := by
    rw [blow_side]; exact mul_pos hR hA.1
  have hc : -(blowSource j (⟨R,A⟩,ζ)).1.im ≤
      2*(jSide j*((blowSource j (⟨R,A⟩,ζ)).1.re-jTau j)) := by
    rw [blow_side]
    change -(-R*Real.sin A) ≤ 2*(R*Real.cos A)
    nlinarith [mul_le_mul_of_nonneg_left hA.2.le hR.le]
  unfold blowPolar jPolarC
  rw [jWC_loc j hx hc]

theorem outside_sector_agree (negative j : Bool) (R A : ℝ) (ζ : ℂ)
    (hR : 0 ≤ R) (hA : A ∈ outsideAngles) :
    blowPolar negative j (fun _ => 1) (⟨R,A⟩,ζ) =
      jPolarC negative j (blowSource j (⟨R,A⟩,ζ)) := by
  have hx : jSide j*((blowSource j (⟨R,A⟩,ζ)).1.re-jTau j) ≤ 0 := by
    rw [blow_side]; exact mul_nonpos_of_nonneg_of_nonpos hR hA.le
  unfold blowPolar jPolarC
  rw [jWC_out j hx]

theorem middle_sector_agree (negative j : Bool) (R A : ℝ) (ζ : ℂ)
    (hR : 0 ≤ R) (hA : A ∈ middleAngles) (hζ : |ζ.re| < 1/16) :
    blowPolar negative j middleWeight (⟨R,A⟩,ζ) =
      jPolarC negative j (blowSource j (⟨R,A⟩,ζ)) := by
  rcases hR.eq_or_lt with hR | hR
  · subst R; exact blowPolar_zero_eq negative j _ A ζ hζ
  have hs : 0 < Real.sin A := Real.sin_pos_of_mem_Ioo hA
  have him : (blowSource j (⟨R,A⟩,ζ)).1.im < 0 := by
    change -R*Real.sin A < 0
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hR) hs
  have hw : jWC j (blowSource j (⟨R,A⟩,ζ)) = middleWeight A := by
    rw [jWC,if_pos him]
    unfold jWeight middleWeight
    congr 2
    rw [show 2*jSide j*((blowSource j (⟨R,A⟩,ζ)).1.re-jTau j) =
      2*(R*Real.cos A) by rw [mul_assoc,blow_side]]
    change 2*(R*Real.cos A) / -(-R*Real.sin A) = 2*Real.cos A/Real.sin A
    field_simp
    <;> ring
  unfold blowPolar jPolarC
  rw [hw]

end Poincare4D.ActualJunctionTrackPieceCover
#print axioms Poincare4D.ActualJunctionTrackPieceCover.local_sector_agree
#print axioms Poincare4D.ActualJunctionTrackPieceCover.middle_sector_agree
