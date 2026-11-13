import PositiveGeometry

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.BlockSpineConstruction
open Set Metric Topology ContinuousMap unitInterval
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open LocalPlumbingRetraction

/-- The complete retained local boundary in ambient cross coordinates. -/
def localRim : Set KinkyPlumbing.Ambient :=
  {p | normalRadius ≤ ‖p.1‖ ∧ normalRadius ≤ ‖p.2‖ ∧
    (‖p.1‖ ≤ portRadius ∧ ‖p.2‖ = normalRadius ∨
     ‖p.1‖ = normalRadius ∧ ‖p.2‖ ≤ portRadius)}

/-- Mapping-cylinder time increases from the actual core to the retained boundary. -/
def localCylinder (t : I) (p : KinkyPlumbing.Ambient) : KinkyPlumbing.Ambient :=
  homotopyAmbient 2 (unitInterval.symm t,p)

 theorem coefficient_boundary {a b : ℝ} (ha : 0 < a) (hab : b ≤ a) (hba : a ≤ 2*b) :
    coefficient 2 a b = 2*(a-b)/a := by
  unfold coefficient
  rw [max_eq_right (div_nonneg (by linarith) ha.le)]
  rw [min_eq_right]
  exact (div_le_one ha).mpr (by linarith)

 theorem localCylinder_arm (t : I) (p : KinkyPlumbing.Ambient)
    (hp : p ∈ localRim) (horder : ‖p.2‖ ≤ ‖p.1‖) :
    localCylinder t p =
      (((t : ℝ) + (1-(t : ℝ))*(2*(‖p.1‖-normalRadius)/‖p.1‖)) • p.1,
       (t : ℝ) • p.2) := by
  have hb : ‖p.2‖ = normalRadius := by
    rcases hp.2.2 with h | h
    · exact h.2
    · exact le_antisymm (horder.trans_eq h.1) hp.2.1
  have ha : 0 < ‖p.1‖ := lt_of_lt_of_le (by norm_num [normalRadius]) hp.1
  have hau : ‖p.1‖ ≤ 2*‖p.2‖ := by
    rcases hp.2.2 with h | h
    · norm_num [normalRadius,portRadius] at h hb ⊢
      linarith
    · rw [h.1,hb]
      norm_num [normalRadius]
  have hc := coefficient_boundary ha horder hau
  have hd := coefficient_eq_zero (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg p.2) horder
  unfold localCylinder homotopyAmbient retractionAmbient scaled
  dsimp only [Prod.swap, Prod.fst, Prod.snd]
  rw [hc,hd,hb]
  rw [AffineMap.lineMap_apply_module]
  apply Prod.ext
  · change (1 - (unitInterval.symm t : ℝ)) • p.1 +
      (unitInterval.symm t : ℝ) • ((2*(‖p.1‖-normalRadius)/‖p.1‖) • p.1) = _
    rw [smul_smul, ← add_smul]
    congr 1
    simp only [unitInterval.coe_symm_eq]
    ring
  · change (1 - (unitInterval.symm t : ℝ)) • p.2 +
      (unitInterval.symm t : ℝ) • (0 • p.2) = _
    simp only [zero_smul, smul_zero, add_zero, unitInterval.coe_symm_eq]
    congr 1
    ring

 theorem localCylinder_norms_arm (t : I) (p : KinkyPlumbing.Ambient)
    (hp : p ∈ localRim) (horder : ‖p.2‖ ≤ ‖p.1‖) :
    ‖(localCylinder t p).1‖ = (2-(t : ℝ))*‖p.1‖ - 2*(1-(t : ℝ))*normalRadius ∧
    ‖(localCylinder t p).2‖ = (t : ℝ)*normalRadius := by
  have hb : ‖p.2‖ = normalRadius := by
    rcases hp.2.2 with h | h
    · exact h.2
    · exact le_antisymm (horder.trans_eq h.1) hp.2.1
  have ha : 0 < ‖p.1‖ := lt_of_lt_of_le (by norm_num [normalRadius]) hp.1
  rw [localCylinder_arm t p hp horder]
  have hcoef : 0 ≤ (t : ℝ) + (1-(t : ℝ))*(2*(‖p.1‖-normalRadius)/‖p.1‖) :=
    add_nonneg t.2.1 (mul_nonneg (sub_nonneg.mpr t.2.2)
      (div_nonneg (by linarith [hp.1]) ha.le))
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hcoef]
    field_simp
    ring
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.2.1,hb]

 theorem localRim_swap (p : KinkyPlumbing.Ambient) (hp : p ∈ localRim) : p.swap ∈ localRim := by
  refine ⟨hp.2.1,hp.1,?_⟩
  rcases hp.2.2 with h | h
  · exact Or.inr ⟨h.2,h.1⟩
  · exact Or.inl ⟨h.2,h.1⟩

 theorem localCylinder_swap (t : I) (p : KinkyPlumbing.Ambient) :
    localCylinder t p.swap = (localCylinder t p).swap := by
  apply Prod.ext <;>
    simp [localCylinder, homotopyAmbient, AffineMap.lineMap_apply_module, retractionAmbient, scaled]

 theorem localCylinder_norms (t : I) (p : KinkyPlumbing.Ambient) (hp : p ∈ localRim) :
    ‖(localCylinder t p).1‖ = (2-(t : ℝ))*‖p.1‖ - 2*(1-(t : ℝ))*normalRadius ∧
    ‖(localCylinder t p).2‖ = (2-(t : ℝ))*‖p.2‖ - 2*(1-(t : ℝ))*normalRadius := by
  rcases le_total ‖p.2‖ ‖p.1‖ with h | h
  · have hn := localCylinder_norms_arm t p hp h
    have hb : ‖p.2‖ = normalRadius := by
      rcases hp.2.2 with h' | h'
      · exact h'.2
      · exact le_antisymm (h.trans_eq h'.1) hp.2.1
    refine ⟨hn.1,?_⟩
    rw [hn.2,hb]
    ring
  · have hn := localCylinder_norms_arm t p.swap (localRim_swap p hp) h
    rw [localCylinder_swap] at hn
    dsimp only [Prod.swap] at hn
    have hb : ‖p.1‖ = normalRadius := by
      rcases hp.2.2 with h' | h'
      · exact le_antisymm (h.trans_eq h'.2) hp.1
      · exact h'.1
    refine ⟨?_,hn.1⟩
    rw [hn.2,hb]
    ring

 theorem localCylinder_min (t : I) (p : KinkyPlumbing.Ambient) (hp : p ∈ localRim) :
    min ‖(localCylinder t p).1‖ ‖(localCylinder t p).2‖ = (t : ℝ)*normalRadius := by
  have hn := localCylinder_norms t p hp
  rw [hn.1,hn.2]
  rcases hp.2.2 with h | h
  · rw [h.2,min_eq_right]
    · ring
    · nlinarith [hp.1,t.2.1,t.2.2]
  · rw [h.1,min_eq_left]
    · ring
    · nlinarith [hp.2.1,t.2.1,t.2.2]

end Poincare4D.BlockSpineConstruction
