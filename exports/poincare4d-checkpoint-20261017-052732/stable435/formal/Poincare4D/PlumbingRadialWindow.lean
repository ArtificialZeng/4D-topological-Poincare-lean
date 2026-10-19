import Poincare4D.BoundaryPhaseCoordinates
import Mathlib.Topology.Constructions.SumProd

/-! Actual polar coordinates near the boundary of a closed complex disk.
The nonnegative coordinate is the radial deficit, not an assumed collar. -/

noncomputable section

set_option autoImplicit false

open Set Metric Topology
open scoped Pointwise

namespace Poincare4D.PlumbingCorner

open BoundaryPhaseCoordinates

abbrev Deficit (η : ℝ) := Ico (0 : ℝ) η

def deficitRadius (r η : ℝ) (hηr : η ≤ r) : Deficit η → Ioi (0 : ℝ) :=
  fun d => ⟨r - (d : ℝ), by change 0 < r - (d : ℝ); have := d.2.2; linarith⟩

theorem isEmbedding_deficitRadius (r η : ℝ) (hηr : η ≤ r) :
    IsEmbedding (deficitRadius r η hηr) := by
  apply IsEmbedding.of_comp
    (Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _)
    continuous_subtype_val
  exact (Homeomorph.subLeft r).isEmbedding.comp IsEmbedding.subtypeVal

def radialWindow (r η : ℝ) (hηr : η ≤ r) (c : ℝ) :
    Deficit η × AngleWindow → closedBall (0 : ℂ) r :=
  fun p => ⟨(r - (p.1 : ℝ)) • (phaseWindow c p.2 : ℂ),
    mem_closedBall_zero_iff.mpr (by
      have hp : 0 < r - (p.1 : ℝ) := (deficitRadius r η hηr p.1).2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp,
        mem_sphere_zero_iff_norm.mp (phaseWindow c p.2).2, mul_one]
      linarith [p.1.2.1])⟩

theorem norm_radialWindow (r η : ℝ) (hηr : η ≤ r) (c : ℝ)
    (p : Deficit η × AngleWindow) :
    ‖(radialWindow r η hηr c p : ℂ)‖ = r - (p.1 : ℝ) := by
  change ‖(r - (p.1 : ℝ)) • (phaseWindow c p.2 : ℂ)‖ = _
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_pos (deficitRadius r η hηr p.1).2,
    mem_sphere_zero_iff_norm.mp (phaseWindow c p.2).2, mul_one]

theorem continuous_radialWindow (r η : ℝ) (hηr : η ≤ r) (c : ℝ) :
    Continuous (radialWindow r η hηr c) :=
  (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp
      ((isOpenEmbedding_phaseWindow c).continuous.comp continuous_snd))).subtype_mk _)

theorem isEmbedding_radialWindow (r η : ℝ) (hηr : η ≤ r) (c : ℝ) :
    IsEmbedding (radialWindow r η hηr c) := by
  have hprod : IsEmbedding (fun p : Deficit η × AngleWindow =>
      (phaseWindow c p.2, deficitRadius r η hηr p.1)) :=
    (Homeomorph.prodComm _ _).isEmbedding.comp
      ((isEmbedding_deficitRadius r η hηr).prodMap
        (isOpenEmbedding_phaseWindow c).isEmbedding)
  have hraw : IsEmbedding (fun p : Deficit η × AngleWindow =>
      (r - (p.1 : ℝ)) • (phaseWindow c p.2 : ℂ)) :=
    IsEmbedding.subtypeVal.comp ((homeomorphUnitSphereProd ℂ).symm.isEmbedding.comp hprod)
  exact IsEmbedding.of_comp (continuous_radialWindow r η hηr c) continuous_subtype_val hraw

def ambientSector (r η c : ℝ) : Set ℂ :=
  (Ioi (r - η) : Set ℝ) •
    ((fun z : Phase => (z : ℂ)) '' range (phaseWindow c))

theorem isOpen_ambientSector (r η : ℝ) (hηr : η ≤ r) (c : ℝ) :
    IsOpen (ambientSector r η c) := by
  exact isOpen_Ioi.smul_sphere (E := ℂ) (r := 1) one_ne_zero
    (by simpa using (not_lt.mpr (sub_nonneg.mpr hηr)))
    (isOpenEmbedding_phaseWindow c).isOpen_range

theorem range_radialWindow (r η : ℝ) (hηr : η ≤ r) (c : ℝ) :
    range (radialWindow r η hηr c) =
      {z : closedBall (0 : ℂ) r | (z : ℂ) ∈ ambientSector r η c} := by
  ext z
  constructor
  · rintro ⟨⟨d, θ⟩, rfl⟩
    refine ⟨r - (d : ℝ), ?_, (phaseWindow c θ : ℂ), ?_, rfl⟩
    · change r - η < r - (d : ℝ)
      linarith [d.2.2]
    · exact ⟨phaseWindow c θ, ⟨θ, rfl⟩, rfl⟩
  · rintro ⟨a, ha, w, ⟨phase, ⟨θ, rfl⟩, rfl⟩, haz⟩
    change r - η < a at ha
    have ha0 : 0 < a := lt_of_le_of_lt (sub_nonneg.mpr hηr) ha
    have hn : ‖(z : ℂ)‖ = a := by
      rw [← haz, norm_smul, Real.norm_eq_abs, abs_of_pos ha0,
        mem_sphere_zero_iff_norm.mp (phaseWindow c θ).2, mul_one]
    have har : a ≤ r := by simpa only [hn] using mem_closedBall_zero_iff.mp z.2
    let d : Deficit η := ⟨r - a, sub_nonneg.mpr har, by change r - a < η; linarith⟩
    refine ⟨(d, θ), ?_⟩
    apply Subtype.ext
    change (r - (r - a)) • (phaseWindow c θ : ℂ) = (z : ℂ)
    rw [show r - (r - a) = a by ring]
    exact haz

theorem isOpenEmbedding_radialWindow (r η : ℝ) (hηr : η ≤ r) (c : ℝ) :
    IsOpenEmbedding (radialWindow r η hηr c) := by
  refine ⟨isEmbedding_radialWindow r η hηr c, ?_⟩
  rw [range_radialWindow]
  exact (isOpen_ambientSector r η hηr c).preimage continuous_subtype_val

theorem radialWindow_outer_face (r η : ℝ) (hηr : η ≤ r) (hη : 0 < η)
    (c : ℝ) (θ : AngleWindow) :
    (radialWindow r η hηr c (⟨0, le_rfl, hη⟩, θ) : ℂ) =
      r • (phaseWindow c θ : ℂ) := by
  simp [radialWindow]

theorem exists_radiusWindow_center (r : ℝ) (hr : 0 < r) (z : sphere (0 : ℂ) r) :
    ∃ c : ℝ, radiusWindow r hr c zeroAngle = z := by
  obtain ⟨c, hc⟩ := Circle.exp_surjective
    (phaseCircleHomeomorph ((sphereScale r hr).symm z))
  have hphase : phaseWindow c zeroAngle = (sphereScale r hr).symm z := by
    apply phaseCircleHomeomorph.injective
    change Circle.exp (c + (zeroAngle : ℝ)) = _
    simpa only [zeroAngle, add_zero] using hc
  refine ⟨c, ?_⟩
  change sphereScale r hr (phaseWindow c zeroAngle) = z
  rw [hphase, Homeomorph.apply_symm_apply]

end Poincare4D.PlumbingCorner
