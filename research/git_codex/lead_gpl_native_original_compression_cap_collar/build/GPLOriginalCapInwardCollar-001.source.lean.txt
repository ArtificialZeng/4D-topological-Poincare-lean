import GPLOriginalInwardTorusStrip

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.Thm51Rows34
open R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

/-- Where the actual one-sided strip reads the cap at its marked phase. -/
def capInwardAnnulus : Set ℂ := {z | 0 < ‖z‖ ∧ ‖z‖ ≤ 1}

def row3InwardCapRead {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1) :
    C(capInwardAnnulus, Complement Q) :=
  (row3InwardStripMap Q a).comp
    ⟨fun z => ⟨(z.val, ((R.compression a.1 a.2).phase : ℂ)), by
      have hw := mem_sphere_zero_iff_norm.mp (R.compression a.1 a.2).phase.property
      refine ⟨z.property.2, by rw [hw]; norm_num,
        norm_ne_zero_iff.mp z.property.1.ne', norm_ne_zero_iff.mp ?_⟩
      rw [hw]; exact one_ne_zero⟩,
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩

/-- The actual strip and the actual chosen cap agree at the original
boundary parameter, before any modification of the cap. -/
theorem row3InwardCapRead_boundary {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1)
    (z : UnitDisk) (hz : ‖(z : ℂ)‖ = 1) :
    row3InwardCapRead R a ⟨z.val, by change 0 < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ 1; rw [hz]; exact ⟨one_pos, le_rfl⟩⟩ =
      (R.compression a.1 a.2).cap z := by
  let u : S1 := ⟨z.val, mem_sphere_zero_iff_norm.mpr hz⟩
  have he : rim u = z := Subtype.ext rfl
  change row3InwardStripMap Q a (row3StripTorusPoint u (R.compression a.1 a.2).phase) = _
  rw [row3InwardStrip_torus_read R a u, ← (R.compression a.1 a.2).cap_boundary u, he]

private def capCut (t : unitInterval) : ℝ := 1 - (t : ℝ) / 4

private theorem capCut_bounds (t : unitInterval) : 3 / 4 ≤ capCut t ∧ capCut t ≤ 1 := by
  have h₁ := unitInterval.nonneg t
  have h₂ := unitInterval.le_one t
  unfold capCut
  constructor <;> linarith

private theorem capCut_pos (t : unitInterval) : 0 < capCut t :=
  (by norm_num : (0 : ℝ) < 3 / 4).trans_le (capCut_bounds t).1

private theorem capCut_continuous : Continuous capCut :=
  continuous_const.sub (continuous_subtype_val.div_const _)

private theorem disk_norm_le (z : UnitDisk) : ‖(z : ℂ)‖ ≤ 1 := by
  simpa only [mem_closedBall, dist_zero_right] using z.property

private def capCollarPatch : Bool → Set (unitInterval × UnitDisk)
  | false => {p | ‖(p.2 : ℂ)‖ ≤ capCut p.1}
  | true => {p | capCut p.1 ≤ ‖(p.2 : ℂ)‖}

private theorem capCollarPatch_closed (b : Bool) : IsClosed (capCollarPatch b) := by
  have h := (continuous_subtype_val.comp (continuous_snd : Continuous (Prod.snd : unitInterval × UnitDisk → UnitDisk))).norm
  cases b
  · exact isClosed_le h (capCut_continuous.comp continuous_fst)
  · exact isClosed_le (capCut_continuous.comp continuous_fst) h

private theorem capCollarPatch_cover : ⋃ b, capCollarPatch b = univ := by
  apply eq_univ_of_forall
  intro p
  rcases le_total ‖(p.2 : ℂ)‖ (capCut p.1) with h | h
  · exact mem_iUnion.mpr ⟨false, h⟩
  · exact mem_iUnion.mpr ⟨true, h⟩

private def capInnerArg (p : capCollarPatch false) : UnitDisk :=
  ⟨(capCut p.val.1)⁻¹ • (p.val.2 : ℂ), by
    rw [mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (capCut_pos _).le)]
    exact (inv_mul_le_iff₀ (capCut_pos _)).mpr (by rw [mul_one]; exact p.property)⟩

private theorem capInnerArg_continuous : Continuous capInnerArg :=
  ((((capCut_continuous.comp (continuous_fst.comp continuous_subtype_val)).inv₀
      (fun p => (capCut_pos p.val.1).ne')).smul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))).subtype_mk _

private def capOuterRadius (p : unitInterval × UnitDisk) : ℝ :=
  1 - min (‖(p.2 : ℂ)‖ - capCut p.1) (1 - ‖(p.2 : ℂ)‖)

private theorem capOuterRadius_bounds (p : capCollarPatch true) :
    ‖(p.val.2 : ℂ)‖ ≤ capOuterRadius p ∧ capOuterRadius p ≤ 1 := by
  have h := min_le_right (‖(p.val.2 : ℂ)‖ - capCut p.val.1) (1 - ‖(p.val.2 : ℂ)‖)
  have hρ : capCut p.val.1 ≤ ‖(p.val.2 : ℂ)‖ := p.property
  have h' := le_min (sub_nonneg.mpr hρ) (sub_nonneg.mpr (disk_norm_le p.val.2))
  unfold capOuterRadius
  constructor <;> linarith

private theorem capOuterRadius_continuous : Continuous capOuterRadius := by
  have h := (continuous_subtype_val.comp (continuous_snd : Continuous (Prod.snd : unitInterval × UnitDisk → UnitDisk))).norm
  exact continuous_const.sub ((h.sub (capCut_continuous.comp continuous_fst)).min (continuous_const.sub h))

private def capOuterArg (p : capCollarPatch true) : capInwardAnnulus :=
  ⟨capOuterRadius p • (‖(p.val.2 : ℂ)‖⁻¹ • (p.val.2 : ℂ)), by
    have hρ : 0 < ‖(p.val.2 : ℂ)‖ := (capCut_pos _).trans_le p.property
    have hr := hρ.trans_le (capOuterRadius_bounds p).1
    change 0 < ‖capOuterRadius p • (‖(p.val.2 : ℂ)‖⁻¹ • (p.val.2 : ℂ))‖ ∧
      ‖capOuterRadius p • (‖(p.val.2 : ℂ)‖⁻¹ • (p.val.2 : ℂ))‖ ≤ 1
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), inv_mul_cancel₀ hρ.ne', mul_one]
    exact ⟨hr, (capOuterRadius_bounds p).2⟩⟩

private theorem capOuterArg_continuous : Continuous capOuterArg := by
  have hz : Continuous (fun p : capCollarPatch true => (p.val.2 : ℂ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have hρ (p : capCollarPatch true) : 0 < ‖(p.val.2 : ℂ)‖ := (capCut_pos _).trans_le p.property
  exact ((capOuterRadius_continuous.comp continuous_subtype_val).smul
    ((hz.norm.inv₀ fun p => (hρ p).ne').smul hz)).subtype_mk _

variable {X : Type*} [TopologicalSpace X]
  (d : C(UnitDisk, X)) (c : C(capInwardAnnulus, X))
  (hrim : ∀ z : UnitDisk, ∀ h : ‖(z : ℂ)‖ = 1,
    c ⟨z.val, by change 0 < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ 1; rw [h]; exact ⟨one_pos, le_rfl⟩⟩ = d z)

private def capCollarPatchMap : ∀ b : Bool, C(capCollarPatch b, X)
  | false => d.comp ⟨capInnerArg, capInnerArg_continuous⟩
  | true => c.comp ⟨capOuterArg, capOuterArg_continuous⟩

include hrim in
private theorem capCollar_agree (p : unitInterval × UnitDisk)
    (hl : p ∈ capCollarPatch false) (hu : p ∈ capCollarPatch true) :
    d (capInnerArg ⟨p, hl⟩) = c (capOuterArg ⟨p, hu⟩) := by
  have hρ : ‖(p.2 : ℂ)‖ = capCut p.1 := le_antisymm hl hu
  have hL : ‖(capInnerArg ⟨p, hl⟩ : ℂ)‖ = 1 := by
    change ‖(capCut p.1)⁻¹ • (p.2 : ℂ)‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (capCut_pos _).le), hρ,
      inv_mul_cancel₀ (capCut_pos _).ne']
  rw [← hrim _ hL]
  congr 1
  apply Subtype.ext
  change (capCut p.1)⁻¹ • (p.2 : ℂ) = capOuterRadius p • (‖(p.2 : ℂ)‖⁻¹ • (p.2 : ℂ))
  have hR : capOuterRadius p = 1 := by
    unfold capOuterRadius
    rw [hρ, sub_self, min_eq_left (sub_nonneg.mpr (capCut_bounds _).2), sub_zero]
  rw [hR, one_smul, hρ]

include hrim in
private theorem capCollar_compatible (i j : Bool) (p : unitInterval × UnitDisk)
    (hi : p ∈ capCollarPatch i) (hj : p ∈ capCollarPatch j) :
    capCollarPatchMap d c i ⟨p, hi⟩ = capCollarPatchMap d c j ⟨p, hj⟩ := by
  cases i <;> cases j
  · rfl
  · exact capCollar_agree d c hrim p hi hj
  · exact (capCollar_agree d c hrim p hj hi).symm
  · rfl

/-- Squeeze the old cap and insert a folded radial collar. The middle
circle evaluates to the original rim at every time, and the outer
part reads the actual inward coordinate at time one. -/
def capInwardCollarTrack : C(unitInterval × UnitDisk, X) :=
  ContinuousMap.liftClosedCover capCollarPatch (capCollarPatchMap d c)
    (capCollar_compatible d c hrim) capCollarPatch_cover capCollarPatch_closed (locallyFinite_of_finite _)

theorem capInwardCollar_initial (z : UnitDisk) : capInwardCollarTrack d c hrim (0,z) = d z := by
  have h : (0,z) ∈ capCollarPatch false := by
    change ‖(z : ℂ)‖ ≤ capCut 0
    simpa [capCut] using disk_norm_le z
  have he := ContinuousMap.liftClosedCover_coe (S := capCollarPatch) (φ := capCollarPatchMap d c)
    (hφ := capCollar_compatible d c hrim) (hcov := capCollarPatch_cover)
    (hclosed := capCollarPatch_closed) (hfinite := locallyFinite_of_finite _) (i := false) ⟨(0,z), h⟩
  change capInwardCollarTrack d c hrim (0,z) = d (capInnerArg ⟨(0,z),h⟩) at he
  rw [he]
  congr 1
  apply Subtype.ext
  change (capCut 0)⁻¹ • (z : ℂ) = z.val
  simp [capCut]

private theorem capInwardCollar_outer (t : unitInterval) (z : UnitDisk)
    (hz : 0 < ‖(z : ℂ)‖)
    (ht : 1 - ‖(z : ℂ)‖ ≤ ‖(z : ℂ)‖ - capCut t) :
    capInwardCollarTrack d c hrim (t,z) = c ⟨z.val, hz, disk_norm_le z⟩ := by
  have h : (t,z) ∈ capCollarPatch true := by
    change capCut t ≤ ‖(z : ℂ)‖
    linarith [disk_norm_le z]
  have he := ContinuousMap.liftClosedCover_coe (S := capCollarPatch) (φ := capCollarPatchMap d c)
    (hφ := capCollar_compatible d c hrim) (hcov := capCollarPatch_cover)
    (hclosed := capCollarPatch_closed) (hfinite := locallyFinite_of_finite _) (i := true) ⟨(t,z), h⟩
  change capInwardCollarTrack d c hrim (t,z) = c (capOuterArg ⟨(t,z),h⟩) at he
  rw [he]
  congr 1
  apply Subtype.ext
  have hr : capOuterRadius (t,z) = ‖(z : ℂ)‖ := by
    change 1 - min (‖(z : ℂ)‖ - capCut t) (1 - ‖(z : ℂ)‖) = _
    rw [min_eq_right ht]
    ring
  change capOuterRadius (t,z) • (‖(z : ℂ)‖⁻¹ • (z : ℂ)) = z.val
  rw [hr, smul_smul, mul_inv_cancel₀ hz.ne', one_smul]

theorem capInwardCollar_fixed_rim (t : unitInterval) (z : UnitDisk) (hz : ‖(z : ℂ)‖ = 1) :
    capInwardCollarTrack d c hrim (t,z) = d z := by
  have ht : 1 - ‖(z : ℂ)‖ ≤ ‖(z : ℂ)‖ - capCut t := by linarith [(capCut_bounds t).2]
  exact (capInwardCollar_outer d c hrim t z (by rw [hz]; exact one_pos) ht).trans (hrim z hz)

theorem capInwardCollar_terminal_read (z : UnitDisk) (hz : (7 : ℝ) / 8 ≤ ‖(z : ℂ)‖) :
    capInwardCollarTrack d c hrim (1,z) =
      c ⟨z.val, (by norm_num : (0 : ℝ) < 7 / 8).trans_le hz, disk_norm_le z⟩ := by
  refine capInwardCollar_outer d c hrim 1 z ((by norm_num : (0 : ℝ) < 7 / 8).trans_le hz) ?_
  have h : capCut 1 = 3 / 4 := by norm_num [capCut]
  linarith

end Poincare4D.Thm51Rows34
