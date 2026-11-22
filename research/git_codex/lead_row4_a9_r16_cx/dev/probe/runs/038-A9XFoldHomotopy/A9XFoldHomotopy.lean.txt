import A9XFoldProfile
import A9XCapRead

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.A9X
open Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

def foldWidth : ℝ := 1 / 16

theorem foldWidth_pos : 0 < foldWidth := by norm_num [foldWidth]

theorem foldWidth_le : foldWidth ≤ 1 / 7 := by norm_num [foldWidth]

def sourceRadius (p : CylinderSphere) : ℝ := ‖(p.val.1 : ℂ)‖

theorem sourceRadius_continuous : Continuous sourceRadius :=
  (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm

def foldAnnulus : Set CylinderSphere := sourceRadius ⁻¹' Icc (13 / 16) (15 / 16)

def foldExterior : Set CylinderSphere :=
  sourceRadius ⁻¹' (Iic (13 / 16) ∪ Ici (15 / 16))

theorem foldAnnulus_exterior {p : CylinderSphere} (hp : p ∈ foldAnnulus) :
    p ∈ compressionExterior foldWidth := by
  change _ ≤ sourceRadius p ∧ sourceRadius p ≤ _ at hp
  have hrad : (1 : ℝ) / 2 < sourceRadius p := by linarith [hp.1]
  have hmid : (16 : ℝ) / 15 ≤ (sourceRadius p)⁻¹ := by
    have h := inv_anti₀ (by linarith : 0 < sourceRadius p) hp.2
    norm_num at h ⊢
    exact h
  have hmax : (sourceRadius p)⁻¹ ≤ 2 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hrad.le
    norm_num at h
    exact h
  have hs : sourceRadius p ≠ 1 := by linarith [hp.2]
  have hcap : p.val.2 = 0 ∨ p.val.2 = 1 := p.property.resolve_left hs
  intro b
  change foldWidth ≤ |(max (sourceRadius p) (1 / 2))⁻¹ - 1 - 2 * compressionHeight b p|
  rw [max_eq_left hrad.le]
  rcases compressionHeight_cap b p hcap with h | h
  · rw [h, mul_zero, sub_zero, abs_of_nonneg (by linarith)]
    unfold foldWidth
    linarith
  · rw [h, mul_one, abs_of_nonpos (by linarith)]
    unfold foldWidth
    linarith

def foldCoordinates (β : S1) (t : unitInterval) (z : ℂ) : ℂ × ℂ :=
  (unfoldRadius t ‖z‖ • (‖z‖⁻¹ • z), (β : ℂ) * (Circle.exp (unfoldAngle t ‖z‖) : ℂ))

theorem foldCoordinates_norm {z : ℂ} (hz : z ≠ 0) (β : S1) (t : unitInterval)
    (h : ‖z‖ ∈ Icc (13 / 16 : ℝ) (15 / 16)) :
    ‖(foldCoordinates β t z).1‖ = unfoldRadius t ‖z‖ ∧
      ‖(foldCoordinates β t z).2‖ = 1 := by
  have h₁ := (unfoldRadius_bounds t.property h).1
  have hp := norm_pos_iff.mpr hz
  constructor
  · change ‖unfoldRadius t ‖z‖ • (‖z‖⁻¹ • z)‖ = _
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne', mul_one]
  · change ‖(β : ℂ) * (Circle.exp _ : ℂ)‖ = _
    rw [norm_mul, mem_sphere_zero_iff_norm.mp β.property,
      mem_sphere_zero_iff_norm.mp (Circle.exp _).property, one_mul]

theorem foldCoordinates_mem (β : S1) (t : unitInterval) (z : ℂ)
    (h : ‖z‖ ∈ Icc (13 / 16 : ℝ) (15 / 16)) : foldCoordinates β t z ∈ row3InwardStrip := by
  have hp : 0 < ‖z‖ := (by norm_num : (0 : ℝ) < 13 / 16).trans_le h.1
  obtain ⟨h₁,h₂⟩ := foldCoordinates_norm (norm_pos_iff.mp hp) β t h
  have hb := unfoldRadius_bounds t.property h
  refine ⟨h₁.le.trans (hb.2.trans (by norm_num)), h₂.le.trans (by norm_num), ?_, ?_⟩
  · exact norm_pos_iff.mp (by rw [h₁]; exact (by norm_num : (0 : ℝ) < 7 / 8).trans_le hb.1)
  · exact norm_pos_iff.mp (by rw [h₂]; exact one_pos)

variable {Q : LevelTree}
  (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1)

def baseRounded : C(CylinderSphere, Complement Q) :=
  row3InwardRounded R a foldWidth_pos foldWidth_le

private def patch : Bool → Set (unitInterval × CylinderSphere)
  | false => Prod.snd ⁻¹' foldExterior
  | true => Prod.snd ⁻¹' foldAnnulus

private theorem patch_closed (b : Bool) : IsClosed (patch b) := by
  cases b
  · exact ((isClosed_Iic.union isClosed_Ici).preimage sourceRadius_continuous).preimage continuous_snd
  · exact (isClosed_Icc.preimage sourceRadius_continuous).preimage continuous_snd

private theorem patch_cover : ⋃ b, patch b = univ := by
  apply eq_univ_of_forall
  intro p
  by_cases h : sourceRadius p.2 ∈ Icc (13 / 16 : ℝ) (15 / 16)
  · exact mem_iUnion.mpr ⟨true,h⟩
  · refine mem_iUnion.mpr ⟨false,?_⟩
    change sourceRadius p.2 ≤ 13 / 16 ∨ 15 / 16 ≤ sourceRadius p.2
    by_contra! he
    exact h ⟨he.1.le,he.2.le⟩

private def patchCoords (p : patch true) : row3InwardStrip :=
  ⟨foldCoordinates (R.compression a.1 a.2).phase p.val.1 (p.val.2.val.1 : ℂ),
    foldCoordinates_mem _ _ _ p.property⟩

private theorem patchCoords_continuous : Continuous (patchCoords R a) := by
  let z : patch true → ℂ := fun p => (p.val.2.val.1 : ℂ)
  have hz : Continuous z := continuous_subtype_val.comp (continuous_fst.comp
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
  have ht : Continuous (fun p : patch true => (p.val.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hn (p : patch true) : ‖z p‖ ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 13 / 16).trans_le p.property.1).ne'
  change Continuous (fun p : patch true => (⟨foldCoordinates (R.compression a.1 a.2).phase
    p.val.1 (z p), _⟩ : row3InwardStrip))
  apply Continuous.subtype_mk
  have he : Continuous (fun x : ℝ => (Circle.exp x : ℂ)) := by
    simp only [Circle.coe_exp]
    exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  exact ((unfoldRadius_continuous.comp (ht.prodMk hz.norm)).smul
    ((hz.norm.inv₀ hn).smul hz)).prodMk (continuous_const.mul
    (he.comp
      (unfoldAngle_continuous.comp (ht.prodMk hz.norm))))

private def patchMap : ∀ b, C(patch b, Complement Q)
  | false => ⟨fun p => baseRounded R a p.val.2,
      (baseRounded R a).continuous.comp (continuous_snd.comp continuous_subtype_val)⟩
  | true => (row3InwardStripMap Q a).comp ⟨patchCoords R a, patchCoords_continuous R a⟩

private theorem patch_original (p : unitInterval × CylinderSphere) (hp : p ∈ patch true)
    (ht : (p.1 : ℝ) * foldBump (sourceRadius p.2) = 0) :
    patchMap R a true ⟨p,hp⟩ = baseRounded R a p.2 := by
  have hr : ‖(p.2.val.1 : ℂ)‖ ∈ Icc (13 / 16 : ℝ) (15 / 16) := hp
  have h := p.2.property.resolve_left (ne_of_lt (hr.2.trans_lt (by norm_num)))
  have hread : baseRounded R a p.2 = (row3CollaredCompression R a).cap p.2.val.1 := by
    exact (row3InwardRoundingTrack_exterior R a foldWidth_pos foldWidth_le 1
      (foldAnnulus_exterior hp)).trans (compressionSphere_cap _ _ h)
  rw [hread, cap_outer_read R a _ ((by norm_num : (3 : ℝ) / 4 ≤ 13 / 16).trans hr.1)]
  change row3InwardStripMap Q a (patchCoords R a ⟨p,hp⟩) = row3InwardStripMap Q a _
  congr 1
  apply Subtype.ext
  change foldCoordinates (R.compression a.1 a.2).phase p.1 (p.2.val.1 : ℂ) = _
  simp only [sourceRadius] at ht
  simp [foldCoordinates, unfoldRadius, unfoldAngle, ht, foldedRadius]

private theorem patch_agrees (i j : Bool) (p : unitInterval × CylinderSphere)
    (hi : p ∈ patch i) (hj : p ∈ patch j) :
    patchMap R a i ⟨p,hi⟩ = patchMap R a j ⟨p,hj⟩ := by
  have he : ∀ (hl : p ∈ patch false) (hr : p ∈ patch true),
      patchMap R a true ⟨p,hr⟩ = baseRounded R a p.2 := by
    intro hl hr
    exact patch_original R a p hr (by rw [foldBump_zero hl, mul_zero])
  cases i <;> cases j
  · rfl
  · exact (he hi hj).symm
  · exact he hj hi
  · rfl

def foldTrack : C(unitInterval × CylinderSphere, Complement Q) :=
  ContinuousMap.liftClosedCover patch (patchMap R a) (patch_agrees R a)
    patch_cover patch_closed (locallyFinite_of_finite _)

theorem foldTrack_annulus (t : unitInterval) (p : CylinderSphere) (hp : p ∈ foldAnnulus) :
    foldTrack R a (t,p) = row3InwardStripMap Q a
      ⟨foldCoordinates (R.compression a.1 a.2).phase t (p.val.1 : ℂ),
        foldCoordinates_mem _ _ _ hp⟩ :=
  ContinuousMap.liftClosedCover_coe (i := true) ⟨(t,p),hp⟩

theorem foldTrack_exterior (t : unitInterval) (p : CylinderSphere) (hp : p ∈ foldExterior) :
    foldTrack R a (t,p) = baseRounded R a p :=
  ContinuousMap.liftClosedCover_coe (i := false) ⟨(t,p),hp⟩

def foldRepaired : C(CylinderSphere, Complement Q) :=
  (foldTrack R a).comp ⟨fun p => (1,p), continuous_const.prodMk continuous_id⟩

theorem foldTrack_initial (p : CylinderSphere) : foldTrack R a (0,p) = baseRounded R a p := by
  obtain ⟨b,hb⟩ := mem_iUnion.mp (patch_cover.symm ▸ (mem_univ (0,p)))
  cases b
  · exact foldTrack_exterior R a 0 p hb
  · exact (ContinuousMap.liftClosedCover_coe (i := true) ⟨(0,p),hb⟩).trans
      (patch_original R a (0,p) hb (by simp))

def foldHomotopy : (baseRounded R a).HomotopyRel (foldRepaired R a) foldExterior where
  toHomotopy := {
    toContinuousMap := foldTrack R a
    map_zero_left := foldTrack_initial R a
    map_one_left := fun _ => rfl }
  prop' := foldTrack_exterior R a

theorem side_in_foldExterior {p : CylinderSphere} (hp : p ∈ TorusCompression.piece true) :
    p ∈ foldExterior := by
  change sourceRadius p = 1 at hp
  exact Or.inr (by rw [hp]; norm_num)

def foldFromOriginal : ((R.compression a.1 a.2).sphere).HomotopyRel
    (foldRepaired R a) (TorusCompression.piece true) :=
  (row3InwardRoundedFromOriginal R a foldWidth_pos foldWidth_le).trans {
    toHomotopy := (foldHomotopy R a).toHomotopy
    prop' := fun t p hp => foldTrack_exterior R a t p (side_in_foldExterior hp) }

theorem foldFromOriginal_homotopic :
    ((R.compression a.1 a.2).sphere).Homotopic (foldRepaired R a) :=
  ⟨(foldFromOriginal R a).toHomotopy⟩

end Poincare4D.A9X
