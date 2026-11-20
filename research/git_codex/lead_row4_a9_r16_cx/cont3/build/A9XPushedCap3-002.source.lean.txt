import A9XCapJoin3
import A9XNativeStage

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff Manifold
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

def unfoldedCollarDomain : Set (ℝ × ℝ) := {p | -(1 / 7) ≤ p.2 ∧ p.2 ≤ 1 / 3}

private theorem unfolded_read_snd_lt (β : S1) (b : Bool) (p : ℝ × ℝ)
    (hp : p.2 ≤ 1 / 3) :
    ‖(A9A.unfoldedRoundingRead β (1 / 7) b p).2‖ < 4 / 3 := by
  have hv := inwardPositive_bounds (s := p.2) (by norm_num : (0 : ℝ) < 1 / 7)
  have hm : inwardPositive (1 / 7) p.2 ≤ 1 / 3 := hv.2.trans (max_le hp (by norm_num))
  have hn : 0 < 1 + inwardPositive (1 / 7) p.2 := by linarith
  have hρ : (3 : ℝ) / 4 ≤ (1 + inwardPositive (1 / 7) p.2)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 3 / 4) hn]
    linarith
  obtain ⟨hl,hu⟩ := A9A.unfoldR2_bounds hρ
  change ‖A9A.unfoldR2 (1 + inwardPositive (1 / 7) p.2)⁻¹ •
    ((compressionPhase β (roundingAngle b p.2 (inwardPositive (1 / 7) p.2))) : ℂ)‖ < _
  rw [norm_smul,Real.norm_of_nonneg (by linarith),
    mem_sphere_zero_iff_norm.mp (compressionPhase β _).property,mul_one]
  linarith

private theorem pushed_read_mem (β : S1) (b : Bool) (p : ℝ × ℝ)
    (hp : p.2 ≤ 1 / 3) {r : ℝ} (hr : 0 < r ∧ r ≤ 1) :
    A9A.pushedRoundingRead r β (1 / 7) b p ∈ row3InwardStrip := by
  have h := A9A.unfoldedRoundingRead_mem_strip β (by norm_num : (0 : ℝ) < 1 / 7) b p.1 hp
  change ‖r • (A9A.unfoldedRoundingRead β (1 / 7) b p).1‖ ≤ 1 ∧ _ ∧ _ ∧ _
  rw [norm_smul,Real.norm_of_nonneg hr.1.le]
  exact ⟨(mul_le_mul_of_nonneg_left h.1 hr.1.le).trans (by simpa using hr.2),
    h.2.1,smul_ne_zero hr.1.ne' h.2.2.1,h.2.2.2⟩

theorem pushed_unfolded_strict (β : S1) (b : Bool) (p : ℝ × ℝ)
    (hp : p.2 ≤ 1 / 3) {r : ℝ} (hr : 0 < r ∧ r < 1) :
    A9A.pushedRoundingRead r β (1 / 7) b p ∈ strictStrip := by
  have h := A9A.unfoldedRoundingRead_mem_strip β (by norm_num : (0 : ℝ) < 1 / 7) b p.1 hp
  change ‖r • (A9A.unfoldedRoundingRead β (1 / 7) b p).1‖ < 1 ∧ _ ∧ _ ∧ _
  rw [norm_smul,Real.norm_of_nonneg hr.1.le]
  exact ⟨(mul_le_mul_of_nonneg_left h.1 hr.1.le).trans_lt (by simpa using hr.2),
    unfolded_read_snd_lt β b p hp,smul_ne_zero hr.1.ne' h.2.2.1,h.2.2.2⟩

private def pushRadius (r : ℝ) (t : unitInterval) : ℝ := 1 - t.val + t.val * r

private theorem pushRadius_bounds {r : ℝ} (hr : 0 < r ∧ r < 1) (t : unitInterval) :
    0 < pushRadius r t ∧ pushRadius r t ≤ 1 := by
  have ht₀ := t.property.1
  have ht₁ := t.property.2
  exact ⟨by unfold pushRadius; nlinarith [mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr hr.2.le)],
    by unfold pushRadius; nlinarith [mul_nonneg ht₀ (sub_nonneg.mpr hr.2.le)]⟩

def unfoldedCollarPush {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1)
    (b : Bool) (r : ℝ) (hr : 0 < r ∧ r < 1) :
    C(unitInterval × unfoldedCollarDomain,Complement Q) := by
  let β := (R.compression a.1 a.2).phase
  let F := A9A.unfoldedRoundingRead β (1 / 7) b
  have hF : Continuous F := (A9A.unfoldedRoundingRead_smooth β (by norm_num) b).continuous
  have hR : Continuous (fun p : unitInterval × unfoldedCollarDomain => pushRadius r p.1) := by
    unfold pushRadius
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  have hP : Continuous (fun p : unitInterval × unfoldedCollarDomain =>
      A9A.pushedRoundingRead (pushRadius r p.1) β (1 / 7) b p.2.val) := by
    have hG := hF.comp (continuous_subtype_val.comp continuous_snd :
      Continuous (fun p : unitInterval × unfoldedCollarDomain => p.2.val))
    exact (hR.smul (continuous_fst.comp hG)).prodMk (continuous_snd.comp hG)
  exact (row3InwardStripMap Q a).comp ⟨fun p =>
    ⟨_,pushed_read_mem β b p.2.val p.2.property.2 (pushRadius_bounds hr p.1)⟩,
    hP.subtype_mk _⟩

theorem unfoldedCollarPush_initial {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1)
    (b : Bool) (r : ℝ) (hr : 0 < r ∧ r < 1) (p : unfoldedCollarDomain) :
    unfoldedCollarPush R a b r hr (0,p) =
      unfoldedAtOneSeventh R a (compressionMeridian (Circle.exp p.val.1) b p.val.2) := by
  obtain ⟨hm,he⟩ := A9A.row3UnfoldedRounded_meridian R a
    (by norm_num : (0 : ℝ) < 1 / 7) le_rfl b p.val.1 p.val.2 p.property.1 p.property.2
  rw [unfoldedAtOneSeventh,he]
  unfold unfoldedCollarPush
  change row3InwardStripMap Q a ⟨A9A.pushedRoundingRead (pushRadius r 0)
    (R.compression a.1 a.2).phase (1 / 7) b p.val,_⟩ = _
  apply congrArg (row3InwardStripMap Q a)
  apply Subtype.ext
  have hz : pushRadius r 0 = 1 := by simp [pushRadius]
  let F := A9A.unfoldedRoundingRead (R.compression a.1 a.2).phase (1 / 7) b p.val
  change (pushRadius r 0 • F.1,F.2) = F
  rw [hz,one_smul]

/-- The actual radial track through the complement ends in the strict native
chart, with rank two also at the inner join parameter (s=1/3). -/
theorem unfoldedCollarPush_native_regular {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1)
    (b : Bool) (r : ℝ) (hr : 0 < r ∧ r < 1) (p : unfoldedCollarDomain) :
    let F := A9A.pushedRoundingRead r (R.compression a.1 a.2).phase (1 / 7) b
    (unfoldedCollarPush R a b r hr (1,p)).val.val ∈ (strictNativeChart a).target ∧
      (strictNativeChart a).symm (unfoldedCollarPush R a b r hr (1,p)).val.val = F p.val ∧
      ContDiffAt ℝ ∞ F p.val ∧ Function.Injective (fderiv ℝ F p.val) := by
  let β := (R.compression a.1 a.2).phase
  let F := A9A.pushedRoundingRead r β (1 / 7) b
  let x : strictStrip := ⟨F p.val,pushed_unfolded_strict β b p.val p.property.2 hr⟩
  have he : (unfoldedCollarPush R a b r hr (1,p)).val.val = strictNative a x := by
    have h₁ : pushRadius r 1 = r := by simp [pushRadius]
    change (row3InwardStripMap Q a ⟨A9A.pushedRoundingRead (pushRadius r 1) β (1 / 7) b p.val,_⟩).val.val =
      (row3InwardStripMap Q a (inclusion strictStrip_inward x)).val.val
    apply congrArg (fun z => (row3InwardStripMap Q a z).val.val)
    apply Subtype.ext
    exact congrArg (fun d => A9A.pushedRoundingRead d β (1 / 7) b p.val) h₁
  have hm : strictNative a x ∈ (strictNativeChart a).target := by
    rw [← strictNativeChart_apply a x]
    apply (strictNativeChart a).map_source
    rw [strictNativeChart_source]
    exact x.property
  rw [he]
  exact ⟨hm,strictNativeChart_inverse a x,(A9A.pushedRoundingRead_smooth r β (by norm_num) b).contDiffAt,
    A9A.pushedRoundingRead_rank_two hr.1.ne' β (by norm_num) le_rfl b p.val.1 p.property.2⟩

abbrev UnfoldedCollarCircle :=
  S1 × Set.Icc (-(1 / 7) : ℝ) (1 / 3)

private def collarCircleRead (β : S1) (b : Bool) (r : ℝ)
    (p : unitInterval × UnfoldedCollarCircle) : FourSpace :=
  let s := p.2.2.val
  let v := inwardPositive (1 / 7) s
  let ρ := (1 + v)⁻¹
  (pushRadius r p.1 • (A9A.unfoldR1 ρ • (p.2.1 : ℂ)),
    A9A.unfoldR2 ρ • (compressionPhase β (roundingAngle b s v) : ℂ))

private def collarAngleLift (p : UnfoldedCollarCircle) : unfoldedCollarDomain :=
  ⟨(Complex.arg (p.1 : ℂ),p.2.val),p.2.property⟩

private theorem collarCircleRead_eq (β : S1) (b : Bool) (r : ℝ)
    (p : unitInterval × UnfoldedCollarCircle) :
    collarCircleRead β b r p =
      A9A.pushedRoundingRead (pushRadius r p.1) β (1 / 7) b (collarAngleLift p.2).val := by
  have he : (Circle.exp (Complex.arg (p.2.1 : ℂ)) : ℂ) = (p.2.1 : ℂ) :=
    congrArg Subtype.val (Circle.exp_arg (show Circle from p.2.1))
  change (pushRadius r p.1 • (A9A.unfoldR1 _ • (p.2.1 : ℂ)),_) =
    (pushRadius r p.1 • (A9A.unfoldR1 _ •
      (Circle.exp (Complex.arg (p.2.1 : ℂ)) : ℂ)),_)
  rw [he]
  rfl

/-- The inward collar track descends to the actual circle of meridians.
Its definition uses the circle coordinate directly at the angle seam. -/
def unfoldedCircleCollarPush {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1)
    (b : Bool) (r : ℝ) (hr : 0 < r ∧ r < 1) :
    C(unitInterval × UnfoldedCollarCircle,Complement Q) := by
  let β := (R.compression a.1 a.2).phase
  have hs : Continuous (fun p : unitInterval × UnfoldedCollarCircle => p.2.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  let v (p : unitInterval × UnfoldedCollarCircle) := inwardPositive (1 / 7) p.2.2.val
  have hv : Continuous v := (inwardPositive_smooth _).continuous.comp hs
  have hρ : Continuous (fun p => (1 + v p)⁻¹) :=
    (continuous_const.add hv).inv₀ (fun p => by
      have h := (inwardPositive_bounds (s := p.2.2.val) (by norm_num : (0 : ℝ) < 1 / 7)).1
      dsimp [v]
      linarith)
  have hA : Continuous (fun p => roundingAngle b p.2.2.val (v p)) := by
    unfold roundingAngle
    exact continuous_const.mul ((hs.sub hv).div_const _)
  have hR : Continuous (fun p : unitInterval × UnfoldedCollarCircle => pushRadius r p.1) := by
    unfold pushRadius
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  have hw : Continuous (fun p => (compressionPhase β (roundingAngle b p.2.2.val (v p)) : ℂ)) := by
    change Continuous (fun p => (β : ℂ) * (Circle.exp
      (2 * Real.pi * roundingAngle b p.2.2.val (v p)) : ℂ))
    exact continuous_const.mul (continuous_subtype_val.comp (Circle.exp.continuous.comp
      (continuous_const.mul hA)))
  have hF : Continuous (collarCircleRead β b r) :=
    (hR.smul ((A9A.unfoldR1_smooth.continuous.comp hρ).smul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))).prodMk
      ((A9A.unfoldR2_smooth.continuous.comp hρ).smul hw)
  have hMem (p : unitInterval × UnfoldedCollarCircle) : collarCircleRead β b r p ∈ row3InwardStrip := by
    rw [collarCircleRead_eq]
    exact pushed_read_mem β b (collarAngleLift p.2).val p.2.2.property.2
      (pushRadius_bounds hr p.1)
  exact (row3InwardStripMap Q a).comp ⟨fun p => ⟨_,hMem p⟩,hF.subtype_mk hMem⟩

theorem unfoldedCircleCollarPush_angle {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1)
    (b : Bool) (r : ℝ) (hr : 0 < r ∧ r < 1) (t : unitInterval) (p : UnfoldedCollarCircle) :
    unfoldedCircleCollarPush R a b r hr (t,p) =
      unfoldedCollarPush R a b r hr (t,collarAngleLift p) := by
  change row3InwardStripMap Q a ⟨collarCircleRead (R.compression a.1 a.2).phase b r (t,p),_⟩ =
    row3InwardStripMap Q a ⟨A9A.pushedRoundingRead (pushRadius r t)
      (R.compression a.1 a.2).phase (1 / 7) b (collarAngleLift p).val,_⟩
  exact congrArg (row3InwardStripMap Q a) (Subtype.ext (collarCircleRead_eq _ b r (t,p)))

theorem unfoldedCircleCollarPush_initial {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1)
    (b : Bool) (r : ℝ) (hr : 0 < r ∧ r < 1) (p : UnfoldedCollarCircle) :
    unfoldedCircleCollarPush R a b r hr (0,p) =
      unfoldedAtOneSeventh R a (compressionMeridian p.1 b p.2.val) := by
  rw [unfoldedCircleCollarPush_angle,unfoldedCollarPush_initial]
  have he : Circle.exp (Complex.arg (p.1 : ℂ)) = p.1 := Circle.exp_arg (show Circle from p.1)
  change unfoldedAtOneSeventh R a (compressionMeridian (Circle.exp (Complex.arg (p.1 : ℂ))) b p.2.val)
    = _
  rw [he]

theorem unfoldedCircleCollarPush_target {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1)
    (b : Bool) (r : ℝ) (hr : 0 < r ∧ r < 1) (p : UnfoldedCollarCircle) :
    (unfoldedCircleCollarPush R a b r hr (1,p)).val.val ∈ (strictNativeChart a).target := by
  rw [unfoldedCircleCollarPush_angle]
  exact (unfoldedCollarPush_native_regular R a b r hr (collarAngleLift p)).1

end Poincare4D.A9X
