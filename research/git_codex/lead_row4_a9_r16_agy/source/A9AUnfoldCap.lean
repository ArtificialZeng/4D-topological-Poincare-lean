import A9AUnfoldRead

/-! # A9AUnfoldCap: Fold-free smooth cap collar and boundary-fixed homotopy (T2, part 3a) -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.A9A
open Set Metric Topology
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

private def sqCut (t : unitInterval) : ℝ := 1 - (t : ℝ) / 4
private theorem sqCut_bounds (t : unitInterval) : 3 / 4 ≤ sqCut t ∧ sqCut t ≤ 1 := by
  have := unitInterval.nonneg t; have := unitInterval.le_one t; unfold sqCut; constructor <;> linarith
private theorem sqCut_pos (t : unitInterval) : 0 < sqCut t := by linarith [(sqCut_bounds t).1]
private theorem sqCut_cont : Continuous sqCut := continuous_const.sub (continuous_subtype_val.div_const _)
private theorem unitDisk_norm_le (z : UnitDisk) : ‖(z : ℂ)‖ ≤ 1 := by
  simpa only [mem_closedBall, dist_zero_right] using z.property

private def sqPatch : Bool → Set (unitInterval × UnitDisk)
  | false => {p | ‖(p.2 : ℂ)‖ ≤ sqCut p.1}
  | true => {p | sqCut p.1 ≤ ‖(p.2 : ℂ)‖}

private theorem sqPatch_closed (b : Bool) : IsClosed (sqPatch b) := by
  have hn : Continuous (fun p : unitInterval × UnitDisk => ‖(p.2 : ℂ)‖) :=
    (continuous_subtype_val.comp continuous_snd).norm
  cases b
  · exact isClosed_le hn (sqCut_cont.comp continuous_fst)
  · exact isClosed_le (sqCut_cont.comp continuous_fst) hn

private theorem sqPatch_cover : ⋃ b, sqPatch b = univ := by
  apply eq_univ_of_forall; intro p
  rcases le_total ‖(p.2 : ℂ)‖ (sqCut p.1) with h | h
  · exact mem_iUnion.mpr ⟨false, h⟩
  · exact mem_iUnion.mpr ⟨true, h⟩

private def sqInner (p : sqPatch false) : UnitDisk :=
  ⟨(sqCut p.val.1)⁻¹ • (p.val.2 : ℂ), by
    rw [mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (sqCut_pos _).le)]
    exact (inv_mul_le_iff₀ (sqCut_pos _)).mpr (by rw [mul_one]; exact p.property)⟩

private def sqOuter (p : sqPatch true) : UnitDisk :=
  ⟨‖(p.val.2 : ℂ)‖⁻¹ • (p.val.2 : ℂ), by
    have hρ : 0 < ‖(p.val.2 : ℂ)‖ := (sqCut_pos _).trans_le p.property
    rw [mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), inv_mul_cancel₀ hρ.ne']⟩

private theorem sqInner_cont : Continuous sqInner :=
  (((sqCut_cont.comp (continuous_fst.comp continuous_subtype_val)).inv₀
    fun p => (sqCut_pos p.val.1).ne').smul
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

private theorem sqOuter_cont : Continuous sqOuter := by
  have hz : Continuous (fun p : sqPatch true => (p.val.2 : ℂ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  exact ((hz.norm.inv₀ fun p => ((sqCut_pos p.val.1).trans_le p.property).ne').smul hz).subtype_mk _

private def sqPatchMap {X : Type*} [TopologicalSpace X] (d : C(UnitDisk, X)) :
    ∀ b : Bool, C(sqPatch b, X)
  | false => d.comp ⟨sqInner, sqInner_cont⟩
  | true => d.comp ⟨sqOuter, sqOuter_cont⟩

/-- Step 1: squeeze `d` onto `‖z‖ ≤ 3/4` with a constant-rim collar on `3/4 ≤ ‖z‖ ≤ 1`. -/
private def squeezeTrack {X : Type*} [TopologicalSpace X] (d : C(UnitDisk, X)) :
    C(unitInterval × UnitDisk, X) :=
  ContinuousMap.liftClosedCover sqPatch (sqPatchMap d)
    (fun i j p hi hj => by
      cases i <;> cases j
      · rfl
      · change d (sqInner ⟨p, hi⟩) = d (sqOuter ⟨p, hj⟩)
        have hρ : ‖(p.2 : ℂ)‖ = sqCut p.1 := le_antisymm hi hj
        congr 1; apply Subtype.ext; change (sqCut p.1)⁻¹ • (p.2 : ℂ) = ‖(p.2 : ℂ)‖⁻¹ • (p.2 : ℂ)
        rw [hρ]
      · change d (sqOuter ⟨p, hi⟩) = d (sqInner ⟨p, hj⟩)
        have hρ : ‖(p.2 : ℂ)‖ = sqCut p.1 := le_antisymm hj hi
        congr 1; apply Subtype.ext; change ‖(p.2 : ℂ)‖⁻¹ • (p.2 : ℂ) = (sqCut p.1)⁻¹ • (p.2 : ℂ)
        rw [hρ]
      · rfl)
    sqPatch_cover sqPatch_closed (locallyFinite_of_finite _)

private theorem squeezeTrack_initial {X : Type*} [TopologicalSpace X] (d : C(UnitDisk, X))
    (z : UnitDisk) : squeezeTrack d (0, z) = d z := by
  have h : ((0 : unitInterval), z) ∈ sqPatch false := by
    change ‖(z : ℂ)‖ ≤ 1 - (0 : ℝ) / 4; simpa using unitDisk_norm_le z
  refine (ContinuousMap.liftClosedCover_coe (S := sqPatch) (φ := sqPatchMap d)
    (i := false) ⟨((0 : unitInterval), z), h⟩).trans ?_
  change d (sqInner ⟨((0 : unitInterval), z), h⟩) = d z
  congr 1; apply Subtype.ext; change (sqCut 0)⁻¹ • (z : ℂ) = _; simp [sqCut]

private theorem squeezeTrack_fixed_rim {X : Type*} [TopologicalSpace X] (d : C(UnitDisk, X))
    (t : unitInterval) (z : UnitDisk) (hz : ‖(z : ℂ)‖ = 1) : squeezeTrack d (t, z) = d z := by
  have h : (t, z) ∈ sqPatch true := by change sqCut t ≤ ‖(z : ℂ)‖; rw [hz]; exact (sqCut_bounds t).2
  refine (ContinuousMap.liftClosedCover_coe (S := sqPatch) (φ := sqPatchMap d)
    (i := true) ⟨(t, z), h⟩).trans ?_
  change d (sqOuter ⟨(t, z), h⟩) = d z
  congr 1; apply Subtype.ext; change ‖(z : ℂ)‖⁻¹ • (z : ℂ) = _; rw [hz, inv_one, one_smul]

private theorem squeezeTrack_outer_one {X : Type*} [TopologicalSpace X] (d : C(UnitDisk, X))
    (z : UnitDisk) (hlo : 3 / 4 ≤ ‖(z : ℂ)‖) :
    squeezeTrack d (1, z) = d (sqOuter ⟨(1, z), by change 1 - (1 : ℝ) / 4 ≤ _; linarith⟩) :=
  ContinuousMap.liftClosedCover_coe (S := sqPatch) (φ := sqPatchMap d)
    (i := true) ⟨(1, z), by change 1 - (1 : ℝ) / 4 ≤ _; linarith⟩

/-- Step 2: linearly deform the constant collar `(1, 1)` on `3/4 ≤ ‖z‖ ≤ 1` into
`(unfoldR1 ‖z‖, unfoldR2 ‖z‖)` inside `row3InwardStrip`, fixing `‖z‖ ≤ 3/4` and `‖z‖ = 1`. -/
private def collarPatch : Bool → Set (unitInterval × UnitDisk)
  | false => {p | ‖(p.2 : ℂ)‖ ≤ 3 / 4}
  | true => {p | 3 / 4 ≤ ‖(p.2 : ℂ)‖}

private theorem collarPatch_closed (b : Bool) : IsClosed (collarPatch b) := by
  have hn : Continuous (fun p : unitInterval × UnitDisk => ‖(p.2 : ℂ)‖) :=
    (continuous_subtype_val.comp continuous_snd).norm
  cases b
  · exact isClosed_le hn continuous_const
  · exact isClosed_le continuous_const hn

private theorem collarPatch_cover : ⋃ b, collarPatch b = univ := by
  apply eq_univ_of_forall; intro p
  rcases le_total ‖(p.2 : ℂ)‖ (3 / 4) with h | h
  · exact mem_iUnion.mpr ⟨false, h⟩
  · exact mem_iUnion.mpr ⟨true, h⟩

private def collarCoords (β : S1) (p : collarPatch true) : ℂ × ℂ :=
  let t : ℝ := p.val.1
  let ρ : ℝ := ‖(p.val.2 : ℂ)‖
  (((1 - t) * 1 + t * unfoldR1 ρ) • (ρ⁻¹ • (p.val.2 : ℂ)),
   ((1 - t) * 1 + t * unfoldR2 ρ) • (β : ℂ))

private theorem collarCoords_mem (β : S1) (p : collarPatch true) :
    collarCoords β p ∈ row3InwardStrip := by
  have hlo : 3 / 4 ≤ ‖(p.val.2 : ℂ)‖ := p.property
  have hhi : ‖(p.val.2 : ℂ)‖ ≤ 1 := unitDisk_norm_le p.val.2
  have hρpos : 0 < ‖(p.val.2 : ℂ)‖ := by linarith
  have ht0 := unitInterval.nonneg p.val.1
  have ht1 : 0 ≤ 1 - (p.val.1 : ℝ) := sub_nonneg.mpr (unitInterval.le_one p.val.1)
  have h1 := unfoldR1_bounds hlo hhi
  have h2 := unfoldR2_bounds hlo
  set r1 := (1 - (p.val.1 : ℝ)) * 1 + (p.val.1 : ℝ) * unfoldR1 ‖(p.val.2 : ℂ)‖
  set r2 := (1 - (p.val.1 : ℝ)) * 1 + (p.val.1 : ℝ) * unfoldR2 ‖(p.val.2 : ℂ)‖
  have hr1p : 0 < r1 := by nlinarith
  have hr1l : r1 ≤ 1 := by nlinarith
  have hr2p : 0 < r2 := by nlinarith
  have hr2l : r2 ≤ 4 / 3 := by nlinarith
  have hβ := mem_sphere_zero_iff_norm.mp β.property
  have hu : ‖‖(p.val.2 : ℂ)‖⁻¹ • (p.val.2 : ℂ)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρpos.le), inv_mul_cancel₀ hρpos.ne']
  change ‖r1 • (‖(p.val.2 : ℂ)‖⁻¹ • (p.val.2 : ℂ))‖ ≤ 1 ∧ ‖r2 • (β : ℂ)‖ ≤ 4 / 3 ∧
    r1 • (‖(p.val.2 : ℂ)‖⁻¹ • (p.val.2 : ℂ)) ≠ 0 ∧ r2 • (β : ℂ) ≠ 0
  refine ⟨?_, ?_, smul_ne_zero hr1p.ne' (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)),
    smul_ne_zero hr2p.ne' (norm_ne_zero_iff.mp (by rw [hβ]; exact one_ne_zero))⟩
  · rw [norm_smul, Real.norm_of_nonneg hr1p.le, hu, mul_one]; exact hr1l
  · rw [norm_smul, Real.norm_of_nonneg hr2p.le, hβ, mul_one]; exact hr2l

private theorem collarCoords_cont (β : S1) : Continuous (collarCoords β) := by
  have ht : Continuous (fun p : collarPatch true => (p.val.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hz : Continuous (fun p : collarPatch true => (p.val.2 : ℂ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have hρ := hz.norm
  have hr1 : Continuous (fun p : collarPatch true =>
      (1 - (p.val.1 : ℝ)) * 1 + (p.val.1 : ℝ) * unfoldR1 ‖(p.val.2 : ℂ)‖) :=
    ((continuous_const.sub ht).mul continuous_const).add (ht.mul (unfoldR1_smooth.continuous.comp hρ))
  have hr2 : Continuous (fun p : collarPatch true =>
      (1 - (p.val.1 : ℝ)) * 1 + (p.val.1 : ℝ) * unfoldR2 ‖(p.val.2 : ℂ)‖) :=
    ((continuous_const.sub ht).mul continuous_const).add (ht.mul (unfoldR2_smooth.continuous.comp hρ))
  have hu := (hρ.inv₀ fun p => ne_of_gt (by have hlo : 3 / 4 ≤ ‖(p.val.2 : ℂ)‖ := p.property; linarith)).smul hz
  exact (hr1.smul hu).prodMk (hr2.smul continuous_const)

variable {Q : LevelTree} (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1)

private def collarPatchMap : ∀ b : Bool, C(collarPatch b, Complement Q)
  | false => (squeezeTrack (R.compression a.1 a.2).cap).comp
      ⟨fun p => (1, p.val.2), continuous_const.prodMk (continuous_snd.comp continuous_subtype_val)⟩
  | true => (row3InwardStripMap Q a).comp
      ⟨fun p => ⟨collarCoords (R.compression a.1 a.2).phase p, collarCoords_mem _ p⟩,
        (collarCoords_cont _).subtype_mk _⟩

private def deformCollarTrack : C(unitInterval × UnitDisk, Complement Q) :=
  ContinuousMap.liftClosedCover collarPatch (collarPatchMap R a)
    (fun i j p hi hj => by
      have hagree (hl : p ∈ collarPatch false) (hu : p ∈ collarPatch true) :
          squeezeTrack (R.compression a.1 a.2).cap (1, p.2) =
            row3InwardStripMap Q a ⟨collarCoords (R.compression a.1 a.2).phase ⟨p, hu⟩, collarCoords_mem _ ⟨p, hu⟩⟩ := by
        have hρ : ‖(p.2 : ℂ)‖ = 3 / 4 := le_antisymm hl hu
        rw [squeezeTrack_outer_one _ p.2 hu]
        let u : S1 := ⟨‖(p.2 : ℂ)‖⁻¹ • (p.2 : ℂ), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
            inv_mul_cancel₀ (by linarith)]⟩
        have hsq : sqOuter ⟨(1, p.2), by change 1 - (1 : ℝ) / 4 ≤ _; linarith⟩ = rim u := Subtype.ext rfl
        rw [hsq, (R.compression a.1 a.2).cap_boundary u, ← row3InwardStrip_torus_read R a u]
        apply congrArg (row3InwardStripMap Q a); apply Subtype.ext
        unfold collarCoords row3StripTorusPoint; dsimp only [u]
        rw [hρ, unfoldR1_inner, unfoldR2_inner]
        apply Prod.ext <;> (simp only [mul_one, sub_add_cancel, one_smul])
      cases i <;> cases j
      · rfl
      · exact hagree hi hj
      · exact (hagree hj hi).symm
      · rfl)
    collarPatch_cover collarPatch_closed (locallyFinite_of_finite _)

private theorem deformCollarTrack_inner (p : unitInterval × UnitDisk) (h : p ∈ collarPatch false) :
    deformCollarTrack R a p = squeezeTrack (R.compression a.1 a.2).cap (1, p.2) :=
  ContinuousMap.liftClosedCover_coe (S := collarPatch) (φ := collarPatchMap R a) (i := false) ⟨p, h⟩

private theorem deformCollarTrack_outer (p : unitInterval × UnitDisk) (h : p ∈ collarPatch true) :
    deformCollarTrack R a p =
      row3InwardStripMap Q a ⟨collarCoords (R.compression a.1 a.2).phase ⟨p, h⟩, collarCoords_mem _ ⟨p, h⟩⟩ :=
  ContinuousMap.liftClosedCover_coe (S := collarPatch) (φ := collarPatchMap R a) (i := true) ⟨p, h⟩

/-- The fold-free collared compression, preserving the original torus and phase mark. -/
def row3UnfoldedCollared : TorusCompression (R.torus a.1 a.2) where
  phase := (R.compression a.1 a.2).phase
  cap := (deformCollarTrack R a).comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩
  cap_boundary u := by
    have hz : 3 / 4 ≤ ‖(rim u : ℂ)‖ := by
      change 3 / 4 ≤ ‖(u : ℂ)‖; rw [mem_sphere_zero_iff_norm.mp u.property]; norm_num
    refine (deformCollarTrack_outer R a (1, rim u) hz).trans ?_
    rw [← row3InwardStrip_torus_read R a u]
    apply congrArg (row3InwardStripMap Q a); apply Subtype.ext
    have hu := mem_sphere_zero_iff_norm.mp u.property
    unfold collarCoords row3StripTorusPoint; dsimp only [rim]
    rw [hu, inv_one, one_smul, unfoldR1_outer (by norm_num), unfoldR2_outer (by norm_num)]
    simp

theorem row3UnfoldedCollared_collar_read (z : UnitDisk) (hlo : 3 / 4 ≤ ‖(z : ℂ)‖) :
    ∃ hm : (unfoldR1 ‖(z : ℂ)‖ • (‖(z : ℂ)‖⁻¹ • (z : ℂ)),
        unfoldR2 ‖(z : ℂ)‖ • ((R.compression a.1 a.2).phase : ℂ)) ∈ row3InwardStrip,
      (row3UnfoldedCollared R a).cap z = row3InwardStripMap Q a ⟨_, hm⟩ := by
  have hm := collarCoords_mem (R.compression a.1 a.2).phase ⟨(1, z), hlo⟩
  have heq : collarCoords (R.compression a.1 a.2).phase ⟨(1, z), hlo⟩ =
      (unfoldR1 ‖(z : ℂ)‖ • (‖(z : ℂ)‖⁻¹ • (z : ℂ)),
       unfoldR2 ‖(z : ℂ)‖ • ((R.compression a.1 a.2).phase : ℂ)) := by
    unfold collarCoords; simp
  refine ⟨heq ▸ hm, (deformCollarTrack_outer R a (1, z) hlo).trans ?_⟩
  apply congrArg (row3InwardStripMap Q a); exact Subtype.ext heq

theorem row3UnfoldedCollared_outer_read (z : UnitDisk) (h78 : 7 / 8 ≤ ‖(z : ℂ)‖) :
    (row3UnfoldedCollared R a).cap z = row3InwardCapRead R a
      ⟨z.val, (by norm_num : (0 : ℝ) < 7 / 8).trans_le h78, unitDisk_norm_le z⟩ := by
  obtain ⟨hm, heq⟩ := row3UnfoldedCollared_collar_read R a z (by linarith)
  refine heq.trans ?_
  apply congrArg (row3InwardStripMap Q a); apply Subtype.ext
  change (unfoldR1 ‖(z : ℂ)‖ • (‖(z : ℂ)‖⁻¹ • (z : ℂ)),
    unfoldR2 ‖(z : ℂ)‖ • ((R.compression a.1 a.2).phase : ℂ)) =
    ((z : ℂ), ((R.compression a.1 a.2).phase : ℂ))
  have hpos : 0 < ‖(z : ℂ)‖ := by linarith
  rw [unfoldR1_outer h78, unfoldR2_outer h78, one_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- Relative homotopy of the cap from `(R.compression a.1 a.2).cap` to
`(row3UnfoldedCollared R a).cap`, fixing the entire unit boundary circle pointwise. -/
def row3UnfoldedCapHomotopy :
    (R.compression a.1 a.2).cap.HomotopyRel (row3UnfoldedCollared R a).cap
      {z : UnitDisk | ‖(z : ℂ)‖ = 1} := by
  let H1 : (R.compression a.1 a.2).cap.HomotopyRel
      ((squeezeTrack (R.compression a.1 a.2).cap).comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩)
      {z : UnitDisk | ‖(z : ℂ)‖ = 1} :=
    { toContinuousMap := squeezeTrack (R.compression a.1 a.2).cap
      map_zero_left := squeezeTrack_initial _
      map_one_left := fun _ => rfl
      prop' := fun t z hz => squeezeTrack_fixed_rim _ t z hz }
  let H2 : ((squeezeTrack (R.compression a.1 a.2).cap).comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩).HomotopyRel
      (row3UnfoldedCollared R a).cap {z : UnitDisk | ‖(z : ℂ)‖ = 1} :=
    { toContinuousMap := deformCollarTrack R a
      map_zero_left := fun z => by
        change deformCollarTrack R a (0, z) = squeezeTrack (R.compression a.1 a.2).cap (1, z)
        by_cases h : ‖(z : ℂ)‖ ≤ 3 / 4
        · exact deformCollarTrack_inner R a (0, z) h
        · have hgt : 3 / 4 < ‖(z : ℂ)‖ := lt_of_not_ge h
          rw [deformCollarTrack_outer R a (0, z) hgt.le, squeezeTrack_outer_one _ z hgt.le]
          let u : S1 := ⟨‖(z : ℂ)‖⁻¹ • (z : ℂ), by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
              inv_mul_cancel₀ (by linarith)]⟩
          have hsq : sqOuter ⟨(1, z), by change 1 - (1 : ℝ) / 4 ≤ _; linarith⟩ = rim u := Subtype.ext rfl
          rw [hsq, (R.compression a.1 a.2).cap_boundary u, ← row3InwardStrip_torus_read R a u]
          apply congrArg (row3InwardStripMap Q a); apply Subtype.ext
          unfold collarCoords row3StripTorusPoint; simp [u]
      map_one_left := fun _ => rfl
      prop' := fun t z hz => by
        change deformCollarTrack R a (t, z) = squeezeTrack (R.compression a.1 a.2).cap (1, z)
        have hlo : 3 / 4 ≤ ‖(z : ℂ)‖ := by rw [hz]; norm_num
        rw [deformCollarTrack_outer R a (t, z) hlo, squeezeTrack_fixed_rim _ 1 z hz]
        let u : S1 := ⟨z.val, mem_sphere_zero_iff_norm.mpr hz⟩
        have hrim : rim u = z := Subtype.ext rfl
        have hcap : (R.compression a.1 a.2).cap z =
            row3InwardStripMap Q a (row3StripTorusPoint u (R.compression a.1 a.2).phase) := by
          rw [← hrim, (R.compression a.1 a.2).cap_boundary u, ← row3InwardStrip_torus_read R a u]
        rw [hcap]
        apply congrArg (row3InwardStripMap Q a); apply Subtype.ext
        change collarCoords (R.compression a.1 a.2).phase ⟨(t, z), hlo⟩ =
          (row3StripTorusPoint u (R.compression a.1 a.2).phase : ℂ × ℂ)
        unfold collarCoords row3StripTorusPoint; dsimp only [u]
        rw [hz, inv_one, one_smul, unfoldR1_outer (by norm_num), unfoldR2_outer (by norm_num)]
        simp }
  exact H1.trans H2

end Poincare4D.A9A
