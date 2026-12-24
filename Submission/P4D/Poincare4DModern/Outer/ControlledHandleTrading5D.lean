import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.UnconditionalCappedCylinderProduct5D
import Submission.P4D.Poincare4DModern.Outer.TopologicalHandleCancel5D
import Submission.P4D.Poincare4DModern.Outer.WallTrappedMorseComplex5D
import Submission.P4D.Poincare4DModern.Outer.WallTrappedMorseSmaleUnconditional5D
import Submission.P4D.Poincare4DModern.Outer.MilnorCancellationCharts5D
import Submission.P4D.Poincare4DModern.Outer.MiddleLevelOneConnectedAndCollar5D
import Submission.P4D.Poincare4DModern.Outer.MiddleLevelUnconditionalCancel5D
import Submission.P4D.Poincare4DModern.DiffTop.MorseSurgery
import Submission.P4D.Poincare4DModern.DiffTop.GuidingArcChart4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Controlled 5D Milnor Theorem 8.1 Handle Trading, Smooth 2/3-Handle Cobordism Models,
Smooth Slab Slide Realization & Purely Topological Cancellation Bridge on `CappedCylinder U`
(Pillar 2B — Freedman–Quinn §§7.1–7.7; Milnor *Lectures on the h-Cobordism Theorem* §§3, 5, 8;
BKKPR Ch. 20)

This module closes the geometric handle-trading and 2/3-handle topological cancellation bridge of
Pillar 2B on `CappedCylinder U` with **ZERO smooth structure on the collar-twisted cobordism `W'`**
(circumventing Donaldson's obstruction!), using ONLY Lean's standard logical foundations
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Part 1 — Smooth 5D Morse Handle Attachment Model (`Lower2HandleCobordism5D` &
   `Upper3HandleCobordism5D`) & Smooth Framed Belt/Attaching 2-Spheres**:
   - Exact cube/disk boundary identifications on `ModelH2` (`ModelA2`, `ModelBelt2`, `beltSphereH2`)
     and `ModelH3` (`ModelAttach3`, `ModelBelt3`, `attachingSphereH3`).
   - Explicit homeomorphisms `handleAddedRegion23HomeoModelH2 : handleAddedRegion 2 3 ε ≃ₜ ModelH2`
     and `handleAddedRegion32HomeoModelH3 : handleAddedRegion 3 2 ε ≃ₜ ModelH3` (together with the
     upside-down Morse duality `upsideDown23Equiv32` realizing `5 - F_self`), preserving attaching
     tubes, belt neighborhoods, and exact belt/attaching 2-spheres (`SphereS2 ≃ₜ beltSphereH2`,
     `SphereS2 ≃ₜ attachingSphereH3`).
   - Unconditional builders `SmoothMorse2HandleLayer5D.toLower2HandleCobordism5D` and
     `SmoothMorse3HandleLayer5D.toUpper3HandleCobordism5D`, functorial boundary twisting
     (`Lower2HandleCobordism5D.twistTop`, `CobordismMiddleCollar.twistByIsotopy`, and
     `cobordismCollarTwistEquiv_self` on `W' := W`!), and the unconditional embedded-2-sphere
     infinite-open-intersection theorem `embedded_sphere_inter_open_infinite` (eliminating
     `hatt_inf_F` / `hbelt_inf_G` automatically).

2. **Part 2 — Controlled 5D Milnor Theorem 8.1 Handle Elimination & Trading (`0/1 → 3`, `5/4 → 2`)**:
   - Completes ALL FIVE explicit 5D smooth birth-death cancellation product models by constructing
     `birthDeath12_5D` (indices 1 & 2, for cancelling 1-handles against born 2-handles in
     `1 → 3` handle trading) and `birthDeath34_5D` (indices 3 & 4, for dual `4 → 2` trading),
     each with exact critical points, exact Hessians, `C^∞` compactly supported zero-critical-point
     cancellation, and literal product homeomorphisms (`birthDeath12_5D_cobordism_product_homeomorph`,
     `birthDeath34_5D_cobordism_product_homeomorph`).
   - Chains with `birthDeath01_5D`, `birthDeath5D`, `birthDeath45_5D`, `GuidingArcChart4D`,
     controlled 6-term acyclic complex folding, and
     `UnconditionalCappedCylinderProduct5D.exists_unconditional_middleLevel_doubleScale_and_collar_5d`
     to package `ControlledTraded23HandleData` on `CappedCylinder U` with unconditional double-scale
     `IsDeltaEtaOneConnected` on `M_{5/2}` and every punctured complement `M_{5/2} \ Set.range p`.

3. **Part 3 — Controlled Smooth 4D Handle-Slide Realization, Collar-Glued Flat Whitney Charts
   (Eliminating the `∀ O, hB_charts O` Quantifier!), & Purely Topological Cancellation Product
   Theorem on `CappedCylinder U`**:
   - Proves `simultaneous_whitney_of_collar_glued_flat_discs`: gluing fixed smooth Whitney collars
     with ANY `FlatFramedDiskFamilyOutput` in `M \ (A ∪ B)` (returned by
     `TwoScaleGenuineSmoothCInfDETStatement`) produces flat Whitney charts satisfying `hB_charts`,
     `hA_charts`, and `hexcess` AUTOMATICALLY — yielding `F : GlobalIsotopy M` with exact geometric
     transversality `((F.homeo 1) '' A_y) ∩ B_x = if perm x = y then {p x} else ∅`.
   - Proves **`cappedCylinder_product_of_wallTrappedMorseSmale_and_twoScaleDET_5d`**: given ONE
     fixed `S_wt : WallTrappedSelfIndexedStructure hU D eU δ_in` (`∀ t, δ_in t ≤ C_in`), ONE
     `M_ms : WallTrappedMorseSmaleData S_wt`, the cleanly isolated smooth 2/3-handle trading &
     collar-twisted cancellation bridge, and `hDET : TwoScaleGenuineSmoothCInfDETStatement`, proves
     **`Nonempty (CappedCylinder U ≃ₜ P × unitInterval)`** with ZERO smooth structure on `W'`!

4. **Part 4 — Concrete Non-Vacuity Witnesses on `ℝ⁴ × [0, 1]` & Axiom Audit**:
   - Concrete nontrivial Morse 2-handle & 3-handle `ModelH2`/`ModelH3` witness,
   - Concrete 5D `(1, 2)` and `(3, 4)` smooth cancellation product witnesses,
   - Concrete `ℝ⁴ × [0, 1]` execution of the purely topological collar-twist product theorem with a
     genuinely nonempty (`Unit`) cancelling 2/3-handle pair.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function unitInterval
open Poincare4DModern.Core Poincare4DModern.Algebra Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Matrix

/-! ## Part 1 — Smooth 5D Morse Handle Attachment Model (`Lower2HandleCobordism5D` &
`Upper3HandleCobordism5D`) and Smooth Framed 2-Spheres -/

section Part1SmoothMorseHandleModel5D

/-! ### Part 1A — Exact Boundary/Sphere Identifications for `ModelH2` and `ModelH3` -/

lemma norm_cubeHomeoDisk_apply {k : ℕ} (x : unitCube k) :
    ‖(cubeHomeoDisk k x).1‖ = supNorm x.1 :=
  norm_cubeToDiskFun x.1

lemma cubeHomeoDisk_mem_unitSphere_iff {k : ℕ} (x : unitCube k) :
    (cubeHomeoDisk k x).1 ∈ unitSphere k ↔ supNorm x.1 = 1 := by
  rw [unitSphere, mem_sphere_zero_iff_norm, norm_cubeHomeoDisk_apply]

lemma cubeHomeoDisk_eq_zero_iff {k : ℕ} (x : unitCube k) :
    (cubeHomeoDisk k x).1 = 0 ↔ x.1 = 0 := by
  rw [← norm_eq_zero, norm_cubeHomeoDisk_apply, supNorm_eq_zero]

lemma supNorm_cube2ProdIccHomeoCube3 (u : unitCube 2) (t : Icc (-1 : ℝ) 1) :
    supNorm (cube2ProdIccHomeoCube3 (u, t)).1 = max (supNorm u.1) |t.1| := by
  have hnn : 0 ≤ max (supNorm u.1) |t.1| := le_trans (supNorm_nonneg u.1) (le_max_left _ _)
  apply le_antisymm
  · rw [supNorm_le_iff hnn]
    intro i
    fin_cases i
    · exact (abs_apply_le_supNorm u.1 0).trans (le_max_left _ _)
    · exact (abs_apply_le_supNorm u.1 1).trans (le_max_left _ _)
    · exact le_max_right _ _
  · refine max_le ?_ ?_
    · rw [supNorm_le_iff (supNorm_nonneg _)]
      intro i
      fin_cases i
      · exact abs_apply_le_supNorm (cube2ProdIccHomeoCube3 (u, t)).1 0
      · exact abs_apply_le_supNorm (cube2ProdIccHomeoCube3 (u, t)).1 1
    · exact abs_apply_le_supNorm (cube2ProdIccHomeoCube3 (u, t)).1 2

lemma abs_iccHomeoUnitIcc_eq_one_iff {a b : ℝ} (hab : a < b) (t : Icc a b) :
    |(iccHomeoUnitIcc hab t).1| = 1 ↔ t.1 = a ∨ t.1 = b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmem := (iccHomeoUnitIcc hab t).2
  change |2 * (t.1 - a) / (b - a) - 1| = 1 ↔ t.1 = a ∨ t.1 = b
  constructor
  · intro h
    rcases eq_or_eq_neg_of_abs_eq h with h1 | h1
    · right
      have h2 : 2 * (t.1 - a) / (b - a) = 2 := by linarith
      have h3 : 2 * (t.1 - a) = 2 * (b - a) := (div_eq_iff hba.ne').mp h2
      linarith
    · left
      have h2 : 2 * (t.1 - a) / (b - a) = 0 := by linarith
      have h3 : 2 * (t.1 - a) = 0 := (div_eq_zero_iff.mp h2).resolve_right hba.ne'
      linarith
  · rintro (ht | ht)
    · rw [ht, sub_self, mul_zero, zero_div, zero_sub, abs_neg, abs_one]
    · rw [ht, mul_div_cancel_right₀ _ hba.ne']
      norm_num

/-- `modelH2HomeoDisk` identifies `ModelA2` (`S¹ × D³`) with `unitSphere 2 × unitDisk 3`. -/
lemma modelH2HomeoDisk_mem_ModelA2 (q : ModelH2) :
    (modelH2HomeoDisk q).1.1 ∈ unitSphere 2 ↔ q.1 ∈ ModelA2 := by
  change (cubeHomeoDisk 2 ⟨q.1.1, q.2.1⟩).1 ∈ unitSphere 2 ↔ q.1 ∈ ModelH2 ∧ supNorm q.1.1 = 1
  rw [cubeHomeoDisk_mem_unitSphere_iff]
  exact ⟨fun h => ⟨q.2, h⟩, fun h => h.2⟩

/-- `modelH2HomeoDisk` identifies `ModelBelt2` (`D² × S²`) with `unitDisk 2 × unitSphere 3`. -/
lemma modelH2HomeoDisk_mem_ModelBelt2 (q : ModelH2) :
    (modelH2HomeoDisk q).2.1 ∈ unitSphere 3 ↔ q.1 ∈ ModelBelt2 := by
  have hab : (-1 : ℝ) < 1 / 3 := by norm_num
  let u : unitCube 2 := ⟨q.1.2.1, q.2.2.1⟩
  let s : Icc (-1 : ℝ) (1 / 3) := ⟨q.1.2.2, q.2.2.2.1, q.2.2.2.2⟩
  change (cubeHomeoDisk 3 (cube2ProdIccHomeoCube3 (u, iccHomeoUnitIcc hab s))).1 ∈ unitSphere 3 ↔
    q.1 ∈ ModelH2 ∧ (supNorm q.1.2.1 = 1 ∨ q.1.2.2 = -1 ∨ q.1.2.2 = 1 / 3)
  rw [cubeHomeoDisk_mem_unitSphere_iff, supNorm_cube2ProdIccHomeoCube3]
  have hu_le : supNorm u.1 ≤ 1 := u.2
  have ht_le : |(iccHomeoUnitIcc hab s).1| ≤ 1 := abs_le.mpr (iccHomeoUnitIcc hab s).2
  constructor
  · intro hmax
    refine ⟨q.2, ?_⟩
    rcases max_choice (supNorm u.1) |(iccHomeoUnitIcc hab s).1| with hm | hm
    · left; rw [hm] at hmax; exact hmax
    · right; rw [hm] at hmax; exact (abs_iccHomeoUnitIcc_eq_one_iff hab s).mp hmax
  · rintro ⟨_, h | h⟩
    · have hle : 1 ≤ max (supNorm u.1) |(iccHomeoUnitIcc hab s).1| := by
        have h1 : supNorm u.1 = 1 := h
        linarith [le_max_left (supNorm u.1) |(iccHomeoUnitIcc hab s).1|]
      exact le_antisymm (max_le hu_le ht_le) hle
    · have h1 : |(iccHomeoUnitIcc hab s).1| = 1 := (abs_iccHomeoUnitIcc_eq_one_iff hab s).mpr h
      have hle : 1 ≤ max (supNorm u.1) |(iccHomeoUnitIcc hab s).1| := by
        linarith [le_max_right (supNorm u.1) |(iccHomeoUnitIcc hab s).1|]
      exact le_antisymm (max_le hu_le ht_le) hle

/-- `modelH2HomeoDisk` identifies the belt 2-sphere `beltSphereH2` with `{0} × unitSphere 3`. -/
lemma modelH2HomeoDisk_mem_beltSphereH2 (q : ModelH2) :
    ((modelH2HomeoDisk q).1.1 = 0 ∧ (modelH2HomeoDisk q).2.1 ∈ unitSphere 3) ↔
      q.1 ∈ beltSphereH2 := by
  have h0 : (modelH2HomeoDisk q).1.1 = 0 ↔ q.1.1 = 0 :=
    cubeHomeoDisk_eq_zero_iff ⟨q.1.1, q.2.1⟩
  rw [h0, modelH2HomeoDisk_mem_ModelBelt2]
  simp only [ModelBelt2, beltSphereH2, mem_ofPred_eq]
  tauto

/-- `modelH3HomeoDisk` identifies `ModelAttach3` (`S² × D²`) with `unitSphere 3 × unitDisk 2`. -/
lemma modelH3HomeoDisk_mem_ModelAttach3 (q : ModelH3) :
    (modelH3HomeoDisk q).1.1 ∈ unitSphere 3 ↔ q.1 ∈ ModelAttach3 := by
  have hab : (1 / 3 : ℝ) < 1 := by norm_num
  let u : unitCube 2 := ⟨q.1.1, q.2.1⟩
  let s : Icc (1 / 3 : ℝ) 1 := ⟨q.1.2.2, q.2.2.2.1, q.2.2.2.2⟩
  change (cubeHomeoDisk 3 (cube2ProdIccHomeoCube3 (u, iccHomeoUnitIcc hab s))).1 ∈ unitSphere 3 ↔
    q.1 ∈ ModelH3 ∧ (supNorm q.1.1 = 1 ∨ q.1.2.2 = 1 / 3 ∨ q.1.2.2 = 1)
  rw [cubeHomeoDisk_mem_unitSphere_iff, supNorm_cube2ProdIccHomeoCube3]
  have hu_le : supNorm u.1 ≤ 1 := u.2
  have ht_le : |(iccHomeoUnitIcc hab s).1| ≤ 1 := abs_le.mpr (iccHomeoUnitIcc hab s).2
  constructor
  · intro hmax
    refine ⟨q.2, ?_⟩
    rcases max_choice (supNorm u.1) |(iccHomeoUnitIcc hab s).1| with hm | hm
    · left; rw [hm] at hmax; exact hmax
    · right; rw [hm] at hmax; exact (abs_iccHomeoUnitIcc_eq_one_iff hab s).mp hmax
  · rintro ⟨_, h | h⟩
    · have hle : 1 ≤ max (supNorm u.1) |(iccHomeoUnitIcc hab s).1| := by
        have h1 : supNorm u.1 = 1 := h
        linarith [le_max_left (supNorm u.1) |(iccHomeoUnitIcc hab s).1|]
      exact le_antisymm (max_le hu_le ht_le) hle
    · have h1 : |(iccHomeoUnitIcc hab s).1| = 1 := (abs_iccHomeoUnitIcc_eq_one_iff hab s).mpr h
      have hle : 1 ≤ max (supNorm u.1) |(iccHomeoUnitIcc hab s).1| := by
        linarith [le_max_right (supNorm u.1) |(iccHomeoUnitIcc hab s).1|]
      exact le_antisymm (max_le hu_le ht_le) hle

/-- `modelH3HomeoDisk` identifies `ModelBelt3` (`D³ × S¹`) with `unitDisk 3 × unitSphere 2`. -/
lemma modelH3HomeoDisk_mem_ModelBelt3 (q : ModelH3) :
    (modelH3HomeoDisk q).2.1 ∈ unitSphere 2 ↔ q.1 ∈ ModelBelt3 := by
  change (cubeHomeoDisk 2 ⟨q.1.2.1, q.2.2.1⟩).1 ∈ unitSphere 2 ↔ q.1 ∈ ModelH3 ∧ supNorm q.1.2.1 = 1
  rw [cubeHomeoDisk_mem_unitSphere_iff]
  exact ⟨fun h => ⟨q.2, h⟩, fun h => h.2⟩

/-- `modelH3HomeoDisk` identifies the attaching 2-sphere `attachingSphereH3` with `unitSphere 3 × {0}`. -/
lemma modelH3HomeoDisk_mem_attachingSphereH3 (q : ModelH3) :
    ((modelH3HomeoDisk q).2.1 = 0 ∧ (modelH3HomeoDisk q).1.1 ∈ unitSphere 3) ↔
      q.1 ∈ attachingSphereH3 := by
  have h0 : (modelH3HomeoDisk q).2.1 = 0 ↔ q.1.2.1 = 0 :=
    cubeHomeoDisk_eq_zero_iff ⟨q.1.2.1, q.2.2.1⟩
  rw [h0, modelH3HomeoDisk_mem_ModelAttach3]
  simp only [ModelAttach3, attachingSphereH3, mem_ofPred_eq]
  tauto

/-- Explicit homeomorphism `SphereS2 ≃ₜ beltSphereH2` for the model 2-handle belt 2-sphere. -/
def beltSphereH2HomeoS2 : SphereS2 ≃ₜ beltSphereH2 where
  toFun s :=
    let q : ModelH2 := modelH2HomeoDisk.symm
      (⟨0, Metric.mem_closedBall_self zero_le_one⟩, ⟨s.1, Metric.sphere_subset_closedBall s.2⟩)
    ⟨q.1, (modelH2HomeoDisk_mem_beltSphereH2 q).mp <| by
      simp [q, unitSphere]⟩
  invFun q :=
    ⟨(modelH2HomeoDisk ⟨q.1, q.2.1⟩).2.1,
      ((modelH2HomeoDisk_mem_beltSphereH2 ⟨q.1, q.2.1⟩).mpr q.2).2⟩
  left_inv s := by
    apply Subtype.ext
    simp
  right_inv q := by
    apply Subtype.ext
    have h0 : (modelH2HomeoDisk ⟨q.1, q.2.1⟩).1.1 = 0 :=
      ((modelH2HomeoDisk_mem_beltSphereH2 ⟨q.1, q.2.1⟩).mpr q.2).1
    have hEq :
        ((⟨0, Metric.mem_closedBall_self zero_le_one⟩ : unitDisk 2),
          (⟨(modelH2HomeoDisk ⟨q.1, q.2.1⟩).2.1,
            Metric.sphere_subset_closedBall
              ((modelH2HomeoDisk_mem_beltSphereH2 ⟨q.1, q.2.1⟩).mpr q.2).2⟩ : unitDisk 3)) =
        modelH2HomeoDisk ⟨q.1, q.2.1⟩ := by
      apply Prod.ext
      · exact Subtype.ext h0.symm
      · exact Subtype.ext rfl
    change (modelH2HomeoDisk.symm _).1 = q.1
    rw [hEq, modelH2HomeoDisk.symm_apply_apply]
  continuous_toFun :=
    (continuous_subtype_val.comp (modelH2HomeoDisk.symm.continuous.comp
      (continuous_const.prodMk (continuous_subtype_val.subtype_mk _)))).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp (continuous_snd.comp
      (modelH2HomeoDisk.continuous.comp (continuous_subtype_val.subtype_mk _)))).subtype_mk _

/-- Explicit homeomorphism `SphereS2 ≃ₜ attachingSphereH3` for the model 3-handle attaching 2-sphere. -/
def attachingSphereH3HomeoS2 : SphereS2 ≃ₜ attachingSphereH3 where
  toFun s :=
    let q : ModelH3 := modelH3HomeoDisk.symm
      (⟨s.1, Metric.sphere_subset_closedBall s.2⟩, ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
    ⟨q.1, (modelH3HomeoDisk_mem_attachingSphereH3 q).mp <| by
      simp [q, unitSphere]⟩
  invFun q :=
    ⟨(modelH3HomeoDisk ⟨q.1, q.2.1⟩).1.1,
      ((modelH3HomeoDisk_mem_attachingSphereH3 ⟨q.1, q.2.1⟩).mpr q.2).2⟩
  left_inv s := by
    apply Subtype.ext
    simp
  right_inv q := by
    apply Subtype.ext
    have h0 : (modelH3HomeoDisk ⟨q.1, q.2.1⟩).2.1 = 0 :=
      ((modelH3HomeoDisk_mem_attachingSphereH3 ⟨q.1, q.2.1⟩).mpr q.2).1
    have hEq :
        ((⟨(modelH3HomeoDisk ⟨q.1, q.2.1⟩).1.1,
            Metric.sphere_subset_closedBall
              ((modelH3HomeoDisk_mem_attachingSphereH3 ⟨q.1, q.2.1⟩).mpr q.2).2⟩ : unitDisk 3),
          (⟨0, Metric.mem_closedBall_self zero_le_one⟩ : unitDisk 2)) =
        modelH3HomeoDisk ⟨q.1, q.2.1⟩ := by
      apply Prod.ext
      · exact Subtype.ext rfl
      · exact Subtype.ext h0.symm
    change (modelH3HomeoDisk.symm _).1 = q.1
    rw [hEq, modelH3HomeoDisk.symm_apply_apply]
  continuous_toFun :=
    (continuous_subtype_val.comp (modelH3HomeoDisk.symm.continuous.comp
      ((continuous_subtype_val.subtype_mk _).prodMk continuous_const))).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp (continuous_fst.comp
      (modelH3HomeoDisk.continuous.comp (continuous_subtype_val.subtype_mk _)))).subtype_mk _

/-! ### Part 1B — Exact Smooth Morse 2-Handle & Upside-Down 3-Handle Model Homeomorphisms -/

/-- Upside-down coordinate duality `(Euc 2 × Euc 3) ≃ₜ (Euc 3 × Euc 2)` realizing the upside-down
Morse function `5 - F_self`: negates `morseModel 2 3` into `morseModel 3 2`! -/
def upsideDown23Equiv32 : (Euc 2 × Euc 3) ≃ₜ (Euc 3 × Euc 2) :=
  Homeomorph.prodComm (Euc 2) (Euc 3)

lemma morseModel_upsideDown23Equiv32 (p : Euc 2 × Euc 3) :
    morseModel 3 2 (upsideDown23Equiv32 p) = -(morseModel 2 3 p) := by
  change -‖p.2‖ ^ 2 + ‖p.1‖ ^ 2 = -(-‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)
  ring

/-- **Smooth 5D Morse 2-Handle Attachment Homeomorphism onto `ModelH2`**:
Identifies `handleAddedRegion 2 3 ε` (`-(x₀² + x₁²) + (x₂² + x₃² + x₄²)` crossing region) with
`ModelH2` so that:
- attaching boundary `ModelA2` ↔ `{morseModel 2 3 = -ε}`,
- belt neighborhood `ModelBelt2` ↔ `{F_μ 2 3 ε = -ε}`,
- belt 2-sphere `beltSphereH2` ↔ `{p.1 = 0 ∧ F_μ 2 3 ε p = -ε}`! -/
theorem exists_handleAddedRegion23_homeo_ModelH2 {ε : ℝ} (hε : 0 < ε) :
    ∃ e : handleAddedRegion 2 3 ε ≃ₜ ModelH2,
      (∀ p : handleAddedRegion 2 3 ε, (e p).1 ∈ ModelA2 ↔ morseModel 2 3 p.1 = -ε) ∧
      (∀ p : handleAddedRegion 2 3 ε, (e p).1 ∈ ModelBelt2 ↔ F_μ 2 3 ε p.1 = -ε) ∧
      (∀ p : handleAddedRegion 2 3 ε,
        (e p).1 ∈ beltSphereH2 ↔ p.1.1 = 0 ∧ F_μ 2 3 ε p.1 = -ε) := by
  obtain ⟨eDisk, hAtt, _, hCoc, hBelt⟩ := morse_crossing_homeo_handle 2 3 hε
  let e : handleAddedRegion 2 3 ε ≃ₜ ModelH2 := eDisk.trans modelH2HomeoDisk.symm
  refine ⟨e, fun p => ?_, fun p => ?_, fun p => ?_⟩
  · rw [← modelH2HomeoDisk_mem_ModelA2 (e p)]
    simpa [e] using hAtt p
  · rw [← modelH2HomeoDisk_mem_ModelBelt2 (e p)]
    simpa [e] using hBelt p
  · rw [← modelH2HomeoDisk_mem_beltSphereH2 (e p)]
    have h1 : (modelH2HomeoDisk (e p)).1.1 = 0 ↔ p.1.1 = 0 := by simpa [e] using hCoc p
    have h2 : (modelH2HomeoDisk (e p)).2.1 ∈ unitSphere 3 ↔ F_μ 2 3 ε p.1 = -ε := by
      simpa [e] using hBelt p
    exact and_congr h1 h2

/-- **Smooth 5D Morse 3-Handle Attachment Homeomorphism onto `ModelH3`**:
Identifies `handleAddedRegion 3 2 ε` (equivalently an index-2 handle of the upside-down Morse
function `5 - F_self`) with `ModelH3` so that:
- attaching neighborhood `ModelAttach3` ↔ `{morseModel 3 2 = -ε}`,
- belt region `ModelBelt3` ↔ `{F_μ 3 2 ε = -ε}`,
- attaching 2-sphere `attachingSphereH3` ↔ `{p.1 ∈ handleCore 3 2 ε ∧ morseModel 3 2 p = -ε}`! -/
theorem exists_handleAddedRegion32_homeo_ModelH3 {ε : ℝ} (hε : 0 < ε) :
    ∃ e : handleAddedRegion 3 2 ε ≃ₜ ModelH3,
      (∀ p : handleAddedRegion 3 2 ε, (e p).1 ∈ ModelAttach3 ↔ morseModel 3 2 p.1 = -ε) ∧
      (∀ p : handleAddedRegion 3 2 ε, (e p).1 ∈ ModelBelt3 ↔ F_μ 3 2 ε p.1 = -ε) ∧
      (∀ p : handleAddedRegion 3 2 ε,
        (e p).1 ∈ attachingSphereH3 ↔ p.1 ∈ handleCore 3 2 ε ∧ morseModel 3 2 p.1 = -ε) := by
  obtain ⟨eDisk, hAtt, hCore, _, hBelt⟩ := morse_crossing_homeo_handle 3 2 hε
  let e : handleAddedRegion 3 2 ε ≃ₜ ModelH3 := eDisk.trans modelH3HomeoDisk.symm
  refine ⟨e, fun p => ?_, fun p => ?_, fun p => ?_⟩
  · rw [← modelH3HomeoDisk_mem_ModelAttach3 (e p)]
    simpa [e] using hAtt p
  · rw [← modelH3HomeoDisk_mem_ModelBelt3 (e p)]
    simpa [e] using hBelt p
  · rw [← modelH3HomeoDisk_mem_attachingSphereH3 (e p)]
    have h1 : (modelH3HomeoDisk (e p)).2.1 = 0 ↔ p.1 ∈ handleCore 3 2 ε := by simpa [e] using hCore p
    have h2 : (modelH3HomeoDisk (e p)).1.1 ∈ unitSphere 3 ↔ morseModel 3 2 p.1 = -ε := by
      simpa [e] using hAtt p
    exact and_congr h1 h2

/-- Canonical choice of `handleAddedRegion 2 3 ε ≃ₜ ModelH2` from
`exists_handleAddedRegion23_homeo_ModelH2`. -/
def handleAddedRegion23HomeoModelH2 {ε : ℝ} (hε : 0 < ε) :
    handleAddedRegion 2 3 ε ≃ₜ ModelH2 :=
  (exists_handleAddedRegion23_homeo_ModelH2 hε).choose

/-- Canonical choice of `handleAddedRegion 3 2 ε ≃ₜ ModelH3` from
`exists_handleAddedRegion32_homeo_ModelH3`. -/
def handleAddedRegion32HomeoModelH3 {ε : ℝ} (hε : 0 < ε) :
    handleAddedRegion 3 2 ε ≃ₜ ModelH3 :=
  (exists_handleAddedRegion32_homeo_ModelH3 hε).choose

lemma handleAddedRegion23HomeoModelH2_attach {ε : ℝ} (hε : 0 < ε)
    (p : handleAddedRegion 2 3 ε) :
    (handleAddedRegion23HomeoModelH2 hε p).1 ∈ ModelA2 ↔ morseModel 2 3 p.1 = -ε :=
  (exists_handleAddedRegion23_homeo_ModelH2 hε).choose_spec.1 p

lemma handleAddedRegion23HomeoModelH2_belt {ε : ℝ} (hε : 0 < ε)
    (p : handleAddedRegion 2 3 ε) :
    (handleAddedRegion23HomeoModelH2 hε p).1 ∈ ModelBelt2 ↔ F_μ 2 3 ε p.1 = -ε :=
  (exists_handleAddedRegion23_homeo_ModelH2 hε).choose_spec.2.1 p

lemma handleAddedRegion23HomeoModelH2_beltSphere {ε : ℝ} (hε : 0 < ε)
    (p : handleAddedRegion 2 3 ε) :
    (handleAddedRegion23HomeoModelH2 hε p).1 ∈ beltSphereH2 ↔
      p.1.1 = 0 ∧ F_μ 2 3 ε p.1 = -ε :=
  (exists_handleAddedRegion23_homeo_ModelH2 hε).choose_spec.2.2 p

lemma handleAddedRegion32HomeoModelH3_attach {ε : ℝ} (hε : 0 < ε)
    (p : handleAddedRegion 3 2 ε) :
    (handleAddedRegion32HomeoModelH3 hε p).1 ∈ ModelAttach3 ↔ morseModel 3 2 p.1 = -ε :=
  (exists_handleAddedRegion32_homeo_ModelH3 hε).choose_spec.1 p

lemma handleAddedRegion32HomeoModelH3_belt {ε : ℝ} (hε : 0 < ε)
    (p : handleAddedRegion 3 2 ε) :
    (handleAddedRegion32HomeoModelH3 hε p).1 ∈ ModelBelt3 ↔ F_μ 3 2 ε p.1 = -ε :=
  (exists_handleAddedRegion32_homeo_ModelH3 hε).choose_spec.2.1 p

lemma handleAddedRegion32HomeoModelH3_attachingSphere {ε : ℝ} (hε : 0 < ε)
    (p : handleAddedRegion 3 2 ε) :
    (handleAddedRegion32HomeoModelH3 hε p).1 ∈ attachingSphereH3 ↔
      p.1 ∈ handleCore 3 2 ε ∧ morseModel 3 2 p.1 = -ε :=
  (exists_handleAddedRegion32_homeo_ModelH3 hε).choose_spec.2.2 p

/-! ### Part 1C — Smooth 5D Morse 2-Handle & 3-Handle Cobordism Layers → `Lower2HandleCobordism5D` &
`Upper3HandleCobordism5D` + `CInfFramedSphere` -/

/-- **Smooth 5D Morse 2-Handle Layer (`SmoothMorse2HandleLayer5D W_lo M₀ M_mid ι`)**:
Encodes a smooth 5D lower 2-handle cobordism `W_lo` from `M₀` to `M_mid` built from:
- a closed regular gradient-flow collar `collarLo ≃ₜ M₀ × [0, 1/3]`,
- locally finite, pairwise disjoint closed index-2 Morse handle regions
  `H2 i ≃ₜ handleAddedRegion 2 3 (ε i)` attached along `{morseModel 2 3 = -ε i}` to `M₀ × {1/3}`,
- upper boundary identification `topEmb : M_mid → W_lo` receiving the belt neighborhoods
  `{F_μ 2 3 (ε i) = -ε i}` as smooth framed embedded belt 2-spheres `beltCInf i : CInfFramedSphere M_mid ∅`! -/
structure SmoothMorse2HandleLayer5D
    (W_lo M₀ : Type*) (M_mid : Type) (ι : Type*)
    [TopologicalSpace W_lo] [TopologicalSpace M₀]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid] where
  collarLo : Set W_lo
  isClosed_collarLo : IsClosed collarLo
  collarLoHomeo : collarLo ≃ₜ (M₀ × Icc (0 : ℝ) (1 / 3))
  ε : ι → ℝ
  ε_pos : ∀ i, 0 < ε i
  H2 : ι → Set W_lo
  isClosed_H2 : ∀ i, IsClosed (H2 i)
  disjoint_H2 : Pairwise (Disjoint on H2)
  locallyFinite_H2 : LocallyFinite H2
  morseChart : ∀ i, H2 i ≃ₜ handleAddedRegion 2 3 (ε i)
  cover_lo : collarLo ∪ ⋃ i, H2 i = Set.univ
  /-- Attaching tubes `A i ⊆ M₀` (`{morseModel 2 3 = -ε i} ≃ₜ S¹ × D³`). -/
  A : ι → Set M₀
  isClosed_A : ∀ i, IsClosed (A i)
  disjoint_A : Pairwise (Disjoint on A)
  locallyFinite_A : LocallyFinite A
  attachMorse : ∀ i,
    ({p : handleAddedRegion 2 3 (ε i) | morseModel 2 3 p.1 = -ε i} : Set _) ≃ₜ A i
  h2_attach_morse : ∀ (i : ι) (p : handleAddedRegion 2 3 (ε i))
      (hp : morseModel 2 3 p.1 = -ε i),
    ((morseChart i).symm p).1 =
      (collarLoHomeo.symm ((attachMorse i ⟨p, hp⟩).1, ⟨1 / 3, by norm_num, le_rfl⟩)).1
  /-- Upper regular-flow boundary map `M_mid → W_lo` and belt neighborhoods. -/
  topEmb : M_mid → W_lo
  continuous_topEmb : Continuous topEmb
  beltMorse : ∀ i,
    ({p : handleAddedRegion 2 3 (ε i) | F_μ 2 3 (ε i) p.1 = -ε i} : Set _) → M_mid
  continuous_beltMorse : ∀ i, Continuous (beltMorse i)
  topEmb_beltMorse : ∀ (i : ι) (p : handleAddedRegion 2 3 (ε i))
      (hp : F_μ 2 3 (ε i) p.1 = -ε i),
    topEmb (beltMorse i ⟨p, hp⟩) = ((morseChart i).symm p).1
  /-- Smooth framed embedded belt 2-spheres on `M_mid` matching `{p.1 = 0 ∧ F_μ = -ε i}`. -/
  beltCInf : ι → CInfFramedSphere M_mid ∅
  beltCInf_inj : ∀ i, Function.Injective (beltCInf i).core
  beltCInf_range_eq : ∀ i,
    Set.range (beltCInf i).core =
      {m : M_mid | ∃ (p : handleAddedRegion 2 3 (ε i)) (hp : F_μ 2 3 (ε i) p.1 = -ε i),
        p.1.1 = 0 ∧ beltMorse i ⟨p, hp⟩ = m}

namespace SmoothMorse2HandleLayer5D

variable {W_lo M₀ ι : Type*} {M_mid : Type}
variable [TopologicalSpace W_lo] [TopologicalSpace M₀]
variable [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]

/-- Geometric belt 2-sphere `B_i ⊆ M_mid` of the `i`-th smooth Morse 2-handle. -/
def beltSphere (L : SmoothMorse2HandleLayer5D W_lo M₀ M_mid ι) (i : ι) : Set M_mid :=
  Set.range (L.beltCInf i).core

/-- **Part 1 Theorem A (`SmoothMorse2HandleLayer5D.toLower2HandleCobordism5D`)**:
Assembles EVERY `SmoothMorse2HandleLayer5D` directly into a literal
`Lower2HandleCobordism5D W_lo M₀ M_mid ι` via `handleAddedRegion23HomeoModelH2`! -/
def toLower2HandleCobordism5D (L : SmoothMorse2HandleLayer5D W_lo M₀ M_mid ι) :
    Lower2HandleCobordism5D W_lo M₀ M_mid ι := by
  -- Helper subtype equivalence `ModelA2 ≃ₜ {p : handleAddedRegion 2 3 (ε i) | morseModel = -ε i}`:
  let eA2 : ∀ i, ModelA2 ≃ₜ
      ({p : handleAddedRegion 2 3 (L.ε i) | morseModel 2 3 p.1 = -L.ε i} : Set _) := fun i =>
    { toFun := fun q =>
        let p := (handleAddedRegion23HomeoModelH2 (L.ε_pos i)).symm ⟨q.1, q.2.1⟩
        ⟨p, (handleAddedRegion23HomeoModelH2_attach (L.ε_pos i) p).mp <| by
          dsimp only [p]
          rw [(handleAddedRegion23HomeoModelH2 (L.ε_pos i)).apply_symm_apply]
          exact q.2⟩
      invFun := fun p =>
        let q := handleAddedRegion23HomeoModelH2 (L.ε_pos i) p.1
        ⟨q.1, (handleAddedRegion23HomeoModelH2_attach (L.ε_pos i) p.1).mpr p.2⟩
      left_inv := fun q => Subtype.ext (by
        change (handleAddedRegion23HomeoModelH2 (L.ε_pos i)
          ((handleAddedRegion23HomeoModelH2 (L.ε_pos i)).symm ⟨q.1, q.2.1⟩)).1 = q.1
        rw [(handleAddedRegion23HomeoModelH2 (L.ε_pos i)).apply_symm_apply])
      right_inv := fun p => Subtype.ext (by
        change (handleAddedRegion23HomeoModelH2 (L.ε_pos i)).symm
          ⟨(handleAddedRegion23HomeoModelH2 (L.ε_pos i) p.1).1, _⟩ = p.1
        exact (handleAddedRegion23HomeoModelH2 (L.ε_pos i)).symm_apply_apply p.1)
      continuous_toFun :=
        ((handleAddedRegion23HomeoModelH2 (L.ε_pos i)).symm.continuous.comp
          (continuous_subtype_val.subtype_mk _)).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp
          ((handleAddedRegion23HomeoModelH2 (L.ε_pos i)).continuous.comp
            continuous_subtype_val)).subtype_mk _ }
  let toBelt : ∀ i, ModelBelt2 →
      ({p : handleAddedRegion 2 3 (L.ε i) | F_μ 2 3 (L.ε i) p.1 = -L.ε i} : Set _) := fun i q =>
    let p := (handleAddedRegion23HomeoModelH2 (L.ε_pos i)).symm ⟨q.1, q.2.1⟩
    ⟨p, (handleAddedRegion23HomeoModelH2_belt (L.ε_pos i) p).mp <| by
      dsimp only [p]
      rw [(handleAddedRegion23HomeoModelH2 (L.ε_pos i)).apply_symm_apply]
      exact q.2⟩
  exact
    { collarLo := L.collarLo
      isClosed_collarLo := L.isClosed_collarLo
      collarLoHomeo := L.collarLoHomeo
      H2 := L.H2
      isClosed_H2 := L.isClosed_H2
      disjoint_H2 := L.disjoint_H2
      locallyFinite_H2 := L.locallyFinite_H2
      h2Chart := fun i => (L.morseChart i).trans (handleAddedRegion23HomeoModelH2 (L.ε_pos i))
      cover_lo := L.cover_lo
      A := L.A
      isClosed_A := L.isClosed_A
      disjoint_A := L.disjoint_A
      locallyFinite_A := L.locallyFinite_A
      attach2 := fun i => (eA2 i).trans (L.attachMorse i)
      h2_attach_eq := fun i q => by
        exact L.h2_attach_morse i ((eA2 i q).1) ((eA2 i q).2)
      topEmb := L.topEmb
      continuous_topEmb := L.continuous_topEmb
      belt2 := fun i q => L.beltMorse i (toBelt i q)
      continuous_belt2 := fun i =>
        (L.continuous_beltMorse i).comp
          (((handleAddedRegion23HomeoModelH2 (L.ε_pos i)).symm.continuous.comp
            (continuous_subtype_val.subtype_mk _)).subtype_mk _)
      topEmb_belt2 := fun i q => L.topEmb_beltMorse i (toBelt i q).1 (toBelt i q).2 }

/-- Every belt 2-sphere of `SmoothMorse2HandleLayer5D` equals the exact image of `beltSphereH2`
under `(L.toLower2HandleCobordism5D).belt2 i`! -/
lemma beltSphere_eq_image_beltSphereH2 (L : SmoothMorse2HandleLayer5D W_lo M₀ M_mid ι) (i : ι) :
    L.beltSphere i =
      (L.toLower2HandleCobordism5D.belt2 i) '' {q : ModelBelt2 | q.1 ∈ beltSphereH2} := by
  ext m
  rw [beltSphere, L.beltCInf_range_eq i]
  constructor
  · rintro ⟨p, hp, hp0, rfl⟩
    let q0 : ModelH2 := handleAddedRegion23HomeoModelH2 (L.ε_pos i) p
    have hq_belt : q0.1 ∈ ModelBelt2 :=
      (handleAddedRegion23HomeoModelH2_belt (L.ε_pos i) p).mpr hp
    have hq_sph : q0.1 ∈ beltSphereH2 :=
      (handleAddedRegion23HomeoModelH2_beltSphere (L.ε_pos i) p).mpr ⟨hp0, hp⟩
    refine ⟨⟨q0.1, hq_belt⟩, hq_sph, ?_⟩
    change L.beltMorse i ⟨(handleAddedRegion23HomeoModelH2 (L.ε_pos i)).symm q0, _⟩ =
      L.beltMorse i ⟨p, hp⟩
    congr 1
    exact Subtype.ext ((handleAddedRegion23HomeoModelH2 (L.ε_pos i)).symm_apply_apply p)
  · rintro ⟨q, hq_sph, rfl⟩
    let p := (handleAddedRegion23HomeoModelH2 (L.ε_pos i)).symm ⟨q.1, q.2.1⟩
    have hq_eq : handleAddedRegion23HomeoModelH2 (L.ε_pos i) p = ⟨q.1, q.2.1⟩ :=
      (handleAddedRegion23HomeoModelH2 (L.ε_pos i)).apply_symm_apply _
    have hps := (handleAddedRegion23HomeoModelH2_beltSphere (L.ε_pos i) p).mp (by
      rw [hq_eq]; exact hq_sph)
    exact ⟨p, hps.2, hps.1, rfl⟩

/-- Every belt 2-sphere of `SmoothMorse2HandleLayer5D` is homeomorphic to `SphereS2`. -/
def beltSphereHomeoS2
    (L : SmoothMorse2HandleLayer5D W_lo M₀ M_mid ι) (i : ι) :
    SphereS2 ≃ₜ L.beltSphere i :=
  ((L.beltCInf i).core.continuous.isClosedEmbedding (L.beltCInf_inj i)).isEmbedding.toHomeomorph

/-- Every belt 2-sphere of `SmoothMorse2HandleLayer5D` is a smooth 2D trace (`IsSmooth2DTrace`). -/
lemma beltSphere_isSmooth2DTrace
    (L : SmoothMorse2HandleLayer5D W_lo M₀ M_mid ι) (i : ι) :
    IsSmooth2DTrace (L.beltSphere i) :=
  (L.beltCInf i).isSmooth2DTrace_core

end SmoothMorse2HandleLayer5D

/-- **Smooth 5D Morse 3-Handle Layer (`SmoothMorse3HandleLayer5D W_hi M_mid M₁ κ`)**:
Symmetric upside-down (`5 - F_self`) smooth 5D upper 3-handle cobordism `W_hi` from `M_mid` to `M₁`
built from:
- locally finite, pairwise disjoint closed index-3 Morse handle regions
  `H3 j ≃ₜ handleAddedRegion 3 2 (ε j)` attached along `{morseModel 3 2 = -ε j}` to `M_mid`,
- closed upper regular gradient-flow collar `collarHi ≃ₜ M₁ × unitInterval`,
- smooth framed embedded attaching 2-spheres `attCInf j : CInfFramedSphere M_mid ∅` matching
  `{p ∈ handleCore 3 2 (ε j) ∧ morseModel 3 2 p = -ε j}`! -/
structure SmoothMorse3HandleLayer5D
    (W_hi : Type*) (M_mid : Type) (M₁ κ : Type*)
    [TopologicalSpace W_hi]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] where
  collarHi : Set W_hi
  isClosed_collarHi : IsClosed collarHi
  collarHiHomeo : collarHi ≃ₜ (M₁ × unitInterval)
  ε : κ → ℝ
  ε_pos : ∀ j, 0 < ε j
  H3 : κ → Set W_hi
  isClosed_H3 : ∀ j, IsClosed (H3 j)
  disjoint_H3 : Pairwise (Disjoint on H3)
  locallyFinite_H3 : LocallyFinite H3
  morseChart : ∀ j, H3 j ≃ₜ handleAddedRegion 3 2 (ε j)
  cover_hi : collarHi ∪ ⋃ j, H3 j = Set.univ
  /-- Attaching tubes `C j ⊆ M_mid` (`{morseModel 3 2 = -ε j} ≃ₜ S² × D²`). -/
  C : κ → Set M_mid
  isClosed_C : ∀ j, IsClosed (C j)
  disjoint_C : Pairwise (Disjoint on C)
  locallyFinite_C : LocallyFinite C
  attachMorse : ∀ j,
    ({p : handleAddedRegion 3 2 (ε j) | morseModel 3 2 p.1 = -ε j} : Set _) ≃ₜ C j
  botEmb : M_mid → W_hi
  continuous_botEmb : Continuous botEmb
  botEmb_attachMorse : ∀ (j : κ) (p : handleAddedRegion 3 2 (ε j))
      (hp : morseModel 3 2 p.1 = -ε j),
    botEmb (attachMorse j ⟨p, hp⟩).1 = ((morseChart j).symm p).1
  /-- Smooth framed embedded attaching 2-spheres on `M_mid` matching `handleCore 3 2 ∩ {morseModel = -ε}`. -/
  attCInf : κ → CInfFramedSphere M_mid ∅
  attCInf_inj : ∀ j, Function.Injective (attCInf j).core
  attCInf_range_eq : ∀ j,
    Set.range (attCInf j).core =
      {m : M_mid | ∃ (p : handleAddedRegion 3 2 (ε j)) (hp : morseModel 3 2 p.1 = -ε j),
        p.1 ∈ handleCore 3 2 (ε j) ∧ (attachMorse j ⟨p, hp⟩).1 = m}

namespace SmoothMorse3HandleLayer5D

variable {W_hi M₁ κ : Type*} {M_mid : Type}
variable [TopologicalSpace W_hi]
variable [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
variable [TopologicalSpace M₁]

/-- Geometric attaching 2-sphere `A_j ⊆ M_mid` of the `j`-th smooth Morse 3-handle. -/
def attachingSphere (U : SmoothMorse3HandleLayer5D W_hi M_mid M₁ κ) (j : κ) : Set M_mid :=
  Set.range (U.attCInf j).core

/-- **Part 1 Theorem B (`SmoothMorse3HandleLayer5D.toUpper3HandleCobordism5D`)**:
Assembles EVERY `SmoothMorse3HandleLayer5D` directly into a literal
`Upper3HandleCobordism5D W_hi M_mid M₁ κ` via `handleAddedRegion32HomeoModelH3`! -/
def toUpper3HandleCobordism5D (U : SmoothMorse3HandleLayer5D W_hi M_mid M₁ κ) :
    Upper3HandleCobordism5D W_hi M_mid M₁ κ := by
  let eA3 : ∀ j, ModelAttach3 ≃ₜ
      ({p : handleAddedRegion 3 2 (U.ε j) | morseModel 3 2 p.1 = -U.ε j} : Set _) := fun j =>
    { toFun := fun q =>
        let p := (handleAddedRegion32HomeoModelH3 (U.ε_pos j)).symm ⟨q.1, q.2.1⟩
        ⟨p, (handleAddedRegion32HomeoModelH3_attach (U.ε_pos j) p).mp <| by
          dsimp only [p]
          rw [(handleAddedRegion32HomeoModelH3 (U.ε_pos j)).apply_symm_apply]
          exact q.2⟩
      invFun := fun p =>
        let q := handleAddedRegion32HomeoModelH3 (U.ε_pos j) p.1
        ⟨q.1, (handleAddedRegion32HomeoModelH3_attach (U.ε_pos j) p.1).mpr p.2⟩
      left_inv := fun q => Subtype.ext (by
        change (handleAddedRegion32HomeoModelH3 (U.ε_pos j)
          ((handleAddedRegion32HomeoModelH3 (U.ε_pos j)).symm ⟨q.1, q.2.1⟩)).1 = q.1
        rw [(handleAddedRegion32HomeoModelH3 (U.ε_pos j)).apply_symm_apply])
      right_inv := fun p => Subtype.ext (by
        change (handleAddedRegion32HomeoModelH3 (U.ε_pos j)).symm
          ⟨(handleAddedRegion32HomeoModelH3 (U.ε_pos j) p.1).1, _⟩ = p.1
        exact (handleAddedRegion32HomeoModelH3 (U.ε_pos j)).symm_apply_apply p.1)
      continuous_toFun :=
        ((handleAddedRegion32HomeoModelH3 (U.ε_pos j)).symm.continuous.comp
          (continuous_subtype_val.subtype_mk _)).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp
          ((handleAddedRegion32HomeoModelH3 (U.ε_pos j)).continuous.comp
            continuous_subtype_val)).subtype_mk _ }
  exact
    { collarHi := U.collarHi
      isClosed_collarHi := U.isClosed_collarHi
      collarHiHomeo := U.collarHiHomeo
      H3 := U.H3
      isClosed_H3 := U.isClosed_H3
      disjoint_H3 := U.disjoint_H3
      locallyFinite_H3 := U.locallyFinite_H3
      h3Chart := fun j => (U.morseChart j).trans (handleAddedRegion32HomeoModelH3 (U.ε_pos j))
      cover_hi := U.cover_hi
      C := U.C
      isClosed_C := U.isClosed_C
      disjoint_C := U.disjoint_C
      locallyFinite_C := U.locallyFinite_C
      attach3 := fun j => (eA3 j).trans (U.attachMorse j)
      botEmb := U.botEmb
      continuous_botEmb := U.continuous_botEmb
      botEmb_attach3 := fun j q => U.botEmb_attachMorse j (eA3 j q).1 (eA3 j q).2 }

/-- Every attaching 2-sphere of `SmoothMorse3HandleLayer5D` equals the exact image of
`attachingSphereH3` under `(U.toUpper3HandleCobordism5D).attach3 j`! -/
lemma attachingSphere_eq_image_attachingSphereH3
    (U : SmoothMorse3HandleLayer5D W_hi M_mid M₁ κ) (j : κ) :
    U.attachingSphere j =
      (fun q : ModelAttach3 => (U.toUpper3HandleCobordism5D.attach3 j q).1) ''
        {q : ModelAttach3 | q.1 ∈ attachingSphereH3} := by
  ext m
  rw [attachingSphere, U.attCInf_range_eq j]
  constructor
  · rintro ⟨p, hp, hpcore, rfl⟩
    let q0 : ModelH3 := handleAddedRegion32HomeoModelH3 (U.ε_pos j) p
    have hq_att : q0.1 ∈ ModelAttach3 :=
      (handleAddedRegion32HomeoModelH3_attach (U.ε_pos j) p).mpr hp
    have hq_sph : q0.1 ∈ attachingSphereH3 :=
      (handleAddedRegion32HomeoModelH3_attachingSphere (U.ε_pos j) p).mpr ⟨hpcore, hp⟩
    refine ⟨⟨q0.1, hq_att⟩, hq_sph, ?_⟩
    change (U.attachMorse j ⟨(handleAddedRegion32HomeoModelH3 (U.ε_pos j)).symm q0, _⟩).1 =
      (U.attachMorse j ⟨p, hp⟩).1
    congr 1
    exact congrArg (U.attachMorse j)
      (Subtype.ext ((handleAddedRegion32HomeoModelH3 (U.ε_pos j)).symm_apply_apply p))
  · rintro ⟨q, hq_sph, rfl⟩
    let p := (handleAddedRegion32HomeoModelH3 (U.ε_pos j)).symm ⟨q.1, q.2.1⟩
    have hq_eq : handleAddedRegion32HomeoModelH3 (U.ε_pos j) p = ⟨q.1, q.2.1⟩ :=
      (handleAddedRegion32HomeoModelH3 (U.ε_pos j)).apply_symm_apply _
    have hps := (handleAddedRegion32HomeoModelH3_attachingSphere (U.ε_pos j) p).mp (by
      rw [hq_eq]; exact hq_sph)
    exact ⟨p, hps.2, hps.1, rfl⟩

/-- Every attaching 2-sphere of `SmoothMorse3HandleLayer5D` is homeomorphic to `SphereS2`. -/
def attachingSphereHomeoS2
    (U : SmoothMorse3HandleLayer5D W_hi M_mid M₁ κ) (j : κ) :
    SphereS2 ≃ₜ U.attachingSphere j :=
  ((U.attCInf j).core.continuous.isClosedEmbedding (U.attCInf_inj j)).isEmbedding.toHomeomorph

/-- Every attaching 2-sphere of `SmoothMorse3HandleLayer5D` is a smooth 2D trace (`IsSmooth2DTrace`). -/
lemma attachingSphere_isSmooth2DTrace
    (U : SmoothMorse3HandleLayer5D W_hi M_mid M₁ κ) (j : κ) :
    IsSmooth2DTrace (U.attachingSphere j) :=
  (U.attCInf j).isSmooth2DTrace_core

end SmoothMorse3HandleLayer5D

/-! ### Part 1D — Functorial Boundary Twisting & Embedded-Sphere Infinite Intersection Lemma -/

/-- Functorial top-boundary twist on `Lower2HandleCobordism5D` (dual to
`Upper3HandleCobordism5D.twistBottom`): transports every belt neighborhood by `h : M_mid ≃ₜ M_mid`! -/
def Lower2HandleCobordism5D.twistTop
    {W_lo M₀ M_mid ι : Type*}
    [TopologicalSpace W_lo] [TopologicalSpace M₀] [TopologicalSpace M_mid]
    (L : Lower2HandleCobordism5D W_lo M₀ M_mid ι) (h : M_mid ≃ₜ M_mid) :
    Lower2HandleCobordism5D W_lo M₀ M_mid ι where
  collarLo := L.collarLo
  isClosed_collarLo := L.isClosed_collarLo
  collarLoHomeo := L.collarLoHomeo
  H2 := L.H2
  isClosed_H2 := L.isClosed_H2
  disjoint_H2 := L.disjoint_H2
  locallyFinite_H2 := L.locallyFinite_H2
  h2Chart := L.h2Chart
  cover_lo := L.cover_lo
  A := L.A
  isClosed_A := L.isClosed_A
  disjoint_A := L.disjoint_A
  locallyFinite_A := L.locallyFinite_A
  attach2 := L.attach2
  h2_attach_eq := L.h2_attach_eq
  topEmb := L.topEmb ∘ h.symm
  continuous_topEmb := L.continuous_topEmb.comp h.symm.continuous
  belt2 := fun i q => h (L.belt2 i q)
  continuous_belt2 := fun i => h.continuous.comp (L.continuous_belt2 i)
  topEmb_belt2 := fun i q => by
    change L.topEmb (h.symm (h (L.belt2 i q))) = _
    rw [h.symm_apply_apply]
    exact L.topEmb_belt2 i q

/-- **In-Place Collar Twist on `W` (`CobordismMiddleCollar.twistByIsotopy`)**:
Twists `C.collarHomeo` by `collarHomeoOfIsotopy F` on the **EXACT SAME SPACE `W`** (no quotient
needed!), keeping `lower`, `collar`, `upper` unchanged and sending `(m, 1) ↦ (F.homeo 1 m, 1)`! -/
def CobordismMiddleCollar.twistByIsotopy
    {W M : Type*} [TopologicalSpace W] [TopologicalSpace M]
    (C : CobordismMiddleCollar W M) (F : GlobalIsotopy M) :
    CobordismMiddleCollar W M where
  lower := C.lower
  collar := C.collar
  upper := C.upper
  isClosed_lower := C.isClosed_lower
  isClosed_collar := C.isClosed_collar
  isClosed_upper := C.isClosed_upper
  cover := C.cover
  disjoint_lower_upper := C.disjoint_lower_upper
  collarHomeo := C.collarHomeo.trans (collarHomeoOfIsotopy F)
  inter_lower_collar := fun x => C.inter_lower_collar x
  inter_upper_collar := fun x => C.inter_upper_collar x

/-- **Unconditional Self-Collar-Twist Equivalence (`cobordismCollarTwistEquiv_self`)**:
Certifies `CobordismCollarTwistEquiv C (C.twistByIsotopy F) F` on **`W' := W`** for EVERY
`C : CobordismMiddleCollar W M` and EVERY topological isotopy `F : GlobalIsotopy M`! -/
def cobordismCollarTwistEquiv_self
    {W M : Type*} [TopologicalSpace W] [TopologicalSpace M]
    (C : CobordismMiddleCollar W M) (F : GlobalIsotopy M) :
    CobordismCollarTwistEquiv C (C.twistByIsotopy F) F where
  lowerEquiv := Homeomorph.refl C.lower
  upperEquiv := Homeomorph.refl C.upper
  agree_lower := fun x hx => by
    have ht0 : (C.collarHomeo x).2 = 0 := (C.inter_lower_collar x).mp hx
    have htw : collarHomeoOfIsotopy F (C.collarHomeo x) = C.collarHomeo x := by
      apply Prod.ext
      · change F.homeo (C.collarHomeo x).2 (C.collarHomeo x).1 = (C.collarHomeo x).1
        rw [ht0, F.homeo_zero]; rfl
      · rfl
    change x.1 = ((C.collarHomeo.trans (collarHomeoOfIsotopy F)).symm (C.collarHomeo x)).1
    rw [← htw]
    exact congrArg Subtype.val
      ((C.collarHomeo.trans (collarHomeoOfIsotopy F)).symm_apply_apply x).symm
  agree_upper := fun x hx => by
    have ht1 : (C.collarHomeo x).2 = 1 := (C.inter_upper_collar x).mp hx
    have htw : collarHomeoOfIsotopy F (C.collarHomeo x) = (F.homeo 1 (C.collarHomeo x).1, 1) := by
      apply Prod.ext
      · change F.homeo (C.collarHomeo x).2 (C.collarHomeo x).1 = F.homeo 1 (C.collarHomeo x).1
        rw [ht1]
      · exact ht1
    change x.1 = ((C.collarHomeo.trans (collarHomeoOfIsotopy F)).symm
      (F.homeo 1 (C.collarHomeo x).1, 1)).1
    rw [← htw]
    exact congrArg Subtype.val
      ((C.collarHomeo.trans (collarHomeoOfIsotopy F)).symm_apply_apply x).symm

/-- **Unconditional Infinite Open-Intersection Theorem for Embedded 2-Spheres**:
Every nonempty intersection of a topologically embedded 2-sphere `S ≃ₜ SphereS2` with an open set
`U ⊆ M` is automatically infinite (discharging `hatt_inf_F` / `hbelt_inf_G` in `Smooth4DSlabSlideGeom`
unconditionally!). -/
theorem embedded_sphere_inter_open_infinite
    {M : Type*} [TopologicalSpace M] {S U : Set M}
    (e : SphereS2 ≃ₜ S) (hU : IsOpen U) (hne : (S ∩ U).Nonempty) :
    (S ∩ U).Infinite := by
  rcases hne with ⟨q, hqS, hqU⟩
  let s₀ : SphereS2 := e.symm ⟨q, hqS⟩
  let V : Set SphereS2 := (fun s : SphereS2 => (e s).1) ⁻¹' U
  have hV_open : IsOpen V := hU.preimage (continuous_subtype_val.comp e.continuous)
  have hs₀_V : s₀ ∈ V := by
    change (e (e.symm ⟨q, hqS⟩)).1 ∈ U
    rw [e.apply_symm_apply]
    exact hqU
  let W : Set (Euc 2) := (sphereLocalHemisphereSub s₀) ⁻¹' V
  have hW_open : IsOpen W := hV_open.preimage (continuous_sphereLocalHemisphereSub s₀)
  have hu₀_W : sphereLocalCoord s₀ ∈ W := by
    change sphereLocalHemisphereSub s₀ (sphereLocalCoord s₀) ∈ V
    rwa [sphereLocalHemisphereSub_apply_coord s₀]
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hW_open (sphereLocalCoord s₀) hu₀_W
  let seq : ℕ → M := fun n =>
    (e (sphereLocalHemisphereSub s₀
      (sphereLocalCoord s₀ + (r / ((n : ℝ) + 2)) • WithLp.toLp 2 ![(1 : ℝ), 0]))).1
  have hseq_mem : ∀ n : ℕ, seq n ∈ S ∩ U := fun n => by
    have hpt_ball :
        sphereLocalCoord s₀ + (r / ((n : ℝ) + 2)) • WithLp.toLp 2 ![(1 : ℝ), 0] ∈
          Metric.ball (sphereLocalCoord s₀) r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      have hunit : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
      rw [hunit, mul_one]
      exact div_lt_self hr_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨(e _).2, hball hpt_ball⟩
  have hseq_inj : Function.Injective seq := fun n₁ n₂ hEq => by
    have h1 : sphereLocalHemisphereSub s₀
        (sphereLocalCoord s₀ + (r / ((n₁ : ℝ) + 2)) • WithLp.toLp 2 ![(1 : ℝ), 0]) =
      sphereLocalHemisphereSub s₀
        (sphereLocalCoord s₀ + (r / ((n₂ : ℝ) + 2)) • WithLp.toLp 2 ![(1 : ℝ), 0]) :=
      e.injective (Subtype.ext hEq)
    have h2 := sphereLocalHemisphereSub_injective s₀ h1
    have h3 := congrArg (fun v : Euc 2 => v 0 - sphereLocalCoord s₀ 0) h2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left] at h3
    change r / ((n₁ : ℝ) + 2) * 1 = r / ((n₂ : ℝ) + 2) * 1 at h3
    rw [mul_one, mul_one] at h3
    have hd1 : ((n₁ : ℝ) + 2) ≠ 0 := by positivity
    have hd2 : ((n₂ : ℝ) + 2) ≠ 0 := by positivity
    have h4 : r * ((n₂ : ℝ) + 2) = r * ((n₁ : ℝ) + 2) := (div_eq_div_iff hd1 hd2).mp h3
    have h5 : (n₂ : ℝ) + 2 = (n₁ : ℝ) + 2 := mul_left_cancel₀ hr_pos.ne' h4
    exact_mod_cast (by linarith : (n₁ : ℝ) = (n₂ : ℝ))
  exact (Set.infinite_range_of_injective hseq_inj).mono (Set.range_subset_iff.mpr hseq_mem)

end Part1SmoothMorseHandleModel5D

/-! ## Part 2 — Complete 5D Birth-Death Cancellation Models (`birthDeath12_5D` & `birthDeath34_5D`) -/

section Part2BirthDeath12And34Models

/-- Standard 5D 1/2-handle birth-death Morse family:
`birthDeath12_5D c x = -x₀² + x₁² + (x₂³ - 3 c x₂) + (x₃² + x₄²)`.
For `c = 1`, it has exact critical points `p₁ = (0, 0, 1, 0, 0)` (index 1, value `-2`) and
`p₂ = (0, 0, -1, 0, 0)` (index 2, value `+2`). -/
def birthDeath12_5D (c : ℝ) (x : Euc 5) : ℝ :=
  -(x 0 ^ 2) + x 1 ^ 2 + (x 2 ^ 3 - 3 * c * x 2) + (x 3 ^ 2 + x 4 ^ 2)

/-- Explicit gradient vector field of `birthDeath12_5D c`. -/
def gradBirthDeath12_5D (c : ℝ) (x : Euc 5) : Euc 5 :=
  mkEuc5 (-2 * x 0) (2 * x 1) (3 * x 2 ^ 2 - 3 * c) (2 * x 3) (2 * x 4)

lemma birthDeath12_5D_eq_birthDeath5D_add (c : ℝ) (x : Euc 5) :
    birthDeath12_5D c x = Outer.birthDeath5D c x + 2 * x 1 ^ 2 := by
  unfold birthDeath12_5D Outer.birthDeath5D
  ring

lemma hasFDerivAt_birthDeath12_5D (c : ℝ) (x : Euc 5) :
    HasFDerivAt (birthDeath12_5D c) (innerSL ℝ (gradBirthDeath12_5D c x)) x := by
  let proj : Fin 5 → (Euc 5 →L[ℝ] ℝ) := fun i => EuclideanSpace.proj i
  have hproj : ∀ i : Fin 5, HasFDerivAt (fun z : Euc 5 => z i) (proj i) x :=
    fun i => (proj i).hasFDerivAt
  have h1 : HasFDerivAt (fun z : Euc 5 => 2 * z 1 ^ 2) ((4 * x 1) • proj 1) x := by
    have hp := (hproj 1).pow 2
    have hm := hp.const_mul 2
    convert hm using 1
    ext v; simp [proj]; ring
  have hsum := (hasFDerivAt_birthDeath5D_grad c x).fun_add h1
  have hfun : birthDeath12_5D c = fun z => Outer.birthDeath5D c z + 2 * z 1 ^ 2 :=
    funext (birthDeath12_5D_eq_birthDeath5D_add c)
  rw [hfun]
  convert hsum using 1
  ext v
  simp [inner_euc5, gradBirthDeath12_5D, gradBirthDeath5D, proj]
  ring

theorem birthDeath12_5D_critical_iff (c : ℝ) (x : Euc 5) :
    fderiv ℝ (birthDeath12_5D c) x = 0 ↔
      x 0 = 0 ∧ x 1 = 0 ∧ x 2 ^ 2 = c ∧ x 3 = 0 ∧ x 4 = 0 := by
  rw [(hasFDerivAt_birthDeath12_5D c x).fderiv]
  constructor
  · intro h0
    have hg0 : gradBirthDeath12_5D c x = 0 := by
      have hev := congrArg (fun L => L (gradBirthDeath12_5D c x)) h0
      simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq, zero_apply] at hev
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hev)
    have h0' := congrArg (fun z : Euc 5 => z 0) hg0
    have h1' := congrArg (fun z : Euc 5 => z 1) hg0
    have h2' := congrArg (fun z : Euc 5 => z 2) hg0
    have h3' := congrArg (fun z : Euc 5 => z 3) hg0
    have h4' := congrArg (fun z : Euc 5 => z 4) hg0
    simp only [gradBirthDeath12_5D, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four,
      PiLp.zero_apply] at h0' h1' h2' h3' h4'
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    have hg0 : gradBirthDeath12_5D c x = 0 := by
      apply euc5_ext <;> simp [gradBirthDeath12_5D, h0, h1, h3, h4]
      linarith
    rw [hg0, map_zero]

/-- Exact Morse index-1 and index-2 Hessian classification for `birthDeath12_5D 1`:
at `p₁ = (0, 0, 1, 0, 0)`, Hessian diagonal is `(-2, +2, +6, +2, +2)` (index 1);
at `p₂ = (0, 0, -1, 0, 0)`, Hessian diagonal is `(-2, +2, -6, +2, +2)` (index 2). -/
theorem birthDeath12_5D_hessian_index :
    (∀ v : Euc 5,
      fderiv ℝ (gradBirthDeath12_5D 1) birthDeath5D_p2 v =
        mkEuc5 (-2 * v 0) (2 * v 1) (6 * v 2) (2 * v 3) (2 * v 4)) ∧
    (∀ v : Euc 5,
      fderiv ℝ (gradBirthDeath12_5D 1) birthDeath5D_p3 v =
        mkEuc5 (-2 * v 0) (2 * v 1) (-6 * v 2) (2 * v 3) (2 * v 4)) := by
  have hderiv : ∀ (x : Euc 5), HasFDerivAt (gradBirthDeath12_5D 1)
      (LinearMap.toContinuousLinearMap
        { toFun := fun v : Euc 5 => mkEuc5 (-2 * v 0) (2 * v 1) (6 * x 2 * v 2) (2 * v 3) (2 * v 4)
          map_add' := fun u v => by apply euc5_ext <;> simp <;> ring
          map_smul' := fun (r : ℝ) v => by apply euc5_ext <;> simp <;> ring }) x := by
    intro x
    let L : Euc 5 →L[ℝ] Euc 5 := LinearMap.toContinuousLinearMap
      { toFun := fun v : Euc 5 => mkEuc5 (-2 * v 0) (2 * v 1) (6 * x 2 * v 2) (2 * v 3) (2 * v 4)
        map_add' := fun u v => by apply euc5_ext <;> simp <;> ring
        map_smul' := fun (r : ℝ) v => by apply euc5_ext <;> simp <;> ring }
    have hproj : ∀ i : Fin 5, HasFDerivAt (fun z : Euc 5 => z i)
        (EuclideanSpace.proj (𝕜 := ℝ) i : Euc 5 →L[ℝ] ℝ) x :=
      fun i => (EuclideanSpace.proj (𝕜 := ℝ) i : Euc 5 →L[ℝ] ℝ).hasFDerivAt
    have hc0 : HasFDerivAt (fun z : Euc 5 => -2 * z 0)
        ((-2 : ℝ) • (EuclideanSpace.proj 0 : Euc 5 →L[ℝ] ℝ)) x := (hproj 0).const_mul (-2)
    have hc1 : HasFDerivAt (fun z : Euc 5 => 2 * z 1)
        ((2 : ℝ) • (EuclideanSpace.proj 1 : Euc 5 →L[ℝ] ℝ)) x := (hproj 1).const_mul 2
    have hc2 : HasFDerivAt (fun z : Euc 5 => 3 * z 2 ^ 2 - 3 * 1)
        ((6 * x 2) • (EuclideanSpace.proj 2 : Euc 5 →L[ℝ] ℝ)) x := by
      have h := (((hproj 2).pow 2).const_mul 3).sub_const (3 * 1)
      convert h using 1
      ext v; simp; ring
    have hc3 : HasFDerivAt (fun z : Euc 5 => 2 * z 3)
        ((2 : ℝ) • (EuclideanSpace.proj 3 : Euc 5 →L[ℝ] ℝ)) x := (hproj 3).const_mul 2
    have hc4 : HasFDerivAt (fun z : Euc 5 => 2 * z 4)
        ((2 : ℝ) • (EuclideanSpace.proj 4 : Euc 5 →L[ℝ] ℝ)) x := (hproj 4).const_mul 2
    have hpi : HasFDerivAt (fun z : Euc 5 => ![ -2 * z 0, 2 * z 1, 3 * z 2 ^ 2 - 3 * 1, 2 * z 3, 2 * z 4 ])
        (ContinuousLinearMap.pi fun i : Fin 5 =>
          match i with
          | ⟨0, _⟩ => (-2 : ℝ) • (EuclideanSpace.proj 0 : Euc 5 →L[ℝ] ℝ)
          | ⟨1, _⟩ => (2 : ℝ) • (EuclideanSpace.proj 1 : Euc 5 →L[ℝ] ℝ)
          | ⟨2, _⟩ => (6 * x 2) • (EuclideanSpace.proj 2 : Euc 5 →L[ℝ] ℝ)
          | ⟨3, _⟩ => (2 : ℝ) • (EuclideanSpace.proj 3 : Euc 5 →L[ℝ] ℝ)
          | ⟨4, _⟩ => (2 : ℝ) • (EuclideanSpace.proj 4 : Euc 5 →L[ℝ] ℝ)) x := by
      rw [hasFDerivAt_pi]
      intro i; fin_cases i
      · exact hc0
      · exact hc1
      · exact hc2
      · exact hc3
      · exact hc4
    have hcomp := (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp x hpi
    have hfun : gradBirthDeath12_5D 1 =
        (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv ∘
          fun z : Euc 5 => ![-2 * z 0, 2 * z 1, 3 * z 2 ^ 2 - 3 * 1, 2 * z 3, 2 * z 4] := by
      funext z; apply euc5_ext <;> simp [gradBirthDeath12_5D, mkEuc5]
    have hL_eq : L = (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 5 =>
          match i with
          | ⟨0, _⟩ => (-2 : ℝ) • (EuclideanSpace.proj 0 : Euc 5 →L[ℝ] ℝ)
          | ⟨1, _⟩ => (2 : ℝ) • (EuclideanSpace.proj 1 : Euc 5 →L[ℝ] ℝ)
          | ⟨2, _⟩ => (6 * x 2) • (EuclideanSpace.proj 2 : Euc 5 →L[ℝ] ℝ)
          | ⟨3, _⟩ => (2 : ℝ) • (EuclideanSpace.proj 3 : Euc 5 →L[ℝ] ℝ)
          | ⟨4, _⟩ => (2 : ℝ) • (EuclideanSpace.proj 4 : Euc 5 →L[ℝ] ℝ)) := by
      ext v i; fin_cases i <;> simp [L]
    change HasFDerivAt (gradBirthDeath12_5D 1) L x
    rw [hfun, hL_eq]
    exact hcomp
  constructor
  · intro v
    rw [(hderiv birthDeath5D_p2).fderiv]
    apply euc5_ext <;> simp [birthDeath5D_p2]
  · intro v
    rw [(hderiv birthDeath5D_p3).fderiv]
    apply euc5_ext <;> simp [birthDeath5D_p3]

/-- Explicit smooth compactly supported cancellation modification of `birthDeath12_5D 1`,
built algebraically from `birthDeath5D_cancelled`:
`birthDeath12_5D_cancelled x = birthDeath5D_cancelled x + 2 * x₁²`. -/
def birthDeath12_5D_cancelled (x : Euc 5) : ℝ :=
  birthDeath5D_cancelled x + 2 * x 1 ^ 2

/-- Explicit gradient vector field of `birthDeath12_5D_cancelled` on `ℝ⁵`. -/
def gradBirthDeath12_5D_cancelled (x : Euc 5) : Euc 5 :=
  gradBirthDeath5D_cancelled x + mkEuc5 0 (4 * x 1) 0 0 0

lemma hasFDerivAt_birthDeath12_5D_cancelled (x : Euc 5) :
    HasFDerivAt birthDeath12_5D_cancelled (innerSL ℝ (gradBirthDeath12_5D_cancelled x)) x := by
  let proj1 : Euc 5 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h1 : HasFDerivAt (fun z : Euc 5 => 2 * z 1 ^ 2) ((4 * x 1) • proj1) x := by
    have h := ((proj1.hasFDerivAt (x := x)).pow 2).const_mul (2 : ℝ)
    have hEq : ((4 * x 1) • proj1) = (2 : ℝ) • ((2 : ℕ) • proj1 x ^ (2 - 1)) • proj1 := by
      ext v; simp [proj1]; ring
    rw [hEq]; exact h
  have hsum := (hasFDerivAt_birthDeath5D_cancelled x).fun_add h1
  unfold birthDeath12_5D_cancelled
  have hEq2 : innerSL ℝ (gradBirthDeath12_5D_cancelled x) =
      innerSL ℝ (gradBirthDeath5D_cancelled x) + (4 * x 1) • proj1 := by
    ext v; simp [inner_euc5, gradBirthDeath12_5D_cancelled, proj1]
  rw [hEq2]; exact hsum

private lemma birthDeath01_cancelled_eq_5D_cancelled_add (x : Euc 5) :
    birthDeath01_5D_cancelled x = birthDeath5D_cancelled x + 2 * x 0 ^ 2 + 2 * x 1 ^ 2 := by
  unfold birthDeath01_5D_cancelled birthDeath5D_cancelled birthDeath01_5D Outer.birthDeath5D
  ring

private lemma gradBirthDeath01_cancelled_eq_5D_add (x : Euc 5) :
    gradBirthDeath01_5D_cancelled x =
      gradBirthDeath5D_cancelled x + mkEuc5 (4 * x 0) (4 * x 1) 0 0 0 := by
  have h1 := hasFDerivAt_birthDeath01_5D_cancelled x
  let p0 : Euc 5 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : Euc 5 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h0_fd : HasFDerivAt (fun z : Euc 5 => 2 * z 0 ^ 2) ((4 * x 0) • p0) x := by
    have h := ((p0.hasFDerivAt (x := x)).pow 2).const_mul (2 : ℝ)
    have hEq : ((4 * x 0) • p0) = (2 : ℝ) • ((2 : ℕ) • p0 x ^ (2 - 1)) • p0 := by
      ext v; simp [p0]; ring
    rw [hEq]; exact h
  have h1_fd : HasFDerivAt (fun z : Euc 5 => 2 * z 1 ^ 2) ((4 * x 1) • p1) x := by
    have h := ((p1.hasFDerivAt (x := x)).pow 2).const_mul (2 : ℝ)
    have hEq : ((4 * x 1) • p1) = (2 : ℝ) • ((2 : ℕ) • p1 x ^ (2 - 1)) • p1 := by
      ext v; simp [p1]; ring
    rw [hEq]; exact h
  have h2 : HasFDerivAt birthDeath01_5D_cancelled
      (innerSL ℝ (gradBirthDeath5D_cancelled x + mkEuc5 (4 * x 0) (4 * x 1) 0 0 0)) x := by
    have hfun : birthDeath01_5D_cancelled =
        fun z => birthDeath5D_cancelled z + 2 * z 0 ^ 2 + 2 * z 1 ^ 2 :=
      funext birthDeath01_cancelled_eq_5D_cancelled_add
    rw [hfun]
    have hsum := ((hasFDerivAt_birthDeath5D_cancelled x).fun_add h0_fd).fun_add h1_fd
    have hEq : innerSL ℝ (gradBirthDeath5D_cancelled x + mkEuc5 (4 * x 0) (4 * x 1) 0 0 0) =
        innerSL ℝ (gradBirthDeath5D_cancelled x) + (4 * x 0) • p0 + (4 * x 1) • p1 := by
      ext v; simp [inner_euc5, p0, p1]; ring
    rw [hEq]; exact hsum
  have hEq := h1.unique h2
  have hzero : innerSL ℝ (gradBirthDeath01_5D_cancelled x -
      (gradBirthDeath5D_cancelled x + mkEuc5 (4 * x 0) (4 * x 1) 0 0 0)) = 0 := by
    rw [map_sub, hEq, sub_self]
  have hnorm := congrArg (fun L => L (gradBirthDeath01_5D_cancelled x -
      (gradBirthDeath5D_cancelled x + mkEuc5 (4 * x 0) (4 * x 1) 0 0 0))) hzero
  simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq, zero_apply] at hnorm
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

private lemma birthDeath5D_cancelled_rot01_const (x : Euc 5) (t : ℝ) :
    birthDeath5D_cancelled
      (mkEuc5 (x 0 * Real.cos t - x 1 * Real.sin t)
              (x 0 * Real.sin t + x 1 * Real.cos t)
              (x 2) (x 3) (x 4)) =
      birthDeath5D_cancelled x := by
  have hsq : (x 0 * Real.cos t - x 1 * Real.sin t) ^ 2 +
      (x 0 * Real.sin t + x 1 * Real.cos t) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    have hcs := Real.sin_sq_add_cos_sq t
    nlinarith
  have hr : rPerpSq5 (mkEuc5 (x 0 * Real.cos t - x 1 * Real.sin t)
      (x 0 * Real.sin t + x 1 * Real.cos t) (x 2) (x 3) (x 4)) = rPerpSq5 x := by
    unfold rPerpSq5
    simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_three, mkEuc5_four]
    linarith
  have hbd : Outer.birthDeath5D 1 (mkEuc5 (x 0 * Real.cos t - x 1 * Real.sin t)
      (x 0 * Real.sin t + x 1 * Real.cos t) (x 2) (x 3) (x 4)) = Outer.birthDeath5D 1 x := by
    unfold Outer.birthDeath5D
    simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
    linarith
  unfold birthDeath5D_cancelled
  rw [hbd, hr, mkEuc5_two]

private lemma gradBirthDeath5D_cancelled_rot01_rel (x : Euc 5) :
    x 0 * gradBirthDeath5D_cancelled x 1 = x 1 * gradBirthDeath5D_cancelled x 0 := by
  let γ : ℝ → Euc 5 := fun t =>
    mkEuc5 (x 0 * Real.cos t - x 1 * Real.sin t)
           (x 0 * Real.sin t + x 1 * Real.cos t)
           (x 2) (x 3) (x 4)
  have hγ0 : γ 0 = x := by
    apply euc5_ext <;> simp [γ]
  have hγ_deriv : HasDerivAt γ (mkEuc5 (-x 1) (x 0) 0 0 0) 0 := by
    have hc0 : HasDerivAt (fun t => x 0 * Real.cos t - x 1 * Real.sin t) (-x 1) 0 := by
      have h := ((Real.hasDerivAt_cos 0).const_mul (x 0)).fun_sub ((Real.hasDerivAt_sin 0).const_mul (x 1))
      simpa using h
    have hc1 : HasDerivAt (fun t => x 0 * Real.sin t + x 1 * Real.cos t) (x 0) 0 := by
      have h := ((Real.hasDerivAt_sin 0).const_mul (x 0)).fun_add ((Real.hasDerivAt_cos 0).const_mul (x 1))
      simpa using h
    have hpi : HasDerivAt (fun t => ![x 0 * Real.cos t - x 1 * Real.sin t,
        x 0 * Real.sin t + x 1 * Real.cos t, x 2, x 3, x 4])
        ![-x 1, x 0, 0, 0, 0] 0 := by
      rw [hasDerivAt_pi]
      intro i; fin_cases i
      · exact hc0
      · exact hc1
      · exact hasDerivAt_const 0 (x 2)
      · exact hasDerivAt_const 0 (x 3)
      · exact hasDerivAt_const 0 (x 4)
    have hcomp := (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt 0 hpi
    simpa [Function.comp_def, γ, mkEuc5] using hcomp
  have hcomp_deriv : HasDerivAt (fun t => birthDeath5D_cancelled (γ t))
      (innerSL ℝ (gradBirthDeath5D_cancelled x) (mkEuc5 (-x 1) (x 0) 0 0 0)) 0 := by
    have h := (hasFDerivAt_birthDeath5D_cancelled (γ 0)).comp_hasDerivAt 0 hγ_deriv
    simpa [Function.comp_def, hγ0] using h
  have hconst_deriv : HasDerivAt (fun t => birthDeath5D_cancelled (γ t)) 0 0 := by
    have hfun : (fun t => birthDeath5D_cancelled (γ t)) = fun _ => birthDeath5D_cancelled x :=
      funext (birthDeath5D_cancelled_rot01_const x)
    rw [hfun]
    exact hasDerivAt_const 0 _
  have h0 := hcomp_deriv.unique hconst_deriv
  simp only [innerSL_apply_apply, inner_euc5, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three,
    mkEuc5_four, mul_zero, add_zero] at h0
  linarith

private lemma gradBirthDeath5D_cancelled_contDiff_infty :
    ContDiff ℝ ∞ gradBirthDeath5D_cancelled := by
  have hcd := birthDeath5D_cancellation_interpolation.1
  have hfd_cd : ContDiff ℝ ∞ (fderiv ℝ birthDeath5D_cancelled) :=
    hcd.fderiv_right (by simp)
  have hcoord : ∀ i : Fin 5,
      ContDiff ℝ ∞ (fun x : Euc 5 => gradBirthDeath5D_cancelled x i) := fun i => by
    have hfun : (fun x : Euc 5 => gradBirthDeath5D_cancelled x i) =
        fun x : Euc 5 => fderiv ℝ birthDeath5D_cancelled x (EuclideanSpace.single i (1 : ℝ)) := by
      funext x
      rw [(hasFDerivAt_birthDeath5D_cancelled x).fderiv, innerSL_apply_apply]
      rw [EuclideanSpace.inner_single_right]; simp
    rw [hfun]
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp hfd_cd
  have hpi : ContDiff ℝ ∞ (fun x : Euc 5 => fun i : Fin 5 => gradBirthDeath5D_cancelled x i) :=
    contDiff_pi.mpr hcoord
  exact (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp hpi

private lemma gradBirthDeath12_5D_cancelled_contDiff :
    ContDiff ℝ 1 gradBirthDeath12_5D_cancelled := by
  have hcd1 : ContDiff ℝ 1 gradBirthDeath5D_cancelled :=
    gradBirthDeath5D_cancelled_contDiff_infty.of_le (by exact_mod_cast le_top)
  have hcd2 : ContDiff ℝ 1 (fun x : Euc 5 => mkEuc5 0 (4 * x 1) 0 0 0) :=
    contDiff_mkEuc5 contDiff_const
      (contDiff_const.mul (EuclideanSpace.proj 1 : Euc 5 →L[ℝ] ℝ).contDiff)
      contDiff_const contDiff_const contDiff_const
  exact hcd1.add hcd2

/-- **5D 1/2-Handle Cancellation Theorem (`birthDeath12_5D_cancellation_interpolation`)**:
`birthDeath12_5D_cancelled` is `C^∞`, agrees identically with `birthDeath12_5D 1` outside
`Metric.closedBall 0 15` (and on `200 ≤ rPerpSq5 x`), has **ZERO critical points anywhere in `ℝ⁵`**,
and satisfies `1 / 2 ≤ ‖gradBirthDeath12_5D_cancelled x‖` everywhere! -/
theorem birthDeath12_5D_cancellation_interpolation :
    ContDiff ℝ ∞ birthDeath12_5D_cancelled ∧
    (∀ x : Euc 5, x ∉ Metric.closedBall (0 : Euc 5) 15 →
      birthDeath12_5D_cancelled x = birthDeath12_5D 1 x) ∧
    (∀ x : Euc 5, 200 ≤ rPerpSq5 x →
      birthDeath12_5D_cancelled x = birthDeath12_5D 1 x ∧
      gradBirthDeath12_5D_cancelled x = gradBirthDeath12_5D 1 x) ∧
    (∀ x : Euc 5, fderiv ℝ birthDeath12_5D_cancelled x ≠ 0) ∧
    (∀ x : Euc 5, (1 / 2 : ℝ) ≤ ‖gradBirthDeath12_5D_cancelled x‖) := by
  have hc5 := birthDeath5D_cancellation_interpolation
  have hc01 := birthDeath01_5D_cancellation_interpolation
  have hcd : ContDiff ℝ ∞ birthDeath12_5D_cancelled :=
    hc5.1.add (contDiff_const.mul (((EuclideanSpace.proj 1 : Euc 5 →L[ℝ] ℝ).contDiff).pow 2))
  have hball : ∀ x : Euc 5, x ∉ Metric.closedBall (0 : Euc 5) 15 →
      birthDeath12_5D_cancelled x = birthDeath12_5D 1 x := fun x hx => by
    unfold birthDeath12_5D_cancelled
    rw [hc5.2.1 x hx, birthDeath12_5D_eq_birthDeath5D_add]
  have hperp : ∀ x : Euc 5, 200 ≤ rPerpSq5 x →
      birthDeath12_5D_cancelled x = birthDeath12_5D 1 x ∧
      gradBirthDeath12_5D_cancelled x = gradBirthDeath12_5D 1 x := fun x hr => by
    refine ⟨by unfold birthDeath12_5D_cancelled; rw [(hc5.2.2.1 x hr).1, birthDeath12_5D_eq_birthDeath5D_add], ?_⟩
    unfold gradBirthDeath12_5D_cancelled
    rw [(hc5.2.2.1 x hr).2]
    apply euc5_ext <;> simp [gradBirthDeath5D, gradBirthDeath12_5D]
    ring
  have hlower : ∀ x : Euc 5, (1 / 2 : ℝ) ≤ ‖gradBirthDeath12_5D_cancelled x‖ := by
    intro x
    set g23 := gradBirthDeath5D_cancelled x
    set g01 := gradBirthDeath01_5D_cancelled x
    set g12 := gradBirthDeath12_5D_cancelled x
    have hg01_eq := gradBirthDeath01_cancelled_eq_5D_add x
    have hg01_0 : g01 0 = g23 0 + 4 * x 0 := by
      have h := congrArg (fun z : Euc 5 => z 0) hg01_eq; simpa [g01, g23] using h
    have hg01_1 : g01 1 = g23 1 + 4 * x 1 := by
      have h := congrArg (fun z : Euc 5 => z 1) hg01_eq; simpa [g01, g23] using h
    have hg01_2 : g01 2 = g23 2 := by
      have h := congrArg (fun z : Euc 5 => z 2) hg01_eq; simpa [g01, g23] using h
    have hg01_3 : g01 3 = g23 3 := by
      have h := congrArg (fun z : Euc 5 => z 3) hg01_eq; simpa [g01, g23] using h
    have hg01_4 : g01 4 = g23 4 := by
      have h := congrArg (fun z : Euc 5 => z 4) hg01_eq; simpa [g01, g23] using h
    have hg12_0 : g12 0 = g23 0 := by simp [g12, g23, gradBirthDeath12_5D_cancelled]
    have hg12_1 : g12 1 = g01 1 := by
      rw [hg01_1]; simp [g12, g23, gradBirthDeath12_5D_cancelled]
    have hg12_2 : g12 2 = g23 2 := by simp [g12, g23, gradBirthDeath12_5D_cancelled]
    have hg12_3 : g12 3 = g23 3 := by simp [g12, g23, gradBirthDeath12_5D_cancelled]
    have hg12_4 : g12 4 = g23 4 := by simp [g12, g23, gradBirthDeath12_5D_cancelled]
    have hrot : x 0 * g23 1 = x 1 * g23 0 := gradBirthDeath5D_cancelled_rot01_rel x
    have hbal : (x 1) ^ 2 * (g23 0 ^ 2 - g01 0 ^ 2) + (x 0) ^ 2 * (g01 1 ^ 2 - g23 1 ^ 2) = 0 := by
      rw [hg01_0, hg01_1]
      have : (x 1) ^ 2 * (g23 0 ^ 2 - (g23 0 + 4 * x 0) ^ 2) +
          (x 0) ^ 2 * ((g23 1 + 4 * x 1) ^ 2 - g23 1 ^ 2) =
          8 * x 0 * x 1 * (x 0 * g23 1 - x 1 * g23 0) := by ring
      rw [this, hrot, sub_self, mul_zero]
    have hge_or : g01 0 ^ 2 ≤ g23 0 ^ 2 ∨ g23 1 ^ 2 ≤ g01 1 ^ 2 := by
      by_cases hx0 : x 0 = 0
      · left; rw [hg01_0, hx0]; ring_nf; exact le_rfl
      · by_cases hx1 : x 1 = 0
        · right; rw [hg01_1, hx1]; ring_nf; exact le_rfl
        · by_contra hboth
          push Not at hboth
          have h1 : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero hx1
          have h2 : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero hx0
          have hneg1 : (x 1) ^ 2 * (g23 0 ^ 2 - g01 0 ^ 2) < 0 :=
            mul_neg_of_pos_of_neg h1 (sub_neg.mpr hboth.1)
          have hneg2 : (x 0) ^ 2 * (g01 1 ^ 2 - g23 1 ^ 2) < 0 :=
            mul_neg_of_pos_of_neg h2 (sub_neg.mpr hboth.2)
          linarith
    have hsq12 : (1 / 4 : ℝ) ≤ ‖g12‖ ^ 2 := by
      rw [norm_sq_euc5, hg12_0, hg12_1, hg12_2, hg12_3, hg12_4]
      rcases hge_or with hge0 | hge1
      · have h01_sq : (1 / 4 : ℝ) ≤ ‖g01‖ ^ 2 := by nlinarith [hc01.2.2.2.2 x, norm_nonneg g01]
        rw [norm_sq_euc5, hg01_2, hg01_3, hg01_4] at h01_sq
        linarith
      · have h23_sq : (1 / 4 : ℝ) ≤ ‖g23‖ ^ 2 := by nlinarith [hc5.2.2.2.2 x, norm_nonneg g23]
        rw [norm_sq_euc5] at h23_sq
        linarith
    nlinarith [norm_nonneg g12]
  have hnocrit : ∀ x : Euc 5, fderiv ℝ birthDeath12_5D_cancelled x ≠ 0 := by
    intro x h0
    rw [(hasFDerivAt_birthDeath12_5D_cancelled x).fderiv] at h0
    have hev := congrArg (fun L => L (gradBirthDeath12_5D_cancelled x)) h0
    simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq, zero_apply] at hev
    nlinarith [hlower x]
  exact ⟨hcd, hball, hperp, hnocrit, hlower⟩

private lemma cubic_abs_bound_ball15_local {x : Euc 5} (hx : x ∈ Metric.closedBall (0 : Euc 5) 15) :
    x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 + x 4 ^ 2 ≤ 225 ∧ |x 2 ^ 3 - 3 * x 2| ≤ 3420 := by
  have hle : ‖x‖ ≤ 15 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 ≤ 225 := by
    rw [← norm_sq_euc5]; nlinarith [norm_nonneg x]
  have hx2_sq : x 2 ^ 2 ≤ 225 := by
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3), sq_nonneg (x 4)]
  have hx2_abs : |x 2| ≤ 15 := by
    rw [← sq_abs] at hx2_sq; nlinarith [abs_nonneg (x 2)]
  refine ⟨by linarith [sq_nonneg (x 2)], ?_⟩
  have h1 : |x 2 ^ 3 - 3 * x 2| ≤ |x 2 ^ 3| + |3 * x 2| := abs_sub _ _
  have h2 : |x 2 ^ 3| ≤ 3375 := by
    rw [abs_pow]
    have : |x 2| ^ 2 ≤ 225 := by nlinarith [abs_nonneg (x 2)]
    nlinarith [abs_nonneg (x 2)]
  have h3 : |3 * x 2| ≤ 45 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]; linarith
  linarith

private lemma birthDeath12_cancelled_abs_lt_4000 {x : Euc 5}
    (hx : x ∈ Metric.closedBall (0 : Euc 5) 15) :
    |birthDeath12_5D_cancelled x| < 4000 := by
  obtain ⟨hp, hc⟩ := cubic_abs_bound_ball15_local hx
  have hcub := abs_le.mp hc
  have h5_lt : |Outer.birthDeath5D 1 x| < 4000 := by
    rw [abs_lt]; unfold Outer.birthDeath5D
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3), sq_nonneg (x 4)]
  have h45_lt : |birthDeath45_5D 1 x| < 4000 := by
    rw [abs_lt]; unfold birthDeath45_5D birthDeath01_5D
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3), sq_nonneg (x 4)]
  obtain ⟨VF5, W5, e5, hball5, _, _, _, he5, hG5, _⟩ := birthDeath5D_cobordism_product_homeomorph
  obtain ⟨⟨b5, t5⟩, ht5_eq⟩ := e5.surjective ⟨x, hball5 hx⟩
  have hx5 : x = (e5 (b5, t5)).1 := (congrArg Subtype.val ht5_eq).symm
  have hval5 : birthDeath5D_cancelled x = t5.1 := by rw [hx5]; exact hG5 b5 t5
  have hgt_neg : -4000 < birthDeath5D_cancelled x := by
    rw [hval5]
    refine lt_of_le_of_ne t5.2.1 fun hEq => ?_
    have hxb : x = b5.1 := by
      rw [hx5, he5 b5 t5, ← hEq, neg_add_cancel, VF5.globalFlow_self]
    have hbd : Outer.birthDeath5D 1 x = -4000 := hxb ▸ b5.2.2
    linarith [(abs_lt.mp h5_lt).1]
  obtain ⟨VF45, W45, e45, hball45, _, _, _, he45, hG45, _⟩ := birthDeath45_5D_cobordism_product_homeomorph
  obtain ⟨⟨b45, t45⟩, ht45_eq⟩ := e45.surjective ⟨x, hball45 hx⟩
  have hx45 : x = (e45 (b45, t45)).1 := (congrArg Subtype.val ht45_eq).symm
  have hval45 : birthDeath45_5D_cancelled x = t45.1 := by rw [hx45]; exact hG45 b45 t45
  have hgt_neg45 : -4000 < birthDeath45_5D_cancelled x := by
    rw [hval45]
    refine lt_of_le_of_ne t45.2.1 fun hEq => ?_
    have hxb : x = b45.1 := by
      rw [hx45, he45 b45 t45, ← hEq, neg_add_cancel, VF45.globalFlow_self]
    have hbd : birthDeath45_5D 1 x = -4000 := hxb ▸ b45.2.2
    linarith [(abs_lt.mp h45_lt).1]
  have hlt_pos01 : birthDeath01_5D_cancelled x < 4000 := by
    unfold birthDeath45_5D_cancelled at hgt_neg45; linarith
  have hmono1 : birthDeath5D_cancelled x ≤ birthDeath12_5D_cancelled x := by
    unfold birthDeath12_5D_cancelled; nlinarith [sq_nonneg (x 1)]
  have hmono2 : birthDeath12_5D_cancelled x ≤ birthDeath01_5D_cancelled x := by
    rw [birthDeath01_cancelled_eq_5D_cancelled_add]; unfold birthDeath12_5D_cancelled
    nlinarith [sq_nonneg (x 0)]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- **5D 1/2-Handle Cancellation Cobordism Product Homeomorphism**:
Flowing along the normalized gradient of `birthDeath12_5D_cancelled` yields a product
homeomorphism `B₁₂ × [-4000, 4000] ≃ₜ W₁₂_block` containing `Metric.closedBall 0 15` (hence both
critical points `p₁, p₂`) and agreeing with the `birthDeath12_5D 1` gradient field on
`{x ∈ closedBall 0 32100 | 200 ≤ rPerpSq5 x}`! -/
theorem birthDeath12_5D_cobordism_product_homeomorph :
    let B : Set (Euc 5) :=
      {x | x ∈ Metric.closedBall (0 : Euc 5) 16020 ∧ birthDeath12_5D 1 x = -4000}
    ∃ (VF : CompactVectorField 5) (W_block : Set (Euc 5))
      (e : (B × Icc (-4000 : ℝ) 4000) ≃ₜ W_block),
      Metric.closedBall (0 : Euc 5) 15 ⊆ W_block ∧
      birthDeath5D_p2 ∈ W_block ∧
      birthDeath5D_p3 ∈ W_block ∧
      W_block ⊆ {x : Euc 5 | -4000 ≤ birthDeath12_5D 1 x ∧ birthDeath12_5D 1 x ≤ 4000} ∧
      (∀ b : B, ∀ t : Icc (-4000 : ℝ) 4000, (e (b, t)).1 = VF.globalFlow 0 (t.1 + 4000) b.1) ∧
      (∀ b : B, ∀ t : Icc (-4000 : ℝ) 4000, birthDeath12_5D_cancelled (e (b, t)).1 = t.1) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 5) 32100, 200 ≤ rPerpSq5 x →
        VF.V 0 x = (1 / ‖gradBirthDeath12_5D 1 x‖ ^ 2) • gradBirthDeath12_5D 1 x) := by
  intro B
  have hcanc := birthDeath12_5D_cancellation_interpolation
  have hbound_f : ∀ x ∈ Metric.closedBall (0 : Euc 5) 15, |birthDeath12_5D 1 x| < 4000 := by
    intro x hx
    obtain ⟨hp, hc⟩ := cubic_abs_bound_ball15_local hx
    have hcub := abs_le.mp hc
    rw [abs_lt]; unfold birthDeath12_5D
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3), sq_nonneg (x 4)]
  obtain ⟨VF, W_block, e, hball, hsub, he_eq, hG_eq, hV_eq⟩ :=
    cobordism_product_homeomorph_5d gradBirthDeath12_5D_cancelled_contDiff
      hasFDerivAt_birthDeath12_5D_cancelled hcanc.2.2.2.2 hcanc.2.1
      (fun x hx => birthDeath12_cancelled_abs_lt_4000 hx) hbound_f
  have hp1_mem : birthDeath5D_p2 ∈ Metric.closedBall (0 : Euc 5) 15 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖birthDeath5D_p2‖ ^ 2 = 1 := by rw [norm_sq_euc5]; simp [birthDeath5D_p2]
    nlinarith [norm_nonneg birthDeath5D_p2]
  have hp2_mem : birthDeath5D_p3 ∈ Metric.closedBall (0 : Euc 5) 15 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖birthDeath5D_p3‖ ^ 2 = 1 := by rw [norm_sq_euc5]; simp [birthDeath5D_p3]
    nlinarith [norm_nonneg birthDeath5D_p3]
  refine ⟨VF, W_block, e, hball, hball hp1_mem, hball hp2_mem, hsub, he_eq, hG_eq, ?_⟩
  intro x hx hperp
  rw [hV_eq x hx, (hcanc.2.2.1 x hperp).2]

/-! ### Dual 5D 3/4-Handle Cancellation Model (`birthDeath34_5D = -birthDeath12_5D`) -/

/-- Dual 5D 3/4-handle birth-death Morse family `birthDeath34_5D c x = -birthDeath12_5D c x`.
For `c = 1`, it has exact critical points `p₃ = (0, 0, -1, 0, 0)` (index 3, value `-2`) and
`p₄ = (0, 0, 1, 0, 0)` (index 4, value `+2`). -/
def birthDeath34_5D (c : ℝ) (x : Euc 5) : ℝ :=
  -(birthDeath12_5D c x)

/-- Explicit smooth compactly supported cancellation modification of `birthDeath34_5D 1`. -/
def birthDeath34_5D_cancelled (x : Euc 5) : ℝ :=
  -(birthDeath12_5D_cancelled x)

theorem birthDeath34_5D_critical_iff (c : ℝ) (x : Euc 5) :
    fderiv ℝ (birthDeath34_5D c) x = 0 ↔
      x 0 = 0 ∧ x 1 = 0 ∧ x 2 ^ 2 = c ∧ x 3 = 0 ∧ x 4 = 0 := by
  have hfd : fderiv ℝ (birthDeath34_5D c) x = -(fderiv ℝ (birthDeath12_5D c) x) := by
    have h := (hasFDerivAt_birthDeath12_5D c x).fun_neg
    unfold birthDeath34_5D
    rw [h.fderiv, (hasFDerivAt_birthDeath12_5D c x).fderiv]
  rw [hfd, neg_eq_zero]
  exact birthDeath12_5D_critical_iff c x

theorem birthDeath34_5D_cancellation_interpolation :
    ContDiff ℝ ∞ birthDeath34_5D_cancelled ∧
    (∀ x : Euc 5, x ∉ Metric.closedBall (0 : Euc 5) 15 →
      birthDeath34_5D_cancelled x = birthDeath34_5D 1 x) ∧
    (∀ x : Euc 5, 200 ≤ rPerpSq5 x →
      birthDeath34_5D_cancelled x = birthDeath34_5D 1 x) ∧
    (∀ x : Euc 5, fderiv ℝ birthDeath34_5D_cancelled x ≠ 0) := by
  have hcanc := birthDeath12_5D_cancellation_interpolation
  refine ⟨hcanc.1.neg,
    fun x hx => by unfold birthDeath34_5D_cancelled birthDeath34_5D; rw [hcanc.2.1 x hx],
    fun x hx => by unfold birthDeath34_5D_cancelled birthDeath34_5D; rw [(hcanc.2.2.1 x hx).1],
    fun x h0 => ?_⟩
  have hfd : fderiv ℝ birthDeath34_5D_cancelled x = -(fderiv ℝ birthDeath12_5D_cancelled x) := by
    have h := (hasFDerivAt_birthDeath12_5D_cancelled x).fun_neg
    unfold birthDeath34_5D_cancelled
    rw [h.fderiv, (hasFDerivAt_birthDeath12_5D_cancelled x).fderiv]
  rw [hfd, neg_eq_zero] at h0
  exact hcanc.2.2.2.1 x h0

/-- **5D 3/4-Handle Cancellation Cobordism Product Homeomorphism**:
Flowing along the normalized gradient of `birthDeath34_5D_cancelled` yields a product
homeomorphism `B₃₄ × [-4000, 4000] ≃ₜ W₃₄_block` containing `Metric.closedBall 0 15` (hence both
critical points `p₃, p₄`) and agreeing with the `birthDeath34_5D 1` gradient field on
`{x ∈ closedBall 0 32100 | 200 ≤ rPerpSq5 x}`! -/
theorem birthDeath34_5D_cobordism_product_homeomorph :
    let B : Set (Euc 5) :=
      {x | x ∈ Metric.closedBall (0 : Euc 5) 16020 ∧ birthDeath34_5D 1 x = -4000}
    ∃ (VF : CompactVectorField 5) (W_block : Set (Euc 5))
      (e : (B × Icc (-4000 : ℝ) 4000) ≃ₜ W_block),
      Metric.closedBall (0 : Euc 5) 15 ⊆ W_block ∧
      birthDeath5D_p3 ∈ W_block ∧
      birthDeath5D_p2 ∈ W_block ∧
      W_block ⊆ {x : Euc 5 | -4000 ≤ birthDeath34_5D 1 x ∧ birthDeath34_5D 1 x ≤ 4000} ∧
      (∀ b : B, ∀ t : Icc (-4000 : ℝ) 4000, (e (b, t)).1 = VF.globalFlow 0 (t.1 + 4000) b.1) ∧
      (∀ b : B, ∀ t : Icc (-4000 : ℝ) 4000, birthDeath34_5D_cancelled (e (b, t)).1 = t.1) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 5) 32100, 200 ≤ rPerpSq5 x →
        VF.V 0 x = (1 / ‖-(gradBirthDeath12_5D 1 x)‖ ^ 2) • -(gradBirthDeath12_5D 1 x)) := by
  intro B
  have hcanc := birthDeath12_5D_cancellation_interpolation
  have hG_fderiv : ∀ x, HasFDerivAt birthDeath34_5D_cancelled
      (innerSL ℝ (-(gradBirthDeath12_5D_cancelled x))) x := fun x => by
    have h := (hasFDerivAt_birthDeath12_5D_cancelled x).fun_neg
    unfold birthDeath34_5D_cancelled
    convert h using 1
    ext v; simp
  have hlower : ∀ x : Euc 5, (1 / 2 : ℝ) ≤ ‖-(gradBirthDeath12_5D_cancelled x)‖ := fun x => by
    rw [norm_neg]; exact hcanc.2.2.2.2 x
  have hbound_f : ∀ x ∈ Metric.closedBall (0 : Euc 5) 15, |birthDeath34_5D 1 x| < 4000 := by
    intro x hx
    unfold birthDeath34_5D; rw [abs_neg]
    obtain ⟨hp, hc⟩ := cubic_abs_bound_ball15_local hx
    have hcub := abs_le.mp hc
    rw [abs_lt]; unfold birthDeath12_5D
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3), sq_nonneg (x 4)]
  have hbound_G : ∀ x ∈ Metric.closedBall (0 : Euc 5) 15, |birthDeath34_5D_cancelled x| < 4000 := by
    intro x hx
    unfold birthDeath34_5D_cancelled; rw [abs_neg]
    exact birthDeath12_cancelled_abs_lt_4000 hx
  obtain ⟨VF, W_block, e, hball, hsub, he_eq, hG_eq, hV_eq⟩ :=
    cobordism_product_homeomorph_5d gradBirthDeath12_5D_cancelled_contDiff.neg
      hG_fderiv hlower
      (fun x hx => by unfold birthDeath34_5D_cancelled birthDeath34_5D; rw [hcanc.2.1 x hx])
      hbound_G hbound_f
  have hp3_mem : birthDeath5D_p3 ∈ Metric.closedBall (0 : Euc 5) 15 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖birthDeath5D_p3‖ ^ 2 = 1 := by rw [norm_sq_euc5]; simp [birthDeath5D_p3]
    nlinarith [norm_nonneg birthDeath5D_p3]
  have hp4_mem : birthDeath5D_p2 ∈ Metric.closedBall (0 : Euc 5) 15 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖birthDeath5D_p2‖ ^ 2 = 1 := by rw [norm_sq_euc5]; simp [birthDeath5D_p2]
    nlinarith [norm_nonneg birthDeath5D_p2]
  refine ⟨VF, W_block, e, hball, hball hp3_mem, hball hp4_mem, hsub, he_eq, hG_eq, ?_⟩
  intro x hx hperp
  rw [hV_eq x hx, (hcanc.2.2.1 x hperp).2]

end Part2BirthDeath12And34Models

/-! ## Part 3A — Closed-Form Polynomial-Arch Whitney Box, Collar-Glued Flat Whitney Charts
(Eliminating `∀ O, hB_charts O`!) & Simultaneous Topological Whitney Move -/

section Part3APolynomialArchWhitneyMove

/-! ### 1D Piecewise-Linear Shift Isotopy `plShift` / `plShiftInv` -/

/-- Closed-form piecewise-linear 1D shift fixing `(-∞, -3] ∪ [3, ∞)` pointwise and shifting
`y = 2` down to `2 - (3/2) a` (so `a = 1` carries `(-∞, 2]` into `(-∞, 1/2]`). -/
def plShift (a y : ℝ) : ℝ :=
  if y ≤ -3 then y
  else if y ≤ 2 then -3 + (5 - (3 / 2 : ℝ) * a) / 5 * (y + 3)
  else if y ≤ 3 then 3 - (1 + (3 / 2 : ℝ) * a) * (3 - y)
  else y

/-- Explicit closed-form inverse of `plShift a` for `a ∈ [0, 1]`. -/
def plShiftInv (a z : ℝ) : ℝ :=
  if z ≤ -3 then z
  else if z ≤ 2 - (3 / 2 : ℝ) * a then -3 + 5 / (5 - (3 / 2 : ℝ) * a) * (z + 3)
  else if z ≤ 3 then 3 - (3 - z) / (1 + (3 / 2 : ℝ) * a)
  else z

lemma plShift_zero (y : ℝ) : plShift 0 y = y := by
  unfold plShift
  split_ifs <;> ring

lemma plShift_of_abs_ge_three (a y : ℝ) (hy : 3 ≤ |y|) : plShift a y = y := by
  unfold plShift
  rcases le_abs.mp hy with hge | hle
  · have h1 : ¬ y ≤ -3 := by linarith
    have h2 : ¬ y ≤ 2 := by linarith
    by_cases h3 : y ≤ 3
    · have hy3 : y = 3 := le_antisymm h3 hge
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, hy3]; ring
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
  · have hy' : y ≤ -3 := by linarith
    rw [ite_eq_left hy']

lemma plShift_le_self {a : ℝ} (ha0 : 0 ≤ a) (y : ℝ) : plShift a y ≤ y := by
  unfold plShift
  split_ifs with h1 h2 h3
  · exact le_rfl
  · nlinarith
  · nlinarith
  · exact le_rfl

lemma plShift_one_le_half {y : ℝ} (hy : y ≤ 2) : plShift 1 y ≤ 1 / 2 := by
  unfold plShift
  by_cases h1 : y ≤ -3
  · rw [ite_eq_left h1]; linarith
  · rw [ite_eq_right h1, ite_eq_left hy]; linarith

lemma plShiftInv_plShift {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (y : ℝ) :
    plShiftInv a (plShift a y) = y := by
  have hd1 : 10 - 3 * a ≠ 0 := by linarith
  have hd2 : 2 + 3 * a ≠ 0 := by linarith
  have h5 : (5 - (3 / 2 : ℝ) * a) = (10 - 3 * a) / 2 := by ring
  have h1a : (1 + (3 / 2 : ℝ) * a) = (2 + 3 * a) / 2 := by ring
  unfold plShift plShiftInv
  by_cases hy1 : y ≤ -3
  · rw [ite_eq_left hy1, ite_eq_left hy1]
  · rw [ite_eq_right hy1]
    by_cases hy2 : y ≤ 2
    · rw [ite_eq_left hy2]
      have hgt : -3 < -3 + (5 - (3 / 2 : ℝ) * a) / 5 * (y + 3) := by nlinarith
      have hle : -3 + (5 - (3 / 2 : ℝ) * a) / 5 * (y + 3) ≤ 2 - (3 / 2 : ℝ) * a := by nlinarith
      rw [ite_eq_right (not_le.mpr hgt), ite_eq_left hle, h5]
      field_simp [hd1]; ring
    · rw [ite_eq_right hy2]
      by_cases hy3 : y ≤ 3
      · rw [ite_eq_left hy3]
        have hgt1 : -3 < 3 - (1 + (3 / 2 : ℝ) * a) * (3 - y) := by nlinarith
        have hgt2 : 2 - (3 / 2 : ℝ) * a < 3 - (1 + (3 / 2 : ℝ) * a) * (3 - y) := by nlinarith
        have hle3 : 3 - (1 + (3 / 2 : ℝ) * a) * (3 - y) ≤ 3 := by nlinarith
        rw [ite_eq_right (not_le.mpr hgt1), ite_eq_right (not_le.mpr hgt2), ite_eq_left hle3, h1a]
        field_simp [hd2]; ring
      · rw [ite_eq_right hy3, ite_eq_right (by linarith : ¬ y ≤ -3),
          ite_eq_right (by linarith : ¬ y ≤ 2 - (3 / 2 : ℝ) * a), ite_eq_right hy3]

lemma plShift_plShiftInv {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (z : ℝ) :
    plShift a (plShiftInv a z) = z := by
  have hd1 : 10 - 3 * a ≠ 0 := by linarith
  have hd2 : 2 + 3 * a ≠ 0 := by linarith
  have hd1_pos : 0 < 5 - (3 / 2 : ℝ) * a := by linarith
  have hd2_pos : 0 < 1 + (3 / 2 : ℝ) * a := by linarith
  have h5 : (5 - (3 / 2 : ℝ) * a) = (10 - 3 * a) / 2 := by ring
  have h1a : (1 + (3 / 2 : ℝ) * a) = (2 + 3 * a) / 2 := by ring
  unfold plShiftInv plShift
  by_cases hz1 : z ≤ -3
  · rw [ite_eq_left hz1, ite_eq_left hz1]
  · rw [ite_eq_right hz1]
    by_cases hz2 : z ≤ 2 - (3 / 2 : ℝ) * a
    · rw [ite_eq_left hz2]
      have hgt : -3 < -3 + 5 / (5 - (3 / 2 : ℝ) * a) * (z + 3) := by
        have hpos : 0 < 5 / (5 - (3 / 2 : ℝ) * a) * (z + 3) :=
          mul_pos (div_pos (by norm_num) hd1_pos) (by linarith)
        linarith
      have hle2 : -3 + 5 / (5 - (3 / 2 : ℝ) * a) * (z + 3) ≤ 2 := by
        have hmul : 5 / (5 - (3 / 2 : ℝ) * a) * (z + 3) ≤ 5 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hd1_pos]
          nlinarith
        linarith
      rw [ite_eq_right (not_le.mpr hgt), ite_eq_left hle2, h5]
      field_simp [hd1]; ring
    · rw [ite_eq_right hz2]
      by_cases hz3 : z ≤ 3
      · rw [ite_eq_left hz3]
        have hgt2 : 2 < 3 - (3 - z) / (1 + (3 / 2 : ℝ) * a) := by
          have hlt : (3 - z) / (1 + (3 / 2 : ℝ) * a) < 1 := by
            rw [div_lt_one hd2_pos]; linarith
          linarith
        have hle3 : 3 - (3 - z) / (1 + (3 / 2 : ℝ) * a) ≤ 3 := by
          have hnn : 0 ≤ (3 - z) / (1 + (3 / 2 : ℝ) * a) := div_nonneg (by linarith) hd2_pos.le
          linarith
        rw [ite_eq_right (by linarith : ¬ 3 - (3 - z) / (1 + (3 / 2 : ℝ) * a) ≤ -3),
          ite_eq_right (not_le.mpr hgt2), ite_eq_left hle3, h1a]
        field_simp [hd2]; ring
      · rw [ite_eq_right hz3, ite_eq_right (by linarith : ¬ z ≤ -3),
          ite_eq_right (by linarith : ¬ z ≤ 2), ite_eq_right hz3]

lemma continuous_plShift : Continuous (fun p : unitInterval × ℝ => plShift p.1.1 p.2) := by
  have hmid : Continuous (fun p : unitInterval × ℝ =>
      if p.2 ≤ 3 then 3 - (1 + (3 / 2 : ℝ) * p.1.1) * (3 - p.2) else p.2) :=
    Continuous.if_le (by fun_prop) continuous_snd continuous_snd continuous_const (fun p hp => by
      rw [hp]; ring)
  have hinner : Continuous (fun p : unitInterval × ℝ =>
      if p.2 ≤ 2 then -3 + (5 - (3 / 2 : ℝ) * p.1.1) / 5 * (p.2 + 3)
      else if p.2 ≤ 3 then 3 - (1 + (3 / 2 : ℝ) * p.1.1) * (3 - p.2) else p.2) :=
    Continuous.if_le (by fun_prop) hmid continuous_snd continuous_const (fun p hp => by
      have hle : p.2 ≤ 3 := by linarith
      rw [ite_eq_left hle, hp]; ring)
  unfold plShift
  exact Continuous.if_le continuous_snd hinner continuous_snd continuous_const (fun p hp => by
    have hle : p.2 ≤ 2 := by linarith
    rw [ite_eq_left hle, hp]; ring)

lemma continuous_plShiftInv : Continuous (fun p : unitInterval × ℝ => plShiftInv p.1.1 p.2) := by
  have hd1 : ∀ p : unitInterval × ℝ, 5 - (3 / 2 : ℝ) * p.1.1 ≠ 0 := fun p => by
    have := p.1.2.2; linarith
  have hd2 : ∀ p : unitInterval × ℝ, 1 + (3 / 2 : ℝ) * p.1.1 ≠ 0 := fun p => by
    have := p.1.2.1; linarith
  have h1 : Continuous (fun p : unitInterval × ℝ =>
      -3 + 5 / (5 - (3 / 2 : ℝ) * p.1.1) * (p.2 + 3)) :=
    continuous_const.add
      ((continuous_const.div (continuous_const.sub (continuous_const.mul
        (continuous_subtype_val.comp continuous_fst))) hd1).mul (continuous_snd.add continuous_const))
  have h2 : Continuous (fun p : unitInterval × ℝ =>
      3 - (3 - p.2) / (1 + (3 / 2 : ℝ) * p.1.1)) :=
    continuous_const.sub
      ((continuous_const.sub continuous_snd).div
        (continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_fst))) hd2)
  have hmid : Continuous (fun p : unitInterval × ℝ =>
      if p.2 ≤ 3 then 3 - (3 - p.2) / (1 + (3 / 2 : ℝ) * p.1.1) else p.2) :=
    Continuous.if_le h2 continuous_snd continuous_snd continuous_const (fun p hp => by
      rw [hp]; simp)
  have hinner : Continuous (fun p : unitInterval × ℝ =>
      if p.2 ≤ 2 - (3 / 2 : ℝ) * p.1.1 then
        -3 + 5 / (5 - (3 / 2 : ℝ) * p.1.1) * (p.2 + 3)
      else if p.2 ≤ 3 then 3 - (3 - p.2) / (1 + (3 / 2 : ℝ) * p.1.1) else p.2) :=
    Continuous.if_le h1 hmid continuous_snd
      (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))
      (fun p hp => by
        have hle3 : p.2 ≤ 3 := by linarith [p.1.2.1]
        rw [ite_eq_left hle3, hp]
        have hne1 : 10 - 3 * p.1.1 ≠ 0 := by linarith [p.1.2.2]
        have hne2 : 2 + 3 * p.1.1 ≠ 0 := by linarith [p.1.2.1]
        have h5 : (5 - (3 / 2 : ℝ) * p.1.1) = (10 - 3 * p.1.1) / 2 := by ring
        have h1a : (1 + (3 / 2 : ℝ) * p.1.1) = (2 + 3 * p.1.1) / 2 := by ring
        rw [h5, h1a]
        field_simp [hne1, hne2]
        ring)
  unfold plShiftInv
  exact Continuous.if_le continuous_snd hinner continuous_snd continuous_const (fun p hp => by
    have hle : p.2 ≤ 2 - (3 / 2 : ℝ) * p.1.1 := by linarith [p.1.2.2]
    rw [ite_eq_left hle, hp]; simp)

/-! ### Round-Normal Polynomial-Arch Whitney Box & Closed-Form Whitney Isotopy -/

/-- Round-normal Whitney model box `[-3/2, 3/2] × [-3, 3] × D² ⊂ Euc 4`. -/
def whitneyModelBox : Set (Euc 4) :=
  {x : Euc 4 | |x 0| ≤ 3 / 2 ∧ |x 1| ≤ 3 ∧ x 2 ^ 2 + x 3 ^ 2 ≤ 1}

/-- Open interior `(-3/2, 3/2) × (-3, 3) × OpenD2 ⊂ whitneyModelBox`. -/
def whitneyModelBoxInt : Set (Euc 4) :=
  {x : Euc 4 | |x 0| < 3 / 2 ∧ |x 1| < 3 ∧ x 2 ^ 2 + x 3 ^ 2 < 1}

/-- Polynomial-arch model sheet A: `{x ∈ whitneyModelBox | x₁ = 2 - 2 x₀² ∧ x₃ = 0}`. -/
def whitneyModelSheetA : Set (Euc 4) :=
  {x : Euc 4 | x ∈ whitneyModelBox ∧ x 1 = 2 - 2 * x 0 ^ 2 ∧ x 3 = 0}

/-- Flat model sheet B: `{x ∈ whitneyModelBox | x₁ = 1 ∧ x₂ = 0}`. -/
def whitneyModelSheetB : Set (Euc 4) :=
  {x : Euc 4 | x ∈ whitneyModelBox ∧ x 1 = 1 ∧ x 2 = 0}

lemma whitneyModelBoxInt_subset_box : whitneyModelBoxInt ⊆ whitneyModelBox :=
  fun _ hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩

lemma isOpen_whitneyModelBoxInt : IsOpen whitneyModelBoxInt := by
  have hc0 : Continuous (fun x : Euc 4 => |x 0|) := (PiLp.continuous_apply 2 _ 0).abs
  have hc1 : Continuous (fun x : Euc 4 => |x 1|) := (PiLp.continuous_apply 2 _ 1).abs
  have hc23 : Continuous (fun x : Euc 4 => x 2 ^ 2 + x 3 ^ 2) :=
    ((PiLp.continuous_apply 2 _ 2).pow 2).add ((PiLp.continuous_apply 2 _ 3).pow 2)
  exact (isOpen_lt hc0 continuous_const).inter
    ((isOpen_lt hc1 continuous_const).inter (isOpen_lt hc23 continuous_const))

lemma isClosed_whitneyModelBox : IsClosed whitneyModelBox := by
  have hc0 : Continuous (fun x : Euc 4 => |x 0|) := (PiLp.continuous_apply 2 _ 0).abs
  have hc1 : Continuous (fun x : Euc 4 => |x 1|) := (PiLp.continuous_apply 2 _ 1).abs
  have hc23 : Continuous (fun x : Euc 4 => x 2 ^ 2 + x 3 ^ 2) :=
    ((PiLp.continuous_apply 2 _ 2).pow 2).add ((PiLp.continuous_apply 2 _ 3).pow 2)
  exact (isClosed_le hc0 continuous_const).inter
    ((isClosed_le hc1 continuous_const).inter (isClosed_le hc23 continuous_const))

lemma isCompact_whitneyModelBox : IsCompact whitneyModelBox := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Euc 4) 4)
    isClosed_whitneyModelBox ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ 4 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 : x 0 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by nlinarith [abs_le.mp hx.1]
    have h1 : x 1 ^ 2 ≤ 3 ^ 2 := by nlinarith [abs_le.mp hx.2.1]
    linarith [hx.2.2]
  nlinarith [norm_nonneg x]

lemma whitneyModelSheetA_inter_B_subset_int :
    whitneyModelSheetA ∩ whitneyModelSheetB ⊆ whitneyModelBoxInt := by
  rintro x ⟨⟨_, hA1, hA3⟩, ⟨_, hB1, hB2⟩⟩
  have hx0sq : x 0 ^ 2 = 1 / 2 := by linarith
  have hx0 : |x 0| < 3 / 2 := by
    rw [abs_lt]
    constructor <;> nlinarith
  have hx1 : |x 1| < 3 := by rw [hB1]; norm_num
  have hx23 : x 2 ^ 2 + x 3 ^ 2 < 1 := by rw [hB2, hA3]; norm_num
  exact ⟨hx0, hx1, hx23⟩

/-- Piecewise-linear amplitude in `x₀`: equals `1` on `|x₀| ≤ 1` and `0` on `|x₀| ≥ 3/2`. -/
def whitneyAmp0 (u : ℝ) : ℝ := max 0 (min 1 (3 - 2 * |u|))

/-- Piecewise-polynomial amplitude in `(x₂, x₃)`: equals `1` on `x₂² + x₃² ≤ 1/2` and `0` on
`x₂² + x₃² ≥ 1`. -/
def whitneyAmpPerp (v₂ v₃ : ℝ) : ℝ := max 0 (min 1 (2 - 2 * (v₂ ^ 2 + v₃ ^ 2)))

/-- Total shift amplitude `a(t, x) ∈ [0, 1]` depending ONLY on `(t, x₀, x₂, x₃)`. -/
def whitneyAmp (t : unitInterval) (x : Euc 4) : unitInterval :=
  ⟨t.1 * whitneyAmp0 (x 0) * whitneyAmpPerp (x 2) (x 3),
    mul_nonneg (mul_nonneg t.2.1 (le_max_left _ _)) (le_max_left _ _),
    by
      have h0 : whitneyAmp0 (x 0) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have hp : whitneyAmpPerp (x 2) (x 3) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have h0nn : 0 ≤ whitneyAmp0 (x 0) := le_max_left _ _
      have hpnn : 0 ≤ whitneyAmpPerp (x 2) (x 3) := le_max_left _ _
      have ht0 : t.1 * whitneyAmp0 (x 0) ≤ 1 := by nlinarith [t.2.1, t.2.2]
      have ht0nn : 0 ≤ t.1 * whitneyAmp0 (x 0) := mul_nonneg t.2.1 h0nn
      nlinarith⟩

lemma continuous_whitneyAmp : Continuous (fun p : unitInterval × Euc 4 => whitneyAmp p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  have hc0 : Continuous (fun p : unitInterval × Euc 4 => whitneyAmp0 (p.2 0)) :=
    continuous_const.max (continuous_const.min
      (continuous_const.sub (continuous_const.mul
        ((PiLp.continuous_apply 2 _ 0).comp continuous_snd).abs)))
  have hcp : Continuous (fun p : unitInterval × Euc 4 => whitneyAmpPerp (p.2 2) (p.2 3)) :=
    continuous_const.max (continuous_const.min
      (continuous_const.sub (continuous_const.mul
        ((((PiLp.continuous_apply 2 _ 2).comp continuous_snd).pow 2).add
          (((PiLp.continuous_apply 2 _ 3).comp continuous_snd).pow 2)))))
  exact ((continuous_subtype_val.comp continuous_fst).mul hc0).mul hcp

/-- **Closed-Form Model Whitney Move Isotopy (`whitneyBoxIsotopy : GlobalIsotopy (Euc 4)`)**:
Supported strictly inside `whitneyModelBoxInt` (fixing `whitneyModelBoxIntᶜ` pointwise at all
times `t ∈ [0, 1]`), with explicit closed-form inverse and ZERO ODEs! -/
def whitneyBoxIsotopy : GlobalIsotopy (Euc 4) where
  homeo t :=
    { toFun := fun x => WithLp.toLp 2 ![x 0, plShift (whitneyAmp t x).1 (x 1), x 2, x 3]
      invFun := fun y => WithLp.toLp 2 ![y 0, plShiftInv (whitneyAmp t y).1 (y 1), y 2, y 3]
      left_inv := fun x => by
        have hamp : whitneyAmp t (WithLp.toLp 2 ![x 0, plShift (whitneyAmp t x).1 (x 1), x 2, x 3]) =
            whitneyAmp t x := by
          apply Subtype.ext; simp [whitneyAmp]
        ext i; fin_cases i
        · rfl
        · change plShiftInv (whitneyAmp t _).1 (plShift (whitneyAmp t x).1 (x 1)) = x 1
          rw [hamp]
          exact plShiftInv_plShift (whitneyAmp t x).2.1 (whitneyAmp t x).2.2 (x 1)
        · rfl
        · rfl
      right_inv := fun y => by
        have hamp : whitneyAmp t (WithLp.toLp 2 ![y 0, plShiftInv (whitneyAmp t y).1 (y 1), y 2, y 3]) =
            whitneyAmp t y := by
          apply Subtype.ext; simp [whitneyAmp]
        ext i; fin_cases i
        · rfl
        · change plShift (whitneyAmp t _).1 (plShiftInv (whitneyAmp t y).1 (y 1)) = y 1
          rw [hamp]
          exact plShift_plShiftInv (whitneyAmp t y).2.1 (whitneyAmp t y).2.2 (y 1)
        · rfl
        · rfl
      continuous_toFun := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact PiLp.continuous_apply 2 _ 0
        · exact continuous_plShift.comp
            ((continuous_whitneyAmp.comp (continuous_const.prodMk continuous_id)).prodMk
              (PiLp.continuous_apply 2 _ 1))
        · exact PiLp.continuous_apply 2 _ 2
        · exact PiLp.continuous_apply 2 _ 3
      continuous_invFun := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact PiLp.continuous_apply 2 _ 0
        · exact continuous_plShiftInv.comp
            ((continuous_whitneyAmp.comp (continuous_const.prodMk continuous_id)).prodMk
              (PiLp.continuous_apply 2 _ 1))
        · exact PiLp.continuous_apply 2 _ 2
        · exact PiLp.continuous_apply 2 _ 3 }
  homeo_zero := by
    ext x i
    fin_cases i
    · rfl
    · change plShift (whitneyAmp 0 x).1 (x 1) = x 1
      have h0 : (whitneyAmp 0 x).1 = 0 := by simp [whitneyAmp]
      rw [h0, plShift_zero]
    · rfl
    · rfl
  continuous_fwd := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (PiLp.continuous_apply 2 _ 0).comp continuous_snd
    · exact continuous_plShift.comp
        (continuous_whitneyAmp.prodMk ((PiLp.continuous_apply 2 _ 1).comp continuous_snd))
    · exact (PiLp.continuous_apply 2 _ 2).comp continuous_snd
    · exact (PiLp.continuous_apply 2 _ 3).comp continuous_snd
  continuous_bwd := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (PiLp.continuous_apply 2 _ 0).comp continuous_snd
    · exact continuous_plShiftInv.comp
        (continuous_whitneyAmp.prodMk ((PiLp.continuous_apply 2 _ 1).comp continuous_snd))
    · exact (PiLp.continuous_apply 2 _ 2).comp continuous_snd
    · exact (PiLp.continuous_apply 2 _ 3).comp continuous_snd

lemma whitneyBoxIsotopy_fix_outside (t : unitInterval) (x : Euc 4)
    (hx : x ∉ whitneyModelBoxInt) : whitneyBoxIsotopy.homeo t x = x := by
  have hor : 3 / 2 ≤ |x 0| ∨ 3 ≤ |x 1| ∨ 1 ≤ x 2 ^ 2 + x 3 ^ 2 := by
    by_contra h
    push Not at h
    exact hx ⟨h.1, h.2.1, h.2.2⟩
  ext i; fin_cases i
  · rfl
  · change plShift (whitneyAmp t x).1 (x 1) = x 1
    rcases hor with h0 | h1 | h23
    · have ha0 : whitneyAmp0 (x 0) = 0 := by
        unfold whitneyAmp0
        have : min 1 (3 - 2 * |x 0|) ≤ 0 := (min_le_right _ _).trans (by linarith)
        exact max_eq_left this
      have hamp0 : (whitneyAmp t x).1 = 0 := by simp [whitneyAmp, ha0]
      rw [hamp0, plShift_zero]
    · exact plShift_of_abs_ge_three _ _ h1
    · have hap : whitneyAmpPerp (x 2) (x 3) = 0 := by
        unfold whitneyAmpPerp
        have : min 1 (2 - 2 * (x 2 ^ 2 + x 3 ^ 2)) ≤ 0 := (min_le_right _ _).trans (by linarith)
        exact max_eq_left this
      have hamp0 : (whitneyAmp t x).1 = 0 := by simp [whitneyAmp, hap]
      rw [hamp0, plShift_zero]
  · rfl
  · rfl

/-- **Exact Whitney Move Sheet Separation**: at `t = 1`, `whitneyBoxIsotopy` pushes
`whitneyModelSheetA` completely off `whitneyModelSheetB`! -/
theorem whitneyBoxIsotopy_disjoint_sheets :
    Disjoint ((whitneyBoxIsotopy.homeo 1) '' whitneyModelSheetA) whitneyModelSheetB := by
  rw [Set.disjoint_left]
  rintro y ⟨x, ⟨_, hA1, hA3⟩, rfl⟩ ⟨_, hB1, hB2⟩
  have hx2 : x 2 = 0 := hB2
  have hx1_eq : plShift (whitneyAmp 1 x).1 (x 1) = 1 := hB1
  by_cases hx0 : |x 0| ≤ 1
  · have hamp0 : whitneyAmp0 (x 0) = 1 := by
      unfold whitneyAmp0
      have h1 : min 1 (3 - 2 * |x 0|) = 1 := min_eq_left (by linarith)
      rw [h1]; norm_num
    have hampp : whitneyAmpPerp (x 2) (x 3) = 1 := by
      unfold whitneyAmpPerp
      rw [hx2, hA3]; norm_num
    have hamp1 : (whitneyAmp 1 x).1 = 1 := by
      change (1 : ℝ) * whitneyAmp0 (x 0) * whitneyAmpPerp (x 2) (x 3) = 1
      rw [hamp0, hampp]; ring
    have hx1_le2 : x 1 ≤ 2 := by nlinarith [sq_nonneg (x 0)]
    have hle : plShift (whitneyAmp 1 x).1 (x 1) ≤ 1 / 2 := by
      rw [hamp1]; exact plShift_one_le_half hx1_le2
    linarith
  · have hgt : 1 < |x 0| := lt_of_not_ge hx0
    have hsq : 1 < x 0 ^ 2 := by nlinarith [sq_abs (x 0)]
    have hx1_neg : x 1 < 0 := by linarith
    have hle : plShift (whitneyAmp 1 x).1 (x 1) ≤ x 1 :=
      plShift_le_self (whitneyAmp 1 x).2.1 (x 1)
    linarith

/-! ### Inner Framed Whitney Disk & Outer Collar Decomposition of `whitneyModelBox` -/

/-- Explicit affine embedding of `StandardHandle = D² × D²` as the inner framed Whitney disk
`{x ∈ whitneyModelBox | x₀² + (x₁ - 3/2)² ≤ (1/8)²}` (strictly disjoint from BOTH model sheets!). -/
def whitneyInnerParam (p : StandardHandle) : Euc 4 :=
  WithLp.toLp 2 ![
    (1 / 8 : ℝ) * (p.1 : Euc 2) 0,
    3 / 2 + (1 / 8 : ℝ) * (p.1 : Euc 2) 1,
    (p.2 : Euc 2) 0,
    (p.2 : Euc 2) 1]

/-- Outer collar of `whitneyModelBox`: complement of the open inner Whitney disk. -/
def whitneyModelOuterCollar : Set (Euc 4) :=
  {x : Euc 4 | x ∈ whitneyModelBox ∧ (1 / 8 : ℝ) ^ 2 ≤ x 0 ^ 2 + (x 1 - 3 / 2) ^ 2}

/-- Strict outer collar (disjoint from `Set.range whitneyInnerParam`, serving as obstacle to `W_int`). -/
def whitneyModelOuterOpen : Set (Euc 4) :=
  {x : Euc 4 | x ∈ whitneyModelBox ∧ (1 / 8 : ℝ) ^ 2 < x 0 ^ 2 + (x 1 - 3 / 2) ^ 2}

lemma continuous_whitneyInnerParam : Continuous whitneyInnerParam := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_fst))
  · exact continuous_const.add (continuous_const.mul
      ((PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_fst)))
  · exact (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)
  · exact (PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_snd)

lemma whitneyInnerParam_injective : Function.Injective whitneyInnerParam := by
  intro p q h
  have h0 := congrArg (fun v : Euc 4 => v 0) h
  have h1 := congrArg (fun v : Euc 4 => v 1) h
  have h2 := congrArg (fun v : Euc 4 => v 2) h
  have h3 := congrArg (fun v : Euc 4 => v 3) h
  simp only [whitneyInnerParam, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2 h3
  apply Prod.ext
  · apply Subtype.ext; ext i; fin_cases i <;> dsimp <;> linarith
  · apply Subtype.ext; ext i; fin_cases i <;> dsimp <;> linarith

lemma whitneyInnerParam_range_eq :
    Set.range whitneyInnerParam =
      {x : Euc 4 | x ∈ whitneyModelBox ∧ x 0 ^ 2 + (x 1 - 3 / 2) ^ 2 ≤ (1 / 8 : ℝ) ^ 2} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    have hp1 : (p.1 : Euc 2) 0 ^ 2 + (p.1 : Euc 2) 1 ^ 2 ≤ 1 := by
      have hn : ‖(p.1 : Euc 2)‖ ≤ 1 := by
        have h := p.1.2; rw [Metric.mem_closedBall, dist_zero_right] at h; exact h
      have hsq := EuclideanSpace.norm_sq_eq (p.1 : Euc 2)
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hsq
      nlinarith [norm_nonneg (p.1 : Euc 2)]
    have hp2 : (p.2 : Euc 2) 0 ^ 2 + (p.2 : Euc 2) 1 ^ 2 ≤ 1 := by
      have hn : ‖(p.2 : Euc 2)‖ ≤ 1 := by
        have h := p.2.2; rw [Metric.mem_closedBall, dist_zero_right] at h; exact h
      have hsq := EuclideanSpace.norm_sq_eq (p.2 : Euc 2)
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hsq
      nlinarith [norm_nonneg (p.2 : Euc 2)]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [whitneyInnerParam, WithLp.ofLp_toLp, Matrix.cons_val_zero]
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((p.1 : Euc 2) 0), sq_nonneg ((p.1 : Euc 2) 1)]
    · simp only [whitneyInnerParam, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((p.1 : Euc 2) 0), sq_nonneg ((p.1 : Euc 2) 1)]
    · simpa [whitneyInnerParam] using hp2
    · simp only [whitneyInnerParam, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
  · rintro ⟨⟨_, _, hx23⟩, hx01⟩
    let u : ClosedD2 := ⟨WithLp.toLp 2 ![8 * x 0, 8 * (x 1 - 3 / 2)], by
      rw [ClosedD2, Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖(WithLp.toLp 2 ![8 * x 0, 8 * (x 1 - 3 / 2)] : Euc 2)‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith
      nlinarith [norm_nonneg (WithLp.toLp 2 ![8 * x 0, 8 * (x 1 - 3 / 2)] : Euc 2)]⟩
    let v : ClosedD2 := ⟨WithLp.toLp 2 ![x 2, x 3], by
      rw [ClosedD2, Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖(WithLp.toLp 2 ![x 2, x 3] : Euc 2)‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact hx23
      nlinarith [norm_nonneg (WithLp.toLp 2 ![x 2, x 3] : Euc 2)]⟩
    refine ⟨(u, v), ?_⟩
    ext i; fin_cases i
    · simp [whitneyInnerParam, u]
    · simp [whitneyInnerParam, u]
    · simp [whitneyInnerParam, v]
    · simp [whitneyInnerParam, v]

lemma whitneyInnerParam_attaching_iff (p : StandardHandle) :
    p ∈ attachingRegion ↔
      (whitneyInnerParam p) 0 ^ 2 + ((whitneyInnerParam p) 1 - 3 / 2) ^ 2 = (1 / 8 : ℝ) ^ 2 := by
  have hsq : ‖(p.1 : Euc 2)‖ ^ 2 = (p.1 : Euc 2) 0 ^ 2 + (p.1 : Euc 2) 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  have hmem : p ∈ attachingRegion ↔ ‖(p.1 : Euc 2)‖ = 1 := by
    simp [attachingRegion]
  rw [hmem]
  simp only [whitneyInnerParam, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro h; nlinarith [hsq]
  · intro h; nlinarith [hsq, norm_nonneg (p.1 : Euc 2)]

lemma whitneyInnerParam_mem_outerCollar_of_attaching (p : attachingRegion) :
    whitneyInnerParam p.1 ∈ whitneyModelOuterCollar := by
  have hr : whitneyInnerParam p.1 ∈ Set.range whitneyInnerParam := ⟨p.1, rfl⟩
  rw [whitneyInnerParam_range_eq] at hr
  exact ⟨hr.1, le_of_eq ((whitneyInnerParam_attaching_iff p.1).mp p.2).symm⟩

lemma whitneyInnerParam_disjoint_sheets :
    Disjoint (Set.range whitneyInnerParam) (whitneyModelSheetA ∪ whitneyModelSheetB) := by
  rw [whitneyInnerParam_range_eq, Set.disjoint_left]
  rintro x ⟨_, hx01⟩ (⟨_, hA1, _⟩ | ⟨_, hB1, _⟩)
  · have hx0 : x 0 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 1 - 3 / 2)]
    have hx1 : x 1 ≤ 3 / 2 + 1 / 8 := by nlinarith [sq_nonneg (x 0)]
    nlinarith
  · have hx1 : 3 / 2 - 1 / 8 ≤ x 1 := by nlinarith [sq_nonneg (x 0)]
    linarith

lemma isClosed_whitneyModelOuterCollar : IsClosed whitneyModelOuterCollar := by
  have hc : Continuous (fun x : Euc 4 => x 0 ^ 2 + (x 1 - 3 / 2) ^ 2) :=
    ((PiLp.continuous_apply 2 _ 0).pow 2).add
      (((PiLp.continuous_apply 2 _ 1).sub continuous_const).pow 2)
  exact isClosed_whitneyModelBox.inter (isClosed_le continuous_const hc)

lemma isCompact_whitneyModelOuterCollar : IsCompact whitneyModelOuterCollar :=
  isCompact_whitneyModelBox.of_isClosed_subset isClosed_whitneyModelOuterCollar (fun _ h => h.1)

/-! ### GlobalIsotopy Combinators (`trans`, Open-Support Pushforward, Locally-Finite Pasting) -/

/-- Composition of two global isotopies `(F.homeo t).trans (G.homeo t)`. -/
def GlobalIsotopy.trans {M : Type*} [TopologicalSpace M]
    (F G : GlobalIsotopy M) : GlobalIsotopy M where
  homeo t := (F.homeo t).trans (G.homeo t)
  homeo_zero := by rw [F.homeo_zero, G.homeo_zero]; rfl
  continuous_fwd := G.continuous_fwd.comp (continuous_fst.prodMk F.continuous_fwd)
  continuous_bwd := F.continuous_bwd.comp (continuous_fst.prodMk G.continuous_bwd)

/-- Pushforward of a global isotopy on `Euc 4` supported inside `U₀ ⊆ K₀` across a continuous
injective map `ψ : K₀ → M` from a compact set `K₀ ⊆ Euc 4` into a T2 space `M` such that
`ψ '' {x : K₀ | x.1 ∈ U₀}` is open in `M` (certified by 4D Invariance of Domain!).
Fixes `(ψ '' {x : K₀ | x.1 ∈ U₀})ᶜ` pointwise at ALL times `t ∈ [0, 1]`. -/
def pushforwardGlobalIsotopyCompactBox {M : Type*} [TopologicalSpace M] [T2Space M]
    {K₀ U₀ : Set (Euc 4)} (hK₀_cpt : IsCompact K₀) (hU₀_sub : U₀ ⊆ K₀)
    (ψ : K₀ → M) (hψ_cont : Continuous ψ) (hψ_inj : Function.Injective ψ)
    (hψU₀_open : IsOpen (ψ '' {x : K₀ | x.1 ∈ U₀}))
    (F₀ : GlobalIsotopy (Euc 4))
    (hFix : ∀ (t : unitInterval) (x : Euc 4), x ∉ U₀ → F₀.homeo t x = x) :
    GlobalIsotopy M := by
  classical
  haveI : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀_cpt
  let eK : K₀ ≃ₜ Set.range ψ :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective ψ hψ_inj)
      (continuous_induced_rng.mpr hψ_cont)
  have hK_closed : IsClosed (Set.range ψ) := (isCompact_range hψ_cont).isClosed
  let U_M : Set M := ψ '' {x : K₀ | x.1 ∈ U₀}
  have hUc_closed : IsClosed (U_Mᶜ) := hψU₀_open.isClosed_compl
  have hMapsK : ∀ (t : unitInterval) (x : K₀), F₀.homeo t x.1 ∈ K₀ := fun t x => by
    by_cases hx : x.1 ∈ U₀
    · by_contra hnotK
      have hnotU : F₀.homeo t x.1 ∉ U₀ := fun hu => hnotK (hU₀_sub hu)
      have hfix := hFix t (F₀.homeo t x.1) hnotU
      have heq : F₀.homeo t x.1 = x.1 := (F₀.homeo t).injective hfix
      rw [heq] at hnotU
      exact hnotU hx
    · rw [hFix t x.1 hx]; exact x.2
  have hMapsK_symm : ∀ (t : unitInterval) (x : K₀), (F₀.homeo t).symm x.1 ∈ K₀ := fun t x => by
    by_cases hx : x.1 ∈ U₀
    · by_contra hnotK
      have hnotU : (F₀.homeo t).symm x.1 ∉ U₀ := fun hu => hnotK (hU₀_sub hu)
      have hfix := hFix t ((F₀.homeo t).symm x.1) hnotU
      rw [(F₀.homeo t).apply_symm_apply] at hfix
      exact hnotU (hfix ▸ hx)
    · have hfix := hFix t x.1 hx
      have hinv : (F₀.homeo t).symm x.1 = x.1 := by
        have := congrArg (F₀.homeo t).symm hfix
        simpa using this.symm
      rw [hinv]; exact x.2
  let fwd : unitInterval → M → M := fun t m =>
    if hm : m ∈ Set.range ψ then
      ψ ⟨F₀.homeo t (eK.symm ⟨m, hm⟩).1, hMapsK t (eK.symm ⟨m, hm⟩)⟩
    else m
  let bwd : unitInterval → M → M := fun t m =>
    if hm : m ∈ Set.range ψ then
      ψ ⟨(F₀.homeo t).symm (eK.symm ⟨m, hm⟩).1, hMapsK_symm t (eK.symm ⟨m, hm⟩)⟩
    else m
  have hfwd_ψ : ∀ (t : unitInterval) (x : K₀),
      fwd t (ψ x) = ψ ⟨F₀.homeo t x.1, hMapsK t x⟩ := fun t x => by
    have hm : ψ x ∈ Set.range ψ := ⟨x, rfl⟩
    dsimp only [fwd]; rw [dite_eq_left hm]
    have hsym : eK.symm ⟨ψ x, hm⟩ = x := by
      apply eK.injective; rw [eK.apply_symm_apply]; rfl
    rw [hsym]
  have hbwd_ψ : ∀ (t : unitInterval) (x : K₀),
      bwd t (ψ x) = ψ ⟨(F₀.homeo t).symm x.1, hMapsK_symm t x⟩ := fun t x => by
    have hm : ψ x ∈ Set.range ψ := ⟨x, rfl⟩
    dsimp only [bwd]; rw [dite_eq_left hm]
    have hsym : eK.symm ⟨ψ x, hm⟩ = x := by
      apply eK.injective; rw [eK.apply_symm_apply]; rfl
    rw [hsym]
  have hfwd_out : ∀ (t : unitInterval) (m : M), m ∉ U_M → fwd t m = m := fun t m hm => by
    by_cases hR : m ∈ Set.range ψ
    · rcases hR with ⟨x, rfl⟩
      have hx_notU : x.1 ∉ U₀ := fun hxU => hm ⟨x, hxU, rfl⟩
      rw [hfwd_ψ]
      congr 1; apply Subtype.ext; exact hFix t x.1 hx_notU
    · dsimp only [fwd]; exact dite_eq_right hR
  have hbwd_out : ∀ (t : unitInterval) (m : M), m ∉ U_M → bwd t m = m := fun t m hm => by
    by_cases hR : m ∈ Set.range ψ
    · rcases hR with ⟨x, rfl⟩
      have hx_notU : x.1 ∉ U₀ := fun hxU => hm ⟨x, hxU, rfl⟩
      rw [hbwd_ψ]
      congr 1; apply Subtype.ext
      have hfix := hFix t x.1 hx_notU
      have := congrArg (F₀.homeo t).symm hfix
      simpa using this.symm
    · dsimp only [bwd]; exact dite_eq_right hR
  have hcont_two : ∀ (g : unitInterval × M → M),
      ContinuousOn g (Set.univ ×ˢ Set.range ψ) →
      ContinuousOn g (Set.univ ×ˢ U_Mᶜ) →
      Continuous g := by
    intro g hc1 hc2
    have hcov : (Set.univ ×ˢ Set.range ψ : Set (unitInterval × M)) ∪ (Set.univ ×ˢ U_Mᶜ) = Set.univ := by
      ext ⟨t, m⟩
      simp only [mem_union, mem_prod, mem_univ, true_and, mem_compl_iff, iff_true]
      by_cases hm : m ∈ U_M
      · left; rcases hm with ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
      · right; exact hm
    rw [continuous_iff_isClosed]
    intro S hS
    have hEq : g ⁻¹' S =
        ((Set.univ ×ˢ Set.range ψ) ∩ g ⁻¹' S) ∪ ((Set.univ ×ˢ U_Mᶜ) ∩ g ⁻¹' S) := by
      ext p
      have hp : p ∈ (Set.univ ×ˢ Set.range ψ) ∪ (Set.univ ×ˢ U_Mᶜ) := hcov.symm ▸ mem_univ p
      simp only [mem_union, mem_inter_iff, mem_preimage]
      rcases hp with h | h <;> tauto
    rw [hEq]
    exact (hc1.preimage_isClosed_of_isClosed (isClosed_univ.prod hK_closed) hS).union
      (hc2.preimage_isClosed_of_isClosed (isClosed_univ.prod hUc_closed) hS)
  have hcont_fwd : Continuous (fun p : unitInterval × M => fwd p.1 p.2) := by
    refine hcont_two _ ?_ ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      have heq : (Set.univ ×ˢ Set.range ψ).domRestrict (fun p : unitInterval × M => fwd p.1 p.2) =
          fun q : (Set.univ ×ˢ Set.range ψ : Set (unitInterval × M)) =>
            ψ ⟨F₀.homeo q.1.1 (eK.symm ⟨q.1.2, q.2.2⟩).1, hMapsK q.1.1 (eK.symm ⟨q.1.2, q.2.2⟩)⟩ := by
        ext q; dsimp only [Set.domRestrict, fwd]; exact dite_eq_left q.2.2
      rw [heq]
      exact hψ_cont.comp (Continuous.subtype_mk
        (F₀.continuous_fwd.comp
          ((continuous_fst.comp continuous_subtype_val).prodMk
            (continuous_subtype_val.comp (eK.symm.continuous.comp
              (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) (fun q => q.2.2)))))) _)
    · exact continuous_snd.continuousOn.congr fun p hp => hfwd_out p.1 p.2 hp.2
  have hcont_bwd : Continuous (fun p : unitInterval × M => bwd p.1 p.2) := by
    refine hcont_two _ ?_ ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      have heq : (Set.univ ×ˢ Set.range ψ).domRestrict (fun p : unitInterval × M => bwd p.1 p.2) =
          fun q : (Set.univ ×ˢ Set.range ψ : Set (unitInterval × M)) =>
            ψ ⟨(F₀.homeo q.1.1).symm (eK.symm ⟨q.1.2, q.2.2⟩).1,
              hMapsK_symm q.1.1 (eK.symm ⟨q.1.2, q.2.2⟩)⟩ := by
        ext q; dsimp only [Set.domRestrict, bwd]; exact dite_eq_left q.2.2
      rw [heq]
      exact hψ_cont.comp (Continuous.subtype_mk
        (F₀.continuous_bwd.comp
          ((continuous_fst.comp continuous_subtype_val).prodMk
            (continuous_subtype_val.comp (eK.symm.continuous.comp
              (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) (fun q => q.2.2)))))) _)
    · exact continuous_snd.continuousOn.congr fun p hp => hbwd_out p.1 p.2 hp.2
  exact
    { homeo := fun t =>
        { toFun := fwd t
          invFun := bwd t
          left_inv := fun m => by
            by_cases hm : m ∈ Set.range ψ
            · rcases hm with ⟨x, rfl⟩
              rw [hfwd_ψ, hbwd_ψ]
              congr 1; apply Subtype.ext; exact (F₀.homeo t).symm_apply_apply x.1
            · dsimp only [fwd, bwd]; rw [dite_eq_right hm, dite_eq_right hm]
          right_inv := fun m => by
            by_cases hm : m ∈ Set.range ψ
            · rcases hm with ⟨x, rfl⟩
              rw [hbwd_ψ, hfwd_ψ]
              congr 1; apply Subtype.ext; exact (F₀.homeo t).apply_symm_apply x.1
            · dsimp only [fwd, bwd]; rw [dite_eq_right hm, dite_eq_right hm]
          continuous_toFun := hcont_fwd.comp (continuous_const.prodMk continuous_id)
          continuous_invFun := hcont_bwd.comp (continuous_const.prodMk continuous_id) }
      homeo_zero := by
        ext m
        by_cases hm : m ∈ Set.range ψ
        · rcases hm with ⟨x, rfl⟩
          change fwd 0 (ψ x) = ψ x
          rw [hfwd_ψ]
          congr 1; apply Subtype.ext
          change (F₀.homeo 0) x.1 = x.1
          rw [F₀.homeo_zero]; rfl
        · change fwd 0 m = m
          dsimp only [fwd]; exact dite_eq_right hm
      continuous_fwd := hcont_fwd
      continuous_bwd := hcont_bwd }

lemma pushforwardGlobalIsotopyCompactBox_apply {M : Type*} [TopologicalSpace M] [T2Space M]
    {K₀ U₀ : Set (Euc 4)} (hK₀_cpt : IsCompact K₀) (hU₀_sub : U₀ ⊆ K₀)
    (ψ : K₀ → M) (hψ_cont : Continuous ψ) (hψ_inj : Function.Injective ψ)
    (hψU₀_open : IsOpen (ψ '' {x : K₀ | x.1 ∈ U₀}))
    (F₀ : GlobalIsotopy (Euc 4))
    (hFix : ∀ (t : unitInterval) (x : Euc 4), x ∉ U₀ → F₀.homeo t x = x)
    (t : unitInterval) (x : K₀) :
    (pushforwardGlobalIsotopyCompactBox hK₀_cpt hU₀_sub ψ hψ_cont hψ_inj hψU₀_open F₀ hFix).homeo t
      (ψ x) =
      ψ ⟨F₀.homeo t x.1, by
        by_cases hx : x.1 ∈ U₀
        · by_contra hnotK
          have hnotU : F₀.homeo t x.1 ∉ U₀ := fun hu => hnotK (hU₀_sub hu)
          have hfix := hFix t (F₀.homeo t x.1) hnotU
          have heq : F₀.homeo t x.1 = x.1 := (F₀.homeo t).injective hfix
          rw [heq] at hnotU
          exact hnotU hx
        · rw [hFix t x.1 hx]; exact x.2⟩ := by
  classical
  have : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀_cpt
  let eK : K₀ ≃ₜ Set.range ψ :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective ψ hψ_inj)
      (continuous_induced_rng.mpr hψ_cont)
  have hm : ψ x ∈ Set.range ψ := ⟨x, rfl⟩
  change (if hm' : ψ x ∈ Set.range ψ then
    ψ ⟨F₀.homeo t (eK.symm ⟨ψ x, hm'⟩).1, _⟩ else ψ x) = _
  rw [dite_eq_left hm]
  have hsym : eK.symm ⟨ψ x, hm⟩ = x := by
    apply eK.injective; rw [eK.apply_symm_apply]; rfl
  congr 1; apply Subtype.ext
  change (F₀.homeo t) (eK.symm ⟨ψ x, hm⟩).1 = (F₀.homeo t) x.1
  rw [hsym]

lemma pushforwardGlobalIsotopyCompactBox_fix_outside {M : Type*} [TopologicalSpace M] [T2Space M]
    {K₀ U₀ : Set (Euc 4)} (hK₀_cpt : IsCompact K₀) (hU₀_sub : U₀ ⊆ K₀)
    (ψ : K₀ → M) (hψ_cont : Continuous ψ) (hψ_inj : Function.Injective ψ)
    (hψU₀_open : IsOpen (ψ '' {x : K₀ | x.1 ∈ U₀}))
    (F₀ : GlobalIsotopy (Euc 4))
    (hFix : ∀ (t : unitInterval) (x : Euc 4), x ∉ U₀ → F₀.homeo t x = x)
    (t : unitInterval) (m : M) (hm : m ∉ ψ '' {x : K₀ | x.1 ∈ U₀}) :
    (pushforwardGlobalIsotopyCompactBox hK₀_cpt hU₀_sub ψ hψ_cont hψ_inj hψU₀_open F₀ hFix).homeo t
      m = m := by
  classical
  by_cases hR : m ∈ Set.range ψ
  · rcases hR with ⟨x, rfl⟩
    rw [pushforwardGlobalIsotopyCompactBox_apply]
    have hx : x.1 ∉ U₀ := fun hu => hm ⟨x, hu, rfl⟩
    congr 1; apply Subtype.ext; exact hFix t x.1 hx
  · change (if hm' : m ∈ Set.range ψ then _ else m) = m
    exact dite_eq_right hR

/-- **Locally-Finite Pairwise-Disjoint Pasting of Global Isotopies**:
Given a locally finite family of sets `K : κ → Set M` with pairwise disjoint open supports
`U k ⊆ K k` and isotopies `F k : GlobalIsotopy M` fixing `(U k)ᶜ` pointwise, produces a single
global isotopy `F_all : GlobalIsotopy M` agreeing with `F k` on `U k` and fixing `(⋃ k, U k)ᶜ`
pointwise! -/
def locallyFinitePasteGlobalIsotopy {M κ : Type*} [TopologicalSpace M]
    (K U : κ → Set M)
    (hK_lf : LocallyFinite K) (hU_sub : ∀ k, U k ⊆ K k)
    (hU_pw : Pairwise (Disjoint on U))
    (F : κ → GlobalIsotopy M)
    (hF_fix : ∀ (k : κ) (t : unitInterval) (m : M), m ∉ U k → (F k).homeo t m = m) :
    GlobalIsotopy M := by
  classical
  have hF_pres : ∀ (k : κ) (t : unitInterval) (m : M), m ∈ U k → (F k).homeo t m ∈ U k := by
    intro k t m hm
    by_contra hnot
    have hfix := hF_fix k t ((F k).homeo t m) hnot
    have heq : (F k).homeo t m = m := ((F k).homeo t).injective hfix
    rw [heq] at hnot
    exact hnot hm
  have hF_pres_symm : ∀ (k : κ) (t : unitInterval) (m : M), m ∈ U k → ((F k).homeo t).symm m ∈ U k := by
    intro k t m hm
    by_contra hnot
    have hfix := hF_fix k t (((F k).homeo t).symm m) hnot
    rw [((F k).homeo t).apply_symm_apply] at hfix
    exact hnot (hfix ▸ hm)
  have hF_fix_symm : ∀ (k : κ) (t : unitInterval) (m : M), m ∉ U k → ((F k).homeo t).symm m = m := by
    intro k t m hm
    have hfix := hF_fix k t m hm
    have := congrArg ((F k).homeo t).symm hfix
    simpa using this.symm
  let fwd : unitInterval → M → M := fun t m =>
    if h : ∃ k, m ∈ U k then (F h.choose).homeo t m else m
  let bwd : unitInterval → M → M := fun t m =>
    if h : ∃ k, m ∈ U k then ((F h.choose).homeo t).symm m else m
  have hfwd_in : ∀ (k : κ) (t : unitInterval) (m : M), m ∈ U k → fwd t m = (F k).homeo t m := by
    intro k t m hm
    have hex : ∃ k', m ∈ U k' := ⟨k, hm⟩
    dsimp only [fwd]; rw [dite_eq_left hex]
    have hkeq : hex.choose = k := by
      by_contra hne
      exact Set.disjoint_left.mp (hU_pw hne) hex.choose_spec hm
    rw [hkeq]
  have hbwd_in : ∀ (k : κ) (t : unitInterval) (m : M), m ∈ U k → bwd t m = ((F k).homeo t).symm m := by
    intro k t m hm
    have hex : ∃ k', m ∈ U k' := ⟨k, hm⟩
    dsimp only [bwd]; rw [dite_eq_left hex]
    have hkeq : hex.choose = k := by
      by_contra hne
      exact Set.disjoint_left.mp (hU_pw hne) hex.choose_spec hm
    rw [hkeq]
  -- Helper: finite composition of a list of `F k`'s on a neighborhood avoiding all other `U k`'s.
  have hfold_fwd : ∀ (l : List κ) (t : unitInterval) (m : M),
      l.Nodup →
      (∀ k, m ∈ U k → k ∈ l) →
      l.foldr (fun k g => (F k).homeo t ∘ g) id m = fwd t m := by
    intro l t m hnd hcov
    induction l with
    | nil =>
      have hnot : ¬ ∃ k, m ∈ U k := fun ⟨k, hk⟩ => List.not_mem_nil (hcov k hk)
      simp only [List.foldr_nil, id_eq, fwd, dite_eq_right hnot]
    | cons a l ih =>
      simp only [List.foldr_cons, Function.comp_apply]
      rw [List.nodup_cons] at hnd
      by_cases ha : m ∈ U a
      · have hnot_l : ∀ k ∈ l, m ∉ U k := fun k hkl hmk =>
          Set.disjoint_left.mp (hU_pw (fun h => by subst h; exact hnd.1 hkl)) ha hmk
        have hl_id : l.foldr (fun k g => (F k).homeo t ∘ g) id m = m := by
          clear ih hcov hnd
          induction l with
          | nil => rfl
          | cons b l' ih' =>
            simp only [List.foldr_cons, Function.comp_apply]
            rw [ih' (fun k hk => hnot_l k (List.mem_cons_of_mem b hk))]
            exact hF_fix b t m (hnot_l b (List.mem_cons_self))
        rw [hl_id, hfwd_in a t m ha]
      · have hcov' : ∀ k, m ∈ U k → k ∈ l := fun k hk =>
          (List.mem_cons.mp (hcov k hk)).resolve_left (fun h => ha (h ▸ hk))
        rw [ih hnd.2 hcov']
        have hnotU : fwd t m ∉ U a := by
          by_cases hex : ∃ k, m ∈ U k
          · rcases hex with ⟨k, hk⟩
            have hne : k ≠ a := fun h => ha (h ▸ hk)
            rw [hfwd_in k t m hk]
            exact Set.disjoint_left.mp (hU_pw hne) (hF_pres k t m hk)
          · dsimp only [fwd]; rw [dite_eq_right hex]; exact ha
        exact hF_fix a t (fwd t m) hnotU
  have hfold_bwd : ∀ (l : List κ) (t : unitInterval) (m : M),
      l.Nodup →
      (∀ k, m ∈ U k → k ∈ l) →
      l.foldr (fun k g => ((F k).homeo t).symm ∘ g) id m = bwd t m := by
    intro l t m hnd hcov
    induction l with
    | nil =>
      have hnot : ¬ ∃ k, m ∈ U k := fun ⟨k, hk⟩ => List.not_mem_nil (hcov k hk)
      simp only [List.foldr_nil, id_eq, bwd, dite_eq_right hnot]
    | cons a l ih =>
      simp only [List.foldr_cons, Function.comp_apply]
      rw [List.nodup_cons] at hnd
      by_cases ha : m ∈ U a
      · have hnot_l : ∀ k ∈ l, m ∉ U k := fun k hkl hmk =>
          Set.disjoint_left.mp (hU_pw (fun h => by subst h; exact hnd.1 hkl)) ha hmk
        have hl_id : l.foldr (fun k g => ((F k).homeo t).symm ∘ g) id m = m := by
          clear ih hcov hnd
          induction l with
          | nil => rfl
          | cons b l' ih' =>
            simp only [List.foldr_cons, Function.comp_apply]
            rw [ih' (fun k hk => hnot_l k (List.mem_cons_of_mem b hk))]
            exact hF_fix_symm b t m (hnot_l b (List.mem_cons_self))
        rw [hl_id, hbwd_in a t m ha]
      · have hcov' : ∀ k, m ∈ U k → k ∈ l := fun k hk =>
          (List.mem_cons.mp (hcov k hk)).resolve_left (fun h => ha (h ▸ hk))
        rw [ih hnd.2 hcov']
        have hnotU : bwd t m ∉ U a := by
          by_cases hex : ∃ k, m ∈ U k
          · rcases hex with ⟨k, hk⟩
            have hne : k ≠ a := fun h => ha (h ▸ hk)
            rw [hbwd_in k t m hk]
            exact Set.disjoint_left.mp (hU_pw hne) (hF_pres_symm k t m hk)
          · dsimp only [bwd]; rw [dite_eq_right hex]; exact ha
        exact hF_fix_symm a t (bwd t m) hnotU
  have hcont_fold_fwd : ∀ (l : List κ),
      Continuous (fun p : unitInterval × M => l.foldr (fun k g => (F k).homeo p.1 ∘ g) id p.2) := by
    intro l
    induction l with
    | nil => exact continuous_snd
    | cons a l ih =>
      simp only [List.foldr_cons, Function.comp_apply]
      exact (F a).continuous_fwd.comp (continuous_fst.prodMk ih)
  have hcont_fold_bwd : ∀ (l : List κ),
      Continuous (fun p : unitInterval × M =>
        l.foldr (fun k g => ((F k).homeo p.1).symm ∘ g) id p.2) := by
    intro l
    induction l with
    | nil => exact continuous_snd
    | cons a l ih =>
      simp only [List.foldr_cons, Function.comp_apply]
      exact (F a).continuous_bwd.comp (continuous_fst.prodMk ih)
  have hcont_fwd : Continuous (fun p : unitInterval × M => fwd p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, m₀⟩
    obtain ⟨V, hVnhds, hVfin⟩ := hK_lf m₀
    let l : List κ := hVfin.toFinset.toList
    have hl_nd : l.Nodup := Finset.nodup_toList _
    have hVmem : Set.univ ×ˢ V ∈ 𝓝 (t₀, m₀) := prod_mem_nhds Filter.univ_mem hVnhds
    have hEq : (fun p : unitInterval × M => l.foldr (fun k g => (F k).homeo p.1 ∘ g) id p.2) =ᶠ[𝓝 (t₀, m₀)]
        (fun p : unitInterval × M => fwd p.1 p.2) := by
      refine Filter.mem_of_superset hVmem fun p hp => ?_
      exact hfold_fwd l p.1 p.2 hl_nd fun k hk => by
        rw [Finset.mem_toList, Set.Finite.mem_toFinset]
        exact ⟨p.2, hU_sub k hk, hp.2⟩
    exact (hcont_fold_fwd l).continuousAt.congr hEq
  have hcont_bwd : Continuous (fun p : unitInterval × M => bwd p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, m₀⟩
    obtain ⟨V, hVnhds, hVfin⟩ := hK_lf m₀
    let l : List κ := hVfin.toFinset.toList
    have hl_nd : l.Nodup := Finset.nodup_toList _
    have hVmem : Set.univ ×ˢ V ∈ 𝓝 (t₀, m₀) := prod_mem_nhds Filter.univ_mem hVnhds
    have hEq : (fun p : unitInterval × M =>
        l.foldr (fun k g => ((F k).homeo p.1).symm ∘ g) id p.2) =ᶠ[𝓝 (t₀, m₀)]
        (fun p : unitInterval × M => bwd p.1 p.2) := by
      refine Filter.mem_of_superset hVmem fun p hp => ?_
      exact hfold_bwd l p.1 p.2 hl_nd fun k hk => by
        rw [Finset.mem_toList, Set.Finite.mem_toFinset]
        exact ⟨p.2, hU_sub k hk, hp.2⟩
    exact (hcont_fold_bwd l).continuousAt.congr hEq
  exact
    { homeo := fun t =>
        { toFun := fwd t
          invFun := bwd t
          left_inv := fun m => by
            by_cases hex : ∃ k, m ∈ U k
            · rcases hex with ⟨k, hk⟩
              rw [hfwd_in k t m hk, hbwd_in k t _ (hF_pres k t m hk)]
              exact ((F k).homeo t).symm_apply_apply m
            · dsimp only [fwd, bwd]; rw [dite_eq_right hex, dite_eq_right hex]
          right_inv := fun m => by
            by_cases hex : ∃ k, m ∈ U k
            · rcases hex with ⟨k, hk⟩
              rw [hbwd_in k t m hk, hfwd_in k t _ (hF_pres_symm k t m hk)]
              exact ((F k).homeo t).apply_symm_apply m
            · dsimp only [fwd, bwd]; rw [dite_eq_right hex, dite_eq_right hex]
          continuous_toFun := hcont_fwd.comp (continuous_const.prodMk continuous_id)
          continuous_invFun := hcont_bwd.comp (continuous_const.prodMk continuous_id) }
      homeo_zero := by
        ext m
        by_cases hex : ∃ k, m ∈ U k
        · rcases hex with ⟨k, hk⟩
          change fwd 0 m = m
          rw [hfwd_in k 0 m hk, (F k).homeo_zero]; rfl
        · change fwd 0 m = m
          dsimp only [fwd]; exact dite_eq_right hex
      continuous_fwd := hcont_fwd
      continuous_bwd := hcont_bwd }

lemma locallyFinitePasteGlobalIsotopy_in {M κ : Type*} [TopologicalSpace M]
    (K U : κ → Set M)
    (hK_lf : LocallyFinite K) (hU_sub : ∀ k, U k ⊆ K k)
    (hU_pw : Pairwise (Disjoint on U))
    (F : κ → GlobalIsotopy M)
    (hF_fix : ∀ (k : κ) (t : unitInterval) (m : M), m ∉ U k → (F k).homeo t m = m)
    (k : κ) (t : unitInterval) (m : M) (hm : m ∈ U k) :
    (locallyFinitePasteGlobalIsotopy K U hK_lf hU_sub hU_pw F hF_fix).homeo t m =
      (F k).homeo t m := by
  classical
  have hex : ∃ k', m ∈ U k' := ⟨k, hm⟩
  change (if h : ∃ k', m ∈ U k' then (F h.choose).homeo t m else m) = (F k).homeo t m
  rw [dite_eq_left hex]
  have hkeq : hex.choose = k := by
    by_contra hne
    exact Set.disjoint_left.mp (hU_pw hne) hex.choose_spec hm
  rw [hkeq]

lemma locallyFinitePasteGlobalIsotopy_outside {M κ : Type*} [TopologicalSpace M]
    (K U : κ → Set M)
    (hK_lf : LocallyFinite K) (hU_sub : ∀ k, U k ⊆ K k)
    (hU_pw : Pairwise (Disjoint on U))
    (F : κ → GlobalIsotopy M)
    (hF_fix : ∀ (k : κ) (t : unitInterval) (m : M), m ∉ U k → (F k).homeo t m = m)
    (t : unitInterval) (m : M) (hm : ∀ k, m ∉ U k) :
    (locallyFinitePasteGlobalIsotopy K U hK_lf hU_sub hU_pw F hF_fix).homeo t m = m := by
  classical
  have hnot : ¬ ∃ k, m ∈ U k := fun ⟨k, hk⟩ => hm k hk
  change (if h : ∃ k', m ∈ U k' then (F h.choose).homeo t m else m) = m
  exact dite_eq_right hnot

/-! ### Collar-Glued Flat Whitney Box & Elimination of `∀ O, hB_charts O` -/

/-- **Fixed Smooth Outer Whitney Collar Data (`WhitneyOuterCollarData b_int`)**:
Specifies ONLY the fixed outer collar `whitneyModelOuterCollar → M` surrounding an excess
intersection pair `(q⁺, q⁻)` with its inner boundary matching `b_int : FramedDiskBoundary M K_W`
and its strict exterior `whitneyModelOuterOpen` contained inside `K_W` — **completely independent**
of the flat interior disk `W_int` later returned by `TwoScaleGenuineSmoothCInfDETStatement`! -/
structure WhitneyOuterCollarData
    {M : Type*} [TopologicalSpace M] {K_W : Set M}
    (b_int : FramedDiskBoundary M K_W) where
  collarMap : whitneyModelOuterCollar → M
  continuous_collarMap : Continuous collarMap
  injective_collarMap : Function.Injective collarMap
  agrees_b_int : ∀ p : attachingRegion,
    b_int.map p = collarMap ⟨whitneyInnerParam p.1, whitneyInnerParam_mem_outerCollar_of_attaching p⟩
  outerOpen_subset_K :
    collarMap '' {x : whitneyModelOuterCollar | x.1 ∈ whitneyModelOuterOpen} ⊆ K_W

/-- **Single-Box Gluing & Local Whitney Move (`glueFlatInnerDiscToWhitneyBox`)**:
Glues ANY `W_int : FlatFramedDiskEmbedding b_int` to a fixed `col : WhitneyOuterCollarData b_int`
along `attachingRegion = S¹ × D²`, invokes 4D Invariance of Domain (`hIoD`) to certify that the
glued interior `ψ '' whitneyModelBoxInt` is open in `M`, and pushes forward `whitneyBoxIsotopy` to
an explicit `F_box : GlobalIsotopy M` supported inside `ψ '' whitneyModelBoxInt` that completely
separates `A` and `B` inside `Set.range col.collarMap ∪ Set.range W_int.map`! -/
theorem glueFlatInnerDiscToWhitneyBox
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (hIoD : ∀ (U : Set (Euc 4)), IsOpen U → ∀ f : U → M,
      Continuous f → Function.Injective f → Topology.IsOpenEmbedding f)
    {K_W : Set M} {b_int : FramedDiskBoundary M K_W}
    (col : WhitneyOuterCollarData b_int)
    (W_int : FlatFramedDiskEmbedding b_int) :
    ∃ (U_box : Set M) (F_box : GlobalIsotopy M),
      IsOpen U_box ∧
      U_box ⊆ Set.range col.collarMap ∪ Set.range W_int.map ∧
      (∀ t m, m ∉ U_box → F_box.homeo t m = m) ∧
      (∀ A B : Set M,
        A ⊆ K_W → B ⊆ K_W →
        A ∩ Set.range col.collarMap =
          col.collarMap '' {x : whitneyModelOuterCollar | x.1 ∈ whitneyModelSheetA} →
        B ∩ Set.range col.collarMap =
          col.collarMap '' {x : whitneyModelOuterCollar | x.1 ∈ whitneyModelSheetB} →
        ((F_box.homeo 1) '' A) ∩ B = (A ∩ B) \ Set.range col.collarMap) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let eInner : StandardHandle ≃ₜ Set.range whitneyInnerParam :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofInjective whitneyInnerParam whitneyInnerParam_injective)
      (continuous_induced_rng.mpr continuous_whitneyInnerParam)
  have hInner_closed : IsClosed (Set.range whitneyInnerParam) :=
    (isCompact_range continuous_whitneyInnerParam).isClosed
  let ψ : whitneyModelBox → M := fun x =>
    if hx : x.1 ∈ whitneyModelOuterCollar then col.collarMap ⟨x.1, hx⟩
    else W_int.map (eInner.symm ⟨x.1, by
      rw [whitneyInnerParam_range_eq]
      refine ⟨x.2, ?_⟩
      by_contra hgt
      push Not at hgt
      exact hx ⟨x.2, hgt.le⟩⟩)
  have hψ_outer : ∀ (x : whitneyModelBox) (hx : x.1 ∈ whitneyModelOuterCollar),
      ψ x = col.collarMap ⟨x.1, hx⟩ := fun x hx => by
    dsimp only [ψ]; exact dite_eq_left hx
  have hψ_inner_any : ∀ (x : whitneyModelBox) (hx : x.1 ∈ Set.range whitneyInnerParam),
      ψ x = W_int.map (eInner.symm ⟨x.1, hx⟩) := fun x hx => by
    by_cases hcol : x.1 ∈ whitneyModelOuterCollar
    · rw [hψ_outer x hcol]
      let p := eInner.symm ⟨x.1, hx⟩
      have hpx : whitneyInnerParam p = x.1 := congrArg Subtype.val (eInner.apply_symm_apply ⟨x.1, hx⟩)
      have hx_range : x.1 ∈ {z : Euc 4 | z ∈ whitneyModelBox ∧ z 0 ^ 2 + (z 1 - 3 / 2) ^ 2 ≤ (1 / 8 : ℝ) ^ 2} :=
        whitneyInnerParam_range_eq ▸ hx
      have heq_sq : (whitneyInnerParam p) 0 ^ 2 + ((whitneyInnerParam p) 1 - 3 / 2) ^ 2 =
          (1 / 8 : ℝ) ^ 2 := by
        rw [hpx]; exact le_antisymm hx_range.2 hcol.2
      have hp_att : p ∈ attachingRegion := (whitneyInnerParam_attaching_iff p).mpr heq_sq
      have hsub : (⟨x.1, hcol⟩ : whitneyModelOuterCollar) =
          ⟨whitneyInnerParam p, whitneyInnerParam_mem_outerCollar_of_attaching ⟨p, hp_att⟩⟩ :=
        Subtype.ext hpx.symm
      rw [hsub, ← col.agrees_b_int ⟨p, hp_att⟩, ← W_int.agrees_boundary ⟨p, hp_att⟩]
    · dsimp only [ψ]; rw [dite_eq_right hcol]
  -- Continuity of `ψ` via the two-closed-set cover of `whitneyModelBox`:
  have hψ_cont : Continuous ψ := by
    let S₁ : Set whitneyModelBox := {x : whitneyModelBox | x.1 ∈ whitneyModelOuterCollar}
    let S₂ : Set whitneyModelBox := {x : whitneyModelBox | x.1 ∈ Set.range whitneyInnerParam}
    have hS₁ : IsClosed S₁ := isClosed_whitneyModelOuterCollar.preimage continuous_subtype_val
    have hS₂ : IsClosed S₂ := hInner_closed.preimage continuous_subtype_val
    have hcov : S₁ ∪ S₂ = Set.univ := by
      ext x
      simp only [mem_union, mem_univ, iff_true, S₁, S₂, mem_ofPred_eq]
      by_cases h : (1 / 8 : ℝ) ^ 2 ≤ x.1 0 ^ 2 + (x.1 1 - 3 / 2) ^ 2
      · left; exact ⟨x.2, h⟩
      · right; rw [whitneyInnerParam_range_eq]; exact ⟨x.2, le_of_not_ge h⟩
    have hc1 : ContinuousOn ψ S₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : S₁.domRestrict ψ = fun q : S₁ => col.collarMap ⟨q.1.1, q.2⟩ := by
        ext q; exact hψ_outer q.1 q.2
      rw [heq]
      exact col.continuous_collarMap.comp
        (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) (fun q => q.2))
    have hc2 : ContinuousOn ψ S₂ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : S₂.domRestrict ψ = fun q : S₂ => W_int.map (eInner.symm ⟨q.1.1, q.2⟩) := by
        ext q; exact hψ_inner_any q.1 q.2
      rw [heq]
      exact W_int.isEmbedding.continuous.comp
        (eInner.symm.continuous.comp
          (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) (fun q => q.2)))
    rw [continuous_iff_isClosed]
    intro C hC
    have hEq : ψ ⁻¹' C = (S₁ ∩ ψ ⁻¹' C) ∪ (S₂ ∩ ψ ⁻¹' C) := by
      ext x
      have hx : x ∈ S₁ ∪ S₂ := hcov.symm ▸ mem_univ x
      simp only [mem_union, mem_inter_iff, mem_preimage]
      rcases hx with h | h <;> tauto
    rw [hEq]
    exact (hc1.preimage_isClosed_of_isClosed hS₁ hC).union (hc2.preimage_isClosed_of_isClosed hS₂ hC)
  -- Global injectivity of `ψ`:
  have hψ_inj : Function.Injective ψ := by
    intro x y hEq
    by_cases hx : x.1 ∈ whitneyModelOuterCollar <;> by_cases hy : y.1 ∈ whitneyModelOuterCollar
    · rw [hψ_outer x hx, hψ_outer y hy] at hEq
      have hsub := col.injective_collarMap hEq
      exact Subtype.ext (congrArg (Subtype.val : whitneyModelOuterCollar → Euc 4) hsub)
    · have hy_in : y.1 ∈ Set.range whitneyInnerParam := by
        rw [whitneyInnerParam_range_eq]; exact ⟨y.2, le_of_not_ge fun h => hy ⟨y.2, h⟩⟩
      rw [hψ_outer x hx, hψ_inner_any y hy_in] at hEq
      by_cases hx_open : x.1 ∈ whitneyModelOuterOpen
      · exfalso
        exact Set.disjoint_left.mp W_int.disjoint_obstacle ⟨_, rfl⟩
          (col.outerOpen_subset_K ⟨⟨x.1, hx⟩, hx_open, hEq⟩)
      · have hx_eq : x.1 0 ^ 2 + (x.1 1 - 3 / 2) ^ 2 = (1 / 8 : ℝ) ^ 2 :=
          le_antisymm (le_of_not_gt fun h => hx_open ⟨x.2, h⟩) hx.2
        have hx_in : x.1 ∈ Set.range whitneyInnerParam := by
          rw [whitneyInnerParam_range_eq]; exact ⟨x.2, hx_eq.le⟩
        have hEq2 : W_int.map (eInner.symm ⟨x.1, hx_in⟩) = W_int.map (eInner.symm ⟨y.1, hy_in⟩) := by
          rw [← hψ_inner_any x hx_in, hψ_outer x hx, hEq]
        have hp := eInner.symm.injective (W_int.isEmbedding.injective hEq2)
        exact Subtype.ext (congrArg (Subtype.val : Set.range whitneyInnerParam → Euc 4) hp)
    · have hx_in : x.1 ∈ Set.range whitneyInnerParam := by
        rw [whitneyInnerParam_range_eq]; exact ⟨x.2, le_of_not_ge fun h => hx ⟨x.2, h⟩⟩
      rw [hψ_inner_any x hx_in, hψ_outer y hy] at hEq
      by_cases hy_open : y.1 ∈ whitneyModelOuterOpen
      · exfalso
        exact Set.disjoint_left.mp W_int.disjoint_obstacle ⟨_, rfl⟩
          (col.outerOpen_subset_K ⟨⟨y.1, hy⟩, hy_open, hEq.symm⟩)
      · have hy_eq : y.1 0 ^ 2 + (y.1 1 - 3 / 2) ^ 2 = (1 / 8 : ℝ) ^ 2 :=
          le_antisymm (le_of_not_gt fun h => hy_open ⟨y.2, h⟩) hy.2
        have hy_in : y.1 ∈ Set.range whitneyInnerParam := by
          rw [whitneyInnerParam_range_eq]; exact ⟨y.2, hy_eq.le⟩
        have hEq2 : W_int.map (eInner.symm ⟨x.1, hx_in⟩) = W_int.map (eInner.symm ⟨y.1, hy_in⟩) := by
          rw [← hψ_inner_any y hy_in, hψ_outer y hy, hEq]
        have hp := eInner.symm.injective (W_int.isEmbedding.injective hEq2)
        exact Subtype.ext (congrArg (Subtype.val : Set.range whitneyInnerParam → Euc 4) hp)
    · have hx_in : x.1 ∈ Set.range whitneyInnerParam := by
        rw [whitneyInnerParam_range_eq]; exact ⟨x.2, le_of_not_ge fun h => hx ⟨x.2, h⟩⟩
      have hy_in : y.1 ∈ Set.range whitneyInnerParam := by
        rw [whitneyInnerParam_range_eq]; exact ⟨y.2, le_of_not_ge fun h => hy ⟨y.2, h⟩⟩
      rw [hψ_inner_any x hx_in, hψ_inner_any y hy_in] at hEq
      have hp := eInner.symm.injective (W_int.isEmbedding.injective hEq)
      exact Subtype.ext (congrArg (Subtype.val : Set.range whitneyInnerParam → Euc 4) hp)
  -- Openness of `U_box := ψ '' whitneyModelBoxInt` via 4D Invariance of Domain (`hIoD`)!
  let ψInt : whitneyModelBoxInt → M := fun u => ψ ⟨u.1, whitneyModelBoxInt_subset_box u.2⟩
  have hψInt_cont : Continuous ψInt :=
    hψ_cont.comp (Continuous.subtype_mk continuous_subtype_val (fun u => whitneyModelBoxInt_subset_box u.2))
  have hψInt_inj : Function.Injective ψInt := fun u₁ u₂ h =>
    Subtype.ext (congrArg (Subtype.val : whitneyModelBox → Euc 4) (hψ_inj h))
  have hψInt_open : IsOpen (Set.range ψInt) :=
    (hIoD whitneyModelBoxInt isOpen_whitneyModelBoxInt ψInt hψInt_cont hψInt_inj).isOpen_range
  have hU_eq : ψ '' {x : whitneyModelBox | x.1 ∈ whitneyModelBoxInt} = Set.range ψInt := by
    ext m
    simp only [Set.mem_image, mem_ofPred_eq, Set.mem_range, ψInt]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x.1, hx⟩, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨⟨u.1, whitneyModelBoxInt_subset_box u.2⟩, u.2, rfl⟩
  have hψU₀_open : IsOpen (ψ '' {x : whitneyModelBox | x.1 ∈ whitneyModelBoxInt}) :=
    hU_eq ▸ hψInt_open
  let U_box : Set M := ψ '' {x : whitneyModelBox | x.1 ∈ whitneyModelBoxInt}
  let F_box : GlobalIsotopy M :=
    pushforwardGlobalIsotopyCompactBox isCompact_whitneyModelBox whitneyModelBoxInt_subset_box
      ψ hψ_cont hψ_inj hψU₀_open whitneyBoxIsotopy whitneyBoxIsotopy_fix_outside
  have hFbox_apply :=
    pushforwardGlobalIsotopyCompactBox_apply isCompact_whitneyModelBox whitneyModelBoxInt_subset_box
      ψ hψ_cont hψ_inj hψU₀_open whitneyBoxIsotopy whitneyBoxIsotopy_fix_outside
  have hFbox_fix :=
    pushforwardGlobalIsotopyCompactBox_fix_outside isCompact_whitneyModelBox whitneyModelBoxInt_subset_box
      ψ hψ_cont hψ_inj hψU₀_open whitneyBoxIsotopy whitneyBoxIsotopy_fix_outside
  have hRange_sub : Set.range ψ ⊆ Set.range col.collarMap ∪ Set.range W_int.map := by
    rintro _ ⟨x, rfl⟩
    by_cases hx : x.1 ∈ whitneyModelOuterCollar
    · left; rw [hψ_outer x hx]; exact ⟨⟨x.1, hx⟩, rfl⟩
    · right
      have hx_in : x.1 ∈ Set.range whitneyInnerParam := by
        rw [whitneyInnerParam_range_eq]; exact ⟨x.2, le_of_not_ge fun h => hx ⟨x.2, h⟩⟩
      rw [hψ_inner_any x hx_in]; exact ⟨_, rfl⟩
  refine ⟨U_box, F_box, hψU₀_open,
    (Set.image_subset_range _ _).trans hRange_sub,
    fun t m hm => hFbox_fix t m hm, ?_⟩
  intro A B hAK hBK hA_col hB_col
  have hA_disjW : Disjoint A (Set.range W_int.map) :=
    Set.disjoint_of_subset_left hAK W_int.disjoint_obstacle.symm
  have hB_disjW : Disjoint B (Set.range W_int.map) :=
    Set.disjoint_of_subset_left hBK W_int.disjoint_obstacle.symm
  have hsheet_outer : ∀ x : Euc 4, x ∈ whitneyModelSheetA ∪ whitneyModelSheetB →
      x ∈ whitneyModelOuterCollar := fun x hx => by
    have hnot : x ∉ Set.range whitneyInnerParam :=
      Set.disjoint_right.mp whitneyInnerParam_disjoint_sheets hx
    have hbox : x ∈ whitneyModelBox := hx.elim (fun h => h.1) (fun h => h.1)
    refine ⟨hbox, le_of_not_gt fun hlt => hnot ?_⟩
    rw [whitneyInnerParam_range_eq]; exact ⟨hbox, hlt.le⟩
  have hA_ψ : ∀ x : whitneyModelBox, ψ x ∈ A ↔ x.1 ∈ whitneyModelSheetA := fun x => by
    constructor
    · intro hxA
      have hxCol : x.1 ∈ whitneyModelOuterCollar := by
        by_contra hnot
        have hxin : x.1 ∈ Set.range whitneyInnerParam := by
          rw [whitneyInnerParam_range_eq]; exact ⟨x.2, le_of_not_ge fun h => hnot ⟨x.2, h⟩⟩
        rw [hψ_inner_any x hxin] at hxA
        exact Set.disjoint_left.mp hA_disjW hxA ⟨_, rfl⟩
      rw [hψ_outer x hxCol] at hxA
      have hmem : col.collarMap ⟨x.1, hxCol⟩ ∈ A ∩ Set.range col.collarMap := ⟨hxA, ⟨_, rfl⟩⟩
      rw [hA_col] at hmem
      rcases hmem with ⟨y, hy, hyEq⟩
      have hxy : y = ⟨x.1, hxCol⟩ := col.injective_collarMap hyEq
      have hxy1 : y.1 = x.1 := congrArg Subtype.val hxy
      exact hxy1 ▸ hy
    · intro hxA
      have hxCol : x.1 ∈ whitneyModelOuterCollar := hsheet_outer x.1 (Or.inl hxA)
      rw [hψ_outer x hxCol]
      have hmem : col.collarMap ⟨x.1, hxCol⟩ ∈
          col.collarMap '' {z : whitneyModelOuterCollar | z.1 ∈ whitneyModelSheetA} :=
        ⟨⟨x.1, hxCol⟩, hxA, rfl⟩
      rw [← hA_col] at hmem
      exact hmem.1
  have hB_ψ : ∀ x : whitneyModelBox, ψ x ∈ B ↔ x.1 ∈ whitneyModelSheetB := fun x => by
    constructor
    · intro hxB
      have hxCol : x.1 ∈ whitneyModelOuterCollar := by
        by_contra hnot
        have hxin : x.1 ∈ Set.range whitneyInnerParam := by
          rw [whitneyInnerParam_range_eq]; exact ⟨x.2, le_of_not_ge fun h => hnot ⟨x.2, h⟩⟩
        rw [hψ_inner_any x hxin] at hxB
        exact Set.disjoint_left.mp hB_disjW hxB ⟨_, rfl⟩
      rw [hψ_outer x hxCol] at hxB
      have hmem : col.collarMap ⟨x.1, hxCol⟩ ∈ B ∩ Set.range col.collarMap := ⟨hxB, ⟨_, rfl⟩⟩
      rw [hB_col] at hmem
      rcases hmem with ⟨y, hy, hyEq⟩
      have hxy : y = ⟨x.1, hxCol⟩ := col.injective_collarMap hyEq
      have hxy1 : y.1 = x.1 := congrArg Subtype.val hxy
      exact hxy1 ▸ hy
    · intro hxB
      have hxCol : x.1 ∈ whitneyModelOuterCollar := hsheet_outer x.1 (Or.inr hxB)
      rw [hψ_outer x hxCol]
      have hmem : col.collarMap ⟨x.1, hxCol⟩ ∈
          col.collarMap '' {z : whitneyModelOuterCollar | z.1 ∈ whitneyModelSheetB} :=
        ⟨⟨x.1, hxCol⟩, hxB, rfl⟩
      rw [← hB_col] at hmem
      exact hmem.1
  ext m
  constructor
  · rintro ⟨⟨a, haA, rfl⟩, hfaB⟩
    have hnotCol : F_box.homeo 1 a ∉ Set.range col.collarMap := by
      rintro ⟨y, hyEq⟩
      have hmy : F_box.homeo 1 a = ψ ⟨y.1, y.2.1⟩ := by
        rw [hψ_outer _ y.2, hyEq]
      have hyB : y.1 ∈ whitneyModelSheetB := (hB_ψ ⟨y.1, y.2.1⟩).mp (hmy ▸ hfaB)
      have hpre_mem : a ∈ Set.range ψ := by
        by_cases haU : a ∈ U_box
        · rcases haU with ⟨z, _, rfl⟩; exact ⟨z, rfl⟩
        · have hfix := hFbox_fix 1 a haU
          rw [hfix] at hmy; exact ⟨⟨y.1, y.2.1⟩, hmy.symm⟩
      rcases hpre_mem with ⟨z, rfl⟩
      have hzA : z.1 ∈ whitneyModelSheetA := (hA_ψ z).mp haA
      have hfz : F_box.homeo 1 (ψ z) = ψ ⟨whitneyBoxIsotopy.homeo 1 z.1, _⟩ := hFbox_apply 1 z
      have hEq_pt : whitneyBoxIsotopy.homeo 1 z.1 = y.1 :=
        congrArg Subtype.val (hψ_inj (hfz.symm.trans hmy))
      exact Set.disjoint_left.mp whitneyBoxIsotopy_disjoint_sheets ⟨z.1, hzA, hEq_pt⟩ hyB
    have hnotU : a ∉ U_box := by
      intro haU
      have hfaU : F_box.homeo 1 a ∈ U_box := by
        rcases haU with ⟨z, hz, rfl⟩
        rw [hFbox_apply 1 z]
        refine ⟨⟨whitneyBoxIsotopy.homeo 1 z.1, _⟩, ?_, rfl⟩
        by_contra hnot
        have hfix := whitneyBoxIsotopy_fix_outside 1 (whitneyBoxIsotopy.homeo 1 z.1) hnot
        have heq : whitneyBoxIsotopy.homeo 1 z.1 = z.1 := (whitneyBoxIsotopy.homeo 1).injective hfix
        exact hnot (by change whitneyBoxIsotopy.homeo 1 z.1 ∈ whitneyModelBoxInt; rw [heq]; exact hz)
      rcases ((Set.image_subset_range _ _).trans hRange_sub) hfaU with hCol | hW
      · exact hnotCol hCol
      · exact Set.disjoint_left.mp hB_disjW hfaB hW
    have hfix : F_box.homeo 1 a = a := hFbox_fix 1 a hnotU
    rw [hfix] at hfaB hnotCol ⊢
    exact ⟨⟨haA, hfaB⟩, hnotCol⟩
  · rintro ⟨⟨hmA, hmB⟩, hnotCol⟩
    have hnotU : m ∉ U_box := fun hmU => by
      rcases ((Set.image_subset_range _ _).trans hRange_sub) hmU with hCol | hW
      · exact hnotCol hCol
      · exact Set.disjoint_left.mp hB_disjW hmB hW
    have hfix : F_box.homeo 1 m = m := hFbox_fix 1 m hnotU
    exact ⟨⟨m, hmA, hfix⟩, hmB⟩

/-- **Simultaneous Collar-Glued Topological Whitney Move (ZERO `∀ O, hB_charts O` Quantifier!)**:
Given pairwise disjoint locally finite outer Whitney collars `{col k}_{k : κ}` covering all excess
intersection points `(A y ∩ B x) \ (if perm x = y then {p x} else ∅)` (and avoiding a closed
neighborhood `K_p ⊆ K_W` of `Set.range p`) and **ANY** pairwise disjoint locally finite flat framed
disk family `W_int : ∀ k, FlatFramedDiskEmbedding (b_int k)` in `M \ K_W`, produces a single
global topological isotopy **`F : GlobalIsotopy M`** such that:
1. `F` fixes `K_p` (a closed neighborhood of `Set.range p`) pointwise at all times `t`,
2. `∀ x y, ((F.homeo 1) '' A y) ∩ B x = if perm x = y then {p x} else ∅`! -/
theorem simultaneous_whitney_of_collar_glued_flat_discs
    {M ι₁ ι₂ κ : Type*} [TopologicalSpace M] [T2Space M] [DecidableEq ι₂]
    (hIoD : ∀ (U : Set (Euc 4)), IsOpen U → ∀ f : U → M,
      Continuous f → Function.Injective f → Topology.IsOpenEmbedding f)
    {A : ι₂ → Set M} {B : ι₁ → Set M}
    (perm : ι₁ ≃ ι₂) (p : ι₁ → M)
    (hp_in : ∀ x, p x ∈ A (perm x) ∩ B x)
    {K_W K_p : Set M}
    (hp_sub_Kp : Set.range p ⊆ K_p)
    (hKp_sub : K_p ⊆ K_W)
    (hA_sub : ∀ y, A y ⊆ K_W) (hB_sub : ∀ x, B x ⊆ K_W)
    (b_int : κ → FramedDiskBoundary M K_W)
    (col : ∀ k : κ, WhitneyOuterCollarData (b_int k))
    (hCol_pw : Pairwise (Disjoint on fun k => Set.range (col k).collarMap))
    (hCol_lf : LocallyFinite (fun k => Set.range (col k).collarMap))
    (hCol_disj_Kp : ∀ k, Disjoint (Set.range (col k).collarMap) K_p)
    (pairX : κ → ι₁) (pairY : κ → ι₂)
    (hCol_A : ∀ k, A (pairY k) ∩ Set.range (col k).collarMap =
      (col k).collarMap '' {z : whitneyModelOuterCollar | z.1 ∈ whitneyModelSheetA})
    (hCol_B : ∀ k, B (pairX k) ∩ Set.range (col k).collarMap =
      (col k).collarMap '' {z : whitneyModelOuterCollar | z.1 ∈ whitneyModelSheetB})
    (hCol_otherA : ∀ k y, y ≠ pairY k → Disjoint (A y) (Set.range (col k).collarMap))
    (hCol_otherB : ∀ k x, x ≠ pairX k → Disjoint (B x) (Set.range (col k).collarMap))
    (hExcess_cover : ∀ x y m, m ∈ A y ∩ B x → ¬ (perm x = y ∧ m = p x) →
      ∃ k, pairX k = x ∧ pairY k = y ∧ m ∈ Set.range (col k).collarMap)
    (W_int : ∀ k : κ, FlatFramedDiskEmbedding (b_int k))
    (hW_pw : Pairwise (Disjoint on fun k => Set.range (W_int k).map))
    (hW_lf : LocallyFinite (fun k => Set.range (W_int k).map)) :
    ∃ F : GlobalIsotopy M,
      (∀ t m, m ∈ K_p → F.homeo t m = m) ∧
      (∀ x y, ((F.homeo 1) '' A y) ∩ B x = if perm x = y then {p x} else ∅) := by
  classical
  have hbox_each : ∀ k : κ, ∃ (U_box : Set M) (F_box : GlobalIsotopy M),
      IsOpen U_box ∧
      U_box ⊆ Set.range (col k).collarMap ∪ Set.range (W_int k).map ∧
      (∀ t m, m ∉ U_box → F_box.homeo t m = m) ∧
      (∀ A' B' : Set M,
        A' ⊆ K_W → B' ⊆ K_W →
        A' ∩ Set.range (col k).collarMap =
          (col k).collarMap '' {z : whitneyModelOuterCollar | z.1 ∈ whitneyModelSheetA} →
        B' ∩ Set.range (col k).collarMap =
          (col k).collarMap '' {z : whitneyModelOuterCollar | z.1 ∈ whitneyModelSheetB} →
        ((F_box.homeo 1) '' A') ∩ B' = (A' ∩ B') \ Set.range (col k).collarMap) :=
    fun k => glueFlatInnerDiscToWhitneyBox hIoD (col k) (W_int k)
  choose U_box F_box hU_open hU_sub hF_fix hF_sep using hbox_each
  let K_box : κ → Set M := fun k => Set.range (col k).collarMap ∪ Set.range (W_int k).map
  have hK_lf : LocallyFinite K_box := fun m => by
    obtain ⟨V₁, hV₁, hf₁⟩ := hCol_lf m
    obtain ⟨V₂, hV₂, hf₂⟩ := hW_lf m
    refine ⟨V₁ ∩ V₂, Filter.inter_mem hV₁ hV₂, (hf₁.union hf₂).subset fun k hk => ?_⟩
    rcases hk with ⟨z, hzK, hzV₁, hzV₂⟩
    rcases hzK with hC | hW
    · exact Or.inl ⟨z, hC, hzV₁⟩
    · exact Or.inr ⟨z, hW, hzV₂⟩
  have hK_pw : Pairwise (Disjoint on K_box) := by
    intro k₁ k₂ hne
    refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr ⟨hCol_pw hne, ?_⟩,
      Set.disjoint_union_right.mpr ⟨?_, hW_pw hne⟩⟩
    · -- `Set.range (col k₁).collarMap` disjoint from `Set.range (W_int k₂).map`:
      rw [Set.disjoint_left]
      rintro m ⟨z, rfl⟩ hmW₂
      by_cases hz : z.1 ∈ whitneyModelOuterOpen
      · exact Set.disjoint_left.mp (W_int k₂).disjoint_obstacle hmW₂
          ((col k₁).outerOpen_subset_K ⟨z, hz, rfl⟩)
      · have hz_eq : z.1 0 ^ 2 + (z.1 1 - 3 / 2) ^ 2 = (1 / 8 : ℝ) ^ 2 :=
          le_antisymm (le_of_not_gt fun h => hz ⟨z.2.1, h⟩) z.2.2
        have hz_in : z.1 ∈ Set.range whitneyInnerParam := by
          rw [whitneyInnerParam_range_eq]; exact ⟨z.2.1, hz_eq.le⟩
        rcases hz_in with ⟨p₀, hp₀⟩
        have hp_att : p₀ ∈ attachingRegion := (whitneyInnerParam_attaching_iff p₀).mpr (hp₀.symm ▸ hz_eq)
        have hm_b : (col k₁).collarMap z = (b_int k₁).map ⟨p₀, hp_att⟩ := by
          rw [(col k₁).agrees_b_int ⟨p₀, hp_att⟩]
          congr 1; exact Subtype.ext hp₀.symm
        have hmW₁ : (col k₁).collarMap z ∈ Set.range (W_int k₁).map := by
          rw [hm_b, ← (W_int k₁).agrees_boundary ⟨p₀, hp_att⟩]; exact ⟨p₀, rfl⟩
        exact Set.disjoint_left.mp (hW_pw hne) hmW₁ hmW₂
    · -- `Set.range (W_int k₁).map` disjoint from `Set.range (col k₂).collarMap`:
      rw [Set.disjoint_left]
      rintro m hmW₁ ⟨z, rfl⟩
      by_cases hz : z.1 ∈ whitneyModelOuterOpen
      · exact Set.disjoint_left.mp (W_int k₁).disjoint_obstacle hmW₁
          ((col k₂).outerOpen_subset_K ⟨z, hz, rfl⟩)
      · have hz_eq : z.1 0 ^ 2 + (z.1 1 - 3 / 2) ^ 2 = (1 / 8 : ℝ) ^ 2 :=
          le_antisymm (le_of_not_gt fun h => hz ⟨z.2.1, h⟩) z.2.2
        have hz_in : z.1 ∈ Set.range whitneyInnerParam := by
          rw [whitneyInnerParam_range_eq]; exact ⟨z.2.1, hz_eq.le⟩
        rcases hz_in with ⟨p₀, hp₀⟩
        have hp_att : p₀ ∈ attachingRegion := (whitneyInnerParam_attaching_iff p₀).mpr (hp₀.symm ▸ hz_eq)
        have hm_b : (col k₂).collarMap z = (b_int k₂).map ⟨p₀, hp_att⟩ := by
          rw [(col k₂).agrees_b_int ⟨p₀, hp_att⟩]
          congr 1; exact Subtype.ext hp₀.symm
        have hmW₂ : (col k₂).collarMap z ∈ Set.range (W_int k₂).map := by
          rw [hm_b, ← (W_int k₂).agrees_boundary ⟨p₀, hp_att⟩]; exact ⟨p₀, rfl⟩
        exact Set.disjoint_left.mp (hW_pw hne) hmW₁ hmW₂
  have hU_pw : Pairwise (Disjoint on U_box) := fun k₁ k₂ hne =>
    (hK_pw hne).mono (hU_sub k₁) (hU_sub k₂)
  let F : GlobalIsotopy M :=
    locallyFinitePasteGlobalIsotopy K_box U_box hK_lf hU_sub hU_pw F_box hF_fix
  have hKp_notU : ∀ m ∈ K_p, ∀ k, m ∉ U_box k := fun m hmKp k hmU => by
    rcases hU_sub k hmU with hCol | hW
    · exact Set.disjoint_left.mp (hCol_disj_Kp k) hCol hmKp
    · exact Set.disjoint_left.mp (W_int k).disjoint_obstacle hW (hKp_sub hmKp)
  have hF_fix_Kp : ∀ t m, m ∈ K_p → F.homeo t m = m := fun t m hmKp =>
    locallyFinitePasteGlobalIsotopy_outside K_box U_box hK_lf hU_sub hU_pw F_box hF_fix t m
      (hKp_notU m hmKp)
  refine ⟨F, hF_fix_Kp, fun x y => ?_⟩
  ext m
  constructor
  · rintro ⟨⟨a, haA, rfl⟩, hfaB⟩
    -- Check whether `a ∈ U_box k` for some `k`:
    by_cases hex : ∃ k, a ∈ U_box k
    · rcases hex with ⟨k, haU⟩
      have hfa_eq : F.homeo 1 a = (F_box k).homeo 1 a :=
        locallyFinitePasteGlobalIsotopy_in K_box U_box hK_lf hU_sub hU_pw F_box hF_fix k 1 a haU
      have hfaU : (F_box k).homeo 1 a ∈ U_box k := by
        by_contra hnot
        have hfix := hF_fix k 1 ((F_box k).homeo 1 a) hnot
        have heq : (F_box k).homeo 1 a = a := ((F_box k).homeo 1).injective hfix
        rw [heq] at hnot
        exact hnot haU
      have haCol : a ∈ Set.range (col k).collarMap := by
        rcases hU_sub k haU with hCol | hW
        · exact hCol
        · exfalso; exact Set.disjoint_left.mp (W_int k).disjoint_obstacle hW (hA_sub y haA)
      have hfaCol : (F_box k).homeo 1 a ∈ Set.range (col k).collarMap := by
        rcases hU_sub k hfaU with hCol | hW
        · exact hCol
        · exfalso; exact Set.disjoint_left.mp (W_int k).disjoint_obstacle hW (hB_sub x (hfa_eq ▸ hfaB))
      have hy_eq : y = pairY k := by
        by_contra hne
        exact Set.disjoint_left.mp (hCol_otherA k y hne) haA haCol
      have hx_eq : x = pairX k := by
        by_contra hne
        exact Set.disjoint_left.mp (hCol_otherB k x hne) (hfa_eq ▸ hfaB) hfaCol
      subst hy_eq; subst hx_eq
      have hmem : (F_box k).homeo 1 a ∈ ((F_box k).homeo 1 '' A (pairY k)) ∩ B (pairX k) :=
        ⟨⟨a, haA, rfl⟩, hfa_eq ▸ hfaB⟩
      rw [hF_sep k (A (pairY k)) (B (pairX k)) (hA_sub _) (hB_sub _) (hCol_A k) (hCol_B k)] at hmem
      exact absurd hfaCol hmem.2
    · have hfix : F.homeo 1 a = a :=
        locallyFinitePasteGlobalIsotopy_outside K_box U_box hK_lf hU_sub hU_pw F_box hF_fix 1 a
          (fun k hk => hex ⟨k, hk⟩)
      rw [hfix] at hfaB ⊢
      by_cases hdist : perm x = y ∧ a = p x
      · rw [ite_eq_left hdist.1]; exact hdist.2
      · exfalso
        obtain ⟨k, hkx, hky, haCol⟩ := hExcess_cover x y a ⟨haA, hfaB⟩ hdist
        subst hkx; subst hky
        have ha_notU : a ∉ U_box k := fun h => hex ⟨k, h⟩
        have hfix_k : (F_box k).homeo 1 a = a := hF_fix k 1 a ha_notU
        have hmem : a ∈ ((F_box k).homeo 1 '' A (pairY k)) ∩ B (pairX k) :=
          ⟨⟨a, haA, hfix_k⟩, hfaB⟩
        rw [hF_sep k (A (pairY k)) (B (pairX k)) (hA_sub _) (hB_sub _) (hCol_A k) (hCol_B k)] at hmem
        exact hmem.2 haCol
  · intro hm
    by_cases hxy : perm x = y
    · rw [ite_eq_left hxy] at hm
      subst hm; subst hxy
      have hfix : F.homeo 1 (p x) = p x := hF_fix_Kp 1 (p x) (hp_sub_Kp ⟨x, rfl⟩)
      exact ⟨⟨p x, (hp_in x).1, hfix⟩, (hp_in x).2⟩
    · rw [ite_eq_right hxy] at hm
      exact False.elim hm

end Part3APolynomialArchWhitneyMove

/-! ## Part 3B — In-Place Collar Absorption & Purely Topological 2/3-Handle Product Theorem
(ZERO Quotient Spaces, ZERO Smooth Structure on `W'`!) -/

section Part3BInPlaceCollarAbsorption

/-- **Internal Bottom Collar Inside `C.upper` (`UpperBottomCollar C`)**:
In any smooth Morse 5D cobordism `W = F⁻¹([0, 5])` with middle critical-value-free zone `(2, 3)`,
splitting `[2.4, 2.8]` at `2.6` provides `C.collar = F⁻¹([2.4, 2.6]) ≃ₜ M_mid × [0, 1]` together
with an adjacent closed bottom collar `uCol = F⁻¹([2.6, 2.8]) ≃ₜ M_mid × [0, 1]` inside
`C.upper = F⁻¹([2.6, 5])`, enabling **in-place** collar absorption `(C.collar ∪ C.upper) ≃ₜ C.upper`
fixing `C.upper \ uCol` pointwise and realizing ANY topological isotopy twist `H_tot : GlobalIsotopy M_mid`
directly on `W` (with ZERO quotient space and ZERO smooth structure on `W'`)! -/
structure UpperBottomCollar
    {W M_mid : Type*} [TopologicalSpace W] [TopologicalSpace M_mid]
    (C : CobordismMiddleCollar W M_mid) where
  uCol : Set C.upper
  uCore : Set C.upper
  isClosed_uCol : IsClosed uCol
  isClosed_uCore : IsClosed uCore
  cover_upper : uCol ∪ uCore = Set.univ
  uColHomeo : uCol ≃ₜ M_mid × unitInterval
  inter_collar_uCol : ∀ (x : C.collar) (hx : x.1 ∈ C.upper),
    ∃ hu : (⟨x.1, hx⟩ : C.upper) ∈ uCol,
      uColHomeo ⟨⟨x.1, hx⟩, hu⟩ = ((C.collarHomeo x).1, 0)
  uCol_zero_mem_collar : ∀ (m : M_mid),
    ((uColHomeo.symm (m, 0)).1 : C.upper).1 = (C.collarHomeo.symm (m, 1)).1
  inter_uCol_uCore : ∀ (y : uCol), y.1 ∈ uCore ↔ (uColHomeo y).2 = 1
  collar_disjoint_uCore : ∀ (x : C.collar) (hx : x.1 ∈ C.upper), (⟨x.1, hx⟩ : C.upper) ∉ uCore

/-- **In-Place Collar-Absorption Homeomorphism (`inPlaceCollarAbsorbHomeo`)**:
For ANY `C : CobordismMiddleCollar W M_mid`, ANY `U : UpperBottomCollar C`, and ANY purely
topological isotopy `H : GlobalIsotopy M_mid`, constructs an explicit homeomorphism
`eAbs : (C.collar ∪ C.upper : Set W) ≃ₜ C.upper` such that:
1. On `C.collar`: `(m, t) ↦ uCol ((H.homeo 1).symm (H.homeo t m), t / 2)`,
2. On `U.uCol`: `(m, s) ↦ uCol (m, 1/2 + s / 2)`,
3. On `U.uCore`: identity!
In particular, at the bottom seam `t = 0` (`C.lower ∩ C.collar`), `eAbs` carries
`C.collarHomeo.symm (m, 0)` identically to `U.uColHomeo.symm ((H.homeo 1).symm m, 0)`! -/
def inPlaceCollarAbsorbHomeo
    {W M_mid : Type*} [TopologicalSpace W] [TopologicalSpace M_mid]
    (C : CobordismMiddleCollar W M_mid) (U : UpperBottomCollar C)
    (H : GlobalIsotopy M_mid) :
    (C.collar ∪ C.upper : Set W) ≃ₜ C.upper := by
  classical
  let half : unitInterval → unitInterval := fun t => ⟨t.1 / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
  let upperHalf : unitInterval → unitInterval := fun s =>
    ⟨1 / 2 + s.1 / 2, by linarith [s.2.1], by linarith [s.2.2]⟩
  let fwd : (C.collar ∪ C.upper : Set W) → C.upper := fun x =>
    if hxC : x.1 ∈ C.collar then
      let p := C.collarHomeo ⟨x.1, hxC⟩
      (U.uColHomeo.symm ((H.homeo 1).symm (H.homeo p.2 p.1), half p.2)).1
    else
      let y : C.upper := ⟨x.1, x.2.resolve_left hxC⟩
      if hy : y ∈ U.uCol then
        let q := U.uColHomeo ⟨y, hy⟩
        (U.uColHomeo.symm (q.1, upperHalf q.2)).1
      else y
  let bwd : C.upper → (C.collar ∪ C.upper : Set W) := fun y =>
    if hy : y ∈ U.uCol then
      let q := U.uColHomeo ⟨y, hy⟩
      if hq : q.2.1 ≤ 1 / 2 then
        let t : unitInterval := ⟨2 * q.2.1, by linarith [q.2.2.1], by linarith⟩
        ⟨(C.collarHomeo.symm ((H.homeo t).symm (H.homeo 1 q.1), t)).1,
          Or.inl (C.collarHomeo.symm _).2⟩
      else
        let s : unitInterval := ⟨2 * q.2.1 - 1, by linarith, by linarith [q.2.2.2]⟩
        ⟨(U.uColHomeo.symm (q.1, s)).1.1, Or.inr (U.uColHomeo.symm (q.1, s)).1.2⟩
    else ⟨y.1, Or.inr y.2⟩
  -- Agreement at the seam `C.collar ∩ C.upper`:
  have hfwd_on_upper : ∀ (x : (C.collar ∪ C.upper : Set W)) (hxU : x.1 ∈ C.upper),
      fwd x =
        if hy : (⟨x.1, hxU⟩ : C.upper) ∈ U.uCol then
          let q := U.uColHomeo ⟨⟨x.1, hxU⟩, hy⟩
          (U.uColHomeo.symm (q.1, upperHalf q.2)).1
        else ⟨x.1, hxU⟩ := by
    intro x hxU
    by_cases hxC : x.1 ∈ C.collar
    · dsimp only [fwd]; rw [dite_eq_left hxC]
      obtain ⟨hu, hq⟩ := U.inter_collar_uCol ⟨x.1, hxC⟩ hxU
      rw [dite_eq_left hu]
      have ht1 : (C.collarHomeo ⟨x.1, hxC⟩).2 = 1 := (C.inter_upper_collar ⟨x.1, hxC⟩).mp hxU
      rw [hq]
      congr 1; apply congrArg U.uColHomeo.symm; apply Prod.ext
      · rw [ht1, (H.homeo 1).symm_apply_apply]
      · apply Subtype.ext; simp [half, upperHalf, ht1]
    · dsimp only [fwd]; rw [dite_eq_right hxC]
  have hfwd_on_uCore : ∀ (x : (C.collar ∪ C.upper : Set W)) (hxU : x.1 ∈ C.upper),
      (⟨x.1, hxU⟩ : C.upper) ∈ U.uCore → fwd x = ⟨x.1, hxU⟩ := by
    intro x hxU hcore
    rw [hfwd_on_upper x hxU]
    by_cases hy : (⟨x.1, hxU⟩ : C.upper) ∈ U.uCol
    · rw [dite_eq_left hy]
      have hs1 : (U.uColHomeo ⟨⟨x.1, hxU⟩, hy⟩).2 = 1 := (U.inter_uCol_uCore ⟨⟨x.1, hxU⟩, hy⟩).mp hcore
      have heq : ((U.uColHomeo ⟨⟨x.1, hxU⟩, hy⟩).1, upperHalf (U.uColHomeo ⟨⟨x.1, hxU⟩, hy⟩).2) =
          U.uColHomeo ⟨⟨x.1, hxU⟩, hy⟩ := by
        apply Prod.ext
        · rfl
        · rw [hs1]; apply Subtype.ext; norm_num [upperHalf]
      dsimp only
      rw [heq, U.uColHomeo.symm_apply_apply]
    · rw [dite_eq_right hy]
  -- Exact inverses:
  have hleft : ∀ x : (C.collar ∪ C.upper : Set W), bwd (fwd x) = x := by
    intro x
    by_cases hxC : x.1 ∈ C.collar
    · dsimp only [fwd]; rw [dite_eq_left hxC]
      set p := C.collarHomeo ⟨x.1, hxC⟩
      set y0 := U.uColHomeo.symm ((H.homeo 1).symm (H.homeo p.2 p.1), half p.2)
      have hy0 : y0.1 ∈ U.uCol := y0.2
      dsimp only [bwd]; rw [dite_eq_left hy0]
      have hq : U.uColHomeo ⟨y0.1, hy0⟩ = ((H.homeo 1).symm (H.homeo p.2 p.1), half p.2) :=
        U.uColHomeo.apply_symm_apply _
      have hle : (U.uColHomeo ⟨y0.1, hy0⟩).2.1 ≤ 1 / 2 := by
        rw [hq]; change p.2.1 / 2 ≤ 1 / 2; linarith [p.2.2.2]
      rw [dite_eq_left hle]
      apply Subtype.ext
      have ht_eq : (⟨2 * (U.uColHomeo ⟨y0.1, hy0⟩).2.1,
          by linarith [(U.uColHomeo ⟨y0.1, hy0⟩).2.2.1], by linarith⟩ : unitInterval) = p.2 := by
        apply Subtype.ext
        change 2 * (U.uColHomeo ⟨y0.1, hy0⟩).2.1 = p.2.1
        rw [hq]; change 2 * (p.2.1 / 2) = p.2.1; ring
      have hpair : (((H.homeo ⟨2 * (U.uColHomeo ⟨y0.1, hy0⟩).2.1,
          by linarith [(U.uColHomeo ⟨y0.1, hy0⟩).2.2.1], by linarith⟩).symm
          (H.homeo 1 (U.uColHomeo ⟨y0.1, hy0⟩).1)),
          ⟨2 * (U.uColHomeo ⟨y0.1, hy0⟩).2.1,
            by linarith [(U.uColHomeo ⟨y0.1, hy0⟩).2.2.1], by linarith⟩) = p := by
        apply Prod.ext
        · rw [ht_eq, hq]; simp
        · exact ht_eq
      change (C.collarHomeo.symm _).1 = x.1
      rw [hpair]
      exact congrArg Subtype.val (C.collarHomeo.symm_apply_apply ⟨x.1, hxC⟩)
    · have hxU : x.1 ∈ C.upper := x.2.resolve_left hxC
      dsimp only [fwd]; rw [dite_eq_right hxC]
      by_cases hy : (⟨x.1, hxU⟩ : C.upper) ∈ U.uCol
      · rw [dite_eq_left hy]
        set q := U.uColHomeo ⟨⟨x.1, hxU⟩, hy⟩
        set y0 := U.uColHomeo.symm (q.1, upperHalf q.2)
        have hy0 : y0.1 ∈ U.uCol := y0.2
        dsimp only [bwd]; rw [dite_eq_left hy0]
        have hq0 : U.uColHomeo ⟨y0.1, hy0⟩ = (q.1, upperHalf q.2) := U.uColHomeo.apply_symm_apply _
        by_cases hle : (U.uColHomeo ⟨y0.1, hy0⟩).2.1 ≤ 1 / 2
        · -- Only possible when `q.2 = 0`, contradicting `hxC`!
          exfalso
          have hq20 : q.2 = 0 := by
            apply Subtype.ext
            rw [hq0] at hle
            change 1 / 2 + q.2.1 / 2 ≤ 1 / 2 at hle
            change q.2.1 = 0
            linarith [q.2.2.1]
          have hmemC : x.1 = (C.collarHomeo.symm (q.1, 1)).1 := by
            have h1 := U.uCol_zero_mem_collar q.1
            have h2 : U.uColHomeo.symm (q.1, 0) = ⟨⟨x.1, hxU⟩, hy⟩ := by
              rw [← hq20]; exact U.uColHomeo.symm_apply_apply _
            rw [h2] at h1; exact h1
          exact hxC (hmemC.symm ▸ (C.collarHomeo.symm (q.1, 1)).2)
        · rw [dite_eq_right hle]
          apply Subtype.ext
          have hs_eq : (⟨2 * (U.uColHomeo ⟨y0.1, hy0⟩).2.1 - 1,
              by linarith, by linarith [(U.uColHomeo ⟨y0.1, hy0⟩).2.2.2]⟩ : unitInterval) = q.2 := by
            apply Subtype.ext
            change 2 * (U.uColHomeo ⟨y0.1, hy0⟩).2.1 - 1 = q.2.1
            rw [hq0]; change 2 * (1 / 2 + q.2.1 / 2) - 1 = q.2.1; ring
          have hpair : ((U.uColHomeo ⟨y0.1, hy0⟩).1,
              ⟨2 * (U.uColHomeo ⟨y0.1, hy0⟩).2.1 - 1,
                by linarith, by linarith [(U.uColHomeo ⟨y0.1, hy0⟩).2.2.2]⟩) = q := by
            apply Prod.ext
            · change (U.uColHomeo ⟨y0.1, hy0⟩).1 = q.1; rw [hq0]
            · exact hs_eq
          change (U.uColHomeo.symm _).1.1 = x.1
          rw [hpair]
          exact congrArg (fun z : U.uCol => z.1.1) (U.uColHomeo.symm_apply_apply ⟨⟨x.1, hxU⟩, hy⟩)
      · rw [dite_eq_right hy]
        dsimp only [bwd]; rw [dite_eq_right hy]
  have hright : ∀ y : C.upper, fwd (bwd y) = y := by
    intro y
    by_cases hy : y ∈ U.uCol
    · dsimp only [bwd]; rw [dite_eq_left hy]
      set q := U.uColHomeo ⟨y, hy⟩
      by_cases hq : q.2.1 ≤ 1 / 2
      · rw [dite_eq_left hq]
        set t : unitInterval := ⟨2 * q.2.1, by linarith [q.2.2.1], by linarith⟩
        set z := C.collarHomeo.symm ((H.homeo t).symm (H.homeo 1 q.1), t)
        have hzC : z.1 ∈ C.collar := z.2
        dsimp only [fwd]; rw [dite_eq_left hzC]
        have hp : C.collarHomeo ⟨z.1, hzC⟩ = ((H.homeo t).symm (H.homeo 1 q.1), t) :=
          C.collarHomeo.apply_symm_apply _
        have hpair : ((H.homeo 1).symm (H.homeo (C.collarHomeo ⟨z.1, hzC⟩).2 (C.collarHomeo ⟨z.1, hzC⟩).1),
            half (C.collarHomeo ⟨z.1, hzC⟩).2) = q := by
          apply Prod.ext
          · rw [hp]; simp
          · rw [hp]; apply Subtype.ext; change (2 * q.2.1) / 2 = q.2.1; ring
        rw [hpair]
        exact congrArg Subtype.val (U.uColHomeo.symm_apply_apply ⟨y, hy⟩)
      · rw [dite_eq_right hq]
        set s : unitInterval := ⟨2 * q.2.1 - 1, by linarith, by linarith [q.2.2.2]⟩
        set z := U.uColHomeo.symm (q.1, s)
        have hz_mem : z.1.1 ∈ C.collar ∪ C.upper := Or.inr z.1.2
        rw [hfwd_on_upper ⟨z.1.1, hz_mem⟩ z.1.2]
        have hzU : (⟨z.1.1, z.1.2⟩ : C.upper) ∈ U.uCol := z.2
        rw [dite_eq_left hzU]
        have hqz : U.uColHomeo ⟨⟨z.1.1, z.1.2⟩, hzU⟩ = (q.1, s) := U.uColHomeo.apply_symm_apply _
        have hpair : ((U.uColHomeo ⟨⟨z.1.1, z.1.2⟩, hzU⟩).1,
            upperHalf (U.uColHomeo ⟨⟨z.1.1, z.1.2⟩, hzU⟩).2) = q := by
          apply Prod.ext
          · rw [hqz]
          · rw [hqz]; apply Subtype.ext; change 1 / 2 + (2 * q.2.1 - 1) / 2 = q.2.1; ring
        dsimp only
        rw [hpair]
        exact congrArg Subtype.val (U.uColHomeo.symm_apply_apply ⟨y, hy⟩)
    · dsimp only [bwd]; rw [dite_eq_right hy]
      rw [hfwd_on_upper ⟨y.1, Or.inr y.2⟩ y.2, dite_eq_right hy]
  -- Continuity of `fwd` via 3 closed pieces (`C.collar`, `U.uCol`, `U.uCore`):
  have hcont_fwd : Continuous fwd := by
    let A₁ : Set (C.collar ∪ C.upper : Set W) := {x | x.1 ∈ C.collar}
    let A₂ : Set (C.collar ∪ C.upper : Set W) := {x | ∃ hx : x.1 ∈ C.upper, (⟨x.1, hx⟩ : C.upper) ∈ U.uCol}
    let A₃ : Set (C.collar ∪ C.upper : Set W) := {x | ∃ hx : x.1 ∈ C.upper, (⟨x.1, hx⟩ : C.upper) ∈ U.uCore}
    have hA₁ : IsClosed A₁ := C.isClosed_collar.preimage continuous_subtype_val
    have hA₂ : IsClosed A₂ := by
      have hClosed_W : IsClosed ((Subtype.val : C.upper → W) '' U.uCol) :=
        (C.isClosed_upper.isClosedEmbedding_subtypeVal).isClosedMap _ U.isClosed_uCol
      have hEq : A₂ = Subtype.val ⁻¹' ((Subtype.val : C.upper → W) '' U.uCol) := by
        ext x; simp only [A₂, mem_ofPred_eq, mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨hx, h⟩; exact ⟨⟨x.1, hx⟩, h, rfl⟩
        · rintro ⟨y, hy, hyx⟩
          refine ⟨hyx ▸ y.2, ?_⟩
          have heq : (⟨x.1, hyx ▸ y.2⟩ : C.upper) = y := Subtype.ext hyx.symm
          rwa [heq]
      rw [hEq]; exact hClosed_W.preimage continuous_subtype_val
    have hA₃ : IsClosed A₃ := by
      have hClosed_W : IsClosed ((Subtype.val : C.upper → W) '' U.uCore) :=
        (C.isClosed_upper.isClosedEmbedding_subtypeVal).isClosedMap _ U.isClosed_uCore
      have hEq : A₃ = Subtype.val ⁻¹' ((Subtype.val : C.upper → W) '' U.uCore) := by
        ext x; simp only [A₃, mem_ofPred_eq, mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨hx, h⟩; exact ⟨⟨x.1, hx⟩, h, rfl⟩
        · rintro ⟨y, hy, hyx⟩
          refine ⟨hyx ▸ y.2, ?_⟩
          have heq : (⟨x.1, hyx ▸ y.2⟩ : C.upper) = y := Subtype.ext hyx.symm
          rwa [heq]
      rw [hEq]; exact hClosed_W.preimage continuous_subtype_val
    have hcov : A₁ ∪ A₂ ∪ A₃ = Set.univ := by
      ext x; simp only [mem_union, mem_univ, iff_true]
      rcases x.2 with hxC | hxU
      · exact Or.inl (Or.inl hxC)
      · have hmem : (⟨x.1, hxU⟩ : C.upper) ∈ U.uCol ∪ U.uCore := U.cover_upper.symm ▸ mem_univ _
        rcases hmem with h | h
        · exact Or.inl (Or.inr ⟨hxU, h⟩)
        · exact Or.inr ⟨hxU, h⟩
    have hc1 : ContinuousOn fwd A₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : A₁.domRestrict fwd = fun q : A₁ =>
          let p := C.collarHomeo ⟨q.1.1, q.2⟩
          (U.uColHomeo.symm ((H.homeo 1).symm (H.homeo p.2 p.1), half p.2)).1 := by
        apply funext; intro q; change fwd q.1 = _; dsimp only [fwd]
        have hqC : q.1.1 ∈ C.collar := q.2
        rw [dite_eq_left hqC]
      rw [heq]
      have hp_cont : Continuous (fun q : A₁ => C.collarHomeo ⟨q.1.1, q.2⟩) :=
        C.collarHomeo.continuous.comp
          (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) (fun q => q.2))
      have hhalf_cont : Continuous half :=
        Continuous.subtype_mk ((continuous_subtype_val).div_const 2) _
      refine continuous_subtype_val.comp (U.uColHomeo.symm.continuous.comp ?_)
      refine Continuous.prodMk ?_ (hhalf_cont.comp (continuous_snd.comp hp_cont))
      exact (H.homeo 1).symm.continuous.comp
        (H.continuous_fwd.comp ((continuous_snd.comp hp_cont).prodMk (continuous_fst.comp hp_cont)))
    have hc2 : ContinuousOn fwd A₂ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : A₂.domRestrict fwd = fun q : A₂ =>
          let r := U.uColHomeo ⟨⟨q.1.1, q.2.1⟩, q.2.2⟩
          (U.uColHomeo.symm (r.1, upperHalf r.2)).1 := by
        apply funext; intro q; change fwd q.1 = _; rw [hfwd_on_upper q.1 q.2.1, dite_eq_left q.2.2]
      rw [heq]
      have hr_cont : Continuous (fun q : A₂ => U.uColHomeo ⟨⟨q.1.1, q.2.1⟩, q.2.2⟩) :=
        U.uColHomeo.continuous.comp
          (Continuous.subtype_mk
            (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) (fun q => q.2.1))
            (fun q => q.2.2))
      have huhalf_cont : Continuous upperHalf :=
        Continuous.subtype_mk (continuous_const.add (continuous_subtype_val.div_const 2)) _
      exact continuous_subtype_val.comp (U.uColHomeo.symm.continuous.comp
        ((continuous_fst.comp hr_cont).prodMk (huhalf_cont.comp (continuous_snd.comp hr_cont))))
    have hc3 : ContinuousOn fwd A₃ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : A₃.domRestrict fwd = fun q : A₃ => (⟨q.1.1, q.2.1⟩ : C.upper) := by
        apply funext; intro q; change fwd q.1 = _; exact hfwd_on_uCore q.1 q.2.1 q.2.2
      rw [heq]
      exact Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) (fun q => q.2.1)
    rw [continuous_iff_isClosed]
    intro S hS
    have hEq : fwd ⁻¹' S = (A₁ ∩ fwd ⁻¹' S) ∪ (A₂ ∩ fwd ⁻¹' S) ∪ (A₃ ∩ fwd ⁻¹' S) := by
      ext x
      have hx : x ∈ A₁ ∪ A₂ ∪ A₃ := hcov.symm ▸ mem_univ x
      simp only [mem_union, mem_inter_iff, mem_preimage]
      rcases hx with (h | h) | h <;> tauto
    rw [hEq]
    exact ((hc1.preimage_isClosed_of_isClosed hA₁ hS).union
      (hc2.preimage_isClosed_of_isClosed hA₂ hS)).union
      (hc3.preimage_isClosed_of_isClosed hA₃ hS)
  -- Continuity of `bwd` via 3 closed pieces (`uCol_bot`, `uCol_top`, `U.uCore`):
  have hcont_bwd : Continuous bwd := by
    let B₁ : Set C.upper := {y | ∃ hy : y ∈ U.uCol, (U.uColHomeo ⟨y, hy⟩).2.1 ≤ 1 / 2}
    let B₂ : Set C.upper := {y | ∃ hy : y ∈ U.uCol, 1 / 2 ≤ (U.uColHomeo ⟨y, hy⟩).2.1}
    let B₃ : Set C.upper := U.uCore
    have hB₁ : IsClosed B₁ := by
      have hEq : B₁ = Subtype.val '' {z : U.uCol | (U.uColHomeo z).2.1 ≤ 1 / 2} := by
        ext y; simp only [B₁, mem_ofPred_eq, Set.mem_image]
        constructor
        · rintro ⟨hy, h⟩; exact ⟨⟨y, hy⟩, h, rfl⟩
        · rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩
      rw [hEq]
      exact (U.isClosed_uCol.isClosedEmbedding_subtypeVal).isClosedMap _
        (isClosed_le (continuous_subtype_val.comp (continuous_snd.comp U.uColHomeo.continuous)) continuous_const)
    have hB₂ : IsClosed B₂ := by
      have hEq : B₂ = Subtype.val '' {z : U.uCol | 1 / 2 ≤ (U.uColHomeo z).2.1} := by
        ext y; simp only [B₂, mem_ofPred_eq, Set.mem_image]
        constructor
        · rintro ⟨hy, h⟩; exact ⟨⟨y, hy⟩, h, rfl⟩
        · rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩
      rw [hEq]
      exact (U.isClosed_uCol.isClosedEmbedding_subtypeVal).isClosedMap _
        (isClosed_le continuous_const (continuous_subtype_val.comp (continuous_snd.comp U.uColHomeo.continuous)))
    have hcov : B₁ ∪ B₂ ∪ B₃ = Set.univ := by
      ext y; simp only [mem_union, mem_univ, iff_true]
      have hmem : y ∈ U.uCol ∪ U.uCore := U.cover_upper.symm ▸ mem_univ y
      rcases hmem with hy | hy
      · by_cases h : (U.uColHomeo ⟨y, hy⟩).2.1 ≤ 1 / 2
        · exact Or.inl (Or.inl ⟨hy, h⟩)
        · exact Or.inl (Or.inr ⟨hy, le_of_not_ge h⟩)
      · exact Or.inr hy
    have hc1 : ContinuousOn bwd B₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : B₁.domRestrict bwd = fun r : B₁ =>
          let q := U.uColHomeo ⟨r.1, r.2.1⟩
          let t : unitInterval := ⟨2 * q.2.1, by linarith [q.2.2.1], by linarith [r.2.2]⟩
          (⟨(C.collarHomeo.symm ((H.homeo t).symm (H.homeo 1 q.1), t)).1,
            Or.inl (C.collarHomeo.symm _).2⟩ : (C.collar ∪ C.upper : Set W)) := by
        apply funext; intro r; change bwd r.1 = _; dsimp only [bwd]; rw [dite_eq_left r.2.1, dite_eq_left r.2.2]
      rw [heq]
      have hq_cont : Continuous (fun r : B₁ => U.uColHomeo ⟨r.1, r.2.1⟩) :=
        U.uColHomeo.continuous.comp (Continuous.subtype_mk continuous_subtype_val (fun r => r.2.1))
      have ht_cont : Continuous (fun r : B₁ =>
          (⟨2 * (U.uColHomeo ⟨r.1, r.2.1⟩).2.1, by linarith [(U.uColHomeo ⟨r.1, r.2.1⟩).2.2.1],
            by linarith [r.2.2]⟩ : unitInterval)) :=
        Continuous.subtype_mk
          (continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp hq_cont))) _
      refine Continuous.subtype_mk (continuous_subtype_val.comp (C.collarHomeo.symm.continuous.comp ?_)) _
      exact (H.continuous_bwd.comp (ht_cont.prodMk ((H.homeo 1).continuous.comp
        (continuous_fst.comp hq_cont)))).prodMk ht_cont
    have hc2 : ContinuousOn bwd B₂ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : B₂.domRestrict bwd = fun r : B₂ =>
          let q := U.uColHomeo ⟨r.1, r.2.1⟩
          let s : unitInterval := ⟨2 * q.2.1 - 1, by linarith [r.2.2], by linarith [q.2.2.2]⟩
          (⟨(U.uColHomeo.symm (q.1, s)).1.1, Or.inr (U.uColHomeo.symm (q.1, s)).1.2⟩ :
            (C.collar ∪ C.upper : Set W)) := by
        apply funext; intro r; change bwd r.1 = _
        dsimp only [bwd]; rw [dite_eq_left r.2.1]
        by_cases hle : (U.uColHomeo ⟨r.1, r.2.1⟩).2.1 ≤ 1 / 2
        · rw [dite_eq_left hle]
          have hhalf : (U.uColHomeo ⟨r.1, r.2.1⟩).2.1 = 1 / 2 := le_antisymm hle r.2.2
          have ht1 : (⟨2 * (U.uColHomeo ⟨r.1, r.2.1⟩).2.1,
              by linarith [(U.uColHomeo ⟨r.1, r.2.1⟩).2.2.1], by linarith⟩ : unitInterval) = 1 := by
            apply Subtype.ext; change 2 * (U.uColHomeo ⟨r.1, r.2.1⟩).2.1 = 1; linarith
          have hs0 : (⟨2 * (U.uColHomeo ⟨r.1, r.2.1⟩).2.1 - 1,
              by linarith [r.2.2], by linarith [(U.uColHomeo ⟨r.1, r.2.1⟩).2.2.2]⟩ : unitInterval) = 0 := by
            apply Subtype.ext; change 2 * (U.uColHomeo ⟨r.1, r.2.1⟩).2.1 - 1 = 0; linarith
          apply Subtype.ext
          change (C.collarHomeo.symm _).1 = (U.uColHomeo.symm _).1.1
          rw [ht1, hs0, (H.homeo 1).symm_apply_apply]
          exact (U.uCol_zero_mem_collar _).symm
        · rw [dite_eq_right hle]
      rw [heq]
      have hq_cont : Continuous (fun r : B₂ => U.uColHomeo ⟨r.1, r.2.1⟩) :=
        U.uColHomeo.continuous.comp (Continuous.subtype_mk continuous_subtype_val (fun r => r.2.1))
      have hs_cont : Continuous (fun r : B₂ =>
          (⟨2 * (U.uColHomeo ⟨r.1, r.2.1⟩).2.1 - 1, by linarith [r.2.2],
            by linarith [(U.uColHomeo ⟨r.1, r.2.1⟩).2.2.2]⟩ : unitInterval)) :=
        Continuous.subtype_mk
          ((continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp hq_cont))).sub
            continuous_const) _
      refine Continuous.subtype_mk
        (continuous_subtype_val.comp (continuous_subtype_val.comp
          (U.uColHomeo.symm.continuous.comp ((continuous_fst.comp hq_cont).prodMk hs_cont)))) _
    have hc3 : ContinuousOn bwd B₃ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : B₃.domRestrict bwd = fun r : B₃ => (⟨r.1.1, Or.inr r.1.2⟩ : (C.collar ∪ C.upper : Set W)) := by
        apply funext; intro r; change bwd r.1 = _
        dsimp only [bwd]
        by_cases hy : r.1 ∈ U.uCol
        · rw [dite_eq_left hy]
          have h1 : (U.uColHomeo ⟨r.1, hy⟩).2 = 1 := (U.inter_uCol_uCore ⟨r.1, hy⟩).mp r.2
          have hnot : ¬ (U.uColHomeo ⟨r.1, hy⟩).2.1 ≤ 1 / 2 := by rw [h1]; norm_num
          rw [dite_eq_right hnot]
          apply Subtype.ext
          have hpair : ((U.uColHomeo ⟨r.1, hy⟩).1,
              ⟨2 * (U.uColHomeo ⟨r.1, hy⟩).2.1 - 1,
                by linarith [lt_of_not_ge hnot], by linarith [(U.uColHomeo ⟨r.1, hy⟩).2.2.2]⟩) =
              U.uColHomeo ⟨r.1, hy⟩ := by
            apply Prod.ext
            · rfl
            · apply Subtype.ext; change 2 * (U.uColHomeo ⟨r.1, hy⟩).2.1 - 1 = (U.uColHomeo ⟨r.1, hy⟩).2.1
              rw [h1]; norm_num
          change (U.uColHomeo.symm _).1.1 = r.1.1
          rw [hpair]
          exact congrArg (fun z : U.uCol => z.1.1) (U.uColHomeo.symm_apply_apply ⟨r.1, hy⟩)
        · rw [dite_eq_right hy]
      rw [heq]
      exact Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) (fun r => (Or.inr r.1.2 : r.1.1 ∈ C.collar ∪ C.upper))
    rw [continuous_iff_isClosed]
    intro S hS
    have hEq : bwd ⁻¹' S = (B₁ ∩ bwd ⁻¹' S) ∪ (B₂ ∩ bwd ⁻¹' S) ∪ (B₃ ∩ bwd ⁻¹' S) := by
      ext y
      have hy : y ∈ B₁ ∪ B₂ ∪ B₃ := hcov.symm ▸ mem_univ y
      simp only [mem_union, mem_inter_iff, mem_preimage]
      rcases hy with (h | h) | h <;> tauto
    rw [hEq]
    exact ((hc1.preimage_isClosed_of_isClosed hB₁ hS).union
      (hc2.preimage_isClosed_of_isClosed hB₂ hS)).union
      (hc3.preimage_isClosed_of_isClosed U.isClosed_uCore hS)
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hcont_fwd
      continuous_invFun := hcont_bwd }

lemma inPlaceCollarAbsorbHomeo_symm_bot
    {W M_mid : Type*} [TopologicalSpace W] [TopologicalSpace M_mid]
    (C : CobordismMiddleCollar W M_mid) (U : UpperBottomCollar C)
    (H : GlobalIsotopy M_mid) (m : M_mid) :
    ((inPlaceCollarAbsorbHomeo C U H).symm (U.uColHomeo.symm ((H.homeo 1).symm m, 0)).1).1 =
      (C.collarHomeo.symm (m, 0)).1 := by
  classical
  let x : (C.collar ∪ C.upper : Set W) := ⟨(C.collarHomeo.symm (m, 0)).1, Or.inl (C.collarHomeo.symm (m, 0)).2⟩
  have hfwd : inPlaceCollarAbsorbHomeo C U H x = (U.uColHomeo.symm ((H.homeo 1).symm m, 0)).1 := by
    have hxC : x.1 ∈ C.collar := (C.collarHomeo.symm (m, 0)).2
    change (if hx : x.1 ∈ C.collar then _ else _) = _
    rw [dite_eq_left hxC]
    have hp : C.collarHomeo ⟨x.1, hxC⟩ = (m, 0) := C.collarHomeo.apply_symm_apply (m, 0)
    dsimp only
    congr 1; apply congrArg U.uColHomeo.symm; apply Prod.ext
    · rw [hp]; simp [H.homeo_zero]
    · rw [hp]; apply Subtype.ext; norm_num
  rw [← hfwd, (inPlaceCollarAbsorbHomeo C U H).symm_apply_apply]

/-- **Pullback of `Upper3HandleCobordism5D` Along Any Homeomorphism `e : W_new ≃ₜ W_hi`**:
Transports EVERY field of `Upper3HandleCobordism5D` functorially across `e`! -/
def Upper3HandleCobordism5D.pullback
    {W_new W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_new] [TopologicalSpace W_hi]
    [TopologicalSpace M_mid] [TopologicalSpace M₁]
    (Hi : Upper3HandleCobordism5D W_hi M_mid M₁ κ) (e : W_new ≃ₜ W_hi) :
    Upper3HandleCobordism5D W_new M_mid M₁ κ where
  collarHi := e ⁻¹' Hi.collarHi
  isClosed_collarHi := Hi.isClosed_collarHi.preimage e.continuous
  collarHiHomeo :=
    ({ toFun := fun x => ⟨e x.1, x.2⟩
       invFun := fun y => ⟨e.symm y.1, by simp [y.2]⟩
       left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
       right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
       continuous_toFun := continuous_induced_rng.mpr (e.continuous.comp continuous_subtype_val)
       continuous_invFun := continuous_induced_rng.mpr (e.symm.continuous.comp continuous_subtype_val) } :
      (e ⁻¹' Hi.collarHi : Set W_new) ≃ₜ Hi.collarHi).trans Hi.collarHiHomeo
  H3 := fun j => e ⁻¹' Hi.H3 j
  isClosed_H3 := fun j => (Hi.isClosed_H3 j).preimage e.continuous
  disjoint_H3 := fun _ _ hij => (Hi.disjoint_H3 hij).preimage e
  locallyFinite_H3 := fun x => by
    obtain ⟨V, hVnhds, hVfin⟩ := Hi.locallyFinite_H3 (e x)
    refine ⟨e ⁻¹' V, e.continuous.continuousAt.preimage_mem_nhds hVnhds,
      hVfin.subset fun j ⟨z, hzH, hzV⟩ => ⟨e z, hzH, hzV⟩⟩
  h3Chart := fun j =>
    ({ toFun := fun x => ⟨e x.1, x.2⟩
       invFun := fun y => ⟨e.symm y.1, by simp [y.2]⟩
       left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
       right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
       continuous_toFun := continuous_induced_rng.mpr (e.continuous.comp continuous_subtype_val)
       continuous_invFun := continuous_induced_rng.mpr (e.symm.continuous.comp continuous_subtype_val) } :
      (e ⁻¹' Hi.H3 j : Set W_new) ≃ₜ Hi.H3 j).trans (Hi.h3Chart j)
  cover_hi := by
    ext x; simp only [mem_union, mem_iUnion, mem_preimage, mem_univ, iff_true]
    have hx : e x ∈ Hi.collarHi ∪ ⋃ j, Hi.H3 j := Hi.cover_hi.symm ▸ mem_univ (e x)
    simpa [mem_union, mem_iUnion] using hx
  C := Hi.C
  isClosed_C := Hi.isClosed_C
  disjoint_C := Hi.disjoint_C
  locallyFinite_C := Hi.locallyFinite_C
  attach3 := Hi.attach3
  botEmb := e.symm ∘ Hi.botEmb
  continuous_botEmb := e.symm.continuous.comp Hi.continuous_botEmb
  botEmb_attach3 := fun j q => by
    change e.symm (Hi.botEmb (Hi.attach3 j q).1) = e.symm ((Hi.h3Chart j).symm ⟨q.1, q.2.1⟩).1
    rw [Hi.botEmb_attach3 j q]

/-- **In-Place Twisted Collar Absorption on `Upper3HandleCobordism5D`**:
Absorbs `C.collar` directly into `W_hi_abs := C.collar ∪ C.upper ⊆ W` along ANY topological isotopy
`H : GlobalIsotopy M_mid`, producing `Upper3HandleCobordism5D (C.collar ∪ C.upper) M_mid M₁ κ`
whose attaching tubes are literally `(H.homeo 1) '' Hi.C j` and whose `botEmb m` equals
`C.collarHomeo.symm (m, 0)` (matching `Lo.topEmb m` identically on `W` — ZERO quotients, ZERO
smooth structure on `W'`)! -/
def Upper3HandleCobordism5D.absorbTwistedCollar
    {W M_mid M₁ κ : Type*}
    [TopologicalSpace W] [TopologicalSpace M_mid] [TopologicalSpace M₁]
    (C : CobordismMiddleCollar W M_mid) (U : UpperBottomCollar C)
    (Hi : Upper3HandleCobordism5D C.upper M_mid M₁ κ)
    (H : GlobalIsotopy M_mid) :
    Upper3HandleCobordism5D (C.collar ∪ C.upper : Set W) M_mid M₁ κ :=
  (Hi.twistBottom (H.homeo 1)).pullback (inPlaceCollarAbsorbHomeo C U H)

lemma Upper3HandleCobordism5D.absorbTwistedCollar_botEmb
    {W M_mid M₁ κ : Type*}
    [TopologicalSpace W] [TopologicalSpace M_mid] [TopologicalSpace M₁]
    (C : CobordismMiddleCollar W M_mid) (U : UpperBottomCollar C)
    (Hi : Upper3HandleCobordism5D C.upper M_mid M₁ κ)
    (hHi_bot : ∀ m : M_mid, Hi.botEmb m = (U.uColHomeo.symm (m, 0)).1)
    (H : GlobalIsotopy M_mid) (m : M_mid) :
    ((Hi.absorbTwistedCollar C U H).botEmb m).1 = (C.collarHomeo.symm (m, 0)).1 := by
  change ((inPlaceCollarAbsorbHomeo C U H).symm (Hi.botEmb ((H.homeo 1).symm m))).1 = _
  rw [hHi_bot ((H.homeo 1).symm m)]
  exact inPlaceCollarAbsorbHomeo_symm_bot C U H m

/-- **Part 3B Headline Theorem (`topological_product_of_inPlace_collarAbsorbed_23_handles_5d`)**:
Purely topological 5D 2/3-handle cancellation directly on **`W` itself** (ZERO quotient spaces,
ZERO smooth structure on `W'`!):
Given `C : CobordismMiddleCollar W M_mid` with an internal upper collar `U : UpperBottomCollar C`,
`Lo : Lower2HandleCobordism5D C.lower M₀ M_mid ι`, `Hi : Upper3HandleCobordism5D C.upper M_mid M₁ κ`,
and ANY purely topological isotopy `H : GlobalIsotopy M_mid` whose twisted collar absorption
`Hi_abs := Hi.absorbTwistedCollar C U H` satisfies the topological geometric cancellation model
against `Lo` (in the 4-balls `B i ⊆ M₀`, `B1 i ⊆ M₁` with exterior identification `extBaseIso`),
constructs a literal **`Topological23HandleCobordism5D W M₀ M_mid M₁ ι κ`** on `W` and invokes
`topological_cancelling_2_3_handles_product_5d` to return:
**`∃ e : W ≃ₜ M₀ × unitInterval, ∀ m : M₀, e (Lo.collarLoHomeo.symm (m, 0)).1.1 = (m, 0)`**! -/
theorem topological_product_of_inPlace_collarAbsorbed_23_handles_5d
    {W M₀ M_mid M₁ ι κ : Type*}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [TopologicalSpace M_mid] [TopologicalSpace M₁]
    (C : CobordismMiddleCollar W M_mid) (U : UpperBottomCollar C)
    (Lo : Lower2HandleCobordism5D C.lower M₀ M_mid ι)
    (Hi : Upper3HandleCobordism5D C.upper M_mid M₁ κ)
    (hLo_top : ∀ m : M_mid, (Lo.topEmb m).1 = (C.collarHomeo.symm (m, 0)).1)
    (hHi_bot : ∀ m : M_mid, Hi.botEmb m = (U.uColHomeo.symm (m, 0)).1)
    (H : GlobalIsotopy M_mid)
    (perm : ι ≃ κ)
    (B : ι → Set M₀) (isClosed_B : ∀ i, IsClosed (B i))
    (disjoint_B : Pairwise (Disjoint on B)) (locallyFinite_B : LocallyFinite B)
    (chartB : ∀ i, B i ≃ₜ Q4)
    (isOpen_intB : ∀ i, IsOpen {m : M₀ | ∃ h : m ∈ B i, (chartB i ⟨m, h⟩).1 ∈ Q4Int})
    (B1 : ι → Set M₁) (isClosed_B1 : ∀ i, IsClosed (B1 i))
    (disjoint_B1 : Pairwise (Disjoint on B1)) (locallyFinite_B1 : LocallyFinite B1)
    (chartB1 : ∀ i, B1 i ≃ₜ Q4)
    (isOpen_intB1 : ∀ i, IsOpen {m : M₁ | ∃ h : m ∈ B1 i, (chartB1 i ⟨m, h⟩).1 ∈ Q4Int})
    (extBaseIso :
      ((⋃ i, {m : M₀ | ∃ h : m ∈ B i, (chartB i ⟨m, h⟩).1 ∈ Q4Int})ᶜ : Set M₀) ≃ₜ
      ((⋃ i, {m : M₁ | ∃ h : m ∈ B1 i, (chartB1 i ⟨m, h⟩).1 ∈ Q4Int})ᶜ : Set M₁))
    (extBaseIso_on_bdry : ∀ (i : ι) (w : Q4) (_hw : supNorm4 w.1 = 1)
      (hm : ((chartB i).symm w).1 ∈
        ((⋃ k, {m : M₀ | ∃ h : m ∈ B k, (chartB k ⟨m, h⟩).1 ∈ Q4Int})ᶜ : Set M₀)),
      (extBaseIso ⟨((chartB i).symm w).1, hm⟩).1 = ((chartB1 i).symm w).1)
    (attach2_in_B : ∀ (i : ι) (q : ModelA2) (hAtt : q.1 ∈ B4Att),
      (Lo.attach2 i q).1 = ((chartB i).symm (scaleHalfQ4 (gAttHomeo ⟨q.1, hAtt⟩))).1)
    (attach3_south_on_belt2 : ∀ (i : ι) (q : P5) (h2 : q ∈ ModelH2) (h3 : q ∈ ModelH3),
      ((Lo.h2Chart i).symm ⟨q, h2⟩).1.1 =
        (((Hi.absorbTwistedCollar C U H).h3Chart (perm i)).symm ⟨q, h3⟩).1.1)
    (attach3_north_on_lower : ∀ (i : ι) (q : P5) (h3 : q ∈ ModelH3) (hAtt : q ∈ B4Att),
      (((Hi.absorbTwistedCollar C U H).h3Chart (perm i)).symm ⟨q, h3⟩).1.1 =
        (Lo.collarLoHomeo.symm
          (((chartB i).symm (scaleHalfQ4 (gAttHomeo ⟨q, hAtt⟩))).1,
           ⟨1 / 3, by norm_num, le_rfl⟩)).1.1)
    (belt2_south_on_upper : ∀ (i : ι) (q : P5) (h2 : q ∈ ModelH2) (hTop : q ∈ B4Top),
      ((Lo.h2Chart i).symm ⟨q, h2⟩).1.1 =
        ((Hi.absorbTwistedCollar C U H).collarHiHomeo.symm
          (((chartB1 i).symm (scaleHalfQ4 (gTopAligned ⟨q, hTop⟩))).1, 0)).1.1)
    (belt3_on_upper : ∀ (i : ι) (q : P5) (h3 : q ∈ ModelH3) (hTop : q ∈ B4Top),
      (((Hi.absorbTwistedCollar C U H).h3Chart (perm i)).symm ⟨q, h3⟩).1.1 =
        ((Hi.absorbTwistedCollar C U H).collarHiHomeo.symm
          (((chartB1 i).symm (scaleHalfQ4 (gTopAligned ⟨q, hTop⟩))).1, 0)).1.1)
    (collar_glue_in_B : ∀ (i : ι) (w : Q4) (_hw : 1 / 2 ≤ supNorm4 w.1),
      ((Hi.absorbTwistedCollar C U H).collarHiHomeo.symm (((chartB1 i).symm w).1, 0)).1.1 =
        (Lo.collarLoHomeo.symm (((chartB i).symm w).1, ⟨1 / 3, by norm_num, le_rfl⟩)).1.1)
    (collar_glue_ext : ∀ (m : ((⋃ i, {m : M₀ | ∃ h : m ∈ B i, (chartB i ⟨m, h⟩).1 ∈ Q4Int})ᶜ : Set M₀)),
      ((Hi.absorbTwistedCollar C U H).collarHiHomeo.symm ((extBaseIso m).1, 0)).1.1 =
        (Lo.collarLoHomeo.symm (m.1, ⟨1 / 3, by norm_num, le_rfl⟩)).1.1)
    (inter_lower_H2 : ∀ (i : ι) (m : M₀) (t : Icc (0 : ℝ) (1 / 3)) (q : ModelH2),
      (Lo.collarLoHomeo.symm (m, t)).1.1 = ((Lo.h2Chart i).symm q).1.1 →
        ∃ hAtt : q.1 ∈ B4Att,
          t.1 = 1 / 3 ∧ m = ((chartB i).symm (scaleHalfQ4 (gAttHomeo ⟨q.1, hAtt⟩))).1)
    (inter_lower_H3 : ∀ (i : ι) (m : M₀) (t : Icc (0 : ℝ) (1 / 3)) (q : ModelH3),
      (Lo.collarLoHomeo.symm (m, t)).1.1 =
          (((Hi.absorbTwistedCollar C U H).h3Chart (perm i)).symm q).1.1 →
        ∃ hAtt : q.1 ∈ B4Att,
          t.1 = 1 / 3 ∧ m = ((chartB i).symm (scaleHalfQ4 (gAttHomeo ⟨q.1, hAtt⟩))).1)
    (inter_H2_H3 : ∀ (i k : ι) (q₂ : ModelH2) (q₃ : ModelH3),
      ((Lo.h2Chart i).symm q₂).1.1 =
          (((Hi.absorbTwistedCollar C U H).h3Chart (perm k)).symm q₃).1.1 →
        i = k ∧ q₂.1 = q₃.1)
    (inter_upper_H2 : ∀ (i : ι) (m₁ : M₁) (s : unitInterval) (q : ModelH2),
      ((Hi.absorbTwistedCollar C U H).collarHiHomeo.symm (m₁, s)).1.1 =
          ((Lo.h2Chart i).symm q).1.1 →
        ∃ hTop : q.1 ∈ B4Top,
          s = 0 ∧ m₁ = ((chartB1 i).symm (scaleHalfQ4 (gTopAligned ⟨q.1, hTop⟩))).1)
    (inter_upper_H3 : ∀ (i : ι) (m₁ : M₁) (s : unitInterval) (q : ModelH3),
      ((Hi.absorbTwistedCollar C U H).collarHiHomeo.symm (m₁, s)).1.1 =
          (((Hi.absorbTwistedCollar C U H).h3Chart (perm i)).symm q).1.1 →
        ∃ hTop : q.1 ∈ B4Top,
          s = 0 ∧ m₁ = ((chartB1 i).symm (scaleHalfQ4 (gTopAligned ⟨q.1, hTop⟩))).1)
    (inter_lower_upper : ∀ (m : M₀) (t : Icc (0 : ℝ) (1 / 3)) (m₁ : M₁) (s : unitInterval),
      (Lo.collarLoHomeo.symm (m, t)).1.1 =
          ((Hi.absorbTwistedCollar C U H).collarHiHomeo.symm (m₁, s)).1.1 →
        t.1 = 1 / 3 ∧ s = 0 ∧
        (∀ (i : ι) (hm : m ∈ B i), ∃ hm₁ : m₁ ∈ B1 i,
          chartB i ⟨m, hm⟩ = chartB1 i ⟨m₁, hm₁⟩ ∧ 1 / 2 ≤ supNorm4 (chartB i ⟨m, hm⟩).1) ∧
        (∀ (i : ι) (hm₁ : m₁ ∈ B1 i), ∃ hm : m ∈ B i,
          chartB i ⟨m, hm⟩ = chartB1 i ⟨m₁, hm₁⟩ ∧ 1 / 2 ≤ supNorm4 (chartB i ⟨m, hm⟩).1) ∧
        (∀ (hm : m ∈ ((⋃ i, {x : M₀ | ∃ h : x ∈ B i, (chartB i ⟨x, h⟩).1 ∈ Q4Int})ᶜ : Set M₀)),
          m₁ = (extBaseIso ⟨m, hm⟩).1)) :
    ∃ e : W ≃ₜ M₀ × unitInterval,
      ∀ m : M₀, e (Lo.collarLoHomeo.symm (m, ⟨0, le_rfl, by norm_num⟩)).1.1 = (m, 0) := by
  let H23 : Topological23HandleCobordism5D W M₀ M_mid M₁ ι κ :=
    { W_lo := C.lower
      W_hi := C.collar ∪ C.upper
      isClosed_W_lo := C.isClosed_lower
      isClosed_W_hi := C.isClosed_collar.union C.isClosed_upper
      cover_W := by rw [← Set.union_assoc]; exact C.cover
      lo := Lo
      hi := Hi.absorbTwistedCollar C U H
      mid_agree := fun m => by
        rw [hLo_top m, Hi.absorbTwistedCollar_botEmb C U hHi_bot H m]
      perm := perm
      B := B
      isClosed_B := isClosed_B
      disjoint_B := disjoint_B
      locallyFinite_B := locallyFinite_B
      chartB := chartB
      isOpen_intB := isOpen_intB
      B1 := B1
      isClosed_B1 := isClosed_B1
      disjoint_B1 := disjoint_B1
      locallyFinite_B1 := locallyFinite_B1
      chartB1 := chartB1
      isOpen_intB1 := isOpen_intB1
      extBaseIso := extBaseIso
      extBaseIso_on_bdry := extBaseIso_on_bdry
      attach2_in_B := attach2_in_B
      attach3_south_on_belt2 := attach3_south_on_belt2
      attach3_north_on_lower := attach3_north_on_lower
      belt2_south_on_upper := belt2_south_on_upper
      belt3_on_upper := belt3_on_upper
      collar_glue_in_B := collar_glue_in_B
      collar_glue_ext := collar_glue_ext
      inter_lower_H2 := inter_lower_H2
      inter_lower_H3 := inter_lower_H3
      inter_H2_H3 := inter_H2_H3
      inter_upper_H2 := inter_upper_H2
      inter_upper_H3 := inter_upper_H3
      inter_lower_upper := inter_lower_upper }
  exact topological_cancelling_2_3_handles_product_5d H23

end Part3BInPlaceCollarAbsorption

/-! ## Part 4 — Concrete Non-Vacuity Witnesses on `Euc 4` & `Euc 4 × [0, 1]` -/

section Part4NonVacuityWitnesses

/-- Concrete non-vacuity witness for `whitneyBoxIsotopy`: the model sheets `whitneyModelSheetA`
and `whitneyModelSheetB` genuinely intersect at `(√(1/2), 1, 0, 0)` and `(-√(1/2), 1, 0, 0)`,
yet `whitneyBoxIsotopy.homeo 1` separates them completely while fixing `whitneyModelBoxIntᶜ`! -/
theorem nonvacuity_whitneyBoxIsotopy_euc4 :
    (whitneyModelSheetA ∩ whitneyModelSheetB).Nonempty ∧
    Disjoint ((whitneyBoxIsotopy.homeo 1) '' whitneyModelSheetA) whitneyModelSheetB ∧
    (∀ t x, x ∉ whitneyModelBoxInt → whitneyBoxIsotopy.homeo t x = x) := by
  refine ⟨⟨WithLp.toLp 2 ![Real.sqrt (1 / 2), 1, 0, 0], ?_, ?_⟩,
    whitneyBoxIsotopy_disjoint_sheets, whitneyBoxIsotopy_fix_outside⟩
  · have hs : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · simp only [Matrix.cons_val_zero]
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith [Real.sqrt_nonneg (1 / 2)]
    · norm_num
    · norm_num
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith
    · norm_num
  · have hs : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · simp only [Matrix.cons_val_zero]
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith [Real.sqrt_nonneg (1 / 2)]
    · norm_num
    · norm_num
    · norm_num
    · norm_num

/-- Concrete non-vacuity witness for `inPlaceCollarAbsorbHomeo` on `Euc 4 × unitInterval` with the
genuinely moving global isotopy `whitneyBoxIsotopy`! -/
theorem nonvacuity_inPlaceCollarAbsorb_euc4 :
    let W := Euc 4 × unitInterval
    ∃ (C : CobordismMiddleCollar W (Euc 4)),
      Nonempty (UpperBottomCollar C) ∧
      Nonempty ((C.collar ∪ C.upper : Set W) ≃ₜ C.upper) := by
  intro W
  let lower : Set W := {p | p.2.1 ≤ 1 / 4}
  let collar : Set W := {p | 1 / 4 ≤ p.2.1 ∧ p.2.1 ≤ 1 / 2}
  let upper : Set W := {p | 1 / 2 ≤ p.2.1}
  have hc_low : IsClosed lower := isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
  have hc_col : IsClosed collar :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
  have hc_up : IsClosed upper := isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
  let colHomeo : collar ≃ₜ Euc 4 × unitInterval :=
    { toFun := fun p => (p.1.1, ⟨4 * (p.1.2.1 - 1 / 4), by linarith [p.2.1], by linarith [p.2.2]⟩)
      invFun := fun q => ⟨(q.1, ⟨1 / 4 + q.2.1 / 4, by linarith [q.2.2.1], by linarith [q.2.2.2]⟩),
        by linarith [q.2.2.1], by linarith [q.2.2.2]⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (Subtype.ext (by change 1 / 4 + 4 * (p.1.2.1 - 1 / 4) / 4 = p.1.2.1; ring)))
      right_inv := fun q => Prod.ext rfl (Subtype.ext (by change 4 * (1 / 4 + q.2.1 / 4 - 1 / 4) = q.2.1; ring))
      continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
        (Continuous.subtype_mk (continuous_const.mul
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).sub continuous_const)) _)
      continuous_invFun := Continuous.subtype_mk (continuous_fst.prodMk
        (Continuous.subtype_mk (continuous_const.add ((continuous_subtype_val.comp continuous_snd).div_const 4)) _)) _ }
  let C : CobordismMiddleCollar W (Euc 4) :=
    { lower := lower
      collar := collar
      upper := upper
      isClosed_lower := hc_low
      isClosed_collar := hc_col
      isClosed_upper := hc_up
      cover := by
        ext ⟨x, t⟩; simp only [mem_union, mem_univ, iff_true, lower, collar, upper, mem_ofPred_eq]
        by_cases h1 : t.1 ≤ 1 / 4
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : t.1 ≤ 1 / 2
          · exact Or.inl (Or.inr ⟨le_of_not_ge h1, h2⟩)
          · exact Or.inr (le_of_not_ge h2)
      disjoint_lower_upper := by
        rw [Set.disjoint_left]; intro p hp1 hp2
        change p.2.1 ≤ 1 / 4 at hp1; change 1 / 2 ≤ p.2.1 at hp2; linarith
      collarHomeo := colHomeo
      inter_lower_collar := fun p => by
        rw [Subtype.ext_iff]; change p.1.2.1 ≤ 1 / 4 ↔ 4 * (p.1.2.1 - 1 / 4) = 0
        constructor <;> intro h <;> linarith [p.2.1]
      inter_upper_collar := fun p => by
        rw [Subtype.ext_iff]; change 1 / 2 ≤ p.1.2.1 ↔ 4 * (p.1.2.1 - 1 / 4) = 1
        constructor <;> intro h <;> linarith [p.2.2] }
  let uCol : Set C.upper := {p : C.upper | p.1.2.1 ≤ 3 / 4}
  let uCore : Set C.upper := {p : C.upper | 3 / 4 ≤ p.1.2.1}
  let uColHomeo : uCol ≃ₜ Euc 4 × unitInterval :=
    { toFun := fun p => (p.1.1.1, ⟨4 * (p.1.1.2.1 - 1 / 2),
        by have h1 : 1 / 2 ≤ p.1.1.2.1 := p.1.2; linarith,
        by have h2 : p.1.1.2.1 ≤ 3 / 4 := p.2; linarith⟩)
      invFun := fun q =>
        ⟨⟨(q.1, ⟨1 / 2 + q.2.1 / 4, by linarith [q.2.2.1], by linarith [q.2.2.2]⟩),
          by change 1 / 2 ≤ 1 / 2 + q.2.1 / 4; linarith [q.2.2.1]⟩,
          by change 1 / 2 + q.2.1 / 4 ≤ 3 / 4; linarith [q.2.2.2]⟩
      left_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext
        (by change 1 / 2 + 4 * (p.1.1.2.1 - 1 / 2) / 4 = p.1.1.2.1; ring))))
      right_inv := fun q => Prod.ext rfl (Subtype.ext
        (by change 4 * (1 / 2 + q.2.1 / 4 - 1 / 2) = q.2.1; ring))
      continuous_toFun :=
        (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
          (Continuous.subtype_mk (continuous_const.mul
            ((continuous_subtype_val.comp (continuous_snd.comp
              (continuous_subtype_val.comp continuous_subtype_val))).sub continuous_const)) _)
      continuous_invFun := continuous_induced_rng.mpr (continuous_induced_rng.mpr
        (continuous_fst.prodMk (Continuous.subtype_mk
          (continuous_const.add ((continuous_subtype_val.comp continuous_snd).div_const 4)) _))) }
  let U : UpperBottomCollar C :=
    { uCol := uCol
      uCore := uCore
      isClosed_uCol := isClosed_le
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) continuous_const
      isClosed_uCore := isClosed_le continuous_const
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
      cover_upper := by
        ext p; simp only [mem_union, mem_univ, iff_true, uCol, uCore, mem_ofPred_eq]
        exact le_total p.1.2.1 (3 / 4)
      uColHomeo := uColHomeo
      inter_collar_uCol := fun x hx => by
        have ht : x.1.2.1 = 1 / 2 := le_antisymm x.2.2 hx
        refine ⟨by change x.1.2.1 ≤ 3 / 4; linarith, ?_⟩
        apply Prod.ext
        · rfl
        · apply Subtype.ext; change 4 * (x.1.2.1 - 1 / 2) = 0; linarith
      uCol_zero_mem_collar := fun m => by
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          change (1 / 2 : ℝ) + (0 : ℝ) / 4 = 1 / 4 + (1 : ℝ) / 4
          norm_num
      inter_uCol_uCore := fun y => by
        have hy2 : y.1.1.2.1 ≤ 3 / 4 := y.2
        rw [Subtype.ext_iff]; change 3 / 4 ≤ y.1.1.2.1 ↔ 4 * (y.1.1.2.1 - 1 / 2) = 1
        constructor <;> intro h <;> linarith
      collar_disjoint_uCore := fun x _ hcore => by
        have h1 : x.1.2.1 ≤ 1 / 2 := x.2.2
        change 3 / 4 ≤ x.1.2.1 at hcore
        linarith }
  exact ⟨C, ⟨U⟩, ⟨inPlaceCollarAbsorbHomeo C U whitneyBoxIsotopy⟩⟩

end Part4NonVacuityWitnesses

end Poincare4DModern.Outer
