import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step5_AlignmentAndProduct5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Ch. 20 Step 2A — 5D Model Handle Reparametrization, L-Shape Collar Peeling, and Tube Shrinking

This module constructs the universal, purely topological 5D model homeomorphisms used to realize
controlled 2-handle and 3-handle slides on a `Regular23HandleCobordism5D` with **ZERO** quotient
spaces and **ZERO** smooth structure assumptions on any modified 5-manifold:

1. **Part 1 — Radial Cone Homeomorphisms & Simultaneous Handle-Sphere Reparametrizations**:
   - `coneDisk3 (φ : unitSphere 3 ≃ₜ unitSphere 3) : unitDisk 3 ≃ₜ unitDisk 3`
   - `reparamUpper3Handles_5d`: simultaneously reparametrizes the attaching 2-spheres (`unitSphere 3`)
     of ANY family of 3-handles in `Regular23HandleCobordism5D` (handling both orientation flips
     `reflectX0SphereS2` and polar Möbius/`SO(3)` alignments with zero control cost!).
   - `reparamLower2Handles_5d`: exact symmetric dual simultaneously reparametrizing the belt 2-spheres
     of ANY family of 2-handles in `Regular23HandleCobordism5D`.

2. **Part 2 — The Compact 5D L-Shape Handle-Neighborhood Model `L5`**:
   - `L5 := {p : Euc 3 × Euc 2 | ‖p.1‖ ≤ 2 ∧ ‖p.2‖ ≤ 2 ∧ (‖p.1‖ ≤ 1 ∨ 1 ≤ ‖p.2‖)}`,
     modeling `H3 ∪ collarHi(hiBelt3, [0, s₀]) ∪ collarHi(hiFlow(hiTube \ int C), [0, s₀])` with
     bottom face `L5Bot ≃ₜ unitSphere 3 × closedBall (0 : Euc 2) 2` (`tubeToL5Bot`).
   - `peelCollarL5Homeo` & `peelInnerL5Homeo`: explicit singularity-free rational homeomorphisms
     peeling a genuine product bottom collar `(unitSphere 3 × closedBall 0 2) × [0, 1/4]` off `L5`
     while leaving an inner copy `L5Inner ≃ₜ L5` whose bottom face matches `tubeToL5Bot` identically!
   - `shrinkL5 (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) : L5 ≃ₜ L5`: explicit singularity-free
     homeomorphism fixing the outer wall `{‖p.1‖ = 2}` and top face `{‖p.2‖ = 2}` pointwise and
     shrinking the attaching tube `{‖p.1‖ = 1, ‖p.2‖ ≤ 1}` down to `{‖p.1‖ = 1, ‖p.2‖ ≤ ρ}`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Poincare4DModern.Core Poincare4DModern.DiffTop

/-! ## Part 1 — Radial Cone Homeomorphisms & Simultaneous Handle-Sphere Reparametrizations -/

section Part1ConeAndReparam

/-- Radial cone extension of any self-homeomorphism `φ : unitSphere 3 ≃ₜ unitSphere 3`
to `unitDisk 3`, preserving Euclidean norms identically. -/
def coneDisk3Fun (φ : unitSphere 3 ≃ₜ unitSphere 3) (x : unitDisk 3) : unitDisk 3 :=
  if h : x.1 = 0 then ⟨0, mem_closedBall_self zero_le_one⟩
  else
    let u : unitSphere 3 := ⟨‖x.1‖⁻¹ • x.1, by
      rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (norm_pos_iff.mpr h), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
    ⟨‖x.1‖ • (φ u).1, by
      show ‖x.1‖ • (φ u).1 ∈ Metric.closedBall (0 : Euc 3) 1
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg x.1), mem_sphere_zero_iff_norm.mp (φ u).2, mul_one]
      exact mem_closedBall_zero_iff.mp x.2⟩

lemma norm_coneDisk3Fun (φ : unitSphere 3 ≃ₜ unitSphere 3) (x : unitDisk 3) :
    ‖(coneDisk3Fun φ x).1‖ = ‖x.1‖ := by
  unfold coneDisk3Fun
  split_ifs with h
  · simp [h]
  · simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x.1)]
    rw [mem_sphere_zero_iff_norm.mp (φ _).2, mul_one]

lemma coneDisk3Fun_eq_zero_iff (φ : unitSphere 3 ≃ₜ unitSphere 3) (x : unitDisk 3) :
    (coneDisk3Fun φ x).1 = 0 ↔ x.1 = 0 := by
  rw [← norm_eq_zero, norm_coneDisk3Fun, norm_eq_zero]

lemma coneDisk3Fun_on_sphere (φ : unitSphere 3 ≃ₜ unitSphere 3) (θ : unitSphere 3) :
    (coneDisk3Fun φ ⟨θ.1, by
      rw [unitDisk, mem_closedBall_zero_iff]; exact le_of_eq (mem_sphere_zero_iff_norm.mp θ.2)⟩).1 =
      (φ θ).1 := by
  have h1 : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hne : θ.1 ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; norm_num at h1
  unfold coneDisk3Fun
  simp only [hne, ↓reduceDIte, h1, inv_one, one_smul]

lemma coneDisk3Fun_left_inv (φ : unitSphere 3 ≃ₜ unitSphere 3) (x : unitDisk 3) :
    coneDisk3Fun φ.symm (coneDisk3Fun φ x) = x := by
  apply Subtype.ext
  by_cases h : x.1 = 0
  · have hy : (coneDisk3Fun φ x).1 = 0 := (coneDisk3Fun_eq_zero_iff φ x).mpr h
    simp only [coneDisk3Fun, ↓reduceDIte, h]
  · set y := coneDisk3Fun φ x with hy_def
    have hy : y.1 ≠ 0 := mt (coneDisk3Fun_eq_zero_iff φ x).mp h
    have hnx_pos : 0 < ‖x.1‖ := norm_pos_iff.mpr h
    let u : unitSphere 3 := ⟨‖x.1‖⁻¹ • x.1, by
      rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hnx_pos, inv_mul_cancel₀ hnx_pos.ne']⟩
    have hfx : y.1 = ‖x.1‖ • (φ u).1 := by
      rw [hy_def]; simp only [coneDisk3Fun, h, ↓reduceDIte, u]
    have hnf : ‖y.1‖ = ‖x.1‖ := by rw [hy_def]; exact norm_coneDisk3Fun φ x
    have hsmul : ‖y.1‖⁻¹ • y.1 = (φ u).1 := by
      rw [hnf, hfx, smul_smul, inv_mul_cancel₀ hnx_pos.ne', one_smul]
    change (coneDisk3Fun φ.symm y).1 = x.1
    unfold coneDisk3Fun
    simp only [hy, ↓reduceDIte]
    have hsub : (⟨‖y.1‖⁻¹ • y.1, by
        rw [hsmul]; exact (φ u).2⟩ : unitSphere 3) = φ u := Subtype.ext hsmul
    rw [hsub, hnf, φ.symm_apply_apply]
    change ‖x.1‖ • (‖x.1‖⁻¹ • x.1) = x.1
    rw [smul_smul, mul_inv_cancel₀ hnx_pos.ne', one_smul]

lemma continuous_coneDisk3Fun (φ : unitSphere 3 ≃ₜ unitSphere 3) :
    Continuous (coneDisk3Fun φ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases h0 : x₀.1 = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun x hx => ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm] at hx ⊢
    have h0' : (coneDisk3Fun φ x₀).1 = 0 := (coneDisk3Fun_eq_zero_iff φ x₀).mpr h0
    rw [h0, sub_zero] at hx
    rw [h0', sub_zero, norm_coneDisk3Fun]
    exact hx
  · have hopen : IsOpen {x : unitDisk 3 | x.1 ≠ 0} := isOpen_ne.preimage continuous_subtype_val
    refine ContinuousOn.continuousAt (s := {x : unitDisk 3 | x.1 ≠ 0}) ?_ (hopen.mem_nhds h0)
    rw [continuousOn_iff_continuous_domRestrict]
    apply Continuous.subtype_mk
    let uMap : {x : unitDisk 3 // x.1 ≠ 0} → unitSphere 3 := fun x =>
      ⟨‖x.1.1‖⁻¹ • x.1.1, by
        rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (norm_pos_iff.mpr x.2), inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2)]⟩
    have huMap_cont : Continuous uMap := by
      apply Continuous.subtype_mk
      have hval : Continuous (fun x : {x : unitDisk 3 // x.1 ≠ 0} => x.1.1) :=
        continuous_subtype_val.comp continuous_subtype_val
      exact (hval.norm.inv₀ fun x => norm_ne_zero_iff.mpr x.2).smul hval
    have hCont : Continuous (fun x : {x : unitDisk 3 // x.1 ≠ 0} => ‖x.1.1‖ • (φ (uMap x)).1) :=
      (continuous_subtype_val.comp continuous_subtype_val).norm.smul
        (continuous_subtype_val.comp (φ.continuous.comp huMap_cont))
    exact hCont.congr fun x => by
      change ‖x.1.1‖ • (φ (uMap x)).1 = (coneDisk3Fun φ x.1).1
      simp only [coneDisk3Fun, x.2, ↓reduceDIte, uMap]

/-- Radial cone self-homeomorphism `coneDisk3 φ : unitDisk 3 ≃ₜ unitDisk 3` extending `φ` on `S²`. -/
def coneDisk3 (φ : unitSphere 3 ≃ₜ unitSphere 3) : unitDisk 3 ≃ₜ unitDisk 3 where
  toFun := coneDisk3Fun φ
  invFun := coneDisk3Fun φ.symm
  left_inv := coneDisk3Fun_left_inv φ
  right_inv := fun y => by simpa using coneDisk3Fun_left_inv φ.symm y
  continuous_toFun := continuous_coneDisk3Fun φ
  continuous_invFun := continuous_coneDisk3Fun φ.symm

/-- Model 3-handle reparametrization `reparamModelH3 hr₀ φ : ModelH3 ≃ₜ ModelH3` extending `φ` on `S²`. -/
def reparamModelH3 {r₀ : ℝ} (hr₀ : 0 < r₀) (φ : unitSphere 3 ≃ₜ unitSphere 3) : ModelH3 ≃ₜ ModelH3 :=
  ((modelH3ToDiskCap hr₀).trans ((coneDisk3 φ).prodCongr (Homeomorph.refl (unitDisk 2)))).trans
    (modelH3ToDiskCap hr₀).symm

lemma reparamModelH3_mem_ModelAttach3 {r₀ : ℝ} (hr₀ : 0 < r₀) (φ : unitSphere 3 ≃ₜ unitSphere 3) (q : ModelH3) :
    (reparamModelH3 hr₀ φ q).1 ∈ ModelAttach3 ↔ q.1 ∈ ModelAttach3 := by
  rw [← modelH3ToDiskCap_mem_ModelAttach3 hr₀, ← modelH3ToDiskCap_mem_ModelAttach3 hr₀]
  have hfst : (modelH3ToDiskCap hr₀ (reparamModelH3 hr₀ φ q)).1 =
      coneDisk3Fun φ (modelH3ToDiskCap hr₀ q).1 := by
    simp only [reparamModelH3, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]; rfl
  rw [hfst, unitSphere, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, norm_coneDisk3Fun]

lemma reparamModelH3_mem_ModelBelt3 {r₀ : ℝ} (hr₀ : 0 < r₀) (φ : unitSphere 3 ≃ₜ unitSphere 3) (q : ModelH3) :
    (reparamModelH3 hr₀ φ q).1 ∈ ModelBelt3 ↔ q.1 ∈ ModelBelt3 := by
  rw [← modelH3ToDiskCap_mem_ModelBelt3 hr₀, ← modelH3ToDiskCap_mem_ModelBelt3 hr₀]
  have hsnd : (modelH3ToDiskCap hr₀ (reparamModelH3 hr₀ φ q)).2 =
      (modelH3ToDiskCap hr₀ q).2 := by
    simp only [reparamModelH3, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]; rfl
  rw [hsnd]

/-- Restriction of `reparamModelH3 hr₀ φ` to `ModelAttach3`. -/
def reparamModelAttach3 {r₀ : ℝ} (hr₀ : 0 < r₀) (φ : unitSphere 3 ≃ₜ unitSphere 3) :
    ModelAttach3 ≃ₜ ModelAttach3 where
  toFun q := ⟨(reparamModelH3 hr₀ φ ⟨q.1, q.2.1⟩).1,
    (reparamModelH3_mem_ModelAttach3 hr₀ φ ⟨q.1, q.2.1⟩).mpr q.2⟩
  invFun q := ⟨((reparamModelH3 hr₀ φ).symm ⟨q.1, q.2.1⟩).1, by
    have h := (reparamModelH3_mem_ModelAttach3 hr₀ φ ((reparamModelH3 hr₀ φ).symm ⟨q.1, q.2.1⟩)).mp
      (by rw [(reparamModelH3 hr₀ φ).apply_symm_apply]; exact q.2)
    exact h⟩
  left_inv q := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val ((reparamModelH3 hr₀ φ).symm_apply_apply ⟨q.1, q.2.1⟩)
  right_inv q := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val ((reparamModelH3 hr₀ φ).apply_symm_apply ⟨q.1, q.2.1⟩)
  continuous_toFun :=
    (continuous_subtype_val.comp ((reparamModelH3 hr₀ φ).continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp ((reparamModelH3 hr₀ φ).symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _

/-- Restriction of `reparamModelH3 hr₀ φ` to `ModelBelt3`. -/
def reparamModelBelt3 {r₀ : ℝ} (hr₀ : 0 < r₀) (φ : unitSphere 3 ≃ₜ unitSphere 3) :
    ModelBelt3 ≃ₜ ModelBelt3 where
  toFun q := ⟨(reparamModelH3 hr₀ φ ⟨q.1, q.2.1⟩).1,
    (reparamModelH3_mem_ModelBelt3 hr₀ φ ⟨q.1, q.2.1⟩).mpr q.2⟩
  invFun q := ⟨((reparamModelH3 hr₀ φ).symm ⟨q.1, q.2.1⟩).1, by
    have h := (reparamModelH3_mem_ModelBelt3 hr₀ φ ((reparamModelH3 hr₀ φ).symm ⟨q.1, q.2.1⟩)).mp
      (by rw [(reparamModelH3 hr₀ φ).apply_symm_apply]; exact q.2)
    exact h⟩
  left_inv q := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val ((reparamModelH3 hr₀ φ).symm_apply_apply ⟨q.1, q.2.1⟩)
  right_inv q := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val ((reparamModelH3 hr₀ φ).apply_symm_apply ⟨q.1, q.2.1⟩)
  continuous_toFun :=
    (continuous_subtype_val.comp ((reparamModelH3 hr₀ φ).continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp ((reparamModelH3 hr₀ φ).symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _

lemma reparamModelAttach3_apply_val {r₀ : ℝ} (hr₀ : 0 < r₀) (φ : unitSphere 3 ≃ₜ unitSphere 3) (q : ModelAttach3) :
    (reparamModelAttach3 hr₀ φ q).1 = (reparamModelH3 hr₀ φ ⟨q.1, q.2.1⟩).1 := rfl

lemma reparamModelBelt3_apply_val {r₀ : ℝ} (hr₀ : 0 < r₀) (φ : unitSphere 3 ≃ₜ unitSphere 3) (q : ModelBelt3) :
    (reparamModelBelt3 hr₀ φ q).1 = (reparamModelH3 hr₀ φ ⟨q.1, q.2.1⟩).1 := rfl

set_option maxHeartbeats 800000 in
/-- **Simultaneous Upper 3-Handle Sphere Reparametrization (`reparamUpper3Handles_5d`)**:
Precomposes EVERY 3-handle `j : κ`'s attaching tube `hiTube j (θ, w)` by `φ j θ` simultaneously
(covering orientation flips `reflectX0SphereS2` AND polar `SO(3)`/Möbius alignments!) while keeping
`C`, `U_bot`, `lo`, `hi.collarHi`, `hi.H3`, `hi.C`, `hi.botEmb`, and `hiFlow` **100% IDENTICAL**! -/
def reparamUpper3Handles_5d
    {W M₀ M_mid M₁ ι κ : Type*}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (φ : κ → (unitSphere 3 ≃ₜ unitSphere 3)) :
    Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ :=
  let eH3 : ∀ j : κ, ModelH3 ≃ₜ ModelH3 := fun j => reparamModelH3 (R.hi_r₀_pos j) (φ j)
  let eAtt3 : ∀ j : κ, ModelAttach3 ≃ₜ ModelAttach3 := fun j => reparamModelAttach3 (R.hi_r₀_pos j) (φ j)
  let eBelt3 : ∀ j : κ, ModelBelt3 ≃ₜ ModelBelt3 := fun j => reparamModelBelt3 (R.hi_r₀_pos j) (φ j)
  let hi' : Upper3HandleCobordism5D R.C.upper M_mid M₁ κ :=
    { collarHi := R.hi.collarHi
      isClosed_collarHi := R.hi.isClosed_collarHi
      collarHiHomeo := R.hi.collarHiHomeo
      H3 := R.hi.H3
      isClosed_H3 := R.hi.isClosed_H3
      disjoint_H3 := R.hi.disjoint_H3
      locallyFinite_H3 := R.hi.locallyFinite_H3
      h3Chart := fun j => (R.hi.h3Chart j).trans (eH3 j).symm
      cover_hi := R.hi.cover_hi
      C := R.hi.C
      isClosed_C := R.hi.isClosed_C
      disjoint_C := R.hi.disjoint_C
      locallyFinite_C := R.hi.locallyFinite_C
      attach3 := fun j => (eAtt3 j).trans (R.hi.attach3 j)
      botEmb := R.hi.botEmb
      continuous_botEmb := R.hi.continuous_botEmb
      botEmb_attach3 := fun j q => by
        change R.hi.botEmb (R.hi.attach3 j (eAtt3 j q)).1 = ((R.hi.h3Chart j).symm (eH3 j ⟨q.1, q.2.1⟩)).1
        exact R.hi.botEmb_attach3 j (eAtt3 j q) }
  let hiBelt3' : κ → ModelBelt3 → M₁ := fun j q => R.hiBelt3 j (eBelt3 j q)
  have hDomA_eq :
      ((⋃ j, (fun q : ModelAttach3 => (hi'.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) =
      ((⋃ j, (fun q : ModelAttach3 => (R.hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) := by
    ext m
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨j, q, hnot, hEq⟩
      exact ⟨j, eAtt3 j q, fun hB => hnot ((reparamModelH3_mem_ModelBelt3 (R.hi_r₀_pos j) (φ j) ⟨q.1, q.2.1⟩).mp hB), hEq⟩
    · rintro ⟨j, q, hnot, hEq⟩
      refine ⟨j, (eAtt3 j).symm q, fun hB => hnot ?_, ?_⟩
      · have h1 := (reparamModelH3_mem_ModelBelt3 (R.hi_r₀_pos j) (φ j) ⟨((eAtt3 j).symm q).1, ((eAtt3 j).symm q).2.1⟩).mpr hB
        have h2 : (reparamModelH3 (R.hi_r₀_pos j) (φ j) ⟨((eAtt3 j).symm q).1, ((eAtt3 j).symm q).2.1⟩).1 = q.1 := by
          rw [← reparamModelAttach3_apply_val (R.hi_r₀_pos j) (φ j) ((eAtt3 j).symm q)]
          exact congrArg Subtype.val ((eAtt3 j).apply_symm_apply q)
        rwa [h2] at h1
      · change (R.hi.attach3 j (eAtt3 j ((eAtt3 j).symm q))).1 = m
        rw [(eAtt3 j).apply_symm_apply]; exact hEq
  have hDomB_eq :
      ((⋃ j, hiBelt3' j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M₁) =
      ((⋃ j, R.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M₁) := by
    ext m
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨j, q, hnot, hEq⟩
      exact ⟨j, eBelt3 j q, fun hA => hnot ((reparamModelH3_mem_ModelAttach3 (R.hi_r₀_pos j) (φ j) ⟨q.1, q.2.1⟩).mp hA), hEq⟩
    · rintro ⟨j, q, hnot, hEq⟩
      refine ⟨j, (eBelt3 j).symm q, fun hA => hnot ?_, ?_⟩
      · have h1 := (reparamModelH3_mem_ModelAttach3 (R.hi_r₀_pos j) (φ j) ⟨((eBelt3 j).symm q).1, ((eBelt3 j).symm q).2.1⟩).mpr hA
        have h2 : (reparamModelH3 (R.hi_r₀_pos j) (φ j) ⟨((eBelt3 j).symm q).1, ((eBelt3 j).symm q).2.1⟩).1 = q.1 := by
          rw [← reparamModelBelt3_apply_val (R.hi_r₀_pos j) (φ j) ((eBelt3 j).symm q)]
          exact congrArg Subtype.val ((eBelt3 j).apply_symm_apply q)
        rwa [h2] at h1
      · change R.hiBelt3 j (eBelt3 j ((eBelt3 j).symm q)) = m
        rw [(eBelt3 j).apply_symm_apply]; exact hEq
  let eDomA := Homeomorph.setCongr hDomA_eq
  let eDomB := Homeomorph.setCongr hDomB_eq.symm
  { C := R.C
    U_bot := R.U_bot
    lo := R.lo
    hi := hi'
    lo_top_eq := R.lo_top_eq
    hi_bot_eq := R.hi_bot_eq
    loFlow := R.loFlow
    loFlow_collar := R.loFlow_collar
    loFlow_corner := R.loFlow_corner
    lo_inter_collar_H2 := R.lo_inter_collar_H2
    lo_inter_top_collar := R.lo_inter_top_collar
    lo_inter_top_H2 := R.lo_inter_top_H2
    hiBelt3 := hiBelt3'
    continuous_hiBelt3 := fun j => (R.continuous_hiBelt3 j).comp (eBelt3 j).continuous
    injective_hiBelt3 := fun j => (R.injective_hiBelt3 j).comp (eBelt3 j).injective
    disjoint_hiBelt3 := fun j₁ j₂ hne =>
      (R.disjoint_hiBelt3 hne).mono
        (by rintro _ ⟨q, rfl⟩; exact ⟨eBelt3 j₁ q, rfl⟩)
        (by rintro _ ⟨q, rfl⟩; exact ⟨eBelt3 j₂ q, rfl⟩)
    locallyFinite_hiBelt3 := R.locallyFinite_hiBelt3.subset fun j => by
      rintro _ ⟨q, rfl⟩; exact ⟨eBelt3 j q, rfl⟩
    hiBelt3_collar := fun j q => by
      change (R.hi.collarHiHomeo.symm (R.hiBelt3 j (eBelt3 j q), 0)).1 =
        ((R.hi.h3Chart j).symm (eH3 j ⟨q.1, q.2.1⟩)).1
      exact R.hiBelt3_collar j (eBelt3 j q)
    hiFlow := (eDomA.trans R.hiFlow).trans eDomB
    hiFlow_collar := fun m => R.hiFlow_collar (eDomA m)
    hiFlow_corner := fun j q hB hm => by
      have hB' : (eAtt3 j q).1 ∈ ModelBelt3 := by
        rw [reparamModelAttach3_apply_val]
        exact (reparamModelH3_mem_ModelBelt3 (R.hi_r₀_pos j) (φ j) ⟨q.1, q.2.1⟩).mpr hB
      have hm' : (R.hi.attach3 j (eAtt3 j q)).1 ∈ _ := hDomA_eq ▸ hm
      exact R.hiFlow_corner j (eAtt3 j q) hB' hm'
    hi_inter_collar_H3 := fun j m₁ s q hEq => by
      change (R.hi.collarHiHomeo.symm (m₁, s)).1 = ((R.hi.h3Chart j).symm (eH3 j q)).1 at hEq
      obtain ⟨hB, hs, hm₁⟩ := R.hi_inter_collar_H3 j m₁ s (eH3 j q) hEq
      have hB' : q.1 ∈ ModelBelt3 := (reparamModelH3_mem_ModelBelt3 (R.hi_r₀_pos j) (φ j) q).mp hB
      have heqB : (⟨(eH3 j q).1, hB⟩ : ModelBelt3) = eBelt3 j ⟨q.1, hB'⟩ :=
        Subtype.ext (reparamModelBelt3_apply_val (R.hi_r₀_pos j) (φ j) ⟨q.1, hB'⟩).symm
      exact ⟨hB', hs, by rw [hm₁, heqB]⟩
    hi_inter_bot_collar := fun m m₁ s hEq => by
      obtain ⟨hs, hm, hm₁⟩ := R.hi_inter_bot_collar m m₁ s hEq
      exact ⟨hs, hDomA_eq.symm ▸ hm, hm₁⟩
    hi_inter_bot_H3 := fun j m q hEq => by
      change R.hi.botEmb m = ((R.hi.h3Chart j).symm (eH3 j q)).1 at hEq
      obtain ⟨hA, hm⟩ := R.hi_inter_bot_H3 j m (eH3 j q) hEq
      have hA' : q.1 ∈ ModelAttach3 := (reparamModelH3_mem_ModelAttach3 (R.hi_r₀_pos j) (φ j) q).mp hA
      have heqA : (⟨(eH3 j q).1, hA⟩ : ModelAttach3) = eAtt3 j ⟨q.1, hA'⟩ :=
        Subtype.ext (reparamModelAttach3_apply_val (R.hi_r₀_pos j) (φ j) ⟨q.1, hA'⟩).symm
      exact ⟨hA', by rw [hm, heqA]; rfl⟩
    loTube := R.loTube
    continuous_loTube := R.continuous_loTube
    injective_loTube := R.injective_loTube
    disjoint_loTube := R.disjoint_loTube
    locallyFinite_loTube := R.locallyFinite_loTube
    lo_r₀ := R.lo_r₀
    lo_r₀_pos := R.lo_r₀_pos
    loBelt_eq_loTube := R.loBelt_eq_loTube
    hiTube := fun j p => R.hiTube j (φ j p.1, p.2)
    continuous_hiTube := fun j =>
      (R.continuous_hiTube j).comp (((φ j).continuous.comp continuous_fst).prodMk continuous_snd)
    injective_hiTube := fun j p₁ p₂ hEq => by
      have h : (φ j p₁.1, p₁.2) = (φ j p₂.1, p₂.2) := R.injective_hiTube j hEq
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext ((φ j).injective h1) h2
    disjoint_hiTube := fun j₁ j₂ hne =>
      (R.disjoint_hiTube hne).mono
        (by rintro _ ⟨⟨θ, w⟩, rfl⟩; exact ⟨(φ j₁ θ, w), rfl⟩)
        (by rintro _ ⟨⟨θ, w⟩, rfl⟩; exact ⟨(φ j₂ θ, w), rfl⟩)
    locallyFinite_hiTube := R.locallyFinite_hiTube.subset fun j => by
      rintro _ ⟨⟨θ, w⟩, rfl⟩; exact ⟨(φ j θ, w), rfl⟩
    hi_r₀ := R.hi_r₀
    hi_r₀_pos := R.hi_r₀_pos
    hiAtt_eq_hiTube := fun j q => by
      change (R.hi.attach3 j (eAtt3 j q)).1 = _
      rw [R.hiAtt_eq_hiTube j (eAtt3 j q)]
      congr 1
      have hd : modelH3ToDiskCap (R.hi_r₀_pos j) ⟨(eAtt3 j q).1, (eAtt3 j q).2.1⟩ =
          (coneDisk3 (φ j) (modelH3ToDiskCap (R.hi_r₀_pos j) ⟨q.1, q.2.1⟩).1,
            (modelH3ToDiskCap (R.hi_r₀_pos j) ⟨q.1, q.2.1⟩).2) := by
        change modelH3ToDiskCap (R.hi_r₀_pos j) (reparamModelH3 (R.hi_r₀_pos j) (φ j) ⟨q.1, q.2.1⟩) = _
        simp only [reparamModelH3, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]; rfl
      apply Prod.ext
      · apply Subtype.ext
        change (modelH3ToDiskCap (R.hi_r₀_pos j) ⟨(eAtt3 j q).1, (eAtt3 j q).2.1⟩).1.1 =
          (φ j ⟨(modelH3ToDiskCap (R.hi_r₀_pos j) ⟨q.1, q.2.1⟩).1.1, _⟩).1
        rw [hd]
        exact coneDisk3Fun_on_sphere (φ j) ⟨(modelH3ToDiskCap (R.hi_r₀_pos j) ⟨q.1, q.2.1⟩).1.1,
          (modelH3ToDiskCap_mem_ModelAttach3 (R.hi_r₀_pos j) ⟨q.1, q.2.1⟩).mpr q.2⟩
      · apply Subtype.ext
        change (modelH3ToDiskCap (R.hi_r₀_pos j) ⟨(eAtt3 j q).1, (eAtt3 j q).2.1⟩).2.1 =
          (modelH3ToDiskCap (R.hi_r₀_pos j) ⟨q.1, q.2.1⟩).2.1
        rw [hd] }

/-- Model 2-handle reparametrization `reparamModelH2 hr₀ φ : ModelH2 ≃ₜ ModelH2` extending `φ` on `S²`. -/
def reparamModelH2 {r₀ : ℝ} (hr₀ : 0 < r₀) (φ : unitSphere 3 ≃ₜ unitSphere 3) : ModelH2 ≃ₜ ModelH2 :=
  ((modelH2ToDiskCap hr₀).trans ((Homeomorph.refl (unitDisk 2)).prodCongr (coneDisk3 φ))).trans
    (modelH2ToDiskCap hr₀).symm

lemma reparamModelH2_mem_ModelA2 {r₀ : ℝ} (hr₀ : 0 < r₀) (φ : unitSphere 3 ≃ₜ unitSphere 3) (q : ModelH2) :
    (reparamModelH2 hr₀ φ q).1 ∈ ModelA2 ↔ q.1 ∈ ModelA2 := by
  rw [← modelH2ToDiskCap_mem_ModelA2 hr₀, ← modelH2ToDiskCap_mem_ModelA2 hr₀]
  have hfst : (modelH2ToDiskCap hr₀ (reparamModelH2 hr₀ φ q)).1 =
      (modelH2ToDiskCap hr₀ q).1 := by
    simp only [reparamModelH2, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]; rfl
  rw [hfst]

lemma reparamModelH2_mem_ModelBelt2 {r₀ : ℝ} (hr₀ : 0 < r₀) (φ : unitSphere 3 ≃ₜ unitSphere 3) (q : ModelH2) :
    (reparamModelH2 hr₀ φ q).1 ∈ ModelBelt2 ↔ q.1 ∈ ModelBelt2 := by
  rw [← modelH2ToDiskCap_mem_ModelBelt2 hr₀, ← modelH2ToDiskCap_mem_ModelBelt2 hr₀]
  have hsnd : (modelH2ToDiskCap hr₀ (reparamModelH2 hr₀ φ q)).2 =
      coneDisk3Fun φ (modelH2ToDiskCap hr₀ q).2 := by
    simp only [reparamModelH2, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]; rfl
  rw [hsnd, unitSphere, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, norm_coneDisk3Fun]

/-- Restriction of `reparamModelH2 hr₀ φ` to `ModelA2`. -/
def reparamModelA2 {r₀ : ℝ} (hr₀ : 0 < r₀) (φ : unitSphere 3 ≃ₜ unitSphere 3) :
    ModelA2 ≃ₜ ModelA2 where
  toFun q := ⟨(reparamModelH2 hr₀ φ ⟨q.1, q.2.1⟩).1,
    (reparamModelH2_mem_ModelA2 hr₀ φ ⟨q.1, q.2.1⟩).mpr q.2⟩
  invFun q := ⟨((reparamModelH2 hr₀ φ).symm ⟨q.1, q.2.1⟩).1, by
    exact (reparamModelH2_mem_ModelA2 hr₀ φ ((reparamModelH2 hr₀ φ).symm ⟨q.1, q.2.1⟩)).mp
      (by rw [(reparamModelH2 hr₀ φ).apply_symm_apply]; exact q.2)⟩
  left_inv q := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val ((reparamModelH2 hr₀ φ).symm_apply_apply ⟨q.1, q.2.1⟩)
  right_inv q := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val ((reparamModelH2 hr₀ φ).apply_symm_apply ⟨q.1, q.2.1⟩)
  continuous_toFun :=
    (continuous_subtype_val.comp ((reparamModelH2 hr₀ φ).continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp ((reparamModelH2 hr₀ φ).symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _

/-- Restriction of `reparamModelH2 hr₀ φ` to `ModelBelt2`. -/
def reparamModelBelt2 {r₀ : ℝ} (hr₀ : 0 < r₀) (φ : unitSphere 3 ≃ₜ unitSphere 3) :
    ModelBelt2 ≃ₜ ModelBelt2 where
  toFun q := ⟨(reparamModelH2 hr₀ φ ⟨q.1, q.2.1⟩).1,
    (reparamModelH2_mem_ModelBelt2 hr₀ φ ⟨q.1, q.2.1⟩).mpr q.2⟩
  invFun q := ⟨((reparamModelH2 hr₀ φ).symm ⟨q.1, q.2.1⟩).1, by
    exact (reparamModelH2_mem_ModelBelt2 hr₀ φ ((reparamModelH2 hr₀ φ).symm ⟨q.1, q.2.1⟩)).mp
      (by rw [(reparamModelH2 hr₀ φ).apply_symm_apply]; exact q.2)⟩
  left_inv q := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val ((reparamModelH2 hr₀ φ).symm_apply_apply ⟨q.1, q.2.1⟩)
  right_inv q := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val ((reparamModelH2 hr₀ φ).apply_symm_apply ⟨q.1, q.2.1⟩)
  continuous_toFun :=
    (continuous_subtype_val.comp ((reparamModelH2 hr₀ φ).continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp ((reparamModelH2 hr₀ φ).symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _

lemma reparamModelA2_apply_val {r₀ : ℝ} (hr₀ : 0 < r₀) (φ : unitSphere 3 ≃ₜ unitSphere 3) (q : ModelA2) :
    (reparamModelA2 hr₀ φ q).1 = (reparamModelH2 hr₀ φ ⟨q.1, q.2.1⟩).1 := rfl

lemma reparamModelBelt2_apply_val {r₀ : ℝ} (hr₀ : 0 < r₀) (φ : unitSphere 3 ≃ₜ unitSphere 3) (q : ModelBelt2) :
    (reparamModelBelt2 hr₀ φ q).1 = (reparamModelH2 hr₀ φ ⟨q.1, q.2.1⟩).1 := rfl

/-- **Simultaneous Lower 2-Handle Belt-Sphere Reparametrization (`reparamLower2Handles_5d`)**:
Precomposes EVERY 2-handle `i : ι`'s belt tube `loTube i (u, θ)` by `φ i θ` simultaneously
while keeping `C`, `U_bot`, `hi`, `lo.collarLo`, `lo.H2`, `lo.A`, `lo.topEmb`, and `loFlow` **100% IDENTICAL**! -/
def reparamLower2Handles_5d
    {W M₀ M_mid M₁ ι κ : Type*}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (φ : ι → (unitSphere 3 ≃ₜ unitSphere 3)) :
    Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ :=
  let eH2 : ∀ i : ι, ModelH2 ≃ₜ ModelH2 := fun i => reparamModelH2 (R.lo_r₀_pos i) (φ i)
  let eA2 : ∀ i : ι, ModelA2 ≃ₜ ModelA2 := fun i => reparamModelA2 (R.lo_r₀_pos i) (φ i)
  let eBelt2 : ∀ i : ι, ModelBelt2 ≃ₜ ModelBelt2 := fun i => reparamModelBelt2 (R.lo_r₀_pos i) (φ i)
  let lo' : Lower2HandleCobordism5D R.C.lower M₀ M_mid ι :=
    { collarLo := R.lo.collarLo
      isClosed_collarLo := R.lo.isClosed_collarLo
      collarLoHomeo := R.lo.collarLoHomeo
      H2 := R.lo.H2
      isClosed_H2 := R.lo.isClosed_H2
      disjoint_H2 := R.lo.disjoint_H2
      locallyFinite_H2 := R.lo.locallyFinite_H2
      h2Chart := fun i => (R.lo.h2Chart i).trans (eH2 i).symm
      cover_lo := R.lo.cover_lo
      A := R.lo.A
      isClosed_A := R.lo.isClosed_A
      disjoint_A := R.lo.disjoint_A
      locallyFinite_A := R.lo.locallyFinite_A
      attach2 := fun i => (eA2 i).trans (R.lo.attach2 i)
      h2_attach_eq := fun i q => by
        change ((R.lo.h2Chart i).symm (eH2 i ⟨q.1, q.2.1⟩)).1 =
          (R.lo.collarLoHomeo.symm ((R.lo.attach2 i (eA2 i q)).1, ⟨1 / 3, by norm_num, le_rfl⟩)).1
        exact R.lo.h2_attach_eq i (eA2 i q)
      topEmb := R.lo.topEmb
      continuous_topEmb := R.lo.continuous_topEmb
      belt2 := fun i q => R.lo.belt2 i (eBelt2 i q)
      continuous_belt2 := fun i => (R.lo.continuous_belt2 i).comp (eBelt2 i).continuous
      topEmb_belt2 := fun i q => by
        change R.lo.topEmb (R.lo.belt2 i (eBelt2 i q)) = ((R.lo.h2Chart i).symm (eH2 i ⟨q.1, q.2.1⟩)).1
        exact R.lo.topEmb_belt2 i (eBelt2 i q) }
  have hDomA_eq :
      ((⋃ i, (fun q : ModelA2 => (lo'.attach2 i q).1) '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set M₀) =
      ((⋃ i, (fun q : ModelA2 => (R.lo.attach2 i q).1) '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set M₀) := by
    ext m
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨i, q, hnot, hEq⟩
      exact ⟨i, eA2 i q, fun hB => hnot ((reparamModelH2_mem_ModelBelt2 (R.lo_r₀_pos i) (φ i) ⟨q.1, q.2.1⟩).mp hB), hEq⟩
    · rintro ⟨i, q, hnot, hEq⟩
      refine ⟨i, (eA2 i).symm q, fun hB => hnot ?_, ?_⟩
      · have h1 := (reparamModelH2_mem_ModelBelt2 (R.lo_r₀_pos i) (φ i) ⟨((eA2 i).symm q).1, ((eA2 i).symm q).2.1⟩).mpr hB
        have h2 : (reparamModelH2 (R.lo_r₀_pos i) (φ i) ⟨((eA2 i).symm q).1, ((eA2 i).symm q).2.1⟩).1 = q.1 := by
          rw [← reparamModelA2_apply_val (R.lo_r₀_pos i) (φ i) ((eA2 i).symm q)]
          exact congrArg Subtype.val ((eA2 i).apply_symm_apply q)
        rwa [h2] at h1
      · change (R.lo.attach2 i (eA2 i ((eA2 i).symm q))).1 = m
        rw [(eA2 i).apply_symm_apply]; exact hEq
  have hDomB_eq :
      ((⋃ i, lo'.belt2 i '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ : Set M_mid) =
      ((⋃ i, R.lo.belt2 i '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ : Set M_mid) := by
    ext m
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨i, q, hnot, hEq⟩
      exact ⟨i, eBelt2 i q, fun hA => hnot ((reparamModelH2_mem_ModelA2 (R.lo_r₀_pos i) (φ i) ⟨q.1, q.2.1⟩).mp hA), hEq⟩
    · rintro ⟨i, q, hnot, hEq⟩
      refine ⟨i, (eBelt2 i).symm q, fun hA => hnot ?_, ?_⟩
      · have h1 := (reparamModelH2_mem_ModelA2 (R.lo_r₀_pos i) (φ i) ⟨((eBelt2 i).symm q).1, ((eBelt2 i).symm q).2.1⟩).mpr hA
        have h2 : (reparamModelH2 (R.lo_r₀_pos i) (φ i) ⟨((eBelt2 i).symm q).1, ((eBelt2 i).symm q).2.1⟩).1 = q.1 := by
          rw [← reparamModelBelt2_apply_val (R.lo_r₀_pos i) (φ i) ((eBelt2 i).symm q)]
          exact congrArg Subtype.val ((eBelt2 i).apply_symm_apply q)
        rwa [h2] at h1
      · change R.lo.belt2 i (eBelt2 i ((eBelt2 i).symm q)) = m
        rw [(eBelt2 i).apply_symm_apply]; exact hEq
  let eDomA := Homeomorph.setCongr hDomA_eq
  let eDomB := Homeomorph.setCongr hDomB_eq.symm
  { C := R.C
    U_bot := R.U_bot
    lo := lo'
    hi := R.hi
    lo_top_eq := R.lo_top_eq
    hi_bot_eq := R.hi_bot_eq
    loFlow := (eDomA.trans R.loFlow).trans eDomB
    loFlow_collar := fun m => R.loFlow_collar (eDomA m)
    loFlow_corner := fun i q hB hm => by
      have hB' : (eA2 i q).1 ∈ ModelBelt2 :=
        (reparamModelH2_mem_ModelBelt2 (R.lo_r₀_pos i) (φ i) ⟨q.1, q.2.1⟩).mpr hB
      have hm' : (R.lo.attach2 i (eA2 i q)).1 ∈ _ := hDomA_eq ▸ hm
      exact R.loFlow_corner i (eA2 i q) hB' hm'
    lo_inter_collar_H2 := fun i m t q hEq => by
      obtain ⟨hA, ht, hm⟩ := R.lo_inter_collar_H2 i m t (eH2 i q) hEq
      have hA' : q.1 ∈ ModelA2 := (reparamModelH2_mem_ModelA2 (R.lo_r₀_pos i) (φ i) q).mp hA
      exact ⟨hA', ht, hm⟩
    lo_inter_top_collar := fun m₀ t m hEq => by
      obtain ⟨ht, hm₀, hm⟩ := R.lo_inter_top_collar m₀ t m hEq
      exact ⟨ht, hDomA_eq.symm ▸ hm₀, hm⟩
    lo_inter_top_H2 := fun i m q hEq => by
      obtain ⟨hB, hm⟩ := R.lo_inter_top_H2 i m (eH2 i q) hEq
      have hB' : q.1 ∈ ModelBelt2 := (reparamModelH2_mem_ModelBelt2 (R.lo_r₀_pos i) (φ i) q).mp hB
      exact ⟨hB', hm⟩
    hiBelt3 := R.hiBelt3
    continuous_hiBelt3 := R.continuous_hiBelt3
    injective_hiBelt3 := R.injective_hiBelt3
    disjoint_hiBelt3 := R.disjoint_hiBelt3
    locallyFinite_hiBelt3 := R.locallyFinite_hiBelt3
    hiBelt3_collar := R.hiBelt3_collar
    hiFlow := R.hiFlow
    hiFlow_collar := R.hiFlow_collar
    hiFlow_corner := R.hiFlow_corner
    hi_inter_collar_H3 := R.hi_inter_collar_H3
    hi_inter_bot_collar := R.hi_inter_bot_collar
    hi_inter_bot_H3 := R.hi_inter_bot_H3
    loTube := fun i p => R.loTube i (p.1, φ i p.2)
    continuous_loTube := fun i =>
      (R.continuous_loTube i).comp (continuous_fst.prodMk ((φ i).continuous.comp continuous_snd))
    injective_loTube := fun i p₁ p₂ hEq => by
      have h : (p₁.1, φ i p₁.2) = (p₂.1, φ i p₂.2) := R.injective_loTube i hEq
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext h1 ((φ i).injective h2)
    disjoint_loTube := fun i₁ i₂ hne =>
      (R.disjoint_loTube hne).mono
        (by rintro _ ⟨⟨u, θ⟩, rfl⟩; exact ⟨(u, φ i₁ θ), rfl⟩)
        (by rintro _ ⟨⟨u, θ⟩, rfl⟩; exact ⟨(u, φ i₂ θ), rfl⟩)
    locallyFinite_loTube := R.locallyFinite_loTube.subset fun i => by
      rintro _ ⟨⟨u, θ⟩, rfl⟩; exact ⟨(u, φ i θ), rfl⟩
    lo_r₀ := R.lo_r₀
    lo_r₀_pos := R.lo_r₀_pos
    loBelt_eq_loTube := fun i q => by
      change R.lo.belt2 i (eBelt2 i q) = _
      rw [R.loBelt_eq_loTube i (eBelt2 i q)]
      congr 1
      have hd : modelH2ToDiskCap (R.lo_r₀_pos i) ⟨(eBelt2 i q).1, (eBelt2 i q).2.1⟩ =
          ((modelH2ToDiskCap (R.lo_r₀_pos i) ⟨q.1, q.2.1⟩).1,
            coneDisk3 (φ i) (modelH2ToDiskCap (R.lo_r₀_pos i) ⟨q.1, q.2.1⟩).2) := by
        change modelH2ToDiskCap (R.lo_r₀_pos i) (reparamModelH2 (R.lo_r₀_pos i) (φ i) ⟨q.1, q.2.1⟩) = _
        simp only [reparamModelH2, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]; rfl
      apply Prod.ext
      · apply Subtype.ext
        change (modelH2ToDiskCap (R.lo_r₀_pos i) ⟨(eBelt2 i q).1, (eBelt2 i q).2.1⟩).1.1 =
          (modelH2ToDiskCap (R.lo_r₀_pos i) ⟨q.1, q.2.1⟩).1.1
        rw [hd]
      · apply Subtype.ext
        change (modelH2ToDiskCap (R.lo_r₀_pos i) ⟨(eBelt2 i q).1, (eBelt2 i q).2.1⟩).2.1 =
          (φ i ⟨(modelH2ToDiskCap (R.lo_r₀_pos i) ⟨q.1, q.2.1⟩).2.1, _⟩).1
        rw [hd]
        exact coneDisk3Fun_on_sphere (φ i) ⟨(modelH2ToDiskCap (R.lo_r₀_pos i) ⟨q.1, q.2.1⟩).2.1,
          (modelH2ToDiskCap_mem_ModelBelt2 (R.lo_r₀_pos i) ⟨q.1, q.2.1⟩).mpr q.2⟩
    hiTube := R.hiTube
    continuous_hiTube := R.continuous_hiTube
    injective_hiTube := R.injective_hiTube
    disjoint_hiTube := R.disjoint_hiTube
    locallyFinite_hiTube := R.locallyFinite_hiTube
    hi_r₀ := R.hi_r₀
    hi_r₀_pos := R.hi_r₀_pos
    hiAtt_eq_hiTube := R.hiAtt_eq_hiTube }

end Part1ConeAndReparam

/-! ## Part 2 — The Compact 5D L-Shape Handle Model `L5`, Collar Peeling, and Tube Shrinking -/

section Part2L5Model

/-- The compact 5D L-shape model `L5 ⊆ Euc 3 × Euc 2` union of:
- `L5H3 := {‖x‖ ≤ 1, ‖y‖ ≤ 1}` (`≃ₜ D³ × D²`),
- `L5Belt := {‖x‖ ≤ 1, 1 ≤ ‖y‖ ≤ 2}` (`≃ₜ D³ × S¹ × [0, 1]`),
- `L5Out := {1 ≤ ‖x‖ ≤ 2, 1 ≤ ‖y‖ ≤ 2}` (`≃ₜ S² × [1, 2] × S¹ × [0, 1]`). -/
def L5 : Set (Euc 3 × Euc 2) :=
  {p | ‖p.1‖ ≤ 2 ∧ ‖p.2‖ ≤ 2 ∧ (‖p.1‖ ≤ 1 ∨ 1 ≤ ‖p.2‖)}

/-- Bottom face of `L5` corresponding to the radius-2 attaching tube `S² × closedBall 0 2`. -/
def L5Bot : Set (Euc 3 × Euc 2) :=
  {p | p ∈ L5 ∧ ((‖p.1‖ = 1 ∧ ‖p.2‖ ≤ 1) ∨ (1 ≤ ‖p.1‖ ∧ ‖p.2‖ = 1))}

/-- Peeled bottom collar strip of thickness `1/4` hugging `L5Bot` inside `L5`. -/
def L5Collar : Set (Euc 3 × Euc 2) :=
  {p | p ∈ L5 ∧ 3 / 4 ≤ ‖p.1‖ ∧ ‖p.2‖ ≤ 5 / 4}

/-- Inner copy of `L5` remaining after peeling off `L5Collar`. -/
def L5Inner : Set (Euc 3 × Euc 2) :=
  {p | p ∈ L5 ∧ (‖p.1‖ ≤ 3 / 4 ∨ 5 / 4 ≤ ‖p.2‖)}

lemma isCompact_L5 : IsCompact L5 := by
  have hcl : IsClosed L5 := by
    have h1 : IsClosed {p : Euc 3 × Euc 2 | ‖p.1‖ ≤ 2} := isClosed_le continuous_fst.norm continuous_const
    have h2 : IsClosed {p : Euc 3 × Euc 2 | ‖p.2‖ ≤ 2} := isClosed_le continuous_snd.norm continuous_const
    have h3 : IsClosed {p : Euc 3 × Euc 2 | ‖p.1‖ ≤ 1} := isClosed_le continuous_fst.norm continuous_const
    have h4 : IsClosed {p : Euc 3 × Euc 2 | 1 ≤ ‖p.2‖} := isClosed_le continuous_const continuous_snd.norm
    have heq : L5 = ({p : Euc 3 × Euc 2 | ‖p.1‖ ≤ 2} ∩ {p | ‖p.2‖ ≤ 2}) ∩
        ({p | ‖p.1‖ ≤ 1} ∪ {p | 1 ≤ ‖p.2‖}) := by
      ext p; simp [L5, and_assoc]
    rw [heq]; exact (h1.inter h2).inter (h3.union h4)
  exact ((isCompact_closedBall (0 : Euc 3) 2).prod (isCompact_closedBall (0 : Euc 2) 2)).of_isClosed_subset hcl
    fun p hp => ⟨mem_closedBall_zero_iff.mpr hp.1, mem_closedBall_zero_iff.mpr hp.2.1⟩

lemma isCompact_L5Bot : IsCompact L5Bot := by
  have hcl : IsClosed L5Bot :=
    isCompact_L5.isClosed.inter
      (((isClosed_eq continuous_fst.norm continuous_const).inter
          (isClosed_le continuous_snd.norm continuous_const)).union
        ((isClosed_le continuous_const continuous_fst.norm).inter
          (isClosed_eq continuous_snd.norm continuous_const)))
  exact isCompact_L5.of_isClosed_subset hcl fun _ hp => hp.1

lemma isCompact_L5Collar : IsCompact L5Collar := by
  have hcl : IsClosed L5Collar :=
    isCompact_L5.isClosed.inter
      ((isClosed_le continuous_const continuous_fst.norm).inter
        (isClosed_le continuous_snd.norm continuous_const))
  exact isCompact_L5.of_isClosed_subset hcl fun _ hp => hp.1

lemma isCompact_L5Inner : IsCompact L5Inner := by
  have hcl : IsClosed L5Inner :=
    isCompact_L5.isClosed.inter
      ((isClosed_le continuous_fst.norm continuous_const).union
        (isClosed_le continuous_const continuous_snd.norm))
  exact isCompact_L5.of_isClosed_subset hcl fun _ hp => hp.1

/-- Canonical homeomorphism `tubeToL5Bot : unitSphere 3 × closedBall (0 : Euc 2) 2 ≃ₜ L5Bot`. -/
def tubeToL5BotFun (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) : Euc 3 × Euc 2 :=
  if ‖q.2.1‖ ≤ 1 then (q.1.1, q.2.1) else (‖q.2.1‖ • q.1.1, ‖q.2.1‖⁻¹ • q.2.1)

lemma tubeToL5BotFun_mem (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) :
    tubeToL5BotFun q ∈ L5Bot := by
  have hθ : ‖q.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.1.2
  have hw2 : ‖q.2.1‖ ≤ 2 := mem_closedBall_zero_iff.mp q.2.2
  unfold tubeToL5BotFun
  split_ifs with h1
  · refine ⟨⟨by rw [hθ]; norm_num, by linarith, Or.inl (by rw [hθ])⟩, Or.inl ⟨hθ, h1⟩⟩
  · push Not at h1
    have hw_pos : 0 < ‖q.2.1‖ := by linarith
    have hn1 : ‖‖q.2.1‖ • q.1.1‖ = ‖q.2.1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw_pos, hθ, mul_one]
    have hn2 : ‖‖q.2.1‖⁻¹ • q.2.1‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne']
    exact ⟨⟨by rw [hn1]; exact hw2, by rw [hn2]; norm_num, Or.inr (by rw [hn2])⟩,
      Or.inr ⟨by rw [hn1]; linarith, hn2⟩⟩

lemma continuous_tubeToL5BotFun : Continuous tubeToL5BotFun := by
  have h1 : ContinuousOn (fun q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 => (q.1.1, q.2.1))
      {q | ‖q.2.1‖ ≤ 1} :=
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
  have h2 : ContinuousOn (fun q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 =>
      (‖q.2.1‖ • q.1.1, ‖q.2.1‖⁻¹ • q.2.1)) {q | 1 ≤ ‖q.2.1‖} := by
    have hv1 : Continuous (fun q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 => q.1.1) :=
      continuous_subtype_val.comp continuous_fst
    have hv2 : Continuous (fun q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 => q.2.1) :=
      continuous_subtype_val.comp continuous_snd
    refine (hv2.norm.smul hv1).continuousOn.prodMk ?_
    exact (ContinuousOn.inv₀ hv2.norm.continuousOn fun q hq => by linarith [show (1 : ℝ) ≤ ‖q.2.1‖ from hq]).smul
      hv2.continuousOn
  have hcl1 : IsClosed {q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 | ‖q.2.1‖ ≤ 1} :=
    isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const
  have hcl2 : IsClosed {q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 | 1 ≤ ‖q.2.1‖} :=
    isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd).norm
  have hcov : {q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 | ‖q.2.1‖ ≤ 1} ∪
      {q | 1 ≤ ‖q.2.1‖} = Set.univ := by
    ext q; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact le_total _ _
  have hcont_on : ContinuousOn tubeToL5BotFun Set.univ := by
    rw [← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hcl1 hcl2
    · exact h1.congr fun q hq => by change ‖q.2.1‖ ≤ 1 at hq; simp [tubeToL5BotFun, hq]
    · refine h2.congr fun q hq => ?_
      change 1 ≤ ‖q.2.1‖ at hq
      unfold tubeToL5BotFun
      split_ifs with hle
      · have heq : ‖q.2.1‖ = 1 := le_antisymm hle hq
        simp [heq]
      · rfl
  exact continuousOn_univ.mp hcont_on

def tubeToL5Bot : (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) ≃ₜ L5Bot := by
  let fwd : (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → L5Bot :=
    fun q => ⟨tubeToL5BotFun q, tubeToL5BotFun_mem q⟩
  let bwd : L5Bot → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) := fun p =>
    have hp1_pos : 0 < ‖p.1.1‖ := by
      rcases p.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    (⟨‖p.1.1‖⁻¹ • p.1.1, by
      rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hp1_pos, inv_mul_cancel₀ hp1_pos.ne']⟩,
     ⟨‖p.1.1‖ • p.1.2, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hp1_pos]
      rcases p.2.2 with ⟨h1, h2⟩ | ⟨_, h2⟩
      · rw [h1, one_mul]; linarith
      · rw [h2, mul_one]; exact p.2.1.1⟩)
  have hleft : Function.LeftInverse bwd fwd := fun ⟨θ, w⟩ => by
    have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    apply Prod.ext <;> apply Subtype.ext
    · change ‖(tubeToL5BotFun (θ, w)).1‖⁻¹ • (tubeToL5BotFun (θ, w)).1 = θ.1
      unfold tubeToL5BotFun; split_ifs with h1
      · simp [hθ]
      · have hw_pos : 0 < ‖w.1‖ := by linarith
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw_pos, hθ, mul_one,
          smul_smul, inv_mul_cancel₀ hw_pos.ne', one_smul]
    · change ‖(tubeToL5BotFun (θ, w)).1‖ • (tubeToL5BotFun (θ, w)).2 = w.1
      unfold tubeToL5BotFun; split_ifs with h1
      · simp [hθ]
      · have hw_pos : 0 < ‖w.1‖ := by linarith
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw_pos, hθ, mul_one,
          smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
  have hright : Function.RightInverse bwd fwd := fun p => by
    apply Subtype.ext
    change tubeToL5BotFun (bwd p) = p.1
    have hp1_pos : 0 < ‖p.1.1‖ := by rcases p.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have hnw : ‖(bwd p).2.1‖ = ‖p.1.1‖ * ‖p.1.2‖ := by
      change ‖‖p.1.1‖ • p.1.2‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp1_pos]
    unfold tubeToL5BotFun
    split_ifs with h1
    · rcases p.2.2 with ⟨h1', _⟩ | ⟨h1', h2'⟩
      · apply Prod.ext
        · change ‖p.1.1‖⁻¹ • p.1.1 = p.1.1; rw [h1', inv_one, one_smul]
        · change ‖p.1.1‖ • p.1.2 = p.1.2; rw [h1', one_smul]
      · rw [hnw, h2', mul_one] at h1
        have heq : ‖p.1.1‖ = 1 := le_antisymm h1 h1'
        apply Prod.ext
        · change ‖p.1.1‖⁻¹ • p.1.1 = p.1.1; rw [heq, inv_one, one_smul]
        · change ‖p.1.1‖ • p.1.2 = p.1.2; rw [heq, one_smul]
    · push Not at h1
      rcases p.2.2 with ⟨h1', h2'⟩ | ⟨_, h2'⟩
      · exfalso; rw [hnw, h1', one_mul] at h1; linarith
      · have hnw' : ‖(bwd p).2.1‖ = ‖p.1.1‖ := by rw [hnw, h2', mul_one]
        apply Prod.ext
        · change ‖(bwd p).2.1‖ • (‖p.1.1‖⁻¹ • p.1.1) = p.1.1
          rw [hnw', smul_smul, mul_inv_cancel₀ hp1_pos.ne', one_smul]
        · change ‖(bwd p).2.1‖⁻¹ • (‖p.1.1‖ • p.1.2) = p.1.2
          rw [hnw', smul_smul, inv_mul_cancel₀ hp1_pos.ne', one_smul]
  have hcomp : CompactSpace (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) := by
    have : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    have : CompactSpace (Metric.closedBall (0 : Euc 2) 2) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 2)
    exact inferInstance
  exact Continuous.homeoOfEquivCompactToT2 (f := ⟨fwd, bwd, hleft, hright⟩)
    (by apply Continuous.subtype_mk; exact continuous_tubeToL5BotFun)

/-- Explicit singularity-free peeling map `(unitSphere 3 × closedBall 0 2) × [0, 1/4] → L5Collar`. -/
def peelCollarL5Fun
    (q : (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) × Set.Icc (0 : ℝ) (1 / 4)) : Euc 3 × Euc 2 :=
  let θ := q.1.1.1
  let w := q.1.2.1
  let t := q.2.1
  if ‖w‖ ≤ 1 then ((1 - t) • θ, (1 + t) • w)
  else ((‖w‖ - t * (2 - ‖w‖)) • θ, ((1 + t) / ‖w‖) • w)

lemma peelCollarL5Fun_mem
    (q : (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) × Set.Icc (0 : ℝ) (1 / 4)) :
    peelCollarL5Fun q ∈ L5Collar := by
  have hθ : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.1.1.2
  have hw2 : ‖q.1.2.1‖ ≤ 2 := mem_closedBall_zero_iff.mp q.1.2.2
  have ht0 : 0 ≤ q.2.1 := q.2.2.1
  have ht14 : q.2.1 ≤ 1 / 4 := q.2.2.2
  unfold peelCollarL5Fun
  dsimp only
  split_ifs with h1
  · have hn1 : ‖(1 - q.2.1) • q.1.1.1‖ = 1 - q.2.1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hθ, mul_one]
    have hn2 : ‖(1 + q.2.1) • q.1.2.1‖ = (1 + q.2.1) * ‖q.1.2.1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    refine ⟨⟨by rw [hn1]; linarith, by rw [hn2]; nlinarith [norm_nonneg q.1.2.1], Or.inl (by rw [hn1]; linarith)⟩,
      by rw [hn1]; linarith, by rw [hn2]; nlinarith [norm_nonneg q.1.2.1]⟩
  · push Not at h1
    have hw_pos : 0 < ‖q.1.2.1‖ := by linarith
    have hc_pos : 3 / 4 ≤ ‖q.1.2.1‖ - q.2.1 * (2 - ‖q.1.2.1‖) := by nlinarith
    have hc_le : ‖q.1.2.1‖ - q.2.1 * (2 - ‖q.1.2.1‖) ≤ 2 := by nlinarith
    have hn1 : ‖(‖q.1.2.1‖ - q.2.1 * (2 - ‖q.1.2.1‖)) • q.1.1.1‖ = ‖q.1.2.1‖ - q.2.1 * (2 - ‖q.1.2.1‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hθ, mul_one]
    have hn2 : ‖((1 + q.2.1) / ‖q.1.2.1‖) • q.1.2.1‖ = 1 + q.2.1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hw_pos), div_mul_cancel₀ _ hw_pos.ne']
    exact ⟨⟨by rw [hn1]; exact hc_le, by rw [hn2]; linarith, Or.inr (by rw [hn2]; linarith)⟩,
      by rw [hn1]; exact hc_pos, by rw [hn2]; linarith⟩

lemma continuous_peelCollarL5Fun : Continuous peelCollarL5Fun := by
  let S1 : Set ((unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) × Set.Icc (0 : ℝ) (1 / 4)) :=
    {q | ‖q.1.2.1‖ ≤ 1}
  let S2 : Set ((unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) × Set.Icc (0 : ℝ) (1 / 4)) :=
    {q | 1 ≤ ‖q.1.2.1‖}
  have hθc : Continuous (fun q : (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) × Set.Icc (0 : ℝ) (1 / 4) => q.1.1.1) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hwc : Continuous (fun q : (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) × Set.Icc (0 : ℝ) (1 / 4) => q.1.2.1) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have htc : Continuous (fun q : (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) × Set.Icc (0 : ℝ) (1 / 4) => q.2.1) :=
    continuous_subtype_val.comp continuous_snd
  have h1 : ContinuousOn (fun q => ((1 - q.2.1) • q.1.1.1, (1 + q.2.1) • q.1.2.1)) S1 :=
    (((continuous_const.sub htc).smul hθc).prodMk ((continuous_const.add htc).smul hwc)).continuousOn
  have h2 : ContinuousOn (fun q =>
      ((‖q.1.2.1‖ - q.2.1 * (2 - ‖q.1.2.1‖)) • q.1.1.1, ((1 + q.2.1) / ‖q.1.2.1‖) • q.1.2.1)) S2 := by
    refine ((hwc.norm.sub (htc.mul (continuous_const.sub hwc.norm))).smul hθc).continuousOn.prodMk ?_
    exact ((continuous_const.add htc).continuousOn.div hwc.norm.continuousOn
      fun q hq => by linarith [show (1 : ℝ) ≤ ‖q.1.2.1‖ from hq]).smul hwc.continuousOn
  have hcl1 : IsClosed S1 := isClosed_le hwc.norm continuous_const
  have hcl2 : IsClosed S2 := isClosed_le continuous_const hwc.norm
  have hcov : S1 ∪ S2 = Set.univ := by
    ext q; simp only [S1, S2, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact le_total _ _
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hcl1 hcl2
  · exact h1.congr fun q hq => by change ‖q.1.2.1‖ ≤ 1 at hq; unfold peelCollarL5Fun; dsimp only; rw [if_pos hq]
  · refine h2.congr fun q hq => ?_
    change 1 ≤ ‖q.1.2.1‖ at hq
    unfold peelCollarL5Fun; dsimp only
    split_ifs with hle
    · have heq : ‖q.1.2.1‖ = 1 := le_antisymm hle hq
      simp only [heq, div_one]; apply Prod.ext <;> [congr 1; rfl]; ring
    · rfl

/-- Explicit peeled bottom collar homeomorphism `(unitSphere 3 × closedBall 0 2) × [0, 1/4] ≃ₜ L5Collar`. -/
def peelCollarL5Homeo :
    ((unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) × Set.Icc (0 : ℝ) (1 / 4)) ≃ₜ L5Collar := by
  let fwd : ((unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) × Set.Icc (0 : ℝ) (1 / 4)) → L5Collar :=
    fun q => ⟨peelCollarL5Fun q, peelCollarL5Fun_mem q⟩
  let bwd : L5Collar → ((unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) × Set.Icc (0 : ℝ) (1 / 4)) := fun p =>
    have hr_pos : 0 < ‖p.1.1‖ := by linarith [p.2.2.1]
    let θ : unitSphere 3 := ⟨‖p.1.1‖⁻¹ • p.1.1, by
      rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hr_pos, inv_mul_cancel₀ hr_pos.ne']⟩
    if hsum : ‖p.1.1‖ + ‖p.1.2‖ ≤ 2 then
      have hr_le1 : ‖p.1.1‖ ≤ 1 := by
        rcases p.2.1.2.2 with h | h
        · exact h
        · linarith
      ((θ, ⟨(2 - ‖p.1.1‖)⁻¹ • p.1.2, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith)]
        rw [inv_mul_eq_div, div_le_iff₀ (by linarith)]; linarith⟩),
       ⟨1 - ‖p.1.1‖, by linarith, by linarith [p.2.2.1]⟩)
    else
      have hs_ge1 : 1 ≤ ‖p.1.2‖ := by
        rcases p.2.1.2.2 with h | h
        · push Not at hsum; linarith
        · exact h
      have hs_pos : 0 < ‖p.1.2‖ := by linarith
      ((θ, ⟨((‖p.1.1‖ + 2 * (‖p.1.2‖ - 1)) / ‖p.1.2‖ ^ 2) • p.1.2, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos (by linarith [p.2.2.1]) (sq_pos_of_pos hs_pos)),
          show (‖p.1.1‖ + 2 * (‖p.1.2‖ - 1)) / ‖p.1.2‖ ^ 2 * ‖p.1.2‖ =
            (‖p.1.1‖ + 2 * (‖p.1.2‖ - 1)) / ‖p.1.2‖ by field_simp [hs_pos.ne'],
          div_le_iff₀ hs_pos]
        linarith [p.2.1.1]⟩),
       ⟨‖p.1.2‖ - 1, by linarith, by linarith [p.2.2.2]⟩)
  have hleft : Function.LeftInverse bwd fwd := fun ⟨⟨θ, w⟩, t⟩ => by
    have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hw2 : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2
    have ht0 : 0 ≤ t.1 := t.2.1
    have ht14 : t.1 ≤ 1 / 4 := t.2.2
    by_cases hw1 : ‖w.1‖ ≤ 1
    · have hval : (fwd ((θ, w), t)).1 = ((1 - t.1) • θ.1, (1 + t.1) • w.1) := by
        simp only [fwd, peelCollarL5Fun, hw1, ↓reduceIte]
      have hn1 : ‖(fwd ((θ, w), t)).1.1‖ = 1 - t.1 := by
        rw [hval, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hθ, mul_one]
      have hn2 : ‖(fwd ((θ, w), t)).1.2‖ = (1 + t.1) * ‖w.1‖ := by
        rw [hval, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have hsum : ‖(fwd ((θ, w), t)).1.1‖ + ‖(fwd ((θ, w), t)).1.2‖ ≤ 2 := by
        rw [hn1, hn2]; nlinarith
      apply Prod.ext
      · apply Prod.ext <;> apply Subtype.ext
        · change (bwd (fwd ((θ, w), t))).1.1.1 = θ.1
          dsimp only [bwd]; rw [dif_pos hsum]; dsimp only; rw [hn1, hval, smul_smul]
          rw [inv_mul_cancel₀ (by linarith : (1 : ℝ) - t.1 ≠ 0), one_smul]
        · change (bwd (fwd ((θ, w), t))).1.2.1 = w.1
          dsimp only [bwd]; rw [dif_pos hsum]; dsimp only; rw [hn1, hval, smul_smul]
          have h2 : (2 - (1 - t.1))⁻¹ * (1 + t.1) = 1 := by
            rw [show (2 : ℝ) - (1 - t.1) = 1 + t.1 by ring, inv_mul_cancel₀ (by linarith)]
          rw [h2, one_smul]
      · apply Subtype.ext
        change (bwd (fwd ((θ, w), t))).2.1 = t.1
        dsimp only [bwd]; rw [dif_pos hsum]; dsimp only; rw [hn1]; ring
    · push Not at hw1
      have hw_pos : 0 < ‖w.1‖ := by linarith
      have hc_pos : 0 < ‖w.1‖ - t.1 * (2 - ‖w.1‖) := by nlinarith
      have hval : (fwd ((θ, w), t)).1 = ((‖w.1‖ - t.1 * (2 - ‖w.1‖)) • θ.1, ((1 + t.1) / ‖w.1‖) • w.1) := by
        simp only [fwd, peelCollarL5Fun, not_le.mpr hw1, ↓reduceIte]
      have hn1 : ‖(fwd ((θ, w), t)).1.1‖ = ‖w.1‖ - t.1 * (2 - ‖w.1‖) := by
        rw [hval, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, hθ, mul_one]
      have hn2 : ‖(fwd ((θ, w), t)).1.2‖ = 1 + t.1 := by
        rw [hval, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hw_pos),
          div_mul_cancel₀ _ hw_pos.ne']
      have hnsum : ¬ (‖(fwd ((θ, w), t)).1.1‖ + ‖(fwd ((θ, w), t)).1.2‖ ≤ 2) := by
        rw [hn1, hn2]; nlinarith
      apply Prod.ext
      · apply Prod.ext <;> apply Subtype.ext
        · change (bwd (fwd ((θ, w), t))).1.1.1 = θ.1
          dsimp only [bwd]; rw [dif_neg hnsum]; dsimp only; rw [hn1, hval, smul_smul]
          rw [inv_mul_cancel₀ hc_pos.ne', one_smul]
        · change (bwd (fwd ((θ, w), t))).1.2.1 = w.1
          dsimp only [bwd]; rw [dif_neg hnsum]; dsimp only; rw [hn1, hn2, hval, smul_smul]
          have hcoef : (‖w.1‖ - t.1 * (2 - ‖w.1‖) + 2 * (1 + t.1 - 1)) / (1 + t.1) ^ 2 *
              ((1 + t.1) / ‖w.1‖) = 1 := by
            have h1t : (1 : ℝ) + t.1 ≠ 0 := by linarith
            field_simp [h1t, hw_pos.ne']; ring
          rw [hcoef, one_smul]
      · apply Subtype.ext
        change (bwd (fwd ((θ, w), t))).2.1 = t.1
        dsimp only [bwd]; rw [dif_neg hnsum]; dsimp only; rw [hn2]; ring
  have hright : Function.RightInverse bwd fwd := fun p => by
    apply Subtype.ext
    change peelCollarL5Fun (bwd p) = p.1
    have hr_pos : 0 < ‖p.1.1‖ := by linarith [p.2.2.1]
    by_cases hsum : ‖p.1.1‖ + ‖p.1.2‖ ≤ 2
    · have hr_le1 : ‖p.1.1‖ ≤ 1 := by rcases p.2.1.2.2 with h | h <;> linarith
      have h2r_pos : 0 < 2 - ‖p.1.1‖ := by linarith
      have hw_norm : ‖(bwd p).1.2.1‖ ≤ 1 := by
        dsimp only [bwd]; rw [dif_pos hsum]; dsimp only
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2r_pos, inv_mul_eq_div,
          div_le_iff₀ h2r_pos]
        linarith
      unfold peelCollarL5Fun; dsimp only
      rw [if_pos hw_norm]
      dsimp only [bwd]; rw [dif_pos hsum]; dsimp only
      apply Prod.ext
      · dsimp only; rw [smul_smul, show (1 - (1 - ‖p.1.1‖)) * ‖p.1.1‖⁻¹ = 1 by field_simp [hr_pos.ne']; ring, one_smul]
      · dsimp only; rw [smul_smul, show (1 + (1 - ‖p.1.1‖)) * (2 - ‖p.1.1‖)⁻¹ = 1 by
          field_simp [h2r_pos.ne']; ring, one_smul]
    · have hs_ge1 : 1 ≤ ‖p.1.2‖ := by
        rcases p.2.1.2.2 with h | h
        · linarith
        · exact h
      have hs_pos : 0 < ‖p.1.2‖ := by linarith
      have hw_eq : ‖(bwd p).1.2.1‖ = (‖p.1.1‖ + 2 * (‖p.1.2‖ - 1)) / ‖p.1.2‖ := by
        dsimp only [bwd]; rw [dif_neg hsum]; dsimp only
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos (by linarith [p.2.2.1]) (sq_pos_of_pos hs_pos))]
        field_simp [hs_pos.ne']
      have hw_gt1 : ¬ (‖(bwd p).1.2.1‖ ≤ 1) := by
        rw [hw_eq, not_le, one_lt_div hs_pos]; linarith
      unfold peelCollarL5Fun; dsimp only
      rw [if_neg hw_gt1, hw_eq]
      dsimp only [bwd]; rw [dif_neg hsum]; dsimp only
      apply Prod.ext
      · dsimp only; rw [smul_smul]
        have h1 : ((‖p.1.1‖ + 2 * (‖p.1.2‖ - 1)) / ‖p.1.2‖ -
            (‖p.1.2‖ - 1) * (2 - (‖p.1.1‖ + 2 * (‖p.1.2‖ - 1)) / ‖p.1.2‖)) * ‖p.1.1‖⁻¹ = 1 := by
          field_simp [hs_pos.ne', hr_pos.ne']; ring
        rw [h1, one_smul]
      · dsimp only; rw [smul_smul]
        have hnum_ne : ‖p.1.1‖ + 2 * (‖p.1.2‖ - 1) ≠ 0 := by linarith [p.2.2.1]
        have h2 : (1 + (‖p.1.2‖ - 1)) / ((‖p.1.1‖ + 2 * (‖p.1.2‖ - 1)) / ‖p.1.2‖) *
            ((‖p.1.1‖ + 2 * (‖p.1.2‖ - 1)) / ‖p.1.2‖ ^ 2) = 1 := by
          field_simp [hs_pos.ne', hnum_ne]; ring
        rw [h2, one_smul]
  haveI : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  haveI : CompactSpace (Metric.closedBall (0 : Euc 2) 2) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 2)
  haveI : CompactSpace (Set.Icc (0 : ℝ) (1 / 4)) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact Continuous.homeoOfEquivCompactToT2 (f := ⟨fwd, bwd, hleft, hright⟩)
    (by apply Continuous.subtype_mk; exact continuous_peelCollarL5Fun)

lemma peelCollarL5Homeo_zero (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) :
    (peelCollarL5Homeo (q, ⟨0, le_rfl, by norm_num⟩)).1 = (tubeToL5Bot q).1 := by
  change peelCollarL5Fun (q, ⟨0, le_rfl, by norm_num⟩) = tubeToL5BotFun q
  unfold peelCollarL5Fun tubeToL5BotFun; dsimp only
  split_ifs <;> simp [one_div]

lemma peelCollarL5Homeo_outer (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2)
    (hw2 : ‖w.1‖ = 2) (t : Set.Icc (0 : ℝ) (1 / 4)) :
    (peelCollarL5Homeo ((θ, w), t)).1 = ((2 : ℝ) • θ.1, ((1 + t.1) / 2) • w.1) := by
  change peelCollarL5Fun ((θ, w), t) = _
  unfold peelCollarL5Fun
  simp [hw2]

/-- Explicit singularity-free inner-handle rescaling `peelInnerL5Homeo : L5Inner ≃ₜ L5`. -/
def peelInnerL5Fun (p : Euc 3 × Euc 2) : Euc 3 × Euc 2 :=
  let x' := if ‖p.1‖ ≤ 3 / 4 then (4 / 3 : ℝ) • p.1
            else ((1 + (4 / 5 : ℝ) * (‖p.1‖ - 3 / 4)) / ‖p.1‖) • p.1
  let y' := if ‖p.2‖ ≤ 5 / 4 then (4 / 5 : ℝ) • p.2
            else ((1 + (4 / 3 : ℝ) * (‖p.2‖ - 5 / 4)) / ‖p.2‖) • p.2
  (x', y')

def peelInnerL5InvFun (p : Euc 3 × Euc 2) : Euc 3 × Euc 2 :=
  let x := if ‖p.1‖ ≤ 1 then (3 / 4 : ℝ) • p.1
           else ((3 / 4 + (5 / 4 : ℝ) * (‖p.1‖ - 1)) / ‖p.1‖) • p.1
  let y := if ‖p.2‖ ≤ 1 then (5 / 4 : ℝ) • p.2
           else ((5 / 4 + (3 / 4 : ℝ) * (‖p.2‖ - 1)) / ‖p.2‖) • p.2
  (x, y)

lemma peelInnerL5Fun_mem {p : Euc 3 × Euc 2} (hp : p ∈ L5Inner) : peelInnerL5Fun p ∈ L5 := by
  have hx2 : ‖p.1‖ ≤ 2 := hp.1.1
  have hy2 : ‖p.2‖ ≤ 2 := hp.1.2.1
  have hnx : ‖(peelInnerL5Fun p).1‖ =
      if ‖p.1‖ ≤ 3 / 4 then (4 / 3) * ‖p.1‖ else 1 + (4 / 5) * (‖p.1‖ - 3 / 4) := by
    unfold peelInnerL5Fun; dsimp only; split_ifs with h
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    · push Not at h
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) (by linarith)),
        div_mul_cancel₀ _ (by linarith : ‖p.1‖ ≠ 0)]
  have hny : ‖(peelInnerL5Fun p).2‖ =
      if ‖p.2‖ ≤ 5 / 4 then (4 / 5) * ‖p.2‖ else 1 + (4 / 3) * (‖p.2‖ - 5 / 4) := by
    unfold peelInnerL5Fun; dsimp only; split_ifs with h
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    · push Not at h
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) (by linarith)),
        div_mul_cancel₀ _ (by linarith : ‖p.2‖ ≠ 0)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hnx]; split_ifs <;> linarith
  · rw [hny]; split_ifs <;> linarith
  · rcases hp.2 with h1 | h2
    · left; rw [hnx, if_pos h1]; linarith
    · right; rw [hny]; split_ifs <;> linarith

lemma peelInnerL5InvFun_mem {p : Euc 3 × Euc 2} (hp : p ∈ L5) : peelInnerL5InvFun p ∈ L5Inner := by
  have hx2 : ‖p.1‖ ≤ 2 := hp.1
  have hy2 : ‖p.2‖ ≤ 2 := hp.2.1
  have hnx : ‖(peelInnerL5InvFun p).1‖ =
      if ‖p.1‖ ≤ 1 then (3 / 4) * ‖p.1‖ else 3 / 4 + (5 / 4) * (‖p.1‖ - 1) := by
    unfold peelInnerL5InvFun; dsimp only; split_ifs with h
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    · push Not at h
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) (by linarith)),
        div_mul_cancel₀ _ (by linarith : ‖p.1‖ ≠ 0)]
  have hny : ‖(peelInnerL5InvFun p).2‖ =
      if ‖p.2‖ ≤ 1 then (5 / 4) * ‖p.2‖ else 5 / 4 + (3 / 4) * (‖p.2‖ - 1) := by
    unfold peelInnerL5InvFun; dsimp only; split_ifs with h
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    · push Not at h
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) (by linarith)),
        div_mul_cancel₀ _ (by linarith : ‖p.2‖ ≠ 0)]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hnx]; split_ifs <;> linarith
  · rw [hny]; split_ifs <;> linarith
  · rcases hp.2.2 with h1 | h2
    · left; rw [hnx, if_pos h1]; linarith
    · right; rw [hny]; split_ifs <;> linarith
  · rcases hp.2.2 with h1 | h2
    · left; rw [hnx, if_pos h1]; linarith
    · right; rw [hny]; split_ifs <;> linarith

private lemma continuous_radPL {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    Continuous (fun x : E => if ‖x‖ ≤ a then (1 / a) • x else ((1 + c * (‖x‖ - a)) / ‖x‖) • x) := by
  let S1 : Set E := {x | ‖x‖ ≤ a}
  let S2 : Set E := {x | a ≤ ‖x‖}
  have h1 : ContinuousOn (fun x : E => (1 / a) • x) S1 := (continuous_const.smul continuous_id).continuousOn
  have h2 : ContinuousOn (fun x : E => ((1 + c * (‖x‖ - a)) / ‖x‖) • x) S2 :=
    (((continuous_const.add (continuous_const.mul (continuous_norm.sub continuous_const))).continuousOn.div
      continuous_norm.continuousOn fun x hx => by linarith [show a ≤ ‖x‖ from hx]).smul continuousOn_id)
  have hcl1 : IsClosed S1 := isClosed_le continuous_norm continuous_const
  have hcl2 : IsClosed S2 := isClosed_le continuous_const continuous_norm
  have hcov : S1 ∪ S2 = Set.univ := by
    ext x; simp only [S1, S2, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact le_total _ _
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hcl1 hcl2
  · exact h1.congr fun x hx => by change ‖x‖ ≤ a at hx; simp [hx]
  · refine h2.congr fun x hx => ?_
    change a ≤ ‖x‖ at hx
    split_ifs with hle
    · have heq : ‖x‖ = a := le_antisymm hle hx
      dsimp only; rw [heq]; simp [sub_self]
    · rfl

lemma continuous_peelInnerL5Fun : Continuous peelInnerL5Fun := by
  have hx := continuous_radPL (E := Euc 3) (3 / 4) (4 / 5) (by norm_num) (by norm_num)
  have hy := continuous_radPL (E := Euc 2) (5 / 4) (4 / 3) (by norm_num) (by norm_num)
  have hx' : (fun p : Euc 3 × Euc 2 => (peelInnerL5Fun p).1) =
      (fun x : Euc 3 => if ‖x‖ ≤ 3 / 4 then (1 / (3 / 4) : ℝ) • x
        else ((1 + (4 / 5 : ℝ) * (‖x‖ - 3 / 4)) / ‖x‖) • x) ∘ Prod.fst := by
    funext p; unfold peelInnerL5Fun; norm_num
  have hy' : (fun p : Euc 3 × Euc 2 => (peelInnerL5Fun p).2) =
      (fun y : Euc 2 => if ‖y‖ ≤ 5 / 4 then (1 / (5 / 4) : ℝ) • y
        else ((1 + (4 / 3 : ℝ) * (‖y‖ - 5 / 4)) / ‖y‖) • y) ∘ Prod.snd := by
    funext p; unfold peelInnerL5Fun; norm_num
  exact (hx' ▸ hx.comp continuous_fst).prodMk (hy' ▸ hy.comp continuous_snd)

/-- Explicit inner-handle homeomorphism `peelInnerL5Homeo : L5Inner ≃ₜ L5`, fixing `{‖x‖ = 2}`
and `{‖y‖ = 2}` pointwise and mapping `peelCollarL5Homeo (q, 1/4)` identically to `tubeToL5Bot q`! -/
def peelInnerL5Homeo : L5Inner ≃ₜ L5 := by
  let fwd : L5Inner → L5 := fun p => ⟨peelInnerL5Fun p.1, peelInnerL5Fun_mem p.2⟩
  let bwd : L5 → L5Inner := fun p => ⟨peelInnerL5InvFun p.1, peelInnerL5InvFun_mem p.2⟩
  have hleft : Function.LeftInverse bwd fwd := fun p => by
    apply Subtype.ext; apply Prod.ext
    · change (peelInnerL5InvFun (peelInnerL5Fun p.1)).1 = p.1.1
      unfold peelInnerL5InvFun peelInnerL5Fun
      by_cases hx : ‖p.1.1‖ ≤ 3 / 4
      · simp only [hx, ↓reduceIte]
        have hn : ‖(4 / 3 : ℝ) • p.1.1‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
        simp only [hn, ↓reduceIte, smul_smul]; norm_num
      · push Not at hx
        have hpos : 0 < ‖p.1.1‖ := by linarith
        have hn : ‖((1 + (4 / 5 : ℝ) * (‖p.1.1‖ - 3 / 4)) / ‖p.1.1‖) • p.1.1‖ =
            1 + (4 / 5) * (‖p.1.1‖ - 3 / 4) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hpos), div_mul_cancel₀ _ hpos.ne']
        have hng : ¬ (‖((1 + (4 / 5 : ℝ) * (‖p.1.1‖ - 3 / 4)) / ‖p.1.1‖) • p.1.1‖ ≤ 1) := by
          rw [hn]; linarith
        dsimp only; rw [if_neg (not_le.mpr hx), if_neg hng, hn, smul_smul]
        have hden : 1 + (4 / 5 : ℝ) * (‖p.1.1‖ - 3 / 4) ≠ 0 := by linarith
        have hnum : (3 / 4 : ℝ) + 5 / 4 * (1 + 4 / 5 * (‖p.1.1‖ - 3 / 4) - 1) = ‖p.1.1‖ := by ring
        rw [hnum, div_mul_div_cancel₀ hden, div_self hpos.ne', one_smul]
    · change (peelInnerL5InvFun (peelInnerL5Fun p.1)).2 = p.1.2
      unfold peelInnerL5InvFun peelInnerL5Fun
      by_cases hy : ‖p.1.2‖ ≤ 5 / 4
      · simp only [hy, ↓reduceIte]
        have hn : ‖(4 / 5 : ℝ) • p.1.2‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
        simp only [hn, ↓reduceIte, smul_smul]; norm_num
      · push Not at hy
        have hpos : 0 < ‖p.1.2‖ := by linarith
        have hn : ‖((1 + (4 / 3 : ℝ) * (‖p.1.2‖ - 5 / 4)) / ‖p.1.2‖) • p.1.2‖ =
            1 + (4 / 3) * (‖p.1.2‖ - 5 / 4) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hpos), div_mul_cancel₀ _ hpos.ne']
        have hng : ¬ (‖((1 + (4 / 3 : ℝ) * (‖p.1.2‖ - 5 / 4)) / ‖p.1.2‖) • p.1.2‖ ≤ 1) := by
          rw [hn]; linarith
        dsimp only; rw [if_neg (not_le.mpr hy), if_neg hng, hn, smul_smul]
        have hden : 1 + (4 / 3 : ℝ) * (‖p.1.2‖ - 5 / 4) ≠ 0 := by linarith
        have hnum : (5 / 4 : ℝ) + 3 / 4 * (1 + 4 / 3 * (‖p.1.2‖ - 5 / 4) - 1) = ‖p.1.2‖ := by ring
        rw [hnum, div_mul_div_cancel₀ hden, div_self hpos.ne', one_smul]
  have hright : Function.RightInverse bwd fwd := fun p => by
    apply Subtype.ext; apply Prod.ext
    · change (peelInnerL5Fun (peelInnerL5InvFun p.1)).1 = p.1.1
      unfold peelInnerL5Fun peelInnerL5InvFun
      by_cases hx : ‖p.1.1‖ ≤ 1
      · simp only [hx, ↓reduceIte]
        have hn : ‖(3 / 4 : ℝ) • p.1.1‖ ≤ 3 / 4 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
        simp only [hn, ↓reduceIte, smul_smul]; norm_num
      · push Not at hx
        have hpos : 0 < ‖p.1.1‖ := by linarith
        have hn : ‖((3 / 4 + (5 / 4 : ℝ) * (‖p.1.1‖ - 1)) / ‖p.1.1‖) • p.1.1‖ =
            3 / 4 + (5 / 4) * (‖p.1.1‖ - 1) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hpos), div_mul_cancel₀ _ hpos.ne']
        have hng : ¬ (‖((3 / 4 + (5 / 4 : ℝ) * (‖p.1.1‖ - 1)) / ‖p.1.1‖) • p.1.1‖ ≤ 3 / 4) := by
          rw [hn]; linarith
        dsimp only; rw [if_neg (not_le.mpr hx), if_neg hng, hn, smul_smul]
        have hden : 3 / 4 + (5 / 4 : ℝ) * (‖p.1.1‖ - 1) ≠ 0 := by linarith
        have hnum : (1 : ℝ) + 4 / 5 * (3 / 4 + 5 / 4 * (‖p.1.1‖ - 1) - 3 / 4) = ‖p.1.1‖ := by ring
        rw [hnum, div_mul_div_cancel₀ hden, div_self hpos.ne', one_smul]
    · change (peelInnerL5Fun (peelInnerL5InvFun p.1)).2 = p.1.2
      unfold peelInnerL5Fun peelInnerL5InvFun
      by_cases hy : ‖p.1.2‖ ≤ 1
      · simp only [hy, ↓reduceIte]
        have hn : ‖(5 / 4 : ℝ) • p.1.2‖ ≤ 5 / 4 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
        simp only [hn, ↓reduceIte, smul_smul]; norm_num
      · push Not at hy
        have hpos : 0 < ‖p.1.2‖ := by linarith
        have hn : ‖((5 / 4 + (3 / 4 : ℝ) * (‖p.1.2‖ - 1)) / ‖p.1.2‖) • p.1.2‖ =
            5 / 4 + (3 / 4) * (‖p.1.2‖ - 1) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hpos), div_mul_cancel₀ _ hpos.ne']
        have hng : ¬ (‖((5 / 4 + (3 / 4 : ℝ) * (‖p.1.2‖ - 1)) / ‖p.1.2‖) • p.1.2‖ ≤ 5 / 4) := by
          rw [hn]; linarith
        dsimp only; rw [if_neg (not_le.mpr hy), if_neg hng, hn, smul_smul]
        have hden : 5 / 4 + (3 / 4 : ℝ) * (‖p.1.2‖ - 1) ≠ 0 := by linarith
        have hnum : (1 : ℝ) + 4 / 3 * (5 / 4 + 3 / 4 * (‖p.1.2‖ - 1) - 5 / 4) = ‖p.1.2‖ := by ring
        rw [hnum, div_mul_div_cancel₀ hden, div_self hpos.ne', one_smul]
  haveI : CompactSpace L5Inner := isCompact_iff_compactSpace.mp isCompact_L5Inner
  exact Continuous.homeoOfEquivCompactToT2 (f := ⟨fwd, bwd, hleft, hright⟩)
    (by apply Continuous.subtype_mk; exact continuous_peelInnerL5Fun.comp continuous_subtype_val)

/-- Exact seam identity: `peelInnerL5Fun (peelCollarL5Homeo (q, 1/4)) = tubeToL5Bot q`! -/
lemma peelInnerL5Fun_peelCollarL5Homeo_top (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) :
    peelInnerL5Fun (peelCollarL5Homeo (q, ⟨1 / 4, by norm_num, le_rfl⟩)).1 = (tubeToL5Bot q).1 := by
  have hθ : ‖q.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.1.2
  change peelInnerL5Fun (peelCollarL5Fun (q, ⟨1 / 4, by norm_num, le_rfl⟩)) = tubeToL5BotFun q
  unfold peelCollarL5Fun tubeToL5BotFun
  by_cases hw1 : ‖q.2.1‖ ≤ 1
  · simp only [hw1, ↓reduceIte]
    unfold peelInnerL5Fun
    have hn1 : ‖(1 - (1 / 4 : ℝ)) • q.1.1‖ = 3 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hθ]; norm_num
    have hn2 : ‖(1 + (1 / 4 : ℝ)) • q.2.1‖ ≤ 5 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
    simp only [hn1, le_refl, hn2, ↓reduceIte, smul_smul]
    norm_num
  · push Not at hw1
    have hw_pos : 0 < ‖q.2.1‖ := by linarith
    simp only [not_le.mpr hw1, ↓reduceIte]
    unfold peelInnerL5Fun
    have hval1 : ‖q.2.1‖ - (1 / 4 : ℝ) * (2 - ‖q.2.1‖) = (5 / 4) * ‖q.2.1‖ - 1 / 2 := by ring
    have hn1 : ‖(‖q.2.1‖ - (1 / 4 : ℝ) * (2 - ‖q.2.1‖)) • q.1.1‖ = (5 / 4) * ‖q.2.1‖ - 1 / 2 := by
      rw [hval1, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hθ, mul_one]
    have hng1 : ¬ (‖(‖q.2.1‖ - (1 / 4 : ℝ) * (2 - ‖q.2.1‖)) • q.1.1‖ ≤ 3 / 4) := by
      rw [hn1]; linarith
    have hn2 : ‖((1 + (1 / 4 : ℝ)) / ‖q.2.1‖) • q.2.1‖ = 5 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) hw_pos),
        div_mul_cancel₀ _ hw_pos.ne']; norm_num
    dsimp only
    rw [if_neg hng1, if_pos hn2.le, hn1, hval1, smul_smul, smul_smul]
    apply Prod.ext
    · dsimp only; congr 1
      have hden : (5 / 4 : ℝ) * ‖q.2.1‖ - 1 / 2 ≠ 0 := by linarith
      have hnum : (1 : ℝ) + 4 / 5 * (5 / 4 * ‖q.2.1‖ - 1 / 2 - 3 / 4) = ‖q.2.1‖ := by ring
      rw [hnum, div_mul_cancel₀ _ hden]
    · dsimp only; congr 1
      field_simp [hw_pos.ne']; ring

lemma peelInnerL5Fun_fixes_outer {p : Euc 3 × Euc 2} (hx : ‖p.1‖ = 2) :
    (peelInnerL5Fun p).1 = p.1 := by
  unfold peelInnerL5Fun
  simp [hx]; norm_num

lemma peelInnerL5Fun_fixes_top {p : Euc 3 × Euc 2} (hy : ‖p.2‖ = 2) :
    (peelInnerL5Fun p).2 = p.2 := by
  unfold peelInnerL5Fun
  simp [hy]; norm_num

/-! ### Part 2B — Explicit Singularity-Free Tube Shrinking `shrinkL5 ρ : L5 ≃ₜ L5` -/

/-- Piecewise-linear radial stretch `α_ρ : [0, 2] → [0, 2]` sending `0 ↦ 0, ρ ↦ 1, 2 ↦ 2`. -/
def shrinkAlpha (ρ s : ℝ) : ℝ :=
  if s ≤ ρ then s / ρ else 1 + (s - ρ) / (2 - ρ)

/-- Exact inverse `α_ρ⁻¹ : [0, 2] → [0, 2]` sending `0 ↦ 0, 1 ↦ ρ, 2 ↦ 2`. -/
def shrinkAlphaInv (ρ s : ℝ) : ℝ :=
  if s ≤ 1 then ρ * s else ρ + (2 - ρ) * (s - 1)

/-- 2D ray-interpolation map `(dx, dy) ↦ (dx', dy')` mapping the stepped rectangle
`S_step = {0 ≤ dx ≤ 3/2, 0 ≤ dy ≤ 1, dx ≤ 1/2 ∨ dy ≤ 1/c}` (`c = 2 - ρ`) onto the full
rectangle `[0, 3/2] × [0, 1]`, equal to identity on `2*dx ≤ dy`, purely linear on
`c*dy ≤ 2*dx`, and equal to `(dx, c*dy)` on `3*c*dy ≤ 2*dx`! -/
def shrinkRay2D (c : ℝ) (dx dy : ℝ) : ℝ × ℝ :=
  if 2 * dx ≤ dy then (dx, dy)
  else if 2 * dx ≤ c * dy then (if dy = 0 then 0 else 2 * dx ^ 2 / dy, 2 * dx)
  else if 2 * dx ≤ 3 * c * dy then
    (((3 - c) / 2) * dx + (3 * c * (c - 1) / 4) * dy, c * dy)
  else (dx, c * dy)

/-- Exact inverse of `shrinkRay2D c` from `[0, 3/2] × [0, 1]` onto `S_step`. -/
def shrinkRay2DInv (c : ℝ) (dx' dy' : ℝ) : ℝ × ℝ :=
  if 2 * dx' ≤ dy' then (dx', dy')
  else if 2 * dx' ≤ c * dy' then (dy' / 2, if dx' = 0 then 0 else dy' ^ 2 / (2 * dx'))
  else if 2 * dx' ≤ 3 * dy' then
    ((2 / (3 - c)) * (dx' - (3 * (c - 1) / 4) * dy'), dy' / c)
  else (dx', dy' / c)

lemma shrinkRay2D_left_inv {c dx dy : ℝ} (hc1 : 1 < c) (hc2 : c < 2)
    (hdx0 : 0 ≤ dx) (hdy0 : 0 ≤ dy) :
    shrinkRay2DInv c (shrinkRay2D c dx dy).1 (shrinkRay2D c dx dy).2 = (dx, dy) := by
  have hc_pos : 0 < c := by linarith
  have h3c_pos : 0 < 3 - c := by linarith
  unfold shrinkRay2D
  by_cases h1 : 2 * dx ≤ dy
  · simp only [h1, ↓reduceIte, shrinkRay2DInv]
  · push Not at h1
    by_cases h2 : 2 * dx ≤ c * dy
    · simp only [not_le.mpr h1, h2, ↓reduceIte]
      have hdy_pos : 0 < dy := by nlinarith
      have hdx_pos : 0 < dx := by linarith
      simp only [hdy_pos.ne', ↓reduceIte]
      have hz1 : ¬ (2 * (2 * dx ^ 2 / dy) ≤ 2 * dx) := by
        rw [not_le, mul_div_assoc', lt_div_iff₀ hdy_pos]; nlinarith
      have hz2 : 2 * (2 * dx ^ 2 / dy) ≤ c * (2 * dx) := by
        rw [mul_div_assoc', div_le_iff₀ hdy_pos]; nlinarith
      unfold shrinkRay2DInv
      simp only [hz1, hz2, ↓reduceIte]
      have hdx'_ne : 2 * dx ^ 2 / dy ≠ 0 := div_ne_zero (by positivity) hdy_pos.ne'
      simp only [hdx'_ne, ↓reduceIte]
      apply Prod.ext <;> field_simp [hdy_pos.ne', hdx_pos.ne'] <;> ring
    · push Not at h2
      by_cases h3 : 2 * dx ≤ 3 * c * dy
      · simp only [not_le.mpr h1, not_le.mpr h2, h3, ↓reduceIte]
        have hz1 : ¬ (2 * (((3 - c) / 2) * dx + 3 * c * (c - 1) / 4 * dy) ≤ c * dy) := by
          nlinarith
        have hz2 : ¬ (2 * (((3 - c) / 2) * dx + 3 * c * (c - 1) / 4 * dy) ≤ c * (c * dy)) := by
          nlinarith
        have hz3 : 2 * (((3 - c) / 2) * dx + 3 * c * (c - 1) / 4 * dy) ≤ 3 * (c * dy) := by
          nlinarith
        unfold shrinkRay2DInv
        simp only [hz1, hz2, hz3, ↓reduceIte]
        apply Prod.ext <;> field_simp [hc_pos.ne', h3c_pos.ne'] <;> ring
      · push Not at h3
        simp only [not_le.mpr h1, not_le.mpr h2, not_le.mpr h3, ↓reduceIte]
        have hz1 : ¬ (2 * dx ≤ c * dy) := by nlinarith
        have hz2 : ¬ (2 * dx ≤ c * (c * dy)) := by nlinarith
        have hz3 : ¬ (2 * dx ≤ 3 * (c * dy)) := by nlinarith
        unfold shrinkRay2DInv
        simp only [hz1, hz2, hz3, ↓reduceIte]
        apply Prod.ext
        · rfl
        · field_simp [hc_pos.ne']

lemma shrinkRay2D_right_inv {c dx' dy' : ℝ} (hc1 : 1 < c) (hc2 : c < 2)
    (hdx0 : 0 ≤ dx') (hdy0 : 0 ≤ dy') :
    shrinkRay2D c (shrinkRay2DInv c dx' dy').1 (shrinkRay2DInv c dx' dy').2 = (dx', dy') := by
  have hc_pos : 0 < c := by linarith
  have h3c_pos : 0 < 3 - c := by linarith
  unfold shrinkRay2DInv
  by_cases h1 : 2 * dx' ≤ dy'
  · simp only [h1, ↓reduceIte, shrinkRay2D]
  · push Not at h1
    by_cases h2 : 2 * dx' ≤ c * dy'
    · simp only [not_le.mpr h1, h2, ↓reduceIte]
      have hdy'_pos : 0 < dy' := by nlinarith
      have hdx'_pos : 0 < dx' := by linarith
      simp only [hdx'_pos.ne', ↓reduceIte]
      have hz1 : ¬ (2 * (dy' / 2) ≤ dy' ^ 2 / (2 * dx')) := by
        rw [not_le, div_lt_iff₀ (by linarith)]; nlinarith
      have hz2 : 2 * (dy' / 2) ≤ c * (dy' ^ 2 / (2 * dx')) := by
        rw [show 2 * (dy' / 2) = dy' by ring, mul_div_assoc', le_div_iff₀ (by linarith)]; nlinarith
      unfold shrinkRay2D
      simp only [hz1, hz2, ↓reduceIte]
      have hdy_ne : dy' ^ 2 / (2 * dx') ≠ 0 := div_ne_zero (by positivity) (by linarith)
      simp only [hdy_ne, ↓reduceIte]
      apply Prod.ext <;> field_simp [hdx'_pos.ne', hdy'_pos.ne'] <;> ring
    · push Not at h2
      by_cases h3 : 2 * dx' ≤ 3 * dy'
      · simp only [not_le.mpr h1, not_le.mpr h2, h3, ↓reduceIte]
        have hz1 : ¬ (2 * (2 / (3 - c) * (dx' - 3 * (c - 1) / 4 * dy')) ≤ dy' / c) := by
          rw [not_le, div_lt_iff₀ hc_pos]
          have hle : dy' < c * (2 * (2 / (3 - c) * (dx' - 3 * (c - 1) / 4 * dy'))) := by
            have : dy' / 2 < 2 / (3 - c) * (dx' - 3 * (c - 1) / 4 * dy') := by
              rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
              have h4 : (3 - c) * dy' < 4 * (dx' - 3 * (c - 1) / 4 * dy') := by nlinarith
              have h5 : dy' < 4 * (dx' - 3 * (c - 1) / 4 * dy') / (3 - c) := (lt_div_iff₀ h3c_pos).mpr (by linarith)
              linarith [show 4 * (dx' - 3 * (c - 1) / 4 * dy') / (3 - c) =
                2 * (2 / (3 - c) * (dx' - 3 * (c - 1) / 4 * dy')) by ring]
            nlinarith
          linarith
        have hz2 : ¬ (2 * (2 / (3 - c) * (dx' - 3 * (c - 1) / 4 * dy')) ≤ c * (dy' / c)) := by
          rw [mul_div_cancel₀ _ hc_pos.ne', not_le]
          have h4 : (3 - c) * dy' < 4 * (dx' - 3 * (c - 1) / 4 * dy') := by nlinarith
          have h5 : dy' < 4 * (dx' - 3 * (c - 1) / 4 * dy') / (3 - c) := (lt_div_iff₀ h3c_pos).mpr (by linarith)
          linarith [show 4 * (dx' - 3 * (c - 1) / 4 * dy') / (3 - c) =
            2 * (2 / (3 - c) * (dx' - 3 * (c - 1) / 4 * dy')) by ring]
        have hz3 : 2 * (2 / (3 - c) * (dx' - 3 * (c - 1) / 4 * dy')) ≤ 3 * c * (dy' / c) := by
          rw [show 3 * c * (dy' / c) = 3 * dy' by field_simp [hc_pos.ne']]
          have h4 : 4 * (dx' - 3 * (c - 1) / 4 * dy') ≤ 3 * dy' * (3 - c) := by nlinarith
          have h5 : 4 * (dx' - 3 * (c - 1) / 4 * dy') / (3 - c) ≤ 3 * dy' := (div_le_iff₀ h3c_pos).mpr h4
          linarith [show 4 * (dx' - 3 * (c - 1) / 4 * dy') / (3 - c) =
            2 * (2 / (3 - c) * (dx' - 3 * (c - 1) / 4 * dy')) by ring]
        unfold shrinkRay2D
        simp only [hz1, hz2, hz3, ↓reduceIte]
        apply Prod.ext <;> field_simp [hc_pos.ne', h3c_pos.ne'] <;> ring
      · push Not at h3
        simp only [not_le.mpr h1, not_le.mpr h2, not_le.mpr h3, ↓reduceIte]
        have hz1 : ¬ (2 * dx' ≤ dy' / c) := by rw [not_le, div_lt_iff₀ hc_pos]; nlinarith
        have hz2 : ¬ (2 * dx' ≤ c * (dy' / c)) := by rw [mul_div_cancel₀ _ hc_pos.ne']; linarith
        have hz3 : ¬ (2 * dx' ≤ 3 * c * (dy' / c)) := by
          rw [show 3 * c * (dy' / c) = 3 * dy' by field_simp [hc_pos.ne']]; linarith
        unfold shrinkRay2D
        simp only [hz1, hz2, hz3, ↓reduceIte]
        apply Prod.ext
        · rfl
        · field_simp [hc_pos.ne']

lemma continuousOn_shrinkRay2D {c : ℝ} (hc1 : 1 < c) (hc2 : c < 2) :
    ContinuousOn (fun q : ℝ × ℝ => shrinkRay2D c q.1 q.2) {q | 0 ≤ q.1 ∧ 0 ≤ q.2} := by
  let Q : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2}
  let Z0 : Set (ℝ × ℝ) := {q | q ∈ Q ∧ 2 * q.1 ≤ q.2}
  let Z1 : Set (ℝ × ℝ) := {q | q ∈ Q ∧ q.2 ≤ 2 * q.1 ∧ 2 * q.1 ≤ c * q.2}
  let Z2 : Set (ℝ × ℝ) := {q | q ∈ Q ∧ c * q.2 ≤ 2 * q.1 ∧ 2 * q.1 ≤ 3 * c * q.2}
  let Z3 : Set (ℝ × ℝ) := {q | q ∈ Q ∧ 3 * c * q.2 ≤ 2 * q.1}
  have hQ_cl : IsClosed Q := (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_const continuous_snd)
  have hZ0_cl : IsClosed Z0 := hQ_cl.inter (isClosed_le (continuous_const.mul continuous_fst) continuous_snd)
  have hZ1_cl : IsClosed Z1 := hQ_cl.inter
    ((isClosed_le continuous_snd (continuous_const.mul continuous_fst)).inter
      (isClosed_le (continuous_const.mul continuous_fst) (continuous_const.mul continuous_snd)))
  have hZ2_cl : IsClosed Z2 := hQ_cl.inter
    ((isClosed_le (continuous_const.mul continuous_snd) (continuous_const.mul continuous_fst)).inter
      (isClosed_le (continuous_const.mul continuous_fst) (continuous_const.mul continuous_snd)))
  have hZ3_cl : IsClosed Z3 := hQ_cl.inter
    (isClosed_le (continuous_const.mul continuous_snd) (continuous_const.mul continuous_fst))
  have hcov : Q = (Z0 ∪ Z1) ∪ (Z2 ∪ Z3) := by
    ext q; simp only [Q, Z0, Z1, Z2, Z3, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hq
      by_cases h1 : 2 * q.1 ≤ q.2
      · exact Or.inl (Or.inl ⟨hq, h1⟩)
      · by_cases h2 : 2 * q.1 ≤ c * q.2
        · exact Or.inl (Or.inr ⟨hq, le_of_not_ge h1, h2⟩)
        · by_cases h3 : 2 * q.1 ≤ 3 * c * q.2
          · exact Or.inr (Or.inl ⟨hq, le_of_not_ge h2, h3⟩)
          · exact Or.inr (Or.inr ⟨hq, le_of_not_ge h3⟩)
    · rintro ((⟨hq, _⟩ | ⟨hq, _⟩) | (⟨hq, _⟩ | ⟨hq, _⟩)) <;> exact hq
  change ContinuousOn _ Q
  rw [hcov]
  refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_ hZ0_cl hZ1_cl)
    (ContinuousOn.union_of_isClosed ?_ ?_ hZ2_cl hZ3_cl) (hZ0_cl.union hZ1_cl) (hZ2_cl.union hZ3_cl)
  · exact continuousOn_id.congr fun q hq => by simp [shrinkRay2D, hq.2]
  · -- Continuity on `Z1`: handle `(0, 0)` directly by squeezing `0 ≤ 2 * dx^2 / dy ≤ c * dx`!
    have hZ1_eq : ∀ q ∈ Z1, shrinkRay2D c q.1 q.2 = (if q.2 = 0 then 0 else 2 * q.1 ^ 2 / q.2, 2 * q.1) := by
      intro q hq
      unfold shrinkRay2D
      by_cases h1 : 2 * q.1 ≤ q.2
      · have heq : 2 * q.1 = q.2 := le_antisymm h1 hq.2.1
        simp only [h1, ↓reduceIte]
        by_cases h0 : q.2 = 0
        · simp [h0, show q.1 = 0 by linarith]
        · simp only [h0, ↓reduceIte]; apply Prod.ext
          · field_simp [h0]; rw [← heq]; ring
          · exact heq.symm
      · simp only [h1, hq.2.2, ↓reduceIte]
    refine ContinuousOn.congr ?_ hZ1_eq
    intro q₀ hq₀
    by_cases h0 : q₀.2 = 0
    · have hx0 : q₀.1 = 0 := by nlinarith [hq₀.1.1, hq₀.2.2]
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨ε / 4, by positivity, fun q hq hdist => ?_⟩
      have hq1 : |q.1| < ε / 4 := by
        have h : dist q.1 q₀.1 < ε / 4 := (le_max_left _ _).trans_lt (by rwa [← Prod.dist_eq])
        rwa [Real.dist_eq, hx0, sub_zero] at h
      have h1 : |if q.2 = 0 then 0 else 2 * q.1 ^ 2 / q.2| ≤ c * q.1 := by
        split_ifs with hq2
        · simp; nlinarith [hq.1.1]
        · have hq2_pos : 0 < q.2 := lt_of_le_of_ne hq.1.2 (Ne.symm hq2)
          rw [abs_of_nonneg (div_nonneg (by positivity) hq2_pos.le), div_le_iff₀ hq2_pos]
          nlinarith [hq.1.1, hq.2.2]
      rw [Prod.dist_eq, max_lt_iff]
      simp only [h0, ↓reduceIte, hx0, mul_zero, Real.dist_eq, sub_zero]
      constructor
      · have hq1_le : q.1 < ε / 4 := by linarith [(abs_lt.mp hq1).2]
        nlinarith [hq.1.1]
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    · have hcont_at : ContinuousAt (fun q : ℝ × ℝ => (2 * q.1 ^ 2 / q.2, 2 * q.1)) q₀ :=
        (((continuous_const.mul (continuous_fst.pow 2)).continuousAt.div
          continuous_snd.continuousAt h0)).prodMk (continuous_const.mul continuous_fst).continuousAt
      refine hcont_at.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [h0])
      filter_upwards [nhdsWithin_le_nhds ((isOpen_ne.preimage continuous_snd).mem_nhds h0)] with q hq
      change q.2 ≠ 0 at hq; simp [hq]
  · have hZ2_eq : ∀ q ∈ Z2, shrinkRay2D c q.1 q.2 =
        (((3 - c) / 2) * q.1 + (3 * c * (c - 1) / 4) * q.2, c * q.2) := by
      intro q hq
      unfold shrinkRay2D
      by_cases h1 : 2 * q.1 ≤ q.2
      · have hq1 : q.1 = 0 := by nlinarith [hq.1.1, hq.1.2, hq.2.1]
        have hq2 : q.2 = 0 := by nlinarith [hq.1.1, hq.1.2, hq.2.1]
        simp [h1, hq1, hq2]
      · by_cases h2 : 2 * q.1 ≤ c * q.2
        · have heq : 2 * q.1 = c * q.2 := le_antisymm h2 hq.2.1
          simp only [h1, h2, ↓reduceIte]
          by_cases h0 : q.2 = 0
          · simp [h0, show q.1 = 0 by nlinarith]
          · simp only [h0, ↓reduceIte]
            apply Prod.ext
            · field_simp [h0]
              have hq1 : q.1 = c * q.2 / 2 := by linarith
              rw [hq1]; ring
            · exact heq
        · simp [h1, h2, hq.2.2]
    exact ((((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).prodMk
      (continuous_const.mul continuous_snd)).continuousOn).congr hZ2_eq
  · have hZ3_eq : ∀ q ∈ Z3, shrinkRay2D c q.1 q.2 = (q.1, c * q.2) := by
      intro q hq
      unfold shrinkRay2D
      by_cases h1 : 2 * q.1 ≤ q.2
      · have hq1 : q.1 = 0 := by nlinarith [hq.1.1, hq.1.2, hq.2]
        have hq2 : q.2 = 0 := by nlinarith [hq.1.1, hq.1.2, hq.2]
        simp [h1, hq1, hq2]
      · by_cases h2 : 2 * q.1 ≤ c * q.2
        · have hq1 : q.1 = 0 := by nlinarith [hq.1.1, hq.1.2, hq.2]
          have hq2 : q.2 = 0 := by nlinarith [hq.1.1, hq.1.2, hq.2]
          simp [h1, h2, hq1, hq2]
        · by_cases h3 : 2 * q.1 ≤ 3 * c * q.2
          · have heq : 2 * q.1 = 3 * c * q.2 := le_antisymm h3 hq.2
            simp only [h1, h2, h3, ↓reduceIte]
            apply Prod.ext <;> nlinarith
          · simp [h1, h2, h3]
    exact (continuous_fst.prodMk (continuous_const.mul continuous_snd)).continuousOn.congr hZ3_eq

/-- 2D norm-space map `shrinkL2 ρ : (r, s) ↦ (r', s')` implementing `shrinkL5 ρ` in `(‖x‖, ‖y‖)`! -/
def shrinkL2Fun (ρ r s : ℝ) : ℝ × ℝ :=
  let s1 := shrinkAlpha ρ s
  if s1 ≤ 1 then (r, s1)
  else if r ≤ 1 / 2 then (r, s1)
  else
    let q := shrinkRay2D (2 - ρ) (r - 1 / 2) (2 - s1)
    (1 / 2 + q.1, 2 - q.2)

/-- Exact inverse of `shrinkL2Fun ρ` on `{(r', s') | 0 ≤ r' ≤ 2 ∧ 0 ≤ s' ≤ 2 ∧ (r' ≤ 1 ∨ 1 ≤ s')}`. -/
def shrinkL2InvFun (ρ r' s' : ℝ) : ℝ × ℝ :=
  let p1 : ℝ × ℝ :=
    if r' ≤ 1 ∧ s' ≤ 1 then (r', s')
    else if r' ≤ 1 / 2 then (r', s')
    else
      let q := shrinkRay2DInv (2 - ρ) (r' - 1 / 2) (2 - s')
      (1 / 2 + q.1, 2 - q.2)
  (p1.1, shrinkAlphaInv ρ p1.2)

/-- Explicit 5D tube-shrinking function `shrinkL5Fun ρ : Euc 3 × Euc 2 → Euc 3 × Euc 2`. -/
def shrinkL5Fun (ρ : ℝ) (p : Euc 3 × Euc 2) : Euc 3 × Euc 2 :=
  let rs := shrinkL2Fun ρ ‖p.1‖ ‖p.2‖
  let x' := if ‖p.1‖ ≤ 1 / 2 then p.1 else (rs.1 / ‖p.1‖) • p.1
  let y' := if ‖p.2‖ ≤ ρ then ρ⁻¹ • p.2 else (rs.2 / ‖p.2‖) • p.2
  (x', y')

def shrinkL5InvFun (ρ : ℝ) (p : Euc 3 × Euc 2) : Euc 3 × Euc 2 :=
  let rs := shrinkL2InvFun ρ ‖p.1‖ ‖p.2‖
  let x := if ‖p.1‖ ≤ 1 / 2 then p.1 else (rs.1 / ‖p.1‖) • p.1
  let y := if ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 then ρ • p.2 else (rs.2 / ‖p.2‖) • p.2
  (x, y)

lemma shrinkAlpha_bounds {ρ s : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (hs0 : 0 ≤ s) (hs2 : s ≤ 2) :
    0 ≤ shrinkAlpha ρ s ∧ shrinkAlpha ρ s ≤ 2 ∧
    (s ≤ ρ ↔ shrinkAlpha ρ s ≤ 1) ∧
    (1 ≤ s → 1 + (1 - ρ) / (2 - ρ) ≤ shrinkAlpha ρ s) := by
  have h2ρ : 0 < 2 - ρ := by linarith
  unfold shrinkAlpha
  refine ⟨?_, ?_, ?_, ?_⟩
  · split_ifs with h
    · exact div_nonneg hs0 hρ0.le
    · have : 0 ≤ (s - ρ) / (2 - ρ) := div_nonneg (by linarith) h2ρ.le
      linarith
  · split_ifs with h
    · have : s / ρ ≤ 1 := (div_le_one hρ0).mpr h
      linarith
    · have : (s - ρ) / (2 - ρ) ≤ 1 := (div_le_one h2ρ).mpr (by linarith)
      linarith
  · split_ifs with h
    · exact ⟨fun _ => (div_le_one hρ0).mpr h, fun _ => h⟩
    · push Not at h
      have hpos : 0 < (s - ρ) / (2 - ρ) := div_pos (by linarith) h2ρ
      exact ⟨fun hle => absurd hle (not_le.mpr h), fun hle => by linarith⟩
  · intro hs1
    have hng : ¬ (s ≤ ρ) := by linarith
    simp only [hng, ↓reduceIte]
    have : (1 - ρ) / (2 - ρ) ≤ (s - ρ) / (2 - ρ) := div_le_div_of_nonneg_right (by linarith) h2ρ.le
    linarith

lemma shrinkAlpha_left_inv {ρ s : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    shrinkAlphaInv ρ (shrinkAlpha ρ s) = s := by
  have h2ρ : 2 - ρ ≠ 0 := by linarith
  unfold shrinkAlpha shrinkAlphaInv
  by_cases h : s ≤ ρ
  · simp only [h, ↓reduceIte, (div_le_one hρ0).mpr h]; field_simp [hρ0.ne']
  · push Not at h
    have hgt : ¬ (1 + (s - ρ) / (2 - ρ) ≤ 1) := by
      have : 0 < (s - ρ) / (2 - ρ) := div_pos (by linarith) (by linarith)
      linarith
    simp only [not_le.mpr h, hgt, ↓reduceIte]; field_simp [h2ρ]; ring

lemma shrinkAlpha_right_inv {ρ s : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    shrinkAlpha ρ (shrinkAlphaInv ρ s) = s := by
  have h2ρ : 2 - ρ ≠ 0 := by linarith
  unfold shrinkAlpha shrinkAlphaInv
  by_cases h : s ≤ 1
  · have hm : ρ * s ≤ ρ := by nlinarith
    simp only [h, hm, ↓reduceIte]; field_simp [hρ0.ne']
  · push Not at h
    have hgt : ¬ (ρ + (2 - ρ) * (s - 1) ≤ ρ) := by nlinarith
    simp only [not_le.mpr h, hgt, ↓reduceIte]; field_simp [h2ρ]; ring

lemma shrinkRay2D_mem_rect {c dx dy : ℝ} (hc1 : 1 < c) (hc2 : c < 2)
    (hdx0 : 0 ≤ dx) (hdx_le : dx ≤ 3 / 2) (hdy0 : 0 ≤ dy) (hdy_le : dy ≤ 1)
    (hstep : dx ≤ 1 / 2 ∨ dy ≤ 1 / c) :
    0 ≤ (shrinkRay2D c dx dy).1 ∧ (shrinkRay2D c dx dy).1 ≤ 3 / 2 ∧
    0 ≤ (shrinkRay2D c dx dy).2 ∧ (shrinkRay2D c dx dy).2 ≤ 1 := by
  have hc_pos : 0 < c := by linarith
  unfold shrinkRay2D
  by_cases h1 : 2 * dx ≤ dy
  · simp only [h1, ↓reduceIte]; exact ⟨hdx0, hdx_le, hdy0, hdy_le⟩
  · push Not at h1
    by_cases h2 : 2 * dx ≤ c * dy
    · simp only [not_le.mpr h1, h2, ↓reduceIte]
      have hdy_pos : 0 < dy := by nlinarith
      simp only [hdy_pos.ne', ↓reduceIte]
      have hdx_half : dx ≤ 1 / 2 := by
        rcases hstep with hs | hs
        · exact hs
        · have : c * dy ≤ 1 := (le_div_iff₀' hc_pos).mp hs
          linarith
      refine ⟨div_nonneg (by positivity) hdy_pos.le, ?_, by linarith, by linarith⟩
      rw [div_le_iff₀ hdy_pos]; nlinarith
    · push Not at h2
      have hdy_c : c * dy ≤ 1 := by
        rcases hstep with hs | hs
        · linarith
        · exact (le_div_iff₀' hc_pos).mp hs
      by_cases h3 : 2 * dx ≤ 3 * c * dy
      · simp only [not_le.mpr h1, not_le.mpr h2, h3, ↓reduceIte]
        refine ⟨by nlinarith, by nlinarith, by nlinarith, hdy_c⟩
      · simp only [not_le.mpr h1, not_le.mpr h2, h3, ↓reduceIte]
        exact ⟨hdx0, hdx_le, by nlinarith, hdy_c⟩

lemma shrinkRay2D_not_corner {c dx dy : ℝ} (hc1 : 1 < c) (hc2 : c < 2)
    (hdx0 : 0 ≤ dx) (hdy0 : 0 ≤ dy) (hdy_lt : dy < 1) :
    ¬ ((shrinkRay2D c dx dy).1 ≤ 1 / 2 ∧ 1 ≤ (shrinkRay2D c dx dy).2) := by
  unfold shrinkRay2D
  by_cases h1 : 2 * dx ≤ dy
  · simp only [h1, ↓reduceIte]; intro h; linarith
  · push Not at h1
    by_cases h2 : 2 * dx ≤ c * dy
    · simp only [not_le.mpr h1, h2, ↓reduceIte]
      have hdy_pos : 0 < dy := by nlinarith
      simp only [hdy_pos.ne', ↓reduceIte]
      rintro ⟨hx, hy⟩
      have hmul : 2 * dx ^ 2 ≤ (1 / 2) * dy := (div_le_iff₀ hdy_pos).mp hx
      nlinarith
    · push Not at h2
      by_cases h3 : 2 * dx ≤ 3 * c * dy
      · simp only [not_le.mpr h1, not_le.mpr h2, h3, ↓reduceIte]
        rintro ⟨hx, hy⟩; nlinarith
      · simp only [not_le.mpr h1, not_le.mpr h2, h3, ↓reduceIte]
        rintro ⟨hx, hy⟩; nlinarith

lemma shrinkRay2DInv_mem_step {c dx' dy' : ℝ} (hc1 : 1 < c) (hc2 : c < 2)
    (hdx0 : 0 ≤ dx') (hdx_le : dx' ≤ 3 / 2) (hdy0 : 0 ≤ dy') (hdy_le : dy' ≤ 1) :
    0 ≤ (shrinkRay2DInv c dx' dy').1 ∧ (shrinkRay2DInv c dx' dy').1 ≤ 3 / 2 ∧
    0 ≤ (shrinkRay2DInv c dx' dy').2 ∧ (shrinkRay2DInv c dx' dy').2 ≤ 1 ∧
    ((shrinkRay2DInv c dx' dy').1 ≤ 1 / 2 ∨ (shrinkRay2DInv c dx' dy').2 ≤ 1 / c) := by
  have hc_pos : 0 < c := by linarith
  have h3c_pos : 0 < 3 - c := by linarith
  unfold shrinkRay2DInv
  by_cases h1 : 2 * dx' ≤ dy'
  · simp only [h1, ↓reduceIte]; exact ⟨hdx0, hdx_le, hdy0, hdy_le, Or.inl (by linarith)⟩
  · push Not at h1
    by_cases h2 : 2 * dx' ≤ c * dy'
    · simp only [not_le.mpr h1, h2, ↓reduceIte]
      have hdx'_pos : 0 < dx' := by linarith
      simp only [hdx'_pos.ne', ↓reduceIte]
      refine ⟨by linarith, by linarith, div_nonneg (by positivity) (by linarith), ?_, Or.inl (by linarith)⟩
      rw [div_le_iff₀ (by linarith)]; nlinarith
    · push Not at h2
      by_cases h3 : 2 * dx' ≤ 3 * dy'
      · simp only [not_le.mpr h1, not_le.mpr h2, h3, ↓reduceIte]
        have hdy_c : dy' / c ≤ 1 / c := div_le_div_of_nonneg_right hdy_le hc_pos.le
        have hdy_1 : dy' / c ≤ 1 := hdy_c.trans ((div_le_one hc_pos).mpr hc1.le)
        refine ⟨?_, ?_, div_nonneg hdy0 hc_pos.le, hdy_1, Or.inr hdy_c⟩
        · have : 0 ≤ dx' - 3 * (c - 1) / 4 * dy' := by nlinarith
          exact mul_nonneg (div_nonneg (by norm_num) h3c_pos.le) this
        · have : 2 * (dx' - 3 * (c - 1) / 4 * dy') ≤ (3 / 2) * (3 - c) := by nlinarith
          have hdiv := (div_le_iff₀ h3c_pos).mpr this
          linarith [show 2 / (3 - c) * (dx' - 3 * (c - 1) / 4 * dy') =
            2 * (dx' - 3 * (c - 1) / 4 * dy') / (3 - c) by ring]
      · simp only [not_le.mpr h1, not_le.mpr h2, h3, ↓reduceIte]
        have hdy_c : dy' / c ≤ 1 / c := div_le_div_of_nonneg_right hdy_le hc_pos.le
        exact ⟨hdx0, hdx_le, div_nonneg hdy0 hc_pos.le, hdy_c.trans ((div_le_one hc_pos).mpr hc1.le), Or.inr hdy_c⟩

lemma shrinkRay2DInv_dy_lt_one {c dx' dy' : ℝ} (hc1 : 1 < c) (hc2 : c < 2)
    (hdx0 : 0 ≤ dx') (hdy0 : 0 ≤ dy') (hdy_le : dy' ≤ 1) (hnc : ¬ (dx' ≤ 1 / 2 ∧ 1 ≤ dy')) :
    (shrinkRay2DInv c dx' dy').2 < 1 := by
  have hc_pos : 0 < c := by linarith
  unfold shrinkRay2DInv
  by_cases h1 : 2 * dx' ≤ dy'
  · simp only [h1, ↓reduceIte]
    by_contra hge; push Not at hge
    exact hnc ⟨by linarith, hge⟩
  · push Not at h1
    by_cases h2 : 2 * dx' ≤ c * dy'
    · simp only [not_le.mpr h1, h2, ↓reduceIte]
      have hdx'_pos : 0 < dx' := by linarith
      simp only [hdx'_pos.ne', ↓reduceIte]
      rw [div_lt_one (by linarith)]; nlinarith
    · push Not at h2
      by_cases h3 : 2 * dx' ≤ 3 * dy'
      · simp only [not_le.mpr h1, not_le.mpr h2, h3, ↓reduceIte]
        rw [div_lt_one hc_pos]; linarith
      · simp only [not_le.mpr h1, not_le.mpr h2, h3, ↓reduceIte]
        rw [div_lt_one hc_pos]; linarith

lemma shrinkL2Fun_bounds {ρ r s : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (hL : r ≤ 1 ∨ 1 ≤ s) :
    0 ≤ (shrinkL2Fun ρ r s).1 ∧ (shrinkL2Fun ρ r s).1 ≤ 2 ∧
    0 ≤ (shrinkL2Fun ρ r s).2 ∧ (shrinkL2Fun ρ r s).2 ≤ 2 ∧
    ((shrinkL2Fun ρ r s).1 ≤ 1 ∨ 1 ≤ (shrinkL2Fun ρ r s).2) ∧
    (r ≤ 1 / 2 → (shrinkL2Fun ρ r s).1 = r) ∧
    (1 / 2 < r → 1 / 2 < (shrinkL2Fun ρ r s).1) ∧
    (s ≤ ρ ↔ (shrinkL2Fun ρ r s).1 ≤ 1 ∧ (shrinkL2Fun ρ r s).2 ≤ 1) := by
  have hc1 : (1 : ℝ) < 2 - ρ := by linarith
  have hc2 : 2 - ρ < 2 := by linarith
  obtain ⟨ha0, ha2, ha_iff, ha_ge⟩ := shrinkAlpha_bounds hρ0 hρ1 hs0 hs2
  unfold shrinkL2Fun
  dsimp only
  by_cases hs1 : shrinkAlpha ρ s ≤ 1
  · rw [if_pos hs1]
    have hsp : s ≤ ρ := ha_iff.mpr hs1
    have hr1 : r ≤ 1 := by rcases hL with h | h; exact h; linarith
    exact ⟨hr0, hr2, ha0, ha2, Or.inl hr1, fun _ => rfl, fun h => h,
      ⟨fun _ => ⟨hr1, hs1⟩, fun _ => hsp⟩⟩
  · rw [if_neg hs1]
    by_cases hr_half : r ≤ 1 / 2
    · rw [if_pos hr_half]
      exact ⟨hr0, hr2, ha0, ha2, Or.inl (by linarith), fun _ => rfl, fun h => by linarith,
        ⟨fun h => absurd (ha_iff.mp h) hs1, fun h => absurd h.2 hs1⟩⟩
    · rw [if_neg hr_half]
      have hstep : r - 1 / 2 ≤ 1 / 2 ∨ 2 - shrinkAlpha ρ s ≤ 1 / (2 - ρ) := by
        rcases hL with h | h
        · left; linarith
        · right
          have hge := ha_ge h
          have heq : (2 : ℝ) - (1 + (1 - ρ) / (2 - ρ)) = 1 / (2 - ρ) := by
            have : (2 : ℝ) - ρ ≠ 0 := by linarith
            field_simp [this]; ring
          linarith
      obtain ⟨hqx0, hqx32, hqy0, hqy1⟩ := shrinkRay2D_mem_rect hc1 hc2 (by linarith) (by linarith)
        (by linarith) (by linarith) hstep
      have hnc := shrinkRay2D_not_corner hc1 hc2 (by linarith : 0 ≤ r - 1 / 2)
        (by linarith : 0 ≤ 2 - shrinkAlpha ρ s) (by linarith)
      have hqx_pos : 0 < (shrinkRay2D (2 - ρ) (r - 1 / 2) (2 - shrinkAlpha ρ s)).1 := by
        unfold shrinkRay2D
        by_cases h1 : 2 * (r - 1 / 2) ≤ 2 - shrinkAlpha ρ s
        · simp only [h1, ↓reduceIte]; linarith
        · push Not at h1
          by_cases h2 : 2 * (r - 1 / 2) ≤ (2 - ρ) * (2 - shrinkAlpha ρ s)
          · simp only [not_le.mpr h1, h2, ↓reduceIte]
            have hdy_pos : 0 < 2 - shrinkAlpha ρ s := by nlinarith
            simp only [hdy_pos.ne', ↓reduceIte]
            exact div_pos (by nlinarith) hdy_pos
          · by_cases h3 : 2 * (r - 1 / 2) ≤ 3 * (2 - ρ) * (2 - shrinkAlpha ρ s)
            · simp only [not_le.mpr h1, h2, h3, ↓reduceIte]; nlinarith
            · simp only [not_le.mpr h1, h2, h3, ↓reduceIte]; linarith
      refine ⟨by linarith, by linarith, by linarith, by linarith, Or.inr (by linarith),
        fun h => absurd h hr_half, fun _ => by linarith, ?_⟩
      constructor
      · intro h; exact absurd (ha_iff.mp h) hs1
      · rintro ⟨h1, h2⟩; exfalso; exact hnc ⟨by linarith, by linarith⟩

lemma shrinkL2Fun_left_inv {ρ r s : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (hL : r ≤ 1 ∨ 1 ≤ s) :
    shrinkL2InvFun ρ (shrinkL2Fun ρ r s).1 (shrinkL2Fun ρ r s).2 = (r, s) := by
  have hc1 : (1 : ℝ) < 2 - ρ := by linarith
  have hc2 : 2 - ρ < 2 := by linarith
  obtain ⟨ha0, ha2, ha_iff, _⟩ := shrinkAlpha_bounds hρ0 hρ1 hs0 hs2
  obtain ⟨_, _, _, _, _, _, hgt_half, hiff⟩ := shrinkL2Fun_bounds hρ0 hρ1 hr0 hr2 hs0 hs2 hL
  unfold shrinkL2InvFun shrinkL2Fun
  dsimp only
  by_cases hs1 : shrinkAlpha ρ s ≤ 1
  · have hsp : s ≤ ρ := ha_iff.mpr hs1
    have hr1 : r ≤ 1 := by rcases hL with h | h; exact h; linarith
    simp only [hs1, hr1, and_self, ↓reduceIte, shrinkAlpha_left_inv hρ0 hρ1]
  · simp only [hs1, ↓reduceIte]
    by_cases hr_half : r ≤ 1 / 2
    · rw [if_pos hr_half]
      have hnot : ¬ (r ≤ 1 ∧ shrinkAlpha ρ s ≤ 1) := fun h => hs1 h.2
      rw [if_neg hnot, if_pos hr_half]
      simp only [shrinkAlpha_left_inv hρ0 hρ1]
    · rw [if_neg hr_half]
      have h_eq : shrinkL2Fun ρ r s =
          (1 / 2 + (shrinkRay2D (2 - ρ) (r - 1 / 2) (2 - shrinkAlpha ρ s)).1,
            2 - (shrinkRay2D (2 - ρ) (r - 1 / 2) (2 - shrinkAlpha ρ s)).2) := by
        unfold shrinkL2Fun; dsimp only; rw [if_neg hs1, if_neg hr_half]
      rw [h_eq] at hiff hgt_half
      have hnot : ¬ (1 / 2 + (shrinkRay2D (2 - ρ) (r - 1 / 2) (2 - shrinkAlpha ρ s)).1 ≤ 1 ∧
          2 - (shrinkRay2D (2 - ρ) (r - 1 / 2) (2 - shrinkAlpha ρ s)).2 ≤ 1) := by
        intro h
        exact hs1 (ha_iff.mp (hiff.mpr h))
      have hgt : ¬ (1 / 2 + (shrinkRay2D (2 - ρ) (r - 1 / 2) (2 - shrinkAlpha ρ s)).1 ≤ 1 / 2) :=
        not_le.mpr (hgt_half (lt_of_not_ge hr_half))
      rw [if_neg hnot, if_neg hgt]
      simp only [add_sub_cancel_left, sub_sub_cancel]
      rw [shrinkRay2D_left_inv hc1 hc2 (by linarith) (by linarith)]
      simp only [add_sub_cancel, sub_sub_cancel, shrinkAlpha_left_inv hρ0 hρ1]

lemma shrinkL2Fun_right_inv {ρ r' s' : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hr0 : 0 ≤ r') (hr2 : r' ≤ 2) (hs0 : 0 ≤ s') (hs2 : s' ≤ 2) (hL : r' ≤ 1 ∨ 1 ≤ s') :
    shrinkL2Fun ρ (shrinkL2InvFun ρ r' s').1 (shrinkL2InvFun ρ r' s').2 = (r', s') := by
  have hc1 : (1 : ℝ) < 2 - ρ := by linarith
  have hc2 : 2 - ρ < 2 := by linarith
  unfold shrinkL2Fun shrinkL2InvFun
  dsimp only
  by_cases h1 : r' ≤ 1 ∧ s' ≤ 1
  · rw [if_pos h1]; dsimp only
    rw [shrinkAlpha_right_inv hρ0 hρ1, if_pos h1.2]
  · rw [if_neg h1]
    by_cases hr_half : r' ≤ 1 / 2
    · have hs1 : ¬ (s' ≤ 1) := fun hs => h1 ⟨by linarith, hs⟩
      rw [if_pos hr_half]; dsimp only
      rw [shrinkAlpha_right_inv hρ0 hρ1, if_neg hs1, if_pos hr_half]
    · rw [if_neg hr_half]; dsimp only
      rw [shrinkAlpha_right_inv hρ0 hρ1]
      have hs1_ge : 1 ≤ s' := by
        rcases hL with h | h
        · by_contra hs; exact h1 ⟨h, le_of_not_ge hs⟩
        · exact h
      have hdy_lt := shrinkRay2DInv_dy_lt_one hc1 hc2 (by linarith : 0 ≤ r' - 1 / 2)
        (by linarith : 0 ≤ 2 - s') (by linarith) (by rintro ⟨ha, hb⟩; exact h1 ⟨by linarith, by linarith⟩)
      have hns1 : ¬ (2 - (shrinkRay2DInv (2 - ρ) (r' - 1 / 2) (2 - s')).2 ≤ 1) := by linarith
      have hqx_pos : 0 < (shrinkRay2DInv (2 - ρ) (r' - 1 / 2) (2 - s')).1 := by
        have h3c_pos : 0 < 3 - (2 - ρ) := by linarith
        unfold shrinkRay2DInv
        by_cases ha : 2 * (r' - 1 / 2) ≤ 2 - s'
        · simp only [ha, ↓reduceIte]; linarith
        · push Not at ha
          by_cases hb : 2 * (r' - 1 / 2) ≤ (2 - ρ) * (2 - s')
          · simp only [not_le.mpr ha, hb, ↓reduceIte]; nlinarith
          · by_cases hc : 2 * (r' - 1 / 2) ≤ 3 * (2 - s')
            · simp only [not_le.mpr ha, hb, hc, ↓reduceIte]
              have : 0 < r' - 1 / 2 - 3 * (2 - ρ - 1) / 4 * (2 - s') := by nlinarith
              exact mul_pos (div_pos (by norm_num) h3c_pos) this
            · simp only [not_le.mpr ha, hb, hc, ↓reduceIte]; linarith
      have hnhalf : ¬ (1 / 2 + (shrinkRay2DInv (2 - ρ) (r' - 1 / 2) (2 - s')).1 ≤ 1 / 2) := by linarith
      rw [if_neg hns1, if_neg hnhalf]
      simp only [add_sub_cancel_left, sub_sub_cancel]
      rw [shrinkRay2D_right_inv hc1 hc2 (by linarith) (by linarith)]
      simp only [add_sub_cancel, sub_sub_cancel]

lemma shrinkL2InvFun_bounds {ρ r' s' : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hr0 : 0 ≤ r') (hr2 : r' ≤ 2) (hs0 : 0 ≤ s') (hs2 : s' ≤ 2) (hL : r' ≤ 1 ∨ 1 ≤ s') :
    0 ≤ (shrinkL2InvFun ρ r' s').1 ∧ (shrinkL2InvFun ρ r' s').1 ≤ 2 ∧
    0 ≤ (shrinkL2InvFun ρ r' s').2 ∧ (shrinkL2InvFun ρ r' s').2 ≤ 2 ∧
    ((shrinkL2InvFun ρ r' s').1 ≤ 1 ∨ 1 ≤ (shrinkL2InvFun ρ r' s').2) := by
  have hc1 : (1 : ℝ) < 2 - ρ := by linarith
  have hc2 : 2 - ρ < 2 := by linarith
  unfold shrinkL2InvFun
  dsimp only
  by_cases h1 : r' ≤ 1 ∧ s' ≤ 1
  · rw [if_pos h1]; dsimp only
    unfold shrinkAlphaInv; rw [if_pos h1.2]
    exact ⟨hr0, hr2, by nlinarith, by nlinarith, Or.inl h1.1⟩
  · rw [if_neg h1]
    by_cases hr_half : r' ≤ 1 / 2
    · have hs_gt1 : ¬ (s' ≤ 1) := fun hs => h1 ⟨by linarith, hs⟩
      rw [if_pos hr_half]; dsimp only
      unfold shrinkAlphaInv; rw [if_neg hs_gt1]
      exact ⟨hr0, hr2, by nlinarith, by nlinarith, Or.inl (by linarith)⟩
    · rw [if_neg hr_half]; dsimp only
      have hs1_ge : 1 ≤ s' := by
        rcases hL with h | h
        · by_contra hs; exact h1 ⟨h, le_of_not_ge hs⟩
        · exact h
      obtain ⟨hx0, hx32, hy0, hy1, hstep⟩ :=
        shrinkRay2DInv_mem_step (dx' := r' - 1 / 2) (dy' := 2 - s') hc1 hc2
          (by linarith) (by linarith) (by linarith) (by linarith)
      have hdy_lt := shrinkRay2DInv_dy_lt_one (dx' := r' - 1 / 2) (dy' := 2 - s') hc1 hc2
        (by linarith) (by linarith) (by linarith) (by rintro ⟨ha, hb⟩; exact h1 ⟨by linarith, by linarith⟩)
      have hng : ¬ (2 - (shrinkRay2DInv (2 - ρ) (r' - 1 / 2) (2 - s')).2 ≤ 1) := by linarith
      unfold shrinkAlphaInv; rw [if_neg hng]
      refine ⟨by linarith, by linarith, by nlinarith, by nlinarith, ?_⟩
      rcases hstep with ha | hb
      · left; linarith
      · right
        have hmul : (2 - ρ) * (shrinkRay2DInv (2 - ρ) (r' - 1 / 2) (2 - s')).2 ≤ 1 :=
          (le_div_iff₀' (by linarith : (0 : ℝ) < 2 - ρ)).mp hb
        nlinarith

lemma continuousOn_shrinkAlpha {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    Continuous (shrinkAlpha ρ) := by
  have hcl1 : IsClosed {s : ℝ | s ≤ ρ} := isClosed_le continuous_id continuous_const
  have hcl2 : IsClosed {s : ℝ | ρ ≤ s} := isClosed_le continuous_const continuous_id
  have hcov : {s : ℝ | s ≤ ρ} ∪ {s : ℝ | ρ ≤ s} = Set.univ := by
    ext s; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact le_total _ _
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hcl1 hcl2
  · exact (continuous_id.div_const ρ).continuousOn.congr fun s hs => by change s ≤ ρ at hs; simp [shrinkAlpha, hs]
  · refine (continuous_const (y := (1 : ℝ)).add
        ((continuous_id.sub (continuous_const (y := ρ))).div_const (2 - ρ))).continuousOn.congr fun s hs => ?_
    change ρ ≤ s at hs; unfold shrinkAlpha
    split_ifs with hle
    · have heq : s = ρ := le_antisymm hle hs
      change s / ρ = 1 + (s - ρ) / (2 - ρ)
      rw [heq, sub_self, zero_div, add_zero, div_self hρ0.ne']
    · rfl

lemma continuousOn_shrinkL2Fun {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    ContinuousOn (fun q : ℝ × ℝ => shrinkL2Fun ρ q.1 q.2)
      {q | 0 ≤ q.1 ∧ q.1 ≤ 2 ∧ 0 ≤ q.2 ∧ q.2 ≤ 2 ∧ (q.1 ≤ 1 ∨ 1 ≤ q.2)} := by
  have hc1 : (1 : ℝ) < 2 - ρ := by linarith
  have hc2 : 2 - ρ < 2 := by linarith
  have hα := continuousOn_shrinkAlpha hρ0 hρ1
  let D : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ q.1 ≤ 2 ∧ 0 ≤ q.2 ∧ q.2 ≤ 2 ∧ (q.1 ≤ 1 ∨ 1 ≤ q.2)}
  let D1 : Set (ℝ × ℝ) := {q | q ∈ D ∧ shrinkAlpha ρ q.2 ≤ 1}
  let D2 : Set (ℝ × ℝ) := {q | q ∈ D ∧ 1 ≤ shrinkAlpha ρ q.2 ∧ q.1 ≤ 1 / 2}
  let D3 : Set (ℝ × ℝ) := {q | q ∈ D ∧ 1 ≤ shrinkAlpha ρ q.2 ∧ 1 / 2 ≤ q.1}
  have hD_cl : IsClosed D := by
    have h1 : IsClosed {q : ℝ × ℝ | 0 ≤ q.1} := isClosed_le continuous_const continuous_fst
    have h2 : IsClosed {q : ℝ × ℝ | q.1 ≤ 2} := isClosed_le continuous_fst continuous_const
    have h3 : IsClosed {q : ℝ × ℝ | 0 ≤ q.2} := isClosed_le continuous_const continuous_snd
    have h4 : IsClosed {q : ℝ × ℝ | q.2 ≤ 2} := isClosed_le continuous_snd continuous_const
    have h5 : IsClosed {q : ℝ × ℝ | q.1 ≤ 1} := isClosed_le continuous_fst continuous_const
    have h6 : IsClosed {q : ℝ × ℝ | 1 ≤ q.2} := isClosed_le continuous_const continuous_snd
    have heq : D = ({q : ℝ × ℝ | 0 ≤ q.1} ∩ {q | q.1 ≤ 2}) ∩
        (({q | 0 ≤ q.2} ∩ {q | q.2 ≤ 2}) ∩ ({q | q.1 ≤ 1} ∪ {q | 1 ≤ q.2})) := by
      ext q; simp [D, and_assoc]
    rw [heq]; exact (h1.inter h2).inter ((h3.inter h4).inter (h5.union h6))
  have hD1_cl : IsClosed D1 := hD_cl.inter (isClosed_le (hα.comp continuous_snd) continuous_const)
  have hD2_cl : IsClosed D2 := hD_cl.inter
    ((isClosed_le continuous_const (hα.comp continuous_snd)).inter (isClosed_le continuous_fst continuous_const))
  have hD3_cl : IsClosed D3 := hD_cl.inter
    ((isClosed_le continuous_const (hα.comp continuous_snd)).inter (isClosed_le continuous_const continuous_fst))
  have hcov : D = D1 ∪ (D2 ∪ D3) := by
    ext q; simp only [D, D1, D2, D3, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hq
      by_cases h1 : shrinkAlpha ρ q.2 ≤ 1
      · exact Or.inl ⟨hq, h1⟩
      · by_cases h2 : q.1 ≤ 1 / 2
        · exact Or.inr (Or.inl ⟨hq, le_of_not_ge h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hq, le_of_not_ge h1, le_of_not_ge h2⟩)
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  change ContinuousOn _ D
  rw [hcov]
  refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ hD2_cl hD3_cl)
    hD1_cl (hD2_cl.union hD3_cl)
  · exact (continuous_fst.prodMk (hα.comp continuous_snd)).continuousOn.congr fun q hq => by
      simp [shrinkL2Fun, hq.2]
  · exact (continuous_fst.prodMk (hα.comp continuous_snd)).continuousOn.congr fun q hq => by
      unfold shrinkL2Fun; dsimp only; split_ifs with h1 h2
      · rfl
      · rfl
      · exact absurd hq.2.2 h2
  · have hray := continuousOn_shrinkRay2D hc1 hc2
    have hcomp : ContinuousOn (fun q : ℝ × ℝ =>
        let r := shrinkRay2D (2 - ρ) (q.1 - 1 / 2) (2 - shrinkAlpha ρ q.2)
        (1 / 2 + r.1, 2 - r.2)) D3 := by
      have harg : ContinuousOn (fun q : ℝ × ℝ => (q.1 - 1 / 2, 2 - shrinkAlpha ρ q.2)) D3 :=
        ((continuous_fst.sub continuous_const).prodMk
          (continuous_const.sub (hα.comp continuous_snd))).continuousOn
      have hsub : MapsTo (fun q : ℝ × ℝ => (q.1 - 1 / 2, 2 - shrinkAlpha ρ q.2)) D3
          {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} := by
        intro q hq
        have ha := (shrinkAlpha_bounds hρ0 hρ1 hq.1.2.2.1 hq.1.2.2.2.1).2.1
        exact ⟨by linarith [hq.2.2], by linarith⟩
      exact ((continuous_const.add continuous_fst).prodMk
        (continuous_const.sub continuous_snd)).continuousOn.comp (hray.comp harg hsub) (mapsTo_univ _ _)
    refine hcomp.congr fun q hq => ?_
    unfold shrinkL2Fun; dsimp only
    by_cases hs1 : shrinkAlpha ρ q.2 ≤ 1
    · have heq : shrinkAlpha ρ q.2 = 1 := le_antisymm hs1 hq.2.1
      have hqp : q.2 ≤ ρ := (shrinkAlpha_bounds hρ0 hρ1 hq.1.2.2.1 hq.1.2.2.2.1).2.2.1.mpr hs1
      have hr1 : q.1 ≤ 1 := by rcases hq.1.2.2.2.2 with h | h; exact h; linarith
      rw [if_pos hs1, heq]
      unfold shrinkRay2D
      have h2dx : 2 * (q.1 - 1 / 2) ≤ (2 : ℝ) - 1 := by linarith
      rw [if_pos h2dx]; apply Prod.ext <;> dsimp only <;> ring
    · by_cases hr : q.1 ≤ 1 / 2
      · have heq : q.1 = 1 / 2 := le_antisymm hr hq.2.2
        rw [if_neg hs1, if_pos hr, heq]
        unfold shrinkRay2D
        have ha := (shrinkAlpha_bounds hρ0 hρ1 hq.1.2.2.1 hq.1.2.2.2.1).2.1
        have h2dx : 2 * ((1 / 2 : ℝ) - 1 / 2) ≤ 2 - shrinkAlpha ρ q.2 := by linarith
        rw [if_pos h2dx]; apply Prod.ext <;> dsimp only <;> ring
      · rw [if_neg hs1, if_neg hr]

/-- **Explicit Singularity-Free 5D Tube-Shrinking Homeomorphism (`shrinkL5 ρ hρ0 hρ1 : L5 ≃ₜ L5`)**:
Fixes the outer wall `{‖x‖ = 2}` and top face `{‖y‖ = 2}` pointwise, maps `{‖x‖ ≤ 1, ‖y‖ ≤ ρ}`
onto `{‖x‖ ≤ 1, ‖y‖ ≤ 1}` (`L5H3`), and sends `tubeToL5Bot (θ, ρ • w)` (`‖w‖ ≤ 1`) to `tubeToL5Bot (θ, w)`! -/
def shrinkL5 (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) : L5 ≃ₜ L5 := by
  have hnorm_fwd : ∀ p : L5,
      ‖(shrinkL5Fun ρ p.1).1‖ = (shrinkL2Fun ρ ‖p.1.1‖ ‖p.1.2‖).1 ∧
      ‖(shrinkL5Fun ρ p.1).2‖ = (shrinkL2Fun ρ ‖p.1.1‖ ‖p.1.2‖).2 := fun p => by
    obtain ⟨hr0, _, hs0, _, _, hle_half, _, _⟩ :=
      shrinkL2Fun_bounds hρ0 hρ1 (norm_nonneg p.1.1) p.2.1 (norm_nonneg p.1.2) p.2.2.1 p.2.2.2
    unfold shrinkL5Fun; dsimp only
    constructor
    · split_ifs with h
      · exact (hle_half h).symm
      · have hpos : 0 < ‖p.1.1‖ := by linarith
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr0 hpos.le), div_mul_cancel₀ _ hpos.ne']
    · split_ifs with h
      · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ0, inv_mul_eq_div]
        have hs1 : shrinkAlpha ρ ‖p.1.2‖ ≤ 1 :=
          (shrinkAlpha_bounds hρ0 hρ1 (norm_nonneg p.1.2) p.2.2.1).2.2.1.mp h
        unfold shrinkL2Fun; dsimp only; rw [if_pos hs1]; unfold shrinkAlpha; rw [if_pos h]
      · have hpos : 0 < ‖p.1.2‖ := by linarith
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs0 hpos.le), div_mul_cancel₀ _ hpos.ne']
  have hfwd_mem : ∀ p : L5, shrinkL5Fun ρ p.1 ∈ L5 := fun p => by
    obtain ⟨_, hr2, _, hs2, hL, _, _, _⟩ :=
      shrinkL2Fun_bounds hρ0 hρ1 (norm_nonneg p.1.1) p.2.1 (norm_nonneg p.1.2) p.2.2.1 p.2.2.2
    obtain ⟨h1, h2⟩ := hnorm_fwd p
    exact ⟨h1.trans_le hr2, h2.trans_le hs2, by rwa [h1, h2]⟩
  have hnorm_bwd : ∀ p : L5,
      ‖(shrinkL5InvFun ρ p.1).1‖ = (shrinkL2InvFun ρ ‖p.1.1‖ ‖p.1.2‖).1 ∧
      ‖(shrinkL5InvFun ρ p.1).2‖ = (shrinkL2InvFun ρ ‖p.1.1‖ ‖p.1.2‖).2 := fun p => by
    obtain ⟨hr0, _, hs0, _, _⟩ :=
      shrinkL2InvFun_bounds hρ0 hρ1 (norm_nonneg p.1.1) p.2.1 (norm_nonneg p.1.2) p.2.2.1 p.2.2.2
    unfold shrinkL5InvFun; dsimp only
    constructor
    · split_ifs with h
      · unfold shrinkL2InvFun; dsimp only; split_ifs <;> rfl
      · have hpos : 0 < ‖p.1.1‖ := by linarith
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr0 hpos.le), div_mul_cancel₀ _ hpos.ne']
    · split_ifs with h
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
        unfold shrinkL2InvFun; dsimp only; rw [if_pos h]; dsimp only
        unfold shrinkAlphaInv; rw [if_pos h.2]
      · have hpos : 0 < ‖p.1.2‖ := by
          rcases p.2.2.2 with h1 | h2
          · by_contra hle; exact h ⟨h1, by linarith⟩
          · linarith
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs0 hpos.le), div_mul_cancel₀ _ hpos.ne']
  have hbwd_mem : ∀ p : L5, shrinkL5InvFun ρ p.1 ∈ L5 := fun p => by
    obtain ⟨_, hr2, _, hs2, hL⟩ :=
      shrinkL2InvFun_bounds hρ0 hρ1 (norm_nonneg p.1.1) p.2.1 (norm_nonneg p.1.2) p.2.2.1 p.2.2.2
    obtain ⟨h1, h2⟩ := hnorm_bwd p
    exact ⟨h1.trans_le hr2, h2.trans_le hs2, by rwa [h1, h2]⟩
  let fwd : L5 → L5 := fun p => ⟨shrinkL5Fun ρ p.1, hfwd_mem p⟩
  let bwd : L5 → L5 := fun p => ⟨shrinkL5InvFun ρ p.1, hbwd_mem p⟩
  have hleft : Function.LeftInverse bwd fwd := fun p => by
    apply Subtype.ext
    obtain ⟨h1, h2⟩ := hnorm_fwd p
    have hinv := shrinkL2Fun_left_inv hρ0 hρ1 (norm_nonneg p.1.1) p.2.1 (norm_nonneg p.1.2) p.2.2.1 p.2.2.2
    obtain ⟨_, _, _, _, _, hle_half, hgt_half, hiff⟩ :=
      shrinkL2Fun_bounds hρ0 hρ1 (norm_nonneg p.1.1) p.2.1 (norm_nonneg p.1.2) p.2.2.1 p.2.2.2
    apply Prod.ext
    · change (shrinkL5InvFun ρ (shrinkL5Fun ρ p.1)).1 = p.1.1
      unfold shrinkL5InvFun; dsimp only; rw [h1, h2, hinv]
      by_cases hx : ‖p.1.1‖ ≤ 1 / 2
      · have hx' : (shrinkL2Fun ρ ‖p.1.1‖ ‖p.1.2‖).1 ≤ 1 / 2 := by rw [hle_half hx]; exact hx
        simp only [hx', ↓reduceIte, shrinkL5Fun, hx]
      · have hx' : ¬ ((shrinkL2Fun ρ ‖p.1.1‖ ‖p.1.2‖).1 ≤ 1 / 2) := not_le.mpr (hgt_half (lt_of_not_ge hx))
        have hpos1 : 0 < ‖p.1.1‖ := by linarith
        have hpos2 : 0 < (shrinkL2Fun ρ ‖p.1.1‖ ‖p.1.2‖).1 := by linarith [hgt_half (lt_of_not_ge hx)]
        simp only [hx', ↓reduceIte, shrinkL5Fun, hx, smul_smul]
        rw [show ‖p.1.1‖ / (shrinkL2Fun ρ ‖p.1.1‖ ‖p.1.2‖).1 *
            ((shrinkL2Fun ρ ‖p.1.1‖ ‖p.1.2‖).1 / ‖p.1.1‖) = 1 by field_simp [hpos1.ne', hpos2.ne'], one_smul]
    · change (shrinkL5InvFun ρ (shrinkL5Fun ρ p.1)).2 = p.1.2
      unfold shrinkL5InvFun; dsimp only; rw [h1, h2, hinv]
      by_cases hy : ‖p.1.2‖ ≤ ρ
      · have hy' : (shrinkL2Fun ρ ‖p.1.1‖ ‖p.1.2‖).1 ≤ 1 ∧ (shrinkL2Fun ρ ‖p.1.1‖ ‖p.1.2‖).2 ≤ 1 := hiff.mp hy
        rw [if_pos hy']; unfold shrinkL5Fun; dsimp only; rw [if_pos hy, smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul]
      · have hy' : ¬ ((shrinkL2Fun ρ ‖p.1.1‖ ‖p.1.2‖).1 ≤ 1 ∧ (shrinkL2Fun ρ ‖p.1.1‖ ‖p.1.2‖).2 ≤ 1) :=
          fun h => hy (hiff.mpr h)
        have hpos1 : 0 < ‖p.1.2‖ := by linarith
        have hpos2 : 0 < (shrinkL2Fun ρ ‖p.1.1‖ ‖p.1.2‖).2 := by
          have := hfwd_mem p; rcases this.2.2 with h1' | h2'
          · rw [h1] at h1'; by_contra hle; exact hy' ⟨h1', by linarith⟩
          · rw [h2] at h2'; linarith
        rw [if_neg hy']; unfold shrinkL5Fun; dsimp only; rw [if_neg hy, smul_smul]
        rw [show ‖p.1.2‖ / (shrinkL2Fun ρ ‖p.1.1‖ ‖p.1.2‖).2 *
            ((shrinkL2Fun ρ ‖p.1.1‖ ‖p.1.2‖).2 / ‖p.1.2‖) = 1 by field_simp [hpos1.ne', hpos2.ne'], one_smul]
  have hright : Function.RightInverse bwd fwd := fun p => by
    apply Subtype.ext
    obtain ⟨h1, h2⟩ := hnorm_bwd p
    have hinv := shrinkL2Fun_right_inv hρ0 hρ1 (norm_nonneg p.1.1) p.2.1 (norm_nonneg p.1.2) p.2.2.1 p.2.2.2
    obtain ⟨hr0', hr2', hs0', hs2', hL'⟩ :=
      shrinkL2InvFun_bounds hρ0 hρ1 (norm_nonneg p.1.1) p.2.1 (norm_nonneg p.1.2) p.2.2.1 p.2.2.2
    obtain ⟨_, _, _, _, _, _, _, hiff⟩ := shrinkL2Fun_bounds hρ0 hρ1 hr0' hr2' hs0' hs2' hL'
    rw [hinv] at hiff
    apply Prod.ext
    · change (shrinkL5Fun ρ (shrinkL5InvFun ρ p.1)).1 = p.1.1
      unfold shrinkL5Fun; dsimp only; rw [h1, h2, hinv]
      by_cases hx : ‖p.1.1‖ ≤ 1 / 2
      · have hx' : (shrinkL2InvFun ρ ‖p.1.1‖ ‖p.1.2‖).1 ≤ 1 / 2 := by
          unfold shrinkL2InvFun; dsimp only; split_ifs <;> exact hx
        rw [if_pos hx']; unfold shrinkL5InvFun; dsimp only; rw [if_pos hx]
      · have hx' : ¬ ((shrinkL2InvFun ρ ‖p.1.1‖ ‖p.1.2‖).1 ≤ 1 / 2) := by
          intro hle
          have hfx := (shrinkL2Fun_bounds hρ0 hρ1 hr0' hr2' hs0' hs2' hL').2.2.2.2.2.1 hle
          rw [hinv] at hfx; dsimp only at hfx; rw [← hfx] at hle; exact hx hle
        have hpos1 : 0 < ‖p.1.1‖ := by linarith
        have hpos2 : 0 < (shrinkL2InvFun ρ ‖p.1.1‖ ‖p.1.2‖).1 := by linarith
        rw [if_neg hx']; unfold shrinkL5InvFun; dsimp only; rw [if_neg hx, smul_smul]
        rw [show ‖p.1.1‖ / (shrinkL2InvFun ρ ‖p.1.1‖ ‖p.1.2‖).1 *
            ((shrinkL2InvFun ρ ‖p.1.1‖ ‖p.1.2‖).1 / ‖p.1.1‖) = 1 by field_simp [hpos1.ne', hpos2.ne'], one_smul]
    · change (shrinkL5Fun ρ (shrinkL5InvFun ρ p.1)).2 = p.1.2
      unfold shrinkL5Fun; dsimp only; rw [h1, h2, hinv]
      by_cases hy : ‖p.1.1‖ ≤ 1 ∧ ‖p.1.2‖ ≤ 1
      · have hy' : (shrinkL2InvFun ρ ‖p.1.1‖ ‖p.1.2‖).2 ≤ ρ := hiff.mpr hy
        rw [if_pos hy']; unfold shrinkL5InvFun; dsimp only; rw [if_pos hy, smul_smul, inv_mul_cancel₀ hρ0.ne', one_smul]
      · have hy' : ¬ ((shrinkL2InvFun ρ ‖p.1.1‖ ‖p.1.2‖).2 ≤ ρ) := fun h => hy (hiff.mp h)
        have hpos1 : 0 < ‖p.1.2‖ := by
          rcases p.2.2.2 with h1' | h2'
          · by_contra hle; exact hy ⟨h1', by linarith⟩
          · linarith
        have hpos2 : 0 < (shrinkL2InvFun ρ ‖p.1.1‖ ‖p.1.2‖).2 := by linarith
        rw [if_neg hy']; unfold shrinkL5InvFun; dsimp only; rw [if_neg hy, smul_smul]
        rw [show ‖p.1.2‖ / (shrinkL2InvFun ρ ‖p.1.1‖ ‖p.1.2‖).2 *
            ((shrinkL2InvFun ρ ‖p.1.1‖ ‖p.1.2‖).2 / ‖p.1.2‖) = 1 by field_simp [hpos1.ne', hpos2.ne'], one_smul]
  have hcont_fwd : Continuous fwd := by
    apply Continuous.subtype_mk
    have hL2 := continuousOn_shrinkL2Fun hρ0 hρ1
    have hL2_c : Continuous (fun p : L5 => shrinkL2Fun ρ ‖p.1.1‖ ‖p.1.2‖) :=
      hL2.comp_continuous ((continuous_fst.comp continuous_subtype_val).norm.prodMk
        (continuous_snd.comp continuous_subtype_val).norm) fun p =>
          ⟨norm_nonneg _, p.2.1, norm_nonneg _, p.2.2.1, p.2.2.2⟩
    have hx_c : Continuous (fun p : L5 => (shrinkL5Fun ρ p.1).1) := by
      let S1 : Set L5 := {p | ‖p.1.1‖ ≤ 1 / 2}
      let S2 : Set L5 := {p | 1 / 2 ≤ ‖p.1.1‖}
      have hcl1 : IsClosed S1 := isClosed_le (continuous_fst.comp continuous_subtype_val).norm continuous_const
      have hcl2 : IsClosed S2 := isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val).norm
      have hcov : S1 ∪ S2 = Set.univ := by ext p; simp [S1, S2]; exact le_total _ _
      rw [← continuousOn_univ, ← hcov]
      refine ContinuousOn.union_of_isClosed ?_ ?_ hcl1 hcl2
      · exact (continuous_fst.comp continuous_subtype_val : Continuous fun p : L5 => p.1.1).continuousOn.congr fun p hp => by
          change ‖p.1.1‖ ≤ 1 / 2 at hp; unfold shrinkL5Fun; dsimp only; rw [if_pos hp]; rfl
      · have hS2 : ContinuousOn (fun p : L5 => ((shrinkL2Fun ρ ‖p.1.1‖ ‖p.1.2‖).1 / ‖p.1.1‖) • p.1.1) S2 :=
          (((continuous_fst.comp hL2_c).continuousOn.div
            (continuous_fst.comp continuous_subtype_val).norm.continuousOn
            fun p hp => by
              change (1 / 2 : ℝ) ≤ ‖p.1.1‖ at hp
              change ‖p.1.1‖ ≠ 0; linarith).smul
            (continuous_fst.comp continuous_subtype_val).continuousOn)
        refine hS2.congr fun p hp => ?_
        change (1 / 2 : ℝ) ≤ ‖p.1.1‖ at hp
        unfold shrinkL5Fun; dsimp only
        split_ifs with hle
        · have heq : ‖p.1.1‖ = 1 / 2 := le_antisymm hle hp
          have h1 := (shrinkL2Fun_bounds hρ0 hρ1 (norm_nonneg p.1.1) p.2.1 (norm_nonneg p.1.2) p.2.2.1 p.2.2.2).2.2.2.2.2.1 hle
          rw [h1, div_self (by linarith), one_smul]
        · rfl
    have hy_c : Continuous (fun p : L5 => (shrinkL5Fun ρ p.1).2) := by
      let S1 : Set L5 := {p | ‖p.1.2‖ ≤ ρ}
      let S2 : Set L5 := {p | ρ ≤ ‖p.1.2‖}
      have hcl1 : IsClosed S1 := isClosed_le (continuous_snd.comp continuous_subtype_val).norm continuous_const
      have hcl2 : IsClosed S2 := isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val).norm
      have hcov : S1 ∪ S2 = Set.univ := by ext p; simp [S1, S2]; exact le_total _ _
      rw [← continuousOn_univ, ← hcov]
      refine ContinuousOn.union_of_isClosed ?_ ?_ hcl1 hcl2
      · exact ((continuous_const (y := ρ⁻¹)).smul (continuous_snd.comp continuous_subtype_val) :
            Continuous fun p : L5 => ρ⁻¹ • p.1.2).continuousOn.congr fun p hp => by
          change ‖p.1.2‖ ≤ ρ at hp; unfold shrinkL5Fun; dsimp only; rw [if_pos hp]; rfl
      · have hS2 : ContinuousOn (fun p : L5 => ((shrinkL2Fun ρ ‖p.1.1‖ ‖p.1.2‖).2 / ‖p.1.2‖) • p.1.2) S2 :=
          (((continuous_snd.comp hL2_c).continuousOn.div
            (continuous_snd.comp continuous_subtype_val).norm.continuousOn
            fun p hp => by
              change ρ ≤ ‖p.1.2‖ at hp
              change ‖p.1.2‖ ≠ 0; linarith).smul
            (continuous_snd.comp continuous_subtype_val).continuousOn)
        refine hS2.congr fun p hp => ?_
        change ρ ≤ ‖p.1.2‖ at hp
        unfold shrinkL5Fun; dsimp only
        split_ifs with hle
        · have heq : ‖p.1.2‖ = ρ := le_antisymm hle hp
          have hs1 : shrinkAlpha ρ ‖p.1.2‖ = 1 := by unfold shrinkAlpha; rw [if_pos hle, heq, div_self hρ0.ne']
          have hval : (shrinkL2Fun ρ ‖p.1.1‖ ‖p.1.2‖).2 = 1 := by unfold shrinkL2Fun; dsimp only; rw [hs1, if_pos le_rfl]
          rw [hval, heq, one_div]
        · rfl
    exact hx_c.prodMk hy_c
  haveI : CompactSpace L5 := isCompact_iff_compactSpace.mp isCompact_L5
  exact Continuous.homeoOfEquivCompactToT2 (f := ⟨fwd, bwd, hleft, hright⟩) hcont_fwd

lemma shrinkL5_fixes_outer {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (p : L5) (hx : ‖p.1.1‖ = 2) :
    (shrinkL5 ρ hρ0 hρ1 p).1 = p.1 := by
  have hy1 : 1 ≤ ‖p.1.2‖ := by rcases p.2.2.2 with h | h; linarith; exact h
  have h2ρ : (2 : ℝ) - ρ ≠ 0 := by linarith
  have hs_val : shrinkAlpha ρ ‖p.1.2‖ = 1 + (‖p.1.2‖ - ρ) / (2 - ρ) := by
    simp [shrinkAlpha, show ¬ (‖p.1.2‖ ≤ ρ) by linarith]
  have hs_gt1 : ¬ (shrinkAlpha ρ ‖p.1.2‖ ≤ 1) := by
    rw [hs_val]; have : 0 < (‖p.1.2‖ - ρ) / (2 - ρ) := div_pos (by linarith) (by linarith); linarith
  have hdy : (2 - ρ) * (2 - shrinkAlpha ρ ‖p.1.2‖) = 2 - ‖p.1.2‖ := by
    rw [hs_val]; field_simp [h2ρ]; ring
  have hL2 : shrinkL2Fun ρ ‖p.1.1‖ ‖p.1.2‖ = (2, ‖p.1.2‖) := by
    unfold shrinkL2Fun; dsimp only
    rw [if_neg hs_gt1, if_neg (show ¬ (‖p.1.1‖ ≤ 1 / 2) by linarith), hx]
    unfold shrinkRay2D
    have h1 : ¬ (2 * ((2 : ℝ) - 1 / 2) ≤ 2 - shrinkAlpha ρ ‖p.1.2‖) := by linarith [hs_gt1]
    have h2 : ¬ (2 * ((2 : ℝ) - 1 / 2) ≤ (2 - ρ) * (2 - shrinkAlpha ρ ‖p.1.2‖)) := by linarith [hdy, hy1]
    have h3 : (2 - ρ) * (2 - shrinkAlpha ρ ‖p.1.2‖) ≤ 1 := by linarith [hdy, hy1]
    have h3' : 2 * ((2 : ℝ) - 1 / 2) ≤ 3 * (2 - ρ) * (2 - shrinkAlpha ρ ‖p.1.2‖) →
        (2 - ρ) * (2 - shrinkAlpha ρ ‖p.1.2‖) = 1 := fun h => by linarith
    by_cases h3c : 2 * ((2 : ℝ) - 1 / 2) ≤ 3 * (2 - ρ) * (2 - shrinkAlpha ρ ‖p.1.2‖)
    · rw [if_neg h1, if_neg h2, if_pos h3c]
      have hdy1 : (2 - ρ) * (2 - shrinkAlpha ρ ‖p.1.2‖) = 1 := h3' h3c
      apply Prod.ext <;> dsimp only
      · have : 3 * (2 - ρ) * (2 - ρ - 1) / 4 * (2 - shrinkAlpha ρ ‖p.1.2‖) =
            3 * (2 - ρ - 1) / 4 * ((2 - ρ) * (2 - shrinkAlpha ρ ‖p.1.2‖)) := by ring
        rw [this, hdy1]; ring
      · linarith
    · rw [if_neg h1, if_neg h2, if_neg h3c]
      apply Prod.ext <;> dsimp only <;> linarith
  change shrinkL5Fun ρ p.1 = p.1
  unfold shrinkL5Fun; dsimp only; rw [hL2]
  rw [if_neg (show ¬ (‖p.1.1‖ ≤ 1 / 2) by linarith), if_neg (show ¬ (‖p.1.2‖ ≤ ρ) by linarith)]
  dsimp only; rw [hx, div_self (by norm_num : (2 : ℝ) ≠ 0), div_self (by linarith : ‖p.1.2‖ ≠ 0), one_smul, one_smul]

lemma shrinkL5_fixes_top {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (p : L5) (hy : ‖p.1.2‖ = 2) :
    (shrinkL5 ρ hρ0 hρ1 p).1 = p.1 := by
  have hs_val : shrinkAlpha ρ ‖p.1.2‖ = 2 := by
    rw [hy]; unfold shrinkAlpha; simp only [show ¬ ((2 : ℝ) ≤ ρ) by linarith, ↓reduceIte]
    rw [div_self (by linarith : (2 : ℝ) - ρ ≠ 0)]; norm_num
  have hL2 : shrinkL2Fun ρ ‖p.1.1‖ ‖p.1.2‖ = (‖p.1.1‖, 2) := by
    unfold shrinkL2Fun; dsimp only; rw [hs_val]
    simp only [show ¬ ((2 : ℝ) ≤ 1) by norm_num, ↓reduceIte]
    split_ifs with hr
    · rfl
    · unfold shrinkRay2D
      have h1 : ¬ (2 * (‖p.1.1‖ - 1 / 2) ≤ (2 : ℝ) - 2) := by linarith
      have h2 : ¬ (2 * (‖p.1.1‖ - 1 / 2) ≤ (2 - ρ) * ((2 : ℝ) - 2)) := by linarith
      have h3 : ¬ (2 * (‖p.1.1‖ - 1 / 2) ≤ 3 * (2 - ρ) * ((2 : ℝ) - 2)) := by linarith
      simp only [h1, h2, h3, ↓reduceIte]; apply Prod.ext <;> ring
  change shrinkL5Fun ρ p.1 = p.1
  unfold shrinkL5Fun; dsimp only; rw [hL2, if_neg (show ¬ (‖p.1.2‖ ≤ ρ) by linarith)]
  dsimp only; rw [hy, div_self (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  split_ifs with hx
  · rfl
  · rw [div_self (by linarith : ‖p.1.1‖ ≠ 0), one_smul]

lemma shrinkL5_on_shrunk_H3 {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (p : L5)
    (hy : ‖p.1.2‖ ≤ ρ) :
    (shrinkL5 ρ hρ0 hρ1 p).1 = (p.1.1, ρ⁻¹ • p.1.2) := by
  have hs1 : shrinkAlpha ρ ‖p.1.2‖ ≤ 1 :=
    (shrinkAlpha_bounds hρ0 hρ1 (norm_nonneg p.1.2) p.2.2.1).2.2.1.mp hy
  change shrinkL5Fun ρ p.1 = (p.1.1, ρ⁻¹ • p.1.2)
  unfold shrinkL5Fun; dsimp only
  simp only [shrinkL2Fun, hs1, hy, ↓reduceIte]
  split_ifs with hx
  · rfl
  · rw [div_self (by linarith : ‖p.1.1‖ ≠ 0), one_smul]

lemma shrinkL5_mem_H3_iff {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (p : L5) :
    (‖(shrinkL5 ρ hρ0 hρ1 p).1.1‖ ≤ 1 ∧ ‖(shrinkL5 ρ hρ0 hρ1 p).1.2‖ ≤ 1) ↔ ‖p.1.2‖ ≤ ρ := by
  obtain ⟨_, _, _, _, _, hle_half, _, hiff⟩ :=
    shrinkL2Fun_bounds hρ0 hρ1 (norm_nonneg p.1.1) p.2.1 (norm_nonneg p.1.2) p.2.2.1 p.2.2.2
  have hn1 : ‖(shrinkL5 ρ hρ0 hρ1 p).1.1‖ = (shrinkL2Fun ρ ‖p.1.1‖ ‖p.1.2‖).1 := by
    change ‖(shrinkL5Fun ρ p.1).1‖ = _
    unfold shrinkL5Fun; dsimp only
    split_ifs with h
    · exact (hle_half h).symm
    · have hpos : 0 < ‖p.1.1‖ := by linarith
      have hr0 := (shrinkL2Fun_bounds hρ0 hρ1 (norm_nonneg p.1.1) p.2.1 (norm_nonneg p.1.2) p.2.2.1 p.2.2.2).1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr0 hpos.le), div_mul_cancel₀ _ hpos.ne']
  have hn2 : ‖(shrinkL5 ρ hρ0 hρ1 p).1.2‖ = (shrinkL2Fun ρ ‖p.1.1‖ ‖p.1.2‖).2 := by
    change ‖(shrinkL5Fun ρ p.1).2‖ = _
    unfold shrinkL5Fun; dsimp only
    split_ifs with h
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ0, inv_mul_eq_div]
      have hs1 := (shrinkAlpha_bounds hρ0 hρ1 (norm_nonneg p.1.2) p.2.2.1).2.2.1.mp h
      unfold shrinkL2Fun; dsimp only; rw [if_pos hs1]; unfold shrinkAlpha; rw [if_pos h]
    · have hpos : 0 < ‖p.1.2‖ := by linarith
      have hs0 := (shrinkL2Fun_bounds hρ0 hρ1 (norm_nonneg p.1.1) p.2.1 (norm_nonneg p.1.2) p.2.2.1 p.2.2.2).2.2.1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs0 hpos.le), div_mul_cancel₀ _ hpos.ne']
  rw [hn1, hn2]; exact hiff.symm

lemma shrinkL5_maps_L5Bot_iff {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (p : L5) :
    (shrinkL5 ρ hρ0 hρ1 p).1 ∈ L5Bot ↔ p.1 ∈ L5Bot := by
  have h1 : ∀ q : L5, q.1 ∈ L5Bot → (shrinkL5 ρ hρ0 hρ1 q).1 ∈ L5Bot := by
    intro q hq
    refine ⟨(shrinkL5 ρ hρ0 hρ1 q).2, ?_⟩
    by_cases hy : ‖q.1.2‖ ≤ ρ
    · rw [shrinkL5_on_shrunk_H3 hρ0 hρ1 q hy]
      rcases hq.2 with ⟨h1', _⟩ | ⟨_, h2'⟩
      · left; refine ⟨h1', ?_⟩
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ0, inv_mul_eq_div]
        exact (div_le_one hρ0).mpr hy
      · linarith
    · push Not at hy
      have hnotH3 : ¬ (‖(shrinkL5 ρ hρ0 hρ1 q).1.1‖ ≤ 1 ∧ ‖(shrinkL5 ρ hρ0 hρ1 q).1.2‖ ≤ 1) :=
        mt (shrinkL5_mem_H3_iff hρ0 hρ1 q).mp (not_le.mpr hy)
      have hs_gt1 : ¬ (shrinkAlpha ρ ‖q.1.2‖ ≤ 1) :=
        mt (shrinkAlpha_bounds hρ0 hρ1 (norm_nonneg q.1.2) q.2.2.1).2.2.1.mpr (not_le.mpr hy)
      have hr_ge1 : 1 ≤ ‖q.1.1‖ := by rcases hq.2 with ⟨h1', _⟩ | ⟨h1', _⟩ <;> linarith
      have hr_gt_half : ¬ (‖q.1.1‖ ≤ 1 / 2) := by linarith
      have hL2_s : (shrinkL2Fun ρ ‖q.1.1‖ ‖q.1.2‖).2 = 1 := by
        unfold shrinkL2Fun; dsimp only; simp only [hs_gt1, hr_gt_half, ↓reduceIte]
        rcases hq.2 with ⟨hr1, hy1⟩ | ⟨hr1', hy1⟩
        · have hdy_ge : 1 / (2 - ρ) ≤ 2 - shrinkAlpha ρ ‖q.1.2‖ := by
            have : shrinkAlpha ρ ‖q.1.2‖ ≤ 1 + (1 - ρ) / (2 - ρ) := by
              unfold shrinkAlpha; simp only [show ¬ (‖q.1.2‖ ≤ ρ) by linarith, ↓reduceIte]
              linarith [div_le_div_of_nonneg_right (by linarith : ‖q.1.2‖ - ρ ≤ 1 - ρ) (by linarith : (0 : ℝ) ≤ 2 - ρ)]
            have heq : (2 : ℝ) - (1 + (1 - ρ) / (2 - ρ)) = 1 / (2 - ρ) := by
              field_simp [show (2 : ℝ) - ρ ≠ 0 by linarith]; ring
            linarith
          have hz1 : ¬ (2 * (‖q.1.1‖ - 1 / 2) ≤ 2 - shrinkAlpha ρ ‖q.1.2‖) := by linarith [hs_gt1]
          have hz2 : 2 * (‖q.1.1‖ - 1 / 2) ≤ (2 - ρ) * (2 - shrinkAlpha ρ ‖q.1.2‖) := by
            have := (div_le_iff₀' (by linarith : (0 : ℝ) < 2 - ρ)).mp hdy_ge
            linarith
          unfold shrinkRay2D; simp only [hz1, hz2, ↓reduceIte]; linarith
        · have hs_eq : shrinkAlpha ρ ‖q.1.2‖ = 1 + (1 - ρ) / (2 - ρ) := by
            rw [hy1]; unfold shrinkAlpha; simp [show ¬ ((1 : ℝ) ≤ ρ) by linarith]
          have hdy_eq : (2 - ρ) * (2 - shrinkAlpha ρ ‖q.1.2‖) = 1 := by
            rw [hs_eq]; field_simp [show (2 : ℝ) - ρ ≠ 0 by linarith]; ring
          have hz1 : ¬ (2 * (‖q.1.1‖ - 1 / 2) ≤ 2 - shrinkAlpha ρ ‖q.1.2‖) := by
            have : 2 - shrinkAlpha ρ ‖q.1.2‖ < 1 := by linarith [hs_gt1]
            linarith
          by_cases heq1 : ‖q.1.1‖ = 1
          · unfold shrinkRay2D; simp only [hz1, show 2 * (‖q.1.1‖ - 1 / 2) ≤ (2 - ρ) * (2 - shrinkAlpha ρ ‖q.1.2‖) by
              rw [heq1, hdy_eq]; norm_num, ↓reduceIte]; linarith
          · have hz2 : ¬ (2 * (‖q.1.1‖ - 1 / 2) ≤ (2 - ρ) * (2 - shrinkAlpha ρ ‖q.1.2‖)) := by
              linarith [hdy_eq, lt_of_le_of_ne hr1' (Ne.symm heq1)]
            have hz3 : 2 * (‖q.1.1‖ - 1 / 2) ≤ 3 * (2 - ρ) * (2 - shrinkAlpha ρ ‖q.1.2‖) := by
              linarith [q.2.1, hdy_eq]
            unfold shrinkRay2D; simp only [hz1, hz2, hz3, ↓reduceIte]; linarith
      have hn2 : ‖(shrinkL5 ρ hρ0 hρ1 q).1.2‖ = 1 := by
        change ‖(shrinkL5Fun ρ q.1).2‖ = 1
        unfold shrinkL5Fun; dsimp only; rw [hL2_s]
        simp only [show ¬ (‖q.1.2‖ ≤ ρ) by linarith, ↓reduceIte]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos (by linarith)), div_mul_cancel₀ _ (by linarith)]
      right; refine ⟨?_, hn2⟩
      by_contra hlt; push Not at hlt
      exact hnotH3 ⟨hlt.le, hn2.le⟩
  refine ⟨fun h => ?_, h1 p⟩
  -- For the converse, check directly via `shrinkL2InvFun` on `q := shrinkL5 ρ hρ0 hρ1 p ∈ L5Bot`:
  set q := shrinkL5 ρ hρ0 hρ1 p
  have hp_eq : p = (shrinkL5 ρ hρ0 hρ1).symm q := ((shrinkL5 ρ hρ0 hρ1).symm_apply_apply p).symm
  rw [hp_eq]
  refine ⟨((shrinkL5 ρ hρ0 hρ1).symm q).2, ?_⟩
  rcases h.2 with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
  · have hH3 : ‖q.1.1‖ ≤ 1 ∧ ‖q.1.2‖ ≤ 1 := ⟨hq1.le, hq2⟩
    have hp_val : ((shrinkL5 ρ hρ0 hρ1).symm q).1 = (q.1.1, ρ • q.1.2) := by
      change shrinkL5InvFun ρ q.1 = _
      unfold shrinkL5InvFun; dsimp only
      rw [if_neg (show ¬ (‖q.1.1‖ ≤ 1 / 2) by linarith), if_pos hH3]
      unfold shrinkL2InvFun; dsimp only; rw [if_pos hH3]; dsimp only
      rw [div_self (by linarith : ‖q.1.1‖ ≠ 0), one_smul]
    rw [hp_val]; left; refine ⟨hq1, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]; nlinarith
  · by_cases hq1_le : ‖q.1.1‖ ≤ 1
    · have hH3 : ‖q.1.1‖ ≤ 1 ∧ ‖q.1.2‖ ≤ 1 := ⟨hq1_le, hq2.le⟩
      have hp_val : ((shrinkL5 ρ hρ0 hρ1).symm q).1 = (q.1.1, ρ • q.1.2) := by
        change shrinkL5InvFun ρ q.1 = _
        unfold shrinkL5InvFun; dsimp only
        rw [if_neg (show ¬ (‖q.1.1‖ ≤ 1 / 2) by linarith), if_pos hH3]
        unfold shrinkL2InvFun; dsimp only; rw [if_pos hH3]; dsimp only
        rw [div_self (by linarith : ‖q.1.1‖ ≠ 0), one_smul]
      rw [hp_val]; left; refine ⟨le_antisymm hq1_le hq1, ?_⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]; nlinarith
    · push Not at hq1_le
      have hnotH3 : ¬ (‖q.1.1‖ ≤ 1 ∧ ‖q.1.2‖ ≤ 1) := fun hh => absurd hh.1 (not_le.mpr hq1_le)
      have hgt_half : ¬ (‖q.1.1‖ ≤ 1 / 2) := by linarith
      have hdy' : (2 : ℝ) - ‖q.1.2‖ = 1 := by linarith
      have hz1 : ¬ (2 * (‖q.1.1‖ - 1 / 2) ≤ (2 : ℝ) - ‖q.1.2‖) := by linarith
      have hinv_norm : ∀ r_out s_out,
          shrinkL2InvFun ρ ‖q.1.1‖ ‖q.1.2‖ = (r_out, s_out) →
          0 ≤ r_out → 0 ≤ s_out →
          ‖((shrinkL5 ρ hρ0 hρ1).symm q).1.1‖ = r_out ∧
          ‖((shrinkL5 ρ hρ0 hρ1).symm q).1.2‖ = s_out := by
        intro r_out s_out heq hr_nn hs_nn
        change ‖(shrinkL5InvFun ρ q.1).1‖ = r_out ∧ ‖(shrinkL5InvFun ρ q.1).2‖ = s_out
        unfold shrinkL5InvFun; dsimp only; rw [heq, if_neg hgt_half, if_neg hnotH3]
        constructor
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr_nn (by linarith)), div_mul_cancel₀ _ (by linarith)]
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs_nn (by linarith)), div_mul_cancel₀ _ (by linarith)]
      obtain ⟨hr_nn, _, hs_nn, _, _⟩ :=
        shrinkL2InvFun_bounds hρ0 hρ1 (norm_nonneg q.1.1) q.2.1 (norm_nonneg q.1.2) q.2.2.1 q.2.2.2
      obtain ⟨hn1, hn2⟩ := hinv_norm (shrinkL2InvFun ρ ‖q.1.1‖ ‖q.1.2‖).1
        (shrinkL2InvFun ρ ‖q.1.1‖ ‖q.1.2‖).2 rfl hr_nn hs_nn
      rw [hn1, hn2]
      unfold shrinkL2InvFun; dsimp only; rw [if_neg hnotH3, if_neg hgt_half]; dsimp only
      unfold shrinkRay2DInv; rw [if_neg hz1, hdy']
      by_cases hz2 : 2 * (‖q.1.1‖ - 1 / 2) ≤ (2 - ρ) * 1
      · rw [if_pos hz2]; dsimp only
        have hdx'_ne : ‖q.1.1‖ - 1 / 2 ≠ 0 := by linarith
        rw [if_neg hdx'_ne]
        left; refine ⟨by ring, ?_⟩
        have hdy_ge : 1 / (2 - ρ) ≤ 1 ^ 2 / (2 * (‖q.1.1‖ - 1 / 2)) := by
          rw [one_pow]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
        have hdy_lt : 1 ^ 2 / (2 * (‖q.1.1‖ - 1 / 2)) < 1 := by
          rw [one_pow, div_lt_one (by linarith)]; linarith
        unfold shrinkAlphaInv
        rw [if_neg (show ¬ (2 - 1 ^ 2 / (2 * (‖q.1.1‖ - 1 / 2)) ≤ 1) by linarith)]
        have hmul : 1 ≤ (2 - ρ) * (1 ^ 2 / (2 * (‖q.1.1‖ - 1 / 2))) :=
          (div_le_iff₀' (by linarith : (0 : ℝ) < 2 - ρ)).mp hdy_ge
        nlinarith
      · have hz3 : 2 * (‖q.1.1‖ - 1 / 2) ≤ 3 * 1 := by linarith [q.2.1]
        rw [if_neg hz2, if_pos hz3]; dsimp only
        have h2ρ : (2 : ℝ) - ρ ≠ 0 := by linarith
        have h3c : 0 < 3 - (2 - ρ) := by linarith
        have hs_eq : shrinkAlphaInv ρ (2 - 1 / (2 - ρ)) = 1 := by
          unfold shrinkAlphaInv
          have h1lt : 1 / (2 - ρ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          rw [if_neg (show ¬ (2 - 1 / (2 - ρ) ≤ 1) by linarith)]
          field_simp [h2ρ]; ring
        right; refine ⟨?_, hs_eq⟩
        have hge : 1 / 2 ≤ 2 / (3 - (2 - ρ)) * (‖q.1.1‖ - 1 / 2 - 3 * (2 - ρ - 1) / 4 * 1) := by
          have : (3 - (2 - ρ)) / 4 ≤ ‖q.1.1‖ - 1 / 2 - 3 * (2 - ρ - 1) / 4 * 1 := by linarith
          have h4 := (le_div_iff₀ h3c).mpr (by nlinarith : (1 / 2) * (3 - (2 - ρ)) ≤
            2 * (‖q.1.1‖ - 1 / 2 - 3 * (2 - ρ - 1) / 4 * 1))
          linarith [show 2 / (3 - (2 - ρ)) * (‖q.1.1‖ - 1 / 2 - 3 * (2 - ρ - 1) / 4 * 1) =
            2 * (‖q.1.1‖ - 1 / 2 - 3 * (2 - ρ - 1) / 4 * 1) / (3 - (2 - ρ)) by ring]
        linarith

end Part2L5Model

end Poincare4DModern.Outer

