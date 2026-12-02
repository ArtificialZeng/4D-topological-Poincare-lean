import Poincare4DModern.Outer.BKKPR20_Step12_HandleTradingAndSlides5D
import Poincare4DModern.Outer.BKKPR20_Step5_GeometricCancelToProduct5D
import Poincare4DModern.DiffTop.InvarianceOfDomain4D

/-!
# BKKPR Ch. 20 Step 5 (Bridge 4) — Model Handle Reparametrizations, `C¹` Local Transverse
Alignment, Normal-Tube Scaling & Full Purely Topological 5D Product Assembly
(Freedman–Quinn §§7.3.1, 7.6; BKKPR Theorem 20.1 Step 5)

This module closes **Bridge 4** of the 5D Proper h-Cobordism proof (ZERO smooth structure on `W'`!):
given ANY smooth 2/3-handle 5D cobordism `(C, U_bot, Lo, Hi)` with a purely topological middle-level
Whitney isotopy `F : GlobalIsotopy M_mid` fixing an open neighborhood `U_fix ⊇ Set.range p` pointwise
and realizing geometric transversality `(F.homeo 1 '' T_j) ∩ S_i = if perm i = j then {p i} else ∅`:

1. **Part 1 — Exact Model Handle Reparametrizations & 45° L-Corner Collar Homeomorphism**:
   - `modelH3DiagSignHomeo sx sy : ModelH3 ≃ₜ ModelH3` (absorbs `diagSign2` sign flips),
   - `disk3Householder a b : unitDisk 3 ≃ₜ unitDisk 3` + `modelH2MoveBeltPole` / `modelH3MoveAttPole`
     (moves any transverse intersection point on `S²` to the canonical pole `(0, 0, 1/3)`),
   - `modelH3CapStretchHomeo hr₀ hr₀1 : ModelH3 ≃ₜ ModelH3` (piecewise-linear boundary-latitude
     reparametrization stretching `{supNorm x ≤ r₀, z = 1/3}` literally onto `{supNorm x ≤ 1, z = 1/3}`
     via `((1 / r₀) • x, y, 1/3)` while fixing `y`!),
   - `cornerCollarHomeo : (Icc (-1 : ℝ) 1 × Icc (0 : ℝ) (1 / 2)) ≃ₜ LCorner` (explicit closed-form
     nondegenerate L-corner homeomorphism assembling `OuterB4Att \ int(B4Att)` directly from `Lo`'s
     exterior collar, the middle-level corner square `[1, 3/2]²`, and `Hi`'s outer attaching tube!).

2. **Part 2 — Compactly Supported `C¹` Transverse Graph Straightening, Alignment & Normal-Tube Expansion**:
   - `exists_compact_c1_graph_straighten_isotopy_4d`: fixes `{u = 0}` pointwise, preserves `u`,
     has invertible strict derivative at `(0, 0)`, and straightens any transverse local `C¹` submanifold
     `Φ(·, 0)` onto `{v = 0}` near `(0, 0)`.
   - `exists_compact_c1_transverse_align_isotopy_4d`: chains with `exists_compact_local_diffeo_align_isotopy_4d`
     inside a smaller ball where `H_gr '' T` is already `{v = 0}`, preserving `(H_loc '' T) ∩ S = {(0, 0)}`
     while aligning `H_loc.homeo 1 (Φ (x, y)) = (diagSign2 sx x, diagSign2 sy y)`!
   - `exists_compact_box_y_expand_isotopy_4d`: compactly supported radial `y`-expansion on `Euc 2 × Euc 2`
     fixing `x`, `{y = 0}`, and `{supNorm x ≥ 7/4 ∨ supNorm y ≥ 7/4}` pointwise while mapping
     `supNorm y ≤ δ_y ↦ (1 / δ_y) • y` and `δ_y ≤ supNorm y ≤ 2 δ_y ↦ [1, 3/2]` on `{supNorm x ≤ 3/2}`!

3. **Part 3 — Full Purely Topological 5D Product Theorem From Geometric Transversality**:
   - Packages `Smooth23CobordismWithCollars5D W M₀ M_mid M₁ ι κ` and builds `GeometricCancelling23PairData`
     using `Hi.absorbTwistedCollar C U_bot H_tot`, `cornerCollarHomeo`, and `InvarianceOfDomain4D`,
     invoking `product_of_geometricCancelling23PairData_5d` to return
     `∃ e : W ≃ₜ M₀ × unitInterval, ∀ m : M₀, e (Lo.collarLoHomeo.symm (m, 0)).1.1 = (m, 0)`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function unitInterval
open Poincare4DModern.Core Poincare4DModern.Algebra Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

/-! ## Part 1 — Model Handle Reparametrizations & 45° L-Corner Collar Homeomorphism -/

section Part1ModelHandleReparametrizations

/-! ### Part 1A — Coordinate Sign-Flip Reparametrization of `ModelH3` -/

lemma diagSign2_invol (s : Bool) (x : Euc 2) : diagSign2 s (diagSign2 s x) = x := by
  ext i; fin_cases i <;> cases s <;> simp [diagSign2]

/-- Involutive sign-flip homeomorphism `ModelH3 ≃ₜ ModelH3` sending `(x, y, z) ↦ (diagSign2 sx x, diagSign2 sy y, z)`. -/
def modelH3DiagSignHomeo (sx sy : Bool) : ModelH3 ≃ₜ ModelH3 where
  toFun q := ⟨(diagSign2 sx q.1.1, diagSign2 sy q.1.2.1, q.1.2.2),
    by rw [supNorm_diagSign2]; exact q.2.1,
    by rw [supNorm_diagSign2]; exact q.2.2.1,
    q.2.2.2.1, q.2.2.2.2⟩
  invFun q := ⟨(diagSign2 sx q.1.1, diagSign2 sy q.1.2.1, q.1.2.2),
    by rw [supNorm_diagSign2]; exact q.2.1,
    by rw [supNorm_diagSign2]; exact q.2.2.1,
    q.2.2.2.1, q.2.2.2.2⟩
  left_inv q := Subtype.ext (Prod.ext (diagSign2_invol sx q.1.1) (Prod.ext (diagSign2_invol sy q.1.2.1) rfl))
  right_inv q := Subtype.ext (Prod.ext (diagSign2_invol sx q.1.1) (Prod.ext (diagSign2_invol sy q.1.2.1) rfl))
  continuous_toFun := continuous_induced_rng.mpr <|
    ((diagSign2 sx).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (((diagSign2 sy).continuous.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
  continuous_invFun := continuous_induced_rng.mpr <|
    ((diagSign2 sx).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (((diagSign2 sy).continuous.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))

lemma modelH3DiagSignHomeo_mem_ModelAttach3 (sx sy : Bool) (q : ModelH3) :
    (modelH3DiagSignHomeo sx sy q).1 ∈ ModelAttach3 ↔ q.1 ∈ ModelAttach3 := by
  change ((modelH3DiagSignHomeo sx sy q).1 ∈ ModelH3 ∧
    (supNorm (diagSign2 sx q.1.1) = 1 ∨ q.1.2.2 = 1 / 3 ∨ q.1.2.2 = 1)) ↔
    (q.1 ∈ ModelH3 ∧ (supNorm q.1.1 = 1 ∨ q.1.2.2 = 1 / 3 ∨ q.1.2.2 = 1))
  rw [supNorm_diagSign2]
  exact ⟨fun h => ⟨q.2, h.2⟩, fun h => ⟨(modelH3DiagSignHomeo sx sy q).2, h.2⟩⟩

lemma modelH3DiagSignHomeo_mem_ModelA3 (sx sy : Bool) (q : ModelH3) :
    (modelH3DiagSignHomeo sx sy q).1 ∈ ModelA3 ↔ q.1 ∈ ModelA3 := by
  change ((modelH3DiagSignHomeo sx sy q).1 ∈ ModelH3 ∧
    (supNorm (diagSign2 sx q.1.1) = 1 ∨ q.1.2.2 = 1)) ↔
    (q.1 ∈ ModelH3 ∧ (supNorm q.1.1 = 1 ∨ q.1.2.2 = 1))
  rw [supNorm_diagSign2]
  exact ⟨fun h => ⟨q.2, h.2⟩, fun h => ⟨(modelH3DiagSignHomeo sx sy q).2, h.2⟩⟩

lemma modelH3DiagSignHomeo_mem_ModelBelt3 (sx sy : Bool) (q : ModelH3) :
    (modelH3DiagSignHomeo sx sy q).1 ∈ ModelBelt3 ↔ q.1 ∈ ModelBelt3 := by
  change ((modelH3DiagSignHomeo sx sy q).1 ∈ ModelH3 ∧ supNorm (diagSign2 sy q.1.2.1) = 1) ↔
    (q.1 ∈ ModelH3 ∧ supNorm q.1.2.1 = 1)
  rw [supNorm_diagSign2]
  exact ⟨fun h => ⟨q.2, h.2⟩, fun h => ⟨(modelH3DiagSignHomeo sx sy q).2, h.2⟩⟩

lemma modelH3DiagSignHomeo_mem_attachingSphereH3 (sx sy : Bool) (q : ModelH3) :
    (modelH3DiagSignHomeo sx sy q).1 ∈ attachingSphereH3 ↔ q.1 ∈ attachingSphereH3 := by
  change ((modelH3DiagSignHomeo sx sy q).1 ∈ ModelH3 ∧ diagSign2 sy q.1.2.1 = 0 ∧
    (supNorm (diagSign2 sx q.1.1) = 1 ∨ q.1.2.2 = 1 / 3 ∨ q.1.2.2 = 1)) ↔
    (q.1 ∈ ModelH3 ∧ q.1.2.1 = 0 ∧ (supNorm q.1.1 = 1 ∨ q.1.2.2 = 1 / 3 ∨ q.1.2.2 = 1))
  have hy : diagSign2 sy q.1.2.1 = 0 ↔ q.1.2.1 = 0 := by
    rw [← norm_eq_zero, norm_diagSign2, norm_eq_zero]
  rw [supNorm_diagSign2, hy]
  exact ⟨fun h => ⟨q.2, h.2⟩, fun h => ⟨(modelH3DiagSignHomeo sx sy q).2, h.2⟩⟩

/-! ### Part 1B — 3D Householder Reflection & Moving Belt/Attaching Poles to `(0, 0, 1/3)` -/

private def householderVec (v w : Euc 3) : Euc 3 :=
  w - ((2 * inner ℝ w v) / ‖v‖ ^ 2) • v

private lemma norm_householderVec {v : Euc 3} (hv : v ≠ 0) (w : Euc 3) :
    ‖householderVec v w‖ = ‖w‖ := by
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hsq : ‖householderVec v w‖ ^ 2 = ‖w‖ ^ 2 := by
    unfold householderVec
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
    field_simp [hv2]
    ring
  nlinarith [norm_nonneg (householderVec v w), norm_nonneg w]

private lemma householderVec_invol {v : Euc 3} (hv : v ≠ 0) (w : Euc 3) :
    householderVec v (householderVec v w) = w := by
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hinner : inner ℝ (householderVec v w) v = -inner ℝ w v := by
    unfold householderVec
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    field_simp [hv2]; ring
  change householderVec v w - ((2 * inner ℝ (householderVec v w) v) / ‖v‖ ^ 2) • v = w
  rw [hinner]
  have hcoeff : (2 * -inner ℝ w v) / ‖v‖ ^ 2 = -((2 * inner ℝ w v) / ‖v‖ ^ 2) := by ring
  unfold householderVec
  rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma householderVec_swap {a b : Euc 3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hne : a ≠ b) :
    householderVec (a - b) a = b := by
  have hv : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hv2 : ‖a - b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have h2in : 2 * inner ℝ a (a - b) = ‖a - b‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, ha, hb]
    ring
  unfold householderVec
  rw [h2in, div_self hv2, one_smul, sub_sub_cancel]

/-- Norm-preserving involutive homeomorphism `unitDisk 3 ≃ₜ unitDisk 3` sending `a ↦ b` for any `a, b ∈ S²`. -/
def disk3Householder (a b : unitSphere 3) : unitDisk 3 ≃ₜ unitDisk 3 := by
  classical
  by_cases hab : a.1 = b.1
  · exact Homeomorph.refl (unitDisk 3)
  · have hv : a.1 - b.1 ≠ 0 := sub_ne_zero.mpr hab
    let f : unitDisk 3 → unitDisk 3 := fun x =>
      ⟨householderVec (a.1 - b.1) x.1, by
        change householderVec (a.1 - b.1) x.1 ∈ Metric.closedBall (0 : Euc 3) 1
        rw [mem_closedBall_zero_iff, norm_householderVec hv]
        exact mem_closedBall_zero_iff.mp x.2⟩
    have hf_cont : Continuous f := by
      refine Continuous.subtype_mk ?_ _
      unfold householderVec
      have hscal : Continuous (fun x : unitDisk 3 => 2 * inner ℝ x.1 (a.1 - b.1) / ‖a.1 - b.1‖ ^ 2) :=
        ((continuous_const.mul (continuous_subtype_val.inner continuous_const)).div_const _)
      exact continuous_subtype_val.sub (hscal.smul continuous_const)
    exact
      { toFun := f
        invFun := f
        left_inv := fun x => Subtype.ext (householderVec_invol hv x.1)
        right_inv := fun x => Subtype.ext (householderVec_invol hv x.1)
        continuous_toFun := hf_cont
        continuous_invFun := hf_cont }

lemma disk3Householder_norm (a b : unitSphere 3) (x : unitDisk 3) :
    ‖(disk3Householder a b x).1‖ = ‖x.1‖ := by
  classical
  unfold disk3Householder
  split_ifs with hab
  · rfl
  · exact norm_householderVec (sub_ne_zero.mpr hab) x.1

lemma disk3Householder_apply_a (a b : unitSphere 3) :
    (disk3Householder a b ⟨a.1, by
      change a.1 ∈ Metric.closedBall (0 : Euc 3) 1
      rw [mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.mp a.2]⟩).1 = b.1 := by
  classical
  unfold disk3Householder
  split_ifs with hab
  · exact hab
  · exact householderVec_swap (mem_sphere_zero_iff_norm.mp a.2) (mem_sphere_zero_iff_norm.mp b.2) hab

/-- Canonical intersection pole `(0, 0, 1/3)` in `ModelH2` and `ModelH3`. -/
def modelCancelPole : P5 := ((0 : Euc 2), (0 : Euc 2), (1 / 3 : ℝ))

lemma modelCancelPole_mem_ModelH2 : modelCancelPole ∈ ModelH2 :=
  ⟨show supNorm (0 : Euc 2) ≤ 1 by rw [supNorm_zero]; norm_num,
   show supNorm (0 : Euc 2) ≤ 1 by rw [supNorm_zero]; norm_num, by dsimp [modelCancelPole]; norm_num, le_rfl⟩

lemma modelCancelPole_mem_ModelH3 : modelCancelPole ∈ ModelH3 :=
  ⟨show supNorm (0 : Euc 2) ≤ 1 by rw [supNorm_zero]; norm_num,
   show supNorm (0 : Euc 2) ≤ 1 by rw [supNorm_zero]; norm_num, le_rfl, by dsimp [modelCancelPole]; norm_num⟩

lemma modelCancelPole_mem_beltSphereH2 : modelCancelPole ∈ beltSphereH2 :=
  ⟨modelCancelPole_mem_ModelH2, rfl, Or.inr (Or.inr rfl)⟩

lemma modelCancelPole_mem_attachingSphereH3 : modelCancelPole ∈ attachingSphereH3 :=
  ⟨modelCancelPole_mem_ModelH3, rfl, Or.inr (Or.inl rfl)⟩

/-- Homeomorphism `ModelH2 ≃ₜ ModelH2` fixing the `x`-coordinate (`D²` core) and sending any
belt-sphere point `q₀ ∈ beltSphereH2` to the canonical pole `(0, 0, 1/3)`. -/
def modelH2MoveBeltPole (q₀ : beltSphereH2) : ModelH2 ≃ₜ ModelH2 :=
  let a : unitSphere 3 :=
    ⟨(modelH2HomeoDisk ⟨q₀.1, q₀.2.1⟩).2.1,
      ((modelH2HomeoDisk_mem_beltSphereH2 ⟨q₀.1, q₀.2.1⟩).mpr q₀.2).2⟩
  let b : unitSphere 3 :=
    ⟨(modelH2HomeoDisk ⟨modelCancelPole, modelCancelPole_mem_ModelH2⟩).2.1,
      ((modelH2HomeoDisk_mem_beltSphereH2 ⟨modelCancelPole, modelCancelPole_mem_ModelH2⟩).mpr
        modelCancelPole_mem_beltSphereH2).2⟩
  (modelH2HomeoDisk.trans ((Homeomorph.refl (unitDisk 2)).prodCongr (disk3Householder a b))).trans
    modelH2HomeoDisk.symm

lemma modelH2MoveBeltPole_fst (q₀ : beltSphereH2) (q : ModelH2) :
    (modelH2MoveBeltPole q₀ q).1.1 = q.1.1 := by
  have h1 : (modelH2HomeoDisk (modelH2MoveBeltPole q₀ q)).1 = (modelH2HomeoDisk q).1 := by
    unfold modelH2MoveBeltPole
    rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]; rfl
  have h2 : cubeHomeoDisk 2 ⟨(modelH2MoveBeltPole q₀ q).1.1, (modelH2MoveBeltPole q₀ q).2.1⟩ =
      cubeHomeoDisk 2 ⟨q.1.1, q.2.1⟩ := h1
  exact congrArg Subtype.val ((cubeHomeoDisk 2).injective h2)

lemma modelH2MoveBeltPole_mem_ModelA2 (q₀ : beltSphereH2) (q : ModelH2) :
    (modelH2MoveBeltPole q₀ q).1 ∈ ModelA2 ↔ q.1 ∈ ModelA2 := by
  simp only [ModelA2, mem_ofPred_eq, modelH2MoveBeltPole_fst]
  exact ⟨fun h => ⟨q.2, h.2⟩, fun h => ⟨(modelH2MoveBeltPole q₀ q).2, h.2⟩⟩

lemma modelH2MoveBeltPole_mem_ModelBelt2 (q₀ : beltSphereH2) (q : ModelH2) :
    (modelH2MoveBeltPole q₀ q).1 ∈ ModelBelt2 ↔ q.1 ∈ ModelBelt2 := by
  rw [← modelH2HomeoDisk_mem_ModelBelt2, ← modelH2HomeoDisk_mem_ModelBelt2]
  have hsnd : (modelH2HomeoDisk (modelH2MoveBeltPole q₀ q)).2 =
      disk3Householder
        ⟨(modelH2HomeoDisk ⟨q₀.1, q₀.2.1⟩).2.1,
          ((modelH2HomeoDisk_mem_beltSphereH2 ⟨q₀.1, q₀.2.1⟩).mpr q₀.2).2⟩
        ⟨(modelH2HomeoDisk ⟨modelCancelPole, modelCancelPole_mem_ModelH2⟩).2.1,
          ((modelH2HomeoDisk_mem_beltSphereH2 ⟨modelCancelPole, modelCancelPole_mem_ModelH2⟩).mpr
            modelCancelPole_mem_beltSphereH2).2⟩
        (modelH2HomeoDisk q).2 := by
    unfold modelH2MoveBeltPole
    rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]; rfl
  rw [hsnd]
  simp only [unitSphere, mem_sphere_zero_iff_norm]
  exact iff_of_eq (congrArg (fun r => r = 1) (disk3Householder_norm _ _ _))

lemma modelH2MoveBeltPole_apply_pole (q₀ : beltSphereH2) :
    (modelH2MoveBeltPole q₀ ⟨q₀.1, q₀.2.1⟩).1 = modelCancelPole := by
  have hEq : modelH2MoveBeltPole q₀ ⟨q₀.1, q₀.2.1⟩ = ⟨modelCancelPole, modelCancelPole_mem_ModelH2⟩ := by
    apply modelH2HomeoDisk.injective
    unfold modelH2MoveBeltPole
    rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
    apply Prod.ext
    · apply Subtype.ext
      change (modelH2HomeoDisk ⟨q₀.1, q₀.2.1⟩).1.1 =
        (modelH2HomeoDisk ⟨modelCancelPole, modelCancelPole_mem_ModelH2⟩).1.1
      have hq0 : (modelH2HomeoDisk ⟨q₀.1, q₀.2.1⟩).1.1 = 0 :=
        ((modelH2HomeoDisk_mem_beltSphereH2 ⟨q₀.1, q₀.2.1⟩).mpr q₀.2).1
      have hp0 : (modelH2HomeoDisk ⟨modelCancelPole, modelCancelPole_mem_ModelH2⟩).1.1 = 0 :=
        ((modelH2HomeoDisk_mem_beltSphereH2 ⟨modelCancelPole, modelCancelPole_mem_ModelH2⟩).mpr
          modelCancelPole_mem_beltSphereH2).1
      rw [hq0, hp0]
    · exact Subtype.ext (disk3Householder_apply_a _ _)
  exact congrArg Subtype.val hEq

/-- Homeomorphism `ModelH3 ≃ₜ ModelH3` fixing the `y`-coordinate (`D²` cocore) and sending any
attaching-sphere point `q₀ ∈ attachingSphereH3` to the canonical pole `(0, 0, 1/3)`. -/
def modelH3MoveAttPole (q₀ : attachingSphereH3) : ModelH3 ≃ₜ ModelH3 :=
  let a : unitSphere 3 :=
    ⟨(modelH3HomeoDisk ⟨q₀.1, q₀.2.1⟩).1.1,
      ((modelH3HomeoDisk_mem_attachingSphereH3 ⟨q₀.1, q₀.2.1⟩).mpr q₀.2).2⟩
  let b : unitSphere 3 :=
    ⟨(modelH3HomeoDisk ⟨modelCancelPole, modelCancelPole_mem_ModelH3⟩).1.1,
      ((modelH3HomeoDisk_mem_attachingSphereH3 ⟨modelCancelPole, modelCancelPole_mem_ModelH3⟩).mpr
        modelCancelPole_mem_attachingSphereH3).2⟩
  (modelH3HomeoDisk.trans ((disk3Householder a b).prodCongr (Homeomorph.refl (unitDisk 2)))).trans
    modelH3HomeoDisk.symm

lemma modelH3MoveAttPole_snd_fst (q₀ : attachingSphereH3) (q : ModelH3) :
    (modelH3MoveAttPole q₀ q).1.2.1 = q.1.2.1 := by
  have h1 : (modelH3HomeoDisk (modelH3MoveAttPole q₀ q)).2 = (modelH3HomeoDisk q).2 := by
    unfold modelH3MoveAttPole
    rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]; rfl
  have h2 : cubeHomeoDisk 2 ⟨(modelH3MoveAttPole q₀ q).1.2.1, (modelH3MoveAttPole q₀ q).2.2.1⟩ =
      cubeHomeoDisk 2 ⟨q.1.2.1, q.2.2.1⟩ := h1
  exact congrArg Subtype.val ((cubeHomeoDisk 2).injective h2)

lemma modelH3MoveAttPole_mem_ModelAttach3 (q₀ : attachingSphereH3) (q : ModelH3) :
    (modelH3MoveAttPole q₀ q).1 ∈ ModelAttach3 ↔ q.1 ∈ ModelAttach3 := by
  rw [← modelH3HomeoDisk_mem_ModelAttach3, ← modelH3HomeoDisk_mem_ModelAttach3]
  have hfst : (modelH3HomeoDisk (modelH3MoveAttPole q₀ q)).1 =
      disk3Householder
        ⟨(modelH3HomeoDisk ⟨q₀.1, q₀.2.1⟩).1.1,
          ((modelH3HomeoDisk_mem_attachingSphereH3 ⟨q₀.1, q₀.2.1⟩).mpr q₀.2).2⟩
        ⟨(modelH3HomeoDisk ⟨modelCancelPole, modelCancelPole_mem_ModelH3⟩).1.1,
          ((modelH3HomeoDisk_mem_attachingSphereH3 ⟨modelCancelPole, modelCancelPole_mem_ModelH3⟩).mpr
            modelCancelPole_mem_attachingSphereH3).2⟩
        (modelH3HomeoDisk q).1 := by
    unfold modelH3MoveAttPole
    rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]; rfl
  rw [hfst]
  simp only [unitSphere, mem_sphere_zero_iff_norm]
  exact iff_of_eq (congrArg (fun r => r = 1) (disk3Householder_norm _ _ _))

lemma modelH3MoveAttPole_mem_ModelBelt3 (q₀ : attachingSphereH3) (q : ModelH3) :
    (modelH3MoveAttPole q₀ q).1 ∈ ModelBelt3 ↔ q.1 ∈ ModelBelt3 := by
  simp only [ModelBelt3, mem_ofPred_eq, modelH3MoveAttPole_snd_fst]
  exact ⟨fun h => ⟨q.2, h.2⟩, fun h => ⟨(modelH3MoveAttPole q₀ q).2, h.2⟩⟩

lemma modelH3MoveAttPole_apply_pole (q₀ : attachingSphereH3) :
    (modelH3MoveAttPole q₀ ⟨q₀.1, q₀.2.1⟩).1 = modelCancelPole := by
  have hEq : modelH3MoveAttPole q₀ ⟨q₀.1, q₀.2.1⟩ = ⟨modelCancelPole, modelCancelPole_mem_ModelH3⟩ := by
    apply modelH3HomeoDisk.injective
    unfold modelH3MoveAttPole
    rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
    apply Prod.ext
    · exact Subtype.ext (disk3Householder_apply_a _ _)
    · apply Subtype.ext
      change (modelH3HomeoDisk ⟨q₀.1, q₀.2.1⟩).2.1 =
        (modelH3HomeoDisk ⟨modelCancelPole, modelCancelPole_mem_ModelH3⟩).2.1
      have hq0 : (modelH3HomeoDisk ⟨q₀.1, q₀.2.1⟩).2.1 = 0 :=
        ((modelH3HomeoDisk_mem_attachingSphereH3 ⟨q₀.1, q₀.2.1⟩).mpr q₀.2).1
      have hp0 : (modelH3HomeoDisk ⟨modelCancelPole, modelCancelPole_mem_ModelH3⟩).2.1 = 0 :=
        ((modelH3HomeoDisk_mem_attachingSphereH3 ⟨modelCancelPole, modelCancelPole_mem_ModelH3⟩).mpr
          modelCancelPole_mem_attachingSphereH3).1
      rw [hq0, hp0]
  exact congrArg Subtype.val hEq

/-! ### Part 1C — Boundary-Latitude Cap-Stretch Homeomorphism `modelH3CapStretchHomeo` -/

/-- Piecewise-linear increasing bijection `[0, 4] → [0, 4]` mapping `0 ↦ 0`, `a ↦ b`, `4 ↦ 4`. -/
def plLat (a b s : ℝ) : ℝ :=
  if s ≤ a then (b / a) * s else b + ((4 - b) / (4 - a)) * (s - a)

lemma plLat_continuous {a b : ℝ} (ha0 : 0 < a) (_ha4 : a < 4) : Continuous (plLat a b) := by
  have hcl1 : IsClosed {s : ℝ | s ≤ a} := isClosed_le continuous_id continuous_const
  have hcl2 : IsClosed {s : ℝ | a ≤ s} := isClosed_le continuous_const continuous_id
  have hc1 : ContinuousOn (plLat a b) {s : ℝ | s ≤ a} :=
    (continuous_const.mul continuous_id).continuousOn.congr fun s hs => by
      change plLat a b s = (b / a) * s; unfold plLat; rw [ite_eq_left (show s ≤ a from hs)]
  have hc2 : ContinuousOn (plLat a b) {s : ℝ | a ≤ s} :=
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.congr
      fun s hs => by
        change plLat a b s = b + ((4 - b) / (4 - a)) * (s - a); unfold plLat
        by_cases h : s ≤ a
        · have heq : s = a := le_antisymm h hs
          rw [ite_eq_left h, heq, div_mul_cancel₀ _ ha0.ne', sub_self, mul_zero, add_zero]
        · rw [ite_eq_right h]
  exact continuousOn_univ.mp ((hc1.union_of_isClosed hc2 hcl1 hcl2).mono fun s _ => le_total s a)

lemma plLat_zero (a b : ℝ) (ha0 : 0 < a) : plLat a b 0 = 0 := by
  unfold plLat; rw [ite_eq_left ha0.le, mul_zero]

lemma plLat_four {a b : ℝ} (ha4 : a < 4) : plLat a b 4 = 4 := by
  unfold plLat; rw [ite_eq_right (not_le.mpr ha4)]
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ha4.ne'), add_sub_cancel]

lemma plLat_nonneg {a b s : ℝ} (ha0 : 0 < a) (ha4 : a < 4) (hb0 : 0 < b) (hb4 : b < 4)
    (hs0 : 0 ≤ s) : 0 ≤ plLat a b s := by
  unfold plLat
  split_ifs with h
  · exact mul_nonneg (div_nonneg hb0.le ha0.le) hs0
  · push Not at h
    have h1 : 0 ≤ (4 - b) / (4 - a) := div_nonneg (by linarith) (by linarith)
    nlinarith

lemma plLat_le_four {a b s : ℝ} (ha0 : 0 < a) (ha4 : a < 4) (hb0 : 0 < b) (hb4 : b < 4)
    (hs4 : s ≤ 4) : plLat a b s ≤ 4 := by
  unfold plLat
  split_ifs with h
  · have h1 : (b / a) * s ≤ (b / a) * a := mul_le_mul_of_nonneg_left h (div_nonneg hb0.le ha0.le)
    rw [div_mul_cancel₀ _ ha0.ne'] at h1; linarith
  · have h1 : ((4 - b) / (4 - a)) * (s - a) ≤ ((4 - b) / (4 - a)) * (4 - a) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) (by linarith))
    rw [div_mul_cancel₀ _ (by linarith : 4 - a ≠ 0)] at h1; linarith

lemma plLat_inv {a b s : ℝ} (ha0 : 0 < a) (ha4 : a < 4) (hb0 : 0 < b) (hb4 : b < 4) :
    plLat b a (plLat a b s) = s := by
  unfold plLat
  by_cases h : s ≤ a
  · rw [ite_eq_left h]
    have h1 : (b / a) * s ≤ b := by
      have := mul_le_mul_of_nonneg_left h (div_nonneg hb0.le ha0.le)
      rwa [div_mul_cancel₀ _ ha0.ne'] at this
    rw [ite_eq_left h1]; field_simp [ha0.ne', hb0.ne']
  · rw [ite_eq_right h]
    push Not at h
    have hgt : b < b + ((4 - b) / (4 - a)) * (s - a) := by
      have : 0 < ((4 - b) / (4 - a)) * (s - a) := mul_pos (div_pos (by linarith) (by linarith)) (by linarith)
      linarith
    rw [ite_eq_right (not_le.mpr hgt)]
    have h4a : 4 - a ≠ 0 := by linarith
    have h4b : 4 - b ≠ 0 := by linarith
    field_simp [h4a, h4b]; ring

lemma plLat_eq_zero_iff {a b s : ℝ} (ha0 : 0 < a) (ha4 : a < 4) (hb0 : 0 < b) (hb4 : b < 4)
    (hs0 : 0 ≤ s) : plLat a b s = 0 ↔ s = 0 := by
  constructor
  · intro h
    have hi := plLat_inv ha0 ha4 hb0 hb4 (s := s)
    rw [h, plLat_zero b a hb0] at hi; exact hi.symm
  · rintro rfl; exact plLat_zero a b ha0

lemma plLat_eq_four_iff {a b s : ℝ} (ha0 : 0 < a) (ha4 : a < 4) (hb0 : 0 < b) (hb4 : b < 4)
    (hs4 : s ≤ 4) : plLat a b s = 4 ↔ s = 4 := by
  constructor
  · intro h
    have hi := plLat_inv ha0 ha4 hb0 hb4 (s := s)
    rw [h, plLat_four hb4] at hi; exact hi.symm
  · rintro rfl; exact plLat_four ha4

/-- 3D sup-norm on `Euc 2 × ℝ`. -/
def supNorm21 (p : Euc 2 × ℝ) : ℝ := max (supNorm p.1) |p.2|

lemma supNorm21_nonneg (p : Euc 2 × ℝ) : 0 ≤ supNorm21 p := le_trans (supNorm_nonneg p.1) (le_max_left _ _)

lemma supNorm21_eq_zero {p : Euc 2 × ℝ} : supNorm21 p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have h1 : supNorm p.1 = 0 := le_antisymm ((le_max_left _ _).trans h.le) (supNorm_nonneg _)
    have h2 : |p.2| = 0 := le_antisymm ((le_max_right _ _).trans h.le) (abs_nonneg _)
    exact Prod.ext (supNorm_eq_zero.mp h1) (abs_eq_zero.mp h2)
  · rintro rfl; simp [supNorm21, supNorm_zero]

lemma supNorm21_smul {c : ℝ} (hc : 0 ≤ c) (p : Euc 2 × ℝ) :
    supNorm21 (c • p.1, c * p.2) = c * supNorm21 p := by
  change max (supNorm (c • p.1)) |c * p.2| = c * max (supNorm p.1) |p.2|
  rw [supNorm_smul, abs_mul, abs_of_nonneg hc, mul_max_of_nonneg _ _ hc]

lemma continuous_supNorm21 : Continuous supNorm21 :=
  (continuous_supNorm.comp continuous_fst).max (continuous_abs.comp continuous_snd)

/-- Boundary latitude `lat21 ∈ [0, 4]` on `∂([-1, 1]² × [-1, 1])`:
`0` at south pole `(0, -1)`, `1` on southern equator `{supNorm x = 1, t = -1}`,
`3` on northern equator `{supNorm x = 1, t = 1}`, `4` at north pole `(0, 1)`. -/
def lat21 (p : Euc 2 × ℝ) : ℝ :=
  if p.2 = -1 then supNorm p.1 else if p.2 = 1 then 4 - supNorm p.1 else 2 + p.2

/-- Boundary cube latitude-warping map on `{supNorm21 p = 1}`. -/
def cube21BdryWarp (a b : ℝ) (p : Euc 2 × ℝ) : Euc 2 × ℝ :=
  let L := plLat a b (lat21 p)
  if L ≤ 1 then (if supNorm p.1 = 0 then 0 else (L / supNorm p.1) • p.1, -1)
  else if L ≤ 3 then ((1 / supNorm p.1) • p.1, L - 2)
  else (if supNorm p.1 = 0 then 0 else ((4 - L) / supNorm p.1) • p.1, 1)

private lemma lat21_bounds {p : Euc 2 × ℝ} (hp : supNorm21 p = 1) :
    0 ≤ lat21 p ∧ lat21 p ≤ 4 := by
  have hx : supNorm p.1 ≤ 1 := (le_max_left _ _).trans hp.le
  have ht : |p.2| ≤ 1 := (le_max_right _ _).trans hp.le
  have htb := abs_le.mp ht
  unfold lat21
  split_ifs
  · exact ⟨supNorm_nonneg _, by linarith⟩
  · exact ⟨by linarith, by linarith [supNorm_nonneg p.1]⟩
  · exact ⟨by linarith, by linarith⟩

private lemma lat21_eq_zero_iff {p : Euc 2 × ℝ} (hp : supNorm21 p = 1) :
    lat21 p = 0 ↔ p.1 = 0 ∧ p.2 = -1 := by
  have hx : supNorm p.1 ≤ 1 := (le_max_left _ _).trans hp.le
  have htb := abs_le.mp ((le_max_right _ _).trans hp.le)
  unfold lat21
  split_ifs with h1 h2
  · rw [supNorm_eq_zero]; exact ⟨fun hx0 => ⟨hx0, h1⟩, fun h => h.1⟩
  · constructor
    · intro h; linarith [supNorm_nonneg p.1]
    · rintro ⟨_, ht⟩; linarith
  · constructor
    · intro h; linarith
    · rintro ⟨_, ht⟩; exact False.elim (h1 ht)

private lemma lat21_eq_four_iff {p : Euc 2 × ℝ} (hp : supNorm21 p = 1) :
    lat21 p = 4 ↔ p.1 = 0 ∧ p.2 = 1 := by
  have hx : supNorm p.1 ≤ 1 := (le_max_left _ _).trans hp.le
  have htb := abs_le.mp ((le_max_right _ _).trans hp.le)
  unfold lat21
  split_ifs with h1 h2
  · constructor
    · intro h; linarith
    · rintro ⟨_, ht⟩; linarith
  · constructor
    · intro h; exact ⟨supNorm_eq_zero.mp (by linarith), h2⟩
    · rintro ⟨hx0, _⟩; rw [hx0, supNorm_zero]; norm_num
  · constructor
    · intro h; linarith
    · rintro ⟨_, ht⟩; exact False.elim (h2 ht)

private lemma cube21BdryWarp_supNorm21 {a b : ℝ} (ha0 : 0 < a) (ha4 : a < 4)
    (hb0 : 0 < b) (hb4 : b < 4) {p : Euc 2 × ℝ} (hp : supNorm21 p = 1) :
    supNorm21 (cube21BdryWarp a b p) = 1 := by
  obtain ⟨hl0, hl4⟩ := lat21_bounds hp
  set L := plLat a b (lat21 p)
  have hL0 : 0 ≤ L := plLat_nonneg ha0 ha4 hb0 hb4 hl0
  have hL4 : L ≤ 4 := plLat_le_four ha0 ha4 hb0 hb4 hl4
  unfold cube21BdryWarp
  change supNorm21 (if L ≤ 1 then _ else if L ≤ 3 then _ else _) = 1
  split_ifs with h1 hx0 h2 hx0'
  · simp [supNorm21, supNorm_zero]
  · have hpos : 0 < supNorm p.1 := lt_of_le_of_ne (supNorm_nonneg p.1) (Ne.symm hx0)
    change max (supNorm ((L / supNorm p.1) • p.1)) |(-1 : ℝ)| = 1
    rw [supNorm_smul, abs_of_nonneg (div_nonneg hL0 hpos.le), div_mul_cancel₀ _ hpos.ne', abs_neg, abs_one]
    exact max_eq_right h1
  · have hxpos : 0 < supNorm p.1 := by
      by_contra hle
      have hx0 : p.1 = 0 := supNorm_eq_zero.mp (le_antisymm (not_lt.mp hle) (supNorm_nonneg p.1))
      have ht1 : |p.2| = 1 := by
        have h := hp; unfold supNorm21 at h; rw [hx0, supNorm_zero, max_eq_right (abs_nonneg _)] at h; exact h
      rcases eq_or_eq_neg_of_abs_eq ht1 with ht | ht
      · have hlat : lat21 p = 4 := (lat21_eq_four_iff hp).mpr ⟨hx0, ht⟩
        have hL4' : L = 4 := (plLat_eq_four_iff ha0 ha4 hb0 hb4 hl4).mpr hlat
        linarith
      · have hlat : lat21 p = 0 := (lat21_eq_zero_iff hp).mpr ⟨hx0, ht⟩
        have hL0' : L = 0 := (plLat_eq_zero_iff ha0 ha4 hb0 hb4 hl0).mpr hlat
        linarith
    change max (supNorm ((1 / supNorm p.1) • p.1)) |L - 2| = 1
    rw [supNorm_smul, abs_of_pos (div_pos one_pos hxpos), one_div_mul_cancel hxpos.ne']
    have habs : |L - 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact max_eq_left habs
  · simp [supNorm21, supNorm_zero]
  · have hpos : 0 < supNorm p.1 := lt_of_le_of_ne (supNorm_nonneg p.1) (Ne.symm hx0')
    change max (supNorm (((4 - L) / supNorm p.1) • p.1)) |(1 : ℝ)| = 1
    rw [supNorm_smul, abs_of_nonneg (div_nonneg (by linarith) hpos.le), div_mul_cancel₀ _ hpos.ne', abs_one]
    exact max_eq_right (by linarith)

private lemma lat21_cube21BdryWarp {a b : ℝ} (ha0 : 0 < a) (ha4 : a < 4)
    (hb0 : 0 < b) (hb4 : b < 4) {p : Euc 2 × ℝ} (hp : supNorm21 p = 1) :
    lat21 (cube21BdryWarp a b p) = plLat a b (lat21 p) := by
  obtain ⟨hl0, hl4⟩ := lat21_bounds hp
  set L := plLat a b (lat21 p)
  have hL0 : 0 ≤ L := plLat_nonneg ha0 ha4 hb0 hb4 hl0
  have hL4 : L ≤ 4 := plLat_le_four ha0 ha4 hb0 hb4 hl4
  unfold cube21BdryWarp
  change lat21 (if L ≤ 1 then _ else if L ≤ 3 then _ else _) = L
  split_ifs with h1 hx0 h2 hx0'
  · have hx : p.1 = 0 := supNorm_eq_zero.mp hx0
    have ht1 : |p.2| = 1 := by
      have h := hp; unfold supNorm21 at h; rw [hx, supNorm_zero, max_eq_right (abs_nonneg _)] at h; exact h
    rcases eq_or_eq_neg_of_abs_eq ht1 with ht | ht
    · exfalso
      have hL4' : L = 4 := (plLat_eq_four_iff ha0 ha4 hb0 hb4 hl4).mpr ((lat21_eq_four_iff hp).mpr ⟨hx, ht⟩)
      linarith
    · have hL0' : L = 0 := (plLat_eq_zero_iff ha0 ha4 hb0 hb4 hl0).mpr ((lat21_eq_zero_iff hp).mpr ⟨hx, ht⟩)
      simp [lat21, supNorm_zero, hL0']
  · have hpos : 0 < supNorm p.1 := lt_of_le_of_ne (supNorm_nonneg p.1) (Ne.symm hx0)
    change (if (-1 : ℝ) = -1 then supNorm ((L / supNorm p.1) • p.1) else _) = L
    rw [ite_eq_left rfl, supNorm_smul, abs_of_nonneg (div_nonneg hL0 hpos.le), div_mul_cancel₀ _ hpos.ne']
  · push Not at h1
    have hxpos : 0 < supNorm p.1 := by
      by_contra hle
      have hx : p.1 = 0 := supNorm_eq_zero.mp (le_antisymm (not_lt.mp hle) (supNorm_nonneg p.1))
      have ht1 : |p.2| = 1 := by
        have h := hp; unfold supNorm21 at h; rw [hx, supNorm_zero, max_eq_right (abs_nonneg _)] at h; exact h
      rcases eq_or_eq_neg_of_abs_eq ht1 with ht | ht
      · have hL4' : L = 4 := (plLat_eq_four_iff ha0 ha4 hb0 hb4 hl4).mpr ((lat21_eq_four_iff hp).mpr ⟨hx, ht⟩)
        linarith
      · have hL0' : L = 0 := (plLat_eq_zero_iff ha0 ha4 hb0 hb4 hl0).mpr ((lat21_eq_zero_iff hp).mpr ⟨hx, ht⟩)
        linarith
    have hne1 : L - 2 ≠ -1 := by linarith
    change (if L - 2 = -1 then _ else if L - 2 = 1 then 4 - supNorm ((1 / supNorm p.1) • p.1) else 2 + (L - 2)) = L
    rw [ite_eq_right hne1]
    split_ifs with h3
    · rw [supNorm_smul, abs_of_pos (div_pos one_pos hxpos), one_div_mul_cancel hxpos.ne']; linarith
    · ring
  · have hx : p.1 = 0 := supNorm_eq_zero.mp hx0'
    have ht1 : |p.2| = 1 := by
      have h := hp; unfold supNorm21 at h; rw [hx, supNorm_zero, max_eq_right (abs_nonneg _)] at h; exact h
    rcases eq_or_eq_neg_of_abs_eq ht1 with ht | ht
    · have hL4' : L = 4 := (plLat_eq_four_iff ha0 ha4 hb0 hb4 hl4).mpr ((lat21_eq_four_iff hp).mpr ⟨hx, ht⟩)
      change (if (1 : ℝ) = -1 then _ else if (1 : ℝ) = 1 then 4 - supNorm (0 : Euc 2) else _) = L
      rw [ite_eq_right (by norm_num), ite_eq_left rfl, supNorm_zero, hL4']; norm_num
    · exfalso
      have hL0' : L = 0 := (plLat_eq_zero_iff ha0 ha4 hb0 hb4 hl0).mpr ((lat21_eq_zero_iff hp).mpr ⟨hx, ht⟩)
      linarith
  · have hpos : 0 < supNorm p.1 := lt_of_le_of_ne (supNorm_nonneg p.1) (Ne.symm hx0')
    change (if (1 : ℝ) = -1 then _ else if (1 : ℝ) = 1 then 4 - supNorm (((4 - L) / supNorm p.1) • p.1) else _) = L
    rw [ite_eq_right (by norm_num : (1 : ℝ) ≠ -1), ite_eq_left rfl]
    rw [supNorm_smul, abs_of_nonneg (div_nonneg (by linarith) hpos.le), div_mul_cancel₀ _ hpos.ne']; ring

private lemma cube21BdryWarp_inv {a b : ℝ} (ha0 : 0 < a) (ha4 : a < 4)
    (hb0 : 0 < b) (hb4 : b < 4) {p : Euc 2 × ℝ} (hp : supNorm21 p = 1) :
    cube21BdryWarp b a (cube21BdryWarp a b p) = p := by
  set q := cube21BdryWarp a b p
  have hq : supNorm21 q = 1 := cube21BdryWarp_supNorm21 ha0 ha4 hb0 hb4 hp
  have hlat_q : lat21 q = plLat a b (lat21 p) := lat21_cube21BdryWarp ha0 ha4 hb0 hb4 hp
  have hL_back : plLat b a (lat21 q) = lat21 p := by rw [hlat_q]; exact plLat_inv ha0 ha4 hb0 hb4
  obtain ⟨hl0, hl4⟩ := lat21_bounds hp
  set L := plLat a b (lat21 p)
  have hL0 : 0 ≤ L := plLat_nonneg ha0 ha4 hb0 hb4 hl0
  have hL4 : L ≤ 4 := plLat_le_four ha0 ha4 hb0 hb4 hl4
  -- Direction of `q.1` is a positive scalar multiple of `p.1` whenever `p.1 ≠ 0`:
  have hq_dir : ∀ (hp0 : p.1 ≠ 0), ∃ c : ℝ, 0 < c ∧ q.1 = c • p.1 := by
    intro hp0
    have hsn_pos : 0 < supNorm p.1 := supNorm_pos_of_ne_zero hp0
    have hlat_pos : 0 < lat21 p := lt_of_le_of_ne hl0 (Ne.symm fun h => hp0 ((lat21_eq_zero_iff hp).mp h).1)
    have hlat_lt4 : lat21 p < 4 := lt_of_le_of_ne hl4 (fun h => hp0 ((lat21_eq_four_iff hp).mp h).1)
    have hL_pos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm fun h => hlat_pos.ne' ((plLat_eq_zero_iff ha0 ha4 hb0 hb4 hl0).mp h))
    have hL_lt4 : L < 4 := lt_of_le_of_ne hL4 (fun h => hlat_lt4.ne ((plLat_eq_four_iff ha0 ha4 hb0 hb4 hl4).mp h))
    dsimp only [q, cube21BdryWarp]
    change ∃ c > 0, (if L ≤ 1 then (if supNorm p.1 = 0 then (0 : Euc 2) else (L / supNorm p.1) • p.1, (-1 : ℝ))
      else if L ≤ 3 then ((1 / supNorm p.1) • p.1, L - 2)
      else (if supNorm p.1 = 0 then (0 : Euc 2) else ((4 - L) / supNorm p.1) • p.1, (1 : ℝ))).1 = c • p.1
    split_ifs with h1 hx0 h2 hx0'
    · exact False.elim (hsn_pos.ne' hx0)
    · exact ⟨L / supNorm p.1, div_pos hL_pos hsn_pos, rfl⟩
    · exact ⟨1 / supNorm p.1, div_pos one_pos hsn_pos, rfl⟩
    · exact False.elim (hsn_pos.ne' hx0')
    · exact ⟨(4 - L) / supNorm p.1, div_pos (by linarith) hsn_pos, rfl⟩
  by_cases hp0 : p.1 = 0
  · have ht1 : |p.2| = 1 := by
      have h := hp; unfold supNorm21 at h; rw [hp0, supNorm_zero, max_eq_right (abs_nonneg _)] at h; exact h
    rcases eq_or_eq_neg_of_abs_eq ht1 with ht | ht
    · have hlat4 : lat21 p = 4 := (lat21_eq_four_iff hp).mpr ⟨hp0, ht⟩
      have hL4' : L = 4 := (plLat_eq_four_iff ha0 ha4 hb0 hb4 hl4).mpr hlat4
      have hq_eq : q = (0, 1) := by
        dsimp only [q, cube21BdryWarp]; change (if L ≤ 1 then _ else if L ≤ 3 then _ else _) = (0, 1)
        rw [hL4']; norm_num; simp [hp0, supNorm_zero]
      unfold cube21BdryWarp
      change (if plLat b a (lat21 q) ≤ 1 then _ else if plLat b a (lat21 q) ≤ 3 then _ else _) = p
      rw [hL_back, hlat4, hq_eq]; norm_num; exact Prod.ext hp0.symm ht.symm
    · have hlat0 : lat21 p = 0 := (lat21_eq_zero_iff hp).mpr ⟨hp0, ht⟩
      have hL0' : L = 0 := (plLat_eq_zero_iff ha0 ha4 hb0 hb4 hl0).mpr hlat0
      have hq_eq : q = (0, -1) := by
        dsimp only [q, cube21BdryWarp]; change (if L ≤ 1 then _ else if L ≤ 3 then _ else _) = (0, -1)
        rw [hL0']; norm_num; simp [hp0, supNorm_zero]
      unfold cube21BdryWarp
      change (if plLat b a (lat21 q) ≤ 1 then _ else if plLat b a (lat21 q) ≤ 3 then _ else _) = p
      rw [hL_back, hlat0, hq_eq]; norm_num; exact Prod.ext hp0.symm ht.symm
  · obtain ⟨c, hc_pos, hq1⟩ := hq_dir hp0
    have hsn_p : 0 < supNorm p.1 := supNorm_pos_of_ne_zero hp0
    have hsn_q : supNorm q.1 = c * supNorm p.1 := by rw [hq1, supNorm_smul, abs_of_pos hc_pos]
    have hsn_q_pos : 0 < supNorm q.1 := by rw [hsn_q]; exact mul_pos hc_pos hsn_p
    have hscale : ∀ α : ℝ, (α / supNorm q.1) • q.1 = (α / supNorm p.1) • p.1 := fun α => by
      rw [hsn_q, hq1, smul_smul]; congr 1; field_simp [hc_pos.ne', hsn_p.ne']
    have hunit : (1 / supNorm q.1) • q.1 = (1 / supNorm p.1) • p.1 := hscale 1
    unfold cube21BdryWarp
    change (if plLat b a (lat21 q) ≤ 1 then _ else if plLat b a (lat21 q) ≤ 3 then _ else _) = p
    rw [hL_back]
    have htb := abs_le.mp ((le_max_right _ _).trans hp.le)
    have hxp : supNorm p.1 ≤ 1 := (le_max_left _ _).trans hp.le
    by_cases ht_neg : p.2 = -1
    · have hlat : lat21 p = supNorm p.1 := by unfold lat21; rw [ite_eq_left ht_neg]
      rw [hlat, ite_eq_left hxp, ite_eq_right hsn_q_pos.ne', hscale, div_self hsn_p.ne', one_smul]
      exact Prod.ext rfl ht_neg.symm
    · by_cases ht_pos : p.2 = 1
      · have hlat : lat21 p = 4 - supNorm p.1 := by
          unfold lat21; rw [ite_eq_right ht_neg, ite_eq_left ht_pos]
        have hgt3 : 3 < 4 - supNorm p.1 ∨ supNorm p.1 = 1 := by
          rcases eq_or_lt_of_le hxp with h1 | hlt
          · exact Or.inr h1
          · exact Or.inl (by linarith)
        rcases hgt3 with hgt | h1
        · rw [hlat, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right hsn_q_pos.ne',
            hscale]
          have : (4 - (4 - supNorm p.1)) / supNorm p.1 = 1 := by field_simp [hsn_p.ne']; ring
          rw [this, one_smul]; exact Prod.ext rfl ht_pos.symm
        · rw [hlat, h1]; norm_num
          rw [← one_div, hunit, h1, div_one, one_smul]; exact Prod.ext rfl ht_pos.symm
      · have hx1 : supNorm p.1 = 1 := by
          have hlt : |p.2| < 1 := lt_of_le_of_ne (abs_le.mpr htb) fun h => by
            rcases eq_or_eq_neg_of_abs_eq h with h' | h'
            · exact ht_pos h'
            · exact ht_neg h'
          have h := hp; unfold supNorm21 at h
          rcases max_choice (supNorm p.1) |p.2| with hm | hm
          · rw [hm] at h; exact h
          · rw [hm] at h; linarith
        have hlat : lat21 p = 2 + p.2 := by unfold lat21; rw [ite_eq_right ht_neg, ite_eq_right ht_pos]
        have hgt1 : 1 < 2 + p.2 := by
          have : -1 < p.2 := lt_of_le_of_ne htb.1 (Ne.symm ht_neg); linarith
        have hle3 : 2 + p.2 ≤ 3 := by linarith
        rw [hlat, ite_eq_right (not_le.mpr hgt1), ite_eq_left hle3, hunit, hx1, div_one, one_smul]
        exact Prod.ext rfl (by ring)

private lemma continuousOn_lat21 : ContinuousOn lat21 {p : Euc 2 × ℝ | supNorm21 p = 1} := by
  let S_bot : Set (Euc 2 × ℝ) := {p | supNorm21 p = 1 ∧ p.2 = -1}
  let S_mid : Set (Euc 2 × ℝ) := {p | supNorm21 p = 1 ∧ supNorm p.1 = 1}
  let S_top : Set (Euc 2 × ℝ) := {p | supNorm21 p = 1 ∧ p.2 = 1}
  have hcl_bd : IsClosed {p : Euc 2 × ℝ | supNorm21 p = 1} := isClosed_eq continuous_supNorm21 continuous_const
  have hS_bot : IsClosed S_bot := hcl_bd.inter (isClosed_eq continuous_snd continuous_const)
  have hS_mid : IsClosed S_mid := hcl_bd.inter (isClosed_eq (continuous_supNorm.comp continuous_fst) continuous_const)
  have hS_top : IsClosed S_top := hcl_bd.inter (isClosed_eq continuous_snd continuous_const)
  have hcov : {p : Euc 2 × ℝ | supNorm21 p = 1} ⊆ S_bot ∪ S_mid ∪ S_top := fun p hp => by
    change supNorm21 p = 1 at hp
    rcases max_choice (supNorm p.1) |p.2| with hm | hm
    · exact Or.inl (Or.inr ⟨hp, hm.symm.trans hp⟩)
    · have habs1 : |p.2| = 1 := hm.symm.trans hp
      rcases eq_or_eq_neg_of_abs_eq habs1 with ht | ht
      · exact Or.inr ⟨hp, ht⟩
      · exact Or.inl (Or.inl ⟨hp, ht⟩)
  have hc_bot : ContinuousOn lat21 S_bot :=
    (continuous_supNorm.comp continuous_fst).continuousOn.congr fun p hp => by
      change lat21 p = supNorm p.1; unfold lat21; rw [ite_eq_left hp.2]
  have hc_mid : ContinuousOn lat21 S_mid :=
    (continuous_const.add continuous_snd).continuousOn.congr fun p hp => by
      change lat21 p = 2 + p.2; unfold lat21
      split_ifs with h1 h2
      · rw [hp.2, h1]; norm_num
      · rw [hp.2, h2]; norm_num
      · rfl
  have hc_top : ContinuousOn lat21 S_top :=
    (continuous_const.sub (continuous_supNorm.comp continuous_fst)).continuousOn.congr fun p hp => by
      change lat21 p = 4 - supNorm p.1; unfold lat21
      rw [ite_eq_right (by rw [hp.2]; norm_num : p.2 ≠ -1), ite_eq_left hp.2]
  exact ((hc_bot.union_of_isClosed hc_mid hS_bot hS_mid).union_of_isClosed hc_top
    (hS_bot.union hS_mid) hS_top).mono hcov

private lemma continuousOn_cube21BdryWarp {a b : ℝ} (ha0 : 0 < a) (ha4 : a < 4)
    (hb0 : 0 < b) (hb4 : b < 4) :
    ContinuousOn (cube21BdryWarp a b) {p : Euc 2 × ℝ | supNorm21 p = 1} := by
  let B : Set (Euc 2 × ℝ) := {p | supNorm21 p = 1}
  let Lfun : Euc 2 × ℝ → ℝ := fun p => plLat a b (lat21 p)
  have hL_cont : ContinuousOn Lfun B := (plLat_continuous ha0 ha4).comp_continuousOn continuousOn_lat21
  have hB_cl : IsClosed B := isClosed_eq continuous_supNorm21 continuous_const
  let B₁ : Set (Euc 2 × ℝ) := B ∩ {p | Lfun p ≤ 1}
  let B₂ : Set (Euc 2 × ℝ) := B ∩ {p | 1 ≤ Lfun p ∧ Lfun p ≤ 3}
  let B₃ : Set (Euc 2 × ℝ) := B ∩ {p | 3 ≤ Lfun p}
  have hB₁_cl : IsClosed B₁ := hL_cont.preimage_isClosed_of_isClosed hB_cl isClosed_Iic
  have hB₂_cl : IsClosed B₂ := hL_cont.preimage_isClosed_of_isClosed hB_cl isClosed_Icc
  have hB₃_cl : IsClosed B₃ := hL_cont.preimage_isClosed_of_isClosed hB_cl isClosed_Ici
  have hcov : B ⊆ B₁ ∪ B₂ ∪ B₃ := fun p hp => by
    by_cases h1 : Lfun p ≤ 1
    · exact Or.inl (Or.inl ⟨hp, h1⟩)
    · by_cases h2 : Lfun p ≤ 3
      · exact Or.inl (Or.inr ⟨hp, le_of_not_ge h1, h2⟩)
      · exact Or.inr ⟨hp, le_of_not_ge h2⟩
  -- Continuity on `B₁` (squeeze at south pole `p = (0, -1)` where `Lfun p = 0`):
  have hc₁ : ContinuousOn (cube21BdryWarp a b) B₁ := by
    intro p hp
    have hpB : supNorm21 p = 1 := hp.1
    have hpL : Lfun p ≤ 1 := hp.2
    by_cases hx0 : supNorm p.1 = 0
    · have hp1 : p.1 = 0 := supNorm_eq_zero.mp hx0
      have ht1 : |p.2| = 1 := by
        have h := hpB; unfold supNorm21 at h; rw [hp1, supNorm_zero, max_eq_right (abs_nonneg _)] at h; exact h
      have ht : p.2 = -1 := by
        rcases eq_or_eq_neg_of_abs_eq ht1 with h | h
        · exfalso
          have hL4 : Lfun p = 4 := (plLat_eq_four_iff ha0 ha4 hb0 hb4 (lat21_bounds hpB).2).mpr
            ((lat21_eq_four_iff hpB).mpr ⟨hp1, h⟩)
          linarith
        · exact h
      have hL0 : Lfun p = 0 := (plLat_eq_zero_iff ha0 ha4 hb0 hb4 (lat21_bounds hpB).1).mpr
        ((lat21_eq_zero_iff hpB).mpr ⟨hp1, ht⟩)
      have hval : cube21BdryWarp a b p = (0, -1) := by
        unfold cube21BdryWarp; change (if Lfun p ≤ 1 then _ else _) = (0, -1)
        rw [ite_eq_left hpL, ite_eq_left hx0]
      rw [ContinuousWithinAt, hval, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hL_at : ContinuousWithinAt Lfun B₁ p := (hL_cont.mono inter_subset_left) p hp
      rw [ContinuousWithinAt, hL0, Metric.tendsto_nhdsWithin_nhds] at hL_at
      obtain ⟨δ, hδ_pos, hδ⟩ := hL_at (ε / 2) (by positivity)
      refine ⟨δ, hδ_pos, fun q hq hqdist => ?_⟩
      have hqB : supNorm21 q = 1 := hq.1
      have hqL : Lfun q ≤ 1 := hq.2
      have hLq_lt : |Lfun q| < ε / 2 := by simpa [Real.dist_eq] using hδ hq hqdist
      have hLq_nn : 0 ≤ Lfun q := plLat_nonneg ha0 ha4 hb0 hb4 (lat21_bounds hqB).1
      have hLq_le : Lfun q < ε / 2 := by rwa [abs_of_nonneg hLq_nn] at hLq_lt
      have hfq : cube21BdryWarp a b q = (if supNorm q.1 = 0 then 0 else (Lfun q / supNorm q.1) • q.1, -1) := by
        unfold cube21BdryWarp; change (if Lfun q ≤ 1 then _ else _) = _; rw [ite_eq_left hqL]
      rw [hfq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_zero_right]
      split_ifs with hqx0
      · simpa using hε
      · have hpos : 0 < supNorm q.1 := lt_of_le_of_ne (supNorm_nonneg q.1) (Ne.symm hqx0)
        have hsqrt : Real.sqrt (2 : ℕ) ≤ 2 := by
          have : ((2 : ℕ) : ℝ) ≤ 2 ^ 2 := by norm_num
          exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_sq (by norm_num)])
        have h1 : ‖(Lfun q / supNorm q.1) • q.1‖ ≤ 2 * Lfun q := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hLq_nn hpos.le)]
          calc (Lfun q / supNorm q.1) * ‖q.1‖
              ≤ (Lfun q / supNorm q.1) * (2 * supNorm q.1) := by
                refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hLq_nn hpos.le)
                exact (norm_le_sqrt_mul_supNorm q.1).trans
                  (mul_le_mul_of_nonneg_right hsqrt (supNorm_nonneg q.1))
            _ = 2 * Lfun q := by field_simp [hpos.ne']
        linarith
    · have hpos : 0 < supNorm p.1 := lt_of_le_of_ne (supNorm_nonneg p.1) (Ne.symm hx0)
      have hopen : {q : Euc 2 × ℝ | 0 < supNorm q.1} ∈ 𝓝 p :=
        (isOpen_lt continuous_const (continuous_supNorm.comp continuous_fst)).mem_nhds hpos
      have hf_at : ContinuousWithinAt (fun q : Euc 2 × ℝ => ((Lfun q / supNorm q.1) • q.1, (-1 : ℝ))) B₁ p := by
        refine ContinuousWithinAt.prodMk ?_ continuousWithinAt_const
        exact (((hL_cont.mono inter_subset_left) p hp).div
          ((continuous_supNorm.comp continuous_fst).continuousAt.continuousWithinAt) hx0).smul
          continuous_fst.continuousAt.continuousWithinAt
      refine hf_at.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with q hq_pos hqB
        have hqL : Lfun q ≤ 1 := hqB.2
        have hqp : 0 < supNorm q.1 := hq_pos
        change cube21BdryWarp a b q = ((Lfun q / supNorm q.1) • q.1, -1)
        unfold cube21BdryWarp; change (if Lfun q ≤ 1 then _ else _) = _
        rw [ite_eq_left hqL, ite_eq_right hqp.ne']
      · unfold cube21BdryWarp; change (if Lfun p ≤ 1 then _ else _) = _
        rw [ite_eq_left hpL, ite_eq_right hx0]
  -- Continuity on `B₂`: `supNorm q.1 > 0` everywhere on `B₂`!
  have hc₂ : ContinuousOn (cube21BdryWarp a b) B₂ := by
    have hpos_on : ∀ q ∈ B₂, supNorm q.1 ≠ 0 := fun q hq hx0 => by
      have hqB : supNorm21 q = 1 := hq.1
      have hq1 : q.1 = 0 := supNorm_eq_zero.mp hx0
      have ht1 : |q.2| = 1 := by
        have h := hqB; unfold supNorm21 at h; rw [hq1, supNorm_zero, max_eq_right (abs_nonneg _)] at h; exact h
      rcases eq_or_eq_neg_of_abs_eq ht1 with ht | ht
      · have hL4 : Lfun q = 4 := (plLat_eq_four_iff ha0 ha4 hb0 hb4 (lat21_bounds hqB).2).mpr
          ((lat21_eq_four_iff hqB).mpr ⟨hq1, ht⟩)
        linarith [hq.2.2]
      · have hL0 : Lfun q = 0 := (plLat_eq_zero_iff ha0 ha4 hb0 hb4 (lat21_bounds hqB).1).mpr
          ((lat21_eq_zero_iff hqB).mpr ⟨hq1, ht⟩)
        linarith [hq.2.1]
    have hf : ContinuousOn (fun q : Euc 2 × ℝ => ((1 / supNorm q.1) • q.1, Lfun q - 2)) B₂ :=
      ((continuousOn_const.div (continuous_supNorm.comp continuous_fst).continuousOn hpos_on).smul
        continuousOn_fst).prodMk ((hL_cont.mono inter_subset_left).sub continuousOn_const)
    refine hf.congr fun q hq => ?_
    change cube21BdryWarp a b q = ((1 / supNorm q.1) • q.1, Lfun q - 2)
    unfold cube21BdryWarp; change (if Lfun q ≤ 1 then _ else if Lfun q ≤ 3 then _ else _) = _
    by_cases h1 : Lfun q ≤ 1
    · have hEq : Lfun q = 1 := le_antisymm h1 hq.2.1
      rw [ite_eq_left h1, ite_eq_right (hpos_on q hq)]
      change ((Lfun q / supNorm q.1) • q.1, (-1 : ℝ)) = ((1 / supNorm q.1) • q.1, Lfun q - 2)
      rw [hEq]
      exact Prod.ext rfl (by norm_num)
    · rw [ite_eq_right h1, ite_eq_left hq.2.2]
  -- Continuity on `B₃` (squeeze at north pole `p = (0, 1)` where `Lfun p = 4`):
  have hc₃ : ContinuousOn (cube21BdryWarp a b) B₃ := by
    intro p hp
    have hpB : supNorm21 p = 1 := hp.1
    have hpL : 3 ≤ Lfun p := hp.2
    by_cases hx0 : supNorm p.1 = 0
    · have hp1 : p.1 = 0 := supNorm_eq_zero.mp hx0
      have ht1 : |p.2| = 1 := by
        have h := hpB; unfold supNorm21 at h; rw [hp1, supNorm_zero, max_eq_right (abs_nonneg _)] at h; exact h
      have ht : p.2 = 1 := by
        rcases eq_or_eq_neg_of_abs_eq ht1 with h | h
        · exact h
        · exfalso
          have hL0 : Lfun p = 0 := (plLat_eq_zero_iff ha0 ha4 hb0 hb4 (lat21_bounds hpB).1).mpr
            ((lat21_eq_zero_iff hpB).mpr ⟨hp1, h⟩)
          linarith
      have hL4 : Lfun p = 4 := (plLat_eq_four_iff ha0 ha4 hb0 hb4 (lat21_bounds hpB).2).mpr
        ((lat21_eq_four_iff hpB).mpr ⟨hp1, ht⟩)
      have hval : cube21BdryWarp a b p = (0, 1) := by
        unfold cube21BdryWarp; change (if Lfun p ≤ 1 then _ else if Lfun p ≤ 3 then _ else _) = (0, 1)
        rw [hL4]; norm_num; simp [hx0]
      rw [ContinuousWithinAt, hval, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hL_at : ContinuousWithinAt Lfun B₃ p := (hL_cont.mono inter_subset_left) p hp
      rw [ContinuousWithinAt, hL4, Metric.tendsto_nhdsWithin_nhds] at hL_at
      obtain ⟨δ, hδ_pos, hδ⟩ := hL_at (min (ε / 2) (1 / 2)) (lt_min (by positivity) (by norm_num))
      refine ⟨δ, hδ_pos, fun q hq hqdist => ?_⟩
      have hqB : supNorm21 q = 1 := hq.1
      have hLq_lt : |Lfun q - 4| < min (ε / 2) (1 / 2) := by simpa [Real.dist_eq] using hδ hq hqdist
      have hLq_le4 : Lfun q ≤ 4 := plLat_le_four ha0 ha4 hb0 hb4 (lat21_bounds hqB).2
      have h4mL_lt : 4 - Lfun q < min (ε / 2) (1 / 2) := by
        have habs : |Lfun q - 4| = 4 - Lfun q := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        rwa [habs] at hLq_lt
      have hLq_gt3 : 3 < Lfun q := by linarith [lt_of_lt_of_le h4mL_lt (min_le_right _ _)]
      have hfq : cube21BdryWarp a b q =
          (if supNorm q.1 = 0 then 0 else ((4 - Lfun q) / supNorm q.1) • q.1, 1) := by
        unfold cube21BdryWarp; change (if Lfun q ≤ 1 then _ else if Lfun q ≤ 3 then _ else _) = _
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
      rw [hfq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_zero_right]
      split_ifs with hqx0
      · simpa using hε
      · have hpos : 0 < supNorm q.1 := lt_of_le_of_ne (supNorm_nonneg q.1) (Ne.symm hqx0)
        have hsqrt : Real.sqrt (2 : ℕ) ≤ 2 := by
          have : ((2 : ℕ) : ℝ) ≤ 2 ^ 2 := by norm_num
          exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_sq (by norm_num)])
        have h1 : ‖((4 - Lfun q) / supNorm q.1) • q.1‖ ≤ 2 * (4 - Lfun q) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hpos.le)]
          calc ((4 - Lfun q) / supNorm q.1) * ‖q.1‖
              ≤ ((4 - Lfun q) / supNorm q.1) * (2 * supNorm q.1) := by
                refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith) hpos.le)
                exact (norm_le_sqrt_mul_supNorm q.1).trans
                  (mul_le_mul_of_nonneg_right hsqrt (supNorm_nonneg q.1))
            _ = 2 * (4 - Lfun q) := by field_simp [hpos.ne']
        have hlt_half : 4 - Lfun q < ε / 2 := lt_of_lt_of_le h4mL_lt (min_le_left _ _)
        linarith
    · have hpos : 0 < supNorm p.1 := lt_of_le_of_ne (supNorm_nonneg p.1) (Ne.symm hx0)
      have hopen : {q : Euc 2 × ℝ | 0 < supNorm q.1} ∈ 𝓝 p :=
        (isOpen_lt continuous_const (continuous_supNorm.comp continuous_fst)).mem_nhds hpos
      have hf_at : ContinuousWithinAt (fun q : Euc 2 × ℝ => (((4 - Lfun q) / supNorm q.1) • q.1, (1 : ℝ))) B₃ p := by
        refine ContinuousWithinAt.prodMk ?_ continuousWithinAt_const
        exact (((continuousWithinAt_const.sub ((hL_cont.mono inter_subset_left) p hp)).div
          ((continuous_supNorm.comp continuous_fst).continuousAt.continuousWithinAt) hx0).smul
          continuous_fst.continuousAt.continuousWithinAt)
      have hcongr : ∀ q ∈ B₃, 0 < supNorm q.1 →
          cube21BdryWarp a b q = (((4 - Lfun q) / supNorm q.1) • q.1, 1) := fun q hq hqp => by
        have hqL : 3 ≤ Lfun q := hq.2
        unfold cube21BdryWarp; change (if Lfun q ≤ 1 then _ else if Lfun q ≤ 3 then _ else _) = _
        by_cases h3 : Lfun q ≤ 3
        · have hEq : Lfun q = 3 := le_antisymm h3 hqL
          rw [ite_eq_right (by linarith), ite_eq_left h3]
          change ((1 / supNorm q.1) • q.1, Lfun q - 2) = (((4 - Lfun q) / supNorm q.1) • q.1, 1)
          rw [hEq]
          exact Prod.ext (by norm_num) (by norm_num)
        · rw [ite_eq_right (by linarith), ite_eq_right h3, ite_eq_right hqp.ne']
      refine hf_at.congr_of_eventuallyEq ?_ (hcongr p hp hpos)
      filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with q hq_pos hqB
      exact hcongr q hqB hq_pos
  exact ((hc₁.union_of_isClosed hc₂ hB₁_cl hB₂_cl).union_of_isClosed hc₃ (hB₁_cl.union hB₂_cl) hB₃_cl).mono hcov

/-- Radial extension of `cube21BdryWarp a b` to the full 3-cube `{supNorm21 p ≤ 1}`. -/
def cube21WarpFun (a b : ℝ) (p : Euc 2 × ℝ) : Euc 2 × ℝ :=
  let r := supNorm21 p
  if r = 0 then (0, 0)
  else
    let w := cube21BdryWarp a b ((1 / r) • p.1, p.2 / r)
    (r • w.1, r * w.2)

private lemma cube21WarpFun_supNorm21 {a b : ℝ} (ha0 : 0 < a) (ha4 : a < 4)
    (hb0 : 0 < b) (hb4 : b < 4) (p : Euc 2 × ℝ) :
    supNorm21 (cube21WarpFun a b p) = supNorm21 p := by
  unfold cube21WarpFun
  by_cases hr : supNorm21 p = 0
  · rw [ite_eq_left hr, hr]; simp [supNorm21, supNorm_zero]
  · rw [ite_eq_right hr]
    have hrpos : 0 < supNorm21 p := lt_of_le_of_ne (supNorm21_nonneg p) (Ne.symm hr)
    have hunit : supNorm21 ((1 / supNorm21 p) • p.1, p.2 / supNorm21 p) = 1 := by
      have h : ((1 / supNorm21 p) • p.1, p.2 / supNorm21 p) =
          ((1 / supNorm21 p) • p.1, (1 / supNorm21 p) * p.2) := Prod.ext rfl (by ring)
      rw [h, supNorm21_smul (div_nonneg zero_le_one hrpos.le), one_div_mul_cancel hrpos.ne']
    rw [supNorm21_smul hrpos.le, cube21BdryWarp_supNorm21 ha0 ha4 hb0 hb4 hunit, mul_one]

private lemma cube21WarpFun_inv {a b : ℝ} (ha0 : 0 < a) (ha4 : a < 4)
    (hb0 : 0 < b) (hb4 : b < 4) (p : Euc 2 × ℝ) :
    cube21WarpFun b a (cube21WarpFun a b p) = p := by
  by_cases hr : supNorm21 p = 0
  · have hp0 : p = 0 := supNorm21_eq_zero.mp hr
    rw [hp0]; unfold cube21WarpFun; simp [supNorm21, supNorm_zero]
  · have hrpos : 0 < supNorm21 p := lt_of_le_of_ne (supNorm21_nonneg p) (Ne.symm hr)
    set q := cube21WarpFun a b p
    have hq_r : supNorm21 q = supNorm21 p := cube21WarpFun_supNorm21 ha0 ha4 hb0 hb4 p
    have hunit : supNorm21 ((1 / supNorm21 p) • p.1, p.2 / supNorm21 p) = 1 := by
      have h : ((1 / supNorm21 p) • p.1, p.2 / supNorm21 p) =
          ((1 / supNorm21 p) • p.1, (1 / supNorm21 p) * p.2) := Prod.ext rfl (by ring)
      rw [h, supNorm21_smul (div_nonneg zero_le_one hrpos.le), one_div_mul_cancel hrpos.ne']
    have hq_def : q = (supNorm21 p • (cube21BdryWarp a b ((1 / supNorm21 p) • p.1, p.2 / supNorm21 p)).1,
        supNorm21 p * (cube21BdryWarp a b ((1 / supNorm21 p) • p.1, p.2 / supNorm21 p)).2) := by
      dsimp only [q]; unfold cube21WarpFun; rw [ite_eq_right hr]
    have hq_normed : ((1 / supNorm21 q) • q.1, q.2 / supNorm21 q) =
        cube21BdryWarp a b ((1 / supNorm21 p) • p.1, p.2 / supNorm21 p) := by
      rw [hq_r, hq_def]; apply Prod.ext
      · dsimp only; rw [smul_smul, one_div_mul_cancel hrpos.ne', one_smul]
      · dsimp only; exact mul_div_cancel_left₀ _ hrpos.ne'
    unfold cube21WarpFun
    change (if supNorm21 q = 0 then (0, 0) else _) = p
    rw [ite_eq_right (hq_r ▸ hr), hq_normed, cube21BdryWarp_inv ha0 ha4 hb0 hb4 hunit, hq_r]
    apply Prod.ext
    · dsimp only; rw [smul_smul, mul_one_div_cancel hrpos.ne', one_smul]
    · dsimp only; exact mul_div_cancel₀ _ hrpos.ne'

private lemma continuous_cube21WarpFun {a b : ℝ} (ha0 : 0 < a) (ha4 : a < 4)
    (hb0 : 0 < b) (hb4 : b < 4) : Continuous (cube21WarpFun a b) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hr : supNorm21 p = 0
  · have hp0 : p = 0 := supNorm21_eq_zero.mp hr
    subst hp0
    have hf0 : cube21WarpFun a b 0 = 0 := by unfold cube21WarpFun; simp [supNorm21, supNorm_zero]
    rw [ContinuousAt, hf0, Metric.tendsto_nhds_nhds]
    intro ε hε
    refine ⟨ε / 3, by positivity, fun q hq => ?_⟩
    have hsn_q : supNorm21 q ≤ ‖q‖ := max_le ((supNorm_le_norm q.1).trans (le_max_left _ _))
      (Real.norm_eq_abs q.2 ▸ le_max_right ‖q.1‖ ‖q.2‖)
    have hfq_norm : ‖cube21WarpFun a b q‖ ≤ 2 * supNorm21 q := by
      have hsn := cube21WarpFun_supNorm21 ha0 ha4 hb0 hb4 q
      have hsqrt : Real.sqrt (2 : ℕ) ≤ 2 := by
        have : ((2 : ℕ) : ℝ) ≤ 2 ^ 2 := by norm_num
        exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_sq (by norm_num)])
      have h1 : ‖(cube21WarpFun a b q).1‖ ≤ 2 * supNorm21 q := by
        rw [← hsn]
        exact (norm_le_sqrt_mul_supNorm _).trans
          ((mul_le_mul_of_nonneg_right hsqrt (supNorm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
      have h2 : ‖(cube21WarpFun a b q).2‖ ≤ 2 * supNorm21 q := by
        rw [← hsn, Real.norm_eq_abs]
        have : |(cube21WarpFun a b q).2| ≤ supNorm21 (cube21WarpFun a b q) := le_max_right _ _
        linarith [supNorm21_nonneg (cube21WarpFun a b q)]
      exact max_le h1 h2
    rw [dist_zero_right] at hq ⊢
    linarith [supNorm21_nonneg q]
  · have hrpos : 0 < supNorm21 p := lt_of_le_of_ne (supNorm21_nonneg p) (Ne.symm hr)
    have hopen : {q : Euc 2 × ℝ | 0 < supNorm21 q} ∈ 𝓝 p :=
      (isOpen_lt continuous_const continuous_supNorm21).mem_nhds hrpos
    let normMap : Euc 2 × ℝ → Euc 2 × ℝ := fun q => ((1 / supNorm21 q) • q.1, q.2 / supNorm21 q)
    have hnm_at : ContinuousAt normMap p :=
      ((continuousAt_const.div continuous_supNorm21.continuousAt hr).smul continuous_fst.continuousAt).prodMk
        (continuous_snd.continuousAt.div continuous_supNorm21.continuousAt hr)
    have hnm_mem : ∀ᶠ q in 𝓝 p, normMap q ∈ {w : Euc 2 × ℝ | supNorm21 w = 1} := by
      filter_upwards [hopen] with q hqp
      change supNorm21 ((1 / supNorm21 q) • q.1, q.2 / supNorm21 q) = 1
      have h : ((1 / supNorm21 q) • q.1, q.2 / supNorm21 q) =
          ((1 / supNorm21 q) • q.1, (1 / supNorm21 q) * q.2) := Prod.ext rfl (by ring)
      rw [h, supNorm21_smul (div_nonneg zero_le_one hqp.le), one_div_mul_cancel hqp.ne']
    have hw_at : ContinuousAt (fun q => cube21BdryWarp a b (normMap q)) p := by
      have hmem_p : normMap p ∈ {w : Euc 2 × ℝ | supNorm21 w = 1} := hnm_mem.self_of_nhds
      exact ((continuousOn_cube21BdryWarp ha0 ha4 hb0 hb4) (normMap p) hmem_p).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within normMap hnm_at.tendsto hnm_mem)
    have hf_at : ContinuousAt (fun q => (supNorm21 q • (cube21BdryWarp a b (normMap q)).1,
        supNorm21 q * (cube21BdryWarp a b (normMap q)).2)) p :=
      (continuous_supNorm21.continuousAt.smul (continuous_fst.continuousAt.comp hw_at)).prodMk
        (continuous_supNorm21.continuousAt.mul (continuous_snd.continuousAt.comp hw_at))
    refine hf_at.congr ?_
    filter_upwards [hopen] with q hqp
    dsimp only [cube21WarpFun, normMap]; rw [ite_eq_right hqp.ne']

/-- **Southern-Cap Stretching Homeomorphism `modelH3CapStretchHomeo hr₀ hr₀1 : ModelH3 ≃ₜ ModelH3`**:
Fixes `y` identically, maps `ModelAttach3` onto `ModelAttach3`, `ModelBelt3` onto `ModelBelt3`,
`attachingSphereH3` onto `attachingSphereH3`, and stretches the southern sub-cap
`{supNorm x ≤ r₀, z = 1/3}` literally onto `{supNorm x ≤ 1, z = 1/3}` via `((1 / r₀) • x, y, 1/3)`! -/
def modelH3CapStretchHomeo {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ < 1) : ModelH3 ≃ₜ ModelH3 :=
  have hr₀4 : r₀ < 4 := by linarith
  let toCube : ModelH3 → (Euc 2 × ℝ) × Euc 2 := fun q => ((q.1.1, 3 * q.1.2.2 - 2), q.1.2.1)
  let fwd : ModelH3 → ModelH3 := fun q =>
    let w := cube21WarpFun r₀ 1 (q.1.1, 3 * q.1.2.2 - 2)
    have hsn : supNorm21 w ≤ 1 := by
      rw [cube21WarpFun_supNorm21 hr₀ hr₀4 one_pos (by norm_num)]
      exact max_le q.2.1 (abs_le.mpr ⟨by linarith [q.2.2.2.1], by linarith [q.2.2.2.2]⟩)
    ⟨(w.1, q.1.2.1, (w.2 + 2) / 3), (le_max_left _ _).trans hsn, q.2.2.1,
      by linarith [(abs_le.mp ((le_max_right _ _).trans hsn)).1],
      by linarith [(abs_le.mp ((le_max_right _ _).trans hsn)).2]⟩
  let bwd : ModelH3 → ModelH3 := fun q =>
    let w := cube21WarpFun 1 r₀ (q.1.1, 3 * q.1.2.2 - 2)
    have hsn : supNorm21 w ≤ 1 := by
      rw [cube21WarpFun_supNorm21 one_pos (by norm_num) hr₀ hr₀4]
      exact max_le q.2.1 (abs_le.mpr ⟨by linarith [q.2.2.2.1], by linarith [q.2.2.2.2]⟩)
    ⟨(w.1, q.1.2.1, (w.2 + 2) / 3), (le_max_left _ _).trans hsn, q.2.2.1,
      by linarith [(abs_le.mp ((le_max_right _ _).trans hsn)).1],
      by linarith [(abs_le.mp ((le_max_right _ _).trans hsn)).2]⟩
  { toFun := fwd
    invFun := bwd
    left_inv := fun q => Subtype.ext <| by
      dsimp only [fwd, bwd]
      have hz : 3 * ((cube21WarpFun r₀ 1 (q.1.1, 3 * q.1.2.2 - 2)).2 + 2) / 3 - 2 =
          (cube21WarpFun r₀ 1 (q.1.1, 3 * q.1.2.2 - 2)).2 := by ring
      have hz' : 3 * (((cube21WarpFun r₀ 1 (q.1.1, 3 * q.1.2.2 - 2)).2 + 2) / 3) - 2 =
          (cube21WarpFun r₀ 1 (q.1.1, 3 * q.1.2.2 - 2)).2 := by ring
      rw [hz', cube21WarpFun_inv hr₀ hr₀4 one_pos (by norm_num)]
      exact Prod.ext rfl (Prod.ext rfl (by ring))
    right_inv := fun q => Subtype.ext <| by
      dsimp only [fwd, bwd]
      have hz' : 3 * (((cube21WarpFun 1 r₀ (q.1.1, 3 * q.1.2.2 - 2)).2 + 2) / 3) - 2 =
          (cube21WarpFun 1 r₀ (q.1.1, 3 * q.1.2.2 - 2)).2 := by ring
      rw [hz', cube21WarpFun_inv one_pos (by norm_num) hr₀ hr₀4]
      exact Prod.ext rfl (Prod.ext rfl (by ring))
    continuous_toFun := continuous_induced_rng.mpr <| by
      have hw : Continuous (fun q : ModelH3 => cube21WarpFun r₀ 1 (q.1.1, 3 * q.1.2.2 - 2)) :=
        (continuous_cube21WarpFun hr₀ hr₀4 one_pos (by norm_num)).comp
          ((continuous_fst.comp continuous_subtype_val).prodMk
            ((continuous_const.mul (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))).sub
              continuous_const))
      exact (continuous_fst.comp hw).prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
          (((continuous_snd.comp hw).add continuous_const).div_const 3))
    continuous_invFun := continuous_induced_rng.mpr <| by
      have hw : Continuous (fun q : ModelH3 => cube21WarpFun 1 r₀ (q.1.1, 3 * q.1.2.2 - 2)) :=
        (continuous_cube21WarpFun one_pos (by norm_num) hr₀ hr₀4).comp
          ((continuous_fst.comp continuous_subtype_val).prodMk
            ((continuous_const.mul (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))).sub
              continuous_const))
      exact (continuous_fst.comp hw).prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
          (((continuous_snd.comp hw).add continuous_const).div_const 3)) }

lemma modelH3CapStretchHomeo_snd_fst {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ < 1) (q : ModelH3) :
    (modelH3CapStretchHomeo hr₀ hr₀1 q).1.2.1 = q.1.2.1 := rfl

lemma modelH3CapStretchHomeo_mem_ModelAttach3 {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ < 1) (q : ModelH3) :
    (modelH3CapStretchHomeo hr₀ hr₀1 q).1 ∈ ModelAttach3 ↔ q.1 ∈ ModelAttach3 := by
  have hiff : ∀ p : ModelH3, p.1 ∈ ModelAttach3 ↔ supNorm21 (p.1.1, 3 * p.1.2.2 - 2) = 1 := fun p => by
    have hsn : supNorm21 (p.1.1, 3 * p.1.2.2 - 2) ≤ 1 :=
      max_le p.2.1 (abs_le.mpr ⟨by linarith [p.2.2.2.1], by linarith [p.2.2.2.2]⟩)
    simp only [ModelAttach3, mem_ofPred_eq, supNorm21]
    constructor
    · rintro ⟨_, h1 | h2 | h3⟩
      · exact le_antisymm hsn (h1 ▸ le_max_left _ _)
      · have : |3 * p.1.2.2 - 2| = 1 := by rw [h2]; norm_num
        exact le_antisymm hsn (this ▸ le_max_right _ _)
      · have : |3 * p.1.2.2 - 2| = 1 := by rw [h3]; norm_num
        exact le_antisymm hsn (this ▸ le_max_right _ _)
    · intro h
      refine ⟨p.2, ?_⟩
      rcases max_choice (supNorm p.1.1) |3 * p.1.2.2 - 2| with hm | hm
      · exact Or.inl (hm ▸ h)
      · rcases eq_or_eq_neg_of_abs_eq (hm ▸ h) with h' | h'
        · exact Or.inr (Or.inr (by linarith))
        · exact Or.inr (Or.inl (by linarith))
  rw [hiff, hiff]
  change supNorm21 ((cube21WarpFun r₀ 1 (q.1.1, 3 * q.1.2.2 - 2)).1,
    3 * (((cube21WarpFun r₀ 1 (q.1.1, 3 * q.1.2.2 - 2)).2 + 2) / 3) - 2) = 1 ↔ _
  have hz : 3 * (((cube21WarpFun r₀ 1 (q.1.1, 3 * q.1.2.2 - 2)).2 + 2) / 3) - 2 =
      (cube21WarpFun r₀ 1 (q.1.1, 3 * q.1.2.2 - 2)).2 := by ring
  rw [hz, Prod.mk.eta, cube21WarpFun_supNorm21 hr₀ (by linarith) one_pos (by norm_num)]

lemma modelH3CapStretchHomeo_mem_ModelBelt3 {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ < 1) (q : ModelH3) :
    (modelH3CapStretchHomeo hr₀ hr₀1 q).1 ∈ ModelBelt3 ↔ q.1 ∈ ModelBelt3 := by
  simp only [ModelBelt3, mem_ofPred_eq, modelH3CapStretchHomeo_snd_fst]
  exact ⟨fun h => ⟨q.2, h.2⟩, fun h => ⟨(modelH3CapStretchHomeo hr₀ hr₀1 q).2, h.2⟩⟩

lemma modelH3CapStretchHomeo_apply_southCap {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ < 1)
    {x y : Euc 2} (hx : supNorm x ≤ r₀) (hy : supNorm y ≤ 1) :
    (modelH3CapStretchHomeo hr₀ hr₀1 ⟨(x, y, 1 / 3), hx.trans hr₀1.le, hy, le_rfl, by norm_num⟩).1 =
      ((1 / r₀) • x, y, 1 / 3) := by
  have hz : (3 * (1 / 3 : ℝ) - 2) = -1 := by norm_num
  have hsn : supNorm21 (x, (-1 : ℝ)) = 1 := by
    unfold supNorm21; rw [abs_neg, abs_one]; exact max_eq_right (hx.trans hr₀1.le)
  have hw : cube21WarpFun r₀ 1 (x, 3 * (1 / 3 : ℝ) - 2) = ((1 / r₀) • x, -1) := by
    rw [hz]
    unfold cube21WarpFun
    rw [ite_eq_right (by rw [hsn]; exact one_ne_zero), hsn, div_one, one_smul, div_one]
    dsimp only
    rw [one_smul, one_mul]
    unfold cube21BdryWarp lat21
    simp only [ite_true]
    have hpl : plLat r₀ 1 (supNorm x) = (1 / r₀) * supNorm x := by
      unfold plLat; rw [ite_eq_left hx]
    rw [hpl]
    have hle1 : (1 / r₀) * supNorm x ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hx (div_nonneg zero_le_one hr₀.le)
      rwa [one_div_mul_cancel hr₀.ne'] at this
    rw [ite_eq_left hle1]
    refine Prod.ext ?_ rfl
    split_ifs with hx0
    · rw [supNorm_eq_zero.mp hx0, smul_zero]
    · congr 1; field_simp [hr₀.ne', hx0]
  change ((cube21WarpFun r₀ 1 (x, 3 * (1 / 3 : ℝ) - 2)).1, y,
    ((cube21WarpFun r₀ 1 (x, 3 * (1 / 3 : ℝ) - 2)).2 + 2) / 3) = ((1 / r₀) • x, y, 1 / 3)
  rw [hw]; exact Prod.ext rfl (Prod.ext rfl (by norm_num))

/-! ### Part 1D — Explicit Closed-Form 45° L-Corner Collar Homeomorphism -/

/-- L-shaped corner collar `{p ∈ [0, 1]² | p.1 ≤ 1/2 ∨ p.2 ≤ 1/2}`. -/
def LCorner : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ (p.1 ≤ 1 / 2 ∨ p.2 ≤ 1 / 2)}

private def cornerCollarFwd (p : Icc (-1 : ℝ) 1 × Icc (0 : ℝ) (1 / 2)) : ℝ × ℝ :=
  if p.1.1 ≤ 0 then (p.2.1, p.2.1 + (-p.1.1) * (1 - p.2.1))
  else (p.2.1 + p.1.1 * (1 - p.2.1), p.2.1)

private def cornerCollarBwd (q : LCorner) : ℝ × ℝ :=
  if q.1.1 ≤ q.1.2 then (-((q.1.2 - q.1.1) / (1 - q.1.1)), q.1.1)
  else ((q.1.1 - q.1.2) / (1 - q.1.2), q.1.2)

private lemma cornerCollarFwd_mem (p : Icc (-1 : ℝ) 1 × Icc (0 : ℝ) (1 / 2)) :
    cornerCollarFwd p ∈ LCorner := by
  have hu1 := p.1.2.1; have hu2 := p.1.2.2
  have ht1 := p.2.2.1; have ht2 := p.2.2.2
  unfold cornerCollarFwd LCorner
  split_ifs with h
  · exact ⟨ht1, by linarith, by nlinarith, by nlinarith, Or.inl ht2⟩
  · exact ⟨by nlinarith, by nlinarith, ht1, by linarith, Or.inr ht2⟩

private lemma cornerCollarBwd_mem (q : LCorner) :
    (cornerCollarBwd q).1 ∈ Icc (-1 : ℝ) 1 ∧ (cornerCollarBwd q).2 ∈ Icc (0 : ℝ) (1 / 2) := by
  rcases q.2 with ⟨hr0, hr1, hs0, hs1, hmin⟩
  unfold cornerCollarBwd
  split_ifs with h
  · have hr_half : q.1.1 ≤ 1 / 2 := hmin.elim id (fun hs => h.trans hs)
    have hden : 0 < 1 - q.1.1 := by linarith
    have hdiv_nn : 0 ≤ (q.1.2 - q.1.1) / (1 - q.1.1) := div_nonneg (by linarith) hden.le
    have hdiv_le : (q.1.2 - q.1.1) / (1 - q.1.1) ≤ 1 := (div_le_one hden).mpr (by linarith)
    exact ⟨⟨by linarith, by linarith⟩, ⟨hr0, hr_half⟩⟩
  · push Not at h
    have hs_half : q.1.2 ≤ 1 / 2 := hmin.elim (fun hr => by linarith) id
    have hden : 0 < 1 - q.1.2 := by linarith
    have hdiv_nn : 0 ≤ (q.1.1 - q.1.2) / (1 - q.1.2) := div_nonneg (by linarith) hden.le
    have hdiv_le : (q.1.1 - q.1.2) / (1 - q.1.2) ≤ 1 := (div_le_one hden).mpr (by linarith)
    exact ⟨⟨by linarith, hdiv_le⟩, ⟨hs0, hs_half⟩⟩

private lemma continuous_cornerCollarFwd : Continuous cornerCollarFwd := by
  let A₁ : Set (Icc (-1 : ℝ) 1 × Icc (0 : ℝ) (1 / 2)) := {p | p.1.1 ≤ 0}
  let A₂ : Set (Icc (-1 : ℝ) 1 × Icc (0 : ℝ) (1 / 2)) := {p | 0 ≤ p.1.1}
  have hA₁ : IsClosed A₁ := isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
  have hA₂ : IsClosed A₂ := isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
  have hc₁ : ContinuousOn cornerCollarFwd A₁ :=
    ((continuous_subtype_val.comp continuous_snd).prodMk
      ((continuous_subtype_val.comp continuous_snd).add
        (((continuous_subtype_val.comp continuous_fst).neg).mul
          ((continuous_const : Continuous fun _ => (1 : ℝ)).sub (continuous_subtype_val.comp continuous_snd))))).continuousOn.congr
      fun p hp => by unfold cornerCollarFwd; rw [ite_eq_left (show p.1.1 ≤ 0 from hp)]; rfl
  have hc₂ : ContinuousOn cornerCollarFwd A₂ :=
    (((continuous_subtype_val.comp continuous_snd).add
        ((continuous_subtype_val.comp continuous_fst).mul
          ((continuous_const : Continuous fun _ => (1 : ℝ)).sub (continuous_subtype_val.comp continuous_snd)))).prodMk
      (continuous_subtype_val.comp continuous_snd)).continuousOn.congr
      fun p hp => by
        unfold cornerCollarFwd
        by_cases h : p.1.1 ≤ 0
        · have h0 : p.1.1 = 0 := le_antisymm h hp
          rw [ite_eq_left h]; exact Prod.ext (by simp [h0]) (by simp [h0])
        · rw [ite_eq_right h]; rfl
  exact continuousOn_univ.mp ((hc₁.union_of_isClosed hc₂ hA₁ hA₂).mono fun p _ => le_total p.1.1 0)

private lemma continuous_cornerCollarBwd : Continuous cornerCollarBwd := by
  let B₁ : Set LCorner := {q | q.1.1 ≤ q.1.2}
  let B₂ : Set LCorner := {q | q.1.2 ≤ q.1.1}
  have hB₁ : IsClosed B₁ := isClosed_le (continuous_fst.comp continuous_subtype_val) (continuous_snd.comp continuous_subtype_val)
  have hB₂ : IsClosed B₂ := isClosed_le (continuous_snd.comp continuous_subtype_val) (continuous_fst.comp continuous_subtype_val)
  have hden₁ : ∀ q ∈ B₁, 1 - q.1.1 ≠ 0 := fun q hq => by
    have : q.1.1 ≤ 1 / 2 := q.2.2.2.2.2.elim id (fun hs => hq.trans hs)
    linarith
  have hden₂ : ∀ q ∈ B₂, 1 - q.1.2 ≠ 0 := fun q hq => by
    have : q.1.2 ≤ 1 / 2 := q.2.2.2.2.2.elim (fun hr => hq.trans hr) id
    linarith
  have hc₁ : ContinuousOn cornerCollarBwd B₁ :=
    (((((continuous_snd.comp continuous_subtype_val).sub (continuous_fst.comp continuous_subtype_val)).continuousOn.div
        ((continuous_const : Continuous fun _ => (1 : ℝ)).sub (continuous_fst.comp continuous_subtype_val)).continuousOn hden₁).neg).prodMk
      (continuous_fst.comp continuous_subtype_val).continuousOn).congr
      fun q hq => by unfold cornerCollarBwd; rw [ite_eq_left (show q.1.1 ≤ q.1.2 from hq)]; rfl
  have hc₂ : ContinuousOn cornerCollarBwd B₂ :=
    ((((continuous_fst.comp continuous_subtype_val).sub (continuous_snd.comp continuous_subtype_val)).continuousOn.div
        ((continuous_const : Continuous fun _ => (1 : ℝ)).sub (continuous_snd.comp continuous_subtype_val)).continuousOn hden₂).prodMk
      (continuous_snd.comp continuous_subtype_val).continuousOn).congr
      fun q hq => by
        unfold cornerCollarBwd
        by_cases h : q.1.1 ≤ q.1.2
        · have heq : q.1.1 = q.1.2 := le_antisymm h hq
          rw [ite_eq_left h]; exact Prod.ext (by simp [heq]) (by simp [heq])
        · rw [ite_eq_right h]; rfl
  exact continuousOn_univ.mp ((hc₁.union_of_isClosed hc₂ hB₁ hB₂).mono fun q _ => le_total q.1.1 q.1.2)

/-- **Closed-Form 45° L-Corner Collar Homeomorphism**:
Maps `[-1, 1]_u × [0, 1/2]_t` homeomorphically onto `LCorner ⊆ [0, 1]²` with:
- `t = 0`: `u ∈ [-1, 0] ↦ (0, -u)` and `u ∈ [0, 1] ↦ (u, 0)`,
- `u = -1`: `(t, 1)` (left seam = `Lo` exterior collar),
- `u = 1`: `(1, t)` (right seam = `Hi` outer tube),
- `t = 1/2`: outer L-boundary `({1/2} × [1/2, 1]) ∪ ([1/2, 1] × {1/2})`! -/
def cornerCollarHomeo : (Icc (-1 : ℝ) 1 × Icc (0 : ℝ) (1 / 2)) ≃ₜ LCorner where
  toFun p := ⟨cornerCollarFwd p, cornerCollarFwd_mem p⟩
  invFun q := (⟨(cornerCollarBwd q).1, (cornerCollarBwd_mem q).1⟩, ⟨(cornerCollarBwd q).2, (cornerCollarBwd_mem q).2⟩)
  left_inv p := by
    have ht_ne : 1 - p.2.1 ≠ 0 := by linarith [p.2.2.2]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · dsimp only [cornerCollarBwd, cornerCollarFwd]
      split_ifs with h1 h2
      · field_simp [ht_ne]; ring
      · have : p.1.1 = 0 := by nlinarith [p.2.2.2]
        rw [this]; simp
      · have : p.1.1 = 0 := by nlinarith [p.2.2.2]
        rw [this]; simp
      · field_simp [ht_ne]; ring
    · dsimp only [cornerCollarBwd, cornerCollarFwd]
      split_ifs with h1 h2
      · rfl
      · have : p.1.1 = 0 := by nlinarith [p.2.2.2]
        rw [this]; simp
      · have : p.1.1 = 0 := by nlinarith [p.2.2.2]
        rw [this]; simp
      · rfl
  right_inv q := Subtype.ext <| by
    rcases q.2 with ⟨_, _, _, _, hmin⟩
    dsimp only [cornerCollarFwd, cornerCollarBwd]
    split_ifs with h1 h2 h3
    · have hden : 1 - q.1.1 ≠ 0 := by
        have := hmin.elim id (fun hs => h1.trans hs); linarith
      refine Prod.ext rfl ?_
      dsimp only; rw [neg_neg, div_mul_cancel₀ _ hden]; ring
    · exfalso
      have hden : 0 < 1 - q.1.1 := by
        have := hmin.elim id (fun hs => h1.trans hs); linarith
      have hnn : 0 ≤ (q.1.2 - q.1.1) / (1 - q.1.1) := div_nonneg (by linarith) hden.le
      linarith
    · exfalso
      have hden : 0 < 1 - q.1.2 := by
        have := hmin.elim (fun hr => by linarith) id; linarith
      have hpos : 0 < (q.1.1 - q.1.2) / (1 - q.1.2) := div_pos (by linarith) hden
      linarith
    · have hden : 1 - q.1.2 ≠ 0 := by
        have := hmin.elim (fun hr => by linarith) id; linarith
      refine Prod.ext ?_ rfl
      dsimp only; rw [div_mul_cancel₀ _ hden]; ring
  continuous_toFun := Continuous.subtype_mk continuous_cornerCollarFwd _
  continuous_invFun :=
    (Continuous.subtype_mk (continuous_fst.comp continuous_cornerCollarBwd) _).prodMk
      (Continuous.subtype_mk (continuous_snd.comp continuous_cornerCollarBwd) _)

lemma cornerCollarHomeo_left_seam (t : Icc (0 : ℝ) (1 / 2)) :
    (cornerCollarHomeo (⟨-1, le_rfl, by norm_num⟩, t)).1 = (t.1, 1) := by
  change cornerCollarFwd (⟨-1, le_rfl, by norm_num⟩, t) = (t.1, 1)
  unfold cornerCollarFwd; rw [ite_eq_left (by norm_num : (-1 : ℝ) ≤ 0)]; exact Prod.ext rfl (by ring)

lemma cornerCollarHomeo_right_seam (t : Icc (0 : ℝ) (1 / 2)) :
    (cornerCollarHomeo (⟨1, by norm_num, le_rfl⟩, t)).1 = (1, t.1) := by
  change cornerCollarFwd (⟨1, by norm_num, le_rfl⟩, t) = (1, t.1)
  unfold cornerCollarFwd; rw [ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0)]; exact Prod.ext (by ring) rfl

lemma cornerCollarHomeo_bottom_left (u : Icc (-1 : ℝ) 1) (hu : u.1 ≤ 0) :
    (cornerCollarHomeo (u, ⟨0, le_rfl, by norm_num⟩)).1 = (0, -u.1) := by
  change cornerCollarFwd (u, ⟨0, le_rfl, by norm_num⟩) = (0, -u.1)
  unfold cornerCollarFwd; rw [ite_eq_left hu]; exact Prod.ext rfl (by ring)

lemma cornerCollarHomeo_bottom_right (u : Icc (-1 : ℝ) 1) (hu : 0 ≤ u.1) :
    (cornerCollarHomeo (u, ⟨0, le_rfl, by norm_num⟩)).1 = (u.1, 0) := by
  change cornerCollarFwd (u, ⟨0, le_rfl, by norm_num⟩) = (u.1, 0)
  unfold cornerCollarFwd
  by_cases h : u.1 ≤ 0
  · have h0 : u.1 = 0 := le_antisymm h hu
    rw [ite_eq_left h, h0]; simp
  · rw [ite_eq_right h]; exact Prod.ext (by ring) rfl

end Part1ModelHandleReparametrizations

/-! ## Part 2 — Compactly Supported `C¹` Transverse Graph Straightening, Alignment & `y`-Expansion -/

section Part2C1TransverseAlignmentAndYExpand

/-- **Compactly Supported `C¹` Transverse Graph Straightening Isotopy on `Euc 2 × Euc 2`
(`exists_compact_c1_graph_straighten_isotopy_4d`)**:
Given a local diffeomorphism `Φ : Euc 2 × Euc 2 → Euc 2 × Euc 2` with `Φ (0, 0) = (0, 0)`,
invertible strict derivative `L`, and transverse first-block `A₀ : Euc 2 ≃L[ℝ] Euc 2`
(`HasStrictFDerivAt (fun x => (Φ (x, 0)).1) A₀ 0`), constructs a compactly supported isotopy
`H_gr : GlobalIsotopy (Euc 2 × Euc 2)` (supported in `{‖u‖ < R ∧ ‖v‖ < R}`) such that:
1. `(H_gr.homeo t p).1 = p.1` (preserves first coordinate),
2. `H_gr.homeo t (0, v) = (0, v)` (fixes `S = {u = 0}` pointwise!),
3. `H_gr.homeo 1 ∘ Φ` has invertible strict derivative `L'` at `(0, 0)`,
4. `(H_gr.homeo 1 (Φ (x, 0))).2 = 0` for `‖x‖ ≤ r_T`, AND inside `{‖u‖ ≤ r_box ∧ ‖v‖ ≤ r_box}`,
   `H_gr.homeo 1 (Φ (x, 0))` covers `{‖u‖ ≤ r_box, v = 0}`! -/
theorem exists_compact_c1_graph_straighten_isotopy_4d
    (Φ : Euc 2 × Euc 2 → Euc 2 × Euc 2)
    (hΦ0 : Φ (0, 0) = (0, 0))
    (L : (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2))
    (hΦ_strict : HasStrictFDerivAt Φ (L : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (0, 0))
    (A₀ : Euc 2 ≃L[ℝ] Euc 2)
    (hA₀ : HasStrictFDerivAt (fun x : Euc 2 => (Φ (x, 0)).1) (A₀ : Euc 2 →L[ℝ] Euc 2) 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ (H_gr : GlobalIsotopy (Euc 2 × Euc 2))
      (L' : (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2))
      (r_T : ℝ),
      0 < r_T ∧
      (∀ t (p : Euc 2 × Euc 2), (R ≤ ‖p.1‖ ∨ R ≤ ‖p.2‖) → H_gr.homeo t p = p) ∧
      (∀ t (p : Euc 2 × Euc 2), (H_gr.homeo t p).1 = p.1) ∧
      (∀ t (v : Euc 2), H_gr.homeo t (0, v) = (0, v)) ∧
      HasStrictFDerivAt (fun q => H_gr.homeo 1 (Φ q)) (L' : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (0, 0) ∧
      (∀ x : Euc 2, ‖x‖ ≤ r_T → (H_gr.homeo 1 (Φ (x, 0))).2 = 0) := by
  -- Extract strict local inverse `g₁` of `x ↦ (Φ (x, 0)).1` and the `C¹` graph function `γ u := (Φ (g₁ u, 0)).2`:
  have hΦ1_0 : (Φ (0, 0)).1 = 0 := by rw [hΦ0]
  obtain ⟨g₁, hg1_strict, hg1_0, hg1_left⟩ :
      ∃ g₁ : Euc 2 → Euc 2,
        HasStrictFDerivAt g₁ (A₀.symm : Euc 2 →L[ℝ] Euc 2) 0 ∧
        g₁ 0 = 0 ∧
        (∀ᶠ x in 𝓝 (0 : Euc 2), g₁ (Φ (x, 0)).1 = x) :=
    ⟨hA₀.localInverse (fun x => (Φ (x, 0)).1) A₀ 0,
     by simpa [hΦ1_0] using hA₀.to_localInverse,
     by simpa [hΦ1_0] using hA₀.localInverse_apply_image,
     hA₀.eventually_left_inverse⟩
  let inl2 : Euc 2 →L[ℝ] (Euc 2 × Euc 2) := ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)
  let snd2 : (Euc 2 × Euc 2) →L[ℝ] Euc 2 := ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)
  let γ : Euc 2 → Euc 2 := fun u => (Φ (g₁ u, 0)).2
  let Dγ : Euc 2 →L[ℝ] Euc 2 := (snd2.comp (L.toContinuousLinearMap.comp inl2)).comp A₀.symm.toContinuousLinearMap
  have hγ_strict : HasStrictFDerivAt γ Dγ 0 := by
    let k : Euc 2 → Euc 2 × Euc 2 := fun u => (g₁ u, 0)
    have h1 : HasStrictFDerivAt k (inl2.comp A₀.symm.toContinuousLinearMap) 0 := by
      have hc := inl2.hasStrictFDerivAt.comp (0 : Euc 2) hg1_strict
      simpa [k, inl2] using hc
    have h2 : HasStrictFDerivAt (fun u : Euc 2 => Φ (g₁ u, 0))
        (L.toContinuousLinearMap.comp (inl2.comp A₀.symm.toContinuousLinearMap)) 0 := by
      have h0 : k 0 = (0, 0) := Prod.ext hg1_0 rfl
      have hΦ_at : HasStrictFDerivAt Φ (L : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (k 0) := by
        rw [h0]; exact hΦ_strict
      exact hΦ_at.comp (0 : Euc 2) h1
    have h3 : HasStrictFDerivAt (fun u : Euc 2 => (Φ (g₁ u, 0)).2)
        (snd2.comp (L.toContinuousLinearMap.comp (inl2.comp A₀.symm.toContinuousLinearMap))) 0 :=
      snd2.hasStrictFDerivAt.comp (0 : Euc 2) h2
    have hD : snd2.comp (L.toContinuousLinearMap.comp (inl2.comp A₀.symm.toContinuousLinearMap)) = Dγ := by
      ext u; rfl
    rw [hD] at h3; exact h3
  have hγ0 : γ 0 = 0 := by dsimp only [γ]; rw [hg1_0, hΦ0]
  -- Continuity of `γ` on a small closed ball `‖u‖ ≤ δ_u` where `‖γ u‖ ≤ R / 8`:
  obtain ⟨δ_cont, hδc_pos, hδc⟩ := Metric.continuousAt_iff.mp hγ_strict.continuousAt (R / 8) (by positivity)
  have hγ_cont_ev : ∃ δ_ball > 0, ContinuousOn γ (Metric.closedBall 0 δ_ball) := by
    -- Strict differentiability at `0` doesn't guarantee continuity away from `0` unless we use `Φ`?
    -- Wait: `γ` is ONLY guaranteed continuous at `0`, NOT on a ball, UNLESS we use the linear part `Dγ` OR
    -- wait: we have `HasStrictFDerivAt Φ L (0, 0)`, which DOES NOT imply `ContinuousOn Φ` on a ball, wait —
    -- YES IT DOES! `HasStrictFDerivAt` implies local Lipschitz on a neighborhood of `0`!
    have hlip := hγ_strict.isLittleO.bound (by norm_num : (0 : ℝ) < 1)
    rw [nhds_prod_eq] at hlip
    obtain ⟨δ_l, hδl_pos, hδl⟩ := (Metric.nhds_basis_ball.prod_self.eventually_iff).mp hlip
    refine ⟨δ_l / 2, by positivity, ?_⟩
    have hLipOn : LipschitzOnWith (‖Dγ‖₊ + 1) γ (Metric.closedBall 0 (δ_l / 2)) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro u₁ hu₁ u₂ hu₂
      have hu1_lt : u₁ ∈ Metric.ball (0 : Euc 2) δ_l :=
        mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hu₁).trans_lt (by linarith))
      have hu2_lt : u₂ ∈ Metric.ball (0 : Euc 2) δ_l :=
        mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hu₂).trans_lt (by linarith))
      have h1 := hδl (show (u₁, u₂) ∈ Metric.ball (0 : Euc 2) δ_l ×ˢ Metric.ball (0 : Euc 2) δ_l from ⟨hu1_lt, hu2_lt⟩)
      dsimp only at h1
      have hsub : γ u₁ - γ u₂ = (γ u₁ - γ u₂ - Dγ (u₁ - u₂)) + Dγ (u₁ - u₂) := by abel
      rw [dist_eq_norm, dist_eq_norm, hsub]
      have htri := norm_add_le (γ u₁ - γ u₂ - Dγ (u₁ - u₂)) (Dγ (u₁ - u₂))
      have hlin := Dγ.le_opNorm (u₁ - u₂)
      have hcast : ((‖Dγ‖₊ + 1 : ℝ≥0) : ℝ) = ‖Dγ‖ + 1 := by simp
      rw [hcast]; nlinarith
    exact hLipOn.continuousOn
  obtain ⟨δ_ball, hδb_pos, hγ_contOn⟩ := hγ_cont_ev
  let δ_u : ℝ := min (R / 2) (min (δ_cont / 2) (δ_ball / 2))
  have hδu_pos : 0 < δ_u := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδu_lt_R : δ_u < R := (min_le_left _ _).trans_lt (by linarith)
  have hδu_lt_c : δ_u < δ_cont := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hδu_le_b : δ_u ≤ δ_ball := ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)
  -- Fiber-half-contraction vector field `ψ (u, v) = - (radBump δ_u u * radBump R v) • γ u`:
  let ψ : Euc 2 × Euc 2 → Euc 2 := fun p =>
    if ‖p.1‖ ≤ δ_u then -(radBump δ_u p.1 * radBump R p.2) • γ p.1 else 0
  have hψ_cont : Continuous ψ := by
    let C₁ : Set (Euc 2 × Euc 2) := {p | ‖p.1‖ ≤ δ_u}
    let C₂ : Set (Euc 2 × Euc 2) := {p | δ_u ≤ ‖p.1‖}
    have hC₁ : IsClosed C₁ := isClosed_le (continuous_norm.comp continuous_fst) continuous_const
    have hC₂ : IsClosed C₂ := isClosed_le continuous_const (continuous_norm.comp continuous_fst)
    have hc₁ : ContinuousOn ψ C₁ := by
      have hf : ContinuousOn (fun p : Euc 2 × Euc 2 => -(radBump δ_u p.1 * radBump R p.2) • γ p.1) C₁ := by
        have hscal : Continuous (fun p : Euc 2 × Euc 2 => -(radBump δ_u p.1 * radBump R p.2)) :=
          (((continuous_radBump δ_u).comp continuous_fst).mul ((continuous_radBump R).comp continuous_snd)).neg
        have hvec : ContinuousOn (fun p : Euc 2 × Euc 2 => γ p.1) C₁ :=
          hγ_contOn.comp continuousOn_fst fun p hp =>
            mem_closedBall_zero_iff.mpr ((show ‖p.1‖ ≤ δ_u from hp).trans hδu_le_b)
        exact hscal.continuousOn.smul hvec
      exact hf.congr fun p hp => by
        change ψ p = -(radBump δ_u p.1 * radBump R p.2) • γ p.1
        dsimp only [ψ]; rw [ite_eq_left (show ‖p.1‖ ≤ δ_u from hp)]
    have hc₂ : ContinuousOn ψ C₂ :=
      continuousOn_const.congr fun p hp => by
        change ψ p = 0; dsimp only [ψ]
        by_cases h : ‖p.1‖ ≤ δ_u
        · rw [ite_eq_left h, radBump_eq_zero hδu_pos hp, zero_mul, neg_zero, zero_smul]
        · rw [ite_eq_right h]
    exact continuousOn_univ.mp ((hc₁.union_of_isClosed hc₂ hC₁ hC₂).mono fun p _ => le_total ‖p.1‖ δ_u)
  have hψ_lip : ∀ (u v₁ v₂ : Euc 2), ‖ψ (u, v₁) - ψ (u, v₂)‖ ≤ (1 / 2 : ℝ) * ‖v₁ - v₂‖ := by
    intro u v₁ v₂
    dsimp only [ψ]
    split_ifs with hu
    · have hγ_bd : ‖γ u‖ ≤ R / 8 := by
        have h1 := hδc (by rw [dist_zero_right]; exact hu.trans_lt hδu_lt_c)
        rw [hγ0, dist_zero_right] at h1; exact h1.le
      have hsub : -(radBump δ_u u * radBump R v₁) • γ u - -(radBump δ_u u * radBump R v₂) • γ u =
          (radBump δ_u u * (radBump R v₂ - radBump R v₁)) • γ u := by
        rw [← sub_smul]; congr 1; ring
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (radBump_nonneg δ_u u), abs_sub_comm]
      have hlipR : |radBump R v₁ - radBump R v₂| ≤ (2 / R) * ‖v₁ - v₂‖ := radBump_lip hR v₁ v₂
      have hrb : radBump δ_u u ≤ 1 := radBump_le_one δ_u u
      have h1 : radBump δ_u u * |radBump R v₁ - radBump R v₂| ≤ (2 / R) * ‖v₁ - v₂‖ :=
        (mul_le_mul_of_nonneg_right hrb (abs_nonneg _)).trans (by linarith)
      have h2 : (radBump δ_u u * |radBump R v₁ - radBump R v₂|) * ‖γ u‖ ≤
          ((2 / R) * ‖v₁ - v₂‖) * (R / 8) :=
        mul_le_mul h1 hγ_bd (norm_nonneg _) (mul_nonneg (div_nonneg zero_le_two hR.le) (norm_nonneg _))
      have h3 : ((2 / R) * ‖v₁ - v₂‖) * (R / 8) = (1 / 4 : ℝ) * ‖v₁ - v₂‖ := by
        field_simp [hR.ne']; ring
      linarith [norm_nonneg (v₁ - v₂)]
    · rw [sub_self, norm_zero]; positivity
  let H_gr : GlobalIsotopy (Euc 2 × Euc 2) := globalIsotopyOfFiberHalfContraction ψ hψ_cont hψ_lip
  -- Invertible strict derivative `M` of `H_gr.homeo 1` at `(0, 0)`: `M (u, v) = (u, v - Dγ u)`.
  let M_eq : (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p => (p.1, p.2 - Dγ p.1)
        invFun := fun p => (p.1, p.2 + Dγ p.1)
        map_add' := fun p q => Prod.ext rfl (by simp only [Prod.snd_add, Prod.fst_add, map_add]; abel)
        map_smul' := fun c p => Prod.ext rfl (by simp only [Prod.smul_snd, Prod.smul_fst, map_smul, smul_sub, RingHom.id_apply])
        left_inv := fun p => Prod.ext rfl (sub_add_cancel _ _)
        right_inv := fun p => Prod.ext rfl (add_sub_cancel_right _ _) }
  have hHgr_strict : HasStrictFDerivAt (H_gr.homeo 1)
      (M_eq : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (0, 0) := by
    have hM_strict : HasStrictFDerivAt (fun p : Euc 2 × Euc 2 => (p.1, p.2 - γ p.1))
        (M_eq : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (0, 0) := by
      have h1 : HasStrictFDerivAt (fun p : Euc 2 × Euc 2 => p.1)
          (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)) (0, 0) :=
        (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).hasStrictFDerivAt
      have h2 : HasStrictFDerivAt (fun p : Euc 2 × Euc 2 => p.2 - γ p.1)
          (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2) - Dγ.comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)))
          (0, 0) :=
        (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).hasStrictFDerivAt.sub
          (hγ_strict.comp ((0, 0) : Euc 2 × Euc 2) (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).hasStrictFDerivAt)
      have hprod := h1.prodMk h2
      have hlin : (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).prod
          (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2) - Dγ.comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))) =
          (M_eq : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) := by
        ext p <;> rfl
      rw [hlin] at hprod; exact hprod
    refine hM_strict.congr_of_eventuallyEq ?_
    have hopen : {p : Euc 2 × Euc 2 | ‖p.1‖ < δ_u / 2 ∧ ‖p.2‖ < R / 2} ∈ 𝓝 ((0, 0) : Euc 2 × Euc 2) :=
      ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)).mem_nhds
        ⟨by simp; positivity, by simp; positivity⟩
    filter_upwards [hopen] with p ⟨hp1, hp2⟩
    refine Prod.ext rfl ?_
    symm
    change p.2 + (1 : ℝ) • ψ p = p.2 - γ p.1
    dsimp only [ψ]
    rw [ite_eq_left (hp1.le.trans (by linarith)), radBump_eq_one hδu_pos hp1.le,
      radBump_eq_one hR hp2.le, mul_one, one_smul, neg_smul, one_smul, ← sub_eq_add_neg]
  let L' : (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2) := L.trans M_eq
  have hcomp_strict : HasStrictFDerivAt (fun q => H_gr.homeo 1 (Φ q))
      (L' : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (0, 0) := by
    have h1 := (by rw [hΦ0]; exact hHgr_strict :
      HasStrictFDerivAt (H_gr.homeo 1) (M_eq : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (Φ (0, 0))).comp
      ((0, 0) : Euc 2 × Euc 2) hΦ_strict
    exact h1
  -- Small radius `r_T` on which `g₁ (Φ (x, 0)).1 = x` AND `‖(Φ (x, 0)).1‖ ≤ δ_u / 2` AND `‖(Φ (x, 0)).2‖ ≤ R / 2`:
  obtain ⟨δ_l, hδl_pos, hδl⟩ := Metric.eventually_nhds_iff.mp hg1_left
  obtain ⟨δ_Φ, hδΦ_pos, hδΦ⟩ := Metric.continuousAt_iff.mp hΦ_strict.continuousAt
    (min (δ_u / 2) (R / 2)) (lt_min (by positivity) (by positivity))
  let r_T : ℝ := min (δ_l / 2) (δ_Φ / 2)
  have hrT_pos : 0 < r_T := lt_min (by positivity) (by positivity)
  refine ⟨H_gr, L', r_T, hrT_pos, ?_, fun _ _ => rfl, ?_, hcomp_strict, ?_⟩
  · intro t p hp
    refine Prod.ext rfl ?_
    change p.2 + t.1 • ψ p = p.2
    have hψ0 : ψ p = 0 := by
      dsimp only [ψ]
      rcases hp with h1 | h2
      · rw [ite_eq_right (not_le.mpr (hδu_lt_R.trans_le h1))]
      · split_ifs
        · rw [radBump_eq_zero hR h2, mul_zero, neg_zero, zero_smul]
        · rfl
    rw [hψ0, smul_zero, add_zero]
  · intro t v
    refine Prod.ext rfl ?_
    change v + t.1 • ψ (0, v) = v
    have hψ0 : ψ (0, v) = 0 := by
      dsimp only [ψ]; simp only [norm_zero, ite_eq_left hδu_pos.le, hγ0, smul_zero]
    rw [hψ0, smul_zero, add_zero]
  · intro x hx
    have hx_l : dist x 0 < δ_l := by rw [dist_zero_right]; exact hx.trans_lt ((min_le_left _ _).trans_lt (by linarith))
    have hx_Φ : dist (x, (0 : Euc 2)) (0, 0) < δ_Φ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_zero_right]
      exact hx.trans_lt ((min_le_right _ _).trans_lt (by linarith))
    have hΦ_sm : ‖Φ (x, 0)‖ < min (δ_u / 2) (R / 2) := by
      have h := hδΦ hx_Φ; rw [hΦ0, show ((0, 0) : Euc 2 × Euc 2) = 0 from rfl, dist_zero_right] at h; exact h
    have h1 : ‖(Φ (x, 0)).1‖ ≤ δ_u / 2 :=
      ((le_max_left _ _).trans_lt hΦ_sm).le.trans (min_le_left _ _)
    have h2 : ‖(Φ (x, 0)).2‖ ≤ R / 2 :=
      ((le_max_right _ _).trans_lt hΦ_sm).le.trans (min_le_right _ _)
    have hγx : γ (Φ (x, 0)).1 = (Φ (x, 0)).2 := by dsimp only [γ]; rw [hδl hx_l]
    change (Φ (x, 0)).2 + (1 : ℝ) • ψ (Φ (x, 0)) = 0
    dsimp only [ψ]
    rw [ite_eq_left (h1.trans (by linarith)), radBump_eq_one hδu_pos h1, radBump_eq_one hR h2,
      mul_one, one_smul, neg_smul, one_smul, hγx, add_neg_cancel]

/-- **Exact Intersection-Preserving Two-Stage `C¹` Transverse Alignment Theorem**:
Given a subset `T_set ⊆ Euc 2 × Euc 2` meeting `S = {u = 0}` ONLY at `(0, 0)`, and a local `C¹`
diffeomorphism `Φ` whose `{y = 0}`-slice equals `T_set` near `(0, 0)` (continuous and hitting `0`
only at `x = 0` on `closedBall 0 r_loc`), constructs `H_loc : GlobalIsotopy (Euc 2 × Euc 2)`
supported in `{‖u‖ < R ∧ ‖v‖ < R}` aligning
`H_loc.homeo 1 (Φ (x, y)) = (diagSign2 sx x, diagSign2 sy y)` on `{‖x‖ ≤ r₀ ∧ ‖y‖ ≤ r₀}` AND
strictly preserving **`(H_loc.homeo 1 '' T_set) ∩ {p | p.1 = 0} = {(0, 0)}`**! -/
theorem exists_compact_c1_transverse_align_preserving_inter_4d
    (Φ : Euc 2 × Euc 2 → Euc 2 × Euc 2)
    (hΦ0 : Φ (0, 0) = (0, 0))
    (L : (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2))
    (hΦ_strict : HasStrictFDerivAt Φ (L : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (0, 0))
    (A₀ : Euc 2 ≃L[ℝ] Euc 2)
    (hA₀ : HasStrictFDerivAt (fun x : Euc 2 => (Φ (x, 0)).1) (A₀ : Euc 2 →L[ℝ] Euc 2) 0)
    (T_set : Set (Euc 2 × Euc 2))
    (hT_inter_S : T_set ∩ {p : Euc 2 × Euc 2 | p.1 = 0} = {((0 : Euc 2), (0 : Euc 2))})
    {r_img r_dom : ℝ} (hrimg : 0 < r_img)
    (hT_local : ∀ p : Euc 2 × Euc 2, ‖p‖ < r_img →
      p ∈ T_set → ∃ x : Euc 2, ‖x‖ ≤ r_dom ∧ Φ (x, 0) = p)
    (hΦ_T_cont : ContinuousOn (fun x : Euc 2 => Φ (x, 0)) (Metric.closedBall 0 r_dom))
    (hΦ_T_zero : ∀ x : Euc 2, ‖x‖ ≤ r_dom → Φ (x, 0) = (0, 0) → x = 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ (H_loc : GlobalIsotopy (Euc 2 × Euc 2)) (r₀ : ℝ) (sx sy : Bool),
      0 < r₀ ∧ r₀ ≤ R / 4 ∧
      (∀ t (p : Euc 2 × Euc 2), (R ≤ ‖p.1‖ ∨ R ≤ ‖p.2‖) → H_loc.homeo t p = p) ∧
      (∀ t, H_loc.homeo t (0, 0) = (0, 0)) ∧
      (∀ (x y : Euc 2), ‖x‖ ≤ r₀ → ‖y‖ ≤ r₀ →
        H_loc.homeo 1 (Φ (x, y)) = (diagSign2 sx x, diagSign2 sy y)) ∧
      ((H_loc.homeo 1 '' T_set) ∩ {p : Euc 2 × Euc 2 | p.1 = 0} = {((0 : Euc 2), (0 : Euc 2))}) := by
  obtain ⟨H_gr, L', r_T, hrT_pos, hHgr_out, hHgr_fst, hHgr_S, hcomp_strict, hHgr_T⟩ :=
    exists_compact_c1_graph_straighten_isotopy_4d Φ hΦ0 L hΦ_strict A₀ hA₀ hR
  -- Positive lower bound `m₀ > 0` for `‖Φ (x, 0)‖` on the compact annulus `{r_T ≤ ‖x‖ ∧ ‖x‖ ≤ r_dom}`:
  have hm₀_ex : ∃ m₀ > 0, ∀ x : Euc 2, r_T ≤ ‖x‖ → ‖x‖ ≤ r_dom → m₀ ≤ ‖Φ (x, 0)‖ := by
    let Ann : Set (Euc 2) := {x | r_T ≤ ‖x‖ ∧ ‖x‖ ≤ r_dom}
    by_cases hne : Ann.Nonempty
    · have hAnn_cl : IsClosed Ann :=
        (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
      have hAnn_sub : Ann ⊆ Metric.closedBall (0 : Euc 2) r_dom := fun x hx =>
        mem_closedBall_zero_iff.mpr hx.2
      have hAnn_cpt : IsCompact Ann := (isCompact_closedBall (0 : Euc 2) r_dom).of_isClosed_subset hAnn_cl hAnn_sub
      have hnorm_cont : ContinuousOn (fun x : Euc 2 => ‖Φ (x, 0)‖) Ann :=
        continuous_norm.comp_continuousOn (hΦ_T_cont.mono hAnn_sub)
      obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hAnn_cpt.exists_isMinOn hne hnorm_cont
      have hpos : 0 < ‖Φ (x₀, 0)‖ := by
        refine norm_pos_iff.mpr fun h0 => ?_
        have hx0 : x₀ = 0 := hΦ_T_zero x₀ hx₀_mem.2 h0
        have := hx₀_mem.1; rw [hx0, norm_zero] at this; linarith
      exact ⟨‖Φ (x₀, 0)‖, hpos, fun x hx1 hx2 => hx₀_min ⟨hx1, hx2⟩⟩
    · refine ⟨1, zero_lt_one, fun x hx1 hx2 => False.elim (hne ⟨x, hx1, hx2⟩)⟩
  obtain ⟨m₀, hm₀_pos, hm₀⟩ := hm₀_ex
  have hHgr_inv0 : (H_gr.homeo 1).symm (0, 0) = (0, 0) :=
    (H_gr.homeo 1).symm_apply_eq.mpr (hHgr_S 1 0).symm
  obtain ⟨δ_inv, hδinv_pos, hδinv⟩ := Metric.continuousAt_iff.mp
    (H_gr.homeo 1).symm.continuous.continuousAt (min r_img m₀) (lt_min hrimg hm₀_pos)
  let R_al : ℝ := min R δ_inv
  have hRal_pos : 0 < R_al := lt_min hR hδinv_pos
  have hRal_le_R : R_al ≤ R := min_le_left _ _
  have hRal_le_inv : R_al ≤ δ_inv := min_le_right _ _
  obtain ⟨H_al, r₀, sx, sy, hr₀_pos, hr₀_le, hHal_out, hHal_T, hHal_zero, hHal_act⟩ :=
    exists_compact_local_diffeo_align_isotopy_4d (fun q => H_gr.homeo 1 (Φ q))
      (by rw [hΦ0, hHgr_S]) L' hcomp_strict hrT_pos hHgr_T hRal_pos
  let H_loc : GlobalIsotopy (Euc 2 × Euc 2) := H_al.comp H_gr
  refine ⟨H_loc, r₀, sx, sy, hr₀_pos, hr₀_le.trans (by linarith), ?_, ?_, ?_, ?_⟩
  · intro t p hp
    have hp_al : R_al ≤ ‖p.1‖ ∨ R_al ≤ ‖p.2‖ :=
      hp.imp (hRal_le_R.trans) (hRal_le_R.trans)
    simp only [H_loc, GlobalIsotopy.comp_apply, hHgr_out t p hp, hHal_out t p hp_al]
  · intro t; simp only [H_loc, GlobalIsotopy.comp_apply, hHgr_S, hHal_zero]
  · intro x y hx hy; exact hHal_act x y hx hy
  · -- Prove `(H_loc.homeo 1 '' T_set) ∩ {p | p.1 = 0} = {(0, 0)}`!
    ext p
    simp only [mem_inter_iff, mem_image, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨⟨a, haT, rfl⟩, hp1⟩
      set q := H_gr.homeo 1 a
      change (H_al.homeo 1 q).1 = 0 at hp1
      change H_al.homeo 1 q = (0, 0)
      by_cases hq_out : R_al ≤ ‖q.1‖ ∨ R_al ≤ ‖q.2‖
      · have hfix : H_al.homeo 1 q = q := hHal_out 1 q hq_out
        rw [hfix] at hp1 ⊢
        have ha1 : a.1 = 0 := by rw [← hHgr_fst 1 a]; exact hp1
        have ha_mem : a ∈ T_set ∩ {r : Euc 2 × Euc 2 | r.1 = 0} := ⟨haT, ha1⟩
        rw [hT_inter_S, mem_singleton_iff] at ha_mem
        dsimp only [q]; rw [ha_mem]; exact hHgr_S 1 0
      · push Not at hq_out
        have hq_norm : ‖q‖ < δ_inv := (max_lt hq_out.1 hq_out.2).trans_le hRal_le_inv
        have ha_eq : (H_gr.homeo 1).symm q = a := (H_gr.homeo 1).symm_apply_apply a
        have ha_norm : ‖a‖ < min r_img m₀ := by
          have h := hδinv (by rw [dist_eq_norm]; change ‖q - 0‖ < δ_inv; rw [sub_zero]; exact hq_norm)
          have h00 : (H_gr.homeo 1).symm 0 = 0 := hHgr_inv0
          rw [h00, ha_eq, dist_eq_norm] at h
          simpa [sub_zero] using h
        obtain ⟨x, hx_le, hΦx⟩ := hT_local a (ha_norm.trans_le (min_le_left _ _)) haT
        have hx_rT : ‖x‖ ≤ r_T := by
          by_contra hnot
          have hge : m₀ ≤ ‖a‖ := hΦx ▸ hm₀ x (le_of_not_ge hnot) hx_le
          linarith [ha_norm.trans_le (min_le_right _ _)]
        have hq2 : q.2 = 0 := by dsimp only [q]; rw [← hΦx]; exact hHgr_T x hx_rT
        have hHal_q2 : (H_al.homeo 1 q).2 = 0 := (hHal_T 1 q).mpr hq2
        exact Prod.ext hp1 hHal_q2
    · rintro rfl
      have h0T : ((0 : Euc 2), (0 : Euc 2)) ∈ T_set := by
        have hmem : ((0 : Euc 2), (0 : Euc 2)) ∈ T_set ∩ {r : Euc 2 × Euc 2 | r.1 = 0} := by
          rw [hT_inter_S]; exact mem_singleton _
        exact hmem.1
      refine ⟨⟨(0, 0), h0T, ?_⟩, rfl⟩
      simp only [H_loc, GlobalIsotopy.comp_apply, hHgr_S, hHal_zero]

/-! ### Part 2B — Compactly Supported Radial `y`-Expansion Isotopy on `[-7/4, 7/4]⁴` -/

/-- Two-knot piecewise-linear increasing map `[0, 7/4] → [0, 7/4]` mapping
`0 ↦ 0`, `a₁ ↦ b₁`, `a₂ ↦ b₂`, `7/4 ↦ 7/4`, and identity on `s ≥ 7/4`. -/
def plTwoKnot (a₁ a₂ b₁ b₂ s : ℝ) : ℝ :=
  if s ≤ a₁ then (b₁ / a₁) * s
  else if s ≤ a₂ then b₁ + ((b₂ - b₁) / (a₂ - a₁)) * (s - a₁)
  else if s ≤ 7 / 4 then b₂ + ((7 / 4 - b₂) / (7 / 4 - a₂)) * (s - a₂)
  else s

private lemma plTwoKnot_inv {a₁ a₂ b₁ b₂ s : ℝ}
    (ha1 : 0 < a₁) (ha12 : a₁ < a₂) (_ha2 : a₂ < 7 / 4)
    (hb1 : 0 < b₁) (hb12 : b₁ < b₂) (hb2 : b₂ < 7 / 4) :
    plTwoKnot b₁ b₂ a₁ a₂ (plTwoKnot a₁ a₂ b₁ b₂ s) = s := by
  unfold plTwoKnot
  by_cases h1 : s ≤ a₁
  · rw [ite_eq_left h1]
    have h1' : (b₁ / a₁) * s ≤ b₁ := by
      have := mul_le_mul_of_nonneg_left h1 (div_nonneg hb1.le ha1.le)
      rwa [div_mul_cancel₀ _ ha1.ne'] at this
    rw [ite_eq_left h1']; field_simp [ha1.ne', hb1.ne']
  · rw [ite_eq_right h1]; push Not at h1
    by_cases h2 : s ≤ a₂
    · rw [ite_eq_left h2]
      have hgt : b₁ < b₁ + ((b₂ - b₁) / (a₂ - a₁)) * (s - a₁) := by
        have : 0 < ((b₂ - b₁) / (a₂ - a₁)) * (s - a₁) :=
          mul_pos (div_pos (by linarith) (by linarith)) (by linarith)
        linarith
      have hle : b₁ + ((b₂ - b₁) / (a₂ - a₁)) * (s - a₁) ≤ b₂ := by
        have := mul_le_mul_of_nonneg_left (show s - a₁ ≤ a₂ - a₁ by linarith)
          (div_nonneg (show (0 : ℝ) ≤ b₂ - b₁ by linarith) (show (0 : ℝ) ≤ a₂ - a₁ by linarith))
        rw [div_mul_cancel₀ _ (by linarith : a₂ - a₁ ≠ 0)] at this; linarith
      rw [ite_eq_right (not_le.mpr hgt), ite_eq_left hle]
      have hda : a₂ - a₁ ≠ 0 := by linarith
      have hdb : b₂ - b₁ ≠ 0 := by linarith
      field_simp [hda, hdb]; ring
    · rw [ite_eq_right h2]; push Not at h2
      by_cases h3 : s ≤ 7 / 4
      · rw [ite_eq_left h3]
        have hgt2 : b₂ < b₂ + ((7 / 4 - b₂) / (7 / 4 - a₂)) * (s - a₂) := by
          have : 0 < ((7 / 4 - b₂) / (7 / 4 - a₂)) * (s - a₂) :=
            mul_pos (div_pos (by linarith) (by linarith)) (by linarith)
          linarith
        have hle3 : b₂ + ((7 / 4 - b₂) / (7 / 4 - a₂)) * (s - a₂) ≤ 7 / 4 := by
          have := mul_le_mul_of_nonneg_left (show s - a₂ ≤ 7 / 4 - a₂ by linarith)
            (div_nonneg (show (0 : ℝ) ≤ 7 / 4 - b₂ by linarith) (show (0 : ℝ) ≤ 7 / 4 - a₂ by linarith))
          rw [div_mul_cancel₀ _ (by linarith : 7 / 4 - a₂ ≠ 0)] at this; linarith
        rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hgt2), ite_eq_left hle3]
        have hda : 7 / 4 - a₂ ≠ 0 := by linarith
        have hdb : 7 / 4 - b₂ ≠ 0 := by linarith
        calc a₂ + (7 / 4 - a₂) / (7 / 4 - b₂) * (b₂ + (7 / 4 - b₂) / (7 / 4 - a₂) * (s - a₂) - b₂)
            = a₂ + ((7 / 4 - a₂) / (7 / 4 - b₂) * ((7 / 4 - b₂) / (7 / 4 - a₂))) * (s - a₂) := by ring
          _ = a₂ + 1 * (s - a₂) := by rw [div_mul_div_cancel₀ hdb, div_self hda]
          _ = s := by ring
      · rw [ite_eq_right h3]; push Not at h3
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]

private def plTwoKnotRatio (a₁ a₂ b₁ b₂ s : ℝ) : ℝ :=
  if s ≤ a₁ then b₁ / a₁ else plTwoKnot a₁ a₂ b₁ b₂ s / s

private lemma plTwoKnotRatio_pos {a₁ a₂ b₁ b₂ s : ℝ}
    (ha1 : 0 < a₁) (ha12 : a₁ < a₂) (_ha2 : a₂ < 7 / 4)
    (hb1 : 0 < b₁) (hb12 : b₁ < b₂) (hb2 : b₂ < 7 / 4) :
    0 < plTwoKnotRatio a₁ a₂ b₁ b₂ s := by
  unfold plTwoKnotRatio
  split_ifs with h1
  · exact div_pos hb1 ha1
  · push Not at h1
    have hs : 0 < s := ha1.trans h1
    refine div_pos ?_ hs
    unfold plTwoKnot
    rw [ite_eq_right (not_le.mpr h1)]
    split_ifs with h2 h3
    · have : 0 ≤ ((b₂ - b₁) / (a₂ - a₁)) * (s - a₁) :=
        mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    · push Not at h2
      have : 0 ≤ ((7 / 4 - b₂) / (7 / 4 - a₂)) * (s - a₂) :=
        mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    · exact hs

private lemma plTwoKnotRatio_mul {a₁ a₂ b₁ b₂ s : ℝ} (ha1 : 0 < a₁) :
    plTwoKnotRatio a₁ a₂ b₁ b₂ s * s = plTwoKnot a₁ a₂ b₁ b₂ s := by
  unfold plTwoKnotRatio
  by_cases h1 : s ≤ a₁
  · rw [ite_eq_left h1]; unfold plTwoKnot; rw [ite_eq_left h1]
  · rw [ite_eq_right h1]; push Not at h1
    exact div_mul_cancel₀ _ (ha1.trans h1).ne'

private lemma continuousOn_plTwoKnotRatio :
    ContinuousOn (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
        plTwoKnotRatio p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      {p : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ |
        0 < p.1.1.1 ∧ p.1.1.1 < p.1.1.2 ∧ p.1.1.2 < 7 / 4 ∧
        0 < p.1.2.1 ∧ p.1.2.1 < p.1.2.2 ∧ p.1.2.2 < 7 / 4} := by
  let D : Set (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) :=
    {p | 0 < p.1.1.1 ∧ p.1.1.1 < p.1.1.2 ∧ p.1.1.2 < 7 / 4 ∧
         0 < p.1.2.1 ∧ p.1.2.1 < p.1.2.2 ∧ p.1.2.2 < 7 / 4}
  let f : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) → ℝ := fun p =>
    plTwoKnotRatio p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2
  -- Continuity of `plTwoKnot` on `D` by 4 closed strips:
  let g : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) → ℝ := fun p =>
    plTwoKnot p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2
  have hg_cont : ContinuousOn g D := by
    let S₁ : Set _ := {p : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) | p.2 ≤ p.1.1.1}
    let S₂ : Set _ := {p : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) | p.1.1.1 ≤ p.2 ∧ p.2 ≤ p.1.1.2}
    let S₃ : Set _ := {p : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) | p.1.1.2 ≤ p.2 ∧ p.2 ≤ 7 / 4}
    let S₄ : Set _ := {p : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) | 7 / 4 ≤ p.2}
    have hS₁ : IsClosed S₁ := isClosed_le continuous_snd (continuous_fst.comp (continuous_fst.comp continuous_fst))
    have hS₂ : IsClosed S₂ := (isClosed_le (continuous_fst.comp (continuous_fst.comp continuous_fst)) continuous_snd).inter
      (isClosed_le continuous_snd (continuous_snd.comp (continuous_fst.comp continuous_fst)))
    have hS₃ : IsClosed S₃ := (isClosed_le (continuous_snd.comp (continuous_fst.comp continuous_fst)) continuous_snd).inter
      (isClosed_le continuous_snd continuous_const)
    have hS₄ : IsClosed S₄ := isClosed_le continuous_const continuous_snd
    have hc₁ : ContinuousOn (D.domRestrict g) ((Subtype.val : D → _) ⁻¹' S₁) := by
      have hf1 : ContinuousOn (fun p : D => (p.1.1.2.1 / p.1.1.1.1) * p.1.2) ((Subtype.val : D → _) ⁻¹' S₁) :=
        ((continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))).continuousOn.div
          (continuous_fst.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))).continuousOn
          (fun p _ => p.2.1.ne')).mul (continuous_snd.comp continuous_subtype_val).continuousOn
      exact hf1.congr fun p hp => by
        change plTwoKnot p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 = (p.1.1.2.1 / p.1.1.1.1) * p.1.2
        unfold plTwoKnot; rw [ite_eq_left (show p.1.2 ≤ p.1.1.1.1 from hp)]
    have hc₂ : ContinuousOn (D.domRestrict g) ((Subtype.val : D → _) ⁻¹' S₂) := by
      have hf2 : ContinuousOn (fun p : D => p.1.1.2.1 +
          ((p.1.1.2.2 - p.1.1.2.1) / (p.1.1.1.2 - p.1.1.1.1)) * (p.1.2 - p.1.1.1.1))
          ((Subtype.val : D → _) ⁻¹' S₂) := by
        refine (continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))).continuousOn.add ?_
        refine ContinuousOn.mul ?_ ((continuous_snd.comp continuous_subtype_val).sub
          (continuous_fst.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)))).continuousOn
        exact (((continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))).sub
          (continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)))).continuousOn).div
          (((continuous_snd.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))).sub
            (continuous_fst.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)))).continuousOn)
          (fun p _ => sub_ne_zero.mpr p.2.2.1.ne')
      exact hf2.congr fun p hp => by
        change plTwoKnot p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 =
          p.1.1.2.1 + ((p.1.1.2.2 - p.1.1.2.1) / (p.1.1.1.2 - p.1.1.1.1)) * (p.1.2 - p.1.1.1.1)
        unfold plTwoKnot
        by_cases h1 : p.1.2 ≤ p.1.1.1.1
        · have heq : p.1.2 = p.1.1.1.1 := le_antisymm h1 hp.1
          rw [ite_eq_left h1, heq, div_mul_cancel₀ _ p.2.1.ne', sub_self, mul_zero, add_zero]
        · rw [ite_eq_right h1, ite_eq_left hp.2]
    have hc₃ : ContinuousOn (D.domRestrict g) ((Subtype.val : D → _) ⁻¹' S₃) := by
      have hf3 : ContinuousOn (fun p : D => p.1.1.2.2 +
          ((7 / 4 - p.1.1.2.2) / (7 / 4 - p.1.1.1.2)) * (p.1.2 - p.1.1.1.2))
          ((Subtype.val : D → _) ⁻¹' S₃) := by
        refine (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))).continuousOn.add ?_
        refine ContinuousOn.mul ?_ ((continuous_snd.comp continuous_subtype_val).sub
          (continuous_snd.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)))).continuousOn
        exact (continuousOn_const.sub (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))).continuousOn).div
          (continuousOn_const.sub (continuous_snd.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))).continuousOn)
          (fun p _ => by linarith [p.2.2.2.1])
      exact hf3.congr fun p hp => by
        change plTwoKnot p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 =
          p.1.1.2.2 + ((7 / 4 - p.1.1.2.2) / (7 / 4 - p.1.1.1.2)) * (p.1.2 - p.1.1.1.2)
        unfold plTwoKnot
        have hgt1 : ¬ p.1.2 ≤ p.1.1.1.1 := not_le.mpr (p.2.2.1.trans_le hp.1)
        rw [ite_eq_right hgt1]
        by_cases h2 : p.1.2 ≤ p.1.1.1.2
        · have heq : p.1.2 = p.1.1.1.2 := le_antisymm h2 hp.1
          rw [ite_eq_left h2, heq, div_mul_cancel₀ _ (sub_ne_zero.mpr p.2.2.1.ne'), add_sub_cancel, sub_self, mul_zero, add_zero]
        · rw [ite_eq_right h2, ite_eq_left hp.2]
    have hc₄ : ContinuousOn (D.domRestrict g) ((Subtype.val : D → _) ⁻¹' S₄) := by
      exact (continuous_snd.comp continuous_subtype_val).continuousOn.congr fun p hp => by
        change plTwoKnot p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 = p.1.2
        unfold plTwoKnot
        have hgt1 : ¬ p.1.2 ≤ p.1.1.1.1 := not_le.mpr ((p.2.2.1.trans p.2.2.2.1).trans_le hp)
        have hgt2 : ¬ p.1.2 ≤ p.1.1.1.2 := not_le.mpr (p.2.2.2.1.trans_le hp)
        rw [ite_eq_right hgt1, ite_eq_right hgt2]
        by_cases h3 : p.1.2 ≤ 7 / 4
        · have heq : p.1.2 = 7 / 4 := le_antisymm h3 hp
          rw [ite_eq_left h3, heq, div_mul_cancel₀ _ (by linarith [p.2.2.2.1]), add_sub_cancel]
        · rw [ite_eq_right h3]
    rw [continuousOn_iff_continuous_domRestrict]
    have hcov : (Set.univ : Set D) ⊆ ((Subtype.val : D → _) ⁻¹' S₁) ∪ ((Subtype.val : D → _) ⁻¹' S₂) ∪
        ((Subtype.val : D → _) ⁻¹' S₃) ∪ ((Subtype.val : D → _) ⁻¹' S₄) := fun p _ => by
      by_cases h1 : p.1.2 ≤ p.1.1.1.1
      · exact Or.inl (Or.inl (Or.inl h1))
      · by_cases h2 : p.1.2 ≤ p.1.1.1.2
        · exact Or.inl (Or.inl (Or.inr ⟨le_of_not_ge h1, h2⟩))
        · by_cases h3 : p.1.2 ≤ 7 / 4
          · exact Or.inl (Or.inr ⟨le_of_not_ge h2, h3⟩)
          · exact Or.inr (le_of_not_ge h3)
    exact continuousOn_univ.mp
      ((((hc₁.union_of_isClosed hc₂ (hS₁.preimage continuous_subtype_val) (hS₂.preimage continuous_subtype_val)).union_of_isClosed
          hc₃ ((hS₁.preimage continuous_subtype_val).union (hS₂.preimage continuous_subtype_val))
          (hS₃.preimage continuous_subtype_val)).union_of_isClosed
          hc₄ (((hS₁.preimage continuous_subtype_val).union (hS₂.preimage continuous_subtype_val)).union
            (hS₃.preimage continuous_subtype_val))
          (hS₄.preimage continuous_subtype_val)).mono hcov)
  -- Now deduce continuity of `f = plTwoKnotRatio` on `D` from `S₁` and `S_ge := {p.1.1.1 ≤ p.2}`:
  rw [continuousOn_iff_continuous_domRestrict]
  let T₁ : Set D := {p | p.1.2 ≤ p.1.1.1.1}
  let T₂ : Set D := {p | p.1.1.1.1 ≤ p.1.2}
  have hT₁ : IsClosed T₁ := isClosed_le (continuous_snd.comp continuous_subtype_val)
    (continuous_fst.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)))
  have hT₂ : IsClosed T₂ := isClosed_le
    (continuous_fst.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)))
    (continuous_snd.comp continuous_subtype_val)
  have hcT₁ : ContinuousOn (D.domRestrict f) T₁ :=
    ((continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))).continuousOn.div
      (continuous_fst.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))).continuousOn
      (fun p _ => p.2.1.ne')).congr fun p hp => by
      change plTwoKnotRatio p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 = p.1.1.2.1 / p.1.1.1.1
      unfold plTwoKnotRatio; rw [ite_eq_left (show p.1.2 ≤ p.1.1.1.1 from hp)]
  have hcT₂ : ContinuousOn (D.domRestrict f) T₂ :=
    ((continuousOn_iff_continuous_domRestrict.mp hg_cont).continuousOn.div
      (continuous_snd.comp continuous_subtype_val).continuousOn
      (fun p hp => (p.2.1.trans_le hp).ne')).congr fun p hp => by
      change plTwoKnotRatio p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 =
        plTwoKnot p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 / p.1.2
      unfold plTwoKnotRatio
      by_cases h : p.1.2 ≤ p.1.1.1.1
      · have heq : p.1.2 = p.1.1.1.1 := le_antisymm h hp
        rw [ite_eq_left h]
        unfold plTwoKnot; rw [ite_eq_left h, heq, mul_div_cancel_right₀ _ p.2.1.ne']
      · rw [ite_eq_right h]
  exact continuousOn_univ.mp ((hcT₁.union_of_isClosed hcT₂ hT₁ hT₂).mono fun p _ => le_total p.1.2 p.1.1.1.1)

/-- **Compactly Supported Radial `y`-Expansion Isotopy on `[-7/4, 7/4]⁴`
(`exists_compact_box_y_expand_isotopy_4d`)**:
For any `0 < δ_y < 1 / 4`, constructs `G_y : GlobalIsotopy (Euc 2 × Euc 2)` such that:
1. Preserves `x` identically: `(G_y.homeo t (x, y)).1 = x`,
2. Fixes `{7 / 4 ≤ supNorm x ∨ 7 / 4 ≤ supNorm y}` AND `{y = 0}` pointwise at all times `t`,
3. At `t = 1`, for all `supNorm x ≤ 3 / 2`:
   - `supNorm y ≤ δ_y → G_y.homeo 1 (x, y) = (x, (1 / δ_y) • y)`,
   - `δ_y ≤ supNorm y ∧ supNorm y ≤ 2 * δ_y → supNorm (G_y.homeo 1 (x, y)).2 = 1 + (supNorm y - δ_y) / (2 * δ_y)`
     (and `(G_y.homeo 1 (x, y)).2 = ((1 + (supNorm y - δ_y) / (2 * δ_y)) / supNorm y) • y`,
      mapping `{supNorm y ≤ 2 * δ_y}` onto `{supNorm y ≤ 3 / 2}`!). -/
theorem exists_compact_box_y_expand_isotopy_4d {δ_y : ℝ} (hδ0 : 0 < δ_y) (hδ4 : δ_y < 1 / 4) :
    ∃ G_y : GlobalIsotopy (Euc 2 × Euc 2),
      (∀ t (p : Euc 2 × Euc 2), (G_y.homeo t p).1 = p.1) ∧
      (∀ t (p : Euc 2 × Euc 2), (7 / 4 ≤ supNorm p.1 ∨ 7 / 4 ≤ supNorm p.2) → G_y.homeo t p = p) ∧
      (∀ t (x : Euc 2), G_y.homeo t (x, 0) = (x, 0)) ∧
      (∀ (x y : Euc 2), supNorm x ≤ 3 / 2 → supNorm y ≤ δ_y →
        G_y.homeo 1 (x, y) = (x, (1 / δ_y) • y)) ∧
      (∀ (x y : Euc 2), supNorm x ≤ 3 / 2 → δ_y ≤ supNorm y → supNorm y ≤ 2 * δ_y →
        G_y.homeo 1 (x, y) = (x, ((1 + (supNorm y - δ_y) / (2 * δ_y)) / supNorm y) • y)) := by
  let χx : Euc 2 → ℝ := fun x => max 0 (min 1 (7 - 4 * supNorm x))
  have hχ_cont : Continuous χx :=
    continuous_const.max (continuous_const.min (continuous_const.sub (continuous_const.mul continuous_supNorm)))
  have hχ_0 : ∀ x, 0 ≤ χx x := fun _ => le_max_left _ _
  have hχ_1 : ∀ x, χx x ≤ 1 := fun _ => max_le zero_le_one (min_le_left _ _)
  have hχ_eq1 : ∀ x, supNorm x ≤ 3 / 2 → χx x = 1 := fun x hx => by
    dsimp only [χx]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hχ_eq0 : ∀ x, 7 / 4 ≤ supNorm x → χx x = 0 := fun x hx => by
    dsimp only [χx]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  let b1 : unitInterval → Euc 2 → ℝ := fun t x => (1 - t.1 * χx x) * δ_y + (t.1 * χx x) * 1
  let b2 : unitInterval → Euc 2 → ℝ := fun t x => (1 - t.1 * χx x) * (2 * δ_y) + (t.1 * χx x) * (3 / 2)
  have hα_bd : ∀ (t : unitInterval) (x : Euc 2), 0 ≤ t.1 * χx x ∧ t.1 * χx x ≤ 1 := fun t x =>
    ⟨mul_nonneg t.2.1 (hχ_0 x), by nlinarith [t.2.1, t.2.2, hχ_0 x, hχ_1 x]⟩
  have hb_ord : ∀ (t : unitInterval) (x : Euc 2), 0 < b1 t x ∧ b1 t x < b2 t x ∧ b2 t x < 7 / 4 := fun t x => by
    obtain ⟨h0, h1⟩ := hα_bd t x
    dsimp only [b1, b2]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have ha_ord : 0 < δ_y ∧ δ_y < 2 * δ_y ∧ 2 * δ_y < 7 / 4 := ⟨hδ0, by linarith, by linarith⟩
  let fwd : unitInterval × (Euc 2 × Euc 2) → Euc 2 × Euc 2 := fun q =>
    (q.2.1, plTwoKnotRatio δ_y (2 * δ_y) (b1 q.1 q.2.1) (b2 q.1 q.2.1) (supNorm q.2.2) • q.2.2)
  let bwd : unitInterval × (Euc 2 × Euc 2) → Euc 2 × Euc 2 := fun q =>
    (q.2.1, plTwoKnotRatio (b1 q.1 q.2.1) (b2 q.1 q.2.1) δ_y (2 * δ_y) (supNorm q.2.2) • q.2.2)
  have hcont_b1 : Continuous (fun q : unitInterval × (Euc 2 × Euc 2) => b1 q.1 q.2.1) :=
    ((continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul (hχ_cont.comp (continuous_fst.comp continuous_snd)))).mul
      continuous_const).add
      (((continuous_subtype_val.comp continuous_fst).mul (hχ_cont.comp (continuous_fst.comp continuous_snd))).mul continuous_const)
  have hcont_b2 : Continuous (fun q : unitInterval × (Euc 2 × Euc 2) => b2 q.1 q.2.1) :=
    ((continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul (hχ_cont.comp (continuous_fst.comp continuous_snd)))).mul
      continuous_const).add
      (((continuous_subtype_val.comp continuous_fst).mul (hχ_cont.comp (continuous_fst.comp continuous_snd))).mul continuous_const)
  have hcont_fwd : Continuous fwd := by
    refine (continuous_fst.comp continuous_snd).prodMk ?_
    have harg : Continuous (fun q : unitInterval × (Euc 2 × Euc 2) =>
        (((δ_y, 2 * δ_y), (b1 q.1 q.2.1, b2 q.1 q.2.1)), supNorm q.2.2)) :=
      (continuous_const.prodMk (hcont_b1.prodMk hcont_b2)).prodMk
        (continuous_supNorm.comp (continuous_snd.comp continuous_snd))
    have hrat : Continuous (fun q : unitInterval × (Euc 2 × Euc 2) =>
        plTwoKnotRatio δ_y (2 * δ_y) (b1 q.1 q.2.1) (b2 q.1 q.2.1) (supNorm q.2.2)) :=
      continuousOn_plTwoKnotRatio.comp_continuous harg fun q =>
        ⟨ha_ord.1, ha_ord.2.1, ha_ord.2.2, (hb_ord q.1 q.2.1).1, (hb_ord q.1 q.2.1).2.1, (hb_ord q.1 q.2.1).2.2⟩
    exact hrat.smul (continuous_snd.comp continuous_snd)
  have hcont_bwd : Continuous bwd := by
    refine (continuous_fst.comp continuous_snd).prodMk ?_
    have harg : Continuous (fun q : unitInterval × (Euc 2 × Euc 2) =>
        (((b1 q.1 q.2.1, b2 q.1 q.2.1), (δ_y, 2 * δ_y)), supNorm q.2.2)) :=
      ((hcont_b1.prodMk hcont_b2).prodMk continuous_const).prodMk
        (continuous_supNorm.comp (continuous_snd.comp continuous_snd))
    have hrat : Continuous (fun q : unitInterval × (Euc 2 × Euc 2) =>
        plTwoKnotRatio (b1 q.1 q.2.1) (b2 q.1 q.2.1) δ_y (2 * δ_y) (supNorm q.2.2)) :=
      continuousOn_plTwoKnotRatio.comp_continuous harg fun q =>
        ⟨(hb_ord q.1 q.2.1).1, (hb_ord q.1 q.2.1).2.1, (hb_ord q.1 q.2.1).2.2, ha_ord.1, ha_ord.2.1, ha_ord.2.2⟩
    exact hrat.smul (continuous_snd.comp continuous_snd)
  have hcancel : ∀ {a₁ a₂ c₁ c₂ : ℝ} (ha1 : 0 < a₁) (ha12 : a₁ < a₂) (ha2 : a₂ < 7 / 4)
      (hc1 : 0 < c₁) (hc12 : c₁ < c₂) (hc2 : c₂ < 7 / 4) (y : Euc 2),
      plTwoKnotRatio c₁ c₂ a₁ a₂ (supNorm (plTwoKnotRatio a₁ a₂ c₁ c₂ (supNorm y) • y)) •
        (plTwoKnotRatio a₁ a₂ c₁ c₂ (supNorm y) • y) = y := by
    intro a₁ a₂ c₁ c₂ ha1 ha12 ha2 hc1 hc12 hc2 y
    by_cases hy : y = 0
    · rw [hy, smul_zero, smul_zero]
    · have hpos : 0 < supNorm y := supNorm_pos_of_ne_zero hy
      have hr1_pos : 0 < plTwoKnotRatio a₁ a₂ c₁ c₂ (supNorm y) :=
        plTwoKnotRatio_pos ha1 ha12 ha2 hc1 hc12 hc2
      have hsn : supNorm (plTwoKnotRatio a₁ a₂ c₁ c₂ (supNorm y) • y) = plTwoKnot a₁ a₂ c₁ c₂ (supNorm y) := by
        rw [supNorm_smul, abs_of_pos hr1_pos, plTwoKnotRatio_mul ha1]
      rw [hsn, smul_smul]
      have hmul : plTwoKnotRatio c₁ c₂ a₁ a₂ (plTwoKnot a₁ a₂ c₁ c₂ (supNorm y)) *
          plTwoKnotRatio a₁ a₂ c₁ c₂ (supNorm y) * supNorm y = 1 * supNorm y := by
        rw [mul_assoc, plTwoKnotRatio_mul ha1, plTwoKnotRatio_mul hc1,
          plTwoKnot_inv ha1 ha12 ha2 hc1 hc12 hc2, one_mul]
      rw [mul_right_cancel₀ hpos.ne' hmul, one_smul]
  let G_y : GlobalIsotopy (Euc 2 × Euc 2) :=
    { homeo := fun t =>
        { toFun := fun p => fwd (t, p)
          invFun := fun p => bwd (t, p)
          left_inv := fun p => Prod.ext rfl (hcancel ha_ord.1 ha_ord.2.1 ha_ord.2.2
            (hb_ord t p.1).1 (hb_ord t p.1).2.1 (hb_ord t p.1).2.2 p.2)
          right_inv := fun p => Prod.ext rfl (hcancel (hb_ord t p.1).1 (hb_ord t p.1).2.1 (hb_ord t p.1).2.2
            ha_ord.1 ha_ord.2.1 ha_ord.2.2 p.2)
          continuous_toFun := hcont_fwd.comp (continuous_const.prodMk continuous_id)
          continuous_invFun := hcont_bwd.comp (continuous_const.prodMk continuous_id) }
      homeo_zero := Homeomorph.ext fun p => Prod.ext rfl (by
        have hb10 : b1 0 p.1 = δ_y := by dsimp only [b1]; simp
        have hb20 : b2 0 p.1 = 2 * δ_y := by dsimp only [b2]; simp
        change plTwoKnotRatio δ_y (2 * δ_y) (b1 0 p.1) (b2 0 p.1) (supNorm p.2) • p.2 = p.2
        rw [hb10, hb20]
        by_cases hy : p.2 = 0
        · rw [hy, smul_zero]
        · have hpos : 0 < supNorm p.2 := supNorm_pos_of_ne_zero hy
          have hself : plTwoKnotRatio δ_y (2 * δ_y) δ_y (2 * δ_y) (supNorm p.2) = 1 := by
            unfold plTwoKnotRatio plTwoKnot
            split_ifs with h1 h2 h3
            · exact div_self hδ0.ne'
            · have : (2 * δ_y - δ_y) / (2 * δ_y - δ_y) = 1 := div_self (by linarith)
              rw [this, one_mul, add_sub_cancel, div_self hpos.ne']
            · have : (7 / 4 - 2 * δ_y) / (7 / 4 - 2 * δ_y) = 1 := div_self (by linarith)
              rw [this, one_mul, add_sub_cancel, div_self hpos.ne']
            · exact div_self hpos.ne'
          rw [hself, one_smul])
      continuous_fwd := hcont_fwd
      continuous_bwd := hcont_bwd }
  refine ⟨G_y, fun _ _ => rfl, ?_, fun _ _ => Prod.ext rfl (smul_zero _), ?_, ?_⟩
  · intro t p hp
    refine Prod.ext rfl ?_
    change plTwoKnotRatio δ_y (2 * δ_y) (b1 t p.1) (b2 t p.1) (supNorm p.2) • p.2 = p.2
    rcases hp with hx | hy
    · have hb10 : b1 t p.1 = δ_y := by dsimp only [b1]; rw [hχ_eq0 p.1 hx]; ring
      have hb20 : b2 t p.1 = 2 * δ_y := by dsimp only [b2]; rw [hχ_eq0 p.1 hx]; ring
      rw [hb10, hb20]
      by_cases hy0 : p.2 = 0
      · rw [hy0, smul_zero]
      · have hpos : 0 < supNorm p.2 := supNorm_pos_of_ne_zero hy0
        have hself : plTwoKnotRatio δ_y (2 * δ_y) δ_y (2 * δ_y) (supNorm p.2) = 1 := by
          unfold plTwoKnotRatio plTwoKnot
          split_ifs with h1 h2 h3
          · exact div_self hδ0.ne'
          · rw [div_self (by linarith : 2 * δ_y - δ_y ≠ 0), one_mul, add_sub_cancel, div_self hpos.ne']
          · rw [div_self (by linarith : 7 / 4 - 2 * δ_y ≠ 0), one_mul, add_sub_cancel, div_self hpos.ne']
          · exact div_self hpos.ne'
        rw [hself, one_smul]
    · have hgt : ¬ supNorm p.2 ≤ δ_y := by linarith
      have hgt2 : ¬ supNorm p.2 ≤ 2 * δ_y := by linarith
      have hpos : 0 < supNorm p.2 := by linarith
      have hrat : plTwoKnotRatio δ_y (2 * δ_y) (b1 t p.1) (b2 t p.1) (supNorm p.2) = 1 := by
        unfold plTwoKnotRatio plTwoKnot
        rw [ite_eq_right hgt, ite_eq_right hgt, ite_eq_right hgt2]
        by_cases h3 : supNorm p.2 ≤ 7 / 4
        · have heq : supNorm p.2 = 7 / 4 := le_antisymm h3 hy
          rw [ite_eq_left h3, heq, div_mul_cancel₀ _ (by linarith : 7 / 4 - 2 * δ_y ≠ 0), add_sub_cancel]
          norm_num
        · rw [ite_eq_right h3, div_self hpos.ne']
      rw [hrat, one_smul]
  · intro x y hx hy
    refine Prod.ext rfl ?_
    have hb11 : b1 1 x = 1 := by dsimp only [b1]; rw [hχ_eq1 x hx]; norm_num
    change plTwoKnotRatio δ_y (2 * δ_y) (b1 1 x) (b2 1 x) (supNorm y) • y = (1 / δ_y) • y
    unfold plTwoKnotRatio; rw [ite_eq_left hy, hb11]
  · intro x y hx hy1 hy2
    refine Prod.ext rfl ?_
    have hb11 : b1 1 x = 1 := by dsimp only [b1]; rw [hχ_eq1 x hx]; norm_num
    have hb21 : b2 1 x = 3 / 2 := by dsimp only [b2]; rw [hχ_eq1 x hx]; norm_num
    change plTwoKnotRatio δ_y (2 * δ_y) (b1 1 x) (b2 1 x) (supNorm y) • y = _
    rw [hb11, hb21]
    unfold plTwoKnotRatio plTwoKnot
    by_cases heq : supNorm y ≤ δ_y
    · have hyeq : supNorm y = δ_y := le_antisymm heq hy1
      rw [ite_eq_left heq, hyeq]; congr 1; field_simp [hδ0.ne']; ring
    · rw [ite_eq_right heq, ite_eq_right heq, ite_eq_left hy2]
      congr 1; field_simp [hδ0.ne']; ring

end Part2C1TransverseAlignmentAndYExpand

/-! ## Part 3 — Reparametrization Functors, 4D Invariance of Domain Openness,
Simultaneous Locally Finite Isotopies, `Aligned23HandleData`, & Step 5 Product Theorem -/

section Part3AReparamAndInvarianceOfDomain

/-- Explicit linear homeomorphism `(Euc 2 × Euc 2) ≃ₜ Euc4` for applying 4D Invariance of Domain. -/
def euc2ProdHomeoEuc4 : (Euc 2 × Euc 2) ≃ₜ Euc4 where
  toFun p := WithLp.toLp 2 ![p.1 0, p.1 1, p.2 0, p.2 1]
  invFun v := (WithLp.toLp 2 ![v 0, v 1], WithLp.toLp 2 ![v 2, v 3])
  left_inv p := Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
  right_inv v := by ext i; fin_cases i <;> rfl
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_fst
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_fst
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_snd
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_snd
  continuous_invFun := by
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    · fin_cases i
      · exact PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0
      · exact PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 1
    · fin_cases i
      · exact PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 2
      · exact PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3

/-- **4D Invariance of Domain on `Euc 2 × Euc 2` Open Subsets**:
Any continuous injective map `f : U → M` from an open subset `U ⊆ Euc 2 × Euc 2` into any
topological 4-manifold `[ChartedSpace Euc4 M]` has open image `Set.range f`! -/
theorem isOpen_range_euc2Prod_manifold_4d
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M]
    {U : Set (Euc 2 × Euc 2)} (hU : IsOpen U) {f : U → M}
    (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    IsOpen (Set.range f) := by
  let V : Set Euc4 := euc2ProdHomeoEuc4.symm ⁻¹' U
  have hV_open : IsOpen V := hU.preimage euc2ProdHomeoEuc4.symm.continuous
  let g : V → M := fun v => f ⟨euc2ProdHomeoEuc4.symm v.1, v.2⟩
  have hg_cont : Continuous g :=
    hf_cont.comp ((euc2ProdHomeoEuc4.symm.continuous.comp continuous_subtype_val).subtype_mk _)
  have hg_inj : Function.Injective g := fun v₁ v₂ hEq => by
    have h1 := hf_inj hEq
    exact Subtype.ext (euc2ProdHomeoEuc4.symm.injective (congrArg Subtype.val h1))
  have hEq : Set.range f = Set.range g := by
    ext m; constructor
    · rintro ⟨⟨p, hp⟩, rfl⟩
      refine ⟨⟨euc2ProdHomeoEuc4 p, by
        change euc2ProdHomeoEuc4.symm (euc2ProdHomeoEuc4 p) ∈ U
        rwa [euc2ProdHomeoEuc4.symm_apply_apply]⟩, ?_⟩
      change f ⟨euc2ProdHomeoEuc4.symm (euc2ProdHomeoEuc4 p), _⟩ = f ⟨p, hp⟩
      congr 1; exact Subtype.ext (euc2ProdHomeoEuc4.symm_apply_apply p)
    · rintro ⟨⟨v, hv⟩, rfl⟩; exact ⟨⟨euc2ProdHomeoEuc4.symm v, hv⟩, rfl⟩
  rw [hEq]
  exact isOpen_range_of_continuous_injective_manifold hV_open hg_cont hg_inj

/-- **4D Invariance of Domain on `Q4Int`**:
For ANY continuous injective map `f : Q4 → M` into `[ChartedSpace Euc4 M]`, `f '' {w : Q4 | w.1 ∈ Q4Int}`
is AUTOMATICALLY open in `M`! -/
theorem isOpen_image_Q4Int_4d
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M]
    (f : Q4 → M) (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    IsOpen (f '' {w : Q4 | w.1 ∈ Q4Int}) := by
  let g : Q4Int → M := fun w => f ⟨w.1, show supNorm4 w.1 ≤ 1 from le_of_lt w.2⟩
  have hg_cont : Continuous g := hf_cont.comp (continuous_subtype_val.subtype_mk _)
  have hg_inj : Function.Injective g := fun w₁ w₂ hEq =>
    Subtype.ext (congrArg (fun z : Q4 => z.1) (hf_inj hEq))
  have hEq : f '' {w : Q4 | w.1 ∈ Q4Int} = Set.range g := by
    ext m; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w.1, hw⟩, rfl⟩
    · rintro ⟨⟨w, hw⟩, rfl⟩; exact ⟨⟨w, show supNorm4 w ≤ 1 from le_of_lt hw⟩, hw, rfl⟩
  rw [hEq]
  exact isOpen_range_euc2Prod_manifold_4d isOpen_Q4Int hg_cont hg_inj

/-- **4D Invariance of Domain on Closed `supNorm` Boxes `[-R, R]² × [-R, R]²`**:
Any continuous injective `f : {p : Euc 2 × Euc 2 | supNorm p.1 ≤ R ∧ supNorm p.2 ≤ R} → M` into
`[ChartedSpace Euc4 M]` maps the open box `{supNorm p.1 < R ∧ supNorm p.2 < R}` to an open set! -/
theorem isOpen_image_openBox_4d
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] {R : ℝ}
    (f : ({p : Euc 2 × Euc 2 | supNorm p.1 ≤ R ∧ supNorm p.2 ≤ R} : Set (Euc 2 × Euc 2)) → M)
    (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    IsOpen (f '' {q | supNorm q.1.1 < R ∧ supNorm q.1.2 < R}) := by
  let U : Set (Euc 2 × Euc 2) := {p | supNorm p.1 < R ∧ supNorm p.2 < R}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_supNorm.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_supNorm.comp continuous_snd) continuous_const)
  let g : U → M := fun p => f ⟨p.1, le_of_lt p.2.1, le_of_lt p.2.2⟩
  have hg_cont : Continuous g := hf_cont.comp (continuous_subtype_val.subtype_mk _)
  have hg_inj : Function.Injective g := fun p₁ p₂ hEq =>
    Subtype.ext (congrArg (fun z : {p : Euc 2 × Euc 2 | supNorm p.1 ≤ R ∧ supNorm p.2 ≤ R} => z.1) (hf_inj hEq))
  have hEq : f '' {q | supNorm q.1.1 < R ∧ supNorm q.1.2 < R} = Set.range g := by
    ext m; constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨⟨q.1, hq⟩, rfl⟩
    · rintro ⟨⟨p, hp⟩, rfl⟩; exact ⟨⟨p, le_of_lt hp.1, le_of_lt hp.2⟩, hp, rfl⟩
  rw [hEq]
  exact isOpen_range_euc2Prod_manifold_4d hU_open hg_cont hg_inj

/-- **Functorial Reparametrization of `Lower2HandleCobordism5D`**:
Precomposes `Lo.h2Chart i` with any `e i : ModelH2 ≃ₜ ModelH2` preserving `ModelA2` and `ModelBelt2`
while leaving `collarLo`, `H2`, `A`, `topEmb` unchanged! -/
def Lower2HandleCobordism5D.reparamH2
    {W_lo M₀ M_mid ι : Type*}
    [TopologicalSpace W_lo] [TopologicalSpace M₀] [TopologicalSpace M_mid]
    (Lo : Lower2HandleCobordism5D W_lo M₀ M_mid ι)
    (e : ι → ModelH2 ≃ₜ ModelH2)
    (he_A2 : ∀ i (q : ModelH2), (e i q).1 ∈ ModelA2 ↔ q.1 ∈ ModelA2)
    (he_Belt2 : ∀ i (q : ModelH2), (e i q).1 ∈ ModelBelt2 ↔ q.1 ∈ ModelBelt2) :
    Lower2HandleCobordism5D W_lo M₀ M_mid ι := by
  have he_symm_A2 : ∀ i (q : ModelH2), ((e i).symm q).1 ∈ ModelA2 ↔ q.1 ∈ ModelA2 := fun i q => by
    have := (he_A2 i ((e i).symm q)).symm
    rwa [(e i).apply_symm_apply] at this
  have he_symm_Belt2 : ∀ i (q : ModelH2), ((e i).symm q).1 ∈ ModelBelt2 ↔ q.1 ∈ ModelBelt2 := fun i q => by
    have := (he_Belt2 i ((e i).symm q)).symm
    rwa [(e i).apply_symm_apply] at this
  let eA2 : ∀ i, ModelA2 ≃ₜ ModelA2 := fun i =>
    { toFun := fun q => ⟨((e i).symm ⟨q.1, q.2.1⟩).1, (he_symm_A2 i ⟨q.1, q.2.1⟩).mpr q.2⟩
      invFun := fun q => ⟨(e i ⟨q.1, q.2.1⟩).1, (he_A2 i ⟨q.1, q.2.1⟩).mpr q.2⟩
      left_inv := fun q => by
        dsimp only
        apply Subtype.ext
        exact congrArg (fun x : ModelH2 => x.1) ((e i).apply_symm_apply ⟨q.1, q.2.1⟩)
      right_inv := fun q => by
        dsimp only
        apply Subtype.ext
        exact congrArg (fun x : ModelH2 => x.1) ((e i).symm_apply_apply ⟨q.1, q.2.1⟩)
      continuous_toFun :=
        (continuous_subtype_val.comp ((e i).symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp ((e i).continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _ }
  exact
    { collarLo := Lo.collarLo
      isClosed_collarLo := Lo.isClosed_collarLo
      collarLoHomeo := Lo.collarLoHomeo
      H2 := Lo.H2
      isClosed_H2 := Lo.isClosed_H2
      disjoint_H2 := Lo.disjoint_H2
      locallyFinite_H2 := Lo.locallyFinite_H2
      h2Chart := fun i => (Lo.h2Chart i).trans (e i)
      cover_lo := Lo.cover_lo
      A := Lo.A
      isClosed_A := Lo.isClosed_A
      disjoint_A := Lo.disjoint_A
      locallyFinite_A := Lo.locallyFinite_A
      attach2 := fun i => (eA2 i).trans (Lo.attach2 i)
      h2_attach_eq := fun i q => Lo.h2_attach_eq i (eA2 i q)
      topEmb := Lo.topEmb
      continuous_topEmb := Lo.continuous_topEmb
      belt2 := fun i q => Lo.belt2 i ⟨((e i).symm ⟨q.1, q.2.1⟩).1, (he_symm_Belt2 i ⟨q.1, q.2.1⟩).mpr q.2⟩
      continuous_belt2 := fun i =>
        (Lo.continuous_belt2 i).comp
          ((continuous_subtype_val.comp ((e i).symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _)
      topEmb_belt2 := fun i q => Lo.topEmb_belt2 i ⟨((e i).symm ⟨q.1, q.2.1⟩).1, (he_symm_Belt2 i ⟨q.1, q.2.1⟩).mpr q.2⟩ }

/-- **Functorial Reparametrization of `Upper3HandleCobordism5D`**:
Precomposes `Hi.h3Chart j` with any `e j : ModelH3 ≃ₜ ModelH3` preserving `ModelAttach3`
while leaving `collarHi`, `H3`, `C`, `botEmb` unchanged! -/
def Upper3HandleCobordism5D.reparamH3
    {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [TopologicalSpace M_mid] [TopologicalSpace M₁]
    (Hi : Upper3HandleCobordism5D W_hi M_mid M₁ κ)
    (e : κ → ModelH3 ≃ₜ ModelH3)
    (he_Att3 : ∀ j (q : ModelH3), (e j q).1 ∈ ModelAttach3 ↔ q.1 ∈ ModelAttach3) :
    Upper3HandleCobordism5D W_hi M_mid M₁ κ := by
  have he_symm_Att3 : ∀ j (q : ModelH3), ((e j).symm q).1 ∈ ModelAttach3 ↔ q.1 ∈ ModelAttach3 := fun j q => by
    have := (he_Att3 j ((e j).symm q)).symm
    rwa [(e j).apply_symm_apply] at this
  let eA3 : ∀ j, ModelAttach3 ≃ₜ ModelAttach3 := fun j =>
    { toFun := fun q => ⟨((e j).symm ⟨q.1, q.2.1⟩).1, (he_symm_Att3 j ⟨q.1, q.2.1⟩).mpr q.2⟩
      invFun := fun q => ⟨(e j ⟨q.1, q.2.1⟩).1, (he_Att3 j ⟨q.1, q.2.1⟩).mpr q.2⟩
      left_inv := fun q => by
        dsimp only
        apply Subtype.ext
        exact congrArg (fun x : ModelH3 => x.1) ((e j).apply_symm_apply ⟨q.1, q.2.1⟩)
      right_inv := fun q => by
        dsimp only
        apply Subtype.ext
        exact congrArg (fun x : ModelH3 => x.1) ((e j).symm_apply_apply ⟨q.1, q.2.1⟩)
      continuous_toFun :=
        (continuous_subtype_val.comp ((e j).symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp ((e j).continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _ }
  exact
    { collarHi := Hi.collarHi
      isClosed_collarHi := Hi.isClosed_collarHi
      collarHiHomeo := Hi.collarHiHomeo
      H3 := Hi.H3
      isClosed_H3 := Hi.isClosed_H3
      disjoint_H3 := Hi.disjoint_H3
      locallyFinite_H3 := Hi.locallyFinite_H3
      h3Chart := fun j => (Hi.h3Chart j).trans (e j)
      cover_hi := Hi.cover_hi
      C := Hi.C
      isClosed_C := Hi.isClosed_C
      disjoint_C := Hi.disjoint_C
      locallyFinite_C := Hi.locallyFinite_C
      attach3 := fun j => (eA3 j).trans (Hi.attach3 j)
      botEmb := Hi.botEmb
      continuous_botEmb := Hi.continuous_botEmb
      botEmb_attach3 := fun j q => Hi.botEmb_attach3 j (eA3 j q) }

end Part3AReparamAndInvarianceOfDomain

section Part3BSimultaneousLocallyFiniteIsotopies

/-- **Simultaneous Locally Finite Closed-Box Isotopy Pasting on a 4-Manifold
(`pasteLocallyFiniteClosedBoxIsotopies`)**:
Given pairwise disjoint, locally finite closed box embeddings
`φ i : {p : Euc 2 × Euc 2 | supNorm p.1 ≤ R i ∧ supNorm p.2 ≤ R i} → M` into a Hausdorff 4-manifold `M`
and compactly supported isotopies `H_i : GlobalIsotopy (Euc 2 × Euc 2)` fixing
`{R i ≤ supNorm p.1 ∨ R i ≤ supNorm p.2}` pointwise, pastes all `H_i` into a SINGLE `H : GlobalIsotopy M`! -/
theorem pasteLocallyFiniteClosedBoxIsotopies
    {M ι : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc4 M]
    (R : ι → ℝ) (hR : ∀ i, 0 < R i)
    (φ : ∀ i, ({p : Euc 2 × Euc 2 | supNorm p.1 ≤ R i ∧ supNorm p.2 ≤ R i} : Set (Euc 2 × Euc 2)) → M)
    (hφ_cont : ∀ i, Continuous (φ i))
    (hφ_inj : ∀ i, Function.Injective (φ i))
    (hφ_disj : Pairwise (Disjoint on fun i => Set.range (φ i)))
    (hφ_lf : LocallyFinite (fun i => Set.range (φ i)))
    (H : ι → GlobalIsotopy (Euc 2 × Euc 2))
    (hH_fix : ∀ i (t : unitInterval) (p : Euc 2 × Euc 2),
      (R i ≤ supNorm p.1 ∨ R i ≤ supNorm p.2) → (H i).homeo t p = p) :
    ∃ G : GlobalIsotopy M,
      (∀ (t : unitInterval) (m : M),
        m ∉ (⋃ i, φ i '' {q | supNorm q.1.1 < R i ∧ supNorm q.1.2 < R i}) → G.homeo t m = m) ∧
      (∀ (i : ι) (t : unitInterval)
          (q : ({p : Euc 2 × Euc 2 | supNorm p.1 ≤ R i ∧ supNorm p.2 ≤ R i} : Set (Euc 2 × Euc 2))),
        ∃ hmem : supNorm ((H i).homeo t q.1).1 ≤ R i ∧ supNorm ((H i).homeo t q.1).2 ≤ R i,
          G.homeo t (φ i q) = φ i ⟨(H i).homeo t q.1, hmem⟩) := by
  classical
  let Box : ι → Set (Euc 2 × Euc 2) := fun i => {p | supNorm p.1 ≤ R i ∧ supNorm p.2 ≤ R i}
  have hcomp_box : ∀ i, CompactSpace (Box i) := fun i => by
    refine isCompact_iff_compactSpace.mp ?_
    have hEq : Box i = ((fun x : Euc 2 => R i • x) '' unitCube 2) ×ˢ ((fun x : Euc 2 => R i • x) '' unitCube 2) := by
      ext ⟨u, v⟩
      simp only [Box, mem_ofPred_eq, mem_prod, mem_image, unitCube]
      constructor
      · rintro ⟨hu, hv⟩
        exact ⟨⟨(R i)⁻¹ • u, by
            rw [supNorm_smul, abs_of_pos (inv_pos.mpr (hR i)), inv_mul_le_iff₀ (hR i)]; linarith,
            by rw [smul_smul, mul_inv_cancel₀ (hR i).ne', one_smul]⟩,
          ⟨(R i)⁻¹ • v, by
            rw [supNorm_smul, abs_of_pos (inv_pos.mpr (hR i)), inv_mul_le_iff₀ (hR i)]; linarith,
            by rw [smul_smul, mul_inv_cancel₀ (hR i).ne', one_smul]⟩⟩
      · rintro ⟨⟨u', hu', rfl⟩, ⟨v', hv', rfl⟩⟩
        rw [supNorm_smul, supNorm_smul, abs_of_pos (hR i)]
        exact ⟨by nlinarith [hR i, show supNorm u' ≤ 1 from hu'],
          by nlinarith [hR i, show supNorm v' ≤ 1 from hv']⟩
    rw [hEq]
    exact ((isCompact_unitCube 2).image (continuous_id.const_smul (R i))).prod
      ((isCompact_unitCube 2).image (continuous_id.const_smul (R i)))
  let K : ι → Set M := fun i => Set.range (φ i)
  let U : ι → Set M := fun i => φ i '' {q : Box i | supNorm q.1.1 < R i ∧ supNorm q.1.2 < R i}
  have hK_cl : ∀ i, IsClosed (K i) := fun i => by
    have _ := hcomp_box i
    exact (isCompact_range (hφ_cont i)).isClosed
  have hU_open : ∀ i, IsOpen (U i) := fun i => isOpen_image_openBox_4d (φ i) (hφ_cont i) (hφ_inj i)
  have hUK : ∀ i, U i ⊆ K i := fun i _ ⟨q, _, hq⟩ => ⟨q, hq⟩
  let eK : ∀ i, Box i ≃ₜ K i := fun i => by
    have _ := hcomp_box i
    exact Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofInjective (φ i) (hφ_inj i)) (continuous_induced_rng.mpr (hφ_cont i))
  have hH_maps : ∀ i t p, p ∈ Box i ↔ (H i).homeo t p ∈ Box i := fun i t p => by
    have hfix_out : ∀ q, q ∉ Box i → (H i).homeo t q = q := fun q hq => by
      refine hH_fix i t q ?_
      change ¬ (supNorm q.1 ≤ R i ∧ supNorm q.2 ≤ R i) at hq
      rcases not_and_or.mp hq with h1 | h2
      · exact Or.inl (le_of_not_ge h1)
      · exact Or.inr (le_of_not_ge h2)
    constructor
    · intro hp; by_contra hnot
      have := hfix_out ((H i).homeo t p) hnot
      exact hnot ((((H i).homeo t).injective this).symm ▸ hp)
    · intro hp; by_contra hnot
      rw [hfix_out p hnot] at hp; exact hnot hp
  have hH_symm_fix : ∀ i t p, (R i ≤ supNorm p.1 ∨ R i ≤ supNorm p.2) → ((H i).homeo t).symm p = p :=
    fun i t p hp => ((H i).homeo t).symm_apply_eq.mpr (hH_fix i t p hp).symm
  let actF : ∀ i, unitInterval × Box i → Box i := fun i p =>
    ⟨(H i).homeo p.1 p.2.1, (hH_maps i p.1 p.2.1).mp p.2.2⟩
  let actB : ∀ i, unitInterval × Box i → Box i := fun i p =>
    ⟨((H i).homeo p.1).symm p.2.1,
      (hH_maps i p.1 (((H i).homeo p.1).symm p.2.1)).mpr (by rw [((H i).homeo p.1).apply_symm_apply]; exact p.2.2)⟩
  let fwd : unitInterval × M → M := fun p =>
    if h : ∃ i, p.2 ∈ K i then
      φ h.choose (actF h.choose (p.1, (eK h.choose).symm ⟨p.2, h.choose_spec⟩))
    else p.2
  let bwd : unitInterval × M → M := fun p =>
    if h : ∃ i, p.2 ∈ K i then
      φ h.choose (actB h.choose (p.1, (eK h.choose).symm ⟨p.2, h.choose_spec⟩))
    else p.2
  have huniq : ∀ i m (hm : m ∈ K i) (h : ∃ k, m ∈ K k), h.choose = i := fun i m hm h => by
    by_contra hne
    exact Set.disjoint_left.mp (hφ_disj hne) h.choose_spec hm
  have hfwd_on : ∀ i t (q : Box i), fwd (t, φ i q) = φ i (actF i (t, q)) := fun i t q => by
    have hm : φ i q ∈ K i := ⟨q, rfl⟩
    dsimp only [fwd]; rw [dite_eq_left ⟨i, hm⟩]
    have hEq : (⟨i, hm⟩ : ∃ k, φ i q ∈ K k).choose = i := huniq i _ hm _
    have hstep : ∀ (j : ι) (hj : φ i q ∈ K j), j = i →
        φ j (actF j (t, (eK j).symm ⟨φ i q, hj⟩)) = φ i (actF i (t, q)) := by
      rintro j hj rfl
      have hback : (eK j).symm ⟨φ j q, hj⟩ = q := (eK j).symm_apply_apply q
      rw [hback]
    exact hstep _ _ hEq
  have hbwd_on : ∀ i t (q : Box i), bwd (t, φ i q) = φ i (actB i (t, q)) := fun i t q => by
    have hm : φ i q ∈ K i := ⟨q, rfl⟩
    dsimp only [bwd]; rw [dite_eq_left ⟨i, hm⟩]
    have hEq : (⟨i, hm⟩ : ∃ k, φ i q ∈ K k).choose = i := huniq i _ hm _
    have hstep : ∀ (j : ι) (hj : φ i q ∈ K j), j = i →
        φ j (actB j (t, (eK j).symm ⟨φ i q, hj⟩)) = φ i (actB i (t, q)) := by
      rintro j hj rfl
      have hback : (eK j).symm ⟨φ j q, hj⟩ = q := (eK j).symm_apply_apply q
      rw [hback]
    exact hstep _ _ hEq
  have hfwd_out : ∀ t m, m ∉ (⋃ i, U i) → fwd (t, m) = m := fun t m hm => by
    by_cases h : ∃ i, m ∈ K i
    · rcases h with ⟨i, q, rfl⟩
      rw [hfwd_on i t q]
      have hbd : R i ≤ supNorm q.1.1 ∨ R i ≤ supNorm q.1.2 := by
        by_contra hnot; push Not at hnot
        exact hm (mem_iUnion.mpr ⟨i, q, hnot, rfl⟩)
      congr 1; apply Subtype.ext; exact hH_fix i t q.1 hbd
    · dsimp only [fwd]; rw [dite_eq_right h]
  have hbwd_out : ∀ t m, m ∉ (⋃ i, U i) → bwd (t, m) = m := fun t m hm => by
    by_cases h : ∃ i, m ∈ K i
    · rcases h with ⟨i, q, rfl⟩
      rw [hbwd_on i t q]
      have hbd : R i ≤ supNorm q.1.1 ∨ R i ≤ supNorm q.1.2 := by
        by_contra hnot; push Not at hnot
        exact hm (mem_iUnion.mpr ⟨i, q, hnot, rfl⟩)
      congr 1; apply Subtype.ext; exact hH_symm_fix i t q.1 hbd
    · dsimp only [bwd]; rw [dite_eq_right h]
  have hcont_piece : ∀ (F : unitInterval × M → M)
      (hF_out : ∀ t m, m ∉ (⋃ i, U i) → F (t, m) = m)
      (hF_K : ∀ i, ContinuousOn F (Set.univ ×ˢ K i)), Continuous F := fun F hF_out hF_K => by
    let C₀ : Set (unitInterval × M) := Set.univ ×ˢ (⋃ i, U i)ᶜ
    let Ci : ι → Set (unitInterval × M) := fun i => Set.univ ×ˢ K i
    have hC₀_cl : IsClosed C₀ := isClosed_univ.prod (isOpen_iUnion hU_open).isClosed_compl
    have hCi_cl : ∀ i, IsClosed (Ci i) := fun i => isClosed_univ.prod (hK_cl i)
    have hCi_lf : LocallyFinite Ci := fun p => by
      obtain ⟨V, hVnhds, hVfin⟩ := hφ_lf p.2
      refine ⟨Set.univ ×ˢ V, prod_mem_nhds Filter.univ_mem hVnhds, hVfin.subset fun i hi => ?_⟩
      rcases hi with ⟨q, ⟨_, hqK⟩, ⟨_, hqV⟩⟩; exact ⟨q.2, hqK, hqV⟩
    have hc₀ : ContinuousOn F C₀ := continuous_snd.continuousOn.congr fun p hp => hF_out p.1 p.2 hp.2
    rw [continuous_iff_isClosed]
    intro S hS
    have hEq : F ⁻¹' S = (C₀ ∩ F ⁻¹' S) ∪ ⋃ i, (Ci i ∩ F ⁻¹' S) := by
      ext ⟨t, m⟩
      simp only [mem_union, mem_iUnion, mem_inter_iff, mem_preimage, C₀, Ci, mem_prod, mem_univ,
        true_and, mem_compl_iff]
      constructor
      · intro hs
        by_cases h : m ∈ ⋃ i, U i
        · rcases mem_iUnion.mp h with ⟨i, hi⟩; exact Or.inr ⟨i, hUK i hi, hs⟩
        · exact Or.inl ⟨by simpa [mem_iUnion] using h, hs⟩
      · rintro (⟨_, hs⟩ | ⟨_, _, hs⟩) <;> exact hs
    rw [hEq]
    exact (hc₀.preimage_isClosed_of_isClosed hC₀_cl hS).union
      ((hCi_lf.subset fun _ => inter_subset_left).isClosed_iUnion fun i =>
        (hF_K i).preimage_isClosed_of_isClosed (hCi_cl i) hS)
  have hcont_fwd : Continuous fwd := hcont_piece fwd hfwd_out fun i => by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (Set.univ ×ˢ K i).domRestrict fwd = fun p : (Set.univ ×ˢ K i : Set (unitInterval × M)) =>
        φ i (actF i (p.1.1, (eK i).symm ⟨p.1.2, p.2.2⟩)) := by
      funext ⟨⟨t, m⟩, hp⟩
      rcases hp.2 with ⟨q, hq⟩
      dsimp only at hq
      have hback : (eK i).symm ⟨m, hp.2⟩ = q := by
        apply (eK i).injective
        rw [(eK i).apply_symm_apply]
        exact Subtype.ext hq.symm
      change fwd (t, m) = φ i (actF i (t, (eK i).symm ⟨m, hp.2⟩))
      rw [hback, ← hq, hfwd_on i t q]
    rw [hfun]
    have hq : Continuous (fun p : (Set.univ ×ˢ K i : Set (unitInterval × M)) => (eK i).symm ⟨p.1.2, p.2.2⟩) :=
      (eK i).symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have hact : Continuous (actF i) :=
      ((H i).continuous_fwd.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    exact (hφ_cont i).comp (hact.comp ((continuous_fst.comp continuous_subtype_val).prodMk hq))
  have hcont_bwd : Continuous bwd := hcont_piece bwd hbwd_out fun i => by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (Set.univ ×ˢ K i).domRestrict bwd = fun p : (Set.univ ×ˢ K i : Set (unitInterval × M)) =>
        φ i (actB i (p.1.1, (eK i).symm ⟨p.1.2, p.2.2⟩)) := by
      funext ⟨⟨t, m⟩, hp⟩
      rcases hp.2 with ⟨q, hq⟩
      dsimp only at hq
      have hback : (eK i).symm ⟨m, hp.2⟩ = q := by
        apply (eK i).injective
        rw [(eK i).apply_symm_apply]
        exact Subtype.ext hq.symm
      change bwd (t, m) = φ i (actB i (t, (eK i).symm ⟨m, hp.2⟩))
      rw [hback, ← hq, hbwd_on i t q]
    rw [hfun]
    have hq : Continuous (fun p : (Set.univ ×ˢ K i : Set (unitInterval × M)) => (eK i).symm ⟨p.1.2, p.2.2⟩) :=
      (eK i).symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have hact : Continuous (actB i) :=
      ((H i).continuous_bwd.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    exact (hφ_cont i).comp (hact.comp ((continuous_fst.comp continuous_subtype_val).prodMk hq))
  let G : GlobalIsotopy M :=
    { homeo := fun t =>
        { toFun := fun m => fwd (t, m)
          invFun := fun m => bwd (t, m)
          left_inv := fun m => by
            dsimp only
            by_cases h : ∃ i, m ∈ K i
            · rcases h with ⟨i, q, rfl⟩
              rw [hfwd_on i t q, hbwd_on i t _]
              congr 1; apply Subtype.ext; exact ((H i).homeo t).symm_apply_apply q.1
            · have hnotU : m ∉ ⋃ i, U i := fun hu => by
                rcases mem_iUnion.mp hu with ⟨i, hi⟩; exact h ⟨i, hUK i hi⟩
              rw [hfwd_out t m hnotU, hbwd_out t m hnotU]
          right_inv := fun m => by
            dsimp only
            by_cases h : ∃ i, m ∈ K i
            · rcases h with ⟨i, q, rfl⟩
              rw [hbwd_on i t q, hfwd_on i t _]
              congr 1; apply Subtype.ext; exact ((H i).homeo t).apply_symm_apply q.1
            · have hnotU : m ∉ ⋃ i, U i := fun hu => by
                rcases mem_iUnion.mp hu with ⟨i, hi⟩; exact h ⟨i, hUK i hi⟩
              rw [hbwd_out t m hnotU, hfwd_out t m hnotU]
          continuous_toFun := hcont_fwd.comp (continuous_const.prodMk continuous_id)
          continuous_invFun := hcont_bwd.comp (continuous_const.prodMk continuous_id) }
      continuous_fwd := hcont_fwd
      continuous_bwd := hcont_bwd
      homeo_zero := Homeomorph.ext fun m => by
        change fwd (0, m) = m
        by_cases h : ∃ i, m ∈ K i
        · rcases h with ⟨i, q, rfl⟩
          rw [hfwd_on i 0 q]; congr 1; apply Subtype.ext
          change (H i).homeo 0 q.1 = q.1; rw [(H i).homeo_zero]; rfl
        · dsimp only [fwd]; rw [dite_eq_right h] }
  refine ⟨G, hfwd_out, fun i t q => ?_⟩
  exact ⟨(hH_maps i t q.1).mp q.2, hfwd_on i t q⟩

/-- Closed radius-`2` `supNorm`-cube `{u : Euc 2 | supNorm u ≤ 2}`. -/
abbrev Cube2R2 : Set (Euc 2) := {u : Euc 2 | supNorm u ≤ 2}

lemma isCompact_Cube2R2 : IsCompact Cube2R2 := by
  have hEq : Cube2R2 = (fun x : Euc 2 => (2 : ℝ) • x) '' unitCube 2 := by
    ext u; simp only [Cube2R2, mem_ofPred_eq, mem_image, unitCube]
    constructor
    · intro hu
      refine ⟨(1 / 2 : ℝ) • u, ?_, by rw [smul_smul]; norm_num⟩
      rw [supNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    · rintro ⟨x, hx, rfl⟩
      rw [supNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [show supNorm x ≤ 1 from hx]
  rw [hEq]
  exact (isCompact_unitCube 2).image (continuous_id.const_smul (2 : ℝ))

instance : CompactSpace Cube2R2 := isCompact_iff_compactSpace.mp isCompact_Cube2R2

/-- **Simultaneous Locally Finite Two-Knot Radial Cube-Tube Isotopy
(`exists_simultaneous_cube_twoKnot_tube_isotopy`)**:
Unifies BOTH `G_lo.symm` (expanding belt tubes `ε_i ↦ 1, 2 ε_i ↦ 5/4`) AND `G_hi_shrink`
(shrinking attaching tubes `1 ↦ δ_y i, 3/2 ↦ 2 δ_y i`) along ANY compact-fiber, locally finite,
pairwise disjoint family of tubes `β : ι → S × Cube2R2 → M` with open interiors!
Fixes outside `⋃ i, β i '' (univ ×ˢ {supNorm u < 7/4})`, fixes every core `β i (s, 0)` pointwise,
and satisfies the EXACT pointwise radial formula on every tube! -/
theorem exists_simultaneous_cube_twoKnot_tube_isotopy
    {M S ι : Type*} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace S] [CompactSpace S]
    (β : ι → S × Cube2R2 → M)
    (hβ_cont : ∀ i, Continuous (β i))
    (hβ_inj : ∀ i, Function.Injective (β i))
    (hβ_open : ∀ i, IsOpen (β i '' (Set.univ ×ˢ {u : Cube2R2 | supNorm u.1 < 7 / 4})))
    (hβ_disj : Pairwise (Disjoint on fun i => Set.range (β i)))
    (hβ_lf : LocallyFinite (fun i => Set.range (β i)))
    (a₁ a₂ b₁ b₂ : ι → ℝ)
    (ha1 : ∀ i, 0 < a₁ i) (ha12 : ∀ i, a₁ i < a₂ i) (ha2 : ∀ i, a₂ i < 7 / 4)
    (hb1 : ∀ i, 0 < b₁ i) (hb12 : ∀ i, b₁ i < b₂ i) (hb2 : ∀ i, b₂ i < 7 / 4) :
    ∃ G : GlobalIsotopy M,
      (∀ (t : unitInterval) (m : M),
        m ∉ (⋃ i, β i '' (Set.univ ×ˢ {u : Cube2R2 | supNorm u.1 < 7 / 4})) → G.homeo t m = m) ∧
      (∀ (i : ι) (t : unitInterval) (s : S),
        G.homeo t (β i (s, ⟨0, by change supNorm (0 : Euc 2) ≤ 2; rw [supNorm_zero]; norm_num⟩)) =
          β i (s, ⟨0, by change supNorm (0 : Euc 2) ≤ 2; rw [supNorm_zero]; norm_num⟩)) ∧
      (∀ (i : ι) (s : S) (u : Cube2R2),
        ∃ hu' : supNorm (plTwoKnotRatio (a₁ i) (a₂ i) (b₁ i) (b₂ i) (supNorm u.1) • u.1) ≤ 2,
          G.homeo 1 (β i (s, u)) =
            β i (s, ⟨plTwoKnotRatio (a₁ i) (a₂ i) (b₁ i) (b₂ i) (supNorm u.1) • u.1, hu'⟩)) := by
  classical
  let K : ι → Set M := fun i => Set.range (β i)
  let U : ι → Set M := fun i => β i '' (Set.univ ×ˢ {u : Cube2R2 | supNorm u.1 < 7 / 4})
  have hK_cl : ∀ i, IsClosed (K i) := fun i => (isCompact_range (hβ_cont i)).isClosed
  have hUK : ∀ i, U i ⊆ K i := fun i _ ⟨p, _, hp⟩ => ⟨p, hp⟩
  let eK : ∀ i, (S × Cube2R2) ≃ₜ K i := fun i =>
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofInjective (β i) (hβ_inj i)) (continuous_induced_rng.mpr (hβ_cont i))
  let c1 : ι → unitInterval → ℝ := fun i t => (1 - t.1) * a₁ i + t.1 * b₁ i
  let c2 : ι → unitInterval → ℝ := fun i t => (1 - t.1) * a₂ i + t.1 * b₂ i
  have hc_ord : ∀ i t, 0 < c1 i t ∧ c1 i t < c2 i t ∧ c2 i t < 7 / 4 := fun i t => by
    have ht0 := t.2.1; have ht1 := t.2.2
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [c1]; by_cases h : t.1 = 0
      · rw [h]; linarith [ha1 i]
      · nlinarith [ha1 i, hb1 i, lt_of_le_of_ne ht0 (Ne.symm h)]
    · dsimp only [c1, c2]; by_cases h : t.1 = 0
      · rw [h]; linarith [ha12 i]
      · nlinarith [ha12 i, hb12 i, lt_of_le_of_ne ht0 (Ne.symm h)]
    · dsimp only [c2]; by_cases h : t.1 = 0
      · rw [h]; linarith [ha2 i]
      · nlinarith [ha2 i, hb2 i, lt_of_le_of_ne ht0 (Ne.symm h)]
  have hle2 : ∀ {p₁ p₂ q₁ q₂ : ℝ}, 0 < p₁ → p₁ < p₂ → p₂ < 7 / 4 → 0 < q₁ → q₁ < q₂ → q₂ < 7 / 4 →
      ∀ u : Cube2R2, supNorm (plTwoKnotRatio p₁ p₂ q₁ q₂ (supNorm u.1) • u.1) ≤ 2 := by
    intro p₁ p₂ q₁ q₂ hp1 hp12 hp2 hq1 hq12 hq2 u
    have hpos := plTwoKnotRatio_pos hp1 hp12 hp2 hq1 hq12 hq2 (s := supNorm u.1)
    rw [supNorm_smul, abs_of_pos hpos, plTwoKnotRatio_mul hp1]
    unfold plTwoKnot
    have hu2 : supNorm u.1 ≤ 2 := u.2
    split_ifs with h1 h2 h3
    · have : q₁ / p₁ * supNorm u.1 ≤ q₁ := by
        have hq : 0 ≤ q₁ / p₁ := div_nonneg hq1.le hp1.le
        calc q₁ / p₁ * supNorm u.1 ≤ q₁ / p₁ * p₁ := mul_le_mul_of_nonneg_left h1 hq
          _ = q₁ := div_mul_cancel₀ _ hp1.ne'
      linarith
    · have : (q₂ - q₁) / (p₂ - p₁) * (supNorm u.1 - p₁) ≤ q₂ - q₁ := by
        have hq : 0 ≤ (q₂ - q₁) / (p₂ - p₁) := div_nonneg (by linarith) (by linarith)
        calc (q₂ - q₁) / (p₂ - p₁) * (supNorm u.1 - p₁)
            ≤ (q₂ - q₁) / (p₂ - p₁) * (p₂ - p₁) := mul_le_mul_of_nonneg_left (by linarith) hq
          _ = q₂ - q₁ := div_mul_cancel₀ _ (by linarith)
      linarith
    · have : (7 / 4 - q₂) / (7 / 4 - p₂) * (supNorm u.1 - p₂) ≤ 7 / 4 - q₂ := by
        have hq : 0 ≤ (7 / 4 - q₂) / (7 / 4 - p₂) := div_nonneg (by linarith) (by linarith)
        calc (7 / 4 - q₂) / (7 / 4 - p₂) * (supNorm u.1 - p₂)
            ≤ (7 / 4 - q₂) / (7 / 4 - p₂) * (7 / 4 - p₂) := mul_le_mul_of_nonneg_left (by linarith) hq
          _ = 7 / 4 - q₂ := div_mul_cancel₀ _ (by linarith)
      linarith
    · exact hu2
  have hcancel : ∀ {p₁ p₂ q₁ q₂ : ℝ}, 0 < p₁ → p₁ < p₂ → p₂ < 7 / 4 → 0 < q₁ → q₁ < q₂ → q₂ < 7 / 4 →
      ∀ u : Euc 2,
        plTwoKnotRatio q₁ q₂ p₁ p₂ (supNorm (plTwoKnotRatio p₁ p₂ q₁ q₂ (supNorm u) • u)) •
          (plTwoKnotRatio p₁ p₂ q₁ q₂ (supNorm u) • u) = u := by
    intro p₁ p₂ q₁ q₂ hp1 hp12 hp2 hq1 hq12 hq2 u
    by_cases hu : u = 0
    · rw [hu, smul_zero, smul_zero]
    · have hpos_u : 0 < supNorm u := supNorm_pos_of_ne_zero hu
      have hpos_r := plTwoKnotRatio_pos hp1 hp12 hp2 hq1 hq12 hq2 (s := supNorm u)
      have hsn : supNorm (plTwoKnotRatio p₁ p₂ q₁ q₂ (supNorm u) • u) = plTwoKnot p₁ p₂ q₁ q₂ (supNorm u) := by
        rw [supNorm_smul, abs_of_pos hpos_r, plTwoKnotRatio_mul hp1]
      rw [hsn, smul_smul]
      have hprod : plTwoKnotRatio q₁ q₂ p₁ p₂ (plTwoKnot p₁ p₂ q₁ q₂ (supNorm u)) *
          plTwoKnotRatio p₁ p₂ q₁ q₂ (supNorm u) = 1 := by
        have hmul : (plTwoKnotRatio q₁ q₂ p₁ p₂ (plTwoKnot p₁ p₂ q₁ q₂ (supNorm u)) *
            plTwoKnotRatio p₁ p₂ q₁ q₂ (supNorm u)) * supNorm u = supNorm u := by
          rw [mul_assoc, plTwoKnotRatio_mul hp1, plTwoKnotRatio_mul hq1,
            plTwoKnot_inv hp1 hp12 hp2 hq1 hq12 hq2]
        exact mul_right_cancel₀ hpos_u.ne' (by simpa [one_mul] using hmul)
      rw [hprod, one_smul]
  have hfix_ge : ∀ {p₁ p₂ q₁ q₂ : ℝ}, 0 < p₁ → p₁ < p₂ → p₂ < 7 / 4 → 0 < q₁ → q₁ < q₂ → q₂ < 7 / 4 →
      ∀ u : Euc 2, 7 / 4 ≤ supNorm u → plTwoKnotRatio p₁ p₂ q₁ q₂ (supNorm u) • u = u := by
    intro p₁ p₂ q₁ q₂ hp1 hp12 hp2 hq1 hq12 hq2 u hu
    have hgt1 : ¬ supNorm u ≤ p₁ := by linarith
    have hgt2 : ¬ supNorm u ≤ p₂ := by linarith
    have hpos : 0 < supNorm u := by linarith
    have hrat : plTwoKnotRatio p₁ p₂ q₁ q₂ (supNorm u) = 1 := by
      unfold plTwoKnotRatio plTwoKnot
      rw [ite_eq_right hgt1, ite_eq_right hgt1, ite_eq_right hgt2]
      by_cases h3 : supNorm u ≤ 7 / 4
      · have heq : supNorm u = 7 / 4 := le_antisymm h3 hu
        rw [ite_eq_left h3, heq, div_mul_cancel₀ _ (by linarith : 7 / 4 - p₂ ≠ 0), add_sub_cancel]
        norm_num
      · rw [ite_eq_right h3, div_self hpos.ne']
    rw [hrat, one_smul]
  let actF : ∀ i, unitInterval × Cube2R2 → Cube2R2 := fun i p =>
    ⟨plTwoKnotRatio (a₁ i) (a₂ i) (c1 i p.1) (c2 i p.1) (supNorm p.2.1) • p.2.1,
      hle2 (ha1 i) (ha12 i) (ha2 i) (hc_ord i p.1).1 (hc_ord i p.1).2.1 (hc_ord i p.1).2.2 p.2⟩
  let actB : ∀ i, unitInterval × Cube2R2 → Cube2R2 := fun i p =>
    ⟨plTwoKnotRatio (c1 i p.1) (c2 i p.1) (a₁ i) (a₂ i) (supNorm p.2.1) • p.2.1,
      hle2 (hc_ord i p.1).1 (hc_ord i p.1).2.1 (hc_ord i p.1).2.2 (ha1 i) (ha12 i) (ha2 i) p.2⟩
  let fwd : unitInterval × M → M := fun p =>
    if h : ∃ i, p.2 ∈ K i then
      let q := (eK h.choose).symm ⟨p.2, h.choose_spec⟩
      β h.choose (q.1, actF h.choose (p.1, q.2))
    else p.2
  let bwd : unitInterval × M → M := fun p =>
    if h : ∃ i, p.2 ∈ K i then
      let q := (eK h.choose).symm ⟨p.2, h.choose_spec⟩
      β h.choose (q.1, actB h.choose (p.1, q.2))
    else p.2
  have huniq : ∀ i m (hm : m ∈ K i) (h : ∃ k, m ∈ K k), h.choose = i := fun i m hm h => by
    by_contra hne
    exact Set.disjoint_left.mp (hβ_disj hne) h.choose_spec hm
  have hfwd_on : ∀ i t s u, fwd (t, β i (s, u)) = β i (s, actF i (t, u)) := fun i t s u => by
    have hm : β i (s, u) ∈ K i := ⟨(s, u), rfl⟩
    dsimp only [fwd]; rw [dite_eq_left ⟨i, hm⟩]
    have hEq : (⟨i, hm⟩ : ∃ k, β i (s, u) ∈ K k).choose = i := huniq i _ hm _
    have hstep : ∀ (j : ι) (hj : β i (s, u) ∈ K j), j = i →
        β j (((eK j).symm ⟨β i (s, u), hj⟩).1, actF j (t, ((eK j).symm ⟨β i (s, u), hj⟩).2)) =
          β i (s, actF i (t, u)) := by
      rintro j hj rfl
      have hback : (eK j).symm ⟨β j (s, u), hj⟩ = (s, u) := (eK j).symm_apply_apply (s, u)
      rw [hback]
    exact hstep _ _ hEq
  have hbwd_on : ∀ i t s u, bwd (t, β i (s, u)) = β i (s, actB i (t, u)) := fun i t s u => by
    have hm : β i (s, u) ∈ K i := ⟨(s, u), rfl⟩
    dsimp only [bwd]; rw [dite_eq_left ⟨i, hm⟩]
    have hEq : (⟨i, hm⟩ : ∃ k, β i (s, u) ∈ K k).choose = i := huniq i _ hm _
    have hstep : ∀ (j : ι) (hj : β i (s, u) ∈ K j), j = i →
        β j (((eK j).symm ⟨β i (s, u), hj⟩).1, actB j (t, ((eK j).symm ⟨β i (s, u), hj⟩).2)) =
          β i (s, actB i (t, u)) := by
      rintro j hj rfl
      have hback : (eK j).symm ⟨β j (s, u), hj⟩ = (s, u) := (eK j).symm_apply_apply (s, u)
      rw [hback]
    exact hstep _ _ hEq
  have hfwd_out : ∀ t m, m ∉ (⋃ i, U i) → fwd (t, m) = m := fun t m hm => by
    by_cases h : ∃ i, m ∈ K i
    · rcases h with ⟨i, ⟨s, u⟩, rfl⟩
      rw [hfwd_on i t s u]
      have hge : 7 / 4 ≤ supNorm u.1 := le_of_not_gt fun hlt =>
        hm (mem_iUnion.mpr ⟨i, (s, u), ⟨mem_univ _, hlt⟩, rfl⟩)
      congr 2; apply Subtype.ext
      exact hfix_ge (ha1 i) (ha12 i) (ha2 i) (hc_ord i t).1 (hc_ord i t).2.1 (hc_ord i t).2.2 u.1 hge
    · dsimp only [fwd]; rw [dite_eq_right h]
  have hbwd_out : ∀ t m, m ∉ (⋃ i, U i) → bwd (t, m) = m := fun t m hm => by
    by_cases h : ∃ i, m ∈ K i
    · rcases h with ⟨i, ⟨s, u⟩, rfl⟩
      rw [hbwd_on i t s u]
      have hge : 7 / 4 ≤ supNorm u.1 := le_of_not_gt fun hlt =>
        hm (mem_iUnion.mpr ⟨i, (s, u), ⟨mem_univ _, hlt⟩, rfl⟩)
      congr 2; apply Subtype.ext
      exact hfix_ge (hc_ord i t).1 (hc_ord i t).2.1 (hc_ord i t).2.2 (ha1 i) (ha12 i) (ha2 i) u.1 hge
    · dsimp only [bwd]; rw [dite_eq_right h]
  have hcont_c1 : ∀ i, Continuous (c1 i) := fun i =>
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  have hcont_c2 : ∀ i, Continuous (c2 i) := fun i =>
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  have hcont_piece : ∀ (F : unitInterval × M → M)
      (hF_out : ∀ t m, m ∉ (⋃ i, U i) → F (t, m) = m)
      (hF_K : ∀ i, ContinuousOn F (Set.univ ×ˢ K i)), Continuous F := fun F hF_out hF_K => by
    let C₀ : Set (unitInterval × M) := Set.univ ×ˢ (⋃ i, U i)ᶜ
    let Ci : ι → Set (unitInterval × M) := fun i => Set.univ ×ˢ K i
    have hC₀_cl : IsClosed C₀ := isClosed_univ.prod (isOpen_iUnion hβ_open).isClosed_compl
    have hCi_cl : ∀ i, IsClosed (Ci i) := fun i => isClosed_univ.prod (hK_cl i)
    have hCi_lf : LocallyFinite Ci := fun p => by
      obtain ⟨V, hVnhds, hVfin⟩ := hβ_lf p.2
      refine ⟨Set.univ ×ˢ V, prod_mem_nhds Filter.univ_mem hVnhds, hVfin.subset fun i hi => ?_⟩
      rcases hi with ⟨q, ⟨_, hqK⟩, ⟨_, hqV⟩⟩; exact ⟨q.2, hqK, hqV⟩
    have hc₀ : ContinuousOn F C₀ := continuous_snd.continuousOn.congr fun p hp => hF_out p.1 p.2 hp.2
    rw [continuous_iff_isClosed]
    intro S hS
    have hEq : F ⁻¹' S = (C₀ ∩ F ⁻¹' S) ∪ ⋃ i, (Ci i ∩ F ⁻¹' S) := by
      ext ⟨t, m⟩
      simp only [mem_union, mem_iUnion, mem_inter_iff, mem_preimage, C₀, Ci, mem_prod, mem_univ,
        true_and, mem_compl_iff]
      constructor
      · intro hs
        by_cases h : m ∈ ⋃ i, U i
        · rcases mem_iUnion.mp h with ⟨i, hi⟩; exact Or.inr ⟨i, hUK i hi, hs⟩
        · exact Or.inl ⟨by simpa [mem_iUnion] using h, hs⟩
      · rintro (⟨_, hs⟩ | ⟨_, _, hs⟩) <;> exact hs
    rw [hEq]
    exact (hc₀.preimage_isClosed_of_isClosed hC₀_cl hS).union
      ((hCi_lf.subset fun _ => inter_subset_left).isClosed_iUnion fun i =>
        (hF_K i).preimage_isClosed_of_isClosed (hCi_cl i) hS)
  have hcont_fwd : Continuous fwd := hcont_piece fwd hfwd_out fun i => by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (Set.univ ×ˢ K i).domRestrict fwd = fun p : (Set.univ ×ˢ K i : Set (unitInterval × M)) =>
        let q := (eK i).symm ⟨p.1.2, p.2.2⟩
        β i (q.1, actF i (p.1.1, q.2)) := by
      funext ⟨⟨t, m⟩, hp⟩
      rcases hp.2 with ⟨⟨s, u⟩, hq⟩
      dsimp only at hq
      have hback : (eK i).symm ⟨m, hp.2⟩ = (s, u) := by
        apply (eK i).injective
        rw [(eK i).apply_symm_apply]
        exact Subtype.ext hq.symm
      change fwd (t, m) = _
      dsimp only; rw [hback, ← hq, hfwd_on i t s u]
    rw [hfun]
    have hq : Continuous (fun p : (Set.univ ×ˢ K i : Set (unitInterval × M)) => (eK i).symm ⟨p.1.2, p.2.2⟩) :=
      (eK i).symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have hact : Continuous (actF i) :=
      ((continuousOn_plTwoKnotRatio.comp_continuous
        ((((continuous_const.prodMk continuous_const).prodMk
          (((hcont_c1 i).comp continuous_fst).prodMk ((hcont_c2 i).comp continuous_fst))).prodMk
          (continuous_supNorm.comp (continuous_subtype_val.comp continuous_snd))))
        (fun p => ⟨ha1 i, ha12 i, ha2 i, (hc_ord i p.1).1, (hc_ord i p.1).2.1, (hc_ord i p.1).2.2⟩)).smul
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _
    exact (hβ_cont i).comp ((continuous_fst.comp hq).prodMk
      (hact.comp ((continuous_fst.comp continuous_subtype_val).prodMk (continuous_snd.comp hq))))
  have hcont_bwd : Continuous bwd := hcont_piece bwd hbwd_out fun i => by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (Set.univ ×ˢ K i).domRestrict bwd = fun p : (Set.univ ×ˢ K i : Set (unitInterval × M)) =>
        let q := (eK i).symm ⟨p.1.2, p.2.2⟩
        β i (q.1, actB i (p.1.1, q.2)) := by
      funext ⟨⟨t, m⟩, hp⟩
      rcases hp.2 with ⟨⟨s, u⟩, hq⟩
      dsimp only at hq
      have hback : (eK i).symm ⟨m, hp.2⟩ = (s, u) := by
        apply (eK i).injective
        rw [(eK i).apply_symm_apply]
        exact Subtype.ext hq.symm
      change bwd (t, m) = _
      dsimp only; rw [hback, ← hq, hbwd_on i t s u]
    rw [hfun]
    have hq : Continuous (fun p : (Set.univ ×ˢ K i : Set (unitInterval × M)) => (eK i).symm ⟨p.1.2, p.2.2⟩) :=
      (eK i).symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have hact : Continuous (actB i) :=
      ((continuousOn_plTwoKnotRatio.comp_continuous
        (((((hcont_c1 i).comp continuous_fst).prodMk ((hcont_c2 i).comp continuous_fst)).prodMk
          (continuous_const.prodMk continuous_const)).prodMk
          (continuous_supNorm.comp (continuous_subtype_val.comp continuous_snd)))
        (fun p => ⟨(hc_ord i p.1).1, (hc_ord i p.1).2.1, (hc_ord i p.1).2.2, ha1 i, ha12 i, ha2 i⟩)).smul
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _
    exact (hβ_cont i).comp ((continuous_fst.comp hq).prodMk
      (hact.comp ((continuous_fst.comp continuous_subtype_val).prodMk (continuous_snd.comp hq))))
  let G : GlobalIsotopy M :=
    { homeo := fun t =>
        { toFun := fun m => fwd (t, m)
          invFun := fun m => bwd (t, m)
          left_inv := fun m => by
            dsimp only
            by_cases h : ∃ i, m ∈ K i
            · rcases h with ⟨i, ⟨s, u⟩, rfl⟩
              rw [hfwd_on i t s u, hbwd_on i t s _]
              congr 2; apply Subtype.ext
              exact hcancel (ha1 i) (ha12 i) (ha2 i) (hc_ord i t).1 (hc_ord i t).2.1 (hc_ord i t).2.2 u.1
            · have hnotU : m ∉ ⋃ i, U i := fun hu => by
                rcases mem_iUnion.mp hu with ⟨i, hi⟩; exact h ⟨i, hUK i hi⟩
              rw [hfwd_out t m hnotU, hbwd_out t m hnotU]
          right_inv := fun m => by
            dsimp only
            by_cases h : ∃ i, m ∈ K i
            · rcases h with ⟨i, ⟨s, u⟩, rfl⟩
              rw [hbwd_on i t s u, hfwd_on i t s _]
              congr 2; apply Subtype.ext
              exact hcancel (hc_ord i t).1 (hc_ord i t).2.1 (hc_ord i t).2.2 (ha1 i) (ha12 i) (ha2 i) u.1
            · have hnotU : m ∉ ⋃ i, U i := fun hu => by
                rcases mem_iUnion.mp hu with ⟨i, hi⟩; exact h ⟨i, hUK i hi⟩
              rw [hbwd_out t m hnotU, hfwd_out t m hnotU]
          continuous_toFun := hcont_fwd.comp (continuous_const.prodMk continuous_id)
          continuous_invFun := hcont_bwd.comp (continuous_const.prodMk continuous_id) }
      continuous_fwd := hcont_fwd
      continuous_bwd := hcont_bwd
      homeo_zero := Homeomorph.ext fun m => by
        change fwd (0, m) = m
        by_cases h : ∃ i, m ∈ K i
        · rcases h with ⟨i, ⟨s, u⟩, rfl⟩
          rw [hfwd_on i 0 s u]; congr 2; apply Subtype.ext
          have hc10 : c1 i 0 = a₁ i := by dsimp only [c1]; simp
          have hc20 : c2 i 0 = a₂ i := by dsimp only [c2]; simp
          change plTwoKnotRatio (a₁ i) (a₂ i) (c1 i 0) (c2 i 0) (supNorm u.1) • u.1 = u.1
          rw [hc10, hc20]
          by_cases hu : u.1 = 0
          · rw [hu, smul_zero]
          · have hpos : 0 < supNorm u.1 := supNorm_pos_of_ne_zero hu
            have hself : plTwoKnotRatio (a₁ i) (a₂ i) (a₁ i) (a₂ i) (supNorm u.1) = 1 := by
              unfold plTwoKnotRatio plTwoKnot
              split_ifs with h1 h2 h3
              · exact div_self (ha1 i).ne'
              · rw [div_self (by linarith [ha12 i] : a₂ i - a₁ i ≠ 0), one_mul, add_sub_cancel, div_self hpos.ne']
              · rw [div_self (by linarith [ha2 i] : 7 / 4 - a₂ i ≠ 0), one_mul, add_sub_cancel, div_self hpos.ne']
              · exact div_self hpos.ne'
            rw [hself, one_smul]
        · dsimp only [fwd]; rw [dite_eq_right h] }
  refine ⟨G, hfwd_out, fun i t s => ?_, fun i s u => ?_⟩
  · change fwd (t, β i (s, _)) = _
    rw [hfwd_on i t s _]; congr 2; apply Subtype.ext; exact smul_zero _
  · have hc11 : c1 i 1 = b₁ i := by dsimp only [c1]; simp
    have hc21 : c2 i 1 = b₂ i := by dsimp only [c2]; simp
    refine ⟨hle2 (ha1 i) (ha12 i) (ha2 i) (hb1 i) (hb12 i) (hb2 i) u, ?_⟩
    change fwd (1, β i (s, u)) = _
    rw [hfwd_on i 1 s u]; congr 2; apply Subtype.ext
    change plTwoKnotRatio (a₁ i) (a₂ i) (c1 i 1) (c2 i 1) (supNorm u.1) • u.1 = _
    rw [hc11, hc21]

end Part3BSimultaneousLocallyFiniteIsotopies

/-! ### Part 3C — `S2Belt`, `S2Att3`, `psiS2`, 4D Tube Openness & `Aligned23HandleData → Product` -/

section Part3CAligned23HandleData

/-- Belt 2-sphere `S²_belt = ∂([-1, 1]² × [-1, 1/3])` of the model 5D 2-handle `ModelH2`. -/
abbrev S2Belt : Set (Euc 2 × ℝ) :=
  {p : Euc 2 × ℝ | supNorm p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 / 3 ∧
    (supNorm p.1 = 1 ∨ p.2 = -1 ∨ p.2 = 1 / 3)}

/-- Attaching 2-sphere `S²_att3 = ∂([-1, 1]² × [1/3, 1])` of the model 5D 3-handle `ModelH3`. -/
abbrev S2Att3 : Set (Euc 2 × ℝ) :=
  {p : Euc 2 × ℝ | supNorm p.1 ≤ 1 ∧ 1 / 3 ≤ p.2 ∧ p.2 ≤ 1 ∧
    (supNorm p.1 = 1 ∨ p.2 = 1 / 3 ∨ p.2 = 1)}

/-- Equator 3-sphere `B4Att ∩ B4Top = ∂B4Att = ∂B4Top` of the model cancelling 2/3-handle pair. -/
abbrev B4Equator : Set P5 := B4Att ∩ B4Top

lemma isClosed_S2Belt : IsClosed S2Belt := by
  have hEq : S2Belt =
      {p : Euc 2 × ℝ | supNorm p.1 ≤ 1} ∩ {p | -1 ≤ p.2} ∩ {p | p.2 ≤ 1 / 3} ∩
      ({p | supNorm p.1 = 1} ∪ {p | p.2 = -1} ∪ {p | p.2 = 1 / 3}) := by
    ext p; simp only [S2Belt, mem_inter_iff, mem_union, mem_ofPred_eq]; tauto
  rw [hEq]
  refine (((isClosed_le (continuous_supNorm.comp continuous_fst) continuous_const).inter
    (isClosed_le continuous_const continuous_snd)).inter
    (isClosed_le continuous_snd continuous_const)).inter
    (((isClosed_eq (continuous_supNorm.comp continuous_fst) continuous_const).union
      (isClosed_eq continuous_snd continuous_const)).union
      (isClosed_eq continuous_snd continuous_const))

lemma isCompact_S2Belt : IsCompact S2Belt :=
  IsCompact.of_isClosed_subset ((isCompact_unitCube 2).prod isCompact_Icc) isClosed_S2Belt
    fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.1⟩

instance : CompactSpace S2Belt := isCompact_iff_compactSpace.mp isCompact_S2Belt

lemma isClosed_S2Att3 : IsClosed S2Att3 := by
  have hEq : S2Att3 =
      {p : Euc 2 × ℝ | supNorm p.1 ≤ 1} ∩ {p | 1 / 3 ≤ p.2} ∩ {p | p.2 ≤ 1} ∩
      ({p | supNorm p.1 = 1} ∪ {p | p.2 = 1 / 3} ∪ {p | p.2 = 1}) := by
    ext p; simp only [S2Att3, mem_inter_iff, mem_union, mem_ofPred_eq]; tauto
  rw [hEq]
  refine (((isClosed_le (continuous_supNorm.comp continuous_fst) continuous_const).inter
    (isClosed_le continuous_const continuous_snd)).inter
    (isClosed_le continuous_snd continuous_const)).inter
    (((isClosed_eq (continuous_supNorm.comp continuous_fst) continuous_const).union
      (isClosed_eq continuous_snd continuous_const)).union
      (isClosed_eq continuous_snd continuous_const))

lemma isCompact_S2Att3 : IsCompact S2Att3 :=
  IsCompact.of_isClosed_subset ((isCompact_unitCube 2).prod isCompact_Icc) isClosed_S2Att3
    fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.1⟩

instance : CompactSpace S2Att3 := isCompact_iff_compactSpace.mp isCompact_S2Att3

/-- Explicit cube chart `psiS2Fun : Euc 2 → Euc 2 × ℝ` sending `Cube2R2` injectively onto
`S2Belt \ {z = -1 ∧ supNorm y < 1}`:
- `supNorm y ≤ 1`: `(y, 1/3)` (smooth north cap);
- `1 ≤ supNorm y ≤ 2`: `((1 / supNorm y) • y, 1/3 - (4/3)*(supNorm y - 1))` (side cylinder). -/
def psiS2Fun (y : Euc 2) : Euc 2 × ℝ :=
  if supNorm y ≤ 1 then (y, 1 / 3)
  else ((1 / supNorm y) • y, 1 / 3 - (4 / 3) * (supNorm y - 1))

lemma psiS2Fun_mem_S2Belt {y : Euc 2} (hy : supNorm y ≤ 2) : psiS2Fun y ∈ S2Belt := by
  unfold psiS2Fun
  by_cases h1 : supNorm y ≤ 1
  · rw [ite_eq_left h1]
    exact ⟨h1, by norm_num, le_rfl, Or.inr (Or.inr rfl)⟩
  · rw [ite_eq_right h1]
    have hpos : 0 < supNorm y := by linarith [not_le.mp h1]
    have hsn1 : supNorm ((1 / supNorm y) • y) = 1 := by
      rw [supNorm_smul, abs_of_pos (one_div_pos.mpr hpos), one_div_mul_cancel hpos.ne']
    exact ⟨hsn1.le, by linarith, by linarith [not_le.mp h1], Or.inl hsn1⟩

lemma continuous_psiS2Fun : Continuous psiS2Fun := by
  let S₁ : Set (Euc 2) := {y | supNorm y ≤ 1}
  let S₂ : Set (Euc 2) := {y | 1 ≤ supNorm y}
  have hS₁ : IsClosed S₁ := isClosed_le continuous_supNorm continuous_const
  have hS₂ : IsClosed S₂ := isClosed_le continuous_const continuous_supNorm
  have hc1 : ContinuousOn psiS2Fun S₁ :=
    (continuous_id.prodMk (continuous_const : Continuous fun _ : Euc 2 => (1 / 3 : ℝ))).continuousOn.congr fun y hy => by
      unfold psiS2Fun; rw [ite_eq_left (show supNorm y ≤ 1 from hy)]; rfl
  have hc2 : ContinuousOn psiS2Fun S₂ := by
    have hf : ContinuousOn
        (fun y : Euc 2 => ((1 / supNorm y) • y, (1 / 3 : ℝ) - (4 / 3) * (supNorm y - 1))) S₂ :=
      ((continuousOn_const.div continuous_supNorm.continuousOn
          fun y hy => by change (1 : ℝ) ≤ supNorm y at hy; linarith).smul continuousOn_id).prodMk
        (continuousOn_const.sub (continuousOn_const.mul (continuous_supNorm.continuousOn.sub continuousOn_const)))
    refine hf.congr fun y hy => ?_
    unfold psiS2Fun
    by_cases h1 : supNorm y ≤ 1
    · have heq : supNorm y = 1 := le_antisymm h1 hy
      dsimp only; rw [ite_eq_left h1, heq]; apply Prod.ext <;> simp
    · rw [ite_eq_right h1]
  exact continuousOn_univ.mp ((hc1.union_of_isClosed hc2 hS₁ hS₂).mono fun y _ => le_total (supNorm y) 1)

lemma psiS2Fun_injective_on_Cube2R2 :
    ∀ ⦃y₁ y₂ : Euc 2⦄, supNorm y₁ ≤ 2 → supNorm y₂ ≤ 2 → psiS2Fun y₁ = psiS2Fun y₂ → y₁ = y₂ := by
  intro y₁ y₂ _ _ hEq
  unfold psiS2Fun at hEq
  by_cases h1 : supNorm y₁ ≤ 1 <;> by_cases h2 : supNorm y₂ ≤ 1
  · rw [ite_eq_left h1, ite_eq_left h2] at hEq
    exact congrArg Prod.fst hEq
  · rw [ite_eq_left h1, ite_eq_right h2] at hEq
    have hz := congrArg Prod.snd hEq; dsimp only at hz
    linarith [not_le.mp h2]
  · rw [ite_eq_right h1, ite_eq_left h2] at hEq
    have hz := congrArg Prod.snd hEq; dsimp only at hz
    linarith [not_le.mp h1]
  · rw [ite_eq_right h1, ite_eq_right h2] at hEq
    have hz := congrArg Prod.snd hEq; dsimp only at hz
    have hsn : supNorm y₁ = supNorm y₂ := by linarith
    have hdir := congrArg Prod.fst hEq; dsimp only at hdir
    rw [hsn] at hdir
    have hpos : 0 < supNorm y₂ := by linarith [not_le.mp h2]
    have hmul := congrArg (fun v : Euc 2 => supNorm y₂ • v) hdir
    rw [smul_smul, smul_smul, mul_one_div_cancel hpos.ne', one_smul, one_smul] at hmul
    exact hmul

/-- Subtype-valued chart `psiS2 : Cube2R2 → S2Belt`. -/
def psiS2 (y : Cube2R2) : S2Belt := ⟨psiS2Fun y.1, psiS2Fun_mem_S2Belt y.2⟩

lemma continuous_psiS2 : Continuous psiS2 :=
  continuous_induced_rng.mpr (continuous_psiS2Fun.comp continuous_subtype_val)

lemma injective_psiS2 : Function.Injective psiS2 := fun y₁ y₂ h =>
  Subtype.ext (psiS2Fun_injective_on_Cube2R2 y₁.2 y₂.2 (congrArg Subtype.val h))

lemma psiS2Fun_of_le_one {y : Euc 2} (hy : supNorm y ≤ 1) : psiS2Fun y = (y, 1 / 3) := by
  unfold psiS2Fun; rw [ite_eq_left hy]

lemma psiS2Fun_scale_unit {y : Euc 2} (hy : supNorm y = 1) {β : ℝ} (hβ : 0 ≤ β) :
    psiS2Fun ((1 + β / 2) • y) = (y, 1 / 3 - (2 / 3) * β) := by
  have hsn : supNorm ((1 + β / 2) • y) = 1 + β / 2 := by
    rw [supNorm_smul, abs_of_pos (by linarith), hy, mul_one]
  unfold psiS2Fun
  by_cases hβ0 : β = 0
  · subst hβ0
    rw [ite_eq_left (by rw [hsn]; norm_num)]
    simp
  · have hgt : ¬ supNorm ((1 + β / 2) • y) ≤ 1 := by
      rw [hsn]; have : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0); linarith
    rw [ite_eq_right hgt, hsn, smul_smul, one_div_mul_cancel (by linarith), one_smul]
    exact Prod.ext rfl (by ring)

lemma psiS2Fun_image_open_eq :
    psiS2Fun '' {y : Euc 2 | supNorm y < 2} = {p : Euc 2 × ℝ | p ∈ S2Belt ∧ -1 < p.2} := by
  ext p; constructor
  · rintro ⟨y, hy, rfl⟩
    have hy2 : supNorm y < 2 := hy
    refine ⟨psiS2Fun_mem_S2Belt hy2.le, ?_⟩
    unfold psiS2Fun; split_ifs <;> linarith
  · rintro ⟨hp, hz⟩
    by_cases htop : p.2 = 1 / 3
    · refine ⟨p.1, show supNorm p.1 < 2 by linarith [hp.1], ?_⟩
      rw [psiS2Fun_of_le_one hp.1]
      exact Prod.ext rfl htop.symm
    · have hsn1 : supNorm p.1 = 1 := by
        rcases hp.2.2.2 with h1 | h2 | h3
        · exact h1
        · linarith
        · exact False.elim (htop h3)
      have hzlt : p.2 < 1 / 3 := lt_of_le_of_ne hp.2.2.1 htop
      let β : ℝ := (3 / 2) * (1 / 3 - p.2)
      have hβ0 : 0 ≤ β := by dsimp only [β]; linarith
      have hβ2 : β < 2 := by dsimp only [β]; linarith
      refine ⟨(1 + β / 2) • p.1, ?_, ?_⟩
      · change supNorm ((1 + β / 2) • p.1) < 2
        rw [supNorm_smul, abs_of_pos (by linarith), hsn1, mul_one]; linarith
      · rw [psiS2Fun_scale_unit hsn1 hβ0]
        exact Prod.ext rfl (by dsimp only [β]; ring)

/-- Reflection homeomorphism `S2Belt ≃ₜ S2Belt` swapping `z = 1/3` and `z = -1`. -/
def s2BeltFlip : S2Belt ≃ₜ S2Belt where
  toFun p := ⟨(p.1.1, -(2 / 3 : ℝ) - p.1.2), p.2.1, by linarith [p.2.2.2.1], by linarith [p.2.2.1],
    by rcases p.2.2.2.2 with h1 | h2 | h3
       · exact Or.inl h1
       · exact Or.inr (Or.inr (by linarith))
       · exact Or.inr (Or.inl (by linarith))⟩
  invFun p := ⟨(p.1.1, -(2 / 3 : ℝ) - p.1.2), p.2.1, by linarith [p.2.2.2.1], by linarith [p.2.2.1],
    by rcases p.2.2.2.2 with h1 | h2 | h3
       · exact Or.inl h1
       · exact Or.inr (Or.inr (by linarith))
       · exact Or.inr (Or.inl (by linarith))⟩
  left_inv p := Subtype.ext (Prod.ext rfl (by ring))
  right_inv p := Subtype.ext (Prod.ext rfl (by ring))
  continuous_toFun := continuous_induced_rng.mpr
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_const.sub (continuous_snd.comp continuous_subtype_val)))
  continuous_invFun := continuous_induced_rng.mpr
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_const.sub (continuous_snd.comp continuous_subtype_val)))

/-- Affine homeomorphism `S2Att3 ≃ₜ S2Belt` via `(x, z) ↦ (x, 2 * z - 5 / 3)`. -/
def s2Att3HomeoS2Belt : S2Att3 ≃ₜ S2Belt where
  toFun p := ⟨(p.1.1, 2 * p.1.2 - 5 / 3), p.2.1, by linarith [p.2.2.1], by linarith [p.2.2.2.1],
    by rcases p.2.2.2.2 with h1 | h2 | h3
       · exact Or.inl h1
       · exact Or.inr (Or.inl (by linarith))
       · exact Or.inr (Or.inr (by linarith))⟩
  invFun p := ⟨(p.1.1, (p.1.2 + 5 / 3) / 2), p.2.1, by linarith [p.2.2.1], by linarith [p.2.2.2.1],
    by rcases p.2.2.2.2 with h1 | h2 | h3
       · exact Or.inl h1
       · exact Or.inr (Or.inl (by linarith))
       · exact Or.inr (Or.inr (by linarith))⟩
  left_inv p := Subtype.ext (Prod.ext rfl (by ring))
  right_inv p := Subtype.ext (Prod.ext rfl (by ring))
  continuous_toFun := continuous_induced_rng.mpr
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_const.mul (continuous_snd.comp continuous_subtype_val)).sub continuous_const))
  continuous_invFun := continuous_induced_rng.mpr
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (((continuous_snd.comp continuous_subtype_val).add continuous_const).div_const 2))

/-- **4D Tube Openness (`isOpen_tube_S2Belt_4d`)**:
For ANY continuous injective tube `β : S2Belt × Cube2R2 → M` into a 4-manifold `M` and ANY
`0 < r ≤ 2`, the open normal tube `β '' (univ × {supNorm u < r})` is OPEN in `M` by 4D Invariance
of Domain (ZERO smoothness required!). -/
lemma isOpen_tube_S2Belt_4d
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc4 M]
    (β : S2Belt × Cube2R2 → M) (hβ_cont : Continuous β) (hβ_inj : Function.Injective β)
    {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) :
    IsOpen (β '' (Set.univ ×ˢ {u : Cube2R2 | supNorm u.1 < r})) := by
  let scale : ℝ := 2 / r
  have hsc : 0 < scale := div_pos (by norm_num) hr0
  let Box := {p : Euc 2 × Euc 2 | supNorm p.1 ≤ r ∧ supNorm p.2 ≤ r}
  have hmk : ∀ (f : S2Belt → S2Belt), Continuous f → Function.Injective f →
      IsOpen (β '' ((f '' (psiS2 '' {y : Cube2R2 | supNorm y.1 < 2})) ×ˢ
        {u : Cube2R2 | supNorm u.1 < r})) := by
    intro f hf_cont hf_inj
    let φ : Box → M := fun p =>
      β (f (psiS2 ⟨scale • p.1.1, by
          change supNorm (scale • p.1.1) ≤ 2
          rw [supNorm_smul, abs_of_pos hsc]
          calc scale * supNorm p.1.1 ≤ scale * r := mul_le_mul_of_nonneg_left p.2.1 hsc.le
            _ = 2 := by dsimp only [scale]; field_simp [hr0.ne']⟩),
        ⟨p.1.2, p.2.2.trans hr2⟩)
    have hφ_cont : Continuous φ := by
      refine hβ_cont.comp ((hf_cont.comp (continuous_psiS2.comp ?_)).prodMk ?_)
      · exact ((continuous_fst.comp continuous_subtype_val).const_smul scale).subtype_mk _
      · exact (continuous_snd.comp continuous_subtype_val).subtype_mk _
    have hφ_inj : Function.Injective φ := fun p₁ p₂ hEq => by
      have h1 := hβ_inj hEq
      have hp1 := injective_psiS2 (hf_inj (congrArg Prod.fst h1))
      have h2 := congrArg Subtype.val hp1
      dsimp only at h2
      have hx : p₁.1.1 = p₂.1.1 := by
        have hm := congrArg (fun v : Euc 2 => (1 / scale) • v) h2
        rw [smul_smul, smul_smul, one_div_mul_cancel hsc.ne', one_smul, one_smul] at hm
        exact hm
      have hy : p₁.1.2 = p₂.1.2 := congrArg Subtype.val (congrArg Prod.snd h1)
      exact Subtype.ext (Prod.ext hx hy)
    have hopen := isOpen_image_openBox_4d φ hφ_cont hφ_inj
    have hEq : φ '' {p : Box | supNorm p.1.1 < r ∧ supNorm p.1.2 < r} =
        β '' ((f '' (psiS2 '' {y : Cube2R2 | supNorm y.1 < 2})) ×ˢ
          {u : Cube2R2 | supNorm u.1 < r}) := by
      ext m; constructor
      · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
        refine ⟨(f (psiS2 ⟨scale • p.1.1, by
            change supNorm (scale • p.1.1) ≤ 2
            rw [supNorm_smul, abs_of_pos hsc]
            calc scale * supNorm p.1.1 ≤ scale * r := mul_le_mul_of_nonneg_left p.2.1 hsc.le
              _ = 2 := by dsimp only [scale]; field_simp [hr0.ne']⟩),
          ⟨p.1.2, p.2.2.trans hr2⟩),
          ⟨⟨_, ⟨⟨scale • p.1.1, _⟩, ?_, rfl⟩, rfl⟩, hp2⟩, rfl⟩
        change supNorm (scale • p.1.1) < 2
        rw [supNorm_smul, abs_of_pos hsc]
        calc scale * supNorm p.1.1 < scale * r := mul_lt_mul_of_pos_left hp1 hsc
          _ = 2 := by dsimp only [scale]; field_simp [hr0.ne']
      · rintro ⟨⟨_, u⟩, ⟨⟨_, ⟨y, hy2, rfl⟩, rfl⟩, hu⟩, rfl⟩
        have hy_sc : supNorm ((1 / scale) • y.1) < r := by
          rw [supNorm_smul, abs_of_pos (one_div_pos.mpr hsc)]
          calc (1 / scale) * supNorm y.1 < (1 / scale) * 2 := mul_lt_mul_of_pos_left hy2 (one_div_pos.mpr hsc)
            _ = r := by dsimp only [scale]; field_simp [hr0.ne']
        refine ⟨⟨((1 / scale) • y.1, u.1), hy_sc.le, hu.le⟩, ⟨hy_sc, hu⟩, ?_⟩
        dsimp only [φ]
        congr 1; apply Prod.ext
        · exact congrArg (fun a => f (psiS2 a)) (Subtype.ext (by
            change scale • ((1 / scale) • y.1) = y.1
            rw [smul_smul, mul_one_div_cancel hsc.ne', one_smul]))
        · rfl
    rw [← hEq]; exact hopen
  have h1 := hmk id continuous_id Function.injective_id
  have h2 := hmk s2BeltFlip s2BeltFlip.continuous s2BeltFlip.injective
  have hcov : β '' (Set.univ ×ˢ {u : Cube2R2 | supNorm u.1 < r}) =
      (β '' ((id '' (psiS2 '' {y : Cube2R2 | supNorm y.1 < 2})) ×ˢ {u : Cube2R2 | supNorm u.1 < r})) ∪
      (β '' ((s2BeltFlip '' (psiS2 '' {y : Cube2R2 | supNorm y.1 < 2})) ×ˢ {u : Cube2R2 | supNorm u.1 < r})) := by
    ext m; constructor
    · rintro ⟨⟨s, u⟩, ⟨_, hu⟩, rfl⟩
      by_cases hs : -1 < s.1.2
      · left
        have hmem : s.1 ∈ psiS2Fun '' {y : Euc 2 | supNorm y < 2} := by
          rw [psiS2Fun_image_open_eq]; exact ⟨s.2, hs⟩
        rcases hmem with ⟨y, hy2, hyEq⟩
        have hy2' : supNorm y < 2 := hy2
        exact ⟨⟨s, u⟩, ⟨⟨s, ⟨⟨y, hy2'.le⟩, hy2', Subtype.ext hyEq⟩, rfl⟩, hu⟩, rfl⟩
      · right
        have hs_lt : s.1.2 < 1 / 3 := by linarith [not_lt.mp hs]
        have hf_gt : -1 < (s2BeltFlip s).1.2 := by change -1 < -(2 / 3 : ℝ) - s.1.2; linarith
        have hmem : (s2BeltFlip s).1 ∈ psiS2Fun '' {y : Euc 2 | supNorm y < 2} := by
          rw [psiS2Fun_image_open_eq]; exact ⟨(s2BeltFlip s).2, hf_gt⟩
        rcases hmem with ⟨y, hy2, hyEq⟩
        have hy2' : supNorm y < 2 := hy2
        refine ⟨⟨s, u⟩, ⟨⟨s2BeltFlip s, ⟨⟨y, hy2'.le⟩, hy2', Subtype.ext hyEq⟩, ?_⟩, hu⟩, rfl⟩
        exact s2BeltFlip.left_inv s
    · rintro (⟨⟨s, u⟩, ⟨_, hu⟩, rfl⟩ | ⟨⟨s, u⟩, ⟨_, hu⟩, rfl⟩) <;> exact ⟨⟨s, u⟩, ⟨trivial, hu⟩, rfl⟩
  rw [hcov]; exact h1.union h2

lemma isOpen_tube_S2Att3_4d
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc4 M]
    (β : S2Att3 × Cube2R2 → M) (hβ_cont : Continuous β) (hβ_inj : Function.Injective β)
    {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) :
    IsOpen (β '' (Set.univ ×ˢ {u : Cube2R2 | supNorm u.1 < r})) := by
  let β' : S2Belt × Cube2R2 → M := fun p => β (s2Att3HomeoS2Belt.symm p.1, p.2)
  have hopen := isOpen_tube_S2Belt_4d β'
    (hβ_cont.comp ((s2Att3HomeoS2Belt.symm.continuous.comp continuous_fst).prodMk continuous_snd))
    (fun p₁ p₂ h => by
      have h' := hβ_inj h
      exact Prod.ext (s2Att3HomeoS2Belt.symm.injective (congrArg (fun x : S2Att3 × Cube2R2 => x.1) h'))
        (congrArg (fun x : S2Att3 × Cube2R2 => x.2) h'))
    hr0 hr2
  have hEq : β' '' (Set.univ ×ˢ {u : Cube2R2 | supNorm u.1 < r}) =
      β '' (Set.univ ×ˢ {u : Cube2R2 | supNorm u.1 < r}) := by
    ext m; constructor
    · rintro ⟨⟨s, u⟩, ⟨_, hu⟩, rfl⟩; exact ⟨⟨s2Att3HomeoS2Belt.symm s, u⟩, ⟨trivial, hu⟩, rfl⟩
    · rintro ⟨⟨s, u⟩, ⟨_, hu⟩, rfl⟩
      exact ⟨⟨s2Att3HomeoS2Belt s, u⟩, ⟨trivial, hu⟩, by dsimp only [β']; rw [s2Att3HomeoS2Belt.symm_apply_apply]⟩
  rwa [← hEq]

/-- Outer collar subset of `OuterB4Att`: `{q : OuterB4Att | 1/2 ≤ supNorm4 (gOuterAttHomeo q).1}`. -/
abbrev OuterB4Collar : Set OuterB4Att :=
  {q : OuterB4Att | 1 / 2 ≤ supNorm4 (gOuterAttHomeo q).1}

lemma isClosed_OuterB4Collar : IsClosed OuterB4Collar :=
  isClosed_le continuous_const (continuous_supNorm4.comp (continuous_subtype_val.comp gOuterAttHomeo.continuous))

lemma mem_OuterB4Collar_iff (q : OuterB4Att) :
    q ∈ OuterB4Collar ↔ q.1 ∉ B4Att ∨ q.1 ∈ B4Top := by
  constructor
  · intro hge
    by_contra h
    push Not at h
    have hlt := (gOuterAttHomeo_lt_half_iff q).mpr h
    linarith [show (1 / 2 : ℝ) ≤ supNorm4 (gOuterAttHomeo q).1 from hge]
  · intro h
    by_contra hlt
    have h' := (gOuterAttHomeo_lt_half_iff q).mp (lt_of_not_ge hlt)
    rcases h with h1 | h2
    · exact h1 h'.1
    · exact h'.2 h2

/-- Closed-form homeomorphism `outerCollarToEquator : OuterB4Collar ≃ₜ B4Equator × Icc 0 (1/2)`
satisfying `outerCollarToEquator q = (q, 0)` identically on `B4Equator = B4Att ∩ B4Top`! -/
def outerCollarToEquator : OuterB4Collar ≃ₜ B4Equator × Icc (0 : ℝ) (1 / 2) := by
  have hsn_gAtt_one : ∀ q : B4Equator, supNorm4 (gAttHomeo ⟨q.1, q.2.1⟩).1 = 1 := fun q => by
    have h1 := (gOuterAttHomeo_eq_half_iff ⟨q.1, B4Att_subset_OuterB4Att q.2.1⟩).mpr q.2
    rw [gOuterAttHomeo_on_B4Att q.2.1] at h1
    change supNorm4 ((1 / 2 : ℝ) • (gAttHomeo ⟨q.1, q.2.1⟩).1) = 1 / 2 at h1
    rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
    linarith
  have hfwd_mem : ∀ q : OuterB4Collar,
      let w := (gOuterAttHomeo q.1).1
      let r := supNorm4 w
      (1 / r) • w ∈ Q4 ∧ (gAttHomeo.symm ⟨(1 / r) • w, by
        change supNorm4 ((1 / r) • w) ≤ 1
        rw [show supNorm4 ((1 / r) • w) = 1 from by
          have hr : 0 < r := by linarith [show (1 / 2 : ℝ) ≤ r from q.2]
          rw [supNorm4_smul (one_div_pos.mpr hr).le, one_div_mul_cancel hr.ne']]⟩).1 ∈ B4Equator := by
    intro q
    set w := (gOuterAttHomeo q.1).1
    set r := supNorm4 w
    have hr : 0 < r := by linarith [show (1 / 2 : ℝ) ≤ r from q.2]
    have hsn1 : supNorm4 ((1 / r) • w) = 1 := by
      rw [supNorm4_smul (one_div_pos.mpr hr).le, one_div_mul_cancel hr.ne']
    have hQ4 : (1 / r) • w ∈ Q4 := by change supNorm4 _ ≤ 1; linarith
    set q₀ := gAttHomeo.symm ⟨(1 / r) • w, hQ4⟩
    have hAtt : q₀.1 ∈ B4Att := q₀.2
    have hEqHalf : supNorm4 (gOuterAttHomeo ⟨q₀.1, B4Att_subset_OuterB4Att hAtt⟩).1 = 1 / 2 := by
      rw [gOuterAttHomeo_on_B4Att hAtt]
      change supNorm4 ((1 / 2 : ℝ) • (gAttHomeo q₀).1) = 1 / 2
      rw [gAttHomeo.apply_symm_apply, supNorm4_smul (by norm_num : (0 : ℝ) ≤ 1 / 2), hsn1]; norm_num
    exact ⟨hQ4, (gOuterAttHomeo_eq_half_iff ⟨q₀.1, B4Att_subset_OuterB4Att hAtt⟩).mp hEqHalf⟩
  exact
    { toFun := fun q =>
        let w := (gOuterAttHomeo q.1).1
        let r := supNorm4 w
        (⟨(gAttHomeo.symm ⟨(1 / r) • w, (hfwd_mem q).1⟩).1, (hfwd_mem q).2⟩,
         ⟨r - 1 / 2, by linarith [show (1 / 2 : ℝ) ≤ r from q.2],
          by linarith [show r ≤ 1 from (gOuterAttHomeo q.1).2]⟩)
      invFun := fun p =>
        let w : Q4 := ⟨(1 / 2 + p.2.1) • (gAttHomeo ⟨p.1.1, p.1.2.1⟩).1, by
          change supNorm4 _ ≤ 1
          rw [supNorm4_smul (by linarith [p.2.2.1]), hsn_gAtt_one p.1, mul_one]
          linarith [p.2.2.2]⟩
        ⟨gOuterAttHomeo.symm w, by
          change 1 / 2 ≤ supNorm4 (gOuterAttHomeo (gOuterAttHomeo.symm w)).1
          rw [gOuterAttHomeo.apply_symm_apply]
          change 1 / 2 ≤ supNorm4 ((1 / 2 + p.2.1) • (gAttHomeo ⟨p.1.1, p.1.2.1⟩).1)
          rw [supNorm4_smul (by linarith [p.2.2.1]), hsn_gAtt_one p.1, mul_one]
          linarith [p.2.2.1]⟩
      left_inv := fun q => by
        apply Subtype.ext
        set w := (gOuterAttHomeo q.1).1
        set r := supNorm4 w
        have hr : 0 < r := by linarith [show (1 / 2 : ℝ) ≤ r from q.2]
        change gOuterAttHomeo.symm _ = q.1
        apply gOuterAttHomeo.injective
        rw [gOuterAttHomeo.apply_symm_apply]
        apply Subtype.ext
        change (1 / 2 + (r - 1 / 2)) • (gAttHomeo (gAttHomeo.symm ⟨(1 / r) • w, _⟩)).1 = w
        rw [gAttHomeo.apply_symm_apply]
        dsimp only
        rw [smul_smul]
        have hm : (1 / 2 + (r - 1 / 2)) * (1 / r) = 1 := by field_simp [hr.ne']; ring
        rw [hm, one_smul]
      right_inv := fun p => by
        have hsn_w : supNorm4 ((1 / 2 + p.2.1) • (gAttHomeo ⟨p.1.1, p.1.2.1⟩).1) = 1 / 2 + p.2.1 := by
          rw [supNorm4_smul (by linarith [p.2.2.1]), hsn_gAtt_one p.1, mul_one]
        have hrpos : 0 < 1 / 2 + p.2.1 := by linarith [p.2.2.1]
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · dsimp only
          have hw_eq : (gOuterAttHomeo (gOuterAttHomeo.symm
              ⟨(1 / 2 + p.2.1) • (gAttHomeo ⟨p.1.1, p.1.2.1⟩).1, by
                change supNorm4 _ ≤ 1; rw [hsn_w]; linarith [p.2.2.2]⟩)).1 =
              (1 / 2 + p.2.1) • (gAttHomeo ⟨p.1.1, p.1.2.1⟩).1 :=
            congrArg (fun v : Q4 => v.1) (gOuterAttHomeo.apply_symm_apply _)
          have harg : ∀ hmem, (⟨(1 / supNorm4 (gOuterAttHomeo (gOuterAttHomeo.symm _)).1) •
              (gOuterAttHomeo (gOuterAttHomeo.symm _)).1, hmem⟩ : Q4) =
              gAttHomeo ⟨p.1.1, p.1.2.1⟩ := fun _ => by
            apply Subtype.ext; dsimp only
            rw [hw_eq, hsn_w, smul_smul, one_div_mul_cancel hrpos.ne', one_smul]
          change (gAttHomeo.symm _).1 = p.1.1
          rw [harg, gAttHomeo.symm_apply_apply]
        · dsimp only
          have hw_eq : (gOuterAttHomeo (gOuterAttHomeo.symm
              ⟨(1 / 2 + p.2.1) • (gAttHomeo ⟨p.1.1, p.1.2.1⟩).1, by
                change supNorm4 _ ≤ 1; rw [hsn_w]; linarith [p.2.2.2]⟩)).1 =
              (1 / 2 + p.2.1) • (gAttHomeo ⟨p.1.1, p.1.2.1⟩).1 :=
            congrArg (fun v : Q4 => v.1) (gOuterAttHomeo.apply_symm_apply _)
          change supNorm4 _ - 1 / 2 = p.2.1
          rw [hw_eq, hsn_w]; ring
      continuous_toFun := by
        have hw : Continuous (fun q : OuterB4Collar => (gOuterAttHomeo q.1).1) :=
          continuous_subtype_val.comp (gOuterAttHomeo.continuous.comp continuous_subtype_val)
        have hr : Continuous (fun q : OuterB4Collar => supNorm4 (gOuterAttHomeo q.1).1) :=
          continuous_supNorm4.comp hw
        have hsc : Continuous (fun q : OuterB4Collar =>
            (⟨(1 / supNorm4 (gOuterAttHomeo q.1).1) • (gOuterAttHomeo q.1).1, (hfwd_mem q).1⟩ : Q4)) :=
          ((continuous_const.div hr fun q => by linarith [show (1 / 2 : ℝ) ≤ supNorm4 (gOuterAttHomeo q.1).1 from q.2]).smul hw).subtype_mk _
        exact ((continuous_subtype_val.comp (gAttHomeo.symm.continuous.comp hsc)).subtype_mk _).prodMk
          ((hr.sub continuous_const).subtype_mk _)
      continuous_invFun := by
        have hg : Continuous (fun p : B4Equator × Icc (0 : ℝ) (1 / 2) =>
            (gAttHomeo ⟨p.1.1, p.1.2.1⟩).1) :=
          continuous_subtype_val.comp (gAttHomeo.continuous.comp
            ((continuous_subtype_val.comp continuous_fst).subtype_mk _))
        have hw : Continuous (fun p : B4Equator × Icc (0 : ℝ) (1 / 2) =>
            (⟨(1 / 2 + p.2.1) • (gAttHomeo ⟨p.1.1, p.1.2.1⟩).1, by
              change supNorm4 _ ≤ 1
              rw [supNorm4_smul (by linarith [p.2.2.1]), hsn_gAtt_one p.1, mul_one]
              linarith [p.2.2.2]⟩ : Q4)) :=
          ((continuous_const.add (continuous_subtype_val.comp continuous_snd)).smul hg).subtype_mk _
        exact (gOuterAttHomeo.symm.continuous.comp hw).subtype_mk _ }

lemma outerCollarToEquator_on_equator (q : P5) (hAtt : q ∈ B4Att) (hTop : q ∈ B4Top)
    (hCol : (⟨q, B4Att_subset_OuterB4Att hAtt⟩ : OuterB4Att) ∈ OuterB4Collar) :
    outerCollarToEquator ⟨⟨q, B4Att_subset_OuterB4Att hAtt⟩, hCol⟩ = (⟨q, ⟨hAtt, hTop⟩⟩, ⟨0, le_rfl, by norm_num⟩) := by
  apply outerCollarToEquator.symm.injective
  rw [outerCollarToEquator.symm_apply_apply]
  apply Subtype.ext
  apply gOuterAttHomeo.injective
  rw [gOuterAttHomeo_on_B4Att hAtt]
  symm
  change gOuterAttHomeo (gOuterAttHomeo.symm _) = _
  rw [gOuterAttHomeo.apply_symm_apply]
  apply Subtype.ext
  change ((1 / 2 : ℝ) + 0) • (gAttHomeo ⟨q, hAtt⟩).1 = (1 / 2 : ℝ) • (gAttHomeo ⟨q, hAtt⟩).1
  rw [add_zero]

lemma outerCollarToEquator_snd_eq_zero_iff (q : OuterB4Collar) :
    (outerCollarToEquator q).2.1 = 0 ↔ q.1.1 ∈ B4Att := by
  change supNorm4 (gOuterAttHomeo q.1).1 - 1 / 2 = 0 ↔ q.1.1 ∈ B4Att
  have hge : 1 / 2 ≤ supNorm4 (gOuterAttHomeo q.1).1 := q.2
  rw [← gOuterAttHomeo_mem_half_iff q.1]
  constructor <;> intro h <;> linarith

/-- Exterior base domain of `Lo` (complement of the open attaching tubes `int(Lo.A i)`). -/
abbrev ExtLoM0 {W_lo M₀ M_mid ι : Type*}
    [TopologicalSpace W_lo] [TopologicalSpace M₀] [TopologicalSpace M_mid]
    (Lo : Lower2HandleCobordism5D W_lo M₀ M_mid ι) : Set M₀ :=
  (⋃ i, (Subtype.val ∘ Lo.attach2 i) '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ

/-- Exterior middle-level codomain of `Lo` (complement of the open belt tubes `int(Lo.belt2 i)`). -/
abbrev ExtLoMid {W_lo M₀ M_mid ι : Type*}
    [TopologicalSpace W_lo] [TopologicalSpace M₀] [TopologicalSpace M_mid]
    (Lo : Lower2HandleCobordism5D W_lo M₀ M_mid ι) : Set M_mid :=
  (⋃ i, Lo.belt2 i '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ

/-- Exterior middle-level domain of `Hi` (complement of the open attaching tubes `int(Hi.C j)`). -/
abbrev ExtHiMid {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [TopologicalSpace M_mid] [TopologicalSpace M₁]
    (Hi : Upper3HandleCobordism5D W_hi M_mid M₁ κ) : Set M_mid :=
  (⋃ j, (Subtype.val ∘ Hi.attach3 j) '' {q : ModelAttach3 | supNorm q.1.2.1 < 1})ᶜ

/-- Exterior top codomain of `Hi` (complement of the open top belt tubes `int(hiBelt3 j)`). -/
abbrev ExtHiM1 {M₁ κ : Type*} (hiBelt3 : κ → ModelBelt3 → M₁) : Set M₁ :=
  (⋃ j, hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ

/-- **Post-Isotopy Aligned 5D 2/3-Handle Data (`Aligned23HandleData`)**:
Captures the exact aligned configuration on `W = W_lo ∪ W_hi` after the 5-step middle-level
isotopy `H_tot` has been absorbed into `W_hi` via `Upper3HandleCobordism5D.absorbTwistedCollar`
(ZERO smooth structure on `W`!). Automatically builds `GeometricCancelling23PairData` using
`cornerCollarHomeo`, `outerCollarToEquator`, and `InvarianceOfDomain4D`! -/
structure Aligned23HandleData
    (W M₀ M_mid M₁ ι κ : Type*)
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁] where
  W_lo : Set W
  W_hi : Set W
  isClosed_W_lo : IsClosed W_lo
  isClosed_W_hi : IsClosed W_hi
  cover_W : W_lo ∪ W_hi = Set.univ
  lo : Lower2HandleCobordism5D W_lo M₀ M_mid ι
  hi : Upper3HandleCobordism5D W_hi M_mid M₁ κ
  mid_agree : ∀ m : M_mid, (lo.topEmb m).1 = (hi.botEmb m).1
  topEmb_inj : Function.Injective lo.topEmb
  inter_W_lo_W_hi : ∀ w : W, w ∈ W_lo → w ∈ W_hi → ∃ m : M_mid, (lo.topEmb m).1 = w
  perm : ι ≃ κ
  /-- Lower collar exterior flow `M₀ \ ⋃ int(A_i) ≃ₜ M_mid \ ⋃ int(belt2_i)`. -/
  flowLo : (ExtLoM0 lo : Set M₀) ≃ₜ (ExtLoMid lo : Set M_mid)
  flowLo_collar : ∀ m : (ExtLoM0 lo : Set M₀),
    (lo.collarLoHomeo.symm (m.1, ⟨1 / 3, by norm_num, le_rfl⟩)).1.1 = (lo.topEmb (flowLo m).1).1
  flowLo_attach2 : ∀ (i : ι) (q : ModelA2) (hB2 : q.1 ∈ ModelBelt2)
      (hm : (lo.attach2 i q).1 ∈ ExtLoM0 lo),
    (flowLo ⟨(lo.attach2 i q).1, hm⟩).1 = lo.belt2 i ⟨q.1, hB2⟩
  /-- Top 3-handle belt embeddings `hiBelt3 j : ModelBelt3 → M₁`. -/
  hiBelt3 : κ → ModelBelt3 → M₁
  continuous_hiBelt3 : ∀ j, Continuous (hiBelt3 j)
  injective_hiBelt3 : ∀ j, Function.Injective (hiBelt3 j)
  disjoint_hiBelt3 : Pairwise (Disjoint on fun j => Set.range (hiBelt3 j))
  locallyFinite_hiBelt3 : LocallyFinite (fun j => Set.range (hiBelt3 j))
  hiBelt3_collar : ∀ (j : κ) (q : ModelBelt3),
    (hi.collarHiHomeo.symm (hiBelt3 j q, 0)).1.1 = ((hi.h3Chart j).symm ⟨q.1, q.2.1⟩).1.1
  /-- Upper collar exterior flow `M_mid \ ⋃ int(C_j) ≃ₜ M₁ \ ⋃ int(hiBelt3_j)`. -/
  flowHi : (ExtHiMid hi : Set M_mid) ≃ₜ (ExtHiM1 hiBelt3 : Set M₁)
  flowHi_collar : ∀ m : (ExtHiMid hi : Set M_mid),
    (hi.collarHiHomeo.symm ((flowHi m).1, 0)).1.1 = (hi.botEmb m.1).1
  flowHi_attach3 : ∀ (j : κ) (q : ModelAttach3) (hB3 : q.1 ∈ ModelBelt3)
      (hm : (hi.attach3 j q).1 ∈ ExtHiMid hi),
    (flowHi ⟨(hi.attach3 j q).1, hm⟩).1 = hiBelt3 j ⟨q.1, hB3⟩
  /-- Extended 2-handle belt tubes `extBelt2 i : Cube2R2 × S2Belt → M_mid` (radius `2`). -/
  extBelt2 : ι → Cube2R2 × S2Belt → M_mid
  continuous_extBelt2 : ∀ i, Continuous (extBelt2 i)
  injective_extBelt2 : ∀ i, Function.Injective (extBelt2 i)
  disjoint_extBelt2 : Pairwise (Disjoint on fun i => Set.range (extBelt2 i))
  locallyFinite_extBelt2 : LocallyFinite (fun i => Set.range (extBelt2 i))
  extBelt2_eq_belt2 : ∀ (i : ι) (q : ModelBelt2),
    extBelt2 i (⟨q.1.1, q.2.1.1.trans (by norm_num)⟩,
      ⟨(q.1.2.1, q.1.2.2), q.2.1.2.1, q.2.1.2.2.1, q.2.1.2.2.2, q.2.2⟩) = lo.belt2 i q
  /-- Extended 3-handle attaching tubes `extAttach3 j : S2Att3 × Cube2R2 → M_mid` (radius `2`). -/
  extAttach3 : κ → S2Att3 × Cube2R2 → M_mid
  continuous_extAttach3 : ∀ j, Continuous (extAttach3 j)
  injective_extAttach3 : ∀ j, Function.Injective (extAttach3 j)
  disjoint_extAttach3 : Pairwise (Disjoint on fun j => Set.range (extAttach3 j))
  locallyFinite_extAttach3 : LocallyFinite (fun j => Set.range (extAttach3 j))
  extAttach3_eq_attach3 : ∀ (j : κ) (q : ModelAttach3),
    extAttach3 j (⟨(q.1.1, q.1.2.2), q.2.1.1, q.2.1.2.2.1, q.2.1.2.2.2, q.2.2⟩,
      ⟨q.1.2.1, q.2.1.2.1.trans (by norm_num)⟩) = (hi.attach3 j q).1
  /-- Collar cutoff latitude `z_c i ∈ (1/3, 2/3)`. -/
  z_c : ι → ℝ
  hz_c_gt : ∀ i, 1 / 3 < z_c i
  hz_c_lt : ∀ i, z_c i < 2 / 3
  /-- Exact southern-cap alignment on `z = 1/3`, `supNorm y ≤ 5/4`:
  `extAttach3 (perm i) ((x, 1/3), y) = extBelt2 i (x, psiS2 y)`. -/
  aligned_southCap : ∀ (i : ι) (x : Euc 2) (hx : supNorm x ≤ 1) (y : Cube2R2) (_hy : supNorm y.1 ≤ 5 / 4),
    extAttach3 (perm i) (⟨(x, 1 / 3), hx, le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩, y) =
      extBelt2 i (⟨x, hx.trans (by norm_num)⟩, psiS2 y)
  /-- Exact lower-collar alignment on `supNorm x = 1`, `1/3 ≤ z ≤ z_c i`, `supNorm y ≤ 5/4`:
  `extAttach3 (perm i) ((x, z), y) = extBelt2 i ((1 + (1/4) * (z - 1/3)/(z_c i - 1/3)) • x, psiS2 y)`. -/
  aligned_lowerCollar : ∀ (i : ι) (x : Euc 2) (hx : supNorm x = 1) (z : ℝ)
      (hz1 : 1 / 3 ≤ z) (hz2 : z ≤ z_c i) (y : Cube2R2) (_hy : supNorm y.1 ≤ 5 / 4),
    extAttach3 (perm i) (⟨(x, z), hx.le, hz1, hz2.trans (by linarith [hz_c_lt i]), Or.inl hx⟩, y) =
      extBelt2 i (⟨(1 + (1 / 4) * ((z - 1 / 3) / (z_c i - 1 / 3))) • x, by
        change supNorm _ ≤ 2
        have hu0 : 0 ≤ (z - 1 / 3) / (z_c i - 1 / 3) := div_nonneg (by linarith) (by linarith [hz_c_gt i])
        have hu1 : (z - 1 / 3) / (z_c i - 1 / 3) ≤ 1 := (div_le_one (by linarith [hz_c_gt i])).mpr (by linarith)
        rw [supNorm_smul, abs_of_pos (by linarith), hx, mul_one]; linarith⟩, psiS2 y)
  /-- **Master Disjointness**: for `supNorm y ≤ 5/4`, `extAttach3 (perm k) (p, y)` meets
  `extBelt2 i ({supNorm x ≤ 5/4} × S2Belt)` ONLY when `k = i` and `p.1.2 ≤ z_c i`! -/
  aligned_master_disj : ∀ (i k : ι) (p : S2Att3) (y : Cube2R2), supNorm y.1 ≤ 5 / 4 →
    ∀ (x : Cube2R2) (s : S2Belt), supNorm x.1 ≤ 5 / 4 →
      extAttach3 (perm k) (p, y) = extBelt2 i (x, s) → k = i ∧ p.1.2 ≤ z_c i
  /-- Natural 3 lower seam-exclusivity properties on `W_lo`: -/
  lo_collar_inter_H2 : ∀ (i : ι) (m : M₀) (t : Icc (0 : ℝ) (1 / 3)) (q : ModelH2),
    (lo.collarLoHomeo.symm (m, t)).1.1 = ((lo.h2Chart i).symm q).1.1 →
      ∃ hA2 : q.1 ∈ ModelA2, t.1 = 1 / 3 ∧ m = (lo.attach2 i ⟨q.1, hA2⟩).1
  lo_collar_inter_topEmb : ∀ (m : M₀) (t : Icc (0 : ℝ) (1 / 3)) (m_mid : M_mid),
    (lo.collarLoHomeo.symm (m, t)).1.1 = (lo.topEmb m_mid).1 →
      t.1 = 1 / 3 ∧ ∃ hm : m ∈ ExtLoM0 lo, (flowLo ⟨m, hm⟩).1 = m_mid
  lo_H2_inter_topEmb : ∀ (i : ι) (q : ModelH2) (m_mid : M_mid),
    ((lo.h2Chart i).symm q).1.1 = (lo.topEmb m_mid).1 →
      ∃ hB2 : q.1 ∈ ModelBelt2, lo.belt2 i ⟨q.1, hB2⟩ = m_mid
  /-- Natural 3 upper seam-exclusivity properties on `W_hi`: -/
  hi_collar_inter_H3 : ∀ (j : κ) (m₁ : M₁) (s : unitInterval) (q : ModelH3),
    (hi.collarHiHomeo.symm (m₁, s)).1.1 = ((hi.h3Chart j).symm q).1.1 →
      ∃ hB3 : q.1 ∈ ModelBelt3, s = 0 ∧ m₁ = hiBelt3 j ⟨q.1, hB3⟩
  hi_collar_inter_botEmb : ∀ (m₁ : M₁) (s : unitInterval) (m_mid : M_mid),
    (hi.collarHiHomeo.symm (m₁, s)).1.1 = (hi.botEmb m_mid).1 →
      s = 0 ∧ ∃ hm : m_mid ∈ ExtHiMid hi, (flowHi ⟨m_mid, hm⟩).1 = m₁
  hi_H3_inter_botEmb : ∀ (j : κ) (q : ModelH3) (m_mid : M_mid),
    ((hi.h3Chart j).symm q).1.1 = (hi.botEmb m_mid).1 →
      ∃ hA3 : q.1 ∈ ModelAttach3, (hi.attach3 j ⟨q.1, hA3⟩).1 = m_mid

namespace Aligned23HandleData

variable {W M₀ M_mid M₁ ι κ : Type*}
variable [TopologicalSpace W] [T2Space W]
variable [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
variable [TopologicalSpace M_mid] [T2Space M_mid]
variable [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

/-- Exact characterization: for `supNorm y ≤ 5/4`, `extAttach3 (perm i) (p, y)` on `p.1.2 ≤ z_c i`
equals `extBelt2 i (x', psiS2 y)` with `supNorm x' ≤ 5/4` and `supNorm x' ≤ 1 ↔ p.1.2 = 1/3`. -/
lemma aligned_le_zc_formula (D : Aligned23HandleData W M₀ M_mid M₁ ι κ)
    (i : ι) (p : S2Att3) (hp : p.1.2 ≤ D.z_c i) (y : Cube2R2) (hy : supNorm y.1 ≤ 5 / 4) :
    ∃ x' : Cube2R2, supNorm x'.1 ≤ 5 / 4 ∧
      D.extAttach3 (D.perm i) (p, y) = D.extBelt2 i (x', psiS2 y) ∧
      (p.1.2 = 1 / 3 → x'.1 = p.1.1) ∧
      (1 / 3 < p.1.2 → 1 < supNorm x'.1 ∧ x'.1 = (1 + (1 / 4) * ((p.1.2 - 1 / 3) / (D.z_c i - 1 / 3))) • p.1.1) := by
  by_cases hz : p.1.2 = 1 / 3
  · refine ⟨⟨p.1.1, p.2.1.trans (by norm_num)⟩, p.2.1.trans (by norm_num), ?_, fun _ => rfl, fun h => by linarith⟩
    have hpEq : p = ⟨(p.1.1, 1 / 3), p.2.1, le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩ :=
      Subtype.ext (Prod.ext rfl hz)
    rw [hpEq]; exact D.aligned_southCap i p.1.1 p.2.1 y hy
  · have hgt : 1 / 3 < p.1.2 := lt_of_le_of_ne p.2.2.1 (Ne.symm hz)
    have hlt1 : p.1.2 < 1 := lt_of_le_of_lt hp (by linarith [D.hz_c_lt i])
    have hx1 : supNorm p.1.1 = 1 := by
      rcases p.2.2.2.2 with h1 | h2 | h3
      · exact h1
      · exact False.elim (hz h2)
      · linarith
    have hu_pos : 0 < (p.1.2 - 1 / 3) / (D.z_c i - 1 / 3) :=
      div_pos (by linarith) (by linarith [D.hz_c_gt i])
    have hu_le : (p.1.2 - 1 / 3) / (D.z_c i - 1 / 3) ≤ 1 :=
      (div_le_one (by linarith [D.hz_c_gt i])).mpr (by linarith)
    let x' : Cube2R2 := ⟨(1 + (1 / 4) * ((p.1.2 - 1 / 3) / (D.z_c i - 1 / 3))) • p.1.1, by
      change supNorm _ ≤ 2
      rw [supNorm_smul, abs_of_pos (by linarith), hx1, mul_one]; linarith⟩
    have hsn_x' : supNorm x'.1 = 1 + (1 / 4) * ((p.1.2 - 1 / 3) / (D.z_c i - 1 / 3)) := by
      rw [show x'.1 = (1 + (1 / 4) * ((p.1.2 - 1 / 3) / (D.z_c i - 1 / 3))) • p.1.1 from rfl,
        supNorm_smul, abs_of_pos (by linarith), hx1, mul_one]
    refine ⟨x', by rw [hsn_x']; linarith, ?_, fun h => False.elim (hz h), fun _ => ⟨by linarith, rfl⟩⟩
    have hpEq : p = ⟨(p.1.1, p.1.2), hx1.le, p.2.2.1, hp.trans (by linarith [D.hz_c_lt i]), Or.inl hx1⟩ :=
      Subtype.ext rfl
    rw [hpEq]
    exact D.aligned_lowerCollar i p.1.1 hx1 p.1.2 p.2.2.1 hp y hy

/-- Convenience lemma: on the shared south cap `z = 1/3`, `(hi.attach3 (perm i) q).1 = lo.belt2 i q`. -/
lemma aligned_cap_eq (D : Aligned23HandleData W M₀ M_mid M₁ ι κ)
    (i : ι) (q : P5) (hB2 : q ∈ ModelBelt2) (hA3 : q ∈ ModelAttach3) (hz : q.2.2 = 1 / 3) :
    (D.hi.attach3 (D.perm i) ⟨q, hA3⟩).1 = D.lo.belt2 i ⟨q, hB2⟩ := by
  rw [← D.extAttach3_eq_attach3 (D.perm i) ⟨q, hA3⟩, ← D.extBelt2_eq_belt2 i ⟨q, hB2⟩]
  have h1 := D.aligned_southCap i q.1 hB2.1.1 ⟨q.2.1, hB2.1.2.1.trans (by norm_num)⟩
    (hB2.1.2.1.trans (by norm_num))
  have hpEq : (⟨(q.1, q.2.2), hA3.1.1, hA3.1.2.2.1, hA3.1.2.2.2, hA3.2⟩ : S2Att3) =
      ⟨(q.1, 1 / 3), hB2.1.1, le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩ :=
    Subtype.ext (Prod.ext rfl hz)
  have hsEq : psiS2 ⟨q.2.1, hB2.1.2.1.trans (by norm_num)⟩ =
      ⟨(q.2.1, q.2.2), hB2.1.2.1, hB2.1.2.2.1, hB2.1.2.2.2, hB2.2⟩ :=
    Subtype.ext (by change psiS2Fun q.2.1 = (q.2.1, q.2.2); rw [psiS2Fun_of_le_one hB2.1.2.1, hz])
  rw [hpEq, h1, hsEq]

/-- Any point `extBelt2 i (x, s)` with `supNorm x ≥ 1` lies in `ExtLoMid D.lo`. -/
lemma extBelt2_mem_ExtLoMid (D : Aligned23HandleData W M₀ M_mid M₁ ι κ)
    (i : ι) (x : Cube2R2) (s : S2Belt) (hx : 1 ≤ supNorm x.1) :
    D.extBelt2 i (x, s) ∈ ExtLoMid D.lo := by
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨k, q, hNotA2, hEq⟩
  rw [← D.extBelt2_eq_belt2 k q] at hEq
  have hki : k = i := by
    by_contra hne
    exact Set.disjoint_left.mp (D.disjoint_extBelt2 hne) ⟨_, rfl⟩ ⟨_, hEq.symm⟩
  subst hki
  have hpair := D.injective_extBelt2 k hEq
  have hxq : q.1.1 = x.1 := congrArg (fun a : Cube2R2 => a.1) (congrArg Prod.fst hpair)
  have hx1 : supNorm q.1.1 = 1 := le_antisymm q.2.1.1 (hxq ▸ hx)
  exact hNotA2 ⟨q.2.1, hx1⟩

/-- Any point `extAttach3 (perm i) (p, y)` with `supNorm y ≤ 5/4` and `1/3 < p.1.2 ∨ supNorm p.1.1 = 1`
lies in `ExtLoMid D.lo`. -/
lemma extAttach3_mem_ExtLoMid (D : Aligned23HandleData W M₀ M_mid M₁ ι κ)
    (i : ι) (p : S2Att3) (hp : 1 / 3 < p.1.2 ∨ supNorm p.1.1 = 1) (y : Cube2R2) (hy : supNorm y.1 ≤ 5 / 4) :
    D.extAttach3 (D.perm i) (p, y) ∈ ExtLoMid D.lo := by
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨k, q, hNotA2, hEq⟩
  rw [← D.extBelt2_eq_belt2 k q] at hEq
  have hxq_le : supNorm q.1.1 ≤ 5 / 4 := q.2.1.1.trans (by norm_num)
  obtain ⟨hik, hpzc⟩ := D.aligned_master_disj k i p y hy _ _ hxq_le hEq.symm
  subst hik
  obtain ⟨x', _, hform, hcap, hgt⟩ := D.aligned_le_zc_formula i p hpzc y hy
  rw [hform] at hEq
  have hpair := D.injective_extBelt2 i hEq
  have hxEq : q.1.1 = x'.1 := congrArg (fun a : Cube2R2 => a.1) (congrArg Prod.fst hpair)
  by_cases hz : p.1.2 = 1 / 3
  · have hx1 : supNorm p.1.1 = 1 := hp.resolve_left (by linarith)
    exact hNotA2 ⟨q.2.1, by rw [hxEq, hcap hz, hx1]⟩
  · have hlt := (hgt (lt_of_le_of_ne p.2.2.1 (Ne.symm hz))).1
    linarith [q.2.1.1, hxEq ▸ hlt]

/-- Any point `extBelt2 i (x, s)` with `supNorm x ≤ 5/4` and `(s.1.2 < 1/3 ∨ supNorm s.1.1 = 1)`
lies in `ExtHiMid D.hi`. -/
lemma extBelt2_mem_ExtHiMid (D : Aligned23HandleData W M₀ M_mid M₁ ι κ)
    (i : ι) (x : Cube2R2) (hx : supNorm x.1 ≤ 5 / 4) (s : S2Belt)
    (hs : s.1.2 < 1 / 3 ∨ supNorm s.1.1 = 1) :
    D.extBelt2 i (x, s) ∈ ExtHiMid D.hi := by
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨j, q, hylt, hEq⟩
  dsimp only [Function.comp_apply] at hEq
  set p_att : S2Att3 := ⟨(q.1.1, q.1.2.2), q.2.1.1, q.2.1.2.2.1, q.2.1.2.2.2, q.2.2⟩
  set y_att : Cube2R2 := ⟨q.1.2.1, q.2.1.2.1.trans (by norm_num)⟩
  have hEq' : D.extAttach3 (D.perm (D.perm.symm j)) (p_att, y_att) = D.extBelt2 i (x, s) := by
    rw [D.perm.apply_symm_apply, D.extAttach3_eq_attach3 j q]; exact hEq
  have hy_le : supNorm y_att.1 ≤ 5 / 4 := (le_of_lt hylt).trans (by norm_num)
  obtain ⟨hki, hpzc⟩ := D.aligned_master_disj i (D.perm.symm j) p_att y_att hy_le x s hx hEq'
  have hpzc' : p_att.1.2 ≤ D.z_c (D.perm.symm j) := hki.symm ▸ hpzc
  obtain ⟨x', _, hform, _, _⟩ := D.aligned_le_zc_formula (D.perm.symm j) p_att hpzc' y_att hy_le
  rw [hform, hki] at hEq'
  have hsEq : (psiS2 y_att).1 = s.1 :=
    congrArg (fun a : S2Belt => a.1) (congrArg Prod.snd (D.injective_extBelt2 i hEq'))
  have hpsi : psiS2Fun q.1.2.1 = (q.1.2.1, 1 / 3) := psiS2Fun_of_le_one (le_of_lt hylt)
  change psiS2Fun q.1.2.1 = s.1 at hsEq
  rw [hpsi] at hsEq
  have hylt' : supNorm q.1.2.1 < 1 := hylt
  rcases hs with hzlt | hy1
  · have := congrArg Prod.snd hsEq; dsimp only at this; linarith
  · have := congrArg Prod.fst hsEq; dsimp only at this; rw [← this] at hy1; linarith

/-- Any point `extAttach3 j (p, y)` with `1 ≤ supNorm y` lies in `ExtHiMid D.hi`. -/
lemma extAttach3_mem_ExtHiMid (D : Aligned23HandleData W M₀ M_mid M₁ ι κ)
    (j : κ) (p : S2Att3) (y : Cube2R2) (hy : 1 ≤ supNorm y.1) :
    D.extAttach3 j (p, y) ∈ ExtHiMid D.hi := by
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨j', q, hylt, hEq⟩
  dsimp only [Function.comp_apply] at hEq
  rw [← D.extAttach3_eq_attach3 j' q] at hEq
  have hjj : j' = j := by
    by_contra hne
    exact Set.disjoint_left.mp (D.disjoint_extAttach3 hne) ⟨_, rfl⟩ ⟨_, hEq.symm⟩
  subst hjj
  have hyEq : q.1.2.1 = y.1 := congrArg (fun a : Cube2R2 => a.1) (congrArg Prod.snd (D.injective_extAttach3 j' hEq))
  have hylt' : supNorm q.1.2.1 < 1 := hylt
  rw [hyEq] at hylt'
  linarith

/-- Parameter `u(z) ∈ [-1, 1]` mapping `[-1/3, 1/3] ↦ [-1, 0]` and `[1/3, z_c i] ↦ [0, 1]`. -/
def collarU (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (i : ι) (z : ℝ) : ℝ :=
  if z ≤ 1 / 3 then (3 / 2) * (z - 1 / 3) else (z - 1 / 3) / (D.z_c i - 1 / 3)

lemma collarU_mem_Icc (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (i : ι) {z : ℝ}
    (hz1 : -(1 / 3 : ℝ) ≤ z) (hz2 : z ≤ D.z_c i) :
    D.collarU i z ∈ Icc (-1 : ℝ) 1 := by
  unfold collarU
  by_cases h : z ≤ 1 / 3
  · rw [ite_eq_left h]; exact ⟨by linarith, by linarith⟩
  · rw [ite_eq_right h]
    have hgt : 0 < D.z_c i - 1 / 3 := by linarith [D.hz_c_gt i]
    exact ⟨by linarith [div_nonneg (show (0 : ℝ) ≤ z - 1 / 3 by linarith) hgt.le],
      (div_le_one hgt).mpr (by linarith)⟩

lemma continuous_collarU (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (i : ι) :
    Continuous (D.collarU i) := by
  let A₁ : Set ℝ := {z | z ≤ 1 / 3}
  let A₂ : Set ℝ := {z | 1 / 3 ≤ z}
  have hc1 : ContinuousOn (D.collarU i) A₁ :=
    ((continuous_const : Continuous fun _ : ℝ => (3 / 2 : ℝ)).mul
      (continuous_id.sub (continuous_const : Continuous fun _ : ℝ => (1 / 3 : ℝ)))).continuousOn.congr fun z hz => by
      unfold collarU; rw [ite_eq_left (show z ≤ 1 / 3 from hz)]; rfl
  have hc2 : ContinuousOn (D.collarU i) A₂ :=
    ((continuous_id.sub (continuous_const : Continuous fun _ : ℝ => (1 / 3 : ℝ))).div_const
      (D.z_c i - 1 / 3)).continuousOn.congr fun z hz => by
      unfold collarU
      by_cases h : z ≤ 1 / 3
      · have heq : z = 1 / 3 := le_antisymm h hz
        dsimp only; rw [ite_eq_left h, heq]; norm_num
      · rw [ite_eq_right h]; rfl
  exact continuousOn_univ.mp
    ((hc1.union_of_isClosed hc2 (isClosed_le continuous_id continuous_const)
      (isClosed_le continuous_const continuous_id)).mono fun z _ => le_total z (1 / 3))

lemma collarU_strictMonoOn (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (i : ι) :
    StrictMono (D.collarU i) := by
  intro a b hab
  unfold collarU
  have hgt : 0 < D.z_c i - 1 / 3 := by linarith [D.hz_c_gt i]
  by_cases ha : a ≤ 1 / 3 <;> by_cases hb : b ≤ 1 / 3
  · rw [ite_eq_left ha, ite_eq_left hb]; linarith
  · rw [ite_eq_left ha, ite_eq_right hb]
    have h1 : (3 / 2 : ℝ) * (a - 1 / 3) ≤ 0 := by linarith
    have h2 : 0 < (b - 1 / 3) / (D.z_c i - 1 / 3) := div_pos (by linarith) hgt
    linarith
  · linarith
  · rw [ite_eq_right ha, ite_eq_right hb]
    exact div_lt_div_of_pos_right (by linarith) hgt

/-- **3-Piece Middle-Level Outer-Collar Embedding**
`colMid i : B4Equator × Icc 0 (1/2) → M_mid` built with `cornerCollarHomeo`!
- Piece 1 (`z ≤ -1/3`): `extBelt2 i ((1 + t/4) • x, (y, z))`;
- Piece 2 (`-1/3 ≤ z ≤ z_c i`): `extBelt2 i ((1 + α/4) • x, psiS2 ((1 + β/2) • y))` where `(α, β) = cornerCollarFwd (u(z), t)`;
- Piece 3 (`z_c i ≤ z`): `extAttach3 (perm i) ((x, z), (1 + t/2) • y)`. -/
def colMid (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (i : ι)
    (p : B4Equator × Icc (0 : ℝ) (1 / 2)) : M_mid :=
  let q := p.1.1
  let t := p.2.1
  if hz1 : q.2.2 ≤ -(1 / 3 : ℝ) then
    D.extBelt2 i
      (⟨(1 + t / 4) • q.1, by
        change supNorm _ ≤ 2
        rw [supNorm_smul, abs_of_pos (by linarith [p.2.2.1])]
        have hx1 : supNorm q.1 ≤ 1 := (mem_Q5_iff.mp p.1.2.1.1).1
        nlinarith [p.2.2.2, supNorm_nonneg q.1]⟩,
       ⟨(q.2.1, q.2.2), (mem_Q5_iff.mp p.1.2.1.1).2.1, (mem_Q5_iff.mp p.1.2.1.1).2.2.1, by linarith,
        by rcases p.1.2.2.2 with h1 | h2
           · exact Or.inl h1
           · exact Or.inr (Or.inl h2)⟩)
  else if hz2 : q.2.2 ≤ D.z_c i then
    let u : Icc (-1 : ℝ) 1 := ⟨D.collarU i q.2.2, D.collarU_mem_Icc i (by linarith) hz2⟩
    let ab := cornerCollarHomeo (u, p.2)
    let α := ab.1.1
    let β := ab.1.2
    D.extBelt2 i
      (⟨(1 + α / 4) • q.1, by
        change supNorm _ ≤ 2
        rw [supNorm_smul, abs_of_pos (by linarith [ab.2.1])]
        have hx1 : supNorm q.1 ≤ 1 := (mem_Q5_iff.mp p.1.2.1.1).1
        nlinarith [ab.2.2.1, supNorm_nonneg q.1]⟩,
       psiS2 ⟨(1 + β / 2) • q.2.1, by
        change supNorm _ ≤ 2
        rw [supNorm_smul, abs_of_pos (by linarith [ab.2.2.2.1])]
        have hy1 : supNorm q.2.1 ≤ 1 := (mem_Q5_iff.mp p.1.2.1.1).2.1
        nlinarith [ab.2.2.2.2.1, supNorm_nonneg q.2.1]⟩)
  else
    D.extAttach3 (D.perm i)
      (⟨(q.1, q.2.2), (mem_Q5_iff.mp p.1.2.1.1).1, by linarith [D.hz_c_gt i],
        (mem_Q5_iff.mp p.1.2.1.1).2.2.2,
        by rcases p.1.2.1.2 with h1 | h2
           · exact Or.inl h1
           · exact Or.inr (Or.inr h2)⟩,
       ⟨(1 + t / 2) • q.2.1, by
        change supNorm _ ≤ 2
        rw [supNorm_smul, abs_of_pos (by linarith [p.2.2.1])]
        have hy1 : supNorm q.2.1 ≤ 1 := (mem_Q5_iff.mp p.1.2.1.1).2.1
        nlinarith [p.2.2.2, supNorm_nonneg q.2.1]⟩)

lemma colMid_eq_piece2 (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (i : ι)
    (p : B4Equator × Icc (0 : ℝ) (1 / 2))
    (hz1 : -(1 / 3 : ℝ) ≤ p.1.1.2.2) (hz2 : p.1.1.2.2 ≤ D.z_c i) :
    let u : Icc (-1 : ℝ) 1 := ⟨D.collarU i p.1.1.2.2, D.collarU_mem_Icc i hz1 hz2⟩
    let ab := cornerCollarHomeo (u, p.2)
    D.colMid i p =
      D.extBelt2 i
        (⟨(1 + ab.1.1 / 4) • p.1.1.1, by
          change supNorm _ ≤ 2
          rw [supNorm_smul, abs_of_pos (by linarith [ab.2.1])]
          nlinarith [(mem_Q5_iff.mp p.1.2.1.1).1, ab.2.2.1, supNorm_nonneg p.1.1.1]⟩,
         psiS2 ⟨(1 + ab.1.2 / 2) • p.1.1.2.1, by
          change supNorm _ ≤ 2
          rw [supNorm_smul, abs_of_pos (by linarith [ab.2.2.2.1])]
          nlinarith [(mem_Q5_iff.mp p.1.2.1.1).2.1, ab.2.2.2.2.1, supNorm_nonneg p.1.1.2.1]⟩) := by
  dsimp only [colMid]
  by_cases h1 : p.1.1.2.2 ≤ -(1 / 3 : ℝ)
  · rw [dite_eq_left h1]
    have hzeq : p.1.1.2.2 = -(1 / 3 : ℝ) := le_antisymm h1 hz1
    have hy1 : supNorm p.1.1.2.1 = 1 := p.1.2.2.2.resolve_right (by linarith)
    have hu : D.collarU i p.1.1.2.2 = -1 := by unfold collarU; rw [hzeq]; norm_num
    have hu_sub : (⟨D.collarU i p.1.1.2.2, D.collarU_mem_Icc i hz1 hz2⟩ : Icc (-1 : ℝ) 1) =
        ⟨-1, le_rfl, by norm_num⟩ := Subtype.ext hu
    have hab1 : (cornerCollarHomeo (⟨D.collarU i p.1.1.2.2, D.collarU_mem_Icc i hz1 hz2⟩, p.2)).1.1 = p.2.1 := by
      rw [hu_sub]; change (cornerCollarFwd _).1 = p.2.1; unfold cornerCollarFwd; rw [ite_eq_left (by norm_num)]
    have hab2 : (cornerCollarHomeo (⟨D.collarU i p.1.1.2.2, D.collarU_mem_Icc i hz1 hz2⟩, p.2)).1.2 = 1 := by
      rw [hu_sub]; change (cornerCollarFwd _).2 = 1; unfold cornerCollarFwd; rw [ite_eq_left (by norm_num)]; ring
    congr 1; apply Prod.ext
    · apply Subtype.ext; change _ = (1 + _ / 4) • p.1.1.1; rw [hab1]
    · apply Subtype.ext; change (p.1.1.2.1, p.1.1.2.2) = psiS2Fun ((1 + _ / 2) • p.1.1.2.1)
      rw [hab2, psiS2Fun_scale_unit hy1 zero_le_one]; exact Prod.ext rfl (by linarith)
  · rw [dite_eq_right h1, dite_eq_left hz2]

lemma colMid_eq_piece3 (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (i : ι)
    (p : B4Equator × Icc (0 : ℝ) (1 / 2)) (hz : D.z_c i ≤ p.1.1.2.2) :
    D.colMid i p =
      D.extAttach3 (D.perm i)
        (⟨(p.1.1.1, p.1.1.2.2), (mem_Q5_iff.mp p.1.2.1.1).1, by linarith [D.hz_c_gt i],
          (mem_Q5_iff.mp p.1.2.1.1).2.2.2,
          by rcases p.1.2.1.2 with h1 | h2
             · exact Or.inl h1
             · exact Or.inr (Or.inr h2)⟩,
         ⟨(1 + p.2.1 / 2) • p.1.1.2.1, by
          change supNorm _ ≤ 2
          rw [supNorm_smul, abs_of_pos (by linarith [p.2.2.1])]
          nlinarith [(mem_Q5_iff.mp p.1.2.1.1).2.1, p.2.2.2, supNorm_nonneg p.1.1.2.1]⟩) := by
  dsimp only [colMid]
  have hnot1 : ¬ p.1.1.2.2 ≤ -(1 / 3 : ℝ) := by linarith [D.hz_c_gt i]
  rw [dite_eq_right hnot1]
  by_cases h2 : p.1.1.2.2 ≤ D.z_c i
  · rw [dite_eq_left h2]
    have hzeq : p.1.1.2.2 = D.z_c i := le_antisymm h2 hz
    have hx1 : supNorm p.1.1.1 = 1 := p.1.2.1.2.resolve_right (by linarith [D.hz_c_lt i])
    have hy1 : supNorm p.1.1.2.1 = 1 := p.1.2.2.2.resolve_right (by linarith [D.hz_c_gt i])
    have hu : D.collarU i p.1.1.2.2 = 1 := by
      unfold collarU; rw [hzeq, ite_eq_right (by linarith [D.hz_c_gt i]), div_self (by linarith [D.hz_c_gt i])]
    have hu_sub : (⟨D.collarU i p.1.1.2.2, D.collarU_mem_Icc i (by linarith [D.hz_c_gt i]) h2⟩ : Icc (-1 : ℝ) 1) =
        ⟨1, by norm_num, le_rfl⟩ := Subtype.ext hu
    have hab1 : (cornerCollarHomeo (⟨D.collarU i p.1.1.2.2, D.collarU_mem_Icc i (by linarith [D.hz_c_gt i]) h2⟩, p.2)).1.1 = 1 := by
      rw [hu_sub]; change (cornerCollarFwd _).1 = 1
      unfold cornerCollarFwd; rw [ite_eq_right (by norm_num)]; ring
    have hab2 : (cornerCollarHomeo (⟨D.collarU i p.1.1.2.2, D.collarU_mem_Icc i (by linarith [D.hz_c_gt i]) h2⟩, p.2)).1.2 = p.2.1 := by
      rw [hu_sub]; change (cornerCollarFwd _).2 = p.2.1
      unfold cornerCollarFwd; rw [ite_eq_right (by norm_num)]
    have hsn_y : supNorm ((1 + p.2.1 / 2) • p.1.1.2.1) ≤ 5 / 4 := by
      rw [supNorm_smul, abs_of_pos (by linarith [p.2.2.1]), hy1, mul_one]; linarith [p.2.2.2]
    have halign := D.aligned_lowerCollar i p.1.1.1 hx1 p.1.1.2.2 (by linarith [D.hz_c_gt i]) h2
      ⟨(1 + p.2.1 / 2) • p.1.1.2.1, hsn_y.trans (by norm_num)⟩ hsn_y
    have hpEq : (⟨(p.1.1.1, p.1.1.2.2), (mem_Q5_iff.mp p.1.2.1.1).1, by linarith [D.hz_c_gt i],
        (mem_Q5_iff.mp p.1.2.1.1).2.2.2,
        by rcases p.1.2.1.2 with h1 | h2'
           · exact Or.inl h1
           · exact Or.inr (Or.inr h2')⟩ : S2Att3) =
        ⟨(p.1.1.1, p.1.1.2.2), hx1.le, by linarith [D.hz_c_gt i], h2.trans (by linarith [D.hz_c_lt i]), Or.inl hx1⟩ :=
      Subtype.ext rfl
    rw [hpEq, halign]
    congr 1; apply Prod.ext
    · apply Subtype.ext; change (1 + _ / 4) • p.1.1.1 = (1 + (1 / 4) * ((p.1.1.2.2 - 1 / 3) / (D.z_c i - 1 / 3))) • p.1.1.1
      rw [hab1, hzeq, div_self (by linarith [D.hz_c_gt i])]; norm_num
    · apply congrArg psiS2; apply Subtype.ext; change (1 + _ / 2) • p.1.1.2.1 = _; rw [hab2]
  · rw [dite_eq_right h2]

lemma continuous_colMid (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (i : ι) :
    Continuous (D.colMid i) := by
  let S₁ : Set (B4Equator × Icc (0 : ℝ) (1 / 2)) := {p | p.1.1.2.2 ≤ -(1 / 3 : ℝ)}
  let S₂ : Set (B4Equator × Icc (0 : ℝ) (1 / 2)) := {p | -(1 / 3 : ℝ) ≤ p.1.1.2.2 ∧ p.1.1.2.2 ≤ D.z_c i}
  let S₃ : Set (B4Equator × Icc (0 : ℝ) (1 / 2)) := {p | D.z_c i ≤ p.1.1.2.2}
  have hz_cont : Continuous (fun p : B4Equator × Icc (0 : ℝ) (1 / 2) => p.1.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
  have hx_cont : Continuous (fun p : B4Equator × Icc (0 : ℝ) (1 / 2) => p.1.1.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have hy_cont : Continuous (fun p : B4Equator × Icc (0 : ℝ) (1 / 2) => p.1.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
  have ht_cont : Continuous (fun p : B4Equator × Icc (0 : ℝ) (1 / 2) => p.2.1) :=
    continuous_subtype_val.comp continuous_snd
  have hS₁ : IsClosed S₁ := isClosed_le hz_cont continuous_const
  have hS₂ : IsClosed S₂ := (isClosed_le continuous_const hz_cont).inter (isClosed_le hz_cont continuous_const)
  have hS₃ : IsClosed S₃ := isClosed_le continuous_const hz_cont
  have hc1 : ContinuousOn (D.colMid i) S₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : S₁.domRestrict (D.colMid i) = fun p : S₁ =>
        D.extBelt2 i
          (⟨(1 + p.1.2.1 / 4) • p.1.1.1.1, by
            change supNorm _ ≤ 2
            rw [supNorm_smul, abs_of_pos (by linarith [p.1.2.2.1])]
            nlinarith [(mem_Q5_iff.mp p.1.1.2.1.1).1, p.1.2.2.2, supNorm_nonneg p.1.1.1.1]⟩,
           ⟨(p.1.1.1.2.1, p.1.1.1.2.2), (mem_Q5_iff.mp p.1.1.2.1.1).2.1, (mem_Q5_iff.mp p.1.1.2.1.1).2.2.1,
            by linarith [show p.1.1.1.2.2 ≤ -(1 / 3 : ℝ) from p.2],
            by rcases p.1.1.2.2.2 with h1 | h2
               · exact Or.inl h1
               · exact Or.inr (Or.inl h2)⟩) := by
      funext p; change D.colMid i p.1 = _; dsimp only [colMid]; rw [dite_eq_left (show p.1.1.1.2.2 ≤ -(1 / 3 : ℝ) from p.2)]
    rw [hfun]
    refine (D.continuous_extBelt2 i).comp ?_
    exact ((((continuous_const.add ((ht_cont.comp continuous_subtype_val).div_const 4)).smul
        (hx_cont.comp continuous_subtype_val)).subtype_mk _).prodMk
      (((hy_cont.comp continuous_subtype_val).prodMk (hz_cont.comp continuous_subtype_val)).subtype_mk _))
  have hc2 : ContinuousOn (D.colMid i) S₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : S₂.domRestrict (D.colMid i) = fun p : S₂ =>
        let u : Icc (-1 : ℝ) 1 := ⟨D.collarU i p.1.1.1.2.2, D.collarU_mem_Icc i p.2.1 p.2.2⟩
        let ab := cornerCollarHomeo (u, p.1.2)
        D.extBelt2 i
          (⟨(1 + ab.1.1 / 4) • p.1.1.1.1, by
            change supNorm _ ≤ 2
            rw [supNorm_smul, abs_of_pos (by linarith [ab.2.1])]
            nlinarith [(mem_Q5_iff.mp p.1.1.2.1.1).1, ab.2.2.1, supNorm_nonneg p.1.1.1.1]⟩,
           psiS2 ⟨(1 + ab.1.2 / 2) • p.1.1.1.2.1, by
            change supNorm _ ≤ 2
            rw [supNorm_smul, abs_of_pos (by linarith [ab.2.2.2.1])]
            nlinarith [(mem_Q5_iff.mp p.1.1.2.1.1).2.1, ab.2.2.2.2.1, supNorm_nonneg p.1.1.1.2.1]⟩) := by
      funext p; change D.colMid i p.1 = _; exact D.colMid_eq_piece2 i p.1 p.2.1 p.2.2
    rw [hfun]
    have hab : Continuous (fun p : S₂ =>
        (cornerCollarHomeo (⟨D.collarU i p.1.1.1.2.2, D.collarU_mem_Icc i p.2.1 p.2.2⟩, p.1.2)).1) :=
      continuous_subtype_val.comp (cornerCollarHomeo.continuous.comp
        ((((D.continuous_collarU i).comp (hz_cont.comp continuous_subtype_val)).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val)))
    refine (D.continuous_extBelt2 i).comp ?_
    exact ((((continuous_const.add ((continuous_fst.comp hab).div_const 4)).smul
        (hx_cont.comp continuous_subtype_val)).subtype_mk _).prodMk
      (continuous_psiS2.comp (((continuous_const.add ((continuous_snd.comp hab).div_const 2)).smul
        (hy_cont.comp continuous_subtype_val)).subtype_mk _)))
  have hc3 : ContinuousOn (D.colMid i) S₃ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : S₃.domRestrict (D.colMid i) = fun p : S₃ =>
        D.extAttach3 (D.perm i)
          (⟨(p.1.1.1.1, p.1.1.1.2.2), (mem_Q5_iff.mp p.1.1.2.1.1).1,
            by linarith [D.hz_c_gt i, show D.z_c i ≤ p.1.1.1.2.2 from p.2],
            (mem_Q5_iff.mp p.1.1.2.1.1).2.2.2,
            by rcases p.1.1.2.1.2 with h1 | h2
               · exact Or.inl h1
               · exact Or.inr (Or.inr h2)⟩,
           ⟨(1 + p.1.2.1 / 2) • p.1.1.1.2.1, by
            change supNorm _ ≤ 2
            rw [supNorm_smul, abs_of_pos (by linarith [p.1.2.2.1])]
            nlinarith [(mem_Q5_iff.mp p.1.1.2.1.1).2.1, p.1.2.2.2, supNorm_nonneg p.1.1.1.2.1]⟩) := by
      funext p; change D.colMid i p.1 = _; exact D.colMid_eq_piece3 i p.1 p.2
    rw [hfun]
    refine (D.continuous_extAttach3 (D.perm i)).comp ?_
    exact (((hx_cont.comp continuous_subtype_val).prodMk (hz_cont.comp continuous_subtype_val)).subtype_mk _).prodMk
      (((continuous_const.add ((ht_cont.comp continuous_subtype_val).div_const 2)).smul
        (hy_cont.comp continuous_subtype_val)).subtype_mk _)
  have hcov : Set.univ ⊆ (S₁ ∪ S₂) ∪ S₃ := fun p _ => by
    by_cases h1 : p.1.1.2.2 ≤ -(1 / 3 : ℝ)
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : p.1.1.2.2 ≤ D.z_c i
      · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
      · exact Or.inr (le_of_not_ge h2)
  exact continuousOn_univ.mp
    ((((hc1.union_of_isClosed hc2 hS₁ hS₂).union_of_isClosed hc3 (hS₁.union hS₂) hS₃)).mono hcov)

/-- At `t = 0`, `colMid i (q, 0)` equals `lo.belt2 i q` for `z ≤ 1/3` and `(hi.attach3 (perm i) q).1`
for `1/3 ≤ z`! -/
lemma colMid_zero_le (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (i : ι)
    (q : B4Equator) (hz : q.1.2.2 ≤ 1 / 3) :
    D.colMid i (q, ⟨0, le_rfl, by norm_num⟩) =
      D.lo.belt2 i ⟨q.1, ⟨(mem_Q5_iff.mp q.2.1.1).1, (mem_Q5_iff.mp q.2.1.1).2.1,
        (mem_Q5_iff.mp q.2.1.1).2.2.1, hz⟩,
        by rcases q.2.2.2 with h1 | h2
           · exact Or.inl h1
           · exact Or.inr (Or.inl h2)⟩ := by
  rw [← D.extBelt2_eq_belt2 i]
  by_cases h1 : q.1.2.2 ≤ -(1 / 3 : ℝ)
  · dsimp only [colMid]; rw [dite_eq_left h1]
    congr 1; apply Prod.ext
    · apply Subtype.ext; change (1 + (0 : ℝ) / 4) • q.1.1 = q.1.1; norm_num
    · rfl
  · have hge1 : -(1 / 3 : ℝ) ≤ q.1.2.2 := le_of_not_ge h1
    have hle_zc : q.1.2.2 ≤ D.z_c i := by linarith [D.hz_c_gt i]
    rw [D.colMid_eq_piece2 i _ hge1 hle_zc]
    have hy1 : supNorm q.1.2.1 = 1 := q.2.2.2.resolve_right (by linarith)
    have hu : D.collarU i q.1.2.2 = (3 / 2) * (q.1.2.2 - 1 / 3) := by unfold collarU; rw [ite_eq_left hz]
    set u₀ : Icc (-1 : ℝ) 1 := ⟨D.collarU i q.1.2.2, D.collarU_mem_Icc i hge1 hle_zc⟩
    have hab1 : (cornerCollarHomeo (u₀, ⟨0, le_rfl, by norm_num⟩)).1.1 = 0 := by
      change (cornerCollarFwd (u₀, _)).1 = 0; unfold cornerCollarFwd; rw [ite_eq_left (by change D.collarU i _ ≤ 0; rw [hu]; linarith)]
    have hab2 : (cornerCollarHomeo (u₀, ⟨0, le_rfl, by norm_num⟩)).1.2 =
        -(3 / 2) * (q.1.2.2 - 1 / 3) := by
      change (cornerCollarFwd (u₀, _)).2 = _; unfold cornerCollarFwd; rw [ite_eq_left (by change D.collarU i _ ≤ 0; rw [hu]; linarith)]
      change (0 : ℝ) + -(D.collarU i q.1.2.2) * (1 - 0) = _
      rw [hu]; ring
    congr 1; apply Prod.ext
    · apply Subtype.ext; change (1 + _ / 4) • q.1.1 = q.1.1; rw [hab1]; norm_num
    · apply Subtype.ext; change psiS2Fun ((1 + _ / 2) • q.1.2.1) = (q.1.2.1, q.1.2.2)
      rw [hab2, psiS2Fun_scale_unit hy1 (by linarith)]; exact Prod.ext rfl (by ring)

lemma colMid_zero_ge (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (i : ι)
    (q : B4Equator) (hz : 1 / 3 ≤ q.1.2.2) :
    D.colMid i (q, ⟨0, le_rfl, by norm_num⟩) =
      (D.hi.attach3 (D.perm i) ⟨q.1, ⟨(mem_Q5_iff.mp q.2.1.1).1, (mem_Q5_iff.mp q.2.1.1).2.1,
        hz, (mem_Q5_iff.mp q.2.1.1).2.2.2⟩,
        by rcases q.2.1.2 with h1 | h2
           · exact Or.inl h1
           · exact Or.inr (Or.inr h2)⟩).1 := by
  rw [← D.extAttach3_eq_attach3 (D.perm i)]
  by_cases hzc : D.z_c i ≤ q.1.2.2
  · rw [D.colMid_eq_piece3 i _ hzc]
    congr 1; apply Prod.ext
    · rfl
    · apply Subtype.ext; change (1 + (0 : ℝ) / 2) • q.1.2.1 = q.1.2.1; norm_num
  · have hle : q.1.2.2 ≤ D.z_c i := le_of_not_ge hzc
    have hge1 : -(1 / 3 : ℝ) ≤ q.1.2.2 := by linarith
    rw [D.colMid_eq_piece2 i _ hge1 hle]
    have hx1 : supNorm q.1.1 = 1 := q.2.1.2.resolve_right (by linarith [D.hz_c_lt i])
    have hy1 : supNorm q.1.2.1 = 1 := q.2.2.2.resolve_right (by linarith)
    have halign := D.aligned_lowerCollar i q.1.1 hx1 q.1.2.2 hz hle
      ⟨q.1.2.1, hy1.le.trans (by norm_num)⟩ (hy1.le.trans (by norm_num))
    have hpEq : (⟨(q.1.1, q.1.2.2), (mem_Q5_iff.mp q.2.1.1).1, hz, (mem_Q5_iff.mp q.2.1.1).2.2.2,
        by rcases q.2.1.2 with h1 | h2
           · exact Or.inl h1
           · exact Or.inr (Or.inr h2)⟩ : S2Att3) =
        ⟨(q.1.1, q.1.2.2), hx1.le, hz, hle.trans (by linarith [D.hz_c_lt i]), Or.inl hx1⟩ := Subtype.ext rfl
    rw [hpEq, halign]
    have hu_nn : 0 ≤ D.collarU i q.1.2.2 := by
      unfold collarU
      by_cases h13 : q.1.2.2 ≤ 1 / 3
      · rw [ite_eq_left h13]; linarith
      · rw [ite_eq_right h13]; exact div_nonneg (by linarith) (by linarith [D.hz_c_gt i])
    have hu_eq : D.collarU i q.1.2.2 = (q.1.2.2 - 1 / 3) / (D.z_c i - 1 / 3) := by
      unfold collarU
      by_cases h13 : q.1.2.2 ≤ 1 / 3
      · have heq : q.1.2.2 = 1 / 3 := le_antisymm h13 hz
        rw [ite_eq_left h13, heq]; norm_num
      · rw [ite_eq_right h13]
    set u₀ : Icc (-1 : ℝ) 1 := ⟨D.collarU i q.1.2.2, D.collarU_mem_Icc i hge1 hle⟩
    have hab1 : (cornerCollarHomeo (u₀, ⟨0, le_rfl, by norm_num⟩)).1.1 =
        (q.1.2.2 - 1 / 3) / (D.z_c i - 1 / 3) := by
      change (cornerCollarFwd (u₀, _)).1 = _; unfold cornerCollarFwd
      by_cases h0 : u₀.1 ≤ 0
      · have h0' : D.collarU i q.1.2.2 = 0 := le_antisymm h0 hu_nn
        rw [ite_eq_left h0]; change (0 : ℝ) = _; rw [← hu_eq, h0']
      · rw [ite_eq_right h0]; change (0 : ℝ) + D.collarU i q.1.2.2 * (1 - 0) = _; rw [hu_eq]; ring
    have hab2 : (cornerCollarHomeo (u₀, ⟨0, le_rfl, by norm_num⟩)).1.2 = 0 := by
      change (cornerCollarFwd (u₀, _)).2 = 0; unfold cornerCollarFwd
      by_cases h0 : u₀.1 ≤ 0
      · have h0' : D.collarU i q.1.2.2 = 0 := le_antisymm h0 hu_nn
        rw [ite_eq_left h0]; change (0 : ℝ) + -(D.collarU i q.1.2.2) * (1 - 0) = 0; rw [h0']; ring
      · rw [ite_eq_right h0]
    congr 1; apply Prod.ext
    · apply Subtype.ext; change (1 + _ / 4) • q.1.1 = (1 + (1 / 4) * ((q.1.2.2 - 1 / 3) / (D.z_c i - 1 / 3))) • q.1.1
      rw [hab1]; congr 1; ring
    · apply congrArg psiS2; apply Subtype.ext; change (1 + _ / 2) • q.1.2.1 = q.1.2.1; rw [hab2]; norm_num

/-- Every point of `colMid i` lies in `ExtLoMid D.lo` and in `ExtHiMid D.hi`! -/
lemma colMid_mem_ExtLoMid (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (i : ι)
    (p : B4Equator × Icc (0 : ℝ) (1 / 2)) : D.colMid i p ∈ ExtLoMid D.lo := by
  dsimp only [colMid]
  split_ifs with h1 h2
  · have hx1 : supNorm p.1.1.1 = 1 := p.1.2.1.2.resolve_right (by linarith)
    refine D.extBelt2_mem_ExtLoMid i _ _ ?_
    change 1 ≤ supNorm ((1 + p.2.1 / 4) • p.1.1.1)
    rw [supNorm_smul, abs_of_pos (by linarith [p.2.2.1]), hx1, mul_one]; linarith [p.2.2.1]
  · have hx1 : supNorm p.1.1.1 = 1 := p.1.2.1.2.resolve_right (by linarith [D.hz_c_lt i])
    set ab := cornerCollarHomeo (⟨D.collarU i p.1.1.2.2, D.collarU_mem_Icc i (by linarith) h2⟩, p.2)
    refine D.extBelt2_mem_ExtLoMid i _ _ ?_
    change 1 ≤ supNorm ((1 + ab.1.1 / 4) • p.1.1.1)
    rw [supNorm_smul, abs_of_pos (by linarith [ab.2.1]), hx1, mul_one]; linarith [ab.2.1]
  · have hy1 : supNorm p.1.1.2.1 = 1 := p.1.2.2.2.resolve_right (by linarith [D.hz_c_gt i])
    refine D.extAttach3_mem_ExtLoMid i _ (Or.inl (by linarith [D.hz_c_gt i])) _ ?_
    change supNorm ((1 + p.2.1 / 2) • p.1.1.2.1) ≤ 5 / 4
    rw [supNorm_smul, abs_of_pos (by linarith [p.2.2.1]), hy1, mul_one]; linarith [p.2.2.2]

lemma colMid_mem_ExtHiMid (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (i : ι)
    (p : B4Equator × Icc (0 : ℝ) (1 / 2)) : D.colMid i p ∈ ExtHiMid D.hi := by
  dsimp only [colMid]
  split_ifs with h1 h2
  · have hx1 : supNorm p.1.1.1 = 1 := p.1.2.1.2.resolve_right (by linarith)
    refine D.extBelt2_mem_ExtHiMid i _ ?_ _ (Or.inl (by linarith))
    change supNorm ((1 + p.2.1 / 4) • p.1.1.1) ≤ 5 / 4
    rw [supNorm_smul, abs_of_pos (by linarith [p.2.2.1]), hx1, mul_one]; linarith [p.2.2.2]
  · have hx1 : supNorm p.1.1.1 = 1 := p.1.2.1.2.resolve_right (by linarith [D.hz_c_lt i])
    have hy1 : supNorm p.1.1.2.1 = 1 := p.1.2.2.2.resolve_right (by linarith)
    set ab := cornerCollarHomeo (⟨D.collarU i p.1.1.2.2, D.collarU_mem_Icc i (by linarith) h2⟩, p.2)
    refine D.extBelt2_mem_ExtHiMid i _ ?_ _ ?_
    · change supNorm ((1 + ab.1.1 / 4) • p.1.1.1) ≤ 5 / 4
      rw [supNorm_smul, abs_of_pos (by linarith [ab.2.1]), hx1, mul_one]; linarith [ab.2.2.1]
    · right; change supNorm (psiS2Fun ((1 + ab.1.2 / 2) • p.1.1.2.1)).1 = 1
      rw [psiS2Fun_scale_unit hy1 ab.2.2.2.1]; exact hy1
  · have hy1 : supNorm p.1.1.2.1 = 1 := p.1.2.2.2.resolve_right (by linarith [D.hz_c_gt i])
    refine D.extAttach3_mem_ExtHiMid (D.perm i) _ _ ?_
    change 1 ≤ supNorm ((1 + p.2.1 / 2) • p.1.1.2.1)
    rw [supNorm_smul, abs_of_pos (by linarith [p.2.2.1]), hy1, mul_one]; linarith [p.2.2.1]

/-- Piece classification of `colMid i`:
- Pieces 1 & 2 (`z ≤ z_c i`) land in `extBelt2 i ({1 ≤ supNorm x ≤ 5/4} × S2Belt)`;
- Piece 3 (`z > z_c i`) lands in `extAttach3 (perm i) ({z > z_c i} × {1 ≤ supNorm y ≤ 5/4})`,
  STRICTLY DISJOINT from `⋃ k, extBelt2 k ({supNorm x ≤ 5/4} × S2Belt)`! -/
lemma colMid_le_zc_in_extBelt2 (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (i : ι)
    (p : B4Equator × Icc (0 : ℝ) (1 / 2)) (hz : p.1.1.2.2 ≤ D.z_c i) :
    ∃ (x : Cube2R2) (s : S2Belt), supNorm x.1 ≤ 5 / 4 ∧ D.colMid i p = D.extBelt2 i (x, s) := by
  dsimp only [colMid]
  by_cases h1 : p.1.1.2.2 ≤ -(1 / 3 : ℝ)
  · rw [dite_eq_left h1]
    have hx1 : supNorm p.1.1.1 = 1 := p.1.2.1.2.resolve_right (by linarith)
    refine ⟨_, _, ?_, rfl⟩
    change supNorm ((1 + p.2.1 / 4) • p.1.1.1) ≤ 5 / 4
    rw [supNorm_smul, abs_of_pos (by linarith [p.2.2.1]), hx1, mul_one]; linarith [p.2.2.2]
  · rw [dite_eq_right h1, dite_eq_left hz]
    have hx1 : supNorm p.1.1.1 = 1 := p.1.2.1.2.resolve_right (by linarith [D.hz_c_lt i])
    set ab := cornerCollarHomeo (⟨D.collarU i p.1.1.2.2, D.collarU_mem_Icc i (by linarith) hz⟩, p.2)
    refine ⟨_, _, ?_, rfl⟩
    change supNorm ((1 + ab.1.1 / 4) • p.1.1.1) ≤ 5 / 4
    rw [supNorm_smul, abs_of_pos (by linarith [ab.2.1]), hx1, mul_one]; linarith [ab.2.2.1]

lemma colMid_gt_zc_not_in_extBelt2 (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (i k : ι)
    (p : B4Equator × Icc (0 : ℝ) (1 / 2)) (hz : D.z_c i < p.1.1.2.2)
    (x : Cube2R2) (s : S2Belt) (hx : supNorm x.1 ≤ 5 / 4) :
    D.colMid i p ≠ D.extBelt2 k (x, s) := by
  intro hEq
  rw [D.colMid_eq_piece3 i p hz.le] at hEq
  have hy1 : supNorm p.1.1.2.1 = 1 := p.1.2.2.2.resolve_right (by linarith [D.hz_c_gt i])
  have hy_le : supNorm ((1 + p.2.1 / 2) • p.1.1.2.1) ≤ 5 / 4 := by
    rw [supNorm_smul, abs_of_pos (by linarith [p.2.2.1]), hy1, mul_one]; linarith [p.2.2.2]
  obtain ⟨hik, hle⟩ := D.aligned_master_disj k i _ _ hy_le x s hx hEq
  subst hik; linarith

/-- Pairwise disjointness AND injectivity of `colMid`: if `colMid i p₁ = colMid k p₂`, then
`i = k` and `p₁ = p₂`! -/
lemma colMid_eq_iff (D : Aligned23HandleData W M₀ M_mid M₁ ι κ)
    {i k : ι} {p₁ p₂ : B4Equator × Icc (0 : ℝ) (1 / 2)}
    (hEq : D.colMid i p₁ = D.colMid k p₂) : i = k ∧ p₁ = p₂ := by
  by_cases hz₁ : p₁.1.1.2.2 ≤ D.z_c i <;> by_cases hz₂ : p₂.1.1.2.2 ≤ D.z_c k
  · obtain ⟨x₁, s₁, _, h₁⟩ := D.colMid_le_zc_in_extBelt2 i p₁ hz₁
    obtain ⟨x₂, s₂, _, h₂⟩ := D.colMid_le_zc_in_extBelt2 k p₂ hz₂
    have hki : i = k := by
      by_contra hne
      exact Set.disjoint_left.mp (D.disjoint_extBelt2 hne) ⟨_, h₁.symm⟩ ⟨_, (hEq.trans h₂).symm⟩
    subst hki
    -- Now both lie in `extBelt2 i`, distinguish Piece 1 (`z ≤ -1/3`) vs Piece 2 (`-1/3 ≤ z ≤ z_c i`):
    have hsplit : ∀ p : B4Equator × Icc (0 : ℝ) (1 / 2), p.1.1.2.2 ≤ D.z_c i →
        ∀ h1 : p.1.1.2.2 ≤ -(1 / 3 : ℝ),
          D.colMid i p = D.extBelt2 i
            (⟨(1 + p.2.1 / 4) • p.1.1.1, by
              change supNorm _ ≤ 2; rw [supNorm_smul, abs_of_pos (by linarith [p.2.2.1])]
              nlinarith [(mem_Q5_iff.mp p.1.2.1.1).1, p.2.2.2, supNorm_nonneg p.1.1.1]⟩,
             ⟨(p.1.1.2.1, p.1.1.2.2), (mem_Q5_iff.mp p.1.2.1.1).2.1, (mem_Q5_iff.mp p.1.2.1.1).2.2.1,
              by linarith, by rcases p.1.2.2.2 with h1' | h2'
                              · exact Or.inl h1'
                              · exact Or.inr (Or.inl h2')⟩) := fun p _ h1 => by
      dsimp only [colMid]; rw [dite_eq_left h1]
    have hnorm_recover : ∀ {a b : Euc 2} {c d : ℝ},
        supNorm a = 1 → supNorm b = 1 → 0 < c → 0 < d → c • a = d • b → c = d ∧ a = b := by
      intro a b c d ha hb hc hd hsm
      have hsn := congrArg supNorm hsm
      rw [supNorm_smul, supNorm_smul, abs_of_pos hc, abs_of_pos hd, ha, hb, mul_one, mul_one] at hsn
      refine ⟨hsn, ?_⟩
      subst hsn
      have hm := congrArg (fun v : Euc 2 => (1 / c) • v) hsm
      rw [smul_smul, smul_smul, one_div_mul_cancel hc.ne', one_smul, one_smul] at hm
      exact hm
    have hx₁1 : supNorm p₁.1.1.1 = 1 := p₁.1.2.1.2.resolve_right (by linarith [D.hz_c_lt i])
    have hx₂1 : supNorm p₂.1.1.1 = 1 := p₂.1.2.1.2.resolve_right (by linarith [D.hz_c_lt i])
    refine ⟨rfl, ?_⟩
    by_cases h11 : p₁.1.1.2.2 ≤ -(1 / 3 : ℝ) <;> by_cases h21 : p₂.1.1.2.2 ≤ -(1 / 3 : ℝ)
    · rw [hsplit p₁ hz₁ h11, hsplit p₂ hz₂ h21] at hEq
      have hpair := D.injective_extBelt2 i hEq
      have hxf : (1 + p₁.2.1 / 4) • p₁.1.1.1 = (1 + p₂.2.1 / 4) • p₂.1.1.1 :=
        congrArg Subtype.val (congrArg Prod.fst hpair)
      have hsf : (p₁.1.1.2.1, p₁.1.1.2.2) = (p₂.1.1.2.1, p₂.1.1.2.2) :=
        congrArg Subtype.val (congrArg Prod.snd hpair)
      obtain ⟨ht, hx⟩ := hnorm_recover hx₁1 hx₂1 (by linarith [p₁.2.2.1]) (by linarith [p₂.2.2.1]) hxf
      exact Prod.ext (Subtype.ext (Prod.ext hx hsf)) (Subtype.ext (by linarith))
    · have hge2 : -(1 / 3 : ℝ) ≤ p₂.1.1.2.2 := le_of_not_ge h21
      rw [hsplit p₁ hz₁ h11, D.colMid_eq_piece2 i p₂ hge2 hz₂] at hEq
      have hpair := D.injective_extBelt2 i hEq
      have hsf : (p₁.1.1.2.1, p₁.1.1.2.2) =
          psiS2Fun ((1 + (cornerCollarHomeo (⟨D.collarU i p₂.1.1.2.2, _⟩, p₂.2)).1.2 / 2) • p₂.1.1.2.1) :=
        congrArg Subtype.val (congrArg Prod.snd hpair)
      have hy₂1 : supNorm p₂.1.1.2.1 = 1 := p₂.1.2.2.2.resolve_right (by linarith)
      set ab₂ := cornerCollarHomeo (⟨D.collarU i p₂.1.1.2.2, D.collarU_mem_Icc i hge2 hz₂⟩, p₂.2)
      rw [psiS2Fun_scale_unit hy₂1 ab₂.2.2.2.1] at hsf
      have hz_eq : p₁.1.1.2.2 = 1 / 3 - (2 / 3) * ab₂.1.2 := congrArg Prod.snd hsf
      have hβ1 : ab₂.1.2 = 1 := by linarith [ab₂.2.2.2.2.1]
      -- In `LCorner`, `β = 1` forces `u = -1`, hence `p₂.1.1.2.2 = -1/3`, contradicting `h21`!
      exfalso
      have hnot_ge : ¬ (-(1 / 3 : ℝ) < p₂.1.1.2.2) := by
        have hlt_u : D.collarU i p₂.1.1.2.2 = -1 := by
          have hinv := cornerCollarHomeo.left_inv (⟨D.collarU i p₂.1.1.2.2, D.collarU_mem_Icc i hge2 hz₂⟩, p₂.2)
          have h1 := congrArg (fun x => x.1.1) hinv
          change (cornerCollarBwd ab₂).1 = D.collarU i p₂.1.1.2.2 at h1
          rw [← h1]; unfold cornerCollarBwd
          have hle_ab : ab₂.1.1 ≤ ab₂.1.2 := by linarith [ab₂.2.2.1]
          rw [ite_eq_left hle_ab, hβ1]
          have hne : 1 - ab₂.1.1 ≠ 0 := by
            have := ab₂.2.2.2.2.2.elim id (fun h => by linarith)
            linarith
          field_simp [hne]
        have hu_m1 : D.collarU i (-(1 / 3 : ℝ)) = -1 := by unfold collarU; norm_num
        have heq_z : p₂.1.1.2.2 = -(1 / 3 : ℝ) := (D.collarU_strictMonoOn i).injective (hlt_u.trans hu_m1.symm)
        linarith
      exact hnot_ge (lt_of_not_ge h21)
    · have hge1 : -(1 / 3 : ℝ) ≤ p₁.1.1.2.2 := le_of_not_ge h11
      rw [D.colMid_eq_piece2 i p₁ hge1 hz₁, hsplit p₂ hz₂ h21] at hEq
      have hpair := D.injective_extBelt2 i hEq
      have hsf : psiS2Fun ((1 + (cornerCollarHomeo (⟨D.collarU i p₁.1.1.2.2, _⟩, p₁.2)).1.2 / 2) • p₁.1.1.2.1) =
          (p₂.1.1.2.1, p₂.1.1.2.2) :=
        congrArg Subtype.val (congrArg Prod.snd hpair)
      have hy₁1 : supNorm p₁.1.1.2.1 = 1 := p₁.1.2.2.2.resolve_right (by linarith)
      set ab₁ := cornerCollarHomeo (⟨D.collarU i p₁.1.1.2.2, D.collarU_mem_Icc i hge1 hz₁⟩, p₁.2)
      rw [psiS2Fun_scale_unit hy₁1 ab₁.2.2.2.1] at hsf
      have hz_eq : 1 / 3 - (2 / 3) * ab₁.1.2 = p₂.1.1.2.2 := congrArg Prod.snd hsf
      have hβ1 : ab₁.1.2 = 1 := by linarith [ab₁.2.2.2.2.1]
      exfalso
      have hlt_u : D.collarU i p₁.1.1.2.2 = -1 := by
        have hinv := cornerCollarHomeo.left_inv (⟨D.collarU i p₁.1.1.2.2, D.collarU_mem_Icc i hge1 hz₁⟩, p₁.2)
        have h1 := congrArg (fun x => x.1.1) hinv
        change (cornerCollarBwd ab₁).1 = D.collarU i p₁.1.1.2.2 at h1
        rw [← h1]; unfold cornerCollarBwd
        have hle_ab : ab₁.1.1 ≤ ab₁.1.2 := by linarith [ab₁.2.2.1]
        rw [ite_eq_left hle_ab, hβ1]
        have hne : 1 - ab₁.1.1 ≠ 0 := by
          have := ab₁.2.2.2.2.2.elim id (fun h => by linarith)
          linarith
        field_simp [hne]
      have hu_m1 : D.collarU i (-(1 / 3 : ℝ)) = -1 := by unfold collarU; norm_num
      have heq_z : p₁.1.1.2.2 = -(1 / 3 : ℝ) := (D.collarU_strictMonoOn i).injective (hlt_u.trans hu_m1.symm)
      exact h11 (le_of_eq heq_z)
    · have hge1 : -(1 / 3 : ℝ) ≤ p₁.1.1.2.2 := le_of_not_ge h11
      have hge2 : -(1 / 3 : ℝ) ≤ p₂.1.1.2.2 := le_of_not_ge h21
      have hy₁1 : supNorm p₁.1.1.2.1 = 1 := p₁.1.2.2.2.resolve_right (by linarith)
      have hy₂1 : supNorm p₂.1.1.2.1 = 1 := p₂.1.2.2.2.resolve_right (by linarith)
      rw [D.colMid_eq_piece2 i p₁ hge1 hz₁, D.colMid_eq_piece2 i p₂ hge2 hz₂] at hEq
      have hpair := D.injective_extBelt2 i hEq
      set ab₁ := cornerCollarHomeo (⟨D.collarU i p₁.1.1.2.2, D.collarU_mem_Icc i hge1 hz₁⟩, p₁.2)
      set ab₂ := cornerCollarHomeo (⟨D.collarU i p₂.1.1.2.2, D.collarU_mem_Icc i hge2 hz₂⟩, p₂.2)
      have hxf : (1 + ab₁.1.1 / 4) • p₁.1.1.1 = (1 + ab₂.1.1 / 4) • p₂.1.1.1 :=
        congrArg Subtype.val (congrArg Prod.fst hpair)
      have hyf : (1 + ab₁.1.2 / 2) • p₁.1.1.2.1 = (1 + ab₂.1.2 / 2) • p₂.1.1.2.1 :=
        congrArg Subtype.val (injective_psiS2 (congrArg Prod.snd hpair))
      obtain ⟨hα, hx⟩ := hnorm_recover hx₁1 hx₂1 (by linarith [ab₁.2.1]) (by linarith [ab₂.2.1]) hxf
      obtain ⟨hβ, hy⟩ := hnorm_recover hy₁1 hy₂1 (by linarith [ab₁.2.2.2.1]) (by linarith [ab₂.2.2.2.1]) hyf
      have habEq : ab₁ = ab₂ := Subtype.ext (Prod.ext (by linarith) (by linarith))
      have hut := cornerCollarHomeo.injective habEq
      have huEq : D.collarU i p₁.1.1.2.2 = D.collarU i p₂.1.1.2.2 :=
        congrArg (fun x : Icc (-1 : ℝ) 1 × Icc (0 : ℝ) (1 / 2) => x.1.1) hut
      have hzEq : p₁.1.1.2.2 = p₂.1.1.2.2 := (D.collarU_strictMonoOn i).injective huEq
      have htEq : p₁.2 = p₂.2 := congrArg (fun x : Icc (-1 : ℝ) 1 × Icc (0 : ℝ) (1 / 2) => x.2) hut
      exact Prod.ext (Subtype.ext (Prod.ext hx (Prod.ext hy hzEq))) htEq
  · obtain ⟨x₁, s₁, hx₁, h₁⟩ := D.colMid_le_zc_in_extBelt2 i p₁ hz₁
    exact False.elim (D.colMid_gt_zc_not_in_extBelt2 k i p₂ (lt_of_not_ge hz₂) x₁ s₁ hx₁ (hEq.symm.trans h₁))
  · obtain ⟨x₂, s₂, hx₂, h₂⟩ := D.colMid_le_zc_in_extBelt2 k p₂ hz₂
    exact False.elim (D.colMid_gt_zc_not_in_extBelt2 i k p₁ (lt_of_not_ge hz₁) x₂ s₂ hx₂ (hEq.trans h₂))
  · rw [D.colMid_eq_piece3 i p₁ (le_of_not_ge hz₁), D.colMid_eq_piece3 k p₂ (le_of_not_ge hz₂)] at hEq
    have hki : i = k := by
      by_contra hne
      have hne' : D.perm i ≠ D.perm k := fun h => hne (D.perm.injective h)
      exact Set.disjoint_left.mp (D.disjoint_extAttach3 hne') ⟨_, rfl⟩ ⟨_, hEq.symm⟩
    subst hki
    have hpair := D.injective_extAttach3 (D.perm i) hEq
    have hxz : (p₁.1.1.1, p₁.1.1.2.2) = (p₂.1.1.1, p₂.1.1.2.2) :=
      congrArg Subtype.val (congrArg Prod.fst hpair)
    have hyf : (1 + p₁.2.1 / 2) • p₁.1.1.2.1 = (1 + p₂.2.1 / 2) • p₂.1.1.2.1 :=
      congrArg Subtype.val (congrArg Prod.snd hpair)
    have hy₁1 : supNorm p₁.1.1.2.1 = 1 := p₁.1.2.2.2.resolve_right (by linarith [D.hz_c_gt i])
    have hy₂1 : supNorm p₂.1.1.2.1 = 1 := p₂.1.2.2.2.resolve_right (by linarith [D.hz_c_gt i])
    have hsn := congrArg supNorm hyf
    rw [supNorm_smul, supNorm_smul, abs_of_pos (by linarith [p₁.2.2.1]), abs_of_pos (by linarith [p₂.2.2.1]),
      hy₁1, hy₂1, mul_one, mul_one] at hsn
    have htEq : p₁.2 = p₂.2 := Subtype.ext (by linarith)
    have hyEq : p₁.1.1.2.1 = p₂.1.1.2.1 := by
      have hm := congrArg (fun v : Euc 2 => (1 / (1 + p₁.2.1 / 2)) • v) hyf
      have hpos : (0 : ℝ) < 1 + p₁.2.1 / 2 := by linarith [p₁.2.2.1]
      rw [← hsn, smul_smul, smul_smul, one_div_mul_cancel hpos.ne', one_smul, one_smul] at hm
      exact hm
    have hxEq : p₁.1.1.1 = p₂.1.1.1 := (Prod.mk.inj hxz).1
    have hzEq : p₁.1.1.2.2 = p₂.1.1.2.2 := (Prod.mk.inj hxz).2
    exact ⟨rfl, Prod.ext (Subtype.ext (Prod.ext hxEq (Prod.ext hyEq hzEq))) htEq⟩

open Classical in
/-- **Outer Attaching 4-Ball Embedding `outerAtt i : OuterB4Att → M₀`**:
- On `ModelA2` (`q ∈ B4Att ∧ z ≤ 1/3`): `(lo.attach2 i q).1`;
- On `ModelA3` (`q ∈ B4Att ∧ 1/3 ≤ z`): `(flowLo.symm (hi.attach3 (perm i) q)).1`;
- On `OuterB4Collar` (`q ∉ B4Att ∨ q ∈ B4Top`): `(flowLo.symm (colMid i (outerCollarToEquator q))).1`! -/
def outerAtt (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (i : ι) (q : OuterB4Att) : M₀ :=
  if hAtt : q.1 ∈ B4Att then
    if hz : q.1.2.2 ≤ 1 / 3 then
      (D.lo.attach2 i ⟨q.1, ⟨(mem_Q5_iff.mp hAtt.1).1, (mem_Q5_iff.mp hAtt.1).2.1,
        (mem_Q5_iff.mp hAtt.1).2.2.1, hz⟩, hAtt.2.resolve_right (by linarith)⟩).1
    else
      have hA3 : q.1 ∈ ModelAttach3 :=
        ⟨⟨(mem_Q5_iff.mp hAtt.1).1, (mem_Q5_iff.mp hAtt.1).2.1, le_of_not_ge hz, (mem_Q5_iff.mp hAtt.1).2.2.2⟩,
          by rcases hAtt.2 with h1 | h2
             · exact Or.inl h1
             · exact Or.inr (Or.inr h2)⟩
      (D.flowLo.symm ⟨(D.hi.attach3 (D.perm i) ⟨q.1, hA3⟩).1, by
        rw [← D.extAttach3_eq_attach3 (D.perm i) ⟨q.1, hA3⟩]
        exact D.extAttach3_mem_ExtLoMid i _ (Or.inl (lt_of_not_ge hz)) _
          ((mem_Q5_iff.mp hAtt.1).2.1.trans (by norm_num))⟩).1
  else
    have hCol : q ∈ OuterB4Collar := (mem_OuterB4Collar_iff q).mpr (Or.inl hAtt)
    (D.flowLo.symm ⟨D.colMid i (outerCollarToEquator ⟨q, hCol⟩),
      D.colMid_mem_ExtLoMid i _⟩).1

open Classical in
lemma outerAtt_on_ModelA2 (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (i : ι)
    (q : ModelA2) (hAtt : q.1 ∈ B4Att) :
    D.outerAtt i ⟨q.1, B4Att_subset_OuterB4Att hAtt⟩ = (D.lo.attach2 i q).1 := by
  dsimp only [outerAtt]; rw [dite_eq_left hAtt, dite_eq_left q.2.1.2.2.2]

open Classical in
lemma outerAtt_on_ModelA3 (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (i : ι)
    (q : OuterB4Att) (hAtt : q.1 ∈ B4Att) (hz : 1 / 3 ≤ q.1.2.2) :
    have hA3 : q.1 ∈ ModelAttach3 :=
      ⟨⟨(mem_Q5_iff.mp hAtt.1).1, (mem_Q5_iff.mp hAtt.1).2.1, hz, (mem_Q5_iff.mp hAtt.1).2.2.2⟩,
        by rcases hAtt.2 with h1 | h2
           · exact Or.inl h1
           · exact Or.inr (Or.inr h2)⟩
    have hExt : (D.hi.attach3 (D.perm i) ⟨q.1, hA3⟩).1 ∈ ExtLoMid D.lo := by
      rw [← D.extAttach3_eq_attach3 (D.perm i) ⟨q.1, hA3⟩]
      exact D.extAttach3_mem_ExtLoMid i _
        (by by_cases h13 : q.1.2.2 = 1 / 3
            · exact Or.inr (hAtt.2.resolve_right (by linarith))
            · exact Or.inl (lt_of_le_of_ne hz (Ne.symm h13))) _
        ((mem_Q5_iff.mp hAtt.1).2.1.trans (by norm_num))
    D.outerAtt i q = (D.flowLo.symm ⟨(D.hi.attach3 (D.perm i) ⟨q.1, hA3⟩).1, hExt⟩).1 := by
  intro hA3 hExt
  dsimp only [outerAtt]; rw [dite_eq_left hAtt]
  by_cases hle : q.1.2.2 ≤ 1 / 3
  · rw [dite_eq_left hle]
    have hzeq : q.1.2.2 = 1 / 3 := le_antisymm hle hz
    have hx1 : supNorm q.1.1 = 1 := hAtt.2.resolve_right (by linarith)
    have hB2 : q.1 ∈ ModelBelt2 :=
      ⟨⟨(mem_Q5_iff.mp hAtt.1).1, (mem_Q5_iff.mp hAtt.1).2.1, (mem_Q5_iff.mp hAtt.1).2.2.1, hle⟩,
        Or.inr (Or.inr hzeq)⟩
    have hm_ext : (D.lo.attach2 i ⟨q.1, ⟨hB2.1, hx1⟩⟩).1 ∈ ExtLoM0 D.lo := by
      intro hmem
      rcases mem_iUnion.mp hmem with ⟨k, r, hNotB2, hrEq⟩
      dsimp only [Function.comp_apply] at hrEq
      have hki : k = i := by
        by_contra hne
        exact Set.disjoint_left.mp (D.lo.disjoint_A hne) (D.lo.attach2 k r).2
          (hrEq.symm ▸ (D.lo.attach2 i _).2)
      subst hki
      have hr : r = ⟨q.1, ⟨hB2.1, hx1⟩⟩ := (D.lo.attach2 k).injective (Subtype.ext hrEq)
      exact hNotB2 (hr ▸ hB2)
    have hfl := D.flowLo_attach2 i ⟨q.1, ⟨hB2.1, hx1⟩⟩ hB2 hm_ext
    have hcap : (D.hi.attach3 (D.perm i) ⟨q.1, hA3⟩).1 = D.lo.belt2 i ⟨q.1, hB2⟩ :=
      D.aligned_cap_eq i q.1 hB2 hA3 hzeq
    have hEqSub : (⟨(D.hi.attach3 (D.perm i) ⟨q.1, hA3⟩).1, hExt⟩ : ExtLoMid D.lo) =
        D.flowLo ⟨(D.lo.attach2 i ⟨q.1, ⟨hB2.1, hx1⟩⟩).1, hm_ext⟩ := Subtype.ext (hcap.trans hfl.symm)
    rw [hEqSub, D.flowLo.symm_apply_apply]
  · rw [dite_eq_right hle]

open Classical in
lemma outerAtt_on_OuterB4Collar (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (i : ι)
    (q : OuterB4Att) (hCol : q ∈ OuterB4Collar) :
    D.outerAtt i q = (D.flowLo.symm ⟨D.colMid i (outerCollarToEquator ⟨q, hCol⟩),
      D.colMid_mem_ExtLoMid i _⟩).1 := by
  by_cases hAtt : q.1 ∈ B4Att
  · have hTop : q.1 ∈ B4Top := ((mem_OuterB4Collar_iff q).mp hCol).resolve_left (not_not.mpr hAtt)
    have hEq_q : q = ⟨q.1, B4Att_subset_OuterB4Att hAtt⟩ := Subtype.ext rfl
    have hCol' : (⟨q.1, B4Att_subset_OuterB4Att hAtt⟩ : OuterB4Att) ∈ OuterB4Collar := hEq_q ▸ hCol
    have hqSub : (⟨q, hCol⟩ : OuterB4Collar) = ⟨⟨q.1, B4Att_subset_OuterB4Att hAtt⟩, hCol'⟩ :=
      Subtype.ext hEq_q
    have heq0 : outerCollarToEquator ⟨q, hCol⟩ = (⟨q.1, ⟨hAtt, hTop⟩⟩, ⟨0, le_rfl, by norm_num⟩) := by
      rw [hqSub]; exact outerCollarToEquator_on_equator q.1 hAtt hTop hCol'
    rw [heq0]
    by_cases hz : q.1.2.2 ≤ 1 / 3
    · have hx1 : supNorm q.1.1 = 1 := hAtt.2.resolve_right (by linarith)
      have hA2 : q.1 ∈ ModelA2 :=
        ⟨⟨(mem_Q5_iff.mp hAtt.1).1, (mem_Q5_iff.mp hAtt.1).2.1, (mem_Q5_iff.mp hAtt.1).2.2.1, hz⟩, hx1⟩
      have hB2 : q.1 ∈ ModelBelt2 :=
        ⟨hA2.1, by rcases hTop.2 with h1 | h2
                   · exact Or.inl h1
                   · exact Or.inr (Or.inl h2)⟩
      have hAttEq : D.outerAtt i q = (D.lo.attach2 i ⟨q.1, hA2⟩).1 :=
        (congrArg (D.outerAtt i) hEq_q).trans (D.outerAtt_on_ModelA2 i ⟨q.1, hA2⟩ hAtt)
      rw [hAttEq]
      have hm_ext : (D.lo.attach2 i ⟨q.1, hA2⟩).1 ∈ ExtLoM0 D.lo := by
        intro hmem
        rcases mem_iUnion.mp hmem with ⟨k, r, hNotB2, hrEq⟩
        dsimp only [Function.comp_apply] at hrEq
        have hki : k = i := by
          by_contra hne
          exact Set.disjoint_left.mp (D.lo.disjoint_A hne) (D.lo.attach2 k r).2
            (hrEq.symm ▸ (D.lo.attach2 i _).2)
        subst hki
        have hr : r = ⟨q.1, hA2⟩ := (D.lo.attach2 k).injective (Subtype.ext hrEq)
        exact hNotB2 (hr ▸ hB2)
      have hsub : (⟨D.colMid i (⟨q.1, ⟨hAtt, hTop⟩⟩, ⟨0, le_rfl, by norm_num⟩),
          D.colMid_mem_ExtLoMid i _⟩ : ExtLoMid D.lo) =
          D.flowLo ⟨(D.lo.attach2 i ⟨q.1, hA2⟩).1, hm_ext⟩ := by
        apply Subtype.ext
        change D.colMid i (⟨q.1, ⟨hAtt, hTop⟩⟩, ⟨0, le_rfl, by norm_num⟩) = _
        rw [D.colMid_zero_le i ⟨q.1, ⟨hAtt, hTop⟩⟩ hz, D.flowLo_attach2 i ⟨q.1, hA2⟩ hB2 hm_ext]
      rw [hsub, D.flowLo.symm_apply_apply]
    · rw [D.outerAtt_on_ModelA3 i q hAtt (le_of_not_ge hz)]
      congr 1; apply congrArg D.flowLo.symm; apply Subtype.ext
      exact (D.colMid_zero_ge i ⟨q.1, ⟨hAtt, hTop⟩⟩ (le_of_not_ge hz)).symm
  · dsimp only [outerAtt]; rw [dite_eq_right hAtt]

lemma continuous_outerAtt (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (i : ι) :
    Continuous (D.outerAtt i) := by
  let P₁ : Set OuterB4Att := {q | q.1 ∈ B4Att ∧ q.1.2.2 ≤ 1 / 3}
  let P₂ : Set OuterB4Att := {q | q.1 ∈ B4Att ∧ 1 / 3 ≤ q.1.2.2}
  let P₃ : Set OuterB4Att := OuterB4Collar
  have hB4_cl : IsClosed {q : OuterB4Att | q.1 ∈ B4Att} := by
    have hEq : {q : OuterB4Att | q.1 ∈ B4Att} = {q : OuterB4Att | supNorm4 (gOuterAttHomeo q).1 ≤ 1 / 2} := by
      ext q; exact (gOuterAttHomeo_mem_half_iff q).symm
    rw [hEq]; exact isClosed_le (continuous_supNorm4.comp (continuous_subtype_val.comp gOuterAttHomeo.continuous)) continuous_const
  have hz_cont : Continuous (fun q : OuterB4Att => q.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have hP₁ : IsClosed P₁ := hB4_cl.inter (isClosed_le hz_cont continuous_const)
  have hP₂ : IsClosed P₂ := hB4_cl.inter (isClosed_le continuous_const hz_cont)
  have hP₃ : IsClosed P₃ := isClosed_OuterB4Collar
  have hc1 : ContinuousOn (D.outerAtt i) P₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : P₁.domRestrict (D.outerAtt i) = fun q : P₁ =>
        (D.lo.attach2 i ⟨q.1.1, ⟨(mem_Q5_iff.mp q.2.1.1).1, (mem_Q5_iff.mp q.2.1.1).2.1,
          (mem_Q5_iff.mp q.2.1.1).2.2.1, q.2.2⟩, q.2.1.2.resolve_right (by linarith [q.2.2])⟩).1 := by
      funext q; change D.outerAtt i q.1 = _
      have hA2 : q.1.1 ∈ ModelA2 :=
        ⟨⟨(mem_Q5_iff.mp q.2.1.1).1, (mem_Q5_iff.mp q.2.1.1).2.1,
          (mem_Q5_iff.mp q.2.1.1).2.2.1, q.2.2⟩, q.2.1.2.resolve_right (by linarith [q.2.2])⟩
      exact (congrArg (D.outerAtt i) (Subtype.ext rfl : q.1 = ⟨q.1.1, B4Att_subset_OuterB4Att q.2.1⟩)).trans
        (D.outerAtt_on_ModelA2 i ⟨q.1.1, hA2⟩ q.2.1)
    rw [hfun]
    exact continuous_subtype_val.comp ((D.lo.attach2 i).continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
  have hc2 : ContinuousOn (D.outerAtt i) P₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : P₂.domRestrict (D.outerAtt i) = fun q : P₂ =>
        let hA3 : q.1.1 ∈ ModelAttach3 :=
          ⟨⟨(mem_Q5_iff.mp q.2.1.1).1, (mem_Q5_iff.mp q.2.1.1).2.1, q.2.2, (mem_Q5_iff.mp q.2.1.1).2.2.2⟩,
            by rcases q.2.1.2 with h1 | h2
               · exact Or.inl h1
               · exact Or.inr (Or.inr h2)⟩
        (D.flowLo.symm ⟨(D.hi.attach3 (D.perm i) ⟨q.1.1, hA3⟩).1, by
          rw [← D.extAttach3_eq_attach3 (D.perm i) ⟨q.1.1, hA3⟩]
          exact D.extAttach3_mem_ExtLoMid i _
            (by by_cases h13 : q.1.1.2.2 = 1 / 3
                · exact Or.inr (q.2.1.2.resolve_right (by linarith))
                · exact Or.inl (lt_of_le_of_ne q.2.2 (Ne.symm h13))) _
            ((mem_Q5_iff.mp q.2.1.1).2.1.trans (by norm_num))⟩).1 := by
      funext q; change D.outerAtt i q.1 = _; exact D.outerAtt_on_ModelA3 i q.1 q.2.1 q.2.2
    rw [hfun]
    exact continuous_subtype_val.comp (D.flowLo.symm.continuous.comp
      ((continuous_subtype_val.comp ((D.hi.attach3 (D.perm i)).continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).subtype_mk _))
  have hc3 : ContinuousOn (D.outerAtt i) P₃ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : P₃.domRestrict (D.outerAtt i) = fun q : P₃ =>
        (D.flowLo.symm ⟨D.colMid i (outerCollarToEquator q), D.colMid_mem_ExtLoMid i _⟩).1 := by
      funext q; change D.outerAtt i q.1 = _; exact D.outerAtt_on_OuterB4Collar i q.1 q.2
    rw [hfun]
    exact continuous_subtype_val.comp (D.flowLo.symm.continuous.comp
      (((D.continuous_colMid i).comp outerCollarToEquator.continuous).subtype_mk _))
  have hcov : Set.univ ⊆ (P₁ ∪ P₂) ∪ P₃ := fun q _ => by
    by_cases hAtt : q.1 ∈ B4Att
    · rcases le_total q.1.2.2 (1 / 3) with h | h
      · exact Or.inl (Or.inl ⟨hAtt, h⟩)
      · exact Or.inl (Or.inr ⟨hAtt, h⟩)
    · exact Or.inr ((mem_OuterB4Collar_iff q).mpr (Or.inl hAtt))
  exact continuousOn_univ.mp
    ((((hc1.union_of_isClosed hc2 hP₁ hP₂).union_of_isClosed hc3 (hP₁.union hP₂) hP₃)).mono hcov)

/-- Simultaneous injectivity AND pairwise disjointness of `outerAtt`:
`outerAtt i q₁ = outerAtt k q₂ → i = k ∧ q₁ = q₂`! -/
lemma outerAtt_eq_iff (D : Aligned23HandleData W M₀ M_mid M₁ ι κ)
    {i k : ι} {q₁ q₂ : OuterB4Att} (hEq : D.outerAtt i q₁ = D.outerAtt k q₂) :
    i = k ∧ q₁ = q₂ := by
  -- Helper: classify every `q : OuterB4Att` into 3 disjoint classes:
  -- (A) `q ∈ ModelA2 \ ModelBelt2` (`outerAtt i q ∉ ExtLoM0`);
  -- (B) `q ∈ ModelA3` with `supNorm y < 1` (`outerAtt i q ∈ flowLo.symm '' int(Hi.C (perm i))`);
  -- (C) `q ∈ OuterB4Collar` (`outerAtt i q ∈ flowLo.symm '' colMid i`, where `colMid i ∈ ExtHiMid`).
  have hclass : ∀ (r : OuterB4Att),
      (r.1 ∈ B4Att ∧ r.1.2.2 ≤ 1 / 3 ∧ r.1 ∉ ModelBelt2) ∨
      (r.1 ∈ B4Att ∧ 1 / 3 ≤ r.1.2.2 ∧ supNorm r.1.2.1 < 1) ∨
      (r ∈ OuterB4Collar) := fun r => by
    by_cases hCol : r ∈ OuterB4Collar
    · exact Or.inr (Or.inr hCol)
    · obtain ⟨hAtt, hNotTop⟩ := (gOuterAttHomeo_lt_half_iff r).mp (lt_of_not_ge hCol)
      have hylt : supNorm r.1.2.1 < 1 :=
        lt_of_le_of_ne (mem_Q5_iff.mp hAtt.1).2.1 fun hy1 => hNotTop ⟨hAtt.1, Or.inl hy1⟩
      have hzgt : -1 < r.1.2.2 :=
        lt_of_le_of_ne (mem_Q5_iff.mp hAtt.1).2.2.1 fun hzm1 => hNotTop ⟨hAtt.1, Or.inr hzm1.symm⟩
      by_cases hz : r.1.2.2 < 1 / 3
      · left
        refine ⟨hAtt, hz.le, fun hB2 => ?_⟩
        rcases hB2.2 with h1 | h2 | h3 <;> linarith
      · right; left; exact ⟨hAtt, le_of_not_gt hz, hylt⟩
  have hNotExt_of_A : ∀ (a : ι) (r : OuterB4Att),
      r.1 ∈ B4Att → r.1.2.2 ≤ 1 / 3 → r.1 ∉ ModelBelt2 → D.outerAtt a r ∉ ExtLoM0 D.lo := by
    intro a r hAtt hz hNotB2 hExt
    have hrEq : r = ⟨r.1, B4Att_subset_OuterB4Att hAtt⟩ := Subtype.ext rfl
    have hA2 : r.1 ∈ ModelA2 :=
      ⟨⟨(mem_Q5_iff.mp hAtt.1).1, (mem_Q5_iff.mp hAtt.1).2.1, (mem_Q5_iff.mp hAtt.1).2.2.1, hz⟩,
        hAtt.2.resolve_right (by linarith)⟩
    rw [hrEq, D.outerAtt_on_ModelA2 a ⟨r.1, hA2⟩ hAtt] at hExt
    exact hExt (mem_iUnion.mpr ⟨a, ⟨r.1, hA2⟩, hNotB2, rfl⟩)
  have hExt_of_B : ∀ (a : ι) (r : OuterB4Att) (hAtt : r.1 ∈ B4Att) (hz : 1 / 3 ≤ r.1.2.2),
      D.outerAtt a r ∈ ExtLoM0 D.lo := by
    intro a r hAtt hz; rw [D.outerAtt_on_ModelA3 a r hAtt hz]; exact (D.flowLo.symm _).2
  have hExt_of_C : ∀ (a : ι) (r : OuterB4Att) (hCol : r ∈ OuterB4Collar),
      D.outerAtt a r ∈ ExtLoM0 D.lo := by
    intro a r hCol; rw [D.outerAtt_on_OuterB4Collar a r hCol]; exact (D.flowLo.symm _).2
  have hNotExtHi_of_B : ∀ (a : ι) (r : OuterB4Att) (hAtt : r.1 ∈ B4Att) (hz : 1 / 3 ≤ r.1.2.2)
      (hylt : supNorm r.1.2.1 < 1),
      (D.flowLo ⟨D.outerAtt a r, hExt_of_B a r hAtt hz⟩).1 ∉ ExtHiMid D.hi := by
    intro a r hAtt hz hylt hIn
    have hA3 : r.1 ∈ ModelAttach3 :=
      ⟨⟨(mem_Q5_iff.mp hAtt.1).1, (mem_Q5_iff.mp hAtt.1).2.1, hz, (mem_Q5_iff.mp hAtt.1).2.2.2⟩,
        by rcases hAtt.2 with h1 | h2
           · exact Or.inl h1
           · exact Or.inr (Or.inr h2)⟩
    have hfl : (D.flowLo ⟨D.outerAtt a r, hExt_of_B a r hAtt hz⟩).1 = (D.hi.attach3 (D.perm a) ⟨r.1, hA3⟩).1 := by
      have h1 := D.outerAtt_on_ModelA3 a r hAtt hz
      have hsub : (⟨D.outerAtt a r, hExt_of_B a r hAtt hz⟩ : ExtLoM0 D.lo) = D.flowLo.symm _ := Subtype.ext h1
      rw [hsub, D.flowLo.apply_symm_apply]
    rw [hfl] at hIn
    exact hIn (mem_iUnion.mpr ⟨D.perm a, ⟨r.1, hA3⟩, hylt, rfl⟩)
  have hExtHi_of_C : ∀ (a : ι) (r : OuterB4Att) (hCol : r ∈ OuterB4Collar),
      (D.flowLo ⟨D.outerAtt a r, hExt_of_C a r hCol⟩).1 ∈ ExtHiMid D.hi := by
    intro a r hCol
    have hfl : (D.flowLo ⟨D.outerAtt a r, hExt_of_C a r hCol⟩).1 =
        D.colMid a (outerCollarToEquator ⟨r, hCol⟩) := by
      have h1 := D.outerAtt_on_OuterB4Collar a r hCol
      have hsub : (⟨D.outerAtt a r, hExt_of_C a r hCol⟩ : ExtLoM0 D.lo) = D.flowLo.symm _ := Subtype.ext h1
      rw [hsub, D.flowLo.apply_symm_apply]
    rw [hfl]; exact D.colMid_mem_ExtHiMid a _
  rcases hclass q₁ with ⟨hAtt₁, hz₁, hNB₁⟩ | ⟨hAtt₁, hz₁, hy₁⟩ | hCol₁ <;>
    rcases hclass q₂ with ⟨hAtt₂, hz₂, hNB₂⟩ | ⟨hAtt₂, hz₂, hy₂⟩ | hCol₂
  · -- A vs A
    have hq₁ : q₁ = ⟨q₁.1, B4Att_subset_OuterB4Att hAtt₁⟩ := Subtype.ext rfl
    have hq₂ : q₂ = ⟨q₂.1, B4Att_subset_OuterB4Att hAtt₂⟩ := Subtype.ext rfl
    have hA₁ : q₁.1 ∈ ModelA2 :=
      ⟨⟨(mem_Q5_iff.mp hAtt₁.1).1, (mem_Q5_iff.mp hAtt₁.1).2.1, (mem_Q5_iff.mp hAtt₁.1).2.2.1, hz₁⟩,
        hAtt₁.2.resolve_right (by linarith)⟩
    have hA₂ : q₂.1 ∈ ModelA2 :=
      ⟨⟨(mem_Q5_iff.mp hAtt₂.1).1, (mem_Q5_iff.mp hAtt₂.1).2.1, (mem_Q5_iff.mp hAtt₂.1).2.2.1, hz₂⟩,
        hAtt₂.2.resolve_right (by linarith)⟩
    have ho₁ : D.outerAtt i q₁ = (D.lo.attach2 i ⟨q₁.1, hA₁⟩).1 :=
      (congrArg (D.outerAtt i) hq₁).trans (D.outerAtt_on_ModelA2 i ⟨q₁.1, hA₁⟩ hAtt₁)
    have ho₂ : D.outerAtt k q₂ = (D.lo.attach2 k ⟨q₂.1, hA₂⟩).1 :=
      (congrArg (D.outerAtt k) hq₂).trans (D.outerAtt_on_ModelA2 k ⟨q₂.1, hA₂⟩ hAtt₂)
    rw [ho₁, ho₂] at hEq
    have hik : i = k := by
      by_contra hne
      exact Set.disjoint_left.mp (D.lo.disjoint_A hne) (D.lo.attach2 i _).2 (hEq ▸ (D.lo.attach2 k _).2)
    subst hik
    exact ⟨rfl, Subtype.ext (congrArg (fun r : ModelA2 => r.1) ((D.lo.attach2 i).injective (Subtype.ext hEq)))⟩
  · exact False.elim (hNotExt_of_A i q₁ hAtt₁ hz₁ hNB₁ (hEq.symm ▸ hExt_of_B k q₂ hAtt₂ hz₂))
  · exact False.elim (hNotExt_of_A i q₁ hAtt₁ hz₁ hNB₁ (hEq.symm ▸ hExt_of_C k q₂ hCol₂))
  · exact False.elim (hNotExt_of_A k q₂ hAtt₂ hz₂ hNB₂ (hEq ▸ hExt_of_B i q₁ hAtt₁ hz₁))
  · -- B vs B
    rw [D.outerAtt_on_ModelA3 i q₁ hAtt₁ hz₁, D.outerAtt_on_ModelA3 k q₂ hAtt₂ hz₂] at hEq
    have hmid := congrArg (fun x : ExtLoMid D.lo => x.1) (D.flowLo.symm.injective (Subtype.ext hEq))
    dsimp only at hmid
    have hik : i = k := by
      by_contra hne
      have hne' : D.perm i ≠ D.perm k := fun h => hne (D.perm.injective h)
      exact Set.disjoint_left.mp (D.hi.disjoint_C hne') (D.hi.attach3 (D.perm i) _).2
        (hmid ▸ (D.hi.attach3 (D.perm k) _).2)
    subst hik
    exact ⟨rfl, Subtype.ext (congrArg (fun r : ModelAttach3 => r.1) ((D.hi.attach3 (D.perm i)).injective (Subtype.ext hmid)))⟩
  · -- B vs C
    have hsub : (⟨D.outerAtt i q₁, hExt_of_B i q₁ hAtt₁ hz₁⟩ : ExtLoM0 D.lo) =
        ⟨D.outerAtt k q₂, hExt_of_C k q₂ hCol₂⟩ := Subtype.ext hEq
    exact False.elim (hNotExtHi_of_B i q₁ hAtt₁ hz₁ hy₁ (hsub ▸ hExtHi_of_C k q₂ hCol₂))
  · exact False.elim (hNotExt_of_A k q₂ hAtt₂ hz₂ hNB₂ (hEq ▸ hExt_of_C i q₁ hCol₁))
  · -- C vs B
    have hsub : (⟨D.outerAtt i q₁, hExt_of_C i q₁ hCol₁⟩ : ExtLoM0 D.lo) =
        ⟨D.outerAtt k q₂, hExt_of_B k q₂ hAtt₂ hz₂⟩ := Subtype.ext hEq
    exact False.elim (hNotExtHi_of_B k q₂ hAtt₂ hz₂ hy₂ (hsub ▸ hExtHi_of_C i q₁ hCol₁))
  · -- C vs C
    rw [D.outerAtt_on_OuterB4Collar i q₁ hCol₁, D.outerAtt_on_OuterB4Collar k q₂ hCol₂] at hEq
    have hmid := congrArg (fun x : ExtLoMid D.lo => x.1) (D.flowLo.symm.injective (Subtype.ext hEq))
    dsimp only at hmid
    obtain ⟨hik, hpEq⟩ := D.colMid_eq_iff hmid
    exact ⟨hik, congrArg (fun r : OuterB4Collar => r.1) (outerCollarToEquator.injective hpEq)⟩

lemma injective_outerAtt (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (i : ι) :
    Function.Injective (D.outerAtt i) := fun _ _ h => (D.outerAtt_eq_iff h).2

lemma disjoint_outerAtt (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) :
    Pairwise (Disjoint on fun i => Set.range (D.outerAtt i)) := fun _ _ hne =>
  Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ => hne (D.outerAtt_eq_iff (h1.trans h2.symm)).1

lemma locallyFinite_outerAtt (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) :
    LocallyFinite (fun i => Set.range (D.outerAtt i)) := by
  intro m
  by_cases hExt : m ∈ ExtLoM0 D.lo
  · set m_mid := (D.flowLo ⟨m, hExt⟩).1
    obtain ⟨V₁, hV₁, hfin₁⟩ := D.locallyFinite_extBelt2 m_mid
    obtain ⟨V₂, hV₂, hfin₂⟩ := D.locallyFinite_extAttach3 m_mid
    obtain ⟨U₀, hU₀, hfin₀⟩ := D.lo.locallyFinite_A m
    let Vmid : Set M_mid := V₁ ∩ V₂
    have hVmid : Vmid ∈ 𝓝 m_mid := Filter.inter_mem hV₁ hV₂
    have hpre_sub : (Subtype.val : ExtLoMid D.lo → M_mid) ⁻¹' Vmid ∈ 𝓝 (D.flowLo ⟨m, hExt⟩) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds hVmid
    have hdom_sub : D.flowLo ⁻¹' ((Subtype.val : ExtLoMid D.lo → M_mid) ⁻¹' Vmid) ∈ 𝓝 (⟨m, hExt⟩ : ExtLoM0 D.lo) :=
      D.flowLo.continuous.continuousAt.preimage_mem_nhds hpre_sub
    rw [nhds_induced] at hdom_sub
    rcases hdom_sub with ⟨U₁, hU₁, hU₁sub⟩
    refine ⟨U₀ ∩ U₁, Filter.inter_mem hU₀ hU₁, ?_⟩
    have hfin₂' : {i : ι | (Set.range (D.extAttach3 (D.perm i)) ∩ V₂).Nonempty}.Finite := by
      have hEq : {i : ι | (Set.range (D.extAttach3 (D.perm i)) ∩ V₂).Nonempty} =
          D.perm ⁻¹' {j : κ | (Set.range (D.extAttach3 j) ∩ V₂).Nonempty} := rfl
      rw [hEq]; exact hfin₂.preimage D.perm.injective.injOn
    refine ((hfin₀.union hfin₁).union hfin₂').subset fun i ⟨x, ⟨q, hqx⟩, hxU₀, hxU₁⟩ => ?_
    by_cases hCol : q ∈ OuterB4Collar
    · have hxExt : x ∈ ExtLoM0 D.lo := by rw [← hqx, D.outerAtt_on_OuterB4Collar i q hCol]; exact (D.flowLo.symm _).2
      have hmid_mem : (D.flowLo ⟨x, hxExt⟩).1 ∈ Vmid := hU₁sub (show x ∈ U₁ from hxU₁)
      have hfl : (D.flowLo ⟨x, hxExt⟩).1 = D.colMid i (outerCollarToEquator ⟨q, hCol⟩) := by
        have hsub : (⟨x, hxExt⟩ : ExtLoM0 D.lo) = D.flowLo.symm _ :=
          Subtype.ext (hqx.symm.trans (D.outerAtt_on_OuterB4Collar i q hCol))
        rw [hsub, D.flowLo.apply_symm_apply]
      set p := outerCollarToEquator ⟨q, hCol⟩
      by_cases hz : p.1.1.2.2 ≤ D.z_c i
      · obtain ⟨x', s', _, hc⟩ := D.colMid_le_zc_in_extBelt2 i p hz
        exact Or.inl (Or.inr ⟨(D.flowLo ⟨x, hxExt⟩).1, ⟨(x', s'), (hfl.trans hc).symm⟩, hmid_mem.1⟩)
      · exact Or.inr ⟨(D.flowLo ⟨x, hxExt⟩).1,
          ⟨_, (hfl.trans (D.colMid_eq_piece3 i p (le_of_not_ge hz))).symm⟩, hmid_mem.2⟩
    · obtain ⟨hAtt, _⟩ := (gOuterAttHomeo_lt_half_iff q).mp (lt_of_not_ge hCol)
      by_cases hz : q.1.2.2 ≤ 1 / 3
      · have hqEq : q = ⟨q.1, B4Att_subset_OuterB4Att hAtt⟩ := Subtype.ext rfl
        have hA2 : q.1 ∈ ModelA2 :=
          ⟨⟨(mem_Q5_iff.mp hAtt.1).1, (mem_Q5_iff.mp hAtt.1).2.1, (mem_Q5_iff.mp hAtt.1).2.2.1, hz⟩,
            hAtt.2.resolve_right (by linarith)⟩
        have ho : D.outerAtt i q = (D.lo.attach2 i ⟨q.1, hA2⟩).1 :=
          (congrArg (D.outerAtt i) hqEq).trans (D.outerAtt_on_ModelA2 i ⟨q.1, hA2⟩ hAtt)
        rw [ho] at hqx
        exact Or.inl (Or.inl ⟨x, hqx ▸ (D.lo.attach2 i _).2, hxU₀⟩)
      · have hxExt : x ∈ ExtLoM0 D.lo := by
          rw [← hqx, D.outerAtt_on_ModelA3 i q hAtt (le_of_not_ge hz)]; exact (D.flowLo.symm _).2
        have hmid_mem : (D.flowLo ⟨x, hxExt⟩).1 ∈ Vmid := hU₁sub (show x ∈ U₁ from hxU₁)
        have hsub : (⟨x, hxExt⟩ : ExtLoM0 D.lo) = D.flowLo.symm _ :=
          Subtype.ext (hqx.symm.trans (D.outerAtt_on_ModelA3 i q hAtt (le_of_not_ge hz)))
        have hfl : (D.flowLo ⟨x, hxExt⟩).1 ∈ Set.range (D.extAttach3 (D.perm i)) := by
          rw [hsub, D.flowLo.apply_symm_apply]
          dsimp only; rw [← D.extAttach3_eq_attach3 (D.perm i)]; exact ⟨_, rfl⟩
        exact Or.inr ⟨(D.flowLo ⟨x, hxExt⟩).1, hfl, hmid_mem.2⟩
  · -- `m ∉ ExtLoM0`, so `m` lies in the open interior of some `Lo.A i₀`, which is inside `outerAtt i₀ '' OuterB4AttInt`!
    rw [ExtLoM0, Set.mem_compl_iff, not_not] at hExt
    rcases mem_iUnion.mp hExt with ⟨i₀, q₀, hNotB2, hqm⟩
    have hAtt₀ : q₀.1 ∈ B4Att := ⟨mem_Q5_iff.mpr ⟨q₀.2.1.1, q₀.2.1.2.1, q₀.2.1.2.2.1, by linarith [q₀.2.1.2.2.2]⟩, Or.inl q₀.2.2⟩
    have hInt₀ : q₀.1 ∈ OuterB4AttInt := by
      refine ⟨B4Att_subset_OuterB4Att hAtt₀, by linarith [q₀.2.1.2.1], fun _ => by linarith [q₀.2.1.2.2.1]⟩
    have hopen : IsOpen (D.outerAtt i₀ '' {q : OuterB4Att | q.1 ∈ OuterB4AttInt}) := by
      have hEq : D.outerAtt i₀ '' {q : OuterB4Att | q.1 ∈ OuterB4AttInt} =
          (D.outerAtt i₀ ∘ gOuterAttHomeo.symm) '' {w : Q4 | w.1 ∈ Q4Int} := by
        ext x; constructor
        · rintro ⟨q, hq, rfl⟩
          exact ⟨gOuterAttHomeo q, (gOuterAttHomeo_mem_Q4Int_iff q).mpr hq, by simp⟩
        · rintro ⟨w, hw, rfl⟩
          exact ⟨gOuterAttHomeo.symm w, (gOuterAttHomeo_mem_Q4Int_iff _).mp (by simpa using hw), rfl⟩
      rw [hEq]
      exact isOpen_image_Q4Int_4d (D.outerAtt i₀ ∘ gOuterAttHomeo.symm)
        ((D.continuous_outerAtt i₀).comp gOuterAttHomeo.symm.continuous)
        ((D.injective_outerAtt i₀).comp gOuterAttHomeo.symm.injective)
    refine ⟨D.outerAtt i₀ '' {q : OuterB4Att | q.1 ∈ OuterB4AttInt},
      hopen.mem_nhds ⟨⟨q₀.1, B4Att_subset_OuterB4Att hAtt₀⟩, hInt₀,
        (D.outerAtt_on_ModelA2 i₀ q₀ hAtt₀).trans hqm⟩,
      (Set.finite_singleton i₀).subset fun i ⟨x, hx1, ⟨q', _, hx2⟩⟩ => ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (D.disjoint_outerAtt hne) hx1 ⟨q', hx2⟩

lemma isOpen_outerAttInt (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (i : ι) :
    IsOpen (D.outerAtt i '' {q : OuterB4Att | q.1 ∈ OuterB4AttInt}) := by
  have hEq : D.outerAtt i '' {q : OuterB4Att | q.1 ∈ OuterB4AttInt} =
      (D.outerAtt i ∘ gOuterAttHomeo.symm) '' {w : Q4 | w.1 ∈ Q4Int} := by
    ext x; constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨gOuterAttHomeo q, (gOuterAttHomeo_mem_Q4Int_iff q).mpr hq, by simp⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨gOuterAttHomeo.symm w, (gOuterAttHomeo_mem_Q4Int_iff _).mp (by simpa using hw), rfl⟩
  rw [hEq]
  exact isOpen_image_Q4Int_4d (D.outerAtt i ∘ gOuterAttHomeo.symm)
    ((D.continuous_outerAtt i).comp gOuterAttHomeo.symm.continuous)
    ((D.injective_outerAtt i).comp gOuterAttHomeo.symm.injective)

/-- **Inner Top 4-Ball Embedding `innerTop i : B4Top → M₁`**:
- On `ModelH2 ∩ B4Top` (`z ≤ 1/3`): `(flowHi (lo.belt2 i q)).1`;
- On `ModelH3 ∩ B4Top = ModelBelt3` (`1/3 ≤ z`): `hiBelt3 (perm i) q`! -/
def innerTop (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (i : ι) (q : B4Top) : M₁ :=
  if hz : q.1.2.2 ≤ 1 / 3 then
    have hB2 : q.1 ∈ ModelBelt2 :=
      ⟨⟨(mem_Q5_iff.mp q.2.1).1, (mem_Q5_iff.mp q.2.1).2.1, (mem_Q5_iff.mp q.2.1).2.2.1, hz⟩,
        by rcases q.2.2 with h1 | h2
           · exact Or.inl h1
           · exact Or.inr (Or.inl h2)⟩
    (D.flowHi ⟨D.lo.belt2 i ⟨q.1, hB2⟩, by
      rw [← D.extBelt2_eq_belt2 i ⟨q.1, hB2⟩]
      exact D.extBelt2_mem_ExtHiMid i _ ((mem_Q5_iff.mp q.2.1).1.trans (by norm_num)) _
        (by rcases q.2.2 with h1 | h2
            · exact Or.inr h1
            · exact Or.inl (by linarith))⟩).1
  else
    D.hiBelt3 (D.perm i) ⟨q.1,
      ⟨(mem_Q5_iff.mp q.2.1).1, (mem_Q5_iff.mp q.2.1).2.1, le_of_not_ge hz, (mem_Q5_iff.mp q.2.1).2.2.2⟩,
      q.2.2.resolve_right (by linarith)⟩

lemma innerTop_on_ModelH2 (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (i : ι)
    (q : B4Top) (hz : q.1.2.2 ≤ 1 / 3) :
    have hB2 : q.1 ∈ ModelBelt2 :=
      ⟨⟨(mem_Q5_iff.mp q.2.1).1, (mem_Q5_iff.mp q.2.1).2.1, (mem_Q5_iff.mp q.2.1).2.2.1, hz⟩,
        by rcases q.2.2 with h1 | h2
           · exact Or.inl h1
           · exact Or.inr (Or.inl h2)⟩
    have hExt : D.lo.belt2 i ⟨q.1, hB2⟩ ∈ ExtHiMid D.hi := by
      rw [← D.extBelt2_eq_belt2 i ⟨q.1, hB2⟩]
      exact D.extBelt2_mem_ExtHiMid i _ ((mem_Q5_iff.mp q.2.1).1.trans (by norm_num)) _
        (by rcases q.2.2 with h1 | h2
            · exact Or.inr h1
            · exact Or.inl (by linarith))
    D.innerTop i q = (D.flowHi ⟨D.lo.belt2 i ⟨q.1, hB2⟩, hExt⟩).1 := by
  intro _ _; dsimp only [innerTop]; rw [dite_eq_left hz]

lemma innerTop_on_ModelH3 (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (i : ι)
    (q : B4Top) (hz : 1 / 3 ≤ q.1.2.2) :
    have hB3 : q.1 ∈ ModelBelt3 :=
      ⟨⟨(mem_Q5_iff.mp q.2.1).1, (mem_Q5_iff.mp q.2.1).2.1, hz, (mem_Q5_iff.mp q.2.1).2.2.2⟩,
        q.2.2.resolve_right (by linarith)⟩
    D.innerTop i q = D.hiBelt3 (D.perm i) ⟨q.1, hB3⟩ := by
  intro hB3
  dsimp only [innerTop]
  by_cases hle : q.1.2.2 ≤ 1 / 3
  · rw [dite_eq_left hle]
    have hzeq : q.1.2.2 = 1 / 3 := le_antisymm hle hz
    have hA3 : q.1 ∈ ModelAttach3 := ⟨hB3.1, Or.inr (Or.inl hzeq)⟩
    have hB2 : q.1 ∈ ModelBelt2 :=
      ⟨⟨(mem_Q5_iff.mp q.2.1).1, (mem_Q5_iff.mp q.2.1).2.1, (mem_Q5_iff.mp q.2.1).2.2.1, hle⟩,
        by rcases q.2.2 with h1 | h2
           · exact Or.inl h1
           · exact Or.inr (Or.inl h2)⟩
    have hcap : D.lo.belt2 i ⟨q.1, hB2⟩ = (D.hi.attach3 (D.perm i) ⟨q.1, hA3⟩).1 :=
      (D.aligned_cap_eq i q.1 hB2 hA3 hzeq).symm
    have hExt : (D.hi.attach3 (D.perm i) ⟨q.1, hA3⟩).1 ∈ ExtHiMid D.hi := by
      rw [← D.extAttach3_eq_attach3 (D.perm i) ⟨q.1, hA3⟩]
      exact D.extAttach3_mem_ExtHiMid (D.perm i) _ _ (le_of_eq hB3.2.symm)
    have hsub : ∀ hmem, (⟨D.lo.belt2 i ⟨q.1, hB2⟩, hmem⟩ : ExtHiMid D.hi) =
        ⟨(D.hi.attach3 (D.perm i) ⟨q.1, hA3⟩).1, hExt⟩ := fun _ => Subtype.ext hcap
    rw [hsub]
    exact D.flowHi_attach3 (D.perm i) ⟨q.1, hA3⟩ hB3 hExt
  · rw [dite_eq_right hle]

lemma continuous_innerTop (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (i : ι) :
    Continuous (D.innerTop i) := by
  let S₁ : Set B4Top := {q | q.1.2.2 ≤ 1 / 3}
  let S₂ : Set B4Top := {q | 1 / 3 ≤ q.1.2.2}
  have hz_cont : Continuous (fun q : B4Top => q.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have hc1 : ContinuousOn (D.innerTop i) S₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : S₁.domRestrict (D.innerTop i) = fun q : S₁ =>
        (D.flowHi ⟨D.lo.belt2 i ⟨q.1.1,
          ⟨(mem_Q5_iff.mp q.1.2.1).1, (mem_Q5_iff.mp q.1.2.1).2.1, (mem_Q5_iff.mp q.1.2.1).2.2.1, q.2⟩,
          by rcases q.1.2.2 with h1 | h2
             · exact Or.inl h1
             · exact Or.inr (Or.inl h2)⟩, by
          rw [← D.extBelt2_eq_belt2 i]
          exact D.extBelt2_mem_ExtHiMid i _ ((mem_Q5_iff.mp q.1.2.1).1.trans (by norm_num)) _
            (by rcases q.1.2.2 with h1 | h2
                · exact Or.inr h1
                · exact Or.inl (by linarith))⟩).1 := by
      funext q; change D.innerTop i q.1 = _; exact D.innerTop_on_ModelH2 i q.1 q.2
    rw [hfun]
    exact continuous_subtype_val.comp (D.flowHi.continuous.comp
      (((D.lo.continuous_belt2 i).comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _))
  have hc2 : ContinuousOn (D.innerTop i) S₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : S₂.domRestrict (D.innerTop i) = fun q : S₂ =>
        D.hiBelt3 (D.perm i) ⟨q.1.1,
          ⟨(mem_Q5_iff.mp q.1.2.1).1, (mem_Q5_iff.mp q.1.2.1).2.1, q.2, (mem_Q5_iff.mp q.1.2.1).2.2.2⟩,
          q.1.2.2.resolve_right (by linarith [show (1 / 3 : ℝ) ≤ q.1.1.2.2 from q.2])⟩ := by
      funext q; change D.innerTop i q.1 = _; exact D.innerTop_on_ModelH3 i q.1 q.2
    rw [hfun]
    exact (D.continuous_hiBelt3 (D.perm i)).comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  exact continuousOn_univ.mp
    ((hc1.union_of_isClosed hc2 (isClosed_le hz_cont continuous_const)
      (isClosed_le continuous_const hz_cont)).mono fun q _ => le_total q.1.2.2 (1 / 3))

/-- Helper for the cross-case `q₁.z ≤ 1/3 < q₂.z` in `innerTop_eq_iff`. -/
private lemma innerTop_eq_cross_absurd (D : Aligned23HandleData W M₀ M_mid M₁ ι κ)
    {i k : ι} {q₁ q₂ : B4Top} (h1 : q₁.1.2.2 ≤ 1 / 3) (h2 : ¬ q₂.1.2.2 ≤ 1 / 3)
    (hEq : D.innerTop i q₁ = D.innerTop k q₂) : False := by
  have hgt2 : 1 / 3 < q₂.1.2.2 := lt_of_not_ge h2
  have hExt1 : D.innerTop i q₁ ∈ ExtHiM1 D.hiBelt3 := by
    rw [D.innerTop_on_ModelH2 i q₁ h1]; exact (D.flowHi _).2
  have hA3₂ : q₂.1 ∈ ModelAttach3 := by
    by_contra hNotA3
    have hB3₂ : q₂.1 ∈ ModelBelt3 :=
      ⟨⟨(mem_Q5_iff.mp q₂.2.1).1, (mem_Q5_iff.mp q₂.2.1).2.1, hgt2.le, (mem_Q5_iff.mp q₂.2.1).2.2.2⟩,
        q₂.2.2.resolve_right (by linarith)⟩
    have hNotExt : D.innerTop k q₂ ∉ ExtHiM1 D.hiBelt3 := fun hIn => by
      rw [D.innerTop_on_ModelH3 k q₂ hgt2.le] at hIn
      exact hIn (mem_iUnion.mpr ⟨D.perm k, ⟨q₂.1, hB3₂⟩, hNotA3, rfl⟩)
    exact hNotExt (hEq ▸ hExt1)
  have hB3₂ : q₂.1 ∈ ModelBelt3 := ⟨hA3₂.1, q₂.2.2.resolve_right (by linarith)⟩
  have hExt₂ : (D.hi.attach3 (D.perm k) ⟨q₂.1, hA3₂⟩).1 ∈ ExtHiMid D.hi := by
    rw [← D.extAttach3_eq_attach3 (D.perm k) ⟨q₂.1, hA3₂⟩]
    exact D.extAttach3_mem_ExtHiMid (D.perm k) _ _ (le_of_eq hB3₂.2.symm)
  rw [D.innerTop_on_ModelH2 i q₁ h1, D.innerTop_on_ModelH3 k q₂ hgt2.le,
    ← D.flowHi_attach3 (D.perm k) ⟨q₂.1, hA3₂⟩ hB3₂ hExt₂] at hEq
  have hmid := congrArg (fun x : ExtHiMid D.hi => x.1) (D.flowHi.injective (Subtype.ext hEq))
  dsimp only at hmid
  have hB2₁ : q₁.1 ∈ ModelBelt2 :=
    ⟨⟨(mem_Q5_iff.mp q₁.2.1).1, (mem_Q5_iff.mp q₁.2.1).2.1, (mem_Q5_iff.mp q₁.2.1).2.2.1, h1⟩,
      by rcases q₁.2.2 with ha | hb
         · exact Or.inl ha
         · exact Or.inr (Or.inl hb)⟩
  set x₁ : Cube2R2 := ⟨q₁.1.1, hB2₁.1.1.trans (by norm_num)⟩
  set s₁ : S2Belt := ⟨(q₁.1.2.1, q₁.1.2.2), hB2₁.1.2.1, hB2₁.1.2.2.1, hB2₁.1.2.2.2, hB2₁.2⟩
  set p₂ : S2Att3 := ⟨(q₂.1.1, q₂.1.2.2), hA3₂.1.1, hA3₂.1.2.2.1, hA3₂.1.2.2.2, hA3₂.2⟩
  set y₂ : Cube2R2 := ⟨q₂.1.2.1, hA3₂.1.2.1.trans (by norm_num)⟩
  have hmid' : D.extAttach3 (D.perm k) (p₂, y₂) = D.extBelt2 i (x₁, s₁) := by
    rw [D.extAttach3_eq_attach3 (D.perm k) ⟨q₂.1, hA3₂⟩, D.extBelt2_eq_belt2 i ⟨q₁.1, hB2₁⟩]
    exact hmid.symm
  obtain ⟨hki, hpzc⟩ := D.aligned_master_disj i k p₂ y₂ (hB3₂.1.2.1.trans (by norm_num)) x₁ s₁
    (hB2₁.1.1.trans (by norm_num)) hmid'
  subst hki
  obtain ⟨x', _, hform, _, hgt⟩ := D.aligned_le_zc_formula k p₂ hpzc y₂ (hB3₂.1.2.1.trans (by norm_num))
  rw [hform] at hmid'
  have hxEq : x'.1 = q₁.1.1 := congrArg (fun x : Cube2R2 => x.1) (congrArg Prod.fst (D.injective_extBelt2 k hmid'))
  have hgt_x := (hgt hgt2).1
  rw [hxEq] at hgt_x
  linarith [hB2₁.1.1]

/-- Simultaneous injectivity AND pairwise disjointness of `innerTop`. -/
lemma innerTop_eq_iff (D : Aligned23HandleData W M₀ M_mid M₁ ι κ)
    {i k : ι} {q₁ q₂ : B4Top} (hEq : D.innerTop i q₁ = D.innerTop k q₂) :
    i = k ∧ q₁ = q₂ := by
  by_cases h1 : q₁.1.2.2 ≤ 1 / 3 <;> by_cases h2 : q₂.1.2.2 ≤ 1 / 3
  · rw [D.innerTop_on_ModelH2 i q₁ h1, D.innerTop_on_ModelH2 k q₂ h2] at hEq
    have hmid := congrArg (fun x : ExtHiMid D.hi => x.1) (D.flowHi.injective (Subtype.ext hEq))
    dsimp only at hmid
    rw [← D.extBelt2_eq_belt2 i, ← D.extBelt2_eq_belt2 k] at hmid
    have hik : i = k := by
      by_contra hne
      exact Set.disjoint_left.mp (D.disjoint_extBelt2 hne) ⟨_, rfl⟩ ⟨_, hmid.symm⟩
    subst hik
    have hp := D.injective_extBelt2 i hmid
    exact ⟨rfl, Subtype.ext (Prod.ext (congrArg (fun x : Cube2R2 => x.1) (congrArg Prod.fst hp))
      (congrArg (fun s : S2Belt => s.1) (congrArg Prod.snd hp)))⟩
  · exact False.elim (D.innerTop_eq_cross_absurd h1 h2 hEq)
  · exact False.elim (D.innerTop_eq_cross_absurd h2 h1 hEq.symm)
  · rw [D.innerTop_on_ModelH3 i q₁ (le_of_not_ge h1), D.innerTop_on_ModelH3 k q₂ (le_of_not_ge h2)] at hEq
    have hik : i = k := by
      by_contra hne
      have hne' : D.perm i ≠ D.perm k := fun h => hne (D.perm.injective h)
      exact Set.disjoint_left.mp (D.disjoint_hiBelt3 hne') ⟨_, rfl⟩ ⟨_, hEq.symm⟩
    subst hik
    exact ⟨rfl, Subtype.ext (congrArg (fun r : ModelBelt3 => r.1) (D.injective_hiBelt3 (D.perm i) hEq))⟩

lemma injective_innerTop (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (i : ι) :
    Function.Injective (D.innerTop i) := fun _ _ h => (D.innerTop_eq_iff h).2

lemma disjoint_innerTop (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) :
    Pairwise (Disjoint on fun i => Set.range (D.innerTop i)) := fun _ _ hne =>
  Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ => hne (D.innerTop_eq_iff (h1.trans h2.symm)).1

lemma locallyFinite_innerTop (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) :
    LocallyFinite (fun i => Set.range (D.innerTop i)) := by
  intro m₁
  obtain ⟨U₁, hU₁, hfin₁⟩ := D.locallyFinite_hiBelt3 m₁
  have hfin₁' : {i : ι | (Set.range (D.hiBelt3 (D.perm i)) ∩ U₁).Nonempty}.Finite := by
    have hEq : {i : ι | (Set.range (D.hiBelt3 (D.perm i)) ∩ U₁).Nonempty} =
        D.perm ⁻¹' {j : κ | (Set.range (D.hiBelt3 j) ∩ U₁).Nonempty} := rfl
    rw [hEq]; exact hfin₁.preimage D.perm.injective.injOn
  by_cases hExt : m₁ ∈ ExtHiM1 D.hiBelt3
  · set m_mid := (D.flowHi.symm ⟨m₁, hExt⟩).1
    obtain ⟨V, hV, hfinV⟩ := D.locallyFinite_extBelt2 m_mid
    have hdom_sub : D.flowHi.symm ⁻¹' ((Subtype.val : ExtHiMid D.hi → M_mid) ⁻¹' V) ∈
        𝓝 (⟨m₁, hExt⟩ : ExtHiM1 D.hiBelt3) :=
      D.flowHi.symm.continuous.continuousAt.preimage_mem_nhds
        (continuous_subtype_val.continuousAt.preimage_mem_nhds hV)
    rw [nhds_induced] at hdom_sub
    rcases hdom_sub with ⟨U₂, hU₂, hU₂sub⟩
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, (hfin₁'.union hfinV).subset fun i ⟨x, ⟨q, hqx⟩, hxU₁, hxU₂⟩ => ?_⟩
    by_cases hz : q.1.2.2 ≤ 1 / 3
    · have hxExt : x ∈ ExtHiM1 D.hiBelt3 := by
        rw [← hqx, D.innerTop_on_ModelH2 i q hz]; exact (D.flowHi _).2
      have hmid_mem : (D.flowHi.symm ⟨x, hxExt⟩).1 ∈ V := hU₂sub (show x ∈ U₂ from hxU₂)
      have hsub : (⟨x, hxExt⟩ : ExtHiM1 D.hiBelt3) = D.flowHi _ :=
        Subtype.ext (hqx.symm.trans (D.innerTop_on_ModelH2 i q hz))
      have hfl : (D.flowHi.symm ⟨x, hxExt⟩).1 ∈ Set.range (D.extBelt2 i) := by
        rw [hsub, D.flowHi.symm_apply_apply]; dsimp only
        rw [← D.extBelt2_eq_belt2 i]; exact ⟨_, rfl⟩
      exact Or.inr ⟨(D.flowHi.symm ⟨x, hxExt⟩).1, hfl, hmid_mem⟩
    · rw [D.innerTop_on_ModelH3 i q (le_of_not_ge hz)] at hqx
      exact Or.inl ⟨x, ⟨_, hqx⟩, hxU₁⟩
  · -- `m₁ ∉ ExtHiM1`, so `m₁ ∈ hiBelt3 j₀ '' (ModelBelt3 \ ModelAttach3)` which is open!
    rw [ExtHiM1, Set.mem_compl_iff, not_not] at hExt
    rcases mem_iUnion.mp hExt with ⟨j₀, q₀, hNotA3, hqm⟩
    set i₀ := D.perm.symm j₀
    have hTop₀ : q₀.1 ∈ B4Top :=
      ⟨mem_Q5_iff.mpr ⟨q₀.2.1.1, q₀.2.1.2.1, by linarith [q₀.2.1.2.2.1], q₀.2.1.2.2.2⟩, Or.inl q₀.2.2⟩
    have hNotAtt₀ : q₀.1 ∉ B4Att := fun hAtt => hNotA3 ⟨q₀.2.1, by
      rcases hAtt.2 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inr h2)⟩
    have hgTop_bdry : ∀ q : B4Top, supNorm4 (gTopAligned q).1 = 1 ↔ q.1 ∈ B4Att := fun q => by
      constructor
      · intro h1
        set q' := gAttHomeo.symm (gTopAligned q)
        have hhalf : supNorm4 (gOuterAttHomeo ⟨q'.1, B4Att_subset_OuterB4Att q'.2⟩).1 = 1 / 2 := by
          rw [gOuterAttHomeo_on_B4Att q'.2]
          change supNorm4 ((1 / 2 : ℝ) • (gAttHomeo q').1) = 1 / 2
          rw [gAttHomeo.apply_symm_apply, supNorm4_smul (by norm_num : (0 : ℝ) ≤ 1 / 2), h1]; norm_num
        obtain ⟨hAtt', hTop'⟩ := (gOuterAttHomeo_eq_half_iff ⟨q'.1, B4Att_subset_OuterB4Att q'.2⟩).mp hhalf
        have hEqTop : gTopAligned ⟨q'.1, hTop'⟩ = gTopAligned q := by
          apply Subtype.ext
          rw [gTopAligned_eq_gAtt_on_inter hAtt' hTop']
          exact congrArg (fun w : Q4 => w.1) (gAttHomeo.apply_symm_apply (gTopAligned q))
        have hqq' : (⟨q'.1, hTop'⟩ : B4Top) = q := gTopAligned.injective hEqTop
        exact hqq' ▸ hAtt'
      · intro hAtt
        rw [gTopAligned_eq_gAtt_on_inter hAtt q.2]
        exact gAttFun_mem_Q4Bdry_of_inter hAtt q.2
    have hopen_int : IsOpen (D.innerTop i₀ '' {q : B4Top | q.1 ∉ B4Att}) := by
      have hEq : D.innerTop i₀ '' {q : B4Top | q.1 ∉ B4Att} =
          (D.innerTop i₀ ∘ gTopAligned.symm) '' {w : Q4 | w.1 ∈ Q4Int} := by
        ext x; constructor
        · rintro ⟨q, hNotAtt, rfl⟩
          refine ⟨gTopAligned q, ?_, by simp⟩
          change supNorm4 (gTopAligned q).1 < 1
          exact lt_of_le_of_ne (gTopAligned q).2 fun h1 => hNotAtt ((hgTop_bdry q).mp h1)
        · rintro ⟨w, hw, rfl⟩
          refine ⟨gTopAligned.symm w, fun hAtt => ?_, rfl⟩
          have h1 := (hgTop_bdry (gTopAligned.symm w)).mpr hAtt
          rw [gTopAligned.apply_symm_apply] at h1
          exact (ne_of_lt (show supNorm4 w.1 < 1 from hw)) h1
      rw [hEq]
      exact isOpen_image_Q4Int_4d (D.innerTop i₀ ∘ gTopAligned.symm)
        ((D.continuous_innerTop i₀).comp gTopAligned.symm.continuous)
        ((D.injective_innerTop i₀).comp gTopAligned.symm.injective)
    have hm₁_mem : m₁ ∈ D.innerTop i₀ '' {q : B4Top | q.1 ∉ B4Att} := by
      refine ⟨⟨q₀.1, hTop₀⟩, hNotAtt₀, ?_⟩
      rw [D.innerTop_on_ModelH3 i₀ ⟨q₀.1, hTop₀⟩ q₀.2.1.2.2.1]
      have hperm : D.perm i₀ = j₀ := D.perm.apply_symm_apply j₀
      simpa [i₀] using hqm
    refine ⟨D.innerTop i₀ '' {q : B4Top | q.1 ∉ B4Att}, hopen_int.mem_nhds hm₁_mem,
      (Set.finite_singleton i₀).subset fun i ⟨x, hx1, ⟨q', _, hx2⟩⟩ => ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (D.disjoint_innerTop hne) hx1 ⟨q', hx2⟩

lemma gTopAligned_mem_Q4Int_iff (q : B4Top) :
    (gTopAligned q).1 ∈ Q4Int ↔ q.1 ∉ B4Att := by
  have hbdry : supNorm4 (gTopAligned q).1 = 1 ↔ q.1 ∈ B4Att := by
    constructor
    · intro h1
      set q' := gAttHomeo.symm (gTopAligned q)
      have hhalf : supNorm4 (gOuterAttHomeo ⟨q'.1, B4Att_subset_OuterB4Att q'.2⟩).1 = 1 / 2 := by
        rw [gOuterAttHomeo_on_B4Att q'.2]
        change supNorm4 ((1 / 2 : ℝ) • (gAttHomeo q').1) = 1 / 2
        rw [gAttHomeo.apply_symm_apply, supNorm4_smul (by norm_num : (0 : ℝ) ≤ 1 / 2), h1]; norm_num
      obtain ⟨hAtt', hTop'⟩ := (gOuterAttHomeo_eq_half_iff ⟨q'.1, B4Att_subset_OuterB4Att q'.2⟩).mp hhalf
      have hEqTop : gTopAligned ⟨q'.1, hTop'⟩ = gTopAligned q := by
        apply Subtype.ext
        rw [gTopAligned_eq_gAtt_on_inter hAtt' hTop']
        exact congrArg (fun w : Q4 => w.1) (gAttHomeo.apply_symm_apply (gTopAligned q))
      exact (gTopAligned.injective hEqTop) ▸ hAtt'
    · intro hAtt
      rw [gTopAligned_eq_gAtt_on_inter hAtt q.2]
      exact gAttFun_mem_Q4Bdry_of_inter hAtt q.2
  change supNorm4 (gTopAligned q).1 < 1 ↔ q.1 ∉ B4Att
  constructor
  · intro hlt hAtt; exact (ne_of_lt hlt) (hbdry.mpr hAtt)
  · intro hNot; exact lt_of_le_of_ne (gTopAligned q).2 fun h1 => hNot (hbdry.mp h1)

/-- Exterior half-domain on `M₀`: `m ∈ ExtHalfM0 ↔ m ∈ ExtLoM0 ∧ (flowLo m).1 ∈ ExtHiMid`. -/
lemma mem_ExtHalfM0_iff (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (m : M₀) :
    m ∈ ((⋃ i, D.outerAtt i '' {q : OuterB4Att | q.1 ∈ B4Att ∧ q.1 ∉ B4Top})ᶜ : Set M₀) ↔
      ∃ hm : m ∈ ExtLoM0 D.lo, (D.flowLo ⟨m, hm⟩).1 ∈ ExtHiMid D.hi := by
  constructor
  · intro hm_compl
    have hm_lo : m ∈ ExtLoM0 D.lo := by
      intro hIn
      rcases mem_iUnion.mp hIn with ⟨i, q, hNotB2, hqm⟩
      have hAtt : q.1 ∈ B4Att :=
        ⟨mem_Q5_iff.mpr ⟨q.2.1.1, q.2.1.2.1, q.2.1.2.2.1, by linarith [q.2.1.2.2.2]⟩, Or.inl q.2.2⟩
      have hNotTop : q.1 ∉ B4Top := fun hTop => hNotB2 ⟨q.2.1, by
        rcases hTop.2 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)⟩
      exact hm_compl (mem_iUnion.mpr ⟨i, ⟨q.1, B4Att_subset_OuterB4Att hAtt⟩, ⟨hAtt, hNotTop⟩,
        (D.outerAtt_on_ModelA2 i q hAtt).trans hqm⟩)
    refine ⟨hm_lo, fun hInHi => ?_⟩
    rcases mem_iUnion.mp hInHi with ⟨j, q, hylt, hqm⟩
    set i := D.perm.symm j
    have hperm : D.perm i = j := D.perm.apply_symm_apply j
    -- Can `q.1 ∈ ModelAttach3 \ B4Att`? That would force `z = 1/3 ∧ supNorm x < 1`, placing `q` in `int(Lo.belt2 i)`!
    have hAtt : q.1 ∈ B4Att := by
      refine ⟨mem_Q5_iff.mpr ⟨q.2.1.1, q.2.1.2.1, by linarith [q.2.1.2.2.1], q.2.1.2.2.2⟩, ?_⟩
      rcases q.2.2 with h1 | h2 | h3
      · exact Or.inl h1
      · by_cases hx1 : supNorm q.1.1 = 1
        · exact Or.inl hx1
        · exfalso
          have hB2 : q.1 ∈ ModelBelt2 :=
            ⟨⟨q.2.1.1, q.2.1.2.1, by linarith [q.2.1.2.2.1], by linarith⟩, Or.inr (Or.inr h2)⟩
          have hNotA2 : q.1 ∉ ModelA2 := fun hA2 => hx1 hA2.2
          have hcap : (D.hi.attach3 j q).1 = D.lo.belt2 i ⟨q.1, hB2⟩ := by
            rw [← hperm]; exact D.aligned_cap_eq i q.1 hB2 q.2 h2
          exact (D.flowLo ⟨m, hm_lo⟩).2 (mem_iUnion.mpr ⟨i, ⟨q.1, hB2⟩, hNotA2, hcap.symm.trans hqm⟩)
      · exact Or.inr h3
    have hylt' : supNorm q.1.2.1 < 1 := hylt
    have hNotTop : q.1 ∉ B4Top := fun hTop => by
      rcases hTop.2 with h1 | h2
      · linarith
      · linarith [q.2.1.2.2.1]
    have hEq_outer : D.outerAtt i ⟨q.1, B4Att_subset_OuterB4Att hAtt⟩ = m := by
      rw [D.outerAtt_on_ModelA3 i ⟨q.1, B4Att_subset_OuterB4Att hAtt⟩ hAtt q.2.1.2.2.1]
      dsimp only
      have hqm' : (D.hi.attach3 (D.perm i) q).1 = (D.flowLo ⟨m, hm_lo⟩).1 := by
        rw [hperm]; exact hqm
      have hsub : ∀ hA3' hmem, (⟨(D.hi.attach3 (D.perm i) ⟨q.1, hA3'⟩).1, hmem⟩ : ExtLoMid D.lo) = D.flowLo ⟨m, hm_lo⟩ :=
        fun hA3' _ => Subtype.ext ((congrArg (fun r : ModelAttach3 => (D.hi.attach3 (D.perm i) r).1)
          (Subtype.ext rfl : (⟨q.1, hA3'⟩ : ModelAttach3) = q)).trans hqm')
      exact (congrArg (fun x : ExtLoMid D.lo => (D.flowLo.symm x).1) (hsub _ _)).trans
        (congrArg (fun x : ExtLoM0 D.lo => x.1) (D.flowLo.symm_apply_apply ⟨m, hm_lo⟩))
    exact hm_compl (mem_iUnion.mpr ⟨i, ⟨q.1, B4Att_subset_OuterB4Att hAtt⟩, ⟨hAtt, hNotTop⟩, hEq_outer⟩)
  · rintro ⟨hm_lo, hm_hi⟩ hIn
    rcases mem_iUnion.mp hIn with ⟨i, q, ⟨hAtt, hNotTop⟩, hqm⟩
    have hylt : supNorm q.1.2.1 < 1 :=
      lt_of_le_of_ne (mem_Q5_iff.mp hAtt.1).2.1 fun h1 => hNotTop ⟨hAtt.1, Or.inl h1⟩
    have hzgt : -1 < q.1.2.2 :=
      lt_of_le_of_ne (mem_Q5_iff.mp hAtt.1).2.2.1 fun h1 => hNotTop ⟨hAtt.1, Or.inr h1.symm⟩
    by_cases hz : q.1.2.2 < 1 / 3
    · have hA2 : q.1 ∈ ModelA2 :=
        ⟨⟨(mem_Q5_iff.mp hAtt.1).1, (mem_Q5_iff.mp hAtt.1).2.1, (mem_Q5_iff.mp hAtt.1).2.2.1, hz.le⟩,
          hAtt.2.resolve_right (by linarith)⟩
      have hNotB2 : q.1 ∉ ModelBelt2 := fun hB2 => by rcases hB2.2 with h1 | h2 | h3 <;> linarith
      have hqEq : q = ⟨q.1, B4Att_subset_OuterB4Att hAtt⟩ := Subtype.ext rfl
      have ho : D.outerAtt i q = (D.lo.attach2 i ⟨q.1, hA2⟩).1 :=
        (congrArg (D.outerAtt i) hqEq).trans (D.outerAtt_on_ModelA2 i ⟨q.1, hA2⟩ hAtt)
      rw [ho] at hqm
      exact hm_lo (mem_iUnion.mpr ⟨i, ⟨q.1, hA2⟩, hNotB2, hqm⟩)
    · have hzge : 1 / 3 ≤ q.1.2.2 := le_of_not_gt hz
      have hA3 : q.1 ∈ ModelAttach3 :=
        ⟨⟨(mem_Q5_iff.mp hAtt.1).1, (mem_Q5_iff.mp hAtt.1).2.1, hzge, (mem_Q5_iff.mp hAtt.1).2.2.2⟩,
          by rcases hAtt.2 with h1 | h2
             · exact Or.inl h1
             · exact Or.inr (Or.inr h2)⟩
      have hfl : (D.flowLo ⟨m, hm_lo⟩).1 = (D.hi.attach3 (D.perm i) ⟨q.1, hA3⟩).1 := by
        have h1 := D.outerAtt_on_ModelA3 i q hAtt hzge
        have hsub : (⟨m, hm_lo⟩ : ExtLoM0 D.lo) = D.flowLo.symm _ := Subtype.ext (hqm.symm.trans h1)
        rw [hsub, D.flowLo.apply_symm_apply]
      exact hm_hi (mem_iUnion.mpr ⟨D.perm i, ⟨q.1, hA3⟩, hylt, hfl.symm⟩)

/-- Exterior half-codomain on `M₁`: `m₁ ∈ ExtHalfM1 ↔ m₁ ∈ ExtHiM1 ∧ (flowHi.symm m₁).1 ∈ ExtLoMid`. -/
lemma mem_ExtHalfM1_iff (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (m₁ : M₁) :
    m₁ ∈ ((⋃ i, D.innerTop i '' {q : B4Top | q.1 ∉ B4Att})ᶜ : Set M₁) ↔
      ∃ hm₁ : m₁ ∈ ExtHiM1 D.hiBelt3, (D.flowHi.symm ⟨m₁, hm₁⟩).1 ∈ ExtLoMid D.lo := by
  constructor
  · intro hm_compl
    have hm_hi : m₁ ∈ ExtHiM1 D.hiBelt3 := by
      intro hIn
      rcases mem_iUnion.mp hIn with ⟨j, q, hNotA3, hqm⟩
      set i := D.perm.symm j
      have hperm : D.perm i = j := D.perm.apply_symm_apply j
      have hTop : q.1 ∈ B4Top :=
        ⟨mem_Q5_iff.mpr ⟨q.2.1.1, q.2.1.2.1, by linarith [q.2.1.2.2.1], q.2.1.2.2.2⟩, Or.inl q.2.2⟩
      have hNotAtt : q.1 ∉ B4Att := fun hAtt => hNotA3 ⟨q.2.1, by
        rcases hAtt.2 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)⟩
      refine hm_compl (mem_iUnion.mpr ⟨i, ⟨q.1, hTop⟩, hNotAtt, ?_⟩)
      rw [D.innerTop_on_ModelH3 i ⟨q.1, hTop⟩ q.2.1.2.2.1]
      simpa [hperm] using hqm
    refine ⟨hm_hi, fun hInLo => ?_⟩
    rcases mem_iUnion.mp hInLo with ⟨i, q, hNotA2, hqm⟩
    have hTop : q.1 ∈ B4Top := by
      refine ⟨mem_Q5_iff.mpr ⟨q.2.1.1, q.2.1.2.1, q.2.1.2.2.1, by linarith [q.2.1.2.2.2]⟩, ?_⟩
      rcases q.2.2 with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr h2
      · by_cases hy1 : supNorm q.1.2.1 = 1
        · exact Or.inl hy1
        · exfalso
          have hylt : supNorm q.1.2.1 < 1 := lt_of_le_of_ne q.2.1.2.1 hy1
          have hA3 : q.1 ∈ ModelAttach3 :=
            ⟨⟨q.2.1.1, q.2.1.2.1, by linarith, by linarith⟩, Or.inr (Or.inl h3)⟩
          have hcap : (D.hi.attach3 (D.perm i) ⟨q.1, hA3⟩).1 = D.lo.belt2 i q :=
            D.aligned_cap_eq i q.1 q.2 hA3 h3
          exact (D.flowHi.symm ⟨m₁, hm_hi⟩).2 (mem_iUnion.mpr ⟨D.perm i, ⟨q.1, hA3⟩, hylt, hcap.trans hqm⟩)
    have hNotAtt : q.1 ∉ B4Att := fun hAtt => by
      rcases hAtt.2 with h1 | h2
      · exact hNotA2 ⟨q.2.1, h1⟩
      · linarith [q.2.1.2.2.2]
    have hEq_in : D.innerTop i ⟨q.1, hTop⟩ = m₁ := by
      rw [D.innerTop_on_ModelH2 i ⟨q.1, hTop⟩ q.2.1.2.2.2]
      dsimp only
      have hsub : ∀ hB2' hmem, (⟨D.lo.belt2 i ⟨q.1, hB2'⟩, hmem⟩ : ExtHiMid D.hi) = D.flowHi.symm ⟨m₁, hm_hi⟩ :=
        fun hB2' _ => Subtype.ext ((congrArg (D.lo.belt2 i) (Subtype.ext rfl : (⟨q.1, hB2'⟩ : ModelBelt2) = q)).trans hqm)
      exact (congrArg (fun x : ExtHiMid D.hi => (D.flowHi x).1) (hsub _ _)).trans
        (congrArg (fun x : ExtHiM1 D.hiBelt3 => x.1) (D.flowHi.apply_symm_apply ⟨m₁, hm_hi⟩))
    exact hm_compl (mem_iUnion.mpr ⟨i, ⟨q.1, hTop⟩, hNotAtt, hEq_in⟩)
  · rintro ⟨hm_hi, hm_lo⟩ hIn
    rcases mem_iUnion.mp hIn with ⟨i, q, hNotAtt, hqm⟩
    have hxlt : supNorm q.1.1 < 1 :=
      lt_of_le_of_ne (mem_Q5_iff.mp q.2.1).1 fun h1 => hNotAtt ⟨q.2.1, Or.inl h1⟩
    have hzlt : q.1.2.2 < 1 :=
      lt_of_le_of_ne (mem_Q5_iff.mp q.2.1).2.2.2 fun h1 => hNotAtt ⟨q.2.1, Or.inr h1⟩
    by_cases hz : q.1.2.2 ≤ 1 / 3
    · have hB2 : q.1 ∈ ModelBelt2 :=
        ⟨⟨(mem_Q5_iff.mp q.2.1).1, (mem_Q5_iff.mp q.2.1).2.1, (mem_Q5_iff.mp q.2.1).2.2.1, hz⟩,
          by rcases q.2.2 with h1 | h2
             · exact Or.inl h1
             · exact Or.inr (Or.inl h2)⟩
      have hNotA2 : q.1 ∉ ModelA2 := fun hA2 => (ne_of_lt hxlt) hA2.2
      have hfl : (D.flowHi.symm ⟨m₁, hm_hi⟩).1 = D.lo.belt2 i ⟨q.1, hB2⟩ := by
        have h1 := D.innerTop_on_ModelH2 i q hz
        have hsub : (⟨m₁, hm_hi⟩ : ExtHiM1 D.hiBelt3) = D.flowHi _ := Subtype.ext (hqm.symm.trans h1)
        rw [hsub, D.flowHi.symm_apply_apply]
      exact hm_lo (mem_iUnion.mpr ⟨i, ⟨q.1, hB2⟩, hNotA2, hfl.symm⟩)
    · have hB3 : q.1 ∈ ModelBelt3 :=
        ⟨⟨(mem_Q5_iff.mp q.2.1).1, (mem_Q5_iff.mp q.2.1).2.1, le_of_not_ge hz, (mem_Q5_iff.mp q.2.1).2.2.2⟩,
          q.2.2.resolve_right (by linarith)⟩
      have hNotA3 : q.1 ∉ ModelAttach3 := fun hA3 => by rcases hA3.2 with h1 | h2 | h3 <;> linarith
      rw [D.innerTop_on_ModelH3 i q (le_of_not_ge hz)] at hqm
      exact hm_hi (mem_iUnion.mpr ⟨D.perm i, ⟨q.1, hB3⟩, hNotA3, hqm⟩)

/-- **Exterior Half-Homeomorphism `extHalfIso`** = `flowHi ∘ flowLo`! -/
def extHalfIso (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) :
    ((⋃ i, D.outerAtt i '' {q : OuterB4Att | q.1 ∈ B4Att ∧ q.1 ∉ B4Top})ᶜ : Set M₀) ≃ₜ
    ((⋃ i, D.innerTop i '' {q : B4Top | q.1 ∉ B4Att})ᶜ : Set M₁) where
  toFun m :=
    ⟨(D.flowHi ⟨(D.flowLo ⟨m.1, ((D.mem_ExtHalfM0_iff m.1).mp m.2).1⟩).1,
        ((D.mem_ExtHalfM0_iff m.1).mp m.2).2⟩).1,
      (D.mem_ExtHalfM1_iff _).mpr ⟨(D.flowHi _).2, by
        have hback := D.flowHi.symm_apply_apply
          ⟨(D.flowLo ⟨m.1, ((D.mem_ExtHalfM0_iff m.1).mp m.2).1⟩).1,
            ((D.mem_ExtHalfM0_iff m.1).mp m.2).2⟩
        rw [hback]; exact (D.flowLo ⟨m.1, ((D.mem_ExtHalfM0_iff m.1).mp m.2).1⟩).2⟩⟩
  invFun m₁ :=
    ⟨(D.flowLo.symm ⟨(D.flowHi.symm ⟨m₁.1, ((D.mem_ExtHalfM1_iff m₁.1).mp m₁.2).1⟩).1,
        ((D.mem_ExtHalfM1_iff m₁.1).mp m₁.2).2⟩).1,
      (D.mem_ExtHalfM0_iff _).mpr ⟨(D.flowLo.symm _).2, by
        have hback := D.flowLo.apply_symm_apply
          ⟨(D.flowHi.symm ⟨m₁.1, ((D.mem_ExtHalfM1_iff m₁.1).mp m₁.2).1⟩).1,
            ((D.mem_ExtHalfM1_iff m₁.1).mp m₁.2).2⟩
        rw [hback]; exact (D.flowHi.symm ⟨m₁.1, ((D.mem_ExtHalfM1_iff m₁.1).mp m₁.2).1⟩).2⟩⟩
  left_inv m := Subtype.ext <| by
    dsimp only
    have h1 := D.flowHi.symm_apply_apply
      ⟨(D.flowLo ⟨m.1, ((D.mem_ExtHalfM0_iff m.1).mp m.2).1⟩).1,
        ((D.mem_ExtHalfM0_iff m.1).mp m.2).2⟩
    have h2 : ∀ hmem, (⟨(D.flowHi.symm (D.flowHi ⟨(D.flowLo ⟨m.1, ((D.mem_ExtHalfM0_iff m.1).mp m.2).1⟩).1,
        ((D.mem_ExtHalfM0_iff m.1).mp m.2).2⟩)).1, hmem⟩ : ExtLoMid D.lo) =
        D.flowLo ⟨m.1, ((D.mem_ExtHalfM0_iff m.1).mp m.2).1⟩ := fun _ =>
      Subtype.ext (congrArg (fun x : ExtHiMid D.hi => x.1) h1)
    rw [h2, D.flowLo.symm_apply_apply]
  right_inv m₁ := Subtype.ext <| by
    dsimp only
    have h1 := D.flowLo.apply_symm_apply
      ⟨(D.flowHi.symm ⟨m₁.1, ((D.mem_ExtHalfM1_iff m₁.1).mp m₁.2).1⟩).1,
        ((D.mem_ExtHalfM1_iff m₁.1).mp m₁.2).2⟩
    have h2 : ∀ hmem, (⟨(D.flowLo (D.flowLo.symm ⟨(D.flowHi.symm ⟨m₁.1, ((D.mem_ExtHalfM1_iff m₁.1).mp m₁.2).1⟩).1,
        ((D.mem_ExtHalfM1_iff m₁.1).mp m₁.2).2⟩)).1, hmem⟩ : ExtHiMid D.hi) =
        D.flowHi.symm ⟨m₁.1, ((D.mem_ExtHalfM1_iff m₁.1).mp m₁.2).1⟩ := fun _ =>
      Subtype.ext (congrArg (fun x : ExtLoMid D.lo => x.1) h1)
    rw [h2, D.flowHi.apply_symm_apply]
  continuous_toFun :=
    (continuous_subtype_val.comp (D.flowHi.continuous.comp
      ((continuous_subtype_val.comp (D.flowLo.continuous.comp
        (continuous_subtype_val.subtype_mk fun m => ((D.mem_ExtHalfM0_iff m.1).mp m.2).1))).subtype_mk
        fun m => ((D.mem_ExtHalfM0_iff m.1).mp m.2).2))).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp (D.flowLo.symm.continuous.comp
      ((continuous_subtype_val.comp (D.flowHi.symm.continuous.comp
        (continuous_subtype_val.subtype_mk fun m₁ => ((D.mem_ExtHalfM1_iff m₁.1).mp m₁.2).1))).subtype_mk
        fun m₁ => ((D.mem_ExtHalfM1_iff m₁.1).mp m₁.2).2))).subtype_mk _

lemma extHalfIso_val (D : Aligned23HandleData W M₀ M_mid M₁ ι κ)
    (m : ((⋃ i, D.outerAtt i '' {q : OuterB4Att | q.1 ∈ B4Att ∧ q.1 ∉ B4Top})ᶜ : Set M₀))
    (h1 : m.1 ∈ ExtLoM0 D.lo) (h2 : (D.flowLo ⟨m.1, h1⟩).1 ∈ ExtHiMid D.hi) :
    (D.extHalfIso m).1 = (D.flowHi ⟨(D.flowLo ⟨m.1, h1⟩).1, h2⟩).1 := rfl

lemma extHalfIso_equator (D : Aligned23HandleData W M₀ M_mid M₁ ι κ)
    (i : ι) (q : P5) (hAtt : q ∈ B4Att) (hTop : q ∈ B4Top)
    (hm : D.outerAtt i ⟨q, B4Att_subset_OuterB4Att hAtt⟩ ∈
      ((⋃ k, D.outerAtt k '' {r : OuterB4Att | r.1 ∈ B4Att ∧ r.1 ∉ B4Top})ᶜ : Set M₀)) :
    (D.extHalfIso ⟨D.outerAtt i ⟨q, B4Att_subset_OuterB4Att hAtt⟩, hm⟩).1 = D.innerTop i ⟨q, hTop⟩ := by
  have hCol : (⟨q, B4Att_subset_OuterB4Att hAtt⟩ : OuterB4Att) ∈ OuterB4Collar :=
    (mem_OuterB4Collar_iff _).mpr (Or.inr hTop)
  have hOuter := D.outerAtt_on_OuterB4Collar i ⟨q, B4Att_subset_OuterB4Att hAtt⟩ hCol
  rw [outerCollarToEquator_on_equator q hAtt hTop hCol] at hOuter
  set h := (D.mem_ExtHalfM0_iff _).mp hm
  have hfl : (D.flowLo ⟨D.outerAtt i ⟨q, B4Att_subset_OuterB4Att hAtt⟩, h.1⟩).1 =
      D.colMid i (⟨q, ⟨hAtt, hTop⟩⟩, ⟨0, le_rfl, by norm_num⟩) := by
    have hsub : (⟨D.outerAtt i ⟨q, B4Att_subset_OuterB4Att hAtt⟩, h.1⟩ : ExtLoM0 D.lo) = D.flowLo.symm _ :=
      Subtype.ext hOuter
    rw [hsub, D.flowLo.apply_symm_apply]
  rw [D.extHalfIso_val ⟨D.outerAtt i ⟨q, B4Att_subset_OuterB4Att hAtt⟩, hm⟩ h.1 h.2]
  by_cases hz : q.2.2 ≤ 1 / 3
  · rw [D.innerTop_on_ModelH2 i ⟨q, hTop⟩ hz]
    congr 1; apply congrArg D.flowHi; apply Subtype.ext
    dsimp only; rw [hfl, D.colMid_zero_le i ⟨q, ⟨hAtt, hTop⟩⟩ hz]
  · rw [D.innerTop_on_ModelH3 i ⟨q, hTop⟩ (le_of_not_ge hz)]
    have hA3 : q ∈ ModelAttach3 :=
      ⟨⟨(mem_Q5_iff.mp hAtt.1).1, (mem_Q5_iff.mp hAtt.1).2.1, le_of_not_ge hz, (mem_Q5_iff.mp hAtt.1).2.2.2⟩,
        by rcases hAtt.2 with h1 | h2
           · exact Or.inl h1
           · exact Or.inr (Or.inr h2)⟩
    have hB3 : q ∈ ModelBelt3 := ⟨hA3.1, hTop.2.resolve_right (by linarith)⟩
    have hExt : (D.hi.attach3 (D.perm i) ⟨q, hA3⟩).1 ∈ ExtHiMid D.hi := by
      rw [← D.extAttach3_eq_attach3 (D.perm i) ⟨q, hA3⟩]
      exact D.extAttach3_mem_ExtHiMid (D.perm i) _ _ (le_of_eq hB3.2.symm)
    have hsub : (⟨(D.flowLo ⟨_, h.1⟩).1, h.2⟩ : ExtHiMid D.hi) = ⟨(D.hi.attach3 (D.perm i) ⟨q, hA3⟩).1, hExt⟩ :=
      Subtype.ext (hfl.trans (D.colMid_zero_ge i ⟨q, ⟨hAtt, hTop⟩⟩ (le_of_not_ge hz)))
    rw [hsub]
    exact D.flowHi_attach3 (D.perm i) ⟨q, hA3⟩ hB3 hExt

/-- **4D Openness of the Glued Top 4-Ball Interior `isOpen_B1_int`** via `isOpen_image_Q4Int_4d`! -/
lemma isOpen_B1_int (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) (i : ι) :
    IsOpen (D.innerTop i '' {q : B4Top | q.1 ∉ B4Att} ∪
      (Subtype.val : ((⋃ k, D.innerTop k '' {q : B4Top | q.1 ∉ B4Att})ᶜ : Set M₁) → M₁) ''
        (D.extHalfIso '' {m : ((⋃ k, D.outerAtt k '' {q : OuterB4Att | q.1 ∈ B4Att ∧ q.1 ∉ B4Top})ᶜ : Set M₀) |
          ∃ q : OuterB4Att, q.1 ∈ OuterB4AttInt ∧ D.outerAtt i q = m.1})) := by
  -- Build a single continuous injective map `f₁ : Q4 → M₁` whose image of `Q4Int` is literally the RHS!
  have hmem_ext0 : ∀ (w : Q4), 1 / 2 ≤ supNorm4 w.1 →
      D.outerAtt i (gOuterAttHomeo.symm w) ∈
        ((⋃ k, D.outerAtt k '' {q : OuterB4Att | q.1 ∈ B4Att ∧ q.1 ∉ B4Top})ᶜ : Set M₀) := by
    intro w hw hIn
    rcases mem_iUnion.mp hIn with ⟨k, q, hq, hEq⟩
    obtain ⟨hki, hqEq⟩ := D.outerAtt_eq_iff hEq
    subst hki
    have hlt := (gOuterAttHomeo_lt_half_iff q).mpr hq
    rw [hqEq, gOuterAttHomeo.apply_symm_apply] at hlt
    linarith
  let f₁ : Q4 → M₁ := fun w =>
    if hw : supNorm4 w.1 ≤ 1 / 2 then
      D.innerTop i (gTopAligned.symm ⟨(2 : ℝ) • w.1, by
        change supNorm4 ((2 : ℝ) • w.1) ≤ 1
        rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 2)]; linarith⟩)
    else
      (D.extHalfIso ⟨D.outerAtt i (gOuterAttHomeo.symm w), hmem_ext0 w (le_of_not_ge hw)⟩).1
  have hf₁_ge : ∀ (w : Q4) (hw : 1 / 2 ≤ supNorm4 w.1),
      f₁ w = (D.extHalfIso ⟨D.outerAtt i (gOuterAttHomeo.symm w), hmem_ext0 w hw⟩).1 := by
    intro w hw
    dsimp only [f₁]
    by_cases hle : supNorm4 w.1 ≤ 1 / 2
    · rw [dite_eq_left hle]
      have hhalf : supNorm4 w.1 = 1 / 2 := le_antisymm hle hw
      set q := gOuterAttHomeo.symm w
      have hqEq : supNorm4 (gOuterAttHomeo q).1 = 1 / 2 := by rw [gOuterAttHomeo.apply_symm_apply]; exact hhalf
      obtain ⟨hAtt, hTop⟩ := (gOuterAttHomeo_eq_half_iff q).mp hqEq
      have hqSub : q = ⟨q.1, B4Att_subset_OuterB4Att hAtt⟩ := Subtype.ext rfl
      have hm' : D.outerAtt i ⟨q.1, B4Att_subset_OuterB4Att hAtt⟩ ∈
          ((⋃ k, D.outerAtt k '' {r : OuterB4Att | r.1 ∈ B4Att ∧ r.1 ∉ B4Top})ᶜ : Set M₀) := by
        simpa [← hqSub] using hmem_ext0 w hw
      have hsub_ext : (⟨D.outerAtt i q, hmem_ext0 w hw⟩ :
            ((⋃ k, D.outerAtt k '' {r : OuterB4Att | r.1 ∈ B4Att ∧ r.1 ∉ B4Top})ᶜ : Set M₀)) =
          ⟨D.outerAtt i ⟨q.1, B4Att_subset_OuterB4Att hAtt⟩, hm'⟩ :=
        Subtype.ext (congrArg (D.outerAtt i) hqSub)
      have hEq1 : (D.extHalfIso ⟨D.outerAtt i q, hmem_ext0 w hw⟩).1 = D.innerTop i ⟨q.1, hTop⟩ := by
        rw [hsub_ext]; exact D.extHalfIso_equator i q.1 hAtt hTop hm'
      rw [hEq1]; congr 1
      apply gTopAligned.injective
      rw [gTopAligned.apply_symm_apply]
      apply Subtype.ext
      rw [gTopAligned_eq_gAtt_on_inter hAtt hTop]
      have h1 : (gOuterAttHomeo ⟨q.1, B4Att_subset_OuterB4Att hAtt⟩).1 = (1 / 2 : ℝ) • (gAttHomeo ⟨q.1, hAtt⟩).1 :=
        congrArg (fun v : Q4 => v.1) (gOuterAttHomeo_on_B4Att hAtt)
      have h2 : (gOuterAttHomeo q).1 = w.1 :=
        congrArg (fun v : Q4 => v.1) (gOuterAttHomeo.apply_symm_apply w)
      have hq_out : (gOuterAttHomeo q).1 = (gOuterAttHomeo ⟨q.1, B4Att_subset_OuterB4Att hAtt⟩).1 :=
        congrArg (fun r : OuterB4Att => (gOuterAttHomeo r).1) hqSub
      have hwEq : w.1 = (1 / 2 : ℝ) • (gAttHomeo ⟨q.1, hAtt⟩).1 := h2.symm.trans (hq_out.trans h1)
      change (2 : ℝ) • w.1 = (gAttHomeo ⟨q.1, hAtt⟩).1
      rw [hwEq, smul_smul]; norm_num
    · rw [dite_eq_right hle]
  have hf₁_cont : Continuous f₁ := by
    let A₁ : Set Q4 := {w | supNorm4 w.1 ≤ 1 / 2}
    let A₂ : Set Q4 := {w | 1 / 2 ≤ supNorm4 w.1}
    have hsn : Continuous (fun w : Q4 => supNorm4 w.1) := continuous_supNorm4.comp continuous_subtype_val
    have hc1 : ContinuousOn f₁ A₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hfun : A₁.domRestrict f₁ = fun w : A₁ =>
          D.innerTop i (gTopAligned.symm ⟨(2 : ℝ) • w.1.1, by
            change supNorm4 ((2 : ℝ) • w.1.1) ≤ 1
            rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 2)]; linarith [show supNorm4 w.1.1 ≤ 1 / 2 from w.2]⟩) := by
        funext w; change f₁ w.1 = _; dsimp only [f₁]
        rw [dite_eq_left (show supNorm4 w.1.1 ≤ 1 / 2 from w.2)]
      rw [hfun]
      exact (D.continuous_innerTop i).comp (gTopAligned.symm.continuous.comp
        (((continuous_subtype_val.comp continuous_subtype_val).const_smul (2 : ℝ)).subtype_mk _))
    have hc2 : ContinuousOn f₁ A₂ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hfun : A₂.domRestrict f₁ = fun w : A₂ =>
          (D.extHalfIso ⟨D.outerAtt i (gOuterAttHomeo.symm w.1), hmem_ext0 w.1 w.2⟩).1 := by
        funext w; change f₁ w.1 = _; exact hf₁_ge w.1 w.2
      rw [hfun]
      exact continuous_subtype_val.comp (D.extHalfIso.continuous.comp
        (((D.continuous_outerAtt i).comp (gOuterAttHomeo.symm.continuous.comp continuous_subtype_val)).subtype_mk _))
    exact continuousOn_univ.mp
      ((hc1.union_of_isClosed hc2 (isClosed_le hsn continuous_const)
        (isClosed_le continuous_const hsn)).mono fun w _ => le_total (supNorm4 w.1) (1 / 2))
  have hf₁_inj : Function.Injective f₁ := by
    intro w₁ w₂ hEq
    by_cases h1 : supNorm4 w₁.1 < 1 / 2 <;> by_cases h2 : supNorm4 w₂.1 < 1 / 2
    · dsimp only [f₁] at hEq; rw [dite_eq_left h1.le, dite_eq_left h2.le] at hEq
      have h2w : (2 : ℝ) • w₁.1 = (2 : ℝ) • w₂.1 :=
        congrArg (fun v : Q4 => v.1) (gTopAligned.symm.injective (D.injective_innerTop i hEq))
      have hm := congrArg (fun v => (1 / 2 : ℝ) • v) h2w
      rw [smul_smul, smul_smul] at hm; norm_num at hm
      exact Subtype.ext hm
    · exfalso
      rw [hf₁_ge w₂ (le_of_not_gt h2)] at hEq
      dsimp only [f₁] at hEq; rw [dite_eq_left h1.le] at hEq
      have hlt1 : supNorm4 ((2 : ℝ) • w₁.1) < 1 := by
        rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 2)]; linarith
      set q₁ := gTopAligned.symm ⟨(2 : ℝ) • w₁.1, hlt1.le⟩
      have hNotAtt : q₁.1 ∉ B4Att :=
        (gTopAligned_mem_Q4Int_iff q₁).mp (by rw [gTopAligned.apply_symm_apply]; exact hlt1)
      exact (D.extHalfIso _).2 (mem_iUnion.mpr ⟨i, q₁, hNotAtt, hEq⟩)
    · exfalso
      rw [hf₁_ge w₁ (le_of_not_gt h1)] at hEq
      dsimp only [f₁] at hEq; rw [dite_eq_left h2.le] at hEq
      have hlt2 : supNorm4 ((2 : ℝ) • w₂.1) < 1 := by
        rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 2)]; linarith
      set q₂ := gTopAligned.symm ⟨(2 : ℝ) • w₂.1, hlt2.le⟩
      have hNotAtt : q₂.1 ∉ B4Att :=
        (gTopAligned_mem_Q4Int_iff q₂).mp (by rw [gTopAligned.apply_symm_apply]; exact hlt2)
      exact (D.extHalfIso _).2 (mem_iUnion.mpr ⟨i, q₂, hNotAtt, hEq.symm⟩)
    · rw [hf₁_ge w₁ (le_of_not_gt h1), hf₁_ge w₂ (le_of_not_gt h2)] at hEq
      have hsub := D.extHalfIso.injective (Subtype.ext hEq)
      exact gOuterAttHomeo.symm.injective (D.injective_outerAtt i
        (congrArg (fun x : ((⋃ k, D.outerAtt k '' {q : OuterB4Att | q.1 ∈ B4Att ∧ q.1 ∉ B4Top})ᶜ : Set M₀) => x.1) hsub))
  have hImg : f₁ '' {w : Q4 | w.1 ∈ Q4Int} =
      D.innerTop i '' {q : B4Top | q.1 ∉ B4Att} ∪
      (Subtype.val : ((⋃ k, D.innerTop k '' {q : B4Top | q.1 ∉ B4Att})ᶜ : Set M₁) → M₁) ''
        (D.extHalfIso '' {m : ((⋃ k, D.outerAtt k '' {q : OuterB4Att | q.1 ∈ B4Att ∧ q.1 ∉ B4Top})ᶜ : Set M₀) |
          ∃ q : OuterB4Att, q.1 ∈ OuterB4AttInt ∧ D.outerAtt i q = m.1}) := by
    ext m₁; constructor
    · rintro ⟨w, hw, rfl⟩
      by_cases hlt : supNorm4 w.1 < 1 / 2
      · left
        have hlt2 : supNorm4 ((2 : ℝ) • w.1) < 1 := by
          rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 2)]; linarith
        refine ⟨gTopAligned.symm ⟨(2 : ℝ) • w.1, hlt2.le⟩, ?_, by dsimp only [f₁]; rw [dite_eq_left hlt.le]⟩
        exact (gTopAligned_mem_Q4Int_iff _).mp (by rw [gTopAligned.apply_symm_apply]; exact hlt2)
      · right
        have hge : 1 / 2 ≤ supNorm4 w.1 := le_of_not_gt hlt
        refine ⟨D.extHalfIso ⟨D.outerAtt i (gOuterAttHomeo.symm w), hmem_ext0 w hge⟩,
          ⟨⟨D.outerAtt i (gOuterAttHomeo.symm w), hmem_ext0 w hge⟩,
            ⟨gOuterAttHomeo.symm w, (gOuterAttHomeo_mem_Q4Int_iff _).mp (by simpa using hw), rfl⟩, rfl⟩,
          (hf₁_ge w hge).symm⟩
    · rintro (⟨q, hNotAtt, rfl⟩ | ⟨y, ⟨m, ⟨q, hqInt, hqm⟩, rfl⟩, rfl⟩)
      · have hlt1 : supNorm4 (gTopAligned q).1 < 1 := (gTopAligned_mem_Q4Int_iff q).mpr hNotAtt
        set w : Q4 := scaleHalfQ4 (gTopAligned q)
        have hwhalf : supNorm4 w.1 < 1 / 2 := by
          change supNorm4 ((1 / 2 : ℝ) • (gTopAligned q).1) < 1 / 2
          rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith
        refine ⟨w, by change supNorm4 w.1 < 1; linarith, ?_⟩
        dsimp only [f₁]; rw [dite_eq_left hwhalf.le]
        congr 1; apply gTopAligned.injective; rw [gTopAligned.apply_symm_apply]
        apply Subtype.ext; change (2 : ℝ) • ((1 / 2 : ℝ) • (gTopAligned q).1) = (gTopAligned q).1
        rw [smul_smul]; norm_num
      · set w := gOuterAttHomeo q
        have hwInt : w.1 ∈ Q4Int := (gOuterAttHomeo_mem_Q4Int_iff q).mpr hqInt
        have hge : 1 / 2 ≤ supNorm4 w.1 := by
          by_contra hlt
          exact m.2 (mem_iUnion.mpr ⟨i, q, (gOuterAttHomeo_lt_half_iff q).mp (lt_of_not_ge hlt), hqm⟩)
        refine ⟨w, hwInt, ?_⟩
        rw [hf₁_ge w hge]
        congr 1; apply congrArg D.extHalfIso; apply Subtype.ext
        change D.outerAtt i (gOuterAttHomeo.symm (gOuterAttHomeo q)) = m.1
        rw [gOuterAttHomeo.symm_apply_apply]; exact hqm
  rw [← hImg]
  exact isOpen_image_Q4Int_4d f₁ hf₁_cont hf₁_inj

private lemma inter_lower_H3_aux (D : Aligned23HandleData W M₀ M_mid M₁ ι κ)
    (i : ι) (m : M₀) (t : Icc (0 : ℝ) (1 / 3)) (q : ModelH3)
    (hEq : (D.lo.collarLoHomeo.symm (m, t)).1.1 = ((D.hi.h3Chart (D.perm i)).symm q).1.1) :
    ∃ (hAtt : q.1 ∈ B4Att), t.1 = 1 / 3 ∧ m = D.outerAtt i ⟨q.1, B4Att_subset_OuterB4Att hAtt⟩ := by
  have hw_lo : (D.lo.collarLoHomeo.symm (m, t)).1.1 ∈ D.W_lo := (D.lo.collarLoHomeo.symm (m, t)).1.2
  have hw_hi : (D.lo.collarLoHomeo.symm (m, t)).1.1 ∈ D.W_hi := hEq ▸ ((D.hi.h3Chart (D.perm i)).symm q).1.2
  obtain ⟨m_mid, hm_mid⟩ := D.inter_W_lo_W_hi _ hw_lo hw_hi
  obtain ⟨ht, hm_lo, hfl⟩ := D.lo_collar_inter_topEmb m t m_mid hm_mid.symm
  obtain ⟨hA3, hatt3⟩ := D.hi_H3_inter_botEmb (D.perm i) q m_mid ((hEq.symm.trans hm_mid.symm).trans (D.mid_agree m_mid))
  have hAtt : q.1 ∈ B4Att := by
    refine ⟨mem_Q5_iff.mpr ⟨q.2.1, q.2.2.1, by linarith [q.2.2.2.1], q.2.2.2.2⟩, ?_⟩
    rcases hA3.2 with h1 | h2 | h3
    · exact Or.inl h1
    · by_cases hx1 : supNorm q.1.1 = 1
      · exact Or.inl hx1
      · exfalso
        have hB2 : q.1 ∈ ModelBelt2 :=
          ⟨⟨q.2.1, q.2.2.1, by linarith [q.2.2.2.1], by linarith⟩, Or.inr (Or.inr h2)⟩
        have hNotA2 : q.1 ∉ ModelA2 := fun h => hx1 h.2
        have hcap : (D.hi.attach3 (D.perm i) ⟨q.1, hA3⟩).1 = D.lo.belt2 i ⟨q.1, hB2⟩ :=
          D.aligned_cap_eq i q.1 hB2 hA3 h2
        exact (D.flowLo ⟨m, hm_lo⟩).2 (mem_iUnion.mpr ⟨i, ⟨q.1, hB2⟩, hNotA2, (hcap.symm.trans hatt3).trans hfl.symm⟩)
    · exact Or.inr h3
  refine ⟨hAtt, ht, ?_⟩
  rw [D.outerAtt_on_ModelA3 i ⟨q.1, B4Att_subset_OuterB4Att hAtt⟩ hAtt q.2.2.2.1]
  dsimp only
  have hsub : ∀ hA3' hmem, (⟨(D.hi.attach3 (D.perm i) ⟨q.1, hA3'⟩).1, hmem⟩ : ExtLoMid D.lo) = D.flowLo ⟨m, hm_lo⟩ :=
    fun hA3' _ => Subtype.ext ((congrArg (fun r : ModelAttach3 => (D.hi.attach3 (D.perm i) r).1)
      (Subtype.ext rfl : (⟨q.1, hA3'⟩ : ModelAttach3) = ⟨q.1, hA3⟩)).trans (hatt3.trans hfl.symm))
  exact (congrArg (fun x : ExtLoM0 D.lo => x.1) (D.flowLo.symm_apply_apply ⟨m, hm_lo⟩)).symm.trans
    (congrArg (fun x : ExtLoMid D.lo => (D.flowLo.symm x).1) (hsub _ _).symm)

private lemma inter_H2_H3_aux (D : Aligned23HandleData W M₀ M_mid M₁ ι κ)
    (i k : ι) (q₂ : ModelH2) (q₃ : ModelH3)
    (hEq : ((D.lo.h2Chart i).symm q₂).1.1 = ((D.hi.h3Chart (D.perm k)).symm q₃).1.1) :
    i = k ∧ q₂.1 = q₃.1 := by
  have hw_lo : ((D.lo.h2Chart i).symm q₂).1.1 ∈ D.W_lo := ((D.lo.h2Chart i).symm q₂).1.2
  have hw_hi : ((D.lo.h2Chart i).symm q₂).1.1 ∈ D.W_hi := hEq ▸ ((D.hi.h3Chart (D.perm k)).symm q₃).1.2
  obtain ⟨m_mid, hm_mid⟩ := D.inter_W_lo_W_hi _ hw_lo hw_hi
  obtain ⟨hB2, hbelt2⟩ := D.lo_H2_inter_topEmb i q₂ m_mid hm_mid.symm
  obtain ⟨hA3, hatt3⟩ := D.hi_H3_inter_botEmb (D.perm k) q₃ m_mid ((hEq.symm.trans hm_mid.symm).trans (D.mid_agree m_mid))
  set p₃ : S2Att3 := ⟨(q₃.1.1, q₃.1.2.2), hA3.1.1, hA3.1.2.2.1, hA3.1.2.2.2, hA3.2⟩
  set y₃ : Cube2R2 := ⟨q₃.1.2.1, hA3.1.2.1.trans (by norm_num)⟩
  set x₂ : Cube2R2 := ⟨q₂.1.1, hB2.1.1.trans (by norm_num)⟩
  set s₂ : S2Belt := ⟨(q₂.1.2.1, q₂.1.2.2), hB2.1.2.1, hB2.1.2.2.1, hB2.1.2.2.2, hB2.2⟩
  have hmidEq : D.extAttach3 (D.perm k) (p₃, y₃) = D.extBelt2 i (x₂, s₂) := by
    rw [D.extAttach3_eq_attach3 (D.perm k) ⟨q₃.1, hA3⟩, D.extBelt2_eq_belt2 i ⟨q₂.1, hB2⟩, hatt3, hbelt2]
  obtain ⟨hki, hpzc⟩ := D.aligned_master_disj i k p₃ y₃ (q₃.2.2.1.trans (by norm_num)) x₂ s₂
    (q₂.2.1.trans (by norm_num)) hmidEq
  subst hki
  obtain ⟨x', _, hform, hcap, hgt⟩ := D.aligned_le_zc_formula k p₃ hpzc y₃ (q₃.2.2.1.trans (by norm_num))
  rw [hform] at hmidEq
  have hpair := D.injective_extBelt2 k hmidEq
  have hxEq : x'.1 = q₂.1.1 := congrArg (fun x : Cube2R2 => x.1) (congrArg Prod.fst hpair)
  have hsEq : psiS2Fun q₃.1.2.1 = (q₂.1.2.1, q₂.1.2.2) :=
    congrArg (fun s : S2Belt => s.1) (congrArg Prod.snd hpair)
  rw [psiS2Fun_of_le_one q₃.2.2.1] at hsEq
  have hz₃ : q₃.1.2.2 = 1 / 3 := by
    by_contra hne
    have hlt := (hgt (lt_of_le_of_ne q₃.2.2.2.1 (Ne.symm hne))).1
    rw [hxEq] at hlt
    linarith [q₂.2.1]
  refine ⟨rfl, Prod.ext ?_ (Prod.ext (Prod.mk.inj hsEq).1.symm ?_)⟩
  · rw [← hxEq, hcap hz₃]
  · rw [hz₃]; exact (Prod.mk.inj hsEq).2.symm

private lemma inter_upper_H2_aux (D : Aligned23HandleData W M₀ M_mid M₁ ι κ)
    (i : ι) (m₁ : M₁) (s : unitInterval) (q : ModelH2)
    (hEq : (D.hi.collarHiHomeo.symm (m₁, s)).1.1 = ((D.lo.h2Chart i).symm q).1.1) :
    ∃ (hTop : q.1 ∈ B4Top), s = 0 ∧ m₁ = D.innerTop i ⟨q.1, hTop⟩ := by
  have hw_hi : (D.hi.collarHiHomeo.symm (m₁, s)).1.1 ∈ D.W_hi := (D.hi.collarHiHomeo.symm (m₁, s)).1.2
  have hw_lo : (D.hi.collarHiHomeo.symm (m₁, s)).1.1 ∈ D.W_lo := hEq ▸ ((D.lo.h2Chart i).symm q).1.2
  obtain ⟨m_mid, hm_mid⟩ := D.inter_W_lo_W_hi _ hw_lo hw_hi
  obtain ⟨hs, hm_hi, hfl⟩ := D.hi_collar_inter_botEmb m₁ s m_mid (hm_mid.symm.trans (D.mid_agree m_mid))
  obtain ⟨hB2, hbelt2⟩ := D.lo_H2_inter_topEmb i q m_mid (hEq.symm.trans hm_mid.symm)
  have hTop : q.1 ∈ B4Top := by
    refine ⟨mem_Q5_iff.mpr ⟨q.2.1, q.2.2.1, q.2.2.2.1, by linarith [q.2.2.2.2]⟩, ?_⟩
    rcases hB2.2 with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · by_cases hy1 : supNorm q.1.2.1 = 1
      · exact Or.inl hy1
      · exfalso
        have hylt : supNorm q.1.2.1 < 1 := lt_of_le_of_ne q.2.2.1 hy1
        have hA3 : q.1 ∈ ModelAttach3 := ⟨⟨q.2.1, q.2.2.1, by linarith, by linarith⟩, Or.inr (Or.inl h3)⟩
        have hcap : (D.hi.attach3 (D.perm i) ⟨q.1, hA3⟩).1 = D.lo.belt2 i ⟨q.1, hB2⟩ :=
          D.aligned_cap_eq i q.1 hB2 hA3 h3
        exact hm_hi (mem_iUnion.mpr ⟨D.perm i, ⟨q.1, hA3⟩, hylt, hcap.trans hbelt2⟩)
  refine ⟨hTop, hs, ?_⟩
  rw [D.innerTop_on_ModelH2 i ⟨q.1, hTop⟩ q.2.2.2.2]
  dsimp only
  have hsub : ∀ hB2' hmem, (⟨D.lo.belt2 i ⟨q.1, hB2'⟩, hmem⟩ : ExtHiMid D.hi) = ⟨m_mid, hm_hi⟩ :=
    fun hB2' _ => Subtype.ext ((congrArg (D.lo.belt2 i)
      (Subtype.ext rfl : (⟨q.1, hB2'⟩ : ModelBelt2) = ⟨q.1, hB2⟩)).trans hbelt2)
  exact hfl.symm.trans (congrArg (fun x : ExtHiMid D.hi => (D.flowHi x).1) (hsub _ _).symm)

private lemma inter_lower_upper_aux (D : Aligned23HandleData W M₀ M_mid M₁ ι κ)
    (m : M₀) (t : Icc (0 : ℝ) (1 / 3)) (m₁ : M₁) (s : unitInterval)
    (hEq : (D.lo.collarLoHomeo.symm (m, t)).1.1 = (D.hi.collarHiHomeo.symm (m₁, s)).1.1) :
    t.1 = 1 / 3 ∧ s = 0 ∧
      ∃ hm : m ∈ ((⋃ i, D.outerAtt i '' {q : OuterB4Att | q.1 ∈ B4Att ∧ q.1 ∉ B4Top})ᶜ : Set M₀),
        m₁ = (D.extHalfIso ⟨m, hm⟩).1 := by
  have hw_lo : (D.lo.collarLoHomeo.symm (m, t)).1.1 ∈ D.W_lo := (D.lo.collarLoHomeo.symm (m, t)).1.2
  have hw_hi : (D.lo.collarLoHomeo.symm (m, t)).1.1 ∈ D.W_hi := hEq ▸ (D.hi.collarHiHomeo.symm (m₁, s)).1.2
  obtain ⟨m_mid, hm_mid⟩ := D.inter_W_lo_W_hi _ hw_lo hw_hi
  obtain ⟨ht, hm_lo, hfl_lo⟩ := D.lo_collar_inter_topEmb m t m_mid hm_mid.symm
  obtain ⟨hs, hm_hi, hfl_hi⟩ := D.hi_collar_inter_botEmb m₁ s m_mid ((hEq.symm.trans hm_mid.symm).trans (D.mid_agree m_mid))
  have hm_ext : m ∈ ((⋃ i, D.outerAtt i '' {q : OuterB4Att | q.1 ∈ B4Att ∧ q.1 ∉ B4Top})ᶜ : Set M₀) :=
    (D.mem_ExtHalfM0_iff m).mpr ⟨hm_lo, hfl_lo.symm ▸ hm_hi⟩
  refine ⟨ht, hs, hm_ext, ?_⟩
  rw [D.extHalfIso_val ⟨m, hm_ext⟩ hm_lo (hfl_lo.symm ▸ hm_hi)]
  have hsub : (⟨(D.flowLo ⟨m, hm_lo⟩).1, hfl_lo.symm ▸ hm_hi⟩ : ExtHiMid D.hi) = ⟨m_mid, hm_hi⟩ :=
    Subtype.ext hfl_lo
  rw [hsub, hfl_hi]

/-- **Part 3C Builder**: Converts `Aligned23HandleData` directly into
`GeometricCancelling23PairData W M₀ M_mid M₁ ι κ`! -/
def toGeometricCancelling23PairData (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) :
    GeometricCancelling23PairData W M₀ M_mid M₁ ι κ where
  W_lo := D.W_lo
  W_hi := D.W_hi
  isClosed_W_lo := D.isClosed_W_lo
  isClosed_W_hi := D.isClosed_W_hi
  cover_W := D.cover_W
  lo := D.lo
  hi := D.hi
  mid_agree := D.mid_agree
  perm := D.perm
  outerAtt := D.outerAtt
  continuous_outerAtt := D.continuous_outerAtt
  injective_outerAtt := D.injective_outerAtt
  disjoint_outerAtt := D.disjoint_outerAtt
  locallyFinite_outerAtt := D.locallyFinite_outerAtt
  isOpen_outerAttInt := D.isOpen_outerAttInt
  innerTop := D.innerTop
  continuous_innerTop := D.continuous_innerTop
  injective_innerTop := D.injective_innerTop
  disjoint_innerTop := D.disjoint_innerTop
  locallyFinite_innerTop := D.locallyFinite_innerTop
  extHalfIso := D.extHalfIso
  isOpen_B1_int := D.isOpen_B1_int
  extHalfIso_equator := D.extHalfIso_equator
  attach2_eq_outerAtt := fun i q hAtt => (D.outerAtt_on_ModelA2 i q hAtt).symm
  attach3_south_on_belt2 := fun i q h2 h3 => by
    have hz : q.2.2 = 1 / 3 := le_antisymm h2.2.2.2 h3.2.2.1
    have hB2 : q ∈ ModelBelt2 := ⟨h2, Or.inr (Or.inr hz)⟩
    have hA3 : q ∈ ModelAttach3 := ⟨h3, Or.inr (Or.inl hz)⟩
    have hcap : D.lo.belt2 i ⟨q, hB2⟩ = (D.hi.attach3 (D.perm i) ⟨q, hA3⟩).1 :=
      (D.aligned_cap_eq i q hB2 hA3 hz).symm
    calc ((D.lo.h2Chart i).symm ⟨q, h2⟩).1.1
        = (D.lo.topEmb (D.lo.belt2 i ⟨q, hB2⟩)).1 := (congrArg (fun x : D.W_lo => x.1) (D.lo.topEmb_belt2 i ⟨q, hB2⟩)).symm
      _ = (D.hi.botEmb (D.lo.belt2 i ⟨q, hB2⟩)).1 := D.mid_agree _
      _ = (D.hi.botEmb (D.hi.attach3 (D.perm i) ⟨q, hA3⟩).1).1 := by rw [hcap]
      _ = ((D.hi.h3Chart (D.perm i)).symm ⟨q, h3⟩).1.1 := congrArg (fun x : D.W_hi => x.1) (D.hi.botEmb_attach3 (D.perm i) ⟨q, hA3⟩)
  attach3_north_on_lower := fun i q h3 hAtt => by
    have hA3 : q ∈ ModelAttach3 :=
      ⟨h3, by
        rcases hAtt.2 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)⟩
    have hOuter := D.outerAtt_on_ModelA3 i ⟨q, B4Att_subset_OuterB4Att hAtt⟩ hAtt h3.2.2.1
    have hExt : (D.hi.attach3 (D.perm i) ⟨q, hA3⟩).1 ∈ ExtLoMid D.lo := by
      rw [← D.extAttach3_eq_attach3 (D.perm i) ⟨q, hA3⟩]
      exact D.extAttach3_mem_ExtLoMid i _
        (by by_cases h13 : q.2.2 = 1 / 3
            · exact Or.inr (hAtt.2.resolve_right (by linarith))
            · exact Or.inl (lt_of_le_of_ne h3.2.2.1 (Ne.symm h13))) _
        (h3.2.1.trans (by norm_num))
    set m₀ := D.flowLo.symm ⟨(D.hi.attach3 (D.perm i) ⟨q, hA3⟩).1, hExt⟩
    have hm₀ : m₀.1 = D.outerAtt i ⟨q, B4Att_subset_OuterB4Att hAtt⟩ := hOuter.symm
    calc ((D.hi.h3Chart (D.perm i)).symm ⟨q, h3⟩).1.1
        = (D.hi.botEmb (D.hi.attach3 (D.perm i) ⟨q, hA3⟩).1).1 :=
          (congrArg (fun x : D.W_hi => x.1) (D.hi.botEmb_attach3 (D.perm i) ⟨q, hA3⟩)).symm
      _ = (D.lo.topEmb (D.hi.attach3 (D.perm i) ⟨q, hA3⟩).1).1 := (D.mid_agree _).symm
      _ = (D.lo.topEmb (D.flowLo m₀).1).1 := by rw [D.flowLo.apply_symm_apply]
      _ = (D.lo.collarLoHomeo.symm (m₀.1, ⟨1 / 3, by norm_num, le_rfl⟩)).1.1 := (D.flowLo_collar m₀).symm
      _ = _ := by rw [hm₀]
  belt2_south_on_upper := fun i q h2 hTop => by
    have hB2 : q ∈ ModelBelt2 :=
      ⟨h2, by
        rcases hTop.2 with h1 | h2'
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2')⟩
    have hExt : D.lo.belt2 i ⟨q, hB2⟩ ∈ ExtHiMid D.hi := by
      rw [← D.extBelt2_eq_belt2 i ⟨q, hB2⟩]
      exact D.extBelt2_mem_ExtHiMid i _ (h2.1.trans (by norm_num)) _
        (by rcases hTop.2 with h1 | h2'
            · exact Or.inr h1
            · exact Or.inl (by linarith))
    calc ((D.lo.h2Chart i).symm ⟨q, h2⟩).1.1
        = (D.lo.topEmb (D.lo.belt2 i ⟨q, hB2⟩)).1 := (congrArg (fun x : D.W_lo => x.1) (D.lo.topEmb_belt2 i ⟨q, hB2⟩)).symm
      _ = (D.hi.botEmb (D.lo.belt2 i ⟨q, hB2⟩)).1 := D.mid_agree _
      _ = (D.hi.collarHiHomeo.symm ((D.flowHi ⟨D.lo.belt2 i ⟨q, hB2⟩, hExt⟩).1, 0)).1.1 :=
          (D.flowHi_collar ⟨D.lo.belt2 i ⟨q, hB2⟩, hExt⟩).symm
      _ = (D.hi.collarHiHomeo.symm (D.innerTop i ⟨q, hTop⟩, 0)).1.1 := by
          rw [D.innerTop_on_ModelH2 i ⟨q, hTop⟩ h2.2.2.2]
  belt3_on_upper := fun i q h3 hTop => by
    have hB3 : q ∈ ModelBelt3 := ⟨h3, hTop.2.resolve_right (by linarith [h3.2.2.1])⟩
    rw [D.innerTop_on_ModelH3 i ⟨q, hTop⟩ h3.2.2.1]
    exact (D.hiBelt3_collar (D.perm i) ⟨q, hB3⟩).symm
  collar_glue_extHalf := fun m => by
    set h := (D.mem_ExtHalfM0_iff m.1).mp m.2
    rw [D.extHalfIso_val m h.1 h.2]
    calc (D.hi.collarHiHomeo.symm ((D.flowHi ⟨(D.flowLo ⟨m.1, h.1⟩).1, h.2⟩).1, 0)).1.1
        = (D.hi.botEmb (D.flowLo ⟨m.1, h.1⟩).1).1 := D.flowHi_collar ⟨(D.flowLo ⟨m.1, h.1⟩).1, h.2⟩
      _ = (D.lo.topEmb (D.flowLo ⟨m.1, h.1⟩).1).1 := (D.mid_agree _).symm
      _ = (D.lo.collarLoHomeo.symm (m.1, ⟨1 / 3, by norm_num, le_rfl⟩)).1.1 := (D.flowLo_collar ⟨m.1, h.1⟩).symm
  inter_lower_H2 := fun i m t q hEq => by
    obtain ⟨hA2, ht, hm⟩ := D.lo_collar_inter_H2 i m t q hEq
    have hAtt : q.1 ∈ B4Att :=
      ⟨mem_Q5_iff.mpr ⟨q.2.1, q.2.2.1, q.2.2.2.1, by linarith [q.2.2.2.2]⟩, Or.inl hA2.2⟩
    exact ⟨hAtt, ht, hm.trans (D.outerAtt_on_ModelA2 i ⟨q.1, hA2⟩ hAtt).symm⟩
  inter_lower_H3 := D.inter_lower_H3_aux
  inter_H2_H3 := D.inter_H2_H3_aux
  inter_upper_H2 := D.inter_upper_H2_aux
  inter_upper_H3 := fun i m₁ s q hEq => by
    obtain ⟨hB3, hs, hm₁⟩ := D.hi_collar_inter_H3 (D.perm i) m₁ s q hEq
    have hTop : q.1 ∈ B4Top :=
      ⟨mem_Q5_iff.mpr ⟨q.2.1, q.2.2.1, by linarith [q.2.2.2.1], q.2.2.2.2⟩, Or.inl hB3.2⟩
    exact ⟨hTop, hs, hm₁.trans (D.innerTop_on_ModelH3 i ⟨q.1, hTop⟩ q.2.2.2.1).symm⟩
  inter_lower_upper := D.inter_lower_upper_aux

/-- **Part 3C Headline Theorem (`product_of_aligned23HandleData_5d`)**:
Any post-isotopy aligned 5D 2/3-handle cobordism `D : Aligned23HandleData W M₀ M_mid M₁ ι κ`
(ZERO smooth structure on `W`!) is homeomorphic to `M₀ × unitInterval` fixing `M₀ × {0}` pointwise! -/
theorem product_of_aligned23HandleData_5d (D : Aligned23HandleData W M₀ M_mid M₁ ι κ) :
    ∃ e : W ≃ₜ M₀ × unitInterval,
      ∀ m : M₀, e (D.lo.collarLoHomeo.symm (m, ⟨0, le_rfl, by norm_num⟩)).1.1 = (m, 0) :=
  product_of_geometricCancelling23PairData_5d D.toGeometricCancelling23PairData

end Aligned23HandleData

end Part3CAligned23HandleData

/-! ## Part 3D — From Any Smooth 2/3-Handle 5D Cobordism + Purely Topological Open-Fix
Geometrically Transverse Isotopy `F` to `M₀ × [0, 1]` (`product_of_smooth23_and_openFix_geomTransverse_5d`)

This section closes **Step 5 of BKKPR Theorem 20.1** completely:
given a smooth 2/3-handle 5D cobordism `S : Smooth23HandleCobordism5D W M₀ M_mid M₁ ι κ`
with local `C¹` transverse overlap charts at `p i` AND **ANY purely topological**
`F : GlobalIsotopy M_mid` fixing an open neighborhood `U_fix ⊇ Set.range p` pointwise with
`((F.homeo 1) '' S.attachSphere3 j) ∩ S.beltSphere2 i = if perm i = j then {p i} else ∅`
(the exact output of `BKKPR20_Step34_CliffordDualsAndDET5D.exists_geometric_transverse_isotopy_from_DET_statement`),
we execute the 5-step alignment:
1. Local `C¹` straightening `H_loc` inside `U_fix` + sign reparametrization `reparamH3DiagSign`;
2. Safe cap-stretch radius `r₀ i`, `reparamH3CapStretch`, and belt-tube stretch `G_lo`;
3. Compactly separated `2 * δ_y i` tube shrinkage `G_hi`;
4. Box `y`-expansion `G_y` canceling `G_hi` identically on `supNorm y ≤ 5/4` while preserving `x`;
5. In-place purely topological collar absorption `Hi.absorbTwistedCollar S.C S.U_bot H_tot` →
   `Aligned23HandleData` → `product_of_aligned23HandleData_5d`!
-/

section Part3DSmooth23ToAligned

/-! ### Part 3D-1 — Boundary Reparametrization Homeos, `plTwoKnot` Bounds & Absorption Builder -/

/-- Diagonal sign homeomorphism on `S2Att3`. -/
def s2Att3DiagSignHomeo (sx : Bool) : S2Att3 ≃ₜ S2Att3 where
  toFun p := ⟨(diagSign2 sx p.1.1, p.1.2), by rw [supNorm_diagSign2]; exact p.2.1, p.2.2.1, p.2.2.2.1,
    by rcases p.2.2.2.2 with h1 | h2 | h3
       · exact Or.inl (by rw [supNorm_diagSign2]; exact h1)
       · exact Or.inr (Or.inl h2)
       · exact Or.inr (Or.inr h3)⟩
  invFun p := ⟨(diagSign2 sx p.1.1, p.1.2), by rw [supNorm_diagSign2]; exact p.2.1, p.2.2.1, p.2.2.2.1,
    by rcases p.2.2.2.2 with h1 | h2 | h3
       · exact Or.inl (by rw [supNorm_diagSign2]; exact h1)
       · exact Or.inr (Or.inl h2)
       · exact Or.inr (Or.inr h3)⟩
  left_inv p := Subtype.ext (Prod.ext (diagSign2_invol sx p.1.1) rfl)
  right_inv p := Subtype.ext (Prod.ext (diagSign2_invol sx p.1.1) rfl)
  continuous_toFun := continuous_induced_rng.mpr
    (((diagSign2 sx).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val))
  continuous_invFun := continuous_induced_rng.mpr
    (((diagSign2 sx).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val))

/-- Diagonal sign homeomorphism on `Cube2R2`. -/
def cube2R2DiagSignHomeo (sy : Bool) : Cube2R2 ≃ₜ Cube2R2 where
  toFun y := ⟨diagSign2 sy y.1, by change supNorm _ ≤ 2; rw [supNorm_diagSign2]; exact y.2⟩
  invFun y := ⟨diagSign2 sy y.1, by change supNorm _ ≤ 2; rw [supNorm_diagSign2]; exact y.2⟩
  left_inv y := Subtype.ext (diagSign2_invol sy y.1)
  right_inv y := Subtype.ext (diagSign2_invol sy y.1)
  continuous_toFun := continuous_induced_rng.mpr ((diagSign2 sy).continuous.comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.mpr ((diagSign2 sy).continuous.comp continuous_subtype_val)

private lemma mem_S2Att3_iff_supNorm21_eq_one (p : Euc 2 × ℝ) :
    p ∈ S2Att3 ↔ supNorm21 (p.1, 3 * p.2 - 2) = 1 := by
  constructor
  · rintro ⟨hx, hz1, hz2, hbd⟩
    have hsn : supNorm21 (p.1, 3 * p.2 - 2) ≤ 1 :=
      max_le hx (abs_le.mpr ⟨by linarith, by linarith⟩)
    rcases hbd with h1 | h2 | h3
    · exact le_antisymm hsn (h1 ▸ le_max_left _ _)
    · have : |3 * p.2 - 2| = 1 := by rw [h2]; norm_num
      exact le_antisymm hsn (this ▸ le_max_right _ _)
    · have : |3 * p.2 - 2| = 1 := by rw [h3]; norm_num
      exact le_antisymm hsn (this ▸ le_max_right _ _)
  · intro h
    have hx : supNorm p.1 ≤ 1 := (le_max_left _ _).trans h.le
    have ht : |3 * p.2 - 2| ≤ 1 := (le_max_right _ _).trans h.le
    refine ⟨hx, by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2], ?_⟩
    have h' : max (supNorm p.1) |3 * p.2 - 2| = 1 := h
    rcases max_choice (supNorm p.1) |3 * p.2 - 2| with hm | hm
    · exact Or.inl (hm.symm.trans h')
    · rcases eq_or_eq_neg_of_abs_eq (hm.symm.trans h') with h'' | h''
      · exact Or.inr (Or.inr (by linarith))
      · exact Or.inr (Or.inl (by linarith))

/-- Boundary cap-stretch homeomorphism `s2Att3CapStretchHomeo : S2Att3 ≃ₜ S2Att3`, agreeing with
`modelH3CapStretchHomeo` on `(x, z)` independently of `y`. -/
def s2Att3CapStretchHomeo {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ < 1) : S2Att3 ≃ₜ S2Att3 where
  toFun p :=
    let w := cube21WarpFun r₀ 1 (p.1.1, 3 * p.1.2 - 2)
    ⟨(w.1, (w.2 + 2) / 3), (mem_S2Att3_iff_supNorm21_eq_one _).mpr <| by
      have hz : 3 * ((w.2 + 2) / 3) - 2 = w.2 := by ring
      dsimp only
      rw [hz, Prod.mk.eta, cube21WarpFun_supNorm21 hr₀ (by linarith) one_pos (by norm_num)]
      exact (mem_S2Att3_iff_supNorm21_eq_one p.1).mp p.2⟩
  invFun p :=
    let w := cube21WarpFun 1 r₀ (p.1.1, 3 * p.1.2 - 2)
    ⟨(w.1, (w.2 + 2) / 3), (mem_S2Att3_iff_supNorm21_eq_one _).mpr <| by
      have hz : 3 * ((w.2 + 2) / 3) - 2 = w.2 := by ring
      dsimp only
      rw [hz, Prod.mk.eta, cube21WarpFun_supNorm21 one_pos (by norm_num) hr₀ (by linarith)]
      exact (mem_S2Att3_iff_supNorm21_eq_one p.1).mp p.2⟩
  left_inv p := Subtype.ext <| by
    dsimp only
    have hz : 3 * (((cube21WarpFun r₀ 1 (p.1.1, 3 * p.1.2 - 2)).2 + 2) / 3) - 2 =
        (cube21WarpFun r₀ 1 (p.1.1, 3 * p.1.2 - 2)).2 := by ring
    rw [hz, Prod.mk.eta, cube21WarpFun_inv hr₀ (by linarith) one_pos (by norm_num)]
    exact Prod.ext rfl (by ring)
  right_inv p := Subtype.ext <| by
    dsimp only
    have hz : 3 * (((cube21WarpFun 1 r₀ (p.1.1, 3 * p.1.2 - 2)).2 + 2) / 3) - 2 =
        (cube21WarpFun 1 r₀ (p.1.1, 3 * p.1.2 - 2)).2 := by ring
    rw [hz, Prod.mk.eta, cube21WarpFun_inv one_pos (by norm_num) hr₀ (by linarith)]
    exact Prod.ext rfl (by ring)
  continuous_toFun := continuous_induced_rng.mpr <| by
    have hw : Continuous (fun p : S2Att3 => cube21WarpFun r₀ 1 (p.1.1, 3 * p.1.2 - 2)) :=
      (continuous_cube21WarpFun hr₀ (by linarith) one_pos (by norm_num)).comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_const.mul (continuous_snd.comp continuous_subtype_val)).sub continuous_const))
    exact (continuous_fst.comp hw).prodMk (((continuous_snd.comp hw).add continuous_const).div_const 3)
  continuous_invFun := continuous_induced_rng.mpr <| by
    have hw : Continuous (fun p : S2Att3 => cube21WarpFun 1 r₀ (p.1.1, 3 * p.1.2 - 2)) :=
      (continuous_cube21WarpFun one_pos (by norm_num) hr₀ (by linarith)).comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_const.mul (continuous_snd.comp continuous_subtype_val)).sub continuous_const))
    exact (continuous_fst.comp hw).prodMk (((continuous_snd.comp hw).add continuous_const).div_const 3)

lemma s2Att3CapStretchHomeo_symm_southCap {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ < 1)
    {x : Euc 2} (hx : supNorm x ≤ 1) :
    ((s2Att3CapStretchHomeo hr₀ hr₀1).symm
      ⟨(x, 1 / 3), hx, le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩).1 = (r₀ • x, 1 / 3) := by
  have hrx : supNorm (r₀ • x) ≤ r₀ := by
    rw [supNorm_smul, abs_of_pos hr₀]; nlinarith [supNorm_nonneg x]
  have hfwd : s2Att3CapStretchHomeo hr₀ hr₀1
      ⟨(r₀ • x, 1 / 3), hrx.trans hr₀1.le, le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩ =
      ⟨(x, 1 / 3), hx, le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩ := by
    apply Subtype.ext
    have h0 := modelH3CapStretchHomeo_apply_southCap hr₀ hr₀1 hrx
      (show supNorm (0 : Euc 2) ≤ 1 by rw [supNorm_zero]; norm_num)
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg (fun q : P5 => q.2.2) h0
    dsimp only at h1 h2
    rw [smul_smul, one_div_mul_cancel hr₀.ne', one_smul] at h1
    exact Prod.ext h1 h2
  exact congrArg (fun p : S2Att3 => p.1)
    ((s2Att3CapStretchHomeo hr₀ hr₀1).symm_apply_eq.mpr hfwd.symm)

/-- On the lower side wall `supNorm x = 1, 1/3 ≤ z ≤ 1/3 + 2 * r₀ / (4 - r₀)` (with `3 * r₀ < 1`),
`(s2Att3CapStretchHomeo hr₀ hr₀1).symm` maps `(x, z)` linearly onto the southern annulus
`((r₀ + (4 - r₀) * (z - 1/3)) • x, 1/3)`. -/
lemma s2Att3CapStretchHomeo_symm_lowerBand {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀3 : 3 * r₀ < 1)
    {x : Euc 2} (hx : supNorm x = 1) {z : ℝ} (hz1 : 1 / 3 ≤ z)
    (hz2 : z ≤ 1 / 3 + 2 * r₀ / (4 - r₀)) :
    have hr₀1 : r₀ < 1 := by linarith
    have hzle1 : z ≤ 1 := by
      have hden : (0 : ℝ) < 4 - r₀ := by linarith
      have : 2 * r₀ / (4 - r₀) ≤ 2 / 3 := (div_le_iff₀ hden).mpr (by linarith)
      linarith
    ((s2Att3CapStretchHomeo hr₀ hr₀1).symm ⟨(x, z), hx.le, hz1, hzle1, Or.inl hx⟩).1 =
      ((r₀ + (4 - r₀) * (z - 1 / 3)) • x, 1 / 3) := by
  intro hr₀1 hzle1
  have hden : (0 : ℝ) < 4 - r₀ := by linarith
  have hsn : supNorm21 (x, 3 * z - 2) = 1 :=
    (mem_S2Att3_iff_supNorm21_eq_one (x, z)).mp ⟨hx.le, hz1, hzle1, Or.inl hx⟩
  have hlat : lat21 (x, 3 * z - 2) = 3 * z := by
    unfold lat21
    by_cases h1 : 3 * z - 2 = -1
    · rw [ite_eq_left h1, hx]; linarith
    · have h2 : 3 * z - 2 ≠ 1 := by
        have : 2 * r₀ / (4 - r₀) < 2 / 3 := (div_lt_iff₀ hden).mpr (by linarith)
        linarith
      rw [ite_eq_right h1, ite_eq_right h2]; ring
  have hL : plLat 1 r₀ (3 * z) = r₀ + (4 - r₀) * (z - 1 / 3) := by
    unfold plLat
    by_cases h1 : 3 * z ≤ 1
    · have hz13 : z = 1 / 3 := by linarith
      rw [ite_eq_left h1, hz13]; ring
    · rw [ite_eq_right h1]; ring
  have hL_le1 : r₀ + (4 - r₀) * (z - 1 / 3) ≤ 1 := by
    have hmul : (4 - r₀) * (z - 1 / 3) ≤ 2 * r₀ := by
      have := mul_le_mul_of_nonneg_left (show z - 1 / 3 ≤ 2 * r₀ / (4 - r₀) by linarith) hden.le
      rwa [mul_div_cancel₀ _ hden.ne'] at this
    linarith
  have hw : cube21WarpFun 1 r₀ (x, 3 * z - 2) = ((r₀ + (4 - r₀) * (z - 1 / 3)) • x, -1) := by
    unfold cube21WarpFun
    rw [ite_eq_right (by rw [hsn]; exact one_ne_zero), hsn, div_one, one_smul, div_one]
    dsimp only; rw [one_smul, one_mul]
    unfold cube21BdryWarp
    rw [hlat, hL, ite_eq_left hL_le1, ite_eq_right (by rw [hx]; exact one_ne_zero), hx, div_one]
  change ((cube21WarpFun 1 r₀ (x, 3 * z - 2)).1, ((cube21WarpFun 1 r₀ (x, 3 * z - 2)).2 + 2) / 3) = _
  rw [hw]; exact Prod.ext rfl (by norm_num)

/-- Exact characterization of the preimage of `{z = 1/3 ∧ supNorm x ≤ c * r₀}` (`c ∈ {2, 3}`)
under `(s2Att3CapStretchHomeo hr₀ hr₀1).symm`. -/
lemma s2Att3CapStretchHomeo_symm_southDisk_iff {r₀ c : ℝ} (hr₀ : 0 < r₀) (hc1 : 1 ≤ c)
    (hcr : c * r₀ < 1) (p : S2Att3) :
    have hr₀1 : r₀ < 1 := by nlinarith
    (((s2Att3CapStretchHomeo hr₀ hr₀1).symm p).1.2 = 1 / 3 ∧
      supNorm ((s2Att3CapStretchHomeo hr₀ hr₀1).symm p).1.1 ≤ c * r₀) ↔
      p.1.2 ≤ 1 / 3 + (c - 1) * r₀ / (4 - r₀) := by
  intro hr₀1
  have hden : (0 : ℝ) < 4 - r₀ := by linarith
  set q := (s2Att3CapStretchHomeo hr₀ hr₀1).symm p
  have hpq : p = s2Att3CapStretchHomeo hr₀ hr₀1 q := ((s2Att3CapStretchHomeo hr₀ hr₀1).apply_symm_apply p).symm
  constructor
  · rintro ⟨hqz, hqx⟩
    have hsn : supNorm21 (q.1.1, 3 * q.1.2 - 2) = 1 :=
      (mem_S2Att3_iff_supNorm21_eq_one q.1).mp q.2
    have ht : 3 * q.1.2 - 2 = -1 := by rw [hqz]; norm_num
    have hlat : lat21 (q.1.1, 3 * q.1.2 - 2) = supNorm q.1.1 := by
      unfold lat21; rw [ite_eq_left ht]
    have hpz : p.1.2 = ((cube21BdryWarp r₀ 1 (q.1.1, -1)).2 + 2) / 3 := by
      rw [hpq]; change ((cube21WarpFun r₀ 1 (q.1.1, 3 * q.1.2 - 2)).2 + 2) / 3 = _
      unfold cube21WarpFun
      rw [ite_eq_right (by rw [hsn]; exact one_ne_zero), hsn, div_one, one_smul, div_one]
      dsimp only; rw [one_mul, ht]
    rw [hpz]
    by_cases hle : supNorm q.1.1 ≤ r₀
    · have hL : plLat r₀ 1 (lat21 (q.1.1, -1)) ≤ 1 := by
        unfold lat21; rw [ite_eq_left rfl]; unfold plLat; rw [ite_eq_left hle]
        have := mul_le_mul_of_nonneg_left hle (div_nonneg zero_le_one hr₀.le)
        rwa [one_div_mul_cancel hr₀.ne'] at this
      have hb2 : (cube21BdryWarp r₀ 1 (q.1.1, -1)).2 = -1 := by
        unfold cube21BdryWarp; rw [ite_eq_left hL]
      rw [hb2]
      have hnn : 0 ≤ (c - 1) * r₀ / (4 - r₀) := div_nonneg (mul_nonneg (by linarith) hr₀.le) hden.le
      linarith
    · push Not at hle
      have hL_eq : plLat r₀ 1 (lat21 (q.1.1, -1)) = 1 + (3 / (4 - r₀)) * (supNorm q.1.1 - r₀) := by
        unfold lat21; rw [ite_eq_left rfl]; unfold plLat; rw [ite_eq_right (not_le.mpr hle)]; ring
      have hL_gt1 : 1 < plLat r₀ 1 (lat21 (q.1.1, -1)) := by
        rw [hL_eq]; have : 0 < (3 / (4 - r₀)) * (supNorm q.1.1 - r₀) :=
          mul_pos (div_pos (by norm_num) hden) (by linarith)
        linarith
      have hL_le3 : plLat r₀ 1 (lat21 (q.1.1, -1)) ≤ 3 := by
        rw [hL_eq]
        have hmul : (3 / (4 - r₀)) * (supNorm q.1.1 - r₀) ≤ (3 / (4 - r₀)) * ((c - 1) * r₀) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by norm_num) hden.le)
        have hlt2 : (3 / (4 - r₀)) * ((c - 1) * r₀) ≤ 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hden]; nlinarith
        linarith
      have hb2 : (cube21BdryWarp r₀ 1 (q.1.1, -1)).2 = plLat r₀ 1 (lat21 (q.1.1, -1)) - 2 := by
        unfold cube21BdryWarp; rw [ite_eq_right (not_le.mpr hL_gt1), ite_eq_left hL_le3]
      rw [hb2, hL_eq]
      have hmul : (supNorm q.1.1 - r₀) / (4 - r₀) ≤ (c - 1) * r₀ / (4 - r₀) :=
        div_le_div_of_nonneg_right (by linarith) hden.le
      have hring : (1 + 3 / (4 - r₀) * (supNorm q.1.1 - r₀) - 2 + 2) / 3 =
          1 / 3 + (supNorm q.1.1 - r₀) / (4 - r₀) := by ring
      rw [hring]; linarith
  · intro hpz
    by_cases h13 : p.1.2 = 1 / 3
    · have hpEq : p = ⟨(p.1.1, 1 / 3), p.2.1, le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩ :=
        Subtype.ext (Prod.ext rfl h13)
      have hqEq : q.1 = (r₀ • p.1.1, 1 / 3) := by
        change ((s2Att3CapStretchHomeo hr₀ hr₀1).symm p).1 = _
        rw [hpEq]; exact s2Att3CapStretchHomeo_symm_southCap hr₀ hr₀1 p.2.1
      rw [hqEq]; refine ⟨rfl, ?_⟩
      rw [supNorm_smul, abs_of_pos hr₀]
      have : r₀ * supNorm p.1.1 ≤ r₀ := by nlinarith [p.2.1, supNorm_nonneg p.1.1]
      nlinarith
    · have hp_gt : 1 / 3 < p.1.2 := lt_of_le_of_ne p.2.2.1 (Ne.symm h13)
      have hp_lt1 : p.1.2 < 1 := by
        have : (c - 1) * r₀ / (4 - r₀) < 2 / 3 := (div_lt_iff₀ hden).mpr (by nlinarith)
        linarith
      have hx1 : supNorm p.1.1 = 1 := by
        rcases p.2.2.2.2 with h1 | h2 | h3
        · exact h1
        · linarith
        · linarith
      have hsn : supNorm21 (p.1.1, 3 * p.1.2 - 2) = 1 :=
        (mem_S2Att3_iff_supNorm21_eq_one p.1).mp p.2
      have hlat : lat21 (p.1.1, 3 * p.1.2 - 2) = 3 * p.1.2 := by
        unfold lat21; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]; ring
      have hL : plLat 1 r₀ (3 * p.1.2) = r₀ + (4 - r₀) * (p.1.2 - 1 / 3) := by
        unfold plLat; rw [ite_eq_right (by linarith)]; ring
      have hL_le : r₀ + (4 - r₀) * (p.1.2 - 1 / 3) ≤ c * r₀ := by
        have hmul : (4 - r₀) * (p.1.2 - 1 / 3) ≤ (c - 1) * r₀ := by
          have := mul_le_mul_of_nonneg_left (show p.1.2 - 1 / 3 ≤ (c - 1) * r₀ / (4 - r₀) by linarith) hden.le
          rwa [mul_div_cancel₀ _ hden.ne'] at this
        linarith
      have hL_le1 : r₀ + (4 - r₀) * (p.1.2 - 1 / 3) ≤ 1 := hL_le.trans hcr.le
      have hw : cube21WarpFun 1 r₀ (p.1.1, 3 * p.1.2 - 2) =
          ((r₀ + (4 - r₀) * (p.1.2 - 1 / 3)) • p.1.1, -1) := by
        unfold cube21WarpFun
        rw [ite_eq_right (by rw [hsn]; exact one_ne_zero), hsn, div_one, one_smul, div_one]
        dsimp only; rw [one_smul, one_mul]
        unfold cube21BdryWarp
        rw [hlat, hL, ite_eq_left hL_le1, ite_eq_right (by rw [hx1]; exact one_ne_zero), hx1, div_one]
      have hqEq : q.1 = ((r₀ + (4 - r₀) * (p.1.2 - 1 / 3)) • p.1.1, 1 / 3) := by
        change ((cube21WarpFun 1 r₀ (p.1.1, 3 * p.1.2 - 2)).1,
          ((cube21WarpFun 1 r₀ (p.1.1, 3 * p.1.2 - 2)).2 + 2) / 3) = _
        rw [hw]; exact Prod.ext rfl (by norm_num)
      rw [hqEq]; refine ⟨rfl, ?_⟩
      rw [supNorm_smul, abs_of_pos (by nlinarith), hx1, mul_one]
      exact hL_le

private lemma plTwoKnot_le_b2_iff {a₁ a₂ b₁ b₂ s : ℝ}
    (ha1 : 0 < a₁) (ha12 : a₁ < a₂) (_ha2 : a₂ < 7 / 4)
    (hb1 : 0 < b₁) (hb12 : b₁ < b₂) (hb2 : b₂ < 7 / 4) :
    plTwoKnot a₁ a₂ b₁ b₂ s ≤ b₂ ↔ s ≤ a₂ := by
  unfold plTwoKnot
  by_cases h1 : s ≤ a₁
  · rw [ite_eq_left h1]
    have hle : (b₁ / a₁) * s ≤ b₁ := by
      have := mul_le_mul_of_nonneg_left h1 (div_nonneg hb1.le ha1.le)
      rwa [div_mul_cancel₀ _ ha1.ne'] at this
    exact ⟨fun _ => h1.trans ha12.le, fun _ => hle.trans hb12.le⟩
  · rw [ite_eq_right h1]; push Not at h1
    by_cases h2 : s ≤ a₂
    · rw [ite_eq_left h2]
      have hle : b₁ + ((b₂ - b₁) / (a₂ - a₁)) * (s - a₁) ≤ b₂ := by
        have := mul_le_mul_of_nonneg_left (show s - a₁ ≤ a₂ - a₁ by linarith)
          (div_nonneg (show (0 : ℝ) ≤ b₂ - b₁ by linarith) (show (0 : ℝ) ≤ a₂ - a₁ by linarith))
        rw [div_mul_cancel₀ _ (by linarith : a₂ - a₁ ≠ 0)] at this; linarith
      exact ⟨fun _ => h2, fun _ => hle⟩
    · rw [ite_eq_right h2]; push Not at h2
      by_cases h3 : s ≤ 7 / 4
      · rw [ite_eq_left h3]
        have hgt : b₂ < b₂ + ((7 / 4 - b₂) / (7 / 4 - a₂)) * (s - a₂) := by
          have : 0 < ((7 / 4 - b₂) / (7 / 4 - a₂)) * (s - a₂) :=
            mul_pos (div_pos (by linarith) (by linarith)) (by linarith)
          linarith
        exact ⟨fun h => False.elim (by linarith), fun h => False.elim (by linarith)⟩
      · rw [ite_eq_right h3]; push Not at h3
        exact ⟨fun h => False.elim (by linarith), fun h => False.elim (by linarith)⟩

private lemma plTwoKnot_shrink_expand_cancel {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    {G_y : GlobalIsotopy (Euc 2 × Euc 2)}
    (hGy_lo : ∀ (x y : Euc 2), supNorm x ≤ 3 / 2 → supNorm y ≤ δ →
      G_y.homeo 1 (x, y) = (x, (1 / δ) • y))
    (hGy_mid : ∀ (x y : Euc 2), supNorm x ≤ 3 / 2 → δ ≤ supNorm y → supNorm y ≤ 2 * δ →
      G_y.homeo 1 (x, y) = (x, ((1 + (supNorm y - δ) / (2 * δ)) / supNorm y) • y))
    {x y : Euc 2} (hx : supNorm x ≤ 3 / 2) (hy : supNorm y ≤ 3 / 2) :
    G_y.homeo 1 (x, plTwoKnotRatio 1 (3 / 2) δ (2 * δ) (supNorm y) • y) = (x, y) := by
  have hpos := plTwoKnotRatio_pos (a₁ := 1) (a₂ := 3 / 2) (b₁ := δ) (b₂ := 2 * δ) (s := supNorm y)
    one_pos (by norm_num) (by norm_num) hδ0 (by linarith) (by linarith)
  set y' := plTwoKnotRatio 1 (3 / 2) δ (2 * δ) (supNorm y) • y
  have hsn_y' : supNorm y' = plTwoKnot 1 (3 / 2) δ (2 * δ) (supNorm y) := by
    dsimp only [y']; rw [supNorm_smul, abs_of_pos hpos, plTwoKnotRatio_mul one_pos]
  by_cases hy1 : supNorm y ≤ 1
  · have hy'_eq : y' = δ • y := by
      dsimp only [y']; unfold plTwoKnotRatio; rw [ite_eq_left hy1, div_one]
    have hsn_le : supNorm y' ≤ δ := by
      rw [hy'_eq, supNorm_smul, abs_of_pos hδ0]; nlinarith [supNorm_nonneg y]
    rw [hGy_lo x y' hx hsn_le, hy'_eq, smul_smul, one_div_mul_cancel hδ0.ne', one_smul]
  · push Not at hy1
    have hpl : plTwoKnot 1 (3 / 2) δ (2 * δ) (supNorm y) = δ + 2 * δ * (supNorm y - 1) := by
      unfold plTwoKnot; rw [ite_eq_right (not_le.mpr hy1), ite_eq_left hy]; ring
    have hsn_lo : δ ≤ supNorm y' := by rw [hsn_y', hpl]; nlinarith
    have hsn_hi : supNorm y' ≤ 2 * δ := by rw [hsn_y', hpl]; nlinarith
    have hsn_pos : 0 < supNorm y' := lt_of_lt_of_le hδ0 hsn_lo
    rw [hGy_mid x y' hx hsn_lo hsn_hi]
    congr 1
    have hnum : 1 + (supNorm y' - δ) / (2 * δ) = supNorm y := by
      rw [hsn_y', hpl]; field_simp [hδ0.ne']; ring
    rw [hnum]
    have hrat : y' = (supNorm y' / supNorm y) • y := by
      change plTwoKnotRatio 1 (3 / 2) δ (2 * δ) (supNorm y) • y = _
      rw [hsn_y']; unfold plTwoKnotRatio; rw [ite_eq_right (not_le.mpr hy1)]
    have hmul : (supNorm y / supNorm y') * (supNorm y' / supNorm y) = 1 := by
      field_simp [hsn_pos.ne', (by linarith : (0 : ℝ) < supNorm y).ne']
    conv_lhs => rhs; rw [hrat]
    rw [smul_smul, hmul, one_smul]

/-- **Pre-Isotopy 5D 2/3-Handle Cobordism Data (`Smooth23HandleCobordism5D`)**:
A 5D cobordism `W` with middle collar `C : CobordismMiddleCollar W M_mid`, internal upper
bottom collar `U_bot : UpperBottomCollar C`, lower 2-handles `lo`, upper 3-handles `hi`,
extended belt/attaching tubes (`extBelt2`, `extAttach3` of radius 2), exterior flows
(`flowLo`, `flowHi`), top belt embeddings `hiBelt3`, and natural seam-exclusivity properties —
ready for ANY purely topological open-fix geometrically transverse isotopy `F : GlobalIsotopy M_mid`! -/
structure Smooth23HandleCobordism5D
    (W M₀ M_mid M₁ ι κ : Type*)
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁] where
  C : CobordismMiddleCollar W M_mid
  U_bot : UpperBottomCollar C
  lo : Lower2HandleCobordism5D C.lower M₀ M_mid ι
  hi : Upper3HandleCobordism5D C.upper M_mid M₁ κ
  lo_topEmb : ∀ m : M_mid, (lo.topEmb m).1 = (C.collarHomeo.symm (m, 0)).1
  hi_botEmb : ∀ m : M_mid, hi.botEmb m = (U_bot.uColHomeo.symm (m, 0)).1
  flowLo : (ExtLoM0 lo : Set M₀) ≃ₜ (ExtLoMid lo : Set M_mid)
  flowLo_collar : ∀ m : (ExtLoM0 lo : Set M₀),
    (lo.collarLoHomeo.symm (m.1, ⟨1 / 3, by norm_num, le_rfl⟩)).1.1 = (lo.topEmb (flowLo m).1).1
  flowLo_attach2 : ∀ (i : ι) (q : ModelA2) (hB2 : q.1 ∈ ModelBelt2)
      (hm : (lo.attach2 i q).1 ∈ ExtLoM0 lo),
    (flowLo ⟨(lo.attach2 i q).1, hm⟩).1 = lo.belt2 i ⟨q.1, hB2⟩
  hiBelt3 : κ → ModelBelt3 → M₁
  continuous_hiBelt3 : ∀ j, Continuous (hiBelt3 j)
  injective_hiBelt3 : ∀ j, Function.Injective (hiBelt3 j)
  disjoint_hiBelt3 : Pairwise (Disjoint on fun j => Set.range (hiBelt3 j))
  locallyFinite_hiBelt3 : LocallyFinite (fun j => Set.range (hiBelt3 j))
  hiBelt3_collar : ∀ (j : κ) (q : ModelBelt3),
    (hi.collarHiHomeo.symm (hiBelt3 j q, 0)).1.1 = ((hi.h3Chart j).symm ⟨q.1, q.2.1⟩).1.1
  flowHi : (ExtHiMid hi : Set M_mid) ≃ₜ (ExtHiM1 hiBelt3 : Set M₁)
  flowHi_collar : ∀ m : (ExtHiMid hi : Set M_mid),
    (hi.collarHiHomeo.symm ((flowHi m).1, 0)).1.1 = (hi.botEmb m.1).1
  flowHi_attach3 : ∀ (j : κ) (q : ModelAttach3) (hB3 : q.1 ∈ ModelBelt3)
      (hm : (hi.attach3 j q).1 ∈ ExtHiMid hi),
    (flowHi ⟨(hi.attach3 j q).1, hm⟩).1 = hiBelt3 j ⟨q.1, hB3⟩
  extBelt2 : ι → Cube2R2 × S2Belt → M_mid
  continuous_extBelt2 : ∀ i, Continuous (extBelt2 i)
  injective_extBelt2 : ∀ i, Function.Injective (extBelt2 i)
  disjoint_extBelt2 : Pairwise (Disjoint on fun i => Set.range (extBelt2 i))
  locallyFinite_extBelt2 : LocallyFinite (fun i => Set.range (extBelt2 i))
  extBelt2_eq_belt2 : ∀ (i : ι) (q : ModelBelt2),
    extBelt2 i (⟨q.1.1, q.2.1.1.trans (by norm_num)⟩,
      ⟨(q.1.2.1, q.1.2.2), q.2.1.2.1, q.2.1.2.2.1, q.2.1.2.2.2, q.2.2⟩) = lo.belt2 i q
  extAttach3 : κ → S2Att3 × Cube2R2 → M_mid
  continuous_extAttach3 : ∀ j, Continuous (extAttach3 j)
  injective_extAttach3 : ∀ j, Function.Injective (extAttach3 j)
  disjoint_extAttach3 : Pairwise (Disjoint on fun j => Set.range (extAttach3 j))
  locallyFinite_extAttach3 : LocallyFinite (fun j => Set.range (extAttach3 j))
  extAttach3_eq_attach3 : ∀ (j : κ) (q : ModelAttach3),
    extAttach3 j (⟨(q.1.1, q.1.2.2), q.2.1.1, q.2.1.2.2.1, q.2.1.2.2.2, q.2.2⟩,
      ⟨q.1.2.1, q.2.1.2.1.trans (by norm_num)⟩) = (hi.attach3 j q).1
  lo_collar_inter_H2 : ∀ (i : ι) (m : M₀) (t : Icc (0 : ℝ) (1 / 3)) (q : ModelH2),
    (lo.collarLoHomeo.symm (m, t)).1.1 = ((lo.h2Chart i).symm q).1.1 →
      ∃ hA2 : q.1 ∈ ModelA2, t.1 = 1 / 3 ∧ m = (lo.attach2 i ⟨q.1, hA2⟩).1
  lo_collar_inter_topEmb : ∀ (m : M₀) (t : Icc (0 : ℝ) (1 / 3)) (m_mid : M_mid),
    (lo.collarLoHomeo.symm (m, t)).1.1 = (lo.topEmb m_mid).1 →
      t.1 = 1 / 3 ∧ ∃ hm : m ∈ ExtLoM0 lo, (flowLo ⟨m, hm⟩).1 = m_mid
  lo_H2_inter_topEmb : ∀ (i : ι) (q : ModelH2) (m_mid : M_mid),
    ((lo.h2Chart i).symm q).1.1 = (lo.topEmb m_mid).1 →
      ∃ hB2 : q.1 ∈ ModelBelt2, lo.belt2 i ⟨q.1, hB2⟩ = m_mid
  hi_collar_inter_H3 : ∀ (j : κ) (m₁ : M₁) (s : unitInterval) (q : ModelH3),
    (hi.collarHiHomeo.symm (m₁, s)).1.1 = ((hi.h3Chart j).symm q).1.1 →
      ∃ hB3 : q.1 ∈ ModelBelt3, s = 0 ∧ m₁ = hiBelt3 j ⟨q.1, hB3⟩
  hi_collar_inter_botEmb : ∀ (m₁ : M₁) (s : unitInterval) (m_mid : M_mid),
    (hi.collarHiHomeo.symm (m₁, s)).1.1 = (hi.botEmb m_mid).1 →
      s = 0 ∧ ∃ hm : m_mid ∈ ExtHiMid hi, (flowHi ⟨m_mid, hm⟩).1 = m₁
  hi_H3_inter_botEmb : ∀ (j : κ) (q : ModelH3) (m_mid : M_mid),
    ((hi.h3Chart j).symm q).1.1 = (hi.botEmb m_mid).1 →
      ∃ hA3 : q.1 ∈ ModelAttach3, (hi.attach3 j ⟨q.1, hA3⟩).1 = m_mid

namespace Smooth23HandleCobordism5D

variable {W M₀ M_mid M₁ ι κ : Type*}
variable [TopologicalSpace W] [T2Space W]
variable [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
variable [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
variable [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

/-- Core belt 2-sphere `S_i ⊆ M_mid` of the `i`-th 2-handle. -/
def beltSphere2 (S : Smooth23HandleCobordism5D W M₀ M_mid M₁ ι κ) (i : ι) : Set M_mid :=
  Set.range fun s : S2Belt => S.extBelt2 i (⟨0, by change supNorm (0 : Euc 2) ≤ 2; rw [supNorm_zero]; norm_num⟩, s)

/-- Core attaching 2-sphere `T_j ⊆ M_mid` of the `j`-th 3-handle. -/
def attachSphere3 (S : Smooth23HandleCobordism5D W M₀ M_mid M₁ ι κ) (j : κ) : Set M_mid :=
  Set.range fun p : S2Att3 => S.extAttach3 j (p, ⟨0, by change supNorm (0 : Euc 2) ≤ 2; rw [supNorm_zero]; norm_num⟩)

/-- Reparametrize the upper 3-handles of `S` by product homeomorphisms `e j : ModelH3 ≃ₜ ModelH3`
whose action on `(x, z)` is `eS j : S2Att3 ≃ₜ S2Att3` and on `y` is a `supNorm`-preserving
`eY j : Cube2R2 ≃ₜ Cube2R2`. Preserves `attachSphere3 j`, `C`, `U_bot`, `lo`, `extBelt2`, `flowLo`! -/
def reparamH3Prod (S : Smooth23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (e : κ → ModelH3 ≃ₜ ModelH3)
    (he_Att3 : ∀ j (q : ModelH3), (e j q).1 ∈ ModelAttach3 ↔ q.1 ∈ ModelAttach3)
    (he_Belt3 : ∀ j (q : ModelH3), (e j q).1 ∈ ModelBelt3 ↔ q.1 ∈ ModelBelt3)
    (eS : κ → S2Att3 ≃ₜ S2Att3)
    (eY : κ → Cube2R2 ≃ₜ Cube2R2)
    (heY_sn : ∀ j (y : Cube2R2), supNorm (eY j y).1 = supNorm y.1)
    (hcompat : ∀ j (q : ModelAttach3),
      (((e j).symm ⟨q.1, q.2.1⟩).1.1, ((e j).symm ⟨q.1, q.2.1⟩).1.2.2) =
        ((eS j).symm ⟨(q.1.1, q.1.2.2), q.2.1.1, q.2.1.2.2.1, q.2.1.2.2.2, q.2.2⟩).1 ∧
      ((e j).symm ⟨q.1, q.2.1⟩).1.2.1 = ((eY j).symm ⟨q.1.2.1, q.2.1.2.1.trans (by norm_num)⟩).1) :
    Smooth23HandleCobordism5D W M₀ M_mid M₁ ι κ := by
  have he_symm_Att3 : ∀ j (q : ModelH3), ((e j).symm q).1 ∈ ModelAttach3 ↔ q.1 ∈ ModelAttach3 := fun j q => by
    have := (he_Att3 j ((e j).symm q)).symm; rwa [(e j).apply_symm_apply] at this
  have he_symm_Belt3 : ∀ j (q : ModelH3), ((e j).symm q).1 ∈ ModelBelt3 ↔ q.1 ∈ ModelBelt3 := fun j q => by
    have := (he_Belt3 j ((e j).symm q)).symm; rwa [(e j).apply_symm_apply] at this
  have heY_symm_sn : ∀ j (y : Cube2R2), supNorm ((eY j).symm y).1 = supNorm y.1 := fun j y => by
    have := (heY_sn j ((eY j).symm y)).symm; rwa [(eY j).apply_symm_apply] at this
  let hi' := S.hi.reparamH3 e he_Att3
  let hiBelt3' : κ → ModelBelt3 → M₁ := fun j q =>
    S.hiBelt3 j ⟨((e j).symm ⟨q.1, q.2.1⟩).1, (he_symm_Belt3 j ⟨q.1, q.2.1⟩).mpr q.2⟩
  have hExtMid_eq : ExtHiMid hi' = ExtHiMid S.hi := by
    ext m; simp only [ExtHiMid, mem_compl_iff, mem_iUnion, mem_image, Function.comp_apply]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨j, q, hylt, hqm⟩
      refine ⟨j, ⟨((e j).symm ⟨q.1, q.2.1⟩).1, (he_symm_Att3 j ⟨q.1, q.2.1⟩).mpr q.2⟩, ?_, hqm⟩
      change supNorm ((e j).symm ⟨q.1, q.2.1⟩).1.2.1 < 1
      rw [(hcompat j q).2, heY_symm_sn]; exact hylt
    · rintro ⟨j, q, hylt, hqm⟩
      let q' : ModelAttach3 := ⟨(e j ⟨q.1, q.2.1⟩).1, (he_Att3 j ⟨q.1, q.2.1⟩).mpr q.2⟩
      have hback : (⟨((e j).symm ⟨q'.1, q'.2.1⟩).1, (he_symm_Att3 j ⟨q'.1, q'.2.1⟩).mpr q'.2⟩ : ModelAttach3) = q :=
        Subtype.ext (congrArg (fun x : ModelH3 => x.1) ((e j).symm_apply_apply ⟨q.1, q.2.1⟩))
      refine ⟨j, q', ?_, ?_⟩
      · change supNorm q'.1.2.1 < 1
        have hsn : supNorm q'.1.2.1 = supNorm ((e j).symm ⟨q'.1, q'.2.1⟩).1.2.1 := by
          rw [(hcompat j q').2, heY_symm_sn]
        rw [hsn, congrArg (fun r : ModelAttach3 => r.1.2.1) hback]; exact hylt
      · change (S.hi.attach3 j ⟨((e j).symm ⟨q'.1, q'.2.1⟩).1, _⟩).1 = m
        rw [hback]; exact hqm
  have hExtM1_eq : ExtHiM1 hiBelt3' = ExtHiM1 S.hiBelt3 := by
    ext m₁; simp only [ExtHiM1, mem_compl_iff, mem_iUnion, mem_image]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨j, q, hNotA3, hqm⟩
      refine ⟨j, ⟨((e j).symm ⟨q.1, q.2.1⟩).1, (he_symm_Belt3 j ⟨q.1, q.2.1⟩).mpr q.2⟩, ?_, hqm⟩
      intro hA3; exact hNotA3 ((he_symm_Att3 j ⟨q.1, q.2.1⟩).mp hA3)
    · rintro ⟨j, q, hNotA3, hqm⟩
      let q' : ModelBelt3 := ⟨(e j ⟨q.1, q.2.1⟩).1, (he_Belt3 j ⟨q.1, q.2.1⟩).mpr q.2⟩
      have hback : (⟨((e j).symm ⟨q'.1, q'.2.1⟩).1, (he_symm_Belt3 j ⟨q'.1, q'.2.1⟩).mpr q'.2⟩ : ModelBelt3) = q :=
        Subtype.ext (congrArg (fun x : ModelH3 => x.1) ((e j).symm_apply_apply ⟨q.1, q.2.1⟩))
      refine ⟨j, q', fun hA3 => hNotA3 (hback ▸ (he_symm_Att3 j ⟨q'.1, q'.2.1⟩).mpr hA3), ?_⟩
      dsimp only [hiBelt3']; rw [hback]; exact hqm
  exact
    { C := S.C
      U_bot := S.U_bot
      lo := S.lo
      hi := hi'
      lo_topEmb := S.lo_topEmb
      hi_botEmb := S.hi_botEmb
      flowLo := S.flowLo
      flowLo_collar := S.flowLo_collar
      flowLo_attach2 := S.flowLo_attach2
      hiBelt3 := hiBelt3'
      continuous_hiBelt3 := fun j => (S.continuous_hiBelt3 j).comp
        (((continuous_subtype_val.comp ((e j).symm.continuous.comp
          (continuous_subtype_val.subtype_mk fun q : ModelBelt3 => q.2.1)))).subtype_mk _)
      injective_hiBelt3 := fun j q₁ q₂ h => by
        have h1 := S.injective_hiBelt3 j h
        exact Subtype.ext (congrArg (fun x : ModelH3 => x.1)
          ((e j).symm.injective (Subtype.ext (congrArg (fun r : ModelBelt3 => r.1) h1))))
      disjoint_hiBelt3 := fun j₁ j₂ hne => Set.disjoint_left.mpr fun _ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ =>
        Set.disjoint_left.mp (S.disjoint_hiBelt3 hne) ⟨_, hq₁⟩ ⟨_, hq₂⟩
      locallyFinite_hiBelt3 := S.locallyFinite_hiBelt3.subset fun j _ ⟨q, hq⟩ => ⟨_, hq⟩
      hiBelt3_collar := fun j q => S.hiBelt3_collar j ⟨((e j).symm ⟨q.1, q.2.1⟩).1, (he_symm_Belt3 j ⟨q.1, q.2.1⟩).mpr q.2⟩
      flowHi := (Homeomorph.setCongr hExtMid_eq).trans (S.flowHi.trans (Homeomorph.setCongr hExtM1_eq.symm))
      flowHi_collar := fun m => S.flowHi_collar ⟨m.1, hExtMid_eq ▸ m.2⟩
      flowHi_attach3 := fun j q hB3 hm =>
        S.flowHi_attach3 j ⟨((e j).symm ⟨q.1, q.2.1⟩).1, (he_symm_Att3 j ⟨q.1, q.2.1⟩).mpr q.2⟩
          ((he_symm_Belt3 j ⟨q.1, q.2.1⟩).mpr hB3) (hExtMid_eq ▸ hm)
      extBelt2 := S.extBelt2
      continuous_extBelt2 := S.continuous_extBelt2
      injective_extBelt2 := S.injective_extBelt2
      disjoint_extBelt2 := S.disjoint_extBelt2
      locallyFinite_extBelt2 := S.locallyFinite_extBelt2
      extBelt2_eq_belt2 := S.extBelt2_eq_belt2
      extAttach3 := fun j p => S.extAttach3 j ((eS j).symm p.1, (eY j).symm p.2)
      continuous_extAttach3 := fun j => (S.continuous_extAttach3 j).comp
        (((eS j).symm.continuous.comp continuous_fst).prodMk ((eY j).symm.continuous.comp continuous_snd))
      injective_extAttach3 := fun j p₁ p₂ h => by
        have h1 := S.injective_extAttach3 j h
        exact Prod.ext ((eS j).symm.injective (congrArg Prod.fst h1))
          ((eY j).symm.injective (congrArg Prod.snd h1))
      disjoint_extAttach3 := fun j₁ j₂ hne => Set.disjoint_left.mpr fun _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ =>
        Set.disjoint_left.mp (S.disjoint_extAttach3 hne) ⟨_, hp₁⟩ ⟨_, hp₂⟩
      locallyFinite_extAttach3 := S.locallyFinite_extAttach3.subset fun j _ ⟨p, hp⟩ => ⟨_, hp⟩
      extAttach3_eq_attach3 := fun j q => by
        let q' : ModelAttach3 := ⟨((e j).symm ⟨q.1, q.2.1⟩).1, (he_symm_Att3 j ⟨q.1, q.2.1⟩).mpr q.2⟩
        have hEq := S.extAttach3_eq_attach3 j q'
        refine (congrArg (S.extAttach3 j) (Prod.ext (Subtype.ext (hcompat j q).1.symm)
          (Subtype.ext (hcompat j q).2.symm))).trans hEq
      lo_collar_inter_H2 := S.lo_collar_inter_H2
      lo_collar_inter_topEmb := S.lo_collar_inter_topEmb
      lo_H2_inter_topEmb := S.lo_H2_inter_topEmb
      hi_collar_inter_H3 := fun j m₁ s q hEq => by
        obtain ⟨hB3', hs, hm₁⟩ := S.hi_collar_inter_H3 j m₁ s ((e j).symm q) hEq
        have hB3 : q.1 ∈ ModelBelt3 := (he_symm_Belt3 j q).mp hB3'
        exact ⟨hB3, hs, hm₁⟩
      hi_collar_inter_botEmb := fun m₁ s m_mid hEq => by
        obtain ⟨hs, hm, hfl⟩ := S.hi_collar_inter_botEmb m₁ s m_mid hEq
        exact ⟨hs, hExtMid_eq.symm ▸ hm, hfl⟩
      hi_H3_inter_botEmb := fun j q m_mid hEq => by
        obtain ⟨hA3', hatt⟩ := S.hi_H3_inter_botEmb j ((e j).symm q) m_mid hEq
        exact ⟨(he_symm_Att3 j q).mp hA3', hatt⟩ }

/-- **In-Place Collar-Absorption Builder to `Aligned23HandleData`**:
Given ANY `S : Smooth23HandleCobordism5D`, bijection `perm : ι ≃ κ`, cutoff `z_c i ∈ (1/3, 2/3)`,
and ANY purely topological `H_tot : GlobalIsotopy M_mid` whose pushed-forward tubes
`H_tot.homeo 1 ∘ S.extAttach3` satisfy the 3 alignment equations, absorbs `H_tot` in-place via
`S.hi.absorbTwistedCollar S.C S.U_bot H_tot` and directly constructs `Aligned23HandleData`! -/
def toAligned23HandleData (S : Smooth23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (perm : ι ≃ κ) (H_tot : GlobalIsotopy M_mid)
    (z_c : ι → ℝ) (hz_c_gt : ∀ i, 1 / 3 < z_c i) (hz_c_lt : ∀ i, z_c i < 2 / 3)
    (h_southCap : ∀ (i : ι) (x : Euc 2) (hx : supNorm x ≤ 1) (y : Cube2R2), supNorm y.1 ≤ 5 / 4 →
      H_tot.homeo 1 (S.extAttach3 (perm i) (⟨(x, 1 / 3), hx, le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩, y)) =
        S.extBelt2 i (⟨x, hx.trans (by norm_num)⟩, psiS2 y))
    (h_lowerCollar : ∀ (i : ι) (x : Euc 2) (hx : supNorm x = 1) (z : ℝ)
        (hz1 : 1 / 3 ≤ z) (hz2 : z ≤ z_c i) (y : Cube2R2), supNorm y.1 ≤ 5 / 4 →
      H_tot.homeo 1 (S.extAttach3 (perm i) (⟨(x, z), hx.le, hz1, hz2.trans (by linarith [hz_c_lt i]), Or.inl hx⟩, y)) =
        S.extBelt2 i (⟨(1 + (1 / 4) * ((z - 1 / 3) / (z_c i - 1 / 3))) • x, by
          change supNorm _ ≤ 2
          have hu0 : 0 ≤ (z - 1 / 3) / (z_c i - 1 / 3) := div_nonneg (by linarith) (by linarith [hz_c_gt i])
          have hu1 : (z - 1 / 3) / (z_c i - 1 / 3) ≤ 1 := (div_le_one (by linarith [hz_c_gt i])).mpr (by linarith)
          rw [supNorm_smul, abs_of_pos (by linarith), hx, mul_one]; linarith⟩, psiS2 y))
    (h_master_disj : ∀ (i k : ι) (p : S2Att3) (y : Cube2R2), supNorm y.1 ≤ 5 / 4 →
      ∀ (x : Cube2R2) (s : S2Belt), supNorm x.1 ≤ 5 / 4 →
        H_tot.homeo 1 (S.extAttach3 (perm k) (p, y)) = S.extBelt2 i (x, s) → k = i ∧ p.1.2 ≤ z_c i) :
    Aligned23HandleData W M₀ M_mid M₁ ι κ := by
  let eAbs := inPlaceCollarAbsorbHomeo S.C S.U_bot H_tot
  let hiAbs := S.hi.absorbTwistedCollar S.C S.U_bot H_tot
  have hExtAbs_iff : ∀ m : M_mid, m ∈ ExtHiMid hiAbs ↔ (H_tot.homeo 1).symm m ∈ ExtHiMid S.hi := fun m => by
    simp only [ExtHiMid, mem_compl_iff, mem_iUnion, mem_image, Function.comp_apply]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨j, q, hylt, hEq⟩
      refine ⟨j, q, hylt, ?_⟩
      exact ((H_tot.homeo 1).symm_apply_eq.mpr hEq.symm).symm
    · rintro ⟨j, q, hylt, hEq⟩
      refine ⟨j, q, hylt, ?_⟩
      change H_tot.homeo 1 (S.hi.attach3 j q).1 = m
      exact (H_tot.homeo 1).eq_symm_apply.mp hEq
  let eExt : (ExtHiMid hiAbs : Set M_mid) ≃ₜ (ExtHiMid S.hi : Set M_mid) :=
    { toFun := fun m => ⟨(H_tot.homeo 1).symm m.1, (hExtAbs_iff m.1).mp m.2⟩
      invFun := fun m => ⟨H_tot.homeo 1 m.1, (hExtAbs_iff (H_tot.homeo 1 m.1)).mpr (by
        rw [(H_tot.homeo 1).symm_apply_apply]; exact m.2)⟩
      left_inv := fun m => Subtype.ext ((H_tot.homeo 1).apply_symm_apply m.1)
      right_inv := fun m => Subtype.ext ((H_tot.homeo 1).symm_apply_apply m.1)
      continuous_toFun := ((H_tot.homeo 1).symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((H_tot.homeo 1).continuous.comp continuous_subtype_val).subtype_mk _ }
  exact
    { W_lo := S.C.lower
      W_hi := S.C.collar ∪ S.C.upper
      isClosed_W_lo := S.C.isClosed_lower
      isClosed_W_hi := S.C.isClosed_collar.union S.C.isClosed_upper
      cover_W := by rw [← Set.union_assoc]; exact S.C.cover
      lo := S.lo
      hi := hiAbs
      mid_agree := fun m => (S.lo_topEmb m).trans (S.hi.absorbTwistedCollar_botEmb S.C S.U_bot S.hi_botEmb H_tot m).symm
      topEmb_inj := fun m₁ m₂ h => by
        have h1 : (S.C.collarHomeo.symm (m₁, 0)).1 = (S.C.collarHomeo.symm (m₂, 0)).1 :=
          (S.lo_topEmb m₁).symm.trans ((congrArg (fun x : S.C.lower => x.1) h).trans (S.lo_topEmb m₂))
        exact congrArg Prod.fst (S.C.collarHomeo.symm.injective (Subtype.ext h1))
      inter_W_lo_W_hi := fun w hw_lo hw_hi => by
        rcases hw_hi with hw_col | hw_up
        · have ht0 : (S.C.collarHomeo ⟨w, hw_col⟩).2 = 0 := (S.C.inter_lower_collar ⟨w, hw_col⟩).mp hw_lo
          refine ⟨(S.C.collarHomeo ⟨w, hw_col⟩).1, (S.lo_topEmb _).trans ?_⟩
          have hp : ((S.C.collarHomeo ⟨w, hw_col⟩).1, (0 : unitInterval)) = S.C.collarHomeo ⟨w, hw_col⟩ :=
            Prod.ext rfl ht0.symm
          rw [hp, S.C.collarHomeo.symm_apply_apply]
        · exact False.elim (Set.disjoint_left.mp S.C.disjoint_lower_upper hw_lo hw_up)
      perm := perm
      flowLo := S.flowLo
      flowLo_collar := S.flowLo_collar
      flowLo_attach2 := S.flowLo_attach2
      hiBelt3 := S.hiBelt3
      continuous_hiBelt3 := S.continuous_hiBelt3
      injective_hiBelt3 := S.injective_hiBelt3
      disjoint_hiBelt3 := S.disjoint_hiBelt3
      locallyFinite_hiBelt3 := S.locallyFinite_hiBelt3
      hiBelt3_collar := fun j q => by
        change (eAbs.symm (S.hi.collarHiHomeo.symm (S.hiBelt3 j q, 0)).1).1 =
          (eAbs.symm ((S.hi.h3Chart j).symm ⟨q.1, q.2.1⟩).1).1
        exact congrArg (fun x : S.C.upper => (eAbs.symm x).1) (Subtype.ext (S.hiBelt3_collar j q))
      flowHi := eExt.trans S.flowHi
      flowHi_collar := fun m => by
        change (eAbs.symm (S.hi.collarHiHomeo.symm ((S.flowHi (eExt m)).1, 0)).1).1 =
          (eAbs.symm (S.hi.botEmb ((H_tot.homeo 1).symm m.1))).1
        exact congrArg (fun x : S.C.upper => (eAbs.symm x).1) (Subtype.ext (S.flowHi_collar (eExt m)))
      flowHi_attach3 := fun j q hB3 hm => by
        have hm' : (S.hi.attach3 j q).1 ∈ ExtHiMid S.hi := by
          have := (hExtAbs_iff (hiAbs.attach3 j q).1).mp hm
          change (H_tot.homeo 1).symm (H_tot.homeo 1 (S.hi.attach3 j q).1) ∈ ExtHiMid S.hi at this
          rwa [(H_tot.homeo 1).symm_apply_apply] at this
        have hsub : eExt ⟨(hiAbs.attach3 j q).1, hm⟩ = ⟨(S.hi.attach3 j q).1, hm'⟩ := by
          apply Subtype.ext
          change (H_tot.homeo 1).symm (H_tot.homeo 1 (S.hi.attach3 j q).1) = (S.hi.attach3 j q).1
          exact (H_tot.homeo 1).symm_apply_apply _
        change (S.flowHi (eExt ⟨(hiAbs.attach3 j q).1, hm⟩)).1 = S.hiBelt3 j ⟨q.1, hB3⟩
        rw [hsub]; exact S.flowHi_attach3 j q hB3 hm'
      extBelt2 := S.extBelt2
      continuous_extBelt2 := S.continuous_extBelt2
      injective_extBelt2 := S.injective_extBelt2
      disjoint_extBelt2 := S.disjoint_extBelt2
      locallyFinite_extBelt2 := S.locallyFinite_extBelt2
      extBelt2_eq_belt2 := S.extBelt2_eq_belt2
      extAttach3 := fun j p => H_tot.homeo 1 (S.extAttach3 j p)
      continuous_extAttach3 := fun j => (H_tot.homeo 1).continuous.comp (S.continuous_extAttach3 j)
      injective_extAttach3 := fun j => (H_tot.homeo 1).injective.comp (S.injective_extAttach3 j)
      disjoint_extAttach3 := fun j₁ j₂ hne => Set.disjoint_left.mpr fun _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ =>
        Set.disjoint_left.mp (S.disjoint_extAttach3 hne)
          ⟨p₁, rfl⟩ ⟨p₂, (H_tot.homeo 1).injective (hp₂.trans hp₁.symm)⟩
      locallyFinite_extAttach3 := fun m => by
        obtain ⟨O, hO, hfin⟩ := S.locallyFinite_extAttach3 ((H_tot.homeo 1).symm m)
        refine ⟨(H_tot.homeo 1).symm ⁻¹' O,
          (H_tot.homeo 1).symm.continuous.continuousAt.preimage_mem_nhds hO,
          hfin.subset fun j ⟨x, ⟨p, hp⟩, hxO⟩ => ?_⟩
        change (H_tot.homeo 1).symm x ∈ O at hxO
        rw [← hp, (H_tot.homeo 1).symm_apply_apply] at hxO
        exact ⟨S.extAttach3 j p, ⟨p, rfl⟩, hxO⟩
      extAttach3_eq_attach3 := fun j q => by
        change H_tot.homeo 1 (S.extAttach3 j _) = H_tot.homeo 1 (S.hi.attach3 j q).1
        rw [S.extAttach3_eq_attach3 j q]
      z_c := z_c
      hz_c_gt := hz_c_gt
      hz_c_lt := hz_c_lt
      aligned_southCap := h_southCap
      aligned_lowerCollar := h_lowerCollar
      aligned_master_disj := h_master_disj
      lo_collar_inter_H2 := S.lo_collar_inter_H2
      lo_collar_inter_topEmb := S.lo_collar_inter_topEmb
      lo_H2_inter_topEmb := S.lo_H2_inter_topEmb
      hi_collar_inter_H3 := fun j m₁ s q hEq =>
        S.hi_collar_inter_H3 j m₁ s q
          (congrArg (fun x : S.C.upper => x.1) (eAbs.symm.injective (Subtype.ext hEq)))
      hi_collar_inter_botEmb := fun m₁ s m_mid hEq => by
        have hEq' : (S.hi.collarHiHomeo.symm (m₁, s)).1.1 = (S.hi.botEmb ((H_tot.homeo 1).symm m_mid)).1 :=
          congrArg (fun x : S.C.upper => x.1) (eAbs.symm.injective (Subtype.ext hEq))
        obtain ⟨hs, hm', hfl⟩ := S.hi_collar_inter_botEmb m₁ s ((H_tot.homeo 1).symm m_mid) hEq'
        exact ⟨hs, (hExtAbs_iff m_mid).mpr hm', hfl⟩
      hi_H3_inter_botEmb := fun j q m_mid hEq => by
        have hEq' : ((S.hi.h3Chart j).symm q).1.1 = (S.hi.botEmb ((H_tot.homeo 1).symm m_mid)).1 :=
          congrArg (fun x : S.C.upper => x.1) (eAbs.symm.injective (Subtype.ext hEq))
        obtain ⟨hA3, hatt⟩ := S.hi_H3_inter_botEmb j q ((H_tot.homeo 1).symm m_mid) hEq'
        refine ⟨hA3, ?_⟩
        change H_tot.homeo 1 (S.hi.attach3 j ⟨q.1, hA3⟩).1 = m_mid
        rw [hatt, (H_tot.homeo 1).apply_symm_apply] }

/-- Diagonal sign-flip reparametrization of upper 3-handles on `Smooth23HandleCobordism5D`. -/
def reparamH3DiagSign (S : Smooth23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (sx sy : κ → Bool) : Smooth23HandleCobordism5D W M₀ M_mid M₁ ι κ :=
  S.reparamH3Prod
    (fun j => modelH3DiagSignHomeo (sx j) (sy j))
    (fun j q => modelH3DiagSignHomeo_mem_ModelAttach3 (sx j) (sy j) q)
    (fun j q => modelH3DiagSignHomeo_mem_ModelBelt3 (sx j) (sy j) q)
    (fun j => s2Att3DiagSignHomeo (sx j))
    (fun j => cube2R2DiagSignHomeo (sy j))
    (fun j y => supNorm_diagSign2 (sy j) y.1)
    (fun _ _ => ⟨rfl, rfl⟩)

lemma attachSphere3_reparamH3DiagSign (S : Smooth23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (sx sy : κ → Bool) (j : κ) :
    (S.reparamH3DiagSign sx sy).attachSphere3 j = S.attachSphere3 j := by
  ext m
  simp only [attachSphere3, reparamH3DiagSign, reparamH3Prod, mem_range]
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨(s2Att3DiagSignHomeo (sx j)).symm p, ?_⟩
    congr 1; exact Prod.ext rfl (Subtype.ext (map_zero (diagSign2 (sy j))).symm)
  · rintro ⟨p, rfl⟩
    refine ⟨s2Att3DiagSignHomeo (sx j) p, ?_⟩
    congr 1
    exact Prod.ext ((s2Att3DiagSignHomeo (sx j)).symm_apply_apply p)
      (Subtype.ext (map_zero (diagSign2 (sy j))))

/-- Southern-cap stretching reparametrization of upper 3-handles on `Smooth23HandleCobordism5D`. -/
def reparamH3CapStretch (S : Smooth23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (r₀ : κ → ℝ) (hr₀ : ∀ j, 0 < r₀ j) (hr₀1 : ∀ j, r₀ j < 1) :
    Smooth23HandleCobordism5D W M₀ M_mid M₁ ι κ :=
  S.reparamH3Prod
    (fun j => modelH3CapStretchHomeo (hr₀ j) (hr₀1 j))
    (fun j q => modelH3CapStretchHomeo_mem_ModelAttach3 (hr₀ j) (hr₀1 j) q)
    (fun j q => modelH3CapStretchHomeo_mem_ModelBelt3 (hr₀ j) (hr₀1 j) q)
    (fun j => s2Att3CapStretchHomeo (hr₀ j) (hr₀1 j))
    (fun _ => Homeomorph.refl Cube2R2)
    (fun _ _ => rfl)
    (fun _ _ => ⟨rfl, rfl⟩)

lemma attachSphere3_reparamH3CapStretch (S : Smooth23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (r₀ : κ → ℝ) (hr₀ : ∀ j, 0 < r₀ j) (hr₀1 : ∀ j, r₀ j < 1) (j : κ) :
    (S.reparamH3CapStretch r₀ hr₀ hr₀1).attachSphere3 j = S.attachSphere3 j := by
  ext m
  simp only [attachSphere3, reparamH3CapStretch, reparamH3Prod, mem_range]
  constructor
  · rintro ⟨p, rfl⟩; exact ⟨(s2Att3CapStretchHomeo (hr₀ j) (hr₀1 j)).symm p, rfl⟩
  · rintro ⟨p, rfl⟩
    refine ⟨s2Att3CapStretchHomeo (hr₀ j) (hr₀1 j) p, ?_⟩
    congr 1; exact Prod.ext ((s2Att3CapStretchHomeo (hr₀ j) (hr₀1 j)).symm_apply_apply p) rfl

end Smooth23HandleCobordism5D

/-! ### Part 3D-2 — 5-Step Alignment & Master Step 5 Product Theorem -/

private lemma norm_le_two_mul_supNorm (x : Euc 2) : ‖x‖ ≤ 2 * supNorm x := by
  have hsqrt : Real.sqrt (2 : ℕ) ≤ 2 := by
    have : ((2 : ℕ) : ℝ) ≤ 2 ^ 2 := by norm_num
    exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_sq (by norm_num)])
  exact (norm_le_sqrt_mul_supNorm x).trans (mul_le_mul_of_nonneg_right hsqrt (supNorm_nonneg x))

private lemma locallyFinite_image_homeo {M ι : Type*} [TopologicalSpace M]
    (e : M ≃ₜ M) {f : ι → Set M} (hf : LocallyFinite f) :
    LocallyFinite (fun i => e '' f i) := fun m => by
  obtain ⟨O, hO, hfin⟩ := hf (e.symm m)
  refine ⟨e.symm ⁻¹' O, e.symm.continuous.continuousAt.preimage_mem_nhds hO, hfin.subset ?_⟩
  rintro i ⟨_, ⟨y, hy, rfl⟩, hxO⟩
  exact ⟨y, hy, by simpa [e.symm_apply_apply] using hxO⟩

private lemma isClosed_iUnion_ne_of_locallyFinite {M κ : Type*} [TopologicalSpace M]
    {f : κ → Set M} (hf_lf : LocallyFinite f) (hf_cl : ∀ j, IsClosed (f j)) (j₀ : κ) :
    IsClosed (⋃ (j : κ) (_ : j ≠ j₀), f j) := by
  classical
  have hEq : (⋃ (j : κ) (_ : j ≠ j₀), f j) = ⋃ j : κ, if j = j₀ then (∅ : Set M) else f j := by
    ext m; simp only [mem_iUnion]
    constructor
    · rintro ⟨j, hne, hm⟩; exact ⟨j, by rw [ite_eq_right hne]; exact hm⟩
    · rintro ⟨j, hm⟩; by_cases h : j = j₀
      · rw [ite_eq_left h] at hm; exact False.elim hm
      · rw [ite_eq_right h] at hm; exact ⟨j, h, hm⟩
  rw [hEq]
  refine (hf_lf.subset fun j => ?_).isClosed_iUnion fun j => ?_
  · split_ifs; exact empty_subset _; exact subset_rfl
  · split_ifs; exact isClosed_empty; exact hf_cl j

private lemma exists_radius_of_compact_slice_mem_open
    {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [CompactSpace S]
    (f : Cube2R2 × S → M) (hf : Continuous f)
    {O : Set M} (hO : IsOpen O)
    (h0 : ∀ s : S, f (⟨0, by change supNorm (0 : Euc 2) ≤ 2; rw [supNorm_zero]; norm_num⟩, s) ∈ O)
    {R_max : ℝ} (hR : 0 < R_max) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R_max ∧ ∀ (u : Cube2R2) (s : S), supNorm u.1 ≤ r → f (u, s) ∈ O := by
  let z0 : Cube2R2 := ⟨0, by change supNorm (0 : Euc 2) ≤ 2; rw [supNorm_zero]; norm_num⟩
  have hsub : ({z0} : Set Cube2R2) ×ˢ (Set.univ : Set S) ⊆ f ⁻¹' O := by
    rintro ⟨u, s⟩ ⟨hu, _⟩
    have hu' : u = z0 := mem_singleton_iff.mp hu
    subst hu'; exact h0 s
  obtain ⟨U, V, hU_open, _, hU0, hV_univ, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (hO.preimage hf) hsub
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open z0 (hU0 rfl)
  refine ⟨min R_max (δ / 4), lt_min hR (by linarith), min_le_left _ _, fun u s hu => ?_⟩
  have huU : u ∈ U := hball (by
    change dist u.1 (0 : Euc 2) < δ
    rw [dist_zero_right]
    have h1 : ‖u.1‖ ≤ 2 * supNorm u.1 := norm_le_two_mul_supNorm u.1
    have h2 : supNorm u.1 ≤ δ / 4 := hu.trans (min_le_right _ _)
    linarith)
  exact hUV ⟨huU, hV_univ trivial⟩

private lemma isCompact_closedBox_4d {R : ℝ} (hR : 0 < R) :
    IsCompact ({p : Euc 2 × Euc 2 | supNorm p.1 ≤ R ∧ supNorm p.2 ≤ R} : Set (Euc 2 × Euc 2)) := by
  have hEq : ({p : Euc 2 × Euc 2 | supNorm p.1 ≤ R ∧ supNorm p.2 ≤ R} : Set (Euc 2 × Euc 2)) =
      ((fun x : Euc 2 => R • x) '' unitCube 2) ×ˢ ((fun x : Euc 2 => R • x) '' unitCube 2) := by
    ext ⟨u, v⟩
    simp only [mem_ofPred_eq, mem_prod, mem_image, unitCube]
    constructor
    · rintro ⟨hu, hv⟩
      exact ⟨⟨R⁻¹ • u, by
          rw [supNorm_smul, abs_of_pos (inv_pos.mpr hR), inv_mul_le_iff₀ hR]; linarith,
          by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]⟩,
        ⟨R⁻¹ • v, by
          rw [supNorm_smul, abs_of_pos (inv_pos.mpr hR), inv_mul_le_iff₀ hR]; linarith,
          by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]⟩⟩
    · rintro ⟨⟨u', hu', rfl⟩, ⟨v', hv', rfl⟩⟩
      rw [supNorm_smul, supNorm_smul, abs_of_pos hR]
      exact ⟨by nlinarith [show supNorm u' ≤ 1 from hu'], by nlinarith [show supNorm v' ≤ 1 from hv']⟩
  rw [hEq]
  exact ((isCompact_unitCube 2).image (continuous_id.const_smul R)).prod
    ((isCompact_unitCube 2).image (continuous_id.const_smul R))

/-- **Step 1 of Step 5 (`exists_c1_straightened_isotopy_5d`)**:
Given a `Smooth23HandleCobordism5D` with local `C¹` transverse overlap charts `(r_tr, Φ, L, A₀)` at `p i`
and ANY purely topological open-fix geometrically transverse isotopy `F`, constructs local `C¹`
straightening isotopies inside `U_fix`, pastes them across all `i : ι`, and computes signs `(sx, sy)`
so that `S₁ := S.reparamH3DiagSign (sx ∘ perm.symm) (sy ∘ perm.symm)` and `H₁ := H_loc_M.comp F`
satisfy exact coordinate alignment `H₁(S₁.extAttach3 (perm i) ((x, 1/3), y)) = S₁.extBelt2 i (x, psiS2 y)`
on `supNorm x, supNorm y ≤ r_sq i` while preserving exact single-point geometric transversality! -/
private lemma exists_c1_straightened_isotopy_5d
    {W M₀ M_mid M₁ ι κ : Type*}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    [DecidableEq κ]
    (S : Smooth23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (perm : ι ≃ κ)
    (p : ι → M_mid)
    (hp_belt : ∀ i, p i = S.extBelt2 i
      (⟨0, by change supNorm (0 : Euc 2) ≤ 2; rw [supNorm_zero]; norm_num⟩,
       ⟨(0, 1 / 3), by rw [supNorm_zero]; norm_num, by norm_num, le_rfl, Or.inr (Or.inr rfl)⟩))
    (r_tr : ι → ℝ) (hr_tr_pos : ∀ i, 0 < r_tr i) (hr_tr_le : ∀ i, r_tr i ≤ 1 / 2)
    (Φ : ι → Euc 2 × Euc 2 → Euc 2 × Euc 2)
    (hΦ0 : ∀ i, Φ i (0, 0) = (0, 0))
    (hΦ_bound : ∀ i (x y : Euc 2), ‖x‖ ≤ r_tr i → ‖y‖ ≤ r_tr i →
      supNorm (Φ i (x, y)).1 ≤ 7 / 4 ∧ supNorm (Φ i (x, y)).2 ≤ 7 / 4)
    (hΦ_compat : ∀ i (x y : Euc 2) (hx : ‖x‖ ≤ r_tr i) (hy : ‖y‖ ≤ r_tr i),
      S.extAttach3 (perm i)
        (⟨(x, 1 / 3), (supNorm_le_norm x).trans (hx.trans (by linarith [hr_tr_le i])),
          le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩,
         ⟨y, (supNorm_le_norm y).trans (hy.trans (by linarith [hr_tr_le i]))⟩) =
      S.extBelt2 i
        (⟨(Φ i (x, y)).1, (hΦ_bound i x y hx hy).1.trans (by norm_num)⟩,
         psiS2 ⟨(Φ i (x, y)).2, (hΦ_bound i x y hx hy).2.trans (by norm_num)⟩))
    (L : ι → (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2))
    (hΦ_strict : ∀ i, HasStrictFDerivAt (Φ i) (L i : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (0, 0))
    (A₀ : ι → Euc 2 ≃L[ℝ] Euc 2)
    (hA₀ : ∀ i, HasStrictFDerivAt (fun x : Euc 2 => (Φ i (x, 0)).1) (A₀ i : Euc 2 →L[ℝ] Euc 2) 0)
    (U_fix : Set M_mid) (hU_fix_open : IsOpen U_fix) (hU_fix_p : ∀ i, p i ∈ U_fix)
    (F : GlobalIsotopy M_mid)
    (hF_fix : ∀ (t : unitInterval) (m : M_mid), m ∈ U_fix → F.homeo t m = m)
    (hF_inter : ∀ (i : ι) (j : κ),
      ((F.homeo 1) '' S.attachSphere3 j) ∩ S.beltSphere2 i = if perm i = j then {p i} else ∅) :
    ∃ (sx sy : κ → Bool) (H₁ : GlobalIsotopy M_mid) (r_sq : ι → ℝ),
      (∀ i, 0 < r_sq i) ∧ (∀ i, r_sq i ≤ 1 / 4) ∧
      (∀ (i : ι) (j : κ),
        ((H₁.homeo 1) '' (S.reparamH3DiagSign sx sy).attachSphere3 j) ∩ S.beltSphere2 i =
          if perm i = j then {p i} else ∅) ∧
      (∀ i (x y : Euc 2) (_hx : supNorm x ≤ r_sq i) (_hy : supNorm y ≤ r_sq i)
          (hx1 : supNorm x ≤ 1) (hy2 : supNorm y ≤ 2),
        H₁.homeo 1 ((S.reparamH3DiagSign sx sy).extAttach3 (perm i)
          (⟨(x, 1 / 3), hx1, le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩, ⟨y, hy2⟩)) =
        S.extBelt2 i (⟨x, hx1.trans (by norm_num)⟩, psiS2 ⟨y, hy2⟩)) := by
  classical
  let z0C : Cube2R2 := ⟨0, by change supNorm (0 : Euc 2) ≤ 2; rw [supNorm_zero]; norm_num⟩
  let pS2B : S2Belt := ⟨(0, 1 / 3), by rw [supNorm_zero]; norm_num, by norm_num, le_rfl, Or.inr (Or.inr rfl)⟩
  let pS2A : S2Att3 := ⟨(0, 1 / 3), by rw [supNorm_zero]; norm_num, le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩
  have hpsi0 : psiS2 z0C = pS2B := Subtype.ext (by
    change psiS2Fun 0 = (0, 1 / 3)
    rw [psiS2Fun_of_le_one (by rw [supNorm_zero]; norm_num)])
  have hp_att : ∀ i, p i = S.extAttach3 (perm i) (pS2A, z0C) := fun i => by
    have h0 := hΦ_compat i 0 0 (by rw [norm_zero]; exact (hr_tr_pos i).le) (by rw [norm_zero]; exact (hr_tr_pos i).le)
    rw [hp_belt i, h0]
    congr 1
    exact Prod.ext (Subtype.ext (congrArg Prod.fst (hΦ0 i)).symm)
      (by
        have h2 : (⟨(Φ i (0, 0)).2, (hΦ_bound i 0 0 (by rw [norm_zero]; exact (hr_tr_pos i).le)
            (by rw [norm_zero]; exact (hr_tr_pos i).le)).2.trans (by norm_num)⟩ : Cube2R2) = z0C :=
          Subtype.ext (congrArg Prod.snd (hΦ0 i))
        rw [h2, hpsi0])
  -- Full `7/4`-box embedding `Ψ_full i : Box74 → M_mid`
  let Box74 : Set (Euc 2 × Euc 2) := {q | supNorm q.1 ≤ 7 / 4 ∧ supNorm q.2 ≤ 7 / 4}
  have : CompactSpace Box74 := isCompact_iff_compactSpace.mp (isCompact_closedBox_4d (by norm_num : (0 : ℝ) < 7 / 4))
  let Ψ_full : ι → Box74 → M_mid := fun i q =>
    S.extBelt2 i (⟨q.1.1, q.2.1.trans (by norm_num)⟩, psiS2 ⟨q.1.2, q.2.2.trans (by norm_num)⟩)
  have hΨ_cont : ∀ i, Continuous (Ψ_full i) := fun i =>
    (S.continuous_extBelt2 i).comp
      (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_psiS2.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))
  have hΨ_inj : ∀ i, Function.Injective (Ψ_full i) := fun i q₁ q₂ hEq => by
    have h1 := S.injective_extBelt2 i hEq
    have hx : q₁.1.1 = q₂.1.1 := congrArg (fun u : Cube2R2 => u.1) (congrArg Prod.fst h1)
    have hy : q₁.1.2 = q₂.1.2 := congrArg (fun u : Cube2R2 => u.1) (injective_psiS2 (congrArg Prod.snd h1))
    exact Subtype.ext (Prod.ext hx hy)
  let eΨ : ∀ i, Box74 ≃ₜ Set.range (Ψ_full i) := fun i =>
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofInjective (Ψ_full i) (hΨ_inj i)) (continuous_induced_rng.mpr (hΨ_cont i))
  have hΨ0 : ∀ i, Ψ_full i ⟨(0, 0), by rw [supNorm_zero]; norm_num, by rw [supNorm_zero]; norm_num⟩ = p i := fun i => by
    rw [hp_belt i]; dsimp only [Ψ_full]; congr 1; exact Prod.ext rfl hpsi0
  -- Closedness & local finiteness of `F.homeo 1 '' S.attachSphere3 j`:
  have hAtt_cl : ∀ j, IsClosed (F.homeo 1 '' S.attachSphere3 j) := fun j =>
    ((isCompact_range ((S.continuous_extAttach3 j).comp (continuous_id.prodMk continuous_const))).image
      (F.homeo 1).continuous).isClosed
  have hAtt_lf : LocallyFinite (fun j => F.homeo 1 '' S.attachSphere3 j) :=
    (locallyFinite_image_homeo (F.homeo 1) S.locallyFinite_extAttach3).subset fun j _ h => by
      rcases h with ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨S.extAttach3 j (q, z0C), ⟨(q, z0C), rfl⟩, rfl⟩
  -- For each `i`, choose safe open neighborhood `O i ∋ p i` and box radius `R_box i ∈ (0, 1/2]`:
  have hchoose_loc : ∀ i : ι, ∃ (R_box : ℝ) (H_loc : GlobalIsotopy (Euc 2 × Euc 2))
      (r_al : ℝ) (sx_i sy_i : Bool) (r_sq_i : ℝ),
      0 < R_box ∧ R_box ≤ 1 / 2 ∧
      (∀ (q : Box74), supNorm q.1.1 ≤ R_box → supNorm q.1.2 ≤ R_box →
        Ψ_full i q ∈ U_fix ∧ (∀ j, j ≠ perm i → Ψ_full i q ∉ F.homeo 1 '' S.attachSphere3 j)) ∧
      (∀ t (v : Euc 2 × Euc 2), (R_box ≤ supNorm v.1 ∨ R_box ≤ supNorm v.2) → H_loc.homeo t v = v) ∧
      (∀ t, H_loc.homeo t (0, 0) = (0, 0)) ∧
      (∀ (v : Box74), supNorm v.1.1 ≤ R_box → supNorm v.1.2 ≤ R_box →
        Ψ_full i v ∈ F.homeo 1 '' S.attachSphere3 (perm i) →
        (H_loc.homeo 1 v.1).1 = 0 → H_loc.homeo 1 v.1 = (0, 0)) ∧
      0 < r_sq_i ∧ r_sq_i ≤ 1 / 4 ∧
      (∀ (x y : Euc 2), supNorm x ≤ r_sq_i → supNorm y ≤ r_sq_i →
        supNorm (Φ i (x, y)).1 ≤ R_box ∧ supNorm (Φ i (x, y)).2 ≤ R_box ∧
        ‖x‖ ≤ r_tr i ∧ ‖y‖ ≤ r_tr i ∧
        H_loc.homeo 1 (Φ i (x, y)) = (diagSign2 sx_i x, diagSign2 sy_i y)) := by
    intro i
    let K_other : Set M_mid := ⋃ (j : κ) (_ : j ≠ perm i), F.homeo 1 '' S.attachSphere3 j
    have hK_other_cl : IsClosed K_other := isClosed_iUnion_ne_of_locallyFinite hAtt_lf hAtt_cl (perm i)
    let S_out : Set S2Att3 := {q : S2Att3 | ¬ (q.1.2 = 1 / 3 ∧ ‖q.1.1‖ < r_tr i)}
    have hS_out_cl : IsClosed S_out := by
      have hopen : IsOpen {q : S2Att3 | q.1.2 = 1 / 3 ∧ ‖q.1.1‖ < r_tr i} := by
        have hEq : {q : S2Att3 | q.1.2 = 1 / 3 ∧ ‖q.1.1‖ < r_tr i} =
            {q : S2Att3 | ‖q.1.1‖ < r_tr i ∧ q.1.2 < 1} := by
          ext q; simp only [mem_ofPred_eq]; constructor
          · rintro ⟨hz, hx⟩; exact ⟨hx, by linarith⟩
          · rintro ⟨hx, hz⟩
            have hsn : supNorm q.1.1 < 1 := (supNorm_le_norm q.1.1).trans_lt (hx.trans_le (by linarith [hr_tr_le i]))
            refine ⟨?_, hx⟩
            rcases q.2.2.2.2 with h1 | h2 | h3
            · linarith
            · exact h2
            · linarith
        rw [hEq]
        exact (isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_subtype_val)) continuous_const).inter
          (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const)
      exact hopen.isClosed_compl
    let K_out : Set M_mid := (fun q : S2Att3 => F.homeo 1 (S.extAttach3 (perm i) (q, z0C))) '' S_out
    have hK_out_cl : IsClosed K_out :=
      (hS_out_cl.isCompact.image
        ((F.homeo 1).continuous.comp ((S.continuous_extAttach3 (perm i)).comp (continuous_id.prodMk continuous_const)))).isClosed
    let O_i : Set M_mid := U_fix ∩ K_otherᶜ ∩ K_outᶜ
    have hO_open : IsOpen O_i := (hU_fix_open.inter hK_other_cl.isOpen_compl).inter hK_out_cl.isOpen_compl
    have hp_in_O : p i ∈ O_i := by
      refine ⟨⟨hU_fix_p i, ?_⟩, ?_⟩
      · intro hmem
        rcases mem_iUnion₂.mp hmem with ⟨j, hne, hj⟩
        have hp_belt_mem : p i ∈ S.beltSphere2 i := ⟨pS2B, (hp_belt i).symm⟩
        have hEmpty := hF_inter i j
        rw [ite_eq_right (Ne.symm hne)] at hEmpty
        exact hEmpty ▸ ⟨hj, hp_belt_mem⟩
      · rintro ⟨q, hq_out, hqEq⟩
        have hFfix : F.homeo 1 (p i) = p i := hF_fix 1 (p i) (hU_fix_p i)
        have h1 : S.extAttach3 (perm i) (q, z0C) = S.extAttach3 (perm i) (pS2A, z0C) :=
          (F.homeo 1).injective (hqEq.trans (hFfix.symm.trans (congrArg (F.homeo 1) (hp_att i))))
        have hqEqA : q = pS2A := congrArg Prod.fst (S.injective_extAttach3 (perm i) h1)
        apply hq_out
        rw [hqEqA]; exact ⟨rfl, by change ‖(0 : Euc 2)‖ < r_tr i; rw [norm_zero]; exact hr_tr_pos i⟩
    let z0B : Box74 := ⟨(0, 0), by rw [supNorm_zero]; norm_num, by rw [supNorm_zero]; norm_num⟩
    have hz0B_mem : z0B ∈ Ψ_full i ⁻¹' O_i := by change Ψ_full i z0B ∈ O_i; rw [hΨ0 i]; exact hp_in_O
    obtain ⟨δ_O, hδO_pos, hδO_ball⟩ := Metric.isOpen_iff.mp (hO_open.preimage (hΨ_cont i)) z0B hz0B_mem
    let R_box : ℝ := min (1 / 2) (δ_O / 4)
    have hR_pos : 0 < R_box := lt_min (by norm_num) (by linarith)
    have hR_le : R_box ≤ 1 / 2 := min_le_left _ _
    have hBox_in_O : ∀ (q : Box74), supNorm q.1.1 ≤ R_box → supNorm q.1.2 ≤ R_box → Ψ_full i q ∈ O_i :=
      fun q hq1 hq2 => hδO_ball (by
        change max (dist q.1.1 0) (dist q.1.2 0) < δ_O
        rw [dist_zero_right, dist_zero_right]
        exact max_lt
          ((norm_le_two_mul_supNorm q.1.1).trans_lt (by linarith [hq1, min_le_right (1 / 2 : ℝ) (δ_O / 4)]))
          ((norm_le_two_mul_supNorm q.1.2).trans_lt (by linarith [hq2, min_le_right (1 / 2 : ℝ) (δ_O / 4)])))
    let T_set : Set (Euc 2 × Euc 2) :=
      {v | ∃ hv : supNorm v.1 ≤ R_box ∧ supNorm v.2 ≤ R_box,
        Ψ_full i ⟨v, hv.1.trans (by linarith), hv.2.trans (by linarith)⟩ ∈ F.homeo 1 '' S.attachSphere3 (perm i)}
    have hT_inter_S : T_set ∩ {v : Euc 2 × Euc 2 | v.1 = 0} = {((0 : Euc 2), (0 : Euc 2))} := by
      ext v; simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨⟨hv, hvAtt⟩, hv1⟩
        have hvBelt : Ψ_full i ⟨v, hv.1.trans (by linarith), hv.2.trans (by linarith)⟩ ∈ S.beltSphere2 i :=
          ⟨psiS2 ⟨v.2, hv.2.trans (by linarith)⟩, by dsimp only [Ψ_full]; congr 1; exact Prod.ext (Subtype.ext hv1.symm) rfl⟩
        have hEq := hF_inter i (perm i)
        rw [ite_eq_left rfl] at hEq
        have hmp : Ψ_full i ⟨v, hv.1.trans (by linarith), hv.2.trans (by linarith)⟩ = p i :=
          mem_singleton_iff.mp (hEq ▸ ⟨hvAtt, hvBelt⟩)
        exact congrArg (fun z : Box74 => z.1) (hΨ_inj i (hmp.trans (hΨ0 i).symm))
      · rintro rfl
        refine ⟨⟨⟨by rw [supNorm_zero]; exact hR_pos.le, by rw [supNorm_zero]; exact hR_pos.le⟩, ?_⟩, rfl⟩
        rw [hΨ0 i]
        exact ⟨p i, ⟨pS2A, (hp_att i).symm⟩, hF_fix 1 (p i) (hU_fix_p i)⟩
    have hT_local : ∀ v : Euc 2 × Euc 2, ‖v‖ < R_box → v ∈ T_set →
        ∃ x : Euc 2, ‖x‖ ≤ r_tr i ∧ Φ i (x, 0) = v := by
      rintro v hv_norm ⟨hv, hvAtt⟩
      let vB : Box74 := ⟨v, hv.1.trans (by linarith), hv.2.trans (by linarith)⟩
      have hvO : Ψ_full i vB ∈ O_i := hBox_in_O vB hv.1 hv.2
      rcases hvAtt with ⟨_, ⟨q, rfl⟩, hqEq⟩
      have hq_in : q.1.2 = 1 / 3 ∧ ‖q.1.1‖ < r_tr i := by
        by_contra hnot; exact hvO.2 ⟨q, hnot, hqEq⟩
      refine ⟨q.1.1, hq_in.2.le, ?_⟩
      let qA : S2Att3 := ⟨(q.1.1, 1 / 3), (supNorm_le_norm q.1.1).trans (hq_in.2.le.trans (by linarith [hr_tr_le i])),
        le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩
      have hqSub : q = qA := Subtype.ext (Prod.ext rfl hq_in.1)
      have hcompat := hΦ_compat i q.1.1 0 hq_in.2.le (by rw [norm_zero]; exact (hr_tr_pos i).le)
      have hEq_m : S.extAttach3 (perm i) (q, z0C) =
          Ψ_full i ⟨Φ i (q.1.1, 0), hΦ_bound i q.1.1 0 hq_in.2.le (by rw [norm_zero]; exact (hr_tr_pos i).le)⟩ :=
        (congrArg (fun r : S2Att3 => S.extAttach3 (perm i) (r, z0C)) hqSub).trans hcompat
      have hFfix_v : F.homeo 1 (Ψ_full i vB) = Ψ_full i vB := hF_fix 1 _ hvO.1.1
      have hEq_pre : Ψ_full i ⟨Φ i (q.1.1, 0), hΦ_bound i q.1.1 0 hq_in.2.le (by rw [norm_zero]; exact (hr_tr_pos i).le)⟩ =
          Ψ_full i vB :=
        (F.homeo 1).injective (hEq_m.symm ▸ (hqEq.trans hFfix_v.symm))
      exact congrArg (fun z : Box74 => z.1) (hΨ_inj i hEq_pre)
    have hΦ_T_cont : ContinuousOn (fun x : Euc 2 => Φ i (x, 0)) (Metric.closedBall 0 (r_tr i)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : (Metric.closedBall (0 : Euc 2) (r_tr i)).domRestrict (fun x : Euc 2 => Φ i (x, 0)) =
          fun x : Metric.closedBall (0 : Euc 2) (r_tr i) =>
            ((eΨ i).symm ⟨S.extAttach3 (perm i)
              (⟨(x.1, 1 / 3), (supNorm_le_norm x.1).trans ((mem_closedBall_zero_iff.mp x.2).trans (by linarith [hr_tr_le i])),
                le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩, z0C),
              ⟨⟨Φ i (x.1, 0), hΦ_bound i x.1 0 (mem_closedBall_zero_iff.mp x.2) (by rw [norm_zero]; exact (hr_tr_pos i).le)⟩,
                (hΦ_compat i x.1 0 (mem_closedBall_zero_iff.mp x.2) (by rw [norm_zero]; exact (hr_tr_pos i).le)).symm⟩⟩).1 := by
        funext x
        have hx : ‖x.1‖ ≤ r_tr i := mem_closedBall_zero_iff.mp x.2
        have hcomp := hΦ_compat i x.1 0 hx (by rw [norm_zero]; exact (hr_tr_pos i).le)
        let qB : Box74 := ⟨Φ i (x.1, 0), hΦ_bound i x.1 0 hx (by rw [norm_zero]; exact (hr_tr_pos i).le)⟩
        have hback : (eΨ i).symm ⟨S.extAttach3 (perm i) (_, z0C), _⟩ = qB :=
          (eΨ i).symm_apply_eq.mpr (Subtype.ext hcomp)
        exact (congrArg (fun z : Box74 => z.1) hback).symm
      rw [hEq]
      refine continuous_subtype_val.comp ((eΨ i).symm.continuous.comp ?_)
      refine ((S.continuous_extAttach3 (perm i)).comp ?_).subtype_mk _
      exact ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).prodMk continuous_const
    have hΦ_T_zero : ∀ x : Euc 2, ‖x‖ ≤ r_tr i → Φ i (x, 0) = (0, 0) → x = 0 := fun x hx h0 => by
      have hcomp := hΦ_compat i x 0 hx (by rw [norm_zero]; exact (hr_tr_pos i).le)
      let qB : Box74 := ⟨Φ i (x, 0), hΦ_bound i x 0 hx (by rw [norm_zero]; exact (hr_tr_pos i).le)⟩
      have hqB : qB = z0B := Subtype.ext h0
      have h1 : S.extAttach3 (perm i)
          (⟨(x, 1 / 3), (supNorm_le_norm x).trans (hx.trans (by linarith [hr_tr_le i])),
            le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩, z0C) = S.extAttach3 (perm i) (pS2A, z0C) := by
        rw [hcomp, ← hp_att i, ← hΨ0 i]
        exact congrArg (Ψ_full i) hqB
      exact congrArg (fun q : S2Att3 => q.1.1) (congrArg Prod.fst (S.injective_extAttach3 (perm i) h1))
    obtain ⟨H_loc, r_al, sx_i, sy_i, hr_al_pos, _, hHloc_out, hHloc_zero, hHloc_act, hHloc_inter⟩ :=
      exists_compact_c1_transverse_align_preserving_inter_4d (Φ i) (hΦ0 i) (L i) (hΦ_strict i)
        (A₀ i) (hA₀ i) T_set hT_inter_S hR_pos hT_local hΦ_T_cont hΦ_T_zero hR_pos
    obtain ⟨δ_in, hδin_pos, hδin⟩ := Metric.continuousAt_iff.mp (hΦ_strict i).continuousAt R_box hR_pos
    let r_sq_i : ℝ := min (min (r_al / 2) (r_tr i / 2)) (min (δ_in / 4) (1 / 4))
    have hrsq_pos : 0 < r_sq_i := lt_min (lt_min (by linarith) (by linarith [hr_tr_pos i])) (lt_min (by linarith) (by norm_num))
    have hrsq_al : r_sq_i ≤ r_al / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hrsq_tr : r_sq_i ≤ r_tr i / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hrsq_in : r_sq_i ≤ δ_in / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hrsq_4 : r_sq_i ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨R_box, H_loc, r_al, sx_i, sy_i, r_sq_i, hR_pos, hR_le,
      fun q hq1 hq2 => ⟨(hBox_in_O q hq1 hq2).1.1,
        fun j hne hmem => (hBox_in_O q hq1 hq2).1.2 (mem_iUnion₂.mpr ⟨j, hne, hmem⟩)⟩,
      fun t v hv => hHloc_out t v (hv.imp (fun h => h.trans (supNorm_le_norm v.1)) (fun h => h.trans (supNorm_le_norm v.2))),
      hHloc_zero, ?_, hrsq_pos, hrsq_4, ?_⟩
    · intro v hv1 hv2 hvAtt hfst0
      have hvT : v.1 ∈ T_set := ⟨⟨hv1, hv2⟩, hvAtt⟩
      have hmem : H_loc.homeo 1 v.1 ∈ (H_loc.homeo 1 '' T_set) ∩ {w : Euc 2 × Euc 2 | w.1 = 0} :=
        ⟨⟨v.1, hvT, rfl⟩, hfst0⟩
      rw [hHloc_inter, mem_singleton_iff] at hmem
      exact hmem
    · intro x y hx hy
      have hx_norm : ‖x‖ ≤ 2 * r_sq_i := (norm_le_two_mul_supNorm x).trans (by linarith)
      have hy_norm : ‖y‖ ≤ 2 * r_sq_i := (norm_le_two_mul_supNorm y).trans (by linarith)
      have hx_al : ‖x‖ ≤ r_al := by linarith
      have hy_al : ‖y‖ ≤ r_al := by linarith
      have hx_tr : ‖x‖ ≤ r_tr i := by linarith
      have hy_tr : ‖y‖ ≤ r_tr i := by linarith
      have hΦ_lt : ‖Φ i (x, y)‖ < R_box := by
        have hq_dist : dist (x, y) ((0 : Euc 2), (0 : Euc 2)) < δ_in := by
          change max (dist x 0) (dist y 0) < δ_in
          rw [dist_zero_right, dist_zero_right]
          exact max_lt (by linarith) (by linarith)
        have h := hδin hq_dist
        rw [hΦ0 i, dist_zero_right] at h; exact h
      exact ⟨((supNorm_le_norm _).trans (le_max_left _ _)).trans hΦ_lt.le,
        ((supNorm_le_norm _).trans (le_max_right _ _)).trans hΦ_lt.le,
        hx_tr, hy_tr, hHloc_act x y hx_al hy_al⟩
  let R_box : ι → ℝ := fun i => (hchoose_loc i).choose
  let H_loc : ι → GlobalIsotopy (Euc 2 × Euc 2) := fun i => (hchoose_loc i).choose_spec.choose
  let sx_ι : ι → Bool := fun i => (hchoose_loc i).choose_spec.choose_spec.choose_spec.choose
  let sy_ι : ι → Bool := fun i => (hchoose_loc i).choose_spec.choose_spec.choose_spec.choose_spec.choose
  let r_sq : ι → ℝ := fun i => (hchoose_loc i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hspec := fun i => (hchoose_loc i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hR_pos : ∀ i, 0 < R_box i := fun i => (hspec i).1
  have hR_le : ∀ i, R_box i ≤ 1 / 2 := fun i => (hspec i).2.1
  let φ_box : ∀ i, ({q : Euc 2 × Euc 2 | supNorm q.1 ≤ R_box i ∧ supNorm q.2 ≤ R_box i} : Set (Euc 2 × Euc 2)) → M_mid :=
    fun i q => Ψ_full i ⟨q.1, q.2.1.trans (by linarith [hR_le i]), q.2.2.trans (by linarith [hR_le i])⟩
  have hφ_cont : ∀ i, Continuous (φ_box i) := fun i =>
    (hΨ_cont i).comp (continuous_subtype_val.subtype_mk _)
  have hφ_inj : ∀ i, Function.Injective (φ_box i) := fun i q₁ q₂ h =>
    Subtype.ext (congrArg (fun z : Box74 => z.1) (hΨ_inj i h))
  have hφ_disj : Pairwise (Disjoint on fun i => Set.range (φ_box i)) := fun i₁ i₂ hne =>
    Set.disjoint_left.mpr fun _ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ =>
      Set.disjoint_left.mp (S.disjoint_extBelt2 hne) ⟨_, hq₁⟩ ⟨_, hq₂⟩
  have hφ_lf : LocallyFinite (fun i => Set.range (φ_box i)) :=
    S.locallyFinite_extBelt2.subset fun i _ ⟨q, hq⟩ => ⟨_, hq⟩
  obtain ⟨H_loc_M, hHlocM_out, hHlocM_on⟩ :=
    pasteLocallyFiniteClosedBoxIsotopies R_box hR_pos φ_box hφ_cont hφ_inj hφ_disj hφ_lf H_loc
      (fun i => (hspec i).2.2.2.1)
  let H₁ : GlobalIsotopy M_mid := H_loc_M.comp F
  let sx : κ → Bool := fun j => sx_ι (perm.symm j)
  let sy : κ → Bool := fun j => sy_ι (perm.symm j)
  have hHlocM_p : ∀ i, H_loc_M.homeo 1 (p i) = p i := fun i => by
    let z0 : ({q : Euc 2 × Euc 2 | supNorm q.1 ≤ R_box i ∧ supNorm q.2 ≤ R_box i} : Set (Euc 2 × Euc 2)) :=
      ⟨(0, 0), by rw [supNorm_zero]; exact (hR_pos i).le, by rw [supNorm_zero]; exact (hR_pos i).le⟩
    have h0eq : φ_box i z0 = p i := hΨ0 i
    rw [← h0eq]
    obtain ⟨_, hact⟩ := hHlocM_on i 1 z0
    rw [hact]
    exact congrArg (φ_box i) (Subtype.ext ((hspec i).2.2.2.2.1 1))
  refine ⟨sx, sy, H₁, r_sq, fun i => (hspec i).2.2.2.2.2.2.1, fun i => (hspec i).2.2.2.2.2.2.2.1, ?_, ?_⟩
  · intro i j
    rw [S.attachSphere3_reparamH3DiagSign sx sy j]
    ext m
    simp only [mem_inter_iff, mem_image, H₁, GlobalIsotopy.comp_apply]
    constructor
    · rintro ⟨⟨a₀, ha₀, rfl⟩, hm_belt⟩
      set a := F.homeo 1 a₀
      have ha_att : a ∈ F.homeo 1 '' S.attachSphere3 j := ⟨a₀, ha₀, rfl⟩
      by_cases ha_in : a ∈ ⋃ k, φ_box k '' {q | supNorm q.1.1 < R_box k ∧ supNorm q.1.2 < R_box k}
      · rcases mem_iUnion.mp ha_in with ⟨k, q, _, hq_eq⟩
        rw [← hq_eq] at hm_belt ⊢
        obtain ⟨hmem, hact⟩ := hHlocM_on k 1 q
        rw [hact] at hm_belt ⊢
        have hki : k = i := by
          by_contra hne
          rcases hm_belt with ⟨s, hs⟩
          exact Set.disjoint_left.mp (S.disjoint_extBelt2 hne) ⟨_, rfl⟩ ⟨_, hs⟩
        subst hki
        let qB : Box74 := ⟨q.1, q.2.1.trans (by linarith [hR_le k]), q.2.2.trans (by linarith [hR_le k])⟩
        have hj : j = perm k := by
          by_contra hne
          exact ((hspec k).2.2.1 qB q.2.1 q.2.2).2 j hne (hq_eq.symm ▸ ha_att)
        subst hj
        rw [ite_eq_left rfl, mem_singleton_iff]
        rcases hm_belt with ⟨s, hs⟩
        have hfst0 : ((H_loc k).homeo 1 q.1).1 = 0 :=
          (congrArg (fun u : Cube2R2 => u.1) (congrArg Prod.fst (S.injective_extBelt2 k hs))).symm
        have hzero : (H_loc k).homeo 1 q.1 = (0, 0) :=
          (hspec k).2.2.2.2.2.1 qB q.2.1 q.2.2 (hq_eq.symm ▸ ha_att) hfst0
        exact (congrArg (Ψ_full k) (Subtype.ext hzero)).trans (hΨ0 k)
      · rw [hHlocM_out 1 a ha_in] at hm_belt ⊢
        have hm_int : a ∈ ((F.homeo 1) '' S.attachSphere3 j) ∩ S.beltSphere2 i := ⟨ha_att, hm_belt⟩
        rwa [hF_inter i j] at hm_int
    · intro hm
      split_ifs at hm with hij
      · subst hij
        rw [mem_singleton_iff.mp hm]
        refine ⟨⟨p i, ⟨pS2A, (hp_att i).symm⟩, ?_⟩, ⟨pS2B, (hp_belt i).symm⟩⟩
        rw [hF_fix 1 (p i) (hU_fix_p i), hHlocM_p i]
      · exact False.elim hm
  · intro i x y hx hy hx1 hy2
    have hps : perm.symm (perm i) = i := perm.symm_apply_apply i
    set x' : Euc 2 := diagSign2 (sx_ι i) x
    set y' : Euc 2 := diagSign2 (sy_ι i) y
    have hx' : supNorm x' ≤ r_sq i := by dsimp only [x']; rw [supNorm_diagSign2]; exact hx
    have hy' : supNorm y' ≤ r_sq i := by dsimp only [y']; rw [supNorm_diagSign2]; exact hy
    obtain ⟨hΦ1, hΦ2, hx'_tr, hy'_tr, hact'⟩ := (hspec i).2.2.2.2.2.2.2.2 x' y' hx' hy'
    have hatt_eq : (S.reparamH3DiagSign sx sy).extAttach3 (perm i)
        (⟨(x, 1 / 3), hx1, le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩, ⟨y, hy2⟩) =
        S.extAttach3 (perm i)
          (⟨(x', 1 / 3), (supNorm_le_norm x').trans (hx'_tr.trans (by linarith [hr_tr_le i])),
            le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩,
           ⟨y', (supNorm_le_norm y').trans (hy'_tr.trans (by linarith [hr_tr_le i]))⟩) := by
      change S.extAttach3 (perm i) (_, _) = _
      congr 1
      refine Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) (Subtype.ext ?_)
      · change diagSign2 (sx (perm i)) x = x'; dsimp only [sx, x']; rw [hps]
      · change diagSign2 (sy (perm i)) y = y'; dsimp only [sy, y']; rw [hps]
    rw [hatt_eq, hΦ_compat i x' y' hx'_tr hy'_tr]
    let qΦ : ({q : Euc 2 × Euc 2 | supNorm q.1 ≤ R_box i ∧ supNorm q.2 ≤ R_box i} : Set (Euc 2 × Euc 2)) :=
      ⟨Φ i (x', y'), hΦ1, hΦ2⟩
    let qΦB : Box74 := ⟨Φ i (x', y'), hΦ1.trans (by linarith [hR_le i]), hΦ2.trans (by linarith [hR_le i])⟩
    have hqΦ_eq : S.extBelt2 i
        (⟨(Φ i (x', y')).1, (hΦ_bound i x' y' hx'_tr hy'_tr).1.trans (by norm_num)⟩,
         psiS2 ⟨(Φ i (x', y')).2, (hΦ_bound i x' y' hx'_tr hy'_tr).2.trans (by norm_num)⟩) = φ_box i qΦ := rfl
    rw [hqΦ_eq]
    have hmemU : φ_box i qΦ ∈ U_fix := ((hspec i).2.2.1 qΦB hΦ1 hΦ2).1
    change H_loc_M.homeo 1 (F.homeo 1 (φ_box i qΦ)) = _
    rw [hF_fix 1 (φ_box i qΦ) hmemU]
    obtain ⟨_, hactM⟩ := hHlocM_on i 1 qΦ
    rw [hactM]
    have hinv_eq : (H_loc i).homeo 1 qΦ.1 = (x, y) := by
      dsimp only [qΦ]; rw [hact']
      exact Prod.ext (diagSign2_invol (sx_ι i) x) (diagSign2_invol (sy_ι i) y)
    change S.extBelt2 i (⟨((H_loc i).homeo 1 qΦ.1).1, _⟩, psiS2 ⟨((H_loc i).homeo 1 qΦ.1).2, _⟩) = _
    congr 1
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hinv_eq))
      (congrArg psiS2 (Subtype.ext (congrArg Prod.snd hinv_eq)))

/-- **Step 2 of Step 5 (`exists_beltStretched23_5d`)**:
From locally coordinate-aligned `S₁, H₁`, chooses safe cap-stretch radii `r₀ i < r_sq i / 4`,
reparametrizes `S₂ := S₁.reparamH3CapStretch`, and builds the belt-tube stretch `G_lo` (`H₂ := G_lo.comp H₁`)
giving exact cap & lower-collar formulas plus core separation! -/
private lemma exists_beltStretched23_5d
    {W M₀ M_mid M₁ ι κ : Type*}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    [DecidableEq κ]
    (S₁ : Smooth23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (perm : ι ≃ κ)
    (p : ι → M_mid)
    (hp_belt : ∀ i, p i = S₁.extBelt2 i
      (⟨0, by change supNorm (0 : Euc 2) ≤ 2; rw [supNorm_zero]; norm_num⟩,
       ⟨(0, 1 / 3), by rw [supNorm_zero]; norm_num, by norm_num, le_rfl, Or.inr (Or.inr rfl)⟩))
    (H₁ : GlobalIsotopy M_mid)
    (r_sq : ι → ℝ) (hr_sq_pos : ∀ i, 0 < r_sq i) (hr_sq_le : ∀ i, r_sq i ≤ 1 / 4)
    (hH₁_inter : ∀ (i : ι) (j : κ),
      ((H₁.homeo 1) '' S₁.attachSphere3 j) ∩ S₁.beltSphere2 i = if perm i = j then {p i} else ∅)
    (hH₁_local : ∀ i (x y : Euc 2) (_hx : supNorm x ≤ r_sq i) (_hy : supNorm y ≤ r_sq i)
        (hx1 : supNorm x ≤ 1) (hy2 : supNorm y ≤ 2),
      H₁.homeo 1 (S₁.extAttach3 (perm i)
        (⟨(x, 1 / 3), hx1, le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩, ⟨y, hy2⟩)) =
      S₁.extBelt2 i (⟨x, hx1.trans (by norm_num)⟩, psiS2 ⟨y, hy2⟩)) :
    ∃ (r₀ : ι → ℝ) (hr₀_pos : ∀ i, 0 < r₀ i) (hr₀_1 : ∀ i, r₀ i < 1) (G_lo : GlobalIsotopy M_mid),
      let S₂ := S₁.reparamH3CapStretch (fun j => r₀ (perm.symm j))
        (fun j => hr₀_pos (perm.symm j)) (fun j => hr₀_1 (perm.symm j))
      let H₂ := G_lo.comp H₁
      let z_c : ι → ℝ := fun i => 1 / 3 + r₀ i / (4 - r₀ i)
      (∀ i, 4 * r₀ i < r_sq i) ∧
      (∀ (i : ι) (s : S2Belt) (u : Cube2R2),
        ∃ hu' : supNorm (plTwoKnotRatio (r₀ i) (2 * r₀ i) 1 (5 / 4) (supNorm u.1) • u.1) ≤ 2,
          G_lo.homeo 1 (S₂.extBelt2 i (u, s)) =
            S₂.extBelt2 i (⟨plTwoKnotRatio (r₀ i) (2 * r₀ i) 1 (5 / 4) (supNorm u.1) • u.1, hu'⟩, s)) ∧
      (∀ (i : ι) (x : Euc 2) (hx : supNorm x ≤ 1) (y : Cube2R2), supNorm y.1 ≤ r_sq i →
        H₂.homeo 1 (S₂.extAttach3 (perm i) (⟨(x, 1 / 3), hx, le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩, y)) =
          S₂.extBelt2 i (⟨x, hx.trans (by norm_num)⟩, psiS2 y)) ∧
      (∀ (i : ι) (x : Euc 2) (hx : supNorm x = 1) (z : ℝ) (hz1 : 1 / 3 ≤ z) (hz2 : z ≤ z_c i)
          (hz1' : z ≤ 1) (y : Cube2R2), supNorm y.1 ≤ r_sq i →
        ∃ hx_c : supNorm ((1 + (1 / 4) * ((z - 1 / 3) / (z_c i - 1 / 3))) • x) ≤ 2,
          H₂.homeo 1 (S₂.extAttach3 (perm i) (⟨(x, z), hx.le, hz1, hz1', Or.inl hx⟩, y)) =
            S₂.extBelt2 i (⟨(1 + (1 / 4) * ((z - 1 / 3) / (z_c i - 1 / 3))) • x, hx_c⟩, psiS2 y)) ∧
      (∀ (i k : ι) (q : S2Att3) (x : Cube2R2) (s : S2Belt), supNorm x.1 ≤ 5 / 4 →
        H₂.homeo 1 (S₂.extAttach3 (perm k) (q, ⟨0, by change supNorm (0 : Euc 2) ≤ 2; rw [supNorm_zero]; norm_num⟩)) =
          S₂.extBelt2 i (x, s) → k = i ∧ q.1.2 ≤ z_c i) := by
  classical
  let z0C : Cube2R2 := ⟨0, by change supNorm (0 : Euc 2) ≤ 2; rw [supNorm_zero]; norm_num⟩
  let pS2B : S2Belt := ⟨(0, 1 / 3), by rw [supNorm_zero]; norm_num, by norm_num, le_rfl, Or.inr (Or.inr rfl)⟩
  let pS2A : S2Att3 := ⟨(0, 1 / 3), by rw [supNorm_zero]; norm_num, le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩
  have hpsi0 : psiS2 z0C = pS2B := Subtype.ext (by
    change psiS2Fun 0 = (0, 1 / 3)
    rw [psiS2Fun_of_le_one (by rw [supNorm_zero]; norm_num)])
  have hp_H1 : ∀ i, H₁.homeo 1 (S₁.extAttach3 (perm i) (pS2A, z0C)) = p i := fun i => by
    have h0 := hH₁_local i 0 0 (by rw [supNorm_zero]; exact (hr_sq_pos i).le)
      (by rw [supNorm_zero]; exact (hr_sq_pos i).le) (by rw [supNorm_zero]; norm_num) (by rw [supNorm_zero]; norm_num)
    rw [hp_belt i, h0]; congr 1; exact Prod.ext rfl hpsi0
  have hH1Att_cl : ∀ j, IsClosed (H₁.homeo 1 '' S₁.attachSphere3 j) := fun j =>
    ((isCompact_range ((S₁.continuous_extAttach3 j).comp (continuous_id.prodMk continuous_const))).image
      (H₁.homeo 1).continuous).isClosed
  have hH1Att_lf : LocallyFinite (fun j => H₁.homeo 1 '' S₁.attachSphere3 j) :=
    (locallyFinite_image_homeo (H₁.homeo 1) S₁.locallyFinite_extAttach3).subset fun j _ h => by
      rcases h with ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨S₁.extAttach3 j (q, z0C), ⟨(q, z0C), rfl⟩, rfl⟩
  have hr₀_ex : ∀ i : ι, ∃ r₀_i : ℝ, 0 < r₀_i ∧ 4 * r₀_i < r_sq i ∧
      (∀ (x : Cube2R2) (s : S2Belt), supNorm x.1 ≤ 2 * r₀_i →
        (∀ j, j ≠ perm i → S₁.extBelt2 i (x, s) ∉ H₁.homeo 1 '' S₁.attachSphere3 j) ∧
        (∀ q : S2Att3, ¬ (q.1.2 = 1 / 3 ∧ supNorm q.1.1 < r_sq i) →
          S₁.extBelt2 i (x, s) ≠ H₁.homeo 1 (S₁.extAttach3 (perm i) (q, z0C)))) := by
    intro i
    let Z_other : Set M_mid := ⋃ (j : κ) (_ : j ≠ perm i), H₁.homeo 1 '' S₁.attachSphere3 j
    have hZ_other_cl : IsClosed Z_other := isClosed_iUnion_ne_of_locallyFinite hH1Att_lf hH1Att_cl (perm i)
    let S_out : Set S2Att3 := {q : S2Att3 | ¬ (q.1.2 = 1 / 3 ∧ supNorm q.1.1 < r_sq i)}
    have hS_out_cl : IsClosed S_out := by
      have hopen : IsOpen {q : S2Att3 | q.1.2 = 1 / 3 ∧ supNorm q.1.1 < r_sq i} := by
        have hEq : {q : S2Att3 | q.1.2 = 1 / 3 ∧ supNorm q.1.1 < r_sq i} =
            {q : S2Att3 | supNorm q.1.1 < r_sq i ∧ q.1.2 < 1} := by
          ext q; simp only [mem_ofPred_eq]; constructor
          · rintro ⟨hz, hx⟩; exact ⟨hx, by linarith⟩
          · rintro ⟨hx, hz⟩
            have hsn : supNorm q.1.1 < 1 := hx.trans_le (by linarith [hr_sq_le i])
            refine ⟨?_, hx⟩
            rcases q.2.2.2.2 with h1 | h2 | h3
            · linarith
            · exact h2
            · linarith
        rw [hEq]
        exact (isOpen_lt (continuous_supNorm.comp (continuous_fst.comp continuous_subtype_val)) continuous_const).inter
          (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const)
      exact hopen.isClosed_compl
    let Z_out : Set M_mid := (fun q : S2Att3 => H₁.homeo 1 (S₁.extAttach3 (perm i) (q, z0C))) '' S_out
    have hZ_out_cl : IsClosed Z_out :=
      (hS_out_cl.isCompact.image
        ((H₁.homeo 1).continuous.comp ((S₁.continuous_extAttach3 (perm i)).comp (continuous_id.prodMk continuous_const)))).isClosed
    have hZ_open : IsOpen (Z_other ∪ Z_out)ᶜ := (hZ_other_cl.union hZ_out_cl).isOpen_compl
    have h0_mem : ∀ s : S2Belt, S₁.extBelt2 i (z0C, s) ∈ (Z_other ∪ Z_out)ᶜ := fun s hmem => by
      have hs_belt : S₁.extBelt2 i (z0C, s) ∈ S₁.beltSphere2 i := ⟨s, rfl⟩
      rcases hmem with h1 | ⟨q, hq_out, hqEq⟩
      · rcases mem_iUnion₂.mp h1 with ⟨j, hne, hj⟩
        have hEmpty := hH₁_inter i j
        rw [ite_eq_right (Ne.symm hne)] at hEmpty
        exact hEmpty ▸ ⟨hj, hs_belt⟩
      · have hInt := hH₁_inter i (perm i)
        rw [ite_eq_left rfl] at hInt
        have hpEq : S₁.extBelt2 i (z0C, s) = p i :=
          mem_singleton_iff.mp (hInt ▸ ⟨⟨S₁.extAttach3 (perm i) (q, z0C), ⟨q, rfl⟩, hqEq⟩, hs_belt⟩)
        have hqEqA : q = pS2A :=
          congrArg Prod.fst (S₁.injective_extAttach3 (perm i)
            ((H₁.homeo 1).injective (hqEq.trans (hpEq.trans (hp_H1 i).symm))))
        apply hq_out; rw [hqEqA]; exact ⟨rfl, by change supNorm (0 : Euc 2) < r_sq i; rw [supNorm_zero]; exact hr_sq_pos i⟩
    obtain ⟨r_safe, hr_safe_pos, hr_safe_le, hsafe⟩ :=
      exists_radius_of_compact_slice_mem_open (S₁.extBelt2 i) (S₁.continuous_extBelt2 i) hZ_open h0_mem
        (show (0 : ℝ) < r_sq i / 3 by linarith [hr_sq_pos i])
    refine ⟨r_safe / 2, by linarith, by linarith, fun x s hx => ?_⟩
    have hnot : S₁.extBelt2 i (x, s) ∉ Z_other ∪ Z_out := hsafe x s (by linarith)
    exact ⟨fun j hne hj => hnot (Or.inl (mem_iUnion₂.mpr ⟨j, hne, hj⟩)),
      fun q hq_out hEq => hnot (Or.inr ⟨q, hq_out, hEq.symm⟩)⟩
  let r₀ : ι → ℝ := fun i => (hr₀_ex i).choose
  have hr₀_pos : ∀ i, 0 < r₀ i := fun i => (hr₀_ex i).choose_spec.1
  have hr₀_4 : ∀ i, 4 * r₀ i < r_sq i := fun i => (hr₀_ex i).choose_spec.2.1
  have hr₀_safe := fun i => (hr₀_ex i).choose_spec.2.2
  have hr₀_1 : ∀ i, r₀ i < 1 := fun i => by linarith [hr₀_4 i, hr_sq_le i]
  have hr₀_3 : ∀ i, 3 * r₀ i < 1 := fun i => by linarith [hr₀_4 i, hr_sq_le i]
  let S₂ := S₁.reparamH3CapStretch (fun j => r₀ (perm.symm j))
    (fun j => hr₀_pos (perm.symm j)) (fun j => hr₀_1 (perm.symm j))
  let β_lo : ι → S2Belt × Cube2R2 → M_mid := fun i p => S₂.extBelt2 i (p.2, p.1)
  have hβlo_cont : ∀ i, Continuous (β_lo i) := fun i =>
    (S₂.continuous_extBelt2 i).comp (continuous_snd.prodMk continuous_fst)
  have hβlo_inj : ∀ i, Function.Injective (β_lo i) := fun i p₁ p₂ h => by
    have h1 := S₂.injective_extBelt2 i h
    exact Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)
  have hβlo_open : ∀ i, IsOpen (β_lo i '' (Set.univ ×ˢ {u : Cube2R2 | supNorm u.1 < 7 / 4})) := fun i =>
    isOpen_tube_S2Belt_4d (β_lo i) (hβlo_cont i) (hβlo_inj i) (by norm_num) (by norm_num)
  have hβlo_disj : Pairwise (Disjoint on fun i => Set.range (β_lo i)) := fun i₁ i₂ hne =>
    Set.disjoint_left.mpr fun _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ =>
      Set.disjoint_left.mp (S₂.disjoint_extBelt2 hne) ⟨(p₁.2, p₁.1), hp₁⟩ ⟨(p₂.2, p₂.1), hp₂⟩
  have hβlo_lf : LocallyFinite (fun i => Set.range (β_lo i)) :=
    S₂.locallyFinite_extBelt2.subset fun i _ ⟨p, hp⟩ => ⟨(p.2, p.1), hp⟩
  obtain ⟨G_lo, hGlo_out, _, hGlo_on⟩ :=
    exists_simultaneous_cube_twoKnot_tube_isotopy β_lo hβlo_cont hβlo_inj hβlo_open hβlo_disj hβlo_lf
      r₀ (fun i => 2 * r₀ i) (fun _ => 1) (fun _ => 5 / 4)
      hr₀_pos (fun i => by linarith [hr₀_pos i]) (fun i => by linarith [hr₀_4 i, hr_sq_le i])
      (fun _ => one_pos) (fun _ => by norm_num) (fun _ => by norm_num)
  have hS2_ext_eq : ∀ (i : ι) (q : S2Att3) (y : Cube2R2),
      S₂.extAttach3 (perm i) (q, y) =
        S₁.extAttach3 (perm i) ((s2Att3CapStretchHomeo (hr₀_pos i) (hr₀_1 i)).symm q, y) := fun i q y => by
    change S₁.extAttach3 (perm i) ((s2Att3CapStretchHomeo (hr₀_pos (perm.symm (perm i)))
      (hr₀_1 (perm.symm (perm i)))).symm q, y) = _
    have hps : perm.symm (perm i) = i := perm.symm_apply_apply i
    congr 1; refine Prod.ext ?_ rfl
    generalize perm.symm (perm i) = k at hps ⊢; subst hps; rfl
  refine ⟨r₀, hr₀_pos, hr₀_1, G_lo, hr₀_4, hGlo_on, ?_, ?_, ?_⟩
  · -- `hH2_southCap`
    intro i x hx y hy
    have hpos := hr₀_pos i; have h4 := hr₀_4 i; have hsq := hr_sq_le i
    rw [hS2_ext_eq i]
    have hrx : supNorm (r₀ i • x) ≤ r₀ i := by
      rw [supNorm_smul, abs_of_pos hpos]; nlinarith [supNorm_nonneg x]
    have hrx_sq : supNorm (r₀ i • x) ≤ r_sq i := by linarith
    have hrx_1 : supNorm (r₀ i • x) ≤ 1 := by linarith
    have hq0 : (s2Att3CapStretchHomeo (hr₀_pos i) (hr₀_1 i)).symm
        ⟨(x, 1 / 3), hx, le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩ =
        ⟨(r₀ i • x, 1 / 3), hrx_1, le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩ :=
      Subtype.ext (s2Att3CapStretchHomeo_symm_southCap (hr₀_pos i) (hr₀_1 i) hx)
    change G_lo.homeo 1 (H₁.homeo 1 (S₁.extAttach3 (perm i) (_, y))) = _
    rw [hq0, hH₁_local i (r₀ i • x) y.1 hrx_sq hy hrx_1 y.2]
    obtain ⟨_, hact⟩ := hGlo_on i (psiS2 y) ⟨r₀ i • x, hrx_1.trans (by norm_num)⟩
    change G_lo.homeo 1 (β_lo i (psiS2 y, _)) = _
    rw [hact]
    change S₂.extBelt2 i (_, psiS2 y) = S₂.extBelt2 i (⟨x, _⟩, psiS2 y)
    congr 1; refine Prod.ext (Subtype.ext ?_) rfl
    change plTwoKnotRatio (r₀ i) (2 * r₀ i) 1 (5 / 4) (supNorm (r₀ i • x)) • (r₀ i • x) = x
    unfold plTwoKnotRatio; rw [ite_eq_left hrx, smul_smul, one_div_mul_cancel hpos.ne', one_smul]
  · -- `hH2_lowerCollar`
    intro i x hx z hz1 hz2 hz1' y hy
    have hpos := hr₀_pos i; have h4 := hr₀_4 i; have h1 := hr₀_1 i; have hsq := hr_sq_le i
    have hden : (0 : ℝ) < 4 - r₀ i := by linarith
    have hzc_gt : 1 / 3 < 1 / 3 + r₀ i / (4 - r₀ i) := by
      have : 0 < r₀ i / (4 - r₀ i) := div_pos hpos hden; linarith
    have hx_c : supNorm ((1 + (1 / 4) * ((z - 1 / 3) / (1 / 3 + r₀ i / (4 - r₀ i) - 1 / 3))) • x) ≤ 2 := by
      have hu0 : 0 ≤ (z - 1 / 3) / (1 / 3 + r₀ i / (4 - r₀ i) - 1 / 3) := div_nonneg (by linarith) (by linarith)
      have hu1 : (z - 1 / 3) / (1 / 3 + r₀ i / (4 - r₀ i) - 1 / 3) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      rw [supNorm_smul, abs_of_pos (by linarith), hx, mul_one]; linarith
    refine ⟨hx_c, ?_⟩
    rw [hS2_ext_eq i]
    set ρ : ℝ := r₀ i + (4 - r₀ i) * (z - 1 / 3)
    have hρ_lo : r₀ i ≤ ρ := by dsimp only [ρ]; nlinarith
    have hρ_hi : ρ ≤ 2 * r₀ i := by
      dsimp only [ρ]
      have hmul := mul_le_mul_of_nonneg_left (show z - 1 / 3 ≤ r₀ i / (4 - r₀ i) by linarith) hden.le
      rw [mul_div_cancel₀ _ hden.ne'] at hmul; linarith
    have hρ_pos : 0 < ρ := lt_of_lt_of_le hpos hρ_lo
    have hsn_ρ : supNorm (ρ • x) = ρ := by rw [supNorm_smul, abs_of_pos hρ_pos, hx, mul_one]
    have hρ_1 : supNorm (ρ • x) ≤ 1 := by rw [hsn_ρ]; linarith
    have hρ_sq : supNorm (ρ • x) ≤ r_sq i := by rw [hsn_ρ]; linarith
    have hq0 : (s2Att3CapStretchHomeo (hr₀_pos i) (hr₀_1 i)).symm
        ⟨(x, z), hx.le, hz1, hz1', Or.inl hx⟩ =
        ⟨(ρ • x, 1 / 3), hρ_1, le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩ := by
      refine Subtype.ext (s2Att3CapStretchHomeo_symm_lowerBand (hr₀_pos i) (hr₀_3 i) hx hz1 ?_)
      have : 0 < r₀ i / (4 - r₀ i) := div_pos hpos hden
      have : 2 * r₀ i / (4 - r₀ i) = r₀ i / (4 - r₀ i) + r₀ i / (4 - r₀ i) := by ring
      linarith
    change G_lo.homeo 1 (H₁.homeo 1 (S₁.extAttach3 (perm i) (_, y))) = _
    rw [hq0, hH₁_local i (ρ • x) y.1 hρ_sq hy hρ_1 y.2]
    obtain ⟨_, hact⟩ := hGlo_on i (psiS2 y) ⟨ρ • x, hρ_1.trans (by norm_num)⟩
    change G_lo.homeo 1 (β_lo i (psiS2 y, _)) = _
    rw [hact]
    change S₂.extBelt2 i (_, psiS2 y) = S₂.extBelt2 i (_, psiS2 y)
    congr 1; refine Prod.ext (Subtype.ext ?_) rfl
    change plTwoKnotRatio (r₀ i) (2 * r₀ i) 1 (5 / 4) (supNorm (ρ • x)) • (ρ • x) = _
    rw [hsn_ρ, smul_smul, plTwoKnotRatio_mul hpos]
    congr 1
    unfold plTwoKnot
    by_cases hle1 : ρ ≤ r₀ i
    · have hρeq : ρ = r₀ i := le_antisymm hle1 hρ_lo
      have hz_eq : z = 1 / 3 := by dsimp only [ρ] at hρeq; nlinarith
      rw [ite_eq_left hle1, hρeq, hz_eq]; field_simp [hpos.ne']; ring
    · rw [ite_eq_right hle1, ite_eq_left hρ_hi]
      dsimp only [ρ]
      have hzc_ne : (1 / 3 + r₀ i / (4 - r₀ i)) - 1 / 3 ≠ 0 := by linarith
      field_simp [hpos.ne', hden.ne', hzc_ne]; ring
  · -- `hH2_core_sep`
    intro i k q x s hx54 hEq
    set m₁ := H₁.homeo 1 (S₂.extAttach3 (perm k) (q, z0C))
    change G_lo.homeo 1 m₁ = S₂.extBelt2 i (x, s) at hEq
    have hm1_in : m₁ ∈ ⋃ l, β_lo l '' (Set.univ ×ˢ {u : Cube2R2 | supNorm u.1 < 7 / 4}) := by
      by_contra hnot
      have hfix := hGlo_out 1 m₁ hnot
      rw [hfix] at hEq
      exact hnot (mem_iUnion.mpr ⟨i, (s, x), ⟨trivial, show supNorm x.1 < 7 / 4 by linarith [hx54]⟩, hEq.symm⟩)
    rcases mem_iUnion.mp hm1_in with ⟨l, ⟨s', x'⟩, ⟨_, _⟩, hm1_eq⟩
    obtain ⟨hu', hact⟩ := hGlo_on l s' x'
    have hEq2 : β_lo l (s', ⟨plTwoKnotRatio (r₀ l) (2 * r₀ l) 1 (5 / 4) (supNorm x'.1) • x'.1, hu'⟩) =
        S₂.extBelt2 i (x, s) := hact.symm.trans (hm1_eq.symm ▸ hEq)
    have hli : l = i := by
      by_contra hne
      exact Set.disjoint_left.mp (S₂.disjoint_extBelt2 hne) ⟨_, rfl⟩ ⟨_, hEq2.symm⟩
    subst hli
    have hx_eq : plTwoKnotRatio (r₀ l) (2 * r₀ l) 1 (5 / 4) (supNorm x'.1) • x'.1 = x.1 :=
      congrArg (fun u : Cube2R2 => u.1) (congrArg Prod.fst (S₂.injective_extBelt2 l hEq2))
    have hpl_le : plTwoKnot (r₀ l) (2 * r₀ l) 1 (5 / 4) (supNorm x'.1) ≤ 5 / 4 := by
      have hpos := plTwoKnotRatio_pos (a₁ := r₀ l) (a₂ := 2 * r₀ l) (b₁ := 1) (b₂ := 5 / 4) (s := supNorm x'.1)
        (hr₀_pos l) (by linarith [hr₀_pos l]) (by linarith [hr₀_4 l, hr_sq_le l])
        one_pos (by norm_num) (by norm_num)
      have hsn : supNorm x.1 = plTwoKnot (r₀ l) (2 * r₀ l) 1 (5 / 4) (supNorm x'.1) := by
        rw [← hx_eq, supNorm_smul, abs_of_pos hpos, plTwoKnotRatio_mul (hr₀_pos l)]
      linarith
    have hx'_le : supNorm x'.1 ≤ 2 * r₀ l :=
      (plTwoKnot_le_b2_iff (a₁ := r₀ l) (a₂ := 2 * r₀ l) (b₁ := 1) (b₂ := 5 / 4)
        (hr₀_pos l) (by linarith [hr₀_pos l]) (by linarith [hr₀_4 l, hr_sq_le l])
        one_pos (by norm_num) (by norm_num)).mp hpl_le
    have hsafe := hr₀_safe l x' s' hx'_le
    have hm1_eq' : S₁.extBelt2 l (x', s') = m₁ := hm1_eq
    have hki : k = l := by
      by_contra hne
      have hm1_att : m₁ ∈ H₁.homeo 1 '' S₁.attachSphere3 (perm k) := by
        rw [← S₁.attachSphere3_reparamH3CapStretch (fun j => r₀ (perm.symm j))
          (fun j => hr₀_pos (perm.symm j)) (fun j => hr₀_1 (perm.symm j)) (perm k)]
        exact ⟨S₂.extAttach3 (perm k) (q, z0C), ⟨q, rfl⟩, rfl⟩
      exact hsafe.1 (perm k) (fun h => hne (perm.injective h)) (hm1_eq'.symm ▸ hm1_att)
    subst hki
    refine ⟨rfl, ?_⟩
    set q₀ := (s2Att3CapStretchHomeo (hr₀_pos k) (hr₀_1 k)).symm q
    have hm1_q0 : m₁ = H₁.homeo 1 (S₁.extAttach3 (perm k) (q₀, z0C)) := by
      dsimp only [m₁]; rw [hS2_ext_eq k q z0C]
    have hq0_in : q₀.1.2 = 1 / 3 ∧ supNorm q₀.1.1 < r_sq k := by
      by_contra hnot
      exact hsafe.2 q₀ hnot (hm1_eq'.trans hm1_q0)
    have hq0_1 : supNorm q₀.1.1 ≤ 1 := hq0_in.2.le.trans (by linarith [hr_sq_le k])
    let q₀A : S2Att3 := ⟨(q₀.1.1, 1 / 3), hq0_1, le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩
    have hq0_sub : q₀ = q₀A := Subtype.ext (Prod.ext rfl hq0_in.1)
    have hm1_loc : m₁ = S₁.extBelt2 k (⟨q₀.1.1, hq0_1.trans (by norm_num)⟩, psiS2 z0C) :=
      (hm1_q0.trans (congrArg (fun r : S2Att3 => H₁.homeo 1 (S₁.extAttach3 (perm k) (r, z0C))) hq0_sub)).trans
        (hH₁_local k q₀.1.1 0 hq0_in.2.le (by rw [supNorm_zero]; exact (hr_sq_pos k).le) hq0_1 z0C.2)
    have hq0_x' : q₀.1.1 = x'.1 :=
      congrArg (fun u : Cube2R2 => u.1) (congrArg Prod.fst (S₁.injective_extBelt2 k (hm1_loc.symm.trans hm1_eq'.symm)))
    have hdisk := (s2Att3CapStretchHomeo_symm_southDisk_iff (c := 2) (hr₀_pos k) (by norm_num)
      (by linarith [hr₀_4 k, hr_sq_le k]) q).mp ⟨hq0_in.1, by rw [hq0_x']; exact hx'_le⟩
    have hsimp : (2 - 1 : ℝ) * r₀ k / (4 - r₀ k) = r₀ k / (4 - r₀ k) := by ring
    linarith

/-- **Steps 3–5 of Step 5 (`product_of_beltStretched23_5d`)**:
Given the cap-stretched and belt-stretched cobordism `(S₂, H₂)` from Step 2, executes:
- Step 3: compactly separated `2 * δ_y i` attaching-tube shrinkage `G_hi`;
- Step 4: box `y`-expansion `G_y` canceling `G_hi` identically on `supNorm y ≤ 5/4` while preserving `x`;
- Step 5: in-place collar absorption `S₂.toAligned23HandleData` → `product_of_aligned23HandleData_5d`! -/
private lemma product_of_beltStretched23_5d
    {W M₀ M_mid M₁ ι κ : Type*}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (S₁ : Smooth23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (perm : ι ≃ κ)
    (H₁ : GlobalIsotopy M_mid)
    (r_sq : ι → ℝ) (hr_sq_pos : ∀ i, 0 < r_sq i) (hr_sq_le : ∀ i, r_sq i ≤ 1 / 4)
    (hH₁_local : ∀ i (x y : Euc 2) (_hx : supNorm x ≤ r_sq i) (_hy : supNorm y ≤ r_sq i)
        (hx1 : supNorm x ≤ 1) (hy2 : supNorm y ≤ 2),
      H₁.homeo 1 (S₁.extAttach3 (perm i)
        (⟨(x, 1 / 3), hx1, le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩, ⟨y, hy2⟩)) =
      S₁.extBelt2 i (⟨x, hx1.trans (by norm_num)⟩, psiS2 ⟨y, hy2⟩))
    (r₀ : ι → ℝ) (hr₀_pos : ∀ i, 0 < r₀ i) (hr₀_4 : ∀ i, 4 * r₀ i < r_sq i) (hr₀_1 : ∀ i, r₀ i < 1)
    (G_lo : GlobalIsotopy M_mid)
    (hGlo_on : ∀ (i : ι) (s : S2Belt) (u : Cube2R2),
      ∃ hu' : supNorm (plTwoKnotRatio (r₀ i) (2 * r₀ i) 1 (5 / 4) (supNorm u.1) • u.1) ≤ 2,
        G_lo.homeo 1 (S₁.extBelt2 i (u, s)) =
          S₁.extBelt2 i (⟨plTwoKnotRatio (r₀ i) (2 * r₀ i) 1 (5 / 4) (supNorm u.1) • u.1, hu'⟩, s))
    (hH2_southCap : ∀ (i : ι) (x : Euc 2) (hx : supNorm x ≤ 1) (y : Cube2R2), supNorm y.1 ≤ r_sq i →
      (G_lo.comp H₁).homeo 1
        ((S₁.reparamH3CapStretch (fun j => r₀ (perm.symm j)) (fun j => hr₀_pos (perm.symm j))
          (fun j => hr₀_1 (perm.symm j))).extAttach3 (perm i)
          (⟨(x, 1 / 3), hx, le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩, y)) =
        S₁.extBelt2 i (⟨x, hx.trans (by norm_num)⟩, psiS2 y))
    (hH2_lowerCollar : ∀ (i : ι) (x : Euc 2) (hx : supNorm x = 1) (z : ℝ)
        (hz1 : 1 / 3 ≤ z) (hz2 : z ≤ 1 / 3 + r₀ i / (4 - r₀ i)) (hz1' : z ≤ 1)
        (y : Cube2R2), supNorm y.1 ≤ r_sq i →
      ∃ hx_c : supNorm ((1 + (1 / 4) * ((z - 1 / 3) / (1 / 3 + r₀ i / (4 - r₀ i) - 1 / 3))) • x) ≤ 2,
        (G_lo.comp H₁).homeo 1
          ((S₁.reparamH3CapStretch (fun j => r₀ (perm.symm j)) (fun j => hr₀_pos (perm.symm j))
            (fun j => hr₀_1 (perm.symm j))).extAttach3 (perm i)
            (⟨(x, z), hx.le, hz1, hz1', Or.inl hx⟩, y)) =
          S₁.extBelt2 i (⟨(1 + (1 / 4) * ((z - 1 / 3) / (1 / 3 + r₀ i / (4 - r₀ i) - 1 / 3))) • x, hx_c⟩, psiS2 y))
    (hH2_core_sep : ∀ (i k : ι) (q : S2Att3) (x : Cube2R2) (s : S2Belt), supNorm x.1 ≤ 5 / 4 →
      (G_lo.comp H₁).homeo 1
        ((S₁.reparamH3CapStretch (fun j => r₀ (perm.symm j)) (fun j => hr₀_pos (perm.symm j))
          (fun j => hr₀_1 (perm.symm j))).extAttach3 (perm k)
          (q, ⟨0, by change supNorm (0 : Euc 2) ≤ 2; rw [supNorm_zero]; norm_num⟩)) =
        S₁.extBelt2 i (x, s) → k = i ∧ q.1.2 ≤ 1 / 3 + r₀ i / (4 - r₀ i)) :
    ∃ e : W ≃ₜ M₀ × unitInterval,
      ∀ m : M₀, e (S₁.lo.collarLoHomeo.symm (m, ⟨0, le_rfl, by norm_num⟩)).1.1 = (m, 0) := by
  classical
  let z0C : Cube2R2 := ⟨0, by change supNorm (0 : Euc 2) ≤ 2; rw [supNorm_zero]; norm_num⟩
  let S₂ := S₁.reparamH3CapStretch (fun j => r₀ (perm.symm j))
    (fun j => hr₀_pos (perm.symm j)) (fun j => hr₀_1 (perm.symm j))
  let H₂ : GlobalIsotopy M_mid := G_lo.comp H₁
  let z_c : ι → ℝ := fun i => 1 / 3 + r₀ i / (4 - r₀ i)
  let z_c' : ι → ℝ := fun i => 1 / 3 + 2 * r₀ i / (4 - r₀ i)
  have hr₀_3 : ∀ i, 3 * r₀ i < 1 := fun i => by linarith [hr₀_4 i, hr_sq_le i]
  have hz_c_gt : ∀ i, 1 / 3 < z_c i := fun i => by
    dsimp only [z_c]; have : 0 < r₀ i / (4 - r₀ i) := div_pos (hr₀_pos i) (by linarith [hr₀_1 i]); linarith
  have hz_c_lt_zc' : ∀ i, z_c i < z_c' i := fun i => by
    dsimp only [z_c, z_c']; have : 0 < r₀ i / (4 - r₀ i) := div_pos (hr₀_pos i) (by linarith [hr₀_1 i])
    have : 2 * r₀ i / (4 - r₀ i) = r₀ i / (4 - r₀ i) + r₀ i / (4 - r₀ i) := by ring
    linarith
  have hz_c'_lt : ∀ i, z_c' i < 2 / 3 := fun i => by
    dsimp only [z_c']
    have hden : (0 : ℝ) < 4 - r₀ i := by linarith [hr₀_1 i]
    have : 2 * r₀ i / (4 - r₀ i) < 1 / 3 := (div_lt_iff₀ hden).mpr (by linarith [hr₀_4 i, hr_sq_le i])
    linarith
  have hz_c_lt : ∀ i, z_c i < 2 / 3 := fun i => (hz_c_lt_zc' i).trans (hz_c'_lt i)
  have hS2_ext_eq : ∀ (i : ι) (q : S2Att3) (y : Cube2R2),
      S₂.extAttach3 (perm i) (q, y) =
        S₁.extAttach3 (perm i) ((s2Att3CapStretchHomeo (hr₀_pos i) (hr₀_1 i)).symm q, y) := fun i q y => by
    change S₁.extAttach3 (perm i) ((s2Att3CapStretchHomeo (hr₀_pos (perm.symm (perm i)))
      (hr₀_1 (perm.symm (perm i)))).symm q, y) = _
    have hps : perm.symm (perm i) = i := perm.symm_apply_apply i
    congr 1; refine Prod.ext ?_ rfl
    generalize perm.symm (perm i) = k at hps ⊢; subst hps; rfl
  -- Step 3A: Closedness of `B54` and separation radius `δ_y k`:
  let B54 : Set M_mid := ⋃ i, S₂.extBelt2 i '' ({x : Cube2R2 | supNorm x.1 ≤ 5 / 4} ×ˢ Set.univ)
  have hB54_cl : IsClosed B54 := by
    have hlf : LocallyFinite (fun i => S₂.extBelt2 i '' ({x : Cube2R2 | supNorm x.1 ≤ 5 / 4} ×ˢ Set.univ)) :=
      S₂.locallyFinite_extBelt2.subset fun i _ h => by rcases h with ⟨p, _, hp⟩; exact ⟨p, hp⟩
    refine hlf.isClosed_iUnion fun i => ?_
    have hK : IsCompact ({x : Cube2R2 | supNorm x.1 ≤ 5 / 4} ×ˢ (Set.univ : Set S2Belt)) :=
      ((isClosed_le (continuous_supNorm.comp continuous_subtype_val) continuous_const).isCompact).prod isCompact_univ
    exact (hK.image (S₂.continuous_extBelt2 i)).isClosed
  have hδ_ex : ∀ k : ι, ∃ δ : ℝ, 0 < δ ∧ 2 * δ < r_sq k ∧ δ < 1 / 4 ∧
      (∀ (q : S2Att3) (y : Cube2R2), z_c' k ≤ q.1.2 → supNorm y.1 ≤ 2 * δ →
        H₂.homeo 1 (S₂.extAttach3 (perm k) (q, y)) ∉ B54) := by
    intro k
    let K_rem : Set S2Att3 := {q : S2Att3 | z_c' k ≤ q.1.2}
    have : CompactSpace K_rem := isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val)).isCompact
    let f_k : Cube2R2 × K_rem → M_mid := fun p => H₂.homeo 1 (S₂.extAttach3 (perm k) (p.2.1, p.1))
    have hf_cont : Continuous f_k :=
      (H₂.homeo 1).continuous.comp ((S₂.continuous_extAttach3 (perm k)).comp
        ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst))
    have h0_mem : ∀ q : K_rem, f_k (z0C, q) ∈ B54ᶜ := fun q hB => by
      rcases mem_iUnion.mp hB with ⟨i, ⟨x, s⟩, ⟨hx54, _⟩, hEq⟩
      obtain ⟨rfl, hle⟩ := hH2_core_sep i k q.1 x s hx54 hEq.symm
      have hge : z_c' k ≤ q.1.1.2 := q.2
      linarith [hz_c_lt_zc' k]
    obtain ⟨r_y, hry_pos, hry_le, hry⟩ :=
      exists_radius_of_compact_slice_mem_open f_k hf_cont hB54_cl.isOpen_compl h0_mem
        (show (0 : ℝ) < min (r_sq k / 2) (1 / 3) by exact lt_min (by linarith [hr_sq_pos k]) (by norm_num))
    refine ⟨r_y / 2, by linarith, by linarith [min_le_left (r_sq k / 2) (1 / 3)],
      by linarith [min_le_right (r_sq k / 2) (1 / 3)], fun q y hq hy => ?_⟩
    exact hry y ⟨q, hq⟩ (by linarith)
  let δ_y : ι → ℝ := fun k => (hδ_ex k).choose
  have hδ0 : ∀ k, 0 < δ_y k := fun k => (hδ_ex k).choose_spec.1
  have hδ_rsq : ∀ k, 2 * δ_y k < r_sq k := fun k => (hδ_ex k).choose_spec.2.1
  have hδ4 : ∀ k, δ_y k < 1 / 4 := fun k => (hδ_ex k).choose_spec.2.2.1
  have hδ_sep := fun k => (hδ_ex k).choose_spec.2.2.2
  -- Step 3B: Simultaneous attaching-tube shrinkage `G_hi` (`1 ↦ δ_y, 3/2 ↦ 2 * δ_y`):
  let β_hi : κ → S2Att3 × Cube2R2 → M_mid := fun j p => H₂.homeo 1 (S₂.extAttach3 j p)
  have hβhi_cont : ∀ j, Continuous (β_hi j) := fun j => (H₂.homeo 1).continuous.comp (S₂.continuous_extAttach3 j)
  have hβhi_inj : ∀ j, Function.Injective (β_hi j) := fun j => (H₂.homeo 1).injective.comp (S₂.injective_extAttach3 j)
  have hβhi_open : ∀ j, IsOpen (β_hi j '' (Set.univ ×ˢ {u : Cube2R2 | supNorm u.1 < 7 / 4})) := fun j =>
    isOpen_tube_S2Att3_4d (β_hi j) (hβhi_cont j) (hβhi_inj j) (by norm_num) (by norm_num)
  have hβhi_disj : Pairwise (Disjoint on fun j => Set.range (β_hi j)) := fun j₁ j₂ hne =>
    Set.disjoint_left.mpr fun _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ =>
      Set.disjoint_left.mp (S₂.disjoint_extAttach3 hne) ⟨p₁, rfl⟩ ⟨p₂, (H₂.homeo 1).injective (hp₂.trans hp₁.symm)⟩
  have hβhi_lf : LocallyFinite (fun j => Set.range (β_hi j)) :=
    (locallyFinite_image_homeo (H₂.homeo 1) S₂.locallyFinite_extAttach3).subset
      fun j _ ⟨p, hp⟩ => ⟨S₂.extAttach3 j p, ⟨p, rfl⟩, hp⟩
  obtain ⟨G_hi, _, _, hGhi_on⟩ :=
    exists_simultaneous_cube_twoKnot_tube_isotopy β_hi hβhi_cont hβhi_inj hβhi_open hβhi_disj hβhi_lf
      (fun _ => 1) (fun _ => 3 / 2) (fun j => δ_y (perm.symm j)) (fun j => 2 * δ_y (perm.symm j))
      (fun _ => one_pos) (fun _ => by norm_num) (fun _ => by norm_num)
      (fun j => hδ0 (perm.symm j)) (fun j => by linarith [hδ0 (perm.symm j)]) (fun j => by linarith [hδ4 (perm.symm j)])
  let H₃ : GlobalIsotopy M_mid := G_hi.comp H₂
  -- Step 4: Simultaneous box `y`-expansion `G_y` canceling `G_hi` on `supNorm y ≤ 5/4` while preserving `x`:
  have hGy_loc_ex : ∀ i : ι, ∃ G_loc : GlobalIsotopy (Euc 2 × Euc 2),
      (∀ t (q : Euc 2 × Euc 2), (G_loc.homeo t q).1 = q.1) ∧
      (∀ t (q : Euc 2 × Euc 2), (7 / 4 ≤ supNorm q.1 ∨ 7 / 4 ≤ supNorm q.2) → G_loc.homeo t q = q) ∧
      (∀ (x y : Euc 2), supNorm x ≤ 3 / 2 → supNorm y ≤ δ_y i → G_loc.homeo 1 (x, y) = (x, (1 / δ_y i) • y)) ∧
      (∀ (x y : Euc 2), supNorm x ≤ 3 / 2 → δ_y i ≤ supNorm y → supNorm y ≤ 2 * δ_y i →
        G_loc.homeo 1 (x, y) = (x, ((1 + (supNorm y - δ_y i) / (2 * δ_y i)) / supNorm y) • y)) := fun i => by
    obtain ⟨G_loc, hfst, hout, _, hlo, hmid⟩ := exists_compact_box_y_expand_isotopy_4d (hδ0 i) (hδ4 i)
    exact ⟨G_loc, hfst, hout, hlo, hmid⟩
  let G_y_loc : ι → GlobalIsotopy (Euc 2 × Euc 2) := fun i => (hGy_loc_ex i).choose
  have hGy_fst := fun i => (hGy_loc_ex i).choose_spec.1
  have hGy_out := fun i => (hGy_loc_ex i).choose_spec.2.1
  have hGy_lo := fun i => (hGy_loc_ex i).choose_spec.2.2.1
  have hGy_mid := fun i => (hGy_loc_ex i).choose_spec.2.2.2
  let φ_y : ∀ i : ι, ({q : Euc 2 × Euc 2 | supNorm q.1 ≤ 7 / 4 ∧ supNorm q.2 ≤ 7 / 4} : Set (Euc 2 × Euc 2)) → M_mid :=
    fun i q => S₂.extBelt2 i (⟨q.1.1, q.2.1.trans (by norm_num)⟩, psiS2 ⟨q.1.2, q.2.2.trans (by norm_num)⟩)
  have hφy_cont : ∀ i, Continuous (φ_y i) := fun i =>
    (S₂.continuous_extBelt2 i).comp
      (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_psiS2.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))
  have hφy_inj : ∀ i, Function.Injective (φ_y i) := fun i q₁ q₂ h => by
    have h1 := S₂.injective_extBelt2 i h
    exact Subtype.ext (Prod.ext (congrArg (fun u : Cube2R2 => u.1) (congrArg Prod.fst h1))
      (congrArg (fun u : Cube2R2 => u.1) (injective_psiS2 (congrArg Prod.snd h1))))
  have hφy_disj : Pairwise (Disjoint on fun i => Set.range (φ_y i)) := fun i₁ i₂ hne =>
    Set.disjoint_left.mpr fun _ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ =>
      Set.disjoint_left.mp (S₂.disjoint_extBelt2 hne) ⟨_, hq₁⟩ ⟨_, hq₂⟩
  have hφy_lf : LocallyFinite (fun i => Set.range (φ_y i)) :=
    S₂.locallyFinite_extBelt2.subset fun i _ ⟨q, hq⟩ => ⟨_, hq⟩
  obtain ⟨G_y, hGyM_out, hGyM_on⟩ :=
    pasteLocallyFiniteClosedBoxIsotopies (fun _ => 7 / 4) (fun _ => by norm_num)
      φ_y hφy_cont hφy_inj hφy_disj hφy_lf G_y_loc hGy_out
  let H_tot : GlobalIsotopy M_mid := G_y.comp H₃
  have hH3_on : ∀ (k : ι) (q : S2Att3) (y : Cube2R2), supNorm y.1 ≤ 5 / 4 →
      ∃ hy' : supNorm (plTwoKnotRatio 1 (3 / 2) (δ_y k) (2 * δ_y k) (supNorm y.1) • y.1) ≤ 2 * δ_y k,
        H₃.homeo 1 (S₂.extAttach3 (perm k) (q, y)) =
          H₂.homeo 1 (S₂.extAttach3 (perm k) (q,
            ⟨plTwoKnotRatio 1 (3 / 2) (δ_y k) (2 * δ_y k) (supNorm y.1) • y.1, hy'.trans (by linarith [hδ4 k])⟩)) := by
    intro k q y hy54
    have hpos := plTwoKnotRatio_pos (a₁ := 1) (a₂ := 3 / 2) (b₁ := δ_y k) (b₂ := 2 * δ_y k) (s := supNorm y.1)
      one_pos (by norm_num) (by norm_num) (hδ0 k) (by linarith [hδ0 k]) (by linarith [hδ4 k])
    have hle : supNorm (plTwoKnotRatio 1 (3 / 2) (δ_y k) (2 * δ_y k) (supNorm y.1) • y.1) ≤ 2 * δ_y k := by
      rw [supNorm_smul, abs_of_pos hpos, plTwoKnotRatio_mul one_pos]
      exact (plTwoKnot_le_b2_iff (a₁ := 1) (a₂ := 3 / 2) (b₁ := δ_y k) (b₂ := 2 * δ_y k)
        one_pos (by norm_num) (by norm_num) (hδ0 k) (by linarith [hδ0 k]) (by linarith [hδ4 k])).mpr (by linarith)
    refine ⟨hle, ?_⟩
    obtain ⟨_, hact⟩ := hGhi_on (perm k) q y
    change G_hi.homeo 1 (β_hi (perm k) (q, y)) = _
    rw [hact]
    dsimp only [β_hi]
    congr 2; apply Prod.ext rfl; apply Subtype.ext
    change plTwoKnotRatio 1 (3 / 2) (δ_y (perm.symm (perm k))) (2 * δ_y (perm.symm (perm k))) (supNorm y.1) • y.1 = _
    rw [perm.symm_apply_apply]
  -- Step 5: Assemble `Aligned23HandleData` via `S₂.toAligned23HandleData` and return product!
  let D := S₂.toAligned23HandleData perm H_tot z_c hz_c_gt hz_c_lt
    (fun i x hx y hy54 => by
      obtain ⟨hy', h3⟩ := hH3_on i ⟨(x, 1 / 3), hx, le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩ y hy54
      set y' : Euc 2 := plTwoKnotRatio 1 (3 / 2) (δ_y i) (2 * δ_y i) (supNorm y.1) • y.1
      change G_y.homeo 1 (H₃.homeo 1 _) = _
      rw [h3, hH2_southCap i x hx ⟨y', hy'.trans (by linarith [hδ4 i])⟩ (hy'.trans (hδ_rsq i).le)]
      let qB : ({q : Euc 2 × Euc 2 | supNorm q.1 ≤ 7 / 4 ∧ supNorm q.2 ≤ 7 / 4} : Set (Euc 2 × Euc 2)) :=
        ⟨(x, y'), hx.trans (by norm_num), hy'.trans (by linarith [hδ4 i])⟩
      obtain ⟨_, hact⟩ := hGyM_on i 1 qB
      change G_y.homeo 1 (φ_y i qB) = _
      rw [hact]
      have hcan : (G_y_loc i).homeo 1 (x, y') = (x, y.1) :=
        plTwoKnot_shrink_expand_cancel (hδ0 i) (hδ4 i) (hGy_lo i) (hGy_mid i)
          (hx.trans (by norm_num)) (hy54.trans (by norm_num))
      change S₂.extBelt2 i (⟨((G_y_loc i).homeo 1 (x, y')).1, _⟩, psiS2 ⟨((G_y_loc i).homeo 1 (x, y')).2, _⟩) = _
      congr 1; exact Prod.ext (Subtype.ext (congrArg Prod.fst hcan)) (congrArg psiS2 (Subtype.ext (congrArg Prod.snd hcan))))
    (fun i x hx z hz1 hz2 y hy54 => by
      obtain ⟨hy', h3⟩ := hH3_on i ⟨(x, z), hx.le, hz1, hz2.trans (by linarith [hz_c_lt i]), Or.inl hx⟩ y hy54
      set y' : Euc 2 := plTwoKnotRatio 1 (3 / 2) (δ_y i) (2 * δ_y i) (supNorm y.1) • y.1
      set x_c : Euc 2 := (1 + (1 / 4) * ((z - 1 / 3) / (z_c i - 1 / 3))) • x
      have hxc_le : supNorm x_c ≤ 5 / 4 := by
        dsimp only [x_c]
        have hu0 : 0 ≤ (z - 1 / 3) / (z_c i - 1 / 3) := div_nonneg (by linarith) (by linarith [hz_c_gt i])
        have hu1 : (z - 1 / 3) / (z_c i - 1 / 3) ≤ 1 := (div_le_one (by linarith [hz_c_gt i])).mpr (by linarith)
        rw [supNorm_smul, abs_of_pos (by linarith), hx, mul_one]; linarith
      obtain ⟨_, hcol⟩ := hH2_lowerCollar i x hx z hz1 hz2 (hz2.trans (by linarith [hz_c_lt i]))
        ⟨y', hy'.trans (by linarith [hδ4 i])⟩ (hy'.trans (hδ_rsq i).le)
      change G_y.homeo 1 (H₃.homeo 1 _) = _
      rw [h3, hcol]
      let qB : ({q : Euc 2 × Euc 2 | supNorm q.1 ≤ 7 / 4 ∧ supNorm q.2 ≤ 7 / 4} : Set (Euc 2 × Euc 2)) :=
        ⟨(x_c, y'), hxc_le.trans (by norm_num), hy'.trans (by linarith [hδ4 i])⟩
      obtain ⟨_, hact⟩ := hGyM_on i 1 qB
      change G_y.homeo 1 (φ_y i qB) = _
      rw [hact]
      have hcan : (G_y_loc i).homeo 1 (x_c, y') = (x_c, y.1) :=
        plTwoKnot_shrink_expand_cancel (hδ0 i) (hδ4 i) (hGy_lo i) (hGy_mid i)
          (hxc_le.trans (by norm_num)) (hy54.trans (by norm_num))
      change S₂.extBelt2 i (⟨((G_y_loc i).homeo 1 (x_c, y')).1, _⟩, psiS2 ⟨((G_y_loc i).homeo 1 (x_c, y')).2, _⟩) = _
      congr 1; exact Prod.ext (Subtype.ext (congrArg Prod.fst hcan)) (congrArg psiS2 (Subtype.ext (congrArg Prod.snd hcan))))
    (fun i k q y hy54 x s hx54 hEq => by
      set m₃ := H₃.homeo 1 (S₂.extAttach3 (perm k) (q, y))
      change G_y.homeo 1 m₃ = S₂.extBelt2 i (x, s) at hEq
      have hm3_eq : ∃ s' : S2Belt, m₃ = S₂.extBelt2 i (x, s') := by
        by_cases hm3_in : m₃ ∈ ⋃ l, φ_y l '' {u | supNorm u.1.1 < 7 / 4 ∧ supNorm u.1.2 < 7 / 4}
        · rcases mem_iUnion.mp hm3_in with ⟨l, u, _, hu_eq⟩
          obtain ⟨hmem, hact⟩ := hGyM_on l 1 u
          have hEq2 : φ_y l ⟨(G_y_loc l).homeo 1 u.1, hmem⟩ = S₂.extBelt2 i (x, s) :=
            hact.symm.trans (hu_eq.symm ▸ hEq)
          have hli : l = i := by
            by_contra hne
            exact Set.disjoint_left.mp (S₂.disjoint_extBelt2 hne) ⟨_, rfl⟩ ⟨_, hEq2.symm⟩
          subst hli
          have hx_u : u.1.1 = x.1 := by
            have := congrArg (fun v : Cube2R2 => v.1) (congrArg Prod.fst (S₂.injective_extBelt2 l hEq2))
            change ((G_y_loc l).homeo 1 u.1).1 = x.1 at this
            rwa [hGy_fst l 1 u.1] at this
          refine ⟨psiS2 ⟨u.1.2, u.2.2.trans (by norm_num)⟩, hu_eq.symm.trans ?_⟩
          dsimp only [φ_y]; congr 1; exact Prod.ext (Subtype.ext hx_u) rfl
        · exact ⟨s, (hGyM_out 1 m₃ hm3_in).symm.trans hEq⟩
      rcases hm3_eq with ⟨s', hm3_s'⟩
      obtain ⟨hy', h3⟩ := hH3_on k q y hy54
      set y' : Cube2R2 := ⟨plTwoKnotRatio 1 (3 / 2) (δ_y k) (2 * δ_y k) (supNorm y.1) • y.1, hy'.trans (by linarith [hδ4 k])⟩
      have hm2_s' : H₂.homeo 1 (S₂.extAttach3 (perm k) (q, y')) = S₂.extBelt2 i (x, s') := h3.symm.trans hm3_s'
      by_cases hq_rem : z_c' k ≤ q.1.2
      · exact False.elim (hδ_sep k q y' hq_rem hy' (hm2_s'.symm ▸ mem_iUnion.mpr ⟨i, (x, s'), ⟨hx54, trivial⟩, rfl⟩))
      · push Not at hq_rem
        have hdisk3 := (s2Att3CapStretchHomeo_symm_southDisk_iff (c := 3) (hr₀_pos k) (by norm_num) (hr₀_3 k) q).mpr
          (by
            have hsimp3 : (3 - 1 : ℝ) * r₀ k / (4 - r₀ k) = 2 * r₀ k / (4 - r₀ k) := by ring
            dsimp only [z_c'] at hq_rem; linarith)
        set q₀ := (s2Att3CapStretchHomeo (hr₀_pos k) (hr₀_1 k)).symm q
        have hq0_sq : supNorm q₀.1.1 ≤ r_sq k := by linarith [hdisk3.2, hr₀_4 k]
        have hq0_1 : supNorm q₀.1.1 ≤ 1 := hq0_sq.trans (by linarith [hr_sq_le k])
        let q₀A : S2Att3 := ⟨(q₀.1.1, 1 / 3), hq0_1, le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩
        have hq0_sub : q₀ = q₀A := Subtype.ext (Prod.ext rfl hdisk3.1)
        have hm1_eq : H₁.homeo 1 (S₂.extAttach3 (perm k) (q, y')) =
            S₂.extBelt2 k (⟨q₀.1.1, hq0_1.trans (by norm_num)⟩, psiS2 y') := by
          rw [hS2_ext_eq k q y']
          exact (congrArg (fun r : S2Att3 => H₁.homeo 1 (S₁.extAttach3 (perm k) (r, y'))) hq0_sub).trans
            (hH₁_local k q₀.1.1 y'.1 hq0_sq (hy'.trans (hδ_rsq k).le) hq0_1 y'.2)
        obtain ⟨hu', hact⟩ := hGlo_on k (psiS2 y') ⟨q₀.1.1, hq0_1.trans (by norm_num)⟩
        have hm2_k : H₂.homeo 1 (S₂.extAttach3 (perm k) (q, y')) =
            S₂.extBelt2 k (⟨plTwoKnotRatio (r₀ k) (2 * r₀ k) 1 (5 / 4) (supNorm q₀.1.1) • q₀.1.1, hu'⟩, psiS2 y') := by
          change G_lo.homeo 1 (H₁.homeo 1 (S₂.extAttach3 (perm k) (q, y'))) = _
          rw [hm1_eq]; exact hact
        have hEq_bk : S₂.extBelt2 k (⟨plTwoKnotRatio (r₀ k) (2 * r₀ k) 1 (5 / 4) (supNorm q₀.1.1) • q₀.1.1, hu'⟩, psiS2 y') =
            S₂.extBelt2 i (x, s') := hm2_k.symm.trans hm2_s'
        have hki : k = i := by
          by_contra hne
          exact Set.disjoint_left.mp (S₂.disjoint_extBelt2 hne) ⟨_, rfl⟩ ⟨_, hEq_bk.symm⟩
        subst hki
        refine ⟨rfl, ?_⟩
        have hx_eq : plTwoKnotRatio (r₀ k) (2 * r₀ k) 1 (5 / 4) (supNorm q₀.1.1) • q₀.1.1 = x.1 :=
          congrArg (fun u : Cube2R2 => u.1) (congrArg Prod.fst (S₂.injective_extBelt2 k hEq_bk))
        have hpl_le : plTwoKnot (r₀ k) (2 * r₀ k) 1 (5 / 4) (supNorm q₀.1.1) ≤ 5 / 4 := by
          have hpos := plTwoKnotRatio_pos (a₁ := r₀ k) (a₂ := 2 * r₀ k) (b₁ := 1) (b₂ := 5 / 4) (s := supNorm q₀.1.1)
            (hr₀_pos k) (by linarith [hr₀_pos k]) (by linarith [hr₀_4 k, hr_sq_le k])
            one_pos (by norm_num) (by norm_num)
          have hsn : supNorm x.1 = plTwoKnot (r₀ k) (2 * r₀ k) 1 (5 / 4) (supNorm q₀.1.1) := by
            rw [← hx_eq, supNorm_smul, abs_of_pos hpos, plTwoKnotRatio_mul (hr₀_pos k)]
          linarith
        have hq0_le : supNorm q₀.1.1 ≤ 2 * r₀ k :=
          (plTwoKnot_le_b2_iff (a₁ := r₀ k) (a₂ := 2 * r₀ k) (b₁ := 1) (b₂ := 5 / 4)
            (hr₀_pos k) (by linarith [hr₀_pos k]) (by linarith [hr₀_4 k, hr_sq_le k])
            one_pos (by norm_num) (by norm_num)).mp hpl_le
        have hdisk2 := (s2Att3CapStretchHomeo_symm_southDisk_iff (c := 2) (hr₀_pos k) (by norm_num)
          (by linarith [hr₀_4 k, hr_sq_le k]) q).mp ⟨hdisk3.1, hq0_le⟩
        have hsimp2 : (2 - 1 : ℝ) * r₀ k / (4 - r₀ k) = r₀ k / (4 - r₀ k) := by ring
        dsimp only [z_c]; linarith)
  exact D.product_of_aligned23HandleData_5d

/-- **Headline Step 5 Theorem of BKKPR Theorem 20.1 (`product_of_smooth23_and_openFix_geomTransverse_5d`)**:
Given ANY smooth 2/3-handle 5D cobordism `S : Smooth23HandleCobordism5D W M₀ M_mid M₁ ι κ` with local
`C¹` transverse overlap charts `(r_tr, Φ, L, A₀)` at `p i` AND **ANY purely topological** middle-level
Whitney isotopy `F : GlobalIsotopy M_mid` fixing an open neighborhood `U_fix ⊇ Set.range p` pointwise
and realizing geometric transversality
`((F.homeo 1) '' S.attachSphere3 j) ∩ S.beltSphere2 i = if perm i = j then {p i} else ∅`
(ZERO smooth structure on the collar-twisted topological 5-manifold `W'`!), constructs a global
product homeomorphism `e : W ≃ₜ M₀ × unitInterval` fixing `M₀ × {0}`! -/
theorem product_of_smooth23_and_openFix_geomTransverse_5d
    {W M₀ M_mid M₁ ι κ : Type*}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    [DecidableEq κ]
    (S : Smooth23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (perm : ι ≃ κ)
    (p : ι → M_mid)
    (hp_belt : ∀ i, p i = S.extBelt2 i
      (⟨0, by change supNorm (0 : Euc 2) ≤ 2; rw [supNorm_zero]; norm_num⟩,
       ⟨(0, 1 / 3), by rw [supNorm_zero]; norm_num, by norm_num, le_rfl, Or.inr (Or.inr rfl)⟩))
    (r_tr : ι → ℝ) (hr_tr_pos : ∀ i, 0 < r_tr i) (hr_tr_le : ∀ i, r_tr i ≤ 1 / 2)
    (Φ : ι → Euc 2 × Euc 2 → Euc 2 × Euc 2)
    (hΦ0 : ∀ i, Φ i (0, 0) = (0, 0))
    (hΦ_bound : ∀ i (x y : Euc 2), ‖x‖ ≤ r_tr i → ‖y‖ ≤ r_tr i →
      supNorm (Φ i (x, y)).1 ≤ 7 / 4 ∧ supNorm (Φ i (x, y)).2 ≤ 7 / 4)
    (hΦ_compat : ∀ i (x y : Euc 2) (hx : ‖x‖ ≤ r_tr i) (hy : ‖y‖ ≤ r_tr i),
      S.extAttach3 (perm i)
        (⟨(x, 1 / 3), (supNorm_le_norm x).trans (hx.trans (by linarith [hr_tr_le i])),
          le_rfl, by norm_num, Or.inr (Or.inl rfl)⟩,
         ⟨y, (supNorm_le_norm y).trans (hy.trans (by linarith [hr_tr_le i]))⟩) =
      S.extBelt2 i
        (⟨(Φ i (x, y)).1, (hΦ_bound i x y hx hy).1.trans (by norm_num)⟩,
         psiS2 ⟨(Φ i (x, y)).2, (hΦ_bound i x y hx hy).2.trans (by norm_num)⟩))
    (L : ι → (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2))
    (hΦ_strict : ∀ i, HasStrictFDerivAt (Φ i) (L i : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (0, 0))
    (A₀ : ι → Euc 2 ≃L[ℝ] Euc 2)
    (hA₀ : ∀ i, HasStrictFDerivAt (fun x : Euc 2 => (Φ i (x, 0)).1) (A₀ i : Euc 2 →L[ℝ] Euc 2) 0)
    (U_fix : Set M_mid) (hU_fix_open : IsOpen U_fix) (hU_fix_p : ∀ i, p i ∈ U_fix)
    (F : GlobalIsotopy M_mid)
    (hF_fix : ∀ (t : unitInterval) (m : M_mid), m ∈ U_fix → F.homeo t m = m)
    (hF_inter : ∀ (i : ι) (j : κ),
      ((F.homeo 1) '' S.attachSphere3 j) ∩ S.beltSphere2 i = if perm i = j then {p i} else ∅) :
    ∃ e : W ≃ₜ M₀ × unitInterval,
      ∀ m : M₀, e (S.lo.collarLoHomeo.symm (m, ⟨0, le_rfl, by norm_num⟩)).1.1 = (m, 0) := by
  obtain ⟨sx, sy, H₁, r_sq, hr_sq_pos, hr_sq_le, hH₁_inter, hH₁_local⟩ :=
    exists_c1_straightened_isotopy_5d S perm p hp_belt r_tr hr_tr_pos hr_tr_le Φ hΦ0 hΦ_bound hΦ_compat
      L hΦ_strict A₀ hA₀ U_fix hU_fix_open hU_fix_p F hF_fix hF_inter
  obtain ⟨r₀, hr₀_pos, hr₀_1, G_lo, hr₀_4, hGlo_on, hH2_southCap, hH2_lowerCollar, hH2_core_sep⟩ :=
    exists_beltStretched23_5d (S.reparamH3DiagSign sx sy) perm p hp_belt H₁ r_sq hr_sq_pos hr_sq_le
      hH₁_inter hH₁_local
  exact product_of_beltStretched23_5d (S.reparamH3DiagSign sx sy) perm H₁ r_sq hr_sq_pos hr_sq_le hH₁_local
    r₀ hr₀_pos hr₀_4 hr₀_1 G_lo hGlo_on hH2_southCap hH2_lowerCollar hH2_core_sep

end Part3DSmooth23ToAligned

/-! ## Part 4 — Concrete Non-Vacuity Witnesses & Axiom Audit -/

section Part4NonVacuityWitnesses

/-- **Concrete Non-Vacuity Witness 1**:
Instantiates `exists_compact_c1_transverse_align_preserving_inter_4d` on a non-diagonal,
orientation-reversing sheared `C¹` transverse map on `Euc 2 × Euc 2`:
`Φ (x, y) = (diagSign2 true x + (1/4) • y, (1/4) • x + diagSign2 false y)`. -/
theorem witness_c1_transverse_align_sheared_4d :
    ∃ (H_loc : GlobalIsotopy (Euc 2 × Euc 2)) (r₀ : ℝ) (sx sy : Bool),
      0 < r₀ ∧
      (∀ (x y : Euc 2), ‖x‖ ≤ r₀ → ‖y‖ ≤ r₀ →
        H_loc.homeo 1 (diagSign2 true x + (1 / 4 : ℝ) • y, (1 / 4 : ℝ) • x + diagSign2 false y) =
          (diagSign2 sx x, diagSign2 sy y)) ∧
      ((H_loc.homeo 1 '' Set.range fun x : Euc 2 => (diagSign2 true x, (1 / 4 : ℝ) • x)) ∩
        {p : Euc 2 × Euc 2 | p.1 = 0} = {((0 : Euc 2), (0 : Euc 2))}) := by
  let L_fwd : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2) :=
    ((diagSign2 true).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)) +
      (1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).prod
    ((1 / 4 : ℝ) • ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2) +
      (diagSign2 false).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)))
  let L_inv : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2) :=
    ((16 / 15 : ℝ) • ((diagSign2 true).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)) -
      (1 / 4 : ℝ) • ((diagSign2 true).toContinuousLinearMap.comp
        ((diagSign2 false).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)))))).prod
    ((16 / 15 : ℝ) • ((diagSign2 false).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)) -
      (1 / 4 : ℝ) • ((diagSign2 false).toContinuousLinearMap.comp
        ((diagSign2 true).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))))))
  have hcomp_lr : L_fwd.toLinearMap.comp L_inv.toLinearMap = LinearMap.id := by
    ext ⟨x, y⟩ : 1
    refine Prod.ext (by ext i; fin_cases i <;> simp [L_fwd, L_inv, diagSign2] <;> ring)
      (by ext i; fin_cases i <;> simp [L_fwd, L_inv, diagSign2] <;> ring)
  have hcomp_rl : L_inv.toLinearMap.comp L_fwd.toLinearMap = LinearMap.id := by
    ext ⟨x, y⟩ : 1
    refine Prod.ext (by ext i; fin_cases i <;> simp [L_fwd, L_inv, diagSign2] <;> ring)
      (by ext i; fin_cases i <;> simp [L_fwd, L_inv, diagSign2] <;> ring)
  let L : (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2) :=
    { toLinearEquiv := LinearEquiv.ofLinear L_fwd.toLinearMap L_inv.toLinearMap hcomp_lr hcomp_rl
      continuous_toFun := L_fwd.continuous
      continuous_invFun := L_inv.continuous }
  let Φ : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun p => L p
  have hΦ_eq : ∀ x y, Φ (x, y) = (diagSign2 true x + (1 / 4 : ℝ) • y, (1 / 4 : ℝ) • x + diagSign2 false y) :=
    fun x y => by
      change L_fwd (x, y) = _
      rfl
  let T_set : Set (Euc 2 × Euc 2) := Set.range fun x : Euc 2 => (diagSign2 true x, (1 / 4 : ℝ) • x)
  have hT_inter : T_set ∩ {p : Euc 2 × Euc 2 | p.1 = 0} = {((0 : Euc 2), (0 : Euc 2))} := by
    ext p; simp only [T_set, mem_inter_iff, mem_range, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨⟨x, rfl⟩, hx0⟩
      have hx : x = 0 := by
        have := congrArg (diagSign2 true) hx0
        rw [diagSign2_invol, map_zero] at this; exact this
      subst hx; simp [map_zero]
    · rintro rfl; exact ⟨⟨0, by simp [map_zero]⟩, rfl⟩
  have hT_loc : ∀ p : Euc 2 × Euc 2, ‖p‖ < 1 → p ∈ T_set → ∃ x : Euc 2, ‖x‖ ≤ 1 ∧ Φ (x, 0) = p := by
    rintro p hp ⟨x, rfl⟩
    refine ⟨x, ?_, by rw [hΦ_eq]; simp [map_zero]⟩
    have h1 : ‖diagSign2 true x‖ ≤ ‖(diagSign2 true x, (1 / 4 : ℝ) • x)‖ := le_max_left _ _
    rw [norm_diagSign2] at h1; linarith
  have hΦ_zero : ∀ x : Euc 2, ‖x‖ ≤ 1 → Φ (x, 0) = (0, 0) → x = 0 := fun x _ h0 => by
    have h1 : diagSign2 true x = 0 := by
      have := congrArg Prod.fst h0; rw [hΦ_eq] at this; simpa using this
    have := congrArg (diagSign2 true) h1; rwa [diagSign2_invol, map_zero] at this
  have hA₀ : HasStrictFDerivAt (fun x : Euc 2 => (Φ (x, 0)).1) ((diagSign2 true).toContinuousLinearMap) 0 := by
    have hEq : (fun x : Euc 2 => (Φ (x, 0)).1) = fun x => diagSign2 true x := by
      funext x; rw [hΦ_eq]; simp
    rw [hEq]; exact (diagSign2 true).toContinuousLinearMap.hasStrictFDerivAt
  obtain ⟨H_loc, r₀, sx, sy, hr₀, _, _, _, hact, hinter⟩ :=
    exists_compact_c1_transverse_align_preserving_inter_4d Φ (map_zero L) L L.toContinuousLinearMap.hasStrictFDerivAt
      (diagSign2 true) hA₀ T_set hT_inter one_pos hT_loc
      (L.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn hΦ_zero one_pos
  exact ⟨H_loc, r₀, sx, sy, hr₀, fun x y hx hy => hΦ_eq x y ▸ hact x y hx hy, hinter⟩

/-- **Concrete Non-Vacuity Witness 2**:
Instantiates `product_of_smooth23_and_openFix_geomTransverse_5d` on the concrete 5D product cobordism
`W = Euc4 × unitInterval` (`M₀ = M_mid = M₁ = Euc4`, `Empty` handles, `F = GlobalIsotopy.refl`)! -/
theorem witness_product_of_smooth23_5d_euc4 :
    ∃ e : (Euc4 × unitInterval) ≃ₜ Euc4 × unitInterval,
      ∀ m : Euc4, e (m, 0) = (m, 0) := by
  let loSet : Set (Euc4 × unitInterval) := {p | p.2.1 ≤ 1 / 3}
  let colSet : Set (Euc4 × unitInterval) := {p | 1 / 3 ≤ p.2.1 ∧ p.2.1 ≤ 2 / 3}
  let hiSet : Set (Euc4 × unitInterval) := {p | 2 / 3 ≤ p.2.1}
  let uColSet : Set hiSet := {p | p.1.2.1 ≤ 5 / 6}
  let uCoreSet : Set hiSet := {p | 5 / 6 ≤ p.1.2.1}
  let colH : colSet ≃ₜ Euc4 × unitInterval :=
    { toFun := fun p => (p.1.1, ⟨3 * (p.1.2.1 - 1 / 3),
        by have h1 : 1 / 3 ≤ p.1.2.1 := p.2.1; linarith,
        by have h2 : p.1.2.1 ≤ 2 / 3 := p.2.2; linarith⟩)
      invFun := fun q => ⟨(q.1, ⟨1 / 3 + q.2.1 / 3,
        by linarith [q.2.2.1], by linarith [q.2.2.2]⟩),
        by change 1 / 3 ≤ 1 / 3 + q.2.1 / 3 ∧ 1 / 3 + q.2.1 / 3 ≤ 2 / 3
           constructor <;> linarith [q.2.2.1, q.2.2.2]⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (Subtype.ext (by ring)))
      right_inv := fun q => Prod.ext rfl (Subtype.ext (by ring))
      continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_const.mul ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).sub
          continuous_const)).subtype_mk _)
      continuous_invFun := (continuous_fst.prodMk
        ((continuous_const.add ((continuous_subtype_val.comp continuous_snd).div_const 3)).subtype_mk _)).subtype_mk _ }
  let C : CobordismMiddleCollar (Euc4 × unitInterval) Euc4 :=
    { lower := loSet
      collar := colSet
      upper := hiSet
      isClosed_lower := isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
      isClosed_collar := (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
        (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
      isClosed_upper := isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
      cover := by
        ext ⟨x, t⟩; simp only [mem_union, mem_univ, iff_true, loSet, colSet, hiSet, mem_ofPred_eq]
        rcases le_total t.1 (1 / 3) with h1 | h1
        · exact Or.inl (Or.inl h1)
        · rcases le_total t.1 (2 / 3) with h2 | h2
          · exact Or.inl (Or.inr ⟨h1, h2⟩)
          · exact Or.inr h2
      disjoint_lower_upper := Set.disjoint_left.mpr fun _ h1 h2 => by
        change _ ≤ (1 / 3 : ℝ) at h1; change (2 / 3 : ℝ) ≤ _ at h2; linarith
      collarHomeo := colH
      inter_lower_collar := fun p => by
        have h1 : 1 / 3 ≤ p.1.2.1 := p.2.1
        change p.1.2.1 ≤ 1 / 3 ↔ (colH p).2 = 0
        rw [Subtype.ext_iff]; change p.1.2.1 ≤ 1 / 3 ↔ 3 * (p.1.2.1 - 1 / 3) = 0
        constructor <;> intro h <;> linarith
      inter_upper_collar := fun p => by
        have h2 : p.1.2.1 ≤ 2 / 3 := p.2.2
        change 2 / 3 ≤ p.1.2.1 ↔ (colH p).2 = 1
        rw [Subtype.ext_iff]; change 2 / 3 ≤ p.1.2.1 ↔ 3 * (p.1.2.1 - 1 / 3) = 1
        constructor <;> intro h <;> linarith }
  let uColH : uColSet ≃ₜ Euc4 × unitInterval :=
    { toFun := fun p => (p.1.1.1, ⟨6 * (p.1.1.2.1 - 2 / 3),
        by have h1 : 2 / 3 ≤ p.1.1.2.1 := p.1.2; linarith,
        by have h2 : p.1.1.2.1 ≤ 5 / 6 := p.2; linarith⟩)
      invFun := fun q => ⟨⟨(q.1, ⟨2 / 3 + q.2.1 / 6,
        by linarith [q.2.2.1], by linarith [q.2.2.2]⟩),
        by change 2 / 3 ≤ 2 / 3 + q.2.1 / 6; linarith [q.2.2.1]⟩,
        by change 2 / 3 + q.2.1 / 6 ≤ 5 / 6; linarith [q.2.2.2]⟩
      left_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext (by ring))))
      right_inv := fun q => Prod.ext rfl (Subtype.ext (by ring))
      continuous_toFun := (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
        ((continuous_const.mul ((continuous_subtype_val.comp (continuous_snd.comp
          (continuous_subtype_val.comp continuous_subtype_val))).sub continuous_const)).subtype_mk _)
      continuous_invFun := ((continuous_fst.prodMk
        ((continuous_const.add ((continuous_subtype_val.comp continuous_snd).div_const 6)).subtype_mk _)).subtype_mk _).subtype_mk _ }
  let U_bot : UpperBottomCollar C :=
    { uCol := uColSet
      uCore := uCoreSet
      isClosed_uCol := isClosed_le (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) continuous_const
      isClosed_uCore := isClosed_le continuous_const (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
      cover_upper := by
        ext p; simp only [mem_union, mem_univ, iff_true, uColSet, uCoreSet, mem_ofPred_eq]
        exact le_total p.1.2.1 (5 / 6)
      uColHomeo := uColH
      inter_collar_uCol := fun x hx => by
        have h1 : x.1.2.1 ≤ 2 / 3 := x.2.2
        have h2 : 2 / 3 ≤ x.1.2.1 := hx
        have hu : (⟨x.1, hx⟩ : C.upper) ∈ uColSet := by change x.1.2.1 ≤ 5 / 6; linarith
        refine ⟨hu, Prod.ext rfl (Subtype.ext ?_)⟩
        change 6 * (x.1.2.1 - 2 / 3) = 0; linarith
      uCol_zero_mem_collar := fun m => Prod.ext rfl (Subtype.ext (by
        change (2 / 3 : ℝ) + (0 : ℝ) / 6 = 1 / 3 + (1 : ℝ) / 3; norm_num))
      inter_uCol_uCore := fun y => by
        have h2 : y.1.1.2.1 ≤ 5 / 6 := y.2
        change 5 / 6 ≤ y.1.1.2.1 ↔ (uColH y).2 = 1
        rw [Subtype.ext_iff]; change 5 / 6 ≤ y.1.1.2.1 ↔ 6 * (y.1.1.2.1 - 2 / 3) = 1
        constructor <;> intro h <;> linarith
      collar_disjoint_uCore := fun x _ hcore => by
        have h1 : x.1.2.1 ≤ 2 / 3 := x.2.2
        have h2 : 5 / 6 ≤ x.1.2.1 := hcore
        linarith }
  let lo : Lower2HandleCobordism5D C.lower Euc4 Euc4 Empty :=
    { collarLo := Set.univ
      isClosed_collarLo := isClosed_univ
      collarLoHomeo :=
        { toFun := fun p => (p.1.1.1, ⟨p.1.1.2.1, p.1.1.2.2.1, p.1.2⟩)
          invFun := fun q => ⟨⟨(q.1, ⟨q.2.1, q.2.2.1, q.2.2.2.trans (by norm_num)⟩), q.2.2.2⟩, trivial⟩
          left_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext rfl)))
          right_inv := fun q => Prod.ext rfl (Subtype.ext rfl)
          continuous_toFun := (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
            ((continuous_subtype_val.comp (continuous_snd.comp
              (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _)
          continuous_invFun := ((continuous_fst.prodMk
            ((continuous_subtype_val.comp continuous_snd).subtype_mk _)).subtype_mk _).subtype_mk _ }
      H2 := Empty.elim
      isClosed_H2 := Empty.elim
      disjoint_H2 := fun i => i.elim
      locallyFinite_H2 := fun _ => ⟨Set.univ, Filter.univ_mem, Set.finite_empty.subset fun i => i.elim⟩
      h2Chart := Empty.elim
      cover_lo := by ext p; simp
      A := Empty.elim
      isClosed_A := Empty.elim
      disjoint_A := fun i => i.elim
      locallyFinite_A := fun _ => ⟨Set.univ, Filter.univ_mem, Set.finite_empty.subset fun i => i.elim⟩
      attach2 := Empty.elim
      h2_attach_eq := fun i => i.elim
      topEmb := fun m => ⟨(m, ⟨1 / 3, by norm_num, by norm_num⟩), le_rfl⟩
      continuous_topEmb := (continuous_id.prodMk continuous_const).subtype_mk _
      belt2 := Empty.elim
      continuous_belt2 := Empty.elim
      topEmb_belt2 := fun i => i.elim }
  let hi : Upper3HandleCobordism5D C.upper Euc4 Euc4 Empty :=
    { collarHi := Set.univ
      isClosed_collarHi := isClosed_univ
      collarHiHomeo :=
        { toFun := fun p => (p.1.1.1, ⟨3 * (p.1.1.2.1 - 2 / 3),
            by have h1 : 2 / 3 ≤ p.1.1.2.1 := p.1.2; linarith,
            by linarith [p.1.1.2.2.2]⟩)
          invFun := fun q => ⟨⟨(q.1, ⟨2 / 3 + q.2.1 / 3, by linarith [q.2.2.1], by linarith [q.2.2.2]⟩),
            by change 2 / 3 ≤ 2 / 3 + q.2.1 / 3; linarith [q.2.2.1]⟩, trivial⟩
          left_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext (by ring))))
          right_inv := fun q => Prod.ext rfl (Subtype.ext (by ring))
          continuous_toFun := (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
            ((continuous_const.mul ((continuous_subtype_val.comp (continuous_snd.comp
              (continuous_subtype_val.comp continuous_subtype_val))).sub continuous_const)).subtype_mk _)
          continuous_invFun := ((continuous_fst.prodMk
            ((continuous_const.add ((continuous_subtype_val.comp continuous_snd).div_const 3)).subtype_mk _)).subtype_mk _).subtype_mk _ }
      H3 := Empty.elim
      isClosed_H3 := Empty.elim
      disjoint_H3 := fun j => j.elim
      locallyFinite_H3 := fun _ => ⟨Set.univ, Filter.univ_mem, Set.finite_empty.subset fun j => j.elim⟩
      h3Chart := Empty.elim
      cover_hi := by ext p; simp
      C := Empty.elim
      isClosed_C := Empty.elim
      disjoint_C := fun j => j.elim
      locallyFinite_C := fun _ => ⟨Set.univ, Filter.univ_mem, Set.finite_empty.subset fun j => j.elim⟩
      attach3 := Empty.elim
      botEmb := fun m => ⟨(m, ⟨2 / 3, by norm_num, by norm_num⟩), le_rfl⟩
      continuous_botEmb := (continuous_id.prodMk continuous_const).subtype_mk _
      botEmb_attach3 := fun j => j.elim }
  have hExtLoM0 : ExtLoM0 lo = Set.univ := by ext m; simp [ExtLoM0]
  have hExtLoMid : ExtLoMid lo = Set.univ := by ext m; simp [ExtLoMid]
  have hExtHiMid : ExtHiMid hi = Set.univ := by ext m; simp [ExtHiMid]
  have hExtHiM1 : ExtHiM1 (Empty.elim : Empty → ModelBelt3 → Euc4) = Set.univ := by ext m; simp [ExtHiM1]
  let S : Smooth23HandleCobordism5D (Euc4 × unitInterval) Euc4 Euc4 Euc4 Empty Empty :=
    { C := C
      U_bot := U_bot
      lo := lo
      hi := hi
      lo_topEmb := fun m => Prod.ext rfl (Subtype.ext (by
        change (1 / 3 : ℝ) = 1 / 3 + (0 : ℝ) / 3; norm_num))
      hi_botEmb := fun m => Subtype.ext (Prod.ext rfl (Subtype.ext (by
        change (2 / 3 : ℝ) = 2 / 3 + (0 : ℝ) / 6; norm_num)))
      flowLo := (Homeomorph.setCongr hExtLoM0).trans (Homeomorph.setCongr hExtLoMid.symm)
      flowLo_collar := fun _ => rfl
      flowLo_attach2 := fun i => i.elim
      hiBelt3 := Empty.elim
      continuous_hiBelt3 := fun j => j.elim
      injective_hiBelt3 := fun j => j.elim
      disjoint_hiBelt3 := fun j => j.elim
      locallyFinite_hiBelt3 := fun _ => ⟨Set.univ, Filter.univ_mem, Set.finite_empty.subset fun j => j.elim⟩
      hiBelt3_collar := fun j => j.elim
      flowHi := (Homeomorph.setCongr hExtHiMid).trans (Homeomorph.setCongr hExtHiM1.symm)
      flowHi_collar := fun m => Prod.ext rfl (Subtype.ext (by
        change (2 / 3 : ℝ) + (0 : ℝ) / 3 = 2 / 3; norm_num))
      flowHi_attach3 := fun j => j.elim
      extBelt2 := Empty.elim
      continuous_extBelt2 := fun i => i.elim
      injective_extBelt2 := fun i => i.elim
      disjoint_extBelt2 := fun i => i.elim
      locallyFinite_extBelt2 := fun _ => ⟨Set.univ, Filter.univ_mem, Set.finite_empty.subset fun i => i.elim⟩
      extBelt2_eq_belt2 := fun i => i.elim
      extAttach3 := Empty.elim
      continuous_extAttach3 := fun j => j.elim
      injective_extAttach3 := fun j => j.elim
      disjoint_extAttach3 := fun j => j.elim
      locallyFinite_extAttach3 := fun _ => ⟨Set.univ, Filter.univ_mem, Set.finite_empty.subset fun j => j.elim⟩
      extAttach3_eq_attach3 := fun j => j.elim
      lo_collar_inter_H2 := fun i => i.elim
      lo_collar_inter_topEmb := fun m t m_mid hEq => by
        have h1 : m = m_mid := congrArg Prod.fst hEq
        have h2 : t.1 = 1 / 3 := congrArg (fun x : unitInterval => x.1) (congrArg Prod.snd hEq)
        exact ⟨h2, hExtLoM0 ▸ trivial, h1⟩
      lo_H2_inter_topEmb := fun i => i.elim
      hi_collar_inter_H3 := fun j => j.elim
      hi_collar_inter_botEmb := fun m₁ s m_mid hEq => by
        have h1 : m₁ = m_mid := congrArg Prod.fst hEq
        have h2 : (2 / 3 : ℝ) + s.1 / 3 = 2 / 3 := congrArg (fun x : unitInterval => x.1) (congrArg Prod.snd hEq)
        exact ⟨Subtype.ext (by change s.1 = 0; linarith), hExtHiMid ▸ trivial, h1.symm⟩
      hi_H3_inter_botEmb := fun j => j.elim }
  obtain ⟨e, he0⟩ := product_of_smooth23_and_openFix_geomTransverse_5d S (Equiv.refl Empty)
    Empty.elim (fun i => i.elim) Empty.elim (fun i => i.elim) (fun i => i.elim) Empty.elim (fun i => i.elim)
    (fun i => i.elim) (fun i => i.elim) Empty.elim (fun i => i.elim) Empty.elim (fun i => i.elim)
    Set.univ isOpen_univ (fun i => i.elim)
    (GlobalIsotopy.refl Euc4) (fun _ _ _ => rfl) (fun i => i.elim)
  exact ⟨e, fun m => he0 m⟩

end Part4NonVacuityWitnesses

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.Aligned23HandleData.product_of_aligned23HandleData_5d
#print axioms Poincare4DModern.Outer.product_of_smooth23_and_openFix_geomTransverse_5d
#print axioms Poincare4DModern.Outer.witness_c1_transverse_align_sheared_4d
#print axioms Poincare4DModern.Outer.witness_product_of_smooth23_5d_euc4

