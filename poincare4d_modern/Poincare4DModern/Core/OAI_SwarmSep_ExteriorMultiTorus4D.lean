import Poincare4DModern.Core.OAI_SwarmSep_ExteriorTorus4D
import Poincare4DModern.Core.OAI_SwarmSep_ExteriorStage24D
import Poincare4DModern.Core.OAI_SwarmSep_AsymBalance4D

/-!
# Shifted Multi-Copy Exterior Linking Tori & Disjoint Clean Dual Contractions
(`OAI_SwarmSep_ExteriorMultiTorus4D`)

Generalizes `OAI_SwarmSep_ExteriorTorus4D.exists_exterior_torus_stage_ST` via exact
orthogonal `S¹`-factor rotation equivariance (`torusRotFixed4D side θ_shift`) to produce
**arbitrarily many (`m : ℕ`) simultaneously pairwise-disjoint exterior genus-1 linking
torus stages** around any handle `(S, j, side)` with standardized exterior collars:

1. **Part 1 — Exact Rotation Equivariance (`torusRotFixed4D`, `dualCapPullbackShifted4D`)**:
   - `torusRotFixed4D side θ_shift`: global `C^∞` continuous linear rotation of `Euc4` rotating
     the fixed `S¹` factor of `extTorusMap4D` by `θ_shift`, conjugating `extTorusMap4D side ε η 0`
     to `extTorusMap4D side ε η θ_shift`, `extBasisModel4D side` to rotated base argument,
     and `extBasisModel4D (!side)` to shifted normal coordinate `w₀ ↦ w₀ + 8 * θ_shift`.
   - `dualCapPullbackShifted4D ε η θ_shift Λ_d`: exact shifted pullback of `D_dual`, matching
     `extTorusMap4D side ε η θ_shift ∘ torusBasisAMap`.
2. **Part 2 — Multi-Copy Disjoint Shifted Exterior Tori (`exists_m_disjoint_exterior_torus_stages_ST`)**:
   For ANY `m : ℕ` and ANY `θ_max > 0`, constructs `m` pairwise-disjoint embedded genus-1
   exterior linking tori `P₂ r`, `m` pairwise-disjoint embedded meridians `D_merid r` hitting
   `D_self.core` uniquely and transversely at `m` distinct points `u_hit r`, **ALL 100% disjoint
   from `S.thickening ∪ range D_self.disc.core ∪ range D_dual.disc.core`**, together with `m`
   parallel dual caps `K_A r ⊆ range D_dual.disc.framing` whose cores are the exact scaled
   normal pushoffs `discOffsetCore4D D_dual.disc ![8 * θ_shift r, 0] (c₀ • u)`, with
   `K_A r` open-interior disjoint from `P₂ r`, core-disjoint from `D_merid r`, and
   **full-frame disjoint from `P₂ r'` and `D_merid r'` for all `r' ≠ r`**.
3. **Part 3 — Parallel Shifted Dual Contractions (`exists_m_disjoint_clean_dual_contractions_of_emb_dual_ST`)**:
   - For ANY self-transverse, finite, triple-free `D_dual` (`exists_m_disjoint_exterior_dual_contractions_ST`),
     simultaneously contracts all `m` tori `P₂ r` via `asymmetricContractSurfaceStageA_balanced`
     into `m` algebraically balanced (`discSelfInterSignSum = 0`), self-transverse, finite,
     triple-free caps `D_contr r` strictly inside `V_amb \ S.thickening ∪ range D_dual.disc.framing`,
     disjoint from `range D_self.disc.core` and all `D_merid r'`.
   - When `D_dual.disc.core` is injective (`exists_m_disjoint_clean_dual_contractions_of_emb_dual_ST`),
     upgrades all `m` contracted caps `D_contr r` to be **pairwise full-frame disjoint** across
     `r ≠ r'`, disjoint from all `D_merid r'` (open-interior for `r' = r`, full-frame for `r' ≠ r`),
     and **100% disjoint from `range D_self.disc.core ∪ range D_dual.disc.core`**!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Topology Manifold ContDiff BigOperators

/-! ## Part 1 — Exact `S¹`-Factor Rotation Equivariance & Shifted Dual Pullback -/

section ShiftedRotationEquivariance

private lemma extMul_rotAngle2D_add (a b : ℝ) (x : Euc2) :
    rotAngle2D a (rotAngle2D b x) = rotAngle2D (a + b) x := by
  ext i; fin_cases i
  · simp [rotAngle2D, Real.cos_add, Real.sin_add]; ring
  · simp [rotAngle2D, Real.cos_add, Real.sin_add]; ring

private lemma extMul_rotAngle2D_smul (a c : ℝ) (x : Euc2) :
    rotAngle2D a (c • x) = c • rotAngle2D a x := by
  ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

private lemma extMul_rotAngle2D_neg_cancel (a : ℝ) (x : Euc2) :
    rotAngle2D (-a) (rotAngle2D a x) = x := by
  rw [extMul_rotAngle2D_add, neg_add_cancel, rotAngle2D_zero]

private lemma extMul_rotAngle2D_add_cancel (a : ℝ) (x : Euc2) :
    rotAngle2D a (rotAngle2D (-a) x) = x := by
  rw [extMul_rotAngle2D_add, add_neg_cancel, rotAngle2D_zero]

private lemma extMul_wide_torus_inv {θ φ v : Euc2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ < 2) :
    torusThickMap θ φ v ∈ torusThickOpenDom ∧
    torusThickInvTheta (torusThickMap θ φ v) = θ ∧
    torusThickInvPhi (torusThickMap θ φ v) = φ ∧
    torusThickInvV (torusThickMap θ φ v) = v := by
  have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans_lt hv
  have hv1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans_lt hv
  have hc0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith [(abs_lt.mp hv0).1]
  have hc1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith [(abs_lt.mp hv1).1]
  have hn1 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc0, hθ, mul_one]
  have hn2 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc1, hφ, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 1 / 2 < ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ ∧
      ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ < 3 / 2 ∧
      1 / 2 < ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ ∧
      ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ < 3 / 2
    rw [hn1, hn2]
    exact ⟨by linarith [(abs_lt.mp hv0).1], by linarith [(abs_lt.mp hv0).2],
      by linarith [(abs_lt.mp hv1).1], by linarith [(abs_lt.mp hv1).2]⟩
  · unfold torusThickInvTheta; rw [hn1]
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
    rw [inv_mul_cancel₀ hc0.ne', one_smul]
  · unfold torusThickInvPhi; rw [hn2]
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
    rw [inv_mul_cancel₀ hc1.ne', one_smul]
  · unfold torusThickInvV; rw [hn1, hn2]
    ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Continuous linear map `rotAngle2D a` on `Euc2`. -/
def rotAngle2DCLM (a : ℝ) : Euc2 →L[ℝ] Euc2 :=
  ({ toFun := rotAngle2D a
     map_add' := fun x y => by ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
     map_smul' := fun c x => extMul_rotAngle2D_smul a c x } : Euc2 →ₗ[ℝ] Euc2).toContinuousLinearMap

lemma rotAngle2DCLM_apply (a : ℝ) (x : Euc2) : rotAngle2DCLM a x = rotAngle2D a x := rfl

lemma rotAngle2DCLM_bijective (a : ℝ) : Function.Bijective (rotAngle2DCLM a) :=
  ⟨fun x y h => by
      have := congrArg (rotAngle2D (-a)) h
      rwa [rotAngle2DCLM_apply, rotAngle2DCLM_apply,
        extMul_rotAngle2D_neg_cancel, extMul_rotAngle2D_neg_cancel] at this,
   fun y => ⟨rotAngle2D (-a) y, extMul_rotAngle2D_add_cancel a y⟩⟩

/-- Global `C^∞` orthogonal rotation of `Euc4` rotating the fixed `S¹` factor of `extTorusMap4D`
(`fst` for `side = false`, `snd` for `side = true`) by angle `θ_shift`. -/
def torusRotFixed4D (side : Bool) (θ_shift : ℝ) : Euc4 →L[ℝ] Euc4 :=
  if side then
    euc2ProdToEuc4CLM.comp (euc4FstCLM.prod ((rotAngle2DCLM θ_shift).comp euc4SndCLM))
  else
    euc2ProdToEuc4CLM.comp (((rotAngle2DCLM θ_shift).comp euc4FstCLM).prod euc4SndCLM)

lemma torusRotFixed4D_apply_false (θ_shift : ℝ) (y : Euc4) :
    torusRotFixed4D false θ_shift y =
      euc2ProdToEuc4 (rotAngle2D θ_shift (euc4ToEuc2Prod y).1, (euc4ToEuc2Prod y).2) := rfl

lemma torusRotFixed4D_apply_true (θ_shift : ℝ) (y : Euc4) :
    torusRotFixed4D true θ_shift y =
      euc2ProdToEuc4 ((euc4ToEuc2Prod y).1, rotAngle2D θ_shift (euc4ToEuc2Prod y).2) := rfl

lemma torusRotFixed4D_leftInv (side : Bool) (θ_shift : ℝ) (y : Euc4) :
    torusRotFixed4D side (-θ_shift) (torusRotFixed4D side θ_shift y) = y := by
  cases side
  · simp [torusRotFixed4D_apply_false, extMul_rotAngle2D_neg_cancel]
  · simp [torusRotFixed4D_apply_true, extMul_rotAngle2D_neg_cancel]

lemma torusRotFixed4D_rightInv (side : Bool) (θ_shift : ℝ) (y : Euc4) :
    torusRotFixed4D side θ_shift (torusRotFixed4D side (-θ_shift) y) = y := by
  cases side
  · simp [torusRotFixed4D_apply_false, extMul_rotAngle2D_add_cancel]
  · simp [torusRotFixed4D_apply_true, extMul_rotAngle2D_add_cancel]

lemma torusRotFixed4D_bijective (side : Bool) (θ_shift : ℝ) :
    Function.Bijective (torusRotFixed4D side θ_shift) :=
  ⟨Function.LeftInverse.injective (torusRotFixed4D_leftInv side θ_shift),
   Function.RightInverse.surjective (torusRotFixed4D_rightInv side θ_shift)⟩

lemma torusRotFixed4D_torusThickMap (side : Bool) (θ_shift : ℝ) (θ φ v : Euc2) :
    torusRotFixed4D side θ_shift (torusThickMap θ φ v) =
      if side then torusThickMap θ (rotAngle2D θ_shift φ) v
      else torusThickMap (rotAngle2D θ_shift θ) φ v := by
  unfold torusThickMap
  cases side
  · simp [torusRotFixed4D_apply_false, extMul_rotAngle2D_smul]
  · simp [torusRotFixed4D_apply_true, extMul_rotAngle2D_smul]

lemma extTorusMap4D_eq_rot (side : Bool) (ε η θ_shift : ℝ) (z : Euc4) :
    extTorusMap4D side ε η θ_shift z =
      torusRotFixed4D side θ_shift (extTorusMap4D side ε η 0 z) := by
  unfold extTorusMap4D; dsimp only
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte, torusRotFixed4D_torusThickMap,
      extMul_rotAngle2D_add, sub_eq_add_neg, zero_add]
  · simp only [↓reduceIte, torusRotFixed4D_torusThickMap,
      extMul_rotAngle2D_add, sub_eq_add_neg, zero_add]

lemma extBasisModel4D_rot_self (side : Bool) (θ_shift Λ : ℝ) (u w : Euc2) :
    extBasisModel4D side (collarLinMap Λ (euc2ProdToEuc4 (rotAngle2D θ_shift u, w))) =
      torusRotFixed4D side θ_shift (extBasisModel4D side (collarLinMap Λ (euc2ProdToEuc4 (u, w)))) := by
  unfold extBasisModel4D collarLinMap; dsimp only
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4, norm_rotAngle2D, norm_smul, Real.norm_eq_abs]
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte, torusRotFixed4D_torusThickMap, extMul_rotAngle2D_smul]
  · simp only [↓reduceIte, torusRotFixed4D_torusThickMap, extMul_rotAngle2D_smul]

/-- Shift the first normal coordinate `w₀` of `z = (u, w) : Euc4` by `a : ℝ`. -/
def shiftW04D (a : ℝ) (z : Euc4) : Euc4 :=
  z + euc2ProdToEuc4 (0, WithLp.toLp 2 ![a, 0])

lemma shiftW04D_fst (a : ℝ) (z : Euc4) :
    (euc4ToEuc2Prod (shiftW04D a z)).1 = (euc4ToEuc2Prod z).1 := by
  unfold shiftW04D
  change euc4FstCLM (z + euc2ProdToEuc4 (0, WithLp.toLp 2 ![a, 0])) = euc4FstCLM z
  rw [map_add]; simp [euc4FstCLM]

lemma shiftW04D_snd (a : ℝ) (z : Euc4) :
    (euc4ToEuc2Prod (shiftW04D a z)).2 =
      WithLp.toLp 2 ![(euc4ToEuc2Prod z).2 0 + a, (euc4ToEuc2Prod z).2 1] := by
  unfold shiftW04D
  change euc4SndCLM (z + euc2ProdToEuc4 (0, WithLp.toLp 2 ![a, 0])) = _
  rw [map_add]
  ext i; fin_cases i <;> simp [euc4SndCLM]

lemma extBasisModel4D_rot_dual (side : Bool) (θ_shift Λ : ℝ) (z : Euc4) :
    extBasisModel4D (!side) (collarLinMap Λ (shiftW04D (8 * θ_shift) z)) =
      torusRotFixed4D side θ_shift (extBasisModel4D (!side) (collarLinMap Λ z)) := by
  unfold extBasisModel4D collarLinMap; dsimp only
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
    shiftW04D_fst, shiftW04D_snd]
  have hang : ((euc4ToEuc2Prod z).2 0 + 8 * θ_shift) / 8 =
      θ_shift + (euc4ToEuc2Prod z).2 0 / 8 := by ring
  cases side
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, torusRotFixed4D_torusThickMap, extMul_rotAngle2D_add, hang]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, torusRotFixed4D_torusThickMap, extMul_rotAngle2D_add, hang]

/-- Shifted dual cap pullback `dualCapPullback4D` with first normal coordinate translated
by `8 * θ_shift`. -/
def dualCapPullbackShifted4D (ε η θ_shift Λ_d : ℝ) (z : Euc4) : Euc4 :=
  shiftW04D (8 * θ_shift) (dualCapPullback4D ε η Λ_d z)

lemma contDiff_dualCapPullbackShifted4D (ε η θ_shift Λ_d : ℝ) :
    ContDiff ℝ ∞ (dualCapPullbackShifted4D ε η θ_shift Λ_d) :=
  (contDiff_dualCapPullback4D ε η Λ_d).add contDiff_const

lemma dualCapPullbackShifted4D_bijective_fderiv {ε η θ_shift Λ_d : ℝ}
    (hε0 : 0 < ε) (hη0 : 0 < η) (hΛ0 : 0 < Λ_d) (hsm : ε + η < Λ_d / 2)
    {z : Euc4} (hw1 : |(euc4ToEuc2Prod z).2 1| < 2) :
    Function.Bijective (fderiv ℝ (dualCapPullbackShifted4D ε η θ_shift Λ_d) z) := by
  have heq : fderiv ℝ (dualCapPullbackShifted4D ε η θ_shift Λ_d) z =
      fderiv ℝ (dualCapPullback4D ε η Λ_d) z := by
    unfold dualCapPullbackShifted4D shiftW04D
    exact fderiv_add_const _
  rw [heq]
  exact dualCapPullback4D_bijective_fderiv hε0 hη0 hΛ0 hsm hw1

lemma dualCapPullbackShifted4D_matches_basisA (side : Bool) {ε η θ_shift Λ_d : ℝ}
    (hε0 : 0 < ε) (hη0 : 0 < η) (hΛ0 : 0 < Λ_d) (hΛ1 : Λ_d ≤ 1 / 2) (hsm : ε + η < Λ_d / 2)
    (p : attachingRegion) :
    extBasisModel4D (!side) (collarLinMap Λ_d (dualCapPullbackShifted4D ε η θ_shift Λ_d (handleToEuc4 p.1))) =
      extTorusMap4D side ε η θ_shift (torusBasisAMap p) := by
  unfold dualCapPullbackShifted4D
  rw [extBasisModel4D_rot_dual, extTorusMap4D_eq_rot,
    dualCapPullback4D_matches_basisA side hε0 hη0 hΛ0 hΛ1 hsm p]

lemma dualCapPullbackShifted4D_collar_avoids_extTorus (side : Bool) {ε η θ_shift Λ_d : ℝ}
    (hε0 : 0 < ε) (hη0 : 0 < η) (hηε : 2 * η ≤ ε) (hΛ0 : 0 < Λ_d) (hΛ1 : Λ_d ≤ 1 / 2)
    (hsm : ε + 2 * η < Λ_d / 2)
    {p : StandardHandle} (hp_open : (p.1 : Euc2) ∈ OpenD2)
    (hp_col : 1 / 2 < ‖(euc4ToEuc2Prod (dualCapPullbackShifted4D ε η θ_shift Λ_d (handleToEuc4 p))).1‖)
    {z : Euc4} (hz_dom : z ∈ torusThickOpenDom) (hz_v : ‖torusThickInvV z‖ ≤ 1) :
    extBasisModel4D (!side) (collarLinMap Λ_d (dualCapPullbackShifted4D ε η θ_shift Λ_d (handleToEuc4 p))) ≠
      extTorusMap4D side ε η θ_shift z := by
  unfold dualCapPullbackShifted4D at hp_col ⊢
  rw [shiftW04D_fst] at hp_col
  rw [extBasisModel4D_rot_dual, extTorusMap4D_eq_rot]
  intro hEq
  exact dualCapPullback4D_collar_avoids_extTorus side hε0 hη0 hηε hΛ0 hΛ1 hsm hp_open hp_col
    hz_dom hz_v ((torusRotFixed4D_bijective side θ_shift).1 hEq)

lemma dualCapPullbackShifted4D_core_collar_avoids_merid (side : Bool) {ε η θ_shift Λ_d : ℝ}
    (hε0 : 0 < ε) (hη0 : 0 < η) (hηε : 2 * η ≤ ε) (hΛ0 : 0 < Λ_d) (hΛ1 : Λ_d ≤ 1 / 2)
    (hsm : ε + 2 * η < Λ_d / 2)
    {u : ClosedD2}
    (hu_col : 1 / 2 < ‖(euc4ToEuc2Prod (dualCapPullbackShifted4D ε η θ_shift Λ_d
      (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)))).1‖)
    {q : ClosedD2} :
    extBasisModel4D (!side) (collarLinMap Λ_d (dualCapPullbackShifted4D ε η θ_shift Λ_d
      (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)))) ≠
      extTorusMap4D side ε η θ_shift (torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (q : Euc2), 0))) := by
  unfold dualCapPullbackShifted4D at hu_col ⊢
  rw [shiftW04D_fst] at hu_col
  rw [extBasisModel4D_rot_dual, extTorusMap4D_eq_rot]
  intro hEq
  exact dualCapPullback4D_core_collar_avoids_merid side hε0 hη0 hηε hΛ0 hΛ1 hsm hu_col
    ((torusRotFixed4D_bijective side θ_shift).1 hEq)

lemma extTorusMap4D_shifted_stage_avoids_selfCollar (side : Bool) {ε η θ_shift Λ_s : ℝ}
    (hε0 : 0 < ε) (hη0 : 0 < η) (hηε : 2 * η ≤ ε) (hεhi : ε + 2 * η < 1 / 2)
    (hΛ0 : 0 < Λ_s) (hΛ1 : Λ_s ≤ 1 / 2)
    {u : ClosedD2} (hu_lo : 1 / 2 < ‖(u : Euc2)‖)
    {z : Euc4} (hz : z ∈ genusOneModelStage_A3.toThickened.thickening) :
    extTorusMap4D side ε η θ_shift z ≠
      extBasisModel4D side (collarLinMap Λ_s (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩))) := by
  let u' : ClosedD2 := ⟨rotAngle2D (-θ_shift) u.1,
    mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D]; exact mem_closedBall_zero_iff.mp u.2)⟩
  have hu'Eq : u.1 = rotAngle2D θ_shift u'.1 := (extMul_rotAngle2D_add_cancel θ_shift u.1).symm
  have hR : extBasisModel4D side (collarLinMap Λ_s (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩))) =
      torusRotFixed4D side θ_shift
        (extBasisModel4D side (collarLinMap Λ_s (handleToEuc4 (u', ⟨0, mem_closedBall_self zero_le_one⟩)))) := by
    change extBasisModel4D side (collarLinMap Λ_s (euc2ProdToEuc4 (u.1, 0))) = _
    rw [hu'Eq]
    exact extBasisModel4D_rot_self side θ_shift Λ_s u'.1 0
  rw [extTorusMap4D_eq_rot, hR]
  intro hEq
  exact extTorusMap4D_stage_avoids_selfCollar side hε0 hη0 hηε hεhi hΛ0 hΛ1
    (by change 1 / 2 < ‖rotAngle2D (-θ_shift) u.1‖; rwa [norm_rotAngle2D]) hz
    ((torusRotFixed4D_bijective side θ_shift).1 hEq)

lemma extMerid_shifted_unique_transverse_self (side : Bool) {ε η θ_shift Λ_s : ℝ}
    (hε0 : 0 < ε) (hη0 : 0 < η) (hηε : 2 * η ≤ ε) (hεhi : ε + 2 * η < 1 / 2)
    (hΛ0 : 0 < Λ_s) (hΛ1 : Λ_s ≤ 1 / 2) (hεΛ : ε < Λ_s / 2) :
    let f_self : Euc2 → Euc4 := fun u =>
      extBasisModel4D side (collarLinMap Λ_s (euc2ProdToEuc4 (u, 0)))
    let f_merid : Euc2 → Euc4 := fun q =>
      extTorusMap4D side ε η θ_shift (torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • q, 0)))
    let u_hit : Euc2 := (1 - ε / Λ_s) • rotAngle2D θ_shift torusAntiE0
    (∀ u q : ClosedD2, 1 / 2 < ‖(u : Euc2)‖ →
      (f_self u.1 = f_merid q.1 ↔ u.1 = u_hit ∧ q.1 = 0)) ∧
    ((LinearMap.range (fderiv ℝ f_self u_hit).toLinearMap) ⊔
      (LinearMap.range (fderiv ℝ f_merid 0).toLinearMap) = ⊤) := by
  intro f_self f_merid u_hit
  let f_merid0 : Euc2 → Euc4 := fun q =>
    extTorusMap4D side ε η 0 (torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • q, 0)))
  let u_hit0 : Euc2 := (1 - ε / Λ_s) • torusAntiE0
  have hBase := extMerid_unique_transverse_self side hε0 hη0 hηε hεhi hΛ0 hΛ1 hεΛ
  have hu_eq : u_hit = rotAngle2D θ_shift u_hit0 := by
    dsimp only [u_hit, u_hit0]; rw [extMul_rotAngle2D_smul]
  have hf_self_rot : ∀ u : Euc2, f_self (rotAngle2D θ_shift u) = torusRotFixed4D side θ_shift (f_self u) :=
    fun u => extBasisModel4D_rot_self side θ_shift Λ_s u 0
  have hf_merid_rot : ∀ q : Euc2, f_merid q = torusRotFixed4D side θ_shift (f_merid0 q) :=
    fun q => extTorusMap4D_eq_rot side ε η θ_shift _
  constructor
  · intro u q hu_lo
    let u' : ClosedD2 := ⟨rotAngle2D (-θ_shift) u.1,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D]; exact mem_closedBall_zero_iff.mp u.2)⟩
    have hu_rew : u.1 = rotAngle2D θ_shift u'.1 := (extMul_rotAngle2D_add_cancel θ_shift u.1).symm
    have hL : f_self u.1 = torusRotFixed4D side θ_shift (f_self u'.1) := by
      rw [hu_rew, hf_self_rot]
    rw [hL, hf_merid_rot, (torusRotFixed4D_bijective side θ_shift).1.eq_iff,
      hBase.1 u' q (by change 1 / 2 < ‖rotAngle2D (-θ_shift) u.1‖; rwa [norm_rotAngle2D]), hu_eq]
    constructor
    · rintro ⟨hu', hq⟩
      exact ⟨by rw [hu_rew, hu'], hq⟩
    · rintro ⟨hu, hq⟩
      exact ⟨by change rotAngle2D (-θ_shift) u.1 = u_hit0; rw [hu, extMul_rotAngle2D_neg_cancel], hq⟩
  · have hu0_pos : 0 < 1 - ε / Λ_s := by
      have : ε / Λ_s < 1 / 2 := by rw [div_lt_iff₀ hΛ0]; linarith
      linarith
    have hu0_norm : ‖u_hit0‖ = 1 - ε / Λ_s := by
      dsimp only [u_hit0]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hu0_pos, norm_torusAntiE0, mul_one]
    have hfs_diff : DifferentiableAt ℝ f_self u_hit := by
      have huh_norm : ‖u_hit‖ = 1 - ε / Λ_s := by rw [hu_eq, norm_rotAngle2D, hu0_norm]
      have hcol_norm : ‖(euc4ToEuc2Prod (collarLinMap Λ_s (euc2ProdToEuc4 (u_hit, 0)))).1‖ = 1 - ε := by
        rw [collarLinMap_norm_fst (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4, huh_norm] using hu0_pos)
          (by simp only [euc4ToEuc2Prod_euc2ProdToEuc4, huh_norm]; field_simp [hΛ0.ne']; linarith)]
        simp only [euc4ToEuc2Prod_euc2ProdToEuc4, huh_norm]; field_simp [hΛ0.ne']; ring
      have hcol_dom : collarLinMap Λ_s (euc2ProdToEuc4 (u_hit, 0)) ∈ extBasisDom :=
        ⟨by rw [hcol_norm]; linarith, by rw [hcol_norm]; linarith,
         by rw [collarLinMap_snd]; simp, by rw [collarLinMap_snd]; simp⟩
      let L0 : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ Euc2).prod 0)
      have hcol_at : ContDiffAt ℝ ∞ (collarLinMap Λ_s ∘ L0) u_hit :=
        ((collarLinMap_contDiffOn Λ_s).contDiffAt
          ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds
            (by change 0 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_hit, 0))).1‖; rw [euc4ToEuc2Prod_euc2ProdToEuc4, huh_norm]; exact hu0_pos))).comp
          u_hit L0.contDiff.contDiffAt
      exact (((contDiffOn_extBasisModel4D side).contDiffAt (isOpen_extBasisDom.mem_nhds hcol_dom)).comp
        u_hit hcol_at).differentiableAt (by simp)
    have hfs0_diff : DifferentiableAt ℝ f_self u_hit0 := by
      have hcol_norm : ‖(euc4ToEuc2Prod (collarLinMap Λ_s (euc2ProdToEuc4 (u_hit0, 0)))).1‖ = 1 - ε := by
        rw [collarLinMap_norm_fst (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4, hu0_norm] using hu0_pos)
          (by simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hu0_norm]; field_simp [hΛ0.ne']; linarith)]
        simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hu0_norm]; field_simp [hΛ0.ne']; ring
      have hcol_dom : collarLinMap Λ_s (euc2ProdToEuc4 (u_hit0, 0)) ∈ extBasisDom :=
        ⟨by rw [hcol_norm]; linarith, by rw [hcol_norm]; linarith,
         by rw [collarLinMap_snd]; simp, by rw [collarLinMap_snd]; simp⟩
      let L0 : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ Euc2).prod 0)
      have hcol_at : ContDiffAt ℝ ∞ (collarLinMap Λ_s ∘ L0) u_hit0 :=
        ((collarLinMap_contDiffOn Λ_s).contDiffAt
          ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds
            (by change 0 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_hit0, 0))).1‖; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu0_norm]; exact hu0_pos))).comp
          u_hit0 L0.contDiff.contDiffAt
      exact (((contDiffOn_extBasisModel4D side).contDiffAt (isOpen_extBasisDom.mem_nhds hcol_dom)).comp
        u_hit0 hcol_at).differentiableAt (by simp)
    have hfm0_diff : DifferentiableAt ℝ f_merid0 0 := by
      have haff : ContDiff ℝ ∞ (fun q : Euc2 => euc2ProdToEuc4 ((1 / 64 : ℝ) • q, 0)) :=
        euc2ProdToEuc4CLM.contDiff.comp ((((1 / 64 : ℝ) • ContinuousLinearMap.id ℝ Euc2).contDiff).prodMk contDiff_const)
      have hch_at : ContDiffAt ℝ ∞ (fun q : Euc2 => torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • q, 0))) 0 :=
        (chordMap_smooth_A3.contDiffAt (isOpen_chordDomA3.mem_nhds
          (by simp [chordDomA3, euc4FstCLM, euc4SndCLM]))).comp 0 haff.contDiffAt
      have hch0 : torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (0 : Euc2), 0)) ∈ extTorusDom := by
        have h0 : chordS1 0 = torusBaseE0 := by ext i; fin_cases i <;> simp [chordS1, torusBaseE0]
        have hinv := extMul_wide_torus_inv norm_torusBaseE0 norm_torusBaseE0 (by simp : ‖(0 : Euc2)‖ < 2)
        have heq : torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (0 : Euc2), 0)) =
            torusThickMap torusBaseE0 torusBaseE0 0 := by
          simp [torusChordMap, h0]
        rw [heq]
        exact ⟨hinv.1, by change ‖torusThickInvV _‖ < 3 / 2; rw [hinv.2.2.2]; norm_num⟩
      exact (((contDiffOn_extTorusMap4D side ε η 0).contDiffAt (isOpen_extTorusDom.mem_nhds hch0)).comp
        0 hch_at).differentiableAt (by simp)
    have hfd_s : (fderiv ℝ f_self u_hit).comp (rotAngle2DCLM θ_shift) =
        (torusRotFixed4D side θ_shift).comp (fderiv ℝ f_self u_hit0) := by
      have heq : (f_self ∘ rotAngle2DCLM θ_shift) = (torusRotFixed4D side θ_shift ∘ f_self) :=
        funext hf_self_rot
      have h1 := fderiv_comp u_hit0 (hu_eq ▸ hfs_diff) (rotAngle2DCLM θ_shift).differentiableAt
      have h2 := fderiv_comp u_hit0 (torusRotFixed4D side θ_shift).differentiableAt hfs0_diff
      rw [ContinuousLinearMap.fderiv] at h1 h2
      rw [hu_eq, ← rotAngle2DCLM_apply, ← h1, heq, h2]
    have hfd_m : fderiv ℝ f_merid 0 = (torusRotFixed4D side θ_shift).comp (fderiv ℝ f_merid0 0) := by
      have heq : f_merid = torusRotFixed4D side θ_shift ∘ f_merid0 := funext hf_merid_rot
      rw [heq, fderiv_comp (0 : Euc2) (torusRotFixed4D side θ_shift).differentiableAt hfm0_diff,
        ContinuousLinearMap.fderiv]
    rw [eq_top_iff]; intro v _
    obtain ⟨w, hw⟩ := (torusRotFixed4D_bijective side θ_shift).2 v
    have hwm : w ∈ LinearMap.range (fderiv ℝ f_self u_hit0).toLinearMap ⊔
        LinearMap.range (fderiv ℝ f_merid0 0).toLinearMap := by
      rw [hBase.2]; trivial
    rcases Submodule.mem_sup.mp hwm with ⟨_, ⟨a, rfl⟩, _, ⟨b', rfl⟩, rfl⟩
    rw [← hw, map_add]
    refine Submodule.add_mem_sup ⟨rotAngle2DCLM θ_shift a, ?_⟩ ⟨b', ?_⟩
    · have := congrArg (fun L : Euc2 →L[ℝ] Euc4 => L a) hfd_s
      simpa using this
    · have := congrArg (fun L : Euc2 →L[ℝ] Euc4 => L b') hfd_m
      simpa using this

end ShiftedRotationEquivariance

/-! ## Part 2 — Multi-Copy Pairwise-Disjoint Shifted Exterior Linking Tori -/

section MultiExteriorTorus

set_option maxHeartbeats 2800000 in
/-- **Multi-Copy Pairwise-Disjoint Shifted Exterior Linking Tori
(`exists_m_disjoint_exterior_torus_stages_ST`)**:
For ANY `m : ℕ` and ANY shift bound `θ_max > 0`, constructs `m` pairwise-disjoint embedded
genus-1 exterior linking torus stages `P₂ r`, `m` pairwise-disjoint embedded meridional discs
`D_merid r` meeting `D_self.disc.core` uniquely and transversely at `m` distinct points `u_hit r`,
ALL 100% disjoint from `S.toThickened.thickening ∪ range D_self.disc.core ∪ range D_dual.disc.core`,
and `m` parallel dual caps `K_A r ⊆ range D_dual.disc.framing` whose cores equal the scaled
parallel pushoffs `discOffsetCore4D D_dual.disc ![8 * θ_shift r, 0] (c₀ • u)`, with every
`K_A r` open-interior disjoint from `P₂ r`, core-disjoint from `D_merid r`, and full-frame
disjoint from `P₂ r'` and `D_merid r'` for all `r' ≠ r`. -/
theorem exists_m_disjoint_exterior_torus_stages_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) (side : Bool)
    {b_self b_dual : FramedDiskBoundary M K}
    (D_self : SmoothCap4D b_self) (D_dual : SmoothCap4D b_dual)
    {δ_s Λ_s δ_d Λ_d : ℝ}
    (hδs0 : 0 < δ_s) (hδs8 : δ_s ≤ 1 / 8) (hΛs0 : 0 < Λ_s) (hΛs1 : Λ_s ≤ 1 / 2)
    (hδd0 : 0 < δ_d) (hδd8 : δ_d ≤ 1 / 8) (hΛd0 : 0 < Λ_d) (hΛd1 : Λ_d ≤ 1 / 2)
    (hself_col : ∀ p : StandardHandle, 1 - δ_s / 4 ≤ ‖(p.1 : Euc2)‖ →
      D_self.disc.framing p = S.torusMap j (extBasisModel4D side (collarLinMap Λ_s (handleToEuc4 p))))
    (hdual_col : ∀ p : StandardHandle, 1 - δ_d / 4 ≤ ‖(p.1 : Euc2)‖ →
      D_dual.disc.framing p = S.torusMap j (extBasisModel4D (!side) (collarLinMap Λ_d (handleToEuc4 p))))
    (hself_disj : Disjoint (D_self.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (hdual_disj : Disjoint (D_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K)
    (m : ℕ) {θ_max : ℝ} (hθmax_pos : 0 < θ_max) :
    ∃ (b_merid : Fin m → FramedDiskBoundary M K)
      (P₂ : ∀ r : Fin m, SmoothModelSurfaceStage4D (b_merid r))
      (D_merid : ∀ r : Fin m, SmoothCap4D (b_merid r))
      (K_A : ∀ r : Fin m, SmoothCap4D ((P₂ r).toThickened.basisA ⟨0, (P₂ r).genus_pos⟩))
      (ε η : ℝ) (θ_shift : Fin m → ℝ),
      (∀ r, (P₂ r).toThickened.genus = 1) ∧
      0 < ε ∧ 0 < η ∧ 2 * η ≤ ε ∧ ε + 2 * η < 1 / 16 ∧ ε + η < Λ_d / 2 ∧
      (∀ r, 0 < θ_shift r ∧ θ_shift r ≤ θ_max ∧ θ_shift r ≤ 1 / 32) ∧
      Function.Injective θ_shift ∧
      (∀ r, ∀ p : attachingRegion,
        ((P₂ r).toThickened.basisB ⟨0, (P₂ r).genus_pos⟩).map p =
          S.torusMap j (extTorusMap4D side ε η (θ_shift r) (torusBasisBMap p))) ∧
      (∀ r, (P₂ r).toThickened.thickening ⊆ V_amb \ S.toThickened.thickening) ∧
      (∀ r, range (D_merid r).disc.framing ⊆ V_amb \ S.toThickened.thickening) ∧
      (∀ r, Function.Injective (D_merid r).disc.framing) ∧
      (∀ r, Disjoint ((D_merid r).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (P₂ r).toThickened.thickening) ∧
      (∀ r, Disjoint (P₂ r).toThickened.thickening (range D_self.disc.core)) ∧
      (∀ r, Disjoint (P₂ r).toThickened.thickening (range D_dual.disc.core)) ∧
      (∀ r, Disjoint (range (D_merid r).disc.framing) (range D_dual.disc.core)) ∧
      Pairwise (fun r₁ r₂ : Fin m =>
        Disjoint (P₂ r₁).toThickened.thickening (P₂ r₂).toThickened.thickening) ∧
      Pairwise (fun r₁ r₂ : Fin m =>
        Disjoint (range (D_merid r₁).disc.framing) (range (D_merid r₂).disc.framing)) ∧
      (∀ r₁ r₂ : Fin m, r₁ ≠ r₂ →
        Disjoint (range (D_merid r₁).disc.framing) (P₂ r₂).toThickened.thickening) ∧
      (∀ r, Disjoint (range (D_merid r).disc.core) (range (K_A r).disc.core)) ∧
      (∀ r, range (K_A r).disc.framing ⊆ range D_dual.disc.framing) ∧
      (∀ r, (K_A r).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        D_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      (∀ r, Disjoint ((K_A r).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (P₂ r).toThickened.thickening) ∧
      (∀ r₁ r₂ : Fin m, r₁ ≠ r₂ →
        Disjoint (range (K_A r₁).disc.framing) (P₂ r₂).toThickened.thickening) ∧
      (∀ r₁ r₂ : Fin m, r₁ ≠ r₂ →
        Disjoint (range (K_A r₁).disc.framing) (range (D_merid r₂).disc.framing)) ∧
      (∀ r, discCoreMap4D (K_A r).disc =
        fun u : Euc2 => discOffsetCore4D D_dual.disc (WithLp.toLp 2 ![8 * θ_shift r, 0])
          (-(1 - (ε + η) / Λ_d) • u)) ∧
      (∃ u_hit : Fin m → ClosedD2, Function.Injective u_hit ∧
        ∀ r, (u_hit r : Euc2) ∈ OpenD2 ∧
          (∀ u q : ClosedD2, D_self.disc.core u = (D_merid r).disc.core q ↔
            u = u_hit r ∧ q = ⟨0, mem_closedBall_self zero_le_one⟩) ∧
          IsManifoldTransverseAt 4 (discCoreMap4D D_self.disc) (discCoreMap4D (D_merid r).disc)
            (u_hit r).1 0 ∧
          (∀ orient : SmoothOrientation4D M,
            |manifoldTransverseSign4D orient (discCoreMap4D D_self.disc)
              (discCoreMap4D (D_merid r).disc) (u_hit r).1 0| = 1)) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have htor_cpt : IsCompact modelPuncturedTorus4D := by
    have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    refine (hcl.isCompact.prod isCompact_univ).image ?_
    unfold torusThickMap
    exact contDiff_euc2ProdToEuc4.continuous.comp
      (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).smul
          (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
       ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).smul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
  obtain ⟨W_tor, _, hWtor_open, htor_Wtor, hWtor_dom, hWtor_inj, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn (S.isOpen_torusOpenDom j) htor_cpt (S.torus_subset_dom j)
      (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) (S.injOn_torus j)
  obtain ⟨δ_tor, hδtor_pos, hδtor_sub⟩ := htor_cpt.exists_thickening_subset_open hWtor_open htor_Wtor
  have hExtBasis_in_Wtor : ∀ (side' : Bool) {Λ : ℝ} (_hΛ0 : 0 < Λ) (_hΛ1 : Λ ≤ 1 / 2)
      (q : StandardHandle), 1 / 2 < ‖(q.1 : Euc2)‖ → Λ * (1 - ‖(q.1 : Euc2)‖) < δ_tor →
      extBasisModel4D side' (collarLinMap Λ (handleToEuc4 q)) ∈ W_tor := by
    intro side' Λ hΛ0 hΛ1 q hq_lo hq_δ
    have hq_le : ‖(q.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2
    have hcol_norm : ‖(euc4ToEuc2Prod (collarLinMap Λ (handleToEuc4 q))).1‖ = 1 - Λ * (1 - ‖(q.1 : Euc2)‖) := by
      rw [collarLinMap_norm_fst (by simpa [euc4ToEuc2Prod_handleToEuc4] using (show 0 < ‖(q.1 : Euc2)‖ by linarith only [hq_lo]))
        (by simp only [euc4ToEuc2Prod_handleToEuc4]; nlinarith only [hΛ0, hΛ1, hq_lo, hq_le])]
      simp [euc4ToEuc2Prod_handleToEuc4]
    have hw0_le : |(q.2 : Euc2) 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.2.1 0).trans (mem_closedBall_zero_iff.mp q.2.2)
    have hw1_le : |(q.2 : Euc2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.2.1 1).trans (mem_closedBall_zero_iff.mp q.2.2)
    have hcol_dom : collarLinMap Λ (handleToEuc4 q) ∈ extBasisDom :=
      ⟨by rw [hcol_norm]; nlinarith only [hΛ0, hΛ1, hq_lo, hq_le],
       by rw [hcol_norm]; nlinarith only [hΛ0, hΛ1, hq_lo, hq_le],
       by rw [collarLinMap_snd, euc4ToEuc2Prod_handleToEuc4]; linarith only [hw0_le],
       by rw [collarLinMap_snd, euc4ToEuc2Prod_handleToEuc4]; linarith only [hw1_le]⟩
    obtain ⟨hdom, hθ, hφ, _, hvn⟩ := extBasisModel4D_torusInv side' hcol_dom
    obtain ⟨hθ1, hφ1⟩ := torusThickInv_unit_on_dom hdom
    set θ_o := torusThickInvTheta (extBasisModel4D side' (collarLinMap Λ (handleToEuc4 q)))
    set φ_o := torusThickInvPhi (extBasisModel4D side' (collarLinMap Λ (handleToEuc4 q)))
    set v_o := torusThickInvV (extBasisModel4D side' (collarLinMap Λ (handleToEuc4 q)))
    have hvo_norm : ‖v_o‖ = 1 + Λ * (1 - ‖(q.1 : Euc2)‖) := by dsimp only [v_o]; rw [hvn, hcol_norm]; ring
    have hvo_ge1 : 1 ≤ ‖v_o‖ := by rw [hvo_norm]; nlinarith only [hΛ0, hq_le]
    set v₁ : Euc2 := ‖v_o‖⁻¹ • v_o
    have hv₁_norm : ‖v₁‖ = 1 := by
      dsimp only [v₁]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]
    have hcross_neg : (if side' then θ_o else φ_o) 0 ≤ -(1 / 2 : ℝ) := by
      have heq : (if side' then θ_o else φ_o) = rotAngle2D ((q.2 : Euc2) 0 / 8) torusAntiE0 := by
        rw [hθ, hφ, collarLinMap_snd, euc4ToEuc2Prod_handleToEuc4]; cases side' <;> rfl
      rw [heq, rotAngle2D_torusAntiE0]; change -Real.cos ((q.2 : Euc2) 0 / 8) ≤ -(1 / 2 : ℝ)
      have ha : |(q.2 : Euc2) 0 / 8| ≤ 1 / 4 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      have hsq : ((q.2 : Euc2) 0 / 8) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith only [ha, abs_nonneg ((q.2 : Euc2) 0 / 8)]
      linarith [Real.one_sub_sq_div_two_le_cos (x := (q.2 : Euc2) 0 / 8)]
    have hbase_mem : torusThickMap θ_o φ_o v₁ ∈ modelPuncturedTorus4D := by
      refine ⟨((⟨θ_o, mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨φ_o, mem_sphere_zero_iff_norm.mpr hφ1⟩),
        ⟨v₁, mem_closedBall_zero_iff.mpr hv₁_norm.le⟩), ⟨?_, trivial⟩, rfl⟩
      change (1 / 16 : ℝ) ≤ ‖θ_o - torusBaseE0‖ ^ 2 + ‖φ_o - torusBaseE0‖ ^ 2
      have hdist : (3 / 2 : ℝ) ≤ ‖(if side' then θ_o else φ_o) - torusBaseE0‖ := by
        have h := PiLp.norm_apply_le ((if side' then θ_o else φ_o) - torusBaseE0) 0
        rw [Real.norm_eq_abs, PiLp.sub_apply] at h
        have hc : (if side' then θ_o else φ_o) 0 - torusBaseE0 0 ≤ -(3 / 2 : ℝ) := by
          simp [torusBaseE0]; linarith
        exact (show (3 / 2 : ℝ) ≤ |(if side' then θ_o else φ_o) 0 - torusBaseE0 0| by
          rw [abs_of_nonpos (by linarith)]; linarith).trans h
      cases side'
      · simp only [Bool.false_eq_true, ↓reduceIte] at hdist; nlinarith only [hdist, sq_nonneg ‖θ_o - torusBaseE0‖]
      · simp only [↓reduceIte] at hdist; nlinarith only [hdist, sq_nonneg ‖φ_o - torusBaseE0‖]
    apply hδtor_sub; rw [Metric.mem_thickening_iff]
    refine ⟨torusThickMap θ_o φ_o v₁, hbase_mem, ?_⟩
    rw [dist_eq_norm, ← torusThickMap_torusThickInv hdom]
    have hdiff_v : ‖v_o - v₁‖ = Λ * (1 - ‖(q.1 : Euc2)‖) := by
      have hsub : v_o - v₁ = (1 - ‖v_o‖⁻¹) • v_o := by dsimp only [v₁]; rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by have : ‖v_o‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hvo_ge1; linarith),
        sub_mul, one_mul, inv_mul_cancel₀ (by linarith), hvo_norm]; ring
    have hsq : ‖torusThickMap θ_o φ_o v_o - torusThickMap θ_o φ_o v₁‖ ^ 2 =
        (1 / 16 : ℝ) * ‖v_o - v₁‖ ^ 2 := by
      have h1 : torusThickMap θ_o φ_o v_o - torusThickMap θ_o φ_o v₁ =
          euc2ProdToEuc4 (((1 / 4 : ℝ) * (v_o 0 - v₁ 0)) • θ_o,
            ((1 / 4 : ℝ) * (v_o 1 - v₁ 1)) • φ_o) := by
        unfold torusThickMap
        change euc2ProdToEuc4CLM _ - euc2ProdToEuc4CLM _ = euc2ProdToEuc4CLM _
        rw [← map_sub]; congr 1; apply Prod.ext
        · change _ - _ = _; rw [← sub_smul]; congr 1; ring
        · change _ - _ = _; rw [← sub_smul]; congr 1; ring
      rw [h1]
      have hnsq : ∀ a b' : Euc2, ‖euc2ProdToEuc4 (a, b')‖ ^ 2 = ‖a‖ ^ 2 + ‖b'‖ ^ 2 := fun a b' => by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
      rw [hnsq, norm_smul, norm_smul, hθ1, hφ1, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, euc2_norm_sq_expand]
      simp only [PiLp.sub_apply]; ring
    change ‖torusThickMap θ_o φ_o v_o - torusThickMap θ_o φ_o v₁‖ < δ_tor
    have hdv_lt : ‖v_o - v₁‖ < δ_tor := hdiff_v.trans_lt hq_δ
    nlinarith only [hsq, hdv_lt, norm_nonneg (v_o - v₁),
      norm_nonneg (torusThickMap θ_o φ_o v_o - torusThickMap θ_o φ_o v₁), hδtor_pos]
  let δ_s_use : ℝ := min (δ_s / 4) (δ_tor / (2 * Λ_s))
  let δ_d_use : ℝ := min (δ_d / 4) (δ_tor / (2 * Λ_d))
  have hδsu_pos : 0 < δ_s_use := lt_min (by positivity) (by positivity)
  have hδdu_pos : 0 < δ_d_use := lt_min (by positivity) (by positivity)
  have hδsu_le : δ_s_use ≤ δ_s / 4 := min_le_left _ _
  have hδdu_le : δ_d_use ≤ δ_d / 4 := min_le_left _ _
  have hδsu_tor : Λ_s * δ_s_use < δ_tor := by
    have h1 : δ_s_use ≤ δ_tor / (2 * Λ_s) := min_le_right _ _
    have h2 : Λ_s * δ_s_use ≤ Λ_s * (δ_tor / (2 * Λ_s)) := mul_le_mul_of_nonneg_left h1 hΛs0.le
    rw [show Λ_s * (δ_tor / (2 * Λ_s)) = δ_tor / 2 by field_simp [hΛs0.ne']] at h2
    linarith
  have hδdu_tor : Λ_d * δ_d_use < δ_tor := by
    have h1 : δ_d_use ≤ δ_tor / (2 * Λ_d) := min_le_right _ _
    have h2 : Λ_d * δ_d_use ≤ Λ_d * (δ_tor / (2 * Λ_d)) := mul_le_mul_of_nonneg_left h1 hΛd0.le
    rw [show Λ_d * (δ_tor / (2 * Λ_d)) = δ_tor / 2 by field_simp [hΛd0.ne']] at h2
    linarith
  let K_self_in : Set M := D_self.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ ≤ 1 - δ_s_use}
  let K_dual_in : Set M := D_dual.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1 - δ_d_use}
  have hKsi_cl : IsClosed K_self_in :=
    ((isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact.image
      D_self.disc.core.continuous).isClosed
  have hKdi_cl : IsClosed K_dual_in :=
    ((isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const).isCompact.image
      D_dual.disc.framing.continuous).isClosed
  have hKsi_disj : Disjoint K_self_in S.toThickened.thickening :=
    hself_disj.mono_left (by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
        mem_ball_zero_iff.mpr (by linarith [show ‖(u : Euc2)‖ ≤ 1 - δ_s_use from hu]), rfl⟩)
  have hKdi_disj : Disjoint K_dual_in S.toThickened.thickening :=
    hdual_disj.mono_left (by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨p, mem_ball_zero_iff.mpr (by linarith [show ‖(p.1 : Euc2)‖ ≤ 1 - δ_d_use from hp]), rfl⟩)
  have hBase_cl : IsClosed (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) := by
    have hcl_pb : IsClosed (puncturedDiscBase S.toThickened.genus S.genus_pos) := by
      have hEq : puncturedDiscBase S.toThickened.genus S.genus_pos =
          ⋂ l : Fin S.toThickened.genus, {p : StandardHandle |
            punctureRadius S.toThickened.genus ≤ ‖(p.1 : Euc2) - punctureCenter S.toThickened.genus l‖} := by
        ext p; simp [puncturedDiscBase]
      rw [hEq]; exact isClosed_iInter fun l => isClosed_le continuous_const
        ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
    exact ((hcl_pb.isCompact.image isEmbedding_handleToEuc4.continuous).image_of_continuousOn
      (S.contMDiffOn_baseMap.continuousOn.mono S.base_subset_dom)).isClosed
  have hTor_other_cl : IsClosed (⋃ l : {l : Fin S.toThickened.genus // l ≠ j},
      S.torusMap l.1 '' modelPuncturedTorus4D) :=
    isClosed_iUnion_of_finite fun l =>
      (htor_cpt.image_of_continuousOn ((S.contMDiffOn_torusMap l.1).continuousOn.mono (S.torus_subset_dom l.1))).isClosed
  let K_band : Set Euc4 :=
    {w ∈ modelPuncturedTorus4D | (torusThickInvTheta w) 0 ≤ -(1 / 2 : ℝ) ∨ (torusThickInvPhi w) 0 ≤ -(1 / 2 : ℝ)}
  have hKband_cpt : IsCompact K_band := by
    have hθc : ContinuousOn (fun w => (torusThickInvTheta w) 0) modelPuncturedTorus4D :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        ((contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn.mono modelPuncturedTorus4D_subset_openDom)
    have hφc : ContinuousOn (fun w => (torusThickInvPhi w) 0) modelPuncturedTorus4D :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        (((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn.mono modelPuncturedTorus4D_subset_openDom)
    have h1 := hθc.preimage_isClosed_of_isClosed htor_cpt.isClosed (isClosed_Iic (a := -(1 / 2 : ℝ)))
    have h2 := hφc.preimage_isClosed_of_isClosed htor_cpt.isClosed (isClosed_Iic (a := -(1 / 2 : ℝ)))
    exact htor_cpt.of_isClosed_subset (by
      convert h1.union h2 using 1
      ext w; dsimp only [K_band]
      simp only [mem_inter_iff, mem_union, mem_preimage, mem_Iic, mem_ofPred_eq]; tauto)
      (fun _ hw => hw.1)
  have hKband_disj_base : Disjoint (S.torusMap j '' K_band)
      (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) := by
    rw [Set.disjoint_left]; rintro y ⟨w, hw, rfl⟩ hyB
    have hmem : S.torusMap j w ∈
        (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
          (S.torusMap j '' modelPuncturedTorus4D) := ⟨hyB, w, hw.1, rfl⟩
    rw [S.base_inter_torus j] at hmem
    rcases hmem with ⟨_, ⟨q, hq, rfl⟩, hEq⟩
    have hr_pos : 0 < punctureRadius S.toThickened.genus := punctureRadius_pos S.genus_pos
    let u_s : Euc2 := (punctureRadius S.toThickened.genus)⁻¹ • ((q.1 : Euc2) - punctureCenter S.toThickened.genus j)
    have hu_s : ‖u_s‖ = 1 := by
      dsimp only [u_s]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos,
        show ‖(q.1 : Euc2) - punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus from hq,
        inv_mul_cancel₀ hr_pos.ne']
    let p_s : attachingRegion := ⟨(⟨u_s, mem_closedBall_zero_iff.mpr hu_s.le⟩, q.2), mem_sphere_zero_iff_norm.mpr hu_s⟩
    have hps_eq : punctureSeamMap S.toThickened.genus S.genus_pos j p_s = q := by
      apply Prod.ext
      · apply Subtype.ext; change punctureCenter _ j + punctureRadius _ • u_s = q.1.1
        dsimp only [u_s]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, add_sub_cancel]
      · rfl
    rw [← hps_eq, S.seam_glue j p_s] at hEq
    have hsm_mem : torusThickMap (S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.1.1
        (S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.2.1 p_s.1.2.1 ∈ modelPuncturedTorus4D :=
      ⟨((S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1, p_s.1.2),
        ⟨le_of_eq (S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).2.symm, trivial⟩, rfl⟩
    have hw_eq := S.injOn_torus j hsm_mem hw.1 hEq
    have hinv_s := torusThickInv_leftInverse
      (mem_sphere_zero_iff_norm.mp (S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.1.2)
      (mem_sphere_zero_iff_norm.mp (S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.2.2)
      (mem_closedBall_zero_iff.mp p_s.1.2.2)
    have hbdry : ‖(S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.1.1 - torusBaseE0‖ ^ 2 +
        ‖(S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 :=
      (S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).2
    rcases hw.2 with hθ_neg | hφ_neg
    · rw [← hw_eq, hinv_s.1] at hθ_neg
      have h := PiLp.norm_apply_le ((S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.1.1 - torusBaseE0) 0
      rw [Real.norm_eq_abs, PiLp.sub_apply] at h
      have h0 : (3 / 2 : ℝ) ≤ ‖(S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.1.1 - torusBaseE0‖ :=
        (show (3 / 2 : ℝ) ≤ |(S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.1.1 0 - torusBaseE0 0| by
          simp only [torusBaseE0, Matrix.cons_val_zero]; rw [abs_of_nonpos (by linarith)]; linarith).trans h
      nlinarith only [hbdry, h0, sq_nonneg ‖(S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.2.1 - torusBaseE0‖]
    · rw [← hw_eq, hinv_s.2.1] at hφ_neg
      have h := PiLp.norm_apply_le ((S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.2.1 - torusBaseE0) 0
      rw [Real.norm_eq_abs, PiLp.sub_apply] at h
      have h0 : (3 / 2 : ℝ) ≤ ‖(S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.2.1 - torusBaseE0‖ :=
        (show (3 / 2 : ℝ) ≤ |(S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.2.1 0 - torusBaseE0 0| by
          simp only [torusBaseE0, Matrix.cons_val_zero]; rw [abs_of_nonpos (by linarith only [hφ_neg])]; linarith only [hφ_neg]).trans h
      nlinarith only [hbdry, h0, sq_nonneg ‖(S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.1.1 - torusBaseE0‖]
  let V_band : Set M := V_amb ∩ K_self_inᶜ ∩ K_dual_inᶜ ∩
    (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos))ᶜ ∩
    (⋃ l : {l : Fin S.toThickened.genus // l ≠ j}, S.torusMap l.1 '' modelPuncturedTorus4D)ᶜ
  have hVband_open : IsOpen V_band :=
    (((hVamb_open.inter hKsi_cl.isOpen_compl).inter hKdi_cl.isOpen_compl).inter
      hBase_cl.isOpen_compl).inter hTor_other_cl.isOpen_compl
  have hKband_Vband : S.torusMap j '' K_band ⊆ V_band := by
    rintro _ ⟨w, hw, rfl⟩
    have hmemS : S.torusMap j w ∈ S.toThickened.thickening := by
      rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, w, hw.1, rfl⟩)
    refine ⟨⟨⟨⟨hVamb_tor ⟨w, hw.1, rfl⟩,
      fun h => Set.disjoint_left.mp hKsi_disj h hmemS⟩,
      fun h => Set.disjoint_left.mp hKdi_disj h hmemS⟩,
      fun h => Set.disjoint_left.mp hKband_disj_base ⟨w, hw, rfl⟩ h⟩, ?_⟩
    intro hO; rcases mem_iUnion.mp hO with ⟨⟨l, hlj⟩, hl⟩
    exact Set.disjoint_left.mp (S.torus_pw_disjoint hlj) hl ⟨w, hw.1, rfl⟩
  let W_band : Set Euc4 := W_tor ∩ S.torusMap j ⁻¹' V_band
  have hWband_open : IsOpen W_band :=
    ((S.contMDiffOn_torusMap j).continuousOn.mono hWtor_dom).isOpen_inter_preimage hWtor_open hVband_open
  obtain ⟨δ_b, hδb_pos, hδb_sub⟩ :=
    hKband_cpt.exists_thickening_subset_open hWband_open (fun w hw => ⟨htor_Wtor hw.1, hKband_Vband ⟨w, hw, rfl⟩⟩)
  -- Choose uniform `Δ, θ_shift r, ε, η`:
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let Δ : ℝ := min (θ_max / ((m : ℝ) + 1)) (1 / (32 * ((m : ℝ) + 1)))
  have hΔ_pos : 0 < Δ := lt_min (by positivity) (by positivity)
  let θ_shift : Fin m → ℝ := fun r => ((r.1 : ℝ) + 1) * Δ
  have hθ_pos : ∀ r : Fin m, 0 < θ_shift r := fun r => mul_pos (by positivity) hΔ_pos
  have hθ_ge_Δ : ∀ r : Fin m, Δ ≤ θ_shift r := fun r => by
    dsimp only [θ_shift]; nlinarith only [Nat.cast_nonneg (α := ℝ) r.1, hΔ_pos]
  have hθ_le_max : ∀ r : Fin m, θ_shift r ≤ θ_max := fun r => by
    have hr : (r.1 : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      have : (r.1 : ℝ) < (m : ℝ) := by exact_mod_cast r.2
      linarith only [this]
    have h1 : Δ ≤ θ_max / ((m : ℝ) + 1) := min_le_left _ _
    have h2 : ((m : ℝ) + 1) * Δ ≤ θ_max := (le_div_iff₀' hm1_pos).mp h1
    dsimp only [θ_shift]; nlinarith only [hr, h2, hΔ_pos]
  have hθ_le_32 : ∀ r : Fin m, θ_shift r ≤ 1 / 32 := fun r => by
    have hr : (r.1 : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      have : (r.1 : ℝ) < (m : ℝ) := by exact_mod_cast r.2
      linarith only [this]
    have h1 : Δ ≤ 1 / (32 * ((m : ℝ) + 1)) := min_le_right _ _
    have h2 : (32 * ((m : ℝ) + 1)) * Δ ≤ 1 := (le_div_iff₀' (by positivity)).mp h1
    dsimp only [θ_shift]; nlinarith only [hr, h2, hΔ_pos]
  have hθ_sep : ∀ {r₁ r₂ : Fin m}, r₁ ≠ r₂ → Δ ≤ |θ_shift r₁ - θ_shift r₂| := by
    intro r₁ r₂ hne
    have hnv : r₁.1 ≠ r₂.1 := fun h => hne (Fin.ext h)
    have hdiff : (1 : ℝ) ≤ |(r₁.1 : ℝ) - (r₂.1 : ℝ)| := by
      rcases lt_or_gt_of_ne hnv with hlt | hgt
      · have : (r₁.1 : ℝ) + 1 ≤ (r₂.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (r₂.1 : ℝ) + 1 ≤ (r₁.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have heq : θ_shift r₁ - θ_shift r₂ = ((r₁.1 : ℝ) - (r₂.1 : ℝ)) * Δ := by
      dsimp only [θ_shift]; ring
    rw [heq, abs_mul, abs_of_pos hΔ_pos]
    nlinarith only [hdiff, hΔ_pos]
  have hθ_inj : Function.Injective θ_shift := fun r₁ r₂ h => by
    by_contra hne
    have := hθ_sep hne
    rw [h, sub_self, abs_zero] at this
    linarith
  let m_eps : ℝ := min (min (δ_b / 4) (1 / 32))
    (min (Λ_s * δ_s_use / 4) (Λ_d * δ_d_use / 4))
  have hmeps_pos : 0 < m_eps :=
    lt_min (lt_min (by positivity) (by norm_num)) (lt_min (by positivity) (by positivity))
  let ε : ℝ := m_eps / 2
  let η : ℝ := min (ε / 4) (Δ / 8)
  have hε0 : 0 < ε := by positivity
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hη_le_ε4 : η ≤ ε / 4 := min_le_left _ _
  have hη_le_Δ8 : η ≤ Δ / 8 := min_le_right _ _
  have hηε : 2 * η ≤ ε := by linarith
  have hε2η_le : ε + 2 * η ≤ m_eps :=
    calc ε + 2 * η ≤ 2 * ε := by linarith only [hηε]
      _ = m_eps := by dsimp only [ε]; ring
  have hε_le_δb : ε + 2 * η < δ_b := by
    have h1 : m_eps ≤ δ_b / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith only [hε2η_le, h1, hδb_pos]
  have hε_le16 : ε + 2 * η < 1 / 16 := by
    have h1 : m_eps ≤ 1 / 32 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [hε2η_le, h1]
  have hε_Λsu : ε + 2 * η < Λ_s * δ_s_use / 2 := by
    have h1 : m_eps ≤ Λ_s * δ_s_use / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hpos : 0 < Λ_s * δ_s_use := mul_pos hΛs0 hδsu_pos
    linarith only [hε2η_le, h1, hpos]
  have hε_Λdu : ε + 2 * η < Λ_d * δ_d_use / 2 := by
    have h1 : m_eps ≤ Λ_d * δ_d_use / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hpos : 0 < Λ_d * δ_d_use := mul_pos hΛd0 hδdu_pos
    linarith only [hε2η_le, h1, hpos]
  have hεhi : ε + 2 * η < 1 / 2 := by linarith only [hε_le16]
  have hη_le_64 : η ≤ 1 / 64 := by linarith only [hε0, hηε, hε_le16]
  have hε2η_Λd : ε + 2 * η < Λ_d / 2 := by nlinarith only [hε_Λdu, hΛd0, hδdu_pos, hδdu_le, hδd8]
  have hεη_Λd : ε + η < Λ_d / 2 := by linarith only [hε2η_Λd, hη0]
  have hεΛs : ε < Λ_s / 2 := by nlinarith only [hε_Λsu, hη0, hΛs0, hδsu_pos, hδsu_le, hδs8]
  have hθsh : ∀ r : Fin m, |θ_shift r| + 2 * η < Real.pi := fun r => by
    rw [abs_of_pos (hθ_pos r)]; linarith [hθ_le_32 r, Real.two_le_pi]
  have hExt_in_Wband : ∀ (r : Fin m) z, z ∈ extTorusDom →
      extTorusMap4D side ε η (θ_shift r) z ∈ W_band := by
    intro r z hz
    obtain ⟨hdom, hθ, hφ, hv, _, _, _⟩ := extTorusMap4D_torusInv side (θ_shift := θ_shift r) hε0 hη0 hηε hεhi hz
    obtain ⟨_, hφ1⟩ := torusThickInv_unit_on_dom hz.1
    have hv0_lt : |(torusThickInvV z) 0| < 3 / 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (torusThickInvV z) (0 : Fin 2)).trans_lt hz.2
    have hv1_lt : |(torusThickInvV z) 1| < 3 / 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (torusThickInvV z) (1 : Fin 2)).trans_lt hz.2
    have hang_abs : |θ_shift r - η * (torusThickInvV z) 1| ≤ 1 / 4 := by
      have h1 : |η * (torusThickInvV z) 1| < (3 / 2) * η := by
        rw [abs_mul, abs_of_pos hη0]; nlinarith only [hv1_lt, hη0]
      have h2 := abs_sub (θ_shift r) (η * (torusThickInvV z) 1)
      rw [abs_of_pos (hθ_pos r)] at h2
      linarith only [h1, h2, hθ_le_32 r, hη_le_64]
    have hcos_gt : 1 / 2 ≤ Real.cos (θ_shift r - η * (torusThickInvV z) 1) := by
      have hsq : (θ_shift r - η * (torusThickInvV z) 1) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith only [hang_abs, abs_nonneg (θ_shift r - η * (torusThickInvV z) 1)]
      linarith only [hsq, Real.one_sub_sq_div_two_le_cos (x := θ_shift r - η * (torusThickInvV z) 1)]
    set θ_out := torusThickInvTheta (extTorusMap4D side ε η (θ_shift r) z)
    set φ_out := torusThickInvPhi (extTorusMap4D side ε η (θ_shift r) z)
    set v_out := torusThickInvV (extTorusMap4D side ε η (θ_shift r) z)
    set v₁ : Euc2 := (if side then (-1 : ℝ) else (1 : ℝ)) • circleHalfCompress (torusThickInvPhi z)
    have hv₁_norm : ‖v₁‖ = 1 := by cases side <;> simp [v₁, norm_circleHalfCompress hφ1]
    have hθo1 : ‖θ_out‖ = 1 := (torusThickInv_unit_on_dom hdom).1
    have hφo1 : ‖φ_out‖ = 1 := (torusThickInv_unit_on_dom hdom).2
    have hfix_neg : (if side then φ_out else θ_out) 0 ≤ -(1 / 2 : ℝ) := by
      have heq : (if side then φ_out else θ_out) =
          rotAngle2D (θ_shift r - η * (torusThickInvV z) 1) torusAntiE0 := by
        rw [hθ, hφ]; cases side <;> rfl
      rw [heq, rotAngle2D_torusAntiE0]; change -Real.cos _ ≤ _; linarith
    have hbase_mem : torusThickMap θ_out φ_out v₁ ∈ K_band := by
      have hinv1 := torusThickInv_leftInverse hθo1 hφo1 hv₁_norm.le
      refine ⟨⟨((⟨θ_out, mem_sphere_zero_iff_norm.mpr hθo1⟩, ⟨φ_out, mem_sphere_zero_iff_norm.mpr hφo1⟩),
        ⟨v₁, mem_closedBall_zero_iff.mpr hv₁_norm.le⟩), ⟨?_, trivial⟩, rfl⟩, ?_⟩
      · change (1 / 16 : ℝ) ≤ ‖θ_out - torusBaseE0‖ ^ 2 + ‖φ_out - torusBaseE0‖ ^ 2
        have hdist : (3 / 2 : ℝ) ≤ ‖(if side then φ_out else θ_out) - torusBaseE0‖ := by
          have h := PiLp.norm_apply_le ((if side then φ_out else θ_out) - torusBaseE0) 0
          rw [Real.norm_eq_abs, PiLp.sub_apply] at h
          exact (show (3 / 2 : ℝ) ≤ |(if side then φ_out else θ_out) 0 - torusBaseE0 0| by
            simp only [torusBaseE0, Matrix.cons_val_zero]; rw [abs_of_nonpos (by linarith)]; linarith).trans h
        cases side
        · simp only [Bool.false_eq_true, ↓reduceIte] at hdist; nlinarith only [hdist, sq_nonneg ‖φ_out - torusBaseE0‖]
        · simp only [↓reduceIte] at hdist; nlinarith only [hdist, sq_nonneg ‖θ_out - torusBaseE0‖]
      · rw [hinv1.1, hinv1.2.1]; cases side
        · left; simpa using hfix_neg
        · right; simpa using hfix_neg
    apply hδb_sub; rw [Metric.mem_thickening_iff]
    refine ⟨torusThickMap θ_out φ_out v₁, hbase_mem, ?_⟩
    rw [dist_eq_norm, ← torusThickMap_torusThickInv hdom]
    have hdiff_v : ‖v_out - v₁‖ = ε + η * (torusThickInvV z) 0 := by
      have hsub : v_out - v₁ =
          (if side then -(ε + η * (torusThickInvV z) 0) else (ε + η * (torusThickInvV z) 0)) •
            circleHalfCompress (torusThickInvPhi z) := by
        rw [hv]; dsimp only [v₁]; cases side
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [← sub_smul]; congr 1; ring
        · simp only [↓reduceIte]
          change (-(1 + ε + η * (torusThickInvV z) 0)) • _ - (-1 : ℝ) • _ = _
          rw [← sub_smul]; congr 1; ring
      rw [hsub, norm_smul, Real.norm_eq_abs, norm_circleHalfCompress hφ1, mul_one]
      have hpos : 0 < ε + η * (torusThickInvV z) 0 := by nlinarith only [hη0, hηε, (abs_lt.mp hv0_lt).1]
      cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, abs_neg, abs_of_pos hpos]
    have hsq : ‖torusThickMap θ_out φ_out v_out - torusThickMap θ_out φ_out v₁‖ ^ 2 =
        (1 / 16 : ℝ) * ‖v_out - v₁‖ ^ 2 := by
      have h1 : torusThickMap θ_out φ_out v_out - torusThickMap θ_out φ_out v₁ =
          euc2ProdToEuc4 (((1 / 4 : ℝ) * (v_out 0 - v₁ 0)) • θ_out,
            ((1 / 4 : ℝ) * (v_out 1 - v₁ 1)) • φ_out) := by
        unfold torusThickMap
        change euc2ProdToEuc4CLM _ - euc2ProdToEuc4CLM _ = euc2ProdToEuc4CLM _
        rw [← map_sub]; congr 1; apply Prod.ext
        · change _ - _ = _; rw [← sub_smul]; congr 1; ring
        · change _ - _ = _; rw [← sub_smul]; congr 1; ring
      rw [h1]
      have hnsq : ∀ a b' : Euc2, ‖euc2ProdToEuc4 (a, b')‖ ^ 2 = ‖a‖ ^ 2 + ‖b'‖ ^ 2 := fun a b' => by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
      rw [hnsq, norm_smul, norm_smul, hθo1, hφo1, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, euc2_norm_sq_expand]
      simp only [PiLp.sub_apply]; ring
    change ‖torusThickMap θ_out φ_out v_out - torusThickMap θ_out φ_out v₁‖ < δ_b
    have hdv_lt : ‖v_out - v₁‖ < δ_b := by
      rw [hdiff_v]; nlinarith only [(abs_lt.mp hv0_lt).2, hη0, hε_le_δb]
    nlinarith only [hsq, hdv_lt, norm_nonneg (v_out - v₁),
      norm_nonneg (torusThickMap θ_out φ_out v_out - torusThickMap θ_out φ_out v₁), hδb_pos]
  -- Fixed-angle band key lemma:
  have hExt_ang : ∀ (r : Fin m) {z : Euc4}, z ∈ extTorusDom →
      |torusUnitAngle (if side then torusThickInvPhi (extTorusMap4D side ε η (θ_shift r) z)
          else torusThickInvTheta (extTorusMap4D side ε η (θ_shift r) z)) - θ_shift r| < Δ / 4 := by
    intro r z hz
    obtain ⟨_, hθ, hφ, _, _, _, _⟩ := extTorusMap4D_torusInv side (θ_shift := θ_shift r) hε0 hη0 hηε hεhi hz
    have hfix : (if side then torusThickInvPhi (extTorusMap4D side ε η (θ_shift r) z)
        else torusThickInvTheta (extTorusMap4D side ε η (θ_shift r) z)) =
        rotAngle2D (θ_shift r - η * (torusThickInvV z) 1) torusAntiE0 := by
      rw [hθ, hφ]; cases side <;> rfl
    have hv1_lt : |(torusThickInvV z) 1| < 3 / 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (torusThickInvV z) (1 : Fin 2)).trans_lt hz.2
    have hlt_pi : |θ_shift r - η * (torusThickInvV z) 1| < Real.pi := by
      have h1 : |η * (torusThickInvV z) 1| < (3 / 2) * η := by
        rw [abs_mul, abs_of_pos hη0]; nlinarith only [hv1_lt, hη0]
      have h2 := abs_sub (θ_shift r) (η * (torusThickInvV z) 1)
      rw [abs_of_pos (hθ_pos r)] at h2
      linarith only [h1, h2, hθ_le_32 r, hη_le_64, Real.two_le_pi]
    rw [hfix, torusUnitAngle_rotAngle2D hlt_pi]
    rw [show θ_shift r - η * (torusThickInvV z) 1 - θ_shift r = -(η * (torusThickInvV z) 1) by ring,
      abs_neg, abs_mul, abs_of_pos hη0]
    nlinarith only [hv1_lt, hη0, hη_le_Δ8]
  have hExt_disj_diff : ∀ {r₁ r₂ : Fin m}, r₁ ≠ r₂ →
      ∀ {z₁ z₂ : Euc4}, z₁ ∈ extTorusDom → z₂ ∈ extTorusDom →
        S.torusMap j (extTorusMap4D side ε η (θ_shift r₁) z₁) ≠
          S.torusMap j (extTorusMap4D side ε η (θ_shift r₂) z₂) := by
    intro r₁ r₂ hne z₁ z₂ hz₁ hz₂ hEq
    have hmod := hWtor_inj (hExt_in_Wband r₁ z₁ hz₁).1 (hExt_in_Wband r₂ z₂ hz₂).1 hEq
    have ha1 := hExt_ang r₁ hz₁
    have ha2 := hExt_ang r₂ hz₂
    rw [hmod] at ha1
    set a := torusUnitAngle (if side then torusThickInvPhi (extTorusMap4D side ε η (θ_shift r₂) z₂)
      else torusThickInvTheta (extTorusMap4D side ε η (θ_shift r₂) z₂))
    have htri : |θ_shift r₁ - θ_shift r₂| ≤ |a - θ_shift r₁| + |a - θ_shift r₂| := by
      have : θ_shift r₁ - θ_shift r₂ = -(a - θ_shift r₁) + (a - θ_shift r₂) := by ring
      rw [this]; exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith [hθ_sep hne]
  have hExt_disj_dualCore : ∀ (r : Fin m) {z : Euc4}, z ∈ extTorusDom →
      S.torusMap j (extTorusMap4D side ε η (θ_shift r) z) ∉ range D_dual.disc.core := by
    intro r z hz ⟨u, huEq⟩
    let p_u : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    by_cases hu : ‖(u : Euc2)‖ ≤ 1 - δ_d_use
    · exact (hExt_in_Wband r z hz).2.1.1.2 ⟨p_u, hu, huEq⟩
    · push Not at hu
      have hu_lo : 1 / 2 < ‖(u : Euc2)‖ := by linarith
      have hu_col : 1 - δ_d / 4 ≤ ‖(u : Euc2)‖ := by linarith
      have hW_mem : extBasisModel4D (!side) (collarLinMap Λ_d (handleToEuc4 p_u)) ∈ W_tor :=
        hExtBasis_in_Wtor (!side) hΛd0 hΛd1 p_u hu_lo (by nlinarith only [hu, hΛd0, hδdu_tor])
      have hdeq : D_dual.disc.core u = S.torusMap j (extBasisModel4D (!side) (collarLinMap Λ_d (handleToEuc4 p_u))) :=
        hdual_col p_u hu_col
      rw [hdeq] at huEq
      have hmod := hWtor_inj hW_mem (hExt_in_Wband r z hz).1 huEq
      have hcol_norm : ‖(euc4ToEuc2Prod (collarLinMap Λ_d (handleToEuc4 p_u))).1‖ =
          1 - Λ_d * (1 - ‖(u : Euc2)‖) := by
        rw [collarLinMap_norm_fst (by simpa [p_u, euc4ToEuc2Prod_handleToEuc4] using (show 0 < ‖(u : Euc2)‖ by linarith only [hu_lo]))
          (by simp only [p_u, euc4ToEuc2Prod_handleToEuc4]; nlinarith only [hΛd0, hΛd1, hu_lo, mem_closedBall_zero_iff.mp u.2])]
        simp [p_u, euc4ToEuc2Prod_handleToEuc4]
      have hcol_dom : collarLinMap Λ_d (handleToEuc4 p_u) ∈ extBasisDom :=
        ⟨by rw [hcol_norm]; nlinarith only [hΛd0, hΛd1, hu_lo, mem_closedBall_zero_iff.mp u.2],
         by rw [hcol_norm]; nlinarith only [hΛd0, hΛd1, hu_lo, mem_closedBall_zero_iff.mp u.2],
         by rw [collarLinMap_snd]; simp [p_u, euc4ToEuc2Prod_handleToEuc4],
         by rw [collarLinMap_snd]; simp [p_u, euc4ToEuc2Prod_handleToEuc4]⟩
      obtain ⟨_, hθd, hφd, _, _⟩ := extBasisModel4D_torusInv (!side) hcol_dom
      have hfix0 : (if side then torusThickInvPhi (extBasisModel4D (!side) (collarLinMap Λ_d (handleToEuc4 p_u)))
          else torusThickInvTheta (extBasisModel4D (!side) (collarLinMap Λ_d (handleToEuc4 p_u)))) =
          rotAngle2D 0 torusAntiE0 := by
        rw [hθd, hφd, collarLinMap_snd]
        simp only [p_u, euc4ToEuc2Prod_handleToEuc4, PiLp.zero_apply, zero_div]
        cases side <;> rfl
      have ha := hExt_ang r hz
      rw [← hmod, hfix0, torusUnitAngle_rotAngle2D (by simpa using Real.pi_pos), zero_sub,
        abs_neg, abs_of_pos (hθ_pos r)] at ha
      linarith [hθ_ge_Δ r]
  have hPhi_not_S : ∀ (r : Fin m) z, z ∈ extTorusDom →
      S.torusMap j (extTorusMap4D side ε η (θ_shift r) z) ∉ S.toThickened.thickening := by
    intro r z hz hmem
    have hV := (hExt_in_Wband r z hz).2
    rw [S.thickening_eq] at hmem
    rcases hmem with hB | hT
    · exact hV.1.2 hB
    · rcases mem_iUnion.mp hT with ⟨l, w, hw, hwEq⟩
      by_cases hlj : l = j
      · subst hlj
        have heq_w : extTorusMap4D side ε η (θ_shift r) z = w :=
          hWtor_inj (hExt_in_Wband r z hz).1 (htor_Wtor hw) hwEq.symm
        rcases hw with ⟨⟨⟨θ, φ⟩, v⟩, -, hvEq⟩
        have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
          (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
        have hvn := (extTorusMap4D_torusInv side (θ_shift := θ_shift r) hε0 hη0 hηε hεhi hz).2.2.2.2
        have h1 : torusThickInvV (extTorusMap4D side ε η (θ_shift r) z) = v.1 := by
          rw [heq_w, ← hvEq, hinv.2.2]
        rw [h1] at hvn
        linarith [mem_closedBall_zero_iff.mp v.2]
      · exact hV.2 (mem_iUnion.mpr ⟨⟨l, hlj⟩, w, hw, hwEq⟩)
  -- Per-index chart, `b_merid r`, `P₂ r`, `D_merid r`, `K_A r`:
  let Φ (r : Fin m) : OpenChart4D_A4 M :=
    extTorusOpenChart_ST S j side W_tor hWtor_open hWtor_dom hWtor_inj hε0 hη0 hηε hεhi (hθsh r)
  have hDom_eq : ∀ r, extTorusDom ⊆ (Φ r).dom := fun r z hz => ⟨hz, (hExt_in_Wband r z hz).1⟩
  have hStage_sub : ∀ r, genusOneModelStage_A3.toThickened.thickening ⊆ (Φ r).dom := fun r z hz =>
    hDom_eq r ⟨(genusOneModelStage_A3_subset_extTorusDom hz).1,
      show ‖torusThickInvV z‖ < 3 / 2 by
        linarith [show ‖torusThickInvV z‖ ≤ 1 from (genusOneModelStage_A3_subset_extTorusDom hz).2]⟩
  have hStage_Vband : ∀ r, (Φ r).map '' genusOneModelStage_A3.toThickened.thickening ⊆ V_band := by
    rintro r _ ⟨z, hz, rfl⟩
    exact (hExt_in_Wband r z ⟨(genusOneModelStage_A3_subset_extTorusDom hz).1,
      show ‖torusThickInvV z‖ < 3 / 2 by
        linarith [show ‖torusThickInvV z‖ ≤ 1 from (genusOneModelStage_A3_subset_extTorusDom hz).2]⟩).2
  have hStage_disj_K : ∀ r, Disjoint ((Φ r).map '' genusOneModelStage_A3.toThickened.thickening) K :=
    fun r => hVamb_K.mono_left ((hStage_Vband r).trans (fun _ hw => hw.1.1.1.1))
  let b_merid (r : Fin m) : FramedDiskBoundary M K :=
    (Φ r).boundary genusOneBaseBoundaryA3
      (genusOneModelStage_A3.toThickened.bdry_subset.trans (hStage_sub r))
      ((hStage_disj_K r).mono_left (image_mono genusOneModelStage_A3.toThickened.bdry_subset))
  let P₂ (r : Fin m) : SmoothModelSurfaceStage4D (b_merid r) :=
    (Φ r).stage genusOneModelStage_A3 (hStage_sub r) (hStage_disj_K r) (fun _ => rfl)
  -- Build `D_merid r`:
  let U_merid : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 32 ∧ ‖(euc4ToEuc2Prod z).2‖ < 5 / 4}
  have hUmerid_open : IsOpen U_merid :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hMerid_chord : ∀ z ∈ U_merid, affDisc4D 0 (1 / 64) z ∈ chordDomA3 ∧
      torusChordMap (affDisc4D 0 (1 / 64) z) ∈ extTorusDom := fun z hz => by
    have hq_norm : ‖(euc4ToEuc2Prod (affDisc4D 0 (1 / 64) z)).1‖ < 1 / 2 := by
      simp only [affDisc4D, euc4ToEuc2Prod_euc2ProdToEuc4, zero_add, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]; linarith [hz.1]
    have hv_norm : ‖(euc4ToEuc2Prod (affDisc4D 0 (1 / 64) z)).2‖ < 5 / 4 := by
      simpa [affDisc4D, euc4ToEuc2Prod_euc2ProdToEuc4] using hz.2
    have hq0 : |(euc4ToEuc2Prod (affDisc4D 0 (1 / 64) z)).1 0| ≤ 2 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (affDisc4D 0 (1 / 64) z)).1 (0 : Fin 2)).trans hq_norm.le).trans (by norm_num)
    have hq1 : |(euc4ToEuc2Prod (affDisc4D 0 (1 / 64) z)).1 1| ≤ 2 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (affDisc4D 0 (1 / 64) z)).1 (1 : Fin 2)).trans hq_norm.le).trans (by norm_num)
    have hinv := extMul_wide_torus_inv (norm_chordS1 hq0) (norm_chordS1 hq1) (by linarith)
    refine ⟨⟨by simpa [euc4FstCLM] using (show ‖(euc4ToEuc2Prod (affDisc4D 0 (1 / 64) z)).1‖ < 1 by linarith),
      by simpa [euc4SndCLM] using (show ‖(euc4ToEuc2Prod (affDisc4D 0 (1 / 64) z)).2‖ < 3 / 2 by linarith)⟩,
      hinv.1, by
        change ‖torusThickInvV (torusThickMap (chordS1 ((euc4ToEuc2Prod (affDisc4D 0 (1 / 64) z)).1 0))
          (chordS1 ((euc4ToEuc2Prod (affDisc4D 0 (1 / 64) z)).1 1))
          (euc4ToEuc2Prod (affDisc4D 0 (1 / 64) z)).2)‖ < 3 / 2
        rw [hinv.2.2.2]; linarith⟩
  have hHandle_Umerid : handleToEuc4 '' (Set.univ : Set StandardHandle) ⊆ U_merid := by
    rintro _ ⟨p, -, rfl⟩
    exact ⟨by rw [euc4ToEuc2Prod_handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.1.2],
      by rw [euc4ToEuc2Prod_handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.2.2]⟩
  have hMerid_ex : ∀ r : Fin m, ∃ D_m : SmoothCap4D (b_merid r),
      (∀ p : StandardHandle, D_m.disc.framing p =
        (Φ r).map (torusChordMap (affDisc4D 0 (1 / 64) (handleToEuc4 p)))) ∧
      Function.Injective D_m.disc.framing ∧
      Disjoint (D_m.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (P₂ r).toThickened.thickening := fun r => by
    let F_merid : Euc4 → M := (Φ r).map ∘ torusChordMap ∘ affDisc4D 0 (1 / 64)
    have hFmerid_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_merid U_merid :=
      (Φ r).smooth_on.comp ((chordMap_smooth_A3.comp (contDiff_affDisc4D 0 (1 / 64)).contDiffOn
        (fun z hz => (hMerid_chord z hz).1)).contMDiffOn) (fun z hz => hDom_eq r (hMerid_chord z hz).2)
    have hFmerid_bij : ∀ z ∈ U_merid, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_merid z) ∘ F_merid) z) := fun z hz => by
      have hch_at : ContDiffAt ℝ ∞ (torusChordMap ∘ affDisc4D 0 (1 / 64)) z :=
        (chordMap_smooth_A3.contDiffAt (isOpen_chordDomA3.mem_nhds (hMerid_chord z hz).1)).comp z
          (contDiff_affDisc4D 0 (1 / 64)).contDiffAt
      have hch_bij : Function.Bijective (fderiv ℝ (torusChordMap ∘ affDisc4D 0 (1 / 64)) z) := by
        rw [fderiv_comp z ((chordMap_smooth_A3.contDiffAt (isOpen_chordDomA3.mem_nhds (hMerid_chord z hz).1)).differentiableAt (by simp))
          ((contDiff_affDisc4D 0 (1 / 64)).differentiable (by simp) z)]
        exact (chordMap_bijective_fderiv_A3 _ (hMerid_chord z hz).1).comp (affDisc4D_bijective_fderiv 0 (by norm_num) z)
      exact (Φ r).comp_regular hch_at (hDom_eq r (hMerid_chord z hz).2) hch_bij
    have hFmerid_inj : Set.InjOn F_merid U_merid := fun z₁ hz₁ z₂ hz₂ hEq => by
      have h1 := (Φ r).injective (hDom_eq r (hMerid_chord z₁ hz₁).2) (hDom_eq r (hMerid_chord z₂ hz₂).2) hEq
      have h2 := congrArg chord4DInvA3 h1
      rw [chordMap_leftInverse_A3 _ (hMerid_chord z₁ hz₁).1, chordMap_leftInverse_A3 _ (hMerid_chord z₂ hz₂).1] at h2
      have h3 := congrArg (affDisc4DInv 0 (1 / 64)) h2
      rwa [affDisc4D_leftInv 0 (by norm_num), affDisc4D_leftInv 0 (by norm_num)] at h3
    obtain ⟨E_merid, hEmerid_md, hEmerid_ev, hEmerid_eq⟩ :=
      extend_contMDiffOn_standardHandle_to_euc4 hUmerid_open hHandle_Umerid hFmerid_cd
    have hMerid_inj_std : Function.Injective (fun p : StandardHandle => E_merid (handleToEuc4 p)) := fun p₁ p₂ hEq => by
      dsimp only at hEq; rw [hEmerid_eq p₁, hEmerid_eq p₂] at hEq
      exact isEmbedding_handleToEuc4.injective
        (hFmerid_inj (hHandle_Umerid ⟨p₁, mem_univ _, rfl⟩) (hHandle_Umerid ⟨p₂, mem_univ _, rfl⟩) hEq)
    have hOpen_disj : Disjoint ((fun p : StandardHandle => E_merid (handleToEuc4 p)) ''
        {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (P₂ r).toThickened.thickening := by
      rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨z, hz, hEq⟩
      dsimp only at hEq; rw [hEmerid_eq p] at hEq
      have hz_eq : z = torusChordMap (affDisc4D 0 (1 / 64) (handleToEuc4 p)) :=
        (Φ r).injective (hStage_sub r hz) (hDom_eq r (hMerid_chord _ (hHandle_Umerid ⟨p, mem_univ _, rfl⟩)).2) hEq
      have hq_lt : ‖(euc4ToEuc2Prod (affDisc4D 0 (1 / 64) (handleToEuc4 p))).1‖ < 1 / 64 := by
        simp only [affDisc4D, euc4ToEuc2Prod_handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, zero_add,
          norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]
        linarith [mem_ball_zero_iff.mp hp]
      rcases hz with ⟨_, ⟨s, hs, rfl⟩, rfl⟩ | hU
      · have h1 := congrArg chord4DInvA3 hz_eq
        have hs16 : (1 / 16 : ℝ) ≤ ‖(s.1 : Euc2)‖ := by
          simpa [puncturedDiscBase, punctureCenter_one_zero_A3, punctureRadius_one_A3] using hs 0
        have hs_ch : invertBaseA3 (handleToEuc4 s) ∈ chordDomA3 :=
          invertBaseA3_maps ⟨by simpa [handleToEuc4, euc4FstCLM] using (show 1 / 32 < ‖(s.1 : Euc2)‖ by linarith),
            by simpa [handleToEuc4, euc4SndCLM] using (show ‖(s.2 : Euc2)‖ < 3 / 2 by linarith [mem_closedBall_zero_iff.mp s.2.2])⟩
        change chord4DInvA3 (torusChordMap (invertBaseA3 (handleToEuc4 s))) = _ at h1
        rw [chordMap_leftInverse_A3 _ hs_ch,
          chordMap_leftInverse_A3 _ (hMerid_chord _ (hHandle_Umerid ⟨p, mem_univ _, rfl⟩)).1] at h1
        have h2 := congrArg (fun x : Euc4 => ‖euc4FstCLM x‖) h1
        rw [genusOneBaseA3_norm s] at h2
        have hge164 : (1 / 64 : ℝ) ≤ (1 / 64 : ℝ) / ‖(s.1 : Euc2)‖ := by
          rw [le_div_iff₀ (by linarith)]; linarith [mem_closedBall_zero_iff.mp s.1.2]
        change (1 / 64 : ℝ) / ‖(s.1 : Euc2)‖ = ‖(euc4ToEuc2Prod (affDisc4D 0 (1 / 64) (handleToEuc4 p))).1‖ at h2
        linarith
      · rcases mem_iUnion.mp hU with ⟨_, _, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hdist, -⟩, rfl⟩, rfl⟩
        have hinv1 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
          (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
        have hq0 : |(euc4ToEuc2Prod (affDisc4D 0 (1 / 64) (handleToEuc4 p))).1 0| ≤ 2 :=
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (affDisc4D 0 (1 / 64) (handleToEuc4 p))).1 (0 : Fin 2)).trans hq_lt.le).trans (by norm_num)
        have hq1 : |(euc4ToEuc2Prod (affDisc4D 0 (1 / 64) (handleToEuc4 p))).1 1| ≤ 2 :=
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (affDisc4D 0 (1 / 64) (handleToEuc4 p))).1 (1 : Fin 2)).trans hq_lt.le).trans (by norm_num)
        have hinv2 := extMul_wide_torus_inv (norm_chordS1 hq0) (norm_chordS1 hq1)
          (by simpa [affDisc4D, euc4ToEuc2Prod_handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using
            (show ‖(p.2 : Euc2)‖ < 2 by linarith [mem_closedBall_zero_iff.mp p.2.2]))
        change torusThickMap θ.1 φ.1 v.1 = torusChordMap (affDisc4D 0 (1 / 64) (handleToEuc4 p)) at hz_eq
        have hθe : θ.1 = chordS1 ((euc4ToEuc2Prod (affDisc4D 0 (1 / 64) (handleToEuc4 p))).1 0) := by
          rw [← hinv1.1, hz_eq]; exact hinv2.2.1
        have hφe : φ.1 = chordS1 ((euc4ToEuc2Prod (affDisc4D 0 (1 / 64) (handleToEuc4 p))).1 1) := by
          rw [← hinv1.2.1, hz_eq]; exact hinv2.2.2.1
        change (1 / 16 : ℝ) ≤ ‖(θ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc2) - torusBaseE0‖ ^ 2 at hdist
        rw [hθe, hφe, norm_sq_chordS1_sub_e0 hq0, norm_sq_chordS1_sub_e0 hq1, ← euc2_norm_sq_expand] at hdist
        have haff_n : ‖(euc4ToEuc2Prod (affDisc4D 0 (1 / 64) (handleToEuc4 p))).1‖ ≤ 1 / 64 := by
          simp only [affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, zero_add, norm_smul,
            Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]
          linarith only [mem_closedBall_zero_iff.mp p.1.2]
        nlinarith only [hdist, haff_n, norm_nonneg (euc4ToEuc2Prod (affDisc4D 0 (1 / 64) (handleToEuc4 p))).1]
    exact ⟨{
      disc := {
        framing := ⟨fun p => E_merid (handleToEuc4 p), hEmerid_md.continuous.comp isEmbedding_handleToEuc4.continuous⟩
        agrees_boundary := fun p => by
          change E_merid (handleToEuc4 p.1) = _
          rw [hEmerid_eq p.1]
          change (Φ r).map (torusChordMap (affDisc4D 0 (1 / 64) (handleToEuc4 p.1))) =
            (Φ r).map (genusOneBaseBoundaryA3.map p)
          rw [genusOneBaseBoundaryA3_map p]; congr 2
          simp [affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        disjoint_K := hVamb_K.mono_left (by
          rintro _ ⟨p, rfl⟩; change E_merid (handleToEuc4 p) ∈ V_amb; rw [hEmerid_eq p]
          exact (hExt_in_Wband r _ (hMerid_chord _ (hHandle_Umerid ⟨p, mem_univ _, rfl⟩)).2).2.1.1.1.1)
        locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h => hMerid_inj_std h⟩
        extMap := E_merid
        contMDiff_extMap := hEmerid_md
        extMap_eq := fun _ => rfl }
      bij_fderiv := fun p => by
        have hev : (chartAt Euc4 (E_merid (handleToEuc4 p)) ∘ E_merid) =ᶠ[𝓝 (handleToEuc4 p)]
            (chartAt Euc4 (F_merid (handleToEuc4 p)) ∘ F_merid) := by
          filter_upwards [hEmerid_ev (handleToEuc4 p) ⟨p, mem_univ _, rfl⟩] with w hw
          simp only [Function.comp_def, hw, hEmerid_eq p]
        rw [hev.fderiv_eq]; exact hFmerid_bij _ (hHandle_Umerid ⟨p, mem_univ _, rfl⟩)
      open_disj_bdy := hOpen_disj.mono_right (P₂ r).toThickened.bdry_subset },
      hEmerid_eq, hMerid_inj_std, hOpen_disj⟩
  choose D_merid hDm_eq hDm_inj hDm_open_disj using hMerid_ex
  -- Build `K_A r`:
  let Ψ (r : Fin m) : Euc4 → Euc4 := dualCapPullbackShifted4D ε η (θ_shift r) Λ_d
  have hΨ_handle : ∀ (r : Fin m) (p : StandardHandle), ∃ q : StandardHandle,
      Ψ r (handleToEuc4 p) = handleToEuc4 q ∧
      ((p.1 : Euc2) ∈ OpenD2 → (q.1 : Euc2) ∈ OpenD2) ∧
      |(q.2 : Euc2) 0 / 8 - θ_shift r| ≤ η := fun r p => by
    have hw0 : |(p.2 : Euc2) 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
    have hw1 : |(p.2 : Euc2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    set c1 := Real.cos ((p.2 : Euc2) 1 / 8)
    set s1 := Real.sin ((p.2 : Euc2) 1 / 8)
    have hc1_le : |c1| ≤ 1 := Real.abs_cos_le_one _
    have hs1_le : |s1| ≤ 1 := Real.abs_sin_le_one _
    have hsc_pos : 0 < 1 - (ε + η * c1) / Λ_d := by
      have : (ε + η * c1) / Λ_d < 1 / 2 := by
        rw [div_lt_iff₀ hΛd0]; nlinarith only [hεη_Λd, hη0, (abs_le.mp hc1_le).2]
      linarith only [this]
    have hsc_lt1 : 1 - (ε + η * c1) / Λ_d < 1 := by
      have : 0 < (ε + η * c1) / Λ_d := div_pos (by nlinarith only [hη0, hηε, (abs_le.mp hc1_le).1]) hΛd0
      linarith only [this]
    have hu_le : ‖-(1 - (ε + η * c1) / Λ_d) • (p.1 : Euc2)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hsc_pos]
      nlinarith only [hsc_pos, hsc_lt1, mem_closedBall_zero_iff.mp p.1.2, norm_nonneg (p.1 : Euc2)]
    let w' : Euc2 := WithLp.toLp 2 ![-8 * η * s1 + 8 * θ_shift r, (p.2 : Euc2) 0 / 2]
    have hw'_0 : |w' 0| ≤ 1 / 2 := by
      change |-8 * η * s1 + 8 * θ_shift r| ≤ 1 / 2
      have h1 : |-8 * η * s1| ≤ 8 * η := by
        rw [mul_assoc, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_mul, abs_of_pos hη0]
        nlinarith only [hη0, hs1_le]
      have h2 := abs_add_le (-8 * η * s1) (8 * θ_shift r)
      rw [abs_of_pos (by positivity : 0 < 8 * θ_shift r)] at h2
      linarith only [h1, h2, hθ_le_32 r, hη_le_64]
    have hw'_1 : |w' 1| ≤ 1 / 2 := by
      change |(p.2 : Euc2) 0 / 2| ≤ 1 / 2
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hw0]
    have hw'_le : ‖w'‖ ≤ 1 := by
      have hsq : ‖w'‖ ^ 2 ≤ 1 := by
        rw [euc2_norm_sq_expand]
        nlinarith only [hw'_0, hw'_1, sq_abs (w' 0), sq_abs (w' 1), abs_nonneg (w' 0), abs_nonneg (w' 1)]
      nlinarith only [hsq, norm_nonneg w']
    refine ⟨(⟨-(1 - (ε + η * c1) / Λ_d) • (p.1 : Euc2), mem_closedBall_zero_iff.mpr hu_le⟩,
      ⟨w', mem_closedBall_zero_iff.mpr hw'_le⟩), ?_, ?_, ?_⟩
    · rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Ψ r (handleToEuc4 p)),
          ← euc2ProdToEuc4_euc4ToEuc2Prod (handleToEuc4 _)]
      congr 1
      rw [euc4ToEuc2Prod_handleToEuc4]
      apply Prod.ext
      · unfold Ψ dualCapPullbackShifted4D; rw [shiftW04D_fst]
        simp [dualCapPullback4D, c1]
      · unfold Ψ dualCapPullbackShifted4D; rw [shiftW04D_snd]
        ext i; fin_cases i <;> simp [dualCapPullback4D, w', s1]
    · intro hp
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hsc_pos]
      nlinarith only [hsc_pos, hsc_lt1, mem_ball_zero_iff.mp hp, norm_nonneg (p.1 : Euc2)]
    · change |(-8 * η * s1 + 8 * θ_shift r) / 8 - θ_shift r| ≤ η
      rw [show (-8 * η * s1 + 8 * θ_shift r) / 8 - θ_shift r = -(η * s1) by ring,
        abs_neg, abs_mul, abs_of_pos hη0]
      nlinarith only [hη0, hs1_le]
  have hKA_open_disj_same : ∀ r : Fin m, Disjoint
      ((fun p : StandardHandle => D_dual.disc.extMap (Ψ r (handleToEuc4 p))) ''
        {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (P₂ r).toThickened.thickening := by
    intro r; rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨z, hz, hEq⟩
    dsimp only at hEq
    obtain ⟨q, hq_eq, _, _⟩ := hΨ_handle r p
    rw [hq_eq, D_dual.disc.extMap_eq] at hEq
    by_cases hq_col : ‖(q.1 : Euc2)‖ ≤ 1 - δ_d_use
    · exact (hStage_Vband r ⟨z, hz, rfl⟩).1.1.2 ⟨q, hq_col, hEq.symm⟩
    · push Not at hq_col
      have hq_lo : 1 / 2 < ‖(q.1 : Euc2)‖ := by linarith
      have hq_col4 : 1 - δ_d / 4 ≤ ‖(q.1 : Euc2)‖ := by linarith
      have hW_mem : extBasisModel4D (!side) (collarLinMap Λ_d (Ψ r (handleToEuc4 p))) ∈ W_tor := by
        rw [hq_eq]; exact hExtBasis_in_Wtor (!side) hΛd0 hΛd1 q hq_lo (by nlinarith only [hq_col, hΛd0, hδdu_tor])
      rw [hdual_col q hq_col4, ← hq_eq] at hEq
      have hz_dom := genusOneModelStage_A3_subset_extTorusDom hz
      have hW_z := (hExt_in_Wband r z ⟨hz_dom.1, (show ‖torusThickInvV z‖ ≤ 1 from hz_dom.2).trans_lt (by norm_num)⟩).1
      exact dualCapPullbackShifted4D_collar_avoids_extTorus side hε0 hη0 hηε hΛd0 hΛd1 hε2η_Λd hp
        (by change 1 / 2 < ‖(euc4ToEuc2Prod (Ψ r (handleToEuc4 p))).1‖
            rw [hq_eq, euc4ToEuc2Prod_handleToEuc4]; exact hq_lo) hz_dom.1 hz_dom.2
        (hWtor_inj hW_mem hW_z hEq.symm)
  have hKA_disj_diff_ext : ∀ {r₁ r₂ : Fin m}, r₁ ≠ r₂ → ∀ (p : StandardHandle) {z : Euc4},
      z ∈ extTorusDom →
      D_dual.disc.extMap (Ψ r₁ (handleToEuc4 p)) ≠
        S.torusMap j (extTorusMap4D side ε η (θ_shift r₂) z) := by
    intro r₁ r₂ hne p z hz hEq
    obtain ⟨q, hq_eq, _, hq_ang⟩ := hΨ_handle r₁ p
    rw [hq_eq, D_dual.disc.extMap_eq] at hEq
    by_cases hq_col : ‖(q.1 : Euc2)‖ ≤ 1 - δ_d_use
    · exact (hExt_in_Wband r₂ z hz).2.1.1.2 ⟨q, hq_col, hEq⟩
    · push Not at hq_col
      have hq_lo : 1 / 2 < ‖(q.1 : Euc2)‖ := by linarith
      have hq_col4 : 1 - δ_d / 4 ≤ ‖(q.1 : Euc2)‖ := by linarith
      have hW_mem : extBasisModel4D (!side) (collarLinMap Λ_d (handleToEuc4 q)) ∈ W_tor :=
        hExtBasis_in_Wtor (!side) hΛd0 hΛd1 q hq_lo (by nlinarith only [hq_col, hΛd0, hδdu_tor])
      rw [hdual_col q hq_col4] at hEq
      have hmod := hWtor_inj hW_mem (hExt_in_Wband r₂ z hz).1 hEq
      have hw0_le : |(q.2 : Euc2) 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.2.1 0).trans (mem_closedBall_zero_iff.mp q.2.2)
      have hw1_le : |(q.2 : Euc2) 1| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.2.1 1).trans (mem_closedBall_zero_iff.mp q.2.2)
      have hcol_norm : ‖(euc4ToEuc2Prod (collarLinMap Λ_d (handleToEuc4 q))).1‖ =
          1 - Λ_d * (1 - ‖(q.1 : Euc2)‖) := by
        rw [collarLinMap_norm_fst (by simpa [euc4ToEuc2Prod_handleToEuc4] using (show 0 < ‖(q.1 : Euc2)‖ by linarith only [hq_lo]))
          (by simp only [euc4ToEuc2Prod_handleToEuc4]; nlinarith only [hΛd0, hΛd1, hq_lo, mem_closedBall_zero_iff.mp q.1.2])]
        simp [euc4ToEuc2Prod_handleToEuc4]
      have hcol_dom : collarLinMap Λ_d (handleToEuc4 q) ∈ extBasisDom :=
        ⟨by rw [hcol_norm]; nlinarith only [hΛd0, hΛd1, hq_lo, mem_closedBall_zero_iff.mp q.1.2],
         by rw [hcol_norm]; nlinarith only [hΛd0, hΛd1, hq_lo, mem_closedBall_zero_iff.mp q.1.2],
         by rw [collarLinMap_snd, euc4ToEuc2Prod_handleToEuc4]; linarith,
         by rw [collarLinMap_snd, euc4ToEuc2Prod_handleToEuc4]; linarith⟩
      obtain ⟨_, hθd, hφd, _, _⟩ := extBasisModel4D_torusInv (!side) hcol_dom
      have hfix : (if side then torusThickInvPhi (extBasisModel4D (!side) (collarLinMap Λ_d (handleToEuc4 q)))
          else torusThickInvTheta (extBasisModel4D (!side) (collarLinMap Λ_d (handleToEuc4 q)))) =
          rotAngle2D ((q.2 : Euc2) 0 / 8) torusAntiE0 := by
        rw [hθd, hφd, collarLinMap_snd, euc4ToEuc2Prod_handleToEuc4]
        cases side <;> rfl
      have hq_pi : |(q.2 : Euc2) 0 / 8| < Real.pi := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [Real.two_le_pi]
      have ha2 := hExt_ang r₂ hz
      rw [← hmod, hfix, torusUnitAngle_rotAngle2D hq_pi] at ha2
      have htri : |θ_shift r₁ - θ_shift r₂| ≤ |(q.2 : Euc2) 0 / 8 - θ_shift r₁| + |(q.2 : Euc2) 0 / 8 - θ_shift r₂| := by
        have : θ_shift r₁ - θ_shift r₂ = -((q.2 : Euc2) 0 / 8 - θ_shift r₁) + ((q.2 : Euc2) 0 / 8 - θ_shift r₂) := by ring
        rw [this]; exact (abs_add_le _ _).trans (by rw [abs_neg])
      linarith [hθ_sep hne]
  have hΨ_norm_bdy : ∀ (r : Fin m) (p : attachingRegion),
      1 - δ_d / 4 ≤ ‖(euc4ToEuc2Prod (Ψ r (handleToEuc4 p.1))).1‖ := fun r p => by
    unfold Ψ dualCapPullbackShifted4D; rw [shiftW04D_fst]
    have hu1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hc1 : |Real.cos ((p.1.2 : Euc2) 1 / 8)| ≤ 1 := Real.abs_cos_le_one _
    have hsc_pos : 0 < 1 - (ε + η * Real.cos ((p.1.2 : Euc2) 1 / 8)) / Λ_d := by
      have : (ε + η * Real.cos ((p.1.2 : Euc2) 1 / 8)) / Λ_d < 1 / 2 := by
        rw [div_lt_iff₀ hΛd0]; nlinarith only [hεη_Λd, hη0, (abs_le.mp hc1).2]
      linarith only [this]
    simp only [dualCapPullback4D, euc4ToEuc2Prod_handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hsc_pos, hu1, mul_one]
    have : (ε + η * Real.cos ((p.1.2 : Euc2) 1 / 8)) / Λ_d ≤ δ_d / 4 := by
      rw [div_le_iff₀ hΛd0]; nlinarith only [hε_Λdu, hη0, hΛd0, hδdu_pos, hδdu_le, (abs_le.mp hc1).2]
    linarith only [this]
  have hΨ_inj : ∀ r : Fin m, Set.InjOn (Ψ r) {z : Euc4 | |(euc4ToEuc2Prod z).2 1| < 2} :=
    fun r x₁ hx₁ x₂ hx₂ h => by
      have h0 : dualCapPullback4D ε η Λ_d x₁ = dualCapPullback4D ε η Λ_d x₂ := by
        unfold Ψ dualCapPullbackShifted4D shiftW04D at h; exact add_right_cancel h
      have h1 := congrArg (dualCapPullbackInv4D ε η Λ_d) h0
      rwa [dualCapPullback4D_leftInv hε0 hη0 hΛd0 hεη_Λd hx₁,
        dualCapPullback4D_leftInv hε0 hη0 hΛd0 hεη_Λd hx₂] at h1
  let K_A (r : Fin m) : SmoothCap4D ((P₂ r).toThickened.basisA ⟨0, (P₂ r).genus_pos⟩) :=
    { disc :=
        { framing := ⟨fun p => D_dual.disc.extMap (Ψ r (handleToEuc4 p)),
            D_dual.disc.contMDiff_extMap.continuous.comp
              ((contDiff_dualCapPullbackShifted4D ε η (θ_shift r) Λ_d).continuous.comp
                isEmbedding_handleToEuc4.continuous)⟩
          agrees_boundary := fun p => by
            obtain ⟨q, hq_eq, _, _⟩ := hΨ_handle r p.1
            have hq_norm : 1 - δ_d / 4 ≤ ‖(q.1 : Euc2)‖ := by
              have h := hΨ_norm_bdy r p; rwa [hq_eq, euc4ToEuc2Prod_handleToEuc4] at h
            change D_dual.disc.extMap (Ψ r (handleToEuc4 p.1)) =
              (Φ r).map (torusBasisAMap p)
            rw [hq_eq, D_dual.disc.extMap_eq, hdual_col q hq_norm, ← hq_eq]
            exact congrArg (S.torusMap j)
              (dualCapPullbackShifted4D_matches_basisA side hε0 hη0 hΛd0 hΛd1 hεη_Λd p)
          disjoint_K := D_dual.disc.disjoint_K.mono_left (by
            rintro _ ⟨p, rfl⟩
            obtain ⟨q, hq_eq, _, _⟩ := hΨ_handle r p
            exact ⟨q, by change D_dual.disc.framing q = D_dual.disc.extMap (Ψ r (handleToEuc4 p)); rw [hq_eq, D_dual.disc.extMap_eq]⟩)
          locally_injective := fun p => by
            obtain ⟨q, hq_eq, _, _⟩ := hΨ_handle r p
            obtain ⟨U, hU_nhds, hU_inj⟩ := D_dual.disc.locally_injective q
            obtain ⟨V, hVU, hV_open, hqV⟩ := _root_.mem_nhds_iff.mp hU_nhds
            have hcont : Continuous (fun s : StandardHandle => (hΨ_handle r s).choose) := by
              have hEq : (fun s : StandardHandle => handleToEuc4 (hΨ_handle r s).choose) =
                  fun s => Ψ r (handleToEuc4 s) := funext fun s => (hΨ_handle r s).choose_spec.1.symm
              exact isEmbedding_handleToEuc4.continuous_iff.mpr (by
                rw [show (handleToEuc4 ∘ fun s => (hΨ_handle r s).choose) = _ from hEq]
                exact (contDiff_dualCapPullbackShifted4D ε η (θ_shift r) Λ_d).continuous.comp
                  isEmbedding_handleToEuc4.continuous)
            have hq_ch : (hΨ_handle r p).choose = q :=
              isEmbedding_handleToEuc4.injective ((hΨ_handle r p).choose_spec.1.symm.trans hq_eq)
            refine ⟨(fun s => (hΨ_handle r s).choose) ⁻¹' V,
              (hV_open.preimage hcont).mem_nhds (show (hΨ_handle r p).choose ∈ V by rw [hq_ch]; exact hqV),
              fun s₁ hs₁ s₂ hs₂ hEq => ?_⟩
            have hs_eq : (hΨ_handle r s₁).choose = (hΨ_handle r s₂).choose :=
              hU_inj (hVU hs₁) (hVU hs₂) (by
                rw [← D_dual.disc.extMap_eq, ← D_dual.disc.extMap_eq,
                  ← (hΨ_handle r s₁).choose_spec.1, ← (hΨ_handle r s₂).choose_spec.1]; exact hEq)
            have hs_w1 : ∀ s : StandardHandle, |(euc4ToEuc2Prod (handleToEuc4 s)).2 1| < 2 := fun s => by
              rw [euc4ToEuc2Prod_handleToEuc4]
              exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le s.2.1 (1 : Fin 2)).trans
                (mem_closedBall_zero_iff.mp s.2.2)).trans_lt (by norm_num)
            exact isEmbedding_handleToEuc4.injective (hΨ_inj r (hs_w1 s₁) (hs_w1 s₂)
              ((hΨ_handle r s₁).choose_spec.1.trans
                ((congrArg handleToEuc4 hs_eq).trans (hΨ_handle r s₂).choose_spec.1.symm)))
          extMap := D_dual.disc.extMap ∘ Ψ r
          contMDiff_extMap := D_dual.disc.contMDiff_extMap.comp
            (contDiff_dualCapPullbackShifted4D ε η (θ_shift r) Λ_d).contMDiff
          extMap_eq := fun _ => rfl }
      bij_fderiv := fun p => by
        obtain ⟨q, hq_eq, _, _⟩ := hΨ_handle r p
        have hcd1 : DifferentiableAt ℝ
            (chartAt Euc4 (D_dual.disc.extMap (Ψ r (handleToEuc4 p))) ∘ D_dual.disc.extMap)
            (Ψ r (handleToEuc4 p)) :=
          (contMDiffAt_iff_contDiffAt.mp
            ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
              (mem_chart_source Euc4 _)).comp _ D_dual.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
        have hcd2 : DifferentiableAt ℝ (Ψ r) (handleToEuc4 p) :=
          (contDiff_dualCapPullbackShifted4D ε η (θ_shift r) Λ_d).differentiable (by simp) _
        change Function.Bijective
          (fderiv ℝ ((chartAt Euc4 (D_dual.disc.extMap (Ψ r (handleToEuc4 p))) ∘
            D_dual.disc.extMap) ∘ Ψ r) (handleToEuc4 p))
        rw [fderiv_comp (handleToEuc4 p) hcd1 hcd2]
        have hw1 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 1| < 2 := by
          rw [euc4ToEuc2Prod_handleToEuc4]
          exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans
            (mem_closedBall_zero_iff.mp p.2.2)).trans_lt (by norm_num)
        exact (hq_eq ▸ D_dual.bij_fderiv q).comp
          (dualCapPullbackShifted4D_bijective_fderiv hε0 hη0 hΛd0 hεη_Λd hw1)
      open_disj_bdy := (hKA_open_disj_same r).mono_right ((P₂ r).toThickened.basisA_subset _) }
  -- Package all assertions:
  refine ⟨b_merid, P₂, D_merid, K_A, ε, η, θ_shift, fun _ => rfl, hε0, hη0, hηε, hε_le16, hεη_Λd,
    fun r => ⟨hθ_pos r, hθ_le_max r, hθ_le_32 r⟩, hθ_inj, fun _ _ => rfl, ?_, ?_, hDm_inj,
    hDm_open_disj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hKA_open_disj_same, ?_, ?_, ?_, ?_⟩
  · rintro r _ ⟨z, hz, rfl⟩
    have hzd := genusOneModelStage_A3_subset_extTorusDom hz
    exact ⟨(hStage_Vband r ⟨z, hz, rfl⟩).1.1.1.1,
      hPhi_not_S r z ⟨hzd.1, (show ‖torusThickInvV z‖ ≤ 1 from hzd.2).trans_lt (by norm_num)⟩⟩
  · rintro r _ ⟨p, rfl⟩
    rw [hDm_eq r p]
    have hmd := (hMerid_chord _ (hHandle_Umerid ⟨p, mem_univ _, rfl⟩)).2
    exact ⟨(hExt_in_Wband r _ hmd).2.1.1.1.1, hPhi_not_S r _ hmd⟩
  · intro r; rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨u, huEq⟩
    let p_u : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    by_cases hu : ‖(u : Euc2)‖ ≤ 1 - δ_s_use
    · exact (hStage_Vband r ⟨z, hz, rfl⟩).1.1.1.2 ⟨u, hu, huEq⟩
    · push Not at hu
      have hu_lo : 1 / 2 < ‖(u : Euc2)‖ := by linarith
      have hu_col4 : 1 - δ_s / 4 ≤ ‖(u : Euc2)‖ := by linarith
      have hW_u := hExtBasis_in_Wtor side hΛs0 hΛs1 p_u hu_lo (by nlinarith only [hu, hΛs0, hδsu_tor])
      have hdeq : D_self.disc.core u = S.torusMap j (extBasisModel4D side (collarLinMap Λ_s (handleToEuc4 p_u))) :=
        hself_col p_u hu_col4
      rw [hdeq] at huEq
      have hzd := genusOneModelStage_A3_subset_extTorusDom hz
      have hW_z := (hExt_in_Wband r z ⟨hzd.1, (show ‖torusThickInvV z‖ ≤ 1 from hzd.2).trans_lt (by norm_num)⟩).1
      exact extTorusMap4D_shifted_stage_avoids_selfCollar side hε0 hη0 hηε hεhi hΛs0 hΛs1 hu_lo hz
        (hWtor_inj hW_z hW_u huEq.symm)
  · intro r; rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hd
    have hzd := genusOneModelStage_A3_subset_extTorusDom hz
    exact hExt_disj_dualCore r ⟨hzd.1, (show ‖torusThickInvV z‖ ≤ 1 from hzd.2).trans_lt (by norm_num)⟩ hd
  · intro r; rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hd
    rw [hDm_eq r p] at hd
    exact hExt_disj_dualCore r (hMerid_chord _ (hHandle_Umerid ⟨p, mem_univ _, rfl⟩)).2 hd
  · intro r₁ r₂ hne; rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have h1 := genusOneModelStage_A3_subset_extTorusDom hz₁
    have h2 := genusOneModelStage_A3_subset_extTorusDom hz₂
    exact hExt_disj_diff hne
      ⟨h1.1, (show ‖torusThickInvV z₁‖ ≤ 1 from h1.2).trans_lt (by norm_num)⟩
      ⟨h2.1, (show ‖torusThickInvV z₂‖ ≤ 1 from h2.2).trans_lt (by norm_num)⟩ hEq.symm
  · intro r₁ r₂ hne; rw [Set.disjoint_left]; rintro _ ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
    rw [hDm_eq r₁ p₁, hDm_eq r₂ p₂] at hEq
    exact hExt_disj_diff hne
      (hMerid_chord _ (hHandle_Umerid ⟨p₁, mem_univ _, rfl⟩)).2
      (hMerid_chord _ (hHandle_Umerid ⟨p₂, mem_univ _, rfl⟩)).2 hEq.symm
  · intro r₁ r₂ hne; rw [Set.disjoint_left]; rintro _ ⟨p₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    rw [hDm_eq r₁ p₁] at hEq
    have h2 := genusOneModelStage_A3_subset_extTorusDom hz₂
    exact hExt_disj_diff hne
      (hMerid_chord _ (hHandle_Umerid ⟨p₁, mem_univ _, rfl⟩)).2
      ⟨h2.1, (show ‖torusThickInvV z₂‖ ≤ 1 from h2.2).trans_lt (by norm_num)⟩ hEq.symm
  · intro r; rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ ⟨u, huEq⟩
    let p_u : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    let p_q : StandardHandle := (q, ⟨0, mem_closedBall_self zero_le_one⟩)
    obtain ⟨s, hs_eq, _, _⟩ := hΨ_handle r p_u
    have hM_eq : (D_merid r).disc.core q =
        (Φ r).map (torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (q : Euc2), 0))) := by
      change (D_merid r).disc.framing p_q = _; rw [hDm_eq r p_q]
      congr 2; simp [affDisc4D, p_q, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hM_dom : torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (q : Euc2), 0)) ∈ extTorusDom := by
      have h1 := (hMerid_chord _ (hHandle_Umerid ⟨p_q, mem_univ _, rfl⟩)).2
      simpa [affDisc4D, p_q, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h1
    change D_dual.disc.extMap (Ψ r (handleToEuc4 p_u)) = (D_merid r).disc.core q at huEq
    rw [hs_eq, D_dual.disc.extMap_eq, hM_eq] at huEq
    by_cases hs : ‖(s.1 : Euc2)‖ ≤ 1 - δ_d_use
    · exact (hExt_in_Wband r _ hM_dom).2.1.1.2 ⟨s, hs, huEq⟩
    · push Not at hs
      have hs_lo : 1 / 2 < ‖(s.1 : Euc2)‖ := by linarith
      have hs_col4 : 1 - δ_d / 4 ≤ ‖(s.1 : Euc2)‖ := by linarith
      have hW_mem : extBasisModel4D (!side) (collarLinMap Λ_d (Ψ r (handleToEuc4 p_u))) ∈ W_tor := by
        rw [hs_eq]; exact hExtBasis_in_Wtor (!side) hΛd0 hΛd1 s hs_lo (by nlinarith only [hs, hΛd0, hδdu_tor])
      rw [hdual_col s hs_col4, ← hs_eq] at huEq
      exact dualCapPullbackShifted4D_core_collar_avoids_merid side hε0 hη0 hηε hΛd0 hΛd1 hε2η_Λd
        (by change 1 / 2 < ‖(euc4ToEuc2Prod (Ψ r (handleToEuc4 p_u))).1‖
            rw [hs_eq, euc4ToEuc2Prod_handleToEuc4]; exact hs_lo)
        (hWtor_inj hW_mem (hExt_in_Wband r _ hM_dom).1 huEq)
  · rintro r _ ⟨p, rfl⟩
    obtain ⟨q, hq_eq, _, _⟩ := hΨ_handle r p
    exact ⟨q, by change D_dual.disc.framing q = D_dual.disc.extMap (Ψ r (handleToEuc4 p)); rw [hq_eq, D_dual.disc.extMap_eq]⟩
  · rintro r _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq_eq, hq_open, _⟩ := hΨ_handle r p
    exact ⟨q, hq_open hp, by change D_dual.disc.framing q = D_dual.disc.extMap (Ψ r (handleToEuc4 p)); rw [hq_eq, D_dual.disc.extMap_eq]⟩
  · intro r₁ r₂ hne; rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨z, hz, hEq⟩
    have hzd := genusOneModelStage_A3_subset_extTorusDom hz
    exact hKA_disj_diff_ext hne p ⟨hzd.1, (show ‖torusThickInvV z‖ ≤ 1 from hzd.2).trans_lt (by norm_num)⟩ hEq.symm
  · intro r₁ r₂ hne; rw [Set.disjoint_left]; rintro _ ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
    rw [hDm_eq r₂ p₂] at hEq
    exact hKA_disj_diff_ext hne p₁ (hMerid_chord _ (hHandle_Umerid ⟨p₂, mem_univ _, rfl⟩)).2 hEq.symm
  · intro r; funext u
    change D_dual.disc.extMap (Ψ r (euc2ProdToEuc4 (u, 0))) =
      D_dual.disc.extMap (euc2ProdToEuc4 (-(1 - (ε + η) / Λ_d) • u, WithLp.toLp 2 ![8 * θ_shift r, 0]))
    congr 1
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Ψ r (euc2ProdToEuc4 (u, 0)))]
    congr 1; apply Prod.ext
    · unfold Ψ dualCapPullbackShifted4D; rw [shiftW04D_fst]
      simp [dualCapPullback4D]
    · unfold Ψ dualCapPullbackShifted4D; rw [shiftW04D_snd]
      ext i; fin_cases i <;> simp [dualCapPullback4D]
  · have hu_pos : 0 < 1 - ε / Λ_s := by
      have : ε / Λ_s < 1 / 2 := by rw [div_lt_iff₀ hΛs0]; linarith
      linarith
    have hu_lt1 : 1 - ε / Λ_s < 1 := by
      have : 0 < ε / Λ_s := div_pos hε0 hΛs0; linarith
    have hu_col : 1 - δ_s_use < 1 - ε / Λ_s := by
      have : ε / Λ_s < δ_s_use := by rw [div_lt_iff₀ hΛs0]; linarith
      linarith
    let u_hit (r : Fin m) : ClosedD2 :=
      ⟨(1 - ε / Λ_s) • rotAngle2D (θ_shift r) torusAntiE0,
        mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hu_pos, norm_rotAngle2D, norm_torusAntiE0, mul_one]
          exact hu_lt1.le)⟩
    have huh_norm : ∀ r, ‖(u_hit r : Euc2)‖ = 1 - ε / Λ_s := fun r => by
      change ‖(1 - ε / Λ_s) • rotAngle2D (θ_shift r) torusAntiE0‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hu_pos, norm_rotAngle2D, norm_torusAntiE0, mul_one]
    have huh_inj : Function.Injective u_hit := fun r₁ r₂ hEq => by
      have hv := congrArg Subtype.val hEq
      change (1 - ε / Λ_s) • rotAngle2D (θ_shift r₁) torusAntiE0 =
        (1 - ε / Λ_s) • rotAngle2D (θ_shift r₂) torusAntiE0 at hv
      have hr := smul_right_injective Euc2 hu_pos.ne' hv
      have htu := congrArg torusUnitAngle hr
      rw [torusUnitAngle_rotAngle2D (by rw [abs_of_pos (hθ_pos r₁)]; linarith [hθ_le_32 r₁, Real.two_le_pi]),
        torusUnitAngle_rotAngle2D (by rw [abs_of_pos (hθ_pos r₂)]; linarith [hθ_le_32 r₂, Real.two_le_pi])] at htu
      exact hθ_inj htu
    refine ⟨u_hit, huh_inj, fun r => ?_⟩
    have hModHit := extMerid_shifted_unique_transverse_self side (θ_shift := θ_shift r)
      hε0 hη0 hηε hεhi hΛs0 hΛs1 hεΛs
    have hHit_iff : ∀ u q : ClosedD2, D_self.disc.core u = (D_merid r).disc.core q ↔
        u = u_hit r ∧ q = ⟨0, mem_closedBall_self zero_le_one⟩ := by
      intro u q
      let p_u : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      let p_q : StandardHandle := (q, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hM_eq : (D_merid r).disc.core q =
          (Φ r).map (torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (q : Euc2), 0))) := by
        change (D_merid r).disc.framing p_q = _; rw [hDm_eq r p_q]
        congr 2; simp [affDisc4D, p_q, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hM_dom : torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (q : Euc2), 0)) ∈ extTorusDom := by
        have h1 := (hMerid_chord _ (hHandle_Umerid ⟨p_q, mem_univ _, rfl⟩)).2
        simpa [affDisc4D, p_q, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h1
      constructor
      · intro hEq
        by_cases hu : ‖(u : Euc2)‖ ≤ 1 - δ_s_use
        · exfalso; rw [hM_eq] at hEq
          exact (hExt_in_Wband r _ hM_dom).2.1.1.1.2 ⟨u, hu, hEq⟩
        · push Not at hu
          have hu_lo : 1 / 2 < ‖(u : Euc2)‖ := by linarith
          have hu_col4 : 1 - δ_s / 4 ≤ ‖(u : Euc2)‖ := by linarith
          have hW_mem := hExtBasis_in_Wtor side hΛs0 hΛs1 p_u hu_lo (by nlinarith only [hu, hΛs0, hδsu_tor])
          have hself_eq : D_self.disc.core u =
              S.torusMap j (extBasisModel4D side (collarLinMap Λ_s (handleToEuc4 p_u))) :=
            hself_col p_u hu_col4
          rw [hself_eq, hM_eq] at hEq
          have ⟨hu', hq'⟩ := (hModHit.1 u q hu_lo).mp
            (by simpa [p_u, handleToEuc4] using hWtor_inj hW_mem (hExt_in_Wband r _ hM_dom).1 hEq)
          exact ⟨Subtype.ext hu', Subtype.ext hq'⟩
      · rintro ⟨rfl, rfl⟩
        have hu_lo : 1 / 2 < ‖(u_hit r : Euc2)‖ := by rw [huh_norm r]; linarith
        have hu_col4 : 1 - δ_s / 4 ≤ ‖(u_hit r : Euc2)‖ := by rw [huh_norm r]; linarith
        have hself_eq : D_self.disc.core (u_hit r) =
            S.torusMap j (extBasisModel4D side (collarLinMap Λ_s
              (handleToEuc4 (u_hit r, ⟨0, mem_closedBall_self zero_le_one⟩)))) :=
          hself_col (u_hit r, ⟨0, mem_closedBall_self zero_le_one⟩) hu_col4
        rw [hself_eq, hM_eq]
        exact congrArg (S.torusMap j)
          ((hModHit.1 (u_hit r) ⟨0, mem_closedBall_self zero_le_one⟩ hu_lo).mpr ⟨rfl, rfl⟩)
    have hHit_tr : IsManifoldTransverseAt 4 (discCoreMap4D D_self.disc)
        (discCoreMap4D (D_merid r).disc) (u_hit r).1 0 := by
      let f_self : Euc2 → Euc4 := fun u => extBasisModel4D side (collarLinMap Λ_s (euc2ProdToEuc4 (u, 0)))
      let f_merid : Euc2 → Euc4 := fun q =>
        extTorusMap4D side ε η (θ_shift r) (torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • q, 0)))
      have hself_ev : discCoreMap4D D_self.disc =ᶠ[𝓝 (u_hit r).1] (S.torusMap j ∘ f_self) := by
        have hO : IsOpen {u : Euc2 | 1 - δ_s / 4 < ‖u‖ ∧ ‖u‖ < 1} :=
          (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
        filter_upwards [hO.mem_nhds ⟨by rw [huh_norm r]; linarith, by rw [huh_norm r]; exact hu_lt1⟩] with u hu
        let pu : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu.2.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        change D_self.disc.extMap (handleToEuc4 pu) = S.torusMap j (f_self u)
        rw [D_self.disc.extMap_eq, hself_col pu hu.1.le]; rfl
      have hmerid_ev : discCoreMap4D (D_merid r).disc =ᶠ[𝓝 (0 : Euc2)] (S.torusMap j ∘ f_merid) := by
        filter_upwards [Metric.ball_mem_nhds (0 : Euc2) zero_lt_one] with q hq
        let pq : StandardHandle := (⟨q, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hq).le⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩)
        change (D_merid r).disc.extMap (handleToEuc4 pq) = S.torusMap j (f_merid q)
        rw [(D_merid r).disc.extMap_eq, hDm_eq r pq]
        change S.torusMap j (extTorusMap4D side ε η (θ_shift r)
          (torusChordMap (affDisc4D 0 (1 / 64) (handleToEuc4 pq)))) = _
        congr 3; simp only [affDisc4D, pq, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, zero_add]
      intro _
      set y0 := discCoreMap4D D_self.disc (u_hit r).1
      set e := chartAt Euc4 y0
      have hy0_eq : y0 = S.torusMap j (f_self (u_hit r).1) := hself_ev.self_of_nhds
      have hy0_mem : f_self (u_hit r).1 ∈ S.torusOpenDom j :=
        hWtor_dom (hExtBasis_in_Wtor side hΛs0 hΛs1 (u_hit r, ⟨0, mem_closedBall_self zero_le_one⟩)
          (by rw [huh_norm r]; linarith only [hu_col, hδsu_le, hδs8])
          (by rw [huh_norm r]; nlinarith only [hu_col, hΛs0, hδsu_tor]))
      have hTcd : ContDiffAt ℝ ∞ (e ∘ S.torusMap j) (f_self (u_hit r).1) :=
        contMDiffAt_iff_contDiffAt.mp
          ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
            (by rw [← hy0_eq]; exact mem_chart_source Euc4 y0)).comp _
            ((S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hy0_mem)))
      have hTbij : Function.Bijective (fderiv ℝ (e ∘ S.torusMap j) (f_self (u_hit r).1)) := by
        simpa [e, hy0_eq] using S.bij_fderiv_torusMap j (f_self (u_hit r).1) hy0_mem
      have hfs_diff : DifferentiableAt ℝ f_self (u_hit r).1 := by
        have hcol_norm : ‖(euc4ToEuc2Prod (collarLinMap Λ_s (euc2ProdToEuc4 ((u_hit r).1, 0)))).1‖ = 1 - ε := by
          rw [collarLinMap_norm_fst (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4, huh_norm r] using hu_pos)
            (by simp only [euc4ToEuc2Prod_euc2ProdToEuc4, huh_norm r]; field_simp [hΛs0.ne']; linarith)]
          simp only [euc4ToEuc2Prod_euc2ProdToEuc4, huh_norm r]; field_simp [hΛs0.ne']; ring
        have hcol_dom : collarLinMap Λ_s (euc2ProdToEuc4 ((u_hit r).1, 0)) ∈ extBasisDom :=
          ⟨by rw [hcol_norm]; linarith, by rw [hcol_norm]; linarith,
           by rw [collarLinMap_snd]; simp, by rw [collarLinMap_snd]; simp⟩
        let L0 : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ Euc2).prod 0)
        exact (((contDiffOn_extBasisModel4D side).contDiffAt (isOpen_extBasisDom.mem_nhds hcol_dom)).comp
          (u_hit r).1 (((collarLinMap_contDiffOn Λ_s).contDiffAt
            ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds
              (by change 0 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((u_hit r).1, 0))).1‖
                  rw [euc4ToEuc2Prod_euc2ProdToEuc4, huh_norm r]; exact hu_pos))).comp
            (u_hit r).1 L0.contDiff.contDiffAt)).differentiableAt (by simp)
      have hfm_diff : DifferentiableAt ℝ f_merid 0 := by
        have haff : ContDiff ℝ ∞ (fun q : Euc2 => euc2ProdToEuc4 ((1 / 64 : ℝ) • q, 0)) :=
          euc2ProdToEuc4CLM.contDiff.comp ((((1 / 64 : ℝ) • ContinuousLinearMap.id ℝ Euc2).contDiff).prodMk contDiff_const)
        have hch_at : ContDiffAt ℝ ∞ (fun q : Euc2 => torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • q, 0))) 0 :=
          (chordMap_smooth_A3.contDiffAt (isOpen_chordDomA3.mem_nhds
            (by simp [chordDomA3, euc4FstCLM, euc4SndCLM]))).comp 0 haff.contDiffAt
        have hch0 : torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (0 : Euc2), 0)) ∈ extTorusDom := by
          have h1 := (hMerid_chord _ (hHandle_Umerid ⟨(⟨0, mem_closedBall_self zero_le_one⟩,
            ⟨0, mem_closedBall_self zero_le_one⟩), mem_univ _, rfl⟩)).2
          simpa [affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h1
        exact (((contDiffOn_extTorusMap4D side ε η (θ_shift r)).contDiffAt
          (isOpen_extTorusDom.mem_nhds hch0)).comp 0 hch_at).differentiableAt (by simp)
      have hfm_eq : f_merid 0 = f_self (u_hit r).1 :=
        ((hModHit.1 (u_hit r) ⟨0, mem_closedBall_self zero_le_one⟩
          (by rw [huh_norm r]; linarith)).mpr ⟨rfl, rfl⟩).symm
      have hfd1 : fderiv ℝ (e ∘ discCoreMap4D D_self.disc) (u_hit r).1 =
          (fderiv ℝ (e ∘ S.torusMap j) (f_self (u_hit r).1)).comp (fderiv ℝ f_self (u_hit r).1) := by
        rw [(hself_ev.fun_comp e).fderiv_eq]
        exact fderiv_comp (u_hit r).1 (hTcd.differentiableAt (by simp)) hfs_diff
      have hfd2 : fderiv ℝ (e ∘ discCoreMap4D (D_merid r).disc) 0 =
          (fderiv ℝ (e ∘ S.torusMap j) (f_self (u_hit r).1)).comp (fderiv ℝ f_merid 0) := by
        rw [(hmerid_ev.fun_comp e).fderiv_eq]
        have h := fderiv_comp (0 : Euc2) (hfm_eq.symm ▸ hTcd.differentiableAt (by simp)) hfm_diff
        rwa [hfm_eq] at h
      change LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D D_self.disc) (u_hit r).1).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D (D_merid r).disc) 0).toLinearMap = ⊤
      rw [eq_top_iff]; intro v _
      obtain ⟨w, hw⟩ := hTbij.2 v
      have hwm : w ∈ LinearMap.range (fderiv ℝ f_self (u_hit r).1).toLinearMap ⊔
          LinearMap.range (fderiv ℝ f_merid 0).toLinearMap := by rw [hModHit.2]; trivial
      rcases Submodule.mem_sup.mp hwm with ⟨_, ⟨a, rfl⟩, _, ⟨b', rfl⟩, rfl⟩
      rw [← hw, map_add]
      exact Submodule.add_mem_sup ⟨a, by simp [hfd1]⟩ ⟨b', by simp [hfd2]⟩
    refine ⟨by rw [mem_ball_zero_iff, huh_norm r]; exact hu_lt1, hHit_iff, hHit_tr, fun orient => ?_⟩
    have hcore_eq : discCoreMap4D D_self.disc (u_hit r).1 = discCoreMap4D (D_merid r).disc 0 := by
      have hs : discCoreMap4D D_self.disc (u_hit r).1 = D_self.disc.core (u_hit r) :=
        D_self.disc.extMap_eq (u_hit r, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hm : discCoreMap4D (D_merid r).disc 0 = (D_merid r).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ :=
        (D_merid r).disc.extMap_eq (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [hs, hm]
      exact (hHit_iff (u_hit r) ⟨0, mem_closedBall_self zero_le_one⟩).mpr ⟨rfl, rfl⟩
    rcases manifoldTransverseSign4D_eq_pm_one orient hcore_eq hHit_tr with h1 | h2
    · simp [h1]
    · simp [h2]

end MultiExteriorTorus

/-! ## Part 3 — Parallel Balanced Shifted Exterior Dual Contractions -/

section ParallelShiftedContractions

private lemma extMul_scale_offset_props
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} {b b_d : FramedDiskBoundary M K}
    (D_dual : SmoothCap4D b_d) (K_A : SmoothCap4D b)
    {c₀ : ℝ} (hc0_neg : c₀ < 0) (hc0_gt : -1 < c₀)
    {w : Euc2} (hw_lt1 : ‖w‖ ≤ 1)
    (hMap : discCoreMap4D K_A.disc = fun u => discOffsetCore4D D_dual.disc w (c₀ • u))
    (hOff_sign : ∀ x y : ClosedD2, x ≠ y →
      discOffsetCore4D D_dual.disc w x.1 = discOffsetCore4D D_dual.disc w y.1 →
      manifoldTransverseSign4D orient (discOffsetCore4D D_dual.disc w)
        (discOffsetCore4D D_dual.disc w) x.1 y.1 ≠ 0)
    (hOff_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      discOffsetCore4D D_dual.disc w p.1.1 = discOffsetCore4D D_dual.disc w p.2.1}.Finite)
    (hOff_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      discOffsetCore4D D_dual.disc w x.1 = discOffsetCore4D D_dual.disc w y.1 →
      discOffsetCore4D D_dual.disc w x.1 ≠ discOffsetCore4D D_dual.disc w z.1) :
    (∀ x y : ClosedD2, x ≠ y → K_A.disc.core x = K_A.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D K_A.disc) (discCoreMap4D K_A.disc) x.1 y.1 ≠ 0) ∧
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ K_A.disc.core p.1 = K_A.disc.core p.2}.Finite ∧
    (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      K_A.disc.core x = K_A.disc.core y → K_A.disc.core x ≠ K_A.disc.core z) := by
  let _ := hw_lt1
  let hScale : ClosedD2 → ClosedD2 := fun u =>
    ⟨c₀ • u.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_neg hc0_neg]
      nlinarith [mem_closedBall_zero_iff.mp u.2, norm_nonneg (u : Euc2)])⟩
  have hhInj : Function.Injective hScale := fun a b' h =>
    Subtype.ext (smul_right_injective Euc2 hc0_neg.ne (congrArg Subtype.val h))
  have hCore : ∀ u : ClosedD2, K_A.disc.core u = discOffsetCore4D D_dual.disc w (hScale u).1 := fun u => by
    change K_A.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [← K_A.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)]
    exact congrFun hMap u.1
  let Lc : Euc2 →L[ℝ] Euc2 := c₀ • ContinuousLinearMap.id ℝ Euc2
  have hdet_pos : ∀ u : Euc2, 0 < LinearMap.det (fderiv ℝ (fun x : Euc2 => c₀ • x) u).toLinearMap := fun u => by
    change 0 < LinearMap.det (fderiv ℝ (⇑Lc) u).toLinearMap
    rw [Lc.fderiv]
    change 0 < LinearMap.det (c₀ • LinearMap.id (R := ℝ) (M := Euc2))
    rw [LinearMap.det_smul, Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
      Fintype.card_fin, LinearMap.det_id, mul_one]
    exact sq_pos_of_ne_zero hc0_neg.ne
  refine ⟨fun x y hxy hEq => ?_, ?_, fun x y z hxy hxz hyz h1 h2 => ?_⟩
  · have hD_eq : discOffsetCore4D D_dual.disc w (hScale x).1 = discOffsetCore4D D_dual.disc w (hScale y).1 := by
      rwa [← hCore x, ← hCore y]
    have hD_nz := hOff_sign (hScale x) (hScale y) (fun h => hxy (hhInj h)) hD_eq
    have hOff_diff : ∀ u : Euc2, discOffsetCore4D D_dual.disc w u = discOffsetCore4D D_dual.disc w (c₀ • x.1) →
        DifferentiableAt ℝ (chartAt Euc4 (discOffsetCore4D D_dual.disc w (c₀ • x.1)) ∘
          discOffsetCore4D D_dual.disc w) u := fun u hu => by
      have he : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (discOffsetCore4D D_dual.disc w (c₀ • x.1)))
          (discOffsetCore4D D_dual.disc w u) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
          (by rw [hu]; exact mem_chart_source Euc4 _)
      have hc : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discOffsetCore4D D_dual.disc w) u :=
        D_dual.disc.contMDiff_extMap.contMDiffAt.comp u
          (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp (he.comp u hc)).differentiableAt (by simp)
    rw [show discCoreMap4D K_A.disc = discOffsetCore4D D_dual.disc w ∘ (fun u : Euc2 => c₀ • u) from hMap]
    have h1 := manifoldTransverseSign4D_comp_diffeo_right orient
      (α := discOffsetCore4D D_dual.disc w ∘ fun u => c₀ • u)
      (β := discOffsetCore4D D_dual.disc w) (h := fun u => c₀ • u) (x := x.1) (y := y.1)
      (hOff_diff (c₀ • y.1) hD_eq.symm) Lc.differentiableAt (hdet_pos y.1).ne'
    rw [h1, ite_eq_left (hdet_pos y.1), one_mul]
    rw [← manifoldTransverseSign4D_symm orient
      (discOffsetCore4D D_dual.disc w ∘ fun u => c₀ • u)
      (discOffsetCore4D D_dual.disc w) x.1 (c₀ • y.1) hD_eq]
    have h2 := manifoldTransverseSign4D_comp_diffeo_right orient
      (α := discOffsetCore4D D_dual.disc w) (β := discOffsetCore4D D_dual.disc w)
      (h := fun u => c₀ • u) (x := c₀ • y.1) (y := x.1)
      (by
        have hq : discOffsetCore4D D_dual.disc w (c₀ • y.1) = discOffsetCore4D D_dual.disc w (c₀ • x.1) := hD_eq.symm
        rw [hq]; exact hOff_diff (c₀ • x.1) rfl)
      Lc.differentiableAt (hdet_pos x.1).ne'
    rw [h2, ite_eq_left (hdet_pos x.1), one_mul,
      manifoldTransverseSign4D_symm orient (discOffsetCore4D D_dual.disc w)
        (discOffsetCore4D D_dual.disc w) (c₀ • x.1) (c₀ • y.1) hD_eq]
    exact hD_nz
  · refine (hOff_fin.preimage (f := fun p : ClosedD2 × ClosedD2 => (hScale p.1, hScale p.2))
      (fun a _ b' _ h => Prod.ext (hhInj (congrArg Prod.fst h)) (hhInj (congrArg Prod.snd h)))).subset ?_
    rintro ⟨x, y⟩ ⟨hxy, hEq⟩
    exact ⟨fun h => hxy (hhInj h), by rwa [← hCore x, ← hCore y]⟩
  · rw [hCore x, hCore y] at h1; rw [hCore x, hCore z] at h2
    exact hOff_nt (hScale x) (hScale y) (hScale z)
      (fun h => hxy (hhInj h)) (fun h => hxz (hhInj h)) (fun h => hyz (hhInj h)) h1 h2

private lemma extMul_disjoint_compact_open_rooms
    {M : Type} [MetricSpace M] {m : ℕ}
    (C : Fin m → Set M) (hC_cpt : ∀ r, IsCompact (C r))
    (hC_pw : Pairwise (fun r₁ r₂ => Disjoint (C r₁) (C r₂)))
    (V : Set M) (hV_open : IsOpen V) (hC_sub : ∀ r, C r ⊆ V) :
    ∃ U : Fin m → Set M,
      (∀ r, IsOpen (U r)) ∧
      (∀ r, C r ⊆ U r) ∧
      (∀ r, U r ⊆ V) ∧
      Pairwise (fun r₁ r₂ => Disjoint (U r₁) (U r₂)) := by
  classical
  cases m with
  | zero => exact ⟨fun r => r.elim0, fun r => r.elim0, fun r => r.elim0, fun r => r.elim0, fun r => r.elim0⟩
  | succ n =>
    have hδ : ∀ r : Fin (n + 1), ∃ δ > 0,
        Metric.thickening δ (C r) ⊆ V ∩ (⋃ s : {s : Fin (n + 1) // s ≠ r}, C s.1)ᶜ := fun r => by
      have hcl : IsClosed (⋃ s : {s : Fin (n + 1) // s ≠ r}, C s.1) :=
        isClosed_iUnion_of_finite fun s => (hC_cpt s.1).isClosed
      refine (hC_cpt r).exists_thickening_subset_open (hV_open.inter hcl.isOpen_compl) fun x hx => ⟨hC_sub r hx, ?_⟩
      intro hu; rcases mem_iUnion.mp hu with ⟨⟨s, hne⟩, hs⟩
      exact Set.disjoint_left.mp (hC_pw hne) hs hx
    choose δ hδ_pos hδ_sub using hδ
    let sδ : Finset ℝ := Finset.univ.image δ
    let δ₀ : ℝ := sδ.min' ((Finset.univ_nonempty_iff.mpr ⟨0⟩).image δ)
    have hδ0_pos : 0 < δ₀ := by
      dsimp only [δ₀]; rw [Finset.lt_min'_iff]; intro v hv
      rcases Finset.mem_image.mp hv with ⟨r, -, rfl⟩; exact hδ_pos r
    have hδ0_le : ∀ r, δ₀ ≤ δ r := fun r =>
      Finset.min'_le sδ _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
    refine ⟨fun r => Metric.thickening (δ₀ / 2) (C r), fun _ => Metric.isOpen_thickening,
      fun r => Metric.self_subset_thickening (half_pos hδ0_pos) _,
      fun r => (Metric.thickening_mono (by linarith [hδ0_pos, hδ0_le r]) _).trans ((hδ_sub r).trans inter_subset_left),
      fun r₁ r₂ hne => ?_⟩
    dsimp only; rw [Set.disjoint_left]; intro x hx1 hx2
    rcases Metric.mem_thickening_iff.mp hx1 with ⟨a, ha, hda⟩
    rcases Metric.mem_thickening_iff.mp hx2 with ⟨b, hb, hdb⟩
    have hab : dist b a < δ r₁ := by
      calc dist b a ≤ dist b x + dist x a := dist_triangle b x a
        _ = dist x b + dist x a := by rw [dist_comm b x]
        _ < δ₀ / 2 + δ₀ / 2 := add_lt_add hdb hda
        _ = δ₀ := by ring
        _ ≤ δ r₁ := hδ0_le r₁
    exact (hδ_sub r₁ (Metric.mem_thickening_iff.mpr ⟨a, ha, hab⟩)).2
      (mem_iUnion.mpr ⟨⟨r₂, hne.symm⟩, hb⟩)

private lemma extMul_thin_cap_avoid_closed
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (A : Set M) (hA_cl : IsClosed A)
    (hCore : Disjoint (range C.disc.core) A)
    (hBdy : Disjoint (range b.map) A) :
    ∃ D : SmoothCap4D b,
      range D.disc.framing ⊆ range C.disc.framing ∧
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ u : ClosedD2, D.disc.core u = C.disc.core u) ∧
      discCoreMap4D D.disc = discCoreMap4D C.disc ∧
      Disjoint (range D.disc.framing) A := by
  obtain ⟨D, hD_sub_open, hD_rng, hD_open, hD_coreMap, hD_coreEq, _⟩ :=
    C.exists_thinning_into_open hA_cl.isOpen_compl
      (union_subset (fun _ hx ha => Set.disjoint_left.mp hCore hx ha)
        (fun _ hx ha => Set.disjoint_left.mp hBdy hx ha))
  exact ⟨D, hD_rng, hD_open, hD_coreEq, hD_coreMap, disjoint_compl_left.mono_left hD_sub_open⟩

private lemma extMul_torus_disj_bdy
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (P : SmoothModelSurfaceStage4D b) (j : Fin P.toThickened.genus) :
    Disjoint (P.torusMap j '' modelPuncturedTorus4D) (range b.map) := by
  rw [Set.disjoint_left]; rintro _ hT ⟨q, rfl⟩
  have hqp : q.1 ∈ puncturedDiscBase P.toThickened.genus P.genus_pos := fun j' => by
    by_contra hlt; push Not at hlt
    linarith [punctureBall_norm_lt_quarter P.genus_pos j' hlt.le, mem_sphere_zero_iff_norm.mp q.2]
  have hmem : b.map q ∈ P.baseMap '' (handleToEuc4 '' punctureSeam P.toThickened.genus j) := by
    rw [← P.base_inter_torus j]
    exact ⟨⟨handleToEuc4 q.1, ⟨q.1, hqp, rfl⟩, P.agrees_b q⟩, hT⟩
  rcases hmem with ⟨_, ⟨p, hp, rfl⟩, hEq⟩
  rw [← P.agrees_b q] at hEq
  have hEqE := P.injOn_base ⟨p, punctureSeam_subset_puncturedDiscBase P.genus_pos j hp, rfl⟩
    ⟨q.1, hqp, rfl⟩ hEq
  have huEq : (p.1 : Euc2) = q.1.1 :=
    congrArg (fun p0 : StandardHandle => (p0.1 : Euc2)) (isEmbedding_handleToEuc4.injective hEqE)
  linarith [punctureBall_norm_lt_quarter P.genus_pos j (le_of_eq hp),
    huEq ▸ mem_sphere_zero_iff_norm.mp q.2]

private lemma extMul_dual_core_avoid_closed
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : SmoothCap4D b) {A : Set M} (hA_cl : IsClosed A)
    (hDisj : Disjoint (range D.disc.core) A) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (u : ClosedD2) (w : Euc2), ‖w‖ ≤ ρ →
      discOffsetCore4D D.disc w u.1 ∉ A := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f : ClosedD2 × Euc2 → M := fun p => discOffsetCore4D D.disc p.2 p.1.1
  have hf : Continuous f :=
    D.disc.contMDiff_extMap.continuous.comp
      (contDiff_euc2ProdToEuc4.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  have hK : IsCompact (Set.univ ×ˢ ({(0 : Euc2)} : Set Euc2) : Set (ClosedD2 × Euc2)) :=
    isCompact_univ.prod isCompact_singleton
  have hsub : (Set.univ ×ˢ ({(0 : Euc2)} : Set Euc2) : Set (ClosedD2 × Euc2)) ⊆ f ⁻¹' Aᶜ := by
    rintro ⟨u, w⟩ ⟨-, rfl⟩ ha
    change D.disc.extMap (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ A at ha
    rw [D.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)] at ha
    exact Set.disjoint_left.mp hDisj ⟨u, rfl⟩ ha
  obtain ⟨δ, hδ0, hδ_sub⟩ := hK.exists_thickening_subset_open (hA_cl.isOpen_compl.preimage hf) hsub
  refine ⟨δ / 2, half_pos hδ0, fun u w hw => ?_⟩
  change (u, w) ∈ f ⁻¹' Aᶜ
  apply hδ_sub
  rw [Metric.mem_thickening_iff]
  refine ⟨(u, 0), ⟨trivial, rfl⟩, ?_⟩
  rw [Prod.dist_eq, dist_self, dist_zero_right]
  exact max_lt hδ0 (by linarith)

set_option maxHeartbeats 2800000 in
/-- **Parallel Balanced Clean Exterior Dual Contractions for an Embedded Dual Cap
(`exists_m_disjoint_clean_dual_contractions_of_emb_dual_ST`)**:
When `D_dual.disc.core` is injective (embedded dual!) and disjoint from `range D_self.disc.core`,
produces `m : ℕ` **simultaneously pairwise full-frame disjoint**, algebraically balanced
(`discSelfInterSignSum orient (D_contr r).disc = 0`), self-transverse, finite, triple-free
exterior dual contractions `(b_merid r, D_merid r, D_contr r)` strictly inside
`(V_amb \ S.toThickened.thickening) ∪ range D_dual.disc.framing`, such that:
- `D_merid r` are globally injective, pairwise full-frame disjoint, hit `D_self.disc.core`
  uniquely & transversely at `m` distinct points `u_hit r` with `|sign| = 1`, and avoid
  `range D_dual.disc.core`;
- `D_contr r` are **pairwise full-frame disjoint** across `r ≠ r'`, open-interior disjoint from
  `D_merid r`, full-frame disjoint from `D_merid r'` (`r' ≠ r`), and **100% full-frame disjoint
  from `range D_self.disc.core ∪ range D_dual.disc.core`**;
- `V_seam r` are pairwise-disjoint open neighborhoods of `range (b_merid r).map` inside
  `(V_amb \ S.toThickened.thickening) \ (range D_self.disc.core ∪ range D_dual.disc.core)`. -/
theorem exists_m_disjoint_clean_dual_contractions_of_emb_dual_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) (side : Bool)
    {b_self b_dual : FramedDiskBoundary M K}
    (D_self : SmoothCap4D b_self) (D_dual : SmoothCap4D b_dual)
    {δ_s Λ_s δ_d Λ_d : ℝ}
    (hδs0 : 0 < δ_s) (hδs8 : δ_s ≤ 1 / 8) (hΛs0 : 0 < Λ_s) (hΛs1 : Λ_s ≤ 1 / 2)
    (hδd0 : 0 < δ_d) (hδd8 : δ_d ≤ 1 / 8) (hΛd0 : 0 < Λ_d) (hΛd1 : Λ_d ≤ 1 / 2)
    (hself_col : ∀ p : StandardHandle, 1 - δ_s / 4 ≤ ‖(p.1 : Euc2)‖ →
      D_self.disc.framing p = S.torusMap j (extBasisModel4D side (collarLinMap Λ_s (handleToEuc4 p))))
    (hdual_col : ∀ p : StandardHandle, 1 - δ_d / 4 ≤ ‖(p.1 : Euc2)‖ →
      D_dual.disc.framing p = S.torusMap j (extBasisModel4D (!side) (collarLinMap Λ_d (handleToEuc4 p))))
    (hself_disj : Disjoint (D_self.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (hdual_disj : Disjoint (D_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (hDual_emb : Function.Injective D_dual.disc.core)
    (hSelf_disj_dualCore : Disjoint (range D_self.disc.core) (range D_dual.disc.core))
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K)
    (m : ℕ) :
    ∃ (b_merid : Fin m → FramedDiskBoundary M K)
      (D_merid : ∀ r : Fin m, SmoothCap4D (b_merid r))
      (D_contr : ∀ r : Fin m, SmoothCap4D (b_merid r))
      (V_seam : Fin m → Set M)
      (u_hit : Fin m → ClosedD2),
      (∀ r, range (D_merid r).disc.framing ⊆ V_amb \ S.toThickened.thickening) ∧
      (∀ r, range (D_contr r).disc.framing ⊆ (V_amb \ S.toThickened.thickening) ∪ range D_dual.disc.framing) ∧
      (∀ r, (D_contr r).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (V_amb \ S.toThickened.thickening) ∪
          D_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      (∀ r, Disjoint (range (D_contr r).disc.framing) S.toThickened.thickening) ∧
      (∀ r, Function.Injective (D_merid r).disc.framing) ∧
      Pairwise (fun r₁ r₂ : Fin m =>
        Disjoint (range (D_merid r₁).disc.framing) (range (D_merid r₂).disc.framing)) ∧
      Pairwise (fun r₁ r₂ : Fin m =>
        Disjoint (range (D_contr r₁).disc.framing) (range (D_contr r₂).disc.framing)) ∧
      (∀ r, Disjoint ((D_contr r).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        ((D_merid r).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})) ∧
      (∀ r₁ r₂ : Fin m, r₁ ≠ r₂ →
        Disjoint (range (D_contr r₁).disc.framing) (range (D_merid r₂).disc.framing)) ∧
      (∀ r, Disjoint (range (D_contr r).disc.framing) (range D_self.disc.core)) ∧
      (∀ r, Disjoint (range (D_contr r).disc.framing) (range D_dual.disc.core)) ∧
      (∀ r, Disjoint (range (D_merid r).disc.framing) (range D_dual.disc.core)) ∧
      (∀ r, IsOpen (V_seam r) ∧ range (b_merid r).map ⊆ V_seam r ∧
        V_seam r ⊆ (V_amb \ S.toThickened.thickening) \ (range D_self.disc.core ∪ range D_dual.disc.core)) ∧
      Pairwise (fun r₁ r₂ : Fin m => Disjoint (V_seam r₁) (V_seam r₂)) ∧
      (∀ r (x y : ClosedD2), x ≠ y → (D_contr r).disc.core x = (D_contr r).disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D (D_contr r).disc)
          (discCoreMap4D (D_contr r).disc) x.1 y.1 ≠ 0) ∧
      (∀ r, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        (D_contr r).disc.core p.1 = (D_contr r).disc.core p.2}.Finite) ∧
      (∀ r (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (D_contr r).disc.core x = (D_contr r).disc.core y →
        (D_contr r).disc.core x ≠ (D_contr r).disc.core z) ∧
      (∀ r, discSelfInterSignSum orient (D_contr r).disc = 0) ∧
      Function.Injective u_hit ∧
      (∀ r, (u_hit r : Euc2) ∈ OpenD2 ∧
        (∀ u q : ClosedD2, D_self.disc.core u = (D_merid r).disc.core q ↔
          u = u_hit r ∧ q = ⟨0, mem_closedBall_self zero_le_one⟩) ∧
        IsManifoldTransverseAt 4 (discCoreMap4D D_self.disc) (discCoreMap4D (D_merid r).disc)
          (u_hit r).1 0 ∧
        |manifoldTransverseSign4D orient (discCoreMap4D D_self.disc)
          (discCoreMap4D (D_merid r).disc) (u_hit r).1 0| = 1) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  have hSelf_cl : IsClosed (range D_self.disc.core) := (isCompact_range D_self.disc.core.continuous).isClosed
  have hDual_cl : IsClosed (range D_dual.disc.core) := (isCompact_range D_dual.disc.core.continuous).isClosed
  have hEmpty_dp : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_dual.disc.core p.1 = D_dual.disc.core p.2} = ∅ := by
    ext ⟨a, c⟩; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    exact fun hne hEq => hne (hDual_emb hEq)
  obtain ⟨ε_off, hεoff_pos, hεoff_le, hpar, _⟩ :=
    disc_parallelOffset_signs_tripleFree orient D_dual.disc
      (fun _ _ hne hEq => (hne (hDual_emb hEq)).elim)
      (fun _ _ hne hEq => (hne (hDual_emb hEq)).elim)
      (hEmpty_dp ▸ finite_empty)
      (fun _ _ _ hne _ _ hEq => (hne (hDual_emb hEq)).elim)
  obtain ⟨ρ_sd, hρsd_pos, hρsd_av⟩ :=
    extMul_dual_core_avoid_closed D_dual hSelf_cl hSelf_disj_dualCore.symm
  let θ_max : ℝ := min (ε_off / 16) (ρ_sd / 16)
  have hθmax_pos : 0 < θ_max := lt_min (by positivity) (by positivity)
  obtain ⟨b_merid, P₂, D_merid0, K_A, ε, η, θ_shift, hP2_g, hε0, hη0, _, _, hεη_Λd,
      hθ_bds, hθ_inj, _, hP2_sub, hM0_sub, hM0_inj, hM0_disj_P2, hP2_disj_self, hP2_disj_dual,
      hM0_disj_dual, hP2_pw, hM0_pw, hM0_disj_P2_ne, hM0_disj_KA, hKA_rng, hKA_open,
      hKA_open_disj_P2, hKA_disj_P2_ne, hKA_disj_M0_ne, hKA_coreMap,
      ⟨u_hit, huh_inj, huh_props⟩⟩ :=
    exists_m_disjoint_exterior_torus_stages_ST S j side D_self D_dual
      hδs0 hδs8 hΛs0 hΛs1 hδd0 hδd8 hΛd0 hΛd1 hself_col hdual_col hself_disj hdual_disj
      V_amb hVamb_open hVamb_tor hVamb_K m hθmax_pos
  set c₀ : ℝ := -(1 - (ε + η) / Λ_d)
  have hc0_neg : c₀ < 0 := by
    have : (ε + η) / Λ_d < 1 / 2 := by rw [div_lt_iff₀ hΛd0]; linarith
    dsimp only [c₀]; linarith
  have hc0_gt : -1 < c₀ := by
    have : 0 < (ε + η) / Λ_d := div_pos (by linarith) hΛd0
    dsimp only [c₀]; linarith
  let w_off (r : Fin m) : Euc2 := WithLp.toLp 2 ![8 * θ_shift r, 0]
  have hw_norm : ∀ r, ‖w_off r‖ = 8 * θ_shift r := fun r => by
    have hsq : ‖w_off r‖ ^ 2 = (8 * θ_shift r) ^ 2 := by
      rw [euc2_norm_sq_expand]; simp [w_off]
    nlinarith only [hsq, norm_nonneg (w_off r), (hθ_bds r).1]
  have hw_lt_off : ∀ r, ‖w_off r‖ < ε_off := fun r => by
    rw [hw_norm r]
    have : θ_shift r ≤ ε_off / 16 := (hθ_bds r).2.1.trans (min_le_left _ _)
    linarith
  have hw_le_sd : ∀ r, ‖w_off r‖ ≤ ρ_sd := fun r => by
    rw [hw_norm r]
    have : θ_shift r ≤ ρ_sd / 16 := (hθ_bds r).2.1.trans (min_le_right _ _)
    linarith
  have hw_inj : Function.Injective w_off := fun r₁ r₂ h => by
    have h0 := congrArg (fun v : Euc2 => v 0) h
    change 8 * θ_shift r₁ = 8 * θ_shift r₂ at h0
    exact hθ_inj (by linarith)
  have hKA_core_eq : ∀ r (u : ClosedD2),
      (K_A r).disc.core u = discOffsetCore4D D_dual.disc (w_off r) (c₀ • u.1) := fun r u => by
    change (K_A r).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [← (K_A r).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)]
    exact congrFun (hKA_coreMap r) u.1
  have hScale_mem : ∀ u : ClosedD2, c₀ • u.1 ∈ ClosedD2 := fun u =>
    mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_neg hc0_neg]
      nlinarith only [hc0_neg, hc0_gt, mem_closedBall_zero_iff.mp u.2, norm_nonneg (u : Euc2)])
  have hOff_disj : ∀ {v w : Euc2}, ‖v‖ < ε_off → ‖w‖ < ε_off →
      ∀ (x y : ClosedD2), (x ≠ y ∨ v ≠ w) →
        discOffsetCore4D D_dual.disc v x.1 ≠ discOffsetCore4D D_dual.disc w y.1 := by
    intro v w hv hw x y hne hEq
    obtain ⟨e, _⟩ := hpar v w hv hw
    have hm := (e.symm ⟨(x, y), hne, hEq⟩).2
    exact hm.1 (hDual_emb hm.2)
  have hKA_core_inj : ∀ r, Function.Injective (K_A r).disc.core := fun r x y hEq => by
    by_contra hne
    rw [hKA_core_eq r x, hKA_core_eq r y] at hEq
    exact hOff_disj (hw_lt_off r) (hw_lt_off r) ⟨c₀ • x.1, hScale_mem x⟩ ⟨c₀ • y.1, hScale_mem y⟩
      (Or.inl fun h => hne (Subtype.ext (smul_right_injective Euc2 hc0_neg.ne (congrArg Subtype.val h)))) hEq
  have hKA_core_pw : Pairwise (fun r₁ r₂ : Fin m =>
      Disjoint (range (K_A r₁).disc.core) (range (K_A r₂).disc.core)) := fun r₁ r₂ hne => by
    dsimp only; rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ ⟨y, hEq⟩
    rw [hKA_core_eq r₁ x, hKA_core_eq r₂ y] at hEq
    exact hOff_disj (hw_lt_off r₁) (hw_lt_off r₂) ⟨c₀ • x.1, hScale_mem x⟩ ⟨c₀ • y.1, hScale_mem y⟩
      (Or.inr fun h => hne (hw_inj h)) hEq.symm
  have hKA_core_disj_dual : ∀ r, Disjoint (range (K_A r).disc.core) (range D_dual.disc.core) := fun r => by
    rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ ⟨y, hEq⟩
    have hy0 : D_dual.disc.core y = discOffsetCore4D D_dual.disc 0 y.1 :=
      (D_dual.disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    rw [hKA_core_eq r x, hy0] at hEq
    have hw_ne0 : w_off r ≠ 0 := fun h => by
      have := congrArg (fun v : Euc2 => v 0) h
      change 8 * θ_shift r = 0 at this; linarith [(hθ_bds r).1]
    exact hOff_disj (hw_lt_off r) (by simpa using hεoff_pos)
      ⟨c₀ • x.1, hScale_mem x⟩ y (Or.inr hw_ne0) hEq.symm
  have hKA_core_disj_self : ∀ r, Disjoint (range (K_A r).disc.core) (range D_self.disc.core) := fun r => by
    rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hs
    rw [hKA_core_eq r x] at hs
    exact hρsd_av ⟨c₀ • x.1, hScale_mem x⟩ (w_off r) (hw_le_sd r) hs
  -- Isolate `range (K_A r).disc.core ∪ range (basisA r).map` into pairwise disjoint open sets `U_KA r`:
  let C_KA (r : Fin m) : Set M :=
    range (K_A r).disc.core ∪ range ((P₂ r).toThickened.basisA ⟨0, (P₂ r).genus_pos⟩).map
  have hCKA_cpt : ∀ r, IsCompact (C_KA r) := fun r =>
    (isCompact_range (K_A r).disc.core.continuous).union
      (isCompact_range ((P₂ r).toThickened.basisA ⟨0, (P₂ r).genus_pos⟩).isEmbedding.continuous)
  have hCKA_pw : Pairwise (fun r₁ r₂ : Fin m => Disjoint (C_KA r₁) (C_KA r₂)) := fun r₁ r₂ hne => by
    refine Disjoint.union_left (Disjoint.union_right (hKA_core_pw hne) ?_)
      (Disjoint.union_right ?_ ?_)
    · exact (hKA_disj_P2_ne r₁ r₂ hne).mono (K_A r₁).disc.range_core_subset
        ((P₂ r₂).toThickened.basisA_subset _)
    · exact (hKA_disj_P2_ne r₂ r₁ hne.symm).symm.mono ((P₂ r₁).toThickened.basisA_subset _)
        (K_A r₂).disc.range_core_subset
    · exact (hP2_pw hne).mono ((P₂ r₁).toThickened.basisA_subset _) ((P₂ r₂).toThickened.basisA_subset _)
  let Z_allM : Set M := range D_self.disc.core ∪ range D_dual.disc.core ∪
    ⋃ r : Fin m, range (D_merid0 r).disc.core
  have hZallM_cl : IsClosed Z_allM :=
    (hSelf_cl.union hDual_cl).union
      (isClosed_iUnion_of_finite fun r => (isCompact_range (D_merid0 r).disc.core.continuous).isClosed)
  have hP2_tor_disj_M0 : ∀ r, Disjoint ((P₂ r).torusMap ⟨0, (P₂ r).genus_pos⟩ '' modelPuncturedTorus4D)
      (range (D_merid0 r).disc.core) := fun r => by
    rw [Set.disjoint_left]; rintro x hxT ⟨u, rfl⟩
    by_cases hu : (u : Euc2) ∈ OpenD2
    · exact Set.disjoint_left.mp (hM0_disj_P2 r)
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩
        ((P₂ r).thickening_eq ▸ Or.inr (mem_iUnion.mpr ⟨⟨0, (P₂ r).genus_pos⟩, hxT⟩))
    · have hu1 : ‖(u : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp fun hh => hu (mem_ball_zero_iff.mpr hh))
      let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      exact Set.disjoint_left.mp (extMul_torus_disj_bdy (P₂ r) ⟨0, (P₂ r).genus_pos⟩) hxT
        ⟨q, ((D_merid0 r).disc.agrees_boundary q).symm⟩
  have hCKA_disj_Z : ∀ r, C_KA r ⊆ Z_allMᶜ := fun r x hx hz => by
    rcases hx with hc | hb
    · rcases hz with (hs | hd) | hm
      · exact Set.disjoint_left.mp (hKA_core_disj_self r) hc hs
      · exact Set.disjoint_left.mp (hKA_core_disj_dual r) hc hd
      · rcases mem_iUnion.mp hm with ⟨r', hr'⟩
        by_cases hrr : r = r'
        · subst hrr; exact Set.disjoint_left.mp (hM0_disj_KA r) hr' hc
        · exact Set.disjoint_left.mp (hKA_disj_M0_ne r r' hrr)
            ((K_A r).disc.range_core_subset hc) ((D_merid0 r').disc.range_core_subset hr')
    · have hmemP : x ∈ (P₂ r).toThickened.thickening := (P₂ r).toThickened.basisA_subset _ hb
      rcases hz with (hs | hd) | hm
      · exact Set.disjoint_left.mp (hP2_disj_self r) hmemP hs
      · exact Set.disjoint_left.mp (hP2_disj_dual r) hmemP hd
      · rcases mem_iUnion.mp hm with ⟨r', hr'⟩
        by_cases hrr : r = r'
        · subst hrr
          exact Set.disjoint_left.mp (hP2_tor_disj_M0 r)
            ((P₂ r).basisA_subset_bdry ⟨0, (P₂ r).genus_pos⟩ hb).1 hr'
        · exact Set.disjoint_left.mp (hM0_disj_P2_ne r' r (Ne.symm hrr))
            ((D_merid0 r').disc.range_core_subset hr') hmemP
  obtain ⟨U_KA, hUKA_open, hUKA_sub, hUKA_Z, hUKA_pw⟩ :=
    extMul_disjoint_compact_open_rooms C_KA hCKA_cpt hCKA_pw Z_allMᶜ hZallM_cl.isOpen_compl hCKA_disj_Z
  -- Thin each `K_A r` into `U_KA r`:
  have hKA'_ex : ∀ r : Fin m, ∃ K' : SmoothCap4D ((P₂ r).toThickened.basisA ⟨0, (P₂ r).genus_pos⟩),
      range K'.disc.framing ⊆ U_KA r ∧
      range K'.disc.framing ⊆ range (K_A r).disc.framing ∧
      K'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (K_A r).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ u, K'.disc.core u = (K_A r).disc.core u) := fun r => by
    obtain ⟨K', h1, h2, h3, _, h5, _⟩ := (K_A r).exists_thinning_into_open (hUKA_open r) (hUKA_sub r)
    exact ⟨K', h1, h2, h3, h5⟩
  choose K_A' hKA'_U hKA'_rng hKA'_open hKA'_core using hKA'_ex
  -- Isolate the `m` tori `(P₂ r).torusMap 0 '' modelPuncturedTorus4D` into pairwise-disjoint open rooms `V_P2 r`
  -- inside `(V_amb \ S.thickening) \ (Z_allM ∪ ⋃ r' ≠ r, range (K_A' r'))`!
  let T_P2 (r : Fin m) : Set M := (P₂ r).torusMap ⟨0, (P₂ r).genus_pos⟩ '' modelPuncturedTorus4D
  have hTP2_cpt : ∀ r, IsCompact (T_P2 r) := fun r => by
    have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    have ht : IsCompact modelPuncturedTorus4D := by
      refine (hcl.isCompact.prod isCompact_univ).image ?_
      unfold torusThickMap
      exact contDiff_euc2ProdToEuc4.continuous.comp
        (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
         ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
    exact ht.image_of_continuousOn (((P₂ r).contMDiffOn_torusMap _).continuousOn.mono ((P₂ r).torus_subset_dom _))
  have hTP2_sub_P2 : ∀ r, T_P2 r ⊆ (P₂ r).toThickened.thickening := fun r => by
    rw [(P₂ r).thickening_eq]
    exact (subset_iUnion (fun t => (P₂ r).torusMap t '' modelPuncturedTorus4D) _).trans subset_union_right
  let V_base : Set M := (V_amb \ S.toThickened.thickening) \ Z_allM
  have hVbase_open : IsOpen V_base :=
    (hVamb_open.sdiff S.toThickened.isCompact_thickening.isClosed).sdiff hZallM_cl
  have hTP2_Vbase : ∀ r, T_P2 r ⊆ V_base := fun r x hx => by
    have hp := hTP2_sub_P2 r hx
    refine ⟨hP2_sub r hp, ?_⟩
    rintro ((hs | hd) | hm)
    · exact Set.disjoint_left.mp (hP2_disj_self r) hp hs
    · exact Set.disjoint_left.mp (hP2_disj_dual r) hp hd
    · rcases mem_iUnion.mp hm with ⟨r', hr'⟩
      by_cases hrr : r = r'
      · subst hrr; exact Set.disjoint_left.mp (hP2_tor_disj_M0 r) hx hr'
      · exact Set.disjoint_left.mp (hM0_disj_P2_ne r' r (Ne.symm hrr))
          ((D_merid0 r').disc.range_core_subset hr') hp
  obtain ⟨V_P2_raw, hVP2r_open, hVP2r_sub, hVP2r_base, hVP2r_pw⟩ :=
    extMul_disjoint_compact_open_rooms T_P2 hTP2_cpt
      (fun r₁ r₂ hne => (hP2_pw hne).mono (hTP2_sub_P2 r₁) (hTP2_sub_P2 r₂))
      V_base hVbase_open hTP2_Vbase
  let V_P2 (r : Fin m) : Set M :=
    V_P2_raw r \ ((⋃ s : {s : Fin m // s ≠ r}, range (K_A' s.1).disc.framing) ∪
      (⋃ s : {s : Fin m // s ≠ r}, (P₂ s.1).toThickened.thickening) ∪
      (⋃ s : {s : Fin m // s ≠ r}, range (D_merid0 s.1).disc.framing))
  have hVP2_open : ∀ r, IsOpen (V_P2 r) := fun r =>
    (hVP2r_open r).sdiff (((isClosed_iUnion_of_finite fun s : {s : Fin m // s ≠ r} =>
      (isCompact_range (K_A' s.1).disc.framing.continuous).isClosed).union
      (isClosed_iUnion_of_finite fun s : {s : Fin m // s ≠ r} => (P₂ s.1).toThickened.isCompact_thickening.isClosed)).union
      (isClosed_iUnion_of_finite fun s : {s : Fin m // s ≠ r} => (isCompact_range (D_merid0 s.1).disc.framing.continuous).isClosed))
  have hVP2_tor : ∀ r (t : Fin (P₂ r).toThickened.genus),
      (P₂ r).torusMap t '' modelPuncturedTorus4D ⊆ V_P2 r := fun r t x hx => by
    have ht0 : t = ⟨0, (P₂ r).genus_pos⟩ := Fin.ext (by have := hP2_g r; omega)
    subst ht0
    refine ⟨hVP2r_sub r hx, ?_⟩
    rintro ((hK | hP) | hM)
    · rcases mem_iUnion.mp hK with ⟨⟨s, hsr⟩, hs⟩
      exact Set.disjoint_left.mp (hKA_disj_P2_ne s r hsr) (hKA'_rng s hs) (hTP2_sub_P2 r hx)
    · rcases mem_iUnion.mp hP with ⟨⟨s, hsr⟩, hs⟩
      exact Set.disjoint_left.mp (hP2_pw hsr) hs (hTP2_sub_P2 r hx)
    · rcases mem_iUnion.mp hM with ⟨⟨s, hsr⟩, hs⟩
      exact Set.disjoint_left.mp (hM0_disj_P2_ne s r hsr) hs (hTP2_sub_P2 r hx)
  -- Contract each `P₂ r` using `asymmetricContractSurfaceStageA_balanced` inside `V_P2 r`:
  have hContr_ex : ∀ r : Fin m, ∃ (D_c : SmoothCap4D (b_merid r)) (r_col : ℝ),
      r_col < 1 ∧
      (∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ → D_c.disc.framing p = (P₂ r).baseMap (handleToEuc4 p)) ∧
      range D_c.disc.framing ⊆ (P₂ r).toThickened.thickening ∪ range (K_A' r).disc.framing ∪ V_P2 r ∧
      D_c.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        ((P₂ r).toThickened.thickening \ range (b_merid r).map) ∪
          (K_A' r).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪ V_P2 r ∧
      (∀ x y : ClosedD2, x ≠ y → D_c.disc.core x = D_c.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D_c.disc) (discCoreMap4D D_c.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_c.disc.core p.1 = D_c.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D_c.disc.core x = D_c.disc.core y → D_c.disc.core x ≠ D_c.disc.core z) ∧
      discSelfInterSignSum orient D_c.disc = 0 := fun r => by
    let CA : ∀ t : Fin (P₂ r).toThickened.genus, SmoothCap4D ((P₂ r).toThickened.basisA t) := fun t =>
      (show (⟨0, (P₂ r).genus_pos⟩ : Fin (P₂ r).toThickened.genus) = t from
        Fin.ext (by have := hP2_g r; omega)) ▸ K_A' r
    have hCA_eq : ∀ t : Fin (P₂ r).toThickened.genus,
        range (CA t).disc.framing = range (K_A' r).disc.framing ∧
        (CA t).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
          (K_A' r).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
        (∀ u, (CA t).disc.core u = (K_A' r).disc.core u) := fun t => by
      have ht : (⟨0, (P₂ r).genus_pos⟩ : Fin (P₂ r).toThickened.genus) = t :=
        Fin.ext (by have := hP2_g r; omega)
      dsimp only [CA]; subst ht; exact ⟨rfl, rfl, fun _ => rfl⟩
    have hKA'_inj : Function.Injective (K_A' r).disc.core := fun x y h =>
      hKA_core_inj r (by rwa [← hKA'_core r x, ← hKA'_core r y])
    obtain ⟨D_c, rc, hrc, hcol, hrng, hopen, hsg, hfn, hnt, hbl⟩ :=
      asymmetricContractSurfaceStageA_balanced orient (P₂ r) CA
        (fun t => by rw [(hCA_eq t).2.1]; exact (hKA_open_disj_P2 r).mono_left (hKA'_open r))
        (fun t₁ t₂ hne => absurd (Fin.ext (by have := hP2_g r; omega)) hne)
        (fun t x y hxy hEq => by
          rw [(hCA_eq t).2.2 x, (hCA_eq t).2.2 y] at hEq; exact (hxy (hKA'_inj hEq)).elim)
        (fun t => (finite_empty : (∅ : Set (ClosedD2 × ClosedD2)).Finite).subset (by
          rintro ⟨x, y⟩ ⟨hxy, hEq⟩; rw [(hCA_eq t).2.2 x, (hCA_eq t).2.2 y] at hEq
          exact (hxy (hKA'_inj hEq)).elim))
        (fun t x y z hxy _ _ hEq => by
          rw [(hCA_eq t).2.2 x, (hCA_eq t).2.2 y] at hEq; exact (hxy (hKA'_inj hEq)).elim)
        (V_P2 r) (hVP2_open r) (hVP2_tor r)
        (hVamb_K.mono_left (sdiff_subset.trans ((hVP2r_base r).trans (sdiff_subset.trans sdiff_subset))))
    refine ⟨D_c, rc, hrc, hcol, ?_, ?_, hsg, hfn, hnt, hbl⟩
    · refine hrng.trans fun x hx => ?_
      rcases hx with (hP | hU) | hV
      · exact Or.inl (Or.inl hP)
      · rcases mem_iUnion.mp hU with ⟨t, ht⟩; rw [(hCA_eq t).1] at ht; exact Or.inl (Or.inr ht)
      · exact Or.inr hV
    · refine hopen.trans fun x hx => ?_
      rcases hx with (hP | hU) | hV
      · exact Or.inl (Or.inl hP)
      · rcases mem_iUnion.mp hU with ⟨t, ht⟩; rw [(hCA_eq t).2.1] at ht; exact Or.inl (Or.inr ht)
      · exact Or.inr hV
  choose D_contr r_col hr_col hContr_col hContr_rng hContr_open hContr_sign hContr_fin hContr_nt hContr_bal using hContr_ex
  -- Thin each `D_merid0 r` off compact interior `K_cin r` of `D_contr r`:
  have hM_ex : ∀ r : Fin m, ∃ D_m : SmoothCap4D (b_merid r),
      range D_m.disc.framing ⊆ range (D_merid0 r).disc.framing ∧
      D_m.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (D_merid0 r).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      Function.Injective D_m.disc.framing ∧
      (∀ u, D_m.disc.core u = (D_merid0 r).disc.core u) ∧
      discCoreMap4D D_m.disc = discCoreMap4D (D_merid0 r).disc ∧
      Disjoint ((D_contr r).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (D_m.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := fun r => by
    let r_cut : ℝ := max (1 / 2) (r_col r)
    have hrcut_lt : r_cut < 1 := max_lt (by norm_num) (hr_col r)
    let K_cin : Set M := (D_contr r).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r_cut}
    have hKcin_cl : IsClosed K_cin :=
      ((isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))
        continuous_const).isCompact.image (D_contr r).disc.framing.continuous).isClosed
    have hKcin_open : K_cin ⊆ (D_contr r).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
      rintro _ ⟨p, hp, rfl⟩; exact ⟨p, mem_ball_zero_iff.mpr (lt_of_le_of_lt hp hrcut_lt), rfl⟩
    have hCore_disj : Disjoint (range (D_merid0 r).disc.core) K_cin := by
      rw [Set.disjoint_left]; rintro x ⟨u, rfl⟩ hxK
      rcases hContr_open r (hKcin_open hxK) with (⟨hP, hnb⟩ | hKA) | hV
      · by_cases hu : (u : Euc2) ∈ OpenD2
        · exact Set.disjoint_left.mp (hM0_disj_P2 r)
            ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩ hP
        · have hu1 : ‖(u : Euc2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp fun hh => hu (mem_ball_zero_iff.mpr hh))
          let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
          exact hnb ⟨q, ((D_merid0 r).disc.agrees_boundary q).symm⟩
      · exact hUKA_Z r (hKA'_U r (image_subset_range _ _ hKA)) (Or.inr (mem_iUnion.mpr ⟨r, u, rfl⟩))
      · exact (hVP2r_base r hV.1).2 (Or.inr (mem_iUnion.mpr ⟨r, u, rfl⟩))
    obtain ⟨D_m, h1, h2, hInj, h3, h4, h5'⟩ :=
      ext_thin_merid_collar_avoid (D_merid0 r) (hM0_inj r) le_rfl zero_lt_one hKcin_cl
        ((D_contr r).open_disj_bdy.symm.mono_right hKcin_open)
        (hCore_disj.mono_left (image_subset_range _ _))
    have h5 : Disjoint (range D_m.disc.framing) K_cin :=
      h5'.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨p, norm_nonneg _, rfl⟩)
    exact ⟨D_m, h1, h2, hInj, h3, h4, by
      rw [Set.disjoint_left]; rintro _ ⟨p, _, rfl⟩ hxM
      by_cases hpr : ‖(p.1 : Euc2)‖ ≤ r_cut
      · exact Set.disjoint_left.mp h5 (image_subset_range _ _ hxM) ⟨p, hpr, rfl⟩
      · have hEqP2 := hContr_col r p ((le_max_right _ _).trans (lt_of_not_ge hpr).le)
        have hpp : p ∈ puncturedDiscBase (P₂ r).toThickened.genus (P₂ r).genus_pos := fun t => by
          by_contra hlt
          linarith [punctureBall_norm_lt_quarter (P₂ r).genus_pos t (le_of_not_ge hlt),
            le_max_left (1 / 2 : ℝ) (r_col r), lt_of_not_ge hpr]
        exact Set.disjoint_left.mp (hM0_disj_P2 r) (h2 hxM)
          (by rw [hEqP2, (P₂ r).thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hpp, rfl⟩, rfl⟩)⟩
  choose D_merid hM_rng hM_open hM_inj hM_core hM_coreMap hC_disj_M using hM_ex
  -- Pairwise-disjoint open seam neighborhoods `V_seam r`:
  let V_sm_amb : Set M := (V_amb \ S.toThickened.thickening) \ (range D_self.disc.core ∪ range D_dual.disc.core)
  have hVsm_open : IsOpen V_sm_amb :=
    (hVamb_open.sdiff S.toThickened.isCompact_thickening.isClosed).sdiff (hSelf_cl.union hDual_cl)
  obtain ⟨V_seam, hVs_open, hVs_bdy, hVs_sub, hVs_pw⟩ :=
    extMul_disjoint_compact_open_rooms
      (fun r => range (b_merid r).map)
      (fun r => isCompact_range (b_merid r).isEmbedding.continuous)
      (fun r₁ r₂ hne => (hP2_pw hne).mono (P₂ r₁).toThickened.bdry_subset (P₂ r₂).toThickened.bdry_subset)
      V_sm_amb hVsm_open
      (fun r x hx =>
        let hp := (P₂ r).toThickened.bdry_subset hx
        ⟨hP2_sub r hp, by
          rintro (hs | hd)
          · exact Set.disjoint_left.mp (hP2_disj_self r) hp hs
          · exact Set.disjoint_left.mp (hP2_disj_dual r) hp hd⟩)
  have hKA_full_disj_S : ∀ r, Disjoint (range (K_A r).disc.framing) S.toThickened.thickening := fun r => by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hS
    by_cases hp : (p.1 : Euc2) ∈ OpenD2
    · exact Set.disjoint_left.mp hdual_disj (hKA_open r ⟨p, hp, rfl⟩) hS
    · have hu1 : ‖(p.1 : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun hh => hp (mem_ball_zero_iff.mpr hh))
      let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hu1⟩
      have hmemP : (K_A r).disc.framing p ∈ (P₂ r).toThickened.thickening := by
        rw [(K_A r).disc.agrees_boundary q]; exact (P₂ r).toThickened.basisA_subset _ ⟨q, rfl⟩
      exact (hP2_sub r hmemP).2 hS
  refine ⟨b_merid, D_merid, D_contr, V_seam, u_hit,
    fun r => (hM_rng r).trans (hM0_sub r),
    fun r => (hContr_rng r).trans (fun x hx => by
      rcases hx with (hP | hK) | hV
      · exact Or.inl (hP2_sub r hP)
      · exact Or.inr (hKA_rng r (hKA'_rng r hK))
      · exact Or.inl (hVP2r_base r hV.1).1),
    fun r => (hContr_open r).trans (fun x hx => by
      rcases hx with (hP | hK) | hV
      · exact Or.inl (hP2_sub r hP.1)
      · exact Or.inr (hKA_open r (hKA'_open r hK))
      · exact Or.inl (hVP2r_base r hV.1).1),
    fun r => (Disjoint.union_left (Disjoint.union_left
      (disjoint_sdiff_left.mono_left (hP2_sub r))
      ((hKA_full_disj_S r).mono_left (hKA'_rng r)))
      (disjoint_sdiff_left.mono_left (sdiff_subset.trans ((hVP2r_base r).trans sdiff_subset)))).mono_left (hContr_rng r),
    hM_inj,
    fun r₁ r₂ hne => (hM0_pw hne).mono (hM_rng r₁) (hM_rng r₂),
    fun r₁ r₂ hne => by
      dsimp only; rw [Set.disjoint_left]; intro x hx1 hx2
      rcases hContr_rng r₁ hx1 with (hP1 | hK1) | hV1 <;>
        rcases hContr_rng r₂ hx2 with (hP2 | hK2) | hV2
      · exact Set.disjoint_left.mp (hP2_pw hne) hP1 hP2
      · exact Set.disjoint_left.mp (hKA_disj_P2_ne r₂ r₁ hne.symm) (hKA'_rng r₂ hK2) hP1
      · exact hV2.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨r₁, hne⟩, hP1⟩)))
      · exact Set.disjoint_left.mp (hKA_disj_P2_ne r₁ r₂ hne) (hKA'_rng r₁ hK1) hP2
      · exact Set.disjoint_left.mp (hUKA_pw hne) (hKA'_U r₁ hK1) (hKA'_U r₂ hK2)
      · exact hV2.2 (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨r₁, hne⟩, hK1⟩)))
      · exact hV1.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨r₂, hne.symm⟩, hP2⟩)))
      · exact hV1.2 (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨r₂, hne.symm⟩, hK2⟩)))
      · exact Set.disjoint_left.mp (hVP2r_pw hne) hV1.1 hV2.1,
    hC_disj_M,
    fun r₁ r₂ hne => by
      rw [Set.disjoint_left]; intro x hx1 hx2
      have hx2' := hM_rng r₂ hx2
      rcases hContr_rng r₁ hx1 with (hP1 | hK1) | hV1
      · exact Set.disjoint_left.mp (hM0_disj_P2_ne r₂ r₁ hne.symm) hx2' hP1
      · exact Set.disjoint_left.mp (hKA_disj_M0_ne r₁ r₂ hne) (hKA'_rng r₁ hK1) hx2'
      · exact hV1.2 (Or.inr (mem_iUnion.mpr ⟨⟨r₂, hne.symm⟩, hx2'⟩)),
    fun r => by
      rw [Set.disjoint_left]; intro x hx hs
      rcases hContr_rng r hx with (hP | hK) | hV
      · exact Set.disjoint_left.mp (hP2_disj_self r) hP hs
      · exact hUKA_Z r (hKA'_U r hK) (Or.inl (Or.inl hs))
      · exact (hVP2r_base r hV.1).2 (Or.inl (Or.inl hs)),
    fun r => by
      rw [Set.disjoint_left]; intro x hx hd
      rcases hContr_rng r hx with (hP | hK) | hV
      · exact Set.disjoint_left.mp (hP2_disj_dual r) hP hd
      · exact hUKA_Z r (hKA'_U r hK) (Or.inl (Or.inr hd))
      · exact (hVP2r_base r hV.1).2 (Or.inl (Or.inr hd)),
    fun r => (hM0_disj_dual r).mono_left (hM_rng r),
    fun r => ⟨hVs_open r, hVs_bdy r, hVs_sub r⟩,
    hVs_pw, hContr_sign, hContr_fin, hContr_nt, hContr_bal, huh_inj,
    fun r => by
      obtain ⟨huo, hiff, htr, habs⟩ := huh_props r
      refine ⟨huo, fun u q => by rw [hM_core r q]; exact hiff u q,
        by rw [hM_coreMap r]; exact htr, by rw [hM_coreMap r]; exact habs orient⟩⟩

set_option maxHeartbeats 2800000 in
/-- **Parallel Balanced Shifted Exterior Dual Contractions for an Arbitrary Immersed Dual Cap
(`exists_m_disjoint_exterior_dual_contractions_ST`)**:
For ANY self-transverse, finite, triple-free `D_dual` (even arbitrarily immersed with
self-intersections!) whose core is disjoint from `range D_self.disc.core`, constructs `m : ℕ`
simultaneously shifted exterior dual contractions `(b_merid r, D_merid r, D_contr r)` with:
- pairwise full-frame disjoint embedded meridians `D_merid r` hitting `D_self.disc.core`
  uniquely & transversely at `m` distinct points `u_hit r` with `|sign| = 1`, avoiding `range D_dual.disc.core`;
- `m` algebraically balanced (`discSelfInterSignSum orient (D_contr r).disc = 0`), self-transverse,
  finite, triple-free contraction caps `D_contr r` disjoint from `S.toThickened.thickening`,
  `range D_self.disc.core`, `(D_merid r).open`, and full `range (D_merid r').disc.framing` (`r' ≠ r`);
- pairwise-disjoint open seam neighborhoods `V_seam r` inside
  `(V_amb \ S.toThickened.thickening) \ (range D_self.disc.core ∪ range D_dual.disc.core)`. -/
theorem exists_m_disjoint_exterior_dual_contractions_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) (side : Bool)
    {b_self b_dual : FramedDiskBoundary M K}
    (D_self : SmoothCap4D b_self) (D_dual : SmoothCap4D b_dual)
    {δ_s Λ_s δ_d Λ_d : ℝ}
    (hδs0 : 0 < δ_s) (hδs8 : δ_s ≤ 1 / 8) (hΛs0 : 0 < Λ_s) (hΛs1 : Λ_s ≤ 1 / 2)
    (hδd0 : 0 < δ_d) (hδd8 : δ_d ≤ 1 / 8) (hΛd0 : 0 < Λ_d) (hΛd1 : Λ_d ≤ 1 / 2)
    (hself_col : ∀ p : StandardHandle, 1 - δ_s / 4 ≤ ‖(p.1 : Euc2)‖ →
      D_self.disc.framing p = S.torusMap j (extBasisModel4D side (collarLinMap Λ_s (handleToEuc4 p))))
    (hdual_col : ∀ p : StandardHandle, 1 - δ_d / 4 ≤ ‖(p.1 : Euc2)‖ →
      D_dual.disc.framing p = S.torusMap j (extBasisModel4D (!side) (collarLinMap Λ_d (handleToEuc4 p))))
    (hself_disj : Disjoint (D_self.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (hdual_disj : Disjoint (D_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (hDual_sign : ∀ x y : ClosedD2, x ≠ y → D_dual.disc.core x = D_dual.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D_dual.disc)
        (discCoreMap4D D_dual.disc) x.1 y.1 ≠ 0)
    (hDual_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      D_dual.disc.core p.1 = D_dual.disc.core p.2}.Finite)
    (hDual_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_dual.disc.core x = D_dual.disc.core y → D_dual.disc.core x ≠ D_dual.disc.core z)
    (hSelf_disj_dualCore : Disjoint (range D_self.disc.core) (range D_dual.disc.core))
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K)
    (m : ℕ) :
    ∃ (b_merid : Fin m → FramedDiskBoundary M K)
      (D_merid : ∀ r : Fin m, SmoothCap4D (b_merid r))
      (D_contr : ∀ r : Fin m, SmoothCap4D (b_merid r))
      (V_seam : Fin m → Set M)
      (u_hit : Fin m → ClosedD2),
      (∀ r, range (D_merid r).disc.framing ⊆ V_amb \ S.toThickened.thickening) ∧
      (∀ r, range (D_contr r).disc.framing ⊆ (V_amb \ S.toThickened.thickening) ∪ range D_dual.disc.framing) ∧
      (∀ r, Disjoint (range (D_contr r).disc.framing) S.toThickened.thickening) ∧
      (∀ r, Function.Injective (D_merid r).disc.framing) ∧
      Pairwise (fun r₁ r₂ : Fin m =>
        Disjoint (range (D_merid r₁).disc.framing) (range (D_merid r₂).disc.framing)) ∧
      (∀ r, Disjoint ((D_contr r).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        ((D_merid r).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})) ∧
      (∀ r₁ r₂ : Fin m, r₁ ≠ r₂ →
        Disjoint (range (D_contr r₁).disc.framing) (range (D_merid r₂).disc.framing)) ∧
      (∀ r, Disjoint (range (D_contr r).disc.framing) (range D_self.disc.core)) ∧
      (∀ r, Disjoint (range (D_merid r).disc.framing) (range D_dual.disc.core)) ∧
      (∀ r, IsOpen (V_seam r) ∧ range (b_merid r).map ⊆ V_seam r ∧
        V_seam r ⊆ (V_amb \ S.toThickened.thickening) \ (range D_self.disc.core ∪ range D_dual.disc.core)) ∧
      Pairwise (fun r₁ r₂ : Fin m => Disjoint (V_seam r₁) (V_seam r₂)) ∧
      (∀ r (x y : ClosedD2), x ≠ y → (D_contr r).disc.core x = (D_contr r).disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D (D_contr r).disc)
          (discCoreMap4D (D_contr r).disc) x.1 y.1 ≠ 0) ∧
      (∀ r, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        (D_contr r).disc.core p.1 = (D_contr r).disc.core p.2}.Finite) ∧
      (∀ r (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (D_contr r).disc.core x = (D_contr r).disc.core y →
        (D_contr r).disc.core x ≠ (D_contr r).disc.core z) ∧
      (∀ r, discSelfInterSignSum orient (D_contr r).disc = 0) ∧
      Function.Injective u_hit ∧
      (∀ r, (u_hit r : Euc2) ∈ OpenD2 ∧
        (∀ u q : ClosedD2, D_self.disc.core u = (D_merid r).disc.core q ↔
          u = u_hit r ∧ q = ⟨0, mem_closedBall_self zero_le_one⟩) ∧
        IsManifoldTransverseAt 4 (discCoreMap4D D_self.disc) (discCoreMap4D (D_merid r).disc)
          (u_hit r).1 0 ∧
        |manifoldTransverseSign4D orient (discCoreMap4D D_self.disc)
          (discCoreMap4D (D_merid r).disc) (u_hit r).1 0| = 1) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  have hSelf_cl : IsClosed (range D_self.disc.core) := (isCompact_range D_self.disc.core.continuous).isClosed
  have hDual_cl : IsClosed (range D_dual.disc.core) := (isCompact_range D_dual.disc.core.continuous).isClosed
  have hDual_int : ∀ x y : ClosedD2, x ≠ y → D_dual.disc.core x = D_dual.disc.core y →
      ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1 := fun x y hxy hEq => by
    constructor <;> by_contra hge <;> push Not at hge
    · have hx1 : ‖(x : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp x.2) hge
      let qx : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx1⟩
      by_cases hy : (y : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp D_dual.open_disj_bdy
          ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hy, rfl⟩
          ⟨qx, (D_dual.disc.agrees_boundary qx).symm.trans hEq⟩
      · have hy1 : ‖(y : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2)
          (not_lt.mp fun h => hy (mem_ball_zero_iff.mpr h))
        let qy : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy1⟩
        have := b_dual.isEmbedding.injective
          ((D_dual.disc.agrees_boundary qx).symm.trans (hEq.trans (D_dual.disc.agrees_boundary qy)))
        exact hxy (congrArg (fun p : attachingRegion => p.1.1) this)
    · have hy1 : ‖(y : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) hge
      let qy : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy1⟩
      by_cases hx : (x : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp D_dual.open_disj_bdy
          ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hx, rfl⟩
          ⟨qy, (D_dual.disc.agrees_boundary qy).symm.trans hEq.symm⟩
      · have hx1 : ‖(x : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp x.2)
          (not_lt.mp fun h => hx (mem_ball_zero_iff.mpr h))
        let qx : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx1⟩
        have := b_dual.isEmbedding.injective
          ((D_dual.disc.agrees_boundary qx).symm.trans (hEq.trans (D_dual.disc.agrees_boundary qy)))
        exact hxy (congrArg (fun p : attachingRegion => p.1.1) this)
  obtain ⟨ε_off, hεoff_pos, hεoff_le, hpar, hpar_nt⟩ :=
    disc_parallelOffset_signs_tripleFree orient D_dual.disc hDual_int hDual_sign hDual_fin hDual_nt
  obtain ⟨ρ_sd, hρsd_pos, hρsd_av⟩ :=
    extMul_dual_core_avoid_closed D_dual hSelf_cl hSelf_disj_dualCore.symm
  let θ_max : ℝ := min (ε_off / 16) (ρ_sd / 16)
  have hθmax_pos : 0 < θ_max := lt_min (by positivity) (by positivity)
  obtain ⟨b_merid, P₂, D_merid0, K_A, ε, η, θ_shift, hP2_g, hε0, hη0, _, _, hεη_Λd,
      hθ_bds, _, _, hP2_sub, hM0_sub, hM0_inj, hM0_disj_P2, hP2_disj_self, hP2_disj_dual,
      hM0_disj_dual, hP2_pw, hM0_pw, hM0_disj_P2_ne, hM0_disj_KA, hKA_rng, hKA_open,
      hKA_open_disj_P2, _, hKA_disj_M0_ne, hKA_coreMap,
      ⟨u_hit, huh_inj, huh_props⟩⟩ :=
    exists_m_disjoint_exterior_torus_stages_ST S j side D_self D_dual
      hδs0 hδs8 hΛs0 hΛs1 hδd0 hδd8 hΛd0 hΛd1 hself_col hdual_col hself_disj hdual_disj
      V_amb hVamb_open hVamb_tor hVamb_K m hθmax_pos
  set c₀ : ℝ := -(1 - (ε + η) / Λ_d)
  have hc0_neg : c₀ < 0 := by
    have : (ε + η) / Λ_d < 1 / 2 := by rw [div_lt_iff₀ hΛd0]; linarith
    dsimp only [c₀]; linarith
  have hc0_gt : -1 < c₀ := by
    have : 0 < (ε + η) / Λ_d := div_pos (by linarith) hΛd0
    dsimp only [c₀]; linarith
  let w_off (r : Fin m) : Euc2 := WithLp.toLp 2 ![8 * θ_shift r, 0]
  have hw_norm : ∀ r, ‖w_off r‖ = 8 * θ_shift r := fun r => by
    have hsq : ‖w_off r‖ ^ 2 = (8 * θ_shift r) ^ 2 := by rw [euc2_norm_sq_expand]; simp [w_off]
    nlinarith only [hsq, norm_nonneg (w_off r), (hθ_bds r).1]
  have hw_lt_off : ∀ r, ‖w_off r‖ < ε_off := fun r => by
    rw [hw_norm r]; linarith [(hθ_bds r).2.1.trans (min_le_left _ _)]
  have hw_le_sd : ∀ r, ‖w_off r‖ ≤ ρ_sd := fun r => by
    rw [hw_norm r]; linarith [(hθ_bds r).2.1.trans (min_le_right _ _)]
  have hScale_mem : ∀ u : ClosedD2, c₀ • u.1 ∈ ClosedD2 := fun u =>
    mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_neg hc0_neg]
      nlinarith only [hc0_neg, hc0_gt, mem_closedBall_zero_iff.mp u.2, norm_nonneg (u : Euc2)])
  have hKA_props : ∀ r,
      (∀ x y : ClosedD2, x ≠ y → (K_A r).disc.core x = (K_A r).disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D (K_A r).disc) (discCoreMap4D (K_A r).disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (K_A r).disc.core p.1 = (K_A r).disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        (K_A r).disc.core x = (K_A r).disc.core y → (K_A r).disc.core x ≠ (K_A r).disc.core z) := fun r => by
    obtain ⟨e, he_sign⟩ := hpar (w_off r) (w_off r) (hw_lt_off r) (hw_lt_off r)
    let _ : Fintype {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_dual.disc.core p.1 = D_dual.disc.core p.2} :=
      hDual_fin.fintype
    have hfin_off : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        discOffsetCore4D D_dual.disc (w_off r) p.1.1 = discOffsetCore4D D_dual.disc (w_off r) p.2.1}.Finite := by
      have h1 : {p : ClosedD2 × ClosedD2 | (p.1 ≠ p.2 ∨ w_off r ≠ w_off r) ∧
          discOffsetCore4D D_dual.disc (w_off r) p.1.1 = discOffsetCore4D D_dual.disc (w_off r) p.2.1}.Finite :=
        Set.finite_coe_iff.mp (Finite.of_equiv _ e)
      exact h1.subset fun p hp => ⟨Or.inl hp.1, hp.2⟩
    refine extMul_scale_offset_props orient D_dual (K_A r) hc0_neg hc0_gt
      ((hw_lt_off r).le.trans (hεoff_le.trans (by norm_num))) (hKA_coreMap r) ?_ hfin_off ?_
    · intro x y hxy hEq
      let q : {p : ClosedD2 × ClosedD2 | (p.1 ≠ p.2 ∨ w_off r ≠ w_off r) ∧
          discOffsetCore4D D_dual.disc (w_off r) p.1.1 = discOffsetCore4D D_dual.disc (w_off r) p.2.1} :=
        ⟨(x, y), Or.inl hxy, hEq⟩
      have hsr := he_sign (e.symm q)
      rw [e.apply_symm_apply q] at hsr
      rw [hsr]
      exact hDual_sign _ _ (e.symm q).2.1 (e.symm q).2.2
    · intro x y z hxy hxz hyz h1
      exact hpar_nt x y z (w_off r) (w_off r) (w_off r)
        (hw_lt_off r) (hw_lt_off r) (hw_lt_off r) (Or.inl hxy) (Or.inl hxz) (Or.inl hyz) h1
  let Z_k (r : Fin m) : Set M := range D_self.disc.core ∪ range (D_merid0 r).disc.core
  have hZk_cl : ∀ r, IsClosed (Z_k r) := fun r =>
    hSelf_cl.union (isCompact_range (D_merid0 r).disc.core.continuous).isClosed
  have hP2_tor_disj_M0 : ∀ r, Disjoint ((P₂ r).torusMap ⟨0, (P₂ r).genus_pos⟩ '' modelPuncturedTorus4D)
      (range (D_merid0 r).disc.core) := fun r => by
    rw [Set.disjoint_left]; rintro x hxT ⟨u, rfl⟩
    by_cases hu : (u : Euc2) ∈ OpenD2
    · exact Set.disjoint_left.mp (hM0_disj_P2 r)
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩
        ((P₂ r).thickening_eq ▸ Or.inr (mem_iUnion.mpr ⟨⟨0, (P₂ r).genus_pos⟩, hxT⟩))
    · have hu1 : ‖(u : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp fun hh => hu (mem_ball_zero_iff.mpr hh))
      let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      exact Set.disjoint_left.mp (extMul_torus_disj_bdy (P₂ r) ⟨0, (P₂ r).genus_pos⟩) hxT
        ⟨q, ((D_merid0 r).disc.agrees_boundary q).symm⟩
  have hKA'_ex : ∀ r : Fin m, ∃ K' : SmoothCap4D ((P₂ r).toThickened.basisA ⟨0, (P₂ r).genus_pos⟩),
      range K'.disc.framing ⊆ range (K_A r).disc.framing ∧
      K'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (K_A r).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ u, K'.disc.core u = (K_A r).disc.core u) ∧
      discCoreMap4D K'.disc = discCoreMap4D (K_A r).disc ∧
      Disjoint (range K'.disc.framing) (Z_k r) := fun r =>
    extMul_thin_cap_avoid_closed (K_A r) (Z_k r) (hZk_cl r)
      (Disjoint.union_right (by
        rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hs
        have heq : (K_A r).disc.core u = discOffsetCore4D D_dual.disc (w_off r) (c₀ • u.1) := by
          change (K_A r).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
          rw [← (K_A r).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)]
          exact congrFun (hKA_coreMap r) u.1
        rw [heq] at hs
        exact hρsd_av ⟨c₀ • u.1, hScale_mem u⟩ (w_off r) (hw_le_sd r) hs)
        (hM0_disj_KA r).symm)
      (Disjoint.union_right
        ((hP2_disj_self r).mono_left ((P₂ r).toThickened.basisA_subset _))
        ((hP2_tor_disj_M0 r).mono_left (fun _ hx => ((P₂ r).basisA_subset_bdry _ hx).1)))
  choose K_A' hKA'_rng hKA'_open hKA'_core hKA'_coreMap hKA'_disjZ using hKA'_ex
  let V_P2 (r : Fin m) : Set M :=
    ((V_amb \ S.toThickened.thickening) \ Z_k r) \
      ⋃ s : {s : Fin m // s ≠ r}, range (D_merid0 s.1).disc.framing
  have hVP2_open : ∀ r, IsOpen (V_P2 r) := fun r =>
    ((hVamb_open.sdiff S.toThickened.isCompact_thickening.isClosed).sdiff (hZk_cl r)).sdiff
      (isClosed_iUnion_of_finite fun s => (isCompact_range (D_merid0 s.1).disc.framing.continuous).isClosed)
  have hContr_ex : ∀ r : Fin m, ∃ (D_c : SmoothCap4D (b_merid r)) (r_col : ℝ),
      r_col < 1 ∧
      (∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ → D_c.disc.framing p = (P₂ r).baseMap (handleToEuc4 p)) ∧
      range D_c.disc.framing ⊆ (P₂ r).toThickened.thickening ∪ range (K_A' r).disc.framing ∪ V_P2 r ∧
      D_c.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        ((P₂ r).toThickened.thickening \ range (b_merid r).map) ∪
          (K_A' r).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪ V_P2 r ∧
      (∀ x y : ClosedD2, x ≠ y → D_c.disc.core x = D_c.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D_c.disc) (discCoreMap4D D_c.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_c.disc.core p.1 = D_c.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D_c.disc.core x = D_c.disc.core y → D_c.disc.core x ≠ D_c.disc.core z) ∧
      discSelfInterSignSum orient D_c.disc = 0 := fun r => by
    let CA : ∀ t : Fin (P₂ r).toThickened.genus, SmoothCap4D ((P₂ r).toThickened.basisA t) := fun t =>
      (show (⟨0, (P₂ r).genus_pos⟩ : Fin (P₂ r).toThickened.genus) = t from
        Fin.ext (by have := hP2_g r; omega)) ▸ K_A' r
    have hCA_eq : ∀ t : Fin (P₂ r).toThickened.genus,
        range (CA t).disc.framing = range (K_A' r).disc.framing ∧
        (CA t).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
          (K_A' r).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
        (∀ u, (CA t).disc.core u = (K_A' r).disc.core u) ∧
        discCoreMap4D (CA t).disc = discCoreMap4D (K_A' r).disc := fun t => by
      have ht : (⟨0, (P₂ r).genus_pos⟩ : Fin (P₂ r).toThickened.genus) = t :=
        Fin.ext (by have := hP2_g r; omega)
      dsimp only [CA]; subst ht; exact ⟨rfl, rfl, fun _ => rfl, rfl⟩
    obtain ⟨hKs, hKf, hKn⟩ := hKA_props r
    obtain ⟨D_c, rc, hrc, hcol, hrng, hopen, hsg, hfn, hnt, hbl⟩ :=
      asymmetricContractSurfaceStageA_balanced orient (P₂ r) CA
        (fun t => by rw [(hCA_eq t).2.1]; exact (hKA_open_disj_P2 r).mono_left (hKA'_open r))
        (fun t₁ t₂ hne => absurd (Fin.ext (by have := hP2_g r; omega)) hne)
        (fun t x y hxy hEq => by
          rw [(hCA_eq t).2.2.2, hKA'_coreMap r]
          rw [(hCA_eq t).2.2.1 x, (hCA_eq t).2.2.1 y, hKA'_core r x, hKA'_core r y] at hEq
          exact hKs x y hxy hEq)
        (fun t => hKf.subset (by
          rintro ⟨x, y⟩ ⟨hxy, hEq⟩
          rw [(hCA_eq t).2.2.1 x, (hCA_eq t).2.2.1 y, hKA'_core r x, hKA'_core r y] at hEq
          exact ⟨hxy, hEq⟩))
        (fun t x y z hxy hxz hyz h1 h2 => by
          rw [(hCA_eq t).2.2.1 x, (hCA_eq t).2.2.1 y, hKA'_core r x, hKA'_core r y] at h1
          rw [(hCA_eq t).2.2.1 x, (hCA_eq t).2.2.1 z, hKA'_core r x, hKA'_core r z] at h2
          exact hKn x y z hxy hxz hyz h1 h2)
        (V_P2 r) (hVP2_open r)
        (fun t x hx => by
          have ht0 : t = ⟨0, (P₂ r).genus_pos⟩ := Fin.ext (by have := hP2_g r; omega)
          subst ht0
          have hp : x ∈ (P₂ r).toThickened.thickening :=
            (P₂ r).thickening_eq ▸ Or.inr (mem_iUnion.mpr ⟨⟨0, (P₂ r).genus_pos⟩, hx⟩)
          refine ⟨⟨hP2_sub r hp, ?_⟩, ?_⟩
          · rintro (hs | hm)
            · exact Set.disjoint_left.mp (hP2_disj_self r) hp hs
            · exact Set.disjoint_left.mp (hP2_tor_disj_M0 r) hx hm
          · intro hu; rcases mem_iUnion.mp hu with ⟨⟨s, hsr⟩, hs⟩
            exact Set.disjoint_left.mp (hM0_disj_P2_ne s r hsr) hs hp)
        (hVamb_K.mono_left (sdiff_subset.trans (sdiff_subset.trans sdiff_subset)))
    refine ⟨D_c, rc, hrc, hcol, ?_, ?_, hsg, hfn, hnt, hbl⟩
    · refine hrng.trans fun x hx => ?_
      rcases hx with (hP | hU) | hV
      · exact Or.inl (Or.inl hP)
      · rcases mem_iUnion.mp hU with ⟨t, ht⟩; rw [(hCA_eq t).1] at ht; exact Or.inl (Or.inr ht)
      · exact Or.inr hV
    · refine hopen.trans fun x hx => ?_
      rcases hx with (hP | hU) | hV
      · exact Or.inl (Or.inl hP)
      · rcases mem_iUnion.mp hU with ⟨t, ht⟩; rw [(hCA_eq t).2.1] at ht; exact Or.inl (Or.inr ht)
      · exact Or.inr hV
  choose D_contr r_col hr_col hContr_col hContr_rng hContr_open hContr_sign hContr_fin hContr_nt hContr_bal using hContr_ex
  have hM_ex : ∀ r : Fin m, ∃ D_m : SmoothCap4D (b_merid r),
      range D_m.disc.framing ⊆ range (D_merid0 r).disc.framing ∧
      Function.Injective D_m.disc.framing ∧
      (∀ u, D_m.disc.core u = (D_merid0 r).disc.core u) ∧
      discCoreMap4D D_m.disc = discCoreMap4D (D_merid0 r).disc ∧
      Disjoint ((D_contr r).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (D_m.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := fun r => by
    let r_cut : ℝ := max (1 / 2) (r_col r)
    have hrcut_lt : r_cut < 1 := max_lt (by norm_num) (hr_col r)
    let K_cin : Set M := (D_contr r).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r_cut}
    have hKcin_cl : IsClosed K_cin :=
      ((isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))
        continuous_const).isCompact.image (D_contr r).disc.framing.continuous).isClosed
    have hKcin_open : K_cin ⊆ (D_contr r).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
      rintro _ ⟨p, hp, rfl⟩; exact ⟨p, mem_ball_zero_iff.mpr (lt_of_le_of_lt hp hrcut_lt), rfl⟩
    have hCore_disj : Disjoint (range (D_merid0 r).disc.core) K_cin := by
      rw [Set.disjoint_left]; rintro x ⟨u, rfl⟩ hxK
      rcases hContr_open r (hKcin_open hxK) with (⟨hP, hnb⟩ | hKA) | hV
      · by_cases hu : (u : Euc2) ∈ OpenD2
        · exact Set.disjoint_left.mp (hM0_disj_P2 r)
            ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩ hP
        · have hu1 : ‖(u : Euc2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp fun hh => hu (mem_ball_zero_iff.mpr hh))
          let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
          exact hnb ⟨q, ((D_merid0 r).disc.agrees_boundary q).symm⟩
      · exact Set.disjoint_left.mp (hKA'_disjZ r) (image_subset_range _ _ hKA) (Or.inr ⟨u, rfl⟩)
      · exact hV.1.2 (Or.inr ⟨u, rfl⟩)
    obtain ⟨D_m, h1, h2, hInj, h3, h4, h5'⟩ :=
      ext_thin_merid_collar_avoid (D_merid0 r) (hM0_inj r) le_rfl zero_lt_one hKcin_cl
        ((D_contr r).open_disj_bdy.symm.mono_right hKcin_open)
        (hCore_disj.mono_left (image_subset_range _ _))
    have h5 : Disjoint (range D_m.disc.framing) K_cin :=
      h5'.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨p, norm_nonneg _, rfl⟩)
    exact ⟨D_m, h1, hInj, h3, h4, by
      rw [Set.disjoint_left]; rintro _ ⟨p, _, rfl⟩ hxM
      by_cases hpr : ‖(p.1 : Euc2)‖ ≤ r_cut
      · exact Set.disjoint_left.mp h5 (image_subset_range _ _ hxM) ⟨p, hpr, rfl⟩
      · have hEqP2 := hContr_col r p ((le_max_right _ _).trans (lt_of_not_ge hpr).le)
        have hpp : p ∈ puncturedDiscBase (P₂ r).toThickened.genus (P₂ r).genus_pos := fun t => by
          by_contra hlt
          linarith [punctureBall_norm_lt_quarter (P₂ r).genus_pos t (le_of_not_ge hlt),
            le_max_left (1 / 2 : ℝ) (r_col r), lt_of_not_ge hpr]
        exact Set.disjoint_left.mp (hM0_disj_P2 r) (h2 hxM)
          (by rw [hEqP2, (P₂ r).thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hpp, rfl⟩, rfl⟩)⟩
  choose D_merid hM_rng hM_inj hM_core hM_coreMap hC_disj_M using hM_ex
  let V_sm_amb : Set M := (V_amb \ S.toThickened.thickening) \ (range D_self.disc.core ∪ range D_dual.disc.core)
  obtain ⟨V_seam, hVs_open, hVs_bdy, hVs_sub, hVs_pw⟩ :=
    extMul_disjoint_compact_open_rooms
      (fun r => range (b_merid r).map)
      (fun r => isCompact_range (b_merid r).isEmbedding.continuous)
      (fun r₁ r₂ hne => (hP2_pw hne).mono (P₂ r₁).toThickened.bdry_subset (P₂ r₂).toThickened.bdry_subset)
      V_sm_amb ((hVamb_open.sdiff S.toThickened.isCompact_thickening.isClosed).sdiff (hSelf_cl.union hDual_cl))
      (fun r x hx =>
        let hp := (P₂ r).toThickened.bdry_subset hx
        ⟨hP2_sub r hp, by
          rintro (hs | hd)
          · exact Set.disjoint_left.mp (hP2_disj_self r) hp hs
          · exact Set.disjoint_left.mp (hP2_disj_dual r) hp hd⟩)
  have hKA_full_disj_S : ∀ r, Disjoint (range (K_A r).disc.framing) S.toThickened.thickening := fun r => by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hS
    by_cases hp : (p.1 : Euc2) ∈ OpenD2
    · exact Set.disjoint_left.mp hdual_disj (hKA_open r ⟨p, hp, rfl⟩) hS
    · have hu1 : ‖(p.1 : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun hh => hp (mem_ball_zero_iff.mpr hh))
      let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hu1⟩
      have hmemP : (K_A r).disc.framing p ∈ (P₂ r).toThickened.thickening := by
        rw [(K_A r).disc.agrees_boundary q]; exact (P₂ r).toThickened.basisA_subset _ ⟨q, rfl⟩
      exact (hP2_sub r hmemP).2 hS
  refine ⟨b_merid, D_merid, D_contr, V_seam, u_hit,
    fun r => (hM_rng r).trans (hM0_sub r),
    fun r => (hContr_rng r).trans (fun x hx => by
      rcases hx with (hP | hK) | hV
      · exact Or.inl (hP2_sub r hP)
      · exact Or.inr (hKA_rng r (hKA'_rng r hK))
      · exact Or.inl hV.1.1),
    fun r => (Disjoint.union_left (Disjoint.union_left
      (disjoint_sdiff_left.mono_left (hP2_sub r))
      ((hKA_full_disj_S r).mono_left (hKA'_rng r)))
      (disjoint_sdiff_left.mono_left (sdiff_subset.trans sdiff_subset))).mono_left (hContr_rng r),
    hM_inj,
    fun r₁ r₂ hne => (hM0_pw hne).mono (hM_rng r₁) (hM_rng r₂),
    hC_disj_M,
    fun r₁ r₂ hne => by
      rw [Set.disjoint_left]; intro x hx1 hx2
      have hx2' := hM_rng r₂ hx2
      rcases hContr_rng r₁ hx1 with (hP1 | hK1) | hV1
      · exact Set.disjoint_left.mp (hM0_disj_P2_ne r₂ r₁ hne.symm) hx2' hP1
      · exact Set.disjoint_left.mp (hKA_disj_M0_ne r₁ r₂ hne) (hKA'_rng r₁ hK1) hx2'
      · exact hV1.2 (mem_iUnion.mpr ⟨⟨r₂, hne.symm⟩, hx2'⟩),
    fun r => by
      rw [Set.disjoint_left]; intro x hx hs
      rcases hContr_rng r hx with (hP | hK) | hV
      · exact Set.disjoint_left.mp (hP2_disj_self r) hP hs
      · exact Set.disjoint_left.mp (hKA'_disjZ r) hK (Or.inl hs)
      · exact hV.1.2 (Or.inl hs),
    fun r => (hM0_disj_dual r).mono_left (hM_rng r),
    fun r => ⟨hVs_open r, hVs_bdy r, hVs_sub r⟩,
    hVs_pw, hContr_sign, hContr_fin, hContr_nt, hContr_bal, huh_inj,
    fun r => by
      obtain ⟨huo, hiff, htr, habs⟩ := huh_props r
      refine ⟨huo, fun u q => by rw [hM_core r q]; exact hiff u q,
        by rw [hM_coreMap r]; exact htr, by rw [hM_coreMap r]; exact habs orient⟩⟩

end ParallelShiftedContractions

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.dualCapPullbackShifted4D_matches_basisA
#print axioms Poincare4DModern.Core.extMerid_shifted_unique_transverse_self
#print axioms Poincare4DModern.Core.exists_m_disjoint_exterior_torus_stages_ST
#print axioms Poincare4DModern.Core.exists_m_disjoint_clean_dual_contractions_of_emb_dual_ST
#print axioms Poincare4DModern.Core.exists_m_disjoint_exterior_dual_contractions_ST
