import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_Swarm_A7AttDuals5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_Swarm_GenericPartners5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SelectedA7RawNecks5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_PreparedInputLocalFiniteness5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_OrientedCanonicalPrepared5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_NeckGuideOrientedFamily5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_GuideNormalForm5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_GuideSheetTransverse5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckCapCoordinateSigns5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckDataFromGuides5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckEndpointPatches5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckExtendedBand5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_DoubleTubeCrossTransport5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_FinalNeckLocalFiniteness5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Step 3 Smooth Double-Tube Neck Family Assembly & Frontier #7 Closure

Assembles `Step3SelectedA7RawNeckProducerResidual5D` (Frontier #7) from:
1. `exists_step3_fingerMoveProducer_regular_Swarm` (regular A7 attaching-sphere duals),
2. `exists_step3_fixedRawPreparedInput_locallyFinite` + `canonical_preparedNeckInput_of_discs_oriented`
   (locally finite prepared Whitney discs + oriented lifted Clifford tori `L`),
3. `exists_step3_genericPairedPartners_Swarm` (generic, sign- and frame-matched paired partners),
4. `exists_step3NeckGuideTubes_oriented` + endpoint normal form (`exists_step3GuideEndpointNormalForm`)
   + concrete A6 Euclidean neck blend (`exists_exact_neckBlendData`)
   + `exists_smoothNeckData_from_guides` + cap isolation (`exists_neck{1,2}_avoid_retained_{G,L}`)
   + extended-band injectivity (`SmoothDoubleTubeNeckData.inj_core_neck{1,2}_extended`)
   + cross-index transport (`smoothDoubleTube_partner_intersections_transport`).

Zero `sorry`, zero custom axioms.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace

/-! ## Section 1: Möbius South-Boost Monotonicity & Sum-Transport Helpers -/

section MobiusTransport

lemma mobiusSouthParam_nonpos_Swarm {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    mobiusSouthParam δ ≤ 0 := by
  unfold mobiusSouthParam
  have hd : 0 < 1 + δ ^ 2 := by positivity
  have hn : -(1 - δ ^ 2) ≤ 0 := by nlinarith
  exact div_nonpos_of_nonpos_of_nonneg hn hd.le

lemma mobiusBoostZ_z_le_of_nonpos_Swarm {μ : ℝ} (hμ : |μ| < 1) (hμ0 : μ ≤ 0) (w : SphereS2) :
    (mobiusBoostZ μ w.1) 2 ≤ w.1 2 := by
  have hd : 0 < 1 + μ * w.1 2 := mobiusBoostZ_denom_pos hμ
  have hw_abs : |w.1 2| ≤ 1 := by
    simpa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp w.2] using PiLp.norm_apply_le w.1 (2 : Fin 3)
  have h1w : 0 ≤ 1 - w.1 2 ^ 2 := by nlinarith [sq_abs (w.1 2), abs_nonneg (w.1 2)]
  change (w.1 2 + μ) / (1 + μ * w.1 2) ≤ w.1 2
  rw [div_le_iff₀ hd]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hμ0 h1w]

lemma mobiusBoostZ_z_ge_of_nonneg_Swarm {μ : ℝ} (hμ : |μ| < 1) (hμ0 : 0 ≤ μ) (w : SphereS2) :
    w.1 2 ≤ (mobiusBoostZ μ w.1) 2 := by
  have hd : 0 < 1 + μ * w.1 2 := mobiusBoostZ_denom_pos hμ
  have hw_abs : |w.1 2| ≤ 1 := by
    simpa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp w.2] using PiLp.norm_apply_le w.1 (2 : Fin 3)
  have h1w : 0 ≤ 1 - w.1 2 ^ 2 := by nlinarith [sq_abs (w.1 2), abs_nonneg (w.1 2)]
  change w.1 2 ≤ (w.1 2 + μ) / (1 + μ * w.1 2)
  rw [le_div_iff₀ hd]
  nlinarith [mul_nonneg hμ0 h1w]

lemma reflectZ_mobiusBoostZ_reflectZ_Swarm {μ : ℝ} (w : Euc 3) :
    reflectZEuc3CLE (mobiusBoostZ μ (reflectZEuc3CLE w)) = mobiusBoostZ (-μ) w := by
  ext i; fin_cases i
  · simp [reflectZEuc3CLE, mobiusBoostZ]
  · simp [reflectZEuc3CLE, mobiusBoostZ]
  · simp [reflectZEuc3CLE, mobiusBoostZ]; ring_nf

lemma mobiusBoostZ_southPole_Swarm {μ : ℝ} (hμ : |μ| < 1) :
    mobiusBoostZ μ southPoleS2.1 = southPoleS2.1 := by
  have hne : 1 + μ * (-1 : ℝ) ≠ 0 := by linarith [(abs_lt.mp hμ).2]
  ext i; fin_cases i
  · simp [mobiusBoostZ, southPoleS2]
  · simp [mobiusBoostZ, southPoleS2]
  · change (-1 + μ) / (1 + μ * (-1)) = -1
    rw [div_eq_iff hne]; ring

lemma mobiusBoostZ_eq_southPole_iff_Swarm {μ : ℝ} (hμ : |μ| < 1) (w : SphereS2) :
    (⟨mobiusBoostZ μ w.1, mobiusBoostZ_mem_sphere hμ w⟩ : SphereS2) = southPoleS2 ↔ w = southPoleS2 := by
  constructor
  · intro h
    have h1 : mobiusBoostZ μ w.1 = mobiusBoostZ μ southPoleS2.1 := by
      rw [mobiusBoostZ_southPole_Swarm hμ]; exact congrArg Subtype.val h
    exact (mobiusBoostZ_eq_iff_sphere (a := w) (b := southPoleS2) hμ).mp h1
  · rintro rfl; exact Subtype.ext (mobiusBoostZ_southPole_Swarm hμ)

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

lemma annular_reparamS2_shiftFrame_core_eq_Swarm
    (G₀ : AnnularCInfFramedSphere M ∅) (Φ : SmoothS2Diffeo)
    (v : Euc 2) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hb₁ : ‖v‖ + r₁ ≤ 1)
    (hr₂ : 0 < r₂) (hb₂ : ‖v‖ + r₂ ≤ 1) :
    ((G₀.reparamS2 Φ).shiftFrame v r₁ hr₁ hb₁).core =
      ((G₀.shiftFrame v r₂ hr₂ hb₂).reparamS2 Φ).core ∧
    ∀ w : SphereS2,
      annularSphereLocalCoreMap4D ((G₀.reparamS2 Φ).shiftFrame v r₁ hr₁ hb₁) w =
        annularSphereLocalCoreMap4D ((G₀.shiftFrame v r₂ hr₂ hb₂).reparamS2 Φ) w := by
  constructor
  · ext w
    change G₀.framing (Φ.toHomeomorph w, ⟨v + r₁ • 0, _⟩) = G₀.framing (Φ.toHomeomorph w, ⟨v + r₂ • 0, _⟩)
    exact congrArg G₀.framing (Prod.ext rfl (Subtype.ext (by simp)))
  · intro w; funext u
    change G₀.extMap (Φ.toFun (unitVec3 (sphereLocalParam4D w u)), v + r₁ • 0) =
      G₀.extMap (Φ.toFun (unitVec3 (sphereLocalParam4D w u)), v + r₂ • 0)
    simp only [smul_zero]

lemma annular_reparamS2_shiftFrame_revZ_core_eq_Swarm
    (G₀ : AnnularCInfFramedSphere M ∅) {μ : ℝ} (_hμ : |μ| < 1)
    (Φ Φ_inv : SmoothS2Diffeo)
    (hΦ : ∀ w, Φ.toFun w = mobiusBoostZ μ w)
    (hΦi : ∀ w, Φ_inv.toFun w = mobiusBoostZ (-μ) w)
    (v : Euc 2) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hb₁ : ‖v‖ + r₁ ≤ 1)
    (hr₂ : 0 < r₂) (hb₂ : ‖v‖ + r₂ ≤ 1) :
    (((G₀.reparamS2 Φ).shiftFrame v r₁ hr₁ hb₁).reverseOrientZ4D).core =
      ((((G₀.shiftFrame v r₂ hr₂ hb₂).reverseOrientZ4D).reparamS2 Φ_inv)).core ∧
    ∀ w : SphereS2,
      annularSphereLocalCoreMap4D (((G₀.reparamS2 Φ).shiftFrame v r₁ hr₁ hb₁).reverseOrientZ4D) w =
        annularSphereLocalCoreMap4D (((G₀.shiftFrame v r₂ hr₂ hb₂).reverseOrientZ4D).reparamS2 Φ_inv) w := by
  have hcomm (x : Euc 3) : mobiusBoostZ μ (reflectZEuc3CLE x) = reflectZEuc3CLE (mobiusBoostZ (-μ) x) := by
    have h := congrArg reflectZEuc3CLE (reflectZ_mobiusBoostZ_reflectZ_Swarm (μ := μ) x)
    have hinv (y : Euc 3) : reflectZEuc3CLE (reflectZEuc3CLE y) = y := by
      ext i; fin_cases i <;> simp [reflectZEuc3CLE]
    rw [hinv] at h; exact h
  constructor
  · ext w
    have hpt : Φ.toHomeomorph (reflectZSphereS2 w) = reflectZSphereS2 (Φ_inv.toHomeomorph w) := by
      apply Subtype.ext
      change Φ.toFun (reflectZEuc3CLE w.1) = reflectZEuc3CLE (Φ_inv.toFun w.1)
      rw [hΦ, hΦi]; exact hcomm w.1
    change G₀.framing (Φ.toHomeomorph (reflectZSphereS2 w), ⟨v + r₁ • reflectV0Euc2CLE 0, _⟩) =
      G₀.framing (reflectZSphereS2 (Φ_inv.toHomeomorph w), ⟨v + r₂ • reflectV0Euc2CLE 0, _⟩)
    exact congrArg G₀.framing (Prod.ext hpt (Subtype.ext (by simp [reflectV0Euc2CLE_zero])))
  · intro w; funext u
    have hsp := sphereLocalParam4D_mem_sphere w u
    have href : reflectZEuc3CLE (sphereLocalParam4D w u) ∈ SphereS2 :=
      (reflectZSphereS2 ⟨sphereLocalParam4D w u, hsp⟩).2
    change G₀.extMap (Φ.toFun (unitVec3 (reflectZEuc3CLE (sphereLocalParam4D w u))), v + r₁ • reflectV0Euc2CLE 0) =
      G₀.extMap (reflectZEuc3CLE (Φ_inv.toFun (unitVec3 (sphereLocalParam4D w u))), v + r₂ • reflectV0Euc2CLE 0)
    rw [unitVec3_of_mem_sphere href, unitVec3_of_mem_sphere hsp, hΦ, hΦi, hcomm]
    simp only [reflectV0Euc2CLE_zero, smul_zero, add_zero]

lemma annular_reparamS2_self_transport_Swarm
    (orient : SmoothOrientation4D M)
    (A A' : AnnularCInfFramedSphere M ∅) (Φ : SmoothS2Diffeo)
    (hcore : A'.core = (A.reparamS2 Φ).core)
    (hloc : ∀ w, annularSphereLocalCoreMap4D A' w = annularSphereLocalCoreMap4D (A.reparamS2 Φ) w)
    (hfin : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ A.core q.1 = A.core q.2}.Finite)
    (htr : ∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → A.core q.1 = A.core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A q.1)
        (annularSphereLocalCoreMap4D A q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) :
    ∃ hfin' : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ A'.core q.1 = A'.core q.2}.Finite,
      (∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → A'.core q.1 = A'.core q.2 →
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A' q.1)
          (annularSphereLocalCoreMap4D A' q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
      (let : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ A'.core q.1 = A'.core q.2} := hfin'.fintype
       let : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ A.core q.1 = A.core q.2} := hfin.fintype
       (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ A'.core q.1 = A'.core q.2},
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A' q.1.1)
            (annularSphereLocalCoreMap4D A' q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) =
       (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ A.core q.1 = A.core q.2},
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A q.1.1)
            (annularSphereLocalCoreMap4D A q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2))) := by
  have hcw : ∀ w, A'.core w = A.core (Φ.toHomeomorph w) := fun w => DFunLike.congr_fun hcore w
  let e : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ A'.core q.1 = A'.core q.2} ≃
      {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ A.core q.1 = A.core q.2} :=
    { toFun := fun q => ⟨(Φ.toHomeomorph q.1.1, Φ.toHomeomorph q.1.2),
        ⟨fun h => q.2.1 (Φ.toHomeomorph.injective h), by rw [← hcw, ← hcw]; exact q.2.2⟩⟩
      invFun := fun q => ⟨(Φ.toHomeomorph.symm q.1.1, Φ.toHomeomorph.symm q.1.2),
        ⟨fun h => q.2.1 (Φ.toHomeomorph.symm.injective h),
          by rw [hcw, hcw, Φ.toHomeomorph.apply_symm_apply, Φ.toHomeomorph.apply_symm_apply]; exact q.2.2⟩⟩
      left_inv := fun q => Subtype.ext (Prod.ext (Φ.toHomeomorph.symm_apply_apply _) (Φ.toHomeomorph.symm_apply_apply _))
      right_inv := fun q => Subtype.ext (Prod.ext (Φ.toHomeomorph.apply_symm_apply _) (Φ.toHomeomorph.apply_symm_apply _)) }
  have hfin' : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ A'.core q.1 = A'.core q.2}.Finite := by
    have : Finite {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ A.core q.1 = A.core q.2} := hfin.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ e.symm)
  have hsign : ∀ q : SphereS2 × SphereS2, A'.core q.1 = A'.core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A' q.1)
        (annularSphereLocalCoreMap4D A' q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) =
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A (Φ.toHomeomorph q.1))
        (annularSphereLocalCoreMap4D A (Φ.toHomeomorph q.2))
        (sphereLocalCoord4D (Φ.toHomeomorph q.1)) (sphereLocalCoord4D (Φ.toHomeomorph q.2)) := by
    intro q hq
    rw [hloc q.1, hloc q.2]
    have hq' : A.core (Φ.toHomeomorph q.1) = A.core (Φ.toHomeomorph q.2) := by rw [← hcw, ← hcw]; exact hq
    have h1 : annularSphereLocalCoreMap4D (A.reparamS2 Φ) q.1 (sphereLocalCoord4D q.1) =
        A.core (Φ.toHomeomorph q.2) := by
      rw [annularSphereLocalCoreMap4D_apply_coord]; exact hq'
    rw [manifoldTransverseSign4D_annular_reparamS2_right orient _ A Φ _ q.2 h1]
    have h2 : annularSphereLocalCoreMap4D (A.reparamS2 Φ) q.1 (sphereLocalCoord4D q.1) =
        annularSphereLocalCoreMap4D A (Φ.toHomeomorph q.2) (sphereLocalCoord4D (Φ.toHomeomorph q.2)) := by
      rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hq'
    rw [← manifoldTransverseSign4D_swap_s3b orient h2]
    have h3 : annularSphereLocalCoreMap4D A (Φ.toHomeomorph q.2) (sphereLocalCoord4D (Φ.toHomeomorph q.2)) =
        A.core (Φ.toHomeomorph q.1) := by
      rw [annularSphereLocalCoreMap4D_apply_coord]; exact hq'.symm
    rw [manifoldTransverseSign4D_annular_reparamS2_right orient _ A Φ _ q.1 h3]
    exact manifoldTransverseSign4D_swap_s3b orient (by
      rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hq')
  refine ⟨hfin', fun q hne hq => ?_, ?_⟩
  · rw [hsign q hq]
    exact htr (Φ.toHomeomorph q.1, Φ.toHomeomorph q.2) (fun h => hne (Φ.toHomeomorph.injective h))
      (by rw [← hcw, ← hcw]; exact hq)
  · let : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ A'.core q.1 = A'.core q.2} := hfin'.fintype
    let : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ A.core q.1 = A.core q.2} := hfin.fintype
    exact Fintype.sum_equiv e _ _ fun q => hsign q.1 q.2.2

lemma annular_reparamS2_pair_transport_Swarm
    (orient : SmoothOrientation4D M)
    (A A' B B' : AnnularCInfFramedSphere M ∅) (ΦA ΦB : SmoothS2Diffeo)
    (hcoreA : A'.core = (A.reparamS2 ΦA).core)
    (hlocA : ∀ w, annularSphereLocalCoreMap4D A' w = annularSphereLocalCoreMap4D (A.reparamS2 ΦA) w)
    (hcoreB : B'.core = (B.reparamS2 ΦB).core)
    (hlocB : ∀ w, annularSphereLocalCoreMap4D B' w = annularSphereLocalCoreMap4D (B.reparamS2 ΦB) w)
    (hfin : {q : SphereS2 × SphereS2 | A.core q.1 = B.core q.2}.Finite)
    (htr : ∀ q : SphereS2 × SphereS2, A.core q.1 = B.core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A q.1)
        (annularSphereLocalCoreMap4D B q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) :
    ∃ hfin' : {q : SphereS2 × SphereS2 | A'.core q.1 = B'.core q.2}.Finite,
      (∀ q : SphereS2 × SphereS2, A'.core q.1 = B'.core q.2 →
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A' q.1)
          (annularSphereLocalCoreMap4D B' q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
      (let : Fintype {q : SphereS2 × SphereS2 | A'.core q.1 = B'.core q.2} := hfin'.fintype
       let : Fintype {q : SphereS2 × SphereS2 | A.core q.1 = B.core q.2} := hfin.fintype
       (∑ q : {q : SphereS2 × SphereS2 | A'.core q.1 = B'.core q.2},
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A' q.1.1)
            (annularSphereLocalCoreMap4D B' q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) =
       (∑ q : {q : SphereS2 × SphereS2 | A.core q.1 = B.core q.2},
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A q.1.1)
            (annularSphereLocalCoreMap4D B q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2))) := by
  have hcA : ∀ w, A'.core w = A.core (ΦA.toHomeomorph w) := fun w => DFunLike.congr_fun hcoreA w
  have hcB : ∀ w, B'.core w = B.core (ΦB.toHomeomorph w) := fun w => DFunLike.congr_fun hcoreB w
  let e : {q : SphereS2 × SphereS2 | A'.core q.1 = B'.core q.2} ≃
      {q : SphereS2 × SphereS2 | A.core q.1 = B.core q.2} :=
    { toFun := fun q => ⟨(ΦA.toHomeomorph q.1.1, ΦB.toHomeomorph q.1.2), by
        show A.core (ΦA.toHomeomorph q.1.1) = B.core (ΦB.toHomeomorph q.1.2)
        rw [← hcA, ← hcB]; exact q.2⟩
      invFun := fun q => ⟨(ΦA.toHomeomorph.symm q.1.1, ΦB.toHomeomorph.symm q.1.2), by
        show A'.core (ΦA.toHomeomorph.symm q.1.1) = B'.core (ΦB.toHomeomorph.symm q.1.2)
        rw [hcA, hcB, ΦA.toHomeomorph.apply_symm_apply, ΦB.toHomeomorph.apply_symm_apply]; exact q.2⟩
      left_inv := fun q => Subtype.ext (Prod.ext (ΦA.toHomeomorph.symm_apply_apply _) (ΦB.toHomeomorph.symm_apply_apply _))
      right_inv := fun q => Subtype.ext (Prod.ext (ΦA.toHomeomorph.apply_symm_apply _) (ΦB.toHomeomorph.apply_symm_apply _)) }
  have hfin' : {q : SphereS2 × SphereS2 | A'.core q.1 = B'.core q.2}.Finite := by
    have : Finite {q : SphereS2 × SphereS2 | A.core q.1 = B.core q.2} := hfin.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ e.symm)
  have hsign : ∀ q : SphereS2 × SphereS2, A'.core q.1 = B'.core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A' q.1)
        (annularSphereLocalCoreMap4D B' q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) =
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A (ΦA.toHomeomorph q.1))
        (annularSphereLocalCoreMap4D B (ΦB.toHomeomorph q.2))
        (sphereLocalCoord4D (ΦA.toHomeomorph q.1)) (sphereLocalCoord4D (ΦB.toHomeomorph q.2)) := by
    intro q hq
    rw [hlocA q.1, hlocB q.2]
    have hq' : A.core (ΦA.toHomeomorph q.1) = B.core (ΦB.toHomeomorph q.2) := by rw [← hcA, ← hcB]; exact hq
    have h1 : annularSphereLocalCoreMap4D (A.reparamS2 ΦA) q.1 (sphereLocalCoord4D q.1) =
        B.core (ΦB.toHomeomorph q.2) := by
      rw [annularSphereLocalCoreMap4D_apply_coord]; exact hq'
    rw [manifoldTransverseSign4D_annular_reparamS2_right orient _ B ΦB _ q.2 h1]
    have h2 : annularSphereLocalCoreMap4D (A.reparamS2 ΦA) q.1 (sphereLocalCoord4D q.1) =
        annularSphereLocalCoreMap4D B (ΦB.toHomeomorph q.2) (sphereLocalCoord4D (ΦB.toHomeomorph q.2)) := by
      rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hq'
    rw [← manifoldTransverseSign4D_swap_s3b orient h2]
    have h3 : annularSphereLocalCoreMap4D B (ΦB.toHomeomorph q.2) (sphereLocalCoord4D (ΦB.toHomeomorph q.2)) =
        A.core (ΦA.toHomeomorph q.1) := by
      rw [annularSphereLocalCoreMap4D_apply_coord]; exact hq'.symm
    rw [manifoldTransverseSign4D_annular_reparamS2_right orient _ A ΦA _ q.1 h3]
    exact manifoldTransverseSign4D_swap_s3b orient (by
      rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hq')
  refine ⟨hfin', fun q hq => ?_, ?_⟩
  · rw [hsign q hq]
    exact htr (ΦA.toHomeomorph q.1, ΦB.toHomeomorph q.2) (by rw [← hcA, ← hcB]; exact hq)
  · let : Fintype {q : SphereS2 × SphereS2 | A'.core q.1 = B'.core q.2} := hfin'.fintype
    let : Fintype {q : SphereS2 × SphereS2 | A.core q.1 = B.core q.2} := hfin.fintype
    exact Fintype.sum_equiv e _ _ fun q => hsign q.1 q.2

lemma annular_reparamS2_disc_transport_Swarm
    (orient : SmoothOrientation4D M) {K_D : Set M} {b_D : FramedDiskBoundary M K_D}
    (D : CInfFramedDisc b_D) (B B' : AnnularCInfFramedSphere M ∅) (ΦB : SmoothS2Diffeo)
    (hcoreB : B'.core = (B.reparamS2 ΦB).core)
    (hlocB : ∀ w, annularSphereLocalCoreMap4D B' w = annularSphereLocalCoreMap4D (B.reparamS2 ΦB) w)
    (hfin : {q : ClosedD2 × SphereS2 | D.core q.1 = B.core q.2}.Finite)
    (htr : ∀ q : ClosedD2 × SphereS2, D.core q.1 = B.core q.2 →
      manifoldTransverseSign4D orient (discCoreMap4D D)
        (annularSphereLocalCoreMap4D B q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) :
    ∃ hfin' : {q : ClosedD2 × SphereS2 | D.core q.1 = B'.core q.2}.Finite,
      (∀ q : ClosedD2 × SphereS2, D.core q.1 = B'.core q.2 →
        manifoldTransverseSign4D orient (discCoreMap4D D)
          (annularSphereLocalCoreMap4D B' q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) ∧
      (let : Fintype {q : ClosedD2 × SphereS2 | D.core q.1 = B'.core q.2} := hfin'.fintype
       let : Fintype {q : ClosedD2 × SphereS2 | D.core q.1 = B.core q.2} := hfin.fintype
       (∑ q : {q : ClosedD2 × SphereS2 | D.core q.1 = B'.core q.2},
          manifoldTransverseSign4D orient (discCoreMap4D D)
            (annularSphereLocalCoreMap4D B' q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) =
       (∑ q : {q : ClosedD2 × SphereS2 | D.core q.1 = B.core q.2},
          manifoldTransverseSign4D orient (discCoreMap4D D)
            (annularSphereLocalCoreMap4D B q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2))) := by
  have hcB : ∀ w, B'.core w = B.core (ΦB.toHomeomorph w) := fun w => DFunLike.congr_fun hcoreB w
  let e : {q : ClosedD2 × SphereS2 | D.core q.1 = B'.core q.2} ≃
      {q : ClosedD2 × SphereS2 | D.core q.1 = B.core q.2} :=
    { toFun := fun q => ⟨(q.1.1, ΦB.toHomeomorph q.1.2), by
        show D.core q.1.1 = B.core (ΦB.toHomeomorph q.1.2)
        rw [← hcB]; exact q.2⟩
      invFun := fun q => ⟨(q.1.1, ΦB.toHomeomorph.symm q.1.2), by
        show D.core q.1.1 = B'.core (ΦB.toHomeomorph.symm q.1.2)
        rw [hcB, ΦB.toHomeomorph.apply_symm_apply]; exact q.2⟩
      left_inv := fun q => Subtype.ext (Prod.ext rfl (ΦB.toHomeomorph.symm_apply_apply _))
      right_inv := fun q => Subtype.ext (Prod.ext rfl (ΦB.toHomeomorph.apply_symm_apply _)) }
  have hfin' : {q : ClosedD2 × SphereS2 | D.core q.1 = B'.core q.2}.Finite := by
    have : Finite {q : ClosedD2 × SphereS2 | D.core q.1 = B.core q.2} := hfin.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ e.symm)
  have hsign : ∀ q : ClosedD2 × SphereS2, D.core q.1 = B'.core q.2 →
      manifoldTransverseSign4D orient (discCoreMap4D D)
        (annularSphereLocalCoreMap4D B' q.2) q.1.1 (sphereLocalCoord4D q.2) =
      manifoldTransverseSign4D orient (discCoreMap4D D)
        (annularSphereLocalCoreMap4D B (ΦB.toHomeomorph q.2)) q.1.1 (sphereLocalCoord4D (ΦB.toHomeomorph q.2)) := by
    intro q hq
    rw [hlocB q.2]
    have h1 : discCoreMap4D D q.1.1 = B.core (ΦB.toHomeomorph q.2) := by
      rw [← hcB, ← hq]; exact D.extMap_eq (q.1, ⟨0, mem_closedBall_self zero_le_one⟩)
    exact manifoldTransverseSign4D_annular_reparamS2_right orient _ B ΦB q.1.1 q.2 h1
  refine ⟨hfin', fun q hq => ?_, ?_⟩
  · rw [hsign q hq]
    exact htr (q.1, ΦB.toHomeomorph q.2) (by rw [← hcB]; exact hq)
  · let : Fintype {q : ClosedD2 × SphereS2 | D.core q.1 = B'.core q.2} := hfin'.fintype
    let : Fintype {q : ClosedD2 × SphereS2 | D.core q.1 = B.core q.2} := hfin.fintype
    exact Fintype.sum_equiv e _ _ fun q => hsign q.1 q.2

end MobiusTransport

/-! ## Section 2: Per-Tube Endpoint Normal Form & Concrete A6 Blend Builder -/

section GuideBlend

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Intrinsic frame sign of a cap frame chart equals `(sign (det τ * det B)) * step3AnnularFrameSign`. -/
lemma step3CapFrameMap_frameSign_Swarm
    (orient : SmoothOrientation4D M) {K : Set M}
    (g : AnnularCInfFramedSphere M K) (θ : SphereS2) (v : ClosedD2)
    (B : Euc 2 ≃L[ℝ] Euc 2) (cap : Euc 2 → Euc 3)
    (τ : Euc 2 → Euc 2) (hτ0 : τ 0 = sphereLocalCoord4D θ)
    (hτcd : DifferentiableAt ℝ τ 0)
    (hτ : cap =ᶠ[𝓝 (0 : Euc 2)] sphereLocalParam4D θ ∘ τ)
    (hreg : Function.Bijective (fderiv ℝ (chartAt Euc4 (g.framing (θ, v)) ∘ annularSphereLocalFramedMap4D g θ)
      (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1))))
    (hfac_ne : LinearMap.det (fderiv ℝ τ 0).toLinearMap * LinearMap.det B.toLinearEquiv.toLinearMap ≠ 0) :
    step3MapFrameSign orient (step3CapFrameMap g cap v.1 B) 0 =
      (if 0 < LinearMap.det (fderiv ℝ τ 0).toLinearMap * LinearMap.det B.toLinearEquiv.toLinearMap
        then (1 : ℤ) else -1) * step3AnnularFrameSign orient g θ v := by
  let F := step3CapFrameMap g cap v.1 B
  have hcap0 : cap 0 = θ.1 := by rw [hτ.eq_of_nhds, Function.comp_apply, hτ0, sphereLocalParam4D_apply_coord]
  have hF0 : F 0 = g.framing (θ, v) := by
    change g.extMap (cap (euc4PrjL_A6 0), v.1 + B (euc4PrjR_A6 0)) = _
    simp only [map_zero, add_zero, hcap0]; exact g.extMap_eq θ v
  have hdet := step3_capFrameMap_det_transport g θ v B cap τ hτ0 hτcd hτ
  have hgd_ne : step3FrameDet g θ v ≠ 0 := (det_ne_zero_iff_injective _).mpr hreg.1
  rw [step3AnnularFrameSign_eq_det orient g θ v hreg]
  unfold step3MapFrameSign
  dsimp only
  change step3CapFrameMap g cap v.1 B 0 = g.framing (θ, v) at hF0
  rw [hdet, hF0]
  set dg : ℝ := step3FrameDet g θ v
  set fac : ℝ := LinearMap.det (fderiv ℝ τ 0).toLinearMap * LinearMap.det B.toLinearEquiv.toLinearMap
  change orient.chartSign (chartAt Euc4 (g.framing (θ, v))) (g.framing (θ, v)) *
      (if 0 < dg * fac then (1 : ℤ) else if dg * fac < 0 then -1 else 0) =
    (if 0 < fac then (1 : ℤ) else -1) *
      (orient.chartSign (chartAt Euc4 (g.framing (θ, v))) (g.framing (θ, v)) *
        (if 0 < dg then (1 : ℤ) else -1))
  rcases lt_or_gt_of_ne hgd_ne with hg | hg <;> rcases lt_or_gt_of_ne hfac_ne with hf | hf
  · have hmul : 0 < dg * fac := mul_pos_of_neg_of_neg hg hf
    simp [hmul, not_lt_of_ge hg.le, not_lt_of_ge hf.le]
  · have hmul : dg * fac < 0 := mul_neg_of_neg_of_pos hg hf
    simp [hmul, not_lt_of_ge hmul.le, not_lt_of_ge hg.le, hf]
  · have hmul : dg * fac < 0 := mul_neg_of_pos_of_neg hg hf
    simp [hmul, not_lt_of_ge hmul.le, hg, not_lt_of_ge hf.le]
  · have hmul : 0 < dg * fac := mul_pos hg hf
    simp [hmul, hg, hf]

/-- Given a regular guide tube `(E, inv)` on `Metric.thickening ρ step3GuideAxis` and two
transverse regular endpoint charts `(F₀, F₁)` with equal nonzero horizontal transverse sign
and equal nonzero full frame sign, produces the twisted guide chart `(E', inv')` on a smaller
thickening `ρ'` together with the concrete `NeckBlendData_A6` whose `H₀, H₁` pull `F₀, F₁`
injectively into `Metric.thickening ρ' step3GuideAxis`. -/
theorem exists_step3_guideNeckBlend_Swarm
    (orient : SmoothOrientation4D M)
    {ρ : ℝ} (hρ : 0 < ρ) (E : Euc4 → M) (inv : M → Euc4)
    (hE : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E)
    (hEi : Set.InjOn E (Metric.thickening ρ step3GuideAxis))
    (hEb : ∀ z ∈ Metric.thickening ρ step3GuideAxis,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z))
    (hV : IsOpen (E '' Metric.thickening ρ step3GuideAxis))
    (hInv : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (E '' Metric.thickening ρ step3GuideAxis))
    (hLeft : ∀ z ∈ Metric.thickening ρ step3GuideAxis, inv (E z) = z)
    (hRight : ∀ y ∈ E '' Metric.thickening ρ step3GuideAxis, E (inv y) = y)
    (hMem : ∀ y ∈ E '' Metric.thickening ρ step3GuideAxis, inv y ∈ Metric.thickening ρ step3GuideAxis)
    {A : Set M} (hSheet : ∀ z ∈ Metric.thickening ρ step3GuideAxis, E z ∈ A ↔ z 0 = 0 ∧ z 1 = 0)
    (F₀ F₁ : Euc4 → M)
    (hF₀ : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F₀)
    (hF₁ : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F₁)
    (hF₀0 : F₀ 0 = E (step3GuideAxisParam (-1)))
    (hF₁0 : F₁ 0 = E (step3GuideAxisParam 1))
    (hF₀bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (F₀ 0) ∘ F₀) 0))
    (hF₁bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (F₁ 0) ∘ F₁) 0))
    (hs0_ne : manifoldTransverseSign4D orient (F₀ ∘ euc4IncL_A6)
      (fun v : Euc 2 => E (step3GuideAxisParam (-1) + euc4IncR_A6 v)) 0 0 ≠ 0)
    (hs_eq : manifoldTransverseSign4D orient (F₀ ∘ euc4IncL_A6)
      (fun v : Euc 2 => E (step3GuideAxisParam (-1) + euc4IncR_A6 v)) 0 0 =
      manifoldTransverseSign4D orient (F₁ ∘ euc4IncL_A6)
      (fun v : Euc 2 => E (step3GuideAxisParam 1 + euc4IncR_A6 v)) 0 0)
    (hframe_eq : step3MapFrameSign orient F₀ 0 = step3MapFrameSign orient F₁ 0)
    (lam₀ lam₁ : ℝ) (hlam₀ : 0 ≤ lam₀ ∧ lam₀ ≤ 1) (hlam₁ : 0 ≤ lam₁ ∧ lam₁ ≤ 1) :
    ∃ (E' : Euc4 → M) (_inv' : M → Euc4) (ρ' : ℝ) (D_bl : NeckBlendData_A6),
      0 < ρ' ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E' ∧
      Set.InjOn E' (Metric.thickening ρ' step3GuideAxis) ∧
      (∀ z ∈ Metric.thickening ρ' step3GuideAxis,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (E' z) ∘ E') z)) ∧
      E' '' Metric.thickening ρ' step3GuideAxis ⊆ E '' Metric.thickening ρ step3GuideAxis ∧
      E' (step3GuideAxisParam (-1)) = E (step3GuideAxisParam (-1)) ∧
      E' (step3GuideAxisParam 1) = E (step3GuideAxisParam 1) ∧
      (∀ z ∈ Metric.thickening ρ' step3GuideAxis, E' z ∈ A ↔ z 0 = 0 ∧ z 1 = 0) ∧
      D_bl.cap₀ = (fun δ w => δ • blendCapMap lam₀ w) ∧
      D_bl.cap₁ = (fun δ w => δ • blendCapMap lam₁ w) ∧
      Set.InjOn D_bl.H₀ (Metric.ball 0 D_bl.r_H) ∧
      Set.InjOn D_bl.H₁ (Metric.ball 0 D_bl.r_H) ∧
      (∀ z ∈ Metric.ball (0 : Euc4) D_bl.r_H,
        D_bl.H₀ z ∈ Metric.thickening ρ' step3GuideAxis ∧ E' (D_bl.H₀ z) = F₀ z) ∧
      (∀ z ∈ Metric.ball (0 : Euc4) D_bl.r_H,
        D_bl.H₁ z ∈ Metric.thickening ρ' step3GuideAxis ∧ E' (D_bl.H₁ z) = F₁ z) := by
  let U := Metric.thickening ρ step3GuideAxis
  have hU : IsOpen U := Metric.isOpen_thickening
  have haxis : step3GuideAxis ⊆ U := Metric.self_subset_thickening hρ _
  have hx₀ : step3GuideAxisParam (-1) ∈ U := haxis ⟨-1, by norm_num, rfl⟩
  have hx₁ : step3GuideAxisParam 1 ∈ U := haxis ⟨1, by norm_num, rfl⟩
  have htr₀ : IsManifoldTransverseAt 4 (F₀ ∘ euc4IncL_A6)
      (fun v : Euc 2 => E (step3GuideAxisParam (-1) + euc4IncR_A6 v)) 0 0 :=
    isManifoldTransverseAt_of_manifoldTransverseSign4D_ne_zero orient hs0_ne
  have htr₁ : IsManifoldTransverseAt 4 (F₁ ∘ euc4IncL_A6)
      (fun v : Euc 2 => E (step3GuideAxisParam 1 + euc4IncR_A6 v)) 0 0 :=
    isManifoldTransverseAt_of_manifoldTransverseSign4D_ne_zero orient (hs_eq ▸ hs0_ne)
  obtain ⟨r₀, hr₀, hH₀_cd, hH₀_0, hH₀_inj, hH₀_U, hH₀_bij, hP₀_bij⟩ :=
    exists_step3_endpointChart_pullback hU E inv hE hV hInv hLeft hRight hMem
      (step3GuideAxisParam (-1)) hx₀ (hEb _ hx₀) F₀ hF₀ hF₀0 hF₀bij htr₀
  obtain ⟨r₁, hr₁, hH₁_cd, hH₁_0, hH₁_inj, hH₁_U, hH₁_bij, hP₁_bij⟩ :=
    exists_step3_endpointChart_pullback hU E inv hE hV hInv hLeft hRight hMem
      (step3GuideAxisParam 1) hx₁ (hEb _ hx₁) F₁ hF₁ hF₁0 hF₁bij htr₁
  let H₀ := inv ∘ F₀
  let H₁ := inv ∘ F₁
  change H₀ 0 = step3GuideAxisParam (-1) at hH₀_0
  change H₁ 0 = step3GuideAxisParam 1 at hH₁_0
  have hH₀_at : ContDiffAt ℝ ∞ H₀ 0 := hH₀_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))
  have hH₁_at : ContDiffAt ℝ ∞ H₁ 0 := hH₁_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁))
  have hF₀_ev : F₀ =ᶠ[𝓝 (0 : Euc4)] E ∘ H₀ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀)] with p hp
    exact (hH₀_U p hp).2.symm
  have hF₁_ev : F₁ =ᶠ[𝓝 (0 : Euc4)] E ∘ H₁ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁)] with p hp
    exact (hH₁_U p hp).2.symm
  -- Horizontal blocks `P₀, P₁` have the same determinant sign:
  let P₀ := euc4PrjL_A6.comp ((fderiv ℝ H₀ 0).comp euc4IncL_A6)
  let P₁ := euc4PrjL_A6.comp ((fderiv ℝ H₁ 0).comp euc4IncL_A6)
  have hP_pos : 0 < LinearMap.det P₀.toLinearMap * LinearMap.det P₁.toLinearMap :=
    step3Guide_horizontal_sameSign orient hU E hE.contMDiffOn hEb hEi haxis
      F₀ F₁ H₀ H₁ hH₀_at hH₁_at hF₀_ev hF₁_ev hH₀_0 hH₁_0 hs0_ne hs_eq
  -- Schur decomposition of `J₀, J₁`:
  let eA := euc4ToEuc2ProdCLE_A6
  let J₀ : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2) :=
    eA.toContinuousLinearMap.comp ((fderiv ℝ H₀ 0).comp eA.symm.toContinuousLinearMap)
  let J₁ : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2) :=
    eA.toContinuousLinearMap.comp ((fderiv ℝ H₁ 0).comp eA.symm.toContinuousLinearMap)
  have hJ₀_bij : Function.Bijective J₀ := (eA.bijective.comp hH₀_bij).comp eA.symm.bijective
  have hJ₁_bij : Function.Bijective J₁ := (eA.bijective.comp hH₁_bij).comp eA.symm.bijective
  obtain ⟨B₀, K₀, Q₀, _, hJ₀_split⟩ := step3_endpointSchur J₀ hJ₀_bij P₀ hP₀_bij (fun _ => rfl)
  obtain ⟨B₁, K₁, Q₁, _, hJ₁_split⟩ := step3_endpointSchur J₁ hJ₁_bij P₁ hP₁_bij (fun _ => rfl)
  -- Full determinants `det J₀` and `det J₁` have the same sign (via maximal-atlas guide chart):
  obtain ⟨e, he, _, hsource, heinv, _⟩ := exists_step3_maximalAtlas_of_regularChart hU E hE.contMDiffOn hEb hEi
  have hsub_e : E '' U ⊆ e.source := hsource.symm.subset
  have hcon : IsPreconnected step3GuideAxis := isPreconnected_Icc.image step3GuideAxisParam
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> first | exact continuous_const | exact continuous_id)).continuousOn
  have hEc : IsPreconnected (E '' step3GuideAxis) := hcon.image E (hE.continuous.continuousOn)
  have hsc : E '' step3GuideAxis ⊆ e.source := (Set.image_mono haxis).trans hsub_e
  have hcs_same := orient_chartSign_const_of_isPreconnected orient he hEc hsc
    ⟨step3GuideAxisParam (-1), ⟨-1, by norm_num, rfl⟩, rfl⟩
    ⟨step3GuideAxisParam 1, ⟨1, by norm_num, rfl⟩, rfl⟩
  have hcs_pm := orient.chartSign_eq_pm_one e he (E (step3GuideAxisParam 1))
    (hsc ⟨_, ⟨1, by norm_num, rfl⟩, rfl⟩)
  have heF₀ : e ∘ F₀ =ᶠ[𝓝 (0 : Euc4)] H₀ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀)] with p hp
    change e (F₀ p) = H₀ p; rw [← (hH₀_U p hp).2, heinv _ (hH₀_U p hp).1]
  have heF₁ : e ∘ F₁ =ᶠ[𝓝 (0 : Euc4)] H₁ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁)] with p hp
    change e (F₁ p) = H₁ p; rw [← (hH₁_U p hp).2, heinv _ (hH₁_U p hp).1]
  have hfs₀ := step3MapFrameSign_eq_chart orient hF₀ 0 he (hsub_e ⟨_, hx₀, hF₀0.symm⟩)
  have hfs₁ := step3MapFrameSign_eq_chart orient hF₁ 0 he (hsub_e ⟨_, hx₁, hF₁0.symm⟩)
  rw [hF₀0, heF₀.fderiv_eq, hcs_same] at hfs₀
  rw [hF₁0, heF₁.fderiv_eq] at hfs₁
  have hdH₀_ne : LinearMap.det (fderiv ℝ H₀ 0).toLinearMap ≠ 0 := (det_ne_zero_iff_injective _).mpr hH₀_bij.1
  have hdH₁_ne : LinearMap.det (fderiv ℝ H₁ 0).toLinearMap ≠ 0 := (det_ne_zero_iff_injective _).mpr hH₁_bij.1
  have hdH_pos : 0 < LinearMap.det (fderiv ℝ H₀ 0).toLinearMap * LinearMap.det (fderiv ℝ H₁ 0).toLinearMap := by
    rw [hfs₀, hfs₁] at hframe_eq
    rcases lt_or_gt_of_ne hdH₀_ne with h0 | h0 <;> rcases lt_or_gt_of_ne hdH₁_ne with h1 | h1
    · exact mul_pos_of_neg_of_neg h0 h1
    · rcases hcs_pm with hc | hc <;> simp [hc, h0, h1, not_lt_of_ge h0.le] at hframe_eq
    · rcases hcs_pm with hc | hc <;> simp [hc, h0, h1, not_lt_of_ge h1.le] at hframe_eq
    · exact mul_pos h0 h1
  have hdJ₀ : LinearMap.det J₀.toLinearMap = LinearMap.det (fderiv ℝ H₀ 0).toLinearMap :=
    LinearMap.det_conj (fderiv ℝ H₀ 0).toLinearMap eA.toLinearEquiv
  have hdJ₁ : LinearMap.det J₁.toLinearMap = LinearMap.det (fderiv ℝ H₁ 0).toLinearMap :=
    LinearMap.det_conj (fderiv ℝ H₁ 0).toLinearMap eA.toLinearEquiv
  have hQ_pos : 0 < LinearMap.det Q₀.toLinearMap * LinearMap.det Q₁.toLinearMap := by
    have hprod : (LinearMap.det P₀.toLinearMap * LinearMap.det P₁.toLinearMap) *
        (LinearMap.det Q₀.toLinearMap * LinearMap.det Q₁.toLinearMap) =
        LinearMap.det (fderiv ℝ H₀ 0).toLinearMap * LinearMap.det (fderiv ℝ H₁ 0).toLinearMap := by
      rw [← hdJ₀, ← hdJ₁, step3_endpointSchur_det J₀ P₀ B₀ K₀ Q₀ hJ₀_split,
        step3_endpointSchur_det J₁ P₁ B₁ K₁ Q₁ hJ₁_split]; ring
    exact pos_of_mul_pos_right (hprod.symm ▸ hdH_pos) hP_pos.le
  -- Apply endpoint normal form + guide twist:
  obtain ⟨D_tw, ρ', P'₀, P'₁, K'₀, K'₁, Bx₀, Bx₁, Bt₀, Bt₁, a₀, a₁, b₀, b₁, c₀, c₁,
      hρ', hD_cd, hDi_cd, hD_m1, hD_p1, hD_plane, hD_sub, hP'₀_det, hP'₁_det,
      ha₀, ha₁, hc₀, hc₁, hJD₀, hJD₁⟩ :=
    exists_step3GuideEndpointNormalForm hρ J₀ J₁ P₀ P₁ B₀ B₁ K₀ K₁ Q₀ Q₁ hJ₀_split hJ₁_split hP_pos hQ_pos
  obtain ⟨hE'_sm, hE'_inj, hE'_bij, hE'_sub, _, _, _, _, _, hE'_sheet⟩ :=
    step3GuideTube_applyTwist E inv D_tw hE hEi hEb hInv hLeft hSheet hD_cd hDi_cd hD_plane hD_sub
  let E' : Euc4 → M := E ∘ D_tw
  let inv' : M → Euc4 := D_tw.symm ∘ inv
  let H'₀ : Euc4 → Euc4 := D_tw.symm ∘ H₀
  let H'₁ : Euc4 → Euc4 := D_tw.symm ∘ H₁
  have hH'₀_0 : H'₀ 0 = step3GuideAxisParam (-1) := by
    change D_tw.symm (H₀ 0) = _; rw [hH₀_0]; exact D_tw.symm_apply_eq.mpr hD_m1.symm
  have hH'₁_0 : H'₁ 0 = step3GuideAxisParam 1 := by
    change D_tw.symm (H₁ 0) = _; rw [hH₁_0]; exact D_tw.symm_apply_eq.mpr hD_p1.symm
  -- Shrink ball radius `r_H` so `H'₀` and `H'₁` map into `Metric.thickening ρ' step3GuideAxis`:
  let U' := Metric.thickening ρ' step3GuideAxis
  have hU' : IsOpen U' := Metric.isOpen_thickening
  have h0_mem₀ : H'₀ 0 ∈ U' := by rw [hH'₀_0]; exact Metric.self_subset_thickening hρ' _ ⟨-1, by norm_num, rfl⟩
  have h0_mem₁ : H'₁ 0 ∈ U' := by rw [hH'₁_0]; exact Metric.self_subset_thickening hρ' _ ⟨1, by norm_num, rfl⟩
  have hH'₀_cont : ContinuousAt H'₀ 0 :=
    (hDi_cd.continuous.continuousAt).comp (hH₀_at.continuousAt)
  have hH'₁_cont : ContinuousAt H'₁ 0 :=
    (hDi_cd.continuous.continuousAt).comp (hH₁_at.continuousAt)
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp (hH'₀_cont.preimage_mem_nhds (hU'.mem_nhds h0_mem₀))
  obtain ⟨r₃, hr₃, hr₃_sub⟩ := Metric.mem_nhds_iff.mp (hH'₁_cont.preimage_mem_nhds (hU'.mem_nhds h0_mem₁))
  let r_H := min (min r₀ r₁) (min r₂ r₃)
  have hrH : 0 < r_H := lt_min (lt_min hr₀ hr₁) (lt_min hr₂ hr₃)
  have hrH_le₀ : r_H ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hrH_le₁ : r_H ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hrH_le₂ : r_H ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hrH_le₃ : r_H ≤ r₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hH'₀_cd : ContDiffOn ℝ ∞ H'₀ (Metric.ball 0 r_H) :=
    hDi_cd.comp_contDiffOn (hH₀_cd.mono (Metric.ball_subset_ball hrH_le₀))
  have hH'₁_cd : ContDiffOn ℝ ∞ H'₁ (Metric.ball 0 r_H) :=
    hDi_cd.comp_contDiffOn (hH₁_cd.mono (Metric.ball_subset_ball hrH_le₁))
  have hfd_H'₀ : ∀ z : Euc4,
      let w := (euc4ToEuc2Prod z).1; let x₂ := z 2; let t := z 3
      let X := P'₀ w + x₂ • Bx₀ + t • Bt₀
      fderiv ℝ H'₀ 0 z = euc2ProdToEuc4 (X, K'₀ X + WithLp.toLp 2 ![a₀ * x₂, b₀ * x₂ + c₀ * t]) := by
    intro z
    have hcomp := ((hDi_cd.differentiable (by simp) (H₀ 0)).hasFDerivAt.comp 0
      (hH₀_at.differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ ((D_tw.symm : Euc4 → Euc4) ∘ H₀) 0 z = _
    rw [hcomp, ContinuousLinearMap.comp_apply, hH₀_0]
    have hJe : fderiv ℝ H₀ 0 z = euc2ProdToEuc4 (J₀ (euc4ToEuc2Prod z)) := by
      change fderiv ℝ H₀ 0 z = eA.symm (eA (fderiv ℝ H₀ 0 (eA.symm (eA z))))
      rw [eA.symm_apply_apply, eA.symm_apply_apply]
    rw [hJe]
    exact hJD₀ (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2
  have hfd_H'₁ : ∀ z : Euc4,
      let w := (euc4ToEuc2Prod z).1; let x₂ := z 2; let t := z 3
      let X := P'₁ w + x₂ • Bx₁ + t • Bt₁
      fderiv ℝ H'₁ 0 z = euc2ProdToEuc4 (X, K'₁ X + WithLp.toLp 2 ![a₁ * x₂, b₁ * x₂ + c₁ * t]) := by
    intro z
    have hcomp := ((hDi_cd.differentiable (by simp) (H₁ 0)).hasFDerivAt.comp 0
      (hH₁_at.differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ ((D_tw.symm : Euc4 → Euc4) ∘ H₁) 0 z = _
    rw [hcomp, ContinuousLinearMap.comp_apply, hH₁_0]
    have hJe : fderiv ℝ H₁ 0 z = euc2ProdToEuc4 (J₁ (euc4ToEuc2Prod z)) := by
      change fderiv ℝ H₁ 0 z = eA.symm (eA (fderiv ℝ H₁ 0 (eA.symm (eA z))))
      rw [eA.symm_apply_apply, eA.symm_apply_apply]
    rw [hJe]
    exact hJD₁ (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2
  obtain ⟨D_bl, hrH_eq, _, hH₀_eq, hH₁_eq, hcap₀_eq, hcap₁_eq⟩ :=
    exists_exact_neckBlendData hrH hρ' H'₀ H'₁ hH'₀_cd hH'₁_cd hH'₀_0 hH'₁_0
      P'₀ P'₁ hP'₀_det hP'₁_det Bx₀ Bx₁ Bt₀ Bt₁ K'₀ K'₁ a₀ a₁ b₀ b₁ c₀ c₁ ha₀ ha₁ hc₀ hc₁
      hfd_H'₀ hfd_H'₁ lam₀ lam₁ hlam₀ hlam₁
  refine ⟨E', inv', ρ', D_bl, hρ', hE'_sm, hE'_inj, hE'_bij, hE'_sub,
    congrArg E hD_m1, congrArg E hD_p1, hE'_sheet, hcap₀_eq, hcap₁_eq, ?_, ?_, ?_, ?_⟩
  · rw [hH₀_eq, hrH_eq]
    exact fun a ha b hb hEq => hH₀_inj (Metric.ball_subset_ball hrH_le₀ ha)
      (Metric.ball_subset_ball hrH_le₀ hb) (D_tw.symm.injective hEq)
  · rw [hH₁_eq, hrH_eq]
    exact fun a ha b hb hEq => hH₁_inj (Metric.ball_subset_ball hrH_le₁ ha)
      (Metric.ball_subset_ball hrH_le₁ hb) (D_tw.symm.injective hEq)
  · intro z hz
    rw [hH₀_eq]; rw [hrH_eq] at hz
    refine ⟨hr₂_sub (Metric.ball_subset_ball hrH_le₂ hz), ?_⟩
    change E (D_tw (D_tw.symm (H₀ z))) = F₀ z
    rw [D_tw.apply_symm_apply]
    exact (hH₀_U z (Metric.ball_subset_ball hrH_le₀ hz)).2
  · intro z hz
    rw [hH₁_eq]; rw [hrH_eq] at hz
    refine ⟨hr₃_sub (Metric.ball_subset_ball hrH_le₃ hz), ?_⟩
    change E (D_tw (D_tw.symm (H₁ z))) = F₁ z
    rw [D_tw.apply_symm_apply]
    exact (hH₁_U z (Metric.ball_subset_ball hrH_le₁ hz)).2

end GuideBlend

/-! ## Section 3: Full Step 3 Smooth Neck Family Assembly (Frontier #7 Closure) -/

section MasterAssembly

private lemma doubleCapLatNorth_gt_neg_quarter_Swarm {z : ℝ} (hz : 5 / 8 < z) :
    -1 / 4 < doubleCapLatNorth z := by
  have h := strictMono_doubleCapLatNorth hz
  rw [doubleCapLatNorth_of_le (by norm_num : (5 / 8 : ℝ) ≤ 11 / 16)] at h
  linarith

private lemma annular_shiftFrame_zero_core_eq_Swarm
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (L : AnnularCInfFramedSphere M K)
    (a : ℝ) (ha : 0 < a) (hb : ‖(0 : Euc 2)‖ + a ≤ 1) :
    (L.shiftFrame 0 a ha hb).core = L.core := by
  ext w
  change L.framing (w, ⟨0 + a • 0, _⟩) = L.framing (w, ⟨0, _⟩)
  exact congrArg L.framing (Prod.ext rfl (Subtype.ext (by simp)))

private lemma annular_shiftFrame_zero_localCore_eq_Swarm
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (L : AnnularCInfFramedSphere M K)
    (a : ℝ) (ha : 0 < a) (hb : ‖(0 : Euc 2)‖ + a ≤ 1) (w : SphereS2) :
    annularSphereLocalCoreMap4D (L.shiftFrame 0 a ha hb) w = annularSphereLocalCoreMap4D L w := by
  funext u
  change L.extMap (sphereLocalParam4D w u, 0 + a • 0) = L.extMap (sphereLocalParam4D w u, 0)
  simp only [smul_zero, add_zero]

private structure Step3PerKBlends_Swarm
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (L_al G₀ : AnnularCInfFramedSphere M ∅) (v₁ v₂ : Euc 2)
    (att : AnnularCInfFramedSphere M ∅) (V₁ V₂ : Set M)
    (gP₀ gN_raw : AnnularCInfFramedSphere M ∅) where
  E'₁ : Euc4 → M
  ρ'₁ : ℝ
  D₁ : NeckBlendData_A6
  E'₂ : Euc4 → M
  ρ'₂ : ℝ
  D₂ : NeckBlendData_A6
  hρ'₁ : 0 < ρ'₁
  hE'₁_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E'₁
  hE'₁_inj : Set.InjOn E'₁ (Metric.thickening ρ'₁ step3GuideAxis)
  hE'₁_bij : ∀ z ∈ Metric.thickening ρ'₁ step3GuideAxis,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (E'₁ z) ∘ E'₁) z)
  hE'₁_V : E'₁ '' Metric.thickening ρ'₁ step3GuideAxis ⊆ V₁
  hE'₁_m1 : E'₁ (step3GuideAxisParam (-1)) = gP₀.core southPoleS2
  hE'₁_p1 : E'₁ (step3GuideAxisParam 1) = L_al.core northPoleS2
  hE'₁_sheet : ∀ z ∈ Metric.thickening ρ'₁ step3GuideAxis,
    E'₁ z ∈ Set.range att.core ↔ z 0 = 0 ∧ z 1 = 0
  hD₁_c0 : ∀ δ u, D₁.cap₀ δ u = δ • blendCapMap 0 u
  hD₁_c1 : ∀ δ u, D₁.cap₁ δ u = δ • blendCapMap 1 u
  hD₁_H0i : Set.InjOn D₁.H₀ (Metric.ball 0 D₁.r_H)
  hD₁_H1i : Set.InjOn D₁.H₁ (Metric.ball 0 D₁.r_H)
  hD₁_H0 : ∀ z ∈ Metric.ball (0 : Euc4) D₁.r_H,
    D₁.H₀ z ∈ Metric.thickening ρ'₁ step3GuideAxis ∧
      E'₁ (D₁.H₀ z) = step3CapFrameMap G₀ neckSouthStereoInv v₁ (ContinuousLinearEquiv.refl ℝ (Euc 2)) z
  hD₁_H1 : ∀ z ∈ Metric.ball (0 : Euc4) D₁.r_H,
    D₁.H₁ z ∈ Metric.thickening ρ'₁ step3GuideAxis ∧
      E'₁ (D₁.H₁ z) = step3CapFrameMap L_al (neckGnomonicInv 1) 0 reflectV1Euc2CLE z
  hρ'₂ : 0 < ρ'₂
  hE'₂_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E'₂
  hE'₂_inj : Set.InjOn E'₂ (Metric.thickening ρ'₂ step3GuideAxis)
  hE'₂_bij : ∀ z ∈ Metric.thickening ρ'₂ step3GuideAxis,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (E'₂ z) ∘ E'₂) z)
  hE'₂_V : E'₂ '' Metric.thickening ρ'₂ step3GuideAxis ⊆ V₂
  hE'₂_m1 : E'₂ (step3GuideAxisParam (-1)) = L_al.core southPoleS2
  hE'₂_p1 : E'₂ (step3GuideAxisParam 1) = gN_raw.core southPoleS2
  hE'₂_sheet : ∀ z ∈ Metric.thickening ρ'₂ step3GuideAxis,
    E'₂ z ∈ Set.range att.core ↔ z 0 = 0 ∧ z 1 = 0
  hD₂_c0 : ∀ δ u, D₂.cap₀ δ u = δ • blendCapMap 1 u
  hD₂_c1 : ∀ δ u, D₂.cap₁ δ u = δ • blendCapMap 0 u
  hD₂_H0i : Set.InjOn D₂.H₀ (Metric.ball 0 D₂.r_H)
  hD₂_H1i : Set.InjOn D₂.H₁ (Metric.ball 0 D₂.r_H)
  hD₂_H0 : ∀ z ∈ Metric.ball (0 : Euc4) D₂.r_H,
    D₂.H₀ z ∈ Metric.thickening ρ'₂ step3GuideAxis ∧
      E'₂ (D₂.H₀ z) = step3CapFrameMap L_al (neckGnomonicInv (-1)) 0 (ContinuousLinearEquiv.refl ℝ (Euc 2)) z
  hD₂_H1 : ∀ z ∈ Metric.ball (0 : Euc4) D₂.r_H,
    D₂.H₁ z ∈ Metric.thickening ρ'₂ step3GuideAxis ∧
      E'₂ (D₂.H₁ z) = step3CapFrameMap G₀ neckSouthStereoInv v₂ (reflectV1Euc2CLE.trans reflectV0Euc2CLE) z

private structure Step3PerKNeck_Swarm
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (L_al G₀ : AnnularCInfFramedSphere M ∅) (v₁ v₂ : Euc 2) (ρ_pole : ℝ)
    (K_W : Set M)
    (E'₁ : Euc4 → M) (ρ'₁ : ℝ) (D₁ : NeckBlendData_A6)
    (E'₂ : Euc4 → M) (ρ'₂ : ℝ) (D₂ : NeckBlendData_A6) where
  δ : ℝ
  ε : ℝ
  hδ : 0 < δ
  hδ1 : δ ≤ 1
  hε : 0 < ε
  hεD₁ : ε ≤ D₁.ε
  hεD₂ : ε ≤ D₂.ε
  hr₀ : 0 < δ * ε
  hb₀ : ‖(0 : Euc 2)‖ + δ * ε ≤ 1
  hb₁ : ‖v₁‖ + δ * ε ≤ 1
  hb₂ : ‖v₂‖ + δ * ε ≤ 1
  hr_pole : δ * ε < ρ_pole / 2
  Φ_δ : SmoothS2Diffeo
  Φ_δ_inv : SmoothS2Diffeo
  Ψ_δ : SmoothS2Diffeo
  hΦ : ∀ w, Φ_δ.toFun w = mobiusBoostZ (mobiusSouthParam δ) w
  hΦi : ∀ w, Φ_δ_inv.toFun w = mobiusBoostZ (-mobiusSouthParam δ) w
  hΨ : ∀ w, Ψ_δ.toFun w = sphereLatStretch δ⁻¹ w
  hΨN : Ψ_δ.toHomeomorph northPoleS2 = northPoleS2
  hΨS : Ψ_δ.toHomeomorph southPoleS2 = southPoleS2
  hΨeq : ∀ w : SphereS2, w.1 2 = 0 ↔ (Ψ_δ.toHomeomorph w).1 2 = 0
  hL_mid_clean : ∀ w : SphereS2, |w.1 2| ≤ 7 / 8 → ∀ v : ClosedD2,
    ((L_al.reparamS2 Ψ_δ).shiftFrame 0 (δ * ε) hr₀ hb₀).framing (w, v) ∉ K_W
  ρ_b1 : ℝ
  ρ_b2 : ℝ
  hρb1 : 0 < ρ_b1
  hρb2 : 0 < ρ_b2
  N : SmoothDoubleTubeNeckData ((L_al.reparamS2 Ψ_δ).shiftFrame 0 (δ * ε) hr₀ hb₀)
    (G₀.reparamS2 Φ_δ) v₁ v₂ (δ * ε) hr₀ hb₁ hb₂
  hNε₁ : N.ε₁ = ε
  hNε₂ : N.ε₂ = ε
  hNψ₁ : N.ψ₁ = E'₁ ∘ D₁.Φ_final δ
  hNψ₂ : N.ψ₂ = E'₂ ∘ D₂.Φ_final δ
  hNinj₁ : Set.InjOn N.ψ₁ D₁.B_cyl
  hNinj₂ : Set.InjOn N.ψ₂ D₂.B_cyl
  hNbox₁ : ∀ z ∈ D₁.B_cyl, D₁.Φ_final δ z ∈ step3GuideBox ρ_b1
  hNbox₂ : ∀ z ∈ D₂.B_cyl, D₂.Φ_final δ z ∈ step3GuideBox ρ_b2
  hbox1_sub : step3GuideBox ρ_b1 ⊆ Metric.thickening ρ'₁ step3GuideAxis
  hbox2_sub : step3GuideBox ρ_b2 ⊆ Metric.thickening ρ'₂ step3GuideAxis
  hsh1_nz : ∀ z ∈ D₁.B_cyl, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → (euc4ToEuc2Prod (D₁.Φ_final δ z)).1 ≠ 0
  hsh2_nz : ∀ z ∈ D₂.B_cyl, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → (euc4ToEuc2Prod (D₂.Φ_final δ z)).1 ≠ 0
  havoid1 : ∀ w₁ w₂ : SphereS2, |w₁.1 2 - 1 / 2| ≤ 1 / 8 →
    (|w₂.1 2| < 3 / 8 ∨ 5 / 8 < w₂.1 2 ∨ w₂.1 2 < -5 / 8) →
    N.toAnnularCInfFramedSphere.core w₁ ≠ N.toAnnularCInfFramedSphere.core w₂
  havoid2 : ∀ w₁ w₂ : SphereS2, |w₁.1 2 + 1 / 2| ≤ 1 / 8 →
    (|w₂.1 2| < 3 / 8 ∨ 5 / 8 < w₂.1 2 ∨ w₂.1 2 < -5 / 8) →
    N.toAnnularCInfFramedSphere.core w₁ ≠ N.toAnnularCInfFramedSphere.core w₂

private lemma euc4IncL_A6_norm_Swarm (q : Euc 2) : ‖euc4IncL_A6 q‖ = ‖q‖ := by
  have hsq : ‖euc4IncL_A6 q‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc4IncL_A6_apply, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (euc4IncL_A6 q), norm_nonneg q]

set_option maxHeartbeats 800000 in
private lemma step3_perK_neck_Swarm
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (I_can_L L_al G₀ gP₀ gN_raw att : AnnularCInfFramedSphere M ∅)
    (Φ_al : SmoothS2Diffeo) (hLal_def : L_al = I_can_L.reparamS2 Φ_al)
    (v₁ v₂ : Euc 2) (ρ_pole : ℝ) (hρ_pos : 0 < ρ_pole) (hρ_le : ρ_pole ≤ 1)
    (hv₁_lt : ‖v₁‖ < ρ_pole / 2) (hv₂_lt : ‖v₂‖ < ρ_pole / 2)
    (hgP₀_def : gP₀ = G₀.shiftFrame v₁ (ρ_pole / 4) (by linarith) (by linarith))
    (hgP₀_core : ∀ w : SphereS2, gP₀.core w = G₀.framing (w, ⟨v₁, mem_closedBall_zero_iff.mpr (by linarith)⟩))
    (hgN_core : ∀ w : SphereS2, gN_raw.core w = G₀.framing (w, ⟨v₂, mem_closedBall_zero_iff.mpr (by linarith)⟩))
    (K_W : Set M) (hIcan_KW : ∀ u v, I_can_L.framing (u, v) ∈ K_W → I_can_L.framing (u, v) ∈ Set.range att.core)
    (V₁ V₂ Obs₁ Obs₂ : Set M)
    (hVg_obs₁ : Disjoint (closure V₁) Obs₁) (hVg_obs₂ : Disjoint (closure V₂) Obs₂)
    (hobs₁_S : L_al.core southPoleS2 ∈ Obs₁)
    (hobs₁_gN : Set.range gN_raw.core ⊆ Obs₁)
    (hobs₂_N : L_al.core northPoleS2 ∈ Obs₂)
    (hobs₂_gP : Set.range gP₀.core ⊆ Obs₂)
    (hLal_arch : ∀ w : SphereS2, L_al.core w ∈ Set.range att.core ↔ w = northPoleS2 ∨ w = southPoleS2)
    (hgP_only : ∀ w : SphereS2, gP₀.core w ∈ Set.range att.core → w = southPoleS2)
    (hgN_only : ∀ w : SphereS2, gN_raw.core w ∈ Set.range att.core → w = southPoleS2)
    (Bl : Step3PerKBlends_Swarm L_al G₀ v₁ v₂ att V₁ V₂ gP₀ gN_raw) :
    Nonempty (Step3PerKNeck_Swarm L_al G₀ v₁ v₂ ρ_pole K_W
      Bl.E'₁ Bl.ρ'₁ Bl.D₁ Bl.E'₂ Bl.ρ'₂ Bl.D₂) := by
  let : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let z₀ : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hv₁_cl : v₁ ∈ Metric.closedBall (0 : Euc 2) 1 := mem_closedBall_zero_iff.mpr (by linarith)
  have hv₂_cl : v₂ ∈ Metric.closedBall (0 : Euc 2) 1 := mem_closedBall_zero_iff.mpr (by linarith)
  -- Quantitative cap isolation from `Bl.D₁` and `Bl.D₂`:
  obtain ⟨a₁G, ha₁G, ha₁G_le, d₁G, hd₁G, hiso₁G⟩ := Bl.D₁.exists_neck1_avoid_retained_G Bl.hD₁_H0i Bl.hD₁_c0
  obtain ⟨a₁L, ha₁L, ha₁L_le, d₁L, hd₁L, hiso₁L⟩ := Bl.D₁.exists_neck1_avoid_retained_L Bl.hD₁_H1i Bl.hD₁_c1
  obtain ⟨a₂L, ha₂L, ha₂L_le, d₂L, hd₂L, hiso₂L⟩ := Bl.D₂.exists_neck2_avoid_retained_L Bl.hD₂_H0i Bl.hD₂_c0
  obtain ⟨a₂G, ha₂G, ha₂G_le, d₂G, hd₂G, hiso₂G⟩ := Bl.D₂.exists_neck2_avoid_retained_G Bl.hD₂_H1i Bl.hD₂_c1
  -- Latitude patches inside those coordinate balls:
  obtain ⟨η₁G, hη₁G, _, hpat₁G⟩ := exists_neckSouthStereo_patch ha₁G
  obtain ⟨η₁L, hη₁L, _, hpat₁L, _⟩ := exists_neckGnomonic_patch ha₁L
  obtain ⟨η₂L, hη₂L, _, _, hpat₂L⟩ := exists_neckGnomonic_patch ha₂L
  obtain ⟨η₂G, hη₂G, _, hpat₂G⟩ := exists_neckSouthStereo_patch ha₂G
  -- Shrink guide boxes off the compact complements of those latitude patches:
  let K₁_out : Set M :=
    (gP₀.core '' {w : SphereS2 | -1 + η₁G ≤ w.1 2}) ∪
    (L_al.core '' {w : SphereS2 | w.1 2 ≤ 1 - η₁L})
  let K₂_out : Set M :=
    (L_al.core '' {w : SphereS2 | -1 + η₂L ≤ w.1 2}) ∪
    (gN_raw.core '' {w : SphereS2 | -1 + η₂G ≤ w.1 2})
  have hK₁_cl : IsClosed K₁_out :=
    ((isClosed_le continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val)).isCompact.image
      gP₀.core.continuous).isClosed.union
    ((isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val) continuous_const).isCompact.image
      L_al.core.continuous).isClosed
  have hK₂_cl : IsClosed K₂_out :=
    ((isClosed_le continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val)).isCompact.image
      L_al.core.continuous).isClosed.union
    ((isClosed_le continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val)).isCompact.image
      gN_raw.core.continuous).isClosed
  have haxis₁_clear : Bl.E'₁ '' step3GuideAxis ⊆ K₁_outᶜ := by
    rintro _ ⟨z, ⟨s, hs, rfl⟩, rfl⟩ hm
    have hz_U : step3GuideAxisParam s ∈ Metric.thickening Bl.ρ'₁ step3GuideAxis :=
      Metric.self_subset_thickening Bl.hρ'₁ _ ⟨s, hs, rfl⟩
    have h_in_att : Bl.E'₁ (step3GuideAxisParam s) ∈ Set.range att.core :=
      (Bl.hE'₁_sheet _ hz_U).mpr (by simp [step3GuideAxisParam])
    rcases hm with ⟨w, hw, hEq⟩ | ⟨w, hw, hEq⟩
    · have hwS : w = southPoleS2 := hgP_only w (hEq.symm ▸ h_in_att)
      subst hwS; change -1 + η₁G ≤ -1 at hw; linarith
    · rcases (hLal_arch w).mp (hEq.symm ▸ h_in_att) with rfl | rfl
      · change (1 : ℝ) ≤ 1 - η₁L at hw; linarith
      · exact Set.disjoint_left.mp hVg_obs₁ (subset_closure (Bl.hE'₁_V ⟨_, hz_U, hEq.symm⟩)) hobs₁_S
  have haxis₂_clear : Bl.E'₂ '' step3GuideAxis ⊆ K₂_outᶜ := by
    rintro _ ⟨z, ⟨s, hs, rfl⟩, rfl⟩ hm
    have hz_U : step3GuideAxisParam s ∈ Metric.thickening Bl.ρ'₂ step3GuideAxis :=
      Metric.self_subset_thickening Bl.hρ'₂ _ ⟨s, hs, rfl⟩
    have h_in_att : Bl.E'₂ (step3GuideAxisParam s) ∈ Set.range att.core :=
      (Bl.hE'₂_sheet _ hz_U).mpr (by simp [step3GuideAxisParam])
    rcases hm with ⟨w, hw, hEq⟩ | ⟨w, hw, hEq⟩
    · rcases (hLal_arch w).mp (hEq.symm ▸ h_in_att) with rfl | rfl
      · exact Set.disjoint_left.mp hVg_obs₂ (subset_closure (Bl.hE'₂_V ⟨_, hz_U, hEq.symm⟩)) hobs₂_N
      · change -1 + η₂L ≤ -1 at hw; linarith
    · have hwS : w = southPoleS2 := hgN_only w (hEq.symm ▸ h_in_att)
      subst hwS; change -1 + η₂G ≤ -1 at hw; linarith
  obtain ⟨ρ_b1, hρb1, hρb1_sub, hρb1_cl⟩ := exists_step3GuideBox_clearance Metric.isOpen_thickening
    (Metric.self_subset_thickening Bl.hρ'₁ _) Bl.hE'₁_sm.continuous.continuousOn hK₁_cl.isOpen_compl haxis₁_clear
  obtain ⟨ρ_b2, hρb2, hρb2_sub, hρb2_cl⟩ := exists_step3GuideBox_clearance Metric.isOpen_thickening
    (Metric.self_subset_thickening Bl.hρ'₂ _) Bl.hE'₂_sm.continuous.continuousOn hK₂_cl.isOpen_compl haxis₂_clear
  have hbox1_sub : step3GuideBox ρ_b1 ⊆ Metric.thickening Bl.ρ'₁ step3GuideAxis :=
    Set.Subset.trans (show step3GuideBox ρ_b1 ⊆ step3GuideClosedBox ρ_b1 from
      fun _ hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) hρb1_sub
  have hbox2_sub : step3GuideBox ρ_b2 ⊆ Metric.thickening Bl.ρ'₂ step3GuideAxis :=
    Set.Subset.trans (show step3GuideBox ρ_b2 ⊆ step3GuideClosedBox ρ_b2 from
      fun _ hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) hρb2_sub
  -- Call `exists_smoothNeckData_from_guides` on `(Bl.E'₁, Bl.D₁)` and `(Bl.E'₂, Bl.D₂)`:
  obtain ⟨δ₀, hδ₀, ε₀, hε₀, _, hbuild⟩ := exists_smoothNeckData_from_guides (K := (∅ : Set M))
    G₀ L_al v₁ v₂ Bl.D₁ Bl.D₂ Bl.E'₁ Bl.E'₂
    Bl.hE'₁_sm Bl.hE'₂_sm Bl.hE'₁_inj Bl.hE'₂_inj Bl.hE'₁_bij Bl.hE'₂_bij
    hρb1 hρb2 hbox1_sub hbox2_sub (fun _ _ _ h => h) (fun _ _ _ h => h)
    Bl.hD₁_c0 Bl.hD₁_c1 Bl.hD₂_c0 Bl.hD₂_c1
    (fun z hz => (Bl.hD₁_H0 z hz).2) (fun z hz => (Bl.hD₁_H1 z hz).2)
    (fun z hz => (Bl.hD₂_H0 z hz).2) (fun z hz => (Bl.hD₂_H1 z hz).2)
  -- Also grab shaft-axis nonvanishing from `exists_neckBlend_in_guide`:
  obtain ⟨d_sh1, hd_sh1, hsh1_all⟩ := Bl.D₁.exists_neckBlend_in_guide Bl.E'₁ Bl.hE'₁_sm Bl.hE'₁_inj Bl.hE'₁_bij hρb1 hbox1_sub
  obtain ⟨d_sh2, hd_sh2, hsh2_all⟩ := Bl.D₂.exists_neckBlend_in_guide Bl.E'₂ Bl.hE'₂_sm Bl.hE'₂_inj Bl.hE'₂_bij hρb2 hbox2_sub
  -- Choose `δ` small enough for `δ₀`, `1`, shaft bounds `d_sh1, d_sh2`, and all four cap-isolation bounds!
  let δ : ℝ := min (min (min 1 δ₀) (min d_sh1 d_sh2)) (min (min d₁G d₁L) (min d₂L d₂G))
  have hδ : 0 < δ := lt_min (lt_min (lt_min zero_lt_one hδ₀) (lt_min hd_sh1 hd_sh2))
    (lt_min (lt_min hd₁G hd₁L) (lt_min hd₂L hd₂G))
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_le₀ : δ ≤ δ₀ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_sh1 : δ ≤ d_sh1 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_sh2 : δ ≤ d_sh2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ_d1G : δ ≤ d₁G := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_d1L : δ ≤ d₁L := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_d2L : δ ≤ d₂L := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_d2G : δ ≤ d₂G := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsh1_nz := (hsh1_all δ hδ hδ_sh1).2.2.2
  have hsh2_nz := (hsh2_all δ hδ hδ_sh2).2.2.2
  obtain ⟨Φ_δ, hΦ, _⟩ := exists_mobiusBoostZDiffeo (mobiusSouthParam_abs_lt_one hδ)
  obtain ⟨Φ_δ_inv, hΦi, _⟩ := exists_mobiusBoostZDiffeo (by rw [abs_neg]; exact mobiusSouthParam_abs_lt_one hδ)
  obtain ⟨Ψ_δ, hΨ, hΨN, hΨS, hΨeq⟩ := exists_neckPoleStretch δ hδ
  -- Thin normal width `η_L` so `(L_al.reparamS2 Ψ_δ).shiftFrame 0 r₀` avoids `K_W` on `|z| ≤ 7/8`:
  let L_st := L_al.reparamS2 Ψ_δ
  have hB_cpt : IsCompact {w : SphereS2 | |w.1 2| ≤ 7 / 8} :=
    (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs)
      continuous_const).isCompact
  have hZ_cl : IsClosed (Set.range att.core) := (isCompact_range att.core.continuous).isClosed
  have hL_st_core : ∀ w ∈ {w : SphereS2 | |w.1 2| ≤ 7 / 8}, L_st.core w ∉ Set.range att.core := by
    intro w hw hh
    change L_al.core (Ψ_δ.toHomeomorph w) ∈ _ at hh
    rcases (hLal_arch (Ψ_δ.toHomeomorph w)).mp hh with hN | hS
    · have hwN : w = northPoleS2 := Ψ_δ.toHomeomorph.injective (hN.trans hΨN.symm)
      subst hwN; norm_num [northPoleS2] at hw
    · have hwS : w = southPoleS2 := Ψ_δ.toHomeomorph.injective (hS.trans hΨS.symm)
      subst hwS; norm_num [southPoleS2] at hw
  obtain ⟨η_L, hηL, hthin_L⟩ := exists_annular_thin_width_of_compact_core L_st hB_cpt hZ_cl hL_st_core
  -- Choose `ε` small enough for `ε₀`, `Bl.D₁.ε`, `Bl.D₂.ε`, `η_L / δ`, and `ρ_pole / (4 * δ)`!
  let ε : ℝ := min (min ε₀ (min Bl.D₁.ε Bl.D₂.ε)) (min (η_L / δ) (ρ_pole / (4 * δ)))
  have hε : 0 < ε := lt_min (lt_min hε₀ (lt_min Bl.D₁.ε_pos Bl.D₂.ε_pos))
    (lt_min (div_pos hηL hδ) (div_pos hρ_pos (by positivity)))
  have hε_le₀ : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hεD₁ : ε ≤ Bl.D₁.ε := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεD₂ : ε ≤ Bl.D₂.ε := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr₀_pos : 0 < δ * ε := mul_pos hδ hε
  have hr₀_ηL : δ * ε ≤ η_L := by
    have h : ε ≤ η_L / δ := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀' hδ] at h
  have hr₀_pole : δ * ε < ρ_pole / 2 := by
    have h : ε ≤ ρ_pole / (4 * δ) := (min_le_right _ _).trans (min_le_right _ _)
    have h1 : 4 * δ * ε ≤ ρ_pole := by
      have := (le_div_iff₀' (show 0 < 4 * δ by positivity)).mp h; linarith
    linarith
  have hr₀_le1 : δ * ε ≤ 1 := by linarith
  have hb₀ : ‖(0 : Euc 2)‖ + δ * ε ≤ 1 := by simpa using hr₀_le1
  have hb₁ : ‖v₁‖ + δ * ε ≤ 1 := by linarith
  have hb₂ : ‖v₂‖ + δ * ε ≤ 1 := by linarith
  have hL_mid_clean : ∀ w : SphereS2, |w.1 2| ≤ 7 / 8 → ∀ v : ClosedD2,
      (L_st.shiftFrame 0 (δ * ε) hr₀_pos hb₀).framing (w, v) ∉ K_W := by
    intro w hw v hbad
    have hrange : Set.range (L_st.shiftFrame 0 (δ * ε) hr₀_pos hb₀).framing ⊆ Set.range I_can_L.framing := by
      refine (L_st.shiftFrame_range_subset 0 (δ * ε) hr₀_pos hb₀).trans ?_
      change Set.range (L_al.reparamS2 Ψ_δ).framing ⊆ _
      rw [hLal_def, AnnularCInfFramedSphere.reparamS2_range_framing, AnnularCInfFramedSphere.reparamS2_range_framing]
    obtain ⟨⟨u, n⟩, he⟩ := hrange ⟨(w, v), rfl⟩
    have hhit := he ▸ hIcan_KW u n (he.symm ▸ hbad)
    have hclean := hthin_L (δ * ε) hr₀_pos hr₀_ηL hr₀_le1 w hw v
    have hfeq : (L_st.shiftFrame 0 (δ * ε) hr₀_pos hb₀).framing (w, v) = L_st.extMap (w.1, (δ * ε) • v.1) := by
      let v' : ClosedD2 := ⟨(δ * ε) • v.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
        exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp v.2) hr₀_pos.le).trans (by simpa using hr₀_le1))⟩
      have he' : (L_st.shiftFrame 0 (δ * ε) hr₀_pos hb₀).framing (w, v) = L_st.framing (w, v') := by
        change L_st.framing (w, ⟨0 + (δ * ε) • v.1, _⟩) = L_st.framing (w, v')
        exact congrArg L_st.framing (Prod.ext rfl (Subtype.ext (by simp [v'])))
      rw [he', ← L_st.extMap_eq w v']
    exact hclean (hfeq ▸ hhit)
  obtain ⟨N, hNε₁, hNε₂, hNψ₁, hNψ₂, hNinj₁, hNinj₂, hNbox₁, hNbox₂⟩ :=
    hbuild δ hδ hδ_le₀ ε hε hε_le₀ Φ_δ Ψ_δ hΦ hΨ hb₀ hb₁ hb₂ hr₀_pos
  have hN_box1_mem (w : SphereS2) (hw : |w.1 2 - 1 / 2| ≤ 1 / 8) :
      Bl.D₁.Φ_final δ (neckModelMapZ (1 / 2) ε (w.1, 0)) ∈ step3GuideBox ρ_b1 :=
    hNbox₁ _ (Bl.D₁.neck_source_mem_cyl (Or.inl rfl) hε hεD₁ w 0 (hw.trans (by norm_num)) (by simp; norm_num))
  have hN_box2_mem (w : SphereS2) (hw : |w.1 2 + 1 / 2| ≤ 1 / 8) :
      Bl.D₂.Φ_final δ (neckModelMapZ (-1 / 2) ε (w.1, 0)) ∈ step3GuideBox ρ_b2 :=
    hNbox₂ _ (Bl.D₂.neck_source_mem_cyl (Or.inr rfl) hε hεD₂ w 0
      (by simpa [show (-1 / 2 : ℝ) = -(1 / 2) by ring, sub_neg_eq_add] using hw.trans (by norm_num))
      (by simp; norm_num))
  have havoid1 : ∀ w₁ w₂ : SphereS2, |w₁.1 2 - 1 / 2| ≤ 1 / 8 →
      (|w₂.1 2| < 3 / 8 ∨ 5 / 8 < w₂.1 2 ∨ w₂.1 2 < -5 / 8) →
      N.toAnnularCInfFramedSphere.core w₁ ≠ N.toAnnularCInfFramedSphere.core w₂ := by
    intro w₁ w₂ hw₁ hw₂ hEq
    have hw1_ext := N.core_eq_neck1_extended w₁ (hw₁.trans_lt (by norm_num))
    rw [hNε₁, hNψ₁] at hw1_ext
    dsimp only [Function.comp_apply] at hw1_ext
    have hz1_box : Bl.D₁.Φ_final δ (neckModelMapZ (1 / 2) ε (w₁.1, 0)) ∈ step3GuideBox ρ_b1 := hN_box1_mem w₁ hw₁
    have hz1_U : Bl.D₁.Φ_final δ (neckModelMapZ (1 / 2) ε (w₁.1, 0)) ∈ Metric.thickening Bl.ρ'₁ step3GuideAxis :=
      hbox1_sub hz1_box
    have hw1_notK : N.toAnnularCInfFramedSphere.core w₁ ∉ K₁_out := by
      rw [hw1_ext]; exact hρb1_cl ⟨_, ⟨hz1_box.1.le, hz1_box.2.1.le, hz1_box.2.2.le⟩, rfl⟩
    have hw2_ne0 : w₂.1 ≠ 0 := by
      intro h; have := mem_sphere_zero_iff_norm.mp w₂.2; rw [h, norm_zero] at this; norm_num at this
    rcases hw₂ with hM | hN | hS
    · let b : SphereS2 := ⟨doubleBeltMid w₂.1, doubleBeltMid_mem_sphere (hM.trans (by norm_num))⟩
      let b₀ : SphereS2 := Ψ_δ.toHomeomorph b
      have hcore2 : N.toAnnularCInfFramedSphere.core w₂ = L_al.core b₀ := by
        change N.extMapRaw (w₂.1, 0) = _
        rw [N.extMapRaw_eq_mid hw2_ne0 (by rw [unitVec3_of_mem_sphere w₂.2]; linarith [(abs_lt.mp hM).1])
          (by rw [unitVec3_of_mem_sphere w₂.2]; linarith [(abs_lt.mp hM).2]) (by norm_num),
          unitVec3_of_mem_sphere w₂.2]
        change (L_st.shiftFrame 0 (δ * ε) hr₀_pos hb₀).extMap (b.1, z₀.1) = _
        rw [(L_st.shiftFrame 0 (δ * ε) hr₀_pos hb₀).extMap_eq b z₀]
        change (L_st.shiftFrame 0 (δ * ε) hr₀_pos hb₀).core b = _
        rw [annular_shiftFrame_zero_core_eq_Swarm]; rfl
      by_cases hlat : b₀.1 2 ≤ 1 - η₁L
      · exact hw1_notK (hEq ▸ hcore2 ▸ Or.inr ⟨b₀, hlat, rfl⟩)
      · push Not at hlat
        obtain ⟨hq_lt, hq_inv⟩ := hpat₁L b₀ hlat
        let q := neckPolarGnomonic b₀.1
        have hq_ball : euc4IncL_A6 q ∈ Metric.ball (0 : Euc4) Bl.D₁.r_H := by
          rw [mem_ball_zero_iff, euc4IncL_A6_norm_Swarm]; exact hq_lt.trans_le ha₁L_le
        obtain ⟨hH1_U, hH1_eq⟩ := Bl.hD₁_H1 (euc4IncL_A6 q) hq_ball
        have hE_eq : Bl.E'₁ (Bl.D₁.Φ_final δ (neckModelMapZ (1 / 2) ε (w₁.1, 0))) =
            Bl.E'₁ (Bl.D₁.H₁ (euc4IncL_A6 q)) := by
          rw [← hw1_ext, hEq, hcore2, hH1_eq]
          unfold step3CapFrameMap
          rw [euc4PrjL_A6_apply, euc4PrjR_A6_apply, euc4IncL_A6_apply, euc4ToEuc2Prod_euc2ProdToEuc4,
            map_zero, add_zero, hq_inv]
          exact (L_al.extMap_eq b₀ z₀).symm
        have hΦ_eq := Bl.hE'₁_inj hz1_U hH1_U hE_eq
        exact hiso₁L δ hδ hδ_d1L ε hε hεD₁ w₁ hw₁ q b hq_lt
          (by change 2 * w₂.1 2 < 3 / 4; linarith [(abs_lt.mp hM).2])
          (hq_inv.trans (hΨ b.1)) hΦ_eq
    · let b : SphereS2 := ⟨doubleCapNorth w₂.1, doubleCapNorth_mem_sphere (by linarith)⟩
      let b₀ : SphereS2 := Φ_δ.toHomeomorph b
      have hcore2 : N.toAnnularCInfFramedSphere.core w₂ = gP₀.core b₀ := by
        change N.extMapRaw (w₂.1, 0) = _
        rw [N.extMapRaw_eq_north hw2_ne0 (by rw [unitVec3_of_mem_sphere w₂.2]; linarith) (by norm_num),
          unitVec3_of_mem_sphere w₂.2]
        change (((G₀.reparamS2 Φ_δ).shiftFrame v₁ (δ * ε) hr₀_pos hb₁)).extMap (b.1, z₀.1) = _
        rw [(((G₀.reparamS2 Φ_δ).shiftFrame v₁ (δ * ε) hr₀_pos hb₁)).extMap_eq b z₀]
        change ((G₀.reparamS2 Φ_δ).shiftFrame v₁ (δ * ε) hr₀_pos hb₁).core b = _
        rw [hgP₀_def]
        exact DFunLike.congr_fun (annular_reparamS2_shiftFrame_core_eq_Swarm G₀ Φ_δ v₁ hr₀_pos hb₁
          (by linarith) (by linarith)).1 b
      by_cases hlat : -1 + η₁G ≤ b₀.1 2
      · exact hw1_notK (hEq ▸ hcore2 ▸ Or.inl ⟨b₀, hlat, rfl⟩)
      · push Not at hlat
        obtain ⟨hq_lt, hq_inv⟩ := hpat₁G b₀ hlat
        let q := neckSouthStereo b₀.1
        have hq_ball : euc4IncL_A6 q ∈ Metric.ball (0 : Euc4) Bl.D₁.r_H := by
          rw [mem_ball_zero_iff, euc4IncL_A6_norm_Swarm]; exact hq_lt.trans_le ha₁G_le
        obtain ⟨hH0_U, hH0_eq⟩ := Bl.hD₁_H0 (euc4IncL_A6 q) hq_ball
        have hE_eq : Bl.E'₁ (Bl.D₁.Φ_final δ (neckModelMapZ (1 / 2) ε (w₁.1, 0))) =
            Bl.E'₁ (Bl.D₁.H₀ (euc4IncL_A6 q)) := by
          rw [← hw1_ext, hEq, hcore2, hH0_eq]
          unfold step3CapFrameMap
          rw [euc4PrjL_A6_apply, euc4PrjR_A6_apply, euc4IncL_A6_apply, euc4ToEuc2Prod_euc2ProdToEuc4,
            map_zero, add_zero, hq_inv, hgP₀_core b₀]
          exact (G₀.extMap_eq b₀ ⟨v₁, hv₁_cl⟩).symm
        have hΦ_eq := Bl.hE'₁_inj hz1_U hH0_U hE_eq
        exact hiso₁G δ hδ hδ_d1G ε hε hεD₁ w₁ hw₁ q b hq_lt
          (doubleCapLatNorth_gt_neg_quarter_Swarm hN)
          (hq_inv.trans (hΦ b.1)) hΦ_eq
    · let b : SphereS2 := ⟨doubleCapSouth w₂.1, doubleCapSouth_mem_sphere (by linarith)⟩
      have hcore2 : N.toAnnularCInfFramedSphere.core w₂ ∈ Set.range gN_raw.core := by
        change N.extMapRaw (w₂.1, 0) ∈ _
        rw [N.extMapRaw_eq_south hw2_ne0 (by rw [unitVec3_of_mem_sphere w₂.2]; linarith) (by norm_num),
          unitVec3_of_mem_sphere w₂.2]
        change ((((G₀.reparamS2 Φ_δ).shiftFrame v₂ (δ * ε) hr₀_pos hb₂).reverseOrientZ4D)).extMap (b.1, z₀.1) ∈ _
        rw [((((G₀.reparamS2 Φ_δ).shiftFrame v₂ (δ * ε) hr₀_pos hb₂).reverseOrientZ4D)).extMap_eq b z₀]
        refine ⟨Φ_δ.toHomeomorph (reflectZSphereS2 b), ?_⟩
        rw [hgN_core]
        change G₀.framing (Φ_δ.toHomeomorph (reflectZSphereS2 b), ⟨v₂, _⟩) =
          G₀.framing (Φ_δ.toHomeomorph (reflectZSphereS2 b), ⟨v₂ + (δ * ε) • reflectV0Euc2CLE 0, _⟩)
        exact congrArg G₀.framing (Prod.ext rfl (Subtype.ext (by simp [reflectV0Euc2CLE_zero])))
      exact Set.disjoint_left.mp hVg_obs₁ (subset_closure (Bl.hE'₁_V ⟨_, hz1_U, hw1_ext.symm⟩))
        (hEq ▸ hobs₁_gN hcore2)
  have havoid2 : ∀ w₁ w₂ : SphereS2, |w₁.1 2 + 1 / 2| ≤ 1 / 8 →
      (|w₂.1 2| < 3 / 8 ∨ 5 / 8 < w₂.1 2 ∨ w₂.1 2 < -5 / 8) →
      N.toAnnularCInfFramedSphere.core w₁ ≠ N.toAnnularCInfFramedSphere.core w₂ := by
    intro w₁ w₂ hw₁ hw₂ hEq
    have hw1_ext := N.core_eq_neck2_extended w₁ (hw₁.trans_lt (by norm_num))
    rw [hNε₂, hNψ₂] at hw1_ext
    dsimp only [Function.comp_apply] at hw1_ext
    have hz1_box : Bl.D₂.Φ_final δ (neckModelMapZ (-1 / 2) ε (w₁.1, 0)) ∈ step3GuideBox ρ_b2 := hN_box2_mem w₁ hw₁
    have hz1_U : Bl.D₂.Φ_final δ (neckModelMapZ (-1 / 2) ε (w₁.1, 0)) ∈ Metric.thickening Bl.ρ'₂ step3GuideAxis :=
      hbox2_sub hz1_box
    have hw1_notK : N.toAnnularCInfFramedSphere.core w₁ ∉ K₂_out := by
      rw [hw1_ext]; exact hρb2_cl ⟨_, ⟨hz1_box.1.le, hz1_box.2.1.le, hz1_box.2.2.le⟩, rfl⟩
    have hw2_ne0 : w₂.1 ≠ 0 := by
      intro h; have := mem_sphere_zero_iff_norm.mp w₂.2; rw [h, norm_zero] at this; norm_num at this
    rcases hw₂ with hM | hN | hS
    · let b : SphereS2 := ⟨doubleBeltMid w₂.1, doubleBeltMid_mem_sphere (hM.trans (by norm_num))⟩
      let b₀ : SphereS2 := Ψ_δ.toHomeomorph b
      have hcore2 : N.toAnnularCInfFramedSphere.core w₂ = L_al.core b₀ := by
        change N.extMapRaw (w₂.1, 0) = _
        rw [N.extMapRaw_eq_mid hw2_ne0 (by rw [unitVec3_of_mem_sphere w₂.2]; linarith [(abs_lt.mp hM).1])
          (by rw [unitVec3_of_mem_sphere w₂.2]; linarith [(abs_lt.mp hM).2]) (by norm_num),
          unitVec3_of_mem_sphere w₂.2]
        change (L_st.shiftFrame 0 (δ * ε) hr₀_pos hb₀).extMap (b.1, z₀.1) = _
        rw [(L_st.shiftFrame 0 (δ * ε) hr₀_pos hb₀).extMap_eq b z₀]
        change (L_st.shiftFrame 0 (δ * ε) hr₀_pos hb₀).core b = _
        rw [annular_shiftFrame_zero_core_eq_Swarm]; rfl
      by_cases hlat : -1 + η₂L ≤ b₀.1 2
      · exact hw1_notK (hEq ▸ hcore2 ▸ Or.inl ⟨b₀, hlat, rfl⟩)
      · push Not at hlat
        obtain ⟨hq_lt, hq_inv⟩ := hpat₂L b₀ hlat
        let q := neckPolarGnomonic b₀.1
        have hq_ball : euc4IncL_A6 q ∈ Metric.ball (0 : Euc4) Bl.D₂.r_H := by
          rw [mem_ball_zero_iff, euc4IncL_A6_norm_Swarm]; exact hq_lt.trans_le ha₂L_le
        obtain ⟨hH0_U, hH0_eq⟩ := Bl.hD₂_H0 (euc4IncL_A6 q) hq_ball
        have hE_eq : Bl.E'₂ (Bl.D₂.Φ_final δ (neckModelMapZ (-1 / 2) ε (w₁.1, 0))) =
            Bl.E'₂ (Bl.D₂.H₀ (euc4IncL_A6 q)) := by
          rw [← hw1_ext, hEq, hcore2, hH0_eq]
          unfold step3CapFrameMap
          rw [euc4PrjL_A6_apply, euc4PrjR_A6_apply, euc4IncL_A6_apply, euc4ToEuc2Prod_euc2ProdToEuc4,
            map_zero, add_zero, hq_inv]
          exact (L_al.extMap_eq b₀ z₀).symm
        have hΦ_eq := Bl.hE'₂_inj hz1_U hH0_U hE_eq
        exact hiso₂L δ hδ hδ_d2L ε hε hεD₂ w₁ hw₁ q b hq_lt
          (by change -3 / 4 < 2 * w₂.1 2; linarith [(abs_lt.mp hM).1])
          (hq_inv.trans (hΨ b.1)) hΦ_eq
    · let b : SphereS2 := ⟨doubleCapNorth w₂.1, doubleCapNorth_mem_sphere (by linarith)⟩
      have hcore2 : N.toAnnularCInfFramedSphere.core w₂ ∈ Set.range gP₀.core := by
        change N.extMapRaw (w₂.1, 0) ∈ _
        rw [N.extMapRaw_eq_north hw2_ne0 (by rw [unitVec3_of_mem_sphere w₂.2]; linarith) (by norm_num),
          unitVec3_of_mem_sphere w₂.2]
        change ((G₀.reparamS2 Φ_δ).shiftFrame v₁ (δ * ε) hr₀_pos hb₁).extMap (b.1, z₀.1) ∈ _
        rw [((G₀.reparamS2 Φ_δ).shiftFrame v₁ (δ * ε) hr₀_pos hb₁).extMap_eq b z₀]
        refine ⟨Φ_δ.toHomeomorph b, ?_⟩
        rw [hgP₀_def]
        exact (DFunLike.congr_fun (annular_reparamS2_shiftFrame_core_eq_Swarm G₀ Φ_δ v₁ hr₀_pos hb₁
          (by linarith) (by linarith)).1 b).symm
      exact Set.disjoint_left.mp hVg_obs₂ (subset_closure (Bl.hE'₂_V ⟨_, hz1_U, hw1_ext.symm⟩))
        (hEq ▸ hobs₂_gP hcore2)
    · let b : SphereS2 := ⟨doubleCapSouth w₂.1, doubleCapSouth_mem_sphere (by linarith)⟩
      let b_ref : SphereS2 := reflectZSphereS2 b
      let b₀ : SphereS2 := Φ_δ.toHomeomorph b_ref
      have hcore2 : N.toAnnularCInfFramedSphere.core w₂ = gN_raw.core b₀ := by
        change N.extMapRaw (w₂.1, 0) = _
        rw [N.extMapRaw_eq_south hw2_ne0 (by rw [unitVec3_of_mem_sphere w₂.2]; linarith) (by norm_num),
          unitVec3_of_mem_sphere w₂.2]
        change ((((G₀.reparamS2 Φ_δ).shiftFrame v₂ (δ * ε) hr₀_pos hb₂).reverseOrientZ4D)).extMap (b.1, z₀.1) = _
        rw [((((G₀.reparamS2 Φ_δ).shiftFrame v₂ (δ * ε) hr₀_pos hb₂).reverseOrientZ4D)).extMap_eq b z₀]
        rw [hgN_core b₀]
        change G₀.framing (Φ_δ.toHomeomorph b_ref, ⟨v₂ + (δ * ε) • reflectV0Euc2CLE 0, _⟩) =
          G₀.framing (Φ_δ.toHomeomorph b_ref, ⟨v₂, _⟩)
        exact congrArg G₀.framing (Prod.ext rfl (Subtype.ext (by simp [reflectV0Euc2CLE_zero])))
      have hbref_z : -1 / 4 < b_ref.1 2 := by
        have hinv (y : Euc 3) : reflectZEuc3CLE (reflectZEuc3CLE y) = y := by
          ext i; fin_cases i <;> simp [reflectZEuc3CLE]
        have h1 : b_ref.1 = doubleCapNorth (reflectZEuc3CLE w₂.1) := by
          change reflectZEuc3CLE (doubleCapSouth w₂.1) = _
          unfold doubleCapSouth; rw [hinv]
        rw [h1]
        exact doubleCapLatNorth_gt_neg_quarter_Swarm (by change 5 / 8 < -w₂.1 2; linarith)
      by_cases hlat : -1 + η₂G ≤ b₀.1 2
      · exact hw1_notK (hEq ▸ hcore2 ▸ Or.inr ⟨b₀, hlat, rfl⟩)
      · push Not at hlat
        obtain ⟨hq_lt, hq_inv⟩ := hpat₂G b₀ hlat
        let q := neckSouthStereo b₀.1
        have hq_ball : euc4IncL_A6 q ∈ Metric.ball (0 : Euc4) Bl.D₂.r_H := by
          rw [mem_ball_zero_iff, euc4IncL_A6_norm_Swarm]; exact hq_lt.trans_le ha₂G_le
        obtain ⟨hH1_U, hH1_eq⟩ := Bl.hD₂_H1 (euc4IncL_A6 q) hq_ball
        have hE_eq : Bl.E'₂ (Bl.D₂.Φ_final δ (neckModelMapZ (-1 / 2) ε (w₁.1, 0))) =
            Bl.E'₂ (Bl.D₂.H₁ (euc4IncL_A6 q)) := by
          rw [← hw1_ext, hEq, hcore2, hH1_eq]
          unfold step3CapFrameMap
          rw [euc4PrjL_A6_apply, euc4PrjR_A6_apply, euc4IncL_A6_apply, euc4ToEuc2Prod_euc2ProdToEuc4,
            map_zero, add_zero, hq_inv, hgN_core b₀]
          exact (G₀.extMap_eq b₀ ⟨v₂, hv₂_cl⟩).symm
        have hΦ_eq := Bl.hE'₂_inj hz1_U hH1_U hE_eq
        exact hiso₂G δ hδ hδ_d2G ε hε hεD₂ w₁ hw₁ q b_ref hq_lt hbref_z
          (hq_inv.trans (hΦ b_ref.1)) hΦ_eq
  exact ⟨{
    δ := δ, ε := ε, hδ := hδ, hδ1 := hδ1, hε := hε, hεD₁ := hεD₁, hεD₂ := hεD₂,
    hr₀ := hr₀_pos, hb₀ := hb₀, hb₁ := hb₁, hb₂ := hb₂, hr_pole := hr₀_pole,
    Φ_δ := Φ_δ, Φ_δ_inv := Φ_δ_inv, Ψ_δ := Ψ_δ,
    hΦ := hΦ, hΦi := hΦi, hΨ := hΨ, hΨN := hΨN, hΨS := hΨS, hΨeq := hΨeq,
    hL_mid_clean := hL_mid_clean,
    ρ_b1 := ρ_b1, ρ_b2 := ρ_b2, hρb1 := hρb1, hρb2 := hρb2, N := N,
    hNε₁ := hNε₁, hNε₂ := hNε₂, hNψ₁ := hNψ₁, hNψ₂ := hNψ₂,
    hNinj₁ := hNinj₁, hNinj₂ := hNinj₂, hNbox₁ := hNbox₁, hNbox₂ := hNbox₂,
    hbox1_sub := hbox1_sub, hbox2_sub := hbox2_sub,
    hsh1_nz := hsh1_nz, hsh2_nz := hsh2_nz,
    havoid1 := havoid1, havoid2 := havoid2 }⟩

set_option maxHeartbeats 6000000 in
/-- **Master Assembly Theorem**: Given any regular A7 attaching-sphere dual package
`G_dual` (from `exists_step3_fingerMoveProducer_regular_Swarm`) and any diagonal marks
`(θ_S, θ_T, p)`, constructs `Step3PreparedSmoothNeckWitness5D orient X.C X.S_big` on
the exact fixed raw geometry `X := step3_fixedRawGeometry A' (G_dual.toLocallyFiniteGeometry Col) hSP`. -/
theorem exists_step3_selectedA7RawNeckWitness_Swarm
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ_in : ControlRadius} (S : BoundedSpreadPure23Data5D hU D eU δ_in) :
    let M_mid := BKKPR20MiddleLevel5D S
    letI : ChartedSpace Euc4 M_mid :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    ∀ (orient : SmoothOrientation4D M_mid)
      (A' : BKKPR20Step2Data5D hU S.Wctrl orient)
      (G_dual : Step3GeometricDualPackage_A7 A'.belt A'.att)
      (_hG_reg : ∀ (a : A'.ι ⊕ A'.κ) (w : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((G_dual.dual a).framing (w, v)) ∘
          annularSphereLocalFramedMap4D (G_dual.dual a) w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))))
      (θ_S θ_T : A'.ι → SphereS2) (p : A'.ι → M_mid)
      (hpS : ∀ i, (A'.belt i).core (θ_S i) = p i)
      (hpT : ∀ i, (A'.att (A'.perm i)).core (θ_T i) = p i)
      (hdiag : ∀ i, manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (A'.belt i) (θ_S i))
        (annularSphereLocalCoreMap4D (A'.att (A'.perm i)) (θ_T i))
        (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)) = 1),
      let Col := Classical.choice
        (exists_step3_outerCollarAvoidingDuals_5d A' G_dual θ_S θ_T p hpS hpT hdiag)
      let F := G_dual.toLocallyFiniteGeometry Col
      let X := step3_fixedRawGeometry A' F
        (isSmoothStablyParallelizable4D_regularLevel_cappedCylinder
          S.F_self_smooth_int S.regular_level_five_halves)
      Nonempty (Step3PreparedSmoothNeckWitness5D orient X.C X.S_big) := by
  let M_mid := BKKPR20MiddleLevel5D S
  let : ChartedSpace Euc4 M_mid :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  dsimp only
  intro orient A' G_dual hG_reg θ_S θ_T p hpS hpT hdiag
  classical
  let : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : LocallyCompactSpace M_mid := ChartedSpace.locallyCompactSpace Euc4 M_mid
  let z₀ : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  let Col := Classical.choice
    (exists_step3_outerCollarAvoidingDuals_5d A' G_dual θ_S θ_T p hpS hpT hdiag)
  let F := G_dual.toLocallyFiniteGeometry Col
  have hSP := isSmoothStablyParallelizable4D_regularLevel_cappedCylinder
    S.F_self_smooth_int S.regular_level_five_halves
  let X := step3_fixedRawGeometry A' F hSP
  -- Step 1: Obtain locally finite prepared discs + canonical oriented Clifford tori `I_can`.
  obtain ⟨I_raw, hdisc_lf⟩ := exists_step3_fixedRawPreparedInput_locallyFinite A' F hSP
  have homit : ∀ k : Col.χ, (A'.att (Col.pairY k)).core (G_dual.s_dual (Sum.inr (Col.pairY k))) ∉
      X.C.φ k '' whitneyModelOuterThickOpen := fun k hm =>
    Set.disjoint_left.mp (Col.coll_disj_dual k (Sum.inr (Col.pairY k)))
      (subset_closure (X.hsub k hm))
      ⟨G_dual.pole (Sum.inr (Col.pairY k)), (G_dual.hit (Sum.inr (Col.pairY k))).symm⟩
  obtain ⟨I_can, hIcan_disc, hIcan_KW, hIcan_diag, a_pt, b_pt, R_arch,
      hR_lo, hR_hi, ha0, hb0, hy_ab, hz_ab, ha_pos, hLa_eq, hLb_eq, hL_arch_iff, hL_arch_signs⟩ :=
    canonical_preparedNeckInput_of_discs_oriented orient X.C X.S_big I_raw
      (fun _ => step3_zero_controlDiameter _ _) X.hbc A'.hatt_inj A'.hatt_bij
      (fun j => G_dual.s_dual (Sum.inr j)) homit
  have hdisc_lf_can : LocallyFinite (fun k => Set.range (I_can.discCInf k).framing) := by
    rw [hIcan_disc]; exact hdisc_lf
  -- Step 2: Align the two arch hits `(a_pt, b_pt)` to `(northPoleS2, southPoleS2)` once for all `k`.
  obtain ⟨Φ_al, hΦal_N, hΦal_S, hΦal_eq⟩ := exists_mobiusAlignHitPair a_pt b_pt ha0 hb0 hy_ab hz_ab ha_pos
  let L_al : Col.χ → AnnularCInfFramedSphere M_mid ∅ := fun k => (I_can.L k).reparamS2 Φ_al
  have hLal_N (k : Col.χ) : (L_al k).core northPoleS2 = X.C.φ k (step3CanonicalArchPt R_arch true) := by
    change (I_can.L k).core (Φ_al.toHomeomorph northPoleS2) = _
    rw [hΦal_N, hLa_eq k]; rfl
  have hLal_S (k : Col.χ) : (L_al k).core southPoleS2 = X.C.φ k (step3CanonicalArchPt R_arch false) := by
    change (I_can.L k).core (Φ_al.toHomeomorph southPoleS2) = _
    rw [hΦal_S, hLb_eq k]; rfl
  have hLal_bij (k : Col.χ) := (I_can.L k).reparamS2_bijective_fderiv Φ_al (I_can.L_bij k)
  have hLal_arch (k : Col.χ) (w : SphereS2) :
      (L_al k).core w ∈ Set.range (A'.att (Col.pairY k)).core ↔ w = northPoleS2 ∨ w = southPoleS2 := by
    change (I_can.L k).core (Φ_al.toHomeomorph w) ∈ _ ↔ _
    rw [hL_arch_iff k, ← hΦal_N, ← hΦal_S]
    simp only [Φ_al.toHomeomorph.injective.eq_iff]
  have hLal_signs (k : Col.χ) : ∃ qN qS : SphereS2,
      (A'.att (Col.pairY k)).core qN = (L_al k).core northPoleS2 ∧
      (A'.att (Col.pairY k)).core qS = (L_al k).core southPoleS2 ∧
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) qN)
        (annularSphereLocalCoreMap4D (L_al k) northPoleS2) (sphereLocalCoord4D qN) (sphereLocalCoord4D northPoleS2) ≠ 0 ∧
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) qN)
        (annularSphereLocalCoreMap4D (L_al k) northPoleS2) (sphereLocalCoord4D qN) (sphereLocalCoord4D northPoleS2) =
      -manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) qS)
        (annularSphereLocalCoreMap4D (L_al k) southPoleS2) (sphereLocalCoord4D qS) (sphereLocalCoord4D southPoleS2) := by
    obtain ⟨qN, qS, hqN, hqS, hne, hopp⟩ := hL_arch_signs k
    refine ⟨qN, qS, by change _ = (I_can.L k).core (Φ_al.toHomeomorph northPoleS2); rw [hΦal_N]; exact hqN,
      by change _ = (I_can.L k).core (Φ_al.toHomeomorph southPoleS2); rw [hΦal_S]; exact hqS, ?_, ?_⟩
    · rw [manifoldTransverseSign4D_annular_reparamS2_right orient _ (I_can.L k) Φ_al _ northPoleS2
        (by rw [annularSphereLocalCoreMap4D_apply_coord, hΦal_N]; exact hqN), hΦal_N]
      exact hne
    · rw [manifoldTransverseSign4D_annular_reparamS2_right orient _ (I_can.L k) Φ_al _ northPoleS2
        (by rw [annularSphereLocalCoreMap4D_apply_coord, hΦal_N]; exact hqN),
        manifoldTransverseSign4D_annular_reparamS2_right orient _ (I_can.L k) Φ_al _ southPoleS2
        (by rw [annularSphereLocalCoreMap4D_apply_coord, hΦal_S]; exact hqS), hΦal_N, hΦal_S]
      exact hopp
  choose qN qS hqN_eq hqS_eq hsLN_ne hsLN_opp using hLal_signs
  -- Target transverse sign = south L-hit sign (`= - north L-hit sign`); target frame sign = L_al's intrinsic frame sign!
  let targetSign : Col.χ → ℤ := fun k =>
    manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (qS k))
      (annularSphereLocalCoreMap4D (L_al k) southPoleS2) (sphereLocalCoord4D (qS k)) (sphereLocalCoord4D southPoleS2)
  let targetFrameSign : Col.χ → ℤ := fun k => step3AnnularFrameSign orient (L_al k) northPoleS2 z₀
  have htSign_pm : ∀ k, targetSign k = 1 ∨ targetSign k = -1 := fun k => by
    have hnz : targetSign k ≠ 0 := by intro h; apply hsLN_ne k; rw [hsLN_opp k]; change -targetSign k = 0; rw [h]; norm_num
    unfold targetSign manifoldTransverseSign4D transverseSign at hnz ⊢
    dsimp only at hnz ⊢
    set p₀ := annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (qS k) (sphereLocalCoord4D (qS k))
    have hc := orient.chartSign_eq_pm_one (chartAt Euc4 p₀)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) p₀) p₀ (mem_chart_source Euc4 p₀)
    set d := LinearMap.det (transverseDiffMap (by norm_num : 2 + 2 = 4)
      (chartAt Euc4 p₀ ∘ annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (qS k))
      (chartAt Euc4 p₀ ∘ annularSphereLocalCoreMap4D (L_al k) southPoleS2)
      (sphereLocalCoord4D (qS k)) (sphereLocalCoord4D southPoleS2)).toLinearMap
    rcases lt_trichotomy d 0 with h | h | h <;> rcases hc with hc | hc <;>
      simp [h, not_lt_of_ge h.le, hc] at hnz ⊢
  have htFrame_pm : ∀ k, targetFrameSign k = 1 ∨ targetFrameSign k = -1 := fun k => by
    have hreg := hLal_bij k northPoleS2 z₀
    have hnz : targetFrameSign k ≠ 0 := by
      unfold targetFrameSign step3AnnularFrameSign
      rw [step3MapFrameSign_ne_zero_iff]
      have hval : annularSphereLocalFramedMap4D (L_al k) northPoleS2
          (euc2ProdToEuc4 (sphereLocalCoord4D northPoleS2, z₀.1)) = (L_al k).framing (northPoleS2, z₀) := by
        dsimp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]
        exact (L_al k).extMap_eq northPoleS2 z₀
      rw [hval]; exact hreg
    rw [show targetFrameSign k = _ from step3AnnularFrameSign_eq_det orient (L_al k) northPoleS2 z₀ hreg] at hnz ⊢
    set p₀ := (L_al k).framing (northPoleS2, z₀)
    have hc := orient.chartSign_eq_pm_one (chartAt Euc4 p₀)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) p₀) p₀ (mem_chart_source Euc4 p₀)
    rcases hc with hc | hc <;> by_cases hd : 0 < step3FrameDet (L_al k) northPoleS2 z₀ <;> simp [hc, hd]
  -- Step 3: Build generic paired partner spheres `P` aligned to `targetSign` and `targetFrameSign`!
  have hdisc_bdy_sub : ∀ l : Col.χ, Set.range (X.C.b_int l).map ⊆
      ⋃ m, closure (Col.C.φ m '' whitneyModelOuterThickOpen) := fun l => by
    rintro _ ⟨q, rfl⟩
    exact mem_iUnion.mpr ⟨l, subset_closure (X.hsub l ⟨whitneyInnerParam q.1,
      whitneyModelOuterCollar_subset_outerThickOpen' (whitneyInnerParam_mem_outerCollar_of_attaching q), rfl⟩)⟩
  obtain ⟨P⟩ := exists_step3_genericPairedPartners_Swarm orient G_dual Col
    (fun j => hG_reg (Sum.inr j)) A'.hatt_inj I_can.discCInf
    (hdisc_lf_can.subset fun l => (I_can.discCInf l).range_core_subset)
    (fun l i => Set.disjoint_left.mpr fun _ h1 h2 => by
      rcases h1 with ⟨u, rfl⟩
      exact I_can.disc_core_avoid_originalSpheres X.hbs l u (mem_iUnion.mpr ⟨i, h2⟩))
    hdisc_bdy_sub targetSign targetFrameSign htSign_pm htFrame_pm
  -- Unreversed negative partner shift `gN_raw k` (same core range as `P.gN₀ k`, south pole hits `att (pairY k)`!)
  let gN_raw : Col.χ → AnnularCInfFramedSphere M_mid ∅ := fun k =>
    (P.G₀ k).shiftFrame (P.v₂ k) (P.ρ_pole k / 4) (by linarith [P.hρ_pos k]) (by linarith [P.hv₂_lt k, P.hρ_le k])
  have hgN_eq (k : Col.χ) : P.gN₀ k = (gN_raw k).reverseOrientZ4D := P.hgN₀_def k
  let G_fam : Col.χ × Bool → AnnularCInfFramedSphere M_mid ∅ := fun q => if q.2 then P.gP₀ q.1 else gN_raw q.1
  let lp : Col.χ × Bool → SphereS2 := fun q => if q.2 then northPoleS2 else southPoleS2
  let gp : Col.χ × Bool → SphereS2 := fun _ => southPoleS2
  let v_of : Col.χ × Bool → Euc 2 := fun q => if q.2 then P.v₁ q.1 else P.v₂ q.1
  have hv_of_lt (q : Col.χ × Bool) : ‖v_of q‖ < P.ρ_pole q.1 / 2 := by
    rcases q with ⟨k, b⟩; cases b with
    | true => exact P.hv₁_lt k
    | false => exact P.hv₂_lt k
  have hv_of_cl (q : Col.χ × Bool) : v_of q ∈ Metric.closedBall (0 : Euc 2) 1 := by
    rw [mem_closedBall_zero_iff]; linarith [hv_of_lt q, P.hρ_le q.1]
  have hGfam_core (q : Col.χ × Bool) (w : SphereS2) :
      (G_fam q).core w = (P.G₀ q.1).framing (w, ⟨v_of q, hv_of_cl q⟩) := by
    rcases q with ⟨k, b⟩; cases b
    · change (P.G₀ k).framing (w, ⟨P.v₂ k + (P.ρ_pole k / 4) • 0, _⟩) =
        (P.G₀ k).framing (w, ⟨P.v₂ k, _⟩)
      exact congrArg (P.G₀ k).framing (Prod.ext rfl (Subtype.ext (by simp)))
    · change (P.gP₀ k).core w = (P.G₀ k).framing (w, ⟨P.v₁ k, _⟩)
      rw [P.hgP₀_def k]
      change (P.G₀ k).framing (w, ⟨P.v₁ k + (P.ρ_pole k / 4) • 0, _⟩) = _
      exact congrArg (P.G₀ k).framing (Prod.ext rfl (Subtype.ext (by simp)))
  -- Step 4: Construct the oriented guide tube family for all `q : Col.χ × Bool`!
  let L_pt : Col.χ × Bool → M_mid := fun q => (L_al q.1).core (lp q)
  let G_pt : Col.χ × Bool → M_mid := fun q => (G_fam q).core southPoleS2
  have hLpt_arch (q : Col.χ × Bool) : L_pt q = X.C.φ q.1 (step3CanonicalArchPt R_arch q.2) := by
    rcases q with ⟨k, b⟩; cases b with
    | true => exact hLal_N k
    | false => exact hLal_S k
  have hLpt_in (q : Col.χ × Bool) : L_pt q ∈ Set.range (X.S_sys.sph (Sum.inr (Col.pairY q.1))).core := by
    rw [X.hs, hLpt_arch q]; exact step3CanonicalArchPt_in_att X.C hR_lo hR_hi q.1 q.2
  have hGpt_in (q : Col.χ × Bool) : G_pt q ∈ Set.range (X.S_sys.sph (Sum.inr (Col.pairY q.1))).core := by
    rw [X.hs]; change (G_fam q).core southPoleS2 ∈ Set.range (A'.att (Col.pairY q.1)).core
    rw [hGfam_core q southPoleS2]
    exact (P.hG₀_pole_unique q.1 ⟨v_of q, hv_of_cl q⟩ (by linarith [hv_of_lt q, P.hρ_pos q.1]) southPoleS2).mpr rfl
  have hLpt_good (q : Col.χ × Bool) : L_pt q ∉
      (⋃ j ∈ ({j : A'.ι ⊕ A'.κ | j ≠ Sum.inr (Col.pairY q.1)} : Set _), Set.range (X.S_sys.sph j).core) ∪
      X.S_sys.ObsCol := by
    rw [X.hs, hLpt_arch q, AnnularSphereCollarDualSystem.ObsCol]
    rintro (h1 | h2)
    · exact step3CanonicalArchPt_avoid_other X.C hR_lo hR_hi q.1 q.2 h1
    · exact step3CanonicalArchPt_avoid_small X.C hR_lo hR_hi q.1 q.2 (by simpa only [X.hc] using h2)
  have hGpt_good (q : Col.χ × Bool) : G_pt q ∉
      (⋃ j ∈ ({j : A'.ι ⊕ A'.κ | j ≠ Sum.inr (Col.pairY q.1)} : Set _), Set.range (X.S_sys.sph j).core) ∪
      X.S_sys.ObsCol := by
    rw [X.hs, show G_pt q = (P.G₀ q.1).framing (southPoleS2, ⟨v_of q, hv_of_cl q⟩) from hGfam_core q southPoleS2]
    rintro (h1 | h2)
    · rcases mem_iUnion₂.mp h1 with ⟨j, hj, hjm⟩
      exact P.hG₀_pole_avoid_other q.1 ⟨v_of q, hv_of_cl q⟩ (by linarith [hv_of_lt q, P.hρ_pos q.1]) southPoleS2 j hj hjm
    · rcases mem_iUnion.mp h2 with ⟨l, hl⟩
      rw [X.hc l] at hl
      exact Set.disjoint_left.mp (P.hG₀_disj_Ocol q.1) ⟨(southPoleS2, ⟨v_of q, hv_of_cl q⟩), rfl⟩
        (mem_iUnion.mpr ⟨l, subset_closure (X.hsub l (Set.image_mono whitneyModelOuterCollar_subset_outerThickOpen' hl))⟩)
  have hLpt_inj : Function.Injective L_pt := fun q₁ q₂ h => by
    rw [hLpt_arch q₁, hLpt_arch q₂] at h
    exact step3CanonicalArchPt_global_injective X.C hR_lo hR_hi h
  have hGpt_inj : Function.Injective G_pt := fun q₁ q₂ h => by
    change (G_fam q₁).core southPoleS2 = (G_fam q₂).core southPoleS2 at h
    rw [hGfam_core q₁, hGfam_core q₂] at h
    by_cases hk : q₁.1 = q₂.1
    · rcases q₁ with ⟨k₁, b₁⟩; rcases q₂ with ⟨k₂, b₂⟩; dsimp only at hk; subst hk
      have hv_eq := P.hG₀_pole_hits_inj k₁
        (by change ‖v_of (k₁, b₁)‖ < P.ρ_pole k₁; linarith [hv_of_lt (k₁, b₁), P.hρ_pos k₁])
        (by change ‖v_of (k₁, b₂)‖ < P.ρ_pole k₁; linarith [hv_of_lt (k₁, b₂), P.hρ_pos k₁]) h
      have hv_val : v_of (k₁, b₁) = v_of (k₁, b₂) := congrArg Subtype.val hv_eq
      cases b₁ <;> cases b₂
      · rfl
      · exact (P.hv_ne k₁ hv_val.symm).elim
      · exact (P.hv_ne k₁ hv_val).elim
      · rfl
    · exact (P.hG₀_pole_hits_disj q₁.1 q₂.1 hk _ _
        (by change ‖v_of q₁‖ < P.ρ_pole q₁.1; linarith [hv_of_lt q₁, P.hρ_pos q₁.1])
        (by change ‖v_of q₂‖ < P.ρ_pole q₂.1; linarith [hv_of_lt q₂, P.hρ_pos q₂.1]) h).elim
  have hLG_ne : ∀ q t, L_pt q ≠ G_pt t := fun q t h => by
    have hm1 : L_pt q ∈ ⋃ l, closure (Col.C.φ l '' whitneyModelOuterThickOpen) := by
      rw [hLpt_arch q]
      exact mem_iUnion.mpr ⟨q.1, subset_closure (X.hsub q.1 ⟨_, step3CanonicalArchPt_thick hR_lo hR_hi q.2, rfl⟩)⟩
    have hm2 : G_pt t ∈ Set.range (P.G₀ t.1).framing := by
      change (G_fam t).core southPoleS2 ∈ _; rw [hGfam_core t]; exact ⟨_, rfl⟩
    exact Set.disjoint_left.mp (P.hG₀_disj_Ocol t.1) hm2 (h ▸ hm1)
  obtain ⟨x_g, hxg_eq, hxg_reg, hxg_inj⟩ :=
    exists_step3NeckGuideEndpointParams X.S_sys (fun k => Sum.inr (Col.pairY k)) L_pt G_pt
      hLpt_in hGpt_in hLpt_good hGpt_good (step3NeckEndpoint_injective hLpt_inj hGpt_inj hLG_ne)
  have hfin_pair : ∀ i : A'.ι ⊕ A'.κ, {k : Col.χ | Sum.inr (Col.pairY k) = i}.Finite := fun i => by
    cases i with
    | inl _ => simp
    | inr j =>
      have hfin_c := Col.C.φ_lf.finite_nonempty_inter_compact (isCompact_range (A'.att j).core.continuous)
      refine hfin_c.subset fun k hk => ?_
      have hkj : Col.pairY k = j := Sum.inr.inj hk
      refine ⟨L_pt (k, true), ?_, ?_⟩
      · exact X.hsub k ⟨_, step3CanonicalArchPt_thick hR_lo hR_hi true, (hLpt_arch (k, true)).symm⟩
      · have hin := hLpt_in (k, true)
        rw [X.hs] at hin
        change L_pt (k, true) ∈ Set.range (A'.att (Col.pairY k)).core at hin
        rwa [hkj] at hin
  have hne_reg : ∀ i : A'.ι ⊕ A'.κ, (step3GuideRegion X.S_sys i).Nonempty := fun i => by
    refine ⟨G_dual.s_dual i, ?_⟩
    change (X.S_sys.sph i).core (G_dual.s_dual i) ∉ _
    rw [X.hs, AnnularSphereCollarDualSystem.ObsCol]
    rintro (h1 | h2)
    · exact G_dual.hit_out_sph i h1
    · rcases mem_iUnion.mp h2 with ⟨l, hl⟩
      rw [X.hc l] at hl
      exact Set.disjoint_left.mp (Col.coll_disj_dual l i)
        (subset_closure (X.hsub l (Set.image_mono whitneyModelOuterCollar_subset_outerThickOpen' hl)))
        ⟨G_dual.pole i, (G_dual.hit i).symm⟩
  have hproper_reg : ∀ i : A'.ι ⊕ A'.κ, (step3GuideRegion X.S_sys i)ᶜ.Nonempty := fun i => by
    cases i with
    | inl x =>
      refine ⟨θ_S x, ?_⟩
      change ¬ (X.S_sys.sph (Sum.inl x)).core (θ_S x) ∉ _
      rw [not_not, X.hs]
      left
      refine mem_iUnion₂.mpr ⟨Sum.inr (A'.perm x), by simp, θ_T x, ?_⟩
      change (A'.att (A'.perm x)).core (θ_T x) = (A'.belt x).core (θ_S x)
      rw [hpT x, hpS x]
    | inr y =>
      refine ⟨θ_T (A'.perm.symm y), ?_⟩
      change ¬ (X.S_sys.sph (Sum.inr y)).core (θ_T (A'.perm.symm y)) ∉ _
      rw [not_not, X.hs]
      left
      refine mem_iUnion₂.mpr ⟨Sum.inl (A'.perm.symm y), by simp, θ_S (A'.perm.symm y), ?_⟩
      change (A'.belt (A'.perm.symm y)).core (θ_S (A'.perm.symm y)) = (A'.att y).core (θ_T (A'.perm.symm y))
      rw [hpS (A'.perm.symm y), ← hpT (A'.perm.symm y), A'.perm.apply_symm_apply]
  have hLonly : ∀ (k : Col.χ) (w : SphereS2) (i : A'.ι ⊕ A'.κ),
      (L_al k).core w ∈ Set.range (X.S_sys.sph i).core →
      i = Sum.inr (Col.pairY k) ∧ ∃ b : Bool, w = lp (k, b) := fun k w i hm => by
    rw [X.hs] at hm
    exact step3CanonicalL_only_hits X.C L_al lp hR_lo hR_hi
      (fun l u hu => hIcan_KW l (Φ_al.toHomeomorph u) z₀ hu)
      (fun q => hLpt_arch q)
      (fun l u hu => by rcases (hLal_arch l u).mp hu with rfl | rfl; exact ⟨true, rfl⟩; exact ⟨false, rfl⟩)
      k w i hm
  have hGonly : ∀ (q : Col.χ × Bool) (w : SphereS2) (i : A'.ι ⊕ A'.κ),
      (G_fam q).core w ∈ Set.range (X.S_sys.sph i).core →
      i = Sum.inr (Col.pairY q.1) ∧ w = southPoleS2 := fun q w i hm => by
    rw [X.hs, hGfam_core q w] at hm
    have hv_lt : ‖(⟨v_of q, hv_of_cl q⟩ : ClosedD2).1‖ < P.ρ_pole q.1 := by
      change ‖v_of q‖ < P.ρ_pole q.1; linarith [hv_of_lt q, P.hρ_pos q.1]
    have hi : i = Sum.inr (Col.pairY q.1) := by
      by_contra hne
      exact P.hG₀_pole_avoid_other q.1 ⟨v_of q, hv_of_cl q⟩ hv_lt w i hne hm
    subst hi
    exact ⟨rfl, (P.hG₀_pole_unique q.1 ⟨v_of q, hv_of_cl q⟩ hv_lt w).mp hm⟩
  have hLal_lf : LocallyFinite (fun k : Col.χ => Set.range (L_al k).core) :=
    Col.C.φ_lf.subset fun k _ ⟨w, hw⟩ => by
      rw [← hw]
      exact X.hsub k (I_can.L_sub_thick k ((I_can.L k).range_core_subset ⟨Φ_al.toHomeomorph w, rfl⟩))
  have hGfam_lf : LocallyFinite (fun q : Col.χ × Bool => Set.range (G_fam q).core) := by
    intro x
    obtain ⟨W, hW, hfin⟩ := P.hG₀_lf x
    refine ⟨W, hW, (hfin.prod (Set.finite_univ : (Set.univ : Set Bool).Finite)).subset ?_⟩
    rintro ⟨k, b⟩ ⟨y, ⟨w, rfl⟩, hyW⟩
    refine ⟨⟨(G_fam (k, b)).core w, ?_, hyW⟩, trivial⟩
    rw [hGfam_core (k, b) w]; exact ⟨_, rfl⟩
  let Disc : Set M_mid := ⋃ l : Col.χ, Set.range (I_can.discCInf l).core
  have hDisc_cl : IsClosed Disc :=
    (hdisc_lf_can.subset fun l => (I_can.discCInf l).range_core_subset).isClosed_iUnion
      fun l => (isCompact_range (I_can.discCInf l).core.continuous).isClosed
  have hDisc_disj : ∀ i : A'.ι ⊕ A'.κ, Disjoint Disc (Set.range (X.S_sys.sph i).core) := fun i => by
    rw [Set.disjoint_left, X.hs]
    rintro _ h1 h2
    rcases mem_iUnion.mp h1 with ⟨l, u, rfl⟩
    exact I_can.disc_core_avoid_originalSpheres X.hbs l u (mem_iUnion.mpr ⟨i, h2⟩)
  let UL : Col.χ × Bool → Set SphereS2 := fun q => if q.2 then {w | 0 < w.1 2} else {w | w.1 2 < 0}
  let UG : Col.χ × Bool → Set SphereS2 := fun _ => {w | w.1 2 < 0}
  have hUL_open : ∀ q, IsOpen (UL q) := fun q => by
    rcases q with ⟨k, b⟩; cases b
    · exact isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val) continuous_const
    · exact isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val)
  have hUG_open : ∀ q, IsOpen (UG q) := fun _ =>
    isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val) continuous_const
  have hUL_hit : ∀ q, lp q ∈ UL q := fun q => by
    rcases q with ⟨k, b⟩; cases b <;> simp [UL, lp, northPoleS2, southPoleS2]
  have hUG_hit : ∀ q, gp q ∈ UG q := fun _ => by simp [UG, gp, southPoleS2]
  obtain ⟨V_g, ρ_g, E_g, inv_g, ε_g, hVg_cpt, hVg_pw, hVg_lf, hVg_obs, hEg_prop⟩ :=
    exists_step3NeckGuideTubes_oriented orient X.S_sys (fun k => Sum.inr (Col.pairY k))
      L_al G_fam lp gp x_g hfin_pair hxg_inj hxg_reg hne_reg hproper_reg
      (fun q => by rw [hxg_eq q q.2]; simp [step3NeckEndpoint, L_pt])
      (fun q => by rcases q with ⟨k, b⟩; rw [hxg_eq (k, b) (!b)]; cases b <;> rfl)
      hLonly hGonly hLal_lf hGfam_lf Disc hDisc_cl hDisc_disj UL UG hUL_open hUG_open hUL_hit hUG_hit
  -- Step 5: Per `k`, verify endpoint signs and build the two twisted guide charts `(E'₁, D₁)` and `(E'₂, D₂)`!
  obtain ⟨hSS_cd, hSS_mem, hSS_0, τ_SS, hτSS_0, hτSS_cd, hτSS_bij, hτSS_ev⟩ := neckSouthStereoInv_regular_chart
  obtain ⟨hGN_cd, hGN_mem, hGN_0, τ_GN, hτGN_0, hτGN_cd, hτGN_bij, hτGN_ev⟩ := neckGnomonicInv_north_regular_chart
  obtain ⟨hGS_cd, hGS_mem, hGS_0, τ_GS, hτGS_0, hτGS_cd, hτGS_bij, hτGS_ev⟩ := neckGnomonicInv_south_regular_chart
  have hτSS_eq : neckSouthStereoInv =ᶠ[𝓝 (0 : Euc 2)] sphereLocalParam4D southPoleS2 ∘ neckSouthStereoTransition :=
    Filter.EventuallyEq.of_eq neckSouthStereoInv_eq_transition
  have hτGN_eq : neckGnomonicInv 1 =ᶠ[𝓝 (0 : Euc 2)] sphereLocalParam4D northPoleS2 ∘ gnomonicToStereoN northPoleS2 := by
    have hcap : neckGnomonicInv 1 = fun u => (gnomonicN u).1 := funext neckGnomonicInv_eq_gnomonicN
    have h := (eventuallyEq_sphereLocalParam4D_gnomonicToStereoN northPoleS2).symm
    have hhh (u : Euc 3) : householder3 northPoleU3 northPoleS2 u = u := by
      have hp : northPoleU3 = northPoleS2 := rfl; unfold householder3; rw [dite_eq_left hp]; rfl
    filter_upwards [h] with u hu
    change neckGnomonicInv 1 u = sphereLocalParam4D northPoleS2 (gnomonicToStereoN northPoleS2 u)
    rw [hcap, ← hu, hhh]
  have hτGS_eq : neckGnomonicInv (-1) =ᶠ[𝓝 (0 : Euc 2)] sphereLocalParam4D southPoleS2 ∘ gnomonicToStereoS southPoleS2 := by
    have hcap : neckGnomonicInv (-1) = fun u => (gnomonicS u).1 := funext neckGnomonicInv_eq_gnomonicS
    have h := (eventuallyEq_sphereLocalParam4D_gnomonicToStereoS southPoleS2).symm
    have hhh (u : Euc 3) : householder3 southPoleU3 southPoleS2 u = u := by
      have hp : southPoleU3 = southPoleS2 := rfl; unfold householder3; rw [dite_eq_left hp]; rfl
    filter_upwards [h] with u hu
    change neckGnomonicInv (-1) u = sphereLocalParam4D southPoleS2 (gnomonicToStereoS southPoleS2 u)
    rw [hcap, ← hu, hhh]
  -- Helper: Tube 1 and Tube 2 blends per `k`
  have hdet_id : LinearMap.det (ContinuousLinearEquiv.refl ℝ (Euc 2)).toLinearEquiv.toLinearMap = 1 :=
    LinearMap.det_id
  have hblends : ∀ k : Col.χ,
      Nonempty (Step3PerKBlends_Swarm (L_al k) (P.G₀ k) (P.v₁ k) (P.v₂ k)
        (A'.att (Col.pairY k)) (V_g (k, true)) (V_g (k, false)) (P.gP₀ k) (gN_raw k)) := by
    intro k
    let v₁_c : ClosedD2 := ⟨P.v₁ k, hv_of_cl (k, true)⟩
    let v₂_c : ClosedD2 := ⟨P.v₂ k, hv_of_cl (k, false)⟩
    have hL_fconst : step3AnnularFrameSign orient (L_al k) southPoleS2 z₀ = targetFrameSign k :=
      step3AnnularFrameSign_const orient (L_al k) (hLal_bij k) southPoleS2 northPoleS2 z₀ z₀
    have hG_fconst₁ : step3AnnularFrameSign orient (P.G₀ k) southPoleS2 v₁_c = targetFrameSign k :=
      (step3AnnularFrameSign_const orient (P.G₀ k) (P.hG₀_bij k) southPoleS2 southPoleS2 v₁_c z₀).trans (P.hG₀_frameSign k)
    have hG_fconst₂ : step3AnnularFrameSign orient (P.G₀ k) southPoleS2 v₂_c = targetFrameSign k :=
      (step3AnnularFrameSign_const orient (P.G₀ k) (P.hG₀_bij k) southPoleS2 southPoleS2 v₂_c z₀).trans (P.hG₀_frameSign k)
    -- Tube 1: `q = (k, true)`
    obtain ⟨hρ₁, hE₁, hEi₁, hEb₁, hEV₁, hVo₁, hI₁, hL₁, hR₁, hM₁, hE₁_p1, hE₁_m1, hSh₁, hε₁_pm, hε₁_sign⟩ :=
      hEg_prop (k, true)
    dsimp only [lp, gp, G_fam] at hE₁_p1 hE₁_m1
    simp only [ite_true] at hE₁_p1 hE₁_m1
    let F₁₀ := step3CapFrameMap (P.G₀ k) neckSouthStereoInv (P.v₁ k) (ContinuousLinearEquiv.refl ℝ (Euc 2))
    let F₁₁ := step3CapFrameMap (L_al k) (neckGnomonicInv 1) 0 reflectV1Euc2CLE
    obtain ⟨hF₁₀_sm, hF₁₀_0, hF₁₀_bij, _⟩ :=
      step3_capFrameMap_regular (P.G₀ k) southPoleS2 v₁_c (ContinuousLinearEquiv.refl ℝ (Euc 2))
        (P.hG₀_bij k southPoleS2 v₁_c) neckSouthStereoInv hSS_cd hSS_mem hSS_0 τ_SS hτSS_0 hτSS_cd hτSS_bij hτSS_ev
    obtain ⟨hF₁₁_sm, hF₁₁_0, hF₁₁_bij, _⟩ :=
      step3_capFrameMap_regular (L_al k) northPoleS2 z₀ reflectV1Euc2CLE
        (hLal_bij k northPoleS2 z₀) (neckGnomonicInv 1) hGN_cd hGN_mem hGN_0 τ_GN hτGN_0 hτGN_cd hτGN_bij hτGN_ev
    change F₁₀ 0 = (P.G₀ k).framing (southPoleS2, v₁_c) at hF₁₀_0
    change F₁₁ 0 = (L_al k).framing (northPoleS2, z₀) at hF₁₁_0
    have hF₁₀_E : F₁₀ 0 = E_g (k, true) (step3GuideAxisParam (-1)) := by
      rw [hF₁₀_0, hE₁_m1]; exact (hGfam_core (k, true) southPoleS2).symm
    have hF₁₁_E : F₁₁ 0 = E_g (k, true) (step3GuideAxisParam 1) := by
      rw [hF₁₁_0, hE₁_p1]; rfl
    have hF₁₀_hit_x : (F₁₀ ∘ euc4IncL_A6) 0 = (X.S_sys.sph (Sum.inr (Col.pairY k))).core (x_g (k, true) false) := by
      change F₁₀ 0 = _; rw [hF₁₀_0, hxg_eq (k, true) false]
      simp only [step3NeckEndpoint, Bool.true_eq_false, ite_false]
      exact (hGfam_core (k, true) southPoleS2).symm
    have hF₁₁_hit_x : (F₁₁ ∘ euc4IncL_A6) 0 = (X.S_sys.sph (Sum.inr (Col.pairY k))).core (x_g (k, true) true) := by
      change F₁₁ 0 = _; rw [hF₁₁_0, hxg_eq (k, true) true]
      simp only [step3NeckEndpoint, ite_true]; rfl
    have hqx₁L : x_g (k, true) true = qN k := by
      apply A'.hatt_inj (Col.pairY k)
      have h1 : (A'.att (Col.pairY k)).core (x_g (k, true) true) = (L_al k).core northPoleS2 := by
        have h := hxg_eq (k, true) true; rw [X.hs] at h
        simpa [step3NeckEndpoint, L_pt, lp, SmoothOuterCollarSystem.sph] using h
      exact h1.trans (hqN_eq k).symm
    have hA₁₀_eq : (fun u : Euc 2 => (P.G₀ k).extMap (sphereLocalParam4D southPoleS2 u, v₁_c.1)) =
        annularSphereLocalCoreMap4D (P.gP₀ k) southPoleS2 := by
      funext u; rw [P.hgP₀_def k]
      change (P.G₀ k).extMap (sphereLocalParam4D southPoleS2 u, P.v₁ k) =
        (P.G₀ k).extMap (sphereLocalParam4D southPoleS2 u, P.v₁ k + (P.ρ_pole k / 4) • 0)
      simp only [smul_zero, add_zero]
    have hs₁₀_val : manifoldTransverseSign4D orient (F₁₀ ∘ euc4IncL_A6)
        (fun v : Euc 2 => E_g (k, true) (step3GuideAxisParam (-1) + euc4IncR_A6 v)) 0 0 =
        ε_g (k, true) * (-targetSign k) := by
      have h1 := hε₁_sign false (F₁₀ ∘ euc4IncL_A6) 0 hF₁₀_hit_x
      simp only [Bool.false_eq_true, ite_false] at h1
      rw [h1, X.hs]
      have h2 := step3_capFrameMap_transverseSign_transport orient (P.G₀ k) southPoleS2 v₁_c
        (ContinuousLinearEquiv.refl ℝ (Euc 2)) neckSouthStereoInv neckSouthStereoTransition
        neckSouthStereoTransition_zero (neckSouthStereoTransition.differentiableAt)
        (by rw [det_neckSouthStereoTransition]; norm_num) hτSS_eq
        (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (x_g (k, true) false))
        (sphereLocalCoord4D (x_g (k, true) false))
      dsimp only at h2
      rw [det_neckSouthStereoTransition] at h2
      simp only [show ¬(0 : ℝ) < -1 / 4 by norm_num, ite_false] at h2
      change ε_g (k, true) * manifoldTransverseSign4D orient (F₁₀ ∘ euc4IncL_A6)
          (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (x_g (k, true) false)) 0 _ = _
      rw [h2, hA₁₀_eq]
      have hmeet : annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (x_g (k, true) false)
          (sphereLocalCoord4D (x_g (k, true) false)) =
          annularSphereLocalCoreMap4D (P.gP₀ k) southPoleS2 (sphereLocalCoord4D southPoleS2) := by
        rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]
        have h := hxg_eq (k, true) false; rw [X.hs] at h
        simpa [step3NeckEndpoint, G_pt, G_fam, SmoothOuterCollarSystem.sph] using h
      rw [manifoldTransverseSign4D_swap_s3b orient hmeet]
      have hts := (P.hG₀_shift_hit_sign k (P.v₁ k) (by linarith [P.hv₁_lt k, P.hρ_pos k])
        (P.ρ_pole k / 4) (by linarith [P.hρ_pos k]) (by linarith [P.hv₁_lt k, P.hρ_le k])).2
        (x_g (k, true) false) (by
          rw [← P.hgP₀_def k]
          have h := hxg_eq (k, true) false; rw [X.hs] at h
          simpa [step3NeckEndpoint, G_pt, G_fam, SmoothOuterCollarSystem.sph] using h)
      rw [← P.hgP₀_def k] at hts
      rw [hts]; ring
    have hs₁₁_val : manifoldTransverseSign4D orient (F₁₁ ∘ euc4IncL_A6)
        (fun v : Euc 2 => E_g (k, true) (step3GuideAxisParam 1 + euc4IncR_A6 v)) 0 0 =
        ε_g (k, true) * (-targetSign k) := by
      have h1 := hε₁_sign true (F₁₁ ∘ euc4IncL_A6) 0 hF₁₁_hit_x
      simp only [ite_true] at h1
      rw [h1, X.hs, hqx₁L]
      have h2 := step3_capFrameMap_transverseSign_transport orient (L_al k) northPoleS2 z₀
        reflectV1Euc2CLE (neckGnomonicInv 1) (gnomonicToStereoN northPoleS2)
        (gnomonicToStereoN_zero northPoleS2) ((contDiffAt_gnomonicToStereoN_zero northPoleS2).differentiableAt (by simp))
        (by rw [det_neckGnomonicToStereoN_zero]; norm_num) hτGN_eq
        (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (qN k)) (sphereLocalCoord4D (qN k))
      dsimp only at h2
      rw [det_neckGnomonicToStereoN_zero] at h2
      simp only [show (0 : ℝ) < 1 / 4 by norm_num, ite_true, one_mul] at h2
      change ε_g (k, true) * manifoldTransverseSign4D orient (F₁₁ ∘ euc4IncL_A6)
          (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (qN k)) 0 _ = _
      rw [h2]
      have hmeet : annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (qN k) (sphereLocalCoord4D (qN k)) =
          annularSphereLocalCoreMap4D (L_al k) northPoleS2 (sphereLocalCoord4D northPoleS2) := by
        rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hqN_eq k
      change ε_g (k, true) * manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (L_al k) northPoleS2)
          (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (qN k))
          (sphereLocalCoord4D northPoleS2) (sphereLocalCoord4D (qN k)) = _
      rw [manifoldTransverseSign4D_swap_s3b orient hmeet, hsLN_opp k]
    have hs₁₀_ne : manifoldTransverseSign4D orient (F₁₀ ∘ euc4IncL_A6)
        (fun v : Euc 2 => E_g (k, true) (step3GuideAxisParam (-1) + euc4IncR_A6 v)) 0 0 ≠ 0 := by
      rw [hs₁₀_val]
      rcases hε₁_pm with h | h <;> rcases htSign_pm k with hs | hs <;> simp [h, hs]
    have hframe₁_eq : step3MapFrameSign orient F₁₀ 0 = step3MapFrameSign orient F₁₁ 0 := by
      have hf0 := step3CapFrameMap_frameSign_Swarm orient (P.G₀ k) southPoleS2 v₁_c
        (ContinuousLinearEquiv.refl ℝ (Euc 2)) neckSouthStereoInv neckSouthStereoTransition
        neckSouthStereoTransition_zero neckSouthStereoTransition.differentiableAt hτSS_eq
        (P.hG₀_bij k southPoleS2 v₁_c) (by rw [det_neckSouthStereoTransition, hdet_id]; norm_num)
      have hf1 := step3CapFrameMap_frameSign_Swarm orient (L_al k) northPoleS2 z₀
        reflectV1Euc2CLE (neckGnomonicInv 1) (gnomonicToStereoN northPoleS2)
        (gnomonicToStereoN_zero northPoleS2) ((contDiffAt_gnomonicToStereoN_zero northPoleS2).differentiableAt (by simp))
        hτGN_eq (hLal_bij k northPoleS2 z₀) (by rw [det_neckGnomonicToStereoN_zero, det_reflectV1Euc2CLE]; norm_num)
      rw [det_neckSouthStereoTransition, hdet_id, hG_fconst₁] at hf0
      rw [det_neckGnomonicToStereoN_zero, det_reflectV1Euc2CLE] at hf1
      change step3MapFrameSign orient F₁₀ 0 = _ at hf0
      change step3MapFrameSign orient F₁₁ 0 = _ at hf1
      rw [hf0, hf1]; norm_num; rfl
    obtain ⟨E'₁, _inv'₁, ρ'₁, D₁, hρ'₁, hE'₁_sm, hE'₁_inj, hE'₁_bij, hE'₁_sub, hE'₁_m1, hE'₁_p1,
        hE'₁_sheet, hD₁_c0, hD₁_c1, hD₁_H0i, hD₁_H1i, hD₁_H0, hD₁_H1⟩ :=
      exists_step3_guideNeckBlend_Swarm orient hρ₁ (E_g (k, true)) (inv_g (k, true))
        hE₁ hEi₁ hEb₁ hVo₁ hI₁ hL₁ hR₁ hM₁ (by simpa only [X.hs] using hSh₁)
        F₁₀ F₁₁ hF₁₀_sm hF₁₁_sm hF₁₀_E hF₁₁_E hF₁₀_bij hF₁₁_bij hs₁₀_ne (hs₁₀_val.trans hs₁₁_val.symm)
        hframe₁_eq 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    -- Tube 2: `q = (k, false)`
    obtain ⟨hρ₂, hE₂, hEi₂, hEb₂, hEV₂, hVo₂, hI₂, hL₂, hR₂, hM₂, hE₂_m1, hE₂_p1, hSh₂, hε₂_pm, hε₂_sign⟩ :=
      hEg_prop (k, false)
    dsimp only [lp, gp, G_fam] at hE₂_m1 hE₂_p1
    simp only [Bool.false_eq_true, ite_false] at hE₂_m1 hE₂_p1
    let F₂₀ := step3CapFrameMap (L_al k) (neckGnomonicInv (-1)) 0 (ContinuousLinearEquiv.refl ℝ (Euc 2))
    let F₂₁ := step3CapFrameMap (P.G₀ k) neckSouthStereoInv (P.v₂ k) (reflectV1Euc2CLE.trans reflectV0Euc2CLE)
    obtain ⟨hF₂₀_sm, hF₂₀_0, hF₂₀_bij, _⟩ :=
      step3_capFrameMap_regular (L_al k) southPoleS2 z₀ (ContinuousLinearEquiv.refl ℝ (Euc 2))
        (hLal_bij k southPoleS2 z₀) (neckGnomonicInv (-1)) hGS_cd hGS_mem hGS_0 τ_GS hτGS_0 hτGS_cd hτGS_bij hτGS_ev
    obtain ⟨hF₂₁_sm, hF₂₁_0, hF₂₁_bij, _⟩ :=
      step3_capFrameMap_regular (P.G₀ k) southPoleS2 v₂_c (reflectV1Euc2CLE.trans reflectV0Euc2CLE)
        (P.hG₀_bij k southPoleS2 v₂_c) neckSouthStereoInv hSS_cd hSS_mem hSS_0 τ_SS hτSS_0 hτSS_cd hτSS_bij hτSS_ev
    change F₂₀ 0 = (L_al k).framing (southPoleS2, z₀) at hF₂₀_0
    change F₂₁ 0 = (P.G₀ k).framing (southPoleS2, v₂_c) at hF₂₁_0
    have hF₂₀_E : F₂₀ 0 = E_g (k, false) (step3GuideAxisParam (-1)) := by
      rw [hF₂₀_0, hE₂_m1]; rfl
    have hF₂₁_E : F₂₁ 0 = E_g (k, false) (step3GuideAxisParam 1) := by
      rw [hF₂₁_0, hE₂_p1]; exact (hGfam_core (k, false) southPoleS2).symm
    have hF₂₀_hit_x : (F₂₀ ∘ euc4IncL_A6) 0 = (X.S_sys.sph (Sum.inr (Col.pairY k))).core (x_g (k, false) false) := by
      change F₂₀ 0 = _; rw [hF₂₀_0, hxg_eq (k, false) false]
      simp only [step3NeckEndpoint, ite_true]; rfl
    have hF₂₁_hit_x : (F₂₁ ∘ euc4IncL_A6) 0 = (X.S_sys.sph (Sum.inr (Col.pairY k))).core (x_g (k, false) true) := by
      change F₂₁ 0 = _; rw [hF₂₁_0, hxg_eq (k, false) true]
      simp only [step3NeckEndpoint, Bool.false_eq_true, ite_false]
      exact (hGfam_core (k, false) southPoleS2).symm
    have hqx₂L : x_g (k, false) false = qS k := by
      apply A'.hatt_inj (Col.pairY k)
      have h1 : (A'.att (Col.pairY k)).core (x_g (k, false) false) = (L_al k).core southPoleS2 := by
        have h := hxg_eq (k, false) false; rw [X.hs] at h
        simpa [step3NeckEndpoint, L_pt, lp, SmoothOuterCollarSystem.sph] using h
      exact h1.trans (hqS_eq k).symm
    have hA₂₁_eq : (fun u : Euc 2 => (P.G₀ k).extMap (sphereLocalParam4D southPoleS2 u, v₂_c.1)) =
        annularSphereLocalCoreMap4D (gN_raw k) southPoleS2 := by
      funext u
      change (P.G₀ k).extMap (sphereLocalParam4D southPoleS2 u, P.v₂ k) =
        (P.G₀ k).extMap (sphereLocalParam4D southPoleS2 u, P.v₂ k + (P.ρ_pole k / 4) • 0)
      simp only [smul_zero, add_zero]
    have hs₂₀_val : manifoldTransverseSign4D orient (F₂₀ ∘ euc4IncL_A6)
        (fun v : Euc 2 => E_g (k, false) (step3GuideAxisParam (-1) + euc4IncR_A6 v)) 0 0 =
        ε_g (k, false) * (-targetSign k) := by
      have h1 := hε₂_sign false (F₂₀ ∘ euc4IncL_A6) 0 hF₂₀_hit_x
      simp only [Bool.false_eq_true, ite_false] at h1
      rw [h1, X.hs, hqx₂L]
      have h2 := step3_capFrameMap_transverseSign_transport orient (L_al k) southPoleS2 z₀
        (ContinuousLinearEquiv.refl ℝ (Euc 2)) (neckGnomonicInv (-1)) (gnomonicToStereoS southPoleS2)
        (gnomonicToStereoS_zero southPoleS2) ((contDiffAt_gnomonicToStereoS_zero southPoleS2).differentiableAt (by simp))
        (by rw [det_neckGnomonicToStereoS_zero]; norm_num) hτGS_eq
        (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (qS k)) (sphereLocalCoord4D (qS k))
      dsimp only at h2
      rw [det_neckGnomonicToStereoS_zero] at h2
      simp only [show ¬(0 : ℝ) < -1 / 4 by norm_num, ite_false] at h2
      change ε_g (k, false) * manifoldTransverseSign4D orient (F₂₀ ∘ euc4IncL_A6)
          (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (qS k)) 0 _ = _
      rw [h2]
      have hmeet : annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (qS k) (sphereLocalCoord4D (qS k)) =
          annularSphereLocalCoreMap4D (L_al k) southPoleS2 (sphereLocalCoord4D southPoleS2) := by
        rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hqS_eq k
      change ε_g (k, false) * ((-1 : ℤ) * manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (L_al k) southPoleS2)
          (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (qS k))
          (sphereLocalCoord4D southPoleS2) (sphereLocalCoord4D (qS k))) = _
      rw [manifoldTransverseSign4D_swap_s3b orient hmeet]; ring
    have hs₂₁_val : manifoldTransverseSign4D orient (F₂₁ ∘ euc4IncL_A6)
        (fun v : Euc 2 => E_g (k, false) (step3GuideAxisParam 1 + euc4IncR_A6 v)) 0 0 =
        ε_g (k, false) * (-targetSign k) := by
      have h1 := hε₂_sign true (F₂₁ ∘ euc4IncL_A6) 0 hF₂₁_hit_x
      simp only [ite_true] at h1
      rw [h1, X.hs]
      have h2 := step3_capFrameMap_transverseSign_transport orient (P.G₀ k) southPoleS2 v₂_c
        (reflectV1Euc2CLE.trans reflectV0Euc2CLE) neckSouthStereoInv neckSouthStereoTransition
        neckSouthStereoTransition_zero neckSouthStereoTransition.differentiableAt
        (by rw [det_neckSouthStereoTransition]; norm_num) hτSS_eq
        (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (x_g (k, false) true))
        (sphereLocalCoord4D (x_g (k, false) true))
      dsimp only at h2
      rw [det_neckSouthStereoTransition] at h2
      simp only [show ¬(0 : ℝ) < -1 / 4 by norm_num, ite_false] at h2
      change ε_g (k, false) * manifoldTransverseSign4D orient (F₂₁ ∘ euc4IncL_A6)
          (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (x_g (k, false) true)) 0 _ = _
      rw [h2, hA₂₁_eq]
      have hmeet : annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (x_g (k, false) true)
          (sphereLocalCoord4D (x_g (k, false) true)) =
          annularSphereLocalCoreMap4D (gN_raw k) southPoleS2 (sphereLocalCoord4D southPoleS2) := by
        rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]
        have h := hxg_eq (k, false) true; rw [X.hs] at h
        simpa [step3NeckEndpoint, G_pt, G_fam, SmoothOuterCollarSystem.sph] using h
      rw [manifoldTransverseSign4D_swap_s3b orient hmeet]
      have hts := (P.hG₀_shift_hit_sign k (P.v₂ k) (by linarith [P.hv₂_lt k, P.hρ_pos k])
        (P.ρ_pole k / 4) (by linarith [P.hρ_pos k]) (by linarith [P.hv₂_lt k, P.hρ_le k])).2
        (x_g (k, false) true) (by
          have h := hxg_eq (k, false) true; rw [X.hs] at h
          simpa [step3NeckEndpoint, G_pt, G_fam, SmoothOuterCollarSystem.sph] using h)
      rw [hts]; ring
    have hs₂₀_ne : manifoldTransverseSign4D orient (F₂₀ ∘ euc4IncL_A6)
        (fun v : Euc 2 => E_g (k, false) (step3GuideAxisParam (-1) + euc4IncR_A6 v)) 0 0 ≠ 0 := by
      rw [hs₂₀_val]
      rcases hε₂_pm with h | h <;> rcases htSign_pm k with hs | hs <;> simp [h, hs]
    have hframe₂_eq : step3MapFrameSign orient F₂₀ 0 = step3MapFrameSign orient F₂₁ 0 := by
      have hf0 := step3CapFrameMap_frameSign_Swarm orient (L_al k) southPoleS2 z₀
        (ContinuousLinearEquiv.refl ℝ (Euc 2)) (neckGnomonicInv (-1)) (gnomonicToStereoS southPoleS2)
        (gnomonicToStereoS_zero southPoleS2) ((contDiffAt_gnomonicToStereoS_zero southPoleS2).differentiableAt (by simp))
        hτGS_eq (hLal_bij k southPoleS2 z₀) (by rw [det_neckGnomonicToStereoS_zero, hdet_id]; norm_num)
      have hf1 := step3CapFrameMap_frameSign_Swarm orient (P.G₀ k) southPoleS2 v₂_c
        (reflectV1Euc2CLE.trans reflectV0Euc2CLE) neckSouthStereoInv neckSouthStereoTransition
        neckSouthStereoTransition_zero neckSouthStereoTransition.differentiableAt hτSS_eq
        (P.hG₀_bij k southPoleS2 v₂_c) (by rw [det_neckSouthStereoTransition, det_reflectV1_trans_reflectV0]; norm_num)
      rw [det_neckGnomonicToStereoS_zero, hdet_id, hL_fconst] at hf0
      rw [det_neckSouthStereoTransition, det_reflectV1_trans_reflectV0, hG_fconst₂] at hf1
      change step3MapFrameSign orient F₂₀ 0 = _ at hf0
      change step3MapFrameSign orient F₂₁ 0 = _ at hf1
      rw [hf0, hf1]
    obtain ⟨E'₂, _inv'₂, ρ'₂, D₂, hρ'₂, hE'₂_sm, hE'₂_inj, hE'₂_bij, hE'₂_sub, hE'₂_m1, hE'₂_p1,
        hE'₂_sheet, hD₂_c0, hD₂_c1, hD₂_H0i, hD₂_H1i, hD₂_H0, hD₂_H1⟩ :=
      exists_step3_guideNeckBlend_Swarm orient hρ₂ (E_g (k, false)) (inv_g (k, false))
        hE₂ hEi₂ hEb₂ hVo₂ hI₂ hL₂ hR₂ hM₂ (by simpa only [X.hs] using hSh₂)
        F₂₀ F₂₁ hF₂₀_sm hF₂₁_sm hF₂₀_E hF₂₁_E hF₂₀_bij hF₂₁_bij hs₂₀_ne (hs₂₀_val.trans hs₂₁_val.symm)
        hframe₂_eq 1 0 ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    exact ⟨{
      E'₁ := E'₁, ρ'₁ := ρ'₁, D₁ := D₁, E'₂ := E'₂, ρ'₂ := ρ'₂, D₂ := D₂,
      hρ'₁ := hρ'₁, hE'₁_sm := hE'₁_sm, hE'₁_inj := hE'₁_inj, hE'₁_bij := hE'₁_bij,
      hE'₁_V := hE'₁_sub.trans hEV₁, hE'₁_m1 := hE'₁_m1.trans hE₁_m1, hE'₁_p1 := hE'₁_p1.trans hE₁_p1,
      hE'₁_sheet := hE'₁_sheet,
      hD₁_c0 := fun δ u => congrFun (congrFun hD₁_c0 δ) u,
      hD₁_c1 := fun δ u => congrFun (congrFun hD₁_c1 δ) u,
      hD₁_H0i := hD₁_H0i, hD₁_H1i := hD₁_H1i, hD₁_H0 := hD₁_H0, hD₁_H1 := hD₁_H1,
      hρ'₂ := hρ'₂, hE'₂_sm := hE'₂_sm, hE'₂_inj := hE'₂_inj, hE'₂_bij := hE'₂_bij,
      hE'₂_V := hE'₂_sub.trans hEV₂, hE'₂_m1 := hE'₂_m1.trans hE₂_m1, hE'₂_p1 := hE'₂_p1.trans hE₂_p1,
      hE'₂_sheet := hE'₂_sheet,
      hD₂_c0 := fun δ u => congrFun (congrFun hD₂_c0 δ) u,
      hD₂_c1 := fun δ u => congrFun (congrFun hD₂_c1 δ) u,
      hD₂_H0i := hD₂_H0i, hD₂_H1i := hD₂_H1i, hD₂_H0 := hD₂_H0, hD₂_H1 := hD₂_H1 }⟩
  let Bl := fun k => Classical.choice (hblends k)
  let E'₁ := fun k => (Bl k).E'₁
  let ρ'₁ := fun k => (Bl k).ρ'₁
  let D₁ := fun k => (Bl k).D₁
  let E'₂ := fun k => (Bl k).E'₂
  let ρ'₂ := fun k => (Bl k).ρ'₂
  let D₂ := fun k => (Bl k).D₂
  have hρ'₁ := fun k => (Bl k).hρ'₁
  have hE'₁_sm := fun k => (Bl k).hE'₁_sm
  have hE'₁_inj := fun k => (Bl k).hE'₁_inj
  have hE'₁_bij := fun k => (Bl k).hE'₁_bij
  have hE'₁_V := fun k => (Bl k).hE'₁_V
  have hE'₁_sheet := fun k => (Bl k).hE'₁_sheet
  have hD₁_c0 := fun k => (Bl k).hD₁_c0
  have hD₁_c1 := fun k => (Bl k).hD₁_c1
  have hD₁_H0i := fun k => (Bl k).hD₁_H0i
  have hD₁_H1i := fun k => (Bl k).hD₁_H1i
  have hD₁_H0 := fun k => (Bl k).hD₁_H0
  have hD₁_H1 := fun k => (Bl k).hD₁_H1
  have hρ'₂ := fun k => (Bl k).hρ'₂
  have hE'₂_sm := fun k => (Bl k).hE'₂_sm
  have hE'₂_inj := fun k => (Bl k).hE'₂_inj
  have hE'₂_bij := fun k => (Bl k).hE'₂_bij
  have hE'₂_V := fun k => (Bl k).hE'₂_V
  have hE'₂_sheet := fun k => (Bl k).hE'₂_sheet
  have hD₂_c0 := fun k => (Bl k).hD₂_c0
  have hD₂_c1 := fun k => (Bl k).hD₂_c1
  have hD₂_H0i := fun k => (Bl k).hD₂_H0i
  have hD₂_H1i := fun k => (Bl k).hD₂_H1i
  have hD₂_H0 := fun k => (Bl k).hD₂_H0
  have hD₂_H1 := fun k => (Bl k).hD₂_H1
  -- Step 6: Quantitative cap isolation + guide-box clearance + `exists_smoothNeckData_from_guides` per `k`!
  have hneck_per_k : ∀ k : Col.χ,
      Nonempty (Step3PerKNeck_Swarm (L_al k) (P.G₀ k) (P.v₁ k) (P.v₂ k) (P.ρ_pole k) X.C.K_W
        (E'₁ k) (ρ'₁ k) (D₁ k) (E'₂ k) (ρ'₂ k) (D₂ k)) := fun k =>
    step3_perK_neck_Swarm (I_can.L k) (L_al k) (P.G₀ k) (P.gP₀ k) (gN_raw k) (A'.att (Col.pairY k))
      Φ_al rfl (P.v₁ k) (P.v₂ k) (P.ρ_pole k) (P.hρ_pos k) ((P.hρ_le k).trans (by norm_num)) (P.hv₁_lt k) (P.hv₂_lt k)
      (P.hgP₀_def k) (fun w => hGfam_core (k, true) w) (fun w => hGfam_core (k, false) w)
      X.C.K_W (hIcan_KW k) (V_g (k, true)) (V_g (k, false))
      (step3NeckGuideObstacle X.S_sys (fun k => Sum.inr (Col.pairY k)) L_al G_fam Disc UL UG (k, true))
      (step3NeckGuideObstacle X.S_sys (fun k => Sum.inr (Col.pairY k)) L_al G_fam Disc UL UG (k, false))
      (hVg_obs (k, true)) (hVg_obs (k, false))
      (Or.inr (Or.inl (mem_iUnion.mpr ⟨k, southPoleS2,
        fun h => by have hu := h.2; change 0 < (-1 : ℝ) at hu; linarith, rfl⟩)))
      (fun _ ⟨u, hu⟩ => Or.inr (Or.inr (mem_iUnion.mpr ⟨(k, false), u,
        fun h => by have hb := h.1; simp at hb, hu⟩)))
      (Or.inr (Or.inl (mem_iUnion.mpr ⟨k, northPoleS2,
        fun h => by have hu := h.2; change (1 : ℝ) < 0 at hu; linarith, rfl⟩)))
      (fun _ ⟨u, hu⟩ => Or.inr (Or.inr (mem_iUnion.mpr ⟨(k, true), u,
        fun h => by have hb := h.1; simp at hb, hu⟩)))
      (hLal_arch k)
      (fun w hw => (hGonly (k, true) w (Sum.inr (Col.pairY k)) (by rw [X.hs]; exact hw)).2)
      (fun w hw => (hGonly (k, false) w (Sum.inr (Col.pairY k)) (by rw [X.hs]; exact hw)).2)
      (Bl k)
  let Nk := fun k => Classical.choice (hneck_per_k k)
  let δ_f := fun k => (Nk k).δ
  let ε_f := fun k => (Nk k).ε
  have hδ_f := fun k => (Nk k).hδ
  have hδ1_f := fun k => (Nk k).hδ1
  have hε_f := fun k => (Nk k).hε
  have hεD₁_f := fun k => (Nk k).hεD₁
  have hεD₂_f := fun k => (Nk k).hεD₂
  have hr₀_f := fun k => (Nk k).hr₀
  have hb₀_f := fun k => (Nk k).hb₀
  have hb₁_f := fun k => (Nk k).hb₁
  have hb₂_f := fun k => (Nk k).hb₂
  have hr_pole_f := fun k => (Nk k).hr_pole
  let Φ_f := fun k => (Nk k).Φ_δ
  let Φi_f := fun k => (Nk k).Φ_δ_inv
  let Ψ_f := fun k => (Nk k).Ψ_δ
  have hΦ_f := fun k => (Nk k).hΦ
  have hΦi_f := fun k => (Nk k).hΦi
  have hΨeq_f := fun k => (Nk k).hΨeq
  have hL_mid_f := fun k => (Nk k).hL_mid_clean
  let ρ_b1 := fun k => (Nk k).ρ_b1
  let ρ_b2 := fun k => (Nk k).ρ_b2
  let N_f := fun k => (Nk k).N
  have hNε₁_f := fun k => (Nk k).hNε₁
  have hNε₂_f := fun k => (Nk k).hNε₂
  have hNψ₁_f := fun k => (Nk k).hNψ₁
  have hNψ₂_f := fun k => (Nk k).hNψ₂
  have hNinj₁_f := fun k => (Nk k).hNinj₁
  have hNinj₂_f := fun k => (Nk k).hNinj₂
  have hNbox₁_f := fun k => (Nk k).hNbox₁
  have hNbox₂_f := fun k => (Nk k).hNbox₂
  have hbox1_sub := fun k => (Nk k).hbox1_sub
  have hbox2_sub := fun k => (Nk k).hbox2_sub
  have hsh1_f := fun k => (Nk k).hsh1_nz
  have hsh2_f := fun k => (Nk k).hsh2_nz
  have havoid1_f := fun k => (Nk k).havoid1
  have havoid2_f := fun k => (Nk k).havoid2
  -- Step 7: Build `I_final : Step3PreparedNeckInput5D orient X.C X.S_big` with exact `L_final k`!
  let L_final : Col.χ → AnnularCInfFramedSphere M_mid ∅ := fun k =>
    ((L_al k).reparamS2 (Ψ_f k)).shiftFrame 0 (δ_f k * ε_f k) (hr₀_f k) (hb₀_f k)
  let G_final : Col.χ → AnnularCInfFramedSphere M_mid ∅ := fun k => (P.G₀ k).reparamS2 (Φ_f k)
  let P_al : Col.χ → SphereS2 ≃ₜ SphereS2 := fun k => (Ψ_f k).toHomeomorph.trans Φ_al.toHomeomorph
  have hLf_core (k : Col.χ) (w : SphereS2) : (L_final k).core w = (I_can.L k).core (P_al k w) := by
    change (((L_al k).reparamS2 (Ψ_f k)).shiftFrame 0 _ _ _).core w = _
    rw [annular_shiftFrame_zero_core_eq_Swarm]; rfl
  have hLf_range (k : Col.χ) : Set.range (L_final k).framing ⊆ Set.range (I_can.L k).framing := by
    refine (((L_al k).reparamS2 (Ψ_f k)).shiftFrame_range_subset 0 _ _ _).trans ?_
    change Set.range (((I_can.L k).reparamS2 Φ_al).reparamS2 (Ψ_f k)).framing ⊆ _
    rw [AnnularCInfFramedSphere.reparamS2_range_framing, AnnularCInfFramedSphere.reparamS2_range_framing]
  have hLf_corerange (k : Col.χ) : Set.range (L_final k).core = Set.range (I_can.L k).core := by
    ext y; constructor
    · rintro ⟨w, rfl⟩; rw [hLf_core]; exact ⟨P_al k w, rfl⟩
    · rintro ⟨w, rfl⟩; refine ⟨(P_al k).symm w, ?_⟩; rw [hLf_core, (P_al k).apply_symm_apply]
  have hHL_fin : ∀ k : Col.χ, ∃ H : C(Metric.closedBall (0 : Euc 3) 1, M_mid),
      ∀ w : SphereS2, H ⟨w.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ =
        (L_final k).core w := fun k => by
    obtain ⟨H₁, h₁⟩ := exists_ballExtension_reparamS2 Φ_al (I_can.H_L k) (I_can.HL_bdy k)
    obtain ⟨H₂, h₂⟩ := exists_ballExtension_reparamS2 (Ψ_f k) H₁ h₁
    exact ⟨H₂, fun w => by rw [hLf_core]; exact h₂ w⟩
  choose H_L_fin hHL_fin_bdy using hHL_fin
  have hLf_diag : ∀ k : Col.χ, ∃ (u₀ : ClosedD2) (w₀ : SphereS2), |w₀.1 2| < 3 / 4 ∧
      (∀ (u : ClosedD2) (w : SphereS2), (I_can.discCInf k).core u = (L_final k).core w ↔ u = u₀ ∧ w = w₀) ∧
      manifoldTransverseSign4D orient (discCoreMap4D (I_can.discCInf k))
        (annularSphereLocalCoreMap4D (L_final k) w₀) u₀.1 (sphereLocalCoord4D w₀) ≠ 0 := fun k => by
    obtain ⟨u₀, v₀, hvz, hiff, hsign⟩ := hIcan_diag k
    let w₀ := (P_al k).symm v₀
    have hmap : P_al k w₀ = v₀ := (P_al k).apply_symm_apply v₀
    have hwz : w₀.1 2 = 0 := ((hΨeq_f k w₀).trans (hΦal_eq _)).mpr (by
      change (P_al k w₀).1 2 = 0; rw [hmap]; exact hvz)
    have hhit : discCoreMap4D (I_can.discCInf k) u₀.1 = (I_can.L k).core v₀ := by
      calc discCoreMap4D (I_can.discCInf k) u₀.1 = (I_can.discCInf k).core u₀ :=
            (I_can.discCInf k).extMap_eq (u₀, z₀)
        _ = (I_can.L k).core v₀ := (hiff u₀ v₀).mpr ⟨rfl, rfl⟩
    refine ⟨u₀, w₀, by rw [hwz, abs_zero]; norm_num, ?_, ?_⟩
    · intro u w; rw [hLf_core, hiff, ← hmap]; simp only [(P_al k).injective.eq_iff]
    · rw [show annularSphereLocalCoreMap4D (L_final k) w₀ =
            annularSphereLocalCoreMap4D ((L_al k).reparamS2 (Ψ_f k)) w₀ from
          annular_shiftFrame_zero_localCore_eq_Swarm _ _ _ _ _]
      have hh₂ : discCoreMap4D (I_can.discCInf k) u₀.1 = (L_al k).core ((Ψ_f k).toHomeomorph w₀) := by
        change _ = (I_can.L k).core (P_al k w₀); rw [hmap]; exact hhit
      rw [manifoldTransverseSign4D_annular_reparamS2_right orient _ (L_al k) (Ψ_f k) _ _ hh₂,
        manifoldTransverseSign4D_annular_reparamS2_right orient _ (I_can.L k) Φ_al _ _ hh₂]
      change manifoldTransverseSign4D orient (discCoreMap4D (I_can.discCInf k))
        (annularSphereLocalCoreMap4D (I_can.L k) (P_al k w₀)) u₀.1 (sphereLocalCoord4D (P_al k w₀)) ≠ 0
      rw [hmap]; exact hsign
  let I_final : Step3PreparedNeckInput5D orient X.C X.S_big :=
    { I_can with
      L := L_final
      H_L := H_L_fin
      L_sub_big := fun k => (hLf_range k).trans (I_can.L_sub_big k)
      L_sub_thick := fun k => (hLf_range k).trans (I_can.L_sub_thick k)
      L_small := fun k => (I_can.L_small k).mono (hLf_range k)
      L_inj := fun k => ((L_al k).reparamS2 (Ψ_f k)).shiftFrame_framing_inj
        (fun x y hh => by
          have he : (P_al k x.1, x.2) = (P_al k y.1, y.2) := I_can.L_inj k hh
          injection he with h1 h2; exact Prod.ext ((P_al k).injective h1) h2) _ _ _ _
      L_bij := fun k => ((L_al k).reparamS2 (Ψ_f k)).shiftFrame_bijective_fderiv
        ((L_al k).reparamS2_bijective_fderiv (Ψ_f k) (hLal_bij k)) _ _ _ _
      L_mid_KW := fun k w v hw => hL_mid_f k w hw v
      L_disj_bdy := fun k l => (I_can.L_disj_bdy k l).mono_left (hLf_range k)
      L_pw := fun k l hne => (I_can.L_pw hne).mono (hLf_range k) (hLf_range l)
      L_disc_diag := hLf_diag
      L_disc_off := fun k l hne => by rw [hLf_corerange]; exact I_can.L_disc_off k l hne
      HL_bdy := hHL_fin_bdy }
  -- Step 8: Assemble every field of `SmoothDoubleTubedCliffordNeckFamily orient X.C I_final.discCInf I_final.L`!
  let gP_f : Col.χ → AnnularCInfFramedSphere M_mid ∅ := fun k =>
    (G_final k).shiftFrame (P.v₁ k) (δ_f k * ε_f k) (hr₀_f k) (hb₁_f k)
  let gN_f : Col.χ → AnnularCInfFramedSphere M_mid ∅ := fun k =>
    ((G_final k).shiftFrame (P.v₂ k) (δ_f k * ε_f k) (hr₀_f k) (hb₂_f k)).reverseOrientZ4D
  have hgP_core_eq (k : Col.χ) : (gP_f k).core = ((P.gP₀ k).reparamS2 (Φ_f k)).core ∧
      ∀ w, annularSphereLocalCoreMap4D (gP_f k) w = annularSphereLocalCoreMap4D ((P.gP₀ k).reparamS2 (Φ_f k)) w := by
    have h := annular_reparamS2_shiftFrame_core_eq_Swarm (P.G₀ k) (Φ_f k) (P.v₁ k) (r₂ := P.ρ_pole k / 4)
      (hr₀_f k) (hb₁_f k) (by linarith [P.hρ_pos k]) (by linarith [P.hv₁_lt k, P.hρ_le k])
    simpa only [gP_f, G_final, P.hgP₀_def k] using h
  have hgN_core_eq (k : Col.χ) : (gN_f k).core = ((P.gN₀ k).reparamS2 (Φi_f k)).core ∧
      ∀ w, annularSphereLocalCoreMap4D (gN_f k) w = annularSphereLocalCoreMap4D ((P.gN₀ k).reparamS2 (Φi_f k)) w := by
    have h := annular_reparamS2_shiftFrame_revZ_core_eq_Swarm (P.G₀ k) (mobiusSouthParam_abs_lt_one (hδ_f k))
      (Φ_f k) (Φi_f k) (hΦ_f k) (hΦi_f k) (P.v₂ k) (r₂ := P.ρ_pole k / 4) (hr₀_f k) (hb₂_f k)
      (by linarith [P.hρ_pos k]) (by linarith [P.hv₂_lt k, P.hρ_le k])
    simpa only [gN_f, G_final, P.hgN₀_def k] using h
  have hgP_pt (k : Col.χ) (w : SphereS2) : (gP_f k).core w = (P.gP₀ k).core ((Φ_f k).toHomeomorph w) :=
    DFunLike.congr_fun (hgP_core_eq k).1 w
  have hgN_pt (k : Col.χ) (w : SphereS2) : (gN_f k).core w = (P.gN₀ k).core ((Φi_f k).toHomeomorph w) :=
    DFunLike.congr_fun (hgN_core_eq k).1 w
  have hΦ_z_le (k : Col.χ) (w : SphereS2) : ((Φ_f k).toHomeomorph w).1 2 ≤ w.1 2 := by
    change ((Φ_f k).toFun w.1) 2 ≤ w.1 2; rw [hΦ_f k]
    exact mobiusBoostZ_z_le_of_nonpos_Swarm (mobiusSouthParam_abs_lt_one (hδ_f k))
      (mobiusSouthParam_nonpos_Swarm (hδ_f k) (hδ1_f k)) w
  have hΦi_z_ge (k : Col.χ) (w : SphereS2) : w.1 2 ≤ ((Φi_f k).toHomeomorph w).1 2 := by
    change w.1 2 ≤ ((Φi_f k).toFun w.1) 2; rw [hΦi_f k]
    exact mobiusBoostZ_z_ge_of_nonneg_Swarm (by rw [abs_neg]; exact mobiusSouthParam_abs_lt_one (hδ_f k))
      (by linarith [mobiusSouthParam_nonpos_Swarm (hδ_f k) (hδ1_f k)]) w
  -- Neck images lie inside `V_g (k, true)` and `V_g (k, false)` (and avoid `X.C.K_W` and `X.C.b_int`!):
  have hneck1_in_Vg (k : Col.χ) (q : SphereS2 × ClosedD2) (hq : |q.1.1 2 - 1 / 2| ≤ 1 / 8) :
      (N_f k).ψ₁ (neckModelMapZ (1 / 2) (N_f k).ε₁ (q.1.1, q.2.1)) ∈ V_g (k, true) := by
    rw [hNψ₁_f k, hNε₁_f k]
    have hm := (D₁ k).neck_source_mem_cyl (Or.inl rfl) (hε_f k) (hεD₁_f k) q.1 q.2.1
      (hq.trans (by norm_num)) ((mem_closedBall_zero_iff.mp q.2.2).trans (by norm_num))
    exact hE'₁_V k ⟨_, hbox1_sub k (hNbox₁_f k _ hm), rfl⟩
  have hneck2_in_Vg (k : Col.χ) (q : SphereS2 × ClosedD2) (hq : |q.1.1 2 + 1 / 2| ≤ 1 / 8) :
      (N_f k).ψ₂ (neckModelMapZ (-1 / 2) (N_f k).ε₂ (q.1.1, q.2.1)) ∈ V_g (k, false) := by
    rw [hNψ₂_f k, hNε₂_f k]
    have hm := (D₂ k).neck_source_mem_cyl (Or.inr rfl) (hε_f k) (hεD₂_f k) q.1 q.2.1
      (by simpa [show (-1 / 2 : ℝ) = -(1 / 2) by ring, sub_neg_eq_add] using hq.trans (by norm_num))
      ((mem_closedBall_zero_iff.mp q.2.2).trans (by norm_num))
    exact hE'₂_V k ⟨_, hbox2_sub k (hNbox₂_f k _ hm), rfl⟩
  have hneck1_not_KW (k : Col.χ) (q : SphereS2 × ClosedD2) (hq : |q.1.1 2 - 1 / 2| ≤ 1 / 8) :
      (N_f k).ψ₁ (neckModelMapZ (1 / 2) (N_f k).ε₁ (q.1.1, q.2.1)) ∉ X.C.K_W := by
    rw [hNψ₁_f k, hNε₁_f k]
    let z := neckModelMapZ (1 / 2) (ε_f k) (q.1.1, q.2.1)
    have hzc : z ∈ (D₁ k).B_cyl := (D₁ k).neck_source_mem_cyl (Or.inl rfl) (hε_f k) (hεD₁_f k) q.1 q.2.1
      (hq.trans (by norm_num)) ((mem_closedBall_zero_iff.mp q.2.2).trans (by norm_num))
    have hzbox : (D₁ k).Φ_final (δ_f k) z ∈ step3GuideBox (ρ_b1 k) := hNbox₁_f k z hzc
    have hzU : (D₁ k).Φ_final (δ_f k) z ∈ Metric.thickening (ρ'₁ k) step3GuideAxis := hbox1_sub k hzbox
    have hmV : E'₁ k ((D₁ k).Φ_final (δ_f k) z) ∈ closure (V_g (k, true)) :=
      subset_closure (hE'₁_V k ⟨_, hzU, rfl⟩)
    rintro (hsph | hcol)
    · rcases mem_iUnion.mp hsph with ⟨i, hi⟩
      by_cases hii : i = Sum.inr (Col.pairY k)
      · subst hii
        have hzero : ((D₁ k).Φ_final (δ_f k) z) 0 = 0 ∧ ((D₁ k).Φ_final (δ_f k) z) 1 = 0 :=
          (hE'₁_sheet k _ hzU).mp hi
        have hshaft := (neckModelMapZ_blendCylinder (Or.inl rfl) (hε_f k) ((hεD₁_f k).trans (D₁ k).ε_le)
          q.1 q.2.1 (hq.trans (by norm_num)) ((mem_closedBall_zero_iff.mp q.2.2).trans (by norm_num))).1
        apply hsh1_f k z hzc hshaft.le
        ext j; fin_cases j
        · exact hzero.1
        · exact hzero.2
      · exact Set.disjoint_left.mp (hVg_obs (k, true)) hmV
          (Or.inl (Or.inl (Or.inl (mem_iUnion₂.mpr ⟨i, hii, by rwa [X.hs]⟩))))
    · rcases mem_iUnion.mp hcol with ⟨l, hl⟩
      have hobs : E'₁ k ((D₁ k).Φ_final (δ_f k) z) ∈ X.S_sys.ObsCol :=
        mem_iUnion.mpr ⟨l, by rw [X.hc l]; rcases hl with ⟨x, hx, hEq⟩; exact ⟨x, ⟨hx.1, hx.2.le⟩, hEq⟩⟩
      exact Set.disjoint_left.mp (hVg_obs (k, true)) hmV (Or.inl (Or.inl (Or.inr hobs)))
  have hneck2_not_KW (k : Col.χ) (q : SphereS2 × ClosedD2) (hq : |q.1.1 2 + 1 / 2| ≤ 1 / 8) :
      (N_f k).ψ₂ (neckModelMapZ (-1 / 2) (N_f k).ε₂ (q.1.1, q.2.1)) ∉ X.C.K_W := by
    rw [hNψ₂_f k, hNε₂_f k]
    have hq' : |q.1.1 2 - (-1 / 2)| ≤ 1 / 8 := by simpa [show (-1 / 2 : ℝ) = -(1 / 2) by ring, sub_neg_eq_add] using hq
    let z := neckModelMapZ (-1 / 2) (ε_f k) (q.1.1, q.2.1)
    have hzc : z ∈ (D₂ k).B_cyl := (D₂ k).neck_source_mem_cyl (Or.inr rfl) (hε_f k) (hεD₂_f k) q.1 q.2.1
      (hq'.trans (by norm_num)) ((mem_closedBall_zero_iff.mp q.2.2).trans (by norm_num))
    have hzbox : (D₂ k).Φ_final (δ_f k) z ∈ step3GuideBox (ρ_b2 k) := hNbox₂_f k z hzc
    have hzU : (D₂ k).Φ_final (δ_f k) z ∈ Metric.thickening (ρ'₂ k) step3GuideAxis := hbox2_sub k hzbox
    have hmV : E'₂ k ((D₂ k).Φ_final (δ_f k) z) ∈ closure (V_g (k, false)) :=
      subset_closure (hE'₂_V k ⟨_, hzU, rfl⟩)
    rintro (hsph | hcol)
    · rcases mem_iUnion.mp hsph with ⟨i, hi⟩
      by_cases hii : i = Sum.inr (Col.pairY k)
      · subst hii
        have hzero : ((D₂ k).Φ_final (δ_f k) z) 0 = 0 ∧ ((D₂ k).Φ_final (δ_f k) z) 1 = 0 :=
          (hE'₂_sheet k _ hzU).mp hi
        have hshaft := (neckModelMapZ_blendCylinder (Or.inr rfl) (hε_f k) ((hεD₂_f k).trans (D₂ k).ε_le)
          q.1 q.2.1 (hq'.trans (by norm_num)) ((mem_closedBall_zero_iff.mp q.2.2).trans (by norm_num))).1
        apply hsh2_f k z hzc hshaft.le
        ext j; fin_cases j
        · exact hzero.1
        · exact hzero.2
      · exact Set.disjoint_left.mp (hVg_obs (k, false)) hmV
          (Or.inl (Or.inl (Or.inl (mem_iUnion₂.mpr ⟨i, hii, by rwa [X.hs]⟩))))
    · rcases mem_iUnion.mp hcol with ⟨l, hl⟩
      have hobs : E'₂ k ((D₂ k).Φ_final (δ_f k) z) ∈ X.S_sys.ObsCol :=
        mem_iUnion.mpr ⟨l, by rw [X.hc l]; rcases hl with ⟨x, hx, hEq⟩; exact ⟨x, ⟨hx.1, hx.2.le⟩, hEq⟩⟩
      exact Set.disjoint_left.mp (hVg_obs (k, false)) hmV (Or.inl (Or.inl (Or.inr hobs)))
  have hbdy_in_ObsCol (l : Col.χ) : Set.range (X.C.b_int l).map ⊆ X.S_sys.ObsCol := by
    rintro _ ⟨q, rfl⟩
    exact mem_iUnion.mpr ⟨l, by rw [X.hc l]; exact ⟨whitneyInnerParam q.1, whitneyInnerParam_mem_outerCollar_of_attaching q, rfl⟩⟩
  have hneckBand1_sub_Vg (k : Col.χ) : (N_f k).core_neckBand₁ ⊆ closure (V_g (k, true)) := by
    rintro _ ⟨w, hw, rfl⟩
    have he := (N_f k).core_eq_neck1_extended w (hw.trans_lt (by norm_num))
    rw [he]
    exact subset_closure (hneck1_in_Vg k (w, z₀) hw)
  have hneckBand2_sub_Vg (k : Col.χ) : (N_f k).core_neckBand₂ ⊆ closure (V_g (k, false)) := by
    rintro _ ⟨w, hw, rfl⟩
    have he := (N_f k).core_eq_neck2_extended w (hw.trans_lt (by norm_num))
    rw [he]
    exact subset_closure (hneck2_in_Vg k (w, z₀) hw)
  -- `L k₁` is disjoint from `gP_f k₂` and `gN_f k₂` for ALL `k₁, k₂`:
  have hL_disj_gP (k₁ k₂ : Col.χ) : Disjoint (Set.range (L_final k₁).core) (Set.range (gP_f k₂).core) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w₁, rfl⟩ ⟨w₂, hEq⟩
    have h1 : (L_final k₁).core w₁ ∈ ⋃ l, closure (Col.C.φ l '' whitneyModelOuterThickOpen) :=
      mem_iUnion.mpr ⟨k₁, subset_closure (X.hsub k₁ (I_final.L_sub_thick k₁ ((L_final k₁).range_core_subset ⟨w₁, rfl⟩)))⟩
    have h2 : (gP_f k₂).core w₂ ∈ Set.range (P.G₀ k₂).framing := by
      have hm := ((G_final k₂).shiftFrame_range_subset (P.v₁ k₂) (δ_f k₂ * ε_f k₂) (hr₀_f k₂) (hb₁_f k₂))
        ((gP_f k₂).range_core_subset ⟨w₂, rfl⟩)
      rwa [AnnularCInfFramedSphere.reparamS2_range_framing] at hm
    exact Set.disjoint_left.mp (P.hG₀_disj_Ocol k₂) (hEq ▸ h2) h1
  have hL_disj_gN (k₁ k₂ : Col.χ) : Disjoint (Set.range (L_final k₁).core) (Set.range (gN_f k₂).core) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w₁, rfl⟩ ⟨w₂, hEq⟩
    have h1 : (L_final k₁).core w₁ ∈ ⋃ l, closure (Col.C.φ l '' whitneyModelOuterThickOpen) :=
      mem_iUnion.mpr ⟨k₁, subset_closure (X.hsub k₁ (I_final.L_sub_thick k₁ ((L_final k₁).range_core_subset ⟨w₁, rfl⟩)))⟩
    have h2 : (gN_f k₂).core w₂ ∈ Set.range (P.G₀ k₂).framing := by
      have hm := (gN_f k₂).range_core_subset ⟨w₂, rfl⟩
      rw [show gN_f k₂ = ((G_final k₂).shiftFrame (P.v₂ k₂) (δ_f k₂ * ε_f k₂) (hr₀_f k₂) (hb₂_f k₂)).reverseOrientZ4D from rfl,
        AnnularCInfFramedSphere.reverseOrientZ4D_range_framing] at hm
      have hm' := (G_final k₂).shiftFrame_range_subset _ _ _ _ hm
      rwa [AnnularCInfFramedSphere.reparamS2_range_framing] at hm'
    exact Set.disjoint_left.mp (P.hG₀_disj_Ocol k₂) (hEq ▸ h2) h1
  have hL_gP_empty (k₁ k₂ : Col.χ) : {q : SphereS2 × SphereS2 | (L_final k₁).core q.1 = (gP_f k₂).core q.2} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun q hq =>
      Set.disjoint_left.mp (hL_disj_gP k₁ k₂) ⟨q.1, rfl⟩ ⟨q.2, hq.symm⟩
  have hL_gN_empty (k₁ k₂ : Col.χ) : {q : SphereS2 × SphereS2 | (L_final k₁).core q.1 = (gN_f k₂).core q.2} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun q hq =>
      Set.disjoint_left.mp (hL_disj_gN k₁ k₂) ⟨q.1, rfl⟩ ⟨q.2, hq.symm⟩
  -- Disjointness of `N_f k₁` core from `closure (V_g (k₂, b))` for `k₁ ≠ k₂`:
  have hD_disj_Vg (k₁ k₂ : Col.χ) (hne : k₁ ≠ k₂) (b : Bool) :
      Disjoint (Set.range (N_f k₁).toAnnularCInfFramedSphere.core) (closure (V_g (k₂, b))) := by
    apply (N_f k₁).disjoint_core_of_parts (closure (V_g (k₂, b)))
    · rw [Set.disjoint_left]; rintro _ ⟨w, rfl⟩ hmV
      have hmObs : (L_final k₁).core w ∈ step3NeckGuideObstacle X.S_sys (fun k => Sum.inr (Col.pairY k))
          L_al G_fam Disc UL UG (k₂, b) := by
        right; left; refine mem_iUnion.mpr ⟨k₁, (Ψ_f k₁).toHomeomorph w, fun h => hne h.1, ?_⟩
        change (I_can.L k₁).core (P_al k₁ w) = (L_final k₁).core w; exact (hLf_core k₁ w).symm
      exact Set.disjoint_left.mp (hVg_obs (k₂, b)) hmV hmObs
    · rw [Set.disjoint_left]; rintro _ ⟨w, rfl⟩ hmV
      have hmObs : (gP_f k₁).core w ∈ step3NeckGuideObstacle X.S_sys (fun k => Sum.inr (Col.pairY k))
          L_al G_fam Disc UL UG (k₂, b) := by
        right; right; refine mem_iUnion.mpr ⟨(k₁, true), (Φ_f k₁).toHomeomorph w, fun h => hne (congrArg Prod.fst h.1), ?_⟩
        exact (DFunLike.congr_fun (hgP_core_eq k₁).1 w).symm
      exact Set.disjoint_left.mp (hVg_obs (k₂, b)) hmV hmObs
    · rw [Set.disjoint_left]; rintro _ ⟨w, rfl⟩ hmV
      have hmObs : (gN_f k₁).core w ∈ step3NeckGuideObstacle X.S_sys (fun k => Sum.inr (Col.pairY k))
          L_al G_fam Disc UL UG (k₂, b) := by
        right; right; refine mem_iUnion.mpr ⟨(k₁, false), reflectZSphereS2 ((Φi_f k₁).toHomeomorph w),
          fun h => hne (congrArg Prod.fst h.1), ?_⟩
        have h1 := DFunLike.congr_fun (hgN_core_eq k₁).1 w
        change (gN_f k₁).core w = (P.gN₀ k₁).core ((Φi_f k₁).toHomeomorph w) at h1
        rw [h1, hgN_eq k₁, AnnularCInfFramedSphere.reverseOrientZ4D_core]; rfl
      exact Set.disjoint_left.mp (hVg_obs (k₂, b)) hmV hmObs
    · exact (hVg_pw (show (k₁, true) ≠ (k₂, b) from fun h => hne (congrArg Prod.fst h))).mono_left (hneckBand1_sub_Vg k₁)
    · exact (hVg_pw (show (k₁, false) ≠ (k₂, b) from fun h => hne (congrArg Prod.fst h))).mono_left (hneckBand2_sub_Vg k₁)
  -- Disjointness of `N_f k₁` core from `L_final k₂` core for `k₁ ≠ k₂`:
  have hD_disj_L (k₁ k₂ : Col.χ) (hne : k₁ ≠ k₂) :
      Disjoint (Set.range (N_f k₁).toAnnularCInfFramedSphere.core) (Set.range (L_final k₂).core) := by
    apply (N_f k₁).disjoint_core_of_parts (Set.range (L_final k₂).core)
    · exact (I_final.L_pw hne).mono (L_final k₁).range_core_subset (L_final k₂).range_core_subset
    · exact (hL_disj_gP k₂ k₁).symm
    · exact (hL_disj_gN k₂ k₁).symm
    · rw [Set.disjoint_left]; rintro _ hm1 ⟨w, rfl⟩
      have hmObs : (L_final k₂).core w ∈ step3NeckGuideObstacle X.S_sys (fun k => Sum.inr (Col.pairY k))
          L_al G_fam Disc UL UG (k₁, true) := by
        right; left; refine mem_iUnion.mpr ⟨k₂, (Ψ_f k₂).toHomeomorph w, fun h => hne h.1.symm, ?_⟩
        exact (hLf_core k₂ w).symm
      exact Set.disjoint_left.mp (hVg_obs (k₁, true)) (hneckBand1_sub_Vg k₁ hm1) hmObs
    · rw [Set.disjoint_left]; rintro _ hm2 ⟨w, rfl⟩
      have hmObs : (L_final k₂).core w ∈ step3NeckGuideObstacle X.S_sys (fun k => Sum.inr (Col.pairY k))
          L_al G_fam Disc UL UG (k₁, false) := by
        right; left; refine mem_iUnion.mpr ⟨k₂, (Ψ_f k₂).toHomeomorph w, fun h => hne h.1.symm, ?_⟩
        exact (hLf_core k₂ w).symm
      exact Set.disjoint_left.mp (hVg_obs (k₁, false)) (hneckBand2_sub_Vg k₁ hm2) hmObs
  -- Transport self, disc, and cross-index sums from `(P.gP₀, P.gN₀)` to `(gP_f, gN_f)`:
  have hself_tr : ∀ k : Col.χ,
      ∃ (hPP : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gP_f k).core q.1 = (gP_f k).core q.2}.Finite)
        (hNN : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gN_f k).core q.1 = (gN_f k).core q.2}.Finite)
        (hPN : {q : SphereS2 × SphereS2 | (gP_f k).core q.1 = (gN_f k).core q.2}.Finite),
        (∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → (gP_f k).core q.1 = (gP_f k).core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP_f k) q.1)
            (annularSphereLocalCoreMap4D (gP_f k) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → (gN_f k).core q.1 = (gN_f k).core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gN_f k) q.1)
            (annularSphereLocalCoreMap4D (gN_f k) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ q : SphereS2 × SphereS2, (gP_f k).core q.1 = (gN_f k).core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP_f k) q.1)
            (annularSphereLocalCoreMap4D (gN_f k) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (let : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gP_f k).core q.1 = (gP_f k).core q.2} := hPP.fintype
         let : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gN_f k).core q.1 = (gN_f k).core q.2} := hNN.fintype
         let : Fintype {q : SphereS2 × SphereS2 | (gP_f k).core q.1 = (gN_f k).core q.2} := hPN.fintype
         (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gP_f k).core q.1 = (gP_f k).core q.2},
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP_f k) q.1.1)
              (annularSphereLocalCoreMap4D (gP_f k) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
          (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gN_f k).core q.1 = (gN_f k).core q.2},
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gN_f k) q.1.1)
              (annularSphereLocalCoreMap4D (gN_f k) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
          2 * (∑ q : {q : SphereS2 × SphereS2 | (gP_f k).core q.1 = (gN_f k).core q.2},
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP_f k) q.1.1)
              (annularSphereLocalCoreMap4D (gN_f k) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0) := by
    intro k
    obtain ⟨hPP, htrPP, hsumPP⟩ := annular_reparamS2_self_transport_Swarm orient (P.gP₀ k) (gP_f k) (Φ_f k)
      (hgP_core_eq k).1 (hgP_core_eq k).2 (P.hself_PP_fin k) (P.hself_PP_tr k)
    obtain ⟨hNN, htrNN, hsumNN⟩ := annular_reparamS2_self_transport_Swarm orient (P.gN₀ k) (gN_f k) (Φi_f k)
      (hgN_core_eq k).1 (hgN_core_eq k).2 (P.hself_NN_fin k) (P.hself_NN_tr k)
    obtain ⟨hPN, htrPN, hsumPN⟩ := annular_reparamS2_pair_transport_Swarm orient (P.gP₀ k) (gP_f k) (P.gN₀ k) (gN_f k)
      (Φ_f k) (Φi_f k) (hgP_core_eq k).1 (hgP_core_eq k).2 (hgN_core_eq k).1 (hgN_core_eq k).2
      (P.hself_PN_fin k) (P.hself_PN_tr k)
    refine ⟨hPP, hNN, hPN, htrPP, htrNN, htrPN, ?_⟩
    dsimp only at hsumPP hsumNN hsumPN ⊢
    rw [hsumPP, hsumNN, hsumPN]; exact P.hself_cancel k
  have hdisc_tr : ∀ l k : Col.χ,
      ∃ (hP : {q : ClosedD2 × SphereS2 | (I_final.discCInf l).core q.1 = (gP_f k).core q.2}.Finite)
        (hN : {q : ClosedD2 × SphereS2 | (I_final.discCInf l).core q.1 = (gN_f k).core q.2}.Finite),
        (∀ q : ClosedD2 × SphereS2, (I_final.discCInf l).core q.1 = (gP_f k).core q.2 →
          manifoldTransverseSign4D orient (discCoreMap4D (I_final.discCInf l))
            (annularSphereLocalCoreMap4D (gP_f k) q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ q : ClosedD2 × SphereS2, (I_final.discCInf l).core q.1 = (gN_f k).core q.2 →
          manifoldTransverseSign4D orient (discCoreMap4D (I_final.discCInf l))
            (annularSphereLocalCoreMap4D (gN_f k) q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) ∧
        (let : Fintype {q : ClosedD2 × SphereS2 | (I_final.discCInf l).core q.1 = (gP_f k).core q.2} := hP.fintype
         let : Fintype {q : ClosedD2 × SphereS2 | (I_final.discCInf l).core q.1 = (gN_f k).core q.2} := hN.fintype
         (∑ q : {q : ClosedD2 × SphereS2 | (I_final.discCInf l).core q.1 = (gP_f k).core q.2},
            manifoldTransverseSign4D orient (discCoreMap4D (I_final.discCInf l))
              (annularSphereLocalCoreMap4D (gP_f k) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) +
          (∑ q : {q : ClosedD2 × SphereS2 | (I_final.discCInf l).core q.1 = (gN_f k).core q.2},
            manifoldTransverseSign4D orient (discCoreMap4D (I_final.discCInf l))
              (annularSphereLocalCoreMap4D (gN_f k) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 0) := by
    intro l k
    obtain ⟨hP, htrP, hsumP⟩ := annular_reparamS2_disc_transport_Swarm orient (I_can.discCInf l) (P.gP₀ k) (gP_f k)
      (Φ_f k) (hgP_core_eq k).1 (hgP_core_eq k).2 (P.hdisc_P_fin l k) (P.hdisc_P_tr l k)
    obtain ⟨hN, htrN, hsumN⟩ := annular_reparamS2_disc_transport_Swarm orient (I_can.discCInf l) (P.gN₀ k) (gN_f k)
      (Φi_f k) (hgN_core_eq k).1 (hgN_core_eq k).2 (P.hdisc_N_fin l k) (P.hdisc_N_tr l k)
    refine ⟨hP, hN, htrP, htrN, ?_⟩
    dsimp only [I_final] at hsumP hsumN ⊢
    rw [hsumP, hsumN]; exact P.hdisc_cancel l k
  -- Cross-index transport from `(N_f k₁)` to `(gP_f k₂, gN_f k₂)` via `smoothDoubleTube_partner_intersections_transport`:
  have hdual_tr : ∀ (k₁ k₂ : Col.χ) (hne : k₁ ≠ k₂),
      let D₁ := (N_f k₁).toAnnularCInfFramedSphere
      ∃ (hP : {q : SphereS2 × SphereS2 | D₁.core q.1 = (gP_f k₂).core q.2}.Finite)
        (hN : {q : SphereS2 × SphereS2 | D₁.core q.1 = (gN_f k₂).core q.2}.Finite),
        (∀ q : SphereS2 × SphereS2, D₁.core q.1 = (gP_f k₂).core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D D₁ q.1)
            (annularSphereLocalCoreMap4D (gP_f k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ q : SphereS2 × SphereS2, D₁.core q.1 = (gN_f k₂).core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D D₁ q.1)
            (annularSphereLocalCoreMap4D (gN_f k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (let : Fintype {q : SphereS2 × SphereS2 | D₁.core q.1 = (gP_f k₂).core q.2} := hP.fintype
         let : Fintype {q : SphereS2 × SphereS2 | D₁.core q.1 = (gN_f k₂).core q.2} := hN.fintype
         (∑ q : {q : SphereS2 × SphereS2 | D₁.core q.1 = (gP_f k₂).core q.2},
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D D₁ q.1.1)
              (annularSphereLocalCoreMap4D (gP_f k₂) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
          (∑ q : {q : SphereS2 × SphereS2 | D₁.core q.1 = (gN_f k₂).core q.2},
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D D₁ q.1.1)
              (annularSphereLocalCoreMap4D (gN_f k₂) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0) := by
    intro k₁ k₂ hne D₁
    obtain ⟨hPP, htrPP, hsumPP⟩ := annular_reparamS2_pair_transport_Swarm orient (P.gP₀ k₂) (gP_f k₂) (P.gP₀ k₁) (gP_f k₁)
      (Φ_f k₂) (Φ_f k₁) (hgP_core_eq k₂).1 (hgP_core_eq k₂).2 (hgP_core_eq k₁).1 (hgP_core_eq k₁).2
      (P.hcross_PP_fin k₂ k₁ hne.symm) (P.hcross_PP_tr k₂ k₁ hne.symm)
    obtain ⟨hPN, htrPN, hsumPN⟩ := annular_reparamS2_pair_transport_Swarm orient (P.gP₀ k₂) (gP_f k₂) (P.gN₀ k₁) (gN_f k₁)
      (Φ_f k₂) (Φi_f k₁) (hgP_core_eq k₂).1 (hgP_core_eq k₂).2 (hgN_core_eq k₁).1 (hgN_core_eq k₁).2
      (P.hcross_PN_fin k₂ k₁ hne.symm) (P.hcross_PN_tr k₂ k₁ hne.symm)
    obtain ⟨hNP, htrNP, hsumNP⟩ := annular_reparamS2_pair_transport_Swarm orient (P.gN₀ k₂) (gN_f k₂) (P.gP₀ k₁) (gP_f k₁)
      (Φi_f k₂) (Φ_f k₁) (hgN_core_eq k₂).1 (hgN_core_eq k₂).2 (hgP_core_eq k₁).1 (hgP_core_eq k₁).2
      (P.hcross_NP_fin k₂ k₁ hne.symm) (P.hcross_NP_tr k₂ k₁ hne.symm)
    obtain ⟨hNN, htrNN, hsumNN⟩ := annular_reparamS2_pair_transport_Swarm orient (P.gN₀ k₂) (gN_f k₂) (P.gN₀ k₁) (gN_f k₁)
      (Φi_f k₂) (Φi_f k₁) (hgN_core_eq k₂).1 (hgN_core_eq k₂).2 (hgN_core_eq k₁).1 (hgN_core_eq k₁).2
      (P.hcross_NN_fin k₂ k₁ hne.symm) (P.hcross_NN_tr k₂ k₁ hne.symm)
    have hP_avoid_band1 : ∀ a w : SphereS2, |w.1 2 - 1 / 2| ≤ 1 / 8 → (gP_f k₂).core a ≠ D₁.core w := by
      intro a w hw hEq
      have hmV : D₁.core w ∈ closure (V_g (k₁, true)) := hneckBand1_sub_Vg k₁ ⟨w, hw, rfl⟩
      have hmObs : (gP_f k₂).core a ∈ step3NeckGuideObstacle X.S_sys (fun k => Sum.inr (Col.pairY k))
          L_al G_fam Disc UL UG (k₁, true) := by
        right; right; refine mem_iUnion.mpr ⟨(k₂, true), (Φ_f k₂).toHomeomorph a,
          fun h => hne (congrArg Prod.fst h.1).symm, (DFunLike.congr_fun (hgP_core_eq k₂).1 a).symm⟩
      exact Set.disjoint_left.mp (hVg_obs (k₁, true)) hmV (hEq ▸ hmObs)
    have hP_avoid_band2 : ∀ a w : SphereS2, |w.1 2 + 1 / 2| ≤ 1 / 8 → (gP_f k₂).core a ≠ D₁.core w := by
      intro a w hw hEq
      have hmV : D₁.core w ∈ closure (V_g (k₁, false)) := hneckBand2_sub_Vg k₁ ⟨w, hw, rfl⟩
      have hmObs : (gP_f k₂).core a ∈ step3NeckGuideObstacle X.S_sys (fun k => Sum.inr (Col.pairY k))
          L_al G_fam Disc UL UG (k₁, false) := by
        right; right; refine mem_iUnion.mpr ⟨(k₂, true), (Φ_f k₂).toHomeomorph a,
          fun h => hne (congrArg Prod.fst h.1).symm, (DFunLike.congr_fun (hgP_core_eq k₂).1 a).symm⟩
      exact Set.disjoint_left.mp (hVg_obs (k₁, false)) hmV (hEq ▸ hmObs)
    have hN_avoid_band1 : ∀ a w : SphereS2, |w.1 2 - 1 / 2| ≤ 1 / 8 → (gN_f k₂).core a ≠ D₁.core w := by
      intro a w hw hEq
      have hmV : D₁.core w ∈ closure (V_g (k₁, true)) := hneckBand1_sub_Vg k₁ ⟨w, hw, rfl⟩
      have hmObs : (gN_f k₂).core a ∈ step3NeckGuideObstacle X.S_sys (fun k => Sum.inr (Col.pairY k))
          L_al G_fam Disc UL UG (k₁, true) := by
        right; right; refine mem_iUnion.mpr ⟨(k₂, false), reflectZSphereS2 ((Φi_f k₂).toHomeomorph a),
          fun h => hne (congrArg Prod.fst h.1).symm, ?_⟩
        have h1 := DFunLike.congr_fun (hgN_core_eq k₂).1 a
        change (gN_f k₂).core a = (P.gN₀ k₂).core ((Φi_f k₂).toHomeomorph a) at h1
        rw [h1, hgN_eq k₂, AnnularCInfFramedSphere.reverseOrientZ4D_core]; rfl
      exact Set.disjoint_left.mp (hVg_obs (k₁, true)) hmV (hEq ▸ hmObs)
    have hN_avoid_band2 : ∀ a w : SphereS2, |w.1 2 + 1 / 2| ≤ 1 / 8 → (gN_f k₂).core a ≠ D₁.core w := by
      intro a w hw hEq
      have hmV : D₁.core w ∈ closure (V_g (k₁, false)) := hneckBand2_sub_Vg k₁ ⟨w, hw, rfl⟩
      have hmObs : (gN_f k₂).core a ∈ step3NeckGuideObstacle X.S_sys (fun k => Sum.inr (Col.pairY k))
          L_al G_fam Disc UL UG (k₁, false) := by
        right; right; refine mem_iUnion.mpr ⟨(k₂, false), reflectZSphereS2 ((Φi_f k₂).toHomeomorph a),
          fun h => hne (congrArg Prod.fst h.1).symm, ?_⟩
        have h1 := DFunLike.congr_fun (hgN_core_eq k₂).1 a
        change (gN_f k₂).core a = (P.gN₀ k₂).core ((Φi_f k₂).toHomeomorph a) at h1
        rw [h1, hgN_eq k₂, AnnularCInfFramedSphere.reverseOrientZ4D_core]; rfl
      exact Set.disjoint_left.mp (hVg_obs (k₁, false)) hmV (hEq ▸ hmObs)
    obtain ⟨hfinDP, htrDP, hsumDP⟩ := smoothDoubleTube_partner_intersections_transport orient (N_f k₁) (gP_f k₂)
      (hL_disj_gP k₁ k₂).symm hP_avoid_band1 hP_avoid_band2
      (fun a w hEq => lt_of_lt_of_le (P.hcross_PP_zone k₂ k₁ hne.symm
        ((Φ_f k₂).toHomeomorph a) ((Φ_f k₁).toHomeomorph w)
        (by rw [← hgP_pt k₂ a, ← hgP_pt k₁ w]; exact hEq)).2 (hΦ_z_le k₁ w))
      (fun a w hEq => lt_of_le_of_lt (hΦi_z_ge k₁ w) (P.hcross_PN_zone k₂ k₁ hne.symm
        ((Φ_f k₂).toHomeomorph a) ((Φi_f k₁).toHomeomorph w)
        (by rw [← hgP_pt k₂ a, ← hgN_pt k₁ w]; exact hEq)).2)
      hPP hPN htrPP htrPN
    obtain ⟨hfinDN, htrDN, hsumDN⟩ := smoothDoubleTube_partner_intersections_transport orient (N_f k₁) (gN_f k₂)
      (hL_disj_gN k₁ k₂).symm hN_avoid_band1 hN_avoid_band2
      (fun a w hEq => lt_of_lt_of_le (P.hcross_NP_zone k₂ k₁ hne.symm
        ((Φi_f k₂).toHomeomorph a) ((Φ_f k₁).toHomeomorph w)
        (by rw [← hgN_pt k₂ a, ← hgP_pt k₁ w]; exact hEq)).2 (hΦ_z_le k₁ w))
      (fun a w hEq => lt_of_le_of_lt (hΦi_z_ge k₁ w) (P.hcross_NN_zone k₂ k₁ hne.symm
        ((Φi_f k₂).toHomeomorph a) ((Φi_f k₁).toHomeomorph w)
        (by rw [← hgN_pt k₂ a, ← hgN_pt k₁ w]; exact hEq)).2)
      hNP hNN htrNP htrNN
    refine ⟨hfinDP, hfinDN, htrDP, htrDN, ?_⟩
    have h1 : annularAlgInter orient (gP_f k₂) (gP_f k₁) hPP =
        annularAlgInter orient (P.gP₀ k₂) (P.gP₀ k₁) (P.hcross_PP_fin k₂ k₁ hne.symm) := hsumPP
    have h2 : annularAlgInter orient (gP_f k₂) (gN_f k₁) hPN =
        annularAlgInter orient (P.gP₀ k₂) (P.gN₀ k₁) (P.hcross_PN_fin k₂ k₁ hne.symm) := hsumPN
    have h3 : annularAlgInter orient (gN_f k₂) (gP_f k₁) hNP =
        annularAlgInter orient (P.gN₀ k₂) (P.gP₀ k₁) (P.hcross_NP_fin k₂ k₁ hne.symm) := hsumNP
    have h4 : annularAlgInter orient (gN_f k₂) (gN_f k₁) hNN =
        annularAlgInter orient (P.gN₀ k₂) (P.gN₀ k₁) (P.hcross_NN_fin k₂ k₁ hne.symm) := hsumNN
    change annularAlgInter orient D₁ (gP_f k₂) hfinDP + annularAlgInter orient D₁ (gN_f k₂) hfinDN = 0
    rw [hsumDP, hsumDN]
    change annularAlgInter orient (gP_f k₂) (gP_f k₁) hPP + annularAlgInter orient (gP_f k₂) (gN_f k₁) hPN +
        (annularAlgInter orient (gN_f k₂) (gP_f k₁) hNP + annularAlgInter orient (gN_f k₂) (gN_f k₁) hNN) = 0
    rw [h1, h2, h3, h4]
    have hc : (annularAlgInter orient (P.gP₀ k₂) (P.gP₀ k₁) (P.hcross_PP_fin k₂ k₁ hne.symm) +
        annularAlgInter orient (P.gN₀ k₂) (P.gP₀ k₁) (P.hcross_NP_fin k₂ k₁ hne.symm)) +
        (annularAlgInter orient (P.gP₀ k₂) (P.gN₀ k₁) (P.hcross_PN_fin k₂ k₁ hne.symm) +
        annularAlgInter orient (P.gN₀ k₂) (P.gN₀ k₁) (P.hcross_NN_fin k₂ k₁ hne.symm)) = 0 :=
      P.hcross_cancel k₂ k₁ hne.symm
    linarith
  -- Assemble the `SmoothDoubleTubedCliffordNeckFamily`:
  let F_final : SmoothDoubleTubedCliffordNeckFamily orient X.C I_final.discCInf I_final.L :=
    { G := G_final
      G_bij := fun k => (P.G₀ k).reparamS2_bijective_fderiv (Φ_f k) (P.hG₀_bij k)
      G_disj_bdy := fun k l => by
        rw [show G_final k = (P.G₀ k).reparamS2 (Φ_f k) from rfl, AnnularCInfFramedSphere.reparamS2_range_framing]
        exact (P.hG₀_disj_Ocol k).mono_right (hdisc_bdy_sub l)
      v₁ := P.v₁
      v₂ := P.v₂
      r₀ := fun k => δ_f k * ε_f k
      hr₀ := hr₀_f
      hb₁ := hb₁_f
      hb₂ := hb₂_f
      gPos_retained_disj_KW := fun k w v hw hm => by
        let v' : ClosedD2 := ⟨P.v₁ k + (δ_f k * ε_f k) • v.1, mem_closedBall_zero_iff.mpr (by
          have h1 : ‖P.v₁ k + (δ_f k * ε_f k) • v.1‖ ≤ ‖P.v₁ k‖ + ‖(δ_f k * ε_f k) • v.1‖ := norm_add_le _ _
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr₀_f k)] at h1
          have hv1 := mem_closedBall_zero_iff.mp v.2
          have : (δ_f k * ε_f k) * ‖v.1‖ ≤ δ_f k * ε_f k := by nlinarith [hr₀_f k]
          linarith [hb₁_f k])⟩
        have hv'_lt : ‖v'.1‖ < P.ρ_pole k := by
          change ‖P.v₁ k + (δ_f k * ε_f k) • v.1‖ < P.ρ_pole k
          have h1 : ‖P.v₁ k + (δ_f k * ε_f k) • v.1‖ ≤ ‖P.v₁ k‖ + (δ_f k * ε_f k) * ‖v.1‖ := by
            calc ‖P.v₁ k + (δ_f k * ε_f k) • v.1‖ ≤ ‖P.v₁ k‖ + ‖(δ_f k * ε_f k) • v.1‖ := norm_add_le _ _
              _ = ‖P.v₁ k‖ + (δ_f k * ε_f k) * ‖v.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr₀_f k)]
          have hv1 := mem_closedBall_zero_iff.mp v.2
          have : (δ_f k * ε_f k) * ‖v.1‖ ≤ δ_f k * ε_f k := by nlinarith [hr₀_f k]
          linarith [P.hv₁_lt k, hr_pole_f k]
        have hfrm : (gP_f k).framing (w, v) = (P.G₀ k).framing ((Φ_f k).toHomeomorph w, v') := rfl
        rw [hfrm] at hm
        rcases hm with hsph | hcol
        · rcases mem_iUnion.mp hsph with ⟨i, hi⟩
          by_cases hii : i = Sum.inr (Col.pairY k)
          · subst hii
            have hS : (Φ_f k).toHomeomorph w = southPoleS2 := (P.hG₀_pole_unique k v' hv'_lt _).mp hi
            have hwS : w = southPoleS2 := (mobiusBoostZ_eq_southPole_iff_Swarm (mobiusSouthParam_abs_lt_one (hδ_f k)) w).mp
              (Subtype.ext (by
                change mobiusBoostZ (mobiusSouthParam (δ_f k)) w.1 = southPoleS2.1
                rw [← hΦ_f k]; exact congrArg Subtype.val hS))
            subst hwS; change -1 / 4 < (-1 : ℝ) at hw; linarith
          · exact P.hG₀_pole_avoid_other k v' hv'_lt _ i hii hi
        · rcases mem_iUnion.mp hcol with ⟨l, x, hx, hEq⟩
          exact Set.disjoint_left.mp (P.hG₀_disj_Ocol k) ⟨_, rfl⟩
            (mem_iUnion.mpr ⟨l, subset_closure (X.hsub l ⟨x, whitneyModelOuterCollar_subset_outerThickOpen' ⟨hx.1, hx.2.le⟩, hEq⟩)⟩)
      gNeg_retained_disj_KW := fun k w v hw hm => by
        let v' : ClosedD2 := ⟨P.v₂ k + (δ_f k * ε_f k) • reflectV0Euc2CLE v.1, mem_closedBall_zero_iff.mpr (by
          have h1 : ‖P.v₂ k + (δ_f k * ε_f k) • reflectV0Euc2CLE v.1‖ ≤ ‖P.v₂ k‖ + ‖(δ_f k * ε_f k) • reflectV0Euc2CLE v.1‖ := norm_add_le _ _
          have hrn : ‖reflectV0Euc2CLE v.1‖ = ‖v.1‖ := by
            have hsq : ‖reflectV0Euc2CLE v.1‖ ^ 2 = ‖v.1‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
              simp [reflectV0Euc2CLE, Real.norm_eq_abs, sq_abs]
            nlinarith [norm_nonneg (reflectV0Euc2CLE v.1), norm_nonneg v.1]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr₀_f k), hrn] at h1
          have hv1 := mem_closedBall_zero_iff.mp v.2
          have : (δ_f k * ε_f k) * ‖v.1‖ ≤ δ_f k * ε_f k := by nlinarith [hr₀_f k]
          linarith [hb₂_f k])⟩
        have hv'_lt : ‖v'.1‖ < P.ρ_pole k := by
          change ‖P.v₂ k + (δ_f k * ε_f k) • reflectV0Euc2CLE v.1‖ < P.ρ_pole k
          have hrn : ‖reflectV0Euc2CLE v.1‖ = ‖v.1‖ := by
            have hsq : ‖reflectV0Euc2CLE v.1‖ ^ 2 = ‖v.1‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
              simp [reflectV0Euc2CLE, Real.norm_eq_abs, sq_abs]
            nlinarith [norm_nonneg (reflectV0Euc2CLE v.1), norm_nonneg v.1]
          have h1 : ‖P.v₂ k + (δ_f k * ε_f k) • reflectV0Euc2CLE v.1‖ ≤ ‖P.v₂ k‖ + (δ_f k * ε_f k) * ‖v.1‖ := by
            calc _ ≤ ‖P.v₂ k‖ + ‖(δ_f k * ε_f k) • reflectV0Euc2CLE v.1‖ := norm_add_le _ _
              _ = ‖P.v₂ k‖ + (δ_f k * ε_f k) * ‖v.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr₀_f k), hrn]
          have hv1 := mem_closedBall_zero_iff.mp v.2
          have : (δ_f k * ε_f k) * ‖v.1‖ ≤ δ_f k * ε_f k := by nlinarith [hr₀_f k]
          linarith [P.hv₂_lt k, hr_pole_f k]
        have hfrm : (gN_f k).framing (w, v) = (P.G₀ k).framing ((Φ_f k).toHomeomorph (reflectZSphereS2 w), v') := rfl
        rw [hfrm] at hm
        rcases hm with hsph | hcol
        · rcases mem_iUnion.mp hsph with ⟨i, hi⟩
          by_cases hii : i = Sum.inr (Col.pairY k)
          · subst hii
            have hS : (Φ_f k).toHomeomorph (reflectZSphereS2 w) = southPoleS2 := (P.hG₀_pole_unique k v' hv'_lt _).mp hi
            have hwS : reflectZSphereS2 w = southPoleS2 :=
              (mobiusBoostZ_eq_southPole_iff_Swarm (mobiusSouthParam_abs_lt_one (hδ_f k)) (reflectZSphereS2 w)).mp
                (Subtype.ext (by
                  change mobiusBoostZ (mobiusSouthParam (δ_f k)) (reflectZSphereS2 w).1 = southPoleS2.1
                  rw [← hΦ_f k]; exact congrArg Subtype.val hS))
            have hz : -w.1 2 = -1 := congrArg (fun x : SphereS2 => x.1 2) hwS
            linarith
          · exact P.hG₀_pole_avoid_other k v' hv'_lt _ i hii hi
        · rcases mem_iUnion.mp hcol with ⟨l, x, hx, hEq⟩
          exact Set.disjoint_left.mp (P.hG₀_disj_Ocol k) ⟨_, rfl⟩
            (mem_iUnion.mpr ⟨l, subset_closure (X.hsub l ⟨x, whitneyModelOuterCollar_subset_outerThickOpen' ⟨hx.1, hx.2.le⟩, hEq⟩)⟩)
      N := N_f
      neck₁_disj_KW := hneck1_not_KW
      neck₂_disj_KW := hneck2_not_KW
      neck₁_disj_bdy := fun k l q hq hm =>
        Set.disjoint_left.mp (hVg_obs (k, true)) (subset_closure (hneck1_in_Vg k q hq))
          (Or.inl (Or.inl (Or.inr (hbdy_in_ObsCol l hm))))
      neck₂_disj_bdy := fun k l q hq hm =>
        Set.disjoint_left.mp (hVg_obs (k, false)) (subset_closure (hneck2_in_Vg k q hq))
          (Or.inl (Or.inl (Or.inr (hbdy_in_ObsCol l hm))))
      D_small := fun _ => step3_zero_controlDiameter _ _
      lf_family := step3_locallyFinite_union hdisc_lf_can
        (step3_smoothDoubleTube_final_framing_locallyFinite L_final G_final P.v₁ P.v₂
          (fun k => δ_f k * ε_f k) hr₀_f hb₁_f hb₂_f N_f
          (Col.C.φ_lf.subset fun k => (hLf_range k).trans ((I_can.L_sub_thick k).trans (X.hsub k)))
          (P.hG₀_lf.subset fun k => (AnnularCInfFramedSphere.reparamS2_range_framing (P.G₀ k) (Φ_f k)).subset)
          (fun k => closure (V_g (k, true))) (fun k => closure (V_g (k, false)))
          (hVg_lf.comp_injective fun _ _ h => congrArg Prod.fst h)
          (hVg_lf.comp_injective fun _ _ h => congrArg Prod.fst h)
          (fun k => by
            rintro _ ⟨_, ⟨⟨w, v⟩, ⟨hwS, hwz, hv⟩, rfl⟩, rfl⟩
            exact subset_closure (hneck1_in_Vg k (⟨w, hwS⟩, ⟨v, hv⟩) hwz))
          (fun k => by
            rintro _ ⟨_, ⟨⟨w, v⟩, ⟨hwS, hwz, hv⟩, rfl⟩, rfl⟩
            exact subset_closure (hneck2_in_Vg k (⟨w, hwS⟩, ⟨v, hv⟩) hwz)))
      disc_avoid_neck₁ := fun k₁ k₂ u w hw hEq =>
        Set.disjoint_left.mp (hVg_obs (k₂, true)) (hneckBand1_sub_Vg k₂ ⟨w, hw, rfl⟩)
          (Or.inl (Or.inr (mem_iUnion.mpr ⟨k₁, u, hEq⟩)))
      disc_avoid_neck₂ := fun k₁ k₂ u w hw hEq =>
        Set.disjoint_left.mp (hVg_obs (k₂, false)) (hneckBand2_sub_Vg k₂ ⟨w, hw, rfl⟩)
          (Or.inl (Or.inr (mem_iUnion.mpr ⟨k₁, u, hEq⟩)))
      disc_gPos_north := fun k₁ k₂ u w hEq =>
        lt_of_lt_of_le (P.hdisc_P_zone k₁ k₂ u ((Φ_f k₂).toHomeomorph w)
          (hEq.trans (DFunLike.congr_fun (hgP_core_eq k₂).1 w))) (hΦ_z_le k₂ w)
      disc_gNeg_south := fun k₁ k₂ u w hEq =>
        lt_of_le_of_lt (hΦi_z_ge k₂ w) (P.hdisc_N_zone k₁ k₂ u ((Φi_f k₂).toHomeomorph w)
          (hEq.trans (DFunLike.congr_fun (hgN_core_eq k₂).1 w)))
      disc_gPos_fin := fun k₁ k₂ => (hdisc_tr k₁ k₂).choose
      disc_gNeg_fin := fun k₁ k₂ => (hdisc_tr k₁ k₂).choose_spec.choose
      disc_gPos_tr := fun k₁ k₂ => (hdisc_tr k₁ k₂).choose_spec.choose_spec.1
      disc_gNeg_tr := fun k₁ k₂ => (hdisc_tr k₁ k₂).choose_spec.choose_spec.2.1
      disc_g_cancel := fun k₁ k₂ => (hdisc_tr k₁ k₂).choose_spec.choose_spec.2.2
      L_avoid_neck₁ := fun k₁ k₂ hne w₁ w₂ hw hEq =>
        Set.disjoint_left.mp (hVg_obs (k₂, true)) (hneckBand1_sub_Vg k₂ ⟨w₂, hw, rfl⟩)
          (Or.inr (Or.inl (mem_iUnion.mpr ⟨k₁, (Ψ_f k₁).toHomeomorph w₁, fun h => hne h.1,
            (hLf_core k₁ w₁).symm.trans hEq⟩)))
      L_avoid_neck₂ := fun k₁ k₂ hne w₁ w₂ hw hEq =>
        Set.disjoint_left.mp (hVg_obs (k₂, false)) (hneckBand2_sub_Vg k₂ ⟨w₂, hw, rfl⟩)
          (Or.inr (Or.inl (mem_iUnion.mpr ⟨k₁, (Ψ_f k₁).toHomeomorph w₁, fun h => hne h.1,
            (hLf_core k₁ w₁).symm.trans hEq⟩)))
      L_gPos_zone := fun k₁ k₂ w₁ w₂ hEq =>
        ((hL_gP_empty k₁ k₂) ▸ (show (w₁, w₂) ∈ _ from hEq) : (w₁, w₂) ∈ (∅ : Set _)).elim
      L_gNeg_zone := fun k₁ k₂ w₁ w₂ hEq =>
        ((hL_gN_empty k₁ k₂) ▸ (show (w₁, w₂) ∈ _ from hEq) : (w₁, w₂) ∈ (∅ : Set _)).elim
      L_gPos_fin := fun k₁ k₂ => (hL_gP_empty k₁ k₂).symm ▸ Set.finite_empty
      L_gNeg_fin := fun k₁ k₂ => (hL_gN_empty k₁ k₂).symm ▸ Set.finite_empty
      L_gPos_tr := fun k₁ k₂ q hq =>
        ((hL_gP_empty k₁ k₂) ▸ (show q ∈ _ from hq) : q ∈ (∅ : Set _)).elim
      L_gNeg_tr := fun k₁ k₂ q hq =>
        ((hL_gN_empty k₁ k₂) ▸ (show q ∈ _ from hq) : q ∈ (∅ : Set _)).elim
      L_g_cancel := fun k₁ k₂ => by
        dsimp only
        rw [Finset.sum_eq_zero (fun q _ => ((hL_gP_empty k₁ k₂) ▸ q.2 : q.1 ∈ (∅ : Set _)).elim),
            Finset.sum_eq_zero (fun q _ => ((hL_gN_empty k₁ k₂) ▸ q.2 : q.1 ∈ (∅ : Set _)).elim), add_zero]
      dual_avoid_neck₁ := fun k₁ k₂ hne w₁ w₂ hw hEq =>
        Set.disjoint_left.mp (hD_disj_Vg k₁ k₂ hne true) ⟨w₁, rfl⟩ (hEq ▸ hneckBand1_sub_Vg k₂ ⟨w₂, hw, rfl⟩)
      dual_avoid_neck₂ := fun k₁ k₂ hne w₁ w₂ hw hEq =>
        Set.disjoint_left.mp (hD_disj_Vg k₁ k₂ hne false) ⟨w₁, rfl⟩ (hEq ▸ hneckBand2_sub_Vg k₂ ⟨w₂, hw, rfl⟩)
      dual_L_mid := fun k₁ k₂ hne w₁ w₂ hEq =>
        (Set.disjoint_left.mp (hD_disj_L k₁ k₂ hne) ⟨w₁, rfl⟩ ⟨w₂, hEq.symm⟩).elim
      dual_gPos_north := fun k₁ k₂ hne w₁ w₂ hEq =>
        (N_f k₁).external_zone_of_parts (gP_f k₂) (fun w => -1 / 4 < w.1 2)
          (hL_disj_gP k₁ k₂)
          (by
            rw [Set.disjoint_left]; rintro y hm1 ⟨w, hEq'⟩
            exact Set.disjoint_left.mp (hVg_obs (k₁, true)) (hneckBand1_sub_Vg k₁ hm1)
              (Or.inr (Or.inr (mem_iUnion.mpr ⟨(k₂, true), (Φ_f k₂).toHomeomorph w,
                fun h => hne (congrArg Prod.fst h.1).symm, (hgP_pt k₂ w).symm.trans hEq'⟩))))
          (by
            rw [Set.disjoint_left]; rintro y hm2 ⟨w, hEq'⟩
            exact Set.disjoint_left.mp (hVg_obs (k₁, false)) (hneckBand2_sub_Vg k₁ hm2)
              (Or.inr (Or.inr (mem_iUnion.mpr ⟨(k₂, true), (Φ_f k₂).toHomeomorph w,
                fun h => hne (congrArg Prod.fst h.1).symm, (hgP_pt k₂ w).symm.trans hEq'⟩))))
          (fun a w hEq' => lt_of_lt_of_le (P.hcross_PP_zone k₁ k₂ hne
            ((Φ_f k₁).toHomeomorph a) ((Φ_f k₂).toHomeomorph w)
            (by rw [← hgP_pt k₁ a, ← hgP_pt k₂ w]; exact hEq')).2 (hΦ_z_le k₂ w))
          (fun a w hEq' => lt_of_lt_of_le (P.hcross_NP_zone k₁ k₂ hne
            ((Φi_f k₁).toHomeomorph a) ((Φ_f k₂).toHomeomorph w)
            (by rw [← hgN_pt k₁ a, ← hgP_pt k₂ w]; exact hEq')).2 (hΦ_z_le k₂ w))
          w₁ w₂ hEq
      dual_gNeg_south := fun k₁ k₂ hne w₁ w₂ hEq =>
        (N_f k₁).external_zone_of_parts (gN_f k₂) (fun w => w.1 2 < 1 / 4)
          (hL_disj_gN k₁ k₂)
          (by
            rw [Set.disjoint_left]; rintro y hm1 ⟨w, hEq'⟩
            exact Set.disjoint_left.mp (hVg_obs (k₁, true)) (hneckBand1_sub_Vg k₁ hm1)
              (Or.inr (Or.inr (mem_iUnion.mpr ⟨(k₂, false), reflectZSphereS2 ((Φi_f k₂).toHomeomorph w),
                fun h => hne (congrArg Prod.fst h.1).symm, by
                  have h1 := hgN_pt k₂ w
                  rw [← hEq', h1, hgN_eq k₂, AnnularCInfFramedSphere.reverseOrientZ4D_core]; rfl⟩))))
          (by
            rw [Set.disjoint_left]; rintro y hm2 ⟨w, hEq'⟩
            exact Set.disjoint_left.mp (hVg_obs (k₁, false)) (hneckBand2_sub_Vg k₁ hm2)
              (Or.inr (Or.inr (mem_iUnion.mpr ⟨(k₂, false), reflectZSphereS2 ((Φi_f k₂).toHomeomorph w),
                fun h => hne (congrArg Prod.fst h.1).symm, by
                  have h1 := hgN_pt k₂ w
                  rw [← hEq', h1, hgN_eq k₂, AnnularCInfFramedSphere.reverseOrientZ4D_core]; rfl⟩))))
          (fun a w hEq' => lt_of_le_of_lt (hΦi_z_ge k₂ w) (P.hcross_PN_zone k₁ k₂ hne
            ((Φ_f k₁).toHomeomorph a) ((Φi_f k₂).toHomeomorph w)
            (by rw [← hgP_pt k₁ a, ← hgN_pt k₂ w]; exact hEq')).2)
          (fun a w hEq' => lt_of_le_of_lt (hΦi_z_ge k₂ w) (P.hcross_NN_zone k₁ k₂ hne
            ((Φi_f k₁).toHomeomorph a) ((Φi_f k₂).toHomeomorph w)
            (by rw [← hgN_pt k₁ a, ← hgN_pt k₂ w]; exact hEq')).2)
          w₁ w₂ hEq
      dual_gPos_fin := fun k₁ k₂ hne => (hdual_tr k₁ k₂ hne).choose
      dual_gNeg_fin := fun k₁ k₂ hne => (hdual_tr k₁ k₂ hne).choose_spec.choose
      dual_gPos_tr := fun k₁ k₂ hne => (hdual_tr k₁ k₂ hne).choose_spec.choose_spec.1
      dual_gNeg_tr := fun k₁ k₂ hne => (hdual_tr k₁ k₂ hne).choose_spec.choose_spec.2.1
      dual_g_cancel := fun k₁ k₂ hne => (hdual_tr k₁ k₂ hne).choose_spec.choose_spec.2.2
      hNeck₁_inj := fun k => Set.InjOn.mono
        (show {w : SphereS2 | |w.1 2 - 1 / 2| ≤ 1 / 8} ⊆ {w : SphereS2 | |w.1 2 - 1 / 2| < 9 / 64} from
          fun w hw => lt_of_le_of_lt hw (by norm_num : (1 / 8 : ℝ) < 9 / 64))
        ((N_f k).inj_core_neck1_extended (by rw [hNε₁_f k]; exact (hεD₁_f k).trans (D₁ k).ε_le)
          ((hNinj₁_f k).mono (show smoothNeckGuideCylinder (N_f k).ε₁ ⊆ (D₁ k).B_cyl from fun z hz =>
            ⟨hz.1, hz.2.1.trans (by rw [hNε₁_f k]; linarith [hεD₁_f k]),
             hz.2.2.trans (by rw [hNε₁_f k]; linarith [hεD₁_f k])⟩)))
      hNeck₂_inj := fun k => Set.InjOn.mono
        (show {w : SphereS2 | |w.1 2 + 1 / 2| ≤ 1 / 8} ⊆ {w : SphereS2 | |w.1 2 + 1 / 2| < 9 / 64} from
          fun w hw => lt_of_le_of_lt hw (by norm_num : (1 / 8 : ℝ) < 9 / 64))
        ((N_f k).inj_core_neck2_extended (by rw [hNε₂_f k]; exact (hεD₂_f k).trans (D₂ k).ε_le)
          ((hNinj₂_f k).mono (show smoothNeckGuideCylinder (N_f k).ε₂ ⊆ (D₂ k).B_cyl from fun z hz =>
            ⟨hz.1, hz.2.1.trans (by rw [hNε₂_f k]; linarith [hεD₂_f k]),
             hz.2.2.trans (by rw [hNε₂_f k]; linarith [hεD₂_f k])⟩)))
      hNecks_disj := fun k w₁ w₂ hw₁ hw₂ hEq =>
        Set.disjoint_left.mp (hVg_pw (show (k, true) ≠ (k, false) by simp))
          (hneckBand1_sub_Vg k ⟨w₁, hw₁, rfl⟩) (hEq ▸ hneckBand2_sub_Vg k ⟨w₂, hw₂, rfl⟩)
      hNeck₁_avoid_rest := havoid1_f
      hNeck₂_avoid_rest := havoid2_f
      hPP_zone := fun k w₁ w₂ hne hEq => by
        have h := P.hself_PP_zone k ((Φ_f k).toHomeomorph w₁) ((Φ_f k).toHomeomorph w₂)
          (fun h => hne ((Φ_f k).toHomeomorph.injective h))
          (by rw [← hgP_pt k w₁, ← hgP_pt k w₂]; exact hEq)
        exact ⟨lt_of_lt_of_le h.1 (hΦ_z_le k w₁), lt_of_lt_of_le h.2 (hΦ_z_le k w₂)⟩
      hNN_zone := fun k w₁ w₂ hne hEq => by
        have h := P.hself_NN_zone k ((Φi_f k).toHomeomorph w₁) ((Φi_f k).toHomeomorph w₂)
          (fun h => hne ((Φi_f k).toHomeomorph.injective h))
          (by rw [← hgN_pt k w₁, ← hgN_pt k w₂]; exact hEq)
        exact ⟨lt_of_le_of_lt (hΦi_z_ge k w₁) h.1, lt_of_le_of_lt (hΦi_z_ge k w₂) h.2⟩
      hPN_zone := fun k wP wN hEq => by
        have h := P.hself_PN_zone k ((Φ_f k).toHomeomorph wP) ((Φi_f k).toHomeomorph wN)
          (by rw [← hgP_pt k wP, ← hgN_pt k wN]; exact hEq)
        exact ⟨lt_of_lt_of_le h.1 (hΦ_z_le k wP), lt_of_le_of_lt (hΦi_z_ge k wN) h.2⟩
      hfin_PP := fun k => (hself_tr k).choose
      hfin_NN := fun k => (hself_tr k).choose_spec.choose
      hfin_PN := fun k => (hself_tr k).choose_spec.choose_spec.choose
      htr_PP := fun k => (hself_tr k).choose_spec.choose_spec.choose_spec.1
      htr_NN := fun k => (hself_tr k).choose_spec.choose_spec.choose_spec.2.1
      htr_PN := fun k => (hself_tr k).choose_spec.choose_spec.choose_spec.2.2.1
      hsum_G := fun k => (hself_tr k).choose_spec.choose_spec.choose_spec.2.2.2 }
  exact ⟨⟨I_final, F_final⟩⟩

/-- **CLOSES FRONTIER #7 (`Step3SelectedA7RawNeckProducerResidual5D`)** unconditionally
from `exists_step3_fingerMoveProducer_regular_Swarm` and `exists_step3_selectedA7RawNeckWitness_Swarm`! -/
theorem step3SelectedA7RawNeckProducerResidual5D_Swarm :
    Step3SelectedA7RawNeckProducerResidual5D := by
  intro P _ _ _ _ _ _ U hU D eU δ_in S pkg hδ L₀ htrack
  let : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ (BKKPR20MiddleLevel5D S) :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  dsimp only
  intro orient A
  obtain ⟨A', G_dual, hG_reg⟩ :=
    exists_step3_fingerMoveProducer_regular_Swarm S pkg hδ L₀ htrack orient A
  exact ⟨A', G_dual, fun θ_S θ_T p hpS hpT hdiag =>
    exists_step3_selectedA7RawNeckWitness_Swarm S orient A' G_dual hG_reg θ_S θ_T p hpS hpT hdiag⟩

end MasterAssembly

#print axioms exists_step3_guideNeckBlend_Swarm
#print axioms exists_step3_selectedA7RawNeckWitness_Swarm
#print axioms step3SelectedA7RawNeckProducerResidual5D_Swarm

end Poincare4DModern.Outer
