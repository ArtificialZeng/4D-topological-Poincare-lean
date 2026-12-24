import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_A5_ControlledSimultaneousShrink5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_A5_StridedRounds5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_BlockMatrixActions5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_PreparedProductReduction5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_ShrinkLowerSlabControl5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # W2-A5 Part 2C: Complete reduction of Step 2 V2 to the single framed neck slide

Combines:
1. Upper-half strided realization of `U₃ : BlockElementaryG` (`exists_step2_apply_blockG_upperHalf_A5`).
2. Dual lower-half strided realization of `V₂ : BlockElementaryF` via `toDualLowerHalf` /
   `replaceLowerHalf` and 4D intersection symmetry `annularSphereAlgInter_comm`
   (`exists_step2_apply_blockF_lowerHalf_A5`), preserving `bot_eq` and `Regular23SlabControl5D`.
3. `step2RealizeControlledPreparedProduct5D_of_singleSlide_A5`: discharges S2's compiled
   prepared-product residual `Step2RealizeControlledPreparedProduct5D` from the single framed
   neck slide interface `Step2SingleAnnularHandleSlideUpperHalf5D_A5`.
4. `bkkpr20Step2Obligation5D_v2_of_singleSlide_A5`: reduces the ENTIRE lead-adopted
   `BKKPR20Step2Obligation5D_v2` to `Step2SingleAnnularHandleSlideUpperHalf5D_A5`
   (which is definitionally identical to S2's `exists_single_annular_handle_slide_upperHalf_v2_5d`).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop Poincare4DModern.Algebra
open scoped ContDiff Manifold BigOperators

section ApplyBlockOpsA5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}
  {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ}
  {M_mid M₁ : Type} [MetricSpace M_mid] [ChartedSpace Euc4 M_mid]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
  {c₂ c₃ : ℕ → ℕ}

set_option maxHeartbeats 2400000 in
/-- Realize a `BlockElementaryG` factor `U₃` on the upper 3-handles via strided rounds,
leaving the lower 2-handles, lower tubes, and middle-level seam completely unchanged. -/
theorem exists_step2_apply_blockG_upperHalf_A5
    (hSlide : Step2SingleAnnularHandleSlideUpperHalf5D_A5)
    (R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁
      (Σ n : ℕ, Fin (c₂ n)) (Σ n : ℕ, Fin (c₃ n)))
    (ctrl : Regular23SlabControl5D Wctrl R)
    (C_path : ℝ) (hC_path : 0 ≤ C_path)
    (hPaths : HasControlledPaths (regular23UpperMiddleRadius (Wctrl := Wctrl) R) C_path)
    (orient : SmoothOrientation4D M_mid)
    (belt : (Σ n : ℕ, Fin (c₂ n)) → AnnularCInfFramedSphere M_mid ∅)
    (att : (Σ n : ℕ, Fin (c₃ n)) → AnnularCInfFramedSphere M_mid ∅)
    (hatt_inj : ∀ j, Function.Injective (att j).framing)
    (hatt_reg : ∀ j, (att j).IsRegular)
    (cS : (Σ n : ℕ, Fin (c₂ n)) → ℝ) (hcS_pos : ∀ i, 0 < cS i) (hcS_le : ∀ i, cS i ≤ 1 / 2)
    (cT : (Σ n : ℕ, Fin (c₃ n)) → ℝ) (hcT_pos : ∀ j, 0 < cT j) (hcT_le : ∀ j, cT j ≤ 1 / 2)
    (hloTube_eq : ∀ (i : Σ n : ℕ, Fin (c₂ n)) (u : Metric.closedBall (0 : Euc 2) 2) (θ : SphereS2),
      R.loTube i (u, θ) = (belt i).framing (θ, step2ScaledTubeDisk (cS i) (hcS_pos i) (hcS_le i) u))
    (hhiTube_eq : ∀ (j : Σ n : ℕ, Fin (c₃ n)) (θ : SphereS2) (v : Metric.closedBall (0 : Euc 2) 2),
      R.hiTube j (θ, v) = (att j).framing (θ, step2ScaledTubeDisk (cT j) (hcT_pos j) (hcT_le j) v))
    (hfin : ∀ i j, {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att j).core q.2}.Finite)
    (htrans : ∀ i j (q : SphereS2 × SphereS2), (belt i).core q.1 = (att j).core q.2 →
      manifoldTransverseSign4D orient
        (annularLocalCoreMap4D (belt i) q.1)
        (annularLocalCoreMap4D (att j) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0)
    (D_bin : ℕ) (hD_pos : 0 < D_bin)
    (L_mat : GradedFreeZ (rebinRank D_bin c₂) →ₗ[ℤ] GradedFreeZ (rebinRank D_bin c₃))
    (hmat : ∀ x y, pairingMatrixEntry L_mat x y =
      annularAlgInter orient (belt (rebinSigmaEquiv D_bin hD_pos c₂ x))
        (att (rebinSigmaEquiv D_bin hD_pos c₃ y)) (hfin _ _))
    (U₃ : BlockElementaryG (rebinRank D_bin c₃)) :
    ∃ (R₁ : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁
        (Σ n : ℕ, Fin (c₂ n)) (Σ n : ℕ, Fin (c₃ n)))
      (ctrl₁ : Regular23SlabControl5D Wctrl R₁)
      (att₁ : (Σ n : ℕ, Fin (c₃ n)) → AnnularCInfFramedSphere M_mid ∅)
      (cT₁ : (Σ n : ℕ, Fin (c₃ n)) → ℝ)
      (hcT₁_pos : ∀ j, 0 < cT₁ j) (hcT₁_le : ∀ j, cT₁ j ≤ 1 / 2),
      R₁.C = R.C ∧
      (∀ m : M_mid, (R₁.lo.topEmb m).1 = (R.lo.topEmb m).1) ∧
      R₁.loTube = R.loTube ∧
      (∀ (j : Σ n : ℕ, Fin (c₃ n)) (θ : SphereS2) (v : Metric.closedBall (0 : Euc 2) 2),
        R₁.hiTube j (θ, v) = (att₁ j).framing (θ, step2ScaledTubeDisk (cT₁ j) (hcT₁_pos j) (hcT₁_le j) v)) ∧
      (∀ j, Function.Injective (att₁ j).framing) ∧
      (∀ j, (att₁ j).IsRegular) ∧
      ∃ (hfin₁ : ∀ i j, {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att₁ j).core q.2}.Finite),
        (∀ i j (q : SphereS2 × SphereS2), (belt i).core q.1 = (att₁ j).core q.2 →
          manifoldTransverseSign4D orient
            (annularLocalCoreMap4D (belt i) q.1)
            (annularLocalCoreMap4D (att₁ j) q.2)
            (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        ∀ x y, pairingMatrixEntry (U₃.toLinearEquiv.toLinearMap.comp L_mat) x y =
          annularAlgInter orient (belt (rebinSigmaEquiv D_bin hD_pos c₂ x))
            (att₁ (rebinSigmaEquiv D_bin hD_pos c₃ y)) (hfin₁ _ _) := by
  classical
  let A₀ : Step2UpperBlockState R.C.upper M₁ (Σ n : ℕ, Fin (c₃ n)) orient belt :=
    { H := R.toUpperHalf
      att := att
      scale := cT
      scale_pos := hcT_pos
      scale_le := hcT_le
      tube_eq := hhiTube_eq
      inj := hatt_inj
      regular := hatt_reg
      finite := hfin
      transverse := htrans }
  obtain ⟨ops, _hprod, hU_act⟩ := exists_step2GBlockLists U₃
  let eG := step2GOriginalEquiv D_bin hD_pos c₃
  have hBeltLF : LocallyFinite (fun i => Set.range (belt i).core) := by
    apply R.locallyFinite_loTube.subset
    intro i; rintro _ ⟨θ, rfl⟩
    let u0 : Metric.closedBall (0 : Euc 2) 2 := ⟨0, mem_closedBall_self (by norm_num)⟩
    refine ⟨(u0, θ), ?_⟩
    rw [hloTube_eq i u0 θ]
    change (belt i).framing (θ, ⟨cS i • (0 : Euc 2), _⟩) = (belt i).framing (θ, ⟨0, _⟩)
    congr 2; apply Subtype.ext; dsimp only; exact smul_zero _
  let radHi : R.C.upper → ℝ := fun w => (Wctrl.r w.1).1
  have hradHi : Continuous radHi :=
    continuous_subtype_val.comp (Wctrl.continuous_r.comp continuous_subtype_val)
  have hGrade : ∀ k (r : Fin (step2GRank (rebinRank D_bin c₃) k)),
      |((eG ⟨k, r⟩).1 : ℝ) - ((2 * D_bin : ℕ) : ℝ) * (k : ℝ)| ≤ 2 * (D_bin : ℝ) := by
    intro k r
    have hr := step2GOriginalEquiv_radius D_bin hD_pos c₃ k r
    have heq : ((2 * D_bin : ℕ) : ℝ) * (k : ℝ) = 2 * (k : ℝ) * (D_bin : ℝ) := by push_cast; ring
    rw [heq]; exact hr
  obtain ⟨B, hBotB, _hHighB, hAlgB, K_hi, _hKhi, hH3B, hColB⟩ :=
    exists_step2_strided_block_ops_A5 hSlide A₀ radHi hradHi (fun j => (j.1 : ℝ))
      (ctrl.K : ℝ) C_path (Nat.cast_nonneg _) hC_path ctrl.h3_ctrl ctrl.collarHi_ctrl
      (step2_upperMiddleRadius_continuous_A5 R) (step2_upperMiddleRadius_compact_A5 R)
      hPaths hBeltLF (step2GRank (rebinRank D_bin c₃)) eG ops
      (2 * D_bin) (by omega) (2 * (D_bin : ℝ)) (by positivity) hGrade
  let R₁ := R.replaceUpperHalf B.H hBotB
  let ctrl₁ := regular23SlabControl_replaceUpperHalf_of_bounds ctrl B.H hBotB K_hi hH3B hColB
  refine ⟨R₁, ctrl₁, B.att, B.scale, B.scale_pos, B.scale_le, rfl, fun _ => rfl, rfl,
    B.tube_eq, B.inj, B.regular, B.finite, B.transverse, ?_⟩
  intro x y
  let kr := (step2GSigmaEquiv (rebinRank D_bin c₃)).symm y
  have hy_eq : step2GSigmaEquiv (rebinRank D_bin c₃) kr = y :=
    (step2GSigmaEquiv (rebinRank D_bin c₃)).apply_symm_apply y
  rw [← hy_eq, hU_act L_mat x kr.1 kr.2]
  have hB_eq : annularAlgInter orient (belt (rebinSigmaEquiv D_bin hD_pos c₂ x))
      (B.att (rebinSigmaEquiv D_bin hD_pos c₃ (step2GSigmaEquiv (rebinRank D_bin c₃) kr)))
      (B.finite _ _) =
      B.alg (rebinSigmaEquiv D_bin hD_pos c₂ x) (eG kr) := rfl
  rw [hB_eq, hAlgB (rebinSigmaEquiv D_bin hD_pos c₂ x) kr.1 kr.2]
  exact Finset.sum_congr rfl fun q _ => by
    rw [hmat x (step2GSigmaEquiv (rebinRank D_bin c₃) ⟨kr.1, q⟩)]
    rfl

set_option maxHeartbeats 2400000 in
/-- Realize a `BlockElementaryF` factor `V₂` on the lower 2-handles via upside-down
duality (`toDualLowerHalf` / `replaceLowerHalf`) and 4D algebraic intersection symmetry
(`annularSphereAlgInter_comm`), preserving `bot_eq`, `Regular23SlabControl5D`, and all
upper 3-handle tubes. -/
theorem exists_step2_apply_blockF_lowerHalf_A5
    (hSlide : Step2SingleAnnularHandleSlideUpperHalf5D_A5)
    (R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁
      (Σ n : ℕ, Fin (c₂ n)) (Σ n : ℕ, Fin (c₃ n)))
    (ctrl : Regular23SlabControl5D Wctrl R)
    (C_lo : ℝ) (hC_lo : 0 ≤ C_lo)
    (hPathsLo : HasControlledPaths (fun m : M_mid => (Wctrl.r (R.lo.topEmb m).1).1) C_lo)
    (orient : SmoothOrientation4D M_mid)
    (belt : (Σ n : ℕ, Fin (c₂ n)) → AnnularCInfFramedSphere M_mid ∅)
    (att : (Σ n : ℕ, Fin (c₃ n)) → AnnularCInfFramedSphere M_mid ∅)
    (hbelt_inj : ∀ i, Function.Injective (belt i).framing)
    (hbelt_reg : ∀ i, (belt i).IsRegular)
    (cS : (Σ n : ℕ, Fin (c₂ n)) → ℝ) (hcS_pos : ∀ i, 0 < cS i) (hcS_le : ∀ i, cS i ≤ 1 / 2)
    (cT : (Σ n : ℕ, Fin (c₃ n)) → ℝ) (hcT_pos : ∀ j, 0 < cT j) (hcT_le : ∀ j, cT j ≤ 1 / 2)
    (hloTube_eq : ∀ (i : Σ n : ℕ, Fin (c₂ n)) (u : Metric.closedBall (0 : Euc 2) 2) (θ : SphereS2),
      R.loTube i (u, θ) = (belt i).framing (θ, step2ScaledTubeDisk (cS i) (hcS_pos i) (hcS_le i) u))
    (hhiTube_eq : ∀ (j : Σ n : ℕ, Fin (c₃ n)) (θ : SphereS2) (v : Metric.closedBall (0 : Euc 2) 2),
      R.hiTube j (θ, v) = (att j).framing (θ, step2ScaledTubeDisk (cT j) (hcT_pos j) (hcT_le j) v))
    (hfin : ∀ i j, {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att j).core q.2}.Finite)
    (htrans : ∀ i j (q : SphereS2 × SphereS2), (belt i).core q.1 = (att j).core q.2 →
      manifoldTransverseSign4D orient
        (annularLocalCoreMap4D (belt i) q.1)
        (annularLocalCoreMap4D (att j) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0)
    (D_bin : ℕ) (hD_pos : 0 < D_bin)
    (L_mat : GradedFreeZ (rebinRank D_bin c₂) →ₗ[ℤ] GradedFreeZ (rebinRank D_bin c₃))
    (hmat : ∀ x y, pairingMatrixEntry L_mat x y =
      annularAlgInter orient (belt (rebinSigmaEquiv D_bin hD_pos c₂ x))
        (att (rebinSigmaEquiv D_bin hD_pos c₃ y)) (hfin _ _))
    (V₂ : BlockElementaryF (rebinRank D_bin c₂)) :
    ∃ (R₂ : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁
        (Σ n : ℕ, Fin (c₂ n)) (Σ n : ℕ, Fin (c₃ n)))
      (ctrl₂ : Regular23SlabControl5D Wctrl R₂)
      (belt₂ : (Σ n : ℕ, Fin (c₂ n)) → AnnularCInfFramedSphere M_mid ∅)
      (cS₂ : (Σ n : ℕ, Fin (c₂ n)) → ℝ)
      (hcS₂_pos : ∀ i, 0 < cS₂ i) (hcS₂_le : ∀ i, cS₂ i ≤ 1 / 2),
      R₂.C = R.C ∧
      R₂.hiTube = R.hiTube ∧
      (∀ (i : Σ n : ℕ, Fin (c₂ n)) (u : Metric.closedBall (0 : Euc 2) 2) (θ : SphereS2),
        R₂.loTube i (u, θ) = (belt₂ i).framing (θ, step2ScaledTubeDisk (cS₂ i) (hcS₂_pos i) (hcS₂_le i) u)) ∧
      (∀ i, Function.Injective (belt₂ i).framing) ∧
      (∀ i, (belt₂ i).IsRegular) ∧
      ∃ (hfin₂ : ∀ i j, {q : SphereS2 × SphereS2 | (belt₂ i).core q.1 = (att j).core q.2}.Finite),
        (∀ i j (q : SphereS2 × SphereS2), (belt₂ i).core q.1 = (att j).core q.2 →
          manifoldTransverseSign4D orient
            (annularLocalCoreMap4D (belt₂ i) q.1)
            (annularLocalCoreMap4D (att j) q.2)
            (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        ∀ x y, pairingMatrixEntry (L_mat.comp V₂.toLinearEquiv.toLinearMap) x y =
          annularAlgInter orient (belt₂ (rebinSigmaEquiv D_bin hD_pos c₂ x))
            (att (rebinSigmaEquiv D_bin hD_pos c₃ y)) (hfin₂ _ _) := by
  classical
  have hswap0 : ∀ j i, ∃ hf : {q : SphereS2 × SphereS2 | (att j).core q.1 = (belt i).core q.2}.Finite,
      annularSphereAlgInter orient (att j) (belt i) hf =
        annularSphereAlgInter orient (belt i) (att j) (hfin i j) :=
    fun j i => annularSphereAlgInter_comm orient (belt i) (att j) (hfin i j)
  choose hfin_swap hcomm0 using hswap0
  have htr_swap : ∀ j i (q : SphereS2 × SphereS2), (att j).core q.1 = (belt i).core q.2 →
      manifoldTransverseSign4D orient
        (annularLocalCoreMap4D (att j) q.1)
        (annularLocalCoreMap4D (belt i) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0 := by
    intro j i q hq
    have hEq : annularLocalCoreMap4D (belt i) q.2 (sphereLocalCoord4D q.2) =
        annularLocalCoreMap4D (att j) q.1 (sphereLocalCoord4D q.1) := by
      rw [annularLocalCoreMap4D_apply_coord, annularLocalCoreMap4D_apply_coord]
      exact hq.symm
    rw [manifoldTransverseSign4D_swap orient hEq]
    exact htrans i j (q.2, q.1) hq.symm
  let A₀ : Step2UpperBlockState R.C.lower P (Σ n : ℕ, Fin (c₂ n)) orient att :=
    { H := R.toDualLowerHalf
      att := belt
      scale := cS
      scale_pos := hcS_pos
      scale_le := hcS_le
      tube_eq := fun i θ u => hloTube_eq i u θ
      inj := hbelt_inj
      regular := hbelt_reg
      finite := hfin_swap
      transverse := htr_swap }
  obtain ⟨ops, _h0, _hk, hV_act⟩ := exists_step2FBlockLists V₂
  let eF := step2FOriginalEquiv D_bin hD_pos c₂
  have hAttLF : LocallyFinite (fun j => Set.range (att j).core) := by
    apply R.locallyFinite_hiTube.subset
    intro j; rintro _ ⟨θ, rfl⟩
    let v0 : Metric.closedBall (0 : Euc 2) 2 := ⟨0, mem_closedBall_self (by norm_num)⟩
    refine ⟨(θ, v0), ?_⟩
    rw [hhiTube_eq j θ v0]
    change (att j).framing (θ, ⟨cT j • (0 : Euc 2), _⟩) = (att j).framing (θ, ⟨0, _⟩)
    congr 2; apply Subtype.ext; dsimp only; exact smul_zero _
  let radLo : R.C.lower → ℝ := fun w => (Wctrl.r w.1).1
  have hradLo : Continuous radLo :=
    continuous_subtype_val.comp (Wctrl.continuous_r.comp continuous_subtype_val)
  have hLo3 : ∀ i (q : ModelH3),
      |radLo ((R.toDualLowerHalf.hi.h3Chart i).symm q).1 - (i.1 : ℝ)| ≤ 2 * (ctrl.K : ℝ) :=
    fun i q => (regular23_dualLowerHalf_h3_ctrl ctrl i q).trans (by linarith)
  have hGrade : ∀ k (r : Fin (step2FRank (rebinRank D_bin c₂) k)),
      |((eF ⟨k, r⟩).1 : ℝ) - ((2 * D_bin : ℕ) : ℝ) * (k : ℝ)| ≤ 2 * (D_bin : ℝ) := by
    intro k r
    have hr := step2FOriginalEquiv_radius D_bin hD_pos c₂ k r
    have heq : ((2 * D_bin : ℕ) : ℝ) * (k : ℝ) = 2 * (k : ℝ) * (D_bin : ℝ) := by push_cast; ring
    rw [heq]; exact hr
  obtain ⟨B, hBotB, hHighB, hAlgB, K_lo, hKlo, hH3B, hColB⟩ :=
    exists_step2_strided_block_ops_A5 hSlide A₀ radLo hradLo (fun i => (i.1 : ℝ))
      (2 * (ctrl.K : ℝ)) C_lo (by positivity) hC_lo hLo3
      (regular23_dualLowerHalf_collar_ctrl ctrl)
      (step2_lowerMiddleRadius_continuous_A5 R) (step2_lowerMiddleRadius_compact_A5 R)
      hPathsLo hAttLF (step2FRank (rebinRank D_bin c₂)) eF ops
      (2 * D_bin) (by omega) (2 * (D_bin : ℝ)) (by positivity) hGrade
  let R₂ := R.replaceLowerHalf B.H hBotB
  let ctrl₂ := regular23SlabControl_replaceLowerHalf_of_bounds ctrl B.H hBotB
    K_lo hKlo hH3B hColB hHighB
  have hswapB : ∀ i j, ∃ hf : {q : SphereS2 × SphereS2 | (B.att i).core q.1 = (att j).core q.2}.Finite,
      annularSphereAlgInter orient (B.att i) (att j) hf =
        annularSphereAlgInter orient (att j) (B.att i) (B.finite j i) :=
    fun i j => annularSphereAlgInter_comm orient (att j) (B.att i) (B.finite j i)
  choose hfin₂ hcommB using hswapB
  have htr₂ : ∀ i j (q : SphereS2 × SphereS2), (B.att i).core q.1 = (att j).core q.2 →
      manifoldTransverseSign4D orient
        (annularLocalCoreMap4D (B.att i) q.1)
        (annularLocalCoreMap4D (att j) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0 := by
    intro i j q hq
    have hEq : annularLocalCoreMap4D (att j) q.2 (sphereLocalCoord4D q.2) =
        annularLocalCoreMap4D (B.att i) q.1 (sphereLocalCoord4D q.1) := by
      rw [annularLocalCoreMap4D_apply_coord, annularLocalCoreMap4D_apply_coord]
      exact hq.symm
    rw [manifoldTransverseSign4D_swap orient hEq]
    exact B.transverse j i (q.2, q.1) hq.symm
  refine ⟨R₂, ctrl₂, B.att, B.scale, B.scale_pos, B.scale_le, rfl, rfl,
    fun i u θ => B.tube_eq i θ u, B.inj, B.regular, hfin₂, htr₂, ?_⟩
  intro x y
  let kr := (step2FSigmaEquiv (rebinRank D_bin c₂)).symm x
  have hx_eq : step2FSigmaEquiv (rebinRank D_bin c₂) kr = x :=
    (step2FSigmaEquiv (rebinRank D_bin c₂)).apply_symm_apply x
  rw [← hx_eq, hV_act L_mat y kr.1 kr.2]
  have hB_swap : annularAlgInter orient
      (B.att (rebinSigmaEquiv D_bin hD_pos c₂ (step2FSigmaEquiv (rebinRank D_bin c₂) kr)))
      (att (rebinSigmaEquiv D_bin hD_pos c₃ y)) (hfin₂ _ _) =
      B.alg (rebinSigmaEquiv D_bin hD_pos c₃ y) (eF kr) :=
    hcommB (eF kr) (rebinSigmaEquiv D_bin hD_pos c₃ y)
  rw [hB_swap, hAlgB (rebinSigmaEquiv D_bin hD_pos c₃ y) kr.1 kr.2]
  exact Finset.sum_congr rfl fun q _ => by
    have h0 : A₀.alg (rebinSigmaEquiv D_bin hD_pos c₃ y) (eF ⟨kr.1, q⟩) =
        pairingMatrixEntry L_mat (step2FSigmaEquiv (rebinRank D_bin c₂) ⟨kr.1, q⟩) y := by
      rw [hmat (step2FSigmaEquiv (rebinRank D_bin c₂) ⟨kr.1, q⟩) y]
      exact hcomm0 (rebinSigmaEquiv D_bin hD_pos c₃ y) (eF ⟨kr.1, q⟩)
    rw [h0]

end ApplyBlockOpsA5

/-- **Discharges S2's prepared-product residual (`Step2RealizeControlledPreparedProduct5D`)
from the abstract single framed neck slide (`Step2SingleAnnularHandleSlideUpperHalf5D_A5`)**. -/
theorem step2RealizeControlledPreparedProduct5D_of_singleSlide_A5
    (hSlide : Step2SingleAnnularHandleSlideUpperHalf5D_A5) :
    Step2RealizeControlledPreparedProduct5D := by
  classical
  intro P _ _ _ _ _ _ U hU D eU δ Wctrl M_mid _ _ _ c₂ c₃
    R ctrl C_path hC_path hPaths orient belt att
    hlo hhi hbelt_inj hatt_inj hbelt_reg hatt_reg hfin htrans
    D_bin hD_pos S_mat U₃ V₂ hmat
  let cS₀ : (Σ n : ℕ, Fin (c₂ n)) → ℝ := fun _ => 1 / 2
  let cT₀ : (Σ n : ℕ, Fin (c₃ n)) → ℝ := fun _ => 1 / 2
  have hcS₀_pos : ∀ i, 0 < cS₀ i := fun _ => by norm_num [cS₀]
  have hcS₀_le : ∀ i, cS₀ i ≤ 1 / 2 := fun _ => le_rfl
  have hcT₀_pos : ∀ j, 0 < cT₀ j := fun _ => by norm_num [cT₀]
  have hcT₀_le : ∀ j, cT₀ j ≤ 1 / 2 := fun _ => le_rfl
  -- Stage 1: Apply U₃ on the upper 3-handles via strided rounds
  obtain ⟨R₁, ctrl₁, att₁, cT₁, hcT₁_pos, hcT₁_le, _hC₁, hMidLo₁, hloTube₁,
    hhiTube₁, _hatt₁_inj, hatt₁_reg, hfin₁, htr₁, hmat₁⟩ :=
    exists_step2_apply_blockG_upperHalf_A5 hSlide R ctrl C_path hC_path hPaths
      orient belt att hatt_inj hatt_reg cS₀ hcS₀_pos hcS₀_le cT₀ hcT₀_pos hcT₀_le
      hlo hhi hfin htrans D_bin hD_pos S_mat.equiv.toLinearMap hmat U₃
  -- Derive controlled lower-seam paths from upper-seam paths + middle-collar control
  have hPathsLo₁ :
      HasControlledPaths (fun m : M_mid => (Wctrl.r (R₁.lo.topEmb m).1).1)
        (C_path + 2 * (ctrl.K : ℝ)) := by
    apply hPaths.of_radius_error
    intro m
    have hmid := ctrl.collarMid_ctrl m 1
    have htop : (R.hi.botEmb m).1 = (R.C.collarHomeo.symm (m, 1)).1 := by
      rw [congrArg Subtype.val (R.hi_bot_eq m), R.U_bot.uCol_zero_mem_collar m]
    change |(Wctrl.r (R₁.lo.topEmb m).1).1 - (Wctrl.r (R.hi.botEmb m).1).1| ≤ (ctrl.K : ℝ)
    rw [hMidLo₁ m, htop, abs_sub_comm]
    exact hmid
  have hlo₁ : ∀ (i : Σ n : ℕ, Fin (c₂ n)) (u : Metric.closedBall (0 : Euc 2) 2) (θ : SphereS2),
      R₁.loTube i (u, θ) =
        (belt i).framing (θ, step2ScaledTubeDisk (cS₀ i) (hcS₀_pos i) (hcS₀_le i) u) := by
    rw [hloTube₁]; exact hlo
  -- Stage 2: Apply V₂ on the lower 2-handles via duality and strided rounds
  obtain ⟨R₂, ctrl₂, belt₂, cS₂, hcS₂_pos, hcS₂_le, _hC₂, hhiTube₂, hloTube₂,
    _hbelt₂_inj, hbelt₂_reg, hfin₂, htr₂, hmat₂⟩ :=
    exists_step2_apply_blockF_lowerHalf_A5 hSlide R₁ ctrl₁
      (C_path + 2 * (ctrl.K : ℝ)) (by positivity) hPathsLo₁
      orient belt att₁ hbelt_inj hbelt_reg cS₀ hcS₀_pos hcS₀_le cT₁ hcT₁_pos hcT₁_le
      hlo₁ hhiTube₁ hfin₁ htr₁ D_bin hD_pos
      (U₃.toLinearEquiv.toLinearMap.comp S_mat.equiv.toLinearMap) hmat₁ V₂
  refine ⟨R₂, ctrl₂, belt₂, att₁, cS₂, hcS₂_pos, hcS₂_le, cT₁, hcT₁_pos, hcT₁_le,
    hloTube₂, by rw [hhiTube₂]; exact hhiTube₁, hbelt₂_reg, hatt₁_reg, hfin₂, htr₂, ?_⟩
  intro x y
  rw [← hmat₂ x y, LinearMap.comp_assoc]

/-- **W2-A5 Part 2 Headline Theorem (`bkkpr20Step2Obligation5D_v2_of_singleSlide_A5`)**:
Reduces the ENTIRE lead-adopted Step 2 V2 obligation (`BKKPR20Step2Obligation5D_v2`) to
the single framed neck slide interface `Step2SingleAnnularHandleSlideUpperHalf5D_A5`
(which is definitionally identical to S2's `exists_single_annular_handle_slide_upperHalf_v2_5d`). -/
theorem bkkpr20Step2Obligation5D_v2_of_singleSlide_A5
    (hSlide : Step2SingleAnnularHandleSlideUpperHalf5D_A5) :
    BKKPR20Step2Obligation5D_v2 :=
  step2_v2_of_preparedProduct5D (step2RealizeControlledPreparedProduct5D_of_singleSlide_A5 hSlide)

#print axioms exists_step2_apply_blockG_upperHalf_A5
#print axioms exists_step2_apply_blockF_lowerHalf_A5
#print axioms step2RealizeControlledPreparedProduct5D_of_singleSlide_A5
#print axioms bkkpr20Step2Obligation5D_v2_of_singleSlide_A5

end Poincare4DModern.Outer
