import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_GenericHalfControl5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_FinalRegularization5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_ObligationReduction5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # W2-A5 Part 1: Slab-control transfer through simultaneous tube shrinking

Upgrades the simultaneous tube-shrinking theorem (`exists_shrunk_allV_bij_regular23_5d`)
to carry `Regular23SlabControl5D` for the SAME control witness `Wctrl` (both on `R_final`
and after the identity reindexing `regular23SlabControl_reindex_refl`), preserving the
bottom marking `cappedBottom U x`, all framing injectivity/local-finiteness/disjointness
and tube-range inclusion properties, all-`v` bijectivity, exact `step2HalfDisk` tube
identities, and transverse algebraic intersection numbers in the exact form needed for
`R_final` in `Step2RealizeControlledBlockProduct5D`.

Note: builds cleanly on S2's compiled `exists_controlled_shrinkUpperHalf_5d`,
`regular23SlabControl_replaceLowerHalf_of_bounds`,
`regular23SlabControl_replaceUpperHalf_of_bounds`, and `step2AnnularAlgInter_congr_core`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop Poincare4DModern.Algebra
open scoped Manifold ContDiff BigOperators

section SimultaneousShrinkA5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    {M_mid M₁ : Type} [MetricSpace M_mid] [ChartedSpace Euc4 M_mid]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    {c₂ c₃ : ℕ → ℕ}

set_option maxHeartbeats 3500000 in
/-- **W2-A5 Main Theorem — Controlled Simultaneous Tube Shrinking (`exists_controlled_simultaneous_shrink_R_final_A5`)**:
Given a slab-controlled regular 2/3 handle cobordism `R` with regular annular belt and
attaching spheres realizing `R.loTube` and `R.hiTube` at arbitrary positive scales
`cS i, cT j ≤ 1/2` and having finite transverse core intersections, simultaneously shrinks
both halves to produce `(R_final, ctrl_final, ctrl_final_refl, belt_final, att_final)` with:
- `Regular23SlabControl5D Wctrl R_final` for the SAME control witness `Wctrl`,
- `ctrl_final_refl = regular23SlabControl_reindex_refl ctrl_final` on the identity-reindexed cobordism,
- exact bottom marking `cappedBottom U x` (and equality with `R`'s bottom),
- identical cores and `annularLocalCoreMap4D`,
- exact `step2HalfDisk` tube equations on both halves,
- framing injectivity, local finiteness, pairwise disjointness, and tube-range inclusions,
- all-`v` derivative bijectivity for both families,
- preserved finiteness, transversality, and exact `annularAlgInter` entries. -/
theorem exists_controlled_simultaneous_shrink_R_final_A5
    (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
    (R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁
      (Σ n : ℕ, Fin (c₂ n)) (Σ n : ℕ, Fin (c₃ n)))
    (ctrl : Regular23SlabControl5D Wctrl R)
    (orient : SmoothOrientation4D M_mid)
    (belt : (Σ n : ℕ, Fin (c₂ n)) → AnnularCInfFramedSphere M_mid ∅)
    (att : (Σ n : ℕ, Fin (c₃ n)) → AnnularCInfFramedSphere M_mid ∅)
    (hbelt_reg : ∀ i, (belt i).IsRegular)
    (hatt_reg : ∀ j, (att j).IsRegular)
    (cS : (Σ n : ℕ, Fin (c₂ n)) → ℝ) (hcS_pos : ∀ i, 0 < cS i) (hcS_le : ∀ i, cS i ≤ 1 / 2)
    (cT : (Σ n : ℕ, Fin (c₃ n)) → ℝ) (hcT_pos : ∀ j, 0 < cT j) (hcT_le : ∀ j, cT j ≤ 1 / 2)
    (hloTube_eq : ∀ (i : Σ n : ℕ, Fin (c₂ n)) (u : Metric.closedBall (0 : Euc 2) 2) (θ : SphereS2),
      R.loTube i (u, θ) = (belt i).framing (θ, ⟨cS i • u.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcS_pos i)]
        have hu : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2
        nlinarith only [hu, hcS_pos i, hcS_le i]⟩))
    (hhiTube_eq : ∀ (j : Σ n : ℕ, Fin (c₃ n)) (θ : SphereS2) (v : Metric.closedBall (0 : Euc 2) 2),
      R.hiTube j (θ, v) = (att j).framing (θ, ⟨cT j • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos j)]
        have hv : ‖v.1‖ ≤ 2 := mem_closedBall_zero_iff.mp v.2
        nlinarith only [hv, hcT_pos j, hcT_le j]⟩))
    (hfin : ∀ i j, {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att j).core q.2}.Finite)
    (htrans : ∀ i j (q : SphereS2 × SphereS2), (belt i).core q.1 = (att j).core q.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (belt i) q.1)
        (annularSphereLocalCoreMap4D (att j) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) :
    ∃ (R_final : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁
        (Σ n : ℕ, Fin (c₂ n)) (Σ n : ℕ, Fin (c₃ n)))
      (ctrl_final : Regular23SlabControl5D Wctrl R_final)
      (ctrl_final_refl : Regular23SlabControl5D Wctrl
        (reindexRegular23Cobordism5D R_final (Equiv.refl _) (Equiv.refl _)))
      (belt_final : (Σ n : ℕ, Fin (c₂ n)) → AnnularCInfFramedSphere M_mid ∅)
      (att_final : (Σ n : ℕ, Fin (c₃ n)) → AnnularCInfFramedSphere M_mid ∅),
      R_final.C = R.C ∧
      ctrl_final_refl = regular23SlabControl_reindex_refl ctrl_final ∧
      (∀ x : P,
        (R_final.lo.collarLoHomeo.symm (x, ⟨0, le_rfl, by norm_num⟩)).1.1 = cappedBottom U x) ∧
      (∀ x : P,
        (R_final.lo.collarLoHomeo.symm (x, ⟨0, le_rfl, by norm_num⟩)).1.1 =
          (R.lo.collarLoHomeo.symm (x, ⟨0, le_rfl, by norm_num⟩)).1.1) ∧
      (∀ i, (belt_final i).core = (belt i).core) ∧
      (∀ j, (att_final j).core = (att j).core) ∧
      (∀ i θ, annularLocalCoreMap4D (belt_final i) θ = annularLocalCoreMap4D (belt i) θ) ∧
      (∀ j θ, annularLocalCoreMap4D (att_final j) θ = annularLocalCoreMap4D (att j) θ) ∧
      (∀ i (u : Metric.closedBall (0 : Euc 2) 2) (θ : SphereS2),
        R_final.loTube i (u, θ) = (belt_final i).framing (θ, step2HalfDisk u)) ∧
      (∀ j (θ : SphereS2) (v : Metric.closedBall (0 : Euc 2) 2),
        R_final.hiTube j (θ, v) = (att_final j).framing (θ, step2HalfDisk v)) ∧
      (∀ i, Function.Injective (belt_final i).framing) ∧
      (∀ j, Function.Injective (att_final j).framing) ∧
      LocallyFinite (fun i => Set.range (belt_final i).framing) ∧
      LocallyFinite (fun j => Set.range (att_final j).framing) ∧
      Pairwise (Function.onFun Disjoint fun i => Set.range (belt_final i).framing) ∧
      Pairwise (Function.onFun Disjoint fun j => Set.range (att_final j).framing) ∧
      (∀ i, Set.range (R_final.loTube i) ⊆ Set.range (R.loTube i)) ∧
      (∀ j, Set.range (R_final.hiTube j) ⊆ Set.range (R.hiTube j)) ∧
      (∀ i (θ : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((belt_final i).framing (θ, v)) ∘
          annularSphereLocalFramedMap4D (belt_final i) θ)
          (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1)))) ∧
      (∀ j (θ : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((att_final j).framing (θ, v)) ∘
          annularSphereLocalFramedMap4D (att_final j) θ)
          (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1)))) ∧
      ∃ (hfin_final : ∀ i j, {q : SphereS2 × SphereS2 |
          (belt_final i).core q.1 = (att_final j).core q.2}.Finite),
        (∀ i j (q : SphereS2 × SphereS2),
          (belt_final i).core q.1 = (att_final j).core q.2 →
          manifoldTransverseSign4D orient
            (annularSphereLocalCoreMap4D (belt_final i) q.1)
            (annularSphereLocalCoreMap4D (att_final j) q.2)
            (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ i j, annularAlgInter orient (belt_final i) (att_final j) (hfin_final i j) =
          annularAlgInter orient (belt i) (att j) (hfin i j)) := by
  classical
  let ι := Σ n : ℕ, Fin (c₂ n)
  let κ := Σ n : ℕ, Fin (c₃ n)
  choose ρS hρS_pos hρS_half hρS_bij using fun i => (belt i).exists_allV_bijective_radius (hbelt_reg i)
  choose ρT hρT_pos hρT_half hρT_bij using fun j => (att j).exists_allV_bijective_radius (hatt_reg j)
  let sS : ι → ℝ := fun i => min (1 / 2) (ρS i / (2 * cS i))
  have hsS_pos : ∀ i, 0 < sS i := fun i =>
    lt_min (by norm_num) (div_pos (hρS_pos i) (by linarith [hcS_pos i]))
  have hsS_le : ∀ i, sS i ≤ 1 / 2 := fun i => min_le_left _ _
  let rS : ι → ℝ := fun i => 2 * cS i * sS i
  have hrS_pos : ∀ i, 0 < rS i := fun i => mul_pos (by linarith [hcS_pos i]) (hsS_pos i)
  have hrS_le : ∀ i, rS i ≤ ρS i := fun i => by
    have hle : sS i ≤ ρS i / (2 * cS i) := min_le_right _ _
    have h2c : 0 < 2 * cS i := by linarith [hcS_pos i]
    have hmul := (le_div_iff₀ h2c).mp hle
    dsimp only [rS]; linarith
  let sT : κ → ℝ := fun j => min (1 / 2) (ρT j / (2 * cT j))
  have hsT_pos : ∀ j, 0 < sT j := fun j =>
    lt_min (by norm_num) (div_pos (hρT_pos j) (by linarith [hcT_pos j]))
  have hsT_le : ∀ j, sT j ≤ 1 / 2 := fun j => min_le_left _ _
  let rT : κ → ℝ := fun j => 2 * cT j * sT j
  have hrT_pos : ∀ j, 0 < rT j := fun j => mul_pos (by linarith [hcT_pos j]) (hsT_pos j)
  have hrT_le : ∀ j, rT j ≤ ρT j := fun j => by
    have hle : sT j ≤ ρT j / (2 * cT j) := min_le_right _ _
    have h2c : 0 < 2 * cT j := by linarith [hcT_pos j]
    have hmul := (le_div_iff₀ h2c).mp hle
    dsimp only [rT]; linarith
  let radLo : R.C.lower → ℝ := fun w => (Wctrl.r w.1).1
  let radHi : R.C.upper → ℝ := fun w => (Wctrl.r w.1).1
  have hradLo : Continuous radLo :=
    continuous_subtype_val.comp (Wctrl.continuous_r.comp continuous_subtype_val)
  have hradHi : Continuous radHi :=
    continuous_subtype_val.comp (Wctrl.continuous_r.comp continuous_subtype_val)
  have hK_lo : 0 ≤ 2 * (ctrl.K : ℝ) := by positivity
  have hK_hi : 0 ≤ (ctrl.K : ℝ) := by positivity
  have hLo3 : ∀ i (q : ModelH3),
      |radLo ((R.toDualLowerHalf.hi.h3Chart i).symm q).1 - (i.1 : ℝ)| ≤ 2 * (ctrl.K : ℝ) :=
    fun i q => (regular23_dualLowerHalf_h3_ctrl ctrl i q).trans (by linarith)
  obtain ⟨Hlo, hLo_bot, _hLo_r, _hLo_belt, hLo_high, hLoTube,
    hLo3', hLoCol', _hLoBound⟩ :=
    exists_controlled_shrinkUpperHalf_5d R.toDualLowerHalf radLo hradLo
      (fun i => (i.1 : ℝ)) (2 * (ctrl.K : ℝ)) hK_lo hLo3
      (regular23_dualLowerHalf_collar_ctrl ctrl) sS hsS_pos hsS_le
  obtain ⟨Hhi, hHi_bot, _hHi_r, _hHi_belt, _hHi_high, hHiTube,
    hHi3', hHiCol', _hHiBound⟩ :=
    exists_controlled_shrinkUpperHalf_5d R.toUpperHalf radHi hradHi
      (fun j => (j.1 : ℝ)) (ctrl.K : ℝ) hK_hi ctrl.h3_ctrl ctrl.collarHi_ctrl
      sT hsT_pos hsT_le
  let R₁ := R.replaceLowerHalf Hlo hLo_bot
  let ctrl₁ := regular23SlabControl_replaceLowerHalf_of_bounds ctrl Hlo hLo_bot
    (9 * (2 * (ctrl.K : ℝ)) + 4) (by positivity) hLo3' hLoCol' hLo_high
  let R_final := R₁.replaceUpperHalf Hhi hHi_bot
  let ctrl_final := regular23SlabControl_replaceUpperHalf_of_bounds ctrl₁ Hhi hHi_bot
    (9 * (ctrl.K : ℝ) + 4) hHi3' hHiCol'
  let belt_final : ι → AnnularCInfFramedSphere M_mid ∅ := fun i =>
    (belt i).shiftFrameStep2 0 (rS i) (hrS_pos i) (by rw [norm_zero, zero_add]; linarith [hrS_le i, hρS_half i])
  let att_final : κ → AnnularCInfFramedSphere M_mid ∅ := fun j =>
    (att j).shiftFrameStep2 0 (rT j) (hrT_pos j) (by rw [norm_zero, zero_add]; linarith [hrT_le j, hρT_half j])
  have hloTube' : ∀ (i : ι) (u : Metric.closedBall (0 : Euc 2) 2) (θ : SphereS2),
      R_final.loTube i (u, θ) = (belt_final i).framing (θ, step2HalfDisk u) := fun i u θ => by
    change Hlo.hiTube i (θ, u) = _
    rw [hLoTube i]
    change R.loTube i (⟨sS i • u.1, _⟩, θ) = _
    rw [hloTube_eq i]
    change (belt i).framing (θ, ⟨cS i • (sS i • u.1), _⟩) =
      (belt i).framing (θ, ⟨0 + rS i • ((1 / 2 : ℝ) • u.1), _⟩)
    congr 2; apply Subtype.ext; dsimp only
    rw [zero_add, smul_smul, smul_smul]; congr 1; dsimp only [rS]; ring
  have hhiTube' : ∀ (j : κ) (θ : SphereS2) (v : Metric.closedBall (0 : Euc 2) 2),
      R_final.hiTube j (θ, v) = (att_final j).framing (θ, step2HalfDisk v) := fun j θ v => by
    change Hhi.hiTube j (θ, v) = _
    rw [hHiTube j]
    change R.hiTube j (θ, ⟨sT j • v.1, _⟩) = _
    rw [hhiTube_eq j]
    change (att j).framing (θ, ⟨cT j • (sT j • v.1), _⟩) =
      (att j).framing (θ, ⟨0 + rT j • ((1 / 2 : ℝ) • v.1), _⟩)
    congr 2; apply Subtype.ext; dsimp only
    rw [zero_add, smul_smul, smul_smul]; congr 1; dsimp only [rT]; ring
  have hlo_sub : ∀ i, Set.range (R_final.loTube i) ⊆ Set.range (R.loTube i) := by
    intro i; rintro _ ⟨⟨u, θ⟩, rfl⟩
    change Hlo.hiTube i (θ, u) ∈ Set.range (R.loTube i)
    rw [hLoTube i]
    exact ⟨_, rfl⟩
  have hhi_sub : ∀ j, Set.range (R_final.hiTube j) ⊆ Set.range (R.hiTube j) := by
    intro j; rintro _ ⟨⟨θ, v⟩, rfl⟩
    change Hhi.hiTube j (θ, v) ∈ Set.range (R.hiTube j)
    rw [hHiTube j]
    exact ⟨_, rfl⟩
  have hdouble (v : ClosedD2) :
      step2HalfDisk ⟨(2 : ℝ) • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [mem_closedBall_zero_iff.mp v.2]⟩ = v := by
    apply Subtype.ext
    change (1 / 2 : ℝ) • ((2 : ℝ) • v.1) = v.1
    rw [smul_smul]; norm_num
  have hrange_belt : ∀ i, Set.range (belt_final i).framing = Set.range (R_final.loTube i) := by
    intro i; ext m; constructor
    · rintro ⟨⟨θ, v⟩, rfl⟩
      refine ⟨(⟨(2 : ℝ) • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [mem_closedBall_zero_iff.mp v.2]⟩, θ), ?_⟩
      rw [hloTube' i, hdouble v]
    · rintro ⟨⟨u, θ⟩, rfl⟩
      exact ⟨(θ, step2HalfDisk u), (hloTube' i u θ).symm⟩
  have hrange_att : ∀ j, Set.range (att_final j).framing = Set.range (R_final.hiTube j) := by
    intro j; ext m; constructor
    · rintro ⟨⟨θ, v⟩, rfl⟩
      refine ⟨(θ, ⟨(2 : ℝ) • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [mem_closedBall_zero_iff.mp v.2]⟩), ?_⟩
      rw [hhiTube' j, hdouble v]
    · rintro ⟨⟨θ, v⟩, rfl⟩
      exact ⟨(θ, step2HalfDisk v), (hhiTube' j θ v).symm⟩
  have hbelt_inj' : ∀ i, Function.Injective (belt_final i).framing := by
    intro i p₁ p₂ hEq
    let u₁ : Metric.closedBall (0 : Euc 2) 2 := ⟨(2 : ℝ) • p₁.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [mem_closedBall_zero_iff.mp p₁.2.2]⟩
    let u₂ : Metric.closedBall (0 : Euc 2) 2 := ⟨(2 : ℝ) • p₂.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [mem_closedBall_zero_iff.mp p₂.2.2]⟩
    have ht : R_final.loTube i (u₁, p₁.1) = R_final.loTube i (u₂, p₂.1) := by
      rw [hloTube' i, hloTube' i, hdouble p₁.2, hdouble p₂.2]; exact hEq
    have hp := R_final.injective_loTube i ht
    exact Prod.ext (Prod.mk.inj hp).2
      (Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (2 : ℝ) ≠ 0)
        (congrArg Subtype.val (Prod.mk.inj hp).1)))
  have hatt_inj' : ∀ j, Function.Injective (att_final j).framing := by
    intro j p₁ p₂ hEq
    let v₁ : Metric.closedBall (0 : Euc 2) 2 := ⟨(2 : ℝ) • p₁.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [mem_closedBall_zero_iff.mp p₁.2.2]⟩
    let v₂ : Metric.closedBall (0 : Euc 2) 2 := ⟨(2 : ℝ) • p₂.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [mem_closedBall_zero_iff.mp p₂.2.2]⟩
    have ht : R_final.hiTube j (p₁.1, v₁) = R_final.hiTube j (p₂.1, v₂) := by
      rw [hhiTube' j, hhiTube' j, hdouble p₁.2, hdouble p₂.2]; exact hEq
    have hp := R_final.injective_hiTube j ht
    exact Prod.ext (Prod.mk.inj hp).1
      (Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (2 : ℝ) ≠ 0)
        (congrArg Subtype.val (Prod.mk.inj hp).2)))
  have hSc : ∀ i, (belt_final i).core = (belt i).core :=
    fun i => (belt i).shiftFrame_zero_coreStep2 (rS i) (hrS_pos i) _
  have hTc : ∀ j, (att_final j).core = (att j).core :=
    fun j => (att j).shiftFrame_zero_coreStep2 (rT j) (hrT_pos j) _
  have hSm : ∀ i θ, annularLocalCoreMap4D (belt_final i) θ = annularLocalCoreMap4D (belt i) θ :=
    fun i θ => (belt i).shiftFrame_zero_localCoreMapStep2 (rS i) (hrS_pos i) _ θ
  have hTm : ∀ j θ, annularLocalCoreMap4D (att_final j) θ = annularLocalCoreMap4D (att j) θ :=
    fun j θ => (att j).shiftFrame_zero_localCoreMapStep2 (rT j) (hrT_pos j) _ θ
  have hfin_final : ∀ i j, {q : SphereS2 × SphereS2 |
      (belt_final i).core q.1 = (att_final j).core q.2}.Finite := fun i j => by
    simpa only [hSc i, hTc j] using hfin i j
  have htr_final : ∀ i j (q : SphereS2 × SphereS2),
      (belt_final i).core q.1 = (att_final j).core q.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (belt_final i) q.1)
        (annularSphereLocalCoreMap4D (att_final j) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0 := by
    intro i j q hq
    have hq0 : (belt i).core q.1 = (att j).core q.2 := by
      simpa only [hSc i, hTc j] using hq
    have ht := htrans i j q hq0
    change manifoldTransverseSign4D orient (annularLocalCoreMap4D (belt_final i) q.1)
      (annularLocalCoreMap4D (att_final j) q.2) (sphereLocalCoord4D q.1)
      (sphereLocalCoord4D q.2) ≠ 0
    rw [hSm i, hTm j]
    exact ht
  refine ⟨R_final, ctrl_final, regular23SlabControl_reindex_refl ctrl_final,
    belt_final, att_final, rfl, rfl,
    ctrl_final.bot_eq,
    fun x => (ctrl_final.bot_eq x).trans (ctrl.bot_eq x).symm,
    hSc, hTc, hSm, hTm,
    hloTube', hhiTube',
    hbelt_inj', hatt_inj',
    R_final.locallyFinite_loTube.subset (fun i => (hrange_belt i).le),
    R_final.locallyFinite_hiTube.subset (fun j => (hrange_att j).le),
    fun i₁ i₂ hne => by
      change Disjoint (Set.range (belt_final i₁).framing) (Set.range (belt_final i₂).framing)
      rw [hrange_belt i₁, hrange_belt i₂]; exact R_final.disjoint_loTube hne,
    fun j₁ j₂ hne => by
      change Disjoint (Set.range (att_final j₁).framing) (Set.range (att_final j₂).framing)
      rw [hrange_att j₁, hrange_att j₂]; exact R_final.disjoint_hiTube hne,
    hlo_sub, hhi_sub,
    fun i θ v => hρS_bij i 0 (rS i) (hrS_pos i) (by simpa using hrS_le i) θ v,
    fun j θ v => hρT_bij j 0 (rT j) (hrT_pos j) (by simpa using hrT_le j) θ v,
    hfin_final, htr_final,
    fun i j => step2AnnularAlgInter_congr_core orient (belt i) (att j)
      (belt_final i) (att_final j) (hSc i) (hTc j) (hSm i) (hTm j) (hfin i j) (hfin_final i j)⟩

end SimultaneousShrinkA5

#print axioms exists_controlled_simultaneous_shrink_R_final_A5

end Poincare4DModern.Outer
