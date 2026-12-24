import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_GenericHalfControl5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_ObligationReductionV2_5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact regularization with preservation of slab control and the marked
cobordism's geometric intersection matrix. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop Poincare4DModern.Algebra
open scoped Manifold ContDiff BigOperators

section
variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ}
    {M_mid M₁ : Type} [MetricSpace M_mid] [ChartedSpace Euc4 M_mid]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    {c₂ c₃ : ℕ → ℕ}

local notation "ι" => (Σ n : ℕ, Fin (c₂ n))
local notation "κ" => (Σ n : ℕ, Fin (c₃ n))

set_option maxHeartbeats 3500000 in
theorem exists_controlled_shrunk_allV_bij_regular23_5d
    (R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁ ι κ)
    (ctrl : Regular23SlabControl5D Wctrl R)
    (belt : ι → AnnularCInfFramedSphere M_mid ∅)
    (att : κ → AnnularCInfFramedSphere M_mid ∅)
    (hbelt_reg : ∀ i, (belt i).IsRegular)
    (hatt_reg : ∀ j, (att j).IsRegular)
    (cS : ι → ℝ) (hcS_pos : ∀ i, 0 < cS i) (hcS_le : ∀ i, cS i ≤ 1 / 2)
    (cT : κ → ℝ) (hcT_pos : ∀ j, 0 < cT j) (hcT_le : ∀ j, cT j ≤ 1 / 2)
    (hloTube_eq : ∀ (i : ι) (u : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
      R.loTube i (u, θ) = (belt i).framing (θ, ⟨cS i • u.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcS_pos i)]
        have hu : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2
        nlinarith only [hu, hcS_pos i, hcS_le i]⟩))
    (hhiTube_eq : ∀ (j : κ) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
      R.hiTube j (θ, w) = (att j).framing (θ, ⟨cT j • w.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos j)]
        have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2
        nlinarith only [hw, hcT_pos j, hcT_le j]⟩)) :
    ∃ (R' : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁ ι κ)
      (ctrl' : Regular23SlabControl5D Wctrl R')
      (belt' : ι → AnnularCInfFramedSphere M_mid ∅)
      (att' : κ → AnnularCInfFramedSphere M_mid ∅),
      R'.C = R.C ∧
      (∀ x : P,
        (R'.lo.collarLoHomeo.symm (x, ⟨0, le_rfl, by norm_num⟩)).1.1 =
          (R.lo.collarLoHomeo.symm (x, ⟨0, le_rfl, by norm_num⟩)).1.1) ∧
      (∀ i, (belt' i).core = (belt i).core) ∧
      (∀ j, (att' j).core = (att j).core) ∧
      (∀ i θ, annularLocalCoreMap4D (belt' i) θ = annularLocalCoreMap4D (belt i) θ) ∧
      (∀ j θ, annularLocalCoreMap4D (att' j) θ = annularLocalCoreMap4D (att j) θ) ∧
      (∀ (i : ι) (u : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
        R'.loTube i (u, θ) = (belt' i).framing (θ, ⟨(1 / 2 : ℝ) • u.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have hu : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2; linarith⟩)) ∧
      (∀ (j : κ) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
        R'.hiTube j (θ, w) = (att' j).framing (θ, ⟨(1 / 2 : ℝ) • w.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2; linarith⟩)) ∧
      (∀ (i : ι) (θ : SphereS2) (v : ClosedD2),
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 ((belt' i).framing (θ, v)) ∘ annularSphereLocalFramedMap4D (belt' i) θ)
            (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1)))) ∧
      (∀ (j : κ) (θ : SphereS2) (v : ClosedD2),
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 ((att' j).framing (θ, v)) ∘ annularSphereLocalFramedMap4D (att' j) θ)
            (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1)))) := by
  classical
  -- Choose uniform all-`v` bijectivity radii `ρS i` and `ρT j` from Theorem 1.
  choose ρS hρS_pos hρS_half hρS_bij using fun i => (belt i).exists_allV_bijective_radius (hbelt_reg i)
  choose ρT hρT_pos hρT_half hρT_bij using fun j => (att j).exists_allV_bijective_radius (hatt_reg j)
  -- Pick shrinking ratios `sS i, sT j ∈ (0, 1/2]` so `rS i := 2 * cS i * sS i ≤ ρS i` and `rT j := 2 * cT j * sT j ≤ ρT j`.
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
  -- Construct the two controlled halves independently. Keeping their existential
  -- witnesses opaque avoids repeated unfolding of the entire block-pasting construction.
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
  let R' := R₁.replaceUpperHalf Hhi hHi_bot
  let ctrl' := regular23SlabControl_replaceUpperHalf_of_bounds ctrl₁ Hhi hHi_bot
    (9 * (ctrl.K : ℝ) + 4) hHi3' hHiCol'
  let belt' : ι → AnnularCInfFramedSphere M_mid ∅ := fun i =>
    (belt i).shiftFrameStep2 0 (rS i) (hrS_pos i) (by rw [norm_zero, zero_add]; linarith [hrS_le i, hρS_half i])
  let att' : κ → AnnularCInfFramedSphere M_mid ∅ := fun j =>
    (att j).shiftFrameStep2 0 (rT j) (hrT_pos j) (by rw [norm_zero, zero_add]; linarith [hrT_le j, hρT_half j])
  have hloTube' : ∀ (i : ι) (u : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
      R'.loTube i (u, θ) = (belt' i).framing (θ, ⟨(1 / 2 : ℝ) • u.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hu : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2; linarith⟩) := fun i u θ => by
    change Hlo.hiTube i (θ,u) = _
    rw [hLoTube i]
    change R.loTube i (⟨sS i • u.1, _⟩, θ) = _
    rw [hloTube_eq i]
    change (belt i).framing (θ, ⟨cS i • (sS i • u.1), _⟩) =
      (belt i).framing (θ, ⟨0 + rS i • ((1 / 2 : ℝ) • u.1), _⟩)
    congr 2; apply Subtype.ext; dsimp only
    rw [zero_add, smul_smul, smul_smul]; congr 1; dsimp only [rS]; ring
  have hhiTube' : ∀ (j : κ) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
      R'.hiTube j (θ, w) = (att' j).framing (θ, ⟨(1 / 2 : ℝ) • w.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2; linarith⟩) := fun j θ w => by
    change Hhi.hiTube j (θ,w) = _
    rw [hHiTube j]
    change R.hiTube j (θ, ⟨sT j • w.1, _⟩) = _
    rw [hhiTube_eq j]
    change (att j).framing (θ, ⟨cT j • (sT j • w.1), _⟩) =
      (att j).framing (θ, ⟨0 + rT j • ((1 / 2 : ℝ) • w.1), _⟩)
    congr 2; apply Subtype.ext; dsimp only
    rw [zero_add, smul_smul, smul_smul]; congr 1; dsimp only [rT]; ring
  exact ⟨R', ctrl', belt', att', rfl,
    fun x => (ctrl'.bot_eq x).trans (ctrl.bot_eq x).symm,
    fun i => (belt i).shiftFrame_zero_coreStep2 (rS i) (hrS_pos i) _,
    fun j => (att j).shiftFrame_zero_coreStep2 (rT j) (hrT_pos j) _,
    fun i θ => (belt i).shiftFrame_zero_localCoreMapStep2 (rS i) (hrS_pos i) _ θ,
    fun j θ => (att j).shiftFrame_zero_localCoreMapStep2 (rT j) (hrT_pos j) _ θ,
    hloTube', hhiTube',
    fun i θ v => hρS_bij i 0 (rS i) (hrS_pos i) (by simpa using hrS_le i) θ v,
    fun j θ v => hρT_bij j 0 (rT j) (hrT_pos j) (by simpa using hrT_le j) θ v⟩

end

/-- Core and local-core-map equality transports the signed finite intersection
number exactly, including proof-dependent finite witness. -/
theorem step2AnnularAlgInter_congr_core
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    (S T S' T' : AnnularCInfFramedSphere M ∅)
    (hSc : S'.core = S.core) (hTc : T'.core = T.core)
    (hSm : ∀ θ, annularLocalCoreMap4D S' θ = annularLocalCoreMap4D S θ)
    (hTm : ∀ θ, annularLocalCoreMap4D T' θ = annularLocalCoreMap4D T θ)
    (hfin : {q : SphereS2 × SphereS2 | S.core q.1 = T.core q.2}.Finite)
    (hfin' : {q : SphereS2 × SphereS2 | S'.core q.1 = T'.core q.2}.Finite) :
    annularAlgInter orient S' T' hfin' = annularAlgInter orient S T hfin := by
  classical
  let A := {q : SphereS2 × SphereS2 | S.core q.1 = T.core q.2}
  let B := {q : SphereS2 × SphereS2 | S'.core q.1 = T'.core q.2}
  have hAB : A = B := by ext q; simp only [A, B, mem_setOf_eq, hSc, hTc]
  let e : A ≃ B :=
    { toFun := fun q => ⟨q.1, hAB ▸ q.2⟩
      invFun := fun q => ⟨q.1, hAB.symm ▸ q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  letI : Fintype A := hfin.fintype
  letI : Fintype B := hfin'.fintype
  unfold annularAlgInter
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun q _ => by
    change manifoldTransverseSign4D orient (annularLocalCoreMap4D S' q.1.1)
      (annularLocalCoreMap4D T' q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2) =
      manifoldTransverseSign4D orient (annularLocalCoreMap4D S q.1.1)
      (annularLocalCoreMap4D T q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)
    rw [hSm, hTm]

#print axioms exists_controlled_shrunk_allV_bij_regular23_5d
#print axioms step2AnnularAlgInter_congr_core

end Poincare4DModern.Outer
