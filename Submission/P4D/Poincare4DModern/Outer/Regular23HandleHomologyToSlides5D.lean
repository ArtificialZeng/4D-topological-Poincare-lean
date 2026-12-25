import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.Regular23PontryaginThomAlgebra5D
import Submission.P4D.Poincare4DModern.Outer.Pure23MorseDiagonalization5D
import Submission.P4D.Poincare4DModern.Outer.HandleExcisionAndMorseSmaleUnconditional5D
import Submission.P4D.Poincare4DModern.Outer.ControlledSingularHomology5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Self-Certifying Regular 2/3-Handle Homology, Pontryagin–Thom Boundary Formula, and Controlled Handle Slides

This module proves that **ANY** slab-controlled regular 2/3-handle cobordism
`R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁ (Σ n, Fin (c₂ n)) (Σ m, Fin (c₃ m))`
equipped with smooth regular transverse annular belt/attaching 2-spheres `(beltAnn, attAnn)`
**self-certifies** its exact geometric intersection matrix `annularAlgInter orient (beltAnn i) (attAnn j)`
as a bounded-spread `ℤ`-linear equivalence `GradedFreeZ c₃ ≃ₗ[ℤ] GradedFreeZ c₂` (and its transpose
`GradedFreeZ c₂ ≃ₗ[ℤ] GradedFreeZ c₃`), yielding controlled unimodular handle-slide factorizations
`(U₂, V₃, perm₃₂)` and `(U₃, V₂, perm₂₃)` reducing `annularAlgInter` directly to a Kronecker delta:

1. **Part 1 — Pontryagin–Thom Radial Collapse Isomorphism on `H₂(D², S¹) ≅ H₂(S², {southPole 2}) ≅ H₂(S²)`**:
   - Proves `ptRadialCollapse 2 zero_lt_one` induces an isomorphism `H₂(D², S¹) ≅ H₂(S², {southPole 2})`
     via open-ball excision `ball 0 (1/2) ≃ₜ {x : stdSphere 2 | 5/13 < x.1 2}`.
   - Exports `ptRadialCollapse2Sign : ℤ` (`ε_pt * ε_pt = 1`).
2. **Part 2 — Generic Finite Disjoint Handle-Attachment Relative Homology**:
   - For ANY closed base `A ⊆ W` and finite pairwise disjoint closed `k`-handles `H i ≃ₜ handleBox k m`
     attached along `stdDiskBdry k × stdDisk m`, proves `H_j(B, A) = 0` (`j ≠ k`) and constructs
     `handleAttachAddEquiv : (I → ℤ) ≃+ H_k(B, A)` satisfying
     `handleAttachAddEquiv f = ∑ i, f i • coreGen i`.
3. **Part 3–6** (appended next): Shifted-radius whole-handle filtration on `CappedCylinder U`,
   extended collapse functoriality, controlled `LinearEquiv` via `controlled_filtration_exactness_5d`,
   and controlled handle-slide factorization via `Pure23MorseDiagonalization5D`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function CategoryTheory CategoryTheory.Limits
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

/-! ## Part 1 — Pontryagin–Thom Radial Collapse Isomorphism (`H₂(D², S¹) ≅ H₂(S², {southPole 2}) ≅ H₂(S²)`) -/

section PTRadialCollapseHomology

/-- Singleton `{southPole 2} ⊆ stdSphere 2` has vanishing singular homology in positive degrees. -/
private lemma singH_singleton_isZero (p : stdSphere 2) {j : ℕ} (hj : j ≠ 0) :
    IsZero (singH ({p} : Set (stdSphere 2)) j) := by
  letI : ContractibleSpace ({p} : Set (stdSphere 2)) := inferInstance
  exact singH_isZero_of_contractible hj

/-- Canonical isomorphism `H₂(S²; ℤ) ≅ H₂(S², {southPole 2}; ℤ)` from the exact sequence of the pair. -/
def sphereSingletonPairIso :
    singH (stdSphere 2) 2 ≅ relH (Set.subset_univ ({southPole 2} : Set (stdSphere 2))) 2 := by
  let P := topSSetPair (Set.subset_univ ({southPole 2} : Set (stdSphere 2)))
  have hZ2 : IsZero (singH ({southPole 2} : Set (stdSphere 2)) 2) :=
    singH_singleton_isZero (southPole 2) (by decide)
  have hZ1 : IsZero (singH ({southPole 2} : Set (stdSphere 2)) 1) :=
    singH_singleton_isZero (southPole 2) (by decide)
  have hmono : Mono (P.homologyπ ZAb₀ 2) := by
    rw [AddCommGrpCat.mono_iff_injective]
    intro x y hxy
    have hsub : P.homologyπ ZAb₀ 2 (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨a, ha⟩ := (ShortComplex.ab_exact_iff _).mp (P.homology_exact₂ ZAb₀ 2) (x - y) hsub
    have ha0 : a = 0 := eq_zero_of_isZero hZ2 a
    rw [ha0] at ha
    change (SSet.homologyMap P.hom ZAb₀ 2).hom 0 = x - y at ha
    rw [map_zero] at ha
    exact sub_eq_zero.mp ha.symm
  have hepi : Epi (P.homologyπ ZAb₀ 2) := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro z
    exact (ShortComplex.ab_exact_iff _).mp (P.homology_exact₃ ZAb₀ 2 1 rfl) z
      (eq_zero_of_isZero hZ1 _)
  have hiso : IsIso (P.homologyπ ZAb₀ 2) := isIso_of_mono_of_epi (P.homologyπ ZAb₀ 2)
  exact (singHIsoOfHomeo (Homeomorph.Set.univ (stdSphere 2)).symm 2).trans
    (@asIso _ _ _ _ (P.homologyπ ZAb₀ 2) hiso)

/-- Helper: `ptRadialCollapse 2 zero_lt_one` restricted to `stdDisk 2` as a map into `Set.univ : Set (stdSphere 2)`. -/
def ptRadialCollapse2DiskMap : C(stdDisk 2, (Set.univ : Set (stdSphere 2))) :=
  ⟨fun u => ⟨ptRadialCollapse 2 zero_lt_one u.1, trivial⟩,
    ((ptRadialCollapse 2 zero_lt_one).continuous.comp continuous_subtype_val).subtype_mk _⟩

lemma ptRadialCollapse2DiskMap_bdry (a : stdDiskBdry 2) :
    (ptRadialCollapse2DiskMap ⟨a.1, stdDiskBdry_subset 2 a.2⟩).1 ∈ ({southPole 2} : Set (stdSphere 2)) := by
  change ptRadialCollapse 2 zero_lt_one a.1 = southPole 2
  have h1 : ‖a.1‖ = 1 := by simpa only [stdDiskBdry, Metric.mem_sphere, dist_zero_right] using a.2
  unfold ptRadialCollapse
  dsimp only [ContinuousMap.coe_mk]
  exact ite_eq_right (by linarith)

/-- Radial stretch inverse coefficient `2 / (1 + √(1 + 4 ‖z‖²))`. -/
private def radialUnstretchCoeff (z : EucN 2) : ℝ :=
  2 / (1 + Real.sqrt (1 + 4 * ‖z‖ ^ 2))

private lemma radialUnstretchCoeff_pos (z : EucN 2) : 0 < radialUnstretchCoeff z := by
  unfold radialUnstretchCoeff
  have hs : 0 ≤ Real.sqrt (1 + 4 * ‖z‖ ^ 2) := Real.sqrt_nonneg _
  positivity

private lemma radialUnstretchCoeff_eq (z : EucN 2) :
    let c := radialUnstretchCoeff z
    1 - (c * ‖z‖) ^ 2 = c := by
  dsimp only [radialUnstretchCoeff]
  set s := Real.sqrt (1 + 4 * ‖z‖ ^ 2)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have h1s : 1 + s ≠ 0 := by linarith
  have hs_sq : s ^ 2 = 1 + 4 * ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
  have h4 : 4 * ‖z‖ ^ 2 = s ^ 2 - 1 := by linarith
  field_simp [h1s]
  nlinarith [hs_sq]

private lemma radialUnstretch_norm_lt_half {z : EucN 2} (hz : ‖z‖ < 2 / 3) :
    ‖radialUnstretchCoeff z • z‖ < 1 / 2 := by
  have hc_pos : 0 < radialUnstretchCoeff z := radialUnstretchCoeff_pos z
  rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
  set s := Real.sqrt (1 + 4 * ‖z‖ ^ 2)
  have h1s_pos : 0 < 1 + s := by linarith [Real.sqrt_nonneg (1 + 4 * ‖z‖ ^ 2)]
  change (2 / (1 + s)) * ‖z‖ < 1 / 2
  rw [div_mul_eq_mul_div, div_lt_iff₀ h1s_pos]
  have hs_ge : 1 ≤ s := by
    have : (1 : ℝ) ≤ 1 + 4 * ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
    have hsq := Real.sqrt_le_sqrt this
    rwa [Real.sqrt_one] at hsq
  have hsq_lt : 4 * ‖z‖ - 1 < s := by
    by_cases hneg : 4 * ‖z‖ - 1 ≤ 0
    · linarith
    · push Not at hneg
      have h1 : (4 * ‖z‖ - 1) ^ 2 < s ^ 2 := by
        have hs_sq : s ^ 2 = 1 + 4 * ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
        rw [hs_sq]
        have hpos_z : 0 < ‖z‖ := by linarith
        nlinarith [hz, hpos_z]
      nlinarith
  linarith

private lemma radialStretch_norm_lt_two_thirds {v : EucN 2} (hv : ‖v‖ < 1 / 2) :
    ‖((1 : ℝ) - ‖v‖ ^ 2)⁻¹ • v‖ < 2 / 3 := by
  have hden : 3 / 4 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have hden_pos : 0 < 1 - ‖v‖ ^ 2 := by linarith
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le), inv_mul_eq_div,
    div_lt_iff₀ hden_pos]
  nlinarith [norm_nonneg v]

/-- Explicit open spherical cap `U_cap := {x : stdSphere 2 | 5 / 13 < x.1 2}` around `northPole 2`. -/
private def ptCapSet : Set (stdSphere 2) :=
  {x : stdSphere 2 | (5 / 13 : ℝ) < x.1 (Fin.last 2)}

private lemma isOpen_ptCapSet : IsOpen ptCapSet :=
  isOpen_lt continuous_const ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (Fin.last 2)).comp continuous_subtype_val)

private lemma ptCapSet_ne_southPole {x : stdSphere 2} (hx : x ∈ ptCapSet) : x ≠ southPole 2 := by
  intro h
  have hl : x.1 (Fin.last 2) = -1 := by rw [h]; simp [southPole]
  change (5 / 13 : ℝ) < x.1 (Fin.last 2) at hx
  linarith

private lemma stereoFwd_norm_lt_iff_mem_ptCapSet {x : stdSphere 2} (hne : x ≠ southPole 2) :
    ‖stereoFwd 2 ⟨x, hne⟩‖ < 2 / 3 ↔ x ∈ ptCapSet := by
  set t : ℝ := x.1 (Fin.last 2)
  have ht_pos : 0 < 1 + t := one_add_last_pos_of_ne_southPole hne
  have hnorm : ‖x.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.2
  have hv_sq : ‖initEuc 2 x.1‖ ^ 2 = 1 - t ^ 2 := by
    have h1 := norm_sq_eq_init_add_last 2 x.1
    rw [hnorm, one_pow] at h1
    linarith
  have hy_sq : ‖stereoFwd 2 ⟨x, hne⟩‖ ^ 2 = (1 - t) / (1 + t) := by
    change ‖(1 + t)⁻¹ • initEuc 2 x.1‖ ^ 2 = (1 - t) / (1 + t)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), mul_pow, inv_pow, hv_sq]
    field_simp [ne_of_gt ht_pos]; ring
  constructor
  · intro hlt
    have hsq : ‖stereoFwd 2 ⟨x, hne⟩‖ ^ 2 < (2 / 3 : ℝ) ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (stereoFwd 2 ⟨x, hne⟩)]) hlt
    rw [hy_sq, div_lt_iff₀ ht_pos] at hsq
    change (5 / 13 : ℝ) < t
    linarith
  · intro hx
    change (5 / 13 : ℝ) < t at hx
    have hsq : ‖stereoFwd 2 ⟨x, hne⟩‖ ^ 2 < (2 / 3 : ℝ) ^ 2 := by
      rw [hy_sq, div_lt_iff₀ ht_pos]; linarith
    nlinarith [norm_nonneg (stereoFwd 2 ⟨x, hne⟩)]

private lemma stereoInv_mem_ptCapSet_of_norm_lt {z : EucN 2} (hz : ‖z‖ < 2 / 3) :
    stereoInv 2 z ∈ ptCapSet := by
  rw [← stereoFwd_norm_lt_iff_mem_ptCapSet (stereoInv_ne_southPole 2 z), stereoFwd_stereoInv]
  exact hz

private lemma ptRadialCollapse2_ball_mem_cap (v : (Metric.ball (0 : EucN 2) (1 / 2) : Set (EucN 2))) :
    ptRadialCollapse 2 zero_lt_one v.1 ∈ ptCapSet := by
  have hv : ‖v.1‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using v.2
  have hv1 : ‖v.1‖ < 1 := by linarith
  unfold ptRadialCollapse
  dsimp only [ContinuousMap.coe_mk]
  rw [ite_eq_left hv1]
  have h1 : (1 : ℝ) ^ 2 - ‖v.1‖ ^ 2 = 1 - ‖v.1‖ ^ 2 := by ring
  rw [h1]
  exact stereoInv_mem_ptCapSet_of_norm_lt (radialStretch_norm_lt_two_thirds hv)

/-- Explicit homeomorphism `Metric.ball (0 : EucN 2) (1 / 2) ≃ₜ ptCapSet` realized by `ptRadialCollapse 2 zero_lt_one`! -/
private def ptRadialCollapse2BallHomeoCap :
    (Metric.ball (0 : EucN 2) (1 / 2) : Set (EucN 2)) ≃ₜ ptCapSet where
  toFun v := ⟨ptRadialCollapse 2 zero_lt_one v.1, ptRadialCollapse2_ball_mem_cap v⟩
  invFun x :=
    let z := stereoFwd 2 ⟨x.1, ptCapSet_ne_southPole x.2⟩
    ⟨radialUnstretchCoeff z • z, by
      rw [Metric.mem_ball, dist_zero_right]
      exact radialUnstretch_norm_lt_half ((stereoFwd_norm_lt_iff_mem_ptCapSet (ptCapSet_ne_southPole x.2)).mpr x.2)⟩
  left_inv v := by
    apply Subtype.ext
    have hv : ‖v.1‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using v.2
    have hv1 : ‖v.1‖ < 1 := by linarith
    have hden_pos : 0 < 1 - ‖v.1‖ ^ 2 := by nlinarith [norm_nonneg v.1]
    set z : EucN 2 := (1 - ‖v.1‖ ^ 2)⁻¹ • v.1
    have hpt : ptRadialCollapse 2 zero_lt_one v.1 = stereoInv 2 z := by
      unfold ptRadialCollapse
      dsimp only [ContinuousMap.coe_mk]
      rw [ite_eq_left hv1]
      congr 1; simp [z]
    have hsf : stereoFwd 2 ⟨ptRadialCollapse 2 zero_lt_one v.1,
        ptCapSet_ne_southPole (by rw [hpt]; exact stereoInv_mem_ptCapSet_of_norm_lt (radialStretch_norm_lt_two_thirds hv))⟩ = z := by
      have hsub : (⟨ptRadialCollapse 2 zero_lt_one v.1,
          ptCapSet_ne_southPole (by rw [hpt]; exact stereoInv_mem_ptCapSet_of_norm_lt (radialStretch_norm_lt_two_thirds hv))⟩ :
          {x : stdSphere 2 // x ≠ southPole 2}) = ⟨stereoInv 2 z, stereoInv_ne_southPole 2 z⟩ :=
        Subtype.ext hpt
      rw [hsub, stereoFwd_stereoInv]
    change radialUnstretchCoeff _ • _ = v.1
    rw [hsf]
    -- Show `radialUnstretchCoeff z = 1 - ‖v.1‖ ^ 2`!
    have hz_norm : ‖z‖ = ‖v.1‖ / (1 - ‖v.1‖ ^ 2) := by
      dsimp only [z]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le), inv_mul_eq_div]
    have hsqrt : Real.sqrt (1 + 4 * ‖z‖ ^ 2) = (1 + ‖v.1‖ ^ 2) / (1 - ‖v.1‖ ^ 2) := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
      rw [hz_norm]
      field_simp [hden_pos.ne']
      ring
    have hc : radialUnstretchCoeff z = 1 - ‖v.1‖ ^ 2 := by
      unfold radialUnstretchCoeff
      rw [hsqrt]
      field_simp [hden_pos.ne']
      ring
    rw [hc]
    dsimp only [z]
    rw [smul_smul, mul_inv_cancel₀ hden_pos.ne', one_smul]
  right_inv x := by
    apply Subtype.ext
    set z := stereoFwd 2 ⟨x.1, ptCapSet_ne_southPole x.2⟩
    have hz : ‖z‖ < 2 / 3 := (stereoFwd_norm_lt_iff_mem_ptCapSet (ptCapSet_ne_southPole x.2)).mpr x.2
    have hv : ‖radialUnstretchCoeff z • z‖ < 1 / 2 := radialUnstretch_norm_lt_half hz
    have hv1 : ‖radialUnstretchCoeff z • z‖ < 1 := by linarith
    change ptRadialCollapse 2 zero_lt_one (radialUnstretchCoeff z • z) = x.1
    unfold ptRadialCollapse
    dsimp only [ContinuousMap.coe_mk]
    rw [ite_eq_left hv1]
    have hc_pos : 0 < radialUnstretchCoeff z := radialUnstretchCoeff_pos z
    have hnorm_v : ‖radialUnstretchCoeff z • z‖ = radialUnstretchCoeff z * ‖z‖ := by
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
    have hden : (1 : ℝ) ^ 2 - ‖radialUnstretchCoeff z • z‖ ^ 2 = radialUnstretchCoeff z := by
      rw [one_pow, hnorm_v]
      exact radialUnstretchCoeff_eq z
    rw [hden, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
    exact stereoInv_stereoFwd 2 ⟨x.1, ptCapSet_ne_southPole x.2⟩
  continuous_toFun :=
    ((ptRadialCollapse 2 zero_lt_one).continuous.comp continuous_subtype_val).subtype_mk ptRadialCollapse2_ball_mem_cap
  continuous_invFun := by
    have hz_cont : Continuous (fun x : ptCapSet => stereoFwd 2 ⟨x.1, ptCapSet_ne_southPole x.2⟩) :=
      (continuous_stereoFwd 2).comp (continuous_subtype_val.subtype_mk _)
    have hden_ne : ∀ x : ptCapSet,
        1 + Real.sqrt (1 + 4 * ‖stereoFwd 2 ⟨x.1, ptCapSet_ne_southPole x.2⟩‖ ^ 2) ≠ 0 :=
      fun x => by linarith [Real.sqrt_nonneg (1 + 4 * ‖stereoFwd 2 ⟨x.1, ptCapSet_ne_southPole x.2⟩‖ ^ 2)]
    have hc_cont : Continuous (fun x : ptCapSet => radialUnstretchCoeff (stereoFwd 2 ⟨x.1, ptCapSet_ne_southPole x.2⟩)) :=
      continuous_const.div
        (continuous_const.add (Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul (hz_cont.norm.pow 2)))))
        hden_ne
    exact (hc_cont.smul hz_cont).subtype_mk _

/-- **THEOREM (`ptRadialCollapse2_pairMap_isIso`)**:
The Pontryagin–Thom radial collapse `(stdDisk 2, stdDiskBdry 2) → (stdSphere 2, {southPole 2})`
induces an **ISOMORPHISM** `H₂(D², S¹; ℤ) ≅ H₂(S², {southPole 2}; ℤ)`! -/
theorem ptRadialCollapse2_pairMap_isIso :
    IsIso (relHMap (stdDiskBdry_subset 2) (Set.subset_univ ({southPole 2} : Set (stdSphere 2)))
      ptRadialCollapse2DiskMap ptRadialCollapse2DiskMap_bdry 2) := by
  let D2 : Set (EucN 2) := stdDisk 2
  let D2_0 : Set (EucN 2) := D2 \ {(0 : EucN 2)}
  have hS1_D20 : stdDiskBdry 2 ⊆ D2_0 := fun x hx =>
    ⟨stdDiskBdry_subset 2 hx, fun h0 => by
      have h1 : ‖x‖ = 1 := by simpa only [stdDiskBdry, Metric.mem_sphere, dist_zero_right] using hx
      rw [Set.mem_singleton_iff.mp h0, norm_zero] at h1; norm_num at h1⟩
  have hD20_D2 : D2_0 ⊆ D2 := Set.sdiff_subset
  let S2_N : Set (stdSphere 2) := ({northPole 2} : Set (stdSphere 2))ᶜ
  have hSP_S2N : ({southPole 2} : Set (stdSphere 2)) ⊆ S2_N := fun x hx => by
    rw [Set.mem_singleton_iff.mp hx]
    exact (northPole_ne_southPole 2).symm
  -- Step 1: `stdDiskBdry 2 ↪ D2_0` is a homotopy equivalence (radial projection `x ↦ ‖x‖⁻¹ • x`)!
  have hne0 : ∀ x : D2_0, ‖x.1‖ ≠ 0 := fun x h => x.2.2 (norm_eq_zero.mp h)
  have hrD_mem : ∀ x : D2_0, ‖x.1‖⁻¹ • x.1 ∈ stdDiskBdry 2 := fun x => by
    simp only [stdDiskBdry, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (hne0 x)
  let rD : C(D2_0, stdDiskBdry 2) :=
    ⟨fun x => ⟨‖x.1‖⁻¹ • x.1, hrD_mem x⟩,
      (((continuous_norm.comp continuous_subtype_val).inv₀ hne0).smul continuous_subtype_val).subtype_mk hrD_mem⟩
  let iD : C(stdDiskBdry 2, D2_0) := ⟨Set.inclusion hS1_D20, continuous_inclusion hS1_D20⟩
  have hD20_line_mem : ∀ p : unitInterval × D2_0,
      ((1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖p.2.1‖⁻¹) • p.2.1 ∈ D2_0 := fun p => by
    have hx_le : ‖p.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2.1
    have hx_pos : 0 < ‖p.2.1‖ := norm_pos_iff.mpr (fun h => p.2.2.2 h)
    have h1 : 1 ≤ ‖p.2.1‖⁻¹ := one_le_inv₀ hx_pos |>.mpr hx_le
    have hc_pos : 0 < (1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖p.2.1‖⁻¹ := by
      have : (1 - (p.1 : ℝ)) + (p.1 : ℝ) * 1 ≤ (1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖p.2.1‖⁻¹ := by
        nlinarith [p.1.2.1]
      linarith
    have hnorm : ‖((1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖p.2.1‖⁻¹) • p.2.1‖ =
        (1 - (p.1 : ℝ)) * ‖p.2.1‖ + (p.1 : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le, add_mul, mul_assoc, inv_mul_cancel₀ hx_pos.ne', mul_one]
    refine ⟨?_, ?_⟩
    · change _ ∈ Metric.closedBall (0 : EucN 2) 1
      rw [mem_closedBall_zero_iff, hnorm]
      nlinarith [p.1.2.1, p.1.2.2]
    · intro h0
      have h0' : ‖((1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖p.2.1‖⁻¹) • p.2.1‖ = 0 := by
        rw [Set.mem_singleton_iff.mp h0, norm_zero]
      rw [hnorm] at h0'
      nlinarith [p.1.2.1, p.1.2.2]
  let hD20_hom : (ContinuousMap.id D2_0).Homotopy (iD.comp rD) :=
    { toFun := fun p => ⟨((1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖p.2.1‖⁻¹) • p.2.1, hD20_line_mem p⟩
      continuous_toFun := by
        have ht : Continuous (fun p : unitInterval × D2_0 => (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hx : Continuous (fun p : unitInterval × D2_0 => p.2.1) :=
          continuous_subtype_val.comp continuous_snd
        exact (((continuous_const.sub ht).add (ht.mul (hx.norm.inv₀ fun p => hne0 p.2))).smul hx).subtype_mk _
      map_zero_left := fun x => Subtype.ext (by
        change ((1 - (0 : ℝ)) + (0 : ℝ) * ‖x.1‖⁻¹) • x.1 = x.1; simp)
      map_one_left := fun x => Subtype.ext (by
        change ((1 - (1 : ℝ)) + (1 : ℝ) * ‖x.1‖⁻¹) • x.1 = ‖x.1‖⁻¹ • x.1; simp) }
  let eD0 : ContinuousMap.HomotopyEquiv (stdDiskBdry 2) D2_0 :=
    { toFun := iD
      invFun := rD
      left_inv := ⟨{
        toFun := fun p => p.2
        continuous_toFun := continuous_snd
        map_zero_left := fun a => Subtype.ext (by
          have h1 : ‖a.1‖ = 1 := by simpa only [stdDiskBdry, Metric.mem_sphere, dist_zero_right] using a.2
          simp [rD, iD, h1])
        map_one_left := fun _ => rfl }⟩
      right_inv := ⟨hD20_hom.symm⟩ }
  have hiso_D : IsIso (relHomologyMap (stdDiskBdry_subset 2) hD20_D2 hS1_D20 Subset.rfl 2) := by
    rw [relHomologyMap_eq_relHMap]
    exact isIso_relHMap_of_homotopyEquivs (stdDiskBdry_subset 2) hD20_D2
      (ContinuousMap.id D2) (fun a => hS1_D20 a.2) eD0 rfl (ContinuousMap.HomotopyEquiv.refl D2) rfl 2
  -- Step 2: `{southPole 2} ↪ S2_N` is a homotopy equivalence (`S2_N` is contractible)!
  letI : ContractibleSpace S2_N := contractibleSpace_sphere_compl_singleton 1 (northPole 2)
  obtain ⟨eSN_unit⟩ := ContractibleSpace.hequiv_unit S2_N
  let iS : C(({southPole 2} : Set (stdSphere 2)), S2_N) := ⟨Set.inclusion hSP_S2N, continuous_inclusion hSP_S2N⟩
  let rS : C(S2_N, ({southPole 2} : Set (stdSphere 2))) := ContinuousMap.const S2_N ⟨southPole 2, rfl⟩
  have hS_right : ContinuousMap.Homotopic (iS.comp rS) (ContinuousMap.id S2_N) := by
    have h1 : ContinuousMap.Homotopic (ContinuousMap.id S2_N)
        (ContinuousMap.const S2_N ⟨southPole 2, hSP_S2N rfl⟩) := by
      have hnull := (contractible_iff_id_nullhomotopic S2_N).mp inferInstance
      rcases hnull with ⟨q, ⟨Hq⟩⟩
      let pt0 : S2_N := ⟨southPole 2, hSP_S2N rfl⟩
      have hpath : ContinuousMap.Homotopic (ContinuousMap.const S2_N q) (ContinuousMap.const S2_N pt0) := by
        let Hq_pt : ContinuousMap.Homotopy (ContinuousMap.const S2_N pt0) (ContinuousMap.const S2_N q) :=
          { toFun := fun p => Hq (p.1, pt0)
            continuous_toFun := Hq.continuous.comp (continuous_fst.prodMk continuous_const)
            map_zero_left := fun _ => Hq.map_zero_left pt0
            map_one_left := fun _ => Hq.map_one_left pt0 }
        exact ⟨Hq_pt.symm⟩
      exact ContinuousMap.Homotopic.trans ⟨Hq⟩ hpath
    exact h1.symm
  let eSP : ContinuousMap.HomotopyEquiv ({southPole 2} : Set (stdSphere 2)) S2_N :=
    { toFun := iS
      invFun := rS
      left_inv := ⟨{
        toFun := fun p => p.2
        continuous_toFun := continuous_snd
        map_zero_left := fun a => Subtype.ext a.2
        map_one_left := fun _ => rfl }⟩
      right_inv := hS_right }
  have hiso_S : IsIso (relHomologyMap (Set.subset_univ ({southPole 2} : Set (stdSphere 2)))
      (Set.subset_univ S2_N) hSP_S2N Subset.rfl 2) := by
    rw [relHomologyMap_eq_relHMap]
    exact isIso_relHMap_of_homotopyEquivs (Set.subset_univ ({southPole 2} : Set (stdSphere 2)))
      (Set.subset_univ S2_N) (ContinuousMap.id (Set.univ : Set (stdSphere 2)))
      (fun a => hSP_S2N a.2) eSP rfl (ContinuousMap.HomotopyEquiv.refl _) rfl 2
  -- Step 3: `ptRadialCollapse2DiskMap` maps `(D2, D2_0)` into `(univ, S2_N)`!
  have hpt_D20 : ∀ a : D2_0, (ptRadialCollapse2DiskMap ⟨a.1, hD20_D2 a.2⟩).1 ∈ S2_N := by
    intro a hnp
    change ptRadialCollapse 2 zero_lt_one a.1 = northPole 2 at hnp
    unfold ptRadialCollapse at hnp
    dsimp only [ContinuousMap.coe_mk] at hnp
    by_cases hlt : ‖a.1‖ < 1
    · rw [ite_eq_left hlt] at hnp
      have h0 : ((1 : ℝ) ^ 2 - ‖a.1‖ ^ 2)⁻¹ • a.1 = 0 := by
        have h1 : stereoFwd 2 ⟨stereoInv 2 (((1 : ℝ) ^ 2 - ‖a.1‖ ^ 2)⁻¹ • a.1), stereoInv_ne_southPole 2 _⟩ =
            stereoFwd 2 ⟨northPole 2, northPole_ne_southPole 2⟩ := by
          congr 1; exact Subtype.ext hnp
        rw [stereoFwd_stereoInv, stereoFwd_northPole] at h1
        exact h1
      have hden_ne : ((1 : ℝ) ^ 2 - ‖a.1‖ ^ 2)⁻¹ ≠ 0 :=
        inv_ne_zero (by nlinarith [norm_nonneg a.1])
      exact a.2.2 ((smul_eq_zero.mp h0).resolve_left hden_ne)
    · rw [ite_eq_right hlt] at hnp
      exact northPole_ne_southPole 2 hnp.symm
  -- Step 4: Excision on `(D2, D2_0)` (`Z_D = D2 \ ball 0 (1/2)`) and `(univ, S2_N)` (`Z_S = univ \ ptCapSet`)!
  let B_half : Set (EucN 2) := Metric.ball (0 : EucN 2) (1 / 2)
  have hBh_D2 : B_half ⊆ D2 := Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (by norm_num))
  let ZD : Set (EucN 2) := D2 \ B_half
  have hZD_D20 : ZD ⊆ D2_0 := fun x ⟨hxD, hxB⟩ =>
    ⟨hxD, fun h0 => hxB (by rw [Set.mem_singleton_iff.mp h0]; exact Metric.mem_ball_self (by norm_num))⟩
  have hZD_clos : closure ((Subtype.val : D2 → EucN 2) ⁻¹' ZD) ⊆
      interior ((Subtype.val : D2 → EucN 2) ⁻¹' D2_0) := by
    have hcl : IsClosed ((Subtype.val : D2 → EucN 2) ⁻¹' ZD) := by
      have hEq : (Subtype.val : D2 → EucN 2) ⁻¹' ZD = ((Subtype.val : D2 → EucN 2) ⁻¹' B_half)ᶜ := by
        ext ⟨x, hx⟩; simp [ZD]
      rw [hEq]; exact (Metric.isOpen_ball.preimage continuous_subtype_val).isClosed_compl
    have hop : IsOpen ((Subtype.val : D2 → EucN 2) ⁻¹' D2_0) := by
      have hEq : (Subtype.val : D2 → EucN 2) ⁻¹' D2_0 = ((Subtype.val : D2 → EucN 2) ⁻¹' {(0 : EucN 2)})ᶜ := by
        ext ⟨x, _⟩; simp [D2_0]
      rw [hEq]; exact (isClosed_singleton.preimage continuous_subtype_val).isOpen_compl
    rw [hcl.closure_eq, hop.interior_eq]
    exact fun x hx => hZD_D20 hx
  have hiso_excD := isIso_relHomologyMap_excision hZD_D20 hD20_D2 hZD_clos 2
  let ZS : Set (stdSphere 2) := Set.univ \ ptCapSet
  have hZS_S2N : ZS ⊆ S2_N := fun x ⟨_, hxC⟩ hnp => by
    rw [Set.mem_singleton_iff.mp hnp] at hxC
    apply hxC
    change (5 / 13 : ℝ) < (northPole 2).1 (Fin.last 2)
    simp [northPole]; norm_num
  let U_S2 : Set (stdSphere 2) := Set.univ
  have hZS_clos : closure ((Subtype.val : U_S2 → stdSphere 2) ⁻¹' ZS) ⊆
      interior ((Subtype.val : U_S2 → stdSphere 2) ⁻¹' S2_N) := by
    have hcl : IsClosed ((Subtype.val : U_S2 → stdSphere 2) ⁻¹' ZS) := by
      have hEq : (Subtype.val : U_S2 → stdSphere 2) ⁻¹' ZS =
          ((Subtype.val : U_S2 → stdSphere 2) ⁻¹' ptCapSet)ᶜ := by
        ext ⟨x, _⟩; simp [ZS]
      rw [hEq]; exact (isOpen_ptCapSet.preimage continuous_subtype_val).isClosed_compl
    have hop : IsOpen ((Subtype.val : U_S2 → stdSphere 2) ⁻¹' S2_N) :=
      (isClosed_singleton.isOpen_compl).preimage continuous_subtype_val
    rw [hcl.closure_eq, hop.interior_eq]
    exact fun x hx => hZS_S2N hx
  have hiso_excS := isIso_relHomologyMap_excision hZS_S2N (Set.subset_univ S2_N) hZS_clos 2
  -- Pair homeomorphism `(D2 \ ZD, D2_0 \ ZD) ≃ₜ (univ \ ZS, S2_N \ ZS)` via `ptRadialCollapse2BallHomeoCap`!
  have hD2_diff : D2 \ ZD = B_half := by
    ext x; simp only [ZD, Set.mem_sdiff, not_and, not_not]
    exact ⟨fun ⟨hxD, h⟩ => h hxD, fun hxB => ⟨hBh_D2 hxB, fun _ => hxB⟩⟩
  have hU_diff : (Set.univ : Set (stdSphere 2)) \ ZS = ptCapSet := by
    ext x; simp [ZS]
  let US_diff : Set (stdSphere 2) := (Set.univ : Set (stdSphere 2)) \ ZS
  let eDom : (D2 \ ZD : Set (EucN 2)) ≃ₜ B_half := Homeomorph.setCongr hD2_diff
  let eCod : ptCapSet ≃ₜ US_diff := (Homeomorph.setCongr hU_diff).symm
  let eCap : (D2 \ ZD : Set (EucN 2)) ≃ₜ US_diff := (eDom.trans ptRadialCollapse2BallHomeoCap).trans eCod
  have heCap_sub : ∀ b : (D2 \ ZD : Set (EucN 2)), b.1 ∈ D2_0 \ ZD ↔ (eCap b).1 ∈ S2_N \ ZS := by
    intro b
    have hbB : b.1 ∈ B_half := by rw [← hD2_diff]; exact b.2
    have hbC : (eCap b).1 ∈ ptCapSet := (ptRadialCollapse2BallHomeoCap (eDom b)).2
    have hb_eq : (eCap b).1 = ptRadialCollapse 2 zero_lt_one b.1 := rfl
    constructor
    · rintro ⟨hb0, _⟩
      exact ⟨hpt_D20 ⟨b.1, hb0⟩, fun h => h.2 hbC⟩
    · rintro ⟨he0, _⟩
      refine ⟨⟨hBh_D2 hbB, fun h0 => he0 ?_⟩, b.2.2⟩
      rw [hb_eq, Set.mem_singleton_iff.mp h0]
      unfold ptRadialCollapse; dsimp only [ContinuousMap.coe_mk]
      rw [norm_zero, ite_eq_left zero_lt_one, smul_zero, stereoInv_zero]
      rfl
  let isoCap := relHomologyIso_of_pairHomeo
    (Set.sdiff_subset_sdiff_left hD20_D2 : D2_0 \ ZD ⊆ D2 \ ZD)
    (Set.sdiff_subset_sdiff_left (Set.subset_univ S2_N) : S2_N \ ZS ⊆ (Set.univ : Set (stdSphere 2)) \ ZS)
    eCap heCap_sub 2
  -- Show `isoCap.hom = relHMap ... eCap ...` and assemble the commutative square!
  have hiso_cap_relH : IsIso (relHMap
      (Set.sdiff_subset_sdiff_left hD20_D2 : D2_0 \ ZD ⊆ D2 \ ZD)
      (Set.sdiff_subset_sdiff_left (Set.subset_univ S2_N) : S2_N \ ZS ⊆ (Set.univ : Set (stdSphere 2)) \ ZS)
      ⟨eCap, eCap.continuous⟩ (fun a => (heCap_sub ⟨a.1, Set.sdiff_subset_sdiff_left hD20_D2 a.2⟩).mp a.2) 2) :=
    inferInstanceAs (IsIso isoCap.hom)
  have hsq_exc :
      relHomologyMap (Set.sdiff_subset_sdiff_left (t := ZD) hD20_D2) hD20_D2 Set.sdiff_subset Set.sdiff_subset 2 ≫
        relHMap hD20_D2 (Set.subset_univ S2_N) ptRadialCollapse2DiskMap hpt_D20 2 =
      relHMap (Set.sdiff_subset_sdiff_left (t := ZD) hD20_D2) (Set.sdiff_subset_sdiff_left (t := ZS) (Set.subset_univ S2_N))
        ⟨eCap, eCap.continuous⟩ (fun a => (heCap_sub ⟨a.1, Set.sdiff_subset_sdiff_left hD20_D2 a.2⟩).mp a.2) 2 ≫
        relHomologyMap (Set.sdiff_subset_sdiff_left (t := ZS) (Set.subset_univ S2_N)) (Set.subset_univ S2_N)
          Set.sdiff_subset Set.sdiff_subset 2 := by
    have hL := (relHMap_comp (Set.sdiff_subset_sdiff_left (t := ZD) hD20_D2) hD20_D2 (Set.subset_univ S2_N)
      ⟨Set.inclusion (Set.sdiff_subset : D2 \ ZD ⊆ D2), continuous_inclusion _⟩ (fun a => Set.sdiff_subset a.2)
      ptRadialCollapse2DiskMap hpt_D20 2).symm
    have hR := (relHMap_comp (Set.sdiff_subset_sdiff_left (t := ZD) hD20_D2)
      (Set.sdiff_subset_sdiff_left (t := ZS) (Set.subset_univ S2_N)) (Set.subset_univ S2_N)
      ⟨eCap, eCap.continuous⟩ (fun a => (heCap_sub ⟨a.1, Set.sdiff_subset_sdiff_left hD20_D2 a.2⟩).mp a.2)
      ⟨Set.inclusion (Set.sdiff_subset : US_diff ⊆ Set.univ), continuous_inclusion _⟩ (fun a => Set.sdiff_subset a.2) 2).symm
    refine hL.trans (Eq.trans ?_ hR.symm)
    unfold relHMap
    congr 1
  have hiso_mid : IsIso (relHMap hD20_D2 (Set.subset_univ S2_N) ptRadialCollapse2DiskMap hpt_D20 2) := by
    have hcomp_iso : IsIso (relHomologyMap (Set.sdiff_subset_sdiff_left (t := ZD) hD20_D2) hD20_D2
        Set.sdiff_subset Set.sdiff_subset 2 ≫
        relHMap hD20_D2 (Set.subset_univ S2_N) ptRadialCollapse2DiskMap hpt_D20 2) := by
      rw [hsq_exc]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ hiso_cap_relH hiso_excS
    exact @IsIso.of_isIso_comp_left _ _ _ _ _
      (relHomologyMap (Set.sdiff_subset_sdiff_left (t := ZD) hD20_D2) hD20_D2 Set.sdiff_subset Set.sdiff_subset 2)
      (relHMap hD20_D2 (Set.subset_univ S2_N) ptRadialCollapse2DiskMap hpt_D20 2) hiso_excD hcomp_iso
  have hsq_outer :
      relHMap (stdDiskBdry_subset 2) (Set.subset_univ ({southPole 2} : Set (stdSphere 2)))
        ptRadialCollapse2DiskMap ptRadialCollapse2DiskMap_bdry 2 ≫
        relHomologyMap (Set.subset_univ ({southPole 2} : Set (stdSphere 2))) (Set.subset_univ S2_N)
          hSP_S2N Subset.rfl 2 =
      relHomologyMap (stdDiskBdry_subset 2) hD20_D2 hS1_D20 Subset.rfl 2 ≫
        relHMap hD20_D2 (Set.subset_univ S2_N) ptRadialCollapse2DiskMap hpt_D20 2 := by
    have hL := (relHMap_comp (stdDiskBdry_subset 2) (Set.subset_univ ({southPole 2} : Set (stdSphere 2)))
      (Set.subset_univ S2_N) ptRadialCollapse2DiskMap ptRadialCollapse2DiskMap_bdry
      ⟨Set.inclusion (Subset.rfl : (Set.univ : Set (stdSphere 2)) ⊆ Set.univ), continuous_inclusion _⟩
      (fun a => hSP_S2N a.2) 2).symm
    have hR := (relHMap_comp (stdDiskBdry_subset 2) hD20_D2 (Set.subset_univ S2_N)
      ⟨Set.inclusion (Subset.rfl : D2 ⊆ D2), continuous_inclusion _⟩ (fun a => hS1_D20 a.2)
      ptRadialCollapse2DiskMap hpt_D20 2).symm
    refine hL.trans (Eq.trans ?_ hR.symm)
    unfold relHMap
    congr 1
  have hcomp_iso2 : IsIso (relHMap (stdDiskBdry_subset 2)
      (Set.subset_univ ({southPole 2} : Set (stdSphere 2)))
      ptRadialCollapse2DiskMap ptRadialCollapse2DiskMap_bdry 2 ≫
      relHomologyMap (Set.subset_univ ({southPole 2} : Set (stdSphere 2))) (Set.subset_univ S2_N)
        hSP_S2N Subset.rfl 2) := by
    rw [hsq_outer]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ hiso_D hiso_mid
  exact @IsIso.of_isIso_comp_right _ _ _ _ _
    (relHMap (stdDiskBdry_subset 2) (Set.subset_univ ({southPole 2} : Set (stdSphere 2)))
      ptRadialCollapse2DiskMap ptRadialCollapse2DiskMap_bdry 2)
    (relHomologyMap (Set.subset_univ ({southPole 2} : Set (stdSphere 2))) (Set.subset_univ S2_N)
      hSP_S2N Subset.rfl 2) hiso_S hcomp_iso2

/-- The canonical isomorphism `ZAb₀ ≅ ZAb₀` induced by `ptRadialCollapse 2 zero_lt_one`. -/
def ptRadialCollapse2AutZ : ZAb₀ ≅ ZAb₀ :=
  (diskPairHomologyIsoZ 2).symm.trans <|
    (@asIso _ _ _ _ _ ptRadialCollapse2_pairMap_isIso).trans <|
      sphereSingletonPairIso.symm.trans (sphereHomologyTopIsoZ 2 (by decide))

/-- Canonical sign `ε_pt ∈ {±1}` of `ptRadialCollapse 2 zero_lt_one` on `H₂(D², S¹) ≅ H₂(S²)`. -/
def ptRadialCollapse2Sign : ℤ :=
  ptRadialCollapse2AutZ.hom.hom (1 : ℤ)

lemma ptRadialCollapse2Sign_sq : ptRadialCollapse2Sign * ptRadialCollapse2Sign = 1 := by
  let a : ℤ := ptRadialCollapse2AutZ.hom.hom 1
  let b : ℤ := ptRadialCollapse2AutZ.inv.hom 1
  have hab : b * a = 1 := by
    have h := ConcreteCategory.congr_hom ptRadialCollapse2AutZ.hom_inv_id (1 : ℤ)
    change ptRadialCollapse2AutZ.inv.hom (ptRadialCollapse2AutZ.hom.hom 1) = 1 at h
    rw [addMonoidHom_int_apply ptRadialCollapse2AutZ.inv.hom a] at h
    linarith
  have hdvd : a ∣ 1 := ⟨b, by linarith⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with h1 | hm1
  · change a * a = 1; rw [h1]; norm_num
  · change a * a = 1; rw [hm1]; norm_num

lemma ptRadialCollapse2_on_gen :
    relHMap (stdDiskBdry_subset 2) (Set.subset_univ ({southPole 2} : Set (stdSphere 2)))
      ptRadialCollapse2DiskMap ptRadialCollapse2DiskMap_bdry 2
      ((diskPairHomologyIsoZ 2).inv (1 : ℤ)) =
    ptRadialCollapse2Sign • sphereSingletonPairIso.hom ((sphereHomologyTopIsoZ 2 (by decide)).inv (1 : ℤ)) := by
  have h1 : (sphereSingletonPairIso.symm.trans (sphereHomologyTopIsoZ 2 (by decide))).hom
      (relHMap (stdDiskBdry_subset 2) (Set.subset_univ ({southPole 2} : Set (stdSphere 2)))
        ptRadialCollapse2DiskMap ptRadialCollapse2DiskMap_bdry 2
        ((diskPairHomologyIsoZ 2).inv (1 : ℤ))) = ptRadialCollapse2Sign := rfl
  have h2 := congrArg (sphereSingletonPairIso.symm.trans (sphereHomologyTopIsoZ 2 (by decide))).inv h1
  have hcancel := ConcreteCategory.congr_hom
    (sphereSingletonPairIso.symm.trans (sphereHomologyTopIsoZ 2 (by decide))).hom_inv_id
    (relHMap (stdDiskBdry_subset 2) (Set.subset_univ ({southPole 2} : Set (stdSphere 2)))
      ptRadialCollapse2DiskMap ptRadialCollapse2DiskMap_bdry 2
      ((diskPairHomologyIsoZ 2).inv (1 : ℤ)))
  have hstep : relHMap (stdDiskBdry_subset 2) (Set.subset_univ ({southPole 2} : Set (stdSphere 2)))
      ptRadialCollapse2DiskMap ptRadialCollapse2DiskMap_bdry 2
      ((diskPairHomologyIsoZ 2).inv (1 : ℤ)) =
      (sphereSingletonPairIso.symm.trans (sphereHomologyTopIsoZ 2 (by decide))).inv ptRadialCollapse2Sign :=
    hcancel.symm.trans h2
  rw [hstep]
  have hsm : (sphereSingletonPairIso.symm.trans (sphereHomologyTopIsoZ 2 (by decide))).inv ptRadialCollapse2Sign =
      ptRadialCollapse2Sign •
        (sphereSingletonPairIso.symm.trans (sphereHomologyTopIsoZ 2 (by decide))).inv (1 : ℤ) := by
    have := map_zsmul (sphereSingletonPairIso.symm.trans (sphereHomologyTopIsoZ 2 (by decide))).inv.hom
      ptRadialCollapse2Sign (1 : ℤ)
    simpa [zsmul_eq_mul] using this
  exact hsm

end PTRadialCollapseHomology

/-! ## Part 2 — Generic Finite Disjoint Handle-Attachment Relative Homology (`handleAttachAddEquiv`) -/

section GenericHandleAttachmentHomology

/-- Helper: finite closed pasting for `ContinuousOn` over a `Finset`. -/
private lemma continuousOn_biUnion_isClosed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Type*} (s : Finset ι) (F : ι → Set X) (f : X → Y)
    (hF : ∀ i ∈ s, IsClosed (F i)) (hf : ∀ i ∈ s, ContinuousOn f (F i)) :
    ContinuousOn f (⋃ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuousOn_empty]
  | insert a s ha ih =>
    have hEq : (⋃ i ∈ insert a s, F i) = F a ∪ ⋃ i ∈ s, F i := by
      ext x; simp
    rw [hEq]
    refine (hf a (Finset.mem_insert_self a s)).union_of_isClosed
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)) (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      (hF a (Finset.mem_insert_self a s)) ?_
    exact isClosed_biUnion_finset fun i hi => hF i (Finset.mem_insert_of_mem hi)

/-- For a single handle interior `(ball 0 1 × D^m, {1/2 ≤ ‖u‖ < 1} × D^m)`, the scaled core map
`u ↦ ((3 / 4) • u, 0)` from `(stdDisk k, stdDiskBdry k)` induces an ISOMORPHISM on `relH` in ALL degrees! -/
private lemma isIso_scaledCoreIntoHandleInt (k m j : ℕ) :
    let B_int : Set (EucN k × EucN m) := Metric.ball (0 : EucN k) 1 ×ˢ stdDisk m
    let A_col : Set (EucN k × EucN m) := {x : EucN k | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ < 1} ×ˢ stdDisk m
    let hAB : A_col ⊆ B_int := Set.prod_mono (by exact fun _ hx => mem_ball_zero_iff.mpr hx.2) Subset.rfl
    let coreInt : C(stdDisk k, B_int) :=
      ⟨fun u => ⟨((3 / 4 : ℝ) • u.1, 0),
        ⟨mem_ball_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          have hu : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
          linarith), Metric.mem_closedBall_self zero_le_one⟩⟩,
        (((continuous_const : Continuous fun _ : stdDisk k => (3 / 4 : ℝ)).smul
          continuous_subtype_val).prodMk continuous_const).subtype_mk _⟩
    have hcoreIntA : ∀ a : stdDiskBdry k, (coreInt ⟨a.1, stdDiskBdry_subset k a.2⟩).1 ∈ A_col := fun a => by
      have ha : ‖a.1‖ = 1 := by simpa only [stdDiskBdry, Metric.mem_sphere, dist_zero_right] using a.2
      have hnorm : ‖(3 / 4 : ℝ) • a.1‖ = 3 / 4 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), ha, mul_one]
      change (1 / 2 ≤ ‖(3 / 4 : ℝ) • a.1‖ ∧ ‖(3 / 4 : ℝ) • a.1‖ < 1) ∧ (0 : EucN m) ∈ stdDisk m
      exact ⟨⟨by linarith, by linarith⟩, Metric.mem_closedBall_self zero_le_one⟩
    IsIso (relHMap (stdDiskBdry_subset k) hAB coreInt hcoreIntA j) := by
  intro B_int A_col hAB coreInt hcoreIntA
  -- Homotopy inverse on `B_int`: `(x, y) ↦ x` (since `B_int ⊆ stdDisk k × stdDisk m`)!
  let projB : C(B_int, stdDisk k) :=
    ⟨fun p => ⟨p.1.1, Metric.ball_subset_closedBall p.2.1⟩,
      (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
  have hB_left_mem : ∀ p : unitInterval × stdDisk k,
      ((3 / 4 : ℝ) + (1 / 4 : ℝ) * (p.1 : ℝ)) • p.2.1 ∈ stdDisk k := fun p => by
    change _ ∈ Metric.closedBall (0 : EucN k) 1
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [p.1.2.1])]
    have hu : ‖p.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
    nlinarith [p.1.2.1, p.1.2.2, norm_nonneg p.2.1]
  have hB_right_mem : ∀ p : unitInterval × B_int,
      (((3 / 4 : ℝ) + (1 / 4 : ℝ) * (p.1 : ℝ)) • p.2.1.1, (p.1 : ℝ) • p.2.1.2) ∈ B_int := fun p => by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [p.1.2.1])]
      have hu : ‖p.2.1.1‖ < 1 := mem_ball_zero_iff.mp p.2.2.1
      nlinarith [p.1.2.1, p.1.2.2, norm_nonneg p.2.1.1]
    · change _ ∈ Metric.closedBall (0 : EucN m) 1
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.1.2.1]
      have hv : ‖p.2.1.2‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2.2
      nlinarith [p.1.2.1, p.1.2.2, norm_nonneg p.2.1.2]
  let eB : ContinuousMap.HomotopyEquiv (stdDisk k) B_int :=
    { toFun := coreInt
      invFun := projB
      left_inv := ⟨{
        toFun := fun p => ⟨((3 / 4 : ℝ) + (1 / 4 : ℝ) * (p.1 : ℝ)) • p.2.1, hB_left_mem p⟩
        continuous_toFun :=
          (((continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).smul
            (continuous_subtype_val.comp continuous_snd))).subtype_mk _
        map_zero_left := fun u => Subtype.ext (by
          change ((3 / 4 : ℝ) + (1 / 4 : ℝ) * 0) • u.1 = (3 / 4 : ℝ) • u.1; norm_num)
        map_one_left := fun u => Subtype.ext (by
          change ((3 / 4 : ℝ) + (1 / 4 : ℝ) * 1) • u.1 = u.1; norm_num) }⟩
      right_inv := ⟨{
        toFun := fun p => ⟨(((3 / 4 : ℝ) + (1 / 4 : ℝ) * (p.1 : ℝ)) • p.2.1.1, (p.1 : ℝ) • p.2.1.2), hB_right_mem p⟩
        continuous_toFun :=
          ((((continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).smul
            (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).prodMk
            ((continuous_subtype_val.comp continuous_fst).smul
              (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))).subtype_mk _
        map_zero_left := fun p => Subtype.ext (Prod.ext (by
          change ((3 / 4 : ℝ) + (1 / 4 : ℝ) * 0) • p.1.1 = (3 / 4 : ℝ) • p.1.1; norm_num) (by
          change (0 : ℝ) • p.1.2 = 0; simp))
        map_one_left := fun p => Subtype.ext (Prod.ext (by
          change ((3 / 4 : ℝ) + (1 / 4 : ℝ) * 1) • p.1.1 = p.1.1; norm_num) (by
          change (1 : ℝ) • p.1.2 = p.1.2; simp)) }⟩ }
  -- Homotopy inverse on `A_col`: `(x, y) ↦ ‖x‖⁻¹ • x`!
  have hA_ne : ∀ p : A_col, ‖p.1.1‖ ≠ 0 := fun p => (lt_of_lt_of_le (by norm_num) p.2.1.1).ne'
  have hprojA_mem : ∀ p : A_col, ‖p.1.1‖⁻¹ • p.1.1 ∈ stdDiskBdry k := fun p => by
    simp only [stdDiskBdry, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (hA_ne p)
  let projA : C(A_col, stdDiskBdry k) :=
    ⟨fun p => ⟨‖p.1.1‖⁻¹ • p.1.1, hprojA_mem p⟩,
      (((continuous_norm.comp (continuous_fst.comp continuous_subtype_val)).inv₀ hA_ne).smul
        (continuous_fst.comp continuous_subtype_val)).subtype_mk hprojA_mem⟩
  let coreIntA : C(stdDiskBdry k, A_col) :=
    ⟨fun a => ⟨(coreInt ⟨a.1, stdDiskBdry_subset k a.2⟩).1, hcoreIntA a⟩,
      (continuous_subtype_val.comp (coreInt.continuous.comp (continuous_inclusion (stdDiskBdry_subset k)))).subtype_mk _⟩
  have hA_right_mem : ∀ p : unitInterval × A_col,
      (((1 - (p.1 : ℝ)) * ((3 / 4 : ℝ) * ‖p.2.1.1‖⁻¹) + (p.1 : ℝ)) • p.2.1.1, (p.1 : ℝ) • p.2.1.2) ∈ A_col := fun p => by
    have hx_lo : 1 / 2 ≤ ‖p.2.1.1‖ := p.2.2.1.1
    have hx_hi : ‖p.2.1.1‖ < 1 := p.2.2.1.2
    have hx_pos : 0 < ‖p.2.1.1‖ := by linarith
    have hc_pos : 0 < (1 - (p.1 : ℝ)) * ((3 / 4 : ℝ) * ‖p.2.1.1‖⁻¹) + (p.1 : ℝ) := by
      have hterm : 0 ≤ (1 - (p.1 : ℝ)) * ((3 / 4 : ℝ) * ‖p.2.1.1‖⁻¹) :=
        mul_nonneg (sub_nonneg.mpr p.1.2.2) (mul_nonneg (by norm_num) (inv_nonneg.mpr hx_pos.le))
      by_cases ht : (p.1 : ℝ) = 0
      · rw [ht]; norm_num; exact norm_pos_iff.mp hx_pos
      · have : 0 < (p.1 : ℝ) := lt_of_le_of_ne p.1.2.1 (Ne.symm ht)
        linarith
    have hnorm : ‖((1 - (p.1 : ℝ)) * ((3 / 4 : ℝ) * ‖p.2.1.1‖⁻¹) + (p.1 : ℝ)) • p.2.1.1‖ =
        (1 - (p.1 : ℝ)) * (3 / 4 : ℝ) + (p.1 : ℝ) * ‖p.2.1.1‖ := by
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le, add_mul, mul_assoc, mul_assoc,
        inv_mul_cancel₀ hx_pos.ne', mul_one]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hnorm]; nlinarith [p.1.2.1, p.1.2.2]
    · rw [hnorm]; nlinarith [p.1.2.1, p.1.2.2]
    · change _ ∈ Metric.closedBall (0 : EucN m) 1
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.1.2.1]
      have hv : ‖p.2.1.2‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2.2
      nlinarith [p.1.2.1, p.1.2.2, norm_nonneg p.2.1.2]
  let eA : ContinuousMap.HomotopyEquiv (stdDiskBdry k) A_col :=
    { toFun := coreIntA
      invFun := projA
      left_inv := ⟨{
        toFun := fun p => p.2
        continuous_toFun := continuous_snd
        map_zero_left := fun a => Subtype.ext (by
          have ha : ‖a.1‖ = 1 := by simpa only [stdDiskBdry, Metric.mem_sphere, dist_zero_right] using a.2
          change a.1 = ‖(3 / 4 : ℝ) • a.1‖⁻¹ • ((3 / 4 : ℝ) • a.1)
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), ha, mul_one, smul_smul]
          norm_num)
        map_one_left := fun _ => rfl }⟩
      right_inv := ⟨{
        toFun := fun p =>
          ⟨(((1 - (p.1 : ℝ)) * ((3 / 4 : ℝ) * ‖p.2.1.1‖⁻¹) + (p.1 : ℝ)) • p.2.1.1, (p.1 : ℝ) • p.2.1.2),
            hA_right_mem p⟩
        continuous_toFun := by
          have ht : Continuous (fun p : unitInterval × A_col => (p.1 : ℝ)) :=
            continuous_subtype_val.comp continuous_fst
          have hx : Continuous (fun p : unitInterval × A_col => p.2.1.1) :=
            continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
          have hy : Continuous (fun p : unitInterval × A_col => p.2.1.2) :=
            continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
          have hc : Continuous (fun p : unitInterval × A_col =>
              (1 - (p.1 : ℝ)) * ((3 / 4 : ℝ) * ‖p.2.1.1‖⁻¹) + (p.1 : ℝ)) :=
            ((continuous_const.sub ht).mul (continuous_const.mul (hx.norm.inv₀ fun p => hA_ne p.2))).add ht
          exact ((hc.smul hx).prodMk (ht.smul hy)).subtype_mk _
        map_zero_left := fun p => Subtype.ext (Prod.ext (by
          change ((1 - (0 : ℝ)) * ((3 / 4 : ℝ) * ‖p.1.1‖⁻¹) + 0) • p.1.1 = (3 / 4 : ℝ) • (‖p.1.1‖⁻¹ • p.1.1)
          rw [sub_zero, one_mul, add_zero, smul_smul]) (by
          change (0 : ℝ) • p.1.2 = 0; simp))
        map_one_left := fun p => Subtype.ext (Prod.ext (by
          change ((1 - (1 : ℝ)) * ((3 / 4 : ℝ) * ‖p.1.1‖⁻¹) + 1) • p.1.1 = p.1.1; simp) (by
          change (1 : ℝ) • p.1.2 = p.1.2; simp)) }⟩ }
  exact isIso_relHMap_of_homotopyEquivs (stdDiskBdry_subset k) hAB coreInt hcoreIntA eA rfl eB rfl j

/-- Core disk map `stdDisk k → B` for handle `i` in a generic handle attachment `B = A ∪ ⋃ i, H i`. -/
def handleAttachCoreMap {W : Type} [TopologicalSpace W]
    {A : Set W} {I : Type} {H : I → Set W} {k m : ℕ}
    (chart : ∀ i : I, H i ≃ₜ handleBox k m) (i : I) :
    C(stdDisk k, (A ∪ ⋃ j : I, H j : Set W)) :=
  ⟨fun u => ⟨((chart i).symm ⟨(u.1, 0), u.2, Metric.mem_closedBall_self zero_le_one⟩).1,
      Or.inr (mem_iUnion.mpr ⟨i, ((chart i).symm _).2⟩)⟩,
    (continuous_subtype_val.comp ((chart i).symm.continuous.comp
      ((continuous_subtype_val.prodMk continuous_const).subtype_mk _))).subtype_mk _⟩

lemma handleAttachCoreMap_bdry {W : Type} [TopologicalSpace W]
    {A : Set W} {I : Type} {H : I → Set W} {k m : ℕ}
    (chart : ∀ i : I, H i ≃ₜ handleBox k m)
    (hAttach : ∀ (i : I) (x : H i), x.1 ∈ A ↔ (chart i x).1.1 ∈ stdDiskBdry k)
    (i : I) (a : stdDiskBdry k) :
    (handleAttachCoreMap (A := A) chart i ⟨a.1, stdDiskBdry_subset k a.2⟩).1 ∈ A := by
  have hmem := (hAttach i ((chart i).symm ⟨(a.1, 0), stdDiskBdry_subset k a.2, Metric.mem_closedBall_self zero_le_one⟩)).mpr
  rw [(chart i).apply_symm_apply] at hmem
  exact hmem a.2

/-- Canonical core generator `coreGen i ∈ H_k(B, A; ℤ)` for handle `i`. -/
def handleAttachCoreGen {W : Type} [TopologicalSpace W]
    {A : Set W} {I : Type} {H : I → Set W} {k m : ℕ}
    (chart : ∀ i : I, H i ≃ₜ handleBox k m)
    (hAttach : ∀ (i : I) (x : H i), x.1 ∈ A ↔ (chart i x).1.1 ∈ stdDiskBdry k) (i : I) :
    relHomology (Set.subset_union_left : A ⊆ A ∪ ⋃ j : I, H j) k :=
  relHMap (stdDiskBdry_subset k) (Set.subset_union_left : A ⊆ A ∪ ⋃ j : I, H j)
    (handleAttachCoreMap chart i) (handleAttachCoreMap_bdry chart hAttach i) k
    ((diskPairHomologyIsoZ k).inv (1 : ℤ))

set_option maxHeartbeats 600000 in
/-- **GENERIC FINITE DISJOINT HANDLE-ATTACHMENT HOMOLOGY PACKAGE**:
For ANY closed base `A ⊆ W` and ANY finite pairwise-disjoint family of closed `k`-handles
`H i ≃ₜ handleBox k m` attached along `stdDiskBdry k × stdDisk m`:
1. `IsZero (relHomology (A ⊆ B) j)` for ALL `j ≠ k`, AND
2. Explicit `AddEquiv`: `(I → ℤ) ≃+ relHomology (A ⊆ B) k` sending `f ↦ ∑ i, f i • handleAttachCoreGen i`! -/
theorem handleAttach_homology_pack {W : Type} [TopologicalSpace W]
    {A : Set W} (hA_cl : IsClosed A)
    {I : Type} [Fintype I] [DecidableEq I]
    {H : I → Set W} (hH_cl : ∀ i, IsClosed (H i)) (hH_disj : Pairwise (Disjoint on H))
    {k m : ℕ} (chart : ∀ i : I, H i ≃ₜ handleBox k m)
    (hAttach : ∀ (i : I) (x : H i), x.1 ∈ A ↔ (chart i x).1.1 ∈ stdDiskBdry k) :
    let B : Set W := A ∪ ⋃ i : I, H i
    (∀ j : ℕ, j ≠ k → IsZero (relHomology (Set.subset_union_left : A ⊆ B) j)) ∧
    ∃ e : (I → ℤ) ≃+ relHomology (Set.subset_union_left : A ⊆ B) k,
      ∀ f : I → ℤ, e f = ∑ i : I, f i • handleAttachCoreGen chart hAttach i := by
  classical
  intro B
  -- Outer half-collar neighborhood `U := A ∪ ⋃ i, H_col i` inside `B`!
  let H_col : I → Set W := fun i =>
    {x : W | ∃ hx : x ∈ H i, (1 / 2 : ℝ) ≤ ‖(chart i ⟨x, hx⟩).1.1‖}
  have hHcol_sub_H : ∀ i, H_col i ⊆ H i := fun _ _ hx => hx.1
  have hHcol_cl : ∀ i, IsClosed (H_col i) := fun i => by
    have hEq : H_col i = (Subtype.val : H i → W) '' {q : H i | (1 / 2 : ℝ) ≤ ‖(chart i q).1.1‖} := by
      ext x; constructor
      · rintro ⟨hx, hge⟩; exact ⟨⟨x, hx⟩, hge, rfl⟩
      · rintro ⟨⟨x, hx⟩, hge, rfl⟩; exact ⟨hx, hge⟩
    rw [hEq]
    have hcl_sub : IsClosed {q : H i | (1 / 2 : ℝ) ≤ ‖(chart i q).1.1‖} :=
      isClosed_le continuous_const ((continuous_fst.comp (continuous_subtype_val.comp (chart i).continuous)).norm)
    exact (hH_cl i).isClosedEmbedding_subtypeVal.isClosedMap _ hcl_sub
  let U : Set W := A ∪ ⋃ i : I, H_col i
  have hAU : A ⊆ U := Set.subset_union_left
  have hUB : U ⊆ B := Set.union_subset_union_right A (Set.iUnion_mono hHcol_sub_H)
  -- Step 1: `A` is a strong deformation retract of `U`!
  have hcol_norm_pos : ∀ (i : I) (x : H i), (1 / 2 : ℝ) ≤ ‖(chart i x).1.1‖ →
      0 < ‖(chart i x).1.1‖ := fun _ _ h => by linarith
  have hrad_mem : ∀ (i : I) (t : unitInterval) (x : H i), (1 / 2 : ℝ) ≤ ‖(chart i x).1.1‖ →
      (((1 - (t : ℝ)) + (t : ℝ) * ‖(chart i x).1.1‖⁻¹) • (chart i x).1.1, (chart i x).1.2) ∈ handleBox k m :=
    fun i t x hge => by
      have hpos : 0 < ‖(chart i x).1.1‖ := by linarith
      have hle : ‖(chart i x).1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp (chart i x).2.1
      have hc_nonneg : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) * ‖(chart i x).1.1‖⁻¹ := by
        have : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
        have : 0 ≤ (t : ℝ) * ‖(chart i x).1.1‖⁻¹ := mul_nonneg t.2.1 (inv_nonneg.mpr hpos.le)
        linarith
      refine ⟨?_, (chart i x).2.2⟩
      change _ ∈ Metric.closedBall (0 : EucN k) 1
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc_nonneg,
        add_mul, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
      nlinarith [t.2.1, t.2.2]
  let retrFun : unitInterval × U → W := fun p =>
    if hA : p.2.1 ∈ A then p.2.1
    else
      if hEx : ∃ i : I, p.2.1 ∈ H_col i then
        let i := Classical.choose hEx
        let hx : p.2.1 ∈ H_col i := Classical.choose_spec hEx
        ((chart i).symm ⟨(((1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖(chart i ⟨p.2.1, hx.1⟩).1.1‖⁻¹) •
          (chart i ⟨p.2.1, hx.1⟩).1.1, (chart i ⟨p.2.1, hx.1⟩).1.2), hrad_mem i p.1 ⟨p.2.1, hx.1⟩ hx.2⟩).1
      else p.2.1
  have hretr_A : ∀ (t : unitInterval) (x : U), x.1 ∈ A → retrFun (t, x) = x.1 := fun t x hx =>
    dite_eq_left hx
  have hretr_Hi : ∀ (i : I) (t : unitInterval) (x : U) (hx : x.1 ∈ H_col i),
      retrFun (t, x) =
        ((chart i).symm ⟨(((1 - (t : ℝ)) + (t : ℝ) * ‖(chart i ⟨x.1, hx.1⟩).1.1‖⁻¹) •
          (chart i ⟨x.1, hx.1⟩).1.1, (chart i ⟨x.1, hx.1⟩).1.2), hrad_mem i t ⟨x.1, hx.1⟩ hx.2⟩).1 := by
    intro i t x hx
    unfold retrFun
    by_cases hA : x.1 ∈ A
    · rw [dite_eq_left hA]
      have h1 : ‖(chart i ⟨x.1, hx.1⟩).1.1‖ = 1 := by
        simpa only [stdDiskBdry, Metric.mem_sphere, dist_zero_right] using (hAttach i ⟨x.1, hx.1⟩).mp hA
      have hEq : (⟨(((1 - (t : ℝ)) + (t : ℝ) * ‖(chart i ⟨x.1, hx.1⟩).1.1‖⁻¹) •
          (chart i ⟨x.1, hx.1⟩).1.1, (chart i ⟨x.1, hx.1⟩).1.2), hrad_mem i t ⟨x.1, hx.1⟩ hx.2⟩ : handleBox k m) =
          chart i ⟨x.1, hx.1⟩ := by
        apply Subtype.ext; ext1
        · change ((1 - (t : ℝ)) + (t : ℝ) * ‖(chart i ⟨x.1, hx.1⟩).1.1‖⁻¹) • (chart i ⟨x.1, hx.1⟩).1.1 =
            (chart i ⟨x.1, hx.1⟩).1.1
          rw [h1]; simp
        · rfl
      rw [hEq, (chart i).symm_apply_apply]
    · rw [dite_eq_right hA]
      have hEx : ∃ j : I, x.1 ∈ H_col j := ⟨i, hx⟩
      rw [dite_eq_left hEx]
      have hji : Classical.choose hEx = i := by
        by_contra hne
        exact Set.disjoint_left.mp (hH_disj hne) (Classical.choose_spec hEx).1 hx.1
      generalize_proofs hp1 hp2
      subst hji; rfl
  have hretr_memU : ∀ p : unitInterval × U, retrFun p ∈ U := fun p => by
    rcases p.2.2 with hA | hU
    · rw [hretr_A p.1 p.2 hA]; exact Or.inl hA
    · rcases mem_iUnion.mp hU with ⟨i, hx⟩
      rw [hretr_Hi i p.1 p.2 hx]
      refine Or.inr (mem_iUnion.mpr ⟨i, ((chart i).symm _).2, ?_⟩)
      rw [(chart i).apply_symm_apply]
      have hpos : 0 < ‖(chart i ⟨p.2.1, hx.1⟩).1.1‖ := by linarith [hx.2]
      have hc_nonneg : 0 ≤ (1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖(chart i ⟨p.2.1, hx.1⟩).1.1‖⁻¹ := by
        have : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.2.2
        have : 0 ≤ (p.1 : ℝ) * ‖(chart i ⟨p.2.1, hx.1⟩).1.1‖⁻¹ := mul_nonneg p.1.2.1 (inv_nonneg.mpr hpos.le)
        linarith
      change (1 / 2 : ℝ) ≤ ‖((1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖(chart i ⟨p.2.1, hx.1⟩).1.1‖⁻¹) •
        (chart i ⟨p.2.1, hx.1⟩).1.1‖
      rw [norm_smul, Real.norm_of_nonneg hc_nonneg, add_mul, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
      nlinarith [p.1.2.1, p.1.2.2, hx.2]
  have hretr_cont : Continuous retrFun := by
    let FA : Set (unitInterval × U) := {p | p.2.1 ∈ A}
    let FH : I → Set (unitInterval × U) := fun i => {p | p.2.1 ∈ H_col i}
    have hFA_cl : IsClosed FA := hA_cl.preimage (continuous_subtype_val.comp continuous_snd)
    have hFH_cl : ∀ i, IsClosed (FH i) := fun i =>
      (hHcol_cl i).preimage (continuous_subtype_val.comp continuous_snd)
    have hcov : FA ∪ ⋃ i ∈ (Finset.univ : Finset I), FH i = Set.univ := by
      ext p; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true, FA, FH]
      rcases p.2.2 with hA | hU
      · exact Or.inl hA
      · rcases mem_iUnion.mp hU with ⟨i, hi⟩
        exact Or.inr ⟨i, Finset.mem_univ i, hi⟩
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hFA_cl (isClosed_biUnion_finset fun i _ => hFH_cl i)
    · exact (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun p hp => hretr_A p.1 p.2 hp
    · refine continuousOn_biUnion_isClosed Finset.univ FH retrFun (fun i _ => hFH_cl i) (fun i _ => ?_)
      rw [continuousOn_iff_continuous_domRestrict]
      have hq : Continuous (fun p : FH i => chart i ⟨p.1.2.1, p.2.1⟩) :=
        (chart i).continuous.comp ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk fun p => p.2.1)
      have ht : Continuous (fun p : FH i => (p.1.1 : ℝ)) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      have hu : Continuous (fun p : FH i => (chart i ⟨p.1.2.1, p.2.1⟩).1.1) :=
        continuous_fst.comp (continuous_subtype_val.comp hq)
      have hv : Continuous (fun p : FH i => (chart i ⟨p.1.2.1, p.2.1⟩).1.2) :=
        continuous_snd.comp (continuous_subtype_val.comp hq)
      have hc : Continuous (fun p : FH i =>
          (1 - (p.1.1 : ℝ)) + (p.1.1 : ℝ) * ‖(chart i ⟨p.1.2.1, p.2.1⟩).1.1‖⁻¹) :=
        (continuous_const.sub ht).add (ht.mul (hu.norm.inv₀ fun p => (hcol_norm_pos i _ p.2.2).ne'))
      have hcont_i : Continuous (fun p : FH i =>
          ((chart i).symm ⟨(((1 - (p.1.1 : ℝ)) + (p.1.1 : ℝ) * ‖(chart i ⟨p.1.2.1, p.2.1⟩).1.1‖⁻¹) •
            (chart i ⟨p.1.2.1, p.2.1⟩).1.1, (chart i ⟨p.1.2.1, p.2.1⟩).1.2),
            hrad_mem i p.1.1 ⟨p.1.2.1, p.2.1⟩ p.2.2⟩).1) :=
        continuous_subtype_val.comp ((chart i).symm.continuous.comp
          (((hc.smul hu).prodMk hv).subtype_mk fun p => hrad_mem i p.1.1 ⟨p.1.2.1, p.2.1⟩ p.2.2))
      exact hcont_i.congr fun p => (hretr_Hi i p.1.1 p.1.2 p.2).symm
  let H_sdr : C(unitInterval × U, U) := ⟨fun p => ⟨retrFun p, hretr_memU p⟩, hretr_cont.subtype_mk _⟩
  have hZ_AU : ∀ n : ℕ, IsZero (relHomology hAU n) := fun n =>
    isZero_relHomology_of_strongDeformationRetract hAU H_sdr
      (fun u => Subtype.ext (by
        change retrFun (0, u) = u.1
        rcases u.2 with hA | hU
        · exact hretr_A 0 u hA
        · rcases mem_iUnion.mp hU with ⟨i, hx⟩
          rw [hretr_Hi i 0 u hx]
          have hEq : (⟨(((1 - ((0 : unitInterval) : ℝ)) + ((0 : unitInterval) : ℝ) * ‖(chart i ⟨u.1, hx.1⟩).1.1‖⁻¹) •
              (chart i ⟨u.1, hx.1⟩).1.1, (chart i ⟨u.1, hx.1⟩).1.2), hrad_mem i 0 ⟨u.1, hx.1⟩ hx.2⟩ : handleBox k m) =
              chart i ⟨u.1, hx.1⟩ := by
            apply Subtype.ext; ext1
            · change ((1 - (0 : ℝ)) + 0 * _) • _ = _; simp
            · rfl
          rw [hEq, (chart i).symm_apply_apply]))
      (fun u => by
        rcases u.2 with hA | hU
        · change retrFun (1, u) ∈ A; rw [hretr_A 1 u hA]; exact hA
        · rcases mem_iUnion.mp hU with ⟨i, hx⟩
          change retrFun (1, u) ∈ A; rw [hretr_Hi i 1 u hx]
          rw [hAttach i, (chart i).apply_symm_apply]
          change ((1 - (1 : ℝ)) + 1 * ‖(chart i ⟨u.1, hx.1⟩).1.1‖⁻¹) • (chart i ⟨u.1, hx.1⟩).1.1 ∈ stdDiskBdry k
          simp only [sub_self, zero_add, one_mul, stdDiskBdry, Metric.mem_sphere, dist_zero_right,
            norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ (hcol_norm_pos i _ hx.2).ne')
      (fun t a => Subtype.ext (hretr_A t ⟨a.1, hAU a.2⟩ a.2))
      n
  have hiso_AU : ∀ j : ℕ, IsIso (relHomologyMap (Set.subset_union_left : A ⊆ B) hUB hAU Subset.rfl j) := fun j =>
    isIso_relHomologyMap_of_isZero_lower hAU hUB hZ_AU j
  -- Step 2: Excise `A` from `(B, U)`!
  have hA_clos_U : closure ((Subtype.val : B → W) ⁻¹' A) ⊆ interior ((Subtype.val : B → W) ⁻¹' U) := by
    let K_in : Set W := ⋃ i : I, {x : W | ∃ hx : x ∈ H i, ‖(chart i ⟨x, hx⟩).1.1‖ ≤ 1 / 2}
    have hKin_cl : IsClosed K_in := by
      have hEq : K_in = ⋃ i ∈ (Finset.univ : Finset I), {x : W | ∃ hx : x ∈ H i, ‖(chart i ⟨x, hx⟩).1.1‖ ≤ 1 / 2} := by
        ext x; simp [K_in]
      rw [hEq]
      refine isClosed_biUnion_finset fun i _ => ?_
      have hEq_i : {x : W | ∃ hx : x ∈ H i, ‖(chart i ⟨x, hx⟩).1.1‖ ≤ 1 / 2} =
          (Subtype.val : H i → W) '' {q : H i | ‖(chart i q).1.1‖ ≤ 1 / 2} := by
        ext x; constructor
        · rintro ⟨hx, hle⟩; exact ⟨⟨x, hx⟩, hle, rfl⟩
        · rintro ⟨⟨x, hx⟩, hle, rfl⟩; exact ⟨hx, hle⟩
      rw [hEq_i]
      exact (hH_cl i).isClosedEmbedding_subtypeVal.isClosedMap _
        (isClosed_le ((continuous_fst.comp (continuous_subtype_val.comp (chart i).continuous)).norm) continuous_const)
    have hopen_V : IsOpen (((Subtype.val : B → W) ⁻¹' K_in)ᶜ) :=
      (hKin_cl.preimage continuous_subtype_val).isOpen_compl
    have hA_sub_V : (Subtype.val : B → W) ⁻¹' A ⊆ ((Subtype.val : B → W) ⁻¹' K_in)ᶜ := by
      intro x hxA hxK
      rcases mem_iUnion.mp hxK with ⟨i, hxH, hle⟩
      have h1 : ‖(chart i ⟨x.1, hxH⟩).1.1‖ = 1 := by
        simpa only [stdDiskBdry, Metric.mem_sphere, dist_zero_right] using (hAttach i ⟨x.1, hxH⟩).mp hxA
      linarith
    have hV_sub_U : ((Subtype.val : B → W) ⁻¹' K_in)ᶜ ⊆ (Subtype.val : B → W) ⁻¹' U := by
      intro x hxnotK
      rcases x.2 with hA | hH
      · exact Or.inl hA
      · rcases mem_iUnion.mp hH with ⟨i, hxH⟩
        refine Or.inr (mem_iUnion.mpr ⟨i, hxH, ?_⟩)
        by_contra hlt; push Not at hlt
        exact hxnotK (mem_iUnion.mpr ⟨i, hxH, hlt.le⟩)
    rw [(hA_cl.preimage continuous_subtype_val).closure_eq]
    exact hA_sub_V.trans (interior_maximal hV_sub_U hopen_V)
  have hiso_exc : ∀ j : ℕ, IsIso (relHomologyMap (Set.sdiff_subset_sdiff_left hUB : U \ A ⊆ B \ A)
      hUB Set.sdiff_subset Set.sdiff_subset j) := fun j =>
    isIso_relHomologyMap_excision hAU hUB hA_clos_U j
  -- Step 3: Clopen decomposition of `B \ A` into `H_int i := H i \ A`!
  let H_int : I → Set W := fun i => H i \ A
  have hHint_sub : ∀ i, H_int i ⊆ B \ A := fun i x ⟨hxH, hxnotA⟩ =>
    ⟨Or.inr (mem_iUnion.mpr ⟨i, hxH⟩), hxnotA⟩
  have hHint_cov : ∀ b : (B \ A : Set W), ∃ i, b.1 ∈ H_int i := fun b => by
    rcases b.2.1 with hA | hH
    · exact False.elim (b.2.2 hA)
    · rcases mem_iUnion.mp hH with ⟨i, hxH⟩
      exact ⟨i, hxH, b.2.2⟩
  have hHint_disj : ∀ i j, i ≠ j → Disjoint (H_int i) (H_int j) := fun i j hij =>
    (hH_disj hij).mono Set.sdiff_subset Set.sdiff_subset
  have hHint_open : ∀ i, IsOpen ((Subtype.val : (B \ A : Set W) → W) ⁻¹' H_int i) := fun i => by
    have hEq : (Subtype.val : (B \ A : Set W) → W) ⁻¹' H_int i =
        ((Subtype.val : (B \ A : Set W) → W) ⁻¹' (⋃ j ∈ Finset.univ.erase i, H j))ᶜ := by
      ext b
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_erase,
        Finset.mem_univ, and_true, not_exists]
      constructor
      · intro hbi j hji hbj
        exact Set.disjoint_left.mp (hH_disj hji) hbj hbi.1
      · intro hnone
        obtain ⟨j, hbj⟩ := hHint_cov b
        by_cases hji : j = i
        · rwa [hji] at hbj
        · exact False.elim (hnone j hji hbj.1)
    rw [hEq]
    exact ((isClosed_biUnion_finset fun j _ => hH_cl j).preimage continuous_subtype_val).isOpen_compl
  -- Step 4: Pair homeomorphism `(H_int i, (U \ A) ∩ H_int i) ≃ₜ (B_int_std, A_col_std)`!
  let B_int_std : Set (EucN k × EucN m) := Metric.ball (0 : EucN k) 1 ×ˢ stdDisk m
  let A_col_std : Set (EucN k × EucN m) := {x : EucN k | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ < 1} ×ˢ stdDisk m
  have hAB_std : A_col_std ⊆ B_int_std :=
    Set.prod_mono (by exact fun _ hx => mem_ball_zero_iff.mpr hx.2) Subset.rfl
  have hHint_chart_lt : ∀ (i : I) (x : H_int i), ‖(chart i ⟨x.1, x.2.1⟩).1.1‖ < 1 := fun i x => by
    have hle : ‖(chart i ⟨x.1, x.2.1⟩).1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp (chart i ⟨x.1, x.2.1⟩).2.1
    have hne : ‖(chart i ⟨x.1, x.2.1⟩).1.1‖ ≠ 1 := fun h1 =>
      x.2.2 ((hAttach i ⟨x.1, x.2.1⟩).mpr (by simp [stdDiskBdry, h1]))
    exact lt_of_le_of_ne hle hne
  have hBint_symm_notA : ∀ (i : I) (q : B_int_std),
      ((chart i).symm ⟨q.1, Metric.ball_subset_closedBall q.2.1, q.2.2⟩).1 ∉ A := fun i q hA => by
    have h1 := (hAttach i ((chart i).symm ⟨q.1, Metric.ball_subset_closedBall q.2.1, q.2.2⟩)).mp hA
    rw [(chart i).apply_symm_apply] at h1
    have hn1 : ‖q.1.1‖ = 1 := by simpa only [stdDiskBdry, Metric.mem_sphere, dist_zero_right] using h1
    have hlt : ‖q.1.1‖ < 1 := mem_ball_zero_iff.mp q.2.1
    linarith
  let eInt : ∀ i : I, H_int i ≃ₜ B_int_std := fun i =>
    { toFun := fun x => ⟨(chart i ⟨x.1, x.2.1⟩).1,
        mem_ball_zero_iff.mpr (hHint_chart_lt i x), (chart i ⟨x.1, x.2.1⟩).2.2⟩
      invFun := fun q => ⟨((chart i).symm ⟨q.1, Metric.ball_subset_closedBall q.2.1, q.2.2⟩).1,
        ((chart i).symm _).2, hBint_symm_notA i q⟩
      left_inv := fun x => Subtype.ext (by
        have hEq : (⟨(chart i ⟨x.1, x.2.1⟩).1, Metric.ball_subset_closedBall (mem_ball_zero_iff.mpr (hHint_chart_lt i x)),
            (chart i ⟨x.1, x.2.1⟩).2.2⟩ : handleBox k m) = chart i ⟨x.1, x.2.1⟩ := rfl
        change ((chart i).symm _).1 = x.1
        rw [hEq, (chart i).symm_apply_apply])
      right_inv := fun q => Subtype.ext (by
        change (chart i ((chart i).symm ⟨q.1, Metric.ball_subset_closedBall q.2.1, q.2.2⟩)).1 = q.1
        rw [(chart i).apply_symm_apply])
      continuous_toFun :=
        (continuous_subtype_val.comp ((chart i).continuous.comp
          (continuous_subtype_val.subtype_mk _))).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp ((chart i).symm.continuous.comp
          (continuous_subtype_val.subtype_mk _))).subtype_mk _ }
  have heInt_sub : ∀ (i : I) (x : H_int i),
      x.1 ∈ (U \ A) ∩ H_int i ↔ (eInt i x).1 ∈ A_col_std := fun i x => by
    constructor
    · rintro ⟨⟨hU, hnotA⟩, _⟩
      rcases hU with hA | hH
      · exact False.elim (hnotA hA)
      · rcases mem_iUnion.mp hH with ⟨j, hxHj, hge⟩
        have hji : j = i := by
          by_contra hne; exact Set.disjoint_left.mp (hH_disj hne) hxHj x.2.1
        subst j
        exact ⟨⟨hge, hHint_chart_lt i x⟩, (chart i ⟨x.1, x.2.1⟩).2.2⟩
    · rintro ⟨⟨hge, _⟩, _⟩
      exact ⟨⟨Or.inr (mem_iUnion.mpr ⟨i, x.2.1, hge⟩), x.2.2⟩, x.2⟩
  -- Scaled core map `coreIntMap i : (stdDisk k, stdDiskBdry k) → (H_int i, (U \ A) ∩ H_int i)`!
  let coreIntStd : C(stdDisk k, B_int_std) :=
    ⟨fun u => ⟨((3 / 4 : ℝ) • u.1, 0),
      ⟨mem_ball_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        have hu : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
        linarith), Metric.mem_closedBall_self zero_le_one⟩⟩,
      (((continuous_const : Continuous fun _ : stdDisk k => (3 / 4 : ℝ)).smul
        continuous_subtype_val).prodMk continuous_const).subtype_mk _⟩
  have hcoreIntStdA : ∀ a : stdDiskBdry k, (coreIntStd ⟨a.1, stdDiskBdry_subset k a.2⟩).1 ∈ A_col_std := fun a => by
    have ha : ‖a.1‖ = 1 := by simpa only [stdDiskBdry, Metric.mem_sphere, dist_zero_right] using a.2
    have hnorm : ‖(3 / 4 : ℝ) • a.1‖ = 3 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), ha, mul_one]
    change (1 / 2 ≤ ‖(3 / 4 : ℝ) • a.1‖ ∧ ‖(3 / 4 : ℝ) • a.1‖ < 1) ∧ (0 : EucN m) ∈ stdDisk m
    exact ⟨⟨by linarith, by linarith⟩, Metric.mem_closedBall_self zero_le_one⟩
  let coreIntMap : ∀ i : I, C(stdDisk k, H_int i) := fun i =>
    (⟨(eInt i).symm, (eInt i).symm.continuous⟩ : C(B_int_std, H_int i)).comp coreIntStd
  have hcoreIntMapA : ∀ (i : I) (a : stdDiskBdry k),
      (coreIntMap i ⟨a.1, stdDiskBdry_subset k a.2⟩).1 ∈ (U \ A) ∩ H_int i := fun i a =>
    (heInt_sub i (coreIntMap i ⟨a.1, stdDiskBdry_subset k a.2⟩)).mpr (by
      change (eInt i ((eInt i).symm (coreIntStd ⟨a.1, stdDiskBdry_subset k a.2⟩))).1 ∈ A_col_std
      rw [(eInt i).apply_symm_apply]
      exact hcoreIntStdA a)
  have hiso_piece : ∀ (i : I) (j : ℕ),
      IsIso (relHMap (stdDiskBdry_subset k)
        (Set.inter_subset_right : (U \ A) ∩ H_int i ⊆ H_int i)
        (coreIntMap i) (hcoreIntMapA i) j) := fun i j => by
    have h1 := isIso_scaledCoreIntoHandleInt k m j
    have hf_eInt : ∀ a : A_col_std, (((eInt i).symm ⟨a.1, hAB_std a.2⟩)).1 ∈ (U \ A) ∩ H_int i := fun a =>
      (heInt_sub i ((eInt i).symm ⟨a.1, hAB_std a.2⟩)).mpr (by
        rw [(eInt i).apply_symm_apply]; exact a.2)
    have h2 : IsIso (relHMap hAB_std (Set.inter_subset_right : (U \ A) ∩ H_int i ⊆ H_int i)
        ⟨(eInt i).symm, (eInt i).symm.continuous⟩ hf_eInt j) := by
      let isoHomeo := relHomologyIso_of_pairHomeo hAB_std
        (Set.inter_subset_right : (U \ A) ∩ H_int i ⊆ H_int i)
        (eInt i).symm
        (fun q => by
          have h := heInt_sub i ((eInt i).symm q)
          rw [(eInt i).apply_symm_apply] at h
          exact h.symm) j
      exact inferInstanceAs (IsIso isoHomeo.hom)
    rw [show relHMap (stdDiskBdry_subset k) (Set.inter_subset_right : (U \ A) ∩ H_int i ⊆ H_int i)
          (coreIntMap i) (hcoreIntMapA i) j =
        relHMap (stdDiskBdry_subset k) hAB_std coreIntStd hcoreIntStdA j ≫
        relHMap hAB_std (Set.inter_subset_right : (U \ A) ∩ H_int i ⊆ H_int i)
          ⟨(eInt i).symm, (eInt i).symm.continuous⟩ hf_eInt j from
      relHMap_comp (stdDiskBdry_subset k) hAB_std Set.inter_subset_right coreIntStd hcoreIntStdA
        ⟨(eInt i).symm, (eInt i).symm.continuous⟩ hf_eInt j]
    infer_instance
  -- Part A: Vanishing for `j ≠ k`!
  refine ⟨fun j hjk => ?_, ?_⟩
  · have hZ_piece : ∀ i : I, IsZero (relH (Set.inter_subset_right : (U \ A) ∩ H_int i ⊆ H_int i) j) :=
      fun i => (diskPairHomology_isZero_of_ne k j hjk).of_iso (@asIso _ _ _ _ _ (hiso_piece i j)).symm
    have hZ_diff : IsZero (relH (Set.sdiff_subset_sdiff_left hUB : U \ A ⊆ B \ A) j) :=
      relH_isZero_of_disjointClopen (Set.sdiff_subset_sdiff_left hUB)
        H_int hHint_sub hHint_cov hHint_disj hHint_open j hZ_piece
    exact hZ_diff.of_iso ((@asIso _ _ _ _ _ (hiso_AU j)).trans (@asIso _ _ _ _ _ (hiso_exc j)).symm)
  -- Part B: Explicit `AddEquiv : (I → ℤ) ≃+ relHomology (A ⊆ B) k` sending `f ↦ ∑ i, f i • coreGen i`!
  · let ePiece : ∀ i : I, ZAb₀ ≅ relHomology (Set.inter_subset_right : (U \ A) ∩ H_int i ⊆ H_int i) k :=
      fun i => (diskPairHomologyIsoZ k).symm.trans (@asIso _ _ _ _ _ (hiso_piece i k))
    let eClop := (relHDisjointClopenAddEquiv (Set.sdiff_subset_sdiff_left hUB : U \ A ⊆ B \ A)
      H_int hHint_sub hHint_cov hHint_disj hHint_open k).symm
    let ePi : (I → ℤ) ≃+ (∀ i : I, relH (Set.inter_subset_right : (U \ A) ∩ H_int i ⊆ H_int i) k) :=
      AddEquiv.piCongrRight fun i => (ePiece i).addCommGroupIsoToAddEquiv
    let eTop : relH (Set.sdiff_subset_sdiff_left hUB : U \ A ⊆ B \ A) k ≃+
        relHomology (Set.subset_union_left : A ⊆ B) k :=
      ((@asIso _ _ _ _ _ (hiso_exc k)).trans (@asIso _ _ _ _ _ (hiso_AU k)).symm).addCommGroupIsoToAddEquiv
    let eTot : (I → ℤ) ≃+ relHomology (Set.subset_union_left : A ⊆ B) k :=
      (ePi.trans eClop).trans eTop
    refine ⟨eTot, fun f => ?_⟩
    -- Prove `eTot f = ∑ i, f i • coreGen i` by applying the isomorphism `relHomologyMap (A ⊆ B) (U ⊆ B) k`!
    let φAU := relHomologyMap (Set.subset_union_left : A ⊆ B) hUB hAU Subset.rfl k
    have hφAU_inj : Function.Injective φAU :=
      (AddCommGrpCat.mono_iff_injective φAU).mp (@IsIso.mono_of_iso _ _ _ _ _ (hiso_AU k))
    apply hφAU_inj
    have hlhs : φAU (eTot f) =
        relHomologyMap (Set.sdiff_subset_sdiff_left hUB) hUB Set.sdiff_subset Set.sdiff_subset k
          (eClop (ePi f)) := by
      change ((@asIso _ _ _ _ _ (hiso_AU k)).inv ≫ (@asIso _ _ _ _ _ (hiso_AU k)).hom)
        (relHomologyMap (Set.sdiff_subset_sdiff_left hUB) hUB Set.sdiff_subset Set.sdiff_subset k
          (eClop (ePi f))) = _
      rw [Iso.inv_hom_id]; rfl
    rw [hlhs]
    change (relHomologyMap (Set.sdiff_subset_sdiff_left hUB) hUB Set.sdiff_subset Set.sdiff_subset k).hom
        (∑ i : I, (relHomologyMap (Set.inter_subset_right : (U \ A) ∩ H_int i ⊆ H_int i)
          (Set.sdiff_subset_sdiff_left hUB) Set.inter_subset_left (hHint_sub i) k).hom
          ((ePiece i).hom (f i))) =
      φAU.hom (∑ i : I, f i • handleAttachCoreGen chart hAttach i)
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsm1 : ((ePiece i).hom (f i) :
        relHomology (Set.inter_subset_right : (U \ A) ∩ H_int i ⊆ H_int i) k) =
        f i • ((ePiece i).hom (1 : ℤ) :
          relHomology (Set.inter_subset_right : (U \ A) ∩ H_int i ⊆ H_int i) k) := by
      have := map_zsmul (ePiece i).hom.hom (f i) (1 : ℤ)
      simpa [zsmul_eq_mul] using this
    rw [hsm1]
    rw [map_zsmul (relHomologyMap (Set.inter_subset_right : (U \ A) ∩ H_int i ⊆ H_int i)
      (Set.sdiff_subset_sdiff_left hUB) Set.inter_subset_left (hHint_sub i) k).hom]
    rw [map_zsmul (relHomologyMap (Set.sdiff_subset_sdiff_left hUB) hUB Set.sdiff_subset Set.sdiff_subset k).hom]
    rw [map_zsmul φAU.hom]
    congr 1
    -- Now compare the two maps `(stdDisk k, stdDiskBdry k) → (B, U)` by linear pair homotopy `t ↦ (3/4 + t/4) • u`!
    have hcompL :
        (relHomologyMap (Set.sdiff_subset_sdiff_left hUB) hUB Set.sdiff_subset Set.sdiff_subset k).hom
          ((relHomologyMap (Set.inter_subset_right : (U \ A) ∩ H_int i ⊆ H_int i)
            (Set.sdiff_subset_sdiff_left hUB) Set.inter_subset_left (hHint_sub i) k).hom
            ((ePiece i).hom (1 : ℤ))) =
        relHMap (stdDiskBdry_subset k) hUB
          ((⟨Set.inclusion ((hHint_sub i).trans Set.sdiff_subset),
            continuous_inclusion ((hHint_sub i).trans Set.sdiff_subset)⟩ : C(H_int i, B)).comp (coreIntMap i))
          (fun a => Set.sdiff_subset (Set.inter_subset_left (hcoreIntMapA i a))) k
          ((diskPairHomologyIsoZ k).inv (1 : ℤ)) := by
      have h1 := relHomologyMap_comp_apply (Set.inter_subset_right : (U \ A) ∩ H_int i ⊆ H_int i)
        (Set.sdiff_subset_sdiff_left hUB) hUB Set.inter_subset_left (hHint_sub i)
        Set.sdiff_subset Set.sdiff_subset k ((ePiece i).hom (1 : ℤ))
      rw [h1]
      exact ConcreteCategory.congr_hom
        (relHMap_comp_relHomologyMap (stdDiskBdry_subset k)
          (Set.inter_subset_right : (U \ A) ∩ H_int i ⊆ H_int i) hUB
          (Set.inter_subset_left.trans Set.sdiff_subset) ((hHint_sub i).trans Set.sdiff_subset)
          (coreIntMap i) (hcoreIntMapA i) k)
        ((diskPairHomologyIsoZ k).inv (1 : ℤ))
    have hcompR :
        φAU.hom (handleAttachCoreGen chart hAttach i) =
        relHMap (stdDiskBdry_subset k) hUB
          ((⟨Set.inclusion Subset.rfl, continuous_inclusion Subset.rfl⟩ : C(B, B)).comp (handleAttachCoreMap chart i))
          (fun a => hAU (handleAttachCoreMap_bdry chart hAttach i a)) k
          ((diskPairHomologyIsoZ k).inv (1 : ℤ)) :=
      ConcreteCategory.congr_hom
        (relHMap_comp_relHomologyMap (stdDiskBdry_subset k) (Set.subset_union_left : A ⊆ B) hUB
          hAU Subset.rfl (handleAttachCoreMap chart i) (handleAttachCoreMap_bdry chart hAttach i) k)
        ((diskPairHomologyIsoZ k).inv (1 : ℤ))
    rw [hcompL, hcompR]
    have hHpair_mem : ∀ p : unitInterval × stdDisk k,
        (((3 / 4 : ℝ) + (1 / 4 : ℝ) * (p.1 : ℝ)) • p.2.1, (0 : EucN m)) ∈ handleBox k m := fun p => by
      refine ⟨?_, Metric.mem_closedBall_self zero_le_one⟩
      change _ ∈ Metric.closedBall (0 : EucN k) 1
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [p.1.2.1])]
      have hu : ‖p.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
      nlinarith [p.1.2.1, p.1.2.2, norm_nonneg p.2.1]
    let Hpair : C(unitInterval × stdDisk k, B) :=
      ⟨fun p => ⟨((chart i).symm ⟨(((3 / 4 : ℝ) + (1 / 4 : ℝ) * (p.1 : ℝ)) • p.2.1, 0), hHpair_mem p⟩).1,
          Or.inr (mem_iUnion.mpr ⟨i, ((chart i).symm _).2⟩)⟩,
        (continuous_subtype_val.comp ((chart i).symm.continuous.comp
          ((((continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).smul
            (continuous_subtype_val.comp continuous_snd)).prodMk continuous_const).subtype_mk _))).subtype_mk _⟩
    let fL : C(stdDisk k, B) :=
      (⟨Set.inclusion ((hHint_sub i).trans Set.sdiff_subset),
        continuous_inclusion ((hHint_sub i).trans Set.sdiff_subset)⟩ : C(H_int i, B)).comp (coreIntMap i)
    let fR : C(stdDisk k, B) :=
      (⟨Set.inclusion Subset.rfl, continuous_inclusion Subset.rfl⟩ : C(B, B)).comp (handleAttachCoreMap chart i)
    have hfLA : ∀ a : stdDiskBdry k, (fL ⟨a.1, stdDiskBdry_subset k a.2⟩).1 ∈ U := fun a =>
      Set.sdiff_subset (Set.inter_subset_left (hcoreIntMapA i a))
    have hfRA : ∀ a : stdDiskBdry k, (fR ⟨a.1, stdDiskBdry_subset k a.2⟩).1 ∈ U := fun a =>
      hAU (handleAttachCoreMap_bdry chart hAttach i a)
    have hHom := relHMap_eq_of_pairHomotopy (stdDiskBdry_subset k) hUB (f := fL) (g := fR)
      hfLA hfRA Hpair
      (fun u => Subtype.ext (by
        dsimp only [Hpair, fL, coreIntMap, coreIntStd, eInt, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        congr 2; apply Subtype.ext; ext1
        · change ((3 / 4 : ℝ) + (1 / 4 : ℝ) * 0) • u.1 = (3 / 4 : ℝ) • u.1; norm_num
        · rfl))
      (fun u => Subtype.ext (by
        dsimp only [Hpair, fR, handleAttachCoreMap, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        congr 2; apply Subtype.ext; ext1
        · change ((3 / 4 : ℝ) + (1 / 4 : ℝ) * 1) • u.1 = u.1; norm_num
        · rfl))
      (fun t a => by
        dsimp only [Hpair, ContinuousMap.coe_mk]
        refine Or.inr (mem_iUnion.mpr ⟨i, ((chart i).symm _).2, ?_⟩)
        change (1 / 2 : ℝ) ≤ ‖(chart i ((chart i).symm ⟨(((3 / 4 : ℝ) + (1 / 4 : ℝ) * (t : ℝ)) • a.1, 0),
          hHpair_mem (t, ⟨a.1, stdDiskBdry_subset k a.2⟩)⟩)).1.1‖
        rw [(chart i).apply_symm_apply]
        have ha : ‖a.1‖ = 1 := by simpa only [stdDiskBdry, Metric.mem_sphere, dist_zero_right] using a.2
        change (1 / 2 : ℝ) ≤ ‖((3 / 4 : ℝ) + (1 / 4 : ℝ) * (t : ℝ)) • a.1‖
        rw [norm_smul, Real.norm_of_nonneg (by linarith [t.2.1]), ha, mul_one]
        linarith [t.2.1])
      k
    exact ConcreteCategory.congr_hom hHom ((diskPairHomologyIsoZ k).inv (1 : ℤ))

/-- Homeomorphism `ModelH2 ≃ₜ handleBox 2 3` from `modelH2ToDiskCap`, matching `ModelA2` with `stdDiskBdry 2 × stdDisk 3`. -/
def modelH2HomeoHandleBox {r : ℝ} (hr0 : 0 < r) : ModelH2 ≃ₜ handleBox 2 3 :=
  (modelH2ToDiskCap hr0).trans (Homeomorph.Set.prod (stdDisk 2) (stdDisk 3)).symm

lemma modelH2HomeoHandleBox_mem_ModelA2 {r : ℝ} (hr0 : 0 < r) (q : ModelH2) :
    q.1 ∈ ModelA2 ↔ (modelH2HomeoHandleBox hr0 q).1.1 ∈ stdDiskBdry 2 :=
  (modelH2ToDiskCap_mem_ModelA2 hr0 q).symm

/-- Homeomorphism `ModelH3 ≃ₜ handleBox 3 2` from `modelH3ToDiskCap`, matching `ModelAttach3` with `stdDiskBdry 3 × stdDisk 2`. -/
def modelH3HomeoHandleBox {r : ℝ} (hr0 : 0 < r) : ModelH3 ≃ₜ handleBox 3 2 :=
  (modelH3ToDiskCap hr0).trans (Homeomorph.Set.prod (stdDisk 3) (stdDisk 2)).symm

lemma modelH3HomeoHandleBox_mem_ModelAttach3 {r : ℝ} (hr0 : 0 < r) (q : ModelH3) :
    q.1 ∈ ModelAttach3 ↔ (modelH3HomeoHandleBox hr0 q).1.1 ∈ stdDiskBdry 3 :=
  (modelH3ToDiskCap_mem_ModelAttach3 hr0 q).symm

end GenericHandleAttachmentHomology

/-! ## Part 3 — Shifted-Radius Whole-Handle Window Filtration on `CappedCylinder U` -/

section Regular23WindowFiltration

open Poincare4DModern.Algebra

/-- Finite sigma index of all slab generators within distance `≤ R` of slab `n`. -/
abbrev WindowIdx (a : ℕ → ℕ) (n R : ℕ) : Type :=
  Σ m : Finset.Icc (n - R) (n + R), Fin (a m.1)

lemma mem_Icc_iff_abs_sub_le (n R m : ℕ) :
    m ∈ Finset.Icc (n - R) (n + R) ↔ |(m : ℤ) - (n : ℤ)| ≤ (R : ℤ) := by
  simp only [Finset.mem_Icc, abs_le]
  omega

/-- Canonical additive equivalence `supportedWithinSubgroup a n R ≃+ (WindowIdx a n R → ℤ)`! -/
def windowIdxEquivSupported (a : ℕ → ℕ) (n R : ℕ) :
    supportedWithinSubgroup a n R ≃+ (WindowIdx a n R → ℤ) where
  toFun z i := z.1 i.1.1 i.2
  invFun f := ⟨∑ i : WindowIdx a n R, f i • slabGen a i.1.1 i.2, fun m hm => by
    have hm_not : m ∉ Finset.Icc (n - R) (n + R) := by
      rw [mem_Icc_iff_abs_sub_le]; omega
    ext j
    change (∑ i : WindowIdx a n R, f i • slabGen a i.1.1 i.2) m j = 0
    have hev : (∑ i : WindowIdx a n R, f i • slabGen a i.1.1 i.2) m =
        ∑ i : WindowIdx a n R, (f i • slabGen a i.1.1 i.2) m :=
      map_sum (DirectSum.component ℤ (ℕ) (fun k => Fin (a k) → ℤ) m) _ _
    rw [hev, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : i.1.1 ≠ m := fun h => hm_not (h ▸ i.1.2)
    have h0 : (slabGen a i.1.1 i.2) m = 0 := by
      unfold slabGen
      exact DirectSum.of_eq_of_ne (β := fun k => Fin (a k) → ℤ) i.1.1 m _ hne.symm
    change (f i • (slabGen a i.1.1 i.2) m) j = 0
    rw [h0, smul_zero]; rfl⟩
  map_add' z₁ z₂ := by ext i; rfl
  left_inv z := by
    apply Subtype.ext
    ext m j
    have hev : (∑ i : WindowIdx a n R, z.1 i.1.1 i.2 • slabGen a i.1.1 i.2) m =
        ∑ i : WindowIdx a n R, (z.1 i.1.1 i.2 • slabGen a i.1.1 i.2) m :=
      map_sum (DirectSum.component ℤ (ℕ) (fun k => Fin (a k) → ℤ) m) _ _
    rw [hev, Finset.sum_apply]
    by_cases hm : m ∈ Finset.Icc (n - R) (n + R)
    · let i₀ : WindowIdx a n R := ⟨⟨m, hm⟩, j⟩
      rw [Finset.sum_eq_single i₀]
      · change (z.1 m j • (slabGen a m j) m) j = z.1 m j
        simp [slabGen, DirectSum.of_eq_same, Pi.single_eq_same]
      · intro i _ hne
        rcases i with ⟨⟨im, him⟩, ij⟩
        by_cases hmi : im = m
        · subst hmi
          have hji : ij ≠ j := fun h => hne (by subst h; rfl)
          change (z.1 im ij • (slabGen a im ij) im) j = 0
          simp [slabGen, DirectSum.of_eq_same, Pi.single_eq_of_ne hji.symm]
        · have h0 : (slabGen a im ij) m = 0 :=
            DirectSum.of_eq_of_ne (β := fun k => Fin (a k) → ℤ) im m _ (Ne.symm hmi)
          change (z.1 im ij • (slabGen a im ij) m) j = 0
          rw [h0, smul_zero]; rfl
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · have hgt : (R : ℤ) < |(m : ℤ) - (n : ℤ)| := by
        rw [mem_Icc_iff_abs_sub_le] at hm; omega
      have hz0 : z.1 m = 0 := z.2 m hgt
      rw [hz0]; change _ = (0 : ℤ)
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : i.1.1 ≠ m := fun h => hm (h ▸ i.1.2)
      have h0 : (slabGen a i.1.1 i.2) m = 0 :=
        DirectSum.of_eq_of_ne (β := fun k => Fin (a k) → ℤ) i.1.1 m _ hne.symm
      change (z.1 i.1.1 i.2 • (slabGen a i.1.1 i.2) m) j = 0
      rw [h0, smul_zero]; rfl
  right_inv f := by
    ext i
    change (∑ k : WindowIdx a n R, f k • slabGen a k.1.1 k.2) i.1.1 i.2 = f i
    have hev : (∑ k : WindowIdx a n R, f k • slabGen a k.1.1 k.2) i.1.1 =
        ∑ k : WindowIdx a n R, (f k • slabGen a k.1.1 k.2) i.1.1 :=
      map_sum (DirectSum.component ℤ (ℕ) (fun k => Fin (a k) → ℤ) i.1.1) _ _
    rw [hev, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · change (f i • (slabGen a i.1.1 i.2) i.1.1) i.2 = f i
      simp [slabGen, DirectSum.of_eq_same, Pi.single_eq_same]
    · intro k _ hne
      by_cases hkm : k.1.1 = i.1.1
      · rcases k with ⟨⟨km, hkm'⟩, kj⟩
        rcases i with ⟨⟨im, him'⟩, ij⟩
        dsimp only at hkm ⊢
        subst hkm
        have hkj : kj ≠ ij := fun h => hne (by subst h; rfl)
        change (f ⟨⟨km, hkm'⟩, kj⟩ • (slabGen a km kj) km) ij = 0
        simp [slabGen, DirectSum.of_eq_same, Pi.single_eq_of_ne hkj.symm]
      · have h0 : (slabGen a k.1.1 k.2) i.1.1 = 0 :=
          DirectSum.of_eq_of_ne (β := fun r => Fin (a r) → ℤ) k.1.1 i.1.1 _ (Ne.symm hkm)
        change (f k • (slabGen a k.1.1 k.2) i.1.1) i.2 = 0
        rw [h0, smul_zero]; rfl
    · intro h; exact absurd (Finset.mem_univ i) h

/-- **Slab-Control Data for a 5D Regular 2/3-Handle Cobordism on `CappedCylinder U`**:
Packages ONLY the uniform slab-radius bound `K : ℕ` on the 5 geometric pieces of `R`
(`collarLo`, `H2`, `C.collar`, `H3`, `collarHi`) relative to `Wctrl.r : CappedCylinder U → HalfLine`
and the bottom boundary identification `collarLoHomeo.symm (x, 0) = cappedBottom U x`. -/
structure Regular23SlabControl5D
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
    {M_mid M₁ : Type}
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    {c₂ c₃ : ℕ → ℕ}
    (R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁
      (Σ n : ℕ, Fin (c₂ n)) (Σ m : ℕ, Fin (c₃ m))) where
  K : ℕ
  bot_eq : ∀ x : P, (R.lo.collarLoHomeo.symm (x, ⟨0, le_rfl, by norm_num⟩)).1.1 = cappedBottom U x
  collarLo_ctrl : ∀ (x : P) (t : Set.Icc (0 : ℝ) (1 / 3)),
    |(Wctrl.r (R.lo.collarLoHomeo.symm (x, t)).1.1).1 - (Wctrl.r (cappedBottom U x)).1| ≤ (K : ℝ)
  h2_ctrl : ∀ (i : Σ n : ℕ, Fin (c₂ n)) (q : ModelH2),
    |(Wctrl.r ((R.lo.h2Chart i).symm q).1.1).1 - (i.1 : ℝ)| ≤ (K : ℝ)
  collarMid_ctrl : ∀ (m : M_mid) (t : unitInterval),
    |(Wctrl.r (R.C.collarHomeo.symm (m, t)).1).1 - (Wctrl.r (R.lo.topEmb m).1).1| ≤ (K : ℝ)
  h3_ctrl : ∀ (j : Σ m : ℕ, Fin (c₃ m)) (q : ModelH3),
    |(Wctrl.r ((R.hi.h3Chart j).symm q).1.1).1 - (j.1 : ℝ)| ≤ (K : ℝ)
  collarHi_ctrl : ∀ (m₁ : M₁) (s : unitInterval),
    |(Wctrl.r (R.hi.collarHiHomeo.symm (m₁, s)).1.1).1 -
      (Wctrl.r (R.hi.collarHiHomeo.symm (m₁, 0)).1.1).1| ≤ (K : ℝ)

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius} {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ}
  {M_mid M₁ : Type}
  [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
  {c₂ c₃ : ℕ → ℕ}
  {R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁
    (Σ n : ℕ, Fin (c₂ n)) (Σ m : ℕ, Fin (c₃ m))}

/-- Bottom-boundary slab window `{x : P | |(Wctrl.r (cappedBottom U x)).1 - n| ≤ rad + 5 * K}`. -/
def reg23Ibot (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ) : Set P :=
  {x : P | |(Wctrl.r (cappedBottom U x)).1 - (n : ℝ)| ≤ ((rad + 5 * ctrl.K : ℕ) : ℝ)}

/-- Stage `0 = 1 = 2`: lower collar restricted to `reg23Ibot`. -/
def reg23A0 (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ) : Set (CappedCylinder U) :=
  (Subtype.val : R.C.lower → CappedCylinder U) ''
    ((Subtype.val : R.lo.collarLo → R.C.lower) ''
      (R.lo.collarLoHomeo.symm '' (reg23Ibot ctrl n rad ×ˢ Set.univ)))

/-- Closed 2-handle image in `CappedCylinder U`. -/
def reg23H2Set (R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁
    (Σ n : ℕ, Fin (c₂ n)) (Σ m : ℕ, Fin (c₃ m))) (i : Σ n : ℕ, Fin (c₂ n)) : Set (CappedCylinder U) :=
  (Subtype.val : R.C.lower → CappedCylinder U) '' R.lo.H2 i

/-- Closed 3-handle image in `CappedCylinder U`. -/
def reg23H3Set (R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁
    (Σ n : ℕ, Fin (c₂ n)) (Σ m : ℕ, Fin (c₃ m))) (j : Σ m : ℕ, Fin (c₃ m)) : Set (CappedCylinder U) :=
  (Subtype.val : R.C.upper → CappedCylinder U) '' R.hi.H3 j

/-- Bare stage `3`: `A₀ ∪ ⋃_{i ∈ I₂(n, rad)} H2 i`. -/
def reg23A3Bare (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ) : Set (CappedCylinder U) :=
  reg23A0 ctrl n rad ∪ ⋃ i : WindowIdx c₂ n (rad + 3 * ctrl.K), reg23H2Set R ⟨i.1.1, i.2⟩

/-- Middle collar extension over `reg23A3Bare`. -/
def reg23A3Collar (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ) : Set (CappedCylinder U) :=
  (Subtype.val : R.C.collar → CappedCylinder U) ''
    (R.C.collarHomeo.symm '' ({m : M_mid | (R.lo.topEmb m).1 ∈ reg23A3Bare ctrl n rad} ×ˢ Set.univ))

/-- Stage `3`: `reg23A3Bare ∪ reg23A3Collar`. -/
def reg23A3 (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ) : Set (CappedCylinder U) :=
  reg23A3Bare ctrl n rad ∪ reg23A3Collar ctrl n rad

/-- Bare stage `4`: `reg23A3 ∪ ⋃_{j ∈ J₃(n, rad)} H3 j`. -/
def reg23A4Bare (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ) : Set (CappedCylinder U) :=
  reg23A3 ctrl n rad ∪ ⋃ j : WindowIdx c₃ n rad, reg23H3Set R ⟨j.1.1, j.2⟩

/-- Upper collar extension over `reg23A4Bare`. -/
def reg23A4Collar (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ) : Set (CappedCylinder U) :=
  (Subtype.val : R.C.upper → CappedCylinder U) ''
    ((Subtype.val : R.hi.collarHi → R.C.upper) ''
      (R.hi.collarHiHomeo.symm ''
        ({m₁ : M₁ | (R.hi.collarHiHomeo.symm (m₁, 0)).1.1 ∈ reg23A4Bare ctrl n rad} ×ˢ Set.univ)))

/-- Stage `4 = 5 = 6`: `reg23A4Bare ∪ reg23A4Collar`. -/
def reg23A4 (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ) : Set (CappedCylinder U) :=
  reg23A4Bare ctrl n rad ∪ reg23A4Collar ctrl n rad

private lemma isClosed_reg23Ibot (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ) :
    IsClosed (reg23Ibot ctrl n rad) :=
  isClosed_le ((continuous_subtype_val.comp (Wctrl.continuous_r.comp (cappedBottom U).continuous)).sub
    continuous_const).abs continuous_const

private lemma isClosed_reg23A0 (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ) :
    IsClosed (reg23A0 ctrl n rad) :=
  R.C.isClosed_lower.isClosedEmbedding_subtypeVal.isClosedMap _ <|
    R.lo.isClosed_collarLo.isClosedEmbedding_subtypeVal.isClosedMap _ <|
      R.lo.collarLoHomeo.symm.isClosedMap _ <|
        (isClosed_reg23Ibot ctrl n rad).prod isClosed_univ

private lemma isClosed_reg23H2Set (i : Σ n : ℕ, Fin (c₂ n)) :
    IsClosed (reg23H2Set R i) :=
  R.C.isClosed_lower.isClosedEmbedding_subtypeVal.isClosedMap _ (R.lo.isClosed_H2 i)

private lemma isClosed_reg23H3Set (j : Σ m : ℕ, Fin (c₃ m)) :
    IsClosed (reg23H3Set R j) :=
  R.C.isClosed_upper.isClosedEmbedding_subtypeVal.isClosedMap _ (R.hi.isClosed_H3 j)

private lemma isClosed_reg23A3Bare (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ) :
    IsClosed (reg23A3Bare ctrl n rad) :=
  (isClosed_reg23A0 ctrl n rad).union (isClosed_iUnion_of_finite fun i => isClosed_reg23H2Set ⟨i.1.1, i.2⟩)

private lemma isClosed_reg23A3Collar (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ) :
    IsClosed (reg23A3Collar ctrl n rad) :=
  R.C.isClosed_collar.isClosedEmbedding_subtypeVal.isClosedMap _ <|
    R.C.collarHomeo.symm.isClosedMap _ <|
      ((isClosed_reg23A3Bare ctrl n rad).preimage
        (continuous_subtype_val.comp R.lo.continuous_topEmb)).prod isClosed_univ

private lemma isClosed_reg23A3 (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ) :
    IsClosed (reg23A3 ctrl n rad) :=
  (isClosed_reg23A3Bare ctrl n rad).union (isClosed_reg23A3Collar ctrl n rad)

private lemma isClosed_reg23A4Bare (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ) :
    IsClosed (reg23A4Bare ctrl n rad) :=
  (isClosed_reg23A3 ctrl n rad).union (isClosed_iUnion_of_finite fun j => isClosed_reg23H3Set ⟨j.1.1, j.2⟩)

private lemma isClosed_reg23A4Collar (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ) :
    IsClosed (reg23A4Collar ctrl n rad) := by
  refine R.C.isClosed_upper.isClosedEmbedding_subtypeVal.isClosedMap _ <|
    R.hi.isClosed_collarHi.isClosedEmbedding_subtypeVal.isClosedMap _ <|
      R.hi.collarHiHomeo.symm.isClosedMap _ <|
        IsClosed.prod ?_ isClosed_univ
  have hcont : Continuous (fun m₁ : M₁ => (R.hi.collarHiHomeo.symm (m₁, 0)).1.1) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp
      (R.hi.collarHiHomeo.symm.continuous.comp (continuous_id.prodMk continuous_const)))
  exact (isClosed_reg23A4Bare ctrl n rad).preimage hcont

private lemma reg23Ibot_mono (ctrl : Regular23SlabControl5D Wctrl R) {n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    reg23Ibot ctrl n r₁ ⊆ reg23Ibot ctrl n r₂ := fun x hx => by
  change |(Wctrl.r (cappedBottom U x)).1 - (n : ℝ)| ≤ ((r₂ + 5 * ctrl.K : ℕ) : ℝ)
  change |(Wctrl.r (cappedBottom U x)).1 - (n : ℝ)| ≤ ((r₁ + 5 * ctrl.K : ℕ) : ℝ) at hx
  exact hx.trans (Nat.cast_le.mpr (by omega))

private lemma reg23A0_mono (ctrl : Regular23SlabControl5D Wctrl R) {n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    reg23A0 ctrl n r₁ ⊆ reg23A0 ctrl n r₂ :=
  Set.image_mono <| Set.image_mono <| Set.image_mono <| Set.prod_mono (reg23Ibot_mono ctrl hr) Subset.rfl

private lemma reg23A3Bare_mono (ctrl : Regular23SlabControl5D Wctrl R) {n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    reg23A3Bare ctrl n r₁ ⊆ reg23A3Bare ctrl n r₂ := by
  refine Set.union_subset_union (reg23A0_mono ctrl hr) ?_
  intro w hw
  rcases mem_iUnion.mp hw with ⟨i, hi⟩
  have hmem : i.1.1 ∈ Finset.Icc (n - (r₂ + 3 * ctrl.K)) (n + (r₂ + 3 * ctrl.K)) := by
    have h1 := Finset.mem_Icc.mp i.1.2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  exact mem_iUnion.mpr ⟨⟨⟨i.1.1, hmem⟩, i.2⟩, hi⟩

private lemma reg23A3_mono (ctrl : Regular23SlabControl5D Wctrl R) {n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    reg23A3 ctrl n r₁ ⊆ reg23A3 ctrl n r₂ :=
  Set.union_subset_union (reg23A3Bare_mono ctrl hr) <|
    Set.image_mono <| Set.image_mono <| Set.prod_mono (fun _ hm => reg23A3Bare_mono ctrl hr hm) Subset.rfl

private lemma reg23A4Bare_mono (ctrl : Regular23SlabControl5D Wctrl R) {n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    reg23A4Bare ctrl n r₁ ⊆ reg23A4Bare ctrl n r₂ := by
  refine Set.union_subset_union (reg23A3_mono ctrl hr) ?_
  intro w hw
  rcases mem_iUnion.mp hw with ⟨j, hj⟩
  have hmem : j.1.1 ∈ Finset.Icc (n - r₂) (n + r₂) := by
    have h1 := Finset.mem_Icc.mp j.1.2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  exact mem_iUnion.mpr ⟨⟨⟨j.1.1, hmem⟩, j.2⟩, hj⟩

private lemma reg23A4_mono (ctrl : Regular23SlabControl5D Wctrl R) {n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    reg23A4 ctrl n r₁ ⊆ reg23A4 ctrl n r₂ :=
  Set.union_subset_union (reg23A4Bare_mono ctrl hr) <|
    Set.image_mono <| Set.image_mono <| Set.image_mono <|
      Set.prod_mono (fun _ hm => reg23A4Bare_mono ctrl hr hm) Subset.rfl

/-- **Shifted-Radius Whole-Handle 6-Stage Filtration `reg23WindowFiltration ctrl n rad`**:
`stage 0 = stage 1 = stage 2 = reg23A0`, `stage 3 = reg23A3`, `stage 4 = stage 5 = stage 6 = reg23A4`! -/
def reg23WindowFiltration (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ) :
    HandleFiltration5D (CappedCylinder U) where
  stage i :=
    if i.1 ≤ 2 then reg23A0 ctrl n rad
    else if i.1 = 3 then reg23A3 ctrl n rad
    else reg23A4 ctrl n rad
  mono i j hij := by
    have hle : i.1 ≤ j.1 := Fin.le_iff_val_le_val.mp hij
    by_cases hi2 : i.1 ≤ 2
    · rw [ite_eq_left hi2]
      by_cases hj2 : j.1 ≤ 2
      · rw [ite_eq_left hj2]
      · rw [ite_eq_right hj2]
        by_cases hj3 : j.1 = 3
        · rw [ite_eq_left hj3]
          exact Set.subset_union_left.trans Set.subset_union_left
        · rw [ite_eq_right hj3]
          exact Set.subset_union_left.trans (Set.subset_union_left.trans
            (Set.subset_union_left.trans Set.subset_union_left))
    · rw [ite_eq_right hi2]
      have hj2 : ¬ j.1 ≤ 2 := by omega
      rw [ite_eq_right hj2]
      by_cases hi3 : i.1 = 3
      · rw [ite_eq_left hi3]
        by_cases hj3 : j.1 = 3
        · rw [ite_eq_left hj3]
        · rw [ite_eq_right hj3]
          exact Set.subset_union_left.trans Set.subset_union_left
      · rw [ite_eq_right hi3]
        have hj3 : j.1 ≠ 3 := by omega
        rw [ite_eq_right hj3]

lemma reg23WindowFiltration_sub (ctrl : Regular23SlabControl5D Wctrl R)
    {n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (i : Fin 7) :
    (reg23WindowFiltration ctrl n r₁).stage i ⊆ (reg23WindowFiltration ctrl n r₂).stage i := by
  dsimp only [reg23WindowFiltration]
  by_cases hi2 : i.1 ≤ 2
  · rw [ite_eq_left hi2, ite_eq_left hi2]; exact reg23A0_mono ctrl hr
  · rw [ite_eq_right hi2, ite_eq_right hi2]
    by_cases hi3 : i.1 = 3
    · rw [ite_eq_left hi3, ite_eq_left hi3]; exact reg23A3_mono ctrl hr
    · rw [ite_eq_right hi3, ite_eq_right hi3]; exact reg23A4_mono ctrl hr

/-- Strong deformation retraction of `reg23A3` onto `reg23A3Bare` fixing `reg23A3Bare` pointwise! -/
private lemma reg23A3_sdr_bare (ctrl : Regular23SlabControl5D Wctrl R) (n rad j : ℕ) :
    IsZero (relHomology (Set.subset_union_left : reg23A3Bare ctrl n rad ⊆ reg23A3 ctrl n rad) j) := by
  classical
  let B := reg23A3 ctrl n rad
  let A := reg23A3Bare ctrl n rad
  let Col := reg23A3Collar ctrl n rad
  have hmul_mem : ∀ (t s : unitInterval), (1 - (t : ℝ)) * (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun t s =>
    ⟨mul_nonneg (sub_nonneg.mpr t.2.2) s.2.1,
      (mul_le_mul (by linarith [t.2.1]) s.2.2 s.2.1 zero_le_one).trans (by norm_num)⟩
  let f : unitInterval × B → CappedCylinder U := fun p =>
    if hC : p.2.1 ∈ R.C.collar then
      let ms := R.C.collarHomeo ⟨p.2.1, hC⟩
      (R.C.collarHomeo.symm (ms.1, ⟨(1 - (p.1 : ℝ)) * (ms.2 : ℝ), hmul_mem p.1 ms.2⟩)).1
    else p.2.1
  have hf_bare : ∀ (t : unitInterval) (b : B), b.1 ∈ A → f (t, b) = b.1 := fun t b hb => by
    unfold f
    by_cases hC : b.1 ∈ R.C.collar
    · rw [dite_eq_left hC]
      have hlo : b.1 ∈ R.C.lower := by
        rcases hb with h0 | h2
        · rcases h0 with ⟨y, _, hval⟩; exact hval ▸ y.2
        · rcases mem_iUnion.mp h2 with ⟨_, y, _, hval⟩; exact hval ▸ y.2
      have hs0 : (R.C.collarHomeo ⟨b.1, hC⟩).2 = 0 := (R.C.inter_lower_collar ⟨b.1, hC⟩).mp hlo
      have hpair : ((R.C.collarHomeo ⟨b.1, hC⟩).1,
          (⟨(1 - (t : ℝ)) * ((R.C.collarHomeo ⟨b.1, hC⟩).2 : ℝ), hmul_mem t _⟩ : unitInterval)) =
          R.C.collarHomeo ⟨b.1, hC⟩ := by
        ext1
        · rfl
        · apply Subtype.ext; rw [hs0]; change (1 - (t : ℝ)) * (0 : ℝ) = 0; ring
      change (R.C.collarHomeo.symm ((R.C.collarHomeo ⟨b.1, hC⟩).1, _)).1 = b.1
      rw [hpair, R.C.collarHomeo.symm_apply_apply]
    · exact dite_eq_right hC
  have hf_col : ∀ (t : unitInterval) (b : B) (hC : b.1 ∈ R.C.collar),
      f (t, b) = (R.C.collarHomeo.symm ((R.C.collarHomeo ⟨b.1, hC⟩).1,
        ⟨(1 - (t : ℝ)) * ((R.C.collarHomeo ⟨b.1, hC⟩).2 : ℝ), hmul_mem t _⟩)).1 :=
    fun t b hC => dite_eq_left hC
  have hf_memB : ∀ p : unitInterval × B, f p ∈ B := fun p => by
    rcases p.2.2 with hA | hCol
    · rw [hf_bare p.1 p.2 hA]; exact Or.inl hA
    · rcases hCol with ⟨y, ⟨⟨m, s⟩, ⟨hm, _⟩, hy⟩, hval⟩
      have hC : p.2.1 ∈ R.C.collar := hval ▸ y.2
      rw [hf_col p.1 p.2 hC]
      have hms : (R.C.collarHomeo ⟨p.2.1, hC⟩).1 = m := by
        have hy' : (⟨p.2.1, hC⟩ : R.C.collar) = R.C.collarHomeo.symm (m, s) := Subtype.ext (hval.symm.trans (congrArg Subtype.val hy.symm))
        rw [hy', R.C.collarHomeo.apply_symm_apply]
      refine Or.inr ⟨R.C.collarHomeo.symm ((R.C.collarHomeo ⟨p.2.1, hC⟩).1,
        ⟨(1 - (p.1 : ℝ)) * ((R.C.collarHomeo ⟨p.2.1, hC⟩).2 : ℝ), hmul_mem p.1 _⟩),
        ⟨((R.C.collarHomeo ⟨p.2.1, hC⟩).1, _), ⟨by rwa [hms], trivial⟩, rfl⟩, rfl⟩
  have hf_cont : Continuous f := by
    let F₁ : Set (unitInterval × B) := {p | p.2.1 ∈ A}
    let F₂ : Set (unitInterval × B) := {p | p.2.1 ∈ Col}
    have hF₁ : IsClosed F₁ := (isClosed_reg23A3Bare ctrl n rad).preimage (continuous_subtype_val.comp continuous_snd)
    have hF₂ : IsClosed F₂ := (isClosed_reg23A3Collar ctrl n rad).preimage (continuous_subtype_val.comp continuous_snd)
    have hcov : F₁ ∪ F₂ = Set.univ := by
      ext p; simp only [Set.mem_union, Set.mem_univ, iff_true, F₁, F₂]; exact p.2.2
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hF₁ hF₂
    · exact (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun p hp => hf_bare p.1 p.2 hp
    · rw [continuousOn_iff_continuous_domRestrict]
      have hCol_sub : ∀ p : F₂, p.1.2.1 ∈ R.C.collar := fun p => by
        rcases p.2 with ⟨y, _, hval⟩; exact hval ▸ y.2
      have hms_cont : Continuous (fun p : F₂ => R.C.collarHomeo ⟨p.1.2.1, hCol_sub p⟩) :=
        R.C.collarHomeo.continuous.comp
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk hCol_sub)
      have hm_cont : Continuous (fun p : F₂ => (R.C.collarHomeo ⟨p.1.2.1, hCol_sub p⟩).1) :=
        continuous_fst.comp hms_cont
      have hs_cont : Continuous (fun p : F₂ => (R.C.collarHomeo ⟨p.1.2.1, hCol_sub p⟩).2) :=
        continuous_snd.comp hms_cont
      have ht_cont : Continuous (fun p : F₂ => (p.1.1 : ℝ)) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      have hnew_s : Continuous (fun p : F₂ =>
          (⟨(1 - (p.1.1 : ℝ)) * ((R.C.collarHomeo ⟨p.1.2.1, hCol_sub p⟩).2 : ℝ),
            hmul_mem p.1.1 (R.C.collarHomeo ⟨p.1.2.1, hCol_sub p⟩).2⟩ : unitInterval)) :=
        ((continuous_const.sub ht_cont).mul (continuous_subtype_val.comp hs_cont)).subtype_mk _
      have hcont2 : Continuous (fun p : F₂ =>
          (R.C.collarHomeo.symm ((R.C.collarHomeo ⟨p.1.2.1, hCol_sub p⟩).1,
            ⟨(1 - (p.1.1 : ℝ)) * ((R.C.collarHomeo ⟨p.1.2.1, hCol_sub p⟩).2 : ℝ),
              hmul_mem p.1.1 (R.C.collarHomeo ⟨p.1.2.1, hCol_sub p⟩).2⟩)).1) :=
        continuous_subtype_val.comp (R.C.collarHomeo.symm.continuous.comp (hm_cont.prodMk hnew_s))
      exact hcont2.congr fun p => (hf_col p.1.1 p.1.2 (hCol_sub p)).symm
  let H : C(unitInterval × B, B) := ⟨fun p => ⟨f p, hf_memB p⟩, hf_cont.subtype_mk hf_memB⟩
  exact isZero_relHomology_of_strongDeformationRetract
    (Set.subset_union_left : A ⊆ B) H
    (fun b => Subtype.ext (by
      change f (0, b) = b.1
      by_cases hC : b.1 ∈ R.C.collar
      · rw [hf_col 0 b hC]
        have hpair : ((R.C.collarHomeo ⟨b.1, hC⟩).1,
            (⟨(1 - ((0 : unitInterval) : ℝ)) * ((R.C.collarHomeo ⟨b.1, hC⟩).2 : ℝ), hmul_mem 0 _⟩ : unitInterval)) =
            R.C.collarHomeo ⟨b.1, hC⟩ := by
          ext1
          · rfl
          · apply Subtype.ext; change (1 - (0 : ℝ)) * _ = _; ring
        rw [hpair, R.C.collarHomeo.symm_apply_apply]
      · exact dite_eq_right hC))
    (fun b => by
      change f (1, b) ∈ A
      rcases b.2 with hA | hCol
      · rw [hf_bare 1 b hA]; exact hA
      · rcases hCol with ⟨y, ⟨⟨m, s⟩, ⟨hm, _⟩, hy⟩, hval⟩
        have hC : b.1 ∈ R.C.collar := hval ▸ y.2
        rw [hf_col 1 b hC]
        have hms : (R.C.collarHomeo ⟨b.1, hC⟩).1 = m := by
          have hy' : (⟨b.1, hC⟩ : R.C.collar) = R.C.collarHomeo.symm (m, s) :=
            Subtype.ext (hval.symm.trans (congrArg Subtype.val hy.symm))
          rw [hy', R.C.collarHomeo.apply_symm_apply]
        have hzero : (⟨(1 - ((1 : unitInterval) : ℝ)) * ((R.C.collarHomeo ⟨b.1, hC⟩).2 : ℝ), hmul_mem 1 _⟩ : unitInterval) = 0 :=
          Subtype.ext (by change (1 - (1 : ℝ)) * _ = 0; ring)
        rw [hms, hzero, ← R.lo_top_eq m]
        exact hm)
    (fun t a => Subtype.ext (hf_bare t ⟨a.1, Or.inl a.2⟩ a.2))
    j

/-- Strong deformation retraction of `reg23A4` onto `reg23A4Bare` fixing `reg23A4Bare` pointwise! -/
private lemma reg23A4_sdr_bare (ctrl : Regular23SlabControl5D Wctrl R) (n rad j : ℕ) :
    IsZero (relHomology (Set.subset_union_left : reg23A4Bare ctrl n rad ⊆ reg23A4 ctrl n rad) j) := by
  classical
  let B := reg23A4 ctrl n rad
  let A := reg23A4Bare ctrl n rad
  let Col := reg23A4Collar ctrl n rad
  have hmul_mem : ∀ (t s : unitInterval), (1 - (t : ℝ)) * (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun t s =>
    ⟨mul_nonneg (sub_nonneg.mpr t.2.2) s.2.1,
      (mul_le_mul (by linarith [t.2.1]) s.2.2 s.2.1 zero_le_one).trans (by norm_num)⟩
  let hiColW : Set (CappedCylinder U) :=
    (Subtype.val : R.C.upper → CappedCylinder U) '' R.hi.collarHi
  let f : unitInterval × B → CappedCylinder U := fun p =>
    if hU : ∃ (hu : p.2.1 ∈ R.C.upper), (⟨p.2.1, hu⟩ : R.C.upper) ∈ R.hi.collarHi then
      let hu := hU.1
      let hc := hU.2
      let ms := R.hi.collarHiHomeo ⟨⟨p.2.1, hu⟩, hc⟩
      (R.hi.collarHiHomeo.symm (ms.1, ⟨(1 - (p.1 : ℝ)) * (ms.2 : ℝ), hmul_mem p.1 ms.2⟩)).1.1
    else p.2.1
  have hf_bare : ∀ (t : unitInterval) (b : B), b.1 ∈ A → f (t, b) = b.1 := fun t b hb => by
    unfold f
    by_cases hU : ∃ (hu : b.1 ∈ R.C.upper), (⟨b.1, hu⟩ : R.C.upper) ∈ R.hi.collarHi
    · rw [dite_eq_left hU]
      rcases hU with ⟨hu, hc⟩
      let ms := R.hi.collarHiHomeo ⟨⟨b.1, hu⟩, hc⟩
      have hs0 : ms.2 = 0 := by
        rcases hb with hA3 | hH3
        · rcases hA3 with hBare | hMid
          · have hlo : b.1 ∈ R.C.lower := by
              rcases hBare with h0 | h2
              · rcases h0 with ⟨y, _, hval⟩; exact hval ▸ y.2
              · rcases mem_iUnion.mp h2 with ⟨_, y, _, hval⟩; exact hval ▸ y.2
            exact False.elim (Set.disjoint_left.mp R.C.disjoint_lower_upper hlo hu)
          · rcases hMid with ⟨y, _, hval⟩
            have hC : b.1 ∈ R.C.collar := hval ▸ y.2
            obtain ⟨huCol, hEq_uCol⟩ := R.U_bot.inter_collar_uCol ⟨b.1, hC⟩ hu
            let m := (R.C.collarHomeo ⟨b.1, hC⟩).1
            have hbot : R.hi.botEmb m = (⟨b.1, hu⟩ : R.C.upper) := by
              rw [R.hi_bot_eq m, ← hEq_uCol, R.U_bot.uColHomeo.symm_apply_apply]
            have hEq_col : R.hi.botEmb m = (R.hi.collarHiHomeo.symm ms).1 := by
              rw [hbot]; simp [ms]
            exact (R.hi_inter_bot_collar m ms.1 ms.2 hEq_col).1
        · rcases mem_iUnion.mp hH3 with ⟨j, y, hyH3, hval⟩
          have hy_eq : (⟨b.1, hu⟩ : R.C.upper) = y := Subtype.ext hval.symm
          have hmem_H3 : (⟨b.1, hu⟩ : R.C.upper) ∈ R.hi.H3 ⟨j.1.1, j.2⟩ := hy_eq ▸ hyH3
          let q := R.hi.h3Chart ⟨j.1.1, j.2⟩ ⟨⟨b.1, hu⟩, hmem_H3⟩
          have hEq_col : (R.hi.collarHiHomeo.symm ms).1 = ((R.hi.h3Chart ⟨j.1.1, j.2⟩).symm q).1 := by
            simp [ms, q]
          exact (R.hi_inter_collar_H3 ⟨j.1.1, j.2⟩ ms.1 ms.2 q hEq_col).2.1
      have hpair : (ms.1, (⟨(1 - (t : ℝ)) * (ms.2 : ℝ), hmul_mem t ms.2⟩ : unitInterval)) = ms := by
        ext1
        · rfl
        · apply Subtype.ext; rw [hs0]; change (1 - (t : ℝ)) * (0 : ℝ) = 0; ring
      change (R.hi.collarHiHomeo.symm (ms.1, ⟨(1 - (t : ℝ)) * (ms.2 : ℝ), hmul_mem t ms.2⟩)).1.1 = b.1
      rw [hpair]; simp [ms]
    · exact dite_eq_right hU
  have hf_col : ∀ (t : unitInterval) (b : B) (hu : b.1 ∈ R.C.upper) (hc : (⟨b.1, hu⟩ : R.C.upper) ∈ R.hi.collarHi),
      f (t, b) = (R.hi.collarHiHomeo.symm ((R.hi.collarHiHomeo ⟨⟨b.1, hu⟩, hc⟩).1,
        ⟨(1 - (t : ℝ)) * ((R.hi.collarHiHomeo ⟨⟨b.1, hu⟩, hc⟩).2 : ℝ), hmul_mem t _⟩)).1.1 :=
    fun t b hu hc => dite_eq_left ⟨hu, hc⟩
  have hf_memB : ∀ p : unitInterval × B, f p ∈ B := fun p => by
    rcases p.2.2 with hA | hCol
    · rw [hf_bare p.1 p.2 hA]; exact Or.inl hA
    · rcases hCol with ⟨y, ⟨z, ⟨⟨m₁, s⟩, ⟨hm₁, _⟩, hz⟩, hy⟩, hval⟩
      have hu : p.2.1 ∈ R.C.upper := hval ▸ y.2
      have hc : (⟨p.2.1, hu⟩ : R.C.upper) ∈ R.hi.collarHi := by
        have : (⟨p.2.1, hu⟩ : R.C.upper) = y := Subtype.ext hval.symm
        rw [this, ← hy]; exact z.2
      rw [hf_col p.1 p.2 hu hc]
      have hms : (R.hi.collarHiHomeo ⟨⟨p.2.1, hu⟩, hc⟩).1 = m₁ := by
        have hz' : (⟨⟨p.2.1, hu⟩, hc⟩ : R.hi.collarHi) = R.hi.collarHiHomeo.symm (m₁, s) := by
          apply Subtype.ext; apply Subtype.ext
          exact hval.symm.trans ((congrArg Subtype.val hy.symm).trans (congrArg (fun a : R.hi.collarHi => a.1.1) hz.symm))
        rw [hz', R.hi.collarHiHomeo.apply_symm_apply]
      let ms := R.hi.collarHiHomeo ⟨⟨p.2.1, hu⟩, hc⟩
      refine Or.inr ⟨(R.hi.collarHiHomeo.symm (ms.1, ⟨(1 - (p.1 : ℝ)) * (ms.2 : ℝ), hmul_mem p.1 ms.2⟩)).1,
        ⟨R.hi.collarHiHomeo.symm (ms.1, ⟨(1 - (p.1 : ℝ)) * (ms.2 : ℝ), hmul_mem p.1 ms.2⟩),
          ⟨(ms.1, _), ⟨by rwa [hms], trivial⟩, rfl⟩, rfl⟩, rfl⟩
  have hf_cont : Continuous f := by
    let F₁ : Set (unitInterval × B) := {p | p.2.1 ∈ A}
    let F₂ : Set (unitInterval × B) := {p | p.2.1 ∈ Col}
    have hF₁ : IsClosed F₁ := (isClosed_reg23A4Bare ctrl n rad).preimage (continuous_subtype_val.comp continuous_snd)
    have hF₂ : IsClosed F₂ := (isClosed_reg23A4Collar ctrl n rad).preimage (continuous_subtype_val.comp continuous_snd)
    have hcov : F₁ ∪ F₂ = Set.univ := by
      ext p; simp only [Set.mem_union, Set.mem_univ, iff_true, F₁, F₂]; exact p.2.2
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hF₁ hF₂
    · exact (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun p hp => hf_bare p.1 p.2 hp
    · rw [continuousOn_iff_continuous_domRestrict]
      have hu_sub : ∀ p : F₂, p.1.2.1 ∈ R.C.upper := fun p => by
        rcases p.2 with ⟨y, _, hval⟩; exact hval ▸ y.2
      have hc_sub : ∀ p : F₂, (⟨p.1.2.1, hu_sub p⟩ : R.C.upper) ∈ R.hi.collarHi := fun p => by
        rcases p.2 with ⟨y, ⟨z, _, hy⟩, hval⟩
        have : (⟨p.1.2.1, hu_sub p⟩ : R.C.upper) = y := Subtype.ext hval.symm
        rw [this, ← hy]; exact z.2
      have hms_cont : Continuous (fun p : F₂ => R.hi.collarHiHomeo ⟨⟨p.1.2.1, hu_sub p⟩, hc_sub p⟩) :=
        R.hi.collarHiHomeo.continuous.comp
          (((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk hu_sub).subtype_mk hc_sub)
      have hm_cont : Continuous (fun p : F₂ => (R.hi.collarHiHomeo ⟨⟨p.1.2.1, hu_sub p⟩, hc_sub p⟩).1) :=
        continuous_fst.comp hms_cont
      have hs_cont : Continuous (fun p : F₂ => (R.hi.collarHiHomeo ⟨⟨p.1.2.1, hu_sub p⟩, hc_sub p⟩).2) :=
        continuous_snd.comp hms_cont
      have ht_cont : Continuous (fun p : F₂ => (p.1.1 : ℝ)) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      have hnew_s : Continuous (fun p : F₂ =>
          (⟨(1 - (p.1.1 : ℝ)) * ((R.hi.collarHiHomeo ⟨⟨p.1.2.1, hu_sub p⟩, hc_sub p⟩).2 : ℝ),
            hmul_mem p.1.1 (R.hi.collarHiHomeo ⟨⟨p.1.2.1, hu_sub p⟩, hc_sub p⟩).2⟩ : unitInterval)) :=
        ((continuous_const.sub ht_cont).mul (continuous_subtype_val.comp hs_cont)).subtype_mk _
      have hcont2 : Continuous (fun p : F₂ =>
          (R.hi.collarHiHomeo.symm ((R.hi.collarHiHomeo ⟨⟨p.1.2.1, hu_sub p⟩, hc_sub p⟩).1,
            ⟨(1 - (p.1.1 : ℝ)) * ((R.hi.collarHiHomeo ⟨⟨p.1.2.1, hu_sub p⟩, hc_sub p⟩).2 : ℝ),
              hmul_mem p.1.1 (R.hi.collarHiHomeo ⟨⟨p.1.2.1, hu_sub p⟩, hc_sub p⟩).2⟩)).1.1) :=
        continuous_subtype_val.comp (continuous_subtype_val.comp
          (R.hi.collarHiHomeo.symm.continuous.comp (hm_cont.prodMk hnew_s)))
      exact hcont2.congr fun p => (hf_col p.1.1 p.1.2 (hu_sub p) (hc_sub p)).symm
  let H : C(unitInterval × B, B) := ⟨fun p => ⟨f p, hf_memB p⟩, hf_cont.subtype_mk hf_memB⟩
  exact isZero_relHomology_of_strongDeformationRetract
    (Set.subset_union_left : A ⊆ B) H
    (fun b => Subtype.ext (by
      change f (0, b) = b.1
      by_cases hU : ∃ (hu : b.1 ∈ R.C.upper), (⟨b.1, hu⟩ : R.C.upper) ∈ R.hi.collarHi
      · rcases hU with ⟨hu, hc⟩
        rw [hf_col 0 b hu hc]
        have hpair : ((R.hi.collarHiHomeo ⟨⟨b.1, hu⟩, hc⟩).1,
            (⟨(1 - ((0 : unitInterval) : ℝ)) * ((R.hi.collarHiHomeo ⟨⟨b.1, hu⟩, hc⟩).2 : ℝ), hmul_mem 0 _⟩ : unitInterval)) =
            R.hi.collarHiHomeo ⟨⟨b.1, hu⟩, hc⟩ := by
          ext1
          · rfl
          · apply Subtype.ext; change (1 - (0 : ℝ)) * _ = _; ring
        rw [hpair, R.hi.collarHiHomeo.symm_apply_apply]
      · exact dite_eq_right hU))
    (fun b => by
      change f (1, b) ∈ A
      rcases b.2 with hA | hCol
      · rw [hf_bare 1 b hA]; exact hA
      · rcases hCol with ⟨y, ⟨z, ⟨⟨m₁, s⟩, ⟨hm₁, _⟩, hz⟩, hy⟩, hval⟩
        have hu : b.1 ∈ R.C.upper := hval ▸ y.2
        have hc : (⟨b.1, hu⟩ : R.C.upper) ∈ R.hi.collarHi := by
          have : (⟨b.1, hu⟩ : R.C.upper) = y := Subtype.ext hval.symm
          rw [this, ← hy]; exact z.2
        rw [hf_col 1 b hu hc]
        have hms : (R.hi.collarHiHomeo ⟨⟨b.1, hu⟩, hc⟩).1 = m₁ := by
          have hz' : (⟨⟨b.1, hu⟩, hc⟩ : R.hi.collarHi) = R.hi.collarHiHomeo.symm (m₁, s) := by
            apply Subtype.ext; apply Subtype.ext
            exact hval.symm.trans ((congrArg Subtype.val hy.symm).trans (congrArg (fun a : R.hi.collarHi => a.1.1) hz.symm))
          rw [hz', R.hi.collarHiHomeo.apply_symm_apply]
        have hzero : (⟨(1 - ((1 : unitInterval) : ℝ)) * ((R.hi.collarHiHomeo ⟨⟨b.1, hu⟩, hc⟩).2 : ℝ), hmul_mem 1 _⟩ : unitInterval) = 0 :=
          Subtype.ext (by change (1 - (1 : ℝ)) * _ = 0; ring)
        rw [hms, hzero]
        exact hm₁)
    (fun t a => Subtype.ext (hf_bare t ⟨a.1, Or.inl a.2⟩ a.2))
    j

/-- Canonical homeomorphism `(Subtype.val '' S : Set X) ≃ₜ S` for any subset `S` of a subspace `A ⊆ X`. -/
private def subtypeImageHomeo {X : Type*} [TopologicalSpace X] {A : Set X} (S : Set A) :
    (Subtype.val '' S : Set X) ≃ₜ S where
  toFun x :=
    ⟨⟨x.1, x.2.choose_spec.2 ▸ x.2.choose.2⟩, by
      have hEq : (⟨x.1, x.2.choose_spec.2 ▸ x.2.choose.2⟩ : A) = x.2.choose :=
        Subtype.ext x.2.choose_spec.2.symm
      rw [hEq]; exact x.2.choose_spec.1⟩
  invFun y := ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  continuous_toFun :=
    ((continuous_subtype_val : Continuous fun x : (Subtype.val '' S : Set X) => x.1).subtype_mk
      (fun x => x.2.choose_spec.2 ▸ x.2.choose.2)).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp (continuous_subtype_val : Continuous fun y : S => y.1)).subtype_mk _

/-- Homeomorphism `reg23H2Set R i ≃ₜ handleBox 2 3` induced by `R.lo.h2Chart i`. -/
def reg23H2BoxChart (R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁
    (Σ n : ℕ, Fin (c₂ n)) (Σ m : ℕ, Fin (c₃ m))) (i : Σ n : ℕ, Fin (c₂ n)) :
    reg23H2Set R i ≃ₜ handleBox 2 3 :=
  ((subtypeImageHomeo (R.lo.H2 i)).trans (R.lo.h2Chart i)).trans (modelH2HomeoHandleBox (R.lo_r₀_pos i))

/-- Homeomorphism `reg23H3Set R j ≃ₜ handleBox 3 2` induced by `R.hi.h3Chart j`. -/
def reg23H3BoxChart (R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁
    (Σ n : ℕ, Fin (c₂ n)) (Σ m : ℕ, Fin (c₃ m))) (j : Σ m : ℕ, Fin (c₃ m)) :
    reg23H3Set R j ≃ₜ handleBox 3 2 :=
  ((subtypeImageHomeo (R.hi.H3 j)).trans (R.hi.h3Chart j)).trans (modelH3HomeoHandleBox (R.hi_r₀_pos j))

/-- Exact attaching locus of every 2-handle `i ∈ I₂(n, rad)` on `reg23A0 ctrl n rad` is `stdDiskBdry 2 × stdDisk 3`! -/
private lemma reg23H2_attach_iff (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ)
    (i : WindowIdx c₂ n (rad + 3 * ctrl.K)) (x : reg23H2Set R ⟨i.1.1, i.2⟩) :
    x.1 ∈ reg23A0 ctrl n rad ↔ (reg23H2BoxChart R ⟨i.1.1, i.2⟩ x).1.1 ∈ stdDiskBdry 2 := by
  let idx : Σ m : ℕ, Fin (c₂ m) := ⟨i.1.1, i.2⟩
  rcases x.2 with ⟨y, hyH2, hval⟩
  let q : ModelH2 := R.lo.h2Chart idx ⟨y, hyH2⟩
  have hchart_eq : reg23H2BoxChart R idx x = modelH2HomeoHandleBox (R.lo_r₀_pos idx) q := by
    dsimp only [reg23H2BoxChart, Homeomorph.trans_apply]
    exact congrArg (modelH2HomeoHandleBox (R.lo_r₀_pos idx))
      (congrArg (R.lo.h2Chart idx) (Subtype.ext (Subtype.ext hval.symm)))
  rw [hchart_eq, ← modelH2HomeoHandleBox_mem_ModelA2 (R.lo_r₀_pos idx) q]
  constructor
  · rintro ⟨y', ⟨z, ⟨⟨p₀, t⟩, ⟨_, _⟩, hz⟩, hy'⟩, hval'⟩
    have hy_eq : y' = y := Subtype.ext (hval'.trans hval.symm)
    have hEq : (R.lo.collarLoHomeo.symm (p₀, t)).1 = ((R.lo.h2Chart idx).symm q).1 := by
      have h1 : (R.lo.collarLoHomeo.symm (p₀, t)).1 = y := by
        rw [hz, hy', hy_eq]
      have h2 : ((R.lo.h2Chart idx).symm q).1 = y := by simp [q]
      exact h1.trans h2.symm
    obtain ⟨hA, _, _⟩ := R.lo_inter_collar_H2 idx p₀ t q hEq
    exact hA
  · intro hA
    let p₀ : P := (R.lo.attach2 idx ⟨q.1, hA⟩).1
    let t0 : Set.Icc (0 : ℝ) (1 / 3) := ⟨1 / 3, by norm_num, le_rfl⟩
    have hEq_lo : ((R.lo.h2Chart idx).symm q).1 = (R.lo.collarLoHomeo.symm (p₀, t0)).1 :=
      R.lo.h2_attach_eq idx ⟨q.1, hA⟩
    have hx_eq : x.1 = (R.lo.collarLoHomeo.symm (p₀, t0)).1.1 := by
      have hy_eq : ((R.lo.h2Chart idx).symm q).1 = y := by simp [q]
      rw [← hval, ← hy_eq, hEq_lo]
    -- Show `p₀ ∈ reg23Ibot ctrl n rad` via `h2_ctrl` + `collarLo_ctrl`!
    have hp₀_mem : p₀ ∈ reg23Ibot ctrl n rad := by
      have h1 := ctrl.h2_ctrl idx q
      have h2 := ctrl.collarLo_ctrl p₀ t0
      have hi_rad : |(idx.1 : ℤ) - (n : ℤ)| ≤ ((rad + 3 * ctrl.K : ℕ) : ℤ) :=
        (mem_Icc_iff_abs_sub_le n (rad + 3 * ctrl.K) idx.1).mp i.1.2
      have hi_real : |(idx.1 : ℝ) - (n : ℝ)| ≤ (rad : ℝ) + 3 * (ctrl.K : ℝ) := by
        have := (Int.cast_le (R := ℝ)).mpr hi_rad
        push_cast at this ⊢; exact this
      have hEq_w : ((R.lo.h2Chart idx).symm q).1.1 = (R.lo.collarLoHomeo.symm (p₀, t0)).1.1 :=
        congrArg Subtype.val hEq_lo
      rw [hEq_w] at h1
      change |(Wctrl.r (cappedBottom U p₀)).1 - (n : ℝ)| ≤ ((rad + 5 * ctrl.K : ℕ) : ℝ)
      push_cast
      rw [abs_le] at h1 h2 hi_real ⊢
      constructor <;> linarith
    exact ⟨(R.lo.collarLoHomeo.symm (p₀, t0)).1,
      ⟨R.lo.collarLoHomeo.symm (p₀, t0), ⟨(p₀, t0), ⟨hp₀_mem, trivial⟩, rfl⟩, rfl⟩, hx_eq.symm⟩

/-- Exact attaching locus of every 3-handle `j ∈ J₃(n, rad)` on `reg23A3 ctrl n rad` is `stdDiskBdry 3 × stdDisk 2`! -/
private lemma reg23H3_attach_iff (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ)
    (j : WindowIdx c₃ n rad) (x : reg23H3Set R ⟨j.1.1, j.2⟩) :
    x.1 ∈ reg23A3 ctrl n rad ↔ (reg23H3BoxChart R ⟨j.1.1, j.2⟩ x).1.1 ∈ stdDiskBdry 3 := by
  let idx : Σ m : ℕ, Fin (c₃ m) := ⟨j.1.1, j.2⟩
  rcases x.2 with ⟨y, hyH3, hval⟩
  let q : ModelH3 := R.hi.h3Chart idx ⟨y, hyH3⟩
  have hchart_eq : reg23H3BoxChart R idx x = modelH3HomeoHandleBox (R.hi_r₀_pos idx) q := by
    dsimp only [reg23H3BoxChart, Homeomorph.trans_apply]
    exact congrArg (modelH3HomeoHandleBox (R.hi_r₀_pos idx))
      (congrArg (R.hi.h3Chart idx) (Subtype.ext (Subtype.ext hval.symm)))
  rw [hchart_eq, ← modelH3HomeoHandleBox_mem_ModelAttach3 (R.hi_r₀_pos idx) q]
  constructor
  · rintro (hBare | hCol)
    · have hlo : x.1 ∈ R.C.lower := by
        rcases hBare with h0 | h2
        · rcases h0 with ⟨z, _, hvalz⟩; exact hvalz ▸ z.2
        · rcases mem_iUnion.mp h2 with ⟨_, z, _, hvalz⟩; exact hvalz ▸ z.2
      exact False.elim (Set.disjoint_left.mp R.C.disjoint_lower_upper hlo (hval ▸ y.2))
    · rcases hCol with ⟨z, _, hvalz⟩
      have hC : x.1 ∈ R.C.collar := hvalz ▸ z.2
      have hu : x.1 ∈ R.C.upper := hval ▸ y.2
      obtain ⟨huCol, hEq_uCol⟩ := R.U_bot.inter_collar_uCol ⟨x.1, hC⟩ hu
      let m := (R.C.collarHomeo ⟨x.1, hC⟩).1
      have hbot : R.hi.botEmb m = y := by
        rw [R.hi_bot_eq m, ← hEq_uCol, R.U_bot.uColHomeo.symm_apply_apply]
        exact Subtype.ext hval.symm
      have hEq : R.hi.botEmb m = ((R.hi.h3Chart idx).symm q).1 := by
        rw [hbot]; simp [q]
      exact (R.hi_inter_bot_H3 idx m q hEq).1
  · intro hA
    let m : M_mid := (R.hi.attach3 idx ⟨q.1, hA⟩).1
    have hEq_hi : R.hi.botEmb m = ((R.hi.h3Chart idx).symm q).1 := R.hi.botEmb_attach3 idx ⟨q.1, hA⟩
    have hx_col : x.1 = (R.C.collarHomeo.symm (m, 1)).1 := by
      have hy_eq : ((R.hi.h3Chart idx).symm q).1 = y := by simp [q]
      rw [← hval, ← hy_eq, ← hEq_hi, R.hi_bot_eq m, R.U_bot.uCol_zero_mem_collar m]
    -- Show `(R.lo.topEmb m).1 ∈ reg23A3Bare ctrl n rad` via `h3_ctrl` + `collarMid_ctrl`!
    have htop_r : |(Wctrl.r (R.lo.topEmb m).1).1 - (n : ℝ)| ≤ (rad : ℝ) + 2 * (ctrl.K : ℝ) := by
      have h1 := ctrl.h3_ctrl idx q
      have h2 := ctrl.collarMid_ctrl m 1
      have hEq_w : ((R.hi.h3Chart idx).symm q).1.1 = (R.C.collarHomeo.symm (m, 1)).1 := by
        rw [← hEq_hi, R.hi_bot_eq m, R.U_bot.uCol_zero_mem_collar m]
      rw [hEq_w] at h1
      have hj_rad : |(idx.1 : ℤ) - (n : ℤ)| ≤ (rad : ℤ) :=
        (mem_Icc_iff_abs_sub_le n rad idx.1).mp j.1.2
      have hj_real : |(idx.1 : ℝ) - (n : ℝ)| ≤ (rad : ℝ) := by
        have := (Int.cast_le (R := ℝ)).mpr hj_rad; push_cast at this ⊢; exact this
      rw [abs_le] at h1 h2 hj_real ⊢
      constructor <;> linarith
    have htop_mem : (R.lo.topEmb m).1 ∈ reg23A3Bare ctrl n rad := by
      have hcov : R.lo.topEmb m ∈ R.lo.collarLo ∪ ⋃ i, R.lo.H2 i := by rw [R.lo.cover_lo]; trivial
      rcases hcov with hcol | hH2
      · let pt := R.lo.collarLoHomeo ⟨R.lo.topEmb m, hcol⟩
        have hEq_t : (R.lo.collarLoHomeo.symm pt).1 = R.lo.topEmb m := by simp [pt]
        have h3 := ctrl.collarLo_ctrl pt.1 pt.2
        rw [hEq_t] at h3
        have hp_mem : pt.1 ∈ reg23Ibot ctrl n rad := by
          change |(Wctrl.r (cappedBottom U pt.1)).1 - (n : ℝ)| ≤ ((rad + 5 * ctrl.K : ℕ) : ℝ)
          push_cast
          rw [abs_le] at htop_r h3 ⊢
          constructor <;> linarith
        exact Or.inl ⟨R.lo.topEmb m, ⟨⟨R.lo.topEmb m, hcol⟩, ⟨pt, ⟨hp_mem, trivial⟩, by simp [pt]⟩, rfl⟩, rfl⟩
      · rcases mem_iUnion.mp hH2 with ⟨i, hiH2⟩
        let q2 := R.lo.h2Chart i ⟨R.lo.topEmb m, hiH2⟩
        have hEq_2 : ((R.lo.h2Chart i).symm q2).1 = R.lo.topEmb m := by simp [q2]
        have h3 := ctrl.h2_ctrl i q2
        rw [hEq_2] at h3
        have hi_mem : i.1 ∈ Finset.Icc (n - (rad + 3 * ctrl.K)) (n + (rad + 3 * ctrl.K)) := by
          rw [mem_Icc_iff_abs_sub_le]
          have hreal : |(i.1 : ℝ) - (n : ℝ)| ≤ ((rad + 3 * ctrl.K : ℕ) : ℝ) := by
            push_cast; rw [abs_le] at htop_r h3 ⊢; constructor <;> linarith
          exact_mod_cast (show ((|(i.1 : ℤ) - (n : ℤ)| : ℤ) : ℝ) ≤ (((rad + 3 * ctrl.K : ℕ) : ℤ) : ℝ) by
            simpa only [Int.cast_abs, Int.cast_sub, Int.cast_natCast] using hreal)
        exact Or.inr (mem_iUnion.mpr ⟨⟨⟨i.1, hi_mem⟩, i.2⟩, ⟨R.lo.topEmb m, hiH2, rfl⟩⟩)
    exact Or.inr ⟨R.C.collarHomeo.symm (m, 1), ⟨(m, 1), ⟨htop_mem, trivial⟩, rfl⟩, hx_col.symm⟩

/-- Handle concentration of `reg23WindowFiltration ctrl n rad` for EVERY `n, rad : ℕ`! -/
theorem reg23WindowFiltration_isHandleConcentrated (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ) :
    (reg23WindowFiltration ctrl n rad).IsHandleConcentrated := by
  intro k j hjk
  fin_cases k
  · -- k = 0: stage 0 = stage 1 = reg23A0
    exact isZero_relHomology_self (reg23A0 ctrl n rad) j
  · -- k = 1: stage 1 = stage 2 = reg23A0
    exact isZero_relHomology_self (reg23A0 ctrl n rad) j
  · -- k = 2: stage 2 = reg23A0 ⊆ reg23A3Bare ⊆ reg23A3 = stage 3
    have hdisj : Pairwise (Disjoint on fun i : WindowIdx c₂ n (rad + 3 * ctrl.K) => reg23H2Set R ⟨i.1.1, i.2⟩) := by
      intro i₁ i₂ hne
      have hne' : (⟨i₁.1.1, i₁.2⟩ : Σ m, Fin (c₂ m)) ≠ ⟨i₂.1.1, i₂.2⟩ := fun h => hne (by
        rcases i₁ with ⟨⟨m₁, hm₁⟩, a₁⟩; rcases i₂ with ⟨⟨m₂, hm₂⟩, a₂⟩
        injection h with hm ha; subst hm; exact Sigma.ext rfl ha)
      exact Set.disjoint_image_of_injective Subtype.val_injective (R.lo.disjoint_H2 hne')
    have hbare := (handleAttach_homology_pack (isClosed_reg23A0 ctrl n rad)
      (fun i : WindowIdx c₂ n (rad + 3 * ctrl.K) => isClosed_reg23H2Set ⟨i.1.1, i.2⟩)
      hdisj (fun i => reg23H2BoxChart R ⟨i.1.1, i.2⟩)
      (reg23H2_attach_iff ctrl n rad)).1 j hjk
    have hiso := isIso_relHomologyMap_of_isZero_upper
      (Set.subset_union_left : reg23A0 ctrl n rad ⊆ reg23A3Bare ctrl n rad)
      (Set.subset_union_left : reg23A3Bare ctrl n rad ⊆ reg23A3 ctrl n rad)
      (reg23A3_sdr_bare ctrl n rad) j
    exact hbare.of_iso (@asIso _ _ _ _ _ hiso).symm
  · -- k = 3: stage 3 = reg23A3 ⊆ reg23A4Bare ⊆ reg23A4 = stage 4
    have hdisj : Pairwise (Disjoint on fun i : WindowIdx c₃ n rad => reg23H3Set R ⟨i.1.1, i.2⟩) := by
      intro i₁ i₂ hne
      have hne' : (⟨i₁.1.1, i₁.2⟩ : Σ m, Fin (c₃ m)) ≠ ⟨i₂.1.1, i₂.2⟩ := fun h => hne (by
        rcases i₁ with ⟨⟨m₁, hm₁⟩, a₁⟩; rcases i₂ with ⟨⟨m₂, hm₂⟩, a₂⟩
        injection h with hm ha; subst hm; exact Sigma.ext rfl ha)
      exact Set.disjoint_image_of_injective Subtype.val_injective (R.hi.disjoint_H3 hne')
    have hbare := (handleAttach_homology_pack (isClosed_reg23A3 ctrl n rad)
      (fun i : WindowIdx c₃ n rad => isClosed_reg23H3Set ⟨i.1.1, i.2⟩)
      hdisj (fun i => reg23H3BoxChart R ⟨i.1.1, i.2⟩)
      (reg23H3_attach_iff ctrl n rad)).1 j hjk
    have hiso := isIso_relHomologyMap_of_isZero_upper
      (Set.subset_union_left : reg23A3 ctrl n rad ⊆ reg23A4Bare ctrl n rad)
      (Set.subset_union_left : reg23A4Bare ctrl n rad ⊆ reg23A4 ctrl n rad)
      (reg23A4_sdr_bare ctrl n rad) j
    exact hbare.of_iso (@asIso _ _ _ _ _ hiso).symm
  · -- k = 4: stage 4 = stage 5 = reg23A4
    exact isZero_relHomology_self (reg23A4 ctrl n rad) j
  · -- k = 5: stage 5 = stage 6 = reg23A4
    exact isZero_relHomology_self (reg23A4 ctrl n rad) j

/-- Canonical 2-handle core generator in `(reg23WindowFiltration ctrl n rad).handleGroup 2`. -/
def reg23CoreGen2 (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ)
    (i : WindowIdx c₂ n (rad + 3 * ctrl.K)) :
    (reg23WindowFiltration ctrl n rad).handleGroup 2 :=
  relHomologyMap
    (Set.subset_union_left : reg23A0 ctrl n rad ⊆ reg23A3Bare ctrl n rad)
    ((reg23WindowFiltration ctrl n rad).mono 2 3 (by decide))
    Subset.rfl Set.subset_union_left 2
    (handleAttachCoreGen (A := reg23A0 ctrl n rad) (H := fun i : WindowIdx c₂ n (rad + 3 * ctrl.K) => reg23H2Set R ⟨i.1.1, i.2⟩)
      (fun i => reg23H2BoxChart R ⟨i.1.1, i.2⟩) (reg23H2_attach_iff ctrl n rad) i)

/-- Canonical 3-handle core generator in `(reg23WindowFiltration ctrl n rad).handleGroup 3`. -/
def reg23CoreGen3 (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ)
    (j : WindowIdx c₃ n rad) :
    (reg23WindowFiltration ctrl n rad).handleGroup 3 :=
  relHomologyMap
    (Set.subset_union_left : reg23A3 ctrl n rad ⊆ reg23A4Bare ctrl n rad)
    ((reg23WindowFiltration ctrl n rad).mono 3 4 (by decide))
    Subset.rfl Set.subset_union_left 3
    (handleAttachCoreGen (A := reg23A3 ctrl n rad) (H := fun j : WindowIdx c₃ n rad => reg23H3Set R ⟨j.1.1, j.2⟩)
      (fun j => reg23H3BoxChart R ⟨j.1.1, j.2⟩) (reg23H3_attach_iff ctrl n rad) j)

/-- Canonical `AddEquiv` identifying `supportedWithinSubgroup c₂ n (rad + 3 * K)` with `handleGroup 2`! -/
def reg23Iso2 (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ) :
    supportedWithinSubgroup c₂ n (rad + 3 * ctrl.K) ≃+
      (reg23WindowFiltration ctrl n rad).handleGroup 2 := by
  have hdisj : Pairwise (Disjoint on fun i : WindowIdx c₂ n (rad + 3 * ctrl.K) => reg23H2Set R ⟨i.1.1, i.2⟩) := by
    intro i₁ i₂ hne
    have hne' : (⟨i₁.1.1, i₁.2⟩ : Σ m, Fin (c₂ m)) ≠ ⟨i₂.1.1, i₂.2⟩ := fun h => hne (by
      rcases i₁ with ⟨⟨m₁, hm₁⟩, a₁⟩; rcases i₂ with ⟨⟨m₂, hm₂⟩, a₂⟩
      injection h with hm ha; subst hm; exact Sigma.ext rfl ha)
    exact Set.disjoint_image_of_injective Subtype.val_injective (R.lo.disjoint_H2 hne')
  let eBare := (handleAttach_homology_pack (isClosed_reg23A0 ctrl n rad)
    (fun i : WindowIdx c₂ n (rad + 3 * ctrl.K) => isClosed_reg23H2Set ⟨i.1.1, i.2⟩)
    hdisj (fun i => reg23H2BoxChart R ⟨i.1.1, i.2⟩)
    (reg23H2_attach_iff ctrl n rad)).2.choose
  have hiso := isIso_relHomologyMap_of_isZero_upper
    (Set.subset_union_left : reg23A0 ctrl n rad ⊆ reg23A3Bare ctrl n rad)
    (Set.subset_union_left : reg23A3Bare ctrl n rad ⊆ reg23A3 ctrl n rad)
    (reg23A3_sdr_bare ctrl n rad) 2
  exact ((windowIdxEquivSupported c₂ n (rad + 3 * ctrl.K)).trans eBare).trans
    (@asIso _ _ _ _ _ hiso).addCommGroupIsoToAddEquiv

lemma reg23Iso2_apply (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ)
    (z : supportedWithinSubgroup c₂ n (rad + 3 * ctrl.K)) :
    reg23Iso2 ctrl n rad z =
      ∑ i : WindowIdx c₂ n (rad + 3 * ctrl.K), z.1 i.1.1 i.2 • reg23CoreGen2 ctrl n rad i := by
  unfold reg23Iso2
  dsimp only [AddEquiv.trans_apply]
  have hdisj : Pairwise (Disjoint on fun i : WindowIdx c₂ n (rad + 3 * ctrl.K) => reg23H2Set R ⟨i.1.1, i.2⟩) := by
    intro i₁ i₂ hne
    have hne' : (⟨i₁.1.1, i₁.2⟩ : Σ m, Fin (c₂ m)) ≠ ⟨i₂.1.1, i₂.2⟩ := fun h => hne (by
      rcases i₁ with ⟨⟨m₁, hm₁⟩, a₁⟩; rcases i₂ with ⟨⟨m₂, hm₂⟩, a₂⟩
      injection h with hm ha; subst hm; exact Sigma.ext rfl ha)
    exact Set.disjoint_image_of_injective Subtype.val_injective (R.lo.disjoint_H2 hne')
  let eBare := (handleAttach_homology_pack (isClosed_reg23A0 ctrl n rad)
    (fun i : WindowIdx c₂ n (rad + 3 * ctrl.K) => isClosed_reg23H2Set ⟨i.1.1, i.2⟩)
    hdisj (fun i => reg23H2BoxChart R ⟨i.1.1, i.2⟩)
    (reg23H2_attach_iff ctrl n rad)).2.choose
  have hspec := (handleAttach_homology_pack (isClosed_reg23A0 ctrl n rad)
    (fun i : WindowIdx c₂ n (rad + 3 * ctrl.K) => isClosed_reg23H2Set ⟨i.1.1, i.2⟩)
    hdisj (fun i => reg23H2BoxChart R ⟨i.1.1, i.2⟩)
    (reg23H2_attach_iff ctrl n rad)).2.choose_spec
  change (relHomologyMap (Set.subset_union_left : reg23A0 ctrl n rad ⊆ reg23A3Bare ctrl n rad)
      ((reg23WindowFiltration ctrl n rad).mono 2 3 (by decide)) Subset.rfl Set.subset_union_left 2).hom
      (eBare (windowIdxEquivSupported c₂ n (rad + 3 * ctrl.K) z)) = _
  rw [hspec, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]; rfl

/-- Canonical `AddEquiv` identifying `supportedWithinSubgroup c₃ n rad` with `handleGroup 3`! -/
def reg23Iso3 (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ) :
    supportedWithinSubgroup c₃ n rad ≃+
      (reg23WindowFiltration ctrl n rad).handleGroup 3 := by
  have hdisj : Pairwise (Disjoint on fun j : WindowIdx c₃ n rad => reg23H3Set R ⟨j.1.1, j.2⟩) := by
    intro i₁ i₂ hne
    have hne' : (⟨i₁.1.1, i₁.2⟩ : Σ m, Fin (c₃ m)) ≠ ⟨i₂.1.1, i₂.2⟩ := fun h => hne (by
      rcases i₁ with ⟨⟨m₁, hm₁⟩, a₁⟩; rcases i₂ with ⟨⟨m₂, hm₂⟩, a₂⟩
      injection h with hm ha; subst hm; exact Sigma.ext rfl ha)
    exact Set.disjoint_image_of_injective Subtype.val_injective (R.hi.disjoint_H3 hne')
  let eBare := (handleAttach_homology_pack (isClosed_reg23A3 ctrl n rad)
    (fun j : WindowIdx c₃ n rad => isClosed_reg23H3Set ⟨j.1.1, j.2⟩)
    hdisj (fun j => reg23H3BoxChart R ⟨j.1.1, j.2⟩)
    (reg23H3_attach_iff ctrl n rad)).2.choose
  have hiso := isIso_relHomologyMap_of_isZero_upper
    (Set.subset_union_left : reg23A3 ctrl n rad ⊆ reg23A4Bare ctrl n rad)
    (Set.subset_union_left : reg23A4Bare ctrl n rad ⊆ reg23A4 ctrl n rad)
    (reg23A4_sdr_bare ctrl n rad) 3
  exact ((windowIdxEquivSupported c₃ n rad).trans eBare).trans
    (@asIso _ _ _ _ _ hiso).addCommGroupIsoToAddEquiv

lemma reg23Iso3_apply (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ)
    (z : supportedWithinSubgroup c₃ n rad) :
    reg23Iso3 ctrl n rad z =
      ∑ j : WindowIdx c₃ n rad, z.1 j.1.1 j.2 • reg23CoreGen3 ctrl n rad j := by
  unfold reg23Iso3
  dsimp only [AddEquiv.trans_apply]
  have hdisj : Pairwise (Disjoint on fun j : WindowIdx c₃ n rad => reg23H3Set R ⟨j.1.1, j.2⟩) := by
    intro i₁ i₂ hne
    have hne' : (⟨i₁.1.1, i₁.2⟩ : Σ m, Fin (c₃ m)) ≠ ⟨i₂.1.1, i₂.2⟩ := fun h => hne (by
      rcases i₁ with ⟨⟨m₁, hm₁⟩, a₁⟩; rcases i₂ with ⟨⟨m₂, hm₂⟩, a₂⟩
      injection h with hm ha; subst hm; exact Sigma.ext rfl ha)
    exact Set.disjoint_image_of_injective Subtype.val_injective (R.hi.disjoint_H3 hne')
  let eBare := (handleAttach_homology_pack (isClosed_reg23A3 ctrl n rad)
    (fun j : WindowIdx c₃ n rad => isClosed_reg23H3Set ⟨j.1.1, j.2⟩)
    hdisj (fun j => reg23H3BoxChart R ⟨j.1.1, j.2⟩)
    (reg23H3_attach_iff ctrl n rad)).2.choose
  have hspec := (handleAttach_homology_pack (isClosed_reg23A3 ctrl n rad)
    (fun j : WindowIdx c₃ n rad => isClosed_reg23H3Set ⟨j.1.1, j.2⟩)
    hdisj (fun j => reg23H3BoxChart R ⟨j.1.1, j.2⟩)
    (reg23H3_attach_iff ctrl n rad)).2.choose_spec
  change (relHomologyMap (Set.subset_union_left : reg23A3 ctrl n rad ⊆ reg23A4Bare ctrl n rad)
      ((reg23WindowFiltration ctrl n rad).mono 3 4 (by decide)) Subset.rfl Set.subset_union_left 3).hom
      (eBare (windowIdxEquivSupported c₃ n rad z)) = _
  rw [hspec, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]; rfl

/-- Explicit 2-handle core disk map into `reg23A3Bare`. -/
private def reg23Core2Map (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ)
    (i : WindowIdx c₂ n (rad + 3 * ctrl.K)) :
    C(stdDisk 2, reg23A3Bare ctrl n rad) :=
  handleAttachCoreMap (A := reg23A0 ctrl n rad)
    (H := fun i : WindowIdx c₂ n (rad + 3 * ctrl.K) => reg23H2Set R ⟨i.1.1, i.2⟩)
    (fun i => reg23H2BoxChart R ⟨i.1.1, i.2⟩) i

private lemma reg23Core2Map_bdry (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ)
    (i : WindowIdx c₂ n (rad + 3 * ctrl.K)) (a : stdDiskBdry 2) :
    (reg23Core2Map ctrl n rad i ⟨a.1, stdDiskBdry_subset 2 a.2⟩).1 ∈ reg23A0 ctrl n rad :=
  handleAttachCoreMap_bdry (A := reg23A0 ctrl n rad)
    (H := fun i : WindowIdx c₂ n (rad + 3 * ctrl.K) => reg23H2Set R ⟨i.1.1, i.2⟩)
    (fun i => reg23H2BoxChart R ⟨i.1.1, i.2⟩) (reg23H2_attach_iff ctrl n rad) i a

/-- Explicit 3-handle core disk map into `reg23A4Bare`. -/
private def reg23Core3Map (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ)
    (j : WindowIdx c₃ n rad) :
    C(stdDisk 3, reg23A4Bare ctrl n rad) :=
  handleAttachCoreMap (A := reg23A3 ctrl n rad)
    (H := fun j : WindowIdx c₃ n rad => reg23H3Set R ⟨j.1.1, j.2⟩)
    (fun j => reg23H3BoxChart R ⟨j.1.1, j.2⟩) j

private lemma reg23Core3Map_bdry (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ)
    (j : WindowIdx c₃ n rad) (a : stdDiskBdry 3) :
    (reg23Core3Map ctrl n rad j ⟨a.1, stdDiskBdry_subset 3 a.2⟩).1 ∈ reg23A3 ctrl n rad :=
  handleAttachCoreMap_bdry (A := reg23A3 ctrl n rad)
    (H := fun j : WindowIdx c₃ n rad => reg23H3Set R ⟨j.1.1, j.2⟩)
    (fun j => reg23H3BoxChart R ⟨j.1.1, j.2⟩) (reg23H3_attach_iff ctrl n rad) j a

private lemma reg23Core2Map_val (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ)
    (i : WindowIdx c₂ n (rad + 3 * ctrl.K)) (u : stdDisk 2) :
    (reg23Core2Map ctrl n rad i u).1 =
      ((reg23H2BoxChart R ⟨i.1.1, i.2⟩).symm ⟨(u.1, 0), u.2, Metric.mem_closedBall_self zero_le_one⟩).1 :=
  rfl

private lemma reg23Core3Map_val (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ)
    (j : WindowIdx c₃ n rad) (u : stdDisk 3) :
    (reg23Core3Map ctrl n rad j u).1 =
      ((reg23H3BoxChart R ⟨j.1.1, j.2⟩).symm ⟨(u.1, 0), u.2, Metric.mem_closedBall_self zero_le_one⟩).1 :=
  rfl

/-- Naturality of `reg23Iso2` under expanding radius `r₁ ≤ r₂`! -/
lemma reg23Iso2_mono (ctrl : Regular23SlabControl5D Wctrl R) {n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (z : supportedWithinSubgroup c₂ n (r₁ + 3 * ctrl.K)) :
    relHomologyMap
      ((reg23WindowFiltration ctrl n r₁).mono 2 3 (by decide))
      ((reg23WindowFiltration ctrl n r₂).mono 2 3 (by decide))
      (reg23WindowFiltration_sub ctrl hr 2)
      (reg23WindowFiltration_sub ctrl hr 3) 2 (reg23Iso2 ctrl n r₁ z) =
    reg23Iso2 ctrl n r₂ ⟨z.1, supportedWithin_mono (by omega) z.2⟩ := by
  rw [reg23Iso2_apply, reg23Iso2_apply]
  change (relHomologyMap _ _ _ _ 2).hom _ = _
  rw [map_sum]
  let emb : WindowIdx c₂ n (r₁ + 3 * ctrl.K) ↪ WindowIdx c₂ n (r₂ + 3 * ctrl.K) :=
    ⟨fun i => ⟨⟨i.1.1, by
        have h1 := Finset.mem_Icc.mp i.1.2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, i.2⟩,
      fun i₁ i₂ h => by
        rcases i₁ with ⟨⟨m₁, _⟩, a₁⟩; rcases i₂ with ⟨⟨m₂, _⟩, a₂⟩
        injection h with hm ha
        have hm' : m₁ = m₂ := congrArg Subtype.val hm
        subst hm'
        exact Sigma.ext rfl ha⟩
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]
    congr 1
    -- Both sides equal `relHMap` of the same core disk embedding into `(reg23A3 ctrl n r₂, reg23A0 ctrl n r₂)`!
    unfold reg23CoreGen2 handleAttachCoreGen
    have hL := relHomologyMap_comp_apply
      (Set.subset_union_left : reg23A0 ctrl n r₁ ⊆ reg23A3Bare ctrl n r₁)
      ((reg23WindowFiltration ctrl n r₁).mono 2 3 (by decide))
      ((reg23WindowFiltration ctrl n r₂).mono 2 3 (by decide))
      Subset.rfl Set.subset_union_left
      (reg23WindowFiltration_sub ctrl hr 2) (reg23WindowFiltration_sub ctrl hr 3) 2
      (relHMap (stdDiskBdry_subset 2) (Set.subset_union_left : reg23A0 ctrl n r₁ ⊆ reg23A3Bare ctrl n r₁)
        (reg23Core2Map ctrl n r₁ i) (reg23Core2Map_bdry ctrl n r₁ i) 2
        ((diskPairHomologyIsoZ 2).inv (1 : ℤ)))
    have h1 := ConcreteCategory.congr_hom
      (relHMap_comp_relHomologyMap (stdDiskBdry_subset 2)
        (Set.subset_union_left : reg23A0 ctrl n r₁ ⊆ reg23A3Bare ctrl n r₁)
        ((reg23WindowFiltration ctrl n r₂).mono 2 3 (by decide))
        (reg23WindowFiltration_sub ctrl hr 2)
        (Set.subset_union_left.trans (reg23WindowFiltration_sub ctrl hr 3))
        (reg23Core2Map ctrl n r₁ i) (reg23Core2Map_bdry ctrl n r₁ i) 2)
      ((diskPairHomologyIsoZ 2).inv (1 : ℤ))
    have h2 := ConcreteCategory.congr_hom
      (relHMap_comp_relHomologyMap (stdDiskBdry_subset 2)
        (Set.subset_union_left : reg23A0 ctrl n r₂ ⊆ reg23A3Bare ctrl n r₂)
        ((reg23WindowFiltration ctrl n r₂).mono 2 3 (by decide))
        Subset.rfl Set.subset_union_left
        (reg23Core2Map ctrl n r₂ (emb i)) (reg23Core2Map_bdry ctrl n r₂ (emb i)) 2)
      ((diskPairHomologyIsoZ 2).inv (1 : ℤ))
    refine h2.trans (Eq.trans ?_ (hL.trans h1).symm)
    have hEqMap :
        (⟨Set.inclusion (Set.subset_union_left : reg23A3Bare ctrl n r₂ ⊆ reg23A3 ctrl n r₂),
            continuous_inclusion _⟩ : C(reg23A3Bare ctrl n r₂, reg23A3 ctrl n r₂)).comp
          (reg23Core2Map ctrl n r₂ (emb i)) =
        (⟨Set.inclusion (Set.subset_union_left.trans (reg23WindowFiltration_sub ctrl hr 3) :
            reg23A3Bare ctrl n r₁ ⊆ reg23A3 ctrl n r₂),
            continuous_inclusion _⟩ : C(reg23A3Bare ctrl n r₁, reg23A3 ctrl n r₂)).comp
          (reg23Core2Map ctrl n r₁ i) :=
      ContinuousMap.ext fun u => Subtype.ext (by
        change (reg23Core2Map ctrl n r₂ (emb i) u).1 = (reg23Core2Map ctrl n r₁ i u).1
        rw [reg23Core2Map_val, reg23Core2Map_val]; rfl)
    refine ConcreteCategory.congr_hom (congrArg (fun φ => SSetPair.homologyMap φ ZAb₀ 2) ?_) _
    exact pairMapToSSetPairHom_congr (stdDiskBdry_subset 2)
      ((reg23WindowFiltration ctrl n r₂).mono 2 3 (by decide)) hEqMap _ _
  · intro i _ hnot
    have hgt : ((r₁ + 3 * ctrl.K : ℕ) : ℤ) < |(i.1.1 : ℤ) - (n : ℤ)| := by
      by_contra hle; push Not at hle
      have hmem : i.1.1 ∈ Finset.Icc (n - (r₁ + 3 * ctrl.K)) (n + (r₁ + 3 * ctrl.K)) :=
        (mem_Icc_iff_abs_sub_le n (r₁ + 3 * ctrl.K) i.1.1).mpr hle
      exact hnot (Finset.mem_map.mpr ⟨⟨⟨i.1.1, hmem⟩, i.2⟩, Finset.mem_univ _, rfl⟩)
    have hz0 : z.1 i.1.1 = 0 := z.2 i.1.1 hgt
    change (z.1 i.1.1 i.2) • _ = 0
    rw [hz0]; simp

set_option maxHeartbeats 400000 in
/-- Naturality of `reg23Iso3` under expanding radius `r₁ ≤ r₂`! -/
lemma reg23Iso3_mono (ctrl : Regular23SlabControl5D Wctrl R) {n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (z : supportedWithinSubgroup c₃ n r₁) :
    relHomologyMap
      ((reg23WindowFiltration ctrl n r₁).mono 3 4 (by decide))
      ((reg23WindowFiltration ctrl n r₂).mono 3 4 (by decide))
      (reg23WindowFiltration_sub ctrl hr 3)
      (reg23WindowFiltration_sub ctrl hr 4) 3 (reg23Iso3 ctrl n r₁ z) =
    reg23Iso3 ctrl n r₂ ⟨z.1, supportedWithin_mono hr z.2⟩ := by
  rw [reg23Iso3_apply, reg23Iso3_apply]
  change (relHomologyMap _ _ _ _ 3).hom _ = _
  rw [map_sum]
  let emb : WindowIdx c₃ n r₁ ↪ WindowIdx c₃ n r₂ :=
    ⟨fun j => ⟨⟨j.1.1, by
        have h1 := Finset.mem_Icc.mp j.1.2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, j.2⟩,
      fun i₁ i₂ h => by
        rcases i₁ with ⟨⟨m₁, _⟩, a₁⟩; rcases i₂ with ⟨⟨m₂, _⟩, a₂⟩
        injection h with hm ha
        have hm' : m₁ = m₂ := congrArg Subtype.val hm
        subst hm'
        exact Sigma.ext rfl ha⟩
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul]
    congr 1
    unfold reg23CoreGen3 handleAttachCoreGen
    have hL := relHomologyMap_comp_apply
      (Set.subset_union_left : reg23A3 ctrl n r₁ ⊆ reg23A4Bare ctrl n r₁)
      ((reg23WindowFiltration ctrl n r₁).mono 3 4 (by decide))
      ((reg23WindowFiltration ctrl n r₂).mono 3 4 (by decide))
      Subset.rfl Set.subset_union_left
      (reg23WindowFiltration_sub ctrl hr 3) (reg23WindowFiltration_sub ctrl hr 4) 3
      (relHMap (stdDiskBdry_subset 3) (Set.subset_union_left : reg23A3 ctrl n r₁ ⊆ reg23A4Bare ctrl n r₁)
        (reg23Core3Map ctrl n r₁ j) (reg23Core3Map_bdry ctrl n r₁ j) 3
        ((diskPairHomologyIsoZ 3).inv (1 : ℤ)))
    have h1 := ConcreteCategory.congr_hom
      (relHMap_comp_relHomologyMap (stdDiskBdry_subset 3)
        (Set.subset_union_left : reg23A3 ctrl n r₁ ⊆ reg23A4Bare ctrl n r₁)
        ((reg23WindowFiltration ctrl n r₂).mono 3 4 (by decide))
        (reg23WindowFiltration_sub ctrl hr 3)
        (Set.subset_union_left.trans (reg23WindowFiltration_sub ctrl hr 4))
        (reg23Core3Map ctrl n r₁ j) (reg23Core3Map_bdry ctrl n r₁ j) 3)
      ((diskPairHomologyIsoZ 3).inv (1 : ℤ))
    have h2 := ConcreteCategory.congr_hom
      (relHMap_comp_relHomologyMap (stdDiskBdry_subset 3)
        (Set.subset_union_left : reg23A3 ctrl n r₂ ⊆ reg23A4Bare ctrl n r₂)
        ((reg23WindowFiltration ctrl n r₂).mono 3 4 (by decide))
        Subset.rfl Set.subset_union_left
        (reg23Core3Map ctrl n r₂ (emb j)) (reg23Core3Map_bdry ctrl n r₂ (emb j)) 3)
      ((diskPairHomologyIsoZ 3).inv (1 : ℤ))
    refine h2.trans (Eq.trans ?_ (hL.trans h1).symm)
    have hEqMap :
        (⟨Set.inclusion (Set.subset_union_left : reg23A4Bare ctrl n r₂ ⊆ reg23A4 ctrl n r₂),
            continuous_inclusion _⟩ : C(reg23A4Bare ctrl n r₂, reg23A4 ctrl n r₂)).comp
          (reg23Core3Map ctrl n r₂ (emb j)) =
        (⟨Set.inclusion (Set.subset_union_left.trans (reg23WindowFiltration_sub ctrl hr 4) :
            reg23A4Bare ctrl n r₁ ⊆ reg23A4 ctrl n r₂),
            continuous_inclusion _⟩ : C(reg23A4Bare ctrl n r₁, reg23A4 ctrl n r₂)).comp
          (reg23Core3Map ctrl n r₁ j) :=
      ContinuousMap.ext fun u => Subtype.ext (by
        change (reg23Core3Map ctrl n r₂ (emb j) u).1 = (reg23Core3Map ctrl n r₁ j u).1
        rw [reg23Core3Map_val, reg23Core3Map_val]; rfl)
    refine ConcreteCategory.congr_hom (congrArg (fun φ => SSetPair.homologyMap φ ZAb₀ 3) ?_) _
    exact pairMapToSSetPairHom_congr (stdDiskBdry_subset 3)
      ((reg23WindowFiltration ctrl n r₂).mono 3 4 (by decide)) hEqMap _ _
  · intro j _ hnot
    have hgt : (r₁ : ℤ) < |(j.1.1 : ℤ) - (n : ℤ)| := by
      by_contra hle; push Not at hle
      have hmem : j.1.1 ∈ Finset.Icc (n - r₁) (n + r₁) :=
        (mem_Icc_iff_abs_sub_le n r₁ j.1.1).mpr hle
      exact hnot (Finset.mem_map.mpr ⟨⟨⟨j.1.1, hmem⟩, j.2⟩, Finset.mem_univ _, rfl⟩)
    have hz0 : z.1 j.1.1 = 0 := z.2 j.1.1 hgt
    change (z.1 j.1.1 j.2) • _ = 0
    rw [hz0]; simp

/-- Upper slab bound: every point of `reg23A4 ctrl n rad` has `|(Wctrl.r w).1 - n| ≤ rad + 8 * K`. -/
private lemma reg23A4_sub_slab (ctrl : Regular23SlabControl5D Wctrl R) (n rad : ℕ)
    {w : CappedCylinder U} (hw : w ∈ reg23A4 ctrl n rad) :
    |(Wctrl.r w).1 - (n : ℝ)| ≤ (rad : ℝ) + 8 * (ctrl.K : ℝ) := by
  have hA3Bare : ∀ {z : CappedCylinder U}, z ∈ reg23A3Bare ctrl n rad →
      |(Wctrl.r z).1 - (n : ℝ)| ≤ (rad : ℝ) + 6 * (ctrl.K : ℝ) := by
    intro z hz
    rcases hz with h0 | h2
    · rcases h0 with ⟨y, ⟨z', ⟨⟨x, t⟩, ⟨hx, _⟩, rfl⟩, rfl⟩, rfl⟩
      have h1 := ctrl.collarLo_ctrl x t
      change |(Wctrl.r (cappedBottom U x)).1 - (n : ℝ)| ≤ ((rad + 5 * ctrl.K : ℕ) : ℝ) at hx
      push_cast at hx
      rw [abs_le] at h1 hx ⊢; constructor <;> linarith
    · rcases mem_iUnion.mp h2 with ⟨i, y, hyH2, rfl⟩
      let q := R.lo.h2Chart ⟨i.1.1, i.2⟩ ⟨y, hyH2⟩
      have hEq : ((R.lo.h2Chart ⟨i.1.1, i.2⟩).symm q).1 = y := by simp [q]
      have h1 := ctrl.h2_ctrl ⟨i.1.1, i.2⟩ q
      rw [hEq] at h1
      have hi_rad : |(i.1.1 : ℤ) - (n : ℤ)| ≤ ((rad + 3 * ctrl.K : ℕ) : ℤ) :=
        (mem_Icc_iff_abs_sub_le n (rad + 3 * ctrl.K) i.1.1).mp i.1.2
      have hi_r : |(i.1.1 : ℝ) - (n : ℝ)| ≤ (rad : ℝ) + 3 * (ctrl.K : ℝ) := by
        have := (Int.cast_le (R := ℝ)).mpr hi_rad; push_cast at this ⊢; exact this
      rw [abs_le] at h1 hi_r ⊢; constructor <;> linarith
  have hA4Bare : ∀ {z : CappedCylinder U}, z ∈ reg23A4Bare ctrl n rad →
      |(Wctrl.r z).1 - (n : ℝ)| ≤ (rad : ℝ) + 7 * (ctrl.K : ℝ) := by
    intro z hz
    rcases hz with (hBare | hMid) | h3
    · have := hA3Bare hBare; linarith [Nat.cast_nonneg (α := ℝ) ctrl.K]
    · rcases hMid with ⟨y, ⟨⟨m, t⟩, ⟨hm, _⟩, rfl⟩, rfl⟩
      have h1 := ctrl.collarMid_ctrl m t
      have h2 := hA3Bare hm
      rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
    · rcases mem_iUnion.mp h3 with ⟨j, y, hyH3, rfl⟩
      let q := R.hi.h3Chart ⟨j.1.1, j.2⟩ ⟨y, hyH3⟩
      have hEq : ((R.hi.h3Chart ⟨j.1.1, j.2⟩).symm q).1 = y := by simp [q]
      have h1 := ctrl.h3_ctrl ⟨j.1.1, j.2⟩ q
      rw [hEq] at h1
      have hj_rad : |(j.1.1 : ℤ) - (n : ℤ)| ≤ (rad : ℤ) :=
        (mem_Icc_iff_abs_sub_le n rad j.1.1).mp j.1.2
      have hj_r : |(j.1.1 : ℝ) - (n : ℝ)| ≤ (rad : ℝ) := by
        have := (Int.cast_le (R := ℝ)).mpr hj_rad; push_cast at this ⊢; exact this
      rw [abs_le] at h1 hj_r ⊢; constructor <;> linarith
  rcases hw with hBare | hCol
  · have := hA4Bare hBare; linarith [Nat.cast_nonneg (α := ℝ) ctrl.K]
  · rcases hCol with ⟨y, ⟨z, ⟨⟨m₁, s⟩, ⟨hm₁, _⟩, rfl⟩, rfl⟩, rfl⟩
    have h1 := ctrl.collarHi_ctrl m₁ s
    have h2 := hA4Bare hm₁
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith

/-- Lower slab bound: every point with `|(Wctrl.r w).1 - n| ≤ M` lies in `reg23A4 ctrl n (M + 2 * K)`! -/
private lemma reg23_slab_sub_A4 (ctrl : Regular23SlabControl5D Wctrl R) (n M : ℕ)
    {w : CappedCylinder U} (hw : |(Wctrl.r w).1 - (n : ℝ)| ≤ (M : ℝ)) :
    w ∈ reg23A4 ctrl n (M + 2 * ctrl.K) := by
  -- Helper: any lower point within `M + 2 * K` lies in `reg23A3Bare ctrl n (M + 2 * K)`!
  have hlo_mem : ∀ (y : R.C.lower),
      |(Wctrl.r y.1).1 - (n : ℝ)| ≤ (M : ℝ) + 2 * (ctrl.K : ℝ) →
      y.1 ∈ reg23A3Bare ctrl n (M + 2 * ctrl.K) := by
    intro y hy
    have hcov : y ∈ R.lo.collarLo ∪ ⋃ i, R.lo.H2 i := by rw [R.lo.cover_lo]; trivial
    rcases hcov with hcol | hH2
    · let pt := R.lo.collarLoHomeo ⟨y, hcol⟩
      have hEq : (R.lo.collarLoHomeo.symm pt).1 = y := by simp [pt]
      have h1 := ctrl.collarLo_ctrl pt.1 pt.2
      rw [hEq] at h1
      have hp : pt.1 ∈ reg23Ibot ctrl n (M + 2 * ctrl.K) := by
        change |(Wctrl.r (cappedBottom U pt.1)).1 - (n : ℝ)| ≤ ((M + 2 * ctrl.K + 5 * ctrl.K : ℕ) : ℝ)
        push_cast; rw [abs_le] at hy h1 ⊢; constructor <;> linarith
      exact Or.inl ⟨y, ⟨⟨y, hcol⟩, ⟨pt, ⟨hp, trivial⟩, by simp [pt]⟩, rfl⟩, rfl⟩
    · rcases mem_iUnion.mp hH2 with ⟨i, hiH2⟩
      let q := R.lo.h2Chart i ⟨y, hiH2⟩
      have hEq : ((R.lo.h2Chart i).symm q).1 = y := by simp [q]
      have h1 := ctrl.h2_ctrl i q
      rw [hEq] at h1
      have hi_mem : i.1 ∈ Finset.Icc (n - (M + 2 * ctrl.K + 3 * ctrl.K)) (n + (M + 2 * ctrl.K + 3 * ctrl.K)) := by
        rw [mem_Icc_iff_abs_sub_le]
        have hreal : |(i.1 : ℝ) - (n : ℝ)| ≤ ((M + 2 * ctrl.K + 3 * ctrl.K : ℕ) : ℝ) := by
          push_cast; rw [abs_le] at hy h1 ⊢; constructor <;> linarith
        exact_mod_cast (show ((|(i.1 : ℤ) - (n : ℤ)| : ℤ) : ℝ) ≤ (((M + 2 * ctrl.K + 3 * ctrl.K : ℕ) : ℤ) : ℝ) by
          simpa only [Int.cast_abs, Int.cast_sub, Int.cast_natCast] using hreal)
      exact Or.inr (mem_iUnion.mpr ⟨⟨⟨i.1, hi_mem⟩, i.2⟩, ⟨y, hiH2, rfl⟩⟩)
  have hcovW : w ∈ R.C.lower ∪ R.C.collar ∪ R.C.upper := by rw [R.C.cover]; trivial
  rcases hcovW with (hlo | hcol) | hhi
  · exact Or.inl (Or.inl (Or.inl (hlo_mem ⟨w, hlo⟩ (by linarith [Nat.cast_nonneg (α := ℝ) ctrl.K]))))
  · let mt := R.C.collarHomeo ⟨w, hcol⟩
    have hEq : (R.C.collarHomeo.symm mt).1 = w := by simp [mt]
    have h1 := ctrl.collarMid_ctrl mt.1 mt.2
    rw [hEq] at h1
    have htop : (R.lo.topEmb mt.1).1 ∈ reg23A3Bare ctrl n (M + 2 * ctrl.K) :=
      hlo_mem (R.lo.topEmb mt.1) (by rw [abs_le] at hw h1 ⊢; constructor <;> linarith)
    exact Or.inl (Or.inl (Or.inr ⟨⟨w, hcol⟩, ⟨mt, ⟨htop, trivial⟩, by simp [mt]⟩, rfl⟩))
  · have hcovHi : (⟨w, hhi⟩ : R.C.upper) ∈ R.hi.collarHi ∪ ⋃ j, R.hi.H3 j := by
      rw [R.hi.cover_hi]; trivial
    rcases hcovHi with hcolHi | hH3
    · let ms := R.hi.collarHiHomeo ⟨⟨w, hhi⟩, hcolHi⟩
      have hEq : (R.hi.collarHiHomeo.symm ms).1.1 = w := by simp [ms]
      have h1 := ctrl.collarHi_ctrl ms.1 ms.2
      rw [hEq] at h1
      have hw0_r : |(Wctrl.r (R.hi.collarHiHomeo.symm (ms.1, 0)).1.1).1 - (n : ℝ)| ≤ (M : ℝ) + (ctrl.K : ℝ) := by
        rw [abs_le] at hw h1 ⊢; constructor <;> linarith
      -- Show `(R.hi.collarHiHomeo.symm (ms.1, 0)).1.1 ∈ reg23A4Bare ctrl n (M + 2 * K)`!
      have hw0_mem : (R.hi.collarHiHomeo.symm (ms.1, 0)).1.1 ∈ reg23A4Bare ctrl n (M + 2 * ctrl.K) := by
        by_cases hbelt : ms.1 ∈ ⋃ j, R.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3}
        · rcases mem_iUnion.mp hbelt with ⟨j, q, _, hq_eq⟩
          have hEq0 : (R.hi.collarHiHomeo.symm (ms.1, 0)).1 = ((R.hi.h3Chart j).symm ⟨q.1, q.2.1⟩).1 := by
            rw [← hq_eq]; exact R.hiBelt3_collar j q
          have h3 := ctrl.h3_ctrl j ⟨q.1, q.2.1⟩
          rw [← congrArg Subtype.val hEq0] at h3
          have hj_mem : j.1 ∈ Finset.Icc (n - (M + 2 * ctrl.K)) (n + (M + 2 * ctrl.K)) := by
            rw [mem_Icc_iff_abs_sub_le]
            have hreal : |(j.1 : ℝ) - (n : ℝ)| ≤ ((M + 2 * ctrl.K : ℕ) : ℝ) := by
              push_cast; rw [abs_le] at hw0_r h3 ⊢; constructor <;> linarith
            exact_mod_cast (show ((|(j.1 : ℤ) - (n : ℤ)| : ℤ) : ℝ) ≤ (((M + 2 * ctrl.K : ℕ) : ℤ) : ℝ) by
              simpa only [Int.cast_abs, Int.cast_sub, Int.cast_natCast] using hreal)
          refine Or.inr (mem_iUnion.mpr ⟨⟨⟨j.1, hj_mem⟩, j.2⟩,
            ⟨((R.hi.h3Chart j).symm ⟨q.1, q.2.1⟩).1, ((R.hi.h3Chart j).symm ⟨q.1, q.2.1⟩).2,
              congrArg Subtype.val hEq0.symm⟩⟩)
        · let m_pre := R.hiFlow.symm ⟨ms.1, hbelt⟩
          have hflow_eq : (R.hiFlow m_pre).1 = ms.1 := by
            change (R.hiFlow (R.hiFlow.symm ⟨ms.1, hbelt⟩)).1 = ms.1
            rw [R.hiFlow.apply_symm_apply]
          have hEq0 : (R.hi.collarHiHomeo.symm (ms.1, 0)).1 = R.hi.botEmb m_pre.1 := by
            rw [← hflow_eq]; exact R.hiFlow_collar m_pre
          have hEq_col : (R.hi.collarHiHomeo.symm (ms.1, 0)).1.1 = (R.C.collarHomeo.symm (m_pre.1, 1)).1 := by
            rw [congrArg Subtype.val hEq0, R.hi_bot_eq m_pre.1, R.U_bot.uCol_zero_mem_collar m_pre.1]
          have hmid := ctrl.collarMid_ctrl m_pre.1 1
          rw [← hEq_col] at hmid
          have htop_mem : (R.lo.topEmb m_pre.1).1 ∈ reg23A3Bare ctrl n (M + 2 * ctrl.K) :=
            hlo_mem (R.lo.topEmb m_pre.1) (by rw [abs_le] at hw0_r hmid ⊢; constructor <;> linarith)
          exact Or.inl (Or.inr ⟨R.C.collarHomeo.symm (m_pre.1, 1),
            ⟨(m_pre.1, 1), ⟨htop_mem, trivial⟩, rfl⟩, hEq_col.symm⟩)
      exact Or.inr ⟨⟨w, hhi⟩, ⟨⟨⟨w, hhi⟩, hcolHi⟩, ⟨ms, ⟨hw0_mem, trivial⟩, by simp [ms]⟩, rfl⟩, rfl⟩
    · rcases mem_iUnion.mp hH3 with ⟨j, hjH3⟩
      let q := R.hi.h3Chart j ⟨⟨w, hhi⟩, hjH3⟩
      have hEq : ((R.hi.h3Chart j).symm q).1.1 = w := by simp [q]
      have h1 := ctrl.h3_ctrl j q
      rw [hEq] at h1
      have hj_mem : j.1 ∈ Finset.Icc (n - (M + 2 * ctrl.K)) (n + (M + 2 * ctrl.K)) := by
        rw [mem_Icc_iff_abs_sub_le]
        have hreal : |(j.1 : ℝ) - (n : ℝ)| ≤ ((M + 2 * ctrl.K : ℕ) : ℝ) := by
          push_cast; rw [abs_le] at hw h1 ⊢; constructor <;> linarith
        exact_mod_cast (show ((|(j.1 : ℤ) - (n : ℤ)| : ℤ) : ℝ) ≤ (((M + 2 * ctrl.K : ℕ) : ℤ) : ℝ) by
          simpa only [Int.cast_abs, Int.cast_sub, Int.cast_natCast] using hreal)
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨⟨j.1, hj_mem⟩, j.2⟩, ⟨⟨w, hhi⟩, hjH3, rfl⟩⟩))

/-- **UNCONDITIONAL WINDOW-RETRACTION VANISHING (`reg23WindowFiltration_retraction_vanishes`)**:
Using ONLY `D.R₀`, `L₀`, and `Wctrl` (`δ ≤ 1 / 8`), the inclusion `(n, rad) → (n, rad + 14 * K + 4)`
induces `0` on `H_k(stage 6, stage 0; ℤ)` for EVERY `n, rad, k : ℕ`! -/
theorem reg23WindowFiltration_retraction_vanishes (ctrl : Regular23SlabControl5D Wctrl R)
    (hδ_small : ∀ t : HalfLine, δ t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (Wctrl.r (cappedBottom U (L₀ (t, x)))) (Wctrl.r (cappedBottom U x)) <
        δ (Wctrl.r (cappedBottom U (L₀ (t, x)))))
    (n rad k : ℕ) :
    relHomologyMap
      ((reg23WindowFiltration ctrl n rad).mono 0 6 (Fin.zero_le _))
      ((reg23WindowFiltration ctrl n (rad + 14 * ctrl.K + 4)).mono 0 6 (Fin.zero_le _))
      (reg23WindowFiltration_sub ctrl (by omega : rad ≤ rad + 14 * ctrl.K + 4) 0)
      (reg23WindowFiltration_sub ctrl (by omega : rad ≤ rad + 14 * ctrl.K + 4) 6) k = 0 := by
  let H₀ := (singleEndProperHCobordismOfCapped hU D eU).H₀
  have hH₀_one : ∀ w : CappedCylinder U, H₀ (w, 1) = cappedBottom U (D.r₀ w) := fun w => by
    change D.R₀ (unitInterval.symm 1, w) = cappedBottom U (D.r₀ w)
    rw [unitInterval.symm_one, D.R₀.apply_zero]; rfl
  have htr_H₀ : ∀ (w : CappedCylinder U) (t : unitInterval),
      |(Wctrl.r (H₀ (w, t))).1 - (Wctrl.r w).1| < 1 / 8 := fun w t => by
    have hdiam := Wctrl.track_H₀ w t 0
    rw [(singleEndProperHCobordismOfCapped hU D eU).H₀_zero w] at hdiam
    exact lt_of_lt_of_le (by simpa [Subtype.dist_eq, Real.dist_eq] using hdiam) (hδ_small _)
  have htr_r₀ : ∀ w : CappedCylinder U,
      |(Wctrl.r (cappedBottom U (D.r₀ w))).1 - (Wctrl.r w).1| < 1 / 8 := fun w => by
    rw [← hH₀_one w]; exact htr_H₀ w 1
  have htr_L₀ : ∀ (x : P) (t : unitInterval),
      |(Wctrl.r (cappedBottom U (L₀ (t, x)))).1 - (Wctrl.r (cappedBottom U x)).1| < 1 / 8 := fun x t =>
    lt_of_lt_of_le (by simpa [Subtype.dist_eq, Real.dist_eq] using hL₀_track x t) (hδ_small _)
  let r1 : ℕ := rad + 4 * ctrl.K + 2
  let r2 : ℕ := rad + 14 * ctrl.K + 4
  -- Bottom inclusion helper: `cappedBottom U x ∈ reg23A0 ctrl n m` whenever `x ∈ reg23Ibot ctrl n m`!
  have hbot_mem_A0 : ∀ (m : ℕ) (x : P), x ∈ reg23Ibot ctrl n m → cappedBottom U x ∈ reg23A0 ctrl n m :=
    fun m x hx =>
      ⟨(R.lo.collarLoHomeo.symm (x, ⟨0, le_rfl, by norm_num⟩)).1,
        ⟨R.lo.collarLoHomeo.symm (x, ⟨0, le_rfl, by norm_num⟩),
          ⟨(x, ⟨0, le_rfl, by norm_num⟩), ⟨hx, trivial⟩, rfl⟩, rfl⟩,
        ctrl.bot_eq x⟩
  -- Retraction maps `r₀ : A₄(rad) → A₀(r1)` and `r₀' : A₄(r1) → A₀(r2)`!
  have hr0_mem : ∀ b : reg23A4 ctrl n rad, cappedBottom U (D.r₀ b.1) ∈ reg23A0 ctrl n r1 := fun b =>
    hbot_mem_A0 r1 (D.r₀ b.1) (by
      have hK0 : (0 : ℝ) ≤ (ctrl.K : ℝ) := Nat.cast_nonneg ctrl.K
      have h1 := reg23A4_sub_slab ctrl n rad b.2
      have h2 := htr_r₀ b.1
      change |(Wctrl.r (cappedBottom U (D.r₀ b.1))).1 - (n : ℝ)| ≤ ((r1 + 5 * ctrl.K : ℕ) : ℝ)
      dsimp only [r1] at h1 ⊢; push_cast at h1 ⊢
      rw [abs_le] at h1 ⊢; rw [abs_lt] at h2; constructor <;> linarith)
  have hr0'_mem : ∀ b : reg23A4 ctrl n r1, cappedBottom U (D.r₀ b.1) ∈ reg23A0 ctrl n r2 := fun b =>
    hbot_mem_A0 r2 (D.r₀ b.1) (by
      have hK0 : (0 : ℝ) ≤ (ctrl.K : ℝ) := Nat.cast_nonneg ctrl.K
      have h1 := reg23A4_sub_slab ctrl n r1 b.2
      have h2 := htr_r₀ b.1
      change |(Wctrl.r (cappedBottom U (D.r₀ b.1))).1 - (n : ℝ)| ≤ ((r2 + 5 * ctrl.K : ℕ) : ℝ)
      dsimp only [r1, r2] at h1 ⊢; push_cast at h1 ⊢
      rw [abs_le] at h1 ⊢; rw [abs_lt] at h2; constructor <;> linarith)
  let r₀ : C((reg23WindowFiltration ctrl n rad).stage 6, (reg23WindowFiltration ctrl n r1).stage 0) :=
    ⟨fun b => ⟨cappedBottom U (D.r₀ b.1), hr0_mem b⟩,
      ((cappedBottom U).continuous.comp (D.r₀.continuous.comp continuous_subtype_val)).subtype_mk hr0_mem⟩
  let r₀' : C((reg23WindowFiltration ctrl n r1).stage 6, (reg23WindowFiltration ctrl n r2).stage 0) :=
    ⟨fun b => ⟨cappedBottom U (D.r₀ b.1), hr0'_mem b⟩,
      ((cappedBottom U).continuous.comp (D.r₀.continuous.comp continuous_subtype_val)).subtype_mk hr0'_mem⟩
  -- 3-piece continuous free homotopy `L : unitInterval × A₀(rad) → A₀(r1)`!
  have hA0_lo : ∀ a : reg23A0 ctrl n rad, a.1 ∈ R.C.lower := fun a => by
    rcases a.2 with ⟨y, _, hval⟩; exact hval ▸ y.2
  have hA0_col : ∀ a : reg23A0 ctrl n rad, (⟨a.1, hA0_lo a⟩ : R.C.lower) ∈ R.lo.collarLo := fun a => by
    rcases a.2 with ⟨y, ⟨z, _, hy⟩, hval⟩
    have : (⟨a.1, hA0_lo a⟩ : R.C.lower) = y := Subtype.ext hval.symm
    rw [this, ← hy]; exact z.2
  have hA0_ibot : ∀ a : reg23A0 ctrl n rad,
      (R.lo.collarLoHomeo ⟨⟨a.1, hA0_lo a⟩, hA0_col a⟩).1 ∈ reg23Ibot ctrl n rad := fun a => by
    rcases a.2 with ⟨y, ⟨z, ⟨pt, ⟨hpt, _⟩, hz⟩, hy⟩, hval⟩
    have hEq : (⟨⟨a.1, hA0_lo a⟩, hA0_col a⟩ : R.lo.collarLo) = R.lo.collarLoHomeo.symm pt := by
      apply Subtype.ext; apply Subtype.ext
      exact hval.symm.trans ((congrArg Subtype.val hy.symm).trans (congrArg (fun q : R.lo.collarLo => q.1.1) hz.symm))
    rw [hEq, R.lo.collarLoHomeo.apply_symm_apply]; exact hpt
  let aX : reg23A0 ctrl n rad → P := fun a => (R.lo.collarLoHomeo ⟨⟨a.1, hA0_lo a⟩, hA0_col a⟩).1
  let aS : reg23A0 ctrl n rad → Set.Icc (0 : ℝ) (1 / 3) := fun a => (R.lo.collarLoHomeo ⟨⟨a.1, hA0_lo a⟩, hA0_col a⟩).2
  have haX_cont : Continuous aX :=
    continuous_fst.comp (R.lo.collarLoHomeo.continuous.comp
      ((continuous_subtype_val.subtype_mk hA0_lo).subtype_mk hA0_col))
  have haS_cont : Continuous aS :=
    continuous_snd.comp (R.lo.collarLoHomeo.continuous.comp
      ((continuous_subtype_val.subtype_mk hA0_lo).subtype_mk hA0_col))
  have hL_p1_mem : ∀ (t : ℝ) (a : reg23A0 ctrl n rad),
      (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 3 * t) : ℝ) * (aS a).1 ∈ Set.Icc (0 : ℝ) (1 / 3) := fun t a =>
    ⟨mul_nonneg (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 3 * t)).2.1 (aS a).2.1,
      (mul_le_mul (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 3 * t)).2.2 (aS a).2.2 (aS a).2.1 zero_le_one).trans (by norm_num)⟩
  have hL_p3_mem : ∀ (t : ℝ) (a : reg23A0 ctrl n rad),
      (Set.projIcc (0 : ℝ) 1 zero_le_one (3 * t - 2) : ℝ) * (aS a).1 ∈ Set.Icc (0 : ℝ) (1 / 3) := fun t a =>
    ⟨mul_nonneg (Set.projIcc (0 : ℝ) 1 zero_le_one (3 * t - 2)).2.1 (aS a).2.1,
      (mul_le_mul (Set.projIcc (0 : ℝ) 1 zero_le_one (3 * t - 2)).2.2 (aS a).2.2 (aS a).2.1 zero_le_one).trans (by norm_num)⟩
  let L1 : unitInterval × reg23A0 ctrl n rad → CappedCylinder U := fun p =>
    (R.lo.collarLoHomeo.symm (aX p.2,
      ⟨(Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 3 * (p.1 : ℝ)) : ℝ) * (aS p.2).1, hL_p1_mem p.1.1 p.2⟩)).1.1
  let L2 : unitInterval × reg23A0 ctrl n rad → CappedCylinder U := fun p =>
    cappedBottom U (L₀ (unitInterval.symm (Set.projIcc (0 : ℝ) 1 zero_le_one (3 * (p.1 : ℝ) - 1)), aX p.2))
  let L3 : unitInterval × reg23A0 ctrl n rad → CappedCylinder U := fun p =>
    cappedBottom U (D.r₀ (R.lo.collarLoHomeo.symm (aX p.2,
      ⟨(Set.projIcc (0 : ℝ) 1 zero_le_one (3 * (p.1 : ℝ) - 2) : ℝ) * (aS p.2).1, hL_p3_mem p.1.1 p.2⟩)).1.1)
  let Lfun : unitInterval × reg23A0 ctrl n rad → CappedCylinder U := fun p =>
    if (p.1 : ℝ) ≤ 1 / 3 then L1 p
    else if (p.1 : ℝ) ≤ 2 / 3 then L2 p
    else L3 p
  have hL1_cont : Continuous L1 :=
    continuous_subtype_val.comp (continuous_subtype_val.comp (R.lo.collarLoHomeo.symm.continuous.comp
      ((haX_cont.comp continuous_snd).prodMk
        (((continuous_subtype_val.comp (continuous_projIcc.comp
          (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))))).mul
          (continuous_subtype_val.comp (haS_cont.comp continuous_snd))).subtype_mk _))))
  have hL2_cont : Continuous L2 :=
    (cappedBottom U).continuous.comp (L₀.continuous.comp
      ((unitInterval.continuous_symm.comp (continuous_projIcc.comp
        ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const))).prodMk
        (haX_cont.comp continuous_snd)))
  have hL3_cont : Continuous L3 :=
    (cappedBottom U).continuous.comp (D.r₀.continuous.comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp (R.lo.collarLoHomeo.symm.continuous.comp
        ((haX_cont.comp continuous_snd).prodMk
          (((continuous_subtype_val.comp (continuous_projIcc.comp
            ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const))).mul
            (continuous_subtype_val.comp (haS_cont.comp continuous_snd))).subtype_mk _))))))
  have hL12_eq : ∀ p : unitInterval × reg23A0 ctrl n rad, (p.1 : ℝ) = 1 / 3 → L1 p = L2 p := fun p hp => by
    dsimp only [L1, L2]
    have h1 : (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 3 * (p.1 : ℝ)) : ℝ) * (aS p.2).1 = 0 := by
      rw [hp]; norm_num [Set.projIcc_left]
    have h2 : Set.projIcc (0 : ℝ) 1 zero_le_one (3 * (p.1 : ℝ) - 1) = (0 : unitInterval) :=
      Subtype.ext (by rw [hp]; norm_num [Set.projIcc_left])
    rw [h2, unitInterval.symm_zero, L₀.apply_one]
    have ht0 : (⟨(Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 3 * (p.1 : ℝ)) : ℝ) * (aS p.2).1, hL_p1_mem p.1.1 p.2⟩ :
        Set.Icc (0 : ℝ) (1 / 3)) = ⟨0, le_rfl, by norm_num⟩ := Subtype.ext h1
    rw [ht0]; exact ctrl.bot_eq (aX p.2)
  have hL23_eq : ∀ p : unitInterval × reg23A0 ctrl n rad, (p.1 : ℝ) = 2 / 3 → L2 p = L3 p := fun p hp => by
    dsimp only [L2, L3]
    have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one (3 * (p.1 : ℝ) - 1) = (1 : unitInterval) :=
      Subtype.ext (by rw [hp]; norm_num [Set.projIcc_right])
    have h2 : (Set.projIcc (0 : ℝ) 1 zero_le_one (3 * (p.1 : ℝ) - 2) : ℝ) * (aS p.2).1 = 0 := by
      rw [hp]; norm_num [Set.projIcc_left]
    rw [h1, unitInterval.symm_one, L₀.apply_zero]
    have ht0 : (⟨(Set.projIcc (0 : ℝ) 1 zero_le_one (3 * (p.1 : ℝ) - 2) : ℝ) * (aS p.2).1, hL_p3_mem p.1.1 p.2⟩ :
        Set.Icc (0 : ℝ) (1 / 3)) = ⟨0, le_rfl, by norm_num⟩ := Subtype.ext h2
    rw [ht0, ctrl.bot_eq (aX p.2)]
    rfl
  have hLfun_cont : Continuous Lfun := by
    let S1 : Set (unitInterval × reg23A0 ctrl n rad) := {p | (p.1 : ℝ) ≤ 1 / 3}
    let S2 : Set (unitInterval × reg23A0 ctrl n rad) := {p | 1 / 3 ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 / 3}
    let S3 : Set (unitInterval × reg23A0 ctrl n rad) := {p | 2 / 3 ≤ (p.1 : ℝ)}
    have hS1 : IsClosed S1 := isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
    have hS2 : IsClosed S2 := (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)).inter
      (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const)
    have hS3 : IsClosed S3 := isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
    have hcov : S1 ∪ (S2 ∪ S3) = Set.univ := by
      ext p; simp only [Set.mem_union, Set.mem_univ, iff_true, S1, S2, S3]
      rcases le_total (p.1 : ℝ) (1 / 3) with h1 | h1
      · exact Or.inl h1
      · rcases le_total (p.1 : ℝ) (2 / 3) with h2 | h2
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr h2)
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ hS2 hS3) hS1 (hS2.union hS3)
    · exact hL1_cont.continuousOn.congr fun p hp => ite_eq_left hp
    · exact hL2_cont.continuousOn.congr fun p ⟨h1, h2⟩ => by
        unfold Lfun
        by_cases h1' : (p.1 : ℝ) ≤ 1 / 3
        · rw [ite_eq_left h1']; exact hL12_eq p (le_antisymm h1' h1)
        · rw [ite_eq_right h1', ite_eq_left h2]
    · exact hL3_cont.continuousOn.congr fun p hp => by
        unfold Lfun
        change (2 / 3 : ℝ) ≤ (p.1 : ℝ) at hp
        have h1' : ¬ (p.1 : ℝ) ≤ 1 / 3 := by linarith
        rw [ite_eq_right h1']
        by_cases h2' : (p.1 : ℝ) ≤ 2 / 3
        · rw [ite_eq_left h2']; exact hL23_eq p (le_antisymm h2' hp)
        · rw [ite_eq_right h2']
  have hLfun_mem : ∀ p : unitInterval × reg23A0 ctrl n rad, Lfun p ∈ reg23A0 ctrl n r1 := fun p => by
    unfold Lfun
    have hK0 : (0 : ℝ) ≤ (ctrl.K : ℝ) := Nat.cast_nonneg ctrl.K
    have hx := hA0_ibot p.2
    change |(Wctrl.r (cappedBottom U (aX p.2))).1 - (n : ℝ)| ≤ ((rad + 5 * ctrl.K : ℕ) : ℝ) at hx
    push_cast at hx
    by_cases h1 : (p.1 : ℝ) ≤ 1 / 3
    · rw [ite_eq_left h1]
      refine reg23A0_mono ctrl (by dsimp only [r1]; omega : rad ≤ r1) ?_
      let t1 : Set.Icc (0 : ℝ) (1 / 3) :=
        ⟨(Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 3 * (p.1 : ℝ)) : ℝ) * (aS p.2).1, hL_p1_mem p.1.1 p.2⟩
      exact ⟨(R.lo.collarLoHomeo.symm (aX p.2, t1)).1,
        ⟨R.lo.collarLoHomeo.symm (aX p.2, t1), ⟨(aX p.2, t1), ⟨hA0_ibot p.2, trivial⟩, rfl⟩, rfl⟩, rfl⟩
    · rw [ite_eq_right h1]
      by_cases h2 : (p.1 : ℝ) ≤ 2 / 3
      · rw [ite_eq_left h2]
        refine hbot_mem_A0 r1 _ ?_
        have htr := htr_L₀ (aX p.2) (unitInterval.symm (Set.projIcc (0 : ℝ) 1 zero_le_one (3 * (p.1 : ℝ) - 1)))
        change |(Wctrl.r (L2 p)).1 - (n : ℝ)| ≤ ((r1 + 5 * ctrl.K : ℕ) : ℝ)
        dsimp only [L2, r1]; push_cast
        rw [abs_le] at hx ⊢; rw [abs_lt] at htr; constructor <;> linarith
      · rw [ite_eq_right h2]
        refine hbot_mem_A0 r1 _ ?_
        let t3 : Set.Icc (0 : ℝ) (1 / 3) :=
          ⟨(Set.projIcc (0 : ℝ) 1 zero_le_one (3 * (p.1 : ℝ) - 2) : ℝ) * (aS p.2).1, hL_p3_mem p.1.1 p.2⟩
        have hc := ctrl.collarLo_ctrl (aX p.2) t3
        have htr := htr_r₀ (R.lo.collarLoHomeo.symm (aX p.2, t3)).1.1
        have hL3_eq : L3 p = cappedBottom U (D.r₀ (R.lo.collarLoHomeo.symm (aX p.2, t3)).1.1) := rfl
        change |(Wctrl.r (L3 p)).1 - (n : ℝ)| ≤ ((r1 + 5 * ctrl.K : ℕ) : ℝ)
        rw [hL3_eq]
        dsimp only [r1]; push_cast
        rw [abs_le] at hx hc ⊢; rw [abs_lt] at htr; constructor <;> linarith
  let L : C(unitInterval × (reg23WindowFiltration ctrl n rad).stage 0,
      (reg23WindowFiltration ctrl n r1).stage 0) :=
    ⟨fun p => ⟨Lfun p, hLfun_mem p⟩, hLfun_cont.subtype_mk hLfun_mem⟩
  -- Free homotopy `R_hom : unitInterval × A₄(r1) → A₄(r2)` using `H₀`!
  have hR_mem : ∀ p : unitInterval × reg23A4 ctrl n r1, H₀ (p.2.1, p.1) ∈ reg23A4 ctrl n r2 := fun p => by
    have h1 := reg23A4_sub_slab ctrl n r1 p.2.2
    have h2 := htr_H₀ p.2.1 p.1
    have hbound : |(Wctrl.r (H₀ (p.2.1, p.1))).1 - (n : ℝ)| ≤ ((r1 + 8 * ctrl.K + 2 : ℕ) : ℝ) := by
      push_cast; rw [abs_le] at h1 ⊢; rw [abs_lt] at h2; constructor <;> linarith
    have hsub := reg23_slab_sub_A4 ctrl n (r1 + 8 * ctrl.K + 2) hbound
    exact reg23A4_mono ctrl (by dsimp only [r1, r2]; omega) hsub
  let R_hom : C(unitInterval × (reg23WindowFiltration ctrl n r1).stage 6,
      (reg23WindowFiltration ctrl n r2).stage 6) :=
    ⟨fun p => ⟨H₀ (p.2.1, p.1), hR_mem p⟩,
      (H₀.continuous.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)).subtype_mk hR_mem⟩
  exact relHomologyMap_eq_zero_of_free_homotopies
    ((reg23WindowFiltration ctrl n rad).mono 0 6 (Fin.zero_le _))
    ((reg23WindowFiltration ctrl n r1).mono 0 6 (Fin.zero_le _))
    ((reg23WindowFiltration ctrl n r2).mono 0 6 (Fin.zero_le _))
    (reg23WindowFiltration_sub ctrl (by dsimp only [r1]; omega) 0)
    (reg23WindowFiltration_sub ctrl (by dsimp only [r1]; omega) 6)
    (reg23WindowFiltration_sub ctrl (by dsimp only [r1, r2]; omega) 0)
    (reg23WindowFiltration_sub ctrl (by dsimp only [r1, r2]; omega) 6)
    r₀ L
    (fun a => Subtype.ext (by
      change Lfun (0, a) = a.1
      unfold Lfun
      rw [ite_eq_left (by norm_num : ((0 : unitInterval) : ℝ) ≤ 1 / 3)]
      dsimp only [L1]
      have h1 : (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 3 * ((0 : unitInterval) : ℝ)) : ℝ) * (aS a).1 = (aS a).1 := by
        norm_num [Set.projIcc_right]
      have ht : (⟨(Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 3 * ((0 : unitInterval) : ℝ)) : ℝ) * (aS a).1,
          hL_p1_mem 0 a⟩ : Set.Icc (0 : ℝ) (1 / 3)) = aS a := Subtype.ext h1
      rw [ht]
      change (R.lo.collarLoHomeo.symm (R.lo.collarLoHomeo ⟨⟨a.1, hA0_lo a⟩, hA0_col a⟩)).1.1 = a.1
      rw [R.lo.collarLoHomeo.symm_apply_apply]))
    (fun a => Subtype.ext (by
      change Lfun (1, a) = cappedBottom U (D.r₀ a.1)
      unfold Lfun
      rw [ite_eq_right (by norm_num : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 3),
        ite_eq_right (by norm_num : ¬ ((1 : unitInterval) : ℝ) ≤ 2 / 3)]
      dsimp only [L3]
      have h1 : (Set.projIcc (0 : ℝ) 1 zero_le_one (3 * ((1 : unitInterval) : ℝ) - 2) : ℝ) * (aS a).1 = (aS a).1 := by
        norm_num [Set.projIcc_right]
      have ht : (⟨(Set.projIcc (0 : ℝ) 1 zero_le_one (3 * ((1 : unitInterval) : ℝ) - 2) : ℝ) * (aS a).1,
          hL_p3_mem 1 a⟩ : Set.Icc (0 : ℝ) (1 / 3)) = aS a := Subtype.ext h1
      rw [ht]
      have hEq : (R.lo.collarLoHomeo.symm (aX a, aS a)).1.1 = a.1 := by
        change (R.lo.collarLoHomeo.symm (R.lo.collarLoHomeo ⟨⟨a.1, hA0_lo a⟩, hA0_col a⟩)).1.1 = a.1
        rw [R.lo.collarLoHomeo.symm_apply_apply]
      rw [hEq]))
    r₀' R_hom
    (fun b => Subtype.ext ((singleEndProperHCobordismOfCapped hU D eU).H₀_zero b.1))
    (fun b => Subtype.ext (hH₀_one b.1))
    k

end Regular23WindowFiltration

/-! ## Part 4 — Extended Collapse Functoriality & Exact Boundary Formula (`annularAlgInter`) -/

section ExtendedCollapseBoundary

open Poincare4DModern.Algebra

/-- Exact transverse algebraic intersection number of two transverse annular framed 2-spheres
`S, T : AnnularCInfFramedSphere M_mid ∅` (definitionally equal to the sum in
`handleCollapse2_attaching_degree_eq_orientSign_mul_annularAlgInter`). -/
def annularAlgInter {M_mid : Type} [MetricSpace M_mid] [ChartedSpace Euc4 M_mid]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    (orient : SmoothOrientation4D M_mid)
    (S T : AnnularCInfFramedSphere M_mid ∅)
    (hfin : {p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2}.Finite) : ℤ :=
  @Finset.sum _ _ _ (@Finset.univ _ hfin.fintype)
    fun p : ↥{p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2} =>
      manifoldTransverseSign4D orient
        (annularLocalCoreMap4D S p.1.1) (annularLocalCoreMap4D T p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)

private lemma supportedWithin_slabGen_of_mem_Icc (a : ℕ → ℕ) (n rad m : ℕ) (j : Fin (a m))
    (hm : m ∈ Finset.Icc (n - rad) (n + rad)) :
    SupportedWithin n rad (slabGen a m j) := by
  have hle : |(m : ℤ) - (n : ℤ)| ≤ (rad : ℤ) := (mem_Icc_iff_abs_sub_le n rad m).mp hm
  intro k hk
  have hne : k ≠ m := fun h => by subst h; omega
  exact DirectSum.of_eq_of_ne (β := fun r => Fin (a r) → ℤ) m k _ hne

/-- Naturality of `SSetPair.homologyπ` with any continuous pair map `relHMap`. -/
lemma homologyπ_comp_relHMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} {C D : Set Y} (hAB : A ⊆ B) (hCD : C ⊆ D)
    (f : C(B, D)) (hfA : ∀ a : A, (f ⟨a.1, hAB a.2⟩).1 ∈ C) (n : ℕ) :
    (topSSetPair hAB).homologyπ ZAb₀ n ≫ relHMap hAB hCD f hfA n =
      singHMap f n ≫ (topSSetPair hCD).homologyπ ZAb₀ n := by
  let φ := pairMapToSSetPairHom hAB hCD f hfA
  have hch : (topSSetPair hAB).chainComplexπ ZAb₀ ≫ SSetPair.chainComplexMap φ ZAb₀ =
      SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) ZAb₀ ≫ (topSSetPair hCD).chainComplexπ ZAb₀ :=
    (((SSetPair.chainComplexFunctorπ.{0} AddCommGrpCat.{0}).app ZAb₀).naturality φ).symm
  have h1 := HomologicalComplex.homologyMap_comp ((topSSetPair hAB).chainComplexπ ZAb₀)
    (SSetPair.chainComplexMap φ ZAb₀) n
  have h2 := HomologicalComplex.homologyMap_comp
    (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) ZAb₀)
    ((topSSetPair hCD).chainComplexπ ZAb₀) n
  exact h1.symm.trans ((congrArg (fun ψ => HomologicalComplex.homologyMap ψ n) hch).trans h2)

/-- Naturality of `SSetPair.homologyδ` with any continuous pair map `relHMap`. -/
lemma relHMap_comp_homologyδ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} {C D : Set Y} (hAB : A ⊆ B) (hCD : C ⊆ D)
    (f : C(B, D)) (hfA : ∀ a : A, (f ⟨a.1, hAB a.2⟩).1 ∈ C)
    (n m : ℕ) (h : m + 1 = n := by omega) :
    relHMap hAB hCD f hfA n ≫ (topSSetPair hCD).homologyδ ZAb₀ n m h =
      (topSSetPair hAB).homologyδ ZAb₀ n m h ≫
        singHMap (⟨fun a => ⟨(f ⟨a.1, hAB a.2⟩).1, hfA a⟩,
          (continuous_subtype_val.comp (f.continuous.comp (continuous_inclusion hAB))).subtype_mk hfA⟩ : C(A, C)) m := by
  let φ := pairMapToSSetPairHom hAB hCD f hfA
  let ψ : (topSSetPair hAB).chainComplexShortComplex ZAb₀ ⟶
      (topSSetPair hCD).chainComplexShortComplex ZAb₀ :=
    { τ₁ := SSet.chainComplexMap φ.left ZAb₀
      τ₂ := SSet.chainComplexMap φ.right ZAb₀
      τ₃ := SSetPair.chainComplexMap φ ZAb₀
      comm₁₂ := by
        have hw : φ.left ≫ (topSSetPair hCD).hom = (topSSetPair hAB).hom ≫ φ.right := φ.w
        exact (((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀).map_comp _ _).symm.trans
          ((congrArg (((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀).map) hw).trans
            (((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀).map_comp _ _))
      comm₂₃ := (((SSetPair.chainComplexFunctorπ.{0} AddCommGrpCat.{0}).app ZAb₀).naturality φ) }
  exact (HomologicalComplex.HomologySequence.δ_naturality ψ
    ((topSSetPair hAB).shortExact_chainComplexShortComplex ZAb₀)
    ((topSSetPair hCD).shortExact_chainComplexShortComplex ZAb₀) n m h).symm

/-- **Extended 2-Handle Pontryagin–Thom Collapse Map (`handleCollapse2Ext R i`)**:
Extends `handleCollapse2 R i : C(R.C.lower, stdSphere 2)` constantly across the middle collar
`R.C.collar ≃ₜ M_mid × [0, 1]` to `C((R.C.lower ∪ R.C.collar : Set W), stdSphere 2)`. -/
def handleCollapse2Ext
    {W M₀ M_mid M₁ ι κ : Type}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ) (i : ι) :
    C((R.C.lower ∪ R.C.collar : Set W), stdSphere 2) := by
  classical
  let dom : Set W := R.C.lower ∪ R.C.collar
  let f : dom → stdSphere 2 := fun x =>
    if hlo : x.1 ∈ R.C.lower then handleCollapse2 R i ⟨x.1, hlo⟩
    else if hcol : x.1 ∈ R.C.collar then handleCollapse2 R i (R.lo.topEmb (R.C.collarHomeo ⟨x.1, hcol⟩).1)
    else southPole 2
  have hf_lo : ∀ (x : dom) (hlo : x.1 ∈ R.C.lower), f x = handleCollapse2 R i ⟨x.1, hlo⟩ :=
    fun x hlo => dite_eq_left hlo
  have hf_col : ∀ (x : dom) (hcol : x.1 ∈ R.C.collar),
      f x = handleCollapse2 R i (R.lo.topEmb (R.C.collarHomeo ⟨x.1, hcol⟩).1) := by
    intro x hcol
    unfold f
    by_cases hlo : x.1 ∈ R.C.lower
    · rw [dite_eq_left hlo]
      have hs0 : (R.C.collarHomeo ⟨x.1, hcol⟩).2 = 0 := (R.C.inter_lower_collar ⟨x.1, hcol⟩).mp hlo
      have hEq : (⟨x.1, hlo⟩ : R.C.lower) = R.lo.topEmb (R.C.collarHomeo ⟨x.1, hcol⟩).1 := by
        apply Subtype.ext
        rw [R.lo_top_eq]
        have hpair : ((R.C.collarHomeo ⟨x.1, hcol⟩).1, (0 : unitInterval)) = R.C.collarHomeo ⟨x.1, hcol⟩ :=
          Prod.ext rfl hs0.symm
        rw [hpair, R.C.collarHomeo.symm_apply_apply]
      rw [hEq]
    · rw [dite_eq_right hlo, dite_eq_left hcol]
  have hcont : Continuous f := by
    let F₁ : Set dom := {x | x.1 ∈ R.C.lower}
    let F₂ : Set dom := {x | x.1 ∈ R.C.collar}
    have hF₁ : IsClosed F₁ := R.C.isClosed_lower.preimage continuous_subtype_val
    have hF₂ : IsClosed F₂ := R.C.isClosed_collar.preimage continuous_subtype_val
    have hcov : F₁ ∪ F₂ = Set.univ := by
      ext x; simp only [Set.mem_union, Set.mem_univ, iff_true, F₁, F₂]; exact x.2
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hF₁ hF₂
    · rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous (fun x : F₁ => handleCollapse2 R i ⟨x.1.1, x.2⟩) :=
        (handleCollapse2 R i).continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun x => x.2)
      exact h1.congr fun x => (hf_lo x.1 x.2).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      have h2 : Continuous (fun x : F₂ => handleCollapse2 R i (R.lo.topEmb (R.C.collarHomeo ⟨x.1.1, x.2⟩).1)) :=
        (handleCollapse2 R i).continuous.comp (R.lo.continuous_topEmb.comp (continuous_fst.comp
          (R.C.collarHomeo.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun x => x.2))))
      exact h2.congr fun x => (hf_col x.1 x.2).symm
  exact ⟨f, hcont⟩

lemma handleCollapse2Ext_apply_lower
    {W M₀ M_mid M₁ ι κ : Type}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ) (i : ι)
    (x : (R.C.lower ∪ R.C.collar : Set W)) (hlo : x.1 ∈ R.C.lower) :
    handleCollapse2Ext R i x = handleCollapse2 R i ⟨x.1, hlo⟩ := by
  classical
  unfold handleCollapse2Ext
  dsimp only [ContinuousMap.coe_mk]
  exact dite_eq_left hlo

lemma handleCollapse2Ext_apply_collar
    {W M₀ M_mid M₁ ι κ : Type}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ) (i : ι)
    (x : (R.C.lower ∪ R.C.collar : Set W)) (hcol : x.1 ∈ R.C.collar) :
    handleCollapse2Ext R i x = handleCollapse2 R i (R.lo.topEmb (R.C.collarHomeo ⟨x.1, hcol⟩).1) := by
  classical
  unfold handleCollapse2Ext
  dsimp only [ContinuousMap.coe_mk]
  by_cases hlo : x.1 ∈ R.C.lower
  · rw [dite_eq_left hlo]
    have hs0 : (R.C.collarHomeo ⟨x.1, hcol⟩).2 = 0 := (R.C.inter_lower_collar ⟨x.1, hcol⟩).mp hlo
    have hEq : (⟨x.1, hlo⟩ : R.C.lower) = R.lo.topEmb (R.C.collarHomeo ⟨x.1, hcol⟩).1 := by
      apply Subtype.ext
      rw [R.lo_top_eq]
      have hpair : ((R.C.collarHomeo ⟨x.1, hcol⟩).1, (0 : unitInterval)) = R.C.collarHomeo ⟨x.1, hcol⟩ :=
        Prod.ext rfl hs0.symm
      rw [hpair, R.C.collarHomeo.symm_apply_apply]
    rw [hEq]
  · rw [dite_eq_right hlo, dite_eq_left hcol]

set_option maxHeartbeats 4000000 in
/-- **EXACT BOUNDARY IDENTIFICATION + CONTROLLED HANDLE-SLIDE DIAGONALIZATION FOR ANY SLAB-CONTROLLED
REGULAR 2/3-HANDLE COBORDISM (`exists_regular23_controlled_handle_slides_to_delta_5d`)**:
Given ANY slab-controlled `R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁` with smooth
regular transverse annular belt/attaching 2-spheres `(beltAnn, attAnn)` matching `(R.loTube, R.hiTube)`,
proves **UNCONDITIONALLY** (without `WallTrappedSelfIndexedStructure` or `topMorseInc`!) that:
1. The exact annular algebraic intersection matrix `annularAlgInter orient (beltAnn i) (attAnn j)` has
   spread `≤ 3 * ctrl.K` and is a bounded-spread `ℤ`-linear equivalence `E_32 : GradedFreeZ c₃ ≃ₗ[ℤ] GradedFreeZ c₂`
   with inverse spread `≤ 14 * ctrl.K + 4`, AND
2. Rebinning at `D_bin := max (14 * ctrl.K + 4) 1` produces **BOTH** controlled handle-slide
   factorizations `(S_32, U₂, V₃, perm₃₂)` and `(S_23, U₃, V₂, perm₂₃)` reducing
   `σ₂ x * annularAlgInter orient (beltAnn x) (attAnn y) * σ₃ y` directly to a Kronecker delta! -/
theorem exists_regular23_controlled_handle_slides_to_delta_5d
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
    (hδ_small : ∀ t : HalfLine, δ t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (Wctrl.r (cappedBottom U (L₀ (t, x)))) (Wctrl.r (cappedBottom U x)) <
        δ (Wctrl.r (cappedBottom U (L₀ (t, x)))))
    {M_mid M₁ : Type}
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    {c₂ c₃ : ℕ → ℕ}
    (R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁
      (Σ n : ℕ, Fin (c₂ n)) (Σ m : ℕ, Fin (c₃ m)))
    (ctrl : Regular23SlabControl5D Wctrl R)
    (orient : SmoothOrientation4D M_mid)
    (beltAnn : (Σ n : ℕ, Fin (c₂ n)) → AnnularCInfFramedSphere M_mid ∅)
    (attAnn : (Σ m : ℕ, Fin (c₃ m)) → AnnularCInfFramedSphere M_mid ∅)
    (cS : (Σ n : ℕ, Fin (c₂ n)) → ℝ) (hcS_pos : ∀ i, 0 < cS i) (hcS_le : ∀ i, cS i ≤ 1 / 2)
    (hloTube_eq : ∀ (i : Σ n : ℕ, Fin (c₂ n)) (u : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
      R.loTube i (u, θ) = (beltAnn i).framing (θ, ⟨cS i • u.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcS_pos i)]
        have hu : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2
        nlinarith only [hu, hcS_pos i, hcS_le i]⟩))
    (hhiTube_core : ∀ (j : Σ m : ℕ, Fin (c₃ m)) (θ : unitSphere 3),
      R.hiTube j (θ, ⟨0, mem_closedBall_self (by norm_num)⟩) = (attAnn j).core θ)
    (hS_inj : ∀ i, Function.Injective (beltAnn i).framing)
    (hS_open : ∀ i, IsOpen ((scaledAnnularFraming (beltAnn i) (hcS_pos i) (by linarith [hcS_le i])) ''
      (Set.univ ×ˢ {u : ClosedD2 | ‖u.1‖ < 1})))
    (hS_bij : ∀ i (θ : SphereS2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((beltAnn i).core θ) ∘ annularLocalFramedMap4D (beltAnn i) θ)
        (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2)))))
    (hfin : ∀ i j, {p : SphereS2 × SphereS2 | (beltAnn i).core p.1 = (attAnn j).core p.2}.Finite)
    (hTrans : ∀ i j (p : SphereS2 × SphereS2), (beltAnn i).core p.1 = (attAnn j).core p.2 →
      IsManifoldTransverseAt 4 (annularLocalCoreMap4D (beltAnn i) p.1)
        (annularLocalCoreMap4D (attAnn j) p.2)
        (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2))
    (σ₂ : (Σ n : ℕ, Fin (c₂ n)) → ℤ) (hσ₂ : ∀ x, σ₂ x * σ₂ x = 1)
    (σ₃ : (Σ m : ℕ, Fin (c₃ m)) → ℤ) (hσ₃ : ∀ y, σ₃ y * σ₃ y = 1) :
    ∃ (D_bin : ℕ) (hD_pos : 0 < D_bin),
      let a₂ := rebinRank D_bin c₂
      let a₃ := rebinRank D_bin c₃
      let e₂ := rebinSigmaEquiv D_bin hD_pos c₂
      let e₃ := rebinSigmaEquiv D_bin hD_pos c₃
      (∃ (S_32 : SpreadOneIso a₃ a₂)
         (U₂ : BlockElementaryG a₂) (V₃ : BlockElementaryF a₃)
         (perm₃₂ : (Σ k : ℕ, Fin (a₃ k)) ≃ (Σ m : ℕ, Fin (a₂ m))),
         (∀ x y, pairingMatrixEntry S_32.equiv.toLinearMap x y =
           σ₃ (e₃ x) *
             annularAlgInter orient (beltAnn (e₂ y)) (attAnn (e₃ x)) (hfin _ _) *
             σ₂ (e₂ y)) ∧
         (∀ (n : ℕ) (i : Fin (a₃ n)), |((perm₃₂ ⟨n, i⟩).1 : ℤ) - (n : ℤ)| ≤ 2) ∧
         (∀ x y, pairingMatrixEntry
             (U₂.toLinearEquiv.toLinearMap.comp
               (S_32.equiv.toLinearMap.comp V₃.toLinearEquiv.toLinearMap)) x y =
           if perm₃₂ x = y then 1 else 0)) ∧
      (∃ (S_23 : SpreadOneIso a₂ a₃)
         (U₃ : BlockElementaryG a₃) (V₂ : BlockElementaryF a₂)
         (perm₂₃ : (Σ k : ℕ, Fin (a₂ k)) ≃ (Σ m : ℕ, Fin (a₃ m))),
         (∀ x y, pairingMatrixEntry S_23.equiv.toLinearMap x y =
           σ₂ (e₂ x) *
             annularAlgInter orient (beltAnn (e₂ x)) (attAnn (e₃ y)) (hfin _ _) *
             σ₃ (e₃ y)) ∧
         (∀ (n : ℕ) (i : Fin (a₂ n)), |((perm₂₃ ⟨n, i⟩).1 : ℤ) - (n : ℤ)| ≤ 2) ∧
         (∀ x y, pairingMatrixEntry
             (U₃.toLinearEquiv.toLinearMap.comp
               (S_23.equiv.toLinearMap.comp V₂.toLinearEquiv.toLinearMap)) x y =
           if perm₂₃ x = y then 1 else 0)) := by
  classical
  -- Step 1: Vanishing of `annularAlgInter orient (beltAnn i) (attAnn j)` whenever `|i.1 - j.1| > 3 * K`!
  have hAlg_far : ∀ (m : ℕ) (b : Fin (c₃ m)) (n : ℕ) (a : Fin (c₂ n)),
      ((3 * ctrl.K : ℕ) : ℤ) < |(n : ℤ) - (m : ℤ)| →
      annularAlgInter orient (beltAnn ⟨n, a⟩) (attAnn ⟨m, b⟩) (hfin _ _) = 0 := by
    intro m b n a hfar
    unfold annularAlgInter
    apply Finset.sum_eq_zero
    intro p _
    exfalso
    set i : Σ k, Fin (c₂ k) := ⟨n, a⟩
    set j : Σ k, Fin (c₃ k) := ⟨m, b⟩
    let pt : M_mid := (beltAnn i).core p.1.1
    have hpt_T : (attAnn j).core p.1.2 = pt := p.2.symm
    -- `R.lo.topEmb pt ∈ R.lo.H2 i`:
    let q2 : ModelH2 := (modelH2ToDiskCap (R.lo_r₀_pos i)).symm
      (⟨0, Metric.mem_closedBall_self zero_le_one⟩,
       ⟨p.1.1.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p.1.1.2))⟩)
    have hq2_cap : modelH2ToDiskCap (R.lo_r₀_pos i) q2 =
        (⟨0, Metric.mem_closedBall_self zero_le_one⟩,
         ⟨p.1.1.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p.1.1.2))⟩) :=
      (modelH2ToDiskCap (R.lo_r₀_pos i)).apply_symm_apply _
    have hB2 : q2.1 ∈ ModelBelt2 :=
      (modelH2ToDiskCap_mem_ModelBelt2 (R.lo_r₀_pos i) q2).mp (by rw [hq2_cap]; exact p.1.1.2)
    have hbelt_eq : R.lo.belt2 i ⟨q2.1, hB2⟩ = pt := by
      rw [R.loBelt_eq_loTube i ⟨q2.1, hB2⟩, hloTube_eq i]
      have h1 : (modelH2ToDiskCap (R.lo_r₀_pos i) q2).1.1 = 0 := congrArg (fun z => z.1.1) hq2_cap
      have h2 : (modelH2ToDiskCap (R.lo_r₀_pos i) q2).2.1 = p.1.1.1 := congrArg (fun z => z.2.1) hq2_cap
      change (beltAnn i).framing _ = (beltAnn i).framing (p.1.1, ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
      congr 1; exact Prod.ext (Subtype.ext h2) (Subtype.ext (by simp [h1]))
    have htop_eq : R.lo.topEmb pt = ((R.lo.h2Chart i).symm q2).1 := by
      rw [← hbelt_eq]; exact R.lo.topEmb_belt2 i ⟨q2.1, hB2⟩
    -- `R.hi.botEmb pt ∈ R.hi.H3 j`:
    let q3 : ModelH3 := (modelH3ToDiskCap (R.hi_r₀_pos j)).symm
      (⟨p.1.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p.1.2.2))⟩,
       ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
    have hq3_cap : modelH3ToDiskCap (R.hi_r₀_pos j) q3 =
        (⟨p.1.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p.1.2.2))⟩,
         ⟨0, Metric.mem_closedBall_self zero_le_one⟩) :=
      (modelH3ToDiskCap (R.hi_r₀_pos j)).apply_symm_apply _
    have hA3 : q3.1 ∈ ModelAttach3 :=
      (modelH3ToDiskCap_mem_ModelAttach3 (R.hi_r₀_pos j) q3).mp (by rw [hq3_cap]; exact p.1.2.2)
    have hatt_eq : (R.hi.attach3 j ⟨q3.1, hA3⟩).1 = pt := by
      rw [R.hiAtt_eq_hiTube j ⟨q3.1, hA3⟩, ← hpt_T, ← hhiTube_core j p.1.2]
      have h1 : (modelH3ToDiskCap (R.hi_r₀_pos j) q3).1.1 = p.1.2.1 := congrArg (fun z => z.1.1) hq3_cap
      have h2 : (modelH3ToDiskCap (R.hi_r₀_pos j) q3).2.1 = 0 := congrArg (fun z => z.2.1) hq3_cap
      congr 1; exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    have hbot_eq : (R.C.collarHomeo.symm (pt, 1)).1 = ((R.hi.h3Chart j).symm q3).1.1 := by
      rw [← R.U_bot.uCol_zero_mem_collar pt, ← R.hi_bot_eq pt, ← hatt_eq]
      exact congrArg Subtype.val (R.hi.botEmb_attach3 j ⟨q3.1, hA3⟩)
    -- Triangle inequality contradicts `hfar`!
    have hc1 := ctrl.h2_ctrl i q2
    have hc2 := ctrl.collarMid_ctrl pt 1
    have hc3 := ctrl.h3_ctrl j q3
    rw [← congrArg Subtype.val htop_eq] at hc1
    rw [← hbot_eq] at hc3
    have hle_r : |(n : ℝ) - (m : ℝ)| ≤ 3 * (ctrl.K : ℝ) := by
      rw [abs_le] at hc1 hc2 hc3 ⊢; constructor <;> linarith
    have hfar_r : 3 * (ctrl.K : ℝ) < |(n : ℝ) - (m : ℝ)| := by
      have h1 := (Int.cast_lt (R := ℝ)).mpr hfar
      push_cast at h1; exact h1
    linarith
  -- Step 2: Define the signed algebraic boundary map `d3_signed : GradedFreeZ c₃ →ₗ[ℤ] GradedFreeZ c₂`!
  let sgn2 : (Σ n : ℕ, Fin (c₂ n)) → ℤ := fun i =>
    ptRadialCollapse2Sign * annularFramingOrientSign orient (beltAnn i)
  have hsgn2_sq : ∀ i, sgn2 i * sgn2 i = 1 := fun i => by
    dsimp only [sgn2]
    have h1 := ptRadialCollapse2Sign_sq
    have h2 : annularFramingOrientSign orient (beltAnn i) * annularFramingOrientSign orient (beltAnn i) = 1 :=
      annularFramingOrientSign_mul_self orient (beltAnn i)
    nlinarith
  let entrySigned : ∀ m : ℕ, Fin (c₃ m) → ∀ n : ℕ, Fin (c₂ n) → ℤ :=
    fun m b n a => sgn2 ⟨n, a⟩ * annularAlgInter orient (beltAnn ⟨n, a⟩) (attAnn ⟨m, b⟩) (hfin _ _)
  let d3_signed : GradedFreeZ c₃ →ₗ[ℤ] GradedFreeZ c₂ :=
    mkBoundedSpreadBoundary (3 * ctrl.K) entrySigned
  have hd3_spread : HasSpread (3 * ctrl.K) d3_signed :=
    hasSpread_mkBoundedSpreadBoundary (3 * ctrl.K) entrySigned
  have hd3_eval : ∀ m b n a,
      (d3_signed (slabGen c₃ m b)) n a = entrySigned m b n a := fun m b n a =>
    mkBoundedSpreadBoundary_eval (3 * ctrl.K) entrySigned
      (fun m' b' n' a' hfar => by dsimp only [entrySigned]; rw [hAlg_far m' b' n' a' hfar, mul_zero])
      m b n a
  -- Step 3: Prove `(reg23WindowFiltration ctrl n rad).diff 2 (reg23Iso3 ctrl n rad z) = reg23Iso2 ctrl n rad ⟨d3_signed z.1, _⟩`!
  have hdiff_eq : ∀ (n rad : ℕ) (z : supportedWithinSubgroup c₃ n rad),
      (reg23WindowFiltration ctrl n rad).diff 2 (reg23Iso3 ctrl n rad z) =
        reg23Iso2 ctrl n rad ⟨d3_signed z.1, supportedWithin_map_of_hasSpread hd3_spread z.2⟩ := by
    intro n rad z
    -- Reduce to basis generators `j : WindowIdx c₃ n rad`!
    have hgen_eq : ∀ j : WindowIdx c₃ n rad,
        (reg23WindowFiltration ctrl n rad).diff 2 (reg23CoreGen3 ctrl n rad j) =
          reg23Iso2 ctrl n rad
            ⟨d3_signed (slabGen c₃ j.1.1 j.2),
             supportedWithin_map_of_hasSpread hd3_spread
               (supportedWithin_slabGen_of_mem_Icc c₃ n rad j.1.1 j.2 j.1.2)⟩ := by
      intro j
      let F := reg23WindowFiltration ctrl n rad
      let rhs_val := F.diff 2 (reg23CoreGen3 ctrl n rad j)
      let f_coeff : WindowIdx c₂ n (rad + 3 * ctrl.K) → ℤ :=
        windowIdxEquivSupported c₂ n (rad + 3 * ctrl.K) ((reg23Iso2 ctrl n rad).symm rhs_val)
      have hrhs_expand : rhs_val =
          ∑ k : WindowIdx c₂ n (rad + 3 * ctrl.K), f_coeff k • reg23CoreGen2 ctrl n rad k := by
        have h1 : reg23Iso2 ctrl n rad ((reg23Iso2 ctrl n rad).symm rhs_val) = rhs_val :=
          (reg23Iso2 ctrl n rad).apply_symm_apply rhs_val
        rw [← h1, reg23Iso2_apply]; rfl
      -- Compute `f_coeff i` for EVERY `i : WindowIdx c₂ n (rad + 3 * ctrl.K)` using `handleCollapse2Ext R ⟨i.1.1, i.2⟩`!
      have hcoeff_eq : ∀ i : WindowIdx c₂ n (rad + 3 * ctrl.K),
          f_coeff i = entrySigned j.1.1 j.2 i.1.1 i.2 := by
        intro i
        let idxI : Σ k, Fin (c₂ k) := ⟨i.1.1, i.2⟩
        let idxJ : Σ k, Fin (c₃ k) := ⟨j.1.1, j.2⟩
        have hA3_sub_dom : reg23A3 ctrl n rad ⊆ R.C.lower ∪ R.C.collar := by
          intro w hw
          rcases hw with (h0 | h2) | hcol
          · rcases h0 with ⟨y, _, hval⟩; exact Or.inl (hval ▸ y.2)
          · rcases mem_iUnion.mp h2 with ⟨_, y, _, hval⟩; exact Or.inl (hval ▸ y.2)
          · rcases hcol with ⟨y, _, hval⟩; exact Or.inr (hval ▸ y.2)
        let colMap : C(reg23A3 ctrl n rad, (Set.univ : Set (stdSphere 2))) :=
          ⟨fun w => ⟨handleCollapse2Ext R idxI ⟨w.1, hA3_sub_dom w.2⟩, trivial⟩,
            ((handleCollapse2Ext R idxI).continuous.comp
              (continuous_subtype_val.subtype_mk fun w => hA3_sub_dom w.2)).subtype_mk _⟩
        have hcolMap_A0 : ∀ a : reg23A0 ctrl n rad,
            (colMap ⟨a.1, (F.mono 2 3 (by decide)) a.2⟩).1 ∈ ({southPole 2} : Set (stdSphere 2)) := by
          intro a
          rcases a.2 with ⟨y, ⟨z, _, hy⟩, hval⟩
          have hlo : a.1 ∈ R.C.lower := hval ▸ y.2
          change handleCollapse2Ext R idxI ⟨a.1, _⟩ = southPole 2
          rw [handleCollapse2Ext_apply_lower R idxI _ hlo]
          have hmem : (⟨a.1, hlo⟩ : R.C.lower) ∈ R.lo.collarLo := by
            have : (⟨a.1, hlo⟩ : R.C.lower) = y := Subtype.ext hval.symm
            rw [this, ← hy]; exact z.2
          exact handleCollapse2_apply_collarLo R idxI hmem
        let Φ_i := relHMap (F.mono 2 3 (by decide))
          (Set.subset_univ ({southPole 2} : Set (stdSphere 2))) colMap hcolMap_A0 2
        -- Compute LHS: `Φ_i rhs_val = (f_coeff i * ptRadialCollapse2Sign) • sphereSingletonPairIso.hom gen_S2`!
        let genS2 := sphereSingletonPairIso.hom ((sphereHomologyTopIsoZ 2 (by decide)).inv (1 : ℤ))
        have hΦ_core2 : ∀ k : WindowIdx c₂ n (rad + 3 * ctrl.K),
            Φ_i (reg23CoreGen2 ctrl n rad k) = if k = i then ptRadialCollapse2Sign • genS2 else 0 := by
          intro k
          have hcomp1 := ConcreteCategory.congr_hom
            (relHMap_comp_relHomologyMap (stdDiskBdry_subset 2)
              (Set.subset_union_left : reg23A0 ctrl n rad ⊆ reg23A3Bare ctrl n rad)
              (F.mono 2 3 (by decide)) Subset.rfl Set.subset_union_left
              (reg23Core2Map ctrl n rad k) (reg23Core2Map_bdry ctrl n rad k) 2)
            ((diskPairHomologyIsoZ 2).inv (1 : ℤ))
          change Φ_i ((relHMap (stdDiskBdry_subset 2)
              (Set.subset_union_left : reg23A0 ctrl n rad ⊆ reg23A3Bare ctrl n rad)
              (reg23Core2Map ctrl n rad k) (reg23Core2Map_bdry ctrl n rad k) 2 ≫
            relHomologyMap (Set.subset_union_left : reg23A0 ctrl n rad ⊆ reg23A3Bare ctrl n rad)
              (F.mono 2 3 (by decide)) Subset.rfl Set.subset_union_left 2)
            ((diskPairHomologyIsoZ 2).inv (1 : ℤ))) = _
          rw [hcomp1]
          unfold Φ_i
          have hcomp2 := ConcreteCategory.congr_hom
            (relHMap_comp (stdDiskBdry_subset 2) (F.mono 2 3 (by decide))
              (Set.subset_univ ({southPole 2} : Set (stdSphere 2)))
              ((⟨Set.inclusion Set.subset_union_left, continuous_inclusion _⟩ : C(reg23A3Bare ctrl n rad, reg23A3 ctrl n rad)).comp
                (reg23Core2Map ctrl n rad k))
              (fun a => reg23Core2Map_bdry ctrl n rad k a)
              colMap hcolMap_A0 2).symm
            ((diskPairHomologyIsoZ 2).inv (1 : ℤ))
          refine hcomp2.trans ?_
          by_cases hki : k = i
          · subst hki
            rw [ite_eq_left rfl]
            have hmap_eq : colMap.comp ((⟨Set.inclusion Set.subset_union_left, continuous_inclusion _⟩ :
                C(reg23A3Bare ctrl n rad, reg23A3 ctrl n rad)).comp
                (reg23Core2Map ctrl n rad k)) =
                ptRadialCollapse2DiskMap :=
              ContinuousMap.ext fun u => Subtype.ext (by
                change handleCollapse2Ext R idxI _ = ptRadialCollapse 2 zero_lt_one u.1
                let q_u : ModelH2 := (modelH2HomeoHandleBox (R.lo_r₀_pos idxI)).symm
                  ⟨(u.1, 0), u.2, Metric.mem_closedBall_self zero_le_one⟩
                have hval_u : (reg23Core2Map ctrl n rad k u).1 = ((R.lo.h2Chart idxI).symm q_u).1.1 := rfl
                have hlo_u : (reg23Core2Map ctrl n rad k u).1 ∈ R.C.lower :=
                  hval_u ▸ ((R.lo.h2Chart idxI).symm q_u).1.2
                rw [handleCollapse2Ext_apply_lower R idxI _ hlo_u]
                have hsub_u : (⟨(reg23Core2Map ctrl n rad k u).1, hlo_u⟩ : R.C.lower) =
                    ((R.lo.h2Chart idxI).symm q_u).1 := Subtype.ext hval_u
                change handleCollapse2 R idxI ⟨(reg23Core2Map ctrl n rad k u).1, hlo_u⟩ = _
                rw [hsub_u, handleCollapse2_apply_H2 R idxI q_u]
                have hcap : (modelH2ToDiskCap (R.lo_r₀_pos idxI) q_u).1.1 = u.1 := by
                  have h1 := (modelH2HomeoHandleBox (R.lo_r₀_pos idxI)).apply_symm_apply
                    ⟨(u.1, 0), u.2, Metric.mem_closedBall_self zero_le_one⟩
                  exact congrArg (fun z => z.1.1) h1
                rw [hcap])
            have hcongr : relHMap (stdDiskBdry_subset 2) (Set.subset_univ ({southPole 2} : Set (stdSphere 2)))
                (colMap.comp ((⟨Set.inclusion Set.subset_union_left, continuous_inclusion _⟩ :
                  C(reg23A3Bare ctrl n rad, reg23A3 ctrl n rad)).comp
                  (reg23Core2Map ctrl n rad k)))
                (fun a => hcolMap_A0 ⟨_, reg23Core2Map_bdry ctrl n rad k a⟩) 2 =
                relHMap (stdDiskBdry_subset 2) (Set.subset_univ ({southPole 2} : Set (stdSphere 2)))
                  ptRadialCollapse2DiskMap ptRadialCollapse2DiskMap_bdry 2 := by
              unfold relHMap; congr 1
              exact pairMapToSSetPairHom_congr (stdDiskBdry_subset 2)
                (Set.subset_univ ({southPole 2} : Set (stdSphere 2))) hmap_eq _ _
            exact (ConcreteCategory.congr_hom hcongr _).trans ptRadialCollapse2_on_gen
          · rw [ite_eq_right hki]
            have hne_idx : (⟨k.1.1, k.2⟩ : Σ m, Fin (c₂ m)) ≠ idxI := fun h => hki (by
              rcases k with ⟨⟨m₁, hm₁⟩, a₁⟩; rcases i with ⟨⟨m₂, hm₂⟩, a₂⟩
              injection h with hm ha; subst hm; exact Sigma.ext rfl ha)
            -- Factors through `{southPole 2}` (whose relative homology `relH Subset.rfl 2` is zero)!
            let cMap : C(stdDisk 2, ({southPole 2} : Set (stdSphere 2))) :=
              ContinuousMap.const (stdDisk 2) ⟨southPole 2, rfl⟩
            have hfac_map : colMap.comp ((⟨Set.inclusion Set.subset_union_left, continuous_inclusion _⟩ :
                C(reg23A3Bare ctrl n rad, reg23A3 ctrl n rad)).comp
                (reg23Core2Map ctrl n rad k)) =
                (⟨Set.inclusion (Set.subset_univ ({southPole 2} : Set (stdSphere 2))),
                  continuous_inclusion _⟩ : C(({southPole 2} : Set (stdSphere 2)), (Set.univ : Set (stdSphere 2)))).comp cMap :=
              ContinuousMap.ext fun u => Subtype.ext (by
                change handleCollapse2Ext R idxI _ = southPole 2
                let q_u : ModelH2 := (modelH2HomeoHandleBox (R.lo_r₀_pos ⟨k.1.1, k.2⟩)).symm
                  ⟨(u.1, 0), u.2, Metric.mem_closedBall_self zero_le_one⟩
                have hval_u : (reg23Core2Map ctrl n rad k u).1 = ((R.lo.h2Chart ⟨k.1.1, k.2⟩).symm q_u).1.1 := rfl
                have hlo_u : (reg23Core2Map ctrl n rad k u).1 ∈ R.C.lower :=
                  hval_u ▸ ((R.lo.h2Chart ⟨k.1.1, k.2⟩).symm q_u).1.2
                rw [handleCollapse2Ext_apply_lower R idxI _ hlo_u]
                have hmem_k : (⟨(reg23Core2Map ctrl n rad k u).1, hlo_u⟩ : R.C.lower) ∈ R.lo.H2 ⟨k.1.1, k.2⟩ := by
                  have : (⟨(reg23Core2Map ctrl n rad k u).1, hlo_u⟩ : R.C.lower) =
                      ((R.lo.h2Chart ⟨k.1.1, k.2⟩).symm q_u).1 := Subtype.ext hval_u
                  rw [this]; exact ((R.lo.h2Chart ⟨k.1.1, k.2⟩).symm q_u).2
                change handleCollapse2 R idxI ⟨(reg23Core2Map ctrl n rad k u).1, hlo_u⟩ = southPole 2
                exact handleCollapse2_apply_other_H2 R hne_idx hmem_k)
            have hcongr : relHMap (stdDiskBdry_subset 2) (Set.subset_univ ({southPole 2} : Set (stdSphere 2)))
                (colMap.comp ((⟨Set.inclusion Set.subset_union_left, continuous_inclusion _⟩ :
                  C(reg23A3Bare ctrl n rad, reg23A3 ctrl n rad)).comp
                  (reg23Core2Map ctrl n rad k)))
                (fun a => hcolMap_A0 ⟨_, reg23Core2Map_bdry ctrl n rad k a⟩) 2 =
                relHMap (stdDiskBdry_subset 2) (Subset.rfl : ({southPole 2} : Set (stdSphere 2)) ⊆ {southPole 2})
                  cMap (fun _ => rfl) 2 ≫
                relHMap (Subset.rfl : ({southPole 2} : Set (stdSphere 2)) ⊆ {southPole 2})
                  (Set.subset_univ ({southPole 2} : Set (stdSphere 2)))
                  ⟨Set.inclusion (Set.subset_univ _), continuous_inclusion _⟩ (fun a => a.2) 2 :=
              (show relHMap (stdDiskBdry_subset 2) (Set.subset_univ ({southPole 2} : Set (stdSphere 2)))
                  (colMap.comp ((⟨Set.inclusion Set.subset_union_left, continuous_inclusion _⟩ :
                    C(reg23A3Bare ctrl n rad, reg23A3 ctrl n rad)).comp
                    (reg23Core2Map ctrl n rad k)))
                  (fun a => hcolMap_A0 ⟨_, reg23Core2Map_bdry ctrl n rad k a⟩) 2 =
                relHMap (stdDiskBdry_subset 2) (Set.subset_univ ({southPole 2} : Set (stdSphere 2)))
                  ((⟨Set.inclusion (Set.subset_univ ({southPole 2} : Set (stdSphere 2))),
                    continuous_inclusion _⟩ : C(({southPole 2} : Set (stdSphere 2)), (Set.univ : Set (stdSphere 2)))).comp cMap)
                  (fun _ => rfl) 2 by
                unfold relHMap; congr 1
                exact pairMapToSSetPairHom_congr (stdDiskBdry_subset 2)
                  (Set.subset_univ ({southPole 2} : Set (stdSphere 2))) hfac_map _ _).trans
              (relHMap_comp (stdDiskBdry_subset 2)
                (Subset.rfl : ({southPole 2} : Set (stdSphere 2)) ⊆ {southPole 2})
                (Set.subset_univ ({southPole 2} : Set (stdSphere 2)))
                cMap (fun _ => rfl)
                ⟨Set.inclusion (Set.subset_univ _), continuous_inclusion _⟩ (fun a => a.2) 2)
            refine (ConcreteCategory.congr_hom hcongr _).trans ?_
            have h0 : relHMap (stdDiskBdry_subset 2) (Subset.rfl : ({southPole 2} : Set (stdSphere 2)) ⊆ {southPole 2})
                cMap (fun _ => rfl) 2 ((diskPairHomologyIsoZ 2).inv (1 : ℤ)) = 0 :=
              eq_zero_of_isZero (relH_refl_isZero ({southPole 2} : Set (stdSphere 2)) 2) _
            change (relHMap _ _ _ _ 2).hom (relHMap _ _ _ _ 2 ((diskPairHomologyIsoZ 2).inv (1 : ℤ))) = 0
            rw [h0, map_zero]
        have hΦ_LHS : Φ_i rhs_val = (f_coeff i * ptRadialCollapse2Sign) • genS2 := by
          rw [hrhs_expand]
          refine (map_sum Φ_i.hom (fun k => f_coeff k • reg23CoreGen2 ctrl n rad k) Finset.univ).trans ?_
          rw [Finset.sum_eq_single i]
          · refine (map_zsmul Φ_i.hom (f_coeff i) (reg23CoreGen2 ctrl n rad i)).trans ?_
            change f_coeff i • Φ_i (reg23CoreGen2 ctrl n rad i) = _
            rw [hΦ_core2 i, ite_eq_left rfl, mul_smul]
          · intro k _ hne
            refine (map_zsmul Φ_i.hom (f_coeff k) (reg23CoreGen2 ctrl n rad k)).trans ?_
            change f_coeff k • Φ_i (reg23CoreGen2 ctrl n rad k) = 0
            rw [hΦ_core2 k, ite_eq_right hne, smul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
        -- Compute RHS: `Φ_i (F.diff 2 (reg23CoreGen3 ctrl n rad j))` via `tripleδ_eq_pairδ_comp_pairπ` + `handleCollapse2_attaching_degree`!
        let core3Full : C(stdDisk 3, reg23A4 ctrl n rad) :=
          (⟨Set.inclusion Set.subset_union_left, continuous_inclusion _⟩ :
            C(reg23A4Bare ctrl n rad, reg23A4 ctrl n rad)).comp
            (reg23Core3Map ctrl n rad j)
        have hcore3Full_bdry : ∀ a : stdDiskBdry 3, (core3Full ⟨a.1, stdDiskBdry_subset 3 a.2⟩).1 ∈ reg23A3 ctrl n rad :=
          reg23Core3Map_bdry ctrl n rad j
        let core3Bdry : C(stdSphere 2, reg23A3 ctrl n rad) :=
          ⟨fun θ => ⟨(core3Full ⟨θ.1, stdDiskBdry_subset 3 θ.2⟩).1, hcore3Full_bdry θ⟩,
            (continuous_subtype_val.comp (core3Full.continuous.comp (continuous_inclusion (stdDiskBdry_subset 3)))).subtype_mk hcore3Full_bdry⟩
        have hcore3_eq : reg23CoreGen3 ctrl n rad j =
            relHMap (stdDiskBdry_subset 3) (F.mono 3 4 (by decide)) core3Full hcore3Full_bdry 3
              ((diskPairHomologyIsoZ 3).inv (1 : ℤ)) :=
          ConcreteCategory.congr_hom
            (relHMap_comp_relHomologyMap (stdDiskBdry_subset 3)
              (Set.subset_union_left : reg23A3 ctrl n rad ⊆ reg23A4Bare ctrl n rad)
              (F.mono 3 4 (by decide)) Subset.rfl Set.subset_union_left
              (reg23Core3Map ctrl n rad j) (reg23Core3Map_bdry ctrl n rad j) 3)
            ((diskPairHomologyIsoZ 3).inv (1 : ℤ))
        have hΦ_RHS : Φ_i rhs_val =
            (annularFramingOrientSign orient (beltAnn idxI) *
              annularAlgInter orient (beltAnn idxI) (attAnn idxJ) (hfin idxI idxJ)) • genS2 := by
          -- `F.diff 2 = tripleδ = pairδ ≫ pairπ`
          have htd : tripleδ (F.mono 2 3 (by decide)) (F.mono 3 4 (by decide)) 3 2 rfl =
              (topSSetPair (F.mono 3 4 (by decide))).homologyδ ZAb₀ 3 2 rfl ≫
                (topSSetPair (F.mono 2 3 (by decide))).homologyπ ZAb₀ 2 :=
            tripleδ_eq_pairδ_comp_pairπ (F.mono 2 3 (by decide)) (F.mono 3 4 (by decide)) 3 2 rfl
          have hstep1 : Φ_i rhs_val =
              Φ_i ((topSSetPair (F.mono 2 3 (by decide))).homologyπ ZAb₀ 2
                ((topSSetPair (F.mono 3 4 (by decide))).homologyδ ZAb₀ 3 2 rfl
                  (relHMap (stdDiskBdry_subset 3) (F.mono 3 4 (by decide)) core3Full hcore3Full_bdry 3
                    ((diskPairHomologyIsoZ 3).inv (1 : ℤ))))) := by
            dsimp only [rhs_val]
            rw [hcore3_eq]
            exact congrArg Φ_i (ConcreteCategory.congr_hom htd _)
          have hstep2 : (topSSetPair (F.mono 3 4 (by decide))).homologyδ ZAb₀ 3 2 rfl
              (relHMap (stdDiskBdry_subset 3) (F.mono 3 4 (by decide)) core3Full hcore3Full_bdry 3
                ((diskPairHomologyIsoZ 3).inv (1 : ℤ))) =
              singHMap core3Bdry 2
                ((topSSetPair (stdDiskBdry_subset 3)).homologyδ ZAb₀ 3 2 rfl
                  ((diskPairHomologyIsoZ 3).inv (1 : ℤ))) :=
            ConcreteCategory.congr_hom
              (relHMap_comp_homologyδ (stdDiskBdry_subset 3) (F.mono 3 4 (by decide)) core3Full hcore3Full_bdry 3 2 rfl)
              ((diskPairHomologyIsoZ 3).inv (1 : ℤ))
          have hstep3 : ∀ x : singH (reg23A3 ctrl n rad) 2,
              Φ_i ((topSSetPair (F.mono 2 3 (by decide))).homologyπ ZAb₀ 2 x) =
                (topSSetPair (Set.subset_univ ({southPole 2} : Set (stdSphere 2)))).homologyπ ZAb₀ 2
                  (singHMap colMap 2 x) := fun x =>
            ConcreteCategory.congr_hom
              (homologyπ_comp_relHMap (F.mono 2 3 (by decide))
                (Set.subset_univ ({southPole 2} : Set (stdSphere 2))) colMap hcolMap_A0 2) x
          -- Collapse `δ (diskPairHomologyIsoZ 3).inv 1 = (sphereHomologyTopIsoZ 2 _).inv 1`!
          have hδ_D3 : (topSSetPair (stdDiskBdry_subset 3)).homologyδ ZAb₀ 3 2 rfl
              ((diskPairHomologyIsoZ 3).inv (1 : ℤ)) = (sphereHomologyTopIsoZ 2 (by decide)).inv (1 : ℤ) := by
            have h1 : (sphereHomologyTopIsoZ 2 (by decide)).hom
                ((topSSetPair (stdDiskBdry_subset 3)).homologyδ ZAb₀ 3 2 rfl
                  ((diskPairHomologyIsoZ 3).inv (1 : ℤ))) = (1 : ℤ) :=
              ConcreteCategory.congr_hom (diskPairHomologyIsoZ 3).inv_hom_id (1 : ℤ)
            have h2 := congrArg (sphereHomologyTopIsoZ 2 (by decide)).inv h1
            have hcancel := ConcreteCategory.congr_hom (sphereHomologyTopIsoZ 2 (by decide)).hom_inv_id
              ((topSSetPair (stdDiskBdry_subset 3)).homologyδ ZAb₀ 3 2 rfl ((diskPairHomologyIsoZ 3).inv (1 : ℤ)))
            exact hcancel.symm.trans h2
          -- Rewrite `singHMap core3Bdry 2 ≫ singHMap colMap 2` as `singHMap (colMap ∘ core3Bdry) 2`!
          let fSph : C(stdSphere 2, stdSphere 2) :=
            (handleCollapse2 R idxI).comp ⟨R.lo.topEmb ∘ (attAnn idxJ).core,
              R.lo.continuous_topEmb.comp (attAnn idxJ).core.continuous⟩
          have hcomp_sph : colMap.comp core3Bdry =
              (⟨(Homeomorph.Set.univ (stdSphere 2)).symm, (Homeomorph.Set.univ (stdSphere 2)).symm.continuous⟩ :
                C(stdSphere 2, (Set.univ : Set (stdSphere 2)))).comp fSph :=
            ContinuousMap.ext fun θ => Subtype.ext (by
              change handleCollapse2Ext R idxI _ = handleCollapse2 R idxI (R.lo.topEmb ((attAnn idxJ).core θ))
              let q3 : ModelH3 := (modelH3HomeoHandleBox (R.hi_r₀_pos idxJ)).symm
                ⟨(θ.1, 0), stdDiskBdry_subset 3 θ.2, Metric.mem_closedBall_self zero_le_one⟩
              have hq3_cap : modelH3ToDiskCap (R.hi_r₀_pos idxJ) q3 =
                  (⟨θ.1, stdDiskBdry_subset 3 θ.2⟩, ⟨0, Metric.mem_closedBall_self zero_le_one⟩) := by
                have h1 := (modelH3HomeoHandleBox (R.hi_r₀_pos idxJ)).apply_symm_apply
                  ⟨(θ.1, 0), stdDiskBdry_subset 3 θ.2, Metric.mem_closedBall_self zero_le_one⟩
                exact Prod.ext (Subtype.ext (congrArg (fun z => z.1.1) h1)) (Subtype.ext (congrArg (fun z => z.1.2) h1))
              have hA3 : q3.1 ∈ ModelAttach3 :=
                (modelH3ToDiskCap_mem_ModelAttach3 (R.hi_r₀_pos idxJ) q3).mp (by rw [hq3_cap]; exact θ.2)
              have hatt_eq : (R.hi.attach3 idxJ ⟨q3.1, hA3⟩).1 = (attAnn idxJ).core θ := by
                rw [R.hiAtt_eq_hiTube idxJ ⟨q3.1, hA3⟩, ← hhiTube_core idxJ θ]
                have h1 : (modelH3ToDiskCap (R.hi_r₀_pos idxJ) q3).1.1 = θ.1 := congrArg (fun z => z.1.1) hq3_cap
                have h2 : (modelH3ToDiskCap (R.hi_r₀_pos idxJ) q3).2.1 = 0 := congrArg (fun z => z.2.1) hq3_cap
                congr 1; exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
              have hval_pt : (core3Bdry θ).1 = (R.C.collarHomeo.symm ((attAnn idxJ).core θ, 1)).1 := by
                change ((R.hi.h3Chart idxJ).symm q3).1.1 = _
                rw [← hatt_eq, ← R.U_bot.uCol_zero_mem_collar _, ← R.hi_bot_eq _]
                exact congrArg Subtype.val (R.hi.botEmb_attach3 idxJ ⟨q3.1, hA3⟩).symm
              have hcol_pt : (core3Bdry θ).1 ∈ R.C.collar := hval_pt ▸ (R.C.collarHomeo.symm _).2
              rw [handleCollapse2Ext_apply_collar R idxI _ hcol_pt]
              have hm_eq : (R.C.collarHomeo ⟨(core3Bdry θ).1, hcol_pt⟩).1 = (attAnn idxJ).core θ := by
                have hsub : (⟨(core3Bdry θ).1, hcol_pt⟩ : R.C.collar) =
                    R.C.collarHomeo.symm ((attAnn idxJ).core θ, 1) := Subtype.ext hval_pt
                rw [hsub, R.C.collarHomeo.apply_symm_apply]
              rw [hm_eq])
          have hmerge : (topSSetPair (Set.subset_univ ({southPole 2} : Set (stdSphere 2)))).homologyπ ZAb₀ 2
              (singHMap colMap 2 (singHMap core3Bdry 2 ((sphereHomologyTopIsoZ 2 (by decide)).inv (1 : ℤ)))) =
              sphereSingletonPairIso.hom (singHMap fSph 2 ((sphereHomologyTopIsoZ 2 (by decide)).inv (1 : ℤ))) := by
            have hcc : singHMap colMap 2 (singHMap core3Bdry 2 ((sphereHomologyTopIsoZ 2 (by decide)).inv (1 : ℤ))) =
                singHMap (colMap.comp core3Bdry) 2 ((sphereHomologyTopIsoZ 2 (by decide)).inv (1 : ℤ)) :=
              (ConcreteCategory.congr_hom (singHMap_comp core3Bdry colMap 2) _).symm
            rw [hcc, hcomp_sph]
            have hcc2 := ConcreteCategory.congr_hom
              (singHMap_comp fSph
                (⟨(Homeomorph.Set.univ (stdSphere 2)).symm, (Homeomorph.Set.univ (stdSphere 2)).symm.continuous⟩ :
                  C(stdSphere 2, (Set.univ : Set (stdSphere 2)))) 2)
              ((sphereHomologyTopIsoZ 2 (by decide)).inv (1 : ℤ))
            rw [hcc2]
            rfl
          rw [hstep1, hstep2, hstep3, hδ_D3, hmerge]
          -- Evaluate `singHMap fSph 2 ((sphereHomologyTopIsoZ 2 _).inv 1) = sphereDegree fSph • (sphereHomologyTopIsoZ 2 _).inv 1`!
          have hdeg_act : singHMap fSph 2 ((sphereHomologyTopIsoZ 2 (by decide)).inv (1 : ℤ)) =
              sphereDegree 2 (by decide) fSph • (sphereHomologyTopIsoZ 2 (by decide)).inv (1 : ℤ) := by
            have h1 : (sphereHomologyTopIsoZ 2 (by decide)).hom
                (singHMap fSph 2 ((sphereHomologyTopIsoZ 2 (by decide)).inv (1 : ℤ))) =
                sphereDegree 2 (by decide) fSph := rfl
            have h2 := congrArg (sphereHomologyTopIsoZ 2 (by decide)).inv h1
            have hc := ConcreteCategory.congr_hom (sphereHomologyTopIsoZ 2 (by decide)).hom_inv_id
              (singHMap fSph 2 ((sphereHomologyTopIsoZ 2 (by decide)).inv (1 : ℤ)))
            have h3 : singHMap fSph 2 ((sphereHomologyTopIsoZ 2 (by decide)).inv (1 : ℤ)) =
                (sphereHomologyTopIsoZ 2 (by decide)).inv (sphereDegree 2 (by decide) fSph) := hc.symm.trans h2
            rw [h3]
            have hsm := map_zsmul (sphereHomologyTopIsoZ 2 (by decide)).inv.hom
              (sphereDegree 2 (by decide) fSph) (1 : ℤ)
            simpa [zsmul_eq_mul] using hsm
          rw [hdeg_act, map_zsmul]
          congr 1
          exact handleCollapse2_attaching_degree_eq_orientSign_mul_annularAlgInter
            R orient beltAnn attAnn cS hcS_pos hcS_le hloTube_eq idxI idxJ
            (hS_inj idxI) (hS_open idxI) (hS_bij idxI) (hfin idxI idxJ) (hTrans idxI idxJ)
        -- Equate LHS and RHS and cancel `genS2` (via `sphereSingletonPairIso` and `sphereHomologyTopIsoZ 2`)!
        have hEq_gen : (f_coeff i * ptRadialCollapse2Sign) • genS2 =
            (annularFramingOrientSign orient (beltAnn idxI) *
              annularAlgInter orient (beltAnn idxI) (attAnn idxJ) (hfin idxI idxJ)) • genS2 :=
          hΦ_LHS.symm.trans hΦ_RHS
        let backIso := sphereSingletonPairIso.symm.trans (sphereHomologyTopIsoZ 2 (by decide))
        have hback_gen : backIso.hom genS2 = (1 : ℤ) := by
          dsimp only [backIso, genS2]
          change ((sphereHomologyTopIsoZ 2 (by decide)).inv ≫
            sphereSingletonPairIso.hom ≫ sphereSingletonPairIso.inv ≫
            (sphereHomologyTopIsoZ 2 (by decide)).hom) (1 : ℤ) = 1
          rw [← Category.assoc sphereSingletonPairIso.hom, Iso.hom_inv_id, Category.id_comp, Iso.inv_hom_id]
          rfl
        have hcoeff_mul : f_coeff i * ptRadialCollapse2Sign =
            annularFramingOrientSign orient (beltAnn idxI) *
              annularAlgInter orient (beltAnn idxI) (attAnn idxJ) (hfin idxI idxJ) := by
          have h1 := congrArg backIso.hom hEq_gen
          rw [map_zsmul, map_zsmul, hback_gen, zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_one] at h1
          exact h1
        dsimp only [entrySigned, sgn2]
        have hsq := ptRadialCollapse2Sign_sq
        calc f_coeff i = (f_coeff i * ptRadialCollapse2Sign) * ptRadialCollapse2Sign := by
              rw [mul_assoc, hsq, mul_one]
          _ = (annularFramingOrientSign orient (beltAnn idxI) *
                annularAlgInter orient (beltAnn idxI) (attAnn idxJ) (hfin idxI idxJ)) * ptRadialCollapse2Sign := by
              rw [hcoeff_mul]
          _ = ptRadialCollapse2Sign * annularFramingOrientSign orient (beltAnn idxI) *
                annularAlgInter orient (beltAnn idxI) (attAnn idxJ) (hfin idxI idxJ) := by ring
      -- Reassemble `rhs_val = reg23Iso2 ctrl n rad ⟨d3_signed (slabGen c₃ j.1.1 j.2), _⟩`!
      change rhs_val = _
      rw [hrhs_expand, reg23Iso2_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcoeff_eq i, hd3_eval]
    -- Lift from generators to arbitrary `z : supportedWithinSubgroup c₃ n rad` by linearity!
    have hzv : z.1 = ∑ j : WindowIdx c₃ n rad, z.1 j.1.1 j.2 • slabGen c₃ j.1.1 j.2 :=
      (congrArg Subtype.val ((windowIdxEquivSupported c₃ n rad).symm_apply_apply z)).symm
    have hL : (reg23WindowFiltration ctrl n rad).diff 2 (reg23Iso3 ctrl n rad z) =
        ∑ j : WindowIdx c₃ n rad, z.1 j.1.1 j.2 •
          (reg23WindowFiltration ctrl n rad).diff 2 (reg23CoreGen3 ctrl n rad j) := by
      rw [reg23Iso3_apply]
      change ((reg23WindowFiltration ctrl n rad).diff 2).hom _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => map_zsmul _ _ _
    have hR : reg23Iso2 ctrl n rad ⟨d3_signed z.1, supportedWithin_map_of_hasSpread hd3_spread z.2⟩ =
        ∑ j : WindowIdx c₃ n rad, z.1 j.1.1 j.2 •
          reg23Iso2 ctrl n rad ⟨d3_signed (slabGen c₃ j.1.1 j.2),
            supportedWithin_map_of_hasSpread hd3_spread
              (supportedWithin_slabGen_of_mem_Icc c₃ n rad j.1.1 j.2 j.1.2)⟩ := by
      have hsub_eq : (⟨d3_signed z.1, supportedWithin_map_of_hasSpread hd3_spread z.2⟩ :
            supportedWithinSubgroup c₂ n (rad + 3 * ctrl.K)) =
          ∑ j : WindowIdx c₃ n rad, z.1 j.1.1 j.2 •
            (⟨d3_signed (slabGen c₃ j.1.1 j.2),
              supportedWithin_map_of_hasSpread hd3_spread
                (supportedWithin_slabGen_of_mem_Icc c₃ n rad j.1.1 j.2 j.1.2)⟩ :
              supportedWithinSubgroup c₂ n (rad + 3 * ctrl.K)) := by
        apply Subtype.ext
        change d3_signed z.1 = (supportedWithinSubgroup c₂ n (rad + 3 * ctrl.K)).subtype (∑ j, _)
        conv_lhs => rw [hzv, map_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_zsmul, map_zsmul]; rfl
      rw [hsub_eq, map_sum]
      refine Finset.sum_congr rfl fun j _ => map_zsmul _ _ _
    rw [hL, hR]
    refine Finset.sum_congr rfl fun j _ => congrArg (z.1 j.1.1 j.2 • ·) (hgen_eq j)
  -- Step 4: Direct controlled `LinearEquiv` `E_signed : GradedFreeZ c₃ ≃ₗ[ℤ] GradedFreeZ c₂` via `controlled_filtration_exactness_5d`!
  let Δ : ℕ := 14 * ctrl.K + 4
  have hd3_inj : Function.Injective d3_signed := by
    intro x y hxy
    let z : GradedFreeZ c₃ := x - y
    have hdz : d3_signed z = 0 := by dsimp only [z]; rw [map_sub, hxy, sub_self]
    let rad : ℕ := z.support.sup id
    have hz : SupportedWithin 0 rad z := fun m hm => by
      by_contra hne
      have hle : m ≤ rad := Finset.le_sup (f := id) (DFinsupp.mem_support_iff.mpr hne)
      have habs : (rad : ℤ) < |(m : ℤ) - (0 : ℤ)| := hm
      rw [sub_zero, abs_of_nonneg (Int.natCast_nonneg m)] at habs
      omega
    have hEx := controlled_filtration_exactness_5d
      (reg23WindowFiltration ctrl 0 rad) (reg23WindowFiltration ctrl 0 (rad + Δ))
      (reg23WindowFiltration_sub ctrl (by omega : rad ≤ rad + Δ))
      (reg23WindowFiltration_isHandleConcentrated ctrl 0 rad)
      (reg23WindowFiltration_isHandleConcentrated ctrl 0 (rad + Δ))
      (reg23WindowFiltration_retraction_vanishes ctrl hδ_small L₀ hL₀_track 0 rad)
    have hcyc : (reg23WindowFiltration ctrl 0 rad).diff 2 (reg23Iso3 ctrl 0 rad ⟨z, hz⟩) = 0 := by
      rw [hdiff_eq 0 rad ⟨z, hz⟩]
      have h0 : (⟨d3_signed z, supportedWithin_map_of_hasSpread hd3_spread hz⟩ :
          supportedWithinSubgroup c₂ 0 (rad + 3 * ctrl.K)) = 0 := Subtype.ext hdz
      rw [h0, map_zero]
    obtain ⟨wH, hwH⟩ := hEx.2.1 2 (reg23Iso3 ctrl 0 rad ⟨z, hz⟩) hcyc
    have hwH0 : wH = 0 := eq_zero_of_isZero (isZero_relHomology_self (reg23A4 ctrl 0 (rad + Δ)) 4) wH
    rw [hwH0, map_zero] at hwH
    have hmono := reg23Iso3_mono ctrl (by omega : rad ≤ rad + Δ) ⟨z, hz⟩
    have hzero : (⟨z, supportedWithin_mono (by omega) hz⟩ : supportedWithinSubgroup c₃ 0 (rad + Δ)) = 0 :=
      (reg23Iso3 ctrl 0 (rad + Δ)).injective (hmono.symm.trans (hwH.symm.trans (map_zero _).symm))
    exact sub_eq_zero.mp (congrArg Subtype.val hzero)
  have hd3_surj_ctrl : ∀ (n : ℕ) (a : Fin (c₂ n)),
      ∃ w : GradedFreeZ c₃, SupportedWithin n Δ w ∧ d3_signed w = slabGen c₂ n a := by
    intro n a
    have hEx := controlled_filtration_exactness_5d
      (reg23WindowFiltration ctrl n 0) (reg23WindowFiltration ctrl n (0 + Δ))
      (reg23WindowFiltration_sub ctrl (by omega : 0 ≤ 0 + Δ))
      (reg23WindowFiltration_isHandleConcentrated ctrl n 0)
      (reg23WindowFiltration_isHandleConcentrated ctrl n (0 + Δ))
      (reg23WindowFiltration_retraction_vanishes ctrl hδ_small L₀ hL₀_track n 0)
    let e_na : supportedWithinSubgroup c₂ n (0 + 3 * ctrl.K) :=
      ⟨slabGen c₂ n a, supportedWithin_slabGen_of_mem_Icc c₂ n (0 + 3 * ctrl.K) n a
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
    have hcyc : (reg23WindowFiltration ctrl n 0).diff 1 (reg23Iso2 ctrl n 0 e_na) = 0 :=
      eq_zero_of_isZero (isZero_relHomology_self (reg23A0 ctrl n 0) 1) _
    obtain ⟨wH, hwH⟩ := hEx.2.1 1 (reg23Iso2 ctrl n 0 e_na) hcyc
    let w := (reg23Iso3 ctrl n (0 + Δ)).symm wH
    refine ⟨w.1, fun m hm => w.2 m (by simpa only [zero_add] using hm), ?_⟩
    have h1 := hdiff_eq n (0 + Δ) w
    change (reg23WindowFiltration ctrl n (0 + Δ)).diff 2 wH =
      relHomologyMap ((reg23WindowFiltration ctrl n 0).mono 2 3 (by decide))
        ((reg23WindowFiltration ctrl n (0 + Δ)).mono 2 3 (by decide))
        (reg23WindowFiltration_sub ctrl (by omega : 0 ≤ 0 + Δ) 2)
        (reg23WindowFiltration_sub ctrl (by omega : 0 ≤ 0 + Δ) 3) 2
        (reg23Iso2 ctrl n 0 e_na) at hwH
    rw [(reg23Iso3 ctrl n (0 + Δ)).apply_symm_apply wH, hwH,
      reg23Iso2_mono ctrl (by omega : 0 ≤ 0 + Δ) e_na] at h1
    exact congrArg Subtype.val ((reg23Iso2 ctrl n (0 + Δ)).injective h1.symm)
  choose invGen hinvGen_supp hinvGen_eq using hd3_surj_ctrl
  let invMap : GradedFreeZ c₂ →ₗ[ℤ] GradedFreeZ c₃ :=
    DirectSum.toModule ℤ ℕ (GradedFreeZ c₃) fun n =>
      LinearMap.lsum ℤ (fun _ : Fin (c₂ n) => ℤ) ℤ fun a =>
        LinearMap.toSpanSingleton ℤ (GradedFreeZ c₃) (invGen n a)
  have hinvMap_gen : ∀ n a, invMap (slabGen c₂ n a) = invGen n a := fun n a => by
    change invMap (DirectSum.lof ℤ ℕ (fun k => Fin (c₂ k) → ℤ) n (Pi.single a (1 : ℤ))) = invGen n a
    dsimp only [invMap]
    rw [DirectSum.toModule_lof]
    change (LinearMap.lsum ℤ (fun _ : Fin (c₂ n) => ℤ) ℤ fun a' =>
      LinearMap.toSpanSingleton ℤ (GradedFreeZ c₃) (invGen n a')) (Pi.single a (1 : ℤ)) = invGen n a
    simp [LinearMap.toSpanSingleton_apply]
  have hinvMap_spread : HasSpread Δ invMap := by
    intro n m v hm
    have hv : DirectSum.of (fun k => Fin (c₂ k) → ℤ) n v =
        ∑ a : Fin (c₂ n), v a • slabGen c₂ n a := by
      ext k j
      have hev : (∑ a : Fin (c₂ n), v a • slabGen c₂ n a) k =
          ∑ a : Fin (c₂ n), (v a • slabGen c₂ n a) k :=
        map_sum (DirectSum.component ℤ (ℕ) (fun r => Fin (c₂ r) → ℤ) k) _ _
      rw [hev, Finset.sum_apply]
      by_cases hkn : k = n
      · subst hkn
        rw [DirectSum.of_eq_same, Finset.sum_eq_single j]
        · change v j = (v j • (slabGen c₂ k j) k) j
          simp [slabGen, DirectSum.of_eq_same, Pi.single_eq_same]
        · intro a _ hne
          change (v a • (slabGen c₂ k a) k) j = 0
          simp [slabGen, DirectSum.of_eq_same, Pi.single_eq_of_ne hne.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      · rw [DirectSum.of_eq_of_ne (β := fun r => Fin (c₂ r) → ℤ) n k v hkn]
        symm
        refine Finset.sum_eq_zero fun a _ => ?_
        have h0 : (slabGen c₂ n a) k = 0 :=
          DirectSum.of_eq_of_ne (β := fun r => Fin (c₂ r) → ℤ) n k _ hkn
        change (v a • (slabGen c₂ n a) k) j = 0; rw [h0, smul_zero]; rfl
    rw [hv, map_sum]
    have hev : (∑ a : Fin (c₂ n), invMap (v a • slabGen c₂ n a)) m =
        ∑ a : Fin (c₂ n), (invMap (v a • slabGen c₂ n a)) m :=
      map_sum (DirectSum.component ℤ (ℕ) (fun r => Fin (c₃ r) → ℤ) m) _ _
    rw [hev]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [map_zsmul, hinvMap_gen]
    have h0 := hinvGen_supp n a m hm
    change v a • (invGen n a) m = 0
    rw [h0, smul_zero]
  have hd3_right : ∀ x, d3_signed (invMap x) = x := by
    have hEq : d3_signed.comp invMap = LinearMap.id :=
      gradedFreeZ_linearMap_ext_slabGen fun n a => by
        change d3_signed (invMap (slabGen c₂ n a)) = slabGen c₂ n a
        rw [hinvMap_gen, hinvGen_eq]
    exact fun x => LinearMap.congr_fun hEq x
  have hd3_left : ∀ y, invMap (d3_signed y) = y := fun y =>
    hd3_inj (hd3_right (d3_signed y))
  let E_signed : GradedFreeZ c₃ ≃ₗ[ℤ] GradedFreeZ c₂ :=
    LinearEquiv.ofLinearMap d3_signed invMap (LinearMap.ext hd3_right) (LinearMap.ext hd3_left)
  -- Step 5: Unwind `sgn2`, apply `(σ₂, σ₃)`, rebin at `D_bin = Δ`, and run `controlled_handle_slides_to_delta`!
  let D_bin : ℕ := Δ
  have hD_pos : 0 < D_bin := by dsimp only [D_bin, Δ]; omega
  have hE_signed_fwd : HasSpread D_bin E_signed.toLinearMap :=
    fun n m v hm => hd3_spread n m v (lt_of_le_of_lt (Int.ofNat_le.mpr (by dsimp only [D_bin, Δ]; omega)) hm)
  have hE_signed_inv : HasSpread D_bin E_signed.symm.toLinearMap := hinvMap_spread
  let σ₂_tot : (Σ n : ℕ, Fin (c₂ n)) → ℤ := fun i => sgn2 i * σ₂ i
  have hσ₂_tot : ∀ i, σ₂_tot i * σ₂_tot i = 1 := fun i => by
    dsimp only [σ₂_tot]; nlinarith [hsgn2_sq i, hσ₂ i]
  let E_32 : GradedFreeZ c₃ ≃ₗ[ℤ] GradedFreeZ c₂ :=
    ((gradedSignEquiv σ₃ hσ₃).trans E_signed).trans (gradedSignEquiv σ₂_tot hσ₂_tot)
  have hE_32_fwd : HasSpread D_bin E_32.toLinearMap :=
    hasSpread_comp_of_sign E_signed hE_signed_fwd σ₃ hσ₃ σ₂_tot hσ₂_tot
  have hE_32_inv : HasSpread D_bin E_32.symm.toLinearMap := by
    have hsymm : E_32.symm =
        ((gradedSignEquiv σ₂_tot hσ₂_tot).trans E_signed.symm).trans (gradedSignEquiv σ₃ hσ₃) := by
      refine LinearEquiv.ext fun v => ?_; rfl
    rw [hsymm]
    exact hasSpread_comp_of_sign E_signed.symm hE_signed_inv σ₂_tot hσ₂_tot σ₃ hσ₃
  have hE_signed_entry : ∀ x y,
      pairingMatrixEntry E_signed.toLinearMap x y =
        sgn2 y * annularAlgInter orient (beltAnn y) (attAnn x) (hfin y x) := fun x y => by
    unfold pairingMatrixEntry
    change (d3_signed (slabGen c₃ x.1 x.2)) y.1 y.2 = _
    exact hd3_eval x.1 x.2 y.1 y.2
  have hE_32_entry : ∀ x y,
      pairingMatrixEntry E_32.toLinearMap x y =
        σ₃ x * annularAlgInter orient (beltAnn y) (attAnn x) (hfin y x) * σ₂ y := fun x y => by
    rw [pairingMatrixEntry_signConj E_signed σ₃ hσ₃ σ₂_tot hσ₂_tot, hE_signed_entry]
    dsimp only [σ₂_tot]
    have hsq := hsgn2_sq y
    calc σ₃ x * (sgn2 y * σ₂ y) * (sgn2 y * annularAlgInter orient (beltAnn y) (attAnn x) (hfin y x))
        = (sgn2 y * sgn2 y) * (σ₃ x * annularAlgInter orient (beltAnn y) (attAnn x) (hfin y x) * σ₂ y) := by ring
      _ = σ₃ x * annularAlgInter orient (beltAnn y) (attAnn x) (hfin y x) * σ₂ y := by rw [hsq, one_mul]
  let S_32 : SpreadOneIso (rebinRank D_bin c₃) (rebinRank D_bin c₂) :=
    rebin_to_spreadOneIso hD_pos E_32 hE_32_fwd hE_32_inv
  obtain ⟨U₂, V₃, perm₃₂, hsp₃₂, hdiag₃₂⟩ := controlled_handle_slides_to_delta S_32
  let E_23 : GradedFreeZ c₂ ≃ₗ[ℤ] GradedFreeZ c₃ :=
    gradedTransposeEquiv D_bin E_32 hE_32_fwd hE_32_inv
  have hE_23_fwd : HasSpread D_bin E_23.toLinearMap :=
    hasSpread_gradedTransposeEquiv_fwd D_bin E_32 hE_32_fwd hE_32_inv
  have hE_23_inv : HasSpread D_bin E_23.symm.toLinearMap :=
    hasSpread_gradedTransposeEquiv_inv D_bin E_32 hE_32_fwd hE_32_inv
  let S_23 : SpreadOneIso (rebinRank D_bin c₂) (rebinRank D_bin c₃) :=
    rebin_to_spreadOneIso hD_pos E_23 hE_23_fwd hE_23_inv
  obtain ⟨U₃, V₂, perm₂₃, hsp₂₃, hdiag₂₃⟩ := controlled_handle_slides_to_delta S_23
  refine ⟨D_bin, hD_pos, ?_, ?_⟩
  · refine ⟨S_32, U₂, V₃, perm₃₂, fun x y => ?_, hsp₃₂, hdiag₃₂⟩
    rw [pairingMatrixEntry_rebin_to_spreadOneIso hD_pos E_32 hE_32_fwd hE_32_inv x y, hE_32_entry]
  · refine ⟨S_23, U₃, V₂, perm₂₃, fun x y => ?_, hsp₂₃, hdiag₂₃⟩
    rw [pairingMatrixEntry_rebin_to_spreadOneIso hD_pos E_23 hE_23_fwd hE_23_inv x y,
      pairingMatrixEntry_gradedTransposeEquiv D_bin E_32 hE_32_fwd hE_32_inv, hE_32_entry]
    ring

end ExtendedCollapseBoundary

/-! ## Part 5 — Concrete Non-Vacuity Witness -/

section NonVacuity

/-- **Concrete Non-Vacuity Witness**:
Verifies unconditionally that `ptRadialCollapse2Sign` is `±1` (`ε_pt² = 1`) and that
`handleAttach_homology_pack` instantiates non-vacuously on a single concrete 2-handle
`(handleBox 2 3, stdDiskBdry 2 × stdDisk 3)` with `H_j = 0` (`j ≠ 2`) and `H₂ ≃+ (Unit → ℤ)`! -/
theorem nonvacuity_regular23_handle_homology_to_slides :
    ptRadialCollapse2Sign * ptRadialCollapse2Sign = 1 ∧
    ∃ e : (Unit → ℤ) ≃+
        relHomology (Set.subset_union_left :
          (stdDiskBdry 2 ×ˢ stdDisk 3 : Set (EucN 2 × EucN 3)) ⊆
            (stdDiskBdry 2 ×ˢ stdDisk 3) ∪ ⋃ _ : Unit, handleBox 2 3) 2,
      e (fun _ => 1) ≠ 0 := by
  refine ⟨ptRadialCollapse2Sign_sq, ?_⟩
  have hA_cl : IsClosed (stdDiskBdry 2 ×ˢ stdDisk 3 : Set (EucN 2 × EucN 3)) :=
    Metric.isClosed_sphere.prod Metric.isClosed_closedBall
  have hH_cl : ∀ _ : Unit, IsClosed (handleBox 2 3) := fun _ =>
    Metric.isClosed_closedBall.prod Metric.isClosed_closedBall
  have hH_disj : Pairwise (Disjoint on fun _ : Unit => handleBox 2 3) := fun a b h =>
    False.elim (h (Subsingleton.elim a b))
  have hAttach : ∀ (_ : Unit) (x : handleBox 2 3),
      x.1 ∈ (stdDiskBdry 2 ×ˢ stdDisk 3 : Set (EucN 2 × EucN 3)) ↔
        (Homeomorph.refl (handleBox 2 3) x).1.1 ∈ stdDiskBdry 2 := fun _ x =>
    ⟨fun hx => hx.1, fun hx => ⟨hx, x.2.2⟩⟩
  obtain ⟨_, e, _⟩ := handleAttach_homology_pack hA_cl hH_cl hH_disj
    (fun _ => Homeomorph.refl (handleBox 2 3)) hAttach
  refine ⟨e, fun h0 => ?_⟩
  have h1 : (fun _ : Unit => (1 : ℤ)) = 0 := e.injective (h0.trans (map_zero e).symm)
  exact one_ne_zero (congrFun h1 ())

end NonVacuity

end Poincare4DModern.Outer
