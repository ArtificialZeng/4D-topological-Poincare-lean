import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Decomposition.USC
import Submission.P4D.Poincare4DModern.Core.CantorDesignCombinatorics
import Submission.P4D.Poincare4DModern.Core.SkyscraperDesignGeometry
import Submission.P4D.Poincare4DModern.Core.RedBloodCell

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Explicit Standard 2-Handle Design and Red-Blood-Cell Holes⁺ Decomposition (BKKPR §§28.1, 28.4–28.6)

This module constructs **unconditionally** (with zero unproved hypotheses and zero `sorry`) the
standard 2-handle half of the skyscraper design and holes⁺ decomposition in `D² × D²`:

1. **Section 1 — Standard 2-Handle Coordinates & Collar Characterization**:
   - Characterizes the attaching collar `stdAttachingCollar := Set.range (Function.uncurry collarMinus)`
     (definitionally equal to `C₋(∂₋H × [0, 1])`) by `2 / 3 ≤ ‖(p.1 : Euc 2)‖`, and identifies
     `handleCoreOpen = (stdAttachingCollar ∪ HandleBoundary)ᶜ = {p | ‖p.1‖ < 2/3 ∧ ‖p.2‖ < 1}`.
   - Provides the Euclidean coordinate homeomorphism `euc4HomeoEuc2Prod : Euc 4 ≃ₜ Euc 2 × Euc 2`
     and the embedding `handleToEuc4 : ClosedUnitBall 2 × ClosedUnitBall 2 → Euc 4`, proving
     `dist_le_dist_handleToEuc4` and `interior_preimage_handleToEuc4_of_subset_open`.

2. **Section 2 — Exact Interior/Closure of `ModelRBC` & Scaled Red Blood Cells in `D² × D²`**:
   - Proves `interior_modelRBC_eq : interior ModelRBC = ModelRBCTorusOpen`,
     `closure_modelRBCTorusOpen_eq : closure ModelRBCTorusOpen = ModelRBCTorus`, and
     `modelRBCDisc_disjoint_interior_modelRBC` (so the entire red-blood-cell disc `ModelRBCDisc`
     lies in `ModelRBC \ interior ModelRBC`, matching BKKPR §28.5).
   - For any open 4-ball `Metric.ball c ρ` mapping into `handleCoreOpen`, constructs the scaled
     red blood cell `scaledRBCHandle c ρ ⊆ D² × D²` and proves `IsRedBloodCell`, diameter bound
     `Metric.diam (scaledRBCHandle c ρ) ≤ ρ`, exact interior characterization, and avoidance of
     `stdAttachingCollar ∪ HandleBoundary`.

3. **Section 3 — General Red-Blood-Cell Design Constructor (`StandardHandleRBCData`)**:
   - Defines `StandardHandleRBCData ι` packaging every standard-handle requirement of
     `SkyscraperDesignPackage` (closed `Design_H`, boundary/collar containment, nullity,
     `IsRedBloodCell`, collar/boundary avoidance, complement cover, non-empty design intersection,
     and local avoidance) together with `indexEquiv`, `H_plus_isUSC`,
     `isNowhereDense_singularImage`, and `alpha_shrink` (via
     `RedBloodCell.null_redBloodCell_decomposition_shrinks`).
   - Proves **`standardHandleRBCData_of_separated_balls`** for any family of pairwise disjoint
     open 4-balls in `handleCoreOpen` whose radii tend to `0`.

4. **Section 4 — Canonical Cantor-Parametrized Perturbed Red-Blood-Cell Family (BKKPR §§28.4–28.5)**:
   - For **any** finite multiplicity function `branch : FinWord → ℕ`, places `branch w` pairwise
     disjoint red blood cells `holesRBC branch ⟨w, j⟩` inside the open middle-third radial shell
     `gapShell w = {p | ‖p.1‖ < 2/3 ∧ ‖p.2‖ ∈ handleGapInterval w}`.
   - Constructs `standardHolesDecomp branch`, `standardDesignH branch`, and
     `canonicalStandardHandleDesign branch : StandardHandleRBCData (Σ w : FinWord, Fin (branch w))`.
   - Proves Cantor solid-torus inclusion (`cantorSolidTorus_subset_standardDesignH`, BKKPR §28.4.2),
     perturbed-radius shell confinement (`exists_perturbed_shell_confinement`, BKKPR Lemma 28.17,
     Scholium 28.18, Lemma 28.19 via `exists_cantor_perturbation_pairs` and
     `perturbed_radius_confinement`), Cantor-slice separation (`holesRBC_separated_by_cantorSolidTorus`,
     BKKPR Lemma 28.2), the unconditional α-shrink (`alpha_shrink_canonicalStandardHandleDesign`,
     BKKPR Proposition 28.21), and nowhere-density of the singular image
     (`isNowhereDense_singularImage_canonicalStandardHandleDesign`, BKKPR Proposition 28.23).
-/

set_option autoImplicit false

noncomputable section

open scoped Topology
open Set Metric Topology Poincare4DModern.Decomposition

namespace Poincare4DModern.Core

/-! ## Section 1: Standard 2-Handle Collar Coordinates and `Euc 4` Embedding -/

/-- The attaching collar `C₋(∂₋H × [0, 1]) ⊆ D² × D²` (definitionally equal to
`Set.range (Function.uncurry collarMinus)`). -/
def stdAttachingCollar : Set (ClosedUnitBall 2 × ClosedUnitBall 2) :=
  Set.range (Function.uncurry collarMinus)

lemma isClosed_stdAttachingCollar : IsClosed stdAttachingCollar := by
  have : CompactSpace attachingBoundaryH :=
    isCompact_iff_compactSpace.mp isClosed_attachingBoundaryH.isCompact
  exact (isCompact_range collarMinus_isEmbedding.continuous).isClosed

/-- Exact radial coordinate characterization of `stdAttachingCollar = C₋(∂₋H × [0, 1])`:
a point `p ∈ D² × D²` lies in the attaching collar iff `2 / 3 ≤ ‖p.1‖`. -/
theorem mem_stdAttachingCollar_iff (p : ClosedUnitBall 2 × ClosedUnitBall 2) :
    p ∈ stdAttachingCollar ↔ (2 / 3 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := by
  constructor
  · rintro ⟨⟨q, t⟩, rfl⟩
    change (2 / 3 : ℝ) ≤ ‖(1 - (t : ℝ) / 3) • q.1.1.1‖
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hpos : 0 ≤ 1 - (t : ℝ) / 3 := by linarith
    have hq : ‖q.1.1.1‖ = 1 := q.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos, hq, mul_one]
    linarith
  · intro hge
    set r : ℝ := ‖(p.1 : Euc 2)‖
    have hr_le : r ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    have hr_pos : 0 < r := by linarith
    let u : Euc 2 := r⁻¹ • (p.1 : Euc 2)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, inv_mul_cancel₀ hr_pos.ne']
    let q : attachingBoundaryH :=
      ⟨(⟨u, mem_closedBall_zero_iff.mpr hu_norm.le⟩, p.2), hu_norm⟩
    let t : unitInterval := ⟨3 * (1 - r), by constructor <;> linarith⟩
    refine ⟨(q, t), ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      change (1 - (3 * (1 - r)) / 3) • (r⁻¹ • (p.1 : Euc 2)) = (p.1 : Euc 2)
      have h1 : 1 - 3 * (1 - r) / 3 = r := by ring
      rw [h1, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    · rfl

lemma mem_handleBoundary_iff (p : ClosedUnitBall 2 × ClosedUnitBall 2) :
    p ∈ HandleBoundary ↔ ‖(p.1 : Euc 2)‖ = 1 ∨ ‖(p.2 : Euc 2)‖ = 1 := by
  simp only [HandleBoundary, UnitSphere, mem_ofPred_eq, mem_sphere_zero_iff_norm]

/-- Open interior core of `D² × D²` avoiding `stdAttachingCollar ∪ HandleBoundary`. -/
def handleCoreOpen : Set (ClosedUnitBall 2 × ClosedUnitBall 2) :=
  {p | ‖(p.1 : Euc 2)‖ < 2 / 3 ∧ ‖(p.2 : Euc 2)‖ < 1}

lemma handleCoreOpen_eq_compl :
    handleCoreOpen = (stdAttachingCollar ∪ HandleBoundary)ᶜ := by
  ext p
  simp only [handleCoreOpen, mem_ofPred_eq, mem_compl_iff, mem_union, mem_stdAttachingCollar_iff,
    mem_handleBoundary_iff, not_or, not_le]
  have h1 : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  have h2 : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
  constructor
  · rintro ⟨hp1, hp2⟩
    exact ⟨hp1, ne_of_lt (by linarith), ne_of_lt hp2⟩
  · rintro ⟨hp1, _, hp2⟩
    exact ⟨hp1, lt_of_le_of_ne h2 hp2⟩

lemma isOpen_handleCoreOpen : IsOpen handleCoreOpen := by
  rw [handleCoreOpen_eq_compl]
  exact (isClosed_stdAttachingCollar.union isClosed_handleBoundary).isOpen_compl

/-- Coordinate map `Euc 2 × Euc 2 → Euc 4`. -/
def euc2ProdToEuc4 (p : Euc 2 × Euc 2) : Euc 4 :=
  mkEuc4 (p.1 0) (p.1 1) (p.2 0) (p.2 1)

/-- Coordinate map `Euc 4 → Euc 2 × Euc 2`. -/
def euc4ToEuc2Prod (x : Euc 4) : Euc 2 × Euc 2 :=
  (mkEuc2 (x 0) (x 1), mkEuc2 (x 2) (x 3))

@[simp] lemma euc4ToEuc2Prod_euc2ProdToEuc4 (p : Euc 2 × Euc 2) :
    euc4ToEuc2Prod (euc2ProdToEuc4 p) = p := by
  apply Prod.ext <;> (apply PiLp.ext; intro i; fin_cases i <;> rfl)

@[simp] lemma euc2ProdToEuc4_euc4ToEuc2Prod (x : Euc 4) :
    euc2ProdToEuc4 (euc4ToEuc2Prod x) = x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

lemma continuous_euc2ProdToEuc4 : Continuous euc2ProdToEuc4 := by
  have h : Continuous (fun p : Euc 2 × Euc 2 => ![p.1 0, p.1 1, p.2 0, p.2 1]) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_fst
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_fst
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_snd
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_snd
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp h

lemma continuous_euc4ToEuc2Prod : Continuous euc4ToEuc2Prod := by
  refine Continuous.prodMk ?_ ?_
  · have h : Continuous (fun x : Euc 4 => ![x 0, x 1]) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0
      · exact PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 1
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp h
  · have h : Continuous (fun x : Euc 4 => ![x 2, x 3]) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 2
      · exact PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp h

/-- Canonical coordinate homeomorphism `Euc 4 ≃ₜ Euc 2 × Euc 2`. -/
def euc4HomeoEuc2Prod : Euc 4 ≃ₜ Euc 2 × Euc 2 where
  toFun := euc4ToEuc2Prod
  invFun := euc2ProdToEuc4
  left_inv := euc2ProdToEuc4_euc4ToEuc2Prod
  right_inv := euc4ToEuc2Prod_euc2ProdToEuc4
  continuous_toFun := continuous_euc4ToEuc2Prod
  continuous_invFun := continuous_euc2ProdToEuc4

lemma euc4ToEuc2Prod_sub (x y : Euc 4) :
    euc4ToEuc2Prod (x - y) = ((euc4ToEuc2Prod x).1 - (euc4ToEuc2Prod y).1,
      (euc4ToEuc2Prod x).2 - (euc4ToEuc2Prod y).2) := by
  apply Prod.ext <;> (apply PiLp.ext; intro i; fin_cases i <;> rfl)

lemma norm_fst_euc4ToEuc2Prod_eq_rXY (x : Euc 4) :
    ‖(euc4ToEuc2Prod x).1‖ = rXY x := by
  have hsq : ‖(euc4ToEuc2Prod x).1‖ ^ 2 = (rXY x) ^ 2 := by
    rw [euc2_norm_sq, rXY_sq]
    rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (rXY_nonneg x)).mp hsq

lemma norm_snd_euc4ToEuc2Prod_eq_sZW (x : Euc 4) :
    ‖(euc4ToEuc2Prod x).2‖ = sZW x := by
  have hsq : ‖(euc4ToEuc2Prod x).2‖ ^ 2 = (sZW x) ^ 2 := by
    rw [euc2_norm_sq, sZW_sq]
    rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (sZW_nonneg x)).mp hsq

lemma norm_fst_euc4ToEuc2Prod_le (x : Euc 4) :
    ‖(euc4ToEuc2Prod x).1‖ ≤ ‖x‖ := by
  rw [norm_fst_euc4ToEuc2Prod_eq_rXY]
  exact rXY_le_norm x

lemma norm_snd_euc4ToEuc2Prod_le (x : Euc 4) :
    ‖(euc4ToEuc2Prod x).2‖ ≤ ‖x‖ := by
  rw [norm_snd_euc4ToEuc2Prod_eq_sZW]
  exact sZW_le_norm x

lemma dist_fst_euc4ToEuc2Prod_le (x y : Euc 4) :
    dist (euc4ToEuc2Prod x).1 (euc4ToEuc2Prod y).1 ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have h := norm_fst_euc4ToEuc2Prod_le (x - y)
  simpa [euc4ToEuc2Prod_sub] using h

lemma dist_snd_euc4ToEuc2Prod_le (x y : Euc 4) :
    dist (euc4ToEuc2Prod x).2 (euc4ToEuc2Prod y).2 ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have h := norm_snd_euc4ToEuc2Prod_le (x - y)
  simpa [euc4ToEuc2Prod_sub] using h

/-- Canonical topological embedding `D² × D² ↪ Euc 4`. -/
def handleToEuc4 (p : ClosedUnitBall 2 × ClosedUnitBall 2) : Euc 4 :=
  euc2ProdToEuc4 (p.1.1, p.2.1)

lemma isEmbedding_handleToEuc4 : Topology.IsEmbedding handleToEuc4 :=
  euc4HomeoEuc2Prod.symm.isEmbedding.comp
    (Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.subtypeVal)

lemma euc4ToEuc2Prod_handleToEuc4 (p : ClosedUnitBall 2 × ClosedUnitBall 2) :
    euc4ToEuc2Prod (handleToEuc4 p) = (p.1.1, p.2.1) :=
  euc4ToEuc2Prod_euc2ProdToEuc4 (p.1.1, p.2.1)

lemma dist_le_dist_handleToEuc4 (p q : ClosedUnitBall 2 × ClosedUnitBall 2) :
    dist p q ≤ dist (handleToEuc4 p) (handleToEuc4 q) := by
  rw [Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq]
  refine max_le ?_ ?_
  · simpa [euc4ToEuc2Prod_handleToEuc4] using
      dist_fst_euc4ToEuc2Prod_le (handleToEuc4 p) (handleToEuc4 q)
  · simpa [euc4ToEuc2Prod_handleToEuc4] using
      dist_snd_euc4ToEuc2Prod_le (handleToEuc4 p) (handleToEuc4 q)

lemma mem_range_handleToEuc4_of_norm_le {x : Euc 4}
    (h1 : ‖(euc4ToEuc2Prod x).1‖ ≤ 1) (h2 : ‖(euc4ToEuc2Prod x).2‖ ≤ 1) :
    x ∈ Set.range handleToEuc4 := by
  refine ⟨(⟨(euc4ToEuc2Prod x).1, mem_closedBall_zero_iff.mpr h1⟩,
    ⟨(euc4ToEuc2Prod x).2, mem_closedBall_zero_iff.mpr h2⟩), ?_⟩
  exact euc2ProdToEuc4_euc4ToEuc2Prod x

/-- If `S ⊆ U ⊆ Set.range handleToEuc4` with `U` open in `Euc 4`, then taking interiors commutes
with pulling back along `handleToEuc4`. -/
lemma interior_preimage_handleToEuc4_of_subset_open {S U : Set (Euc 4)}
    (hU : IsOpen U) (hSU : S ⊆ U) (hU_range : U ⊆ Set.range handleToEuc4) :
    interior (handleToEuc4 ⁻¹' S) = handleToEuc4 ⁻¹' (interior S) := by
  apply Subset.antisymm
  · obtain ⟨G, hG_open, hG_eq⟩ :=
      isEmbedding_handleToEuc4.isOpen_iff.mp (isOpen_interior (s := handleToEuc4 ⁻¹' S))
    intro p hp
    have hpG : handleToEuc4 p ∈ G := by
      change p ∈ handleToEuc4 ⁻¹' G
      rwa [hG_eq]
    have hpU : handleToEuc4 p ∈ U := hSU (interior_subset (s := handleToEuc4 ⁻¹' S) hp)
    have hGU_sub : G ∩ U ⊆ S := by
      rintro y ⟨hyG, hyU⟩
      obtain ⟨q, rfl⟩ := hU_range hyU
      have hq_int : q ∈ interior (handleToEuc4 ⁻¹' S) := by
        rw [← hG_eq]
        exact hyG
      exact interior_subset (s := handleToEuc4 ⁻¹' S) hq_int
    exact interior_maximal hGU_sub (hG_open.inter hU) ⟨hpG, hpU⟩
  · exact interior_maximal (preimage_mono interior_subset)
      (isOpen_interior.preimage isEmbedding_handleToEuc4.continuous)

/-! ## Section 2: Exact Topology of `ModelRBC` and Scaled Red Blood Cells in `D² × D²` -/

/-- The open solid-torus core `Int(S¹ × D³)` of the standard model red blood cell `ModelRBC`. -/
def ModelRBCTorusOpen : Set (Euc 4) :=
  {x : Euc 4 | rbcA < rXY x ∧ rXY x < rbcA + rbcRho ∧ sZW x < rbcRho}

lemma isOpen_modelRBCTorusOpen : IsOpen ModelRBCTorusOpen := by
  have h1 : IsOpen {x : Euc 4 | rbcA < rXY x} := isOpen_lt continuous_const continuous_rXY
  have h2 : IsOpen {x : Euc 4 | rXY x < rbcA + rbcRho} :=
    isOpen_lt continuous_rXY continuous_const
  have h3 : IsOpen {x : Euc 4 | sZW x < rbcRho} := isOpen_lt continuous_sZW continuous_const
  exact h1.inter (h2.inter h3)

lemma modelRBCTorusOpen_subset_modelRBCTorus : ModelRBCTorusOpen ⊆ ModelRBCTorus := by
  rintro x ⟨h1, h2, h3⟩
  exact ⟨h1.le, h2.le, h3.le⟩

lemma modelRBCTorusOpen_subset_modelRBC : ModelRBCTorusOpen ⊆ ModelRBC :=
  modelRBCTorusOpen_subset_modelRBCTorus.trans modelRBCTorus_subset_modelRBC

lemma nonempty_modelRBCTorusOpen : ModelRBCTorusOpen.Nonempty := by
  let x : Euc 4 := mkEuc4 (rbcA + rbcRho / 2) 0 0 0
  refine ⟨x, ?_, ?_, ?_⟩
  · have hr : rXY x = rbcA + rbcRho / 2 := by
      unfold rXY x
      simp only [mkEuc4_apply_0, mkEuc4_apply_1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      exact Real.sqrt_sq (by linarith [rbcA_pos, rbcRho_pos])
    rw [hr]
    linarith [rbcRho_pos]
  · have hr : rXY x = rbcA + rbcRho / 2 := by
      unfold rXY x
      simp only [mkEuc4_apply_0, mkEuc4_apply_1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      exact Real.sqrt_sq (by linarith [rbcA_pos, rbcRho_pos])
    rw [hr]
    linarith [rbcRho_pos]
  · have hs : sZW x = 0 := by simp [sZW, x]
    rw [hs]
    exact rbcRho_pos

/-- Exact interior of `ModelRBC` in `ℝ⁴`: it equals the open solid torus `ModelRBCTorusOpen`
(excluding the entire red-blood-cell disc `ModelRBCDisc` and the torus boundary). -/
theorem interior_modelRBC_eq : interior ModelRBC = ModelRBCTorusOpen := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hball_rbc : Metric.ball x δ ⊆ ModelRBC := hball.trans interior_subset
    have hx_rbc : x ∈ ModelRBC := interior_subset hx
    -- (1) Show `rbcA < rXY x`.
    have hr_gt : rbcA < rXY x := by
      by_contra hle
      push Not at hle
      by_cases hlt : rXY x < rbcA
      · let t : ℝ := δ / 2
        have ht : 0 < t := half_pos hδ
        let z : Euc 4 := mkEuc4 (x 0) (x 1) (if x 2 = 0 then t else x 2) (x 3)
        have hdist : dist z x < δ := by
          rw [dist_eq_norm]
          have hsq : ‖z - x‖ ^ 2 ≤ t ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
            simp only [PiLp.sub_apply, z, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2,
              mkEuc4_apply_3, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, zero_add, add_zero]
            split_ifs with h2
            · rw [h2, sub_zero, Real.norm_eq_abs, abs_of_pos ht]
            · simp [sq_nonneg t]
          have hnorm_le : ‖z - x‖ ≤ t := (sq_le_sq₀ (norm_nonneg _) ht.le).mp hsq
          dsimp only [t] at hnorm_le
          linarith
        have hz_rbc : z ∈ ModelRBC := hball_rbc (Metric.mem_ball.mpr hdist)
        have hz_r : rXY z = rXY x := by simp [rXY, z]
        have hz2 : z 2 ≠ 0 := by
          change (if x 2 = 0 then t else x 2) ≠ 0
          split_ifs with h2
          · exact ht.ne'
          · exact h2
        rcases hz_rbc with ⟨_, h2, _⟩ | ⟨hr, _, _⟩
        · exact hz2 h2
        · linarith
      · have hreq : rXY x = rbcA := le_antisymm hle (not_lt.mp hlt)
        let t : ℝ := min (δ / 4) (rbcA / 2)
        have ht : 0 < t := lt_min (by linarith) (half_pos rbcA_pos)
        have ht_le_a : t < rbcA := lt_of_le_of_lt (min_le_right _ _) (half_lt_self rbcA_pos)
        let lam : ℝ := (rbcA - t) / rbcA
        have hlam_pos : 0 < lam := div_pos (by linarith) rbcA_pos
        let z : Euc 4 := mkEuc4 (lam * x 0) (lam * x 1) (if x 2 = 0 then t else x 2) (x 3)
        have hdist : dist z x < δ := by
          rw [dist_eq_norm]
          have hsq : ‖z - x‖ ^ 2 ≤ 2 * t ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
            simp only [PiLp.sub_apply, z, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2,
              mkEuc4_apply_3, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, add_zero, Real.norm_eq_abs, sq_abs]
            have hxy : (lam * x 0 - x 0) ^ 2 + (lam * x 1 - x 1) ^ 2 = t ^ 2 := by
              have hxy0 : (x 0) ^ 2 + (x 1) ^ 2 = rbcA ^ 2 := by rw [← rXY_sq, hreq]
              have hsub : lam - 1 = -(t / rbcA) := by
                dsimp only [lam]
                field_simp [rbcA_pos.ne']
                ring
              calc
                (lam * x 0 - x 0) ^ 2 + (lam * x 1 - x 1) ^ 2
                    = (lam - 1) ^ 2 * ((x 0) ^ 2 + (x 1) ^ 2) := by ring
                _ = (-(t / rbcA)) ^ 2 * rbcA ^ 2 := by rw [hsub, hxy0]
                _ = t ^ 2 := by field_simp [rbcA_pos.ne']
            have hz2_le : ((if x 2 = 0 then t else x 2) - x 2) ^ 2 ≤ t ^ 2 := by
              split_ifs with h2
              · rw [h2, sub_zero]
              · simp [sq_nonneg t]
            linarith
          have hnorm_lt : ‖z - x‖ < 2 * t := by
            have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
            have hlt_sq : ‖z - x‖ ^ 2 < (2 * t) ^ 2 := by
              have h4 : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
              linarith
            exact (sq_lt_sq₀ (norm_nonneg _) (by linarith)).mp hlt_sq
          have ht4 : t ≤ δ / 4 := min_le_left _ _
          linarith
        have hz_rbc : z ∈ ModelRBC := hball_rbc (Metric.mem_ball.mpr hdist)
        have hz_r : rXY z = rbcA - t := by
          unfold rXY z
          simp only [mkEuc4_apply_0, mkEuc4_apply_1]
          have hxy : (lam * x 0) ^ 2 + (lam * x 1) ^ 2 = (rbcA - t) ^ 2 := by
            have hxy0 : (x 0) ^ 2 + (x 1) ^ 2 = rbcA ^ 2 := by rw [← rXY_sq, hreq]
            calc
              (lam * x 0) ^ 2 + (lam * x 1) ^ 2 = lam ^ 2 * ((x 0) ^ 2 + (x 1) ^ 2) := by ring
              _ = ((rbcA - t) / rbcA) ^ 2 * rbcA ^ 2 := by rw [hxy0]
              _ = (rbcA - t) ^ 2 := by field_simp [rbcA_pos.ne']
          rw [hxy, Real.sqrt_sq (by linarith)]
        have hz2 : z 2 ≠ 0 := by
          change (if x 2 = 0 then t else x 2) ≠ 0
          split_ifs with h2
          · exact ht.ne'
          · exact h2
        rcases hz_rbc with ⟨_, h2, _⟩ | ⟨hr, _, _⟩
        · exact hz2 h2
        · linarith
    -- Hence `x ∈ ModelRBCTorus`.
    have hx_torus : x ∈ ModelRBCTorus := by
      rcases hx_rbc with ⟨hr, _, _⟩ | ht
      · linarith
      · exact ht
    -- (2) Show `rXY x < rbcA + rbcRho`.
    have hr_lt : rXY x < rbcA + rbcRho := by
      refine lt_of_le_of_ne hx_torus.2.1 ?_
      intro hreq
      have hr_pos : 0 < rXY x := lt_trans rbcA_pos hr_gt
      let t : ℝ := δ / 2
      have ht : 0 < t := half_pos hδ
      let lam : ℝ := (rXY x + t) / rXY x
      let z : Euc 4 := mkEuc4 (lam * x 0) (lam * x 1) (x 2) (x 3)
      have hdist : dist z x < δ := by
        rw [dist_eq_norm]
        have hsq : ‖z - x‖ ^ 2 = t ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp only [PiLp.sub_apply, z, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2,
            mkEuc4_apply_3, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, add_zero, Real.norm_eq_abs, sq_abs]
          have hxy0 : (x 0) ^ 2 + (x 1) ^ 2 = (rXY x) ^ 2 := (rXY_sq x).symm
          have hsub : lam - 1 = t / rXY x := by
            dsimp only [lam]
            field_simp [hr_pos.ne']
            ring
          calc
            (lam * x 0 - x 0) ^ 2 + (lam * x 1 - x 1) ^ 2
                = (lam - 1) ^ 2 * ((x 0) ^ 2 + (x 1) ^ 2) := by ring
            _ = (t / rXY x) ^ 2 * (rXY x) ^ 2 := by rw [hsub, hxy0]
            _ = t ^ 2 := by field_simp [hr_pos.ne']
        have hnorm : ‖z - x‖ = t := (sq_eq_sq₀ (norm_nonneg _) ht.le).mp hsq
        dsimp only [t] at hnorm
        linarith
      have hz_rbc : z ∈ ModelRBC := hball_rbc (Metric.mem_ball.mpr hdist)
      have hz_r : rXY z = rXY x + t := by
        change Real.sqrt ((lam * x 0) ^ 2 + (lam * x 1) ^ 2) = rXY x + t
        have hxy0 : (x 0) ^ 2 + (x 1) ^ 2 = (rXY x) ^ 2 := (rXY_sq x).symm
        have hxy : (lam * x 0) ^ 2 + (lam * x 1) ^ 2 = (rXY x + t) ^ 2 := by
          calc
            (lam * x 0) ^ 2 + (lam * x 1) ^ 2 = lam ^ 2 * ((x 0) ^ 2 + (x 1) ^ 2) := by ring
            _ = ((rXY x + t) / rXY x) ^ 2 * (rXY x) ^ 2 := by rw [hxy0]
            _ = (rXY x + t) ^ 2 := by field_simp [hr_pos.ne']
        rw [hxy, Real.sqrt_sq (by linarith)]
      rcases hz_rbc with ⟨hr, _, _⟩ | ⟨_, hr, _⟩
      · linarith [rbcRho_pos]
      · linarith
    -- (3) Show `sZW x < rbcRho`.
    have hs_lt : sZW x < rbcRho := by
      refine lt_of_le_of_ne hx_torus.2.2 ?_
      intro hseq
      have hs_pos : 0 < sZW x := hseq ▸ rbcRho_pos
      let t : ℝ := δ / 2
      have ht : 0 < t := half_pos hδ
      let lam : ℝ := (sZW x + t) / sZW x
      let z : Euc 4 := mkEuc4 (x 0) (x 1) (lam * x 2) (lam * x 3)
      have hdist : dist z x < δ := by
        rw [dist_eq_norm]
        have hsq : ‖z - x‖ ^ 2 = t ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp only [PiLp.sub_apply, z, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2,
            mkEuc4_apply_3, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, zero_add, Real.norm_eq_abs, sq_abs]
          have hzw0 : (x 2) ^ 2 + (x 3) ^ 2 = (sZW x) ^ 2 := (sZW_sq x).symm
          have hsub : lam - 1 = t / sZW x := by
            dsimp only [lam]
            field_simp [hs_pos.ne']
            ring
          calc
            (lam * x 2 - x 2) ^ 2 + (lam * x 3 - x 3) ^ 2
                = (lam - 1) ^ 2 * ((x 2) ^ 2 + (x 3) ^ 2) := by ring
            _ = (t / sZW x) ^ 2 * (sZW x) ^ 2 := by rw [hsub, hzw0]
            _ = t ^ 2 := by field_simp [hs_pos.ne']
        have hnorm : ‖z - x‖ = t := (sq_eq_sq₀ (norm_nonneg _) ht.le).mp hsq
        dsimp only [t] at hnorm
        linarith
      have hz_rbc : z ∈ ModelRBC := hball_rbc (Metric.mem_ball.mpr hdist)
      have hz_s : sZW z = sZW x + t := by
        change Real.sqrt ((lam * x 2) ^ 2 + (lam * x 3) ^ 2) = sZW x + t
        have hzw0 : (x 2) ^ 2 + (x 3) ^ 2 = (sZW x) ^ 2 := (sZW_sq x).symm
        have hzw : (lam * x 2) ^ 2 + (lam * x 3) ^ 2 = (sZW x + t) ^ 2 := by
          calc
            (lam * x 2) ^ 2 + (lam * x 3) ^ 2 = lam ^ 2 * ((x 2) ^ 2 + (x 3) ^ 2) := by ring
            _ = ((sZW x + t) / sZW x) ^ 2 * (sZW x) ^ 2 := by rw [hzw0]
            _ = (sZW x + t) ^ 2 := by field_simp [hs_pos.ne']
        rw [hzw, Real.sqrt_sq (by linarith)]
      rcases hz_rbc with ⟨_, h2, h3⟩ | ⟨_, _, hs⟩
      · have hz_s0 : sZW z = 0 := (sZW_eq_zero_iff z).mpr ⟨h2, h3⟩
        linarith
      · linarith
    exact ⟨hr_gt, hr_lt, hs_lt⟩
  · exact interior_maximal modelRBCTorusOpen_subset_modelRBC isOpen_modelRBCTorusOpen

/-- The closure of the open solid-torus core `ModelRBCTorusOpen` is `ModelRBCTorus`. -/
theorem closure_modelRBCTorusOpen_eq : closure ModelRBCTorusOpen = ModelRBCTorus := by
  apply Subset.antisymm
  · exact closure_minimal modelRBCTorusOpen_subset_modelRBCTorus isClosed_modelRBCTorus
  · intro x ⟨hr1, hr2, hs⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hr_pos : 0 < rXY x := lt_of_lt_of_le rbcA_pos hr1
    let t : ℝ := min (1 / 2) (ε / (4 * rbcRho))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by linarith [rbcRho_pos]))
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have ht_rho : t * rbcRho ≤ ε / 4 := by
      have h1 : t ≤ ε / (4 * rbcRho) := min_le_right _ _
      have hden : 0 < 4 * rbcRho := by linarith [rbcRho_pos]
      have h2 := (le_div_iff₀ hden).mp h1
      linarith
    let m : ℝ := rbcA + rbcRho / 2
    let r' : ℝ := (1 - t) * rXY x + t * m
    have hr'_gt : rbcA < r' := by
      have h1 : (1 - t) * rbcA ≤ (1 - t) * rXY x := mul_le_mul_of_nonneg_left hr1 (by linarith)
      have h2 : 0 < t * (rbcRho / 2) := mul_pos ht_pos (half_pos rbcRho_pos)
      dsimp only [r', m]
      linarith
    have hr'_lt : r' < rbcA + rbcRho := by
      have h1 : (1 - t) * rXY x ≤ (1 - t) * (rbcA + rbcRho) :=
        mul_le_mul_of_nonneg_left hr2 (by linarith)
      have h2 : 0 < t * (rbcRho / 2) := mul_pos ht_pos (half_pos rbcRho_pos)
      dsimp only [r', m]
      linarith
    have hr'_pos : 0 < r' := lt_trans rbcA_pos hr'_gt
    let z : Euc 4 := mkEuc4 ((r' / rXY x) * x 0) ((r' / rXY x) * x 1) ((1 - t) * x 2) ((1 - t) * x 3)
    refine ⟨z, ⟨?_, ?_, ?_⟩, ?_⟩
    · have hrz : rXY z = r' := by
        unfold rXY z
        simp only [mkEuc4_apply_0, mkEuc4_apply_1]
        have hxy0 : (x 0) ^ 2 + (x 1) ^ 2 = (rXY x) ^ 2 := (rXY_sq x).symm
        have hxy : ((r' / rXY x) * x 0) ^ 2 + ((r' / rXY x) * x 1) ^ 2 = r' ^ 2 := by
          calc
            ((r' / rXY x) * x 0) ^ 2 + ((r' / rXY x) * x 1) ^ 2
                = (r' / rXY x) ^ 2 * ((x 0) ^ 2 + (x 1) ^ 2) := by ring
            _ = (r' / rXY x) ^ 2 * (rXY x) ^ 2 := by rw [hxy0]
            _ = r' ^ 2 := by field_simp [hr_pos.ne']
        rw [hxy, Real.sqrt_sq hr'_pos.le]
      rwa [hrz]
    · have hrz : rXY z = r' := by
        unfold rXY z
        simp only [mkEuc4_apply_0, mkEuc4_apply_1]
        have hxy0 : (x 0) ^ 2 + (x 1) ^ 2 = (rXY x) ^ 2 := (rXY_sq x).symm
        have hxy : ((r' / rXY x) * x 0) ^ 2 + ((r' / rXY x) * x 1) ^ 2 = r' ^ 2 := by
          calc
            ((r' / rXY x) * x 0) ^ 2 + ((r' / rXY x) * x 1) ^ 2
                = (r' / rXY x) ^ 2 * ((x 0) ^ 2 + (x 1) ^ 2) := by ring
            _ = (r' / rXY x) ^ 2 * (rXY x) ^ 2 := by rw [hxy0]
            _ = r' ^ 2 := by field_simp [hr_pos.ne']
        rw [hxy, Real.sqrt_sq hr'_pos.le]
      rwa [hrz]
    · have hsz : sZW z = (1 - t) * sZW x := by
        change Real.sqrt (((1 - t) * x 2) ^ 2 + ((1 - t) * x 3) ^ 2) = (1 - t) * sZW x
        have hzw0 : (x 2) ^ 2 + (x 3) ^ 2 = (sZW x) ^ 2 := (sZW_sq x).symm
        have hzw : ((1 - t) * x 2) ^ 2 + ((1 - t) * x 3) ^ 2 = ((1 - t) * sZW x) ^ 2 := by
          calc
            ((1 - t) * x 2) ^ 2 + ((1 - t) * x 3) ^ 2
                = (1 - t) ^ 2 * ((x 2) ^ 2 + (x 3) ^ 2) := by ring
            _ = (1 - t) ^ 2 * (sZW x) ^ 2 := by rw [hzw0]
            _ = ((1 - t) * sZW x) ^ 2 := by ring
        rw [hzw, Real.sqrt_sq (mul_nonneg (by linarith) (sZW_nonneg x))]
      rw [hsz]
      have h1 : (1 - t) * sZW x ≤ (1 - t) * rbcRho := mul_le_mul_of_nonneg_left hs (by linarith)
      have h2 : 0 < t * rbcRho := mul_pos ht_pos rbcRho_pos
      linarith
    · rw [dist_comm, dist_eq_norm]
      have hsq : ‖z - x‖ ^ 2 = (r' - rXY x) ^ 2 + (t * sZW x) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [PiLp.sub_apply, z, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2,
          mkEuc4_apply_3, Real.norm_eq_abs, sq_abs]
        have hxy0 : (x 0) ^ 2 + (x 1) ^ 2 = (rXY x) ^ 2 := (rXY_sq x).symm
        have hzw0 : (x 2) ^ 2 + (x 3) ^ 2 = (sZW x) ^ 2 := (sZW_sq x).symm
        have h1 : (r' / rXY x * x 0 - x 0) ^ 2 + (r' / rXY x * x 1 - x 1) ^ 2 =
            (r' - rXY x) ^ 2 := by
          calc
            (r' / rXY x * x 0 - x 0) ^ 2 + (r' / rXY x * x 1 - x 1) ^ 2
                = (r' / rXY x - 1) ^ 2 * ((x 0) ^ 2 + (x 1) ^ 2) := by ring
            _ = (r' / rXY x - 1) ^ 2 * (rXY x) ^ 2 := by rw [hxy0]
            _ = (r' - rXY x) ^ 2 := by field_simp [hr_pos.ne']
        have h2 : ((1 - t) * x 2 - x 2) ^ 2 + ((1 - t) * x 3 - x 3) ^ 2 = (t * sZW x) ^ 2 := by
          calc
            ((1 - t) * x 2 - x 2) ^ 2 + ((1 - t) * x 3 - x 3) ^ 2
                = t ^ 2 * ((x 2) ^ 2 + (x 3) ^ 2) := by ring
            _ = t ^ 2 * (sZW x) ^ 2 := by rw [hzw0]
            _ = (t * sZW x) ^ 2 := by ring
        linarith
      have hdiff1 : |r' - rXY x| ≤ ε / 4 := by
        have hEq : r' - rXY x = t * (m - rXY x) := by dsimp only [r']; ring
        have hm_abs : |m - rXY x| ≤ rbcRho := by
          rw [abs_le]
          dsimp only [m]
          constructor <;> linarith [rbcRho_pos]
        rw [hEq, abs_mul, abs_of_pos ht_pos]
        calc
          t * |m - rXY x| ≤ t * rbcRho := mul_le_mul_of_nonneg_left hm_abs ht_pos.le
          _ ≤ ε / 4 := ht_rho
      have hdiff2 : t * sZW x ≤ ε / 4 := by
        calc
          t * sZW x ≤ t * rbcRho := mul_le_mul_of_nonneg_left hs ht_pos.le
          _ ≤ ε / 4 := ht_rho
      have hsq_lt : ‖z - x‖ ^ 2 < ε ^ 2 := by
        rw [hsq]
        have h1 : (r' - rXY x) ^ 2 ≤ (ε / 4) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hdiff1 2
        have h2 : (t * sZW x) ^ 2 ≤ (ε / 4) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg ht_pos.le (sZW_nonneg x)) hdiff2 2
        have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
        have h4 : (ε / 4) ^ 2 = ε ^ 2 / 16 := by ring
        linarith
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq_lt

lemma modelRBCDisc_disjoint_interior_modelRBC : Disjoint ModelRBCDisc (interior ModelRBC) := by
  rw [interior_modelRBC_eq, Set.disjoint_left]
  intro x hxDisc hxOpen
  linarith [hxDisc.1, hxOpen.1]

lemma zero_not_mem_interior_modelRBC : (0 : Euc 4) ∉ interior ModelRBC :=
  Set.disjoint_left.mp modelRBCDisc_disjoint_interior_modelRBC zero_mem_modelRBCDisc

/-- Affine scaling-and-translation homeomorphism `x ↦ c + ρ • x` on `Euc 4`. -/
def affineBallHomeo (c : Euc 4) {ρ : ℝ} (hρ : 0 < ρ) : Euc 4 ≃ₜ Euc 4 where
  toFun x := c + ρ • x
  invFun y := ρ⁻¹ • (y - c)
  left_inv x := by
    simp [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hρ.ne']
  right_inv y := by
    simp [smul_smul, mul_inv_cancel₀ hρ.ne']
  continuous_toFun := continuous_const.add (continuous_id.const_smul ρ)
  continuous_invFun := (continuous_id.sub continuous_const).const_smul ρ⁻¹

lemma affineBallHomeo_image_ball (c : Euc 4) {ρ r : ℝ} (hρ : 0 < ρ) :
    affineBallHomeo c hρ '' Metric.ball 0 r = Metric.ball c (ρ * r) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [Metric.mem_ball]
    change dist (c + ρ • x) c < ρ * r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    exact mul_lt_mul_of_pos_left hx hρ
  · intro hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    refine ⟨ρ⁻¹ • (y - c), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ,
        inv_mul_lt_iff₀ hρ]
      exact hy
    · exact (affineBallHomeo c hρ).apply_symm_apply y

lemma affineBallHomeo_image_closedBall (c : Euc 4) {ρ r : ℝ} (hρ : 0 < ρ) :
    affineBallHomeo c hρ '' Metric.closedBall 0 r = Metric.closedBall c (ρ * r) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [Metric.mem_closedBall]
    change dist (c + ρ • x) c ≤ ρ * r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    exact mul_le_mul_of_nonneg_left hx hρ.le
  · intro hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    refine ⟨ρ⁻¹ • (y - c), ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hρ, inv_mul_le_iff₀ hρ]
      exact hy
    · exact (affineBallHomeo c hρ).apply_symm_apply y

lemma affineBallHomeo_image_openUnitBall (c : Euc 4) {ρ : ℝ} (hρ : 0 < ρ) :
    affineBallHomeo c hρ '' OpenUnitBall 4 = Metric.ball c ρ := by
  simpa [OpenUnitBall] using affineBallHomeo_image_ball c (r := 1) hρ

/-- Scaled copy `(c + ρ • ModelRBC)` in `Euc 4`. -/
def scaledRBCEuc (c : Euc 4) (ρ : ℝ) : Set (Euc 4) :=
  (fun x : Euc 4 => c + ρ • x) '' ModelRBC

/-- Scaled red blood cell in `D² × D²` obtained by pulling back `scaledRBCEuc c ρ`. -/
def scaledRBCHandle (c : Euc 4) (ρ : ℝ) : Set (ClosedUnitBall 2 × ClosedUnitBall 2) :=
  handleToEuc4 ⁻¹' scaledRBCEuc c ρ

/-- The red-blood-cell 2-disc `D²` inside `scaledRBCHandle c ρ`. -/
def scaledRBCDiscHandle (c : Euc 4) (ρ : ℝ) : Set (ClosedUnitBall 2 × ClosedUnitBall 2) :=
  handleToEuc4 ⁻¹' ((fun x : Euc 4 => c + ρ • x) '' ModelRBCDisc)

/-- The solid 4-torus body `S¹ × D³` inside `scaledRBCHandle c ρ`. -/
def scaledRBCTorusHandle (c : Euc 4) (ρ : ℝ) : Set (ClosedUnitBall 2 × ClosedUnitBall 2) :=
  handleToEuc4 ⁻¹' ((fun x : Euc 4 => c + ρ • x) '' ModelRBCTorus)

/-- The open solid-torus interior `Int(S¹ × D³)` inside `scaledRBCHandle c ρ`. -/
def scaledRBCTorusOpenHandle (c : Euc 4) (ρ : ℝ) : Set (ClosedUnitBall 2 × ClosedUnitBall 2) :=
  handleToEuc4 ⁻¹' ((fun x : Euc 4 => c + ρ • x) '' ModelRBCTorusOpen)

lemma scaledRBCHandle_eq_disc_union_torus (c : Euc 4) (ρ : ℝ) :
    scaledRBCHandle c ρ = scaledRBCDiscHandle c ρ ∪ scaledRBCTorusHandle c ρ := by
  simp only [scaledRBCHandle, scaledRBCEuc, scaledRBCDiscHandle, scaledRBCTorusHandle, ModelRBC,
    Set.image_union, Set.preimage_union]

lemma scaledRBCEuc_subset_ball_half (c : Euc 4) {ρ : ℝ} (hρ : 0 < ρ) :
    scaledRBCEuc c ρ ⊆ Metric.ball c (ρ * (1 / 2)) := by
  have h := Set.image_mono (f := affineBallHomeo c hρ) modelRBC_subset_ball_half
  rwa [affineBallHomeo_image_ball c hρ] at h

lemma scaledRBCEuc_subset_ball (c : Euc 4) {ρ : ℝ} (hρ : 0 < ρ) :
    scaledRBCEuc c ρ ⊆ Metric.ball c ρ :=
  (scaledRBCEuc_subset_ball_half c hρ).trans (Metric.ball_subset_ball (by linarith))

lemma scaledRBCHandle_subset_ball (c : Euc 4) {ρ : ℝ} (hρ : 0 < ρ) :
    scaledRBCHandle c ρ ⊆ handleToEuc4 ⁻¹' Metric.ball c ρ :=
  Set.preimage_mono (scaledRBCEuc_subset_ball c hρ)

lemma ball_subset_range_handleToEuc4_of_core {c : Euc 4} {ρ : ℝ}
    (hball : ∀ x ∈ Metric.ball c ρ, ‖(euc4ToEuc2Prod x).1‖ < 2 / 3 ∧ ‖(euc4ToEuc2Prod x).2‖ < 1) :
    Metric.ball c ρ ⊆ Set.range handleToEuc4 := by
  intro x hx
  have h := hball x hx
  exact mem_range_handleToEuc4_of_norm_le (by linarith [h.1]) h.2.le

lemma scaledRBCHandle_subset_handleCoreOpen {c : Euc 4} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ∀ x ∈ Metric.ball c ρ, ‖(euc4ToEuc2Prod x).1‖ < 2 / 3 ∧ ‖(euc4ToEuc2Prod x).2‖ < 1) :
    scaledRBCHandle c ρ ⊆ handleCoreOpen := by
  intro p hp
  have hx := hball (handleToEuc4 p) (scaledRBCEuc_subset_ball c hρ hp)
  simpa [handleCoreOpen, euc4ToEuc2Prod_handleToEuc4] using hx

lemma disjoint_scaledRBCHandle_collar_boundary {c : Euc 4} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ∀ x ∈ Metric.ball c ρ, ‖(euc4ToEuc2Prod x).1‖ < 2 / 3 ∧ ‖(euc4ToEuc2Prod x).2‖ < 1) :
    Disjoint (scaledRBCHandle c ρ) (stdAttachingCollar ∪ HandleBoundary) := by
  rw [Set.disjoint_left]
  intro p hp
  have hcore : p ∈ handleCoreOpen := scaledRBCHandle_subset_handleCoreOpen hρ hball hp
  rwa [handleCoreOpen_eq_compl] at hcore

/-- Every scaled copy `scaledRBCHandle c ρ` inside an open 4-ball contained in `handleCoreOpen`
is an embedded red blood cell (`IsRedBloodCell`) in `D² × D²`. -/
theorem isRedBloodCell_scaledRBCHandle {c : Euc 4} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ∀ x ∈ Metric.ball c ρ, ‖(euc4ToEuc2Prod x).1‖ < 2 / 3 ∧ ‖(euc4ToEuc2Prod x).2‖ < 1) :
    IsRedBloodCell (scaledRBCHandle c ρ) := by
  have hrange : Metric.ball c ρ ⊆ Set.range handleToEuc4 :=
    ball_subset_range_handleToEuc4_of_core hball
  let N_euc : Set (Euc 4) := Metric.closedBall c ((3 / 4) * ρ)
  have hNeuc_sub : N_euc ⊆ Metric.ball c ρ :=
    Metric.closedBall_subset_ball (by linarith)
  let N : Set (ClosedUnitBall 2 × ClosedUnitBall 2) := handleToEuc4 ⁻¹' N_euc
  have hN_closed : IsClosed N :=
    Metric.isClosed_closedBall.preimage isEmbedding_handleToEuc4.continuous
  let V : Set (ClosedUnitBall 2 × ClosedUnitBall 2) :=
    handleToEuc4 ⁻¹' Metric.ball c ((3 / 4) * ρ)
  have hV_open : IsOpen V := Metric.isOpen_ball.preimage isEmbedding_handleToEuc4.continuous
  have hV_sub_N : V ⊆ N := Set.preimage_mono Metric.ball_subset_closedBall
  have hE_int : scaledRBCHandle c ρ ⊆ interior N := by
    refine (Set.preimage_mono ?_).trans (interior_maximal hV_sub_N hV_open)
    exact (scaledRBCEuc_subset_ball_half c hρ).trans (Metric.ball_subset_ball (by linarith))
  let g : Euc 4 ≃ₜ Euc 4 := affineBallHomeo c hρ
  let f : N → Euc 4 := fun p => g.symm (handleToEuc4 p.1)
  have hf_emb : Topology.IsEmbedding f :=
    g.symm.isEmbedding.comp (isEmbedding_handleToEuc4.comp Topology.IsEmbedding.subtypeVal)
  refine ⟨N, f, hN_closed, hE_int, hf_emb, ?_, ?_⟩
  · -- Show `f '' ((↑) ⁻¹' interior N)` is open in `Euc 4`.
    obtain ⟨G, hG_open, hG_eq⟩ :=
      isEmbedding_handleToEuc4.isOpen_iff.mp (isOpen_interior (s := N))
    have himg : f '' (((↑) : N → ClosedUnitBall 2 × ClosedUnitBall 2) ⁻¹' interior N) =
        g.symm '' (G ∩ Metric.ball c ρ) := by
      ext z
      constructor
      · rintro ⟨p, hp_int, rfl⟩
        refine ⟨handleToEuc4 p.1, ⟨?_, hNeuc_sub p.2⟩, rfl⟩
        change p.1 ∈ handleToEuc4 ⁻¹' G
        rwa [hG_eq]
      · rintro ⟨y, ⟨hyG, hyBall⟩, rfl⟩
        obtain ⟨q, rfl⟩ := hrange hyBall
        have hq_int : q ∈ interior N := by
          rw [← hG_eq]
          exact hyG
        exact ⟨⟨q, interior_subset hq_int⟩, hq_int, rfl⟩
    rw [himg]
    exact g.symm.isOpen_image.mpr (hG_open.inter Metric.isOpen_ball)
  · -- Show `f '' ((↑) ⁻¹' scaledRBCHandle c ρ) = ModelRBC`.
    ext z
    constructor
    · rintro ⟨p, hpE, rfl⟩
      rcases hpE with ⟨w, hwRBC, hwg⟩
      have heq : f p = w := by
        change g.symm (handleToEuc4 p.1) = w
        rw [← hwg]
        exact g.symm_apply_apply w
      rwa [heq]
    · intro hz
      have hgz_half : g z ∈ Metric.ball c (ρ * (1 / 2)) :=
        scaledRBCEuc_subset_ball_half c hρ ⟨z, hz, rfl⟩
      have hgz_ball : g z ∈ Metric.ball c ρ :=
        Metric.ball_subset_ball (by linarith) hgz_half
      have hgz_N : g z ∈ N_euc :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hgz_half)
      obtain ⟨q, hq⟩ := hrange hgz_ball
      have hqN : q ∈ N := by
        change handleToEuc4 q ∈ N_euc
        rwa [hq]
      refine ⟨⟨q, hqN⟩, ?_, ?_⟩
      · change handleToEuc4 q ∈ scaledRBCEuc c ρ
        rw [hq]
        exact ⟨z, hz, rfl⟩
      · change g.symm (handleToEuc4 q) = z
        rw [hq, g.symm_apply_apply]

/-- Diameter of `scaledRBCHandle c ρ` in `D² × D²` is at most `ρ`. -/
lemma diam_scaledRBCHandle_le (c : Euc 4) {ρ : ℝ} (hρ : 0 < ρ) :
    Metric.diam (scaledRBCHandle c ρ) ≤ ρ := by
  refine Metric.diam_le_of_forall_dist_le hρ.le ?_
  intro p hp q hq
  have hp_ball : dist (handleToEuc4 p) c < ρ * (1 / 2) :=
    Metric.mem_ball.mp (scaledRBCEuc_subset_ball_half c hρ hp)
  have hq_ball : dist (handleToEuc4 q) c < ρ * (1 / 2) :=
    Metric.mem_ball.mp (scaledRBCEuc_subset_ball_half c hρ hq)
  calc
    dist p q ≤ dist (handleToEuc4 p) (handleToEuc4 q) := dist_le_dist_handleToEuc4 p q
    _ ≤ dist (handleToEuc4 p) c + dist c (handleToEuc4 q) := dist_triangle _ c _
    _ = dist (handleToEuc4 p) c + dist (handleToEuc4 q) c := by rw [dist_comm c]
    _ ≤ ρ := by linarith

/-- Exact interior of `scaledRBCHandle c ρ` in `D² × D²`: it equals `scaledRBCTorusOpenHandle c ρ`. -/
theorem interior_scaledRBCHandle_eq {c : Euc 4} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ∀ x ∈ Metric.ball c ρ, ‖(euc4ToEuc2Prod x).1‖ < 2 / 3 ∧ ‖(euc4ToEuc2Prod x).2‖ < 1) :
    interior (scaledRBCHandle c ρ) = scaledRBCTorusOpenHandle c ρ := by
  have hrange : Metric.ball c ρ ⊆ Set.range handleToEuc4 :=
    ball_subset_range_handleToEuc4_of_core hball
  rw [scaledRBCHandle,
    interior_preimage_handleToEuc4_of_subset_open Metric.isOpen_ball
      (scaledRBCEuc_subset_ball c hρ) hrange]
  have hint : interior (scaledRBCEuc c ρ) = (fun x : Euc 4 => c + ρ • x) '' ModelRBCTorusOpen := by
    let g : Euc 4 ≃ₜ Euc 4 := affineBallHomeo c hρ
    change interior (g '' ModelRBC) = g '' ModelRBCTorusOpen
    rw [← g.image_interior ModelRBC, interior_modelRBC_eq]
  rw [hint]
  rfl

lemma scaledRBCDiscHandle_disjoint_interior {c : Euc 4} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ∀ x ∈ Metric.ball c ρ, ‖(euc4ToEuc2Prod x).1‖ < 2 / 3 ∧ ‖(euc4ToEuc2Prod x).2‖ < 1) :
    Disjoint (scaledRBCDiscHandle c ρ) (interior (scaledRBCHandle c ρ)) := by
  rw [interior_scaledRBCHandle_eq hρ hball, Set.disjoint_left]
  rintro p ⟨x, hxDisc, hxe⟩ ⟨y, hyOpen, hye⟩
  let g : Euc 4 ≃ₜ Euc 4 := affineBallHomeo c hρ
  have hxy : x = y := g.injective (hxe.trans hye.symm)
  subst hxy
  exact Set.disjoint_left.mp modelRBCDisc_disjoint_interior_modelRBC hxDisc
    (interior_modelRBC_eq.symm ▸ hyOpen)

lemma exists_mem_scaledRBCHandle_not_mem_interior {c : Euc 4} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ∀ x ∈ Metric.ball c ρ, ‖(euc4ToEuc2Prod x).1‖ < 2 / 3 ∧ ‖(euc4ToEuc2Prod x).2‖ < 1) :
    ∃ p ∈ scaledRBCHandle c ρ, p ∉ interior (scaledRBCHandle c ρ) := by
  have hc_mem : c ∈ Metric.ball c ρ := Metric.mem_ball_self hρ
  obtain ⟨p, hp⟩ := ball_subset_range_handleToEuc4_of_core hball hc_mem
  have hp_disc : p ∈ scaledRBCDiscHandle c ρ := by
    refine ⟨0, zero_mem_modelRBCDisc, ?_⟩
    simpa using hp.symm
  refine ⟨p, ?_, Set.disjoint_left.mp (scaledRBCDiscHandle_disjoint_interior hρ hball) hp_disc⟩
  rw [scaledRBCHandle_eq_disc_union_torus]
  exact Or.inl hp_disc

/-! ## Section 3: General Red-Blood-Cell Design Constructor (`StandardHandleRBCData`) -/

/-- Complete standard 2-handle design `Design_H ⊆ D² × D²` and red-blood-cell holes⁺ decomposition
`H_plus` indexed by `ι`, packaging the entire standard-handle half of `SkyscraperDesignPackage`
(BKKPR §§28.4–28.6, Proposition 28.21, Proposition 28.23). -/
structure StandardHandleRBCData (ι : Type*) where
  /-- Closed design subset `Design_H ⊆ D² × D²`. -/
  Design_H : Set (ClosedUnitBall 2 × ClosedUnitBall 2)
  /-- Indexed family of red-blood-cell holes⁺ `hole i ⊆ D² × D²`. -/
  hole : ι → Set (ClosedUnitBall 2 × ClosedUnitBall 2)
  /-- Holes⁺ decomposition `H_plus` of `D² × D²`. -/
  H_plus : Decomposition (ClosedUnitBall 2 × ClosedUnitBall 2)
  /-- The decomposition elements are precisely `Set.range hole`. -/
  H_plus_elements_eq : H_plus.elements = Set.range hole
  /-- Distinct indices yield distinct red-blood-cell holes⁺. -/
  hole_injective : Function.Injective hole
  /-- `Design_H` is closed in `D² × D²`. -/
  isClosed_Design_H : IsClosed Design_H
  /-- `∂(D² × D²) ⊆ Design_H`. -/
  handleBoundary_subset_Design_H : HandleBoundary ⊆ Design_H
  /-- `C₋(∂₋H × [0, 1]) ⊆ Design_H`. -/
  stdAttachingCollar_subset_Design_H : stdAttachingCollar ⊆ Design_H
  /-- (H1a) `H_plus` is a null collection in `D² × D²`. -/
  H_plus_null : IsNullCollection H_plus.elements
  /-- (H1b) Every element of `H_plus` is a red blood cell. -/
  H_plus_rbc : ∀ Δ ∈ H_plus.elements, IsRedBloodCell Δ
  /-- (H1c) Every element of `H_plus` avoids `C₋(∂₋H × [0, 1]) ∪ ∂(D² × D²)`. -/
  H_plus_disjoint : ∀ Δ ∈ H_plus.elements, Disjoint Δ (stdAttachingCollar ∪ HandleBoundary)
  /-- Every point outside `Design_H` lies in some element of `H_plus`. -/
  H_plus_cover : ∀ y : ClosedUnitBall 2 × ClosedUnitBall 2,
    y ∉ Design_H → ∃ Δ ∈ H_plus.elements, y ∈ Δ
  /-- Every element of `H_plus` meets `Design_H` (needed for BKKPR Lemma 28.20). -/
  H_plus_meet : ∀ Δ ∈ H_plus.elements, (Δ ∩ Design_H).Nonempty
  /-- (H3) Local avoidance of `H_plus` (BKKPR Proposition 28.23). -/
  H_plus_local_avoidance :
    ∀ Δ ∈ H_plus.elements, ∀ U : Set (ClosedUnitBall 2 × ClosedUnitBall 2),
      IsOpen U → Δ ⊆ U →
      ∃ V : Set (ClosedUnitBall 2 × ClosedUnitBall 2),
        IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ ∀ Δ' ∈ H_plus.elements, Disjoint V Δ'

namespace StandardHandleRBCData

variable {ι : Type*}

private lemma mem_range_of_mem_elements (D : StandardHandleRBCData ι)
    {Δ : Set (ClosedUnitBall 2 × ClosedUnitBall 2)} (hΔ : Δ ∈ D.H_plus.elements) :
    Δ ∈ Set.range D.hole :=
  D.H_plus_elements_eq ▸ hΔ

private lemma hole_mem_elements (D : StandardHandleRBCData ι) (i : ι) :
    D.hole i ∈ D.H_plus.elements := by
  rw [D.H_plus_elements_eq]
  exact ⟨i, rfl⟩

/-- Canonical bijection between the index type `ι` and `D.H_plus.elements`. -/
def indexEquiv (D : StandardHandleRBCData ι) : ι ≃ D.H_plus.elements where
  toFun i := ⟨D.hole i, D.hole_mem_elements i⟩
  invFun Δ := (D.mem_range_of_mem_elements Δ.2).choose
  left_inv i := D.hole_injective (D.mem_range_of_mem_elements (D.hole_mem_elements i)).choose_spec
  right_inv Δ := Subtype.ext (D.mem_range_of_mem_elements Δ.2).choose_spec

@[simp] lemma indexEquiv_apply_val (D : StandardHandleRBCData ι) (i : ι) :
    (D.indexEquiv i).1 = D.hole i := rfl

/-- `D.H_plus` is upper semicontinuous (BKKPR Lemma 9.3). -/
theorem H_plus_isUSC (D : StandardHandleRBCData ι) : D.H_plus.IsUSC :=
  Decomposition.isUSC_of_isNull D.H_plus D.H_plus_null
    fun Δ hΔ => (D.H_plus_rbc Δ hΔ).isCompact

/-- The image of the union of all holes⁺ is nowhere dense in `H / H⁺` (BKKPR Proposition 28.23). -/
theorem isNowhereDense_elementsImage (D : StandardHandleRBCData ι) :
    IsNowhereDense (D.H_plus.proj '' (⋃ Δ ∈ D.H_plus.elements, Δ)) :=
  isNowhereDense_elementsImage_of_local_avoidance D.H_plus D.H_plus_local_avoidance

/-- The singular image of `D.H_plus` is nowhere dense in `H / H⁺` (BKKPR Proposition 28.23). -/
theorem isNowhereDense_singularImage (D : StandardHandleRBCData ι) :
    IsNowhereDense {y : D.H_plus.QuotSpace | (D.H_plus.proj ⁻¹' {y}).Nontrivial} :=
  isNowhereDense_singularImage_of_local_avoidance D.H_plus D.H_plus_local_avoidance

/-- **BKKPR Proposition 28.21 (α-Shrink Theorem)**: `D.H_plus` shrinks to a homeomorphism
`α : (D² × D²) ≃ₜ (D² × D²) / H⁺` agreeing with `H_plus.proj` on `C₋(∂₋H × [0, 1]) ∪ ∂(D² × D²)`. -/
theorem alpha_shrink (D : StandardHandleRBCData ι) :
    ∃ α : (ClosedUnitBall 2 × ClosedUnitBall 2) ≃ₜ D.H_plus.QuotSpace,
      ∀ p ∈ stdAttachingCollar ∪ HandleBoundary, α p = D.H_plus.proj p :=
  null_redBloodCell_decomposition_shrinks D.H_plus D.H_plus_null D.H_plus_rbc
    isClosed_stdAttachingCollar D.H_plus_disjoint

end StandardHandleRBCData

/-- The closed design `(⋃ i, interior (scaledRBCHandle (c i) (ρ i)))ᶜ` associated to a family
of separated balls in `D² × D²`. -/
def separatedBallsDesignH {ι : Type*} (c : ι → Euc 4) (ρ : ι → ℝ) :
    Set (ClosedUnitBall 2 × ClosedUnitBall 2) :=
  (⋃ i : ι, interior (scaledRBCHandle (c i) (ρ i)))ᶜ

/-- The red-blood-cell holes⁺ decomposition of `D² × D²` associated to a family of pairwise
disjoint open balls `{Metric.ball (c i) (ρ i)}`. -/
def separatedBallsDecomp {ι : Type*} (c : ι → Euc 4) (ρ : ι → ℝ)
    (hρ_pos : ∀ i, 0 < ρ i)
    (hball_disj : Pairwise fun i j => Disjoint (Metric.ball (c i) (ρ i)) (Metric.ball (c j) (ρ j))) :
    Decomposition (ClosedUnitBall 2 × ClosedUnitBall 2) where
  elements := Set.range (fun i => scaledRBCHandle (c i) (ρ i))
  pairwiseDisjoint := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    have hij : i ≠ j := fun h => hne (congrArg (fun k => scaledRBCHandle (c k) (ρ k)) h)
    exact ((hball_disj hij).preimage handleToEuc4).mono
      (scaledRBCHandle_subset_ball (c i) (hρ_pos i))
      (scaledRBCHandle_subset_ball (c j) (hρ_pos j))

/-- **General Red-Blood-Cell Design Constructor**:
Given ANY family of pairwise disjoint open 4-balls `{Metric.ball (c i) (ρ i) | i : ι}` inside
`handleCoreOpen = (stdAttachingCollar ∪ HandleBoundary)ᶜ` with radii tending to `0`
(`∀ ε > 0, {i | ε < ρ i}.Finite`), placing scaled copies of `ModelRBC` inside these balls yields
a complete `StandardHandleRBCData ι` satisfying EVERY standard-handle axiom of
`SkyscraperDesignPackage` unconditionally! -/
def standardHandleRBCData_of_separated_balls {ι : Type*}
    (c : ι → Euc 4) (ρ : ι → ℝ)
    (hρ_pos : ∀ i, 0 < ρ i)
    (hball_core : ∀ i, ∀ x ∈ Metric.ball (c i) (ρ i),
      ‖(euc4ToEuc2Prod x).1‖ < 2 / 3 ∧ ‖(euc4ToEuc2Prod x).2‖ < 1)
    (hball_disj : Pairwise fun i j => Disjoint (Metric.ball (c i) (ρ i)) (Metric.ball (c j) (ρ j)))
    (hnull_rad : ∀ ε > 0, {i : ι | ε < ρ i}.Finite) :
    StandardHandleRBCData ι where
  Design_H := separatedBallsDesignH c ρ
  hole i := scaledRBCHandle (c i) (ρ i)
  H_plus := separatedBallsDecomp c ρ hρ_pos hball_disj
  H_plus_elements_eq := rfl
  hole_injective := by
    intro i j heq
    by_contra hij
    obtain ⟨p, hp⟩ := (isRedBloodCell_scaledRBCHandle (hρ_pos i) (hball_core i)).nonempty
    have hdisj := ((hball_disj hij).preimage handleToEuc4).mono
      (scaledRBCHandle_subset_ball (c i) (hρ_pos i))
      (scaledRBCHandle_subset_ball (c j) (hρ_pos j))
    have hpj : p ∈ scaledRBCHandle (c j) (ρ j) := by
      dsimp only at heq
      rwa [← heq]
    exact Set.disjoint_left.mp hdisj hp hpj
  isClosed_Design_H := (isOpen_iUnion fun _ => isOpen_interior).isClosed_compl
  handleBoundary_subset_Design_H := by
    intro p hp hmem
    rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
    exact Set.disjoint_left.mp
      (disjoint_scaledRBCHandle_collar_boundary (hρ_pos i) (hball_core i))
      (interior_subset hi) (Or.inr hp)
  stdAttachingCollar_subset_Design_H := by
    intro p hp hmem
    rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
    exact Set.disjoint_left.mp
      (disjoint_scaledRBCHandle_collar_boundary (hρ_pos i) (hball_core i))
      (interior_subset hi) (Or.inl hp)
  H_plus_null := by
    intro ε hε
    refine ((hnull_rad ε hε).image (fun i => scaledRBCHandle (c i) (ρ i))).subset ?_
    rintro _ ⟨⟨i, rfl⟩, hdiam⟩
    refine ⟨i, ?_, rfl⟩
    exact lt_of_lt_of_le hdiam (diam_scaledRBCHandle_le (c i) (hρ_pos i))
  H_plus_rbc := by
    rintro _ ⟨i, rfl⟩
    exact isRedBloodCell_scaledRBCHandle (hρ_pos i) (hball_core i)
  H_plus_disjoint := by
    rintro _ ⟨i, rfl⟩
    exact disjoint_scaledRBCHandle_collar_boundary (hρ_pos i) (hball_core i)
  H_plus_cover := by
    intro y hy
    have hmem : y ∈ ⋃ i : ι, interior (scaledRBCHandle (c i) (ρ i)) := by
      by_contra hnot
      exact hy hnot
    rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
    exact ⟨scaledRBCHandle (c i) (ρ i), ⟨i, rfl⟩, interior_subset hi⟩
  H_plus_meet := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨p, hpR, hp_not_int⟩ :=
      exists_mem_scaledRBCHandle_not_mem_interior (hρ_pos i) (hball_core i)
    refine ⟨p, hpR, ?_⟩
    intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨j, hj⟩
    by_cases hij : j = i
    · subst hij
      exact hp_not_int hj
    · have hdisj := ((hball_disj hij).preimage handleToEuc4).mono
        (scaledRBCHandle_subset_ball (c j) (hρ_pos j))
        (scaledRBCHandle_subset_ball (c i) (hρ_pos i))
      exact Set.disjoint_left.mp hdisj (interior_subset hj) hpR
  H_plus_local_avoidance := by
    rintro _ ⟨i, rfl⟩ U hU_open hRU
    let R : ι → Set (ClosedUnitBall 2 × ClosedUnitBall 2) := fun k => scaledRBCHandle (c k) (ρ k)
    let O : ι → Set (ClosedUnitBall 2 × ClosedUnitBall 2) :=
      fun k => handleToEuc4 ⁻¹' Metric.ball (c k) (ρ k)
    let V : Set (ClosedUnitBall 2 × ClosedUnitBall 2) := U ∩ O i ∩ (R i)ᶜ
    have hO_open : IsOpen (O i) :=
      Metric.isOpen_ball.preimage isEmbedding_handleToEuc4.continuous
    have hR_closed : IsClosed (R i) :=
      (isRedBloodCell_scaledRBCHandle (hρ_pos i) (hball_core i)).isClosed
    have hV_open : IsOpen V := (hU_open.inter hO_open).inter hR_closed.isOpen_compl
    have hV_ne : V.Nonempty := by
      obtain ⟨p, hpR, hp_not_int⟩ :=
        exists_mem_scaledRBCHandle_not_mem_interior (hρ_pos i) (hball_core i)
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : U ∩ O i ⊆ R i := by
        intro q hq
        by_contra hqR
        have hqV : q ∈ V := ⟨hq, hqR⟩
        rw [hemp] at hqV
        exact hqV
      have hp_int : p ∈ interior (R i) :=
        interior_maximal hsub (hU_open.inter hO_open)
          ⟨hRU hpR, scaledRBCHandle_subset_ball (c i) (hρ_pos i) hpR⟩
      exact hp_not_int hp_int
    refine ⟨V, hV_open, hV_ne, Set.inter_subset_left.trans Set.inter_subset_left, ?_⟩
    rintro _ ⟨j, rfl⟩
    by_cases hji : j = i
    · subst hji
      exact Set.disjoint_left.mpr fun q hqV hqR => hqV.2 hqR
    · exact ((hball_disj hji).preimage handleToEuc4).symm.mono
        (Set.inter_subset_left.trans Set.inter_subset_right)
        (scaledRBCHandle_subset_ball (c j) (hρ_pos j))

/-! ## Section 4: Canonical Cantor-Parametrized Perturbed Red-Blood-Cell Family (BKKPR §§28.4–28.5) -/

/-- The open middle-third radial shell `D²_{< 2/3} × {r ∈ handleGapInterval w} ⊆ D² × D²`
associated to a finite binary word `w` (BKKPR §28.4.1–28.5). -/
def gapShell (w : FinWord) : Set (ClosedUnitBall 2 × ClosedUnitBall 2) :=
  {p | ‖(p.1 : Euc 2)‖ < 2 / 3 ∧ ‖(p.2 : Euc 2)‖ ∈ handleGapInterval w}

/-- The Cantor-set solid torus `D² × S¹_{r_ω} ⊆ D² × D²` at infinite-word radius
`handleInfRadius ω` (BKKPR §28.4.2). -/
def cantorSolidTorus (ω : InfWord) : Set (ClosedUnitBall 2 × ClosedUnitBall 2) :=
  {p | ‖(p.2 : Euc 2)‖ = handleInfRadius ω}

lemma handleGapInterval_subset_Ioo_two_thirds_one (w : FinWord) :
    handleGapInterval w ⊆ Set.Ioo (2 / 3 : ℝ) 1 := by
  intro r hr
  rw [handleGapInterval, Set.mem_Ioo, handleRadius_append_true_zero,
    handleRadius_append_false_one] at hr
  have hw_pos : 0 < cantorWidth w := cantorWidth_pos w
  have hl_nonneg : 0 ≤ cantorLeft w := cantorLeft_nonneg w
  have hl_le : cantorLeft w + cantorWidth w ≤ 1 := cantorLeft_add_width_le_one w
  exact ⟨by linarith, by linarith⟩

lemma gapShell_subset_handleCoreOpen (w : FinWord) :
    gapShell w ⊆ handleCoreOpen := fun _ hp =>
  ⟨hp.1, (handleGapInterval_subset_Ioo_two_thirds_one w hp.2).2⟩

lemma gapShell_pairwiseDisjoint :
    Pairwise (fun u v : FinWord => Disjoint (gapShell u) (gapShell v)) := by
  intro u v huv
  rw [Set.disjoint_left]
  intro p hpu hpv
  exact Set.disjoint_left.mp (handleGapInterval_pairwiseDisjoint huv) hpu.2 hpv.2

/-- Midpoint radius `r_w(1/2)` of `handleGapInterval w` (BKKPR §28.5, p. 430). -/
def gapMidRadius (w : FinWord) : ℝ :=
  handleRadius w (1 / 2)

lemma gapMidRadius_eq_midpoint (w : FinWord) :
    gapMidRadius w = (handleRadius (w ++ [true]) 0 + handleRadius (w ++ [false]) 1) / 2 := by
  rw [gapMidRadius, handleRadius, handleRadius_append_true_zero, handleRadius_append_false_one]
  ring

lemma gapMidRadius_sub_left (w : FinWord) :
    gapMidRadius w - handleRadius (w ++ [true]) 0 = (1 / 3 : ℝ) ^ (w.length + 2) / 2 := by
  rw [gapMidRadius_eq_midpoint]
  have hw := handleRadius_gap_width w
  linarith

lemma gapMidRadius_sub_right (w : FinWord) :
    handleRadius (w ++ [false]) 1 - gapMidRadius w = (1 / 3 : ℝ) ^ (w.length + 2) / 2 := by
  rw [gapMidRadius_eq_midpoint]
  have hw := handleRadius_gap_width w
  linarith

lemma gapMidRadius_mem_handleGapInterval (w : FinWord) :
    gapMidRadius w ∈ handleGapInterval w := by
  rw [handleGapInterval, Set.mem_Ioo]
  have h1 := gapMidRadius_sub_left w
  have h2 := gapMidRadius_sub_right w
  have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ (w.length + 2) / 2 := by positivity
  exact ⟨by linarith, by linarith⟩

/-- Index type `Σ w : FinWord, Fin (branch w)` for finite-multiplicity holes⁺ per binary word. -/
abbrev HoleIndex (branch : FinWord → ℕ) := Σ w : FinWord, Fin (branch w)

/-- First-disc horizontal center coordinate `x_{w, j} ∈ (0, 1/2)` for the `j`-th red blood cell
at word `w`. -/
def holeCenterX (branch : FinWord → ℕ) (w : FinWord) (j : Fin (branch w)) : ℝ :=
  ((j.1 : ℝ) + 1) / (2 * ((branch w : ℝ) + 1))

/-- Center `c_{w, j} ∈ Euc 4` of the `j`-th red blood cell in `gapShell w`. -/
def holeCenter (branch : FinWord → ℕ) (idx : HoleIndex branch) : Euc 4 :=
  mkEuc4 (holeCenterX branch idx.1 idx.2) 0 (gapMidRadius idx.1) 0

/-- Separating open-ball radius `ρ_w > 0` for the red blood cells in `gapShell w`. -/
def holeRadius (branch : FinWord → ℕ) (w : FinWord) : ℝ :=
  min ((1 / 3 : ℝ) ^ (w.length + 2) / 2) (1 / (8 * ((branch w : ℝ) + 1)))

lemma holeRadius_pos (branch : FinWord → ℕ) (w : FinWord) :
    0 < holeRadius branch w := by
  unfold holeRadius
  exact lt_min (by positivity) (by positivity)

lemma holeRadius_le_half_gap (branch : FinWord → ℕ) (w : FinWord) :
    holeRadius branch w ≤ (1 / 3 : ℝ) ^ (w.length + 2) / 2 :=
  min_le_left _ _

lemma holeRadius_le_branch_sep (branch : FinWord → ℕ) (w : FinWord) :
    holeRadius branch w ≤ 1 / (8 * ((branch w : ℝ) + 1)) :=
  min_le_right _ _

lemma holeCenterX_pos (branch : FinWord → ℕ) (w : FinWord) (j : Fin (branch w)) :
    0 < holeCenterX branch w j := by
  unfold holeCenterX
  positivity

lemma holeCenterX_lt_half (branch : FinWord → ℕ) (w : FinWord) (j : Fin (branch w)) :
    holeCenterX branch w j < 1 / 2 := by
  unfold holeCenterX
  have hden : (0 : ℝ) < 2 * ((branch w : ℝ) + 1) := by positivity
  rw [div_lt_iff₀ hden]
  have hj : (j.1 : ℝ) < (branch w : ℝ) := Nat.cast_lt.mpr j.2
  linarith

lemma holeCenter_fst_norm (branch : FinWord → ℕ) (idx : HoleIndex branch) :
    ‖(euc4ToEuc2Prod (holeCenter branch idx)).1‖ = holeCenterX branch idx.1 idx.2 := by
  rw [norm_fst_euc4ToEuc2Prod_eq_rXY]
  unfold rXY holeCenter
  simp only [mkEuc4_apply_0, mkEuc4_apply_1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  exact Real.sqrt_sq (holeCenterX_pos branch idx.1 idx.2).le

lemma holeCenter_snd_norm (branch : FinWord → ℕ) (idx : HoleIndex branch) :
    ‖(euc4ToEuc2Prod (holeCenter branch idx)).2‖ = gapMidRadius idx.1 := by
  rw [norm_snd_euc4ToEuc2Prod_eq_sZW]
  unfold sZW holeCenter
  simp only [mkEuc4_apply_2, mkEuc4_apply_3, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  have hmid : (2 / 3 : ℝ) < gapMidRadius idx.1 :=
    (handleGapInterval_subset_Ioo_two_thirds_one idx.1 (gapMidRadius_mem_handleGapInterval idx.1)).1
  exact Real.sqrt_sq (by linarith)

/-- Every open ball `Metric.ball (holeCenter branch idx) (holeRadius branch idx.1)` lies inside
the open middle-third shell `gapShell idx.1`. -/
lemma holeBall_mem_gapShell (branch : FinWord → ℕ) (idx : HoleIndex branch)
    {x : Euc 4} (hx : x ∈ Metric.ball (holeCenter branch idx) (holeRadius branch idx.1)) :
    ‖(euc4ToEuc2Prod x).1‖ < 2 / 3 ∧ ‖(euc4ToEuc2Prod x).2‖ ∈ handleGapInterval idx.1 := by
  have hdist : dist x (holeCenter branch idx) < holeRadius branch idx.1 := Metric.mem_ball.mp hx
  have hd1 : dist (euc4ToEuc2Prod x).1 (euc4ToEuc2Prod (holeCenter branch idx)).1 <
      holeRadius branch idx.1 :=
    lt_of_le_of_lt (dist_fst_euc4ToEuc2Prod_le _ _) hdist
  have hd2 : dist (euc4ToEuc2Prod x).2 (euc4ToEuc2Prod (holeCenter branch idx)).2 <
      holeRadius branch idx.1 :=
    lt_of_le_of_lt (dist_snd_euc4ToEuc2Prod_le _ _) hdist
  constructor
  · have htri : ‖(euc4ToEuc2Prod x).1‖ ≤
        ‖(euc4ToEuc2Prod (holeCenter branch idx)).1‖ +
          dist (euc4ToEuc2Prod x).1 (euc4ToEuc2Prod (holeCenter branch idx)).1 := by
      rw [dist_eq_norm]
      have := norm_add_le (euc4ToEuc2Prod (holeCenter branch idx)).1
        ((euc4ToEuc2Prod x).1 - (euc4ToEuc2Prod (holeCenter branch idx)).1)
      simpa using this
    rw [holeCenter_fst_norm] at htri
    have hx_half : holeCenterX branch idx.1 idx.2 < 1 / 2 :=
      holeCenterX_lt_half branch idx.1 idx.2
    have hρ_le : holeRadius branch idx.1 ≤ 1 / 8 := by
      refine (holeRadius_le_branch_sep branch idx.1).trans ?_
      have hge1 : (1 : ℝ) ≤ (branch idx.1 : ℝ) + 1 := by
        have : (0 : ℝ) ≤ (branch idx.1 : ℝ) := Nat.cast_nonneg _
        linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  · have habs : |‖(euc4ToEuc2Prod x).2‖ - ‖(euc4ToEuc2Prod (holeCenter branch idx)).2‖| ≤
        dist (euc4ToEuc2Prod x).2 (euc4ToEuc2Prod (holeCenter branch idx)).2 := by
      rw [dist_eq_norm]
      exact abs_norm_sub_norm_le _ _
    rw [holeCenter_snd_norm] at habs
    have hρ_le : holeRadius branch idx.1 ≤ (1 / 3 : ℝ) ^ (idx.1.length + 2) / 2 :=
      holeRadius_le_half_gap branch idx.1
    have hlt_half : |‖(euc4ToEuc2Prod x).2‖ - gapMidRadius idx.1| <
        (1 / 3 : ℝ) ^ (idx.1.length + 2) / 2 :=
      lt_of_le_of_lt habs (lt_of_lt_of_le hd2 hρ_le)
    rw [abs_lt] at hlt_half
    have hleft := gapMidRadius_sub_left idx.1
    have hright := gapMidRadius_sub_right idx.1
    rw [handleGapInterval, Set.mem_Ioo]
    exact ⟨by linarith [hlt_half.1], by linarith [hlt_half.2]⟩

lemma holeBall_core (branch : FinWord → ℕ) (idx : HoleIndex branch)
    {x : Euc 4} (hx : x ∈ Metric.ball (holeCenter branch idx) (holeRadius branch idx.1)) :
    ‖(euc4ToEuc2Prod x).1‖ < 2 / 3 ∧ ‖(euc4ToEuc2Prod x).2‖ < 1 := by
  have h := holeBall_mem_gapShell branch idx hx
  exact ⟨h.1, (handleGapInterval_subset_Ioo_two_thirds_one idx.1 h.2).2⟩

/-- All separating open 4-balls `{Metric.ball (holeCenter branch idx) (holeRadius branch idx.1)}`
are pairwise disjoint across ALL words `w : FinWord` and multiplicities `j : Fin (branch w)`. -/
lemma holeBall_pairwiseDisjoint (branch : FinWord → ℕ) :
    Pairwise (fun idx₁ idx₂ : HoleIndex branch =>
      Disjoint (Metric.ball (holeCenter branch idx₁) (holeRadius branch idx₁.1))
        (Metric.ball (holeCenter branch idx₂) (holeRadius branch idx₂.1))) := by
  rintro ⟨w₁, j₁⟩ ⟨w₂, j₂⟩ hne
  by_cases hw : w₁ = w₂
  · subst hw
    have hj : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have h1 : dist x (holeCenter branch ⟨w₁, j₁⟩) < holeRadius branch w₁ := Metric.mem_ball.mp hx₁
    have h2 : dist x (holeCenter branch ⟨w₁, j₂⟩) < holeRadius branch w₁ := Metric.mem_ball.mp hx₂
    have hdist_lt : dist (holeCenter branch ⟨w₁, j₁⟩) (holeCenter branch ⟨w₁, j₂⟩) <
        2 * holeRadius branch w₁ := by
      calc
        dist (holeCenter branch ⟨w₁, j₁⟩) (holeCenter branch ⟨w₁, j₂⟩)
            ≤ dist (holeCenter branch ⟨w₁, j₁⟩) x + dist x (holeCenter branch ⟨w₁, j₂⟩) :=
              dist_triangle _ x _
        _ = dist x (holeCenter branch ⟨w₁, j₁⟩) + dist x (holeCenter branch ⟨w₁, j₂⟩) := by
              rw [dist_comm _ x]
        _ < 2 * holeRadius branch w₁ := by linarith
    have hcoord_le :
        |holeCenterX branch w₁ j₁ - holeCenterX branch w₁ j₂| ≤
          dist (holeCenter branch ⟨w₁, j₁⟩) (holeCenter branch ⟨w₁, j₂⟩) := by
      rw [dist_eq_norm]
      have h0 : (holeCenter branch ⟨w₁, j₁⟩ - holeCenter branch ⟨w₁, j₂⟩) 0 =
          holeCenterX branch w₁ j₁ - holeCenterX branch w₁ j₂ := rfl
      rw [← h0, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (holeCenter branch ⟨w₁, j₁⟩ - holeCenter branch ⟨w₁, j₂⟩) 0
    have hsep : 1 / (2 * ((branch w₁ : ℝ) + 1)) ≤
        |holeCenterX branch w₁ j₁ - holeCenterX branch w₁ j₂| := by
      unfold holeCenterX
      have hden : (0 : ℝ) < 2 * ((branch w₁ : ℝ) + 1) := by positivity
      have hsub : ((j₁.1 : ℝ) + 1) / (2 * ((branch w₁ : ℝ) + 1)) -
          ((j₂.1 : ℝ) + 1) / (2 * ((branch w₁ : ℝ) + 1)) =
          ((j₁.1 : ℝ) - (j₂.1 : ℝ)) / (2 * ((branch w₁ : ℝ) + 1)) := by ring
      rw [hsub, abs_div, abs_of_pos hden]
      refine div_le_div_of_nonneg_right ?_ hden.le
      have hj_ne : j₁.1 ≠ j₂.1 := fun h => hj (Fin.ext h)
      rcases lt_or_gt_of_ne hj_ne with hlt | hgt
      · have hle : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have hle : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]
        linarith
    have hρ_le : 2 * holeRadius branch w₁ ≤ 1 / (4 * ((branch w₁ : ℝ) + 1)) := by
      have h := holeRadius_le_branch_sep branch w₁
      have hden : (0 : ℝ) < (branch w₁ : ℝ) + 1 := by positivity
      have hEq : 2 * (1 / (8 * ((branch w₁ : ℝ) + 1))) = 1 / (4 * ((branch w₁ : ℝ) + 1)) := by
        field_simp [hden.ne']
        ring
      linarith
    have hgt : 1 / (4 * ((branch w₁ : ℝ) + 1)) < 1 / (2 * ((branch w₁ : ℝ) + 1)) := by
      have hden : (0 : ℝ) < (branch w₁ : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  · rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact Set.disjoint_left.mp (handleGapInterval_pairwiseDisjoint hw)
      (holeBall_mem_gapShell branch ⟨w₁, j₁⟩ hx₁).2
      (holeBall_mem_gapShell branch ⟨w₂, j₂⟩ hx₂).2

/-- Only finitely many indices `idx : HoleIndex branch` have `holeRadius branch idx.1 > ε`. -/
lemma holeRadius_null (branch : FinWord → ℕ) :
    ∀ ε > 0, {idx : HoleIndex branch | ε < holeRadius branch idx.1}.Finite := by
  intro ε hε
  obtain ⟨K, hK⟩ :=
    Filter.eventually_atTop.mp (tendsto_handleGap_diam.eventually (gt_mem_nhds hε))
  have hsub : {idx : HoleIndex branch | ε < holeRadius branch idx.1} ⊆
      ⋃ w ∈ {w : FinWord | w.length < K},
        (fun j : Fin (branch w) => (⟨w, j⟩ : HoleIndex branch)) '' Set.univ := by
    rintro ⟨w, j⟩ hlt
    rw [Set.mem_iUnion₂]
    refine ⟨w, ?_, ⟨j, Set.mem_univ j, rfl⟩⟩
    by_contra hge
    have hpow : (1 / 3 : ℝ) ^ (w.length + 2) < ε := hK w.length (not_lt.mp hge)
    have hrad : holeRadius branch w ≤ (1 / 3 : ℝ) ^ (w.length + 2) / 2 :=
      holeRadius_le_half_gap branch w
    have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ (w.length + 2) := by positivity
    linarith [show ε < holeRadius branch w from hlt]
  exact ((finite_finWord_length_lt K).biUnion fun w _ =>
    (Set.finite_univ (α := Fin (branch w))).image _).subset hsub

/-- **Canonical Unconditional Standard 2-Handle Design & Red-Blood-Cell Holes⁺ Package**
for ANY finite multiplicity function `branch : FinWord → ℕ` (BKKPR §§28.4–28.6). -/
def canonicalStandardHandleDesign (branch : FinWord → ℕ) :
    StandardHandleRBCData (HoleIndex branch) :=
  standardHandleRBCData_of_separated_balls
    (holeCenter branch)
    (fun idx => holeRadius branch idx.1)
    (fun idx => holeRadius_pos branch idx.1)
    (fun idx _ hx => holeBall_core branch idx hx)
    (holeBall_pairwiseDisjoint branch)
    (holeRadius_null branch)

/-- The canonical red-blood-cell holes⁺ family indexed by `Σ w : FinWord, Fin (branch w)`. -/
def holesRBC (branch : FinWord → ℕ) :
    (Σ w : FinWord, Fin (branch w)) → Set (ClosedUnitBall 2 × ClosedUnitBall 2) :=
  (canonicalStandardHandleDesign branch).hole

/-- The red-blood-cell 2-disc `D²` inside `holesRBC branch idx`. -/
def holesRBCDisc (branch : FinWord → ℕ) (idx : HoleIndex branch) :
    Set (ClosedUnitBall 2 × ClosedUnitBall 2) :=
  scaledRBCDiscHandle (holeCenter branch idx) (holeRadius branch idx.1)

/-- The solid 4-torus body `S¹ × D³` inside `holesRBC branch idx`. -/
def holesRBCTorus (branch : FinWord → ℕ) (idx : HoleIndex branch) :
    Set (ClosedUnitBall 2 × ClosedUnitBall 2) :=
  scaledRBCTorusHandle (holeCenter branch idx) (holeRadius branch idx.1)

/-- The canonical holes⁺ decomposition `H⁺` of `D² × D²` (BKKPR §28.5). -/
def standardHolesDecomp (branch : FinWord → ℕ) :
    Decomposition (ClosedUnitBall 2 × ClosedUnitBall 2) :=
  (canonicalStandardHandleDesign branch).H_plus

/-- The canonical closed design `𝒟̄ ⊆ D² × D²` (BKKPR §§28.4–28.5). -/
def standardDesignH (branch : FinWord → ℕ) :
    Set (ClosedUnitBall 2 × ClosedUnitBall 2) :=
  (canonicalStandardHandleDesign branch).Design_H

lemma holesRBC_eq_disc_union_torus (branch : FinWord → ℕ) (idx : HoleIndex branch) :
    holesRBC branch idx = holesRBCDisc branch idx ∪ holesRBCTorus branch idx :=
  scaledRBCHandle_eq_disc_union_torus (holeCenter branch idx) (holeRadius branch idx.1)

/-- Every red blood cell `holesRBC branch ⟨w, j⟩` lies in the open middle-third shell `gapShell w`. -/
theorem holesRBC_subset_gapShell (branch : FinWord → ℕ) (w : FinWord) (j : Fin (branch w)) :
    holesRBC branch ⟨w, j⟩ ⊆ gapShell w := by
  intro p hp
  have hx : handleToEuc4 p ∈ Metric.ball (holeCenter branch ⟨w, j⟩) (holeRadius branch w) :=
    scaledRBCEuc_subset_ball (holeCenter branch ⟨w, j⟩) (holeRadius_pos branch w) hp
  have h := holeBall_mem_gapShell branch ⟨w, j⟩ hx
  simpa [gapShell, euc4ToEuc2Prod_handleToEuc4] using h

/-- Every red-blood-cell disc `holesRBCDisc branch idx` lies inside `standardDesignH branch`
(BKKPR §28.5, p. 434). -/
theorem holesRBCDisc_subset_standardDesignH (branch : FinWord → ℕ) (idx : HoleIndex branch) :
    holesRBCDisc branch idx ⊆ standardDesignH branch := by
  intro p hp hmem
  rcases Set.mem_iUnion.mp hmem with ⟨idx', hidx'⟩
  by_cases heq : idx' = idx
  · rw [heq] at hidx'
    exact Set.disjoint_left.mp
      (scaledRBCDiscHandle_disjoint_interior (holeRadius_pos branch idx.1)
        (fun _ hx => holeBall_core branch idx hx))
      hp hidx'
  · have hp_hole : p ∈ holesRBC branch idx := by
      rw [holesRBC_eq_disc_union_torus]
      exact Or.inl hp
    have hdisj :=
      ((holeBall_pairwiseDisjoint branch heq).preimage handleToEuc4).mono
        (scaledRBCHandle_subset_ball (holeCenter branch idx') (holeRadius_pos branch idx'.1))
        (scaledRBCHandle_subset_ball (holeCenter branch idx) (holeRadius_pos branch idx.1))
    exact Set.disjoint_left.mp hdisj (interior_subset hidx') hp_hole

/-- Every Cantor-set solid torus `cantorSolidTorus ω` is disjoint from every red blood cell hole⁺
(BKKPR §28.4.2). -/
theorem cantorSolidTorus_disjoint_holesRBC (branch : FinWord → ℕ) (ω : InfWord)
    (idx : HoleIndex branch) :
    Disjoint (cantorSolidTorus ω) (holesRBC branch idx) := by
  rw [Set.disjoint_left]
  intro p hpT hpR
  have hmem : ‖(p.2 : Euc 2)‖ ∈ handleGapInterval idx.1 :=
    (holesRBC_subset_gapShell branch idx.1 idx.2 hpR).2
  have heq : ‖(p.2 : Euc 2)‖ = handleInfRadius ω := hpT
  exact handleInfRadius_not_mem_handleGapInterval ω idx.1 (heq ▸ hmem)

/-- **BKKPR §28.4.2 (Automatic Shrinking Slice Containment)**: every Cantor-set solid torus
`D² × S¹_{r_ω}` is wholly contained in `standardDesignH branch`. -/
theorem cantorSolidTorus_subset_standardDesignH (branch : FinWord → ℕ) (ω : InfWord) :
    cantorSolidTorus ω ⊆ standardDesignH branch := by
  intro p hp hmem
  rcases Set.mem_iUnion.mp hmem with ⟨idx, hidx⟩
  exact Set.disjoint_left.mp (cantorSolidTorus_disjoint_holesRBC branch ω idx) hp
    (interior_subset hidx)

/-- The entire inner region `{‖p.2‖ ≤ 2 / 3}` is contained in `standardDesignH branch`. -/
theorem centralCore_subset_standardDesignH (branch : FinWord → ℕ) :
    {p : ClosedUnitBall 2 × ClosedUnitBall 2 | ‖(p.2 : Euc 2)‖ ≤ 2 / 3} ⊆
      standardDesignH branch := by
  intro p hp hmem
  rcases Set.mem_iUnion.mp hmem with ⟨idx, hidx⟩
  have hgap := (holesRBC_subset_gapShell branch idx.1 idx.2 (interior_subset hidx)).2
  have hgt : (2 / 3 : ℝ) < ‖(p.2 : Euc 2)‖ :=
    (handleGapInterval_subset_Ioo_two_thirds_one idx.1 hgap).1
  linarith [show ‖(p.2 : Euc 2)‖ ≤ 2 / 3 from hp]

/-- Quantitative diameter decay bound `Metric.diam (holesRBC branch ⟨w, j⟩) ≤ (1/3)^{|w|+2} / 2`. -/
theorem holesRBC_diam_le (branch : FinWord → ℕ) (w : FinWord) (j : Fin (branch w)) :
    Metric.diam (holesRBC branch ⟨w, j⟩) ≤ (1 / 3 : ℝ) ^ (w.length + 2) / 2 :=
  (diam_scaledRBCHandle_le (holeCenter branch ⟨w, j⟩) (holeRadius_pos branch w)).trans
    (holeRadius_le_half_gap branch w)

/-- **BKKPR Lemma 28.17, Scholium 28.18, and Lemma 28.19 (Perturbed Cantor-Shell Confinement)**:
Using `exists_cantor_perturbation_pairs` and `perturbed_radius_confinement`, there exist
non-endpoint Cantor perturbation pairs `(ωHat, ωTop)` with `dHat w = handleInfRadius (ωHat w)`
and `dTop w = handleInfRadius (ωTop w)` such that for EVERY `branch : FinWord → ℕ`:
1. Every hole⁺ `holesRBC branch ⟨w, j⟩` lies strictly inside the perturbed Cantor shell
   `{p | ‖p.1‖ < 2/3 ∧ ‖p.2‖ ∈ (dHat w, dTop w)}`;
2. Both bounding Cantor solid tori `cantorSolidTorus (ωHat w)` and `cantorSolidTorus (ωTop w)` lie
   in `standardDesignH branch`;
3. **Lemma 28.19 Confinement**: if `holesRBC branch ⟨u, j⟩` meets the closed gap shell
   `{p | ‖p.2‖ ∈ [r_{w·1}(0), r_{w·0}(1)]}`, then `u.length ≤ w.length`. -/
theorem exists_perturbed_shell_confinement :
    ∃ (ωHat ωTop : FinWord → InfWord),
      let dHat : FinWord → ℝ := fun w => handleInfRadius (ωHat w)
      let dTop : FinWord → ℝ := fun w => handleInfRadius (ωTop w)
      (∀ w, Set.Icc (dHat w) (dTop w) ⊆ Set.Ioo (handleRadius w 1) (handleRadius w 0)) ∧
      (∀ (branch : FinWord → ℕ) (w : FinWord) (j : Fin (branch w)),
        holesRBC branch ⟨w, j⟩ ⊆
          {p | ‖(p.1 : Euc 2)‖ < 2 / 3 ∧ ‖(p.2 : Euc 2)‖ ∈ Set.Ioo (dHat w) (dTop w)}) ∧
      (∀ (branch : FinWord → ℕ) (w : FinWord),
        cantorSolidTorus (ωHat w) ⊆ standardDesignH branch ∧
        cantorSolidTorus (ωTop w) ⊆ standardDesignH branch) ∧
      (∀ (branch : FinWord → ℕ) (u w : FinWord) (j : Fin (branch u)),
        (holesRBC branch ⟨u, j⟩ ∩
          {p | ‖(p.2 : Euc 2)‖ ∈
            Set.Icc (handleRadius (w ++ [true]) 0) (handleRadius (w ++ [false]) 1)}).Nonempty →
        u.length ≤ w.length) := by
  obtain ⟨ωHat, ωTop, _, _, hHat, hTop, hScholium, _, _, _⟩ := exists_cantor_perturbation_pairs
  refine ⟨ωHat, ωTop, hScholium, ?_, ?_, ?_⟩
  · intro branch w j p hp
    have hgap := holesRBC_subset_gapShell branch w j hp
    refine ⟨hgap.1, ?_, ?_⟩
    · exact lt_trans (hHat w).2 hgap.2.1
    · exact lt_trans hgap.2.2 (hTop w).1
  · intro branch w
    exact ⟨cantorSolidTorus_subset_standardDesignH branch (ωHat w),
      cantorSolidTorus_subset_standardDesignH branch (ωTop w)⟩
  · intro branch u w j ⟨p, hpR, hpW⟩
    have hgap := holesRBC_subset_gapShell branch u j hpR
    have hIn : ‖(p.2 : Euc 2)‖ ∈ Set.Icc (handleInfRadius (ωHat u)) (handleInfRadius (ωTop u)) :=
      ⟨(lt_trans (hHat u).2 hgap.2.1).le, (lt_trans hgap.2.2 (hTop u).1).le⟩
    exact perturbed_radius_confinement (hScholium u) ⟨‖(p.2 : Euc 2)‖, hIn, hpW⟩

/-- **BKKPR Lemma 28.2 (Cantor Solid-Torus Separation of Holes⁺)**:
For any two distinct words `u ≠ w`, there exists an explicit infinite binary word `ω` with
infinitely many `true`s whose Cantor solid torus `cantorSolidTorus ω ⊆ standardDesignH branch`
strictly separates `holesRBC branch ⟨u, j₁⟩` and `holesRBC branch ⟨w, j₂⟩` in the second-disc
radial coordinate `‖p.2‖`. -/
theorem holesRBC_separated_by_cantorSolidTorus (branch : FinWord → ℕ)
    {u w : FinWord} (huw : u ≠ w) (j₁ : Fin (branch u)) (j₂ : Fin (branch w)) :
    ∃ ω : InfWord,
      (∀ N : ℕ, ∃ n ≥ N, ω n = true) ∧
      cantorSolidTorus ω ⊆ standardDesignH branch ∧
      ((∀ p ∈ holesRBC branch ⟨u, j₁⟩, ‖(p.2 : Euc 2)‖ < handleInfRadius ω) ∧
        (∀ q ∈ holesRBC branch ⟨w, j₂⟩, handleInfRadius ω < ‖(q.2 : Euc 2)‖) ∨
       (∀ q ∈ holesRBC branch ⟨w, j₂⟩, ‖(q.2 : Euc 2)‖ < handleInfRadius ω) ∧
        (∀ p ∈ holesRBC branch ⟨u, j₁⟩, handleInfRadius ω < ‖(p.2 : Euc 2)‖)) := by
  rcases finWord_cantor_separation huw with hlt | hlt
  · obtain ⟨ω, htrue, h1, h2, _, _, _⟩ := exists_separating_infWord_of_finWord_lt huw hlt
    refine ⟨ω, htrue, cantorSolidTorus_subset_standardDesignH branch ω, Or.inl ⟨?_, ?_⟩⟩
    · intro p hp
      exact lt_trans (holesRBC_subset_gapShell branch u j₁ hp).2.2 h1
    · intro q hq
      exact lt_trans h2 (holesRBC_subset_gapShell branch w j₂ hq).2.1
  · obtain ⟨ω, htrue, h1, h2, _, _, _⟩ := exists_separating_infWord_of_finWord_lt huw.symm hlt
    refine ⟨ω, htrue, cantorSolidTorus_subset_standardDesignH branch ω, Or.inr ⟨?_, ?_⟩⟩
    · intro q hq
      exact lt_trans (holesRBC_subset_gapShell branch w j₂ hq).2.2 h1
    · intro p hp
      exact lt_trans h2 (holesRBC_subset_gapShell branch u j₁ hp).2.1

/-- **Unconditional α-Shrink for the Canonical Standard 2-Handle Design (BKKPR Proposition 28.21)**:
For EVERY multiplicity function `branch : FinWord → ℕ`, the canonical red-blood-cell holes⁺
decomposition `standardHolesDecomp branch` of `D² × D²` shrinks to a homeomorphism
`α : (D² × D²) ≃ₜ (D² × D²) / H⁺` agreeing with `(standardHolesDecomp branch).proj` on
`stdAttachingCollar ∪ HandleBoundary`. -/
theorem alpha_shrink_canonicalStandardHandleDesign (branch : FinWord → ℕ) :
    ∃ α : (ClosedUnitBall 2 × ClosedUnitBall 2) ≃ₜ (standardHolesDecomp branch).QuotSpace,
      ∀ p ∈ stdAttachingCollar ∪ HandleBoundary, α p = (standardHolesDecomp branch).proj p :=
  (canonicalStandardHandleDesign branch).alpha_shrink

/-- **Unconditional Nowhere-Dense Singular Image (BKKPR Proposition 28.23)**:
For EVERY multiplicity function `branch : FinWord → ℕ`, the singular image of
`standardHolesDecomp branch` is nowhere dense in `(D² × D²) / H⁺`. -/
theorem isNowhereDense_singularImage_canonicalStandardHandleDesign (branch : FinWord → ℕ) :
    IsNowhereDense
      {y : (standardHolesDecomp branch).QuotSpace |
        ((standardHolesDecomp branch).proj ⁻¹' {y}).Nontrivial} :=
  (canonicalStandardHandleDesign branch).isNowhereDense_singularImage

end Poincare4DModern.Core
