import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Depth1Shared4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 6a): Universal Per-Handle Base Alignment Engine
(`OAI_SwarmP1BDirect_Step1_L17_4_BaseAlign4D`)

Provides:
1. `step1_surface_basis_disj_torusInt_and_core`: every basis attaching region `S.basisA/B l`
   lies on `‖v‖ = 1` and is therefore 100% disjoint from `⋃ l', S.torusMap l' '' modelPuncturedTorus4DInt`
   and from `S.toThickened.coreSurface`.
2. `step1_basisCore_t1_subset_capCore`: the `t = 1` boundary of `basisCoreTransport S l side` is
   contained in `Set.range C.disc.core` for any cap `C` attached to `S.basis{A,B} l`.
3. `step1_caps_align_transverse_to_SB_family`: simultaneously runs `BasisPush4D` + `FlatBaseTr4D`
   inside pairwise-disjoint handle neighborhoods `O_SB h` (fixing `Z_fix h` pointwise) and composes
   the resulting diffeomorphisms via `step1_compose_disjoint_diffeos`, outputting aligned caps
   `C_out` that avoid `step1_surfaceBasisCoreSet (S_B h)` and hit every `S_B h.coreSurface` finitely,
   4D-transversely, inside `strictRootPuncturedBase`, and **globally injectively** across all caps!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Basis Attaching Regions vs `modelPuncturedTorus4DInt` & `coreSurface` -/

lemma step1_torusBasis_norm_v (side : Bool) (p : attachingRegion) :
    ‖torusThickInvV (if side then torusBasisBMap p else torusBasisAMap p)‖ = 1 := by
  have h1 : ‖p.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hanti : ‖torusAntiE0‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, euc2_norm_sq_expand]
    simp [torusAntiE0]
  have hbase : ‖torusBaseE0‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, euc2_norm_sq_expand]
    simp [torusBaseE0]
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap]
    have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D, hanti]
    have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0‖ = 1 := by
      rw [norm_rotAngle2D, hbase]
    rw [(torusThickInv_leftInverse h1 hφ hv.le).2.2, hv]
  · simp only [↓reduceIte, torusBasisBMap]
    have hθ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D, hanti]
    have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D, hanti]
    rw [(torusThickInv_leftInverse hθ h1 hv.le).2.2, hv]

lemma step1_torusBasis_mem_torus (side : Bool) (p : attachingRegion) :
    (if side then torusBasisBMap p else torusBasisAMap p) ∈ modelPuncturedTorus4D := by
  have hanti : ‖torusAntiE0‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, euc2_norm_sq_expand]; simp [torusAntiE0]
  have hbase : ‖torusBaseE0‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, euc2_norm_sq_expand]; simp [torusBaseE0]
  have hrot_anti (t : ℝ) (ht : |t| ≤ 1 / 8) :
      (1 / 16 : ℝ) ≤ ‖rotAngle2D t torusAntiE0 - torusBaseE0‖ ^ 2 := by
    have hcos : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_le.mp ht, Real.pi_gt_three],
      by linarith [abs_le.mp ht, Real.pi_gt_three]⟩
    have hc0 : (rotAngle2D t torusAntiE0 - torusBaseE0) 0 = -(Real.cos t + 1) := by
      simp [rotAngle2D, torusAntiE0, torusBaseE0]; ring
    have hsq := euc2_norm_sq_expand (rotAngle2D t torusAntiE0 - torusBaseE0)
    rw [hc0] at hsq
    nlinarith [sq_nonneg ((rotAngle2D t torusAntiE0 - torusBaseE0) 1)]
  have hcoord0 : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    have hle : |(p.1.2 : Euc 2) 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    nlinarith
  cases side
  · dsimp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap]
    let θ : BoundaryS1 := ⟨p.1.1.1, p.2⟩
    let φ : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, hanti])⟩
    let v : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, hbase])⟩
    refine ⟨((θ, φ), v), ⟨?_, trivial⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ ‖(θ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc2) - torusBaseE0‖ ^ 2
    nlinarith [sq_nonneg ‖(θ : Euc2) - torusBaseE0‖, hrot_anti _ hcoord0]
  · dsimp only [↓reduceIte, torusBasisBMap]
    let θ : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, hanti])⟩
    let φ : BoundaryS1 := ⟨p.1.1.1, p.2⟩
    let v : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, hanti])⟩
    refine ⟨((θ, φ), v), ⟨?_, trivial⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ ‖(θ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc2) - torusBaseE0‖ ^ 2
    nlinarith [sq_nonneg ‖(φ : Euc2) - torusBaseE0‖, hrot_anti _ hcoord0]

/-- Every basis attaching region `S.basisA/B l` is 100% disjoint from ALL torus interiors
`S.torusMap l' '' modelPuncturedTorus4DInt` and from the full `S.toThickened.coreSurface`. -/
lemma step1_surface_basis_disj_torusInt_and_core
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (l : Fin S.toThickened.genus) (side : Bool) :
    Disjoint (Set.range (if side then S.toThickened.basisB l else S.toThickened.basisA l).map)
        (⋃ l' : Fin S.toThickened.genus, S.torusMap l' '' modelPuncturedTorus4DInt) ∧
      Disjoint (Set.range (if side then S.toThickened.basisB l else S.toThickened.basisA l).map)
        S.toThickened.coreSurface := by
  have hMap_eq (p : attachingRegion) :
      (if side then S.toThickened.basisB l else S.toThickened.basisA l).map p =
        S.torusMap l (if side then torusBasisBMap p else torusBasisAMap p) := by
    cases side
    · exact S.basisA_eq l p
    · exact S.basisB_eq l p
  have hTorus_mem (p : attachingRegion) :
      (if side then torusBasisBMap p else torusBasisAMap p) ∈ modelPuncturedTorus4D :=
    step1_torusBasis_mem_torus side p
  have hNorm_v (p : attachingRegion) :
      ‖torusThickInvV (if side then torusBasisBMap p else torusBasisAMap p)‖ = 1 :=
    step1_torusBasis_norm_v side p
  have hPunct_gt (p : attachingRegion) :
      (1 / 16 : ℝ) <
        ‖torusThickInvTheta (if side then torusBasisBMap p else torusBasisAMap p) - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi (if side then torusBasisBMap p else torusBasisAMap p) - torusBaseE0‖ ^ 2 := by
    have hanti : ‖torusAntiE0‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, euc2_norm_sq_expand]; simp [torusAntiE0]
    have hbase : ‖torusBaseE0‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, euc2_norm_sq_expand]; simp [torusBaseE0]
    have h1 : ‖p.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hcoord0 : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      have hle : |(p.1.2 : Euc 2) 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      nlinarith
    have hrot_gt : (1 / 16 : ℝ) < ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
      have hcos : 0 ≤ Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_le.mp hcoord0, Real.pi_gt_three],
          by linarith [abs_le.mp hcoord0, Real.pi_gt_three]⟩
      have hc0 : (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0) 0 =
          -(Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) + 1) := by
        simp [rotAngle2D, torusAntiE0, torusBaseE0]; ring
      have hsq := euc2_norm_sq_expand (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0)
      rw [hc0] at hsq
      nlinarith [sq_nonneg ((rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0) 1)]
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap]
      have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, hanti]
      have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, hbase]
      have hinv := torusThickInv_leftInverse h1 hφ hv.le
      rw [hinv.1, hinv.2.1]; nlinarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖]
    · simp only [↓reduceIte, torusBasisBMap]
      have hθ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, hanti]
      have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, hanti]
      have hinv := torusThickInv_leftInverse hθ h1 hv.le
      rw [hinv.1, hinv.2.1]; nlinarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖]
  constructor
  · refine disjoint_iUnion_right.mpr fun l' => Set.disjoint_left.mpr ?_
    rintro _ ⟨p, rfl⟩ ⟨w, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpt, hvOpen⟩, rfl⟩, hEq⟩
    rw [hMap_eq p] at hEq
    have hwm : torusThickMap θ.1 φ.1 v.1 ∈ modelPuncturedTorus4D :=
      ⟨((θ, φ), v), ⟨show (1 / 16 : ℝ) ≤ _ from le_of_lt hpt, trivial⟩, rfl⟩
    by_cases hll : l' = l
    · subst hll
      have hwEq := S.injOn_torus l' hwm (hTorus_mem p) hEq
      have hv1 := hNorm_v p
      rw [← hwEq, (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)).2.2] at hv1
      have hlt : ‖(v : Euc2)‖ < 1 := mem_ball_zero_iff.mp hvOpen
      linarith
    · exact Set.disjoint_left.mp (S.torus_pw_disjoint hll) ⟨_, hwm, hEq⟩ ⟨_, hTorus_mem p, rfl⟩
  · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hCore
    rw [hMap_eq p] at hCore
    rw [S.coreSurface_eq] at hCore
    rcases hCore with hBase | hTor
    · exact torusMap_not_mem_base_of_punct_gt S l (hTorus_mem p) (hPunct_gt p)
        (image_mono (image_mono inter_subset_left) hBase)
    · rcases mem_iUnion.mp hTor with ⟨l', w, ⟨⟨θ, φ⟩, hpt, rfl⟩, hEq⟩
      have hwm : torusThickMap θ.1 φ.1 0 ∈ modelPuncturedTorus4D :=
        ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hpt, trivial⟩, rfl⟩
      by_cases hll : l' = l
      · subst hll
        have hwEq := S.injOn_torus l' hwm (hTorus_mem p) hEq
        have hv1 := hNorm_v p
        rw [← hwEq, (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
          (mem_sphere_zero_iff_norm.mp φ.2) (by simp)).2.2, norm_zero] at hv1
        norm_num at hv1
      · exact Set.disjoint_left.mp (S.torus_pw_disjoint hll) ⟨_, hwm, hEq⟩ ⟨_, hTorus_mem p, rfl⟩

/-- The `t = 1` boundary of `basisCoreTransport S l side` lies inside `Set.range C.disc.core`
for any `SmoothCap4D` attached to `S.basis{A,B} l`. -/
lemma step1_basisCore_t1_subset_capCore
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (l : Fin S.toThickened.genus) (side : Bool)
    (C : SmoothCap4D (if side then S.toThickened.basisB l else S.toThickened.basisA l)) :
    basisCoreTransport S l side '' {p : BasisCoreAnnulus | (p.2 : ℝ) = 1} ⊆ Set.range C.disc.core := by
  rintro _ ⟨⟨θ, t⟩, ht1, rfl⟩
  have ht_eq : t = basisCoreTimeOne := Subtype.ext ht1
  rw [ht_eq]
  let pa : attachingRegion := ⟨(boundaryS1ToD2 θ, ⟨0, mem_closedBall_self zero_le_one⟩), θ.2⟩
  refine ⟨boundaryS1ToD2 θ, ?_⟩
  change C.disc.framing pa.1 = _
  rw [C.disc.agrees_boundary pa]
  cases side
  · exact (basisCoreTransport_A_at_one S l θ).symm
  · exact (basisCoreTransport_B_at_one S l θ).symm

/-! ## Section 2 — Universal Per-Handle Base Alignment (`step1_caps_align_transverse_to_SB_family`) -/

/-- Simultaneously runs `BasisPush4D` + `FlatBaseTr4D` inside pairwise-disjoint handle rooms
`O_SB h` (fixing `Z_fix h` pointwise) and composes the diffeomorphisms per cap via
`step1_compose_disjoint_diffeos`, producing caps `C_out` that avoid `step1_surfaceBasisCoreSet (S_B h)`
and hit every `S_B h.coreSurface` finitely, 4D-transversely, inside `strictRootPuncturedBase`,
and **globally injectively** (no two distinct `(α, x)` share a hit on `S_B h.coreSurface`)! -/
theorem step1_caps_align_transverse_to_SB_family
    {K : Set M} {H A : Type}
    {b_SB : H → FramedDiskBoundary M K} (S_B : ∀ h : H, SmoothModelSurfaceStage4D (b_SB h))
    (O_SB : H → Set M) (Z_fix : H → Set M)
    (hOSB_open : ∀ h, IsOpen (O_SB h))
    (hOSB_th : ∀ h, (S_B h).toThickened.thickening ⊆ O_SB h)
    (hOSB_pw : Pairwise fun h₁ h₂ => Disjoint (O_SB h₁) (O_SB h₂))
    (hOSB_K : ∀ h, Disjoint (O_SB h) K)
    (hOSB_lf : LocallyFinite O_SB)
    (hZfix_cl : ∀ h, IsClosed (Z_fix h))
    (hZfix_bSB : ∀ h, Set.range (b_SB h).map ⊆ Z_fix h)
    (hZfix_torInt : ∀ h l, Disjoint (Z_fix h) ((S_B h).torusMap l '' modelPuncturedTorus4DInt))
    (hZfix_torCore : ∀ h l, Disjoint ((S_B h).torusMap l '' modelPuncturedTorusCore) (Z_fix h))
    {b_A : A → FramedDiskBoundary M K} (C_in : ∀ α : A, SmoothCap4D (b_A α))
    (hFinHitA : ∀ h : H, {α : A | (Set.range (C_in α).disc.framing ∩ O_SB h).Nonempty}.Finite)
    (hBdy_fix : ∀ α h, Set.range (b_A α).map ⊆ Z_fix h ∪ (O_SB h)ᶜ)
    (hHits_disj_Z : ∀ α h, Disjoint (Set.range (C_in α).disc.core ∩ (S_B h).toThickened.coreSurface) (Z_fix h))
    (hDisj_t1 : ∀ α h l side,
      Disjoint (Set.range (C_in α).disc.core)
        (basisCoreTransport (S_B h) l side '' {p : BasisCoreAnnulus | (p.2 : ℝ) = 1}))
    (hSelfFin : ∀ α : A, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      (C_in α).disc.core p.1 = (C_in α).disc.core p.2}.Finite)
    (hPairFin : ∀ α₁ α₂ : A, α₁ ≠ α₂ →
      {p : ClosedD2 × ClosedD2 | (C_in α₁).disc.core p.1 = (C_in α₂).disc.core p.2}.Finite) :
    ∃ (Φ : H → SmoothDiffeo4D M) (C_out : ∀ α : A, SmoothCap4D (b_A α)),
      (∀ h x, x ∉ O_SB h → Φ h x = x) ∧
      (∀ h x, x ∈ Z_fix h → Φ h x = x) ∧
      (∀ α, ∃ Ψ : SmoothDiffeo4D M,
        (∀ x, (∀ h, (Set.range (C_in α).disc.framing ∩ O_SB h).Nonempty → x ∉ O_SB h) → Ψ x = x) ∧
        (∀ h, (Set.range (C_in α).disc.framing ∩ O_SB h).Nonempty → ∀ x ∈ O_SB h, Ψ x = Φ h x) ∧
        (∀ z : Euc4, (C_out α).disc.extMap z = Ψ ((C_in α).disc.extMap z)) ∧
        (∀ p : StandardHandle, (C_out α).disc.framing p = Ψ ((C_in α).disc.framing p)) ∧
        (∀ u : ClosedD2, (C_out α).disc.core u = Ψ ((C_in α).disc.core u))) ∧
      (∀ α, Set.range (C_out α).disc.framing ⊆
        Set.range (C_in α).disc.framing ∪
          ⋃ (h : H) (_ : (Set.range (C_in α).disc.framing ∩ O_SB h).Nonempty), O_SB h) ∧
      (∀ α, (C_out α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (C_in α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪
          ⋃ (h : H) (_ : (Set.range (C_in α).disc.framing ∩ O_SB h).Nonempty), O_SB h) ∧
      (∀ α h, Disjoint (Set.range (C_out α).disc.core) (step1_surfaceBasisCoreSet (S_B h))) ∧
      (∀ α h (x : ClosedD2), (C_out α).disc.core x ∈ (S_B h).toThickened.coreSurface →
        ∃ u ∈ strictRootPuncturedBase (S_B h).toThickened.genus,
          (S_B h).baseMap (euc2ProdToEuc4 (u, 0)) = (C_out α).disc.core x) ∧
      (∀ α h (x : ClosedD2) (u : Euc2), u ∈ strictRootPuncturedBase (S_B h).toThickened.genus →
        IsManifoldTransverseAt 4 (discCoreMap4D (C_out α).disc)
          (fun w : Euc2 => (S_B h).baseMap (euc2ProdToEuc4 (w, 0))) x.1 u) ∧
      (∀ h : H, {p : A × ClosedD2 | (C_out p.1).disc.core p.2 ∈ (S_B h).toThickened.coreSurface}.Finite) ∧
      (∀ α₁ α₂ h (x₁ x₂ : ClosedD2),
        (C_out α₁).disc.core x₁ ∈ (S_B h).toThickened.coreSurface →
        (C_out α₁).disc.core x₁ = (C_out α₂).disc.core x₂ → α₁ = α₂ ∧ x₁ = x₂) := by
  classical
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace StandardHandle := inferInstance
  -- Step 1: Build per-handle diffeomorphism `Φ h` supported in `O_SB h` fixing `Z_fix h`!
  have hTorInt_sub_OSB (h : H) (l : Fin (S_B h).toThickened.genus) :
      (S_B h).torusMap l '' modelPuncturedTorus4DInt ⊆ O_SB h := by
    have hsub : modelPuncturedTorus4DInt ⊆ modelPuncturedTorus4D := by
      rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpt, _⟩, rfl⟩
      exact ⟨((θ, φ), v), ⟨show (1 / 16 : ℝ) ≤ _ from le_of_lt hpt, trivial⟩, rfl⟩
    refine (image_mono hsub).trans (Subset.trans ?_ (hOSB_th h))
    rw [(S_B h).thickening_eq]
    exact (subset_iUnion (fun l' => (S_B h).torusMap l' '' modelPuncturedTorus4D) l).trans subset_union_right
  have hPhi_ex : ∀ h : H, ∃ Φ : SmoothDiffeo4D M,
      (∀ x ∉ O_SB h, Φ x = x) ∧
      (∀ x ∈ Z_fix h, Φ x = x) ∧
      (∀ α, (Set.range (C_in α).disc.framing ∩ O_SB h).Nonempty →
        Disjoint (Φ '' Set.range (C_in α).disc.core) (step1_surfaceBasisCoreSet (S_B h))) ∧
      (∀ α, (Set.range (C_in α).disc.framing ∩ O_SB h).Nonempty →
        ∀ x : ClosedD2, Φ ((C_in α).disc.core x) ∈ (S_B h).toThickened.coreSurface →
          ∃ u ∈ strictRootPuncturedBase (S_B h).toThickened.genus,
            (S_B h).baseMap (euc2ProdToEuc4 (u, 0)) = Φ ((C_in α).disc.core x)) ∧
      (∀ α, (Set.range (C_in α).disc.framing ∩ O_SB h).Nonempty →
        ∀ (x : ClosedD2) (u : Euc2), u ∈ strictRootPuncturedBase (S_B h).toThickened.genus →
          IsManifoldTransverseAt 4 (Φ ∘ discCoreMap4D (C_in α).disc)
            (fun w : Euc2 => (S_B h).baseMap (euc2ProdToEuc4 (w, 0))) x.1 u) ∧
      (∀ α, (Set.range (C_in α).disc.framing ∩ O_SB h).Nonempty →
        {x : ClosedD2 | Φ ((C_in α).disc.core x) ∈ (S_B h).toThickened.coreSurface}.Finite) ∧
      (∀ α₁ α₂, (Set.range (C_in α₁).disc.framing ∩ O_SB h).Nonempty →
        (Set.range (C_in α₂).disc.framing ∩ O_SB h).Nonempty →
        ∀ x₁ x₂ : ClosedD2, Φ ((C_in α₁).disc.core x₁) ∈ (S_B h).toThickened.coreSurface →
          Φ ((C_in α₁).disc.core x₁) = Φ ((C_in α₂).disc.core x₂) → α₁ = α₂ ∧ x₁ = x₂) := fun h => by
    let F_h : Finset A := (hFinHitA h).toFinset
    let N : ℕ := F_h.card
    let e : Fin N ≃ {α : A // α ∈ F_h} := (Fintype.equivFinOfCardEq (Fintype.card_coe F_h)).symm
    let αOf (i : Fin N) : A := (e i).1
    have hα_inj : Function.Injective αOf := fun i₁ i₂ hEq => e.injective (Subtype.ext hEq)
    let C_f : ∀ i : Fin N, SmoothCap4D (b_A (αOf i)) := fun i => C_in (αOf i)
    let P_dp : Set M :=
      ⋃ (i₁ : Fin N) (i₂ : Fin N),
        (fun p : ClosedD2 × ClosedD2 => (C_f i₁).disc.core p.1) ''
          {p : ClosedD2 × ClosedD2 | (i₁, p.1) ≠ (i₂, p.2) ∧ (C_f i₁).disc.core p.1 = (C_f i₂).disc.core p.2}
    have hPdp_fin : P_dp.Finite := by
      refine Set.finite_iUnion fun i₁ => Set.finite_iUnion fun i₂ => Set.Finite.image _ ?_
      by_cases hij : i₁ = i₂
      · subst hij
        refine (hSelfFin (αOf i₁)).subset fun p hp => ?_
        exact ⟨fun h => hp.1 (by rw [h]), hp.2⟩
      · exact (hPairFin (αOf i₁) (αOf i₂) (fun h => hij (hα_inj h))).subset fun p hp => hp.2
    have hPdp_sub_union : P_dp ⊆ ⋃ i : Fin N, Set.range (C_f i).disc.core := by
      rintro y hy
      rcases mem_iUnion₂.mp hy with ⟨i₁, i₂, p, -, rfl⟩
      exact mem_iUnion.mpr ⟨i₁, p.1, rfl⟩
    have hCore_eq (i : Fin N) : discCoreMap4D (C_f i).disc '' ClosedD2 = Set.range (C_f i).disc.core := by
      ext y; constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨u, hu⟩, ((C_f i).disc.extMap_eq (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm⟩
      · rintro ⟨x, rfl⟩
        exact ⟨x.1, x.2, (C_f i).disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)⟩
    have hUnion_eq : (⋃ i : Fin N, discCoreMap4D (C_f i).disc '' ClosedD2) = ⋃ i : Fin N, Set.range (C_f i).disc.core := by
      simp_rw [hCore_eq]
    have hDisj_t1_h : ∀ (l : Fin (S_B h).toThickened.genus) (side : Bool),
        Disjoint ((⋃ i : Fin N, discCoreMap4D (C_f i).disc '' ClosedD2) ∪ P_dp)
          (basisCoreTransport (S_B h) l side '' {p : BasisCoreAnnulus | (p.2 : ℝ) = 1}) := fun l side => by
      rw [hUnion_eq, union_eq_left.mpr hPdp_sub_union]
      exact disjoint_iUnion_left.mpr fun i => hDisj_t1 (αOf i) h l side
    obtain ⟨Φ₁, hΦ₁_supp, hΦ₁_Z, hΦ₁_basis⟩ :=
      step1_push_family_off_surfaceBasisCoreSet (S_B h)
        (fun i => discCoreMap4D (C_f i).disc)
        (fun i => (C_f i).disc.contMDiff_extMap.comp
          (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff)
        P_dp hPdp_fin (Z_fix h) (hZfix_cl h) (hZfix_torInt h) hDisj_t1_h
    have hΦ₁_out (x : M) (hx : x ∉ O_SB h) : Φ₁ x = x :=
      hΦ₁_supp x fun hU => hx (by rcases mem_iUnion.mp hU with ⟨l, hl⟩; exact hTorInt_sub_OSB h l hl)
    have hΦ₁_maps : MapsTo Φ₁ (O_SB h) (O_SB h) := fun x hx => by
      by_contra hnot
      exact hnot ((Φ₁.injective (hΦ₁_out _ hnot)).symm ▸ hx)
    have hΦ₁_bdy (i : Fin N) (p : attachingRegion) : Φ₁ ((b_A (αOf i)).map p) = (b_A (αOf i)).map p :=
      (hBdy_fix (αOf i) h ⟨p, rfl⟩).elim (hΦ₁_Z _) (hΦ₁_out _)
    have hΦ₁_K (i : Fin N) : Disjoint (Φ₁ '' Set.range (C_f i).disc.framing) K := by
      rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩ hyK
      by_cases hO : (C_f i).disc.framing p ∈ O_SB h
      · exact Set.disjoint_left.mp (hOSB_K h) (hΦ₁_maps hO) hyK
      · rw [hΦ₁_out _ hO] at hyK
        exact Set.disjoint_left.mp (C_f i).disc.disjoint_K ⟨p, rfl⟩ hyK
    let C_mid : ∀ i : Fin N, SmoothCap4D (b_A (αOf i)) := fun i =>
      (C_f i).mapDiffeoRel Φ₁ (hΦ₁_K i) (hΦ₁_bdy i)
    have hCmid_core (i : Fin N) (x : ClosedD2) : (C_mid i).disc.core x = Φ₁ ((C_f i).disc.core x) := rfl
    have hCmid_range (i : Fin N) : Set.range (C_mid i).disc.core = Φ₁ '' Set.range (C_f i).disc.core := by
      ext y; simp [hCmid_core]
    have hUnion_mid : (⋃ i : Fin N, Set.range (C_mid i).disc.core) ∪ (Φ₁ '' P_dp) =
        Φ₁ '' ((⋃ i : Fin N, discCoreMap4D (C_f i).disc '' ClosedD2) ∪ P_dp) := by
      rw [hUnion_eq, image_union, image_iUnion]; simp_rw [hCmid_range]
      rw [image_iUnion]
    have hHits_mid_Z : Disjoint ((⋃ i : Fin N, Set.range (C_mid i).disc.core) ∩ (S_B h).toThickened.coreSurface) (Z_fix h) := by
      rw [Set.disjoint_left]; rintro y ⟨hyU, hyC⟩ hyZ
      rcases mem_iUnion.mp hyU with ⟨i, ⟨x, hEq⟩⟩
      rw [hCmid_core i x] at hEq
      have hxEq : (C_f i).disc.core x = y := Φ₁.injective (hEq.trans (hΦ₁_Z y hyZ).symm)
      exact Set.disjoint_left.mp (hHits_disj_Z (αOf i) h) ⟨⟨x, hxEq⟩, hyC⟩ hyZ
    have hPdp_mid_Z : Disjoint ((Φ₁ '' P_dp) ∩ (S_B h).toThickened.coreSurface) (Z_fix h) := by
      refine hHits_mid_Z.mono_left (inter_subset_inter_left _ ?_)
      rintro _ ⟨z, hz, rfl⟩
      rcases mem_iUnion.mp (hPdp_sub_union hz) with ⟨i, x, rfl⟩
      exact mem_iUnion.mpr ⟨i, x, rfl⟩
    obtain ⟨Φ₂, hΦ₂_out, hΦ₂_Z, hΦ₂_basis, -, -, hΦ₂_base, hΦ₂_tr, hΦ₂_fin, -, hΦ₂_Pdp⟩ :=
      step1_push_family_to_transverse_base (S_B h) C_mid (O_SB h) (Z_fix h)
        (hOSB_open h) (hZfix_cl h) ((S_B h).toThickened.coreSurface_subset.trans (hOSB_th h))
        (hZfix_torCore h) hHits_mid_Z (hZfix_bSB h) (Φ₁ '' P_dp) (hPdp_fin.image Φ₁) hPdp_mid_Z
        (by rw [hUnion_mid]; exact hΦ₁_basis) ∅ Set.finite_empty
    let Φ : SmoothDiffeo4D M := Φ₁.trans Φ₂
    have hΦ_apply (x : M) : Φ x = Φ₂ (Φ₁ x) := rfl
    have hHit_idx (α : A) (hHit : (Set.range (C_in α).disc.framing ∩ O_SB h).Nonempty) :
        ∃ i : Fin N, αOf i = α := by
      have hmem : α ∈ F_h := (hFinHitA h).mem_toFinset.mpr hHit
      exact ⟨e.symm ⟨α, hmem⟩, congrArg Subtype.val (e.apply_symm_apply ⟨α, hmem⟩)⟩
    refine ⟨Φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [hΦ_apply, hΦ₁_out x hx, hΦ₂_out x hx]
    · intro x hx; rw [hΦ_apply, hΦ₁_Z x hx, hΦ₂_Z x hx]
    · intro α hHit
      obtain ⟨i, rfl⟩ := hHit_idx α hHit
      rw [Set.disjoint_left]; rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ hB
      have hpre : Φ₁ ((C_f i).disc.core x) = Φ₂.toHomeomorph.symm (Φ₂ (Φ₁ ((C_f i).disc.core x))) := by simp
      have hfix : Φ₂.toHomeomorph.symm (Φ₂ (Φ₁ ((C_f i).disc.core x))) = Φ₂ (Φ₁ ((C_f i).disc.core x)) := by
        have h1 := hΦ₂_basis _ hB
        exact Φ₂.injective (by rw [Homeomorph.apply_symm_apply]; exact h1.symm)
      have hmem1 : Φ₁ ((C_f i).disc.core x) ∈ step1_surfaceBasisCoreSet (S_B h) := by
        rw [hpre, hfix]; exact hB
      exact Set.disjoint_left.mp hΦ₁_basis
        ⟨(C_f i).disc.core x, Or.inl (by rw [hUnion_eq]; exact mem_iUnion.mpr ⟨i, x, rfl⟩), rfl⟩ hmem1
    · intro α hHit x hx
      obtain ⟨i, rfl⟩ := hHit_idx α hHit
      exact hΦ₂_base i x hx
    · intro α hHit x u hu
      obtain ⟨i, rfl⟩ := hHit_idx α hHit
      exact hΦ₂_tr i x u hu
    · intro α hHit
      obtain ⟨i, rfl⟩ := hHit_idx α hHit
      refine ((hΦ₂_fin i).image Prod.fst).subset fun x hx => ?_
      obtain ⟨u, hu, huEq⟩ := hΦ₂_base i x hx
      exact ⟨(x, u), ⟨hu, huEq.symm⟩, rfl⟩
    · intro α₁ α₂ hHit₁ hHit₂ x₁ x₂ hx₁ hEq
      obtain ⟨i₁, rfl⟩ := hHit_idx α₁ hHit₁
      obtain ⟨i₂, rfl⟩ := hHit_idx α₂ hHit₂
      by_contra hne
      have hne' : (i₁, x₁) ≠ (i₂, x₂) := fun h =>
        hne ⟨congrArg αOf (congrArg Prod.fst h), congrArg Prod.snd h⟩
      have hcoreEq : (C_f i₁).disc.core x₁ = (C_f i₂).disc.core x₂ := Φ.injective hEq
      have hmemP : (C_f i₁).disc.core x₁ ∈ P_dp :=
        mem_iUnion₂.mpr ⟨i₁, i₂, (x₁, x₂), ⟨hne', hcoreEq⟩, rfl⟩
      exact Set.disjoint_left.mp hΦ₂_Pdp ⟨Φ₁ ((C_f i₁).disc.core x₁), ⟨_, hmemP, rfl⟩, rfl⟩ hx₁
  choose Φ hΦ_out hΦ_Z hΦ_basis hΦ_base hΦ_tr hΦ_fin hΦ_inj using hPhi_ex
  -- Step 2: For each cap `α`, compose `Φ h` over the FINITE set `HitH α` via `step1_compose_disjoint_diffeos`!
  have hHitH_fin (α : A) : {h : H | (Set.range (C_in α).disc.framing ∩ O_SB h).Nonempty}.Finite := by
    have h := step1_locallyFinite_finite_hits hOSB_lf (isCompact_range (C_in α).disc.framing.continuous)
    refine h.subset fun h ⟨y, hyC, hyO⟩ => ⟨y, hyO, hyC⟩
  have hΨ_ex : ∀ α : A, ∃ Ψ : SmoothDiffeo4D M,
      (∀ x, (∀ h, (Set.range (C_in α).disc.framing ∩ O_SB h).Nonempty → x ∉ O_SB h) → Ψ x = x) ∧
      (∀ h, (Set.range (C_in α).disc.framing ∩ O_SB h).Nonempty → ∀ x ∈ O_SB h, Ψ x = Φ h x) ∧
      (∀ h, (Set.range (C_in α).disc.framing ∩ O_SB h).Nonempty → MapsTo Ψ (O_SB h) (O_SB h)) := fun α => by
    let F_α : Finset H := (hHitH_fin α).toFinset
    obtain ⟨Ψ, hOut, hIn, hMaps⟩ := step1_compose_disjoint_diffeos O_SB Φ hOSB_pw hΦ_out F_α
    exact ⟨Ψ,
      fun x hx => hOut x fun h hh => hx h ((hHitH_fin α).mem_toFinset.mp hh),
      fun h hh => hIn h ((hHitH_fin α).mem_toFinset.mpr hh),
      fun h hh => hMaps h ((hHitH_fin α).mem_toFinset.mpr hh)⟩
  choose Ψ hΨ_out hΨ_in hΨ_maps using hΨ_ex
  have hΨ_bdy (α : A) (p : attachingRegion) : Ψ α ((b_A α).map p) = (b_A α).map p := by
    by_cases hEx : ∃ h : H, (Set.range (C_in α).disc.framing ∩ O_SB h).Nonempty ∧ (b_A α).map p ∈ O_SB h
    · obtain ⟨h, hHit, hO⟩ := hEx
      rw [hΨ_in α h hHit _ hO]
      exact (hBdy_fix α h ⟨p, rfl⟩).elim (hΦ_Z h _) (fun hnot => absurd hO hnot)
    · push Not at hEx; exact hΨ_out α _ hEx
  have hΨ_K (α : A) : Disjoint (Ψ α '' Set.range (C_in α).disc.framing) K := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩ hyK
    by_cases hEx : ∃ h : H, (Set.range (C_in α).disc.framing ∩ O_SB h).Nonempty ∧ (C_in α).disc.framing p ∈ O_SB h
    · obtain ⟨h, hHit, hO⟩ := hEx
      exact Set.disjoint_left.mp (hOSB_K h) (hΨ_maps α h hHit hO) hyK
    · push Not at hEx; rw [hΨ_out α _ hEx] at hyK
      exact Set.disjoint_left.mp (C_in α).disc.disjoint_K ⟨p, rfl⟩ hyK
  let C_out : ∀ α : A, SmoothCap4D (b_A α) := fun α =>
    (C_in α).mapDiffeoRel (Ψ α) (hΨ_K α) (hΨ_bdy α)
  have hCout_hit_iff (α : A) (h : H) (x : ClosedD2) (hMem : (C_out α).disc.core x ∈ O_SB h) :
      (Set.range (C_in α).disc.framing ∩ O_SB h).Nonempty ∧ (C_in α).disc.core x ∈ O_SB h ∧
        (C_out α).disc.core x = Φ h ((C_in α).disc.core x) := by
    have hPre : (C_in α).disc.core x ∈ O_SB h := by
      by_contra hnot
      by_cases hEx : ∃ h' : H, (Set.range (C_in α).disc.framing ∩ O_SB h').Nonempty ∧ (C_in α).disc.core x ∈ O_SB h'
      · obtain ⟨h', hHit', hO'⟩ := hEx
        have hne : h' ≠ h := fun heq => hnot (heq ▸ hO')
        have hmem' : (C_out α).disc.core x ∈ O_SB h' := hΨ_maps α h' hHit' hO'
        exact Set.disjoint_left.mp (hOSB_pw hne) hmem' hMem
      · push Not at hEx
        have heq : (C_out α).disc.core x = (C_in α).disc.core x := hΨ_out α _ hEx
        rw [heq] at hMem; exact hnot hMem
    have hHit : (Set.range (C_in α).disc.framing ∩ O_SB h).Nonempty :=
      ⟨(C_in α).disc.core x, (C_in α).disc.range_core_subset ⟨x, rfl⟩, hPre⟩
    exact ⟨hHit, hPre, hΨ_in α h hHit _ hPre⟩
  refine ⟨Φ, C_out, hΦ_out, hΦ_Z,
    fun α => ⟨Ψ α, hΨ_out α, hΨ_in α, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro α _ ⟨p, rfl⟩
    by_cases hEx : ∃ h : H, (Set.range (C_in α).disc.framing ∩ O_SB h).Nonempty ∧ (C_in α).disc.framing p ∈ O_SB h
    · obtain ⟨h, hHit, hO⟩ := hEx
      exact Or.inr (mem_iUnion₂.mpr ⟨h, hHit, hΨ_maps α h hHit hO⟩)
    · push Not at hEx
      change Ψ α ((C_in α).disc.framing p) ∈ _
      rw [hΨ_out α _ hEx]; exact Or.inl ⟨p, rfl⟩
  · rintro α _ ⟨p, hp, rfl⟩
    by_cases hEx : ∃ h : H, (Set.range (C_in α).disc.framing ∩ O_SB h).Nonempty ∧ (C_in α).disc.framing p ∈ O_SB h
    · obtain ⟨h, hHit, hO⟩ := hEx
      exact Or.inr (mem_iUnion₂.mpr ⟨h, hHit, hΨ_maps α h hHit hO⟩)
    · push Not at hEx
      change Ψ α ((C_in α).disc.framing p) ∈ _
      rw [hΨ_out α _ hEx]; exact Or.inl ⟨p, hp, rfl⟩
  · intro α h; rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hB
    have hB_O : (C_out α).disc.core x ∈ O_SB h := by
      rcases mem_iUnion.mp hB with ⟨l, hl⟩
      rcases mem_iUnion.mp hl with ⟨side, hside⟩
      exact hOSB_th h (basisCoreTransport_range_subset_thickening (S_B h) l side hside)
    obtain ⟨hHit, -, hEq⟩ := hCout_hit_iff α h x hB_O
    rw [hEq] at hB
    exact Set.disjoint_left.mp (hΦ_basis h α hHit) ⟨(C_in α).disc.core x, ⟨x, rfl⟩, rfl⟩ hB
  · intro α h x hx
    obtain ⟨hHit, -, hEq⟩ := hCout_hit_iff α h x (hOSB_th h ((S_B h).toThickened.coreSurface_subset hx))
    rw [hEq] at hx ⊢
    exact hΦ_base h α hHit x hx
  · intro α h x u hu hEq
    have hCoreEq : (C_out α).disc.core x = (S_B h).baseMap (euc2ProdToEuc4 (u, 0)) :=
      ((C_out α).disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm.trans hEq
    have hCore : (C_out α).disc.core x ∈ (S_B h).toThickened.coreSurface := by
      rw [hCoreEq, (S_B h).coreSurface_eq]
      left; refine ⟨euc2ProdToEuc4 (u, 0), ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.1.le⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩), ⟨fun l => (hu.2 l).le, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨hHit, hPre, hPtEq⟩ := hCout_hit_iff α h x (hOSB_th h ((S_B h).toThickened.coreSurface_subset hCore))
    have hEv : discCoreMap4D (C_out α).disc =ᶠ[𝓝 x.1] Φ h ∘ discCoreMap4D (C_in α).disc := by
      have hOpen : IsOpen ((discCoreMap4D (C_in α).disc) ⁻¹' O_SB h) :=
        (hOSB_open h).preimage ((C_in α).disc.contMDiff_extMap.continuous.comp
          (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)))
      have hxMem : x.1 ∈ (discCoreMap4D (C_in α).disc) ⁻¹' O_SB h := by
        change (C_in α).disc.extMap (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ O_SB h
        rw [(C_in α).disc.extMap_eq]; exact hPre
      filter_upwards [hOpen.mem_nhds hxMem] with w hw
      exact hΨ_in α h hHit _ hw
    have hPt : discCoreMap4D (C_out α).disc x.1 = (Φ h ∘ discCoreMap4D (C_in α).disc) x.1 := hEv.eq_of_nhds
    have hTr := hΦ_tr h α hHit x u hu (hPt.symm.trans hEq)
    have hEvChart : (chartAt Euc4 ((Φ h ∘ discCoreMap4D (C_in α).disc) x.1) ∘ discCoreMap4D (C_out α).disc) =ᶠ[𝓝 x.1]
        (chartAt Euc4 ((Φ h ∘ discCoreMap4D (C_in α).disc) x.1) ∘ (Φ h ∘ discCoreMap4D (C_in α).disc)) :=
      hEv.mono fun w hw => congrArg (chartAt Euc4 ((Φ h ∘ discCoreMap4D (C_in α).disc) x.1)) hw
    dsimp only; rw [hPt, hEvChart.fderiv_eq]; exact hTr
  · intro h
    refine ((hFinHitA h).biUnion fun α hHit =>
      (hΦ_fin h α hHit).image (fun x => (α, x))).subset ?_
    rintro ⟨α, x⟩ hx
    obtain ⟨hHit, -, hEq⟩ := hCout_hit_iff α h x (hOSB_th h ((S_B h).toThickened.coreSurface_subset hx))
    refine mem_iUnion₂.mpr ⟨α, hHit, x, ?_, rfl⟩
    change (Φ h) ((C_in α).disc.core x) ∈ (S_B h).toThickened.coreSurface
    rwa [← hEq]
  · intro α₁ α₂ h x₁ x₂ hx₁ hEq
    have hx₂ : (C_out α₂).disc.core x₂ ∈ (S_B h).toThickened.coreSurface := hEq ▸ hx₁
    obtain ⟨hHit₁, -, hEq₁⟩ := hCout_hit_iff α₁ h x₁ (hOSB_th h ((S_B h).toThickened.coreSurface_subset hx₁))
    obtain ⟨hHit₂, -, hEq₂⟩ := hCout_hit_iff α₂ h x₂ (hOSB_th h ((S_B h).toThickened.coreSurface_subset hx₂))
    rw [hEq₁] at hx₁ hEq; rw [hEq₂] at hEq
    exact hΦ_inj h α₁ α₂ hHit₁ hHit₂ x₁ x₂ hx₁ hEq

end Poincare4DModern.Core
