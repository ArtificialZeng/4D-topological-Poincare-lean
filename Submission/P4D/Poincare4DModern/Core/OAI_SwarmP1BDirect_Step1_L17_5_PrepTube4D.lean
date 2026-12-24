import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_L17_5_ExtStd4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_L17_5_Helpers4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_L17_5_BaseTubeGropes4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_CapUnembed4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (L17.5e): Unembedding, Alignment & Grope Base Tubing (25B)
(`OAI_SwarmP1BDirect_Step1_L17_5_PrepTube4D`)

Executes Stages 1–4 of BKKPR Lemma 17.5 (`Step1A_Sub4_L17_5_RaiseBSide_25B`) on any
`E : Step1L17_5SepStdExt D a flipped rA rB`:
1. `step1_countable_tripleFree_caps` (`CountableCaps4D`, 0 hops) on all B-caps inside
   `step1HopRoom D rB \ (Z_base ∪ Z_SB)`.
2. `step1_countable_unembed_caps_to_embedded_disjoint` (`CapUnembed4D`, `rB → 3*rB+1` hops) →
   globally embedded, pairwise framing-disjoint B-caps `C_B1` with outer collars avoiding `Z_SB`.
3. `step1_l17_5_align_embedded_B_caps` (`Helpers4D`) → aligned embedded B-caps `C_B3` transverse
   to every `S_B h.coreSurface` and off `step1_surfaceBasisCoreSet (S_B h)` (`Step1L17_5AlignedOut`).
4. `step1_l17_5_tube_aligned_caps_to_gropes` (`BaseTubeGropes4D`, `→ rA + 4*rB + 2` hops) →
   globally pairwise body-disjoint height-`(a + 1)` gropes `G_out β` (`Step1L17_5TubedOut`).
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

section L17_5PrepTube

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

lemma l17_5_abs_zero_le : |(0 : ℝ)| ≤ 1 / 16 := by norm_num

/-- Every `step1HopRoom D n k` (`2 * n + 1 ≤ 25_000_000_000`) is contained in a compact set
(via `step1HopRoom_hasControlDiameter_25B` and `P.proper_r`). -/
lemma l17_5_hopRoom_subset_compact (D : P1BDirectPreparedData ε P OG)
    {n : ℕ} (hn : 2 * n + 1 ≤ 25_000_000_000) (k : OG.κ) :
    ∃ C : Set M, IsCompact C ∧ step1HopRoom D n k ⊆ C := by
  by_cases hne : (step1HopRoom D n k).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    let δ := chainControlRadius (p1bDeltaOut ε) 16 (by omega)
    let R : ℝ := (r x₀).1 + δ (r x₀) + 1
    have hH_cpt : IsCompact {z : HalfLine | z.1 ≤ R} := by
      have heq : {z : HalfLine | z.1 ≤ R} = Subtype.val ⁻¹' Set.Icc (0 : ℝ) R := by
        ext z; simp [z.2]
      rw [heq]
      exact (Topology.IsClosedEmbedding.subtypeVal isClosed_Ici).isCompact_preimage isCompact_Icc
    obtain ⟨C, hC_cpt, hC_sub⟩ := Filter.mem_cocompact.mp
      (P.proper_r (Filter.mem_cocompact.mpr ⟨{z : HalfLine | z.1 ≤ R}, hH_cpt, Subset.rfl⟩))
    have hK_cpt : IsCompact (r ⁻¹' {z : HalfLine | z.1 ≤ R}) :=
      hC_cpt.of_isClosed_subset (hH_cpt.isClosed.preimage P.continuous_r)
        (fun y hy => by_contra fun hyC => hC_sub hyC hy)
    refine ⟨r ⁻¹' {z : HalfLine | z.1 ≤ R}, hK_cpt, fun y hy => ?_⟩
    have hlt := step1HopRoom_hasControlDiameter_25B D hn k x₀ hx₀ y hy
    have hd : |(r x₀).1 - (r y).1| < δ (r x₀) := by simpa [Subtype.dist_eq, Real.dist_eq] using hlt
    change (r y).1 ≤ (r x₀).1 + δ (r x₀) + 1
    linarith [(abs_lt.mp hd).1]
  · refine ⟨∅, isCompact_empty, fun y hy => False.elim (hne ⟨y, hy⟩)⟩

omit [SecondCountableTopology M] in
lemma l17_5_grope_caps_sub_open_union_body {K' : Set M} {a : ℕ} {b : FramedDiskBoundary M K'}
    (G : SmoothModelGrope4D b (a + 1)) :
    SmoothModelGrope4D.capsCarrier G ⊆
      SmoothModelGrope4D.openCapsCarrier G ∪ SmoothModelGrope4D.bodyCarrier G := by
  intro y hy
  rcases step1_grope_caps_sub_open_union_children G hy with (hO | hA) | hB
  · exact Or.inl hO
  · exact Or.inr (Or.inl (Or.inr hA))
  · exact Or.inr (Or.inr hB)

omit [SecondCountableTopology M] in
/-- On a single punctured torus handle, the thin collar band on `side` is strictly disjoint from
the original basis attaching region on `!side` (opposite signs of `(torusThickInvV z) 0`). -/
lemma l17_5_thinCollar_disj_otherBasis {K' : Set M} {b_B : FramedDiskBoundary M K'}
    (S_B : SmoothModelSurfaceStage4D b_B) (l : Fin S_B.toThickened.genus) (side : Bool)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Disjoint
      (S_B.torusMap l '' (thinCollarModel4D ρ side ''
        {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
      (Set.range (if !side then S_B.toThickened.basisB l else S_B.toThickened.basisA l).map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨p, hEq⟩
  have hcos_pos (t : ℝ) (ht : |t| ≤ 1 / 8) : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp ht).1, Real.pi_gt_three],
      by linarith [(abs_le.mp ht).2, Real.pi_gt_three]⟩
  have hbd1 : |(1 / 8 : ℝ) * (euc4ToEuc2Prod z₁).2 1| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z₁).2 (1 : Fin 2)).trans hz₁.2.2
    linarith
  have hbd2 : |(1 / 8 : ℝ) * (p.1.2 : Euc2) 1| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc2) (1 : Fin 2)).trans
      (mem_closedBall_zero_iff.mp p.1.2.2)
    linarith
  have ht0 : |(1 / 8 : ℝ) * (p.1.2 : Euc2) 0| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc2) (0 : Fin 2)).trans
      (mem_closedBall_zero_iff.mp p.1.2.2)
    linarith
  have hanti_far : (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
    have h0 : (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0) 0 =
        -Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) - 1 := by
      simp [rotAngle2D, torusAntiE0, torusBaseE0]
    have hge : 1 ≤ |(rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0) 0| := by
      rw [h0, abs_of_neg (by linarith [hcos_pos _ ht0])]; linarith [hcos_pos _ ht0]
    have hle := Real.norm_eq_abs _ ▸
      PiLp.norm_apply_le (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0) (0 : Fin 2)
    nlinarith [norm_nonneg (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0)]
  have hi1 := thinCollarModel4D_invCoords hρ1 side (thinCollarDom_of_band hρ0 hρ1 hz₁.1 hz₁.2.1 hz₁.2.2)
  have hm1 := thinCollarModel4D_mem_torus hρ0 hρ1 side hz₁.1 hz₁.2.1 hz₁.2.2
  cases side
  · simp only [Bool.not_false, ↓reduceIte] at hEq
    rw [S_B.basisB_eq l p] at hEq
    let θ : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    let φ : BoundaryS1 := ⟨p.1.1.1, p.2⟩
    let v : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusAntiE0,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    have hm2 : torusBasisBMap p ∈ modelPuncturedTorus4D :=
      ⟨((θ, φ), v), ⟨show (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 by
        nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖, hanti_far], trivial⟩, rfl⟩
    have hzw := S_B.injOn_torus l hm1 hm2 hEq.symm
    have hvEq := congrArg (fun u : Euc4 => torusThickInvV u 0) hzw
    have hinv2 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
    change torusThickInvV (thinCollarModel4D ρ false z₁) 0 = torusThickInvV (torusThickMap θ.1 φ.1 v.1) 0 at hvEq
    rw [hi1.2.2.2.2.2, hinv2.2.2] at hvEq
    have hpos : 0 < (1 - 4 * (1 - ρ) * (‖(euc4ToEuc2Prod z₁).1‖ - 1)) *
        Real.cos ((1 / 8 : ℝ) * (euc4ToEuc2Prod z₁).2 1) := mul_pos hi1.1 (hcos_pos _ hbd1)
    have hneg : -Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) < 0 := neg_lt_zero.mpr (hcos_pos _ hbd2)
    simp only [Bool.false_eq_true, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
      rotAngle2D, torusBaseE0, torusAntiE0, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, sub_zero, v] at hvEq
    linarith
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEq
    rw [S_B.basisA_eq l p] at hEq
    let θ : BoundaryS1 := ⟨p.1.1.1, p.2⟩
    let φ : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    let v : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    have hm2 : torusBasisAMap p ∈ modelPuncturedTorus4D :=
      ⟨((θ, φ), v), ⟨show (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 by
        nlinarith [sq_nonneg ‖θ.1 - torusBaseE0‖, hanti_far], trivial⟩, rfl⟩
    have hzw := S_B.injOn_torus l hm1 hm2 hEq.symm
    have hvEq := congrArg (fun u : Euc4 => torusThickInvV u 0) hzw
    have hinv2 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
    change torusThickInvV (thinCollarModel4D ρ true z₁) 0 = torusThickInvV (torusThickMap θ.1 φ.1 v.1) 0 at hvEq
    rw [hi1.2.2.2.2.2, hinv2.2.2] at hvEq
    have hneg : (1 - 4 * (1 - ρ) * (‖(euc4ToEuc2Prod z₁).1‖ - 1)) *
        (-Real.cos ((1 / 8 : ℝ) * (euc4ToEuc2Prod z₁).2 1)) < 0 :=
      mul_neg_of_pos_of_neg hi1.1 (neg_lt_zero.mpr (hcos_pos _ hbd1))
    have hpos : 0 < Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) := hcos_pos _ hbd2
    simp only [↓reduceIte, PiLp.smul_apply, smul_eq_mul,
      rotAngle2D, torusBaseE0, torusAntiE0, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, sub_zero, mul_neg, v] at hvEq
    linarith

/-- Handle index type for a standardized Lemma 17.5 bundle `E`. -/
abbrev L17_5HandleIdx {D : P1BDirectPreparedData ε P OG} {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (E : Step1L17_5SepStdExt D a flipped rA rB) : Type :=
  Σ k : OG.κ, Fin (E.G k).stage.toThickened.genus

/-- Stage-2 B-side surface stage for handle `h`. -/
abbrev L17_5SB {D : P1BDirectPreparedData ε P OG} {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (E : Step1L17_5SepStdExt D a flipped rA rB) (h : L17_5HandleIdx E) :
    SmoothModelSurfaceStage4D ((E.G h.1).stage.toThickened.basisB h.2) :=
  ((E.G h.1).childB h.2).stage

/-- B-cap index type across all Stage-2 B-side handles of `E`. -/
abbrev L17_5CapIdx {D : P1BDirectPreparedData ε P OG} {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (E : Step1L17_5SepStdExt D a flipped rA rB) : Type :=
  Σ h : L17_5HandleIdx E, Fin (L17_5SB E h).toThickened.genus × Bool

/-- Original attaching boundary on `L17_5SB E β.1` for B-cap `β`. -/
abbrev L17_5OrigBdy {D : P1BDirectPreparedData ε P OG} {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (E : Step1L17_5SepStdExt D a flipped rA rB) (β : L17_5CapIdx E) :
    FramedDiskBoundary M OG.obstacleW :=
  if β.2.2 then (L17_5SB E β.1).toThickened.basisB β.2.1
  else (L17_5SB E β.1).toThickened.basisA β.2.1

/-- Shared closed forbidden base set for Stages 1–3 of Lemma 17.5. -/
def l17_5ZBase {D : P1BDirectPreparedData ε P OG} {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (E : Step1L17_5SepStdExt D a flipped rA rB) : Set M :=
  step1DualUnion D ∪
    (⋃ h : L17_5HandleIdx E, SmoothModelGrope4D.bodyCarrier (E.G_kept h)) ∪
    (⋃ k : OG.κ, (E.G k).stage.toThickened.thickening) ∪
    (⋃ k : OG.κ, (E.G k).capsACarrier) ∪
    (⋃ h : L17_5HandleIdx E,
      Set.range (E.D_ext h).disc.framing ∪ SmoothModelGrope4D.bodyCarrier (E.T_ext h))

/-- Bundled output of Stages 1–3 (triple-free prep, unembedding, alignment) on `E`. -/
structure Step1L17_5AlignedOut {D : P1BDirectPreparedData ε P OG}
    {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (E : Step1L17_5SepStdExt D a flipped rA rB) where
  O_SB : L17_5HandleIdx E → Set M
  hOSB_open : ∀ h, IsOpen (O_SB h)
  hOSB_th : ∀ h, (L17_5SB E h).toThickened.thickening ⊆ O_SB h
  hOSB_sub_rB : ∀ h, O_SB h ⊆ step1HopRoom D rB h.1
  hOSB_pw : Pairwise fun h₁ h₂ => Disjoint (O_SB h₁) (O_SB h₂)
  hOSB_K : ∀ h, Disjoint (O_SB h) OG.obstacleW
  hOSB_lf : LocallyFinite O_SB
  η : L17_5CapIdx E → ℝ
  hη0 : ∀ β, 0 < η β
  hη32 : ∀ β, η β ≤ 1 / 32
  r_in : L17_5CapIdx E → ℝ
  hrin0 : ∀ β, 0 < r_in β
  hrin1 : ∀ β, r_in β < 1
  C_B1 : ∀ β : L17_5CapIdx E,
    SmoothCap4D ((L17_5OrigBdy E β).subDisc l17_5_abs_zero_le (hη0 β) (hη32 β))
  C_B3 : ∀ β : L17_5CapIdx E,
    SmoothCap4D ((L17_5OrigBdy E β).subDisc l17_5_abs_zero_le (hη0 β) (hη32 β))
  hCB1_sub_3rB : ∀ β, Set.range (C_B1 β).disc.framing ⊆ step1HopRoom D (3 * rB + 1) β.1.1
  hCB3_inj : ∀ β, Function.Injective (C_B3 β).disc.framing
  hCB3_pw : Pairwise fun β₁ β₂ =>
    Disjoint (Set.range (C_B3 β₁).disc.framing) (Set.range (C_B3 β₂).disc.framing)
  hCB3_lf : LocallyFinite fun β => Set.range (C_B3 β).disc.framing
  hCB3_col_disj_SB : ∀ β h,
    Disjoint ((C_B3 β).disc.framing '' {p : StandardHandle |
      r_in β ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1}) (L17_5SB E h).toThickened.thickening
  hCB3_rng : ∀ β, Set.range (C_B3 β).disc.framing ⊆
    Set.range (C_B1 β).disc.framing ∪
      ⋃ (h : L17_5HandleIdx E) (_ : (Set.range (C_B1 β).disc.framing ∩ O_SB h).Nonempty), O_SB h
  hCB3_disj_Zb : ∀ β, Disjoint (Set.range (C_B3 β).disc.framing) (l17_5ZBase E)
  hCB3_basis : ∀ β h, Disjoint ((C_B3 β).disc.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})
    (step1_surfaceBasisCoreSet (L17_5SB E h))
  hCB3_base : ∀ β h (x : ClosedD2), (C_B3 β).disc.core x ∈ (L17_5SB E h).toThickened.coreSurface →
    ∃ u ∈ strictRootPuncturedBase (L17_5SB E h).toThickened.genus,
      (L17_5SB E h).baseMap (euc2ProdToEuc4 (u, 0)) = (C_B3 β).disc.core x
  hCB3_tr : ∀ β h (x : ClosedD2) (u : Euc2),
    u ∈ strictRootPuncturedBase (L17_5SB E h).toThickened.genus →
    IsManifoldTransverseAt 4 (discCoreMap4D (C_B3 β).disc)
      (fun w : Euc2 => (L17_5SB E h).baseMap (euc2ProdToEuc4 (w, 0))) x.1 u
  hCB3_finHits : ∀ h,
    {p : L17_5CapIdx E × ClosedD2 | (C_B3 p.1).disc.core p.2 ∈ (L17_5SB E h).toThickened.coreSurface}.Finite

/-- Bundled output of Stage 4 (multi-handle grope base tubing) on `E`. -/
structure Step1L17_5TubedOut {D : P1BDirectPreparedData ε P OG}
    {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (E : Step1L17_5SepStdExt D a flipped rA rB) where
  O_SB : L17_5HandleIdx E → Set M
  hOSB_open : ∀ h, IsOpen (O_SB h)
  hOSB_th : ∀ h, (L17_5SB E h).toThickened.thickening ⊆ O_SB h
  hOSB_sub_rB : ∀ h, O_SB h ⊆ step1HopRoom D rB h.1
  hOSB_pw : Pairwise fun h₁ h₂ => Disjoint (O_SB h₁) (O_SB h₂)
  hOSB_K : ∀ h, Disjoint (O_SB h) OG.obstacleW
  hOSB_lf : LocallyFinite O_SB
  η : L17_5CapIdx E → ℝ
  hη0 : ∀ β, 0 < η β
  hη32 : ∀ β, η β ≤ 1 / 32
  G_out : ∀ β : L17_5CapIdx E,
    SmoothModelGrope4D ((L17_5OrigBdy E β).subDisc l17_5_abs_zero_le (hη0 β) (hη32 β)) (a + 1)
  hGout_pw : Pairwise fun β₁ β₂ =>
    Disjoint (SmoothModelGrope4D.bodyCarrier (G_out β₁)) (SmoothModelGrope4D.bodyCarrier (G_out β₂))
  hGout_body_sub : ∀ β,
    SmoothModelGrope4D.bodyCarrier (G_out β) ⊆ step1HopRoom D (rA + 4 * rB + 2) β.1.1
  hGout_caps_sub : ∀ β,
    SmoothModelGrope4D.capsCarrier (G_out β) ⊆ step1HopRoom D (rA + 4 * rB + 2) β.1.1
  hGout_open_disj_body : ∀ β₁ β₂,
    Disjoint (SmoothModelGrope4D.openCapsCarrier (G_out β₁)) (SmoothModelGrope4D.bodyCarrier (G_out β₂))
  hGout_body_disj_openA : ∀ β k,
    Disjoint (SmoothModelGrope4D.bodyCarrier (G_out β)) (E.G k).openCapsACarrier
  hGout_body_disj_dual : ∀ β,
    Disjoint (SmoothModelGrope4D.bodyCarrier (G_out β)) (step1DualUnion D)
  hGout_body_disj_Gk : ∀ β h,
    Disjoint (SmoothModelGrope4D.bodyCarrier (G_out β)) (SmoothModelGrope4D.bodyCarrier (E.G_kept h))
  hGout_body_disj_stage : ∀ β k,
    Disjoint (SmoothModelGrope4D.bodyCarrier (G_out β)) (E.G k).stage.toThickened.thickening
  hGout_caps_disj_dual : ∀ β,
    Disjoint (SmoothModelGrope4D.capsCarrier (G_out β)) (step1DualUnion D)
  hGout_caps_disj_stage : ∀ β k,
    Disjoint (SmoothModelGrope4D.capsCarrier (G_out β)) (E.G k).stage.toThickened.thickening
  hGout_open_disj_Gk : ∀ β h,
    Disjoint (SmoothModelGrope4D.openCapsCarrier (G_out β)) (SmoothModelGrope4D.bodyCarrier (E.G_kept h))
  hGout_body_disj_core : ∀ β h,
    Disjoint (SmoothModelGrope4D.bodyCarrier (G_out β)) (L17_5SB E h).toThickened.coreSurface
  hGout_sdiff_disj_basis : ∀ β h,
    Disjoint (SmoothModelGrope4D.bodyCarrier (G_out β) \
      Set.range ((L17_5OrigBdy E β).subDisc l17_5_abs_zero_le (hη0 β) (hη32 β)).map)
      (step1_surfaceBasisCoreSet (L17_5SB E h))
  hGout_caps_disj_core : ∀ β h,
    Disjoint (SmoothModelGrope4D.capsCarrier (G_out β)) (L17_5SB E h).toThickened.coreSurface
  hGout_caps_disj_basis : ∀ β h,
    Disjoint (SmoothModelGrope4D.capsCarrier (G_out β)) (step1_surfaceBasisCoreSet (L17_5SB E h))
  hGout_Kinner_cl : ∀ β h,
    IsClosed ((SmoothModelGrope4D.bodyCarrier (G_out β) ∩ (L17_5SB E h).toThickened.thickening) \
      Set.range ((L17_5OrigBdy E β).subDisc l17_5_abs_zero_le (hη0 β) (hη32 β)).map)

lemma l17_5_SB_sub_rB {D : P1BDirectPreparedData ε P OG} {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (E : Step1L17_5SepStdExt D a flipped rA rB) (h : L17_5HandleIdx E) :
    (L17_5SB E h).toThickened.thickening ⊆ step1HopRoom D rB h.1 :=
  (le_of_eq (step1_height1_bodyCarrier_eq_thickening ((E.G h.1).childB h.2)).symm).trans
    (subset_union_left.trans (E.childB_sub h.1 h.2))

lemma l17_5_SB_pw {D : P1BDirectPreparedData ε P OG} {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (E : Step1L17_5SepStdExt D a flipped rA rB) :
    Pairwise fun h₁ h₂ : L17_5HandleIdx E =>
      Disjoint (L17_5SB E h₁).toThickened.thickening (L17_5SB E h₂).toThickened.thickening := by
  intro h₁ h₂ hne
  by_cases hk : h₁.1 = h₂.1
  · rcases h₁ with ⟨k, j₁⟩; rcases h₂ with ⟨k₂, j₂⟩; dsimp only at hk; subst hk
    have hj : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
    have h0 := (E.G k).child_body_pw (show (Sum.inr j₁ : Fin _ ⊕ Fin _) ≠ Sum.inr j₂ from fun h => hj (Sum.inr.inj h))
    simpa [L17_5SB, step1_height1_bodyCarrier_eq_thickening] using h0
  · refine (E.body_pw hk).mono ?_ ?_ <;>
    · refine (le_of_eq (step1_height1_bodyCarrier_eq_thickening _).symm).trans ?_
      exact (subset_iUnion (fun j => SmoothModelGrope4D.bodyCarrier ((E.G _).childB j)) _).trans subset_union_right

lemma l17_5_childA_disj_SB {D : P1BDirectPreparedData ε P OG} {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (E : Step1L17_5SepStdExt D a flipped rA rB) (h₁ h₂ : L17_5HandleIdx E) :
    Disjoint (SmoothModelGrope4D.bodyCarrier ((E.G h₁.1).childA h₁.2)) (L17_5SB E h₂).toThickened.thickening := by
  by_cases hk : h₁.1 = h₂.1
  · rcases h₁ with ⟨k, j₁⟩; rcases h₂ with ⟨k₂, j₂⟩; dsimp only at hk; subst hk
    have h0 := (E.G k).child_body_pw (show (Sum.inl j₁ : Fin _ ⊕ Fin _) ≠ Sum.inr j₂ from Sum.inl_ne_inr)
    simpa [L17_5SB, step1_height1_bodyCarrier_eq_thickening] using h0
  · exact (E.body_pw hk).mono
      (((subset_iUnion (fun j => SmoothModelGrope4D.bodyCarrier ((E.G h₁.1).childA j)) h₁.2).trans
        subset_union_right).trans subset_union_left)
      ((le_of_eq (step1_height1_bodyCarrier_eq_thickening _).symm).trans
        ((subset_iUnion (fun j => SmoothModelGrope4D.bodyCarrier ((E.G h₂.1).childB j)) h₂.2).trans subset_union_right))

lemma l17_5_bOrig_sub_tor {D : P1BDirectPreparedData ε P OG} {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (E : Step1L17_5SepStdExt D a flipped rA rB) (β : L17_5CapIdx E) :
    Set.range (L17_5OrigBdy E β).map ⊆ (L17_5SB E β.1).torusMap β.2.1 '' modelPuncturedTorus4D := by
  rcases β with ⟨h, l, side⟩; cases side
  · exact fun _ hy => ((L17_5SB E h).basisA_subset_bdry l hy).1
  · exact fun _ hy => ((L17_5SB E h).basisB_subset_bdry l hy).1

lemma l17_5_bOrig_sub_SB {D : P1BDirectPreparedData ε P OG} {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (E : Step1L17_5SepStdExt D a flipped rA rB) (β : L17_5CapIdx E) :
    Set.range (L17_5OrigBdy E β).map ⊆ (L17_5SB E β.1).toThickened.thickening := by
  rcases β with ⟨h, l, side⟩; cases side
  · exact (L17_5SB E h).toThickened.basisA_subset l
  · exact (L17_5SB E h).toThickened.basisB_subset l

lemma l17_5_ZcapsA_disj_SB {D : P1BDirectPreparedData ε P OG} {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (E : Step1L17_5SepStdExt D a flipped rA rB) (h : L17_5HandleIdx E) :
    Disjoint (⋃ k : OG.κ, (E.G k).capsACarrier) (L17_5SB E h).toThickened.thickening := by
  refine disjoint_iUnion_left.mpr fun k => disjoint_iUnion_left.mpr fun j => ?_
  refine Disjoint.mono_left (l17_5_grope_caps_sub_open_union_body ((E.G k).childA j)) ?_
  refine Disjoint.union_left ?_ (l17_5_childA_disj_SB E ⟨k, j⟩ h)
  exact (E.openCaps_disj_body k h.1).mono
    (fun _ hy => Or.inl (mem_iUnion.mpr ⟨j, hy⟩))
    (fun _ hy => Or.inr (mem_iUnion.mpr ⟨h.2, by rw [step1_height1_bodyCarrier_eq_thickening]; exact hy⟩))

lemma l17_5_tor_disj_Zstage {D : P1BDirectPreparedData ε P OG} {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (E : Step1L17_5SepStdExt D a flipped rA rB) (h : L17_5HandleIdx E)
    (l : Fin (L17_5SB E h).toThickened.genus) :
    Disjoint ((L17_5SB E h).torusMap l '' modelPuncturedTorus4D)
      (⋃ k : OG.κ, (E.G k).stage.toThickened.thickening) := by
  refine disjoint_iUnion_right.mpr fun k => Set.disjoint_left.mpr fun y hyT hyS => ?_
  have hySB : y ∈ (L17_5SB E h).toThickened.thickening := by
    rw [(L17_5SB E h).thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨l, hyT⟩)
  by_cases hk : h.1 = k
  · subst hk
    have hm : y ∈ SmoothModelGrope4D.bodyCarrier ((E.G h.1).childB h.2) ∩ (E.G h.1).stage.toThickened.thickening :=
      ⟨by rw [step1_height1_bodyCarrier_eq_thickening]; exact hySB, hyS⟩
    rw [(E.G h.1).childB_inter_stage h.2] at hm
    exact Set.disjoint_left.mp (torusMap_disjoint_bdy (L17_5SB E h) l) hyT hm
  · exact Set.disjoint_left.mp (E.body_pw hk)
      (Or.inr (mem_iUnion.mpr ⟨h.2, by rw [step1_height1_bodyCarrier_eq_thickening]; exact hySB⟩))
      (Or.inl (Or.inl hyS))

lemma l17_5_Zbase_disj_tor {D : P1BDirectPreparedData ε P OG} {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (E : Step1L17_5SepStdExt D a flipped rA rB) (h : L17_5HandleIdx E)
    (l : Fin (L17_5SB E h).toThickened.genus) :
    Disjoint (l17_5ZBase E) ((L17_5SB E h).torusMap l '' modelPuncturedTorus4D) := by
  have hTor_sub_SB : (L17_5SB E h).torusMap l '' modelPuncturedTorus4D ⊆ (L17_5SB E h).toThickened.thickening := by
    intro y hy; rw [(L17_5SB E h).thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨l, hy⟩)
  refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_) ?_) ?_
  · exact (E.dual_higherB_clear h.1 h.2).mono_right
      (hTor_sub_SB.trans ((le_of_eq (step1_height1_bodyCarrier_eq_thickening _).symm).trans subset_union_left))
  · exact disjoint_iUnion_left.mpr fun h' => (l17_5_childA_disj_SB E h' h).mono (E.hGk_b h') hTor_sub_SB
  · exact (l17_5_tor_disj_Zstage E h l).symm
  · exact (l17_5_ZcapsA_disj_SB E h).mono_right hTor_sub_SB
  · refine disjoint_iUnion_left.mpr fun h' => Disjoint.union_left ?_ ((E.hT_SB h' h).mono_right hTor_sub_SB)
    by_cases heq : h' = h
    · subst heq; exact E.hD_tor h' l
    · exact (E.hD_otherSB h' h heq).mono_right hTor_sub_SB

lemma l17_5_isClosed_Zbase {D : P1BDirectPreparedData ε P OG} {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (E : Step1L17_5SepStdExt D a flipped rA rB)
    (hlfA : LocallyFinite (step1HopRoom D rA)) :
    IsClosed (l17_5ZBase E) := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hLF_H_rA : LocallyFinite (fun h : L17_5HandleIdx E => step1HopRoom D rA h.1) :=
    step1_locallyFinite_sigma_of_finite hlfA fun _ => inferInstance
  have hW_lf := step1_l17_5_hopRoom_union_bdy_lf D hlfA
  refine ((((step1A_sub2_isClosed_dualUnion D).union ?_).union ?_).union ?_).union ?_
  · exact (hLF_H_rA.subset fun h => (E.hGk_b h).trans (subset_union_left.trans (E.childA_sub h.1 h.2))).isClosed_iUnion
      fun h => (SmoothModelGrope4D.isCompact_bodyCarrier (E.G_kept h)).isClosed
  · exact (hW_lf.subset fun k y hy => by
      by_cases hb : y ∈ Set.range (OG.b_W k).map
      · exact Or.inr hb
      · exact Or.inl (step1BaseRoom_subset_hopRoom D rA k
          (step1A_sub2_stage_sdiff_bdy_sub_baseRoom D flipped k ⟨E.stage_eq k ▸ hy, hb⟩))).isClosed_iUnion
      fun k => (E.G k).stage.toThickened.isCompact_thickening.isClosed
  · exact (hlfA.subset fun k => iUnion_subset fun j => subset_union_right.trans (E.childA_sub k j)).isClosed_iUnion
      fun k => (isCompact_iUnion fun j => step1_isCompact_gropeCaps ((E.G k).childA j)).isClosed
  · exact (hLF_H_rA.subset fun h => union_subset ((E.hD_sub_Vext h).trans (E.hVext_sub h)) (E.hT_sub h)).isClosed_iUnion
      fun h => (isCompact_range (E.D_ext h).disc.framing.continuous).isClosed.union
        (SmoothModelGrope4D.isCompact_bodyCarrier (E.T_ext h)).isClosed

/-- **Stages 1–3 of BKKPR Lemma 17.5 (25B)**: triple-free prep, countable cap unembedding,
and alignment of embedded B-caps transverse to all `S_B h.coreSurface`. -/
theorem step1_l17_5_unembed_and_align {D : P1BDirectPreparedData ε P OG}
    {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (h25B : 2 * (rA + 4 * rB + 2) + 1 ≤ 25_000_000_000)
    (E : Step1L17_5SepStdExt D a flipped rA rB) :
    Nonempty (Step1L17_5AlignedOut E) := by
  classical
  have hlfA : LocallyFinite (step1HopRoom D rA) := step1HopRoom_locallyFinite_25B D (by omega)
  have hlfB : LocallyFinite (step1HopRoom D rB) := step1HopRoom_locallyFinite_25B D (by omega)
  have hZbase_cl : IsClosed (l17_5ZBase E) := l17_5_isClosed_Zbase E hlfA
  let H := L17_5HandleIdx E
  let S_B := L17_5SB E
  let B := L17_5CapIdx E
  let b_orig := L17_5OrigBdy E
  let C_B0 : ∀ β : B, SmoothCap4D (b_orig β)
    | ⟨h, l, false⟩ => ((E.G h.1).childB h.2).childA l
    | ⟨h, l, true⟩ => ((E.G h.1).childB h.2).childB l
  have : Countable OG.κ := step1A_sub2_countable_kappa D
  have : Countable H := inferInstance
  have : Countable B := inferInstance
  have hLF_H_rB : LocallyFinite (fun h : H => step1HopRoom D rB h.1) :=
    step1_locallyFinite_sigma_of_finite hlfB fun _ => inferInstance
  have hLF_B_rB : LocallyFinite (fun β : B => step1HopRoom D rB β.1.1) :=
    step1_locallyFinite_sigma_of_finite hLF_H_rB fun _ => inferInstance
  have hb_orig_pw : Pairwise fun β₁ β₂ : B =>
      Disjoint (Set.range (b_orig β₁).map) (Set.range (b_orig β₂).map) := by
    intro β₁ β₂ hne
    by_cases hh : β₁.1 = β₂.1
    · rcases β₁ with ⟨h, l₁, s₁⟩; rcases β₂ with ⟨h₂, l₂, s₂⟩; dsimp only at hh; subst hh
      let toSum : Fin (S_B h).toThickened.genus × Bool →
          Fin (S_B h).toThickened.genus ⊕ Fin (S_B h).toThickened.genus :=
        fun p => if p.2 then Sum.inr p.1 else Sum.inl p.1
      have hneS : toSum (l₁, s₁) ≠ toSum (l₂, s₂) := fun heq => hne (by
        cases s₁ <;> cases s₂ <;> simp [toSum] at heq; subst heq; rfl; subst heq; rfl)
      have h0 := (S_B h).toThickened.basis_pairwiseDisjoint hneS
      cases s₁ <;> cases s₂ <;> simpa [b_orig, L17_5OrigBdy, toSum] using h0
    · exact (l17_5_SB_pw E hh).mono (l17_5_bOrig_sub_SB E β₁) (l17_5_bOrig_sub_SB E β₂)
  let Z_SB : Set M := ⋃ h : H, (S_B h).toThickened.thickening
  have hZSB_cl : IsClosed Z_SB :=
    (hLF_H_rB.subset (l17_5_SB_sub_rB E)).isClosed_iUnion fun h => (S_B h).toThickened.isCompact_thickening.isClosed
  let V_tf (β : B) : Set M := step1HopRoom D rB β.1.1 \ (l17_5ZBase E ∪ Z_SB)
  have hCB0_open_sub_Vtf (β : B) :
      (C_B0 β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_tf β := by
    rcases β with ⟨⟨k, j⟩, l, side⟩
    intro y hy
    have hyOpenB : y ∈ (E.G k).openCapsBCarrier := by
      cases side
      · exact mem_iUnion.mpr ⟨j, Or.inl (mem_iUnion.mpr ⟨l, hy⟩)⟩
      · exact mem_iUnion.mpr ⟨j, Or.inr (mem_iUnion.mpr ⟨l, hy⟩)⟩
    have hyChildB_caps : y ∈ SmoothModelGrope4D.capsCarrier ((E.G k).childB j) := by
      rcases hy with ⟨p, _, rfl⟩
      cases side
      · exact Or.inl (mem_iUnion.mpr ⟨l, p, rfl⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨l, p, rfl⟩)
    have hyCapsB : y ∈ (E.G k).capsBCarrier := mem_iUnion.mpr ⟨j, hyChildB_caps⟩
    refine ⟨E.childB_sub k j (Or.inr hyChildB_caps), ?_⟩
    rintro (((((hD | hG) | hSt) | hCA) | hEx) | hSB)
    · exact Set.disjoint_left.mp (E.dual_higherB_clear k j) hD (Or.inr hyChildB_caps)
    · rcases mem_iUnion.mp hG with ⟨h', hh'⟩
      exact Set.disjoint_left.mp (E.openCaps_disj_body k h'.1) (Or.inr hyOpenB)
        (Or.inl (Or.inr (mem_iUnion.mpr ⟨h'.2, E.hGk_b h' hh'⟩)))
    · rcases mem_iUnion.mp hSt with ⟨k', hk'⟩
      exact Set.disjoint_left.mp (E.openCaps_disj_body k k') (Or.inr hyOpenB) (Or.inl (Or.inl hk'))
    · rcases mem_iUnion.mp hCA with ⟨k', hk'⟩
      exact Set.disjoint_left.mp (E.capsA_disj_capsB k' k) hk' hyCapsB
    · rcases mem_iUnion.mp hEx with ⟨h', hD' | hT'⟩
      · exact Set.disjoint_left.mp (E.hD_caps h' k) hD' (Or.inr hyCapsB)
      · exact Set.disjoint_left.mp (E.hT_openCaps h' k) hT' (Or.inr hyOpenB)
    · rcases mem_iUnion.mp hSB with ⟨h', hh'⟩
      exact Set.disjoint_left.mp (E.openCaps_disj_body k h'.1) (Or.inr hyOpenB)
        (Or.inr (mem_iUnion.mpr ⟨h'.2, by rw [step1_height1_bodyCarrier_eq_thickening]; exact hh'⟩))
  obtain ⟨C_B_tf, hCBtf_open, hCBtf_rng, -, hCBtf_selfFin, -, hCBtf_pairFin, hCBtf_noTriple⟩ :=
    step1_countable_tripleFree_caps P.orient b_orig C_B0 V_tf
      (fun β => (step1HopRoom_isOpen D rB β.1.1).sdiff (hZbase_cl.union hZSB_cl))
      hCB0_open_sub_Vtf
      (fun β => (step1HopRoom_disj_K D rB β.1.1).mono_left sdiff_subset)
      (fun β₁ β₂ => Set.disjoint_left.mpr fun _ hv hb =>
        hv.2 (Or.inr (mem_iUnion.mpr ⟨β₂.1, l17_5_bOrig_sub_SB E β₂ hb⟩)))
      hb_orig_pw
  -- Stage 2: Countable cap unembedding (`rB → 3 * rB + 1` hops).
  let V_unembed (β : B) : Set M := step1HopRoom D rB β.1.1 \ l17_5ZBase E
  obtain ⟨η, hη0, hη32, C_B1, hCB1_inj, hCB1_pw, hCB1_rng, hCB1_col_ex, hCB1_disj_Zb, hCB1_lf⟩ :=
    step1_countable_unembed_caps_to_embedded_disjoint b_orig C_B_tf V_unembed (l17_5ZBase E)
      (fun β => (step1HopRoom_isOpen D rB β.1.1).sdiff hZbase_cl)
      (fun β y hy => by
        rcases hCBtf_rng β hy with ⟨hyR, hyNot⟩ | hyB
        · exact ⟨hyR, fun h => hyNot (Or.inl h)⟩
        · exact ⟨l17_5_SB_sub_rB E β.1 (l17_5_bOrig_sub_SB E β hyB),
            Set.disjoint_left.mp ((l17_5_Zbase_disj_tor E β.1 β.2.1).symm.mono_left (l17_5_bOrig_sub_tor E β)) hyB⟩)
      (hLF_B_rB.subset fun _ => sdiff_subset)
      (fun β => (step1HopRoom_disj_K D rB β.1.1).mono_left sdiff_subset)
      (fun _ => disjoint_sdiff_self_left)
      (fun β₁ β₂ hne => Set.disjoint_left.mpr fun y hy1 hy2 => by
        rcases hCBtf_rng β₁ hy1 with ⟨_, hyNot⟩ | hyB1
        · exact hyNot (Or.inr (mem_iUnion.mpr ⟨β₂.1, l17_5_bOrig_sub_SB E β₂ hy2⟩))
        · exact Set.disjoint_left.mp (hb_orig_pw hne) hyB1 hy2)
      hCBtf_selfFin hCBtf_pairFin hCBtf_noTriple
  choose r_in hrin0 hrin1 hCB1_col_sub using hCB1_col_ex
  have hCB1_sub_3rB (β : B) : Set.range (C_B1 β).disc.framing ⊆ step1HopRoom D (3 * rB + 1) β.1.1 := by
    intro y hy
    have hCBtf_sub (γ : B) : Set.range (C_B_tf γ).disc.framing ⊆ step1HopRoom D rB γ.1.1 := fun _ hz =>
      (hCBtf_rng γ hz).elim (fun h => h.1) (fun hb => l17_5_SB_sub_rB E γ.1 (l17_5_bOrig_sub_SB E γ hb))
    rcases hCB1_rng β hy with hy0 | hyU
    · exact step1HopRoom_mono D (by omega) β.1.1 (hCBtf_sub β hy0)
    · rcases mem_iUnion₂.mp hyU with ⟨γ, ⟨x, hxβ, hxγ⟩, hyγ⟩
      exact step1HopRoom_mono D (by omega) β.1.1
        (step1HopRoom_jump D (hCBtf_sub β hxβ) hxγ.1 hyγ.1)
  have hCB1_col_disj_SB (β : B) (h : H) :
      Disjoint ((C_B1 β).disc.framing '' {p : StandardHandle |
        r_in β ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1}) (S_B h).toThickened.thickening :=
    Set.disjoint_left.mpr fun _ hy hySB =>
      (hCBtf_open β (hCB1_col_sub β hy)).2 (Or.inr (mem_iUnion.mpr ⟨h, hySB⟩))
  -- Stage 3: Pairwise-disjoint open `O_SB` and alignment of embedded B-caps.
  obtain ⟨O_SB, hOSB_open, hOSB_th, hOSB_sub_rB, hOSB_pw⟩ :=
    step1_locallyFinite_disjoint_open_nbhds
      (fun h : H => (S_B h).toThickened.thickening)
      (fun h : H => step1HopRoom D rB h.1)
      (fun h => (S_B h).toThickened.isCompact_thickening)
      (fun h => step1HopRoom_isOpen D rB h.1)
      (l17_5_SB_sub_rB E) (l17_5_SB_pw E) (hLF_H_rB.subset (l17_5_SB_sub_rB E))
  have hOSB_lf : LocallyFinite O_SB := hLF_H_rB.subset hOSB_sub_rB
  have hOSB_K (h : H) : Disjoint (O_SB h) OG.obstacleW :=
    (step1HopRoom_disj_K D rB h.1).mono_left (hOSB_sub_rB h)
  have hCB1_finB (h : H) : {β : B | (Set.range (C_B1 β).disc.framing ∩ O_SB h).Nonempty}.Finite := by
    obtain ⟨C, hC_cpt, hC_sub⟩ := l17_5_hopRoom_subset_compact D (n := rB) (by omega) h.1
    exact (step1_locallyFinite_finite_hits hCB1_lf hC_cpt).subset fun β ⟨y, hyA, hyO⟩ =>
      ⟨y, hyA, hC_sub (hOSB_sub_rB h hyO)⟩
  have hTorInt_sub_tor (h : H) (l : Fin (S_B h).toThickened.genus) :
      (S_B h).torusMap l '' modelPuncturedTorus4DInt ⊆ (S_B h).torusMap l '' modelPuncturedTorus4D :=
    image_mono fun _ ⟨⟨q, v⟩, ⟨hq, _⟩, hEq⟩ =>
      ⟨(q, v), ⟨show (1 / 16 : ℝ) ≤ _ from le_of_lt (show (1 / 16 : ℝ) < _ from hq), trivial⟩, hEq⟩
  have hTorCore_sub_tor (h : H) (l : Fin (S_B h).toThickened.genus) :
      (S_B h).torusMap l '' modelPuncturedTorusCore ⊆ (S_B h).torusMap l '' modelPuncturedTorus4D :=
    image_mono fun _ ⟨q, hq, hEq⟩ =>
      ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, hEq⟩
  obtain ⟨_, C_B3, -, -, hCB3_inj, hCB3_pw, hCB3_lf, hCB3_col_eq, hCB3_rng,
      hCB3_disj_Zb, hCB3_basis, hCB3_base, hCB3_tr, hCB3_finHits⟩ :=
    step1_l17_5_align_embedded_B_caps S_B O_SB hOSB_open hOSB_th hOSB_pw hOSB_K hOSB_lf
      (l17_5ZBase E) hZbase_cl
      (fun h _ hy => Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨h.1, (E.G h.1).stage.toThickened.basisB_subset h.2 hy⟩))))
      (fun h l => (l17_5_Zbase_disj_tor E h l).mono_right (hTorInt_sub_tor h l))
      (fun h l => ((l17_5_Zbase_disj_tor E h l).mono_right (hTorCore_sub_tor h l)).symm)
      η hη0 hη32 C_B1 r_in hrin0 hrin1 hCB1_inj hCB1_pw hCB1_lf hCB1_col_disj_SB hCB1_disj_Zb hCB1_finB
  have hCB3_col_disj_SB (β : B) (h : H) :
      Disjoint ((C_B3 β).disc.framing '' {p : StandardHandle |
        r_in β ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1}) (S_B h).toThickened.thickening := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hySB
    rw [hCB3_col_eq β p hp.1] at hySB
    exact Set.disjoint_left.mp (hCB1_col_disj_SB β h) ⟨p, hp, rfl⟩ hySB
  exact ⟨{
    O_SB, hOSB_open, hOSB_th, hOSB_sub_rB, hOSB_pw, hOSB_K, hOSB_lf
    η, hη0, hη32, r_in, hrin0, hrin1, C_B1, C_B3, hCB1_sub_3rB
    hCB3_inj, hCB3_pw, hCB3_lf, hCB3_col_disj_SB, hCB3_rng, hCB3_disj_Zb
    hCB3_basis, hCB3_base, hCB3_tr, hCB3_finHits }⟩

/-- **Stage 4 of BKKPR Lemma 17.5 (25B)**: multi-handle grope base tubing across the aligned
embedded B-cap family `A`, producing globally pairwise body-disjoint height-`(a + 1)` gropes
inside `step1HopRoom D (rA + 4 * rB + 2)`. -/
theorem step1_l17_5_tube_of_aligned {D : P1BDirectPreparedData ε P OG}
    {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (hle : rB ≤ rA)
    (h25B : 2 * (rA + 4 * rB + 2) + 1 ≤ 25_000_000_000)
    (E : Step1L17_5SepStdExt D a flipped rA rB)
    (A : Step1L17_5AlignedOut E) :
    Nonempty (Step1L17_5TubedOut E) := by
  classical
  have hlfA : LocallyFinite (step1HopRoom D rA) := step1HopRoom_locallyFinite_25B D (by omega)
  have hlfB : LocallyFinite (step1HopRoom D rB) := step1HopRoom_locallyFinite_25B D (by omega)
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  let H := L17_5HandleIdx E
  let S_B := L17_5SB E
  let B := L17_5CapIdx E
  let b_sub (β : B) : FramedDiskBoundary M OG.obstacleW :=
    (L17_5OrigBdy E β).subDisc l17_5_abs_zero_le (A.hη0 β) (A.hη32 β)
  have hb_sub_sub_orig (β : B) : Set.range (b_sub β).map ⊆ Set.range (L17_5OrigBdy E β).map :=
    Set.range_comp_subset_range _ (L17_5OrigBdy E β).map
  have hLF_H_rA : LocallyFinite (fun h : H => step1HopRoom D rA h.1) :=
    step1_locallyFinite_sigma_of_finite hlfA fun _ => inferInstance
  have hLF_H_rB : LocallyFinite (fun h : H => step1HopRoom D rB h.1) :=
    step1_locallyFinite_sigma_of_finite hlfB fun _ => inferInstance
  have hLF_B_rB : LocallyFinite (fun β : B => step1HopRoom D rB β.1.1) :=
    step1_locallyFinite_sigma_of_finite hLF_H_rB fun _ => inferInstance
  have hW_lf := step1_l17_5_hopRoom_union_bdy_lf D hlfA
  let Z_dual : Set M := step1DualUnion D
  let Z_Gk : Set M := ⋃ h : H, SmoothModelGrope4D.bodyCarrier (E.G_kept h)
  let Z_bdyB_sub : Set M := ⋃ β : B, Set.range (b_sub β).map
  let Z_forb : Set M := Z_dual ∪ Z_Gk ∪ Z_bdyB_sub
  let Z_stage : Set M := ⋃ k : OG.κ, (E.G k).stage.toThickened.thickening
  let Z_capsA : Set M := ⋃ k : OG.κ, (E.G k).capsACarrier
  let Z_openCapsA : Set M := ⋃ k : OG.κ, (E.G k).openCapsACarrier
  have hZdual_cl : IsClosed Z_dual := step1A_sub2_isClosed_dualUnion D
  have hZGk_cl : IsClosed Z_Gk :=
    (hLF_H_rA.subset fun h => (E.hGk_b h).trans (subset_union_left.trans (E.childA_sub h.1 h.2))).isClosed_iUnion
      fun h => (SmoothModelGrope4D.isCompact_bodyCarrier (E.G_kept h)).isClosed
  have hZbdyB_cl : IsClosed Z_bdyB_sub :=
    (hLF_B_rB.subset fun β => (hb_sub_sub_orig β).trans
      ((l17_5_bOrig_sub_SB E β).trans (l17_5_SB_sub_rB E β.1))).isClosed_iUnion
      fun β => (isCompact_range (b_sub β).isEmbedding.continuous).isClosed
  have hZforb_cl : IsClosed Z_forb := (hZdual_cl.union hZGk_cl).union hZbdyB_cl
  have hZstage_cl : IsClosed Z_stage :=
    (hW_lf.subset fun k y hy => by
      by_cases hb : y ∈ Set.range (OG.b_W k).map
      · exact Or.inr hb
      · exact Or.inl (step1BaseRoom_subset_hopRoom D rA k
          (step1A_sub2_stage_sdiff_bdy_sub_baseRoom D flipped k ⟨E.stage_eq k ▸ hy, hb⟩))).isClosed_iUnion
      fun k => (E.G k).stage.toThickened.isCompact_thickening.isClosed
  have hZcapsA_cl : IsClosed Z_capsA :=
    (hlfA.subset fun k => iUnion_subset fun j => subset_union_right.trans (E.childA_sub k j)).isClosed_iUnion
      fun k => (isCompact_iUnion fun j => step1_isCompact_gropeCaps ((E.G k).childA j)).isClosed
  have hb_sub_disj_core (β : B) (h : H) : Disjoint (Set.range (b_sub β).map) (S_B h).toThickened.coreSurface := by
    by_cases hh : β.1 = h
    · rcases β with ⟨h', l, s⟩; dsimp only at hh; subst hh
      exact (step1_l17_5_basis_disj_core (S_B h') l s).mono_left (hb_sub_sub_orig ⟨h', l, s⟩)
    · exact (l17_5_SB_pw E hh).mono ((hb_sub_sub_orig β).trans (l17_5_bOrig_sub_SB E β))
        (S_B h).toThickened.coreSurface_subset
  have hCB3_finB (h : H) : {β : B | (Set.range (A.C_B3 β).disc.framing ∩ A.O_SB h).Nonempty}.Finite := by
    obtain ⟨C, hC_cpt, hC_sub⟩ := l17_5_hopRoom_subset_compact D (n := rB) (by omega) h.1
    exact (step1_locallyFinite_finite_hits A.hCB3_lf hC_cpt).subset fun β ⟨y, hyA, hyO⟩ =>
      ⟨y, hyA, hC_sub (A.hOSB_sub_rB h hyO)⟩
  obtain ⟨G_out, hGout_pw, hGout_body_rng, hGout_caps_rng, hGout_open_rng, hGout_open_disj_body,
      hGout_body_disj_openA, hGout_body_disj_core, hGout_sdiff_disj_basis, hGout_sdiff_disj_Z,
      hGout_caps_disj_core, hGout_caps_disj_basis, hGout_Kinner_cl⟩ :=
    step1_l17_5_tube_aligned_caps_to_gropes
      E.G E.Λ_B (fun k j => (E.hB_bds k j).2.2.1)
      (step1HopRoom D rA) (step1HopRoom_isOpen D rA) (step1HopRoom_disj_K D rA) hlfA E.body_pw
      E.ε_ext E.δ_B' E.b_ext E.T_ext E.D_ext E.V_ext
      E.hε0 E.hδB'32 E.hVext_open E.hVext_sub E.hVext_pw E.hD_sub_Vext
      E.hT_inter_D E.hT_disj_otherD E.hT_pw E.hD_inj E.hD_pw E.hT_sub E.hT_SB E.hD_otherSB E.hD_tor
      E.hD_eq E.hD_hits
      A.O_SB A.hOSB_open A.hOSB_th (fun h => (A.hOSB_sub_rB h).trans (step1HopRoom_mono D hle h.1))
      A.hOSB_pw A.hOSB_lf
      Z_forb Z_stage Z_capsA Z_openCapsA hZforb_cl hZstage_cl hZcapsA_cl rfl
      (iUnion_mono fun k => iUnion_mono fun j => step1_grope_openCaps_sub_caps ((E.G k).childA j))
      (fun h => Disjoint.union_left (Disjoint.union_left
        ((E.dual_higherB_clear h.1 h.2).mono_right ((S_B h).toThickened.coreSurface_subset.trans
          ((le_of_eq (step1_height1_bodyCarrier_eq_thickening _).symm).trans subset_union_left)))
        (disjoint_iUnion_left.mpr fun h' => (l17_5_childA_disj_SB E h' h).mono (E.hGk_b h')
          (S_B h).toThickened.coreSurface_subset))
        (disjoint_iUnion_left.mpr fun β => hb_sub_disj_core β h))
      (l17_5_ZcapsA_disj_SB E)
      (fun h => Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
        (E.hD_dual h)
        (disjoint_iUnion_right.mpr fun h' => E.hD_Gk h h'))
        (disjoint_iUnion_right.mpr fun β => by
          by_cases hh : h = β.1
          · rw [hh]; exact (E.hD_tor β.1 β.2.1).mono_right ((hb_sub_sub_orig β).trans (l17_5_bOrig_sub_tor E β))
          · exact (E.hD_otherSB h β.1 hh).mono_right ((hb_sub_sub_orig β).trans (l17_5_bOrig_sub_SB E β))))
        (disjoint_iUnion_right.mpr fun k => E.hD_stage h k))
        (disjoint_iUnion_right.mpr fun k => (E.hD_caps h k).mono_right subset_union_left))
      (fun h => Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
        (E.hT_dual h)
        (disjoint_iUnion_right.mpr fun h' => E.hT_Gk h h'))
        (disjoint_iUnion_right.mpr fun β => (E.hT_SB h β.1).mono_right ((hb_sub_sub_orig β).trans (l17_5_bOrig_sub_SB E β))))
        (disjoint_iUnion_right.mpr fun k => E.hT_stage h k))
      (fun h => (E.hT_o h).trans ((subset_iUnion (fun j => SmoothModelGrope4D.openCapsCarrier ((E.G h.1).childA j)) h.2).trans
        (subset_iUnion (fun k => (E.G k).openCapsACarrier) h.1)))
      (fun h => disjoint_iUnion_right.mpr fun k => (E.hT_openCaps h k).mono_right subset_union_left)
      A.C_B3 A.r_in A.hrin0 A.hrin1 A.hCB3_inj A.hCB3_pw A.hCB3_lf A.hCB3_col_disj_SB
      (fun β _ hy => Or.inr (mem_iUnion.mpr ⟨β, hy⟩))
      hb_sub_disj_core
      (fun β => Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
        ((A.hCB3_disj_Zb β).mono (image_subset_range _ _) (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl h)))))
        ((A.hCB3_disj_Zb β).mono (image_subset_range _ _) (fun _ h => Or.inl (Or.inl (Or.inl (Or.inr h))))))
        (disjoint_iUnion_right.mpr fun γ => by
          by_cases hγ : γ = β
          · subst hγ; exact (A.C_B3 γ).open_disj_bdy
          · exact (A.hCB3_pw (Ne.symm hγ)).mono (image_subset_range _ _)
              (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, (A.C_B3 γ).disc.agrees_boundary p⟩)))
        ((A.hCB3_disj_Zb β).mono (image_subset_range _ _) (fun _ h => Or.inl (Or.inl (Or.inr h)))))
      (fun β => (A.hCB3_disj_Zb β).mono_right (fun _ h => Or.inl (Or.inr h)))
      (fun β h => (A.hCB3_disj_Zb β).mono_right (fun _ hD => Or.inr (mem_iUnion.mpr ⟨h, Or.inl hD⟩)))
      (fun β h => (A.hCB3_disj_Zb β).mono_right (fun _ hT => Or.inr (mem_iUnion.mpr ⟨h, Or.inr hT⟩)))
      A.hCB3_basis A.hCB3_base A.hCB3_tr A.hCB3_finHits
      (fun β => (step1_locallyFinite_finite_hits A.hOSB_lf (isCompact_range (A.C_B3 β).disc.framing.continuous)).subset
        fun _ ⟨y, hy1, hy2⟩ => ⟨y, hy2, hy1⟩)
      hCB3_finB
  have hHit_imp (β : B) (h : H) (h3 : (Set.range (A.C_B3 β).disc.framing ∩ A.O_SB h).Nonempty) :
      (Set.range (A.C_B1 β).disc.framing ∩ A.O_SB h).Nonempty := by
    rcases h3 with ⟨y, hy3, hyO⟩
    rcases A.hCB3_rng β hy3 with hy1 | hyU
    · exact ⟨y, hy1, hyO⟩
    · rcases mem_iUnion₂.mp hyU with ⟨h', hh', hyO'⟩
      by_cases heq : h' = h
      · exact heq ▸ hh'
      · exact False.elim (Set.disjoint_left.mp (A.hOSB_pw heq) hyO' hyO)
  have hjump (β : B) (h : H) (hh : (Set.range (A.C_B1 β).disc.framing ∩ A.O_SB h).Nonempty)
      {y : M} (hyW : y ∈ step1HopRoom D rA h.1) : y ∈ step1HopRoom D (rA + 4 * rB + 2) β.1.1 := by
    rcases hh with ⟨x, hx1, hxO⟩
    exact step1HopRoom_mono D (by omega) β.1.1
      (step1HopRoom_jump D (A.hCB1_sub_3rB β hx1) (A.hOSB_sub_rB h hxO) hyW)
  have hCB3_sub_out (β : B) : Set.range (A.C_B3 β).disc.framing ⊆ step1HopRoom D (rA + 4 * rB + 2) β.1.1 := by
    intro y hy
    rcases A.hCB3_rng β hy with hy1 | hyU
    · exact step1HopRoom_mono D (by omega) β.1.1 (A.hCB1_sub_3rB β hy1)
    · rcases mem_iUnion₂.mp hyU with ⟨h, hh, hyO⟩
      exact hjump β h hh (step1HopRoom_mono D hle h.1 (A.hOSB_sub_rB h hyO))
  have hb_orig_disj_Zbase (β : B) : Disjoint (Set.range (L17_5OrigBdy E β).map) (l17_5ZBase E) :=
    (l17_5_Zbase_disj_tor E β.1 β.2.1).symm.mono_left (l17_5_bOrig_sub_tor E β)
  refine ⟨{
    O_SB := A.O_SB, hOSB_open := A.hOSB_open, hOSB_th := A.hOSB_th
    hOSB_sub_rB := A.hOSB_sub_rB, hOSB_pw := A.hOSB_pw, hOSB_K := A.hOSB_K, hOSB_lf := A.hOSB_lf
    η := A.η, hη0 := A.hη0, hη32 := A.hη32, G_out := G_out, hGout_pw
    hGout_body_sub := fun β y hy => by
      rcases hGout_body_rng β hy with hy3 | hyU
      · exact hCB3_sub_out β hy3
      · rcases mem_iUnion₂.mp hyU with ⟨h, hh3, hyW⟩
        exact hjump β h (hHit_imp β h hh3) hyW
    hGout_caps_sub := fun β y hy => by
      rcases hGout_caps_rng β hy with hy3 | hyU
      · exact hCB3_sub_out β (image_subset_range _ _ hy3)
      · rcases mem_iUnion₂.mp hyU with ⟨h, hh3, hyTc⟩
        exact hjump β h (hHit_imp β h hh3) (E.childA_sub h.1 h.2 (Or.inr (E.hT_c h hyTc)))
    hGout_open_disj_body
    hGout_body_disj_openA := fun β k =>
      (hGout_body_disj_openA β).mono_right (subset_iUnion (fun k' => (E.G k').openCapsACarrier) k)
    hGout_body_disj_dual := fun β => Set.disjoint_left.mpr fun y hyG hyD => by
      by_cases hb : y ∈ Set.range (b_sub β).map
      · exact Set.disjoint_left.mp (hb_orig_disj_Zbase β) (hb_sub_sub_orig β hb)
          (Or.inl (Or.inl (Or.inl (Or.inl hyD))))
      · exact Set.disjoint_left.mp (hGout_sdiff_disj_Z β) ⟨hyG, hb⟩ (Or.inl (Or.inl (Or.inl hyD)))
    hGout_body_disj_Gk := fun β h => Set.disjoint_left.mpr fun y hyG hyGk => by
      by_cases hb : y ∈ Set.range (b_sub β).map
      · exact Set.disjoint_left.mp (hb_orig_disj_Zbase β) (hb_sub_sub_orig β hb)
          (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨h, hyGk⟩)))))
      · exact Set.disjoint_left.mp (hGout_sdiff_disj_Z β) ⟨hyG, hb⟩
          (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨h, hyGk⟩))))
    hGout_body_disj_stage := fun β k => Set.disjoint_left.mpr fun y hyG hyS => by
      by_cases hb : y ∈ Set.range (b_sub β).map
      · exact Set.disjoint_left.mp (hb_orig_disj_Zbase β) (hb_sub_sub_orig β hb)
          (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, hyS⟩))))
      · exact Set.disjoint_left.mp (hGout_sdiff_disj_Z β) ⟨hyG, hb⟩ (Or.inr (mem_iUnion.mpr ⟨k, hyS⟩))
    hGout_caps_disj_dual := fun β => Set.disjoint_left.mpr fun y hyC hyD => by
      rcases hGout_caps_rng β hyC with hy3 | hyU
      · exact Set.disjoint_left.mp (A.hCB3_disj_Zb β) (image_subset_range _ _ hy3)
          (Or.inl (Or.inl (Or.inl (Or.inl hyD))))
      · rcases mem_iUnion₂.mp hyU with ⟨h, _, hyT⟩
        exact Set.disjoint_left.mp (E.dual_higherA_clear h.1 h.2) hyD (Or.inr (E.hT_c h hyT))
    hGout_caps_disj_stage := fun β k => Set.disjoint_left.mpr fun y hyC hyS => by
      rcases hGout_caps_rng β hyC with hy3 | hyU
      · exact Set.disjoint_left.mp (A.hCB3_disj_Zb β) (image_subset_range _ _ hy3)
          (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, hyS⟩))))
      · rcases mem_iUnion₂.mp hyU with ⟨h, _, hyT⟩
        exact Set.disjoint_left.mp (step1_asymGrope_allCaps_disj_stages E.G E.body_pw E.openCaps_disj_body h.1 k)
          (Or.inl (mem_iUnion.mpr ⟨h.2, E.hT_c h hyT⟩)) hyS
    hGout_open_disj_Gk := fun β h => Set.disjoint_left.mpr fun y hyO hyGk => by
      rcases hGout_open_rng β hyO with hy3 | hyOA
      · exact Set.disjoint_left.mp (A.hCB3_disj_Zb β) (image_subset_range _ _ hy3)
          (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨h, hyGk⟩)))))
      · rcases mem_iUnion.mp hyOA with ⟨k', hk'⟩
        exact Set.disjoint_left.mp (E.openCaps_disj_body k' h.1) (Or.inl hk')
          (Or.inl (Or.inr (mem_iUnion.mpr ⟨h.2, E.hGk_b h hyGk⟩)))
    hGout_body_disj_core, hGout_sdiff_disj_basis, hGout_caps_disj_core, hGout_caps_disj_basis
    hGout_Kinner_cl }⟩

end L17_5PrepTube

end Poincare4DModern.Core
