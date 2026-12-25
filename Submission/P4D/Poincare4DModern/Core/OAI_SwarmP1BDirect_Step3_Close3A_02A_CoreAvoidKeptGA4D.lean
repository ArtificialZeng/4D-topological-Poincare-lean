import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_03B_CoreAvoidExtTMinus4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_03C1_ExtCollarLiftAndKproj4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_L17_5_PrepTube4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — BKKPR Prop. 18.1 Step 1 Module 02A:
# Core-Avoiding Exterior Duals with `thinNormal`-Preserving Kept `G_A`
(`OAI_SwarmP1BDirect_Step3_Close3A_02A_CoreAvoidKeptGA4D`)

Upgrades `p1bStep3A_exterior_TMinus_coreAvoid` (`RouteB_03B`) into
**`close3A_exterior_TMinus_with_thinNormal_kept_GA`**, producing `(ε, δ_B', b_ext, δ_A_new, ρ_A,
G_kept, T_ext, D_ext)` where:
- `G_kept.stage` is **literally** `G_A.stage.thinNormal ρ_A ...` (using `step1_collarFixedThinScalar δ_A_new ρ_A`
  with `δ_A_new ≤ δ_A / 4`), so `G_kept.stage` preserves `genus`, `coreSurface`, collar
  standardization `hGA_col`, AND scales every torus handle outlet `basisA l` / `basisB l` strictly
  by `torusNormalScale ρ_A`!
- `T_ext.bodyCarrier ∪ Set.range D_ext.disc.framing` is **100% disjoint** from `G_kept.bodyCarrier`
  AND from `G_kept.capsCarrier` (at `a = 0`, `G_kept` extends `G_A`'s caps via
  `step1_extendCap_to_thinNormal`; at `a ≥ 1`, `G_kept` shrinks `G_A`'s children via `subGrope 0 η`
  and extends them via `step1_l17_5_extendGropeSubDisc_to_thinNormal`)!

This enables local grope height raising on `dec.h₃ i₁ i₂⁻ i₃ = (r₄⁻, r₅⁻, C₅⁻')` while keeping
EVERY Stage-5 outlet circle of `r₅⁻` fixed and scaled strictly by a positive normal radius `ρ_tot`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

section CoreAvoidKeptGA

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Shared Geometric Helpers & Zero-`v₁` Skeletons -/

private lemma close3A_gropeShiftBound_nonneg (h : ℕ) : 0 ≤ gropeShiftBound h := by
  unfold gropeShiftBound; positivity

private lemma close3A_isCompact_collarBand :
    IsCompact {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
  have hcl : IsClosed {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} :=
    (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
      ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const))
  refine (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset hcl fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [euc4ToEuc2Prod]; ring
  nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2, hz.2.1, hz.2.2]

private lemma close3A_norm_zero_s_le_one {s : ℝ} (hs : |s| ≤ 1 / 8) :
    ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ≤ 1 := by
  have hsq : ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ^ 2 = s ^ 2 := by rw [euc2_norm_sq_expand]; simp
  nlinarith [(abs_le.mp hs).1, (abs_le.mp hs).2, norm_nonneg (WithLp.toLp 2 ![0, s] : Euc2)]

private lemma close3A_seam_torus_eq {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (l : Fin S.toThickened.genus)
    {r : StandardHandle} (hr : r ∈ punctureSeam S.toThickened.genus l) :
    ∃ θ φ : BoundaryS1,
      (θ, φ) ∈ torusPunctured2D ∧
      S.baseMap (handleToEuc4 r) = S.torusMap l (torusThickMap θ.1 φ.1 r.2.1) := by
  let g := S.toThickened.genus
  have hg := S.genus_pos
  have hr_eq : ‖(r.1 : Euc2) - punctureCenter g l‖ = punctureRadius g := hr
  let uDir : BoundaryS1 :=
    ⟨(punctureRadius g)⁻¹ • ((r.1 : Euc2) - punctureCenter g l), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (punctureRadius_pos hg), hr_eq, inv_mul_cancel₀ (punctureRadius_pos hg).ne']⟩
  let qAtt : attachingRegion := ⟨(boundaryS1ToD2 uDir, r.2), uDir.2⟩
  have hq_eq : punctureSeamMap g hg l qAtt = r := by
    apply Prod.ext
    · apply Subtype.ext
      change punctureCenter g l + punctureRadius g •
        ((punctureRadius g)⁻¹ • ((r.1 : Euc2) - punctureCenter g l)) = r.1.1
      rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos hg).ne', one_smul, add_sub_cancel]
    · rfl
  refine ⟨(S.seamParam l uDir).1.1, (S.seamParam l uDir).1.2, le_of_eq (S.seamParam l uDir).2.symm, ?_⟩
  nth_rw 1 [← hq_eq]
  exact S.seam_glue l qAtt

private lemma close3A_torusBasisA_props (q : attachingRegion) :
    torusBasisAMap q ∈ modelPuncturedTorus4D ∧
    (torusThickInvV (torusBasisAMap q)) 1 = Real.sin ((1 / 8 : ℝ) * (q.1.2 : Euc2) 1) := by
  constructor
  · refine ⟨((⟨q.1.1.1, q.2⟩,
        ⟨rotAngle2D ((1 / 8 : ℝ) * q.1.2.1 0) torusAntiE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩),
      ⟨rotAngle2D ((1 / 8 : ℝ) * q.1.2.1 1) torusBaseE0,
        mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩), ⟨?_, trivial⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ _ + _
    have h0 : (rotAngle2D ((1 / 8 : ℝ) * q.1.2.1 0) torusAntiE0 - torusBaseE0) 0 =
        -Real.cos ((1 / 8 : ℝ) * q.1.2.1 0) - 1 := by simp [rotAngle2D, torusAntiE0, torusBaseE0]
    have hcos : 0 < Real.cos ((1 / 8 : ℝ) * q.1.2.1 0) := Real.cos_pos_of_mem_Ioo (by
      have hq0 : |q.1.2.1 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
      constructor <;> linarith [(abs_le.mp hq0).1, (abs_le.mp hq0).2, Real.two_le_pi])
    have hle := Real.norm_eq_abs _ ▸
      PiLp.norm_apply_le (rotAngle2D ((1 / 8 : ℝ) * q.1.2.1 0) torusAntiE0 - torusBaseE0) (0 : Fin 2)
    have habs : 1 ≤ |(rotAngle2D ((1 / 8 : ℝ) * q.1.2.1 0) torusAntiE0 - torusBaseE0) 0| := by
      rw [h0, abs_of_neg (by linarith)]; linarith
    nlinarith [sq_nonneg ‖q.1.1.1 - torusBaseE0‖,
      norm_nonneg (rotAngle2D ((1 / 8 : ℝ) * q.1.2.1 0) torusAntiE0 - torusBaseE0)]
  · have hinv := (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp q.2)
      (by rw [norm_rotAngle2D ((1 / 8 : ℝ) * q.1.2.1 0) torusAntiE0, norm_torusAntiE0])
      (by rw [norm_rotAngle2D ((1 / 8 : ℝ) * q.1.2.1 1) torusBaseE0, norm_torusBaseE0])).2.2
    change (torusThickInvV (torusThickMap _ _ _)) 1 = _
    rw [hinv]; simp [rotAngle2D, torusBaseE0]

private lemma close3A_torusBasisB_props (q : attachingRegion) :
    torusBasisBMap q ∈ modelPuncturedTorus4D ∧
    (torusThickInvV (torusBasisBMap q)) 1 = -Real.sin ((1 / 8 : ℝ) * (q.1.2 : Euc2) 1) := by
  constructor
  · refine ⟨((⟨rotAngle2D ((1 / 8 : ℝ) * q.1.2.1 0) torusAntiE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩,
        ⟨q.1.1.1, q.2⟩),
      ⟨rotAngle2D ((1 / 8 : ℝ) * q.1.2.1 1) torusAntiE0,
        mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩), ⟨?_, trivial⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ _ + _
    have h0 : (rotAngle2D ((1 / 8 : ℝ) * q.1.2.1 0) torusAntiE0 - torusBaseE0) 0 =
        -Real.cos ((1 / 8 : ℝ) * q.1.2.1 0) - 1 := by simp [rotAngle2D, torusAntiE0, torusBaseE0]
    have hcos : 0 < Real.cos ((1 / 8 : ℝ) * q.1.2.1 0) := Real.cos_pos_of_mem_Ioo (by
      have hq0 : |q.1.2.1 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
      constructor <;> linarith [(abs_le.mp hq0).1, (abs_le.mp hq0).2, Real.two_le_pi])
    have hle := Real.norm_eq_abs _ ▸
      PiLp.norm_apply_le (rotAngle2D ((1 / 8 : ℝ) * q.1.2.1 0) torusAntiE0 - torusBaseE0) (0 : Fin 2)
    have habs : 1 ≤ |(rotAngle2D ((1 / 8 : ℝ) * q.1.2.1 0) torusAntiE0 - torusBaseE0) 0| := by
      rw [h0, abs_of_neg (by linarith)]; linarith
    nlinarith [sq_nonneg ‖q.1.1.1 - torusBaseE0‖,
      norm_nonneg (rotAngle2D ((1 / 8 : ℝ) * q.1.2.1 0) torusAntiE0 - torusBaseE0)]
  · have hinv := (torusThickInv_leftInverse
      (by rw [norm_rotAngle2D ((1 / 8 : ℝ) * q.1.2.1 0) torusAntiE0, norm_torusAntiE0])
      (mem_sphere_zero_iff_norm.mp q.2)
      (by rw [norm_rotAngle2D ((1 / 8 : ℝ) * q.1.2.1 1) torusAntiE0, norm_torusAntiE0])).2.2
    change (torusThickInvV (torusThickMap _ _ _)) 1 = _
    rw [hinv]; simp [rotAngle2D, torusAntiE0]

/-- For any positive-height grope `H : SmoothModelGrope4D b (d + 1)`, every point of `capsCarrier H`
lies either in `openCapsCarrier H` or in `bodyCarrier H \ range b.map`. -/
private lemma close3A_capsCarrier_sub_open_union_body_sdiff_bdy {K : Set M} :
    ∀ {d : ℕ} {b : FramedDiskBoundary M K} (H : SmoothModelGrope4D b (d + 1)),
      SmoothModelGrope4D.capsCarrier H ⊆
        SmoothModelGrope4D.openCapsCarrier H ∪ (SmoothModelGrope4D.bodyCarrier H \ Set.range b.map)
  | 0, _, H, y, hy => by
    have hsplit : ∀ {b' : FramedDiskBoundary M K} (C : SmoothCap4D b'),
        y ∈ Set.range C.disc.framing →
        y ∈ C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∨ y ∈ Set.range b'.map := by
      rintro b' C ⟨p, rfl⟩
      by_cases hp : (p.1 : Euc2) ∈ OpenD2
      · exact Or.inl ⟨p, hp, rfl⟩
      · right
        have h1 : ‖(p.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp (by simpa [OpenD2, mem_ball_zero_iff] using hp))
        exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr h1⟩, (C.disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩).symm⟩
    rcases hy with hA | hB
    · rcases mem_iUnion.mp hA with ⟨r, hr⟩
      rcases hsplit (H.childA r) hr with hO | hbd
      · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨r, hO⟩))
      · refine Or.inr ⟨Or.inl (Or.inl (H.stage.toThickened.basisA_subset r hbd)), fun hmem => ?_⟩
        exact Set.disjoint_left.mp (torusMap_disjoint_bdy H.stage r) (H.stage.basisA_subset_bdry r hbd).1 hmem
    · rcases mem_iUnion.mp hB with ⟨r, hr⟩
      rcases hsplit (H.childB r) hr with hO | hbd
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨r, hO⟩))
      · refine Or.inr ⟨Or.inl (Or.inl (H.stage.toThickened.basisB_subset r hbd)), fun hmem => ?_⟩
        exact Set.disjoint_left.mp (torusMap_disjoint_bdy H.stage r) (H.stage.basisB_subset_bdry r hbd).1 hmem
  | d + 1, _, H, y, hy => by
    rcases hy with hA | hB
    · rcases mem_iUnion.mp hA with ⟨r, hr⟩
      rcases close3A_capsCarrier_sub_open_union_body_sdiff_bdy (H.childA r) hr with hO | ⟨hB', hnot⟩
      · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨r, hO⟩))
      · refine Or.inr ⟨Or.inl (Or.inr (mem_iUnion.mpr ⟨r, hB'⟩)), fun hmem => hnot ?_⟩
        exact H.childA_inter_stage r ▸ ⟨hB', H.stage.toThickened.bdry_subset hmem⟩
    · rcases mem_iUnion.mp hB with ⟨r, hr⟩
      rcases close3A_capsCarrier_sub_open_union_body_sdiff_bdy (H.childB r) hr with hO | ⟨hB', hnot⟩
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨r, hO⟩))
      · refine Or.inr ⟨Or.inr (mem_iUnion.mpr ⟨r, hB'⟩), fun hmem => hnot ?_⟩
        exact H.childB_inter_stage r ▸ ⟨hB', H.stage.toThickened.bdry_subset hmem⟩

private lemma close3A_shrinkOuterCollar_stage_props
    {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (G : SmoothModelGrope4D b (a + 1)) {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32) :
    let G_cut := (G.shrinkOuterCollar hc0 hc).1
    (∀ p : StandardHandle, p ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos →
      ∃ q : StandardHandle, q ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos ∧
        q.2 = p.2 ∧ G_cut.stage.baseMap (handleToEuc4 p) = G.stage.baseMap (handleToEuc4 q)) ∧
    (∀ (j : Fin G.stage.toThickened.genus) (z : Euc4), G_cut.stage.torusMap j z = G.stage.torusMap j z) ∧
    G_cut.stage.toThickened.thickening ⊆ G.stage.toThickened.thickening := by
  intro G_cut
  have hbase : ∀ p : StandardHandle, p ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos →
      ∃ q : StandardHandle, q ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos ∧
        q.2 = p.2 ∧ G_cut.stage.baseMap (handleToEuc4 p) = G.stage.baseMap (handleToEuc4 q) := by
    intro p hp
    have hcs := (G.shrinkOuterCollar hc0 hc).2.2.2.2 p hp
    have hnf : ‖(euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).1‖ = collarShrink1D c ‖(p.1 : Euc2)‖ := by
      rw [collarShrink4D_norm_fst hc0.le hc, euc4ToEuc2Prod_handleToEuc4]
    have hle : collarShrink1D c ‖(p.1 : Euc2)‖ ≤ 1 - c := by
      rw [← collarShrink1D_one c]
      exact (strictMono_collarShrink1D hc0.le hc).monotone (mem_closedBall_zero_iff.mp p.1.2)
    let q_h : StandardHandle :=
      (⟨(euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).1, mem_closedBall_zero_iff.mpr (by linarith)⟩, p.2)
    have hq_eq : handleToEuc4 q_h = collarShrink4D c (handleToEuc4 p) := by
      have hsnd : (p.2 : Euc2) = (euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).2 := by
        rw [collarShrink4D_snd, euc4ToEuc2Prod_handleToEuc4]
      change euc2ProdToEuc4 ((euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).1, (p.2 : Euc2)) = _
      rw [hsnd]; exact euc2ProdToEuc4_euc4ToEuc2Prod _
    have hq_pb : q_h ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos := by
      by_cases hle2 : ‖(p.1 : Euc2)‖ ≤ 1 / 2
      · have hEq : handleToEuc4 q_h = handleToEuc4 p :=
          hq_eq.trans (collarShrink4D_eq_self (by simpa [handleToEuc4] using hle2))
        rwa [isEmbedding_handleToEuc4.injective hEq]
      · intro j; by_contra hlt; push Not at hlt
        have hq := punctureBall_norm_lt_quarter G.stage.genus_pos j hlt.le
        change ‖(euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).1‖ < 1 / 4 at hq
        rw [hnf] at hq
        have hgt := strictMono_collarShrink1D hc0.le hc (not_le.mp hle2)
        rw [collarShrink1D_eq_self le_rfl] at hgt; linarith
    exact ⟨q_h, hq_pb, rfl, hcs.trans (hq_eq ▸ rfl)⟩
  refine ⟨hbase, fun _ _ => rfl, ?_⟩
  rintro y (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hyT)
  · obtain ⟨q, hq, _, hEq⟩ := hbase p hp
    rw [G.stage.thickening_eq]; left
    exact ⟨handleToEuc4 q, ⟨q, hq, rfl⟩, hEq.symm⟩
  · rw [G.stage.thickening_eq]; exact Or.inr hyT

private lemma close3A_subGropeRot_carrier_subset
    {K : Set M} {b : FramedDiskBoundary M K} {d : ℕ}
    (H : SmoothModelGrope4D b (d + 1))
    {β ρ_s : ℝ} (hβ : |β| ≤ gropeShiftBound (d + 1)) (hρs0 : 0 < ρ_s) (hρ32 : ρ_s ≤ 1 / 32) :
    let hβ200 : |β| ≤ 1 / 200 := hβ.trans (gropeShiftBound_le_200 (d + 1))
    let hβA : |Real.arcsin (8 * β)| ≤ gropeShiftBound d := abs_arcsin_eight_le_gropeShiftBound hβ
    let hβB : |-Real.arcsin (8 * β)| ≤ gropeShiftBound d := by rwa [abs_neg]
    SmoothModelGrope4D.carrier (H.subGropeRot hβ hρs0 hρ32).1 ⊆
      (H.stage.rotNegPiDivTwo.subStage hβ200 hρs0 hρ32).toThickened.thickening ∪
      (⋃ j : Fin H.stage.toThickened.genus,
        SmoothModelGrope4D.carrier (SmoothModelGrope4D.subGrope (H.childA j) hβA hρs0 hρ32).1) ∪
      (⋃ j : Fin H.stage.toThickened.genus,
        SmoothModelGrope4D.carrier (SmoothModelGrope4D.subGrope (H.childB j) hβB hρs0 hρ32).1) := by
  intro hβ200 hβA hβB
  have hcarrier_union : ∀ {b' : FramedDiskBoundary M K} (H' : SmoothModelGrope4D b' (d + 1)),
      SmoothModelGrope4D.carrier H' ⊆ H'.stage.toThickened.thickening ∪
        (⋃ j, SmoothModelGrope4D.carrier (H'.childA j)) ∪
        (⋃ j, SmoothModelGrope4D.carrier (H'.childB j)) := by
    intro _ H' y hy
    rcases hy with ((h1 | h2) | h3) | (h4 | h5)
    · exact Or.inl (Or.inl h1)
    · rcases mem_iUnion.mp h2 with ⟨j, hj⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inl hj⟩))
    · rcases mem_iUnion.mp h3 with ⟨j, hj⟩; exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl hj⟩)
    · rcases mem_iUnion.mp h4 with ⟨j, hj⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inr hj⟩))
    · rcases mem_iUnion.mp h5 with ⟨j, hj⟩; exact Or.inr (mem_iUnion.mpr ⟨j, Or.inr hj⟩)
  unfold SmoothModelGrope4D.subGropeRot SmoothModelGrope4D.carrier
  dsimp only
  rw [eqRec_smoothModelGrope4D_bodyCarrier, eqRec_smoothModelGrope4D_capsCarrier]
  exact hcarrier_union _

private lemma close3A_shrinkOuterCollar_subGropeRot_carrier
    {K : Set M} {b : FramedDiskBoundary M K} {d : ℕ}
    (G : SmoothModelGrope4D b (d + 1)) {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
    {β ρ_s : ℝ} (hβ : |β| ≤ gropeShiftBound (d + 1)) (hρs0 : 0 < ρ_s) (hρ32 : ρ_s ≤ 1 / 32) :
    let hβ200 : |β| ≤ 1 / 200 := hβ.trans (gropeShiftBound_le_200 (d + 1))
    let hβA : |Real.arcsin (8 * β)| ≤ gropeShiftBound d := abs_arcsin_eight_le_gropeShiftBound hβ
    let hβB : |-Real.arcsin (8 * β)| ≤ gropeShiftBound d := by rwa [abs_neg]
    SmoothModelGrope4D.carrier ((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 hρ32).1 ⊆
      ((G.shrinkOuterCollar hc0 hc).1.stage.rotNegPiDivTwo.subStage hβ200 hρs0 hρ32).toThickened.thickening ∪
      (⋃ j : Fin G.stage.toThickened.genus,
        SmoothModelGrope4D.carrier (SmoothModelGrope4D.subGrope (G.childA j) hβA hρs0 hρ32).1) ∪
      (⋃ j : Fin G.stage.toThickened.genus,
        SmoothModelGrope4D.carrier (SmoothModelGrope4D.subGrope (G.childB j) hβB hρs0 hρ32).1) :=
  close3A_subGropeRot_carrier_subset (G.shrinkOuterCollar hc0 hc).1 hβ hρs0 hρ32

/-- Zero-`v₁` slice of `modelPuncturedTorus4D`: contains BOTH `modelPuncturedTorusCore` AND the
core sheets `thinCollarModel4D ρ side '' {v = 0}` for both `side = false, true`. -/
def close3A_torusZeroV1 : Set Euc4 :=
  {z ∈ modelPuncturedTorus4D | (torusThickInvV z) 1 = 0}

lemma close3A_torusZeroV1_compact : IsCompact close3A_torusZeroV1 := by
  have hcont : ContinuousOn (fun w : Euc4 => (torusThickInvV w) 1) modelPuncturedTorus4D :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_snd.comp continuous_snd)).comp_continuousOn
      (contDiffOn_torusThickInv.continuousOn.mono fun _ hw => modelPuncturedTorus4D_subset_openDom hw)
  have hcl : IsClosed close3A_torusZeroV1 :=
    hcont.preimage_isClosed_of_isClosed step1_isCompact_modelPuncturedTorus4D.isClosed
      (isClosed_singleton (x := (0 : ℝ)))
  exact step1_isCompact_modelPuncturedTorus4D.of_isClosed_subset hcl (fun _ h => h.1)

/-- Zero-`v₁` slice of a single `SmoothModelSurfaceStage4D` (exact compact attractor of `subStage 0 ρ`). -/
def close3A_stageZeroV1 {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) : Set M :=
  S.baseMap '' (handleToEuc4 '' (puncturedDiscBase S.toThickened.genus S.genus_pos ∩
      {p : StandardHandle | (p.2 : Euc2) 1 = 0})) ∪
    ⋃ l : Fin S.toThickened.genus, S.torusMap l '' close3A_torusZeroV1

lemma close3A_stageZeroV1_subset_thick {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) :
    close3A_stageZeroV1 S ⊆ S.toThickened.thickening := by
  rw [S.thickening_eq]
  exact union_subset
    ((image_mono (image_mono inter_subset_left)).trans subset_union_left)
    (iUnion_subset fun l =>
      (image_mono (by exact fun _ h => h.1)).trans
        ((subset_iUnion (fun r => S.torusMap r '' modelPuncturedTorus4D) l).trans subset_union_right))

lemma close3A_stageZeroV1_compact {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) : IsCompact (close3A_stageZeroV1 S) := by
  have hbase_cpt : IsCompact (handleToEuc4 '' (puncturedDiscBase S.toThickened.genus S.genus_pos ∩
      {p : StandardHandle | (p.2 : Euc2) 1 = 0})) :=
    ((isCompact_puncturedDiscBase S.toThickened.genus S.genus_pos).inter_right
      (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)) continuous_const)).image
      isEmbedding_handleToEuc4.continuous
  refine (hbase_cpt.image_of_continuousOn
    (S.contMDiffOn_baseMap.continuousOn.mono fun _ ⟨p, hp, hEq⟩ =>
      hEq ▸ S.base_subset_dom ⟨p, hp.1, rfl⟩)).union ?_
  exact isCompact_iUnion fun l => close3A_torusZeroV1_compact.image_of_continuousOn
    ((S.contMDiffOn_torusMap l).continuousOn.mono (by exact fun _ h => S.torus_subset_dom l h.1))

/-- Recursive zero-`v₁` skeleton of a grope `G : SmoothModelGrope4D b h` (exact compact attractor of
`G.subGrope 0 ρ`, and 100% disjoint from `(G.subGrope β ρ).1.carrier` for all `β ≠ 0`). -/
def close3A_gropeZeroV1Full {K : Set M} {b : FramedDiskBoundary M K} :
    ∀ {h : ℕ}, SmoothModelGrope4D b h → Set M
  | 0, _ => ∅
  | _ + 1, G =>
      close3A_stageZeroV1 G.stage ∪
        (⋃ l : Fin G.stage.toThickened.genus, close3A_gropeZeroV1Full (G.childA l)) ∪
        (⋃ l : Fin G.stage.toThickened.genus, close3A_gropeZeroV1Full (G.childB l))

lemma close3A_gropeZeroV1Full_subset_body {K : Set M} {b : FramedDiskBoundary M K} :
    ∀ {h : ℕ} (G : SmoothModelGrope4D b h),
      close3A_gropeZeroV1Full G ⊆ SmoothModelGrope4D.bodyCarrier G
  | 0, _ => empty_subset _
  | _ + 1, G =>
      union_subset
        (union_subset
          ((close3A_stageZeroV1_subset_thick G.stage).trans (subset_union_left.trans subset_union_left))
          ((iUnion_mono fun l => close3A_gropeZeroV1Full_subset_body (G.childA l)).trans
            (subset_union_right.trans subset_union_left)))
        ((iUnion_mono fun l => close3A_gropeZeroV1Full_subset_body (G.childB l)).trans subset_union_right)

lemma close3A_gropeZeroV1Full_compact {K : Set M} {b : FramedDiskBoundary M K} :
    ∀ {h : ℕ} (G : SmoothModelGrope4D b h), IsCompact (close3A_gropeZeroV1Full G)
  | 0, _ => isCompact_empty
  | _ + 1, G =>
      ((close3A_stageZeroV1_compact G.stage).union
        (isCompact_iUnion fun l => close3A_gropeZeroV1Full_compact (G.childA l))).union
        (isCompact_iUnion fun l => close3A_gropeZeroV1Full_compact (G.childB l))

/-- Hybrid zero-`v₁` skeleton of a height-`(a + 1)` grope `G_A`:
- Stage 1: `G_A.stage.coreSurface ∪ ⋃ l, G_A.stage.torusMap l '' close3A_torusZeroV1` (avoids `K_proj`
  AND `rotNegPiDivTwo.subStage` AND contains every `thinCollarModel4D` core sheet!),
- Child stages (`childA l`, `childB l`): full recursive `close3A_gropeZeroV1Full` (exact compact
  attractor of `subGrope 0 ρ` AND avoids plain `subGrope (±arcsin(8β)) ρ`)! -/
def close3A_gropeZeroV1Slice {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (G : SmoothModelGrope4D b (a + 1)) : Set M :=
  (G.stage.toThickened.coreSurface ∪
    ⋃ l : Fin G.stage.toThickened.genus, G.stage.torusMap l '' close3A_torusZeroV1) ∪
    ((⋃ l : Fin G.stage.toThickened.genus, close3A_gropeZeroV1Full (G.childA l)) ∪
     (⋃ l : Fin G.stage.toThickened.genus, close3A_gropeZeroV1Full (G.childB l)))

lemma close3A_gropeZeroV1Slice_compact {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (G : SmoothModelGrope4D b (a + 1)) : IsCompact (close3A_gropeZeroV1Slice G) :=
  (G.stage.toThickened.isCompact_coreSurface.union
    (isCompact_iUnion fun l => close3A_torusZeroV1_compact.image_of_continuousOn
      ((G.stage.contMDiffOn_torusMap l).continuousOn.mono (by exact fun _ h => G.stage.torus_subset_dom l h.1)))).union
    ((isCompact_iUnion fun l => close3A_gropeZeroV1Full_compact (G.childA l)).union
      (isCompact_iUnion fun l => close3A_gropeZeroV1Full_compact (G.childB l)))

lemma close3A_gropeZeroV1Slice_subset_body {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (G : SmoothModelGrope4D b (a + 1)) :
    close3A_gropeZeroV1Slice G ⊆ SmoothModelGrope4D.bodyCarrier G :=
  union_subset
    (union_subset
      (G.stage.toThickened.coreSurface_subset.trans (subset_union_left.trans subset_union_left))
      (iUnion_subset fun l =>
        (image_mono (by exact fun _ h => h.1)).trans
          ((subset_iUnion (fun r => G.stage.torusMap r '' modelPuncturedTorus4D) l).trans
            ((G.stage.thickening_eq.symm ▸ subset_union_right).trans
              (subset_union_left.trans subset_union_left)))))
    (union_subset
      ((iUnion_mono fun l => close3A_gropeZeroV1Full_subset_body (G.childA l)).trans
        (subset_union_right.trans subset_union_left))
      ((iUnion_mono fun l => close3A_gropeZeroV1Full_subset_body (G.childB l)).trans subset_union_right))

lemma close3A_thinCollarCore_subset_zeroV1 {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (G : SmoothModelGrope4D b (a + 1)) (l : Fin G.stage.toThickened.genus) (side : Bool)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    G.stage.torusMap l '' (thinCollarModel4D ρ side ''
      {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ (euc4ToEuc2Prod z).2 = 0}) ⊆
    close3A_gropeZeroV1Slice G := by
  rintro _ ⟨_, ⟨z, ⟨h1, h2, hv0⟩, rfl⟩, rfl⟩
  left; right; refine mem_iUnion.mpr ⟨l, thinCollarModel4D ρ side z, ⟨?_, ?_⟩, rfl⟩
  · exact thinCollarModel4D_mem_torus hρ0 hρ1 side h1 h2 (by rw [hv0, norm_zero]; exact zero_le_one)
  · have hdom := thinCollarDom_of_band hρ0 hρ1 h1 h2 (by rw [hv0, norm_zero]; exact zero_le_one)
    have hinv := thinCollarModel4D_invCoords hρ1 side hdom
    rw [hinv.2.2.2.2.2, hv0]; cases side <;>
      simp [rotAngle2D, torusBaseE0, torusAntiE0]

/-! ## Section 2 — Disjointness of `close3A_gropeZeroV1Slice` from `K_proj` and `subGropeRot` -/

private lemma close3A_rotAntiE0_ne_of_small {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| < 1) :
    rotAngle2D a torusAntiE0 ≠ torusAntiE0 := by
  intro hEq
  have h1 := congrArg (fun v : Euc2 => v 1) hEq
  simp only [rotAngle2D, torusAntiE0, WithLp.ofLp_toLp, Matrix.cons_val_one,
    Matrix.cons_val_zero, mul_zero, add_zero, mul_neg, mul_one, neg_eq_zero] at h1
  have hpi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  rcases lt_or_gt_of_ne ha0 with hlt | hgt
  · have hpos : 0 < Real.sin (-a) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(abs_lt.mp ha1).1])
    rw [Real.sin_neg] at hpos; linarith
  · have hpos : 0 < Real.sin a :=
      Real.sin_pos_of_pos_of_lt_pi hgt (by linarith [(abs_lt.mp ha1).2])
    linarith

/-- `close3A_gropeZeroV1Slice G_A` is 100% disjoint from the projected linking annulus `K_proj`
of `S.torusMap j`! -/
theorem close3A_gropeZeroV1Slice_disj_Kproj
    {K : Set M} {b_S : FramedDiskBoundary M K} {a : ℕ}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus)
    (G_A : SmoothModelGrope4D (S.toThickened.basisA j) (a + 1))
    (hGA_inter_S : SmoothModelGrope4D.bodyCarrier G_A ∩ S.toThickened.thickening =
      Set.range (S.toThickened.basisA j).map)
    {α ρ : ℝ} (hα0 : 0 < α) (hα16 : α ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 8) :
    Disjoint (close3A_gropeZeroV1Slice G_A)
      (S.torusMap j '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α ρ) ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.two_le_pi])
  have hsin_le : Real.sin α ≤ 1 / 16 := (Real.sin_le hα0.le).trans hα16
  rw [Set.disjoint_left]
  rintro y hyZ ⟨w, ⟨z, ⟨hz1, hz2, hzv⟩, rfl⟩, hEq⟩
  set u := (euc4ToEuc2Prod z).1
  set v := (euc4ToEuc2Prod z).2
  set θ : Euc2 := ‖u‖⁻¹ • u
  set s : ℝ := 2 * (‖u‖ - 1)
  set φ_ang : ℝ := (1 / 8 : ℝ) * s * (Real.sin α + ρ * v 1)
  set ψ_ang : ℝ := Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * v 0
  have hu_pos : 0 < ‖u‖ := by linarith
  have hθ1 : ‖θ‖ = 1 := by
    dsimp only [θ]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
  have hφ1 : ‖rotAngle2D φ_ang torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hψ1 : ‖rotAngle2D ψ_ang torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hw_eq : extRadUnitProj (modelLinkingAnnulus4D α ρ z) =
      torusThickMap θ (rotAngle2D φ_ang torusAntiE0) (rotAngle2D ψ_ang torusBaseE0) :=
    p1bStep3A_extRadUnitProj_modelLinkingAnnulus4D hα0 hα16 hρ0 hρ hz1 hz2 hzv
  have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hzv
  have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hzv
  have hφ_small : |φ_ang| < 1 := by
    have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
    have hsum : |Real.sin α + ρ * v 1| ≤ 2 :=
      (abs_add_le _ _).trans (by rw [abs_of_pos hsin_pos, abs_mul, abs_of_pos hρ0]; nlinarith)
    dsimp only [φ_ang]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    nlinarith [abs_nonneg s, abs_nonneg (Real.sin α + ρ * v 1)]
  have hw_mem_tor : extRadUnitProj (modelLinkingAnnulus4D α ρ z) ∈ modelPuncturedTorus4D := by
    rw [hw_eq]
    refine ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθ1⟩,
      ⟨rotAngle2D φ_ang torusAntiE0, mem_sphere_zero_iff_norm.mpr hφ1⟩),
      ⟨rotAngle2D ψ_ang torusBaseE0, mem_closedBall_zero_iff.mpr hψ1.le⟩), ⟨?_, trivial⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖rotAngle2D φ_ang torusAntiE0 - torusBaseE0‖ ^ 2
    have hcos : (1 / 2 : ℝ) ≤ Real.cos φ_ang := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := φ_ang)
      have h2 : φ_ang ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg φ_ang]
      linarith
    have h0 : (rotAngle2D φ_ang torusAntiE0 - torusBaseE0) 0 = -Real.cos φ_ang - 1 := by
      simp [rotAngle2D, torusAntiE0, torusBaseE0]
    have hle := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (rotAngle2D φ_ang torusAntiE0 - torusBaseE0) (0 : Fin 2)
    have habs : (3 / 2 : ℝ) ≤ |(rotAngle2D φ_ang torusAntiE0 - torusBaseE0) 0| := by
      rw [h0, abs_of_neg (by linarith)]; linarith
    nlinarith [sq_nonneg ‖θ - torusBaseE0‖, norm_nonneg (rotAngle2D φ_ang torusAntiE0 - torusBaseE0)]
  have hy_in_S : y ∈ S.toThickened.thickening := by
    rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, hw_mem_tor, hEq⟩)
  have hy_bA : y ∈ Set.range (S.toThickened.basisA j).map :=
    hGA_inter_S ▸ ⟨close3A_gropeZeroV1Slice_subset_body G_A hyZ, hy_in_S⟩
  have hy_bcore : ∃ u_a : BoundaryS1, y = (S.toThickened.basisA j).map
      ⟨(⟨u_a.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp u_a.2).le⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩), u_a.2⟩ := by
    have htor_disj : ∀ l : Fin G_A.stage.toThickened.genus,
        y ∉ G_A.stage.torusMap l '' modelPuncturedTorus4D := fun l hT =>
      Set.disjoint_left.mp (torusMap_disjoint_bdy G_A.stage l) hT hy_bA
    have hchA_disj : ∀ l : Fin G_A.stage.toThickened.genus,
        y ∉ SmoothModelGrope4D.bodyCarrier (G_A.childA l) := fun l hA => by
      have hm : y ∈ SmoothModelGrope4D.bodyCarrier (G_A.childA l) ∩ G_A.stage.toThickened.thickening :=
        ⟨hA, G_A.stage.toThickened.bdry_subset hy_bA⟩
      rw [G_A.childA_inter_stage l] at hm
      exact htor_disj l (G_A.stage.basisA_subset_bdry l hm).1
    have hchB_disj : ∀ l : Fin G_A.stage.toThickened.genus,
        y ∉ SmoothModelGrope4D.bodyCarrier (G_A.childB l) := fun l hB => by
      have hm : y ∈ SmoothModelGrope4D.bodyCarrier (G_A.childB l) ∩ G_A.stage.toThickened.thickening :=
        ⟨hB, G_A.stage.toThickened.bdry_subset hy_bA⟩
      rw [G_A.childB_inter_stage l] at hm
      exact htor_disj l (G_A.stage.basisB_subset_bdry l hm).1
    rcases hyZ with (hCore | hT0) | (hA | hB)
    · rw [G_A.stage.coreSurface_eq] at hCore
      rcases hCore with ⟨_, ⟨p, ⟨hp_pb, hp0⟩, rfl⟩, rfl⟩ | hTorCore
      · rcases hy_bA with ⟨q, hqEq⟩
        have hq_pb : q.1 ∈ puncturedDiscBase G_A.stage.toThickened.genus G_A.stage.genus_pos := fun l => by
          by_contra hlt; push Not at hlt
          have h1 := punctureBall_norm_lt_quarter G_A.stage.genus_pos l hlt.le
          rw [mem_sphere_zero_iff_norm.mp q.2] at h1; linarith
        have hEq_base : G_A.stage.baseMap (handleToEuc4 q.1) = G_A.stage.baseMap (handleToEuc4 p) :=
          (G_A.stage.agrees_b q).trans hqEq
        have hqp := isEmbedding_handleToEuc4.injective
          (G_A.stage.injOn_base ⟨q.1, hq_pb, rfl⟩ ⟨p, hp_pb, rfl⟩ hEq_base)
        refine ⟨⟨q.1.1.1, q.2⟩, ?_⟩
        rw [← hqEq]; congr 1; apply Subtype.ext; apply Prod.ext
        · rfl
        · apply Subtype.ext; exact (congrArg (fun r : StandardHandle => (r.2 : Euc2)) hqp).trans hp0
      · rcases mem_iUnion.mp hTorCore with ⟨l, _, ⟨⟨θ0, φ0⟩, hpunc0, rfl⟩, hzl⟩
        exact (htor_disj l ⟨_, ⟨((θ0, φ0), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hpunc0, trivial⟩, rfl⟩, hzl⟩).elim
    · rcases mem_iUnion.mp hT0 with ⟨l, z0, hz0, hzl⟩
      exact (htor_disj l ⟨z0, hz0.1, hzl⟩).elim
    · rcases mem_iUnion.mp hA with ⟨l, hl⟩
      exact (hchA_disj l (close3A_gropeZeroV1Full_subset_body _ hl)).elim
    · rcases mem_iUnion.mp hB with ⟨l, hl⟩
      exact (hchB_disj l (close3A_gropeZeroV1Full_subset_body _ hl)).elim
  rcases hy_bcore with ⟨u_a, hy_ua⟩
  let q_a : attachingRegion := ⟨(⟨u_a.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp u_a.2).le⟩,
    ⟨0, mem_closedBall_self zero_le_one⟩), u_a.2⟩
  have hqa_mem : torusBasisAMap q_a ∈ modelPuncturedTorus4D := (close3A_torusBasisA_props q_a).1
  have hS_eq : S.torusMap j (torusBasisAMap q_a) = S.torusMap j (extRadUnitProj (modelLinkingAnnulus4D α ρ z)) :=
    (S.basisA_eq j q_a).symm.trans (hy_ua.symm.trans hEq.symm)
  have hW_eq := S.injOn_torus j hqa_mem hw_mem_tor hS_eq
  rw [hw_eq] at hW_eq
  have hqa_eq : torusBasisAMap q_a = torusThickMap u_a.1 torusAntiE0 torusBaseE0 := by
    simp [torusBasisAMap, q_a, rotAngle2D_zero]
  rw [hqa_eq] at hW_eq
  have hinvL := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp u_a.2) norm_torusAntiE0 norm_torusBaseE0.le
  have hinvR := torusThickInv_leftInverse hθ1 hφ1 hψ1.le
  have hφ_eq : torusAntiE0 = rotAngle2D φ_ang torusAntiE0 :=
    hinvL.2.1.symm.trans ((congrArg torusThickInvPhi hW_eq).trans hinvR.2.1)
  have hψ_eq : torusBaseE0 = rotAngle2D ψ_ang torusBaseE0 :=
    hinvL.2.2.symm.trans ((congrArg torusThickInvV hW_eq).trans hinvR.2.2)
  have hφ0 : φ_ang = 0 := by
    by_contra hne
    exact close3A_rotAntiE0_ne_of_small hne hφ_small hφ_eq.symm
  have hfac_pos : 0 < Real.sin α + ρ * v 1 := by
    have : |ρ * v 1| ≤ ρ := by rw [abs_mul, abs_of_pos hρ0]; nlinarith
    linarith [(abs_le.mp this).1]
  have hs0 : s = 0 := by
    have hmul : (1 / 8 : ℝ) * s * (Real.sin α + ρ * v 1) = 0 := hφ0
    rcases mul_eq_zero.mp hmul with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1' | hs'
      · exfalso; norm_num at h1'
      · exact hs'
    · linarith
  have hψ_cos : (rotAngle2D ψ_ang torusBaseE0) 0 < 0 := by
    have h0 : (rotAngle2D ψ_ang torusBaseE0) 0 = Real.cos ψ_ang := by simp [rotAngle2D, torusBaseE0]
    rw [h0]
    have hψ_val : ψ_ang = Real.pi - (1 / 8 : ℝ) * ρ * v 0 := by dsimp only [ψ_ang]; rw [hs0]; ring
    rw [hψ_val, Real.cos_pi_sub]
    have hsmall : |(1 / 8 : ℝ) * ρ * v 0| < Real.pi / 2 := by
      have : |(1 / 8 : ℝ) * ρ * v 0| ≤ (1 / 8 : ℝ) * ρ := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), abs_of_pos hρ0]; nlinarith
      linarith [Real.two_le_pi]
    linarith [Real.cos_pos_of_mem_Ioo (abs_lt.mp hsmall)]
  have h0_eq : (1 : ℝ) = (rotAngle2D ψ_ang torusBaseE0) 0 := by
    have h := congrArg (fun w : Euc2 => w 0) hψ_eq
    simpa [torusBaseE0] using h
  linarith

/-- Helper: every point in `close3A_gropeZeroV1Full H ∩ range b.map` has `(q.1.2 : Euc2) 1 = 0`. -/
private lemma close3A_gropeZeroV1Full_inter_bdy {K : Set M} {d : ℕ} {b : FramedDiskBoundary M K}
    (H : SmoothModelGrope4D b (d + 1)) {y : M}
    (hyZ : y ∈ close3A_gropeZeroV1Full H) (hyb : y ∈ Set.range b.map) :
    ∃ q : attachingRegion, (q.1.2 : Euc2) 1 = 0 ∧ y = b.map q := by
  have htor_d : ∀ r, y ∉ H.stage.torusMap r '' modelPuncturedTorus4D := fun r hT =>
    Set.disjoint_left.mp (torusMap_disjoint_bdy H.stage r) hT hyb
  rcases hyZ with ((hB | hT) | hA) | hB'
  · rcases hB with ⟨_, ⟨p, ⟨hp_pb, hp1⟩, rfl⟩, rfl⟩
    rcases hyb with ⟨q, hqEq⟩
    have hq_pb : q.1 ∈ puncturedDiscBase H.stage.toThickened.genus H.stage.genus_pos := fun r => by
      by_contra hlt; push Not at hlt
      have h1 := punctureBall_norm_lt_quarter H.stage.genus_pos r hlt.le
      rw [mem_sphere_zero_iff_norm.mp q.2] at h1; linarith
    have hqp := isEmbedding_handleToEuc4.injective
      (H.stage.injOn_base ⟨q.1, hq_pb, rfl⟩ ⟨p, hp_pb, rfl⟩ ((H.stage.agrees_b q).trans hqEq))
    exact ⟨q, (congrArg (fun r : StandardHandle => (r.2 : Euc2) 1) hqp).trans hp1, hqEq.symm⟩
  · rcases mem_iUnion.mp hT with ⟨r, z0, hz0, hrl⟩
    exact (htor_d r ⟨z0, hz0.1, hrl⟩).elim
  · rcases mem_iUnion.mp hA with ⟨r, hr⟩
    have hm : y ∈ SmoothModelGrope4D.bodyCarrier (H.childA r) ∩ H.stage.toThickened.thickening :=
      ⟨close3A_gropeZeroV1Full_subset_body _ hr, H.stage.toThickened.bdry_subset hyb⟩
    rw [H.childA_inter_stage r] at hm
    exact (htor_d r (H.stage.basisA_subset_bdry r hm).1).elim
  · rcases mem_iUnion.mp hB' with ⟨r, hr⟩
    have hm : y ∈ SmoothModelGrope4D.bodyCarrier (H.childB r) ∩ H.stage.toThickened.thickening :=
      ⟨close3A_gropeZeroV1Full_subset_body _ hr, H.stage.toThickened.bdry_subset hyb⟩
    rw [H.childB_inter_stage r] at hm
    exact (htor_d r (H.stage.basisB_subset_bdry r hm).1).elim

/-- Helper: `subDisc γ ρ` (`γ ≠ 0`, `ρ ≤ |sin γ| / 4`) of `S.basis{A,B} l` is disjoint from `close3A_stageZeroV1 S`! -/
private lemma close3A_subDisc_basis_disj_stageZeroV1
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (l : Fin S.toThickened.genus) (side : Bool)
    {γ ρ : ℝ} (hγ0 : γ ≠ 0) (hγ16 : |γ| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ |Real.sin γ| / 4) :
    have hρ32 : ρ ≤ 1 / 32 := fplus_rho_le_32 hγ16 hρ
    Disjoint
      (Set.range ((if side then S.toThickened.basisB l else S.toThickened.basisA l).subDisc hγ16 hρ0 hρ32).map)
      (close3A_stageZeroV1 S) := by
  have hρ32 : ρ ≤ 1 / 32 := fplus_rho_le_32 hγ16 hρ
  have hγabs0 : 0 < |γ| := abs_pos.mpr hγ0
  rw [Set.disjoint_left]; rintro y ⟨p, rfl⟩ hyS
  have hang_ne : Real.sin γ + ρ * (p.1.2 : Euc2) 1 ≠ 0 :=
    fplus_affine_y_ne_zero hγabs0 hγ16 hρ0 hρ (mem_closedBall_zero_iff.mp p.1.2.2)
  have hang_small : |(1 / 8 : ℝ) * (Real.sin γ + ρ * (p.1.2 : Euc2) 1)| < Real.pi := by
    have hs1 : |Real.sin γ| ≤ 1 := Real.abs_sin_le_one γ
    have hp1 : |(p.1.2 : Euc2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    have hsum : |Real.sin γ + ρ * (p.1.2 : Euc2) 1| ≤ 2 :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hρ0]; nlinarith)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith [Real.two_le_pi]
  have hsin_ne : Real.sin ((1 / 8 : ℝ) * (Real.sin γ + ρ * (p.1.2 : Euc2) 1)) ≠ 0 := by
    have hne0 : (1 / 8 : ℝ) * (Real.sin γ + ρ * (p.1.2 : Euc2) 1) ≠ 0 :=
      mul_ne_zero (by norm_num) hang_ne
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · have hpos := Real.sin_pos_of_pos_of_lt_pi (x := -((1 / 8 : ℝ) * (Real.sin γ + ρ * (p.1.2 : Euc2) 1)))
        (by linarith) (by linarith [(abs_lt.mp hang_small).1])
      rw [Real.sin_neg] at hpos; linarith
    · have hpos := Real.sin_pos_of_pos_of_lt_pi hgt (by linarith [(abs_lt.mp hang_small).2])
      linarith
  let q_p : attachingRegion := subDiscAttachingCoord hγ16 hρ0 hρ32 p
  have hq1 : (q_p.1.2 : Euc2) 1 = Real.sin γ + ρ * (p.1.2 : Euc2) 1 := by
    simp [q_p, subDiscAttachingCoord]
  have hz_mem_and_v1 : ∃ z_b ∈ modelPuncturedTorus4D,
      ((if side then S.toThickened.basisB l else S.toThickened.basisA l).subDisc hγ16 hρ0 hρ32).map p =
        S.torusMap l z_b ∧ (torusThickInvV z_b) 1 ≠ 0 := by
    cases side
    · refine ⟨torusBasisAMap q_p, (close3A_torusBasisA_props q_p).1, S.basisA_eq l q_p, ?_⟩
      rw [(close3A_torusBasisA_props q_p).2, hq1]; exact hsin_ne
    · refine ⟨torusBasisBMap q_p, (close3A_torusBasisB_props q_p).1, S.basisB_eq l q_p, ?_⟩
      rw [(close3A_torusBasisB_props q_p).2, hq1]; exact neg_ne_zero.mpr hsin_ne
  rcases hz_mem_and_v1 with ⟨z_b, hzb_tor, hzb_eq, hzb_v1⟩
  rw [hzb_eq] at hyS
  rcases hyS with ⟨_, ⟨q, ⟨hq_pb, hq1_zero⟩, rfl⟩, hEq⟩ | hT0
  · have hmem : S.torusMap l z_b ∈
        (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
        (S.torusMap l '' modelPuncturedTorus4D) :=
      ⟨⟨handleToEuc4 q, ⟨q, hq_pb, rfl⟩, hEq⟩, ⟨z_b, hzb_tor, rfl⟩⟩
    rw [S.base_inter_torus l] at hmem
    rcases hmem with ⟨_, ⟨r, hr, rfl⟩, hEqr⟩
    have hr_eq := isEmbedding_handleToEuc4.injective
      (S.injOn_base ⟨q, hq_pb, rfl⟩ ⟨r, punctureSeam_subset_puncturedDiscBase S.genus_pos l hr, rfl⟩ (hEq.trans hEqr.symm))
    obtain ⟨θ, φ, hpunc, hseam⟩ := close3A_seam_torus_eq S l hr
    have htor_eq := S.injOn_torus l hzb_tor
      ⟨((θ, φ), r.2), ⟨hpunc, trivial⟩, rfl⟩ (hEqr.symm.trans hseam)
    have hinv := (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp r.2.2)).2.2
    have hr1 : (r.2 : Euc2) 1 = 0 := (congrArg (fun w : StandardHandle => (w.2 : Euc2) 1) hr_eq.symm).trans hq1_zero
    exact hzb_v1 (by rw [htor_eq, hinv, hr1])
  · rcases mem_iUnion.mp hT0 with ⟨l', z0, ⟨hz0_tor, hz0_v1⟩, hEq⟩
    have hll' : l = l' := by
      by_contra hne
      exact Set.disjoint_left.mp (S.torus_pw_disjoint hne) ⟨z_b, hzb_tor, rfl⟩ ⟨z0, hz0_tor, hEq⟩
    subst hll'
    have htor_eq := S.injOn_torus l hzb_tor hz0_tor hEq.symm
    exact hzb_v1 (by rw [htor_eq]; exact hz0_v1)

/-- Induction lemma: for ANY `h : ℕ` and `G : SmoothModelGrope4D b h`, every nonzero normal shift
`β ≠ 0` (`|β| ≤ gropeShiftBound h`, `ρ ≤ |sin β| / 4`) makes `(G.subGrope β ρ).1.carrier`
completely disjoint from `close3A_gropeZeroV1Full G`! -/
lemma close3A_subGrope_disj_zeroV1Full {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h)
      {β ρ : ℝ} (_ : β ≠ 0) (hβ : |β| ≤ gropeShiftBound h)
      (hρ0 : 0 < ρ) (hρ : ρ ≤ |Real.sin β| / 4),
      have hρ32 : ρ ≤ 1 / 32 :=
        fplus_rho_le_32 ((hβ.trans (gropeShiftBound_le_200 h)).trans (by norm_num)) hρ
      Disjoint (SmoothModelGrope4D.carrier (SmoothModelGrope4D.subGrope G hβ hρ0 hρ32).1)
        (close3A_gropeZeroV1Full G)
  | 0, _, _, _, _, _, _, _, _ => disjoint_empty _
  | d + 1, _, G, β, ρ, hβ0, hβ, hρ0, hρ => by
    have hβ200 : |β| ≤ 1 / 200 := hβ.trans (gropeShiftBound_le_200 (d + 1))
    have hβ16 : |β| ≤ 1 / 16 := hβ200.trans (by norm_num)
    have hβabs0 : 0 < |β| := abs_pos.mpr hβ0
    have hρ32 : ρ ≤ 1 / 32 := fplus_rho_le_32 hβ16 hρ
    have harc := fplus_arcsin_eight_shift hβabs0 hβ hρ
    have hβA0 : Real.arcsin (8 * β) ≠ 0 := abs_pos.mp harc.1
    have hβB0 : -Real.arcsin (8 * β) ≠ 0 := neg_ne_zero.mpr hβA0
    have hβB_le : |-Real.arcsin (8 * β)| ≤ gropeShiftBound d := by rw [abs_neg]; exact harc.2.1
    have hρB : ρ ≤ |Real.sin (-Real.arcsin (8 * β))| / 4 := by rw [Real.sin_neg, abs_neg]; exact harc.2.2
    have hsub_carrier : SmoothModelGrope4D.carrier (SmoothModelGrope4D.subGrope G hβ hρ0 hρ32).1 ⊆
        (G.stage.subStage hβ200 hρ0 hρ32).toThickened.thickening ∪
        (⋃ l : Fin G.stage.toThickened.genus,
          SmoothModelGrope4D.carrier (SmoothModelGrope4D.subGrope (G.childA l) harc.2.1 hρ0 hρ32).1) ∪
        (⋃ l : Fin G.stage.toThickened.genus,
          SmoothModelGrope4D.carrier (SmoothModelGrope4D.subGrope (G.childB l) hβB_le hρ0 hρ32).1) := by
      rintro y (((hS | hA) | hB) | (hCA | hCB))
      · exact Or.inl (Or.inl hS)
      · rcases mem_iUnion.mp hA with ⟨l, hl⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inl hl⟩))
      · rcases mem_iUnion.mp hB with ⟨l, hl⟩; exact Or.inr (mem_iUnion.mpr ⟨l, Or.inl hl⟩)
      · rcases mem_iUnion.mp hCA with ⟨l, hl⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inr hl⟩))
      · rcases mem_iUnion.mp hCB with ⟨l, hl⟩; exact Or.inr (mem_iUnion.mpr ⟨l, Or.inr hl⟩)
    -- (1) `G.stage.subStage β ρ` is disjoint from `close3A_stageZeroV1 G.stage`!
    have hSt_disj_z1 : Disjoint (G.stage.subStage hβ200 hρ0 hρ32).toThickened.thickening
        (close3A_stageZeroV1 G.stage) := by
      rw [Set.disjoint_left]; intro y hySub hyZ
      rw [(G.stage.subStage hβ200 hρ0 hρ32).thickening_eq] at hySub
      rcases hySub with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hyTsub
      · let v' : ClosedD2 := ⟨normalStripBlendMap β ρ p.1.1 p.2.1,
          mem_closedBall_zero_iff.mpr (normalStripBlendMap_maps_closedD2 hβ16 hρ0 hρ32 (mem_closedBall_zero_iff.mp p.2.2))⟩
        have hv'_ne : v'.1 1 ≠ 0 := fplus_normalStripBlend_y_ne_zero hβabs0 hβ16 hρ0 hρ (mem_closedBall_zero_iff.mp p.2.2)
        have hEq_b : (G.stage.subStage hβ200 hρ0 hρ32).baseMap (handleToEuc4 p) = G.stage.baseMap (handleToEuc4 (p.1, v')) := by
          simp [SmoothModelSurfaceStage4D.subStage, baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v']
        rw [hEq_b] at hyZ
        rcases hyZ with ⟨_, ⟨q, ⟨hq_pb, hq1⟩, rfl⟩, hEq⟩ | hTZ
        · have hInj := isEmbedding_handleToEuc4.injective
            (G.stage.injOn_base ⟨(p.1, v'), hp, rfl⟩ ⟨q, hq_pb, rfl⟩ hEq.symm)
          exact hv'_ne ((congrArg (fun r : StandardHandle => (r.2 : Euc2) 1) hInj).trans hq1)
        · rcases mem_iUnion.mp hTZ with ⟨l, z0, ⟨hz0_tor, hz0_v1⟩, hEq⟩
          have hmem : G.stage.baseMap (handleToEuc4 (p.1, v')) ∈
              (G.stage.baseMap '' (handleToEuc4 '' puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos)) ∩
              (G.stage.torusMap l '' modelPuncturedTorus4D) :=
            ⟨⟨handleToEuc4 (p.1, v'), ⟨(p.1, v'), hp, rfl⟩, rfl⟩, ⟨z0, hz0_tor, hEq⟩⟩
          rw [G.stage.base_inter_torus l] at hmem
          rcases hmem with ⟨_, ⟨r, hr, rfl⟩, hEqr⟩
          have hr_eq := isEmbedding_handleToEuc4.injective
            (G.stage.injOn_base ⟨(p.1, v'), hp, rfl⟩ ⟨r, punctureSeam_subset_puncturedDiscBase G.stage.genus_pos l hr, rfl⟩ hEqr.symm)
          obtain ⟨θ, φ, hpunc, hseam⟩ := close3A_seam_torus_eq G.stage l hr
          have htor_eq := G.stage.injOn_torus l hz0_tor
            ⟨((θ, φ), r.2), ⟨hpunc, trivial⟩, rfl⟩ (hEq.trans (hEqr.symm.trans hseam))
          have hinv := (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
            (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp r.2.2)).2.2
          have hr1 : (r.2 : Euc2) 1 = 0 := by
            have := congrArg (fun w : Euc4 => (torusThickInvV w) 1) htor_eq
            rw [hz0_v1, hinv] at this; exact this.symm
          exact hv'_ne ((congrArg (fun w : StandardHandle => (w.2 : Euc2) 1) hr_eq).trans hr1)
      · rcases mem_iUnion.mp hyTsub with ⟨l, z, hz, rfl⟩
        rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpunc, -⟩, rfl⟩
        have hts_eq := torusStripMap_on_thick (α := β) (ρ := ρ)
          (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
        have hts_mem : torusStripMap β ρ (torusThickMap θ.1 φ.1 v.1) ∈ modelPuncturedTorus4D :=
          torusStripMap_maps_modelPuncturedTorus4D hβ16 hρ0 hρ32
            ⟨_, ⟨((θ, φ), v), ⟨hpunc, trivial⟩, rfl⟩, rfl⟩
        have hts_v1 : (torusThickInvV (torusStripMap β ρ (torusThickMap θ.1 φ.1 v.1))) 1 ≠ 0 := by
          rw [hts_eq, (torusThickInv_leftInverse
            (by rw [norm_circlePinchMap, mem_sphere_zero_iff_norm.mp θ.2])
            (by rw [norm_circlePinchMap, mem_sphere_zero_iff_norm.mp φ.2])
            (normalStripMap_maps_closedD2 hβ16 hρ0 hρ32 (mem_closedBall_zero_iff.mp v.2))).2.2]
          exact fplus_normalStrip_y_ne_zero hβabs0 hβ16 hρ0 hρ (mem_closedBall_zero_iff.mp v.2)
        change G.stage.torusMap l (torusStripMap β ρ (torusThickMap θ.1 φ.1 v.1)) ∈ _ at hyZ
        rcases hyZ with ⟨_, ⟨q, ⟨hq_pb, hq1⟩, rfl⟩, hEq⟩ | hTZ
        · have hmem : G.stage.torusMap l (torusStripMap β ρ (torusThickMap θ.1 φ.1 v.1)) ∈
              (G.stage.baseMap '' (handleToEuc4 '' puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos)) ∩
              (G.stage.torusMap l '' modelPuncturedTorus4D) :=
            ⟨⟨handleToEuc4 q, ⟨q, hq_pb, rfl⟩, hEq⟩, ⟨_, hts_mem, rfl⟩⟩
          rw [G.stage.base_inter_torus l] at hmem
          rcases hmem with ⟨_, ⟨r, hr, rfl⟩, hEqr⟩
          have hr_eq := isEmbedding_handleToEuc4.injective
            (G.stage.injOn_base ⟨q, hq_pb, rfl⟩ ⟨r, punctureSeam_subset_puncturedDiscBase G.stage.genus_pos l hr, rfl⟩ (hEq.trans hEqr.symm))
          obtain ⟨θ', φ', hpunc', hseam⟩ := close3A_seam_torus_eq G.stage l hr
          have htor_eq := G.stage.injOn_torus l hts_mem
            ⟨((θ', φ'), r.2), ⟨hpunc', trivial⟩, rfl⟩ (hEqr.symm.trans hseam)
          have hinv := (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ'.2)
            (mem_sphere_zero_iff_norm.mp φ'.2) (mem_closedBall_zero_iff.mp r.2.2)).2.2
          have hr1 : (r.2 : Euc2) 1 = 0 := (congrArg (fun w : StandardHandle => (w.2 : Euc2) 1) hr_eq.symm).trans hq1
          exact hts_v1 (by rw [htor_eq, hinv, hr1])
        · rcases mem_iUnion.mp hTZ with ⟨l', z0, ⟨hz0_tor, hz0_v1⟩, hEq⟩
          have hll' : l = l' := by
            by_contra hne
            exact Set.disjoint_left.mp (G.stage.torus_pw_disjoint hne) ⟨_, hts_mem, rfl⟩ ⟨z0, hz0_tor, hEq⟩
          subst hll'
          have htor_eq := G.stage.injOn_torus l hts_mem hz0_tor hEq.symm
          exact hts_v1 (by rw [htor_eq]; exact hz0_v1)
    -- (2) `G.stage.subStage β ρ` is disjoint from every child's `close3A_gropeZeroV1Full`!
    have hSt_disj_child : ∀ (x : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus),
        Disjoint (G.stage.subStage hβ200 hρ0 hρ32).toThickened.thickening
          (Sum.elim (fun l => close3A_gropeZeroV1Full (G.childA l))
            (fun l => close3A_gropeZeroV1Full (G.childB l)) x) := by
      intro x; rw [Set.disjoint_left]; intro y hySub hyC
      have hySt : y ∈ G.stage.toThickened.thickening :=
        G.stage.subStage_thickening_subset hβ200 hρ0 hρ32 hySub
      have hy_in_z1 : y ∈ close3A_stageZeroV1 G.stage := by
        cases d with
        | zero => cases x <;> exact hyC.elim
        | succ d' =>
          cases x with
          | inl l =>
            have hyb : y ∈ Set.range (G.stage.toThickened.basisA l).map :=
              G.childA_inter_stage l ▸ ⟨close3A_gropeZeroV1Full_subset_body _ hyC, hySt⟩
            obtain ⟨q_b, hqb1, rfl⟩ := close3A_gropeZeroV1Full_inter_bdy (G.childA l) hyC hyb
            right; refine mem_iUnion.mpr ⟨l, torusBasisAMap q_b, ⟨(close3A_torusBasisA_props q_b).1, ?_⟩,
              (G.stage.basisA_eq l q_b).symm⟩
            rw [(close3A_torusBasisA_props q_b).2, hqb1, mul_zero, Real.sin_zero]
          | inr l =>
            have hyb : y ∈ Set.range (G.stage.toThickened.basisB l).map :=
              G.childB_inter_stage l ▸ ⟨close3A_gropeZeroV1Full_subset_body _ hyC, hySt⟩
            obtain ⟨q_b, hqb1, rfl⟩ := close3A_gropeZeroV1Full_inter_bdy (G.childB l) hyC hyb
            right; refine mem_iUnion.mpr ⟨l, torusBasisBMap q_b, ⟨(close3A_torusBasisB_props q_b).1, ?_⟩,
              (G.stage.basisB_eq l q_b).symm⟩
            rw [(close3A_torusBasisB_props q_b).2, hqb1, mul_zero, Real.sin_zero, neg_zero]
      exact Set.disjoint_left.mp hSt_disj_z1 hySub hy_in_z1
    -- (3) Child `subGrope`s avoid `close3A_gropeZeroV1Full G`!
    have hsplit : ∀ {b' : FramedDiskBoundary M K} (H : SmoothModelGrope4D b' d)
        {γ : ℝ} (hγ : |γ| ≤ gropeShiftBound d),
        SmoothModelGrope4D.carrier (SmoothModelGrope4D.subGrope H hγ hρ0 hρ32).1 ⊆
          SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope H hγ hρ0 hρ32).1 ∪
          SmoothModelGrope4D.openCapsCarrier H := by
      cases d with
      | zero =>
        intro b' H γ hγ y hy
        rcases hy with hyB | hyC
        · exact Or.inl hyB
        · rcases hyC with ⟨p, rfl⟩
          by_cases hp : (p.1 : Euc2) ∈ OpenD2
          · exact Or.inr ((SmoothModelGrope4D.subGrope H hγ hρ0 hρ32).2.2.2.1 ⟨p, hp, rfl⟩)
          · have h1 : ‖(p.1 : Euc2)‖ = 1 :=
              le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun h => hp (mem_ball_zero_iff.mpr h))
            let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
            exact Or.inl ⟨q, ((SmoothModelGrope4D.subGrope H hγ hρ0 hρ32).1.disc.agrees_boundary q).symm⟩
      | succ d' =>
        intro b' H γ hγ y hy
        rcases hy with hyB | hyC
        · exact Or.inl hyB
        · rcases close3A_capsCarrier_sub_open_union_body_sdiff_bdy
            (SmoothModelGrope4D.subGrope H hγ hρ0 hρ32).1 hyC with hO | hBs
          · exact Or.inr ((SmoothModelGrope4D.subGrope H hγ hρ0 hρ32).2.2.2.1 hO)
          · exact Or.inl hBs.1
    have hCh_disj_st : ∀ (l : Fin G.stage.toThickened.genus) (side : Bool),
        Disjoint
          (if side then SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (G.childB l) hβB_le hρ0 hρ32).1
           else SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (G.childA l) harc.2.1 hρ0 hρ32).1)
          (close3A_stageZeroV1 G.stage) := by
      intro l side; rw [Set.disjoint_left]; intro y hyB hyS
      have hySt : y ∈ G.stage.toThickened.thickening := close3A_stageZeroV1_subset_thick G.stage hyS
      cases side
      · have h1 : y ∈ Set.range (G.stage.toThickened.basisA l).map :=
          G.childA_inter_stage l ▸ ⟨(SmoothModelGrope4D.subGrope (G.childA l) harc.2.1 hρ0 hρ32).2.1 hyB, hySt⟩
        have h2 : y ∈ SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (G.childA l) harc.2.1 hρ0 hρ32).1 ∩
            Set.range (G.stage.toThickened.basisA l).map := ⟨hyB, h1⟩
        rw [(SmoothModelGrope4D.subGrope (G.childA l) harc.2.1 hρ0 hρ32).2.2.2.2] at h2
        exact Set.disjoint_left.mp
          (close3A_subDisc_basis_disj_stageZeroV1 G.stage l false hβA0
            ((harc.2.1.trans (gropeShiftBound_le_200 d)).trans (by norm_num)) hρ0 harc.2.2) h2 hyS
      · have h1 : y ∈ Set.range (G.stage.toThickened.basisB l).map :=
          G.childB_inter_stage l ▸ ⟨(SmoothModelGrope4D.subGrope (G.childB l) hβB_le hρ0 hρ32).2.1 hyB, hySt⟩
        have h2 : y ∈ SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (G.childB l) hβB_le hρ0 hρ32).1 ∩
            Set.range (G.stage.toThickened.basisB l).map := ⟨hyB, h1⟩
        rw [(SmoothModelGrope4D.subGrope (G.childB l) hβB_le hρ0 hρ32).2.2.2.2] at h2
        exact Set.disjoint_left.mp
          (close3A_subDisc_basis_disj_stageZeroV1 G.stage l true hβB0
            ((hβB_le.trans (gropeShiftBound_le_200 d)).trans (by norm_num)) hρ0 hρB) h2 hyS
    have hCh_disj_all : ∀ (x : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus),
        Disjoint
          (match x with
           | Sum.inl l => SmoothModelGrope4D.carrier (SmoothModelGrope4D.subGrope (G.childA l) harc.2.1 hρ0 hρ32).1
           | Sum.inr l => SmoothModelGrope4D.carrier (SmoothModelGrope4D.subGrope (G.childB l) hβB_le hρ0 hρ32).1)
          (close3A_gropeZeroV1Full G) := by
      intro x
      cases x with
      | inl l =>
        have hO := (G.child_openCaps_disj_body (Sum.inl l)).mono_right (close3A_gropeZeroV1Full_subset_body G)
        have hIH := close3A_subGrope_disj_zeroV1Full (G.childA l) hβA0 harc.2.1 hρ0 harc.2.2
        refine Disjoint.mono_left (hsplit (G.childA l) harc.2.1) (Disjoint.union_left ?_ hO)
        refine Disjoint.union_right (Disjoint.union_right (hCh_disj_st l false)
          (disjoint_iUnion_right.mpr fun l' => ?_)) (disjoint_iUnion_right.mpr fun l' => ?_)
        · by_cases hl : l = l'
          · subst hl; exact hIH.mono_left subset_union_left
          · exact (G.child_body_pw (show (Sum.inl l : Fin _ ⊕ Fin _) ≠ Sum.inl l' from fun h => hl (Sum.inl.inj h))).mono
              (SmoothModelGrope4D.subGrope (G.childA l) harc.2.1 hρ0 hρ32).2.1 (close3A_gropeZeroV1Full_subset_body _)
        · exact (G.child_body_pw (show (Sum.inl l : Fin _ ⊕ Fin _) ≠ Sum.inr l' from Sum.inl_ne_inr)).mono
            (SmoothModelGrope4D.subGrope (G.childA l) harc.2.1 hρ0 hρ32).2.1 (close3A_gropeZeroV1Full_subset_body _)
      | inr l =>
        have hO := (G.child_openCaps_disj_body (Sum.inr l)).mono_right (close3A_gropeZeroV1Full_subset_body G)
        have hIH := close3A_subGrope_disj_zeroV1Full (G.childB l) hβB0 hβB_le hρ0 hρB
        refine Disjoint.mono_left (hsplit (G.childB l) hβB_le) (Disjoint.union_left ?_ hO)
        refine Disjoint.union_right (Disjoint.union_right (hCh_disj_st l true)
          (disjoint_iUnion_right.mpr fun l' => ?_)) (disjoint_iUnion_right.mpr fun l' => ?_)
        · exact (G.child_body_pw (show (Sum.inr l : Fin _ ⊕ Fin _) ≠ Sum.inl l' from Sum.inr_ne_inl)).mono
            (SmoothModelGrope4D.subGrope (G.childB l) hβB_le hρ0 hρ32).2.1 (close3A_gropeZeroV1Full_subset_body _)
        · by_cases hl : l = l'
          · subst hl; exact hIH.mono_left subset_union_left
          · exact (G.child_body_pw (show (Sum.inr l : Fin _ ⊕ Fin _) ≠ Sum.inr l' from fun h => hl (Sum.inr.inj h))).mono
              (SmoothModelGrope4D.subGrope (G.childB l) hβB_le hρ0 hρ32).2.1 (close3A_gropeZeroV1Full_subset_body _)
    refine Disjoint.mono_left hsub_carrier (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_)
    · exact Disjoint.union_right (Disjoint.union_right hSt_disj_z1
        (disjoint_iUnion_right.mpr fun l => hSt_disj_child (Sum.inl l)))
        (disjoint_iUnion_right.mpr fun l => hSt_disj_child (Sum.inr l))
    · exact disjoint_iUnion_left.mpr fun l => hCh_disj_all (Sum.inl l)
    · exact disjoint_iUnion_left.mpr fun l => hCh_disj_all (Sum.inr l)

set_option maxHeartbeats 2400000 in
/-- Full `subGropeRot` avoidance of `close3A_gropeZeroV1Slice G_A`! -/
theorem close3A_gropeZeroV1Slice_disj_subGropeRot
    {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (G_A : SmoothModelGrope4D b (a + 1))
    {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
    {β ρ : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound (a + 1))
    (hρ0 : 0 < ρ) (hρ : ρ ≤ |Real.sin β| / 8) :
    have hρ32 : ρ ≤ 1 / 32 :=
      fplus_rho_le_32 ((hβ.trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)) (by linarith [abs_nonneg (Real.sin β)])
    Disjoint (SmoothModelGrope4D.carrier ((G_A.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρ0 hρ32).1)
      (close3A_gropeZeroV1Slice G_A) := by
  have hβ200 : |β| ≤ 1 / 200 := hβ.trans (gropeShiftBound_le_200 (a + 1))
  have hβ16 : |β| ≤ 1 / 16 := hβ200.trans (by norm_num)
  have hβabs0 : 0 < |β| := abs_pos.mpr hβ0
  have hρ4 : ρ ≤ |Real.sin β| / 4 := by linarith [abs_nonneg (Real.sin β)]
  have hρ32 : ρ ≤ 1 / 32 := fplus_rho_le_32 hβ16 hρ4
  have harc := fplus_arcsin_eight_shift hβabs0 hβ hρ4
  have hβA0 : Real.arcsin (8 * β) ≠ 0 := abs_pos.mp harc.1
  have hβB0 : -Real.arcsin (8 * β) ≠ 0 := neg_ne_zero.mpr hβA0
  have hβB_le : |-Real.arcsin (8 * β)| ≤ gropeShiftBound a := by rw [abs_neg]; exact harc.2.1
  have hρB : ρ ≤ |Real.sin (-Real.arcsin (8 * β))| / 4 := by rw [Real.sin_neg, abs_neg]; exact harc.2.2
  have hSub := close3A_shrinkOuterCollar_subGropeRot_carrier G_A hc0 hc hβ hρ0 hρ32
  have hCut := close3A_shrinkOuterCollar_stage_props G_A hc0 hc
  let G_cut := (G_A.shrinkOuterCollar hc0 hc).1
  -- (1) Top `rotNegPiDivTwo.subStage` avoids `G_A.stage.coreSurface ∪ ⋃ l, torusZeroV1`!
  have hSt_disj_slice : Disjoint (G_cut.stage.rotNegPiDivTwo.subStage hβ200 hρ0 hρ32).toThickened.thickening
      (G_A.stage.toThickened.coreSurface ∪
        ⋃ l : Fin G_A.stage.toThickened.genus, G_A.stage.torusMap l '' close3A_torusZeroV1) := by
    rw [Set.disjoint_left]; intro y hySub hyS
    rw [(G_cut.stage.rotNegPiDivTwo.subStage hβ200 hρ0 hρ32).thickening_eq] at hySub
    rcases hySub with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hyTsub
    · let v' : ClosedD2 := ⟨normalStripBlendMap β ρ p.1.1 p.2.1,
        mem_closedBall_zero_iff.mpr (normalStripBlendMap_maps_closedD2 hβ16 hρ0 hρ32 (mem_closedBall_zero_iff.mp p.2.2))⟩
      have hv'1 : v'.1 1 ≠ 0 := fplus_normalStripBlend_y_ne_zero hβabs0 hβ16 hρ0 hρ4 (mem_closedBall_zero_iff.mp p.2.2)
      let t_rot : ℝ := Real.smoothTransition (16 * (‖(p.1 : Euc2)‖ ^ 2 - 9 / 16))
      let v_rot : ClosedD2 := ⟨rotAngle2D (-(Real.pi / 2) * t_rot) v'.1,
        mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D]; exact mem_closedBall_zero_iff.mp v'.2)⟩
      have hvrot_ne : v_rot.1 ≠ 0 := fun h0 => hv'1 (by
        have hnv : ‖v'.1‖ = 0 := by
          have := congrArg (fun w : Euc2 => ‖w‖) h0
          simpa [v_rot, norm_rotAngle2D] using this
        rw [norm_eq_zero.mp hnv]; simp)
      have hbase_eq : (G_cut.stage.rotNegPiDivTwo.subStage hβ200 hρ0 hρ32).baseMap (handleToEuc4 p) =
          G_cut.stage.baseMap (handleToEuc4 (p.1, v_rot)) := by
        simp [SmoothModelSurfaceStage4D.subStage, SmoothModelSurfaceStage4D.rotNegPiDivTwo,
          baseStripMap4D, collarRotMap, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v', v_rot, t_rot]
      obtain ⟨q, hq_pb, hq2, hqEq⟩ := hCut.1 (p.1, v_rot) hp
      have hq_ne : (q.2 : Euc2) ≠ 0 := by rw [hq2]; exact hvrot_ne
      rw [hbase_eq, hqEq] at hyS
      rcases hyS with hCore | hTZ
      · rw [G_A.stage.coreSurface_eq] at hCore
        rcases hCore with ⟨_, ⟨r, ⟨hr_pb, hr0⟩, rfl⟩, hEq⟩ | hTC
        · have hqr := isEmbedding_handleToEuc4.injective
            (G_A.stage.injOn_base ⟨q, hq_pb, rfl⟩ ⟨r, hr_pb, rfl⟩ hEq.symm)
          exact hq_ne ((congrArg (fun w : StandardHandle => (w.2 : Euc2)) hqr).trans hr0)
        · rcases mem_iUnion.mp hTC with ⟨l, _, ⟨⟨θ, φ⟩, hpunc, rfl⟩, hEq⟩
          have hmem : G_A.stage.baseMap (handleToEuc4 q) ∈
              (G_A.stage.baseMap '' (handleToEuc4 '' puncturedDiscBase G_A.stage.toThickened.genus G_A.stage.genus_pos)) ∩
              (G_A.stage.torusMap l '' modelPuncturedTorus4D) :=
            ⟨⟨handleToEuc4 q, ⟨q, hq_pb, rfl⟩, rfl⟩,
              ⟨_, ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hpunc, trivial⟩, rfl⟩, hEq⟩⟩
          rw [G_A.stage.base_inter_torus l] at hmem
          rcases hmem with ⟨_, ⟨r, hr, rfl⟩, hEqr⟩
          have hqr := isEmbedding_handleToEuc4.injective
            (G_A.stage.injOn_base ⟨q, hq_pb, rfl⟩ ⟨r, punctureSeam_subset_puncturedDiscBase G_A.stage.genus_pos l hr, rfl⟩ hEqr.symm)
          obtain ⟨θ', φ', hpunc', hseam⟩ := close3A_seam_torus_eq G_A.stage l hr
          have htor_eq := G_A.stage.injOn_torus l
            ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hpunc, trivial⟩, rfl⟩
            ⟨((θ', φ'), r.2), ⟨hpunc', trivial⟩, rfl⟩ (hEq.trans (hEqr.symm.trans hseam))
          have hv0 := (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
            (mem_sphere_zero_iff_norm.mp φ.2) (by rw [norm_zero]; exact zero_le_one)).2.2
          have hinv' := (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ'.2)
            (mem_sphere_zero_iff_norm.mp φ'.2) (mem_closedBall_zero_iff.mp r.2.2)).2.2
          have h0 : (r.2 : Euc2) = 0 := by dsimp only at htor_eq; rw [← hinv', ← htor_eq, hv0]
          exact hq_ne ((congrArg (fun w : StandardHandle => (w.2 : Euc2)) hqr).trans h0)
      · rcases mem_iUnion.mp hTZ with ⟨l, z0, ⟨hz0_tor, hz0_v1⟩, hEq⟩
        have hmem : G_A.stage.baseMap (handleToEuc4 q) ∈
            (G_A.stage.baseMap '' (handleToEuc4 '' puncturedDiscBase G_A.stage.toThickened.genus G_A.stage.genus_pos)) ∩
            (G_A.stage.torusMap l '' modelPuncturedTorus4D) :=
          ⟨⟨handleToEuc4 q, ⟨q, hq_pb, rfl⟩, rfl⟩, ⟨z0, hz0_tor, hEq⟩⟩
        rw [G_A.stage.base_inter_torus l] at hmem
        rcases hmem with ⟨_, ⟨r, hr, rfl⟩, hEqr⟩
        have hqr := isEmbedding_handleToEuc4.injective
          (G_A.stage.injOn_base ⟨q, hq_pb, rfl⟩ ⟨r, punctureSeam_subset_puncturedDiscBase G_A.stage.genus_pos l hr, rfl⟩ hEqr.symm)
        obtain ⟨θ', φ', hpunc', hseam⟩ := close3A_seam_torus_eq G_A.stage l hr
        have htor_eq := G_A.stage.injOn_torus l hz0_tor
          ⟨((θ', φ'), r.2), ⟨hpunc', trivial⟩, rfl⟩ (hEq.trans (hEqr.symm.trans hseam))
        have hinv' := (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ'.2)
          (mem_sphere_zero_iff_norm.mp φ'.2) (mem_closedBall_zero_iff.mp r.2.2)).2.2
        have hr_v1 : (r.2 : Euc2) 1 = 0 := by
          have := congrArg (fun w : Euc4 => (torusThickInvV w) 1) htor_eq
          rw [hz0_v1, hinv'] at this; exact this.symm
        have hq_lt : ‖(q.1 : Euc2)‖ < 1 / 4 := by
          rw [congrArg (fun w : StandardHandle => (w.1 : Euc2)) hqr]
          exact punctureBall_norm_lt_quarter G_A.stage.genus_pos l (le_of_eq hr)
        have hp_le_half : ‖(p.1 : Euc2)‖ ≤ 1 / 2 := by
          by_contra hgt; push Not at hgt
          have hcs := (G_A.shrinkOuterCollar hc0 hc).2.2.2.2 (p.1, v_rot) hp
          have hq_norm : ‖(q.1 : Euc2)‖ = collarShrink1D c ‖(p.1 : Euc2)‖ := by
            have hq_cs : G_A.stage.baseMap (handleToEuc4 q) = G_A.stage.baseMap (collarShrink4D c (handleToEuc4 (p.1, v_rot))) :=
              hqEq.symm.trans hcs
            have hnf : ‖(euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 (p.1, v_rot)))).1‖ = collarShrink1D c ‖(p.1 : Euc2)‖ := by
              rw [collarShrink4D_norm_fst hc0.le hc, euc4ToEuc2Prod_handleToEuc4]
            have hle1 : collarShrink1D c ‖(p.1 : Euc2)‖ ≤ 1 - c := by
              rw [← collarShrink1D_one c]
              exact (strictMono_collarShrink1D hc0.le hc).monotone (mem_closedBall_zero_iff.mp p.1.2)
            let q' : StandardHandle :=
              (⟨(euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 (p.1, v_rot)))).1, mem_closedBall_zero_iff.mpr (by linarith)⟩, v_rot)
            have hq'_eq : handleToEuc4 q' = collarShrink4D c (handleToEuc4 (p.1, v_rot)) := by
              have hsnd : (v_rot : Euc2) = (euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 (p.1, v_rot)))).2 := by
                rw [collarShrink4D_snd, euc4ToEuc2Prod_handleToEuc4]
              change euc2ProdToEuc4 (_, (v_rot : Euc2)) = _
              rw [hsnd]; exact euc2ProdToEuc4_euc4ToEuc2Prod _
            have hq'_pb : q' ∈ puncturedDiscBase G_A.stage.toThickened.genus G_A.stage.genus_pos := fun j' => by
              by_contra hlt'; push Not at hlt'
              have hq1 := punctureBall_norm_lt_quarter G_A.stage.genus_pos j' hlt'.le
              change ‖(euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 (p.1, v_rot)))).1‖ < 1 / 4 at hq1
              rw [hnf] at hq1
              have hgt1 := strictMono_collarShrink1D hc0.le hc hgt
              rw [collarShrink1D_eq_self le_rfl] at hgt1; linarith
            have hqq' := isEmbedding_handleToEuc4.injective
              (G_A.stage.injOn_base ⟨q, hq_pb, rfl⟩ ⟨q', hq'_pb, rfl⟩ (hq_cs.trans (hq'_eq ▸ rfl)))
            rw [hqq']; exact hnf
          have hgt1 := strictMono_collarShrink1D hc0.le hc hgt
          rw [collarShrink1D_eq_self le_rfl] at hgt1; linarith
        have ht0 : t_rot = 0 := Real.smoothTransition.zero_of_nonpos (by
          have : ‖(p.1 : Euc2)‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [norm_nonneg (p.1 : Euc2)]
          linarith)
        have hvrot_eq : v_rot.1 = v'.1 := by dsimp only [v_rot]; rw [ht0, mul_zero, rotAngle2D_zero]
        have hq_v1 : (q.2 : Euc2) 1 = v'.1 1 := by rw [hq2, hvrot_eq]
        rw [congrArg (fun w : StandardHandle => (w.2 : Euc2) 1) hqr, hr_v1] at hq_v1
        exact hv'1 hq_v1.symm
    · rcases mem_iUnion.mp hyTsub with ⟨l, z, hz, rfl⟩
      rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpunc, -⟩, rfl⟩
      have hts_eq := torusStripMap_on_thick (α := β) (ρ := ρ)
        (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
      have hts_mem : torusStripMap β ρ (torusThickMap θ.1 φ.1 v.1) ∈ modelPuncturedTorus4D :=
        torusStripMap_maps_modelPuncturedTorus4D hβ16 hρ0 hρ32
          ⟨_, ⟨((θ, φ), v), ⟨hpunc, trivial⟩, rfl⟩, rfl⟩
      have hts_v1 : (torusThickInvV (torusStripMap β ρ (torusThickMap θ.1 φ.1 v.1))) 1 ≠ 0 := by
        rw [hts_eq, (torusThickInv_leftInverse
          (by rw [norm_circlePinchMap, mem_sphere_zero_iff_norm.mp θ.2])
          (by rw [norm_circlePinchMap, mem_sphere_zero_iff_norm.mp φ.2])
          (normalStripMap_maps_closedD2 hβ16 hρ0 hρ32 (mem_closedBall_zero_iff.mp v.2))).2.2]
        exact fplus_normalStrip_y_ne_zero hβabs0 hβ16 hρ0 hρ4 (mem_closedBall_zero_iff.mp v.2)
      have hT_eq : (G_cut.stage.rotNegPiDivTwo.subStage hβ200 hρ0 hρ32).torusMap l (torusThickMap θ.1 φ.1 v.1) =
          G_A.stage.torusMap l (torusStripMap β ρ (torusThickMap θ.1 φ.1 v.1)) := hCut.2.1 l _
      rw [hT_eq] at hyS
      rcases hyS with hCore | hTZ
      · rw [G_A.stage.coreSurface_eq] at hCore
        rcases hCore with ⟨_, ⟨r, ⟨hr_pb, hr0⟩, rfl⟩, hEq⟩ | hTC
        · have hmem : G_A.stage.torusMap l (torusStripMap β ρ (torusThickMap θ.1 φ.1 v.1)) ∈
              (G_A.stage.baseMap '' (handleToEuc4 '' puncturedDiscBase G_A.stage.toThickened.genus G_A.stage.genus_pos)) ∩
              (G_A.stage.torusMap l '' modelPuncturedTorus4D) :=
            ⟨⟨handleToEuc4 r, ⟨r, hr_pb, rfl⟩, hEq⟩, ⟨_, hts_mem, rfl⟩⟩
          rw [G_A.stage.base_inter_torus l] at hmem
          rcases hmem with ⟨_, ⟨r', hr', rfl⟩, hEqr⟩
          have hr_eq := isEmbedding_handleToEuc4.injective
            (G_A.stage.injOn_base ⟨r, hr_pb, rfl⟩ ⟨r', punctureSeam_subset_puncturedDiscBase G_A.stage.genus_pos l hr', rfl⟩ (hEq.trans hEqr.symm))
          obtain ⟨θ', φ', hpunc', hseam⟩ := close3A_seam_torus_eq G_A.stage l hr'
          have htor_eq := G_A.stage.injOn_torus l hts_mem
            ⟨((θ', φ'), r'.2), ⟨hpunc', trivial⟩, rfl⟩ (hEqr.symm.trans hseam)
          have hinv' := (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ'.2)
            (mem_sphere_zero_iff_norm.mp φ'.2) (mem_closedBall_zero_iff.mp r'.2.2)).2.2
          have h0 : (r'.2 : Euc2) = 0 := (congrArg (fun p : StandardHandle => (p.2 : Euc2)) hr_eq.symm).trans hr0
          exact hts_v1 (by rw [htor_eq, hinv', h0]; simp)
        · rcases mem_iUnion.mp hTC with ⟨l', _, ⟨⟨θ', φ'⟩, hpunc', rfl⟩, hEq⟩
          have hll' : l = l' := by
            by_contra hne
            exact Set.disjoint_left.mp (G_A.stage.torus_pw_disjoint hne) ⟨_, hts_mem, rfl⟩
              ⟨_, ⟨((θ', φ'), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hpunc', trivial⟩, rfl⟩, hEq⟩
          subst hll'
          have htor_eq := G_A.stage.injOn_torus l hts_mem
            ⟨((θ', φ'), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hpunc', trivial⟩, rfl⟩ hEq.symm
          have hv0 := (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ'.2)
            (mem_sphere_zero_iff_norm.mp φ'.2) (by rw [norm_zero]; exact zero_le_one)).2.2
          exact hts_v1 (by rw [htor_eq, hv0]; simp)
      · rcases mem_iUnion.mp hTZ with ⟨l', z0, ⟨hz0_tor, hz0_v1⟩, hEq⟩
        have hll' : l = l' := by
          by_contra hne
          exact Set.disjoint_left.mp (G_A.stage.torus_pw_disjoint hne) ⟨_, hts_mem, rfl⟩ ⟨z0, hz0_tor, hEq⟩
        subst hll'
        have htor_eq := G_A.stage.injOn_torus l hts_mem hz0_tor hEq.symm
        exact hts_v1 (by rw [htor_eq]; exact hz0_v1)
  -- (2) Top `rotNegPiDivTwo.subStage` also avoids every child's `close3A_gropeZeroV1Full`!
  have hSt_disj_ch : ∀ (x : Fin G_A.stage.toThickened.genus ⊕ Fin G_A.stage.toThickened.genus),
      Disjoint (G_cut.stage.rotNegPiDivTwo.subStage hβ200 hρ0 hρ32).toThickened.thickening
        (Sum.elim (fun l => close3A_gropeZeroV1Full (G_A.childA l))
          (fun l => close3A_gropeZeroV1Full (G_A.childB l)) x) := by
    intro x; rw [Set.disjoint_left]; intro y hySub hyC
    have hySt : y ∈ G_A.stage.toThickened.thickening :=
      hCut.2.2 (G_cut.stage.rotNegPiDivTwo.subStage_thickening_subset hβ200 hρ0 hρ32 hySub)
    have hy_in_TZ : y ∈ ⋃ l : Fin G_A.stage.toThickened.genus, G_A.stage.torusMap l '' close3A_torusZeroV1 := by
      cases a with
      | zero => cases x <;> exact hyC.elim
      | succ d' =>
        cases x with
        | inl l =>
          have hyb : y ∈ Set.range (G_A.stage.toThickened.basisA l).map :=
            G_A.childA_inter_stage l ▸ ⟨close3A_gropeZeroV1Full_subset_body _ hyC, hySt⟩
          obtain ⟨q_b, hqb1, rfl⟩ := close3A_gropeZeroV1Full_inter_bdy (G_A.childA l) hyC hyb
          refine mem_iUnion.mpr ⟨l, torusBasisAMap q_b, ⟨(close3A_torusBasisA_props q_b).1, ?_⟩,
            (G_A.stage.basisA_eq l q_b).symm⟩
          rw [(close3A_torusBasisA_props q_b).2, hqb1, mul_zero, Real.sin_zero]
        | inr l =>
          have hyb : y ∈ Set.range (G_A.stage.toThickened.basisB l).map :=
            G_A.childB_inter_stage l ▸ ⟨close3A_gropeZeroV1Full_subset_body _ hyC, hySt⟩
          obtain ⟨q_b, hqb1, rfl⟩ := close3A_gropeZeroV1Full_inter_bdy (G_A.childB l) hyC hyb
          refine mem_iUnion.mpr ⟨l, torusBasisBMap q_b, ⟨(close3A_torusBasisB_props q_b).1, ?_⟩,
            (G_A.stage.basisB_eq l q_b).symm⟩
          rw [(close3A_torusBasisB_props q_b).2, hqb1, mul_zero, Real.sin_zero, neg_zero]
    exact Set.disjoint_left.mp hSt_disj_slice hySub (Or.inr hy_in_TZ)
  -- (3) Child `subGrope`s avoid BOTH `coreSurface ∪ torusZeroV1` AND all child `close3A_gropeZeroV1Full`!
  have hsplit : ∀ {b' : FramedDiskBoundary M K} (H : SmoothModelGrope4D b' a)
      {γ : ℝ} (hγ : |γ| ≤ gropeShiftBound a),
      SmoothModelGrope4D.carrier (SmoothModelGrope4D.subGrope H hγ hρ0 hρ32).1 ⊆
        SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope H hγ hρ0 hρ32).1 ∪
        SmoothModelGrope4D.openCapsCarrier H := by
    cases a with
    | zero =>
      intro b' H γ hγ y hy
      rcases hy with hyB | hyC
      · exact Or.inl hyB
      · rcases hyC with ⟨p, rfl⟩
        by_cases hp : (p.1 : Euc2) ∈ OpenD2
        · exact Or.inr ((SmoothModelGrope4D.subGrope H hγ hρ0 hρ32).2.2.2.1 ⟨p, hp, rfl⟩)
        · have h1 : ‖(p.1 : Euc2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun h => hp (mem_ball_zero_iff.mpr h))
          let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
          exact Or.inl ⟨q, ((SmoothModelGrope4D.subGrope H hγ hρ0 hρ32).1.disc.agrees_boundary q).symm⟩
    | succ d' =>
      intro b' H γ hγ y hy
      rcases hy with hyB | hyC
      · exact Or.inl hyB
      · rcases close3A_capsCarrier_sub_open_union_body_sdiff_bdy
          (SmoothModelGrope4D.subGrope H hγ hρ0 hρ32).1 hyC with hO | hBs
        · exact Or.inr ((SmoothModelGrope4D.subGrope H hγ hρ0 hρ32).2.2.2.1 hO)
        · exact Or.inl hBs.1
  have hcore_sub_z1 : G_A.stage.toThickened.coreSurface ∪
      (⋃ l : Fin G_A.stage.toThickened.genus, G_A.stage.torusMap l '' close3A_torusZeroV1) ⊆
      close3A_stageZeroV1 G_A.stage := by
    refine union_subset ?_ subset_union_right
    rw [G_A.stage.coreSurface_eq]
    refine union_subset ?_ ?_
    · rintro _ ⟨_, ⟨p, ⟨hp_pb, hp0⟩, rfl⟩, rfl⟩
      have h0 : (p.2 : Euc2) = 0 := hp0
      exact Or.inl ⟨_, ⟨p, ⟨hp_pb, by change (p.2 : Euc2) 1 = 0; rw [h0]; rfl⟩, rfl⟩, rfl⟩
    · refine (iUnion_mono fun l => ?_).trans subset_union_right
      rintro _ ⟨_, ⟨⟨θ, φ⟩, hpunc, rfl⟩, rfl⟩
      refine ⟨torusThickMap θ.1 φ.1 0, ⟨⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hpunc, trivial⟩, rfl⟩, ?_⟩, rfl⟩
      rw [(torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (by rw [norm_zero]; exact zero_le_one)).2.2]; simp
  have hCh_disj_st : ∀ (l : Fin G_A.stage.toThickened.genus) (side : Bool),
      Disjoint
        (if side then SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (G_A.childB l) hβB_le hρ0 hρ32).1
         else SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (G_A.childA l) harc.2.1 hρ0 hρ32).1)
        (G_A.stage.toThickened.coreSurface ∪
          ⋃ l' : Fin G_A.stage.toThickened.genus, G_A.stage.torusMap l' '' close3A_torusZeroV1) := by
    intro l side; refine Disjoint.mono_right hcore_sub_z1 ?_
    rw [Set.disjoint_left]; intro y hyB hyS
    have hySt : y ∈ G_A.stage.toThickened.thickening := close3A_stageZeroV1_subset_thick G_A.stage hyS
    cases side
    · have h1 : y ∈ Set.range (G_A.stage.toThickened.basisA l).map :=
        G_A.childA_inter_stage l ▸ ⟨(SmoothModelGrope4D.subGrope (G_A.childA l) harc.2.1 hρ0 hρ32).2.1 hyB, hySt⟩
      have h2 : y ∈ SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (G_A.childA l) harc.2.1 hρ0 hρ32).1 ∩
          Set.range (G_A.stage.toThickened.basisA l).map := ⟨hyB, h1⟩
      rw [(SmoothModelGrope4D.subGrope (G_A.childA l) harc.2.1 hρ0 hρ32).2.2.2.2] at h2
      exact Set.disjoint_left.mp
        (close3A_subDisc_basis_disj_stageZeroV1 G_A.stage l false hβA0
          ((harc.2.1.trans (gropeShiftBound_le_200 a)).trans (by norm_num)) hρ0 harc.2.2) h2 hyS
    · have h1 : y ∈ Set.range (G_A.stage.toThickened.basisB l).map :=
        G_A.childB_inter_stage l ▸ ⟨(SmoothModelGrope4D.subGrope (G_A.childB l) hβB_le hρ0 hρ32).2.1 hyB, hySt⟩
      have h2 : y ∈ SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (G_A.childB l) hβB_le hρ0 hρ32).1 ∩
          Set.range (G_A.stage.toThickened.basisB l).map := ⟨hyB, h1⟩
      rw [(SmoothModelGrope4D.subGrope (G_A.childB l) hβB_le hρ0 hρ32).2.2.2.2] at h2
      exact Set.disjoint_left.mp
        (close3A_subDisc_basis_disj_stageZeroV1 G_A.stage l true hβB0
          ((hβB_le.trans (gropeShiftBound_le_200 a)).trans (by norm_num)) hρ0 hρB) h2 hyS
  have hCh_disj_all : ∀ (x : Fin G_A.stage.toThickened.genus ⊕ Fin G_A.stage.toThickened.genus),
      Disjoint
        (match x with
         | Sum.inl l => SmoothModelGrope4D.carrier (SmoothModelGrope4D.subGrope (G_A.childA l) harc.2.1 hρ0 hρ32).1
         | Sum.inr l => SmoothModelGrope4D.carrier (SmoothModelGrope4D.subGrope (G_A.childB l) hβB_le hρ0 hρ32).1)
        (close3A_gropeZeroV1Slice G_A) := by
    intro x
    cases x with
    | inl l =>
      have hO := (G_A.child_openCaps_disj_body (Sum.inl l)).mono_right (close3A_gropeZeroV1Slice_subset_body G_A)
      have hIH := close3A_subGrope_disj_zeroV1Full (G_A.childA l) hβA0 harc.2.1 hρ0 harc.2.2
      refine Disjoint.mono_left (hsplit (G_A.childA l) harc.2.1) (Disjoint.union_left ?_ hO)
      refine Disjoint.union_right (hCh_disj_st l false)
        (Disjoint.union_right (disjoint_iUnion_right.mpr fun l' => ?_) (disjoint_iUnion_right.mpr fun l' => ?_))
      · by_cases hl : l = l'
        · subst hl; exact hIH.mono_left subset_union_left
        · exact (G_A.child_body_pw (show (Sum.inl l : Fin _ ⊕ Fin _) ≠ Sum.inl l' from fun h => hl (Sum.inl.inj h))).mono
            (SmoothModelGrope4D.subGrope (G_A.childA l) harc.2.1 hρ0 hρ32).2.1 (close3A_gropeZeroV1Full_subset_body _)
      · exact (G_A.child_body_pw (show (Sum.inl l : Fin _ ⊕ Fin _) ≠ Sum.inr l' from Sum.inl_ne_inr)).mono
          (SmoothModelGrope4D.subGrope (G_A.childA l) harc.2.1 hρ0 hρ32).2.1 (close3A_gropeZeroV1Full_subset_body _)
    | inr l =>
      have hO := (G_A.child_openCaps_disj_body (Sum.inr l)).mono_right (close3A_gropeZeroV1Slice_subset_body G_A)
      have hIH := close3A_subGrope_disj_zeroV1Full (G_A.childB l) hβB0 hβB_le hρ0 hρB
      refine Disjoint.mono_left (hsplit (G_A.childB l) hβB_le) (Disjoint.union_left ?_ hO)
      refine Disjoint.union_right (hCh_disj_st l true)
        (Disjoint.union_right (disjoint_iUnion_right.mpr fun l' => ?_) (disjoint_iUnion_right.mpr fun l' => ?_))
      · exact (G_A.child_body_pw (show (Sum.inr l : Fin _ ⊕ Fin _) ≠ Sum.inl l' from Sum.inr_ne_inl)).mono
          (SmoothModelGrope4D.subGrope (G_A.childB l) hβB_le hρ0 hρ32).2.1 (close3A_gropeZeroV1Full_subset_body _)
      · by_cases hl : l = l'
        · subst hl; exact hIH.mono_left subset_union_left
        · exact (G_A.child_body_pw (show (Sum.inr l : Fin _ ⊕ Fin _) ≠ Sum.inr l' from fun h => hl (Sum.inr.inj h))).mono
            (SmoothModelGrope4D.subGrope (G_A.childB l) hβB_le hρ0 hρ32).2.1 (close3A_gropeZeroV1Full_subset_body _)
  refine Disjoint.mono_left hSub (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_)
  · exact Disjoint.union_right hSt_disj_slice
      (Disjoint.union_right (disjoint_iUnion_right.mpr fun l => hSt_disj_ch (Sum.inl l))
        (disjoint_iUnion_right.mpr fun l => hSt_disj_ch (Sum.inr l)))
  · exact disjoint_iUnion_left.mpr fun l => hCh_disj_all (Sum.inl l)
  · exact disjoint_iUnion_left.mpr fun l => hCh_disj_all (Sum.inr l)

/-! ## Section 3 — Uniform Shrinking of `subGrope 0 ρ` into Any Open Neighborhood of `close3A_gropeZeroV1Full` -/

lemma close3A_subStage_zero_shrinks_to_zeroV1
    {K : Set M} {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b)
    {V : Set M} (hV_open : IsOpen V) (hZ_V : close3A_stageZeroV1 S ⊆ V) :
    ∃ (ρ₀ : ℝ) (_ : 0 < ρ₀) (hρ₀32 : ρ₀ ≤ 1 / 32),
      ∀ {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ ρ₀),
        (S.subStage (by norm_num : |(0 : ℝ)| ≤ 1 / 200) hρ0 (hρ.trans hρ₀32)).toThickened.thickening ⊆ V := by
  classical
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  -- 1. Base zero-`v₁` compactness:
  let K_b0 : Set Euc4 := handleToEuc4 '' (puncturedDiscBase g hg ∩ {p : StandardHandle | (p.2 : Euc2) 1 = 0})
  have hKb0_cpt : IsCompact K_b0 :=
    ((isCompact_puncturedDiscBase g hg).inter_right
      (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)) continuous_const)).image
      isEmbedding_handleToEuc4.continuous
  have hUb_open : IsOpen (S.baseOpenDom ∩ S.baseMap ⁻¹' V) :=
    S.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage S.isOpen_baseOpenDom hV_open
  have hKb_sub : K_b0 ⊆ S.baseOpenDom ∩ S.baseMap ⁻¹' V := by
    rintro _ ⟨p, ⟨hp, hp1⟩, rfl⟩
    exact ⟨S.base_subset_dom ⟨p, hp, rfl⟩, hZ_V (Or.inl ⟨_, ⟨p, ⟨hp, hp1⟩, rfl⟩, rfl⟩)⟩
  obtain ⟨r_b, hrb_pos, hrb_sub⟩ := hKb0_cpt.exists_thickening_subset_open hUb_open hKb_sub
  -- 2. Torus `close3A_torusZeroV1` compactness for every handle `l : Fin g`:
  have htor_ex : ∀ l : Fin g, ∃ r_t > 0,
      Metric.thickening r_t close3A_torusZeroV1 ⊆ S.torusOpenDom l ∩ (S.torusMap l) ⁻¹' V := fun l => by
    have hopen : IsOpen (S.torusOpenDom l ∩ (S.torusMap l) ⁻¹' V) :=
      (S.contMDiffOn_torusMap l).continuousOn.isOpen_inter_preimage (S.isOpen_torusOpenDom l) hV_open
    have hsub : close3A_torusZeroV1 ⊆ S.torusOpenDom l ∩ (S.torusMap l) ⁻¹' V := fun z hz =>
      ⟨S.torus_subset_dom l hz.1, hZ_V (Or.inr (mem_iUnion.mpr ⟨l, z, hz, rfl⟩))⟩
    exact close3A_torusZeroV1_compact.exists_thickening_subset_open hopen hsub
  choose r_t hrt_pos hrt_sub using htor_ex
  have : Nonempty (Fin g) := ⟨⟨0, by omega⟩⟩
  let r_tor : ℝ := (Finset.univ.image r_t).min' (Finset.Nonempty.image Finset.univ_nonempty r_t)
  have hrtor_pos : 0 < r_tor := by
    dsimp [r_tor]; rw [Finset.lt_min'_iff]; rintro _ hmem
    rcases Finset.mem_image.mp hmem with ⟨l, -, rfl⟩; exact hrt_pos l
  let ρ₀ : ℝ := min (1 / 32) (min (r_b / 4) (r_tor / 4))
  have hρ₀_pos : 0 < ρ₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hρ₀32 : ρ₀ ≤ 1 / 32 := min_le_left _ _
  refine ⟨ρ₀, hρ₀_pos, hρ₀32, fun {ρ} hρ0 hρ => ?_⟩
  have hρ32 : ρ ≤ 1 / 32 := hρ.trans hρ₀32
  have hρ_b : 2 * ρ < r_b := by have := hρ.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hρ_t : ∀ l : Fin g, 2 * ρ < r_t l := fun l => by
    have h1 : ρ ≤ r_tor / 4 := hρ.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : r_tor ≤ r_t l := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩)
    linarith [hrt_pos l]
  intro y hy
  rw [(S.subStage (by norm_num : |(0 : ℝ)| ≤ 1 / 200) hρ0 hρ32).thickening_eq] at hy
  rcases hy with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hyT
  · let v' : Euc2 := normalStripBlendMap 0 ρ p.1.1 p.2.1
    have hv'n : ‖v'‖ ≤ 1 :=
      normalStripBlendMap_maps_closedD2 (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hρ0 hρ32 (mem_closedBall_zero_iff.mp p.2.2)
    have hv'0 : |v' 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 0).trans hv'n
    have hv'1 : |v' 1| ≤ 2 * ρ := by
      have h := normalStripBlendMap_y_in_band (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hρ0 hρ32
        (u := p.1.1) (mem_closedBall_zero_iff.mp p.2.2)
      rwa [Real.sin_zero, sub_zero] at h
    let v0 : ClosedD2 := ⟨WithLp.toLp 2 ![v' 0, 0], mem_closedBall_zero_iff.mpr (by
      have hsq : ‖(WithLp.toLp 2 ![v' 0, 0] : Euc2)‖ ^ 2 = (v' 0) ^ 2 := by rw [euc2_norm_sq_expand]; simp
      have hab : (v' 0) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (v' 0)]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![v' 0, 0] : Euc2)])⟩
    let q0 : StandardHandle := (p.1, v0)
    have hq0_mem : handleToEuc4 q0 ∈ K_b0 := ⟨q0, ⟨hp, by simp [q0, v0]⟩, rfl⟩
    have hdist : dist (baseStripMap4D 0 ρ (handleToEuc4 p)) (handleToEuc4 q0) < r_b := by
      rw [dist_eq_norm]
      have hsub : baseStripMap4D 0 ρ (handleToEuc4 p) - handleToEuc4 q0 =
          euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, v' 1]) := by
        unfold baseStripMap4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        ext i; fin_cases i <;> simp [euc2ProdToEuc4, q0, v0, v']
      rw [hsub]
      have hnorm : ‖euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, v' 1])‖ = |v' 1| := by
        have hsq : ‖euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, v' 1])‖ ^ 2 = |v' 1| ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, v' 1])), abs_nonneg (v' 1)]
      rw [hnorm]; linarith
    exact (hrb_sub (Metric.mem_thickening_iff.mpr ⟨_, hq0_mem, hdist⟩)).2
  · rcases mem_iUnion.mp hyT with ⟨l, z, hz, rfl⟩
    rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpunc, -⟩, rfl⟩
    have hts_eq := torusStripMap_on_thick (α := 0) (ρ := ρ)
      (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
    let θ' := circlePinchMap (thetaPinchScale ρ v.1) θ.1
    let φ' := circlePinchMap (phiPinchScale ρ v.1) φ.1
    have hθ'1 : ‖θ'‖ = 1 := by rw [norm_circlePinchMap, mem_sphere_zero_iff_norm.mp θ.2]
    have hφ'1 : ‖φ'‖ = 1 := by rw [norm_circlePinchMap, mem_sphere_zero_iff_norm.mp φ.2]
    have hts_mem := torusStripMap_maps_modelPuncturedTorus4D (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hρ0 hρ32
      ⟨_, ⟨((θ, φ), v), ⟨hpunc, trivial⟩, rfl⟩, rfl⟩
    have hpunc' : (⟨θ', mem_sphere_zero_iff_norm.mpr hθ'1⟩, ⟨φ', mem_sphere_zero_iff_norm.mpr hφ'1⟩) ∈ torusPunctured2D := by
      rcases hts_mem with ⟨⟨⟨θ1, φ1⟩, v1⟩, ⟨hp1, -⟩, h1⟩
      have hinv1 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ1.2) (mem_sphere_zero_iff_norm.mp φ1.2)
        (mem_closedBall_zero_iff.mp v1.2)
      have hinv2 := torusThickInv_leftInverse hθ'1 hφ'1
        (normalStripMap_maps_closedD2 (α := 0) (by norm_num) hρ0 hρ32 (mem_closedBall_zero_iff.mp v.2))
      have hθe : θ1 = ⟨θ', mem_sphere_zero_iff_norm.mpr hθ'1⟩ :=
        Subtype.ext (hinv1.1.symm.trans ((congrArg torusThickInvTheta (h1.trans hts_eq)).trans hinv2.1))
      have hφe : φ1 = ⟨φ', mem_sphere_zero_iff_norm.mpr hφ'1⟩ :=
        Subtype.ext (hinv1.2.1.symm.trans ((congrArg torusThickInvPhi (h1.trans hts_eq)).trans hinv2.2.1))
      rwa [hθe, hφe] at hp1
    let v' : Euc2 := normalStripMap 0 ρ v.1
    have hv'n : ‖v'‖ ≤ 1 := normalStripMap_maps_closedD2 (by norm_num) hρ0 hρ32 (mem_closedBall_zero_iff.mp v.2)
    have hv'0 : |v' 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 0).trans hv'n
    have hv'1 : |v' 1| ≤ 2 * ρ := by
      have h := normalStripBlendMap_y_in_band (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hρ0 hρ32
        (u := 0) (mem_closedBall_zero_iff.mp v.2)
      rw [normalStripBlendMap_eq_strip (by simp), Real.sin_zero, sub_zero] at h
      exact h
    let v0 : ClosedD2 := ⟨WithLp.toLp 2 ![v' 0, 0], mem_closedBall_zero_iff.mpr (by
      have hsq : ‖(WithLp.toLp 2 ![v' 0, 0] : Euc2)‖ ^ 2 = (v' 0) ^ 2 := by rw [euc2_norm_sq_expand]; simp
      have hab : (v' 0) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (v' 0)]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![v' 0, 0] : Euc2)])⟩
    have hw0_mem : torusThickMap θ' φ' v0.1 ∈ close3A_torusZeroV1 := by
      refine ⟨⟨((⟨θ', mem_sphere_zero_iff_norm.mpr hθ'1⟩, ⟨φ', mem_sphere_zero_iff_norm.mpr hφ'1⟩), v0),
        ⟨hpunc', trivial⟩, rfl⟩, ?_⟩
      rw [(torusThickInv_leftInverse hθ'1 hφ'1 (mem_closedBall_zero_iff.mp v0.2)).2.2]; simp [v0]
    have hdist : dist (torusStripMap 0 ρ (torusThickMap θ.1 φ.1 v.1)) (torusThickMap θ' φ' v0.1) < r_t l := by
      rw [hts_eq, dist_eq_norm]
      have hsub : torusThickMap θ' φ' v' - torusThickMap θ' φ' v0.1 =
          euc2ProdToEuc4 (0, ((1 / 4 : ℝ) * v' 1) • φ') := by
        unfold torusThickMap
        ext i; fin_cases i <;> simp [euc2ProdToEuc4, v0] <;> ring
      rw [hsub]
      have hnorm : ‖euc2ProdToEuc4 (0, ((1 / 4 : ℝ) * v' 1) • φ')‖ = (1 / 4 : ℝ) * |v' 1| := by
        have hsq : ‖euc2ProdToEuc4 (0, ((1 / 4 : ℝ) * v' 1) • φ')‖ ^ 2 = ((1 / 4 : ℝ) * |v' 1|) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp only [euc2ProdToEuc4, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3,
            PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
          have hφ2 : φ' 0 ^ 2 + φ' 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hφ'1]; norm_num
          calc _ = ((1 / 4 : ℝ) * v' 1) ^ 2 * (φ' 0 ^ 2 + φ' 1 ^ 2) := by ring
            _ = ((1 / 4 : ℝ) * v' 1) ^ 2 := by rw [hφ2]; ring
            _ = ((1 / 4 : ℝ) * |v' 1|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
        nlinarith [norm_nonneg (euc2ProdToEuc4 (0, ((1 / 4 : ℝ) * v' 1) • φ')), abs_nonneg (v' 1)]
      rw [hnorm]; linarith [hρ_t l]
    exact (hrt_sub l (Metric.mem_thickening_iff.mpr ⟨_, hw0_mem, hdist⟩)).2

/-- Induction on height `h`: for ANY `G : SmoothModelGrope4D b (d + 1)` and open `V ⊇ close3A_gropeZeroV1Full G`,
there exists `ρ₀ ∈ (0, 1/32]` such that `(G.subGrope 0 ρ).1.bodyCarrier ⊆ V` for all `0 < ρ ≤ ρ₀`! -/
theorem close3A_subGrope_zero_shrinks_to_zeroV1 {K : Set M} :
    ∀ {d : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b (d + 1))
      {V : Set M}, IsOpen V → close3A_gropeZeroV1Full G ⊆ V →
      ∃ (ρ₀ : ℝ) (_ : 0 < ρ₀) (hρ₀32 : ρ₀ ≤ 1 / 32),
        ∀ {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ ρ₀),
          SmoothModelGrope4D.bodyCarrier
            (SmoothModelGrope4D.subGrope G (by rw [abs_zero]; exact close3A_gropeShiftBound_nonneg (d + 1))
              hρ0 (hρ.trans hρ₀32)).1 ⊆ V
  | 0, _, G, V, hVo, hCore => by
    obtain ⟨ρ₀, hρ0, hρ32, hsub⟩ :=
      close3A_subStage_zero_shrinks_to_zeroV1 G.stage hVo (hCore.trans' (subset_union_left.trans subset_union_left))
    refine ⟨ρ₀, hρ0, hρ32, fun {ρ} hρp hρle => ?_⟩
    have hEq := step1_height1_bodyCarrier_eq_thickening
      (SmoothModelGrope4D.subGrope G (by rw [abs_zero]; exact close3A_gropeShiftBound_nonneg 1) hρp (hρle.trans hρ32)).1
    rw [hEq]
    exact hsub hρp hρle
  | d + 1, _, G, V, hVo, hCore => by
    have h0gb : |(0 : ℝ)| ≤ gropeShiftBound (d + 1) := by rw [abs_zero]; exact close3A_gropeShiftBound_nonneg (d + 1)
    obtain ⟨ρ_st, hρst0, hρst32, hSt⟩ :=
      close3A_subStage_zero_shrinks_to_zeroV1 G.stage hVo (hCore.trans' (subset_union_left.trans subset_union_left))
    have hA_ex : ∀ l : Fin G.stage.toThickened.genus, ∃ (ρ_a : ℝ) (_ : 0 < ρ_a) (hρa32 : ρ_a ≤ 1 / 32),
        ∀ {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ ρ_a),
          SmoothModelGrope4D.bodyCarrier
            (SmoothModelGrope4D.subGrope (G.childA l) h0gb hρ0 (hρ.trans hρa32)).1 ⊆ V := fun l =>
      close3A_subGrope_zero_shrinks_to_zeroV1 (G.childA l) hVo
        (((subset_iUnion (fun r => close3A_gropeZeroV1Full (G.childA r)) l).trans
          (subset_union_right.trans subset_union_left)).trans hCore)
    have hB_ex : ∀ l : Fin G.stage.toThickened.genus, ∃ (ρ_b : ℝ) (_ : 0 < ρ_b) (hρb32 : ρ_b ≤ 1 / 32),
        ∀ {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ ρ_b),
          SmoothModelGrope4D.bodyCarrier
            (SmoothModelGrope4D.subGrope (G.childB l) h0gb hρ0 (hρ.trans hρb32)).1 ⊆ V := fun l =>
      close3A_subGrope_zero_shrinks_to_zeroV1 (G.childB l) hVo
        (((subset_iUnion (fun r => close3A_gropeZeroV1Full (G.childB r)) l).trans subset_union_right).trans hCore)
    choose ρ_a hρa0 _ hA_sub using hA_ex
    choose ρ_b hρb0 _ hB_sub using hB_ex
    have : Nonempty (Fin G.stage.toThickened.genus) := ⟨⟨0, G.stage.genus_pos⟩⟩
    let ρA_min : ℝ := (Finset.univ.image ρ_a).min' (Finset.Nonempty.image Finset.univ_nonempty ρ_a)
    let ρB_min : ℝ := (Finset.univ.image ρ_b).min' (Finset.Nonempty.image Finset.univ_nonempty ρ_b)
    have hρA_pos : 0 < ρA_min := by
      dsimp [ρA_min]; rw [Finset.lt_min'_iff]; rintro _ h; rcases Finset.mem_image.mp h with ⟨l, -, rfl⟩; exact hρa0 l
    have hρB_pos : 0 < ρB_min := by
      dsimp [ρB_min]; rw [Finset.lt_min'_iff]; rintro _ h; rcases Finset.mem_image.mp h with ⟨l, -, rfl⟩; exact hρb0 l
    let ρ₀ : ℝ := min ρ_st (min ρA_min ρB_min)
    have hρ₀0 : 0 < ρ₀ := lt_min hρst0 (lt_min hρA_pos hρB_pos)
    have hρ₀32 : ρ₀ ≤ 1 / 32 := (min_le_left _ _).trans hρst32
    refine ⟨ρ₀, hρ₀0, hρ₀32, fun {ρ} hρp hρle => ?_⟩
    have hρ_st : ρ ≤ ρ_st := hρle.trans (min_le_left _ _)
    have hρ_a (l : Fin G.stage.toThickened.genus) : ρ ≤ ρ_a l :=
      (hρle.trans ((min_le_right _ _).trans (min_le_left _ _))).trans
        (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩))
    have hρ_b (l : Fin G.stage.toThickened.genus) : ρ ≤ ρ_b l :=
      (hρle.trans ((min_le_right _ _).trans (min_le_right _ _))).trans
        (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩))
    have hzero : Real.arcsin (8 * (0 : ℝ)) = 0 := by simp
    have hnegzero : -(Real.arcsin (8 * (0 : ℝ))) = 0 := by simp
    have h0_top : |(0 : ℝ)| ≤ gropeShiftBound (d + 2) := by rw [abs_zero]; exact close3A_gropeShiftBound_nonneg (d + 2)
    have hA_gb : |Real.arcsin (8 * (0 : ℝ))| ≤ gropeShiftBound (d + 1) := abs_arcsin_eight_le_gropeShiftBound h0_top
    have hB_gb : |-Real.arcsin (8 * (0 : ℝ))| ≤ gropeShiftBound (d + 1) := by rw [abs_neg]; exact hA_gb
    rintro y ((hS | hA) | hB)
    · exact hSt hρp hρ_st hS
    · rcases mem_iUnion.mp hA with ⟨l, hl⟩
      change y ∈ SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (G.childA l) hA_gb hρp (hρle.trans hρ₀32)).1 at hl
      have hcast : ∀ {α₁ α₂ : ℝ} (hαeq : α₁ = α₂) (h1 : |α₁| ≤ gropeShiftBound (d + 1)) (h2 : |α₂| ≤ gropeShiftBound (d + 1)),
          SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (G.childA l) h1 hρp (hρle.trans hρ₀32)).1 =
          SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (G.childA l) h2 hρp (hρle.trans hρ₀32)).1 := by
        rintro _ _ rfl _ _; rfl
      rw [hcast hzero hA_gb h0gb] at hl
      exact hA_sub l hρp (hρ_a l) hl
    · rcases mem_iUnion.mp hB with ⟨l, hl⟩
      change y ∈ SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (G.childB l) hB_gb hρp (hρle.trans hρ₀32)).1 at hl
      have hcast : ∀ {α₁ α₂ : ℝ} (hαeq : α₁ = α₂) (h1 : |α₁| ≤ gropeShiftBound (d + 1)) (h2 : |α₂| ≤ gropeShiftBound (d + 1)),
          SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (G.childB l) h1 hρp (hρle.trans hρ₀32)).1 =
          SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (G.childB l) h2 hρp (hρle.trans hρ₀32)).1 := by
        rintro _ _ rfl _ _; rfl
      rw [hcast hnegzero hB_gb h0gb] at hl
      exact hB_sub l hρp (hρ_b l) hl

/-! ## Section 4 — `Close3AStageThinOf` & Master `thinNormal`-Preserving Exterior Dual Factory -/

/-- Exact normal-fiber thinning relation between an original Stage-2 surface `S_orig` and a
thinned descendant `S_cur` at normal scale `ρ ∈ (0, 1]`. Preserves `genus`, `coreSurface`,
`thickening ⊆`, and scales every torus map by `torusNormalScale ρ`. -/
structure Close3AStageThinOf {K : Set M} {b : FramedDiskBoundary M K}
    (S_orig S_cur : SmoothModelSurfaceStage4D b) (ρ : ℝ) : Prop where
  hρ0 : 0 < ρ
  hρ1 : ρ ≤ 1
  hgen : S_cur.toThickened.genus = S_orig.toThickened.genus
  hcore : S_cur.toThickened.coreSurface = S_orig.toThickened.coreSurface
  htorus : ∀ (l : Fin S_orig.toThickened.genus) {z : Euc4}, z ∈ modelPuncturedTorus4D →
    S_cur.torusMap (l.cast hgen.symm) z = S_orig.torusMap l (torusNormalScale ρ z)
  hthick_sub : S_cur.toThickened.thickening ⊆ S_orig.toThickened.thickening

lemma Close3AStageThinOf.refl {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) : Close3AStageThinOf S S 1 where
  hρ0 := zero_lt_one
  hρ1 := le_rfl
  hgen := rfl
  hcore := rfl
  htorus := fun l z hz => by
    rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, -, rfl⟩
    rw [torusNormalScale_torusThickMap (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2), one_smul]
    rfl
  hthick_sub := Subset.rfl

lemma Close3AStageThinOf.trans {K : Set M} {b : FramedDiskBoundary M K}
    {S₀ S₁ S₂ : SmoothModelSurfaceStage4D b} {ρ₁ ρ₂ : ℝ}
    (h1 : Close3AStageThinOf S₀ S₁ ρ₁) (h2 : Close3AStageThinOf S₁ S₂ ρ₂) :
    Close3AStageThinOf S₀ S₂ (ρ₁ * ρ₂) where
  hρ0 := mul_pos h1.hρ0 h2.hρ0
  hρ1 := by nlinarith [h1.hρ0, h1.hρ1, h2.hρ0, h2.hρ1]
  hgen := h2.hgen.trans h1.hgen
  hcore := h2.hcore.trans h1.hcore
  htorus := fun l z hz => by
    have hz2 : torusNormalScale ρ₂ z ∈ modelPuncturedTorus4D :=
      torusNormalScale_mem_torus h2.hρ0 h2.hρ1 hz
    have hcast : (l.cast (h2.hgen.trans h1.hgen).symm : Fin S₂.toThickened.genus) =
        (l.cast h1.hgen.symm).cast h2.hgen.symm := rfl
    rw [hcast, h2.htorus (l.cast h1.hgen.symm) hz, h1.htorus l hz2]
    congr 1
    rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, -, rfl⟩
    have hθ := mem_sphere_zero_iff_norm.mp θ.2
    have hφ := mem_sphere_zero_iff_norm.mp φ.2
    have hv := mem_closedBall_zero_iff.mp v.2
    have hρ2v : ‖ρ₂ • (v : Euc2)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg h2.hρ0.le]; nlinarith [norm_nonneg (v : Euc2), h2.hρ1]
    rw [torusNormalScale_torusThickMap hθ hφ hv, torusNormalScale_torusThickMap hθ hφ hρ2v,
      torusNormalScale_torusThickMap hθ hφ hv, smul_smul]
  hthick_sub := h2.hthick_sub.trans h1.hthick_sub

lemma Close3AStageThinOf.of_thinNormal {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {lam : Euc2 → ℝ} (hlam_cd : ContDiff ℝ ∞ lam)
    (hlam_lo : ∀ u, ρ ≤ lam u) (hlam_hi : ∀ u, lam u ≤ 1)
    (hlam_bdy : ∀ u ∈ BoundaryS1, lam u = 1)
    (hlam_seam : ∀ j : Fin S.toThickened.genus, ∀ u : Euc2,
      ‖u - punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus → lam u = ρ) :
    Close3AStageThinOf S
      (S.thinNormal ρ hρ0 hρ1 lam hlam_cd hlam_lo hlam_hi hlam_bdy hlam_seam) ρ where
  hρ0 := hρ0
  hρ1 := hρ1
  hgen := rfl
  hcore := rfl
  htorus := fun _ _ _ => rfl
  hthick_sub := S.thinNormal_thickening_subset ρ hρ0 hρ1 lam hlam_cd hlam_lo hlam_hi hlam_bdy hlam_seam

set_option maxHeartbeats 2400000 in
/-- Child extension helper for `close3A_exterior_TMinus_with_thinNormal_kept_GA`: attaches extended
height-`a` children of `G_A` onto `S_thin := G_A.stage.thinNormal ρ_A ...` avoiding closed `A_TD`. -/
private lemma close3A_build_thinNormal_kept_GA
    {K : Set M} {b_A : FramedDiskBoundary M K} {a : ℕ}
    (G_A : SmoothModelGrope4D b_A (a + 1))
    (hGA_openCaps_disj_body : Disjoint (SmoothModelGrope4D.openCapsCarrier G_A)
      (SmoothModelGrope4D.bodyCarrier G_A))
    {δ_A_new ρ_A : ℝ} (hδAn0 : 0 < δ_A_new) (hδAn8 : δ_A_new ≤ 1 / 8)
    (hρA0 : 0 < ρ_A) (hρA_half : ρ_A ≤ 1 / 2)
    (A_TD : Set M) (hATD_cl : IsClosed A_TD)
    (hATD_disj_Z : Disjoint A_TD (close3A_gropeZeroV1Slice G_A))
    (hATD_disj_openCaps : Disjoint A_TD (SmoothModelGrope4D.openCapsCarrier G_A))
    (hSthin_disj_ATD : Disjoint
      (G_A.stage.thinNormal ρ_A hρA0 (by linarith)
        (step1_collarFixedThinScalar δ_A_new ρ_A) (contDiff_step1_collarFixedThinScalar δ_A_new ρ_A)
        (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).1)
        (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).2)
        (step1_collarFixedThinScalar_bdy hδAn0 (by linarith))
        (step1_collarFixedThinScalar_seam G_A.stage.genus_pos hδAn0 hδAn8)).toThickened.thickening A_TD)
    (h2ρ_disj : ∀ l : Fin G_A.stage.toThickened.genus,
      Disjoint (G_A.stage.torusMap l '' {z ∈ modelPuncturedTorus4D | ‖torusThickInvV z‖ ≤ 2 * ρ_A}) A_TD)
    (V_thin : Set M) (hVthin_open : IsOpen V_thin)
    (hVthin_tor : ∀ l : Fin G_A.stage.toThickened.genus, G_A.stage.torusMap l '' modelPuncturedTorus4D ⊆ V_thin)
    (hVthin_K : Disjoint V_thin K)
    (hVthin_disj_openCaps : a ≠ 0 → Disjoint V_thin (SmoothModelGrope4D.openCapsCarrier G_A)) :
    let S_thin := G_A.stage.thinNormal ρ_A hρA0 (by linarith)
      (step1_collarFixedThinScalar δ_A_new ρ_A) (contDiff_step1_collarFixedThinScalar δ_A_new ρ_A)
      (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).1)
      (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).2)
      (step1_collarFixedThinScalar_bdy hδAn0 (by linarith))
      (step1_collarFixedThinScalar_seam G_A.stage.genus_pos hδAn0 hδAn8)
    ∃ G_kept : SmoothModelGrope4D b_A (a + 1),
      G_kept.stage = S_thin ∧
      SmoothModelGrope4D.bodyCarrier G_kept ⊆ SmoothModelGrope4D.bodyCarrier G_A ∪ V_thin ∧
      (a = 0 → SmoothModelGrope4D.bodyCarrier G_kept ⊆ SmoothModelGrope4D.bodyCarrier G_A) ∧
      SmoothModelGrope4D.capsCarrier G_kept ⊆ SmoothModelGrope4D.capsCarrier G_A ∪ V_thin ∧
      SmoothModelGrope4D.openCapsCarrier G_kept ⊆ SmoothModelGrope4D.openCapsCarrier G_A ∪ V_thin ∧
      Disjoint (SmoothModelGrope4D.openCapsCarrier G_kept) (SmoothModelGrope4D.bodyCarrier G_kept) ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier G_kept) A_TD ∧
      Disjoint (SmoothModelGrope4D.capsCarrier G_kept) A_TD := by
  classical
  have hρA_lt1 : ρ_A < 1 := by linarith
  let S_thin := G_A.stage.thinNormal ρ_A hρA0 (by linarith)
    (step1_collarFixedThinScalar δ_A_new ρ_A) (contDiff_step1_collarFixedThinScalar δ_A_new ρ_A)
    (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).1)
    (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).2)
    (step1_collarFixedThinScalar_bdy hδAn0 (by linarith))
    (step1_collarFixedThinScalar_seam G_A.stage.genus_pos hδAn0 hδAn8)
  have hSthin_sub_GA : S_thin.toThickened.thickening ⊆ G_A.stage.toThickened.thickening :=
    G_A.stage.thinNormal_thickening_subset ρ_A hρA0 (by linarith) _ _ _ _ _ _
  have hColCore_disj_ATD : ∀ (l : Fin G_A.stage.toThickened.genus) (side : Bool),
      Disjoint
        (G_A.stage.torusMap l '' (thinCollarModel4D ρ_A side ''
          {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ (euc4ToEuc2Prod z).2 = 0}))
        A_TD := fun l side =>
    hATD_disj_Z.symm.mono_left (close3A_thinCollarCore_subset_zeroV1 G_A l side hρA0 hρA_lt1)
  cases a with
  | zero =>
    -- Extend each Stage-1 cap `G_A.childA l`, `G_A.childB l` via `step1_extendCap_to_thinNormal`.
    have hcoreA_disj_ATD : ∀ l : Fin G_A.stage.toThickened.genus,
        Disjoint (Set.range (G_A.childA l).disc.core) A_TD := by
      intro l
      rw [Set.disjoint_left]; rintro y ⟨u, rfl⟩ hA
      by_cases hu : (u : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp hATD_disj_openCaps hA
          (Or.inl (mem_iUnion.mpr ⟨l, (u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩))
      · have h1 : ‖(u : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp (by simpa [OpenD2, mem_ball_zero_iff] using hu))
        let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
        have hEq : (G_A.childA l).disc.core u = G_A.stage.torusMap l (torusBasisAMap q) :=
          ((G_A.childA l).disc.agrees_boundary q).trans (G_A.stage.basisA_eq l q)
        have hZ : (G_A.childA l).disc.core u ∈ close3A_gropeZeroV1Slice G_A := by
          left; right; refine mem_iUnion.mpr ⟨l, torusBasisAMap q, ⟨(close3A_torusBasisA_props q).1, ?_⟩, hEq.symm⟩
          rw [(close3A_torusBasisA_props q).2]; simp [q]
        exact Set.disjoint_left.mp hATD_disj_Z hA hZ
    have hcoreB_disj_ATD : ∀ l : Fin G_A.stage.toThickened.genus,
        Disjoint (Set.range (G_A.childB l).disc.core) A_TD := by
      intro l
      rw [Set.disjoint_left]; rintro y ⟨u, rfl⟩ hA
      by_cases hu : (u : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp hATD_disj_openCaps hA
          (Or.inr (mem_iUnion.mpr ⟨l, (u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩))
      · have h1 : ‖(u : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp (by simpa [OpenD2, mem_ball_zero_iff] using hu))
        let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
        have hEq : (G_A.childB l).disc.core u = G_A.stage.torusMap l (torusBasisBMap q) :=
          ((G_A.childB l).disc.agrees_boundary q).trans (G_A.stage.basisB_eq l q)
        have hZ : (G_A.childB l).disc.core u ∈ close3A_gropeZeroV1Slice G_A := by
          left; right; refine mem_iUnion.mpr ⟨l, torusBasisBMap q, ⟨(close3A_torusBasisB_props q).1, ?_⟩, hEq.symm⟩
          rw [(close3A_torusBasisB_props q).2]; simp [q]
        exact Set.disjoint_left.mp hATD_disj_Z hA hZ
    have hA_ex : ∀ l : Fin G_A.stage.toThickened.genus,
        ∃ C : SmoothCap4D (S_thin.toThickened.basisA l),
          Set.range C.disc.framing ⊆ Set.range (G_A.childA l).disc.framing ∪ V_thin ∧
          Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) S_thin.toThickened.thickening ∧
          Disjoint (Set.range C.disc.framing) A_TD := by
      intro l
      obtain ⟨C, hC_sub, hC_open, hC_ATD⟩ :=
        step1_extendCap_to_thinNormal G_A.stage l false hδAn0 hδAn8 hρA0 hρA_half (G_A.childA l)
          (hGA_openCaps_disj_body.mono
            ((subset_iUnion (fun r => (G_A.childA r).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) l).trans subset_union_left)
            (subset_union_left.trans subset_union_left))
          A_TD hATD_cl (hcoreA_disj_ATD l) (h2ρ_disj l) (hColCore_disj_ATD l false)
          V_thin hVthin_open (hVthin_tor l) hVthin_K
      refine ⟨C, hC_sub.trans (union_subset (union_subset subset_union_left ?_) subset_union_right), hC_open, hC_ATD⟩
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact Or.inr (hVthin_tor l ⟨_, thinCollarModel4D_mem_torus hρA0 hρA_lt1 false hz.1 hz.2.1 hz.2.2, rfl⟩)
    have hB_ex : ∀ l : Fin G_A.stage.toThickened.genus,
        ∃ C : SmoothCap4D (S_thin.toThickened.basisB l),
          Set.range C.disc.framing ⊆ Set.range (G_A.childB l).disc.framing ∪ V_thin ∧
          Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) S_thin.toThickened.thickening ∧
          Disjoint (Set.range C.disc.framing) A_TD := by
      intro l
      obtain ⟨C, hC_sub, hC_open, hC_ATD⟩ :=
        step1_extendCap_to_thinNormal G_A.stage l true hδAn0 hδAn8 hρA0 hρA_half (G_A.childB l)
          (hGA_openCaps_disj_body.mono
            ((subset_iUnion (fun r => (G_A.childB r).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) l).trans subset_union_right)
            (subset_union_left.trans subset_union_left))
          A_TD hATD_cl (hcoreB_disj_ATD l) (h2ρ_disj l) (hColCore_disj_ATD l true)
          V_thin hVthin_open (hVthin_tor l) hVthin_K
      refine ⟨C, hC_sub.trans (union_subset (union_subset subset_union_left ?_) subset_union_right), hC_open, hC_ATD⟩
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact Or.inr (hVthin_tor l ⟨_, thinCollarModel4D_mem_torus hρA0 hρA_lt1 true hz.1 hz.2.1 hz.2.2, rfl⟩)
    choose CA hCA_sub hCA_open hCA_ATD using hA_ex
    choose CB hCB_sub hCB_open hCB_ATD using hB_ex
    have hbody_sub_Sthin : S_thin.toThickened.thickening ∪
        (⋃ j : Fin S_thin.toThickened.genus, Set.range (S_thin.toThickened.basisA j).map) ∪
        (⋃ j : Fin S_thin.toThickened.genus, Set.range (S_thin.toThickened.basisB j).map) ⊆
        S_thin.toThickened.thickening :=
      union_subset (union_subset subset_rfl (iUnion_subset fun j => S_thin.toThickened.basisA_subset j))
        (iUnion_subset fun j => S_thin.toThickened.basisB_subset j)
    let G_kept : SmoothModelGrope4D b_A 1 :=
      { stage := S_thin
        childA := CA
        childB := CB
        childA_inter_stage := fun l => inter_eq_left.mpr (S_thin.toThickened.basisA_subset l)
        childB_inter_stage := fun l => inter_eq_left.mpr (S_thin.toThickened.basisB_subset l)
        child_body_pw := S_thin.toThickened.basis_pairwiseDisjoint
        child_openCaps_disj_body := by
          intro x; cases x with
          | inl l => exact (hCA_open l).mono_right hbody_sub_Sthin
          | inr l => exact (hCB_open l).mono_right hbody_sub_Sthin }
    have hbody_eq : SmoothModelGrope4D.bodyCarrier G_kept = S_thin.toThickened.thickening :=
      step1_height1_bodyCarrier_eq_thickening G_kept
    have hbody_sub_GA : SmoothModelGrope4D.bodyCarrier G_kept ⊆ SmoothModelGrope4D.bodyCarrier G_A := by
      rw [hbody_eq]; exact hSthin_sub_GA.trans (subset_union_left.trans subset_union_left)
    refine ⟨G_kept, rfl, hbody_sub_GA.trans subset_union_left, fun _ => hbody_sub_GA, ?_, ?_, ?_, ?_, ?_⟩
    · rintro y (hA | hB)
      · rcases mem_iUnion.mp hA with ⟨l, hl⟩
        rcases hCA_sub l hl with h1 | hV
        · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨l, h1⟩))
        · exact Or.inr hV
      · rcases mem_iUnion.mp hB with ⟨l, hl⟩
        rcases hCB_sub l hl with h1 | hV
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, h1⟩))
        · exact Or.inr hV
    · rintro y (hA | hB)
      · rcases mem_iUnion.mp hA with ⟨l, p, _, rfl⟩
        rcases hCA_sub l ⟨p, rfl⟩ with ⟨q, hq⟩ | hV
        · by_cases hqO : (q.1 : Euc2) ∈ OpenD2
          · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨l, q, hqO, hq⟩))
          · have h1 : ‖(q.1 : Euc2)‖ = 1 :=
              le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp (by simpa [OpenD2, mem_ball_zero_iff] using hqO))
            have hbd : (CA l).disc.framing p ∈ Set.range (G_A.stage.toThickened.basisA l).map :=
              ⟨⟨q, mem_sphere_zero_iff_norm.mpr h1⟩, ((G_A.childA l).disc.agrees_boundary _).symm.trans hq⟩
            exact Or.inr (hVthin_tor l (G_A.stage.basisA_subset_bdry l hbd).1)
        · exact Or.inr hV
      · rcases mem_iUnion.mp hB with ⟨l, p, _, rfl⟩
        rcases hCB_sub l ⟨p, rfl⟩ with ⟨q, hq⟩ | hV
        · by_cases hqO : (q.1 : Euc2) ∈ OpenD2
          · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, q, hqO, hq⟩))
          · have h1 : ‖(q.1 : Euc2)‖ = 1 :=
              le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp (by simpa [OpenD2, mem_ball_zero_iff] using hqO))
            have hbd : (CB l).disc.framing p ∈ Set.range (G_A.stage.toThickened.basisB l).map :=
              ⟨⟨q, mem_sphere_zero_iff_norm.mpr h1⟩, ((G_A.childB l).disc.agrees_boundary _).symm.trans hq⟩
            exact Or.inr (hVthin_tor l (G_A.stage.basisB_subset_bdry l hbd).1)
        · exact Or.inr hV
    · rw [hbody_eq]
      exact Disjoint.union_left (disjoint_iUnion_left.mpr hCA_open) (disjoint_iUnion_left.mpr hCB_open)
    · rw [hbody_eq]; exact hSthin_disj_ATD
    · exact Disjoint.union_left (disjoint_iUnion_left.mpr hCA_ATD) (disjoint_iUnion_left.mpr hCB_ATD)
  | succ d =>
    -- Height `d + 2`: shrink each height-`(d + 1)` child via `subGrope 0 η` off `A_TD`, then extend onto `S_thin`!
    let B := Fin G_A.stage.toThickened.genus × Bool
    let bOrig (β : B) : FramedDiskBoundary M K :=
      if β.2 then G_A.stage.toThickened.basisB β.1 else G_A.stage.toThickened.basisA β.1
    let bThin (β : B) : FramedDiskBoundary M K :=
      if β.2 then S_thin.toThickened.basisB β.1 else S_thin.toThickened.basisA β.1
    let H (β : B) : SmoothModelGrope4D (bOrig β) (d + 1) :=
      match β with
      | (l, false) => G_A.childA l
      | (l, true) => G_A.childB l
    have hH_inter_stage (β : B) :
        SmoothModelGrope4D.bodyCarrier (H β) ∩ G_A.stage.toThickened.thickening = Set.range (bOrig β).map := by
      rcases β with ⟨l, side⟩; cases side
      · exact G_A.childA_inter_stage l
      · exact G_A.childB_inter_stage l
    have hH_body_pw : Pairwise fun β₁ β₂ : B =>
        Disjoint (SmoothModelGrope4D.bodyCarrier (H β₁)) (SmoothModelGrope4D.bodyCarrier (H β₂)) := by
      rintro ⟨l₁, s₁⟩ ⟨l₂, s₂⟩ hne
      cases s₁ <;> cases s₂
      · exact G_A.child_body_pw (show (Sum.inl l₁ : Fin _ ⊕ Fin _) ≠ Sum.inl l₂ from fun h => hne (by rw [Sum.inl.inj h]))
      · exact G_A.child_body_pw (show (Sum.inl l₁ : Fin _ ⊕ Fin _) ≠ Sum.inr l₂ from Sum.inl_ne_inr)
      · exact G_A.child_body_pw (show (Sum.inr l₁ : Fin _ ⊕ Fin _) ≠ Sum.inl l₂ from Sum.inr_ne_inl)
      · exact G_A.child_body_pw (show (Sum.inr l₁ : Fin _ ⊕ Fin _) ≠ Sum.inr l₂ from fun h => hne (by rw [Sum.inr.inj h]))
    have hH_body_sub_GA (β : B) : SmoothModelGrope4D.bodyCarrier (H β) ⊆ SmoothModelGrope4D.bodyCarrier G_A := by
      rcases β with ⟨l, side⟩; cases side
      · exact (subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier (G_A.childA r)) l).trans
          (subset_union_right.trans subset_union_left)
      · exact (subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier (G_A.childB r)) l).trans subset_union_right
    have hH_caps_sub_GA (β : B) : SmoothModelGrope4D.capsCarrier (H β) ⊆ SmoothModelGrope4D.capsCarrier G_A := by
      rcases β with ⟨l, side⟩; cases side
      · exact (subset_iUnion (fun r => SmoothModelGrope4D.capsCarrier (G_A.childA r)) l).trans subset_union_left
      · exact (subset_iUnion (fun r => SmoothModelGrope4D.capsCarrier (G_A.childB r)) l).trans subset_union_right
    have hH_open_sub_GA (β : B) : SmoothModelGrope4D.openCapsCarrier (H β) ⊆ SmoothModelGrope4D.openCapsCarrier G_A := by
      rcases β with ⟨l, side⟩; cases side
      · exact (subset_iUnion (fun r => SmoothModelGrope4D.openCapsCarrier (G_A.childA r)) l).trans subset_union_left
      · exact (subset_iUnion (fun r => SmoothModelGrope4D.openCapsCarrier (G_A.childB r)) l).trans subset_union_right
    have hH_core_sub_Z (β : B) : close3A_gropeZeroV1Full (H β) ⊆ close3A_gropeZeroV1Slice G_A := by
      rcases β with ⟨l, side⟩; cases side
      · exact ((subset_iUnion (fun r => close3A_gropeZeroV1Full (G_A.childA r)) l).trans
          subset_union_left).trans subset_union_right
      · exact ((subset_iUnion (fun r => close3A_gropeZeroV1Full (G_A.childB r)) l).trans
          subset_union_right).trans subset_union_right
    -- Shrink each `H β` via `close3A_subGrope_zero_shrinks_to_zeroV1` so `G_sub β` avoids `A_TD`!
    have hzero_le_gb : |(0 : ℝ)| ≤ gropeShiftBound (d + 1) := by
      rw [abs_zero]; exact close3A_gropeShiftBound_nonneg (d + 1)
    have hη_ex : ∀ β : B, ∃ (η : ℝ) (hη0 : 0 < η) (hη32 : η ≤ 1 / 32),
        Disjoint (SmoothModelGrope4D.bodyCarrier
          (SmoothModelGrope4D.subGrope (H β) hzero_le_gb hη0 hη32).1) A_TD := by
      intro β
      obtain ⟨ρ₀, hρ0, hρ32, hsub⟩ :=
        close3A_subGrope_zero_shrinks_to_zeroV1 (H β) hATD_cl.isOpen_compl
          ((hH_core_sub_Z β).trans hATD_disj_Z.symm.subset_compl_right)
      exact ⟨ρ₀, hρ0, hρ32, Set.disjoint_left.mpr fun _ hy hA => hsub hρ0 le_rfl hy hA⟩
    choose η hη0 hη32 hGsub_disj_ATD using hη_ex
    let G_sub (β : B) :=
      (SmoothModelGrope4D.subGrope (H β) hzero_le_gb (hη0 β) (hη32 β)).1
    have hGsub_body_sub (β : B) : SmoothModelGrope4D.bodyCarrier (G_sub β) ⊆ SmoothModelGrope4D.bodyCarrier (H β) :=
      (SmoothModelGrope4D.subGrope (H β) _ (hη0 β) (hη32 β)).2.1
    have hGsub_caps_sub (β : B) : SmoothModelGrope4D.capsCarrier (G_sub β) ⊆ SmoothModelGrope4D.capsCarrier (H β) :=
      (SmoothModelGrope4D.subGrope (H β) _ (hη0 β) (hη32 β)).2.2.1
    have hGsub_open_sub (β : B) : SmoothModelGrope4D.openCapsCarrier (G_sub β) ⊆ SmoothModelGrope4D.openCapsCarrier (H β) :=
      (SmoothModelGrope4D.subGrope (H β) _ (hη0 β) (hη32 β)).2.2.2.1
    have hGsub_inter_bdy (β : B) :
        SmoothModelGrope4D.bodyCarrier (G_sub β) ∩ Set.range (bOrig β).map =
          Set.range ((bOrig β).subDisc (by norm_num : |(0 : ℝ)| ≤ 1 / 16) (hη0 β) (hη32 β)).map :=
      (SmoothModelGrope4D.subGrope (H β) _ (hη0 β) (hη32 β)).2.2.2.2
    -- Every `G_sub β` has `K_inner = ∅`!
    have hKinner_empty (β : B) :
        (SmoothModelGrope4D.bodyCarrier (G_sub β) ∩ G_A.stage.toThickened.thickening) \
          Set.range ((bOrig β).subDisc (by norm_num : |(0 : ℝ)| ≤ 1 / 16) (hη0 β) (hη32 β)).map = ∅ := by
      rw [Set.sdiff_eq_empty]; intro y ⟨hyG, hyS⟩
      have hyb : y ∈ Set.range (bOrig β).map := hH_inter_stage β ▸ ⟨hGsub_body_sub β hyG, hyS⟩
      exact hGsub_inter_bdy β ▸ ⟨hyG, hyb⟩
    -- Every `capsCarrier (G_sub β)` is disjoint from `G_A.stage.toThickened.thickening`!
    have hGsub_caps_disj_stage (β : B) :
        Disjoint (SmoothModelGrope4D.capsCarrier (G_sub β)) G_A.stage.toThickened.thickening := by
      refine Disjoint.mono_left (close3A_capsCarrier_sub_open_union_body_sdiff_bdy (G_sub β))
        (Disjoint.union_left ?_ ?_)
      · exact hGA_openCaps_disj_body.mono ((hGsub_open_sub β).trans (hH_open_sub_GA β))
          (subset_union_left.trans subset_union_left)
      · rw [Set.disjoint_left]; rintro y ⟨hyB, hnot⟩ hyS
        exact hnot (by
          have : y ∈ (SmoothModelGrope4D.bodyCarrier (G_sub β) ∩ G_A.stage.toThickened.thickening) \
              Set.range ((bOrig β).subDisc (by norm_num : |(0 : ℝ)| ≤ 1 / 16) (hη0 β) (hη32 β)).map :=
            ⟨⟨hyB, hyS⟩, hnot⟩
          rw [hKinner_empty β] at this; exact this.elim)
    -- Build pairwise-disjoint open neighborhoods `V_ch β ⊆ V_thin` around each `Col β`, avoiding other `H β'` bodies!
    let Band : Set Euc4 :=
      {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
    let Col (β : B) : Set M := G_A.stage.torusMap β.1 '' (thinCollarModel4D ρ_A β.2 '' Band)
    have hCol_sub_tor (β : B) : Col β ⊆ G_A.stage.torusMap β.1 '' modelPuncturedTorus4D := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, thinCollarModel4D_mem_torus hρA0 hρA_lt1 β.2 hz.1 hz.2.1 hz.2.2, rfl⟩
    have hCol_sub_stage (β : B) : Col β ⊆ G_A.stage.toThickened.thickening := fun y hy => by
      rw [G_A.stage.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨β.1, hCol_sub_tor β hy⟩)
    have hCol_cpt (β : B) : IsCompact (Col β) := by
      have hBand_dom : Band ⊆ thinCollarDom ρ_A := fun _ hz =>
        thinCollarDom_of_band hρA0 hρA_lt1 hz.1 hz.2.1 hz.2.2
      exact (close3A_isCompact_collarBand.image_of_continuousOn
        ((thinCollarModel4D_contDiffOn ρ_A β.2).continuousOn.mono hBand_dom)).image_of_continuousOn
          ((G_A.stage.contMDiffOn_torusMap β.1).continuousOn.mono fun _ ⟨z, hz, hEq⟩ =>
            hEq ▸ G_A.stage.torus_subset_dom β.1 (thinCollarModel4D_mem_torus hρA0 hρA_lt1 β.2 hz.1 hz.2.1 hz.2.2))
    have hCol_pw : Pairwise fun β₁ β₂ : B => Disjoint (Col β₁) (Col β₂) := by
      rintro ⟨l₁, s₁⟩ ⟨l₂, s₂⟩ hne
      by_cases hl : l₁ = l₂
      · subst hl
        have hs : s₁ ≠ s₂ := fun h => hne (by subst h; rfl)
        rw [Set.disjoint_left]
        rintro _ ⟨_, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨_, ⟨z₂, hz₂, rfl⟩, hEq⟩
        have hm1 := thinCollarModel4D_mem_torus hρA0 hρA_lt1 s₁ hz₁.1 hz₁.2.1 hz₁.2.2
        have hm2 := thinCollarModel4D_mem_torus hρA0 hρA_lt1 s₂ hz₂.1 hz₂.2.1 hz₂.2.2
        have hzw := G_A.stage.injOn_torus l₁ hm2 hm1 hEq
        cases s₁ <;> cases s₂
        · exact hs rfl
        · exact Set.disjoint_left.mp (step1_l17_5_thinCollar_sides_disj hρA0 hρA_lt1) ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hzw⟩
        · exact Set.disjoint_left.mp (step1_l17_5_thinCollar_sides_disj hρA0 hρA_lt1) ⟨z₂, hz₂, rfl⟩ ⟨z₁, hz₁, hzw.symm⟩
        · exact hs rfl
      · exact (G_A.stage.torus_pw_disjoint hl).mono (hCol_sub_tor ⟨l₁, s₁⟩) (hCol_sub_tor ⟨l₂, s₂⟩)
    have hCol_disj_otherH : ∀ β β' : B, β ≠ β' → Disjoint (Col β) (SmoothModelGrope4D.bodyCarrier (H β')) := by
      rintro ⟨l₁, s₁⟩ ⟨l₂, s₂⟩ hne
      rw [Set.disjoint_left]; intro y hyC hyH
      have hyb : y ∈ Set.range (bOrig ⟨l₂, s₂⟩).map :=
        hH_inter_stage ⟨l₂, s₂⟩ ▸ ⟨hyH, hCol_sub_stage ⟨l₁, s₁⟩ hyC⟩
      by_cases hl : l₁ = l₂
      · subst hl
        have hs : s₂ = !s₁ := by cases s₁ <;> cases s₂ <;> simp_all
        have hdisj := l17_5_thinCollar_disj_otherBasis G_A.stage l₁ s₁ hρA0 hρA_lt1
        rw [hs] at hyb
        exact Set.disjoint_left.mp hdisj hyC hyb
      · have hbt : Set.range (bOrig ⟨l₂, s₂⟩).map ⊆ G_A.stage.torusMap l₂ '' modelPuncturedTorus4D := by
          cases s₂
          · exact fun z hz => (G_A.stage.basisA_subset_bdry l₂ hz).1
          · exact fun z hz => (G_A.stage.basisB_subset_bdry l₂ hz).1
        exact Set.disjoint_left.mp (G_A.stage.torus_pw_disjoint hl) (hCol_sub_tor ⟨l₁, s₁⟩ hyC) (hbt hyb)
    let U_col (β : B) : Set M :=
      V_thin \ (⋃ β' : B, if β' = β then ∅ else SmoothModelGrope4D.bodyCarrier (H β'))
    have hUcol_open (β : B) : IsOpen (U_col β) :=
      hVthin_open.sdiff (isClosed_iUnion_of_finite fun β' => by
        split_ifs
        · exact isClosed_empty
        · exact (SmoothModelGrope4D.isCompact_bodyCarrier (H β')).isClosed)
    have hCol_sub_Ucol (β : B) : Col β ⊆ U_col β := fun y hy => by
      refine ⟨hVthin_tor β.1 (hCol_sub_tor β hy), fun hm => ?_⟩
      rcases mem_iUnion.mp hm with ⟨β', hβ'⟩
      split_ifs at hβ' with hEq
      · exact hβ'.elim
      · exact Set.disjoint_left.mp (hCol_disj_otherH β β' (Ne.symm hEq)) hy hβ'
    let eB := (Fintype.equivFin B).symm
    obtain ⟨V_fin, hVf_o, hVf_sub, -, hVf_pw⟩ :=
      exists_pairwise_disjoint_open_nhds_of_compact (fun i => Col (eB i)) V_thin hVthin_open
        (fun i => hCol_cpt (eB i)) (fun i => (hCol_sub_tor (eB i)).trans (hVthin_tor (eB i).1))
        (fun _ _ hne => hCol_pw (eB.injective.ne hne))
    let V_ch (β : B) : Set M := V_fin (eB.symm β) ∩ U_col β
    have hVch_open (β : B) : IsOpen (V_ch β) := (hVf_o _).inter (hUcol_open β)
    have hVch_col (β : B) : Col β ⊆ V_ch β := fun y hy =>
      ⟨by simpa using hVf_sub (eB.symm β) (by simpa using hy), hCol_sub_Ucol β hy⟩
    have hVch_sub_thin (β : B) : V_ch β ⊆ V_thin := inter_subset_right.trans sdiff_subset
    have hVch_pw : Pairwise fun β₁ β₂ : B => Disjoint (V_ch β₁) (V_ch β₂) := fun β₁ β₂ hne =>
      (hVf_pw (eB.symm.injective.ne hne)).mono inter_subset_left inter_subset_left
    have hVch_disj_otherH (β β' : B) (hne : β ≠ β') :
        Disjoint (V_ch β) (SmoothModelGrope4D.bodyCarrier (H β')) := by
      rw [Set.disjoint_left]; intro y hyV hyH
      exact hyV.2.2 (mem_iUnion.mpr ⟨β', by simp [hne.symm, hyH]⟩)
    -- Apply `step1_l17_5_extendGropeSubDisc_to_thinNormal` to every `β : B`!
    have hGext_ex : ∀ β : B, ∃ G_ext : SmoothModelGrope4D (bThin β) (d + 1),
        SmoothModelGrope4D.bodyCarrier G_ext ⊆ SmoothModelGrope4D.bodyCarrier (G_sub β) ∪ V_ch β ∧
        SmoothModelGrope4D.capsCarrier G_ext ⊆ SmoothModelGrope4D.capsCarrier (G_sub β) ∧
        SmoothModelGrope4D.openCapsCarrier G_ext ⊆ SmoothModelGrope4D.openCapsCarrier (G_sub β) ∧
        SmoothModelGrope4D.bodyCarrier G_ext ∩ S_thin.toThickened.thickening = Set.range (bThin β).map ∧
        Disjoint (SmoothModelGrope4D.bodyCarrier G_ext) A_TD := by
      intro β
      have h2ρ_sub_stage : G_A.stage.torusMap β.1 '' {z ∈ modelPuncturedTorus4D | ‖torusThickInvV z‖ ≤ 2 * ρ_A} ⊆
          G_A.stage.toThickened.thickening := fun y ⟨z, hz, hEq⟩ => by
        rw [G_A.stage.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨β.1, z, hz.1, hEq⟩)
      have hCC_sub_stage : G_A.stage.torusMap β.1 '' (thinCollarModel4D ρ_A β.2 ''
          {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ (euc4ToEuc2Prod z).2 = 0}) ⊆
          G_A.stage.toThickened.thickening :=
        (image_mono (image_mono (show {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
            ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ (euc4ToEuc2Prod z).2 = 0} ⊆ Band from
            fun _ hz => ⟨hz.1, hz.2.1, by rw [hz.2.2, norm_zero]; norm_num⟩))).trans
          (hCol_sub_stage β)
      have hKe := hKinner_empty β
      exact step1_l17_5_extendGropeSubDisc_to_thinNormal G_A.stage β.1 β.2 hδAn0 hδAn8 hρA0 hρA_half
        (hη0 β) (hη32 β) (G_sub β)
        (by rw [hKe]; exact isClosed_empty)
        (by rw [hKe]; exact disjoint_empty _)
        (by rw [hKe]; exact disjoint_empty _)
        (by rw [hKe]; exact disjoint_empty _)
        ((hGsub_caps_disj_stage β).symm.mono_left h2ρ_sub_stage)
        ((hGsub_caps_disj_stage β).symm.mono_left hCC_sub_stage)
        A_TD hATD_cl (hGsub_disj_ATD β) (h2ρ_disj β.1) (hColCore_disj_ATD β.1 β.2)
        (V_ch β) (hVch_open β) (hVch_col β) (hVthin_K.mono_left (hVch_sub_thin β))
    choose G_ext hGext_body hGext_caps hGext_open hGext_inter hGext_ATD using hGext_ex
    have hGext_pw : Pairwise fun β₁ β₂ : B =>
        Disjoint (SmoothModelGrope4D.bodyCarrier (G_ext β₁)) (SmoothModelGrope4D.bodyCarrier (G_ext β₂)) := by
      intro β₁ β₂ hne
      refine Disjoint.mono (hGext_body β₁) (hGext_body β₂) ?_
      refine Disjoint.union_left
        (Disjoint.union_right ((hH_body_pw hne).mono (hGsub_body_sub β₁) (hGsub_body_sub β₂))
          ((hVch_disj_otherH β₂ β₁ hne.symm).symm.mono_left (hGsub_body_sub β₁)))
        (Disjoint.union_right ((hVch_disj_otherH β₁ β₂ hne).mono_right (hGsub_body_sub β₂))
          (hVch_pw hne))
    have hkept_body_union_sub : S_thin.toThickened.thickening ∪
        (⋃ l, SmoothModelGrope4D.bodyCarrier (G_ext (l, false))) ∪
        (⋃ l, SmoothModelGrope4D.bodyCarrier (G_ext (l, true))) ⊆
        SmoothModelGrope4D.bodyCarrier G_A ∪ V_thin := by
      rintro y ((hS | hA) | hB)
      · exact Or.inl (Or.inl (Or.inl (hSthin_sub_GA hS)))
      · rcases mem_iUnion.mp hA with ⟨l, hl⟩
        rcases hGext_body (l, false) hl with hG | hV
        · exact Or.inl (hH_body_sub_GA (l, false) (hGsub_body_sub (l, false) hG))
        · exact Or.inr (hVch_sub_thin (l, false) hV)
      · rcases mem_iUnion.mp hB with ⟨l, hl⟩
        rcases hGext_body (l, true) hl with hG | hV
        · exact Or.inl (hH_body_sub_GA (l, true) (hGsub_body_sub (l, true) hG))
        · exact Or.inr (hVch_sub_thin (l, true) hV)
    let G_kept : SmoothModelGrope4D b_A (d + 2) :=
      { stage := S_thin
        childA := fun l => G_ext (l, false)
        childB := fun l => G_ext (l, true)
        childA_inter_stage := fun l => hGext_inter (l, false)
        childB_inter_stage := fun l => hGext_inter (l, true)
        child_body_pw := by
          intro x y hne
          cases x with
          | inl l₁ =>
            cases y with
            | inl l₂ => exact hGext_pw (fun h => hne (congrArg Sum.inl (congrArg Prod.fst h)))
            | inr l₂ => exact hGext_pw (fun h => by cases h)
          | inr l₁ =>
            cases y with
            | inl l₂ => exact hGext_pw (fun h => by cases h)
            | inr l₂ => exact hGext_pw (fun h => hne (congrArg Sum.inr (congrArg Prod.fst h)))
        child_openCaps_disj_body := by
          intro x
          have hsubO : (Sum.elim (fun l => SmoothModelGrope4D.openCapsCarrier (G_ext (l, false)))
              (fun l => SmoothModelGrope4D.openCapsCarrier (G_ext (l, true))) x) ⊆
              SmoothModelGrope4D.openCapsCarrier G_A := by
            cases x with
            | inl l => exact (hGext_open (l, false)).trans ((hGsub_open_sub (l, false)).trans (hH_open_sub_GA (l, false)))
            | inr l => exact (hGext_open (l, true)).trans ((hGsub_open_sub (l, true)).trans (hH_open_sub_GA (l, true)))
          exact Disjoint.mono hsubO hkept_body_union_sub
            (Disjoint.union_right hGA_openCaps_disj_body (hVthin_disj_openCaps (Nat.succ_ne_zero d)).symm) }
    have hkept_body_sub : SmoothModelGrope4D.bodyCarrier G_kept ⊆ SmoothModelGrope4D.bodyCarrier G_A ∪ V_thin :=
      hkept_body_union_sub
    have hkept_open_sub : SmoothModelGrope4D.openCapsCarrier G_kept ⊆ SmoothModelGrope4D.openCapsCarrier G_A := by
      rintro y (hA | hB)
      · rcases mem_iUnion.mp hA with ⟨l, hl⟩
        exact hH_open_sub_GA (l, false) (hGsub_open_sub (l, false) (hGext_open (l, false) hl))
      · rcases mem_iUnion.mp hB with ⟨l, hl⟩
        exact hH_open_sub_GA (l, true) (hGsub_open_sub (l, true) (hGext_open (l, true) hl))
    have hkept_body_ATD : Disjoint (SmoothModelGrope4D.bodyCarrier G_kept) A_TD :=
      Disjoint.union_left
        (Disjoint.union_left hSthin_disj_ATD (disjoint_iUnion_left.mpr fun l => hGext_ATD (l, false)))
        (disjoint_iUnion_left.mpr fun l => hGext_ATD (l, true))
    refine ⟨G_kept, rfl, hkept_body_sub, fun h => (Nat.succ_ne_zero d h).elim, ?_,
      hkept_open_sub.trans subset_union_left, ?_, hkept_body_ATD, ?_⟩
    · rintro y (hA | hB)
      · rcases mem_iUnion.mp hA with ⟨l, hl⟩
        exact Or.inl (hH_caps_sub_GA (l, false) (hGsub_caps_sub (l, false) (hGext_caps (l, false) hl)))
      · rcases mem_iUnion.mp hB with ⟨l, hl⟩
        exact Or.inl (hH_caps_sub_GA (l, true) (hGsub_caps_sub (l, true) (hGext_caps (l, true) hl)))
    · exact Disjoint.mono hkept_open_sub hkept_body_sub
        (Disjoint.union_right hGA_openCaps_disj_body (hVthin_disj_openCaps (Nat.succ_ne_zero d)).symm)
    · exact Disjoint.mono_left (close3A_capsCarrier_sub_open_union_body_sdiff_bdy G_kept)
        (Disjoint.union_left (hATD_disj_openCaps.symm.mono_left hkept_open_sub)
          (hkept_body_ATD.mono_left sdiff_subset))

lemma close3A_thinNormal_mono_delta {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    {δ₁ δ₂ ρ : ℝ} (hδ₁0 : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂) (hδ₂8 : δ₂ ≤ 1 / 8)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (S.thinNormal ρ hρ0 hρ1
      (step1_collarFixedThinScalar δ₁ ρ) (contDiff_step1_collarFixedThinScalar δ₁ ρ)
      (fun u => (step1_collarFixedThinScalar_bounds hρ1 u).1)
      (fun u => (step1_collarFixedThinScalar_bounds hρ1 u).2)
      (step1_collarFixedThinScalar_bdy hδ₁0 (by linarith))
      (step1_collarFixedThinScalar_seam S.genus_pos hδ₁0 (hδ₁₂.trans hδ₂8))).toThickened.thickening ⊆
    (S.thinNormal ρ hρ0 hρ1
      (step1_collarFixedThinScalar δ₂ ρ) (contDiff_step1_collarFixedThinScalar δ₂ ρ)
      (fun u => (step1_collarFixedThinScalar_bounds hρ1 u).1)
      (fun u => (step1_collarFixedThinScalar_bounds hρ1 u).2)
      (step1_collarFixedThinScalar_bdy (lt_of_lt_of_le hδ₁0 hδ₁₂) (by linarith))
      (step1_collarFixedThinScalar_seam S.genus_pos (lt_of_lt_of_le hδ₁0 hδ₁₂) hδ₂8)).toThickened.thickening := by
  intro y hy
  rcases hy with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hyT
  · left
    have hsc_le : step1_collarFixedThinScalar δ₁ ρ p.1.1 ≤ step1_collarFixedThinScalar δ₂ ρ p.1.1 := by
      unfold step1_collarFixedThinScalar
      have h1mr : 0 ≤ 1 - ρ := by linarith
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ h1mr)
      by_cases hhi : 1 - δ₂ ≤ ‖(p.1 : Euc2)‖
      · have h1 : (‖(p.1 : Euc2)‖ ^ 2 - (1 - 2 * δ₂) ^ 2) / ((1 - δ₂) ^ 2 - (1 - 2 * δ₂) ^ 2) ≥ 1 := by
          have hden : 0 < (1 - δ₂) ^ 2 - (1 - 2 * δ₂) ^ 2 := by nlinarith
          exact (one_le_div hden).mpr (by nlinarith)
        rw [Real.smoothTransition.one_of_one_le h1]
        exact Real.smoothTransition.le_one _
      · push Not at hhi
        by_cases hlo : ‖(p.1 : Euc2)‖ ≤ 1 - 2 * δ₁
        · have h0 : (‖(p.1 : Euc2)‖ ^ 2 - (1 - 2 * δ₁) ^ 2) / ((1 - δ₁) ^ 2 - (1 - 2 * δ₁) ^ 2) ≤ 0 := by
            have hden : 0 < (1 - δ₁) ^ 2 - (1 - 2 * δ₁) ^ 2 := by nlinarith
            exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (p.1 : Euc2)]) hden.le
          rw [Real.smoothTransition.zero_of_nonpos h0]
          exact Real.smoothTransition.nonneg _
        · push Not at hlo
          apply Real.smoothTransition.monotone
          have hd1 : 0 < (1 - δ₁) ^ 2 - (1 - 2 * δ₁) ^ 2 := by nlinarith
          have hd2 : 0 < (1 - δ₂) ^ 2 - (1 - 2 * δ₂) ^ 2 := by nlinarith
          rw [div_le_div_iff₀ hd1 hd2]
          have hdiff : (‖(p.1 : Euc2)‖ ^ 2 - (1 - 2 * δ₂) ^ 2) * ((1 - δ₁) ^ 2 - (1 - 2 * δ₁) ^ 2) -
              (‖(p.1 : Euc2)‖ ^ 2 - (1 - 2 * δ₁) ^ 2) * ((1 - δ₂) ^ 2 - (1 - 2 * δ₂) ^ 2) =
              (δ₂ - δ₁) * (4 * δ₁ * δ₂ + (1 - ‖(p.1 : Euc2)‖ ^ 2) * (2 - 3 * δ₁ - 3 * δ₂)) := by ring
          have hp1 : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
          have h1mr2 : 0 ≤ 1 - ‖(p.1 : Euc2)‖ ^ 2 := by nlinarith [norm_nonneg (p.1 : Euc2)]
          have hfac : 0 ≤ 4 * δ₁ * δ₂ + (1 - ‖(p.1 : Euc2)‖ ^ 2) * (2 - 3 * δ₁ - 3 * δ₂) := by nlinarith
          have hnn : 0 ≤ (δ₂ - δ₁) * (4 * δ₁ * δ₂ + (1 - ‖(p.1 : Euc2)‖ ^ 2) * (2 - 3 * δ₁ - 3 * δ₂)) :=
            mul_nonneg (by linarith) hfac
          linarith
    have hsc_pos : 0 < step1_collarFixedThinScalar δ₂ ρ p.1.1 :=
      lt_of_lt_of_le hρ0 (step1_collarFixedThinScalar_bounds hρ1 p.1.1).1
    let ratio : ℝ := step1_collarFixedThinScalar δ₁ ρ p.1.1 / step1_collarFixedThinScalar δ₂ ρ p.1.1
    have hrat0 : 0 ≤ ratio := div_nonneg (lt_of_lt_of_le hρ0 (step1_collarFixedThinScalar_bounds hρ1 p.1.1).1).le hsc_pos.le
    have hrat1 : ratio ≤ 1 := (div_le_one hsc_pos).mpr hsc_le
    let q : StandardHandle := (p.1, ⟨ratio • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hrat0]; nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
    refine ⟨handleToEuc4 q, ⟨q, hp, rfl⟩, ?_⟩
    change S.baseMap (baseNormalScale4D (step1_collarFixedThinScalar δ₂ ρ) (handleToEuc4 q)) =
      S.baseMap (baseNormalScale4D (step1_collarFixedThinScalar δ₁ ρ) (handleToEuc4 p))
    congr 1; unfold baseNormalScale4D handleToEuc4
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, q, ratio]
    rw [smul_smul, mul_div_cancel₀ _ hsc_pos.ne']
  · exact Or.inr hyT

set_option maxHeartbeats 2400000 in
/-- **Exterior Duals `(T_ext, D_ext)` with `thinNormal`-Preserving `G_kept`**:
Upgrades `p1bStep3A_exterior_TMinus_coreAvoid` so that `G_kept.stage` is **literally**
`G_A.stage.thinNormal ρ_A ...` (using `step1_collarFixedThinScalar δ_A_new ρ_A` with
`δ_A_new ≤ δ_A / 4`), preserving `genus`, `coreSurface`, outer collar standardization `hGA_col`,
and torus handle normal scaling `torusNormalScale ρ_A`, while `G_kept.bodyCarrier` is 100% disjoint
from `T_ext.bodyCarrier ∪ Set.range D_ext.disc.framing` and `G_kept` stays inside
`G_A.carrier ∪ V_thin` (for any open `V_thin ⊇ ⋃ l, G_A.stage.torusMap l '' modelPuncturedTorus4D`)! -/
theorem close3A_exterior_TMinus_with_thinNormal_kept_GA
    {K : Set M} {b_S : FramedDiskBoundary M K} {a : ℕ}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus)
    (G_A : SmoothModelGrope4D (S.toThickened.basisA j) (a + 1))
    (S_B : SmoothModelSurfaceStage4D (S.toThickened.basisB j))
    {δ_A Λ_A δ_B Λ_B : ℝ}
    (hδA0 : 0 < δ_A) (hδA8 : δ_A ≤ 1 / 8) (hΛA0 : 0 < Λ_A) (hΛA2 : Λ_A ≤ 1 / 2)
    (hδB0 : 0 < δ_B) (hδB8 : δ_B ≤ 1 / 8) (hΛB0 : 0 < Λ_B) (hΛB2 : Λ_B ≤ 1 / 2)
    (hGA_col : ∀ p : StandardHandle, 1 - δ_A / 4 ≤ ‖(p.1 : Euc2)‖ →
      G_A.stage.baseMap (handleToEuc4 p) =
        S.torusMap j (extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 p))))
    (hSB_col : ∀ p : StandardHandle, 1 - δ_B / 4 ≤ ‖(p.1 : Euc2)‖ →
      S_B.baseMap (handleToEuc4 p) =
        S.torusMap j (extBasisModel4D true (collarLinMap Λ_B (handleToEuc4 p))))
    (hGA_inter_S : SmoothModelGrope4D.bodyCarrier G_A ∩ S.toThickened.thickening =
      Set.range (S.toThickened.basisA j).map)
    (hSB_inter_S : S_B.toThickened.thickening ∩ S.toThickened.thickening =
      Set.range (S.toThickened.basisB j).map)
    (hGA_disj_SB : Disjoint (SmoothModelGrope4D.bodyCarrier G_A) S_B.toThickened.thickening)
    (hGA_openCaps_disj : Disjoint (SmoothModelGrope4D.openCapsCarrier G_A)
      (S.toThickened.thickening ∪ SmoothModelGrope4D.bodyCarrier G_A))
    {ε_max α ρ : ℝ} (hεmax : 0 < ε_max)
    (hα0 : 0 < α) (hα : α ≤ gropeShiftBound (a + 1))
    (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 8)
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K)
    (hVamb_openCaps : Disjoint V_amb (SmoothModelGrope4D.openCapsCarrier G_A))
    (A_avoid : Set M) (hA_closed : IsClosed A_avoid)
    (hA_disj_tor : Disjoint A_avoid (S.torusMap j '' modelPuncturedTorus4D))
    (V_thin : Set M) (hVthin_open : IsOpen V_thin)
    (hVthin_tor : ∀ l : Fin G_A.stage.toThickened.genus, G_A.stage.torusMap l '' modelPuncturedTorus4D ⊆ V_thin)
    (hVthin_K : Disjoint V_thin K)
    (hVthin_disj_S : Disjoint V_thin S.toThickened.thickening)
    (hVthin_disj_SB : Disjoint V_thin S_B.toThickened.thickening)
    (hVthin_disj_openCaps : a ≠ 0 → Disjoint V_thin (SmoothModelGrope4D.openCapsCarrier G_A)) :
    ∃ (ε δ_B' : ℝ) (b_ext : FramedDiskBoundary M K)
      (δ_A_new ρ_A : ℝ) (_ : 0 < δ_A_new) (_ : δ_A_new ≤ 1 / 8)
      (_ : 0 < ρ_A) (_ : ρ_A ≤ 1 / 2)
      (G_kept : SmoothModelGrope4D (S.toThickened.basisA j) (a + 1))
      (T_ext : SmoothModelGrope4D b_ext (a + 1))
      (D_ext : SmoothCap4D b_ext),
      0 < ε ∧ ε ≤ ε_max ∧ ε ≤ 1 / 8 ∧ 0 < δ_B' ∧ δ_B' ≤ δ_B / 4 ∧ ε / Λ_B ≤ δ_B' / 2 ∧
      δ_A_new ≤ δ_A / 4 ∧
      Close3AStageThinOf G_A.stage G_kept.stage ρ_A ∧
      (∀ p : StandardHandle, 1 - δ_A_new / 4 ≤ ‖(p.1 : Euc2)‖ →
        G_kept.stage.baseMap (handleToEuc4 p) =
          S.torusMap j (extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 p)))) ∧
      SmoothModelGrope4D.bodyCarrier G_kept ⊆ SmoothModelGrope4D.bodyCarrier G_A ∪ V_thin ∧
      (a = 0 → SmoothModelGrope4D.bodyCarrier G_kept ⊆ SmoothModelGrope4D.bodyCarrier G_A) ∧
      SmoothModelGrope4D.capsCarrier G_kept ⊆ SmoothModelGrope4D.capsCarrier G_A ∪ V_thin ∧
      SmoothModelGrope4D.openCapsCarrier G_kept ⊆ SmoothModelGrope4D.openCapsCarrier G_A ∪ V_thin ∧
      SmoothModelGrope4D.bodyCarrier G_kept ∩ S.toThickened.thickening =
        Set.range (S.toThickened.basisA j).map ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier G_kept) S_B.toThickened.thickening ∧
      Disjoint (SmoothModelGrope4D.openCapsCarrier G_kept)
        (S.toThickened.thickening ∪ SmoothModelGrope4D.bodyCarrier G_kept) ∧
      Disjoint (SmoothModelGrope4D.capsCarrier G_kept)
        (SmoothModelGrope4D.bodyCarrier T_ext ∪ Set.range D_ext.disc.framing) ∧
      Disjoint (SmoothModelGrope4D.openCapsCarrier T_ext) (SmoothModelGrope4D.bodyCarrier G_kept) ∧
      SmoothModelGrope4D.bodyCarrier T_ext ⊆ SmoothModelGrope4D.bodyCarrier G_A ∪ (V_amb \ (S.toThickened.thickening ∪ A_avoid)) ∧
      SmoothModelGrope4D.capsCarrier T_ext ⊆ SmoothModelGrope4D.capsCarrier G_A ∧
      SmoothModelGrope4D.openCapsCarrier T_ext ⊆ SmoothModelGrope4D.openCapsCarrier G_A ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) (SmoothModelGrope4D.bodyCarrier G_kept) ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) S.toThickened.thickening ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) S_B.toThickened.thickening ∧
      SmoothModelGrope4D.bodyCarrier T_ext ∩ Set.range D_ext.disc.framing = Set.range b_ext.map ∧
      Set.InjOn D_ext.disc.framing Set.univ ∧
      Set.range D_ext.disc.framing ⊆ V_amb \ (S.toThickened.thickening ∪ A_avoid) ∧
      Disjoint (Set.range D_ext.disc.framing) (SmoothModelGrope4D.bodyCarrier G_kept) ∧
      (∀ l : Fin S_B.toThickened.genus,
        Disjoint (Set.range D_ext.disc.framing) (S_B.torusMap l '' modelPuncturedTorus4D)) ∧
      (∀ p : StandardHandle,
        D_ext.disc.framing p = S.torusMap j (extLinkingAnnulus4D ε α ρ (extAffMerid (handleToEuc4 p)))) ∧
      (∀ (s : ℝ) (hs : |s| ≤ 1 / 8),
        let u_h := extMeridHitPt ε Λ_B ρ s
        let v_s : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], mem_closedBall_zero_iff.mpr (close3A_norm_zero_s_le_one hs)⟩
        1 - δ_B' < ‖u_h‖ ∧ ‖u_h‖ < 1 ∧
        D_ext.disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, v_s) =
          S_B.baseMap (euc2ProdToEuc4 (u_h, 0)) ∧
        (∀ (x : ClosedD2) (y : M), y ∈ S_B.toThickened.coreSurface →
          D_ext.disc.framing (x, v_s) = y →
          x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = S_B.baseMap (euc2ProdToEuc4 (u_h, 0))) ∧
        IsManifoldTransverseAt 4
          (fun x : Euc2 => S.torusMap j (extLinkingAnnulus4D ε α ρ
            (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))))
          (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_h) := by
  classical
  have hα16 : α ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)
  -- Step 1: Build `(T_ext, D_ext)` avoiding `Z_core := close3A_gropeZeroV1Slice G_A`!
  obtain ⟨ε, δ_B', b_ext, T_ext, D_ext, hε0, hεmax', hε8, hδB'0, hδB'4, hεΛB,
      hT_body_raw, hT_caps, hT_open, hT_Z, _hT_caps_Z, hT_S, hT_SB, hT_D, hD_inj, hD_sub_raw, hD_Z, hD_SB_raw, hD_eq, hD_hits⟩ :=
    p1bStep3A_exterior_TMinus_coreAvoid S j G_A S_B hδA0 hδA8 hΛA0 hΛA2 hδB0 hδB8 hΛB0 hΛB2
      hGA_col hSB_col hGA_inter_S hSB_inter_S hGA_disj_SB hGA_openCaps_disj
      hεmax hα0 hα hρ0 hρ V_amb hVamb_open hVamb_tor hVamb_K hVamb_openCaps A_avoid hA_closed hA_disj_tor
      (close3A_gropeZeroV1Slice G_A) (close3A_gropeZeroV1Slice_compact G_A).isClosed
      (close3A_gropeZeroV1Slice_disj_Kproj S j G_A hGA_inter_S hα0 hα16 hρ0 hρ)
      (fun {c} hc0 hc {β} hβ0 hβ hρs =>
        close3A_gropeZeroV1Slice_disj_subGropeRot G_A hc0 hc hβ0 hβ hρ0 hρs)
  have hT_body : SmoothModelGrope4D.bodyCarrier T_ext ⊆
      SmoothModelGrope4D.bodyCarrier G_A ∪ (V_amb \ (S.toThickened.thickening ∪ A_avoid)) :=
    hT_body_raw.trans (union_subset_union_right _ (sdiff_subset_sdiff_right subset_union_left))
  have hD_sub : Set.range D_ext.disc.framing ⊆ V_amb \ (S.toThickened.thickening ∪ A_avoid) :=
    hD_sub_raw.trans (sdiff_subset_sdiff_right subset_union_left)
  have hD_SB : ∀ l : Fin S_B.toThickened.genus,
      Disjoint (Set.range D_ext.disc.framing) (S_B.torusMap l '' modelPuncturedTorus4D) := fun l =>
    hD_SB_raw.mono_right ((subset_iUnion (fun r => S_B.torusMap r '' modelPuncturedTorus4D) l).trans subset_union_right)
  let A_TD : Set M := SmoothModelGrope4D.bodyCarrier T_ext ∪ Set.range D_ext.disc.framing
  have hATD_cl : IsClosed A_TD :=
    (SmoothModelGrope4D.isCompact_bodyCarrier T_ext).isClosed.union
      (isCompact_range D_ext.disc.framing.continuous).isClosed
  have hATD_disj_Z : Disjoint A_TD (close3A_gropeZeroV1Slice G_A) :=
    Disjoint.union_left hT_Z hD_Z
  have hATD_disj_S : Disjoint A_TD S.toThickened.thickening :=
    Disjoint.union_left hT_S (Disjoint.mono_left hD_sub
      (Set.disjoint_left.mpr fun _ h hS => h.2 (Or.inl hS)))
  have hATD_disj_bA : Disjoint A_TD (Set.range (S.toThickened.basisA j).map) :=
    hATD_disj_S.mono_right (S.toThickened.basisA_subset j)
  -- Step 2: Normal-thin `G_A.stage` via `step1_thinNormal_disj_closed`, avoiding `A_TD`!
  obtain ⟨δ_raw, ρ_max, hδr0, hδr8, hρmax0, hρmax_half, hThinProp⟩ :=
    step1_thinNormal_disj_closed G_A.stage A_TD hATD_cl
      (hATD_disj_Z.symm.mono_left (subset_union_left.trans subset_union_left))
      hATD_disj_bA.symm
  -- Shrink `δ_A_new ≤ min δ_raw (δ_A / 4)`? Note `step1_thinNormal_disj_closed` gives `δ_raw` where
  -- `step1_collarFixedThinScalar δ_raw ρ` is used; wait: if `δ_raw > δ_A / 4`, `1 - δ_A / 4 ≤ ‖u‖` implies
  -- `1 - δ_raw ≤ ‖u‖`! So `step1_collarFixedThinScalar δ_raw ρ u = 1` on `1 - min δ_raw (δ_A / 4) ≤ ‖u‖`!
  -- Wait: we stated `δ_A_new ≤ δ_A / 4` and `G_kept.stage = G_A.stage.thinNormal ... δ_A_new ...`.
  -- Notice: if we take `δ_A_new := min δ_raw (δ_A / 4)`, is `G_A.stage.thinNormal ρ_A (step1_collarFixedThinScalar δ_A_new ρ_A)`
  -- STILL disjoint from `A_TD`? YES, because `step1_collarFixedThinScalar δ_A_new ρ_A u ≤ step1_collarFixedThinScalar δ_raw ρ_A u`
  -- on `1 - 2 * δ_raw ≤ ‖u‖` and `= ρ_A` on `‖u‖ ≤ 1 - 2 * δ_raw`, so the thickening is a SUBSET of the `δ_raw` thickening!!
  let δ_A_new : ℝ := min δ_raw (δ_A / 4)
  have hδAn0 : 0 < δ_A_new := lt_min hδr0 (by positivity)
  have hδAn_raw : δ_A_new ≤ δ_raw := min_le_left _ _
  have hδAn_4 : δ_A_new ≤ δ_A / 4 := min_le_right _ _
  have hδAn8 : δ_A_new ≤ 1 / 8 := hδAn_raw.trans hδr8
  let ρ_A : ℝ := min (ρ_max / 2) (1 / 4)
  have hρA0 : 0 < ρ_A := lt_min (half_pos hρmax0) (by norm_num)
  have hρA_le : ρ_A ≤ ρ_max := (min_le_left _ _).trans (half_le_self hρmax0.le)
  have hρA_half : ρ_A ≤ 1 / 2 := hρA_le.trans hρmax_half
  obtain ⟨hSraw_disj, h2ρ_disj⟩ := hThinProp ρ_A hρA0 hρA_le
  let S_thin := G_A.stage.thinNormal ρ_A hρA0 (by linarith)
    (step1_collarFixedThinScalar δ_A_new ρ_A) (contDiff_step1_collarFixedThinScalar δ_A_new ρ_A)
    (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).1)
    (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).2)
    (step1_collarFixedThinScalar_bdy hδAn0 (by linarith))
    (step1_collarFixedThinScalar_seam G_A.stage.genus_pos hδAn0 hδAn8)
  have hSthin_sub_Sraw : S_thin.toThickened.thickening ⊆
      (G_A.stage.thinNormal ρ_A hρA0 (by linarith)
        (step1_collarFixedThinScalar δ_raw ρ_A) (contDiff_step1_collarFixedThinScalar δ_raw ρ_A)
        (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).1)
        (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).2)
        (step1_collarFixedThinScalar_bdy hδr0 (by linarith))
        (step1_collarFixedThinScalar_seam G_A.stage.genus_pos hδr0 hδr8)).toThickened.thickening :=
    close3A_thinNormal_mono_delta G_A.stage hδAn0 hδAn_raw hδr8 hρA0 (by linarith)
  have hSthin_disj_ATD : Disjoint S_thin.toThickened.thickening A_TD := hSraw_disj.mono_left hSthin_sub_Sraw
  have hSthin_col : ∀ p : StandardHandle, 1 - δ_A_new / 4 ≤ ‖(p.1 : Euc2)‖ →
      S_thin.baseMap (handleToEuc4 p) =
        S.torusMap j (extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 p))) := by
    intro p hp
    have h1 : step1_collarFixedThinScalar δ_A_new ρ_A p.1.1 = 1 :=
      step1_collarFixedThinScalar_eq_one hδAn0 (by linarith) (by linarith)
    change G_A.stage.baseMap (baseNormalScale4D (step1_collarFixedThinScalar δ_A_new ρ_A) (handleToEuc4 p)) = _
    have hb : baseNormalScale4D (step1_collarFixedThinScalar δ_A_new ρ_A) (handleToEuc4 p) = handleToEuc4 p := by
      unfold baseNormalScale4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4, h1, one_smul]
    rw [hb]; exact hGA_col p (by linarith)
  have hATD_disj_openCaps : Disjoint A_TD (SmoothModelGrope4D.openCapsCarrier G_A) :=
    Disjoint.union_left
      (Disjoint.mono_left hT_body
        (Disjoint.union_left (hGA_openCaps_disj.symm.mono_left subset_union_right)
          (hVamb_openCaps.mono_left sdiff_subset)))
      (hVamb_openCaps.mono_left (hD_sub.trans sdiff_subset))
  -- Step 3: Build `G_kept` with `G_kept.stage = S_thin` avoiding `A_TD`!
  obtain ⟨G_kept, hGkept_stage, hGkept_body, hGkept_body0, hGkept_caps, hGkept_open,
      hGkept_open_body, hGkept_ATD, hGkept_caps_ATD⟩ :=
    close3A_build_thinNormal_kept_GA G_A (hGA_openCaps_disj.mono_right subset_union_right)
      hδAn0 hδAn8 hρA0 hρA_half A_TD hATD_cl hATD_disj_Z hATD_disj_openCaps
      hSthin_disj_ATD h2ρ_disj V_thin hVthin_open hVthin_tor hVthin_K hVthin_disj_openCaps
  have hGkept_thin : Close3AStageThinOf G_A.stage G_kept.stage ρ_A := by
    rw [hGkept_stage]
    exact Close3AStageThinOf.of_thinNormal G_A.stage hρA0 (by linarith) _ _ _ _ _
  have hTopen_disj_Gkept : Disjoint (SmoothModelGrope4D.openCapsCarrier T_ext)
      (SmoothModelGrope4D.bodyCarrier G_kept) := by
    by_cases ha0 : a = 0
    · exact Disjoint.mono hT_open (hGkept_body0 ha0) (hGA_openCaps_disj.mono_right subset_union_right)
    · exact Disjoint.mono hT_open hGkept_body
        (Disjoint.union_right (hGA_openCaps_disj.mono_right subset_union_right)
          (hVthin_disj_openCaps ha0).symm)
  have hGkept_inter_S : SmoothModelGrope4D.bodyCarrier G_kept ∩ S.toThickened.thickening =
      Set.range (S.toThickened.basisA j).map := by
    apply Subset.antisymm
    · rintro y ⟨hyG, hyS⟩
      rcases hGkept_body hyG with hyGA | hyV
      · exact hGA_inter_S ▸ ⟨hyGA, hyS⟩
      · exact (Set.disjoint_left.mp hVthin_disj_S hyV hyS).elim
    · intro y hy
      refine ⟨?_, S.toThickened.basisA_subset j hy⟩
      exact Or.inl (Or.inl (G_kept.stage.toThickened.bdry_subset hy))
  have hGkept_disj_SB : Disjoint (SmoothModelGrope4D.bodyCarrier G_kept) S_B.toThickened.thickening :=
    Disjoint.mono_left hGkept_body (Disjoint.union_left hGA_disj_SB hVthin_disj_SB)
  have hGkept_open_disj : Disjoint (SmoothModelGrope4D.openCapsCarrier G_kept)
      (S.toThickened.thickening ∪ SmoothModelGrope4D.bodyCarrier G_kept) :=
    Disjoint.union_right
      (Disjoint.mono_left hGkept_open
        (Disjoint.union_left (hGA_openCaps_disj.mono_right subset_union_left) hVthin_disj_S))
      hGkept_open_body
  exact ⟨ε, δ_B', b_ext, δ_A_new, ρ_A, hδAn0, hδAn8, hρA0, hρA_half, G_kept, T_ext, D_ext,
    hε0, hεmax', hε8, hδB'0, hδB'4, hεΛB, hδAn_4, hGkept_thin,
    fun p hp => by rw [hGkept_stage]; exact hSthin_col p hp,
    hGkept_body, hGkept_body0, hGkept_caps, hGkept_open, hGkept_inter_S, hGkept_disj_SB,
    hGkept_open_disj, hGkept_caps_ATD, hTopen_disj_Gkept,
    hT_body, hT_caps, hT_open,
    (hGkept_ATD.mono_right subset_union_left).symm, hT_S, hT_SB, hT_D, hD_inj, hD_sub,
    (hGkept_ATD.mono_right subset_union_right).symm, hD_SB, hD_eq, hD_hits⟩

end CoreAvoidKeptGA

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.close3A_gropeZeroV1Slice_disj_Kproj
#print axioms Poincare4DModern.Core.close3A_gropeZeroV1Slice_disj_subGropeRot
#print axioms Poincare4DModern.Core.close3A_subGrope_zero_shrinks_to_zeroV1
#print axioms Poincare4DModern.Core.close3A_exterior_TMinus_with_thinNormal_kept_GA

