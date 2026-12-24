import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B2_ParTorusExactWall4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_06A0_TrimTorusAndSeamStrip4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# R2B_05B3A — Unconditional Stage-1 Seam, Along-Path, and `b_B`-Free Ortho Meridian Caps (4D)

Exports:
1. `r2b_stage1_torus_normal_shell_avoids_self`:
   Universal `∃ ε_self > 0` so `(S1.t l).torusMap j (torusThickMap q.1 q.2 ((1 + ε) • w))`
   lies in `torusOpenDom j` and avoids ALL of `(S1.T l).stage.toThickened.thickening` for every
   `q ∈ torusPunctured2D`, `w : BoundaryS1`, and `0 < ε ≤ ε_self`.
2. `r2b_stage1_seam_meridian_cap_uncond`:
   Unconditional Stage-1 meridian cap at ANY seam point `(θ_s, φ_s) ∈ torusPuncturedBdry`,
   avoiding `K_avoid ∪ (S1.T l).stage.toThickened.thickening` inside open `U_shell`, for ANY
   closed `K_avoid` disjoint from `swarmRetainedBase ∪ Set.range (S'.sphere l).core`
   (may include `v0AllCapBdy Qv`!).
3. `r2b_stage1_torus_meridian_cap_along_path`:
   Slides `r2b_stage1_seam_meridian_cap_uncond` along ANY given continuous path
   `γ : C(unitInterval, BoundaryS1 × BoundaryS1)` inside `torusPunctured2D` to `torusPuncturedBdry`
   whose `(1 + ε)`-normal tube avoids `K_avoid` inside `U_shell`.
4. `r2b_stage1_ortho_meridian_cap_nobB_A` (at `(r2bNegOrthoS1, torusBaseE0)`) &
   `r2b_stage1_ortho_meridian_cap_nobB_B` (at `(torusBaseE0, s32cOrthoS1)`):
   100% `v6StepDKbB Qv`-free Stage-1 meridian caps along the exact straight paths
   `r2bOrthoPathA` and `r2bOrthoPathB` (staying in `θ 0 ≥ 0, φ 0 ≥ 0`, hence avoiding `basisA/B`!).
-/

noncomputable section

namespace Poincare4DModern.Core

open Poincare4DModern.DiffTop
open scoped Manifold Topology ContDiff unitInterval

section SeamAndPathCaps

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Inclusion `v6StepDKbB Qv ⊆ v0AllCapBdy Qv`. -/
lemma r2b_v6StepDKbB_subset_v0AllCapBdy
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) :
    v6StepDKbB Qv ⊆ v0AllCapBdy Qv := by
  rintro y hy
  rcases Set.mem_iUnion.mp hy with ⟨m, hm⟩
  exact Set.mem_iUnion.mpr ⟨m, Or.inr hm⟩

/-- Base unit vector `(1, 0) ∈ BoundaryS1`. -/
def r2bBaseE0S1 : BoundaryS1 :=
  ⟨torusBaseE0, by rw [mem_sphere_zero_iff_norm, norm_torusBaseE0]⟩

/-- Lower orthogonal unit vector `(0, -1) = rotAngle2D (-π/2) e₀ ∈ BoundaryS1`. -/
def r2bNegOrthoS1 : BoundaryS1 :=
  ⟨rotAngle2D (-(Real.pi / 2)) torusBaseE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩

lemma r2bNegOrthoS1_coords :
    (r2bNegOrthoS1 : Euc 2) 0 = 0 ∧ (r2bNegOrthoS1 : Euc 2) 1 = -1 := by
  constructor <;> simp [r2bNegOrthoS1, rotAngle2D_torusBaseE0]

private lemma r2b_euc2ProdToEuc4_sub (a b c d : Euc 2) :
    euc2ProdToEuc4 (a, b) - euc2ProdToEuc4 (c, d) = euc2ProdToEuc4 (a - c, b - d) :=
  (map_sub euc2ProdToEuc4CLM (a, b) (c, d)).symm

private lemma r2b_norm_torusThickMap_sub_v (θ φ : BoundaryS1) (v₁ v₂ : Euc 2) :
    ‖torusThickMap θ.1 φ.1 v₁ - torusThickMap θ.1 φ.1 v₂‖ ≤ (1 / 2 : ℝ) * ‖v₁ - v₂‖ := by
  unfold torusThickMap; rw [r2b_euc2ProdToEuc4_sub]
  have hsq : ∀ a b : Euc 2, ‖euc2ProdToEuc4 (a, b)‖ ≤ ‖a‖ + ‖b‖ := fun a b => by
    have h : ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
    nlinarith [norm_nonneg (euc2ProdToEuc4 (a, b)), norm_nonneg a, norm_nonneg b]
  have hf : (1 + (1 / 4 : ℝ) * v₁ 0) • θ.1 - (1 + (1 / 4 : ℝ) * v₂ 0) • θ.1 =
      ((1 / 4 : ℝ) * (v₁ - v₂) 0) • θ.1 := by rw [← sub_smul]; congr 1; simp [PiLp.sub_apply]; ring
  have hs : (1 + (1 / 4 : ℝ) * v₁ 1) • φ.1 - (1 + (1 / 4 : ℝ) * v₂ 1) • φ.1 =
      ((1 / 4 : ℝ) * (v₁ - v₂) 1) • φ.1 := by rw [← sub_smul]; congr 1; simp [PiLp.sub_apply]; ring
  rw [hf, hs]
  have h1 := hsq (((1 / 4 : ℝ) * (v₁ - v₂) 0) • θ.1) (((1 / 4 : ℝ) * (v₁ - v₂) 1) • φ.1)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    norm_eq_one_of_boundaryS1 θ, norm_eq_one_of_boundaryS1 φ, mul_one, mul_one,
    abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h1
  have c0 : |(v₁ - v₂) 0| ≤ ‖v₁ - v₂‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v₁ - v₂) 0
  have c1 : |(v₁ - v₂) 1| ≤ ‖v₁ - v₂‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v₁ - v₂) 1
  linarith

private lemma r2b_puncture_gap_lt {u_m u_j x : Euc 2} {δ_m δ_j : ℝ}
    (hgap : δ_m + δ_j < ‖u_m - u_j‖) (hx : ‖x - u_j‖ = δ_j) :
    δ_m < ‖x - u_m‖ := by
  have htri := norm_sub_norm_le (u_m - u_j) (x - u_j)
  have heq : (u_m - u_j) - (x - u_j) = u_m - x := by abel
  rw [heq, norm_sub_rev u_m x, hx] at htri
  linarith

lemma r2b_rotAngle2D_dist_sq_base (t : ℝ) :
    ‖rotAngle2D t torusBaseE0 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos t := by
  rw [rotAngle2D_torusBaseE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_zero, Real.norm_eq_abs, sq_abs]
  have hcs := Real.cos_sq_add_sin_sq t
  nlinarith

/-- Exact seam angle `t_s = 2 * arcsin (1/8)` so `‖rotAngle2D (±t_s) e₀ - e₀‖^2 = 1/16`. -/
def r2bSeamAngle : ℝ := 2 * Real.arcsin (1 / 8)

lemma r2bSeamAngle_bounds : 0 < r2bSeamAngle ∧ r2bSeamAngle < Real.pi / 2 := by
  unfold r2bSeamAngle
  have h0 : (0 : ℝ) < Real.arcsin (1 / 8) := Real.arcsin_pos.mpr (by norm_num)
  have h1 : Real.arcsin (1 / 8) < Real.pi / 4 := by
    rw [← Real.arcsin_sin (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 4)
      (by linarith [Real.pi_pos] : Real.pi / 4 ≤ Real.pi / 2)]
    refine Real.arcsin_lt_arcsin (by norm_num) ?_ (Real.sin_le_one _)
    rw [Real.sin_pi_div_four]
    have hsq2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  exact ⟨by linarith, by linarith⟩

lemma r2b_rotAngle2D_seamAngle_dist_sq :
    ‖rotAngle2D r2bSeamAngle torusBaseE0 - torusBaseE0‖ ^ 2 = 1 / 16 ∧
    ‖rotAngle2D (-r2bSeamAngle) torusBaseE0 - torusBaseE0‖ ^ 2 = 1 / 16 := by
  have hcos : Real.cos r2bSeamAngle = 31 / 32 := by
    unfold r2bSeamAngle
    rw [Real.cos_two_mul', Real.sin_arcsin (by norm_num) (by norm_num)]
    have hcs := Real.cos_sq_add_sin_sq (Real.arcsin (1 / 8))
    rw [Real.sin_arcsin (by norm_num) (by norm_num)] at hcs
    linarith
  constructor
  · rw [r2b_rotAngle2D_dist_sq_base, hcos]; norm_num
  · rw [r2b_rotAngle2D_dist_sq_base, Real.cos_neg, hcos]; norm_num

/-- Explicit straight `b_B`-free path `γ_A` from `(r2bNegOrthoS1, e₀)` to `torusPuncturedBdry`. -/
def r2bOrthoPathA : C(unitInterval, BoundaryS1 × BoundaryS1) :=
  ⟨fun s => (r2bUnitCircle (-(1 - (s : ℝ)) * (Real.pi / 2) - (s : ℝ) * r2bSeamAngle), r2bBaseE0S1),
   (r2bUnitCircle_continuous.comp
      (((continuous_const.sub continuous_subtype_val).neg.mul continuous_const).sub
        (continuous_subtype_val.mul continuous_const))).prodMk continuous_const⟩

/-- Explicit straight `b_B`-free path `γ_B` from `(e₀, s32cOrthoS1)` to `torusPuncturedBdry`. -/
def r2bOrthoPathB : C(unitInterval, BoundaryS1 × BoundaryS1) :=
  ⟨fun s => (r2bBaseE0S1, r2bUnitCircle ((1 - (s : ℝ)) * (Real.pi / 2) + (s : ℝ) * r2bSeamAngle)),
   continuous_const.prodMk
     (r2bUnitCircle_continuous.comp
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)))⟩

lemma r2bOrthoPathA_props :
    r2bOrthoPathA 0 = (r2bNegOrthoS1, r2bBaseE0S1) ∧
    r2bOrthoPathA 1 ∈ torusPuncturedBdry ∧
    (∀ s : unitInterval, r2bOrthoPathA s ∈ torusPunctured2D) ∧
    (∀ s : unitInterval, ∃ t : ℝ, -Real.pi / 2 ≤ t ∧ t ≤ 0 ∧
      (r2bOrthoPathA s).1.1 = rotAngle2D t torusBaseE0) := by
  obtain ⟨ht0, ht1⟩ := r2bSeamAngle_bounds
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Prod.ext
    · apply Subtype.ext; simp [r2bOrthoPathA, r2bNegOrthoS1, r2bUnitCircle]
    · rfl
  · change ‖(r2bOrthoPathA 1).1.1 - torusBaseE0‖ ^ 2 + ‖torusBaseE0 - torusBaseE0‖ ^ 2 = 1 / 16
    rw [sub_self, norm_zero, zero_pow two_ne_zero, add_zero]
    simpa [r2bOrthoPathA, r2bUnitCircle] using r2b_rotAngle2D_seamAngle_dist_sq.2
  · intro s
    let t : ℝ := -(1 - (s : ℝ)) * (Real.pi / 2) - (s : ℝ) * r2bSeamAngle
    have ht_lo : -(Real.pi / 2) ≤ t := by
      dsimp only [t]; nlinarith [s.2.1, s.2.2]
    have ht_hi : t ≤ -r2bSeamAngle := by
      dsimp only [t]; nlinarith [s.2.1, s.2.2]
    change (1 / 16 : ℝ) ≤ ‖rotAngle2D t torusBaseE0 - torusBaseE0‖ ^ 2 + ‖torusBaseE0 - torusBaseE0‖ ^ 2
    rw [sub_self, norm_zero, zero_pow two_ne_zero, add_zero, r2b_rotAngle2D_dist_sq_base]
    have hcm : Real.cos t ≤ Real.cos r2bSeamAngle := by
      rw [← Real.cos_neg t]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ (by linarith)
    have hcs := r2b_rotAngle2D_seamAngle_dist_sq.1
    rw [r2b_rotAngle2D_dist_sq_base] at hcs
    linarith
  · intro s
    let t : ℝ := -(1 - (s : ℝ)) * (Real.pi / 2) - (s : ℝ) * r2bSeamAngle
    exact ⟨t, by dsimp only [t]; nlinarith [s.2.1, s.2.2],
      by dsimp only [t]; nlinarith [s.2.1, s.2.2], rfl⟩

lemma r2bOrthoPathB_props :
    r2bOrthoPathB 0 = (r2bBaseE0S1, s32cOrthoS1) ∧
    r2bOrthoPathB 1 ∈ torusPuncturedBdry ∧
    (∀ s : unitInterval, r2bOrthoPathB s ∈ torusPunctured2D) ∧
    (∀ s : unitInterval, (r2bOrthoPathB s).1.1 = rotAngle2D 0 torusBaseE0) := by
  obtain ⟨ht0, ht1⟩ := r2bSeamAngle_bounds
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Prod.ext
    · rfl
    · apply Subtype.ext; ext i; fin_cases i <;> simp [r2bOrthoPathB, s32cOrthoS1, r2bUnitCircle, rotAngle2D_torusBaseE0]
  · change ‖torusBaseE0 - torusBaseE0‖ ^ 2 + ‖(r2bOrthoPathB 1).2.1 - torusBaseE0‖ ^ 2 = 1 / 16
    rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
    simpa [r2bOrthoPathB, r2bUnitCircle] using r2b_rotAngle2D_seamAngle_dist_sq.1
  · intro s
    let t : ℝ := (1 - (s : ℝ)) * (Real.pi / 2) + (s : ℝ) * r2bSeamAngle
    have ht_lo : r2bSeamAngle ≤ t := by dsimp only [t]; nlinarith [s.2.1, s.2.2]
    have ht_hi : t ≤ Real.pi / 2 := by dsimp only [t]; nlinarith [s.2.1, s.2.2]
    change (1 / 16 : ℝ) ≤ ‖torusBaseE0 - torusBaseE0‖ ^ 2 + ‖rotAngle2D t torusBaseE0 - torusBaseE0‖ ^ 2
    rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add, r2b_rotAngle2D_dist_sq_base]
    have hcm : Real.cos t ≤ Real.cos r2bSeamAngle :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ht_lo
    have hcs := r2b_rotAngle2D_seamAngle_dist_sq.1
    rw [r2b_rotAngle2D_dist_sq_base] at hcs
    linarith
  · intro _; rw [rotAngle2D_torusBaseE0]; ext i; fin_cases i <;> simp [r2bOrthoPathB, r2bBaseE0S1, torusBaseE0]

private lemma r2b_stage1_Aret_helpers
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) :
    let A_ret : Set (Euc 2) :=
      {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖u - (S1.C l).u m‖}
    IsCompact A_ret ∧
    euc2ProdToEuc4 '' (A_ret ×ˢ ClosedD2) =
      handleToEuc4 '' {p : StandardHandle |
        ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖} ∧
    (S1.B.base l).F (S1.ρ l) '' (euc2ProdToEuc4 '' (A_ret ×ˢ ClosedD2)) =
      S1.B.swarmRetainedBase S1.ρ l := by
  intro A_ret
  have hcl : IsClosed A_ret := by
    have hEq : A_ret = {u : Euc 2 | ‖u‖ ≤ 1} ∩
        ⋂ m : Fin (S1.C l).g, {u : Euc 2 | (S1.δ l).1 m ≤ ‖u - (S1.C l).u m‖} := by
      ext u; simp [A_ret]
    rw [hEq]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iInter fun m => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hcpt : IsCompact A_ret :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hcl fun _ hu =>
      mem_closedBall_zero_iff.mpr hu.1
  have hKe : euc2ProdToEuc4 '' (A_ret ×ˢ ClosedD2) =
      handleToEuc4 '' {p : StandardHandle |
        ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖} := by
    ext z; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hum⟩, hv1⟩, rfl⟩
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv1⟩), hum, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩
  exact ⟨hcpt, hKe, by rw [hKe]; rfl⟩

private lemma r2b_seam_radial_room
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (z : BoundaryS1) :
    ∃ t_max : ℝ, 0 < t_max ∧
      ∀ t : ℝ, 0 < t → t ≤ t_max →
        ‖(S1.C l).u j + ((S1.δ l).1 j + t) • z.1‖ < 1 ∧
        ∀ m : Fin (S1.C l).g,
          (S1.δ l).1 m < ‖((S1.C l).u j + ((S1.δ l).1 j + t) • z.1) - (S1.C l).u m‖ := by
  classical
  have hz1 : ‖z.1‖ = 1 := norm_eq_one_of_boundaryS1 z
  have hδpos : 0 < (S1.δ l).1 j := (S1.C l).size_pos (S1.δ l) j
  let u_s : Euc 2 := (S1.C l).u j + (S1.δ l).1 j • z.1
  have hu_lt : ‖u_s‖ < 1 := by
    calc ‖u_s‖ ≤ ‖(S1.C l).u j‖ + ‖(S1.δ l).1 j • z.1‖ := norm_add_le _ _
      _ = ‖(S1.C l).u j‖ + (S1.δ l).1 j := by
          rw [norm_smul, Real.norm_of_nonneg hδpos.le, hz1, mul_one]
      _ < 1 := (S1.C l).size_in (S1.δ l) j
  have hgap_one : ∀ m : Fin (S1.C l).g, m ≠ j → (S1.δ l).1 m < ‖u_s - (S1.C l).u m‖ := by
    intro m hmj
    exact r2b_puncture_gap_lt ((S1.C l).size_gap (S1.δ l) hmj)
      (by dsimp only [u_s]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδpos.le, hz1, mul_one])
  let gapFun : Fin (S1.C l).g → ℝ := fun m =>
    if m = j then 1 - ‖u_s‖ else ‖u_s - (S1.C l).u m‖ - (S1.δ l).1 m
  let S_fin : Finset ℝ := insert (1 - ‖u_s‖) (Finset.univ.image gapFun)
  have hSne : S_fin.Nonempty := Finset.insert_nonempty _ _
  have hSpos : 0 < S_fin.min' hSne := by
    rw [Finset.lt_min'_iff]; intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · linarith
    · rcases Finset.mem_image.mp hx' with ⟨m, _, rfl⟩
      dsimp only [gapFun]; split_ifs with hmj
      · linarith
      · linarith [hgap_one m hmj]
  refine ⟨S_fin.min' hSne / 2, half_pos hSpos, fun t ht0 ht_le => ?_⟩
  have hshift : (S1.C l).u j + ((S1.δ l).1 j + t) • z.1 = u_s + t • z.1 := by
    dsimp only [u_s]; rw [add_smul, add_assoc]
  rw [hshift]
  have ht_bdry : t < 1 - ‖u_s‖ := by
    have hm : S_fin.min' hSne ≤ 1 - ‖u_s‖ := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    linarith
  constructor
  · calc ‖u_s + t • z.1‖ ≤ ‖u_s‖ + ‖t • z.1‖ := norm_add_le _ _
      _ = ‖u_s‖ + t := by rw [norm_smul, Real.norm_of_nonneg ht0.le, hz1, mul_one]
      _ < 1 := by linarith
  · intro m
    by_cases hmj : m = j
    · subst hmj
      rw [← hshift, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by linarith), hz1, mul_one]
      linarith
    · have hm : S_fin.min' hSne ≤ ‖u_s - (S1.C l).u m‖ - (S1.δ l).1 m := by
        have hmem : gapFun m ∈ S_fin :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem gapFun (Finset.mem_univ m))
        have hle := Finset.min'_le _ _ hmem
        dsimp only [gapFun] at hle; rw [ite_eq_right hmj] at hle; exact hle
      have htri := norm_sub_norm_le (u_s - (S1.C l).u m) (-(t • z.1))
      rw [show (u_s - (S1.C l).u m) - -(t • z.1) = u_s + t • z.1 - (S1.C l).u m by abel,
        norm_neg, norm_smul, Real.norm_of_nonneg ht0.le, hz1, mul_one] at htri
      linarith

/-- **Universal Stage-1 Torus Normal-Shell Self-Clearance (`r2b_stage1_torus_normal_shell_avoids_self`)**:
Produces `ε_self > 0` such that for ALL `q ∈ torusPunctured2D`, ALL `w : BoundaryS1`, and ALL
`0 < ε ≤ ε_self`, `torusThickMap q.1 q.2 ((1 + ε) • w)` lies in `torusOpenDom j` and its image
under `(S1.t l).torusMap j` avoids ALL of `(S1.T l).stage.toThickened.thickening`! -/
theorem r2b_stage1_torus_normal_shell_avoids_self
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
    ∃ ε_self : ℝ, 0 < ε_self ∧ ε_self ≤ 1 / 8 ∧
      ∀ (q : BoundaryS1 × BoundaryS1), q ∈ torusPunctured2D →
        ∀ (w : BoundaryS1) (ε : ℝ), 0 < ε → ε ≤ ε_self →
          torusThickMap q.1.1 q.2.1 ((1 + ε) • w.1) ∈ (S1.t l).torusOpenDom j ∧
          (S1.t l).torusMap j (torusThickMap q.1.1 q.2.1 ((1 + ε) • w.1)) ∉
            (S1.T l).stage.toThickened.thickening := by
  classical
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  obtain ⟨hAcpt, hKeq, hRet_eq⟩ := r2b_stage1_Aret_helpers Qv hLift S1 l
  let A_ret : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖u - (S1.C l).u m‖}
  have hF_dom : euc2ProdToEuc4 '' (A_ret ×ˢ ClosedD2) ⊆ (S1.B.base l).UF (S1.ρ l) := by
    rw [hKeq]; exact hOK.2.2.2.1
  have hF_inj : Set.InjOn ((S1.B.base l).F (S1.ρ l)) (euc2ProdToEuc4 '' (A_ret ×ˢ ClosedD2)) := by
    rw [hKeq]; exact hOK.2.2.2.2.1
  have hseam_in_A : ∀ z : BoundaryS1, (S1.C l).u j + (S1.δ l).1 j • z.1 ∈ A_ret := fun z => by
    have hz1 := norm_eq_one_of_boundaryS1 z
    have hδp := (S1.C l).size_pos (S1.δ l) j
    refine ⟨?_, fun m => ?_⟩
    · calc ‖(S1.C l).u j + (S1.δ l).1 j • z.1‖
          ≤ ‖(S1.C l).u j‖ + ‖(S1.δ l).1 j • z.1‖ := norm_add_le _ _
        _ = ‖(S1.C l).u j‖ + (S1.δ l).1 j := by rw [norm_smul, Real.norm_of_nonneg hδp.le, hz1, mul_one]
        _ ≤ 1 := ((S1.C l).size_in (S1.δ l) j).le
    · by_cases hmj : m = j
      · subst hmj; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδp.le, hz1, mul_one]
      · exact (r2b_puncture_gap_lt ((S1.C l).size_gap (S1.δ l) hmj)
          (by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδp.le, hz1, mul_one])).le
  have hseam_glue : ∀ (z : BoundaryS1) (v : Euc 2), ‖v‖ ≤ 1 →
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 ((S1.C l).u j + (S1.δ l).1 j • z.1, v)) =
        (S1.t l).torusMap j (torusThickMap ((S1.t l).seamParam j z).1.1.1
          ((S1.t l).seamParam j z).1.2.1 v) := fun z v hv => by
    let p_att : attachingRegion := ⟨(⟨z.1, Metric.sphere_subset_closedBall z.2⟩,
      ⟨v, mem_closedBall_zero_iff.mpr hv⟩), z.2⟩
    exact (S1.t l).hseam_glue j p_att
  have hbase_inter : ((S1.B.base l).F (S1.ρ l) '' (euc2ProdToEuc4 '' (A_ret ×ˢ ClosedD2))) ∩
      ((S1.t l).torusMap j '' modelPuncturedTorus4D) ⊆
      (S1.B.base l).F (S1.ρ l) '' (euc2ProdToEuc4 '' ({u ∈ A_ret | ‖u - (S1.C l).u j‖ = (S1.δ l).1 j} ×ˢ ClosedD2)) := by
    rw [hKeq, (S1.t l).hbase_inter_torus j]
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hpA : (p.1 : Euc 2) ∈ A_ret := by
      refine ⟨mem_closedBall_zero_iff.mp p.1.2, fun m => ?_⟩
      by_cases hmj : m = j
      · subst hmj; exact hp.ge
      · exact (r2b_puncture_gap_lt ((S1.C l).size_gap (S1.δ l) hmj) hp).le
    exact ⟨euc2ProdToEuc4 (p.1.1, p.2.1), ⟨(p.1.1, p.2.1), ⟨⟨hpA, hp⟩, p.2.2⟩, rfl⟩, rfl⟩
  have hstrip_rad : ∀ z : BoundaryS1, ∃ t_max > 0, ∀ t : ℝ, 0 < t → t ≤ t_max →
      (S1.C l).u j + ((S1.δ l).1 j + t) • z.1 ∈ A_ret := fun z => by
    obtain ⟨tm, htm0, htm⟩ := r2b_seam_radial_room Qv hLift S1 l j z
    exact ⟨tm, htm0, fun t ht0 ht => ⟨(htm t ht0 ht).1.le, fun m => ((htm t ht0 ht).2 m).le⟩⟩
  obtain ⟨ε_nb, hεnb0, hnb⟩ := s32c_torus_normal_shell_avoids_base
    hOK.1 ((S1.t l).htor_open j) hOK.2.1 ((S1.t l).htor_cd j) hOK.2.2.1 ((S1.t l).htor_bij j)
    hAcpt hF_dom hF_inj ((S1.t l).htor_dom j) ((S1.t l).htor_inj j)
    ((S1.t l).seamParam j) ((S1.C l).size_pos (S1.δ l) j)
    (fun _ hu => hu.2 j) hseam_in_A hseam_glue hbase_inter hstrip_rad
  let K_other : Set M := ⋃ m : {m : Fin (S1.C l).g // m ≠ j},
    (S1.t l).torusMap m.1 '' modelPuncturedTorus4D
  have hKother_cl : IsClosed K_other :=
    isClosed_iUnion_of_finite fun m =>
      (v0_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((S1.t l).htor_cd m.1).continuousOn.mono ((S1.t l).htor_dom m.1))).isClosed
  have hTor_sub : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ K_otherᶜ := by
    intro y hy hko
    rcases Set.mem_iUnion.mp hko with ⟨m, hm⟩
    exact Set.disjoint_left.mp ((S1.t l).htor_pw m.2.symm) hy hm
  obtain ⟨ε_o, hεo0, hεo1, ho⟩ := v0_torus_collar_clear_open Qv hLift S1 l j
    hKother_cl.isOpen_compl hTor_sub
  refine ⟨min ε_nb ε_o, lt_min hεnb0 hεo0, (min_le_right _ _).trans hεo1,
    fun q hq w ε hε0 hεle => ?_⟩
  have hεnb : ε ≤ ε_nb := hεle.trans (min_le_left _ _)
  have hεo : ε ≤ ε_o := hεle.trans (min_le_right _ _)
  obtain ⟨hdom_w, hnot_base⟩ := hnb q hq w ε hε0 hεnb
  obtain ⟨_, hinj_o, hsub_o⟩ := ho ε hε0 hεo
  have hw_rad : ‖(1 + ε) • w.1‖ = 1 + ε := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w, mul_one]
  have hz_col : torusThickMap q.1.1 q.2.1 ((1 + ε) • w.1) ∈
      (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) :=
    ⟨(q, (1 + ε) • w.1), ⟨hq, mem_closedBall_zero_iff.mpr (by rw [hw_rad]; linarith)⟩, rfl⟩
  refine ⟨hdom_w, fun hmem => ?_⟩
  rw [S1.stage1_thickening_eq l] at hmem
  rcases hmem with hbase | htor
  · rw [← hRet_eq] at hbase; exact hnot_base hbase
  · rcases Set.mem_iUnion.mp htor with ⟨m, hm⟩
    by_cases hmj : m = j
    · subst hmj
      rcases hm with ⟨z₀, hz₀, heq⟩
      have hz₀_col : z₀ ∈ (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
          (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) := by
        rcases hz₀ with ⟨⟨q₀, v₀⟩, ⟨hq₀, _⟩, rfl⟩
        exact ⟨(q₀, v₀.1), ⟨hq₀, mem_closedBall_zero_iff.mpr
          ((mem_closedBall_zero_iff.mp v₀.2).trans (by linarith))⟩, rfl⟩
      have hzeq := hinj_o hz_col hz₀_col heq.symm
      rcases hz₀ with ⟨⟨q₀, v₀⟩, ⟨_, _⟩, rfl⟩
      have hv_lt4 : ∀ u : Euc 2, ‖u‖ ≤ 2 → -4 < u 0 ∧ -4 < u 1 := fun u hu => by
        have h0 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans hu
        have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans hu
        exact ⟨by linarith [(abs_le.mp h0).1], by linarith [(abs_le.mp h1).1]⟩
      have hε18 : ε ≤ 1 / 8 := hεo.trans hεo1
      have h1 := (r2bTorusUnpack_torusThickMap (θ := q.1) (φ := q.2)
        (hv_lt4 _ (by rw [hw_rad]; linarith)).1 (hv_lt4 _ (by rw [hw_rad]; linarith)).2).2.1
      have h2 := (r2bTorusUnpack_torusThickMap (θ := q₀.1) (φ := q₀.2)
        (hv_lt4 _ ((mem_closedBall_zero_iff.mp v₀.2).trans (by norm_num))).1
        (hv_lt4 _ ((mem_closedBall_zero_iff.mp v₀.2).trans (by norm_num))).2).2.1
      have hveq : (1 + ε) • w.1 = v₀.1 := by rw [← h1, hzeq, h2]
      have hvn := congrArg norm hveq
      rw [hw_rad] at hvn
      linarith [mem_closedBall_zero_iff.mp v₀.2]
    · exact hsub_o ⟨_, hz_col, rfl⟩ (Set.mem_iUnion.mpr ⟨⟨m, hmj⟩, hm⟩)

set_option maxHeartbeats 800000 in
/-- **Unconditional Stage-1 Seam Meridian Cap (`r2b_stage1_seam_meridian_cap_uncond`)**:
At ANY seam point `(θ_s, φ_s) ∈ torusPuncturedBdry`, for ANY closed `K_avoid` disjoint from
`S1.B.swarmRetainedBase S1.ρ l ∪ Set.range (S'.sphere l).core` (e.g., including `v0AllCapBdy Qv`!)
and ANY open `U_shell` containing both, yields `ε_s > 0` such that every `0 < ε ≤ ε_s` has a
continuous meridian cap `D_seam : C(ClosedD2, M)` around `torusThickMap θ_s φ_s ((1 + ε) • ·)`
avoiding `K_avoid ∪ (S1.T l).stage.toThickened.thickening` inside `U_shell`! -/
theorem r2b_stage1_seam_meridian_cap_uncond
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {θ_s φ_s : BoundaryS1} (hseam : (θ_s, φ_s) ∈ torusPuncturedBdry)
    {K_avoid U_shell : Set M}
    (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_avoid)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hRet_avoid : Disjoint (S1.B.swarmRetainedBase S1.ρ l) K_avoid)
    (hRet_shell : S1.B.swarmRetainedBase S1.ρ l ⊆ U_shell) :
    ∃ ε_s : ℝ, 0 < ε_s ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε_s →
        ∃ D_seam : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_seam (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap θ_s.1 φ_s.1 ((1 + ε) • w.1))) ∧
          Disjoint (Set.range D_seam) (K_avoid ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_seam ⊆ U_shell := by
  classical
  let F := (S1.B.base l).F (S1.ρ l)
  let UF := (S1.B.base l).UF (S1.ρ l)
  let G := (S1.t l).torusMap j
  let UG := (S1.t l).torusOpenDom j
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  let z_s : BoundaryS1 := ((S1.t l).seamParam j).symm ⟨(θ_s, φ_s), hseam⟩
  let u_s : Euc 2 := (S1.C l).u j + (S1.δ l).1 j • z_s.1
  have hz1 : ‖z_s.1‖ = 1 := norm_eq_one_of_boundaryS1 z_s
  obtain ⟨hAcpt, hKeq, hRet_eq⟩ := r2b_stage1_Aret_helpers Qv hLift S1 l
  let A_ret : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖u - (S1.C l).u m‖}
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ ClosedD2)
  have hKret_cpt : IsCompact K_ret :=
    (hAcpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hKret_sub : K_ret ⊆ UF := by dsimp only [K_ret]; rw [hKeq]; exact hOK.2.2.2.1
  have hKret_inj : Set.InjOn F K_ret := by dsimp only [K_ret]; rw [hKeq]; exact hOK.2.2.2.2.1
  obtain ⟨r_F, hrF0, hrF_sub, hrF_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hOK.1 hKret_cpt hKret_sub hOK.2.1 hOK.2.2.1 hKret_inj
  obtain ⟨r_G, hrG0, hrG_sub, hrG_inj⟩ :=
    r2b_injOn_open_nhds_of_compact ((S1.t l).htor_open j) v0_isCompact_modelPuncturedTorus4D
      ((S1.t l).htor_dom j) ((S1.t l).htor_cd j) ((S1.t l).htor_bij j) ((S1.t l).htor_inj j)
  obtain ⟨t_max, htmax0, hroom⟩ := r2b_seam_radial_room Qv hLift S1 l j z_s
  have hseam_glue_all : ∀ (z : BoundaryS1) (v : Euc 2), ‖v‖ ≤ 1 →
      euc2ProdToEuc4 ((S1.C l).u j + (S1.δ l).1 j • z.1, v) ∈ UF ∧
      F (euc2ProdToEuc4 ((S1.C l).u j + (S1.δ l).1 j • z.1, v)) =
        G (torusThickMap ((S1.t l).seamParam j z).1.1.1 ((S1.t l).seamParam j z).1.2.1 v) := by
    intro z v hv
    let p_att : attachingRegion := ⟨(⟨z.1, Metric.sphere_subset_closedBall z.2⟩,
      ⟨v, mem_closedBall_zero_iff.mpr hv⟩), z.2⟩
    have hz1' := norm_eq_one_of_boundaryS1 z
    have hδp := (S1.C l).size_pos (S1.δ l) j
    have hu_in : (S1.C l).u j + (S1.δ l).1 j • z.1 ∈ A_ret := by
      refine ⟨?_, fun m => ?_⟩
      · calc ‖(S1.C l).u j + (S1.δ l).1 j • z.1‖
            ≤ ‖(S1.C l).u j‖ + ‖(S1.δ l).1 j • z.1‖ := norm_add_le _ _
          _ = ‖(S1.C l).u j‖ + (S1.δ l).1 j := by rw [norm_smul, Real.norm_of_nonneg hδp.le, hz1', mul_one]
          _ ≤ 1 := ((S1.C l).size_in (S1.δ l) j).le
      · by_cases hmj : m = j
        · subst hmj; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδp.le, hz1', mul_one]
        · exact (r2b_puncture_gap_lt ((S1.C l).size_gap (S1.δ l) hmj)
            (by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδp.le, hz1', mul_one])).le
    exact ⟨hKret_sub ⟨(_, v), ⟨hu_in, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩,
      (S1.t l).hseam_glue j p_att⟩
  have hbase_out : ∀ t : ℝ, 0 < t → t ≤ t_max → ∀ v : Euc 2, ‖v‖ < 1 →
      euc2ProdToEuc4 ((S1.C l).u j + ((S1.δ l).1 j + t) • z_s.1, v) ∈ UF ∧
      F (euc2ProdToEuc4 ((S1.C l).u j + ((S1.δ l).1 j + t) • z_s.1, v)) ∉
        G '' modelPuncturedTorus4D := by
    intro t ht0 ht v hv
    obtain ⟨hnorm, hgt⟩ := hroom t ht0 ht
    let u_t := (S1.C l).u j + ((S1.δ l).1 j + t) • z_s.1
    have hut_A : u_t ∈ A_ret := ⟨hnorm.le, fun m => (hgt m).le⟩
    have hz_ret : euc2ProdToEuc4 (u_t, v) ∈ K_ret :=
      ⟨(u_t, v), ⟨hut_A, mem_closedBall_zero_iff.mpr hv.le⟩, rfl⟩
    refine ⟨hKret_sub hz_ret, fun hmem => ?_⟩
    have hinter : F (euc2ProdToEuc4 (u_t, v)) ∈
        (F '' (handleToEuc4 '' {p : StandardHandle |
          ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖})) ∩
          (G '' modelPuncturedTorus4D) :=
      ⟨⟨_, hKeq ▸ hz_ret, rfl⟩, hmem⟩
    rw [(S1.t l).hbase_inter_torus j] at hinter
    rcases hinter with ⟨_, ⟨p, hp, rfl⟩, heq⟩
    have hp_ret : handleToEuc4 p ∈ K_ret := by
      refine ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, fun m => ?_⟩, p.2.2⟩, rfl⟩
      by_cases hmj : m = j
      · subst hmj; exact hp.ge
      · exact (r2b_puncture_gap_lt ((S1.C l).size_gap (S1.δ l) hmj) hp).le
    have hze := hKret_inj hp_ret hz_ret heq
    have hue : (p.1 : Euc 2) = u_t := by
      have := congrArg euc4FstCLM hze
      simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
    have hp' : ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j := hp
    rw [hue] at hp'; linarith [hgt j]
  obtain ⟨t₀, ε_rad, ht₀0, ht₀_le, hεrad0, hrad⟩ :=
    s32c_seam_radial_strip_avoids_torus hOK.1 ((S1.t l).htor_open j)
      hOK.2.1 ((S1.t l).htor_cd j) hOK.2.2.1 ((S1.t l).htor_bij j)
      ((S1.t l).htor_dom j) ((S1.t l).htor_inj j)
      ((S1.t l).seamParam j) ((S1.C l).size_pos (S1.δ l) j)
      hseam_glue_all z_s htmax0 hbase_out
  let u₀ : Euc 2 := u_s + t₀ • z_s.1
  have hu₀_open : ‖u₀‖ < 1 ∧ ∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u₀ - (S1.C l).u m‖ := by
    have heq : u₀ = (S1.C l).u j + ((S1.δ l).1 j + t₀) • z_s.1 := by
      dsimp only [u₀, u_s]; rw [add_smul, add_assoc]
    rw [heq]; exact hroom t₀ ht₀0 ht₀_le
  obtain ⟨ε_base, hεbase0, hbase_cap⟩ :=
    r2b_stage1_retainedBase_meridian_cap_uncond Qv hLift S1 S2_r1 S' l
      hK_cl hU_open hSph_avoid hSph_shell hRet_avoid hRet_shell hu₀_open
  -- Open neighborhood of `F '' K_strip` avoiding `K_avoid ∪ K_other` inside `U_shell`:
  let K_other : Set M := ⋃ m : {m : Fin (S1.C l).g // m ≠ j},
    (S1.t l).torusMap m.1 '' modelPuncturedTorus4D
  have hKother_cl : IsClosed K_other :=
    isClosed_iUnion_of_finite fun m =>
      (v0_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((S1.t l).htor_cd m.1).continuousOn.mono ((S1.t l).htor_dom m.1))).isClosed
  let S_seg : Set (Euc 2) := (fun t : ℝ => u_s + t • z_s.1) '' Set.Icc 0 t₀
  have hSseg_sub : S_seg ⊆ A_ret := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    by_cases ht_eq : t = 0
    · subst ht_eq; simp only [zero_smul, add_zero]
      have hδp := (S1.C l).size_pos (S1.δ l) j
      refine ⟨?_, fun m => ?_⟩
      · calc ‖u_s‖ ≤ ‖(S1.C l).u j‖ + ‖(S1.δ l).1 j • z_s.1‖ := norm_add_le _ _
          _ = ‖(S1.C l).u j‖ + (S1.δ l).1 j := by rw [norm_smul, Real.norm_of_nonneg hδp.le, hz1, mul_one]
          _ ≤ 1 := ((S1.C l).size_in (S1.δ l) j).le
      · by_cases hmj : m = j
        · subst hmj; dsimp only [u_s]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδp.le, hz1, mul_one]
        · exact (r2b_puncture_gap_lt ((S1.C l).size_gap (S1.δ l) hmj)
            (by dsimp only [u_s]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδp.le, hz1, mul_one])).le
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
      change u_s + t • z_s.1 ∈ A_ret
      have heq : u_s + t • z_s.1 = (S1.C l).u j + ((S1.δ l).1 j + t) • z_s.1 := by
        dsimp only [u_s]; rw [add_smul, add_assoc]
      rw [heq]; have hr := hroom t htpos (ht1.trans ht₀_le)
      exact ⟨hr.1.le, fun m => (hr.2 m).le⟩
  have hSseg_noOther : ∀ u ∈ S_seg, ∀ m : Fin (S1.C l).g, m ≠ j → (S1.δ l).1 m < ‖u - (S1.C l).u m‖ := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩ m hmj
    dsimp only
    by_cases ht_eq : t = 0
    · subst ht_eq; simp only [zero_smul, add_zero]
      have hδp := (S1.C l).size_pos (S1.δ l) j
      exact r2b_puncture_gap_lt ((S1.C l).size_gap (S1.δ l) hmj)
        (by dsimp only [u_s]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδp.le, hz1, mul_one])
    · have heq : u_s + t • z_s.1 = (S1.C l).u j + ((S1.δ l).1 j + t) • z_s.1 := by
        dsimp only [u_s]; rw [add_smul, add_assoc]
      rw [heq]; exact (hroom t (lt_of_le_of_ne ht0 (Ne.symm ht_eq)) (ht1.trans ht₀_le)).2 m
  let K_strip : Set Euc4 := euc2ProdToEuc4 '' (S_seg ×ˢ ClosedD2)
  have hKstrip_cpt : IsCompact K_strip :=
    (((isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))).prod
      (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous)
  let U_good : Set M := U_shell ∩ (K_avoid ∪ K_other)ᶜ
  have hUgood_open : IsOpen U_good := hU_open.inter (hK_cl.union hKother_cl).isOpen_compl
  let U_st : Set Euc4 := Metric.thickening r_F K_ret ∩ F ⁻¹' U_good
  have hUst_open : IsOpen U_st :=
    (hOK.2.1.continuousOn.mono hrF_sub).isOpen_inter_preimage Metric.isOpen_thickening hUgood_open
  have hKstrip_sub : K_strip ⊆ U_st := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hz_ret : euc2ProdToEuc4 (u, v) ∈ K_ret := ⟨(u, v), ⟨hSseg_sub hu, hv⟩, rfl⟩
    have hy_ret : F (euc2ProdToEuc4 (u, v)) ∈ S1.B.swarmRetainedBase S1.ρ l := by
      rw [← hRet_eq]; exact ⟨_, hz_ret, rfl⟩
    refine ⟨Metric.self_subset_thickening hrF0 K_ret hz_ret, hRet_shell hy_ret, ?_⟩
    rintro (hKa | hKo)
    · exact Set.disjoint_left.mp hRet_avoid hy_ret hKa
    · rcases Set.mem_iUnion.mp hKo with ⟨⟨m, hmj⟩, hm⟩
      have hinter : F (euc2ProdToEuc4 (u, v)) ∈
          (F '' (handleToEuc4 '' {p : StandardHandle |
            ∀ k : Fin (S1.C l).g, (S1.δ l).1 k ≤ ‖(p.1 : Euc 2) - (S1.C l).u k‖})) ∩
            ((S1.t l).torusMap m '' modelPuncturedTorus4D) :=
        ⟨⟨_, hKeq ▸ hz_ret, rfl⟩, hm⟩
      rw [(S1.t l).hbase_inter_torus m] at hinter
      rcases hinter with ⟨_, ⟨p, hp, rfl⟩, heq⟩
      have hp_ret : handleToEuc4 p ∈ K_ret := by
        refine ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, fun k => ?_⟩, p.2.2⟩, rfl⟩
        by_cases hkm : k = m
        · subst hkm; exact hp.ge
        · exact (r2b_puncture_gap_lt ((S1.C l).size_gap (S1.δ l) hkm) hp).le
      have hze := hKret_inj hp_ret hz_ret heq
      have hue : (p.1 : Euc 2) = u := by
        have := congrArg euc4FstCLM hze
        simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      have hp' : ‖(p.1 : Euc 2) - (S1.C l).u m‖ = (S1.δ l).1 m := hp
      rw [hue] at hp'; linarith [hSseg_noOther u hu m hmj]
  obtain ⟨r_st, hrst0, hrst_sub⟩ :=
    hKstrip_cpt.exists_thickening_subset_open hUst_open hKstrip_sub
  -- Seam Taylor homotopy with `η_ang` small enough to stay inside `Metric.thickening r_G modelPuncturedTorus4D`:
  let η_ang : ℝ := min (1 / 8 : ℝ) (r_G / 16)
  have hη0 : 0 < η_ang := lt_min (by norm_num) (by positivity)
  have hmatch_s : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      euc2ProdToEuc4 (u_s, v) ∈ UF ∧
      torusThickMap θ_s.1 φ_s.1 v ∈ UG ∧
      F (euc2ProdToEuc4 (u_s, v)) = G (torusThickMap θ_s.1 φ_s.1 v) := fun v hv => by
    obtain ⟨huf, heq⟩ := hseam_glue_all z_s v hv
    have hsp : (S1.t l).seamParam j z_s = ⟨(θ_s, φ_s), hseam⟩ :=
      ((S1.t l).seamParam j).apply_symm_apply _
    rw [hsp] at heq
    exact ⟨huf, (S1.t l).htor_dom j ⟨((θ_s, φ_s), ⟨v, mem_closedBall_zero_iff.mpr hv⟩),
      ⟨hseam.ge, Set.mem_univ _⟩, rfl⟩, heq⟩
  have hF_inj_fib : Set.InjOn F ((fun v : Euc 2 => euc2ProdToEuc4 (u_s, v)) '' ClosedD2) :=
    hKret_inj.mono (by rintro _ ⟨v, hv, rfl⟩; exact ⟨(u_s, v), ⟨hSseg_sub ⟨0, ⟨le_rfl, ht₀0.le⟩, by simp⟩, hv⟩, rfl⟩)
  obtain ⟨ε_tay, hεtay0, hTay⟩ :=
    r2b_seam_normal_taylor hOK.1 ((S1.t l).htor_open j) hOK.2.1 ((S1.t l).htor_cd j)
      hOK.2.2.1 ((S1.t l).htor_bij j) hF_inj_fib hmatch_s hη0
  let ε_s : ℝ := min (min (min ε_rad ε_base) ε_tay) (min (1 / 8 : ℝ) (min (r_st / 4) (r_G / 16)))
  have hεs0 : 0 < ε_s := lt_min (lt_min (lt_min hεrad0 hεbase0) hεtay0)
    (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  refine ⟨ε_s, hεs0, fun ε hε0 hεle => ?_⟩
  have hε_rad : ε ≤ ε_rad := hεle.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hε_base : ε ≤ ε_base := hεle.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hε_tay : ε ≤ ε_tay := hεle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε_8 : ε ≤ 1 / 8 := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_st : 4 * ε ≤ r_st := by
    have := hεle.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)); linarith
  have hε_G : 16 * ε ≤ r_G := by
    have := hεle.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)); linarith
  have hnorm_euc4_le : ∀ a b : Euc 2, ‖euc2ProdToEuc4 (a, b)‖ ≤ ‖a‖ + ‖b‖ := fun a b => by
    have hsq : ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
    nlinarith [norm_nonneg (euc2ProdToEuc4 (a, b)), norm_nonneg a, norm_nonneg b]
  have hF_out_ret : ∀ u' v' : Euc 2, euc2ProdToEuc4 (u', v') ∈ Metric.thickening r_F K_ret →
      1 < ‖v'‖ → F (euc2ProdToEuc4 (u', v')) ∉ S1.B.swarmRetainedBase S1.ρ l := by
    intro u' v' hth hv1 hmem
    rw [← hRet_eq] at hmem
    rcases hmem with ⟨z₀, hz₀, heq⟩
    have hze := hrF_inj hth (Metric.self_subset_thickening hrF0 K_ret hz₀) heq.symm
    rcases hz₀ with ⟨⟨u₀', v₀'⟩, ⟨_, hv₀'⟩, rfl⟩
    have hve : v' = v₀' := by
      have := congrArg euc4SndCLM hze
      simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
    linarith [hve ▸ mem_closedBall_zero_iff.mp hv₀']
  obtain ⟨D_base, hDbase_bdry, hDbase_avoid, hDbase_shell⟩ := hbase_cap ε hε0 hε_base
  obtain ⟨H_seam, hHseam0, hHseam1, hHseam_prop⟩ := hTay ε hε0 hε_tay
  let H_rad : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => F (euc2ProdToEuc4 (u_s + ((p.1 : ℝ) * t₀) • z_s.1, (1 + ε) • p.2.1)),
     hOK.2.1.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         ((continuous_const.add (((continuous_subtype_val.comp continuous_fst).mul continuous_const).smul
            continuous_const)).prodMk
          ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε))))
       fun p => (hrad ((p.1 : ℝ) * t₀) (mul_nonneg p.1.2.1 ht₀0.le)
         (mul_le_of_le_one_left ht₀0.le p.1.2.2) ε hε0 hε_rad p.2).1⟩
  obtain ⟨H_tot, hHtot0, hHtot1, hHtot_sub⟩ := r2b_homotopy_trans H_seam H_rad (fun w => by
    rw [hHseam1 w]; change F _ = F _; simp)
  let γ_in : C(BoundaryS1, M) :=
    ⟨fun w => G (torusThickMap θ_s.1 φ_s.1 ((1 + ε) • w.1)),
     H_seam.continuous.comp (continuous_const.prodMk continuous_id) |>.congr fun w => hHseam0 w⟩
  obtain ⟨D_seam, hDseam_bdry, hDseam_sub⟩ :=
    swarm_glue_disc_and_boundary_homotopy D_base γ_in H_tot
      (fun w => by rw [hHtot0 w, hHseam0 w]; rfl)
      (fun w => by rw [hHtot1 w, hDbase_bdry w]; change F _ = F _; simp [u₀])
  -- Show both `H_seam` and `H_rad` avoid `K_avoid ∪ (S1.T l).stage.toThickened.thickening` and lie in `U_shell`:
  have hSeam_ok : ∀ t w, H_seam (t, w) ∉ K_avoid ∪ (S1.T l).stage.toThickened.thickening ∧
      H_seam (t, w) ∈ U_shell := by
    intro t w
    obtain ⟨⟨u', v', _, hFeq, hu_d, hv_lo, hv_hi⟩, ⟨zG, _, hzG_dom, hGeq, hvG_lo, hvG_hi, hθd, hφd⟩⟩ :=
      hHseam_prop t w
    have hv'pos : 0 < ‖v'‖ := by linarith
    let v_proj : Euc 2 := ‖v'‖⁻¹ • v'
    have hvp_n : ‖v_proj‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv'pos.le), inv_mul_cancel₀ hv'pos.ne']
    have hvp_dist : ‖v' - v_proj‖ < 2 * ε := by
      have : v' - v_proj = (1 - ‖v'‖⁻¹) • v' := by rw [sub_smul, one_smul]
      rw [this, norm_smul, Real.norm_of_nonneg (by
        have : ‖v'‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith); linarith),
        sub_mul, one_mul, inv_mul_cancel₀ hv'pos.ne']
      linarith
    have hzF_st : euc2ProdToEuc4 (u', v') ∈ Metric.thickening r_st K_strip := by
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u_s, v_proj),
        ⟨(u_s, v_proj), ⟨⟨0, ⟨le_rfl, ht₀0.le⟩, by simp⟩, mem_closedBall_zero_iff.mpr hvp_n.le⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm, r2b_euc2ProdToEuc4_sub]
      calc ‖euc2ProdToEuc4 (u' - u_s, v' - v_proj)‖
          ≤ ‖u' - u_s‖ + ‖v' - v_proj‖ := hnorm_euc4_le _ _
        _ < ε + 2 * ε := add_lt_add hu_d hvp_dist
        _ < r_st := by linarith
    obtain ⟨hzF_rF, hy_sh, hy_nKO⟩ := hrst_sub hzF_st
    refine ⟨?_, hFeq ▸ hy_sh⟩
    rintro (hKa | hS1)
    · rw [hFeq] at hKa; exact hy_nKO (Or.inl hKa)
    · rw [S1.stage1_thickening_eq l] at hS1
      rcases hS1 with hbase | htor
      · rw [hFeq] at hbase; exact hF_out_ret u' v' hzF_rF (by linarith) hbase
      · rcases Set.mem_iUnion.mp htor with ⟨m, hm⟩
        by_cases hmj : m = j
        · subst hmj
          rcases hm with ⟨z₀, hz₀, heq⟩
          set vG := r2bTorusUnpackV zG
          have hvGpos : 0 < ‖vG‖ := by linarith
          let vGp : Euc 2 := ‖vG‖⁻¹ • vG
          have hvGp_n : ‖vGp‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvGpos.le), inv_mul_cancel₀ hvGpos.ne']
          have hvG_diff : ‖vG - vGp‖ < 2 * ε := by
            have : vG - vGp = (1 - ‖vG‖⁻¹) • vG := by rw [sub_smul, one_smul]
            rw [this, norm_smul, Real.norm_of_nonneg (by
              have : ‖vG‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith); linarith),
              sub_mul, one_mul, inv_mul_cancel₀ hvGpos.ne']
            linarith
          have hzG_th : zG ∈ Metric.thickening r_G modelPuncturedTorus4D := by
            refine Metric.mem_thickening_iff.mpr ⟨torusThickMap θ_s.1 φ_s.1 vGp,
              ⟨((θ_s, φ_s), ⟨vGp, mem_closedBall_zero_iff.mpr hvGp_n.le⟩), ⟨hseam.ge, trivial⟩, rfl⟩, ?_⟩
            rw [dist_eq_norm, ← r2bTorusUnpack_reconstruct hzG_dom]
            unfold torusThickMap
            rw [r2b_euc2ProdToEuc4_sub]
            have hstep : ∀ (a b : ℝ) (x y : Euc 2), |a| ≤ 2 → ‖y‖ = 1 →
                ‖a • x - b • y‖ ≤ 2 * ‖x - y‖ + |a - b| := fun a b x y ha hy => by
              have : a • x - b • y = a • (x - y) + (a - b) • y := by rw [smul_sub, sub_smul]; abel
              rw [this]
              calc ‖a • (x - y) + (a - b) • y‖
                  ≤ ‖a • (x - y)‖ + ‖(a - b) • y‖ := norm_add_le _ _
                _ = |a| * ‖x - y‖ + |a - b| := by
                    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hy, mul_one]
                _ ≤ 2 * ‖x - y‖ + |a - b| := by nlinarith [norm_nonneg (x - y)]
            have hvG0_le : |vG 0| ≤ 2 :=
              ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vG 0).trans hvG_hi.le).trans (by linarith)
            have hvG1_le : |vG 1| ≤ 2 :=
              ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vG 1).trans hvG_hi.le).trans (by linarith)
            have ha0 : |1 + (1 / 4 : ℝ) * vG 0| ≤ 2 := by
              rw [abs_le]; constructor <;> linarith [(abs_le.mp hvG0_le).1, (abs_le.mp hvG0_le).2]
            have ha1 : |1 + (1 / 4 : ℝ) * vG 1| ≤ 2 := by
              rw [abs_le]; constructor <;> linarith [(abs_le.mp hvG1_le).1, (abs_le.mp hvG1_le).2]
            have hd0 : |(1 + (1 / 4 : ℝ) * vG 0) - (1 + (1 / 4 : ℝ) * vGp 0)| ≤ (1 / 4) * ‖vG - vGp‖ := by
              rw [show (1 + (1 / 4 : ℝ) * vG 0) - (1 + (1 / 4 : ℝ) * vGp 0) = (1 / 4) * (vG - vGp) 0 by
                simp [PiLp.sub_apply]; ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
              have := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (vG - vGp) 0; linarith
            have hd1 : |(1 + (1 / 4 : ℝ) * vG 1) - (1 + (1 / 4 : ℝ) * vGp 1)| ≤ (1 / 4) * ‖vG - vGp‖ := by
              rw [show (1 + (1 / 4 : ℝ) * vG 1) - (1 + (1 / 4 : ℝ) * vGp 1) = (1 / 4) * (vG - vGp) 1 by
                simp [PiLp.sub_apply]; ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
              have := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (vG - vGp) 1; linarith
            have h1 := hstep (1 + (1 / 4 : ℝ) * vG 0) (1 + (1 / 4 : ℝ) * vGp 0)
              (r2bTorusUnpackTheta zG) θ_s.1 ha0 (norm_eq_one_of_boundaryS1 θ_s)
            have h2 := hstep (1 + (1 / 4 : ℝ) * vG 1) (1 + (1 / 4 : ℝ) * vGp 1)
              (r2bTorusUnpackPhi zG) φ_s.1 ha1 (norm_eq_one_of_boundaryS1 φ_s)
            rw [dist_eq_norm] at hθd hφd
            have hη_le : η_ang ≤ r_G / 16 := min_le_right _ _
            have hle := hnorm_euc4_le ((1 + (1 / 4 : ℝ) * vG 0) • r2bTorusUnpackTheta zG -
                (1 + (1 / 4 : ℝ) * vGp 0) • θ_s.1)
              ((1 + (1 / 4 : ℝ) * vG 1) • r2bTorusUnpackPhi zG -
                (1 + (1 / 4 : ℝ) * vGp 1) • φ_s.1)
            linarith
          have hze := hrG_inj hzG_th (Metric.self_subset_thickening hrG0 _ hz₀) (hGeq.symm.trans heq.symm)
          rcases hz₀ with ⟨⟨q₀, v₀⟩, ⟨_, _⟩, rfl⟩
          have hv0_le := mem_closedBall_zero_iff.mp v₀.2
          have hu0 := (r2bTorusUnpack_torusThickMap (θ := q₀.1) (φ := q₀.2)
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀.1 0).trans hv0_le; linarith [(abs_le.mp this).1])
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀.1 1).trans hv0_le; linarith [(abs_le.mp this).1])).2.1
          have hveq : vG = v₀.1 := by dsimp only [vG]; rw [hze, hu0]
          linarith [hveq ▸ hv0_le]
        · rw [hFeq] at hm; exact hy_nKO (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hmj⟩, hm⟩))
  have hRad_ok : ∀ s w, H_rad (s, w) ∉ K_avoid ∪ (S1.T l).stage.toThickened.thickening ∧
      H_rad (s, w) ∈ U_shell := by
    intro s w
    let ts : ℝ := (s : ℝ) * t₀
    have hts0 : 0 ≤ ts := mul_nonneg s.2.1 ht₀0.le
    have hts1 : ts ≤ t₀ := mul_le_of_le_one_left ht₀0.le s.2.2
    have hwn : ‖w.1‖ = 1 := norm_eq_one_of_boundaryS1 w
    have hzF_st : euc2ProdToEuc4 (u_s + ts • z_s.1, (1 + ε) • w.1) ∈ Metric.thickening r_st K_strip := by
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u_s + ts • z_s.1, w.1),
        ⟨(u_s + ts • z_s.1, w.1), ⟨⟨ts, ⟨hts0, hts1⟩, rfl⟩, mem_closedBall_zero_iff.mpr hwn.le⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm, r2b_euc2ProdToEuc4_sub, sub_self]
      have hsub : (1 + ε) • w.1 - w.1 = ε • w.1 := by rw [add_smul, one_smul, add_sub_cancel_left]
      calc ‖euc2ProdToEuc4 (0, (1 + ε) • w.1 - w.1)‖
          ≤ ‖(0 : Euc 2)‖ + ‖ε • w.1‖ := by rw [hsub]; exact hnorm_euc4_le _ _
        _ = ε := by rw [norm_zero, zero_add, norm_smul, Real.norm_of_nonneg hε0.le, hwn, mul_one]
        _ < r_st := by linarith
    obtain ⟨hzF_rF, hy_sh, hy_nKO⟩ := hrst_sub hzF_st
    refine ⟨?_, hy_sh⟩
    rintro (hKa | hS1)
    · exact hy_nKO (Or.inl hKa)
    · rw [S1.stage1_thickening_eq l] at hS1
      rcases hS1 with hbase | htor
      · exact hF_out_ret _ _ hzF_rF
          (by rw [norm_smul, Real.norm_of_nonneg (by linarith), hwn, mul_one]; linarith) hbase
      · rcases Set.mem_iUnion.mp htor with ⟨m, hm⟩
        by_cases hmj : m = j
        · subst hmj; exact (hrad ts hts0 hts1 ε hε0 hε_rad w).2 hm
        · exact hy_nKO (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hmj⟩, hm⟩))
  refine ⟨D_seam, hDseam_bdry, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro y ⟨w, rfl⟩ hK
    rcases hDseam_sub w with ⟨w', hw'⟩ | hH
    · exact Set.disjoint_left.mp hDbase_avoid ⟨w', hw'⟩ hK
    · rcases hHtot_sub hH with ⟨⟨t, z⟩, hEq⟩ | ⟨⟨s, z⟩, hEq⟩
      · exact (hSeam_ok t z).1 (hEq ▸ hK)
      · exact (hRad_ok s z).1 (hEq ▸ hK)
  · rintro _ ⟨w, rfl⟩
    rcases hDseam_sub w with ⟨w', hw'⟩ | hH
    · exact hDbase_shell ⟨w', hw'⟩
    · rcases hHtot_sub hH with ⟨⟨t, z⟩, hEq⟩ | ⟨⟨s, z⟩, hEq⟩
      · exact hEq ▸ (hSeam_ok t z).2
      · exact hEq ▸ (hRad_ok s z).2

/-- **Unconditional Along-Path Stage-1 Torus Meridian Cap (`r2b_stage1_torus_meridian_cap_along_path`)**:
Glues the `(1 + ε)`-normal tube along ANY continuous path `γ` in `torusPunctured2D` ending on
`torusPuncturedBdry` onto `r2b_stage1_seam_meridian_cap_uncond`!
Automatically avoids ALL of `(S1.T l).stage.toThickened.thickening`! -/
theorem r2b_stage1_torus_meridian_cap_along_path
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (γ : C(unitInterval, BoundaryS1 × BoundaryS1))
    (hγ_mem : ∀ s : unitInterval, γ s ∈ torusPunctured2D)
    (hγ1 : γ 1 ∈ torusPuncturedBdry)
    {K_avoid U_shell : Set M}
    (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_avoid)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hRet_avoid : Disjoint (S1.B.swarmRetainedBase S1.ρ l) K_avoid)
    (hRet_shell : S1.B.swarmRetainedBase S1.ρ l ⊆ U_shell)
    {ε_p : ℝ} (hεp0 : 0 < ε_p)
    (hPath : ∀ ε : ℝ, 0 < ε → ε ≤ ε_p → ∀ (s : unitInterval) (w : BoundaryS1),
      (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 ((1 + ε) • w.1)) ∉ K_avoid ∧
      (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 ((1 + ε) • w.1)) ∈ U_shell) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap (γ 0).1.1 (γ 0).2.1 ((1 + ε) • w.1))) ∧
          Disjoint (Set.range D_tor) (K_avoid ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_tor ⊆ U_shell := by
  obtain ⟨ε_self, hεself0, _, hself⟩ := r2b_stage1_torus_normal_shell_avoids_self Qv hLift S1 l j
  obtain ⟨ε_s, hεs0, hseam_cap⟩ := r2b_stage1_seam_meridian_cap_uncond Qv hLift S1 S2_r1 S' l j
    hγ1 hK_cl hU_open hSph_avoid hSph_shell hRet_avoid hRet_shell
  refine ⟨min (min ε_self ε_s) ε_p, lt_min (lt_min hεself0 hεs0) hεp0, fun ε hε0 hεle => ?_⟩
  have hε_self : ε ≤ ε_self := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_s : ε ≤ ε_s := hεle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε_p : ε ≤ ε_p := hεle.trans (min_le_right _ _)
  obtain ⟨D_seam, hDseam_bdry, hDseam_avoid, hDseam_shell⟩ := hseam_cap ε hε0 hε_s
  let H_path : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => (S1.t l).torusMap j (torusThickMap (γ p.1).1.1 (γ p.1).2.1 ((1 + ε) • p.2.1)),
     ((S1.t l).htor_cd j).continuousOn.comp_continuous
       (s32c_torusThickMap_continuous.comp
         (((continuous_subtype_val.comp (continuous_fst.comp (γ.continuous.comp continuous_fst))).prodMk
           (continuous_subtype_val.comp (continuous_snd.comp (γ.continuous.comp continuous_fst)))).prodMk
           ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε))))
       fun p => (hself (γ p.1) (hγ_mem p.1) p.2 ε hε0 hε_self).1⟩
  let γ_in : C(BoundaryS1, M) :=
    ⟨fun w => H_path (0, w), H_path.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨D_tor, hDtor_bdry, hDtor_sub⟩ :=
    swarm_glue_disc_and_boundary_homotopy D_seam γ_in H_path (fun _ => rfl)
      (fun w => (hDseam_bdry w).symm)
  refine ⟨D_tor, hDtor_bdry, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro y ⟨w, rfl⟩ hK
    rcases hDtor_sub w with ⟨w', hw'⟩ | ⟨⟨s, z⟩, hEq⟩
    · exact Set.disjoint_left.mp hDseam_avoid ⟨w', hw'⟩ hK
    · rcases hEq ▸ hK with hKa | hS1
      · exact (hPath ε hε0 hε_p s z).1 hKa
      · exact (hself (γ s) (hγ_mem s) z ε hε0 hε_self).2 hS1
  · rintro _ ⟨w, rfl⟩
    rcases hDtor_sub w with ⟨w', hw'⟩ | ⟨⟨s, z⟩, hEq⟩
    · exact hDseam_shell ⟨w', hw'⟩
    · exact hEq ▸ (hPath ε hε0 hε_p s z).2

/-- Helper: inner compact region `Q ≤ (7/16)^2` of `(S1.t l).torusMap j` has a `(1 + ε_in)`-collar
100% disjoint from `v0AllCapBdy Qv`! -/
lemma r2b_stage1_innerQ_collar_disj_all_capBdy
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
    ∃ ε_in : ℝ, 0 < ε_in ∧
      ∀ (q : BoundaryS1 × BoundaryS1) (v : Euc 2),
        q ∈ torusPunctured2D →
        ‖(q.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(q.2 : Euc 2) - torusBaseE0‖ ^ 2 ≤ (7 / 16 : ℝ) ^ 2 →
        ‖v‖ ≤ 1 + ε_in →
        torusThickMap q.1.1 q.2.1 v ∈ (S1.t l).torusOpenDom j ∧
        (S1.t l).torusMap j (torusThickMap q.1.1 q.2.1 v) ∉ v0AllCapBdy Qv := by
  let Q_set : Set (BoundaryS1 × BoundaryS1) :=
    {q | q ∈ torusPunctured2D ∧
      ‖(q.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(q.2 : Euc 2) - torusBaseE0‖ ^ 2 ≤ (7 / 16 : ℝ) ^ 2}
  have hQ_cpt : IsCompact Q_set := by
    have hcl : IsClosed {q : BoundaryS1 × BoundaryS1 |
        ‖(q.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(q.2 : Euc 2) - torusBaseE0‖ ^ 2 ≤ (7 / 16 : ℝ) ^ 2} :=
      isClosed_le
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
        continuous_const
    exact v0_isCompact_torusPunctured2D.of_isClosed_subset
      (v0_isCompact_torusPunctured2D.isClosed.inter hcl) fun _ h => h.1
  let K_in : Set Euc4 :=
    (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => torusThickMap p.1.1.1 p.1.2.1 p.2.1) ''
      (Q_set ×ˢ Set.univ)
  have hKin_cpt : IsCompact K_in :=
    (hQ_cpt.prod isCompact_univ).image
      (s32c_torusThickMap_continuous.comp
        (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
          (continuous_subtype_val.comp continuous_snd)))
  let U_in : Set Euc4 :=
    (S1.t l).torusOpenDom j ∩ ((S1.t l).torusMap j) ⁻¹' (v0AllCapBdy Qv)ᶜ
  have hUin_open : IsOpen U_in :=
    ((S1.t l).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t l).htor_open j)
      (v0AllCapBdy_isClosed Qv).isOpen_compl
  have hKin_sub : K_in ⊆ U_in := by
    rintro z hz
    have hz_mod : z ∈ modelPuncturedTorus4D := by
      rcases hz with ⟨⟨q, v⟩, ⟨hq, _⟩, rfl⟩; exact ⟨(q, v), ⟨hq.1, trivial⟩, rfl⟩
    exact ⟨(S1.t l).htor_dom j hz_mod,
      Set.disjoint_left.mp (r2b_parTorus_innerQ_disj_all_capBdy Qv hLift hCorner_pw S1 hKind hExt l j)
        ⟨z, hz, rfl⟩⟩
  obtain ⟨r_in, hrin0, hrin_sub⟩ := hKin_cpt.exists_thickening_subset_open hUin_open hKin_sub
  refine ⟨min (1 / 4 : ℝ) r_in, lt_min (by norm_num) hrin0, fun q v hq hQle hv => ?_⟩
  by_cases hv1 : ‖v‖ ≤ 1
  · exact hKin_sub ⟨(q, ⟨v, mem_closedBall_zero_iff.mpr hv1⟩), ⟨⟨hq, hQle⟩, trivial⟩, rfl⟩
  · push Not at hv1
    let vp : Euc 2 := ‖v‖⁻¹ • v
    have hvpn : ‖vp‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
    have hmem : torusThickMap q.1.1 q.2.1 v ∈ Metric.thickening r_in K_in := by
      refine Metric.mem_thickening_iff.mpr ⟨torusThickMap q.1.1 q.2.1 vp,
        ⟨(q, ⟨vp, mem_closedBall_zero_iff.mpr hvpn.le⟩), ⟨⟨hq, hQle⟩, trivial⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hvd : ‖v - vp‖ = ‖v‖ - 1 := by
        have : v - vp = (1 - ‖v‖⁻¹) • v := by rw [sub_smul, one_smul]
        rw [this, norm_smul, Real.norm_of_nonneg (by
          have : ‖v‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv1.le; linarith),
          sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
      have hle_rin : ‖v‖ - 1 ≤ r_in := by linarith [min_le_right (1 / 4 : ℝ) r_in]
      calc ‖torusThickMap q.1.1 q.2.1 v - torusThickMap q.1.1 q.2.1 vp‖
          ≤ (1 / 2 : ℝ) * ‖v - vp‖ := r2b_norm_torusThickMap_sub_v q.1 q.2 v vp
        _ < r_in := by linarith
    exact hrin_sub hmem

private lemma r2b_stage1_negQuad_path_cap_nobB
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (γ : C(unitInterval, BoundaryS1 × BoundaryS1))
    (hγ_mem : ∀ s : unitInterval, γ s ∈ torusPunctured2D)
    (hγ1 : γ 1 ∈ torusPuncturedBdry)
    (hγ_negQuad : ∀ s : unitInterval, ∃ t : ℝ, -Real.pi / 2 ≤ t ∧ t ≤ 0 ∧
      (γ s).1.1 = rotAngle2D t torusBaseE0)
    {K_extra U_shell : Set M}
    (hK_cl : IsClosed K_extra) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) (K_extra ∪ v0AllCapBdy Qv))
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hRet_avoid : Disjoint (S1.B.swarmRetainedBase S1.ρ l) (K_extra ∪ v0AllCapBdy Qv))
    (hRet_shell : S1.B.swarmRetainedBase S1.ρ l ⊆ U_shell)
    (hPath_avoid_extra : ∀ (s : unitInterval) (v : ClosedD2),
      (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 v.1) ∉ K_extra ∧
      (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 v.1) ∈ U_shell) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap (γ 0).1.1 (γ 0).2.1 ((1 + ε) • w.1))) ∧
          Disjoint (Set.range D_tor)
            (K_extra ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_tor ⊆ U_shell := by
  classical
  -- Step 1: Collar along `γ` avoiding `K_extra` inside `U_shell`:
  let K_γ : Set Euc4 :=
    (fun p : unitInterval × ClosedD2 => torusThickMap (γ p.1).1.1 (γ p.1).2.1 p.2.1) '' Set.univ
  have hKγ_cpt : IsCompact K_γ :=
    isCompact_univ.image (s32c_torusThickMap_continuous.comp
      (((continuous_subtype_val.comp (continuous_fst.comp (γ.continuous.comp continuous_fst))).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp (γ.continuous.comp continuous_fst)))).prodMk
        (continuous_subtype_val.comp continuous_snd)))
  let U_γ : Set Euc4 := (S1.t l).torusOpenDom j ∩ ((S1.t l).torusMap j) ⁻¹' (U_shell ∩ K_extraᶜ)
  have hUγ_open : IsOpen U_γ :=
    ((S1.t l).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t l).htor_open j)
      (hU_open.inter hK_cl.isOpen_compl)
  have hKγ_sub : K_γ ⊆ U_γ := by
    rintro _ ⟨⟨s, v⟩, _, rfl⟩
    exact ⟨(S1.t l).htor_dom j ⟨(γ s, v), ⟨hγ_mem s, trivial⟩, rfl⟩,
      (hPath_avoid_extra s v).2, (hPath_avoid_extra s v).1⟩
  obtain ⟨r_γ, hrγ0, hrγ_sub⟩ := hKγ_cpt.exists_thickening_subset_open hUγ_open hKγ_sub
  -- Step 2: Collar along `γ` avoiding `v6StepDKbB Qv`:
  obtain ⟨ε_in, hεin0, hin⟩ :=
    r2b_stage1_innerQ_collar_disj_all_capBdy Qv hLift hCorner_pw S1 hKind hExt l j
  have hex_bB : ∃ ε_b : ℝ, 0 < ε_b ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε_b → ∀ (s : unitInterval) (w : BoundaryS1),
        (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 ((1 + ε) • w.1)) ∉ v6StepDKbB Qv := by
    have hk_kind := hKind l j
    have hk_ext := hExt l j
    cases hk : S1.kind l j with
    | localFill V fill h1 h2 h3 h4 h5 h6 =>
      obtain ⟨ε_lf, hεlf0, _, hlf⟩ :=
        v0_stage1_localFill_collar_clear_capBdy Qv hLift S1 hKind l j V fill h1 h2 h3 h4 h5 h6 hk
      refine ⟨ε_lf, hεlf0, fun ε hε0 hεle s w hmem => ?_⟩
      have hwn := norm_eq_one_of_boundaryS1 w
      exact Set.disjoint_left.mp (hlf ε hε0 hεle).2.2
        ⟨_, ⟨(γ s, (1 + ε) • w.1), ⟨hγ_mem s, mem_closedBall_zero_iff.mpr
          (by rw [norm_smul, Real.norm_of_nonneg (by linarith), hwn, mul_one]; linarith)⟩, rfl⟩, rfl⟩
        (r2b_v6StepDKbB_subset_v0AllCapBdy Qv hmem)
    | parallelTorus m sgn α ρ hα hρ0 hρ hA hB =>
      rw [hk] at hk_kind hk_ext
      obtain ⟨hα0, hα200, hρ8, _, _⟩ := hk_kind
      obtain ⟨ε_ext, hεext0, hExt_eq⟩ := hk_ext
      refine ⟨min ε_in (min (ε_ext / 2) (1 / 8 : ℝ)),
        lt_min hεin0 (lt_min (half_pos hεext0) (by norm_num)), fun ε hε0 hεle s w hmem => ?_⟩
      have hwn := norm_eq_one_of_boundaryS1 w
      have hrad : ‖(1 + ε) • w.1‖ = 1 + ε := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), hwn, mul_one]
      by_cases hQ : ‖(γ s).1.1 - torusBaseE0‖ ^ 2 + ‖(γ s).2.1 - torusBaseE0‖ ^ 2 ≤ (7 / 16 : ℝ) ^ 2
      · exact (hin (γ s) ((1 + ε) • w.1) (hγ_mem s) hQ
          (by rw [hrad]; linarith [hεle.trans (min_le_left _ _)])).2
          (r2b_v6StepDKbB_subset_v0AllCapBdy Qv hmem)
      · push Not at hQ
        have hlt_ext : ‖(1 + ε) • w.1‖ < 1 + ε_ext := by
          rw [hrad]; linarith [hεle.trans ((min_le_right _ _).trans (min_le_left _ _))]
        have hlt54 : ∀ i : Fin 2, |((1 + ε) • w.1) i| < 5 / 4 := fun i => by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 + ε) • w.1) i).trans_eq hrad
          linarith [hεle.trans ((min_le_right _ _).trans (min_le_right _ _))]
        rw [(hExt_eq (γ s).1 (γ s).2 ((1 + ε) • w.1) hQ hlt_ext).2] at hmem
        obtain ⟨t, ht_lo, ht_hi, ht_eq⟩ := hγ_negQuad s
        change (Qv.Q.cornerChart m).chart.scaledEmbed
          (swarmParTorusMap sgn α ρ (torusThickMap (γ s).1.1 (γ s).2.1 ((1 + ε) • w.1))) ∈ _ at hmem
        rw [ht_eq] at hmem
        exact r2b_parTorus_neg_quad_disj_v6KbB Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
          ht_lo ht_hi (γ s).2 (hlt54 0) (hlt54 1) hmem
  obtain ⟨ε_b, hεb0, hbB⟩ := hex_bB
  obtain ⟨ε_self, hεself0, _, hself⟩ := r2b_stage1_torus_normal_shell_avoids_self Qv hLift S1 l j
  obtain ⟨ε_s, hεs0, hseam_cap⟩ := r2b_stage1_seam_meridian_cap_uncond Qv hLift S1 S2_r1 S' l j
    hγ1 (hK_cl.union (v0AllCapBdy_isClosed Qv)) hU_open hSph_avoid hSph_shell hRet_avoid hRet_shell
  let ε₀ : ℝ := min (min ε_self ε_s) (min ε_b r_γ)
  have hε₀0 : 0 < ε₀ := lt_min (lt_min hεself0 hεs0) (lt_min hεb0 hrγ0)
  refine ⟨ε₀, hε₀0, fun ε hε0 hεle => ?_⟩
  have hε_self : ε ≤ ε_self := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_s : ε ≤ ε_s := hεle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε_b : ε ≤ ε_b := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_rγ : ε ≤ r_γ := hεle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨D_seam, hDseam_bdry, hDseam_avoid, hDseam_shell⟩ := hseam_cap ε hε0 hε_s
  let H_path : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => (S1.t l).torusMap j (torusThickMap (γ p.1).1.1 (γ p.1).2.1 ((1 + ε) • p.2.1)),
     ((S1.t l).htor_cd j).continuousOn.comp_continuous
       (s32c_torusThickMap_continuous.comp
         (((continuous_subtype_val.comp (continuous_fst.comp (γ.continuous.comp continuous_fst))).prodMk
           (continuous_subtype_val.comp (continuous_snd.comp (γ.continuous.comp continuous_fst)))).prodMk
           ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε))))
       fun p => (hself (γ p.1) (hγ_mem p.1) p.2 ε hε0 hε_self).1⟩
  let γ_in : C(BoundaryS1, M) :=
    ⟨fun w => H_path (0, w), H_path.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨D_tor, hDtor_bdry, hDtor_sub⟩ :=
    swarm_glue_disc_and_boundary_homotopy D_seam γ_in H_path (fun _ => rfl)
      (fun w => (hDseam_bdry w).symm)
  have hpath_ex : ∀ (s : unitInterval) (w : BoundaryS1),
      H_path (s, w) ∈ U_shell ∧ H_path (s, w) ∉ K_extra := fun s w => by
    have hwn := norm_eq_one_of_boundaryS1 w
    have hth : torusThickMap (γ s).1.1 (γ s).2.1 ((1 + ε) • w.1) ∈ Metric.thickening r_γ K_γ := by
      refine Metric.mem_thickening_iff.mpr ⟨torusThickMap (γ s).1.1 (γ s).2.1 w.1,
        ⟨(s, ⟨w.1, mem_closedBall_zero_iff.mpr hwn.le⟩), trivial, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hvd : ‖(1 + ε) • w.1 - w.1‖ = ε := by
        rw [add_smul, one_smul, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε0.le, hwn, mul_one]
      calc ‖torusThickMap (γ s).1.1 (γ s).2.1 ((1 + ε) • w.1) - torusThickMap (γ s).1.1 (γ s).2.1 w.1‖
          ≤ (1 / 2 : ℝ) * ‖(1 + ε) • w.1 - w.1‖ := r2b_norm_torusThickMap_sub_v (γ s).1 (γ s).2 _ _
        _ < r_γ := by linarith
    exact (hrγ_sub hth).2
  refine ⟨D_tor, hDtor_bdry, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro y ⟨w, rfl⟩ hK
    rcases hDtor_sub w with ⟨w', hw'⟩ | ⟨⟨s, z⟩, hEq⟩
    · refine Set.disjoint_left.mp hDseam_avoid ⟨w', hw'⟩ ?_
      rcases hK with (hKe | hKb) | hS1
      · exact Or.inl (Or.inl hKe)
      · exact Or.inl (Or.inr (r2b_v6StepDKbB_subset_v0AllCapBdy Qv hKb))
      · exact Or.inr hS1
    · rcases hEq ▸ hK with (hKe | hKb) | hS1
      · exact (hpath_ex s z).2 hKe
      · exact hbB ε hε0 hε_b s z hKb
      · exact (hself (γ s) (hγ_mem s) z ε hε0 hε_self).2 hS1
  · rintro _ ⟨w, rfl⟩
    rcases hDtor_sub w with ⟨w', hw'⟩ | ⟨⟨s, z⟩, hEq⟩
    · exact hDseam_shell ⟨w', hw'⟩
    · exact hEq ▸ (hpath_ex s z).1

/-- **100% `b_B`-Free Stage-1 Meridian Cap at `(r2bNegOrthoS1, torusBaseE0)` (`GA` commutator anchor)**. -/
theorem r2b_stage1_ortho_meridian_cap_nobB_A
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {K_extra U_shell : Set M}
    (hK_cl : IsClosed K_extra) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) (K_extra ∪ v0AllCapBdy Qv))
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hRet_avoid : Disjoint (S1.B.swarmRetainedBase S1.ρ l) (K_extra ∪ v0AllCapBdy Qv))
    (hRet_shell : S1.B.swarmRetainedBase S1.ρ l ⊆ U_shell)
    (hPath_avoid_extra : ∀ (s : unitInterval) (v : ClosedD2),
      (S1.t l).torusMap j (torusThickMap (r2bOrthoPathA s).1.1 (r2bOrthoPathA s).2.1 v.1) ∉ K_extra ∧
      (S1.t l).torusMap j (torusThickMap (r2bOrthoPathA s).1.1 (r2bOrthoPathA s).2.1 v.1) ∈ U_shell) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap r2bNegOrthoS1.1 torusBaseE0 ((1 + ε) • w.1))) ∧
          Disjoint (Set.range D_tor)
            (K_extra ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_tor ⊆ U_shell := by
  obtain ⟨h0, h1, hmem, hnq⟩ := r2bOrthoPathA_props
  obtain ⟨ε₀, hε₀, hcap⟩ := r2b_stage1_negQuad_path_cap_nobB Qv hLift hCorner_pw S1 hKind hExt
    S2_r1 S' l j r2bOrthoPathA hmem h1 hnq hK_cl hU_open hSph_avoid hSph_shell hRet_avoid hRet_shell
    hPath_avoid_extra
  exact ⟨ε₀, hε₀, fun ε hε hle => by
    obtain ⟨D, hDb, hDa, hDs⟩ := hcap ε hε hle
    exact ⟨D, fun w => by rw [hDb w, h0]; rfl, hDa, hDs⟩⟩

/-- **100% `b_B`-Free Stage-1 Meridian Cap at `(torusBaseE0, s32cOrthoS1)` (`GB` commutator anchor)**. -/
theorem r2b_stage1_ortho_meridian_cap_nobB_B
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {K_extra U_shell : Set M}
    (hK_cl : IsClosed K_extra) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) (K_extra ∪ v0AllCapBdy Qv))
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hRet_avoid : Disjoint (S1.B.swarmRetainedBase S1.ρ l) (K_extra ∪ v0AllCapBdy Qv))
    (hRet_shell : S1.B.swarmRetainedBase S1.ρ l ⊆ U_shell)
    (hPath_avoid_extra : ∀ (s : unitInterval) (v : ClosedD2),
      (S1.t l).torusMap j (torusThickMap (r2bOrthoPathB s).1.1 (r2bOrthoPathB s).2.1 v.1) ∉ K_extra ∧
      (S1.t l).torusMap j (torusThickMap (r2bOrthoPathB s).1.1 (r2bOrthoPathB s).2.1 v.1) ∈ U_shell) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap torusBaseE0 s32cOrthoS1.1 ((1 + ε) • w.1))) ∧
          Disjoint (Set.range D_tor)
            (K_extra ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_tor ⊆ U_shell := by
  obtain ⟨h0, h1, hmem, hnq⟩ := r2bOrthoPathB_props
  obtain ⟨ε₀, hε₀, hcap⟩ := r2b_stage1_negQuad_path_cap_nobB Qv hLift hCorner_pw S1 hKind hExt
    S2_r1 S' l j r2bOrthoPathB hmem h1
    (fun s => ⟨0, by linarith [Real.pi_pos], le_rfl, hnq s⟩)
    hK_cl hU_open hSph_avoid hSph_shell hRet_avoid hRet_shell hPath_avoid_extra
  exact ⟨ε₀, hε₀, fun ε hε hle => by
    obtain ⟨D, hDb, hDa, hDs⟩ := hcap ε hε hle
    exact ⟨D, fun w => by rw [hDb w, h0]; rfl, hDa, hDs⟩⟩

end SeamAndPathCaps

#print axioms r2b_stage1_torus_normal_shell_avoids_self
#print axioms r2b_stage1_seam_meridian_cap_uncond
#print axioms r2b_stage1_torus_meridian_cap_along_path
#print axioms r2b_stage1_innerQ_collar_disj_all_capBdy
#print axioms r2b_stage1_ortho_meridian_cap_nobB_A
#print axioms r2b_stage1_ortho_meridian_cap_nobB_B

end Poincare4DModern.Core
