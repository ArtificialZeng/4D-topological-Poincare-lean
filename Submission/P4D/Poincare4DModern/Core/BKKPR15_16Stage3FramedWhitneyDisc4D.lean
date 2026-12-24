import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3RelImmersion4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Ch. 15–16 Stage 3/4 — Framed Immersed Whitney Disc Builder on a Collar Chart

Constructs the unified framed immersed Whitney disc builder
`exists_framed_whitney_disc_on_collar_4d`: given ANY smooth oriented 4-manifold `M`,
ANY Whitney-circle collar chart `Φ_col : Metric.thickening ρ_c parabLensBdry4D → M`
(from `exists_whitney_circle_collar_chart_4d`), and a controlled complement 1-connectedness
oracle `h1c` on `M \ K_fill`, produces:
1. an integer boundary-twist count `m : ℤ`,
2. a twisted collar chart `Φ_col' := Φ_col ∘ topTwistDiffeo m` fixing `parabSheetF` and
   `parabSheetG` pointwise identically,
3. a globally `C^∞` immersed 4D framed Whitney neighborhood `Ψ_W : Metric.thickening ρ_W parabLens4D → M`
   with bijective differential everywhere, matching `Φ_col'` identically on the outer collar
   around `parabLensBdry4D`, having finite transverse interior self-double points (all strictly
   inside the interior smooth disc `lensInnerMap ε '' OpenD2`), transverse to arbitrary given
   smooth surfaces `surf`, avoiding given finite point sets `P_pts` and compact 1D curves `curve`,
   and meeting `parabSheetG` in the interior ONLY at the `|m|` explicit transverse boundary-twist
   points!

Used directly by BOTH Stage 3 (clean geometric duals via parallel Fig. 15.9 push-off +
immersed Whitney move) and Stage 4 (BKKPR Prop. 16.1 Whitney discs + outer collars).
-/

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff InnerProductSpace
open Set Filter Topology
open Poincare4DModern.DiffTop Poincare4DModern.Outer

namespace Poincare4DModern.Core

private lemma euc2ProdToEuc4_contDiff : ContDiff ℝ ∞ euc2ProdToEuc4 := by
  have hc1 : ∀ i : Fin 2, ContDiff ℝ ∞ (fun p : Euc 2 × Euc 2 => p.1 i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
  have hc2 : ∀ i : Fin 2, ContDiff ℝ ∞ (fun p : Euc 2 × Euc 2 => p.2 i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have hpi : ContDiff ℝ ∞ (fun p : Euc 2 × Euc 2 => fun k : Fin 4 => euc2ProdToEuc4 p k) := by
    refine contDiff_pi.mpr fun k => ?_
    fin_cases k
    · exact hc1 0
    · exact hc1 1
    · exact hc2 0
    · exact hc2 1
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

private lemma euc4ToEuc2Prod_contDiff : ContDiff ℝ ∞ euc4ToEuc2Prod := by
  have hz : ∀ k : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => z k) := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  refine ContDiff.prodMk ?_ ?_
  · refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k : Fin 2 => ?_)
    fin_cases k <;> [exact hz 0; exact hz 1]
  · refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k : Fin 2 => ?_)
    fin_cases k <;> [exact hz 2; exact hz 3]

private lemma contDiffAt_chart_comp_of_contMDiffAt
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {k : ℕ} {f : Euc k → M} {z : Euc k}
    (hf : ContMDiffAt (𝓘(ℝ, Euc k)) (𝓘(ℝ, Euc4)) ∞ f z) :
    ContDiffAt ℝ ∞ (chartAt Euc4 (f z) ∘ f) z := by
  have h := (contMDiffAt_iff.mp hf).2
  simpa [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe,
    contDiffWithinAt_univ] using h

private lemma multiBdyTwist_slot_disjoint' {n : ℕ} (hn : 0 < n) {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂) (x : ℝ)
    (h1 : |x - (-(1 / 4 : ℝ) + ((r₁.1 : ℝ) + 1 / 2) / (2 * (n : ℝ)))| < 1 / (4 * (n : ℝ))) :
    1 / (4 * (n : ℝ)) < |x - (-(1 / 4 : ℝ) + ((r₂.1 : ℝ) + 1 / 2) / (2 * (n : ℝ)))| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set c₁ := -(1 / 4 : ℝ) + ((r₁.1 : ℝ) + 1 / 2) / (2 * (n : ℝ))
  set c₂ := -(1 / 4 : ℝ) + ((r₂.1 : ℝ) + 1 / 2) / (2 * (n : ℝ))
  have hge1 : (1 : ℝ) ≤ |(r₁.1 : ℝ) - (r₂.1 : ℝ)| := by
    have hne' : r₁.1 ≠ r₂.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with h | h
    · have : (r₁.1 : ℝ) + 1 ≤ (r₂.1 : ℝ) := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
    · have : (r₂.1 : ℝ) + 1 ≤ (r₁.1 : ℝ) := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]; linarith
  have hc_dist : 1 / (2 * (n : ℝ)) ≤ |c₁ - c₂| := by
    have hEq : c₁ - c₂ = ((r₁.1 : ℝ) - (r₂.1 : ℝ)) / (2 * (n : ℝ)) := by dsimp [c₁, c₂]; ring
    rw [hEq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
    exact div_le_div_of_nonneg_right hge1 (by positivity)
  have htri : |c₁ - c₂| ≤ |x - c₁| + |x - c₂| := by
    have : c₁ - c₂ = (x - c₂) - (x - c₁) := by ring
    rw [this, add_comm]; exact abs_sub (x - c₂) (x - c₁)
  have hquarter : 1 / (4 * (n : ℝ)) + 1 / (4 * (n : ℝ)) = 1 / (2 * (n : ℝ)) := by
    field_simp [hn_pos.ne']; ring
  linarith only [hc_dist, htri, h1, hquarter]

private lemma multiBdyTwist4D_slot_eq' {k : ℤ} (hk : k ≠ 0) {lam_box : ℝ} (r : Fin k.natAbs) {z : Euc4}
    (hr : |z 0 - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))| < 1 / (4 * (k.natAbs : ℝ))) :
    let n : ℕ := k.natAbs
    let sgn : ℝ := if 0 ≤ k then 1 else -1
    let c : ℝ := -(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (n : ℝ))
    let w_x : ℝ := 1 / (2 * (n : ℝ))
    let z_loc : Euc4 := WithLp.toLp 2 ![(z 0 - c) / w_x, z 1 / lam_box, z 2 / lam_box, z 3 / lam_box]
    let out := bdyTwistCollarMap sgn 1 z_loc
    multiBdyTwist4D k lam_box z =
      WithLp.toLp 2 ![c + w_x * out 0, lam_box * out 1, lam_box * out 2, lam_box * out 3] := by
  have hn_pos : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  have hw_half : (1 / (2 * (k.natAbs : ℝ))) / 2 = 1 / (4 * (k.natAbs : ℝ)) := by ring
  unfold multiBdyTwist4D
  rw [ite_eq_right hk]
  dsimp only
  let pred : Fin k.natAbs → Bool := fun j : Fin k.natAbs =>
    decide (|z 0 - (-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))| <
      1 / (2 * (k.natAbs : ℝ)) / 2)
  have hfind : (List.finRange k.natAbs).find? pred = some r := by
    cases h : (List.finRange k.natAbs).find? pred with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp h r (List.mem_finRange r)
      dsimp only [pred] at hnone
      rw [hw_half] at hnone
      exact hnone (decide_eq_true hr)
    | some j =>
      have hj_bool : pred j = true := List.find?_some h
      have hj := of_decide_eq_true hj_bool
      rw [hw_half] at hj
      by_cases hjeq : j = r
      · subst hjeq; rfl
      · exfalso
        have hgt := multiBdyTwist_slot_disjoint' hn_pos hjeq (z 0) hj
        linarith only [hr, hgt]
  dsimp only [pred] at hfind
  rw [hfind]

private lemma multiBdyTwist4D_slot_core_eq' {k : ℤ} (hk : k ≠ 0) {lam_box x y : ℝ} (r : Fin k.natAbs)
    (hr : |x - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))| < 1 / (4 * (k.natAbs : ℝ))) :
    let n : ℕ := k.natAbs
    let sgn : ℝ := if 0 ≤ k then 1 else -1
    let c : ℝ := -(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (n : ℝ))
    let w_x : ℝ := 1 / (2 * (n : ℝ))
    let out := bdyTwistCollarMap sgn 1 (WithLp.toLp 2 ![(x - c) / w_x, y / lam_box, (0 : ℝ), 0])
    multiBdyTwist4D k lam_box (WithLp.toLp 2 ![x, y, (0 : ℝ), 0]) =
      WithLp.toLp 2 ![c + w_x * out 0, lam_box * out 1, lam_box * out 2, lam_box * out 3] := by
  have h := multiBdyTwist4D_slot_eq' hk (lam_box := lam_box) r
    (z := WithLp.toLp 2 ![x, y, (0 : ℝ), 0]) (by simpa using hr)
  have harg : (WithLp.toLp 2 ![((WithLp.toLp 2 ![x, y, (0 : ℝ), 0] : Euc4) 0 -
      (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))) / (1 / (2 * (k.natAbs : ℝ))),
      (WithLp.toLp 2 ![x, y, (0 : ℝ), 0] : Euc4) 1 / lam_box,
      (WithLp.toLp 2 ![x, y, (0 : ℝ), 0] : Euc4) 2 / lam_box,
      (WithLp.toLp 2 ![x, y, (0 : ℝ), 0] : Euc4) 3 / lam_box] : Euc4) =
      WithLp.toLp 2 ![(x - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))) / (1 / (2 * (k.natAbs : ℝ))),
        y / lam_box, (0 : ℝ), 0] := by ext i; fin_cases i <;> simp
  dsimp only at h ⊢
  rw [h, harg]

private lemma multiBdyTwist4D_slot_core_bdyTwistP {k : ℤ} (hk : k ≠ 0) {lam_box x y : ℝ} (r : Fin k.natAbs)
    (hr : |x - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))| < 1 / (4 * (k.natAbs : ℝ))) :
    let n : ℕ := k.natAbs
    let sgn : ℝ := if 0 ≤ k then 1 else -1
    let c : ℝ := -(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (n : ℝ))
    let w_x : ℝ := 1 / (2 * (n : ℝ))
    let P := bdyTwistP sgn ((x - c) / w_x) (y / lam_box)
    multiBdyTwist4D k lam_box (WithLp.toLp 2 ![x, y, (0 : ℝ), 0]) =
      WithLp.toLp 2 ![c + w_x * ((x - c) / w_x), lam_box * P 0, lam_box * P 1, lam_box * P 2] := by
  have h := multiBdyTwist4D_slot_core_eq' hk (lam_box := lam_box) (x := x) (y := y) r hr
  dsimp only at h ⊢
  set c := -(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ))
  set w_x := 1 / (2 * (k.natAbs : ℝ))
  have hpre : bdyTwistPreRot (if 0 ≤ k then 1 else -1)
      (WithLp.toLp 2 ![(x - c) / w_x, y / lam_box, (0 : ℝ), 0]) =
      WithLp.toLp 2 ![(x - c) / w_x, y / lam_box, 0, 0] := by
    ext i; fin_cases i <;> simp [bdyTwistPreRot]
  have hcm : bdyTwistCollarMap (if 0 ≤ k then 1 else -1) 1
      (WithLp.toLp 2 ![(x - c) / w_x, y / lam_box, (0 : ℝ), 0]) =
      WithLp.toLp 2 ![(x - c) / w_x,
        bdyTwistP (if 0 ≤ k then 1 else -1) ((x - c) / w_x) (y / lam_box) 0,
        bdyTwistP (if 0 ≤ k then 1 else -1) ((x - c) / w_x) (y / lam_box) 1,
        bdyTwistP (if 0 ≤ k then 1 else -1) ((x - c) / w_x) (y / lam_box) 2] := by
    rw [bdyTwistCollarMap, hpre]; ext i; fin_cases i <;> simp [bdyTwistFramed4D]
  rw [h, hcm]; ext i; fin_cases i <;> rfl

private lemma multiBdyTwist4D_none_eq' {k : ℤ} (hk : k ≠ 0) {lam_box : ℝ} {z : Euc4}
    (hnone : ∀ r : Fin k.natAbs, ¬ |z 0 - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))| < 1 / (4 * (k.natAbs : ℝ))) :
    multiBdyTwist4D k lam_box z = WithLp.toLp 2 ![z 0, z 2, z 1, z 3] := by
  have hw_half : (1 / (2 * (k.natAbs : ℝ))) / 2 = 1 / (4 * (k.natAbs : ℝ)) := by ring
  unfold multiBdyTwist4D
  rw [ite_eq_right hk]
  dsimp only
  have hfind : (List.finRange k.natAbs).find? (fun r : Fin k.natAbs =>
      decide (|z 0 - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))| <
        1 / (2 * (k.natAbs : ℝ)) / 2)) = none := by
    rw [List.find?_eq_none]
    intro r _
    rw [hw_half]
    simp only [decide_eq_true_eq]
    exact hnone r
  rw [hfind]

/-! ## Part 1 — Explicit Smooth Lens Map, Inverse, and Collar Layering Geometry -/

section LensGeometry4D

/-- Open interior of the 2D parabola Whitney lens inside `Euc4` (`x₀ = x₃ = 0`, `|x₁| < 1`,
`x₁² - 1 < x₂ < 1 - x₁²`). -/
def parabLensInt4D : Set Euc4 :=
  {x : Euc4 | x 0 = 0 ∧ x 3 = 0 ∧ |x 1| < 1 ∧ x 1 ^ 2 - 1 < x 2 ∧ x 2 < 1 - x 1 ^ 2}

/-- Explicit closed-form smooth inverse of `lensInnerMap ε` on `{p : Euc 2 | |p 0| < 1 - ε}`
(in fact on `{p | (p 0 / (1 - ε))^2 < 1 + ε^2 ∧ p 0 ^ 2 < 1}`). -/
def lensInnerMapInv (ε : ℝ) (p : Euc 2) : Euc 2 :=
  let u0 := p 0 / (1 - ε)
  WithLp.toLp 2 ![u0, p 1 * Real.sqrt (1 - u0 ^ 2 + ε ^ 2) / ((1 - ε) * (1 - p 0 ^ 2))]

lemma lensInnerMapInv_lensInnerMap {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {u : Euc 2}
    (hu0 : u 0 ^ 2 < 1 + ε ^ 2) (hp0 : ((1 - ε) * u 0) ^ 2 < 1) :
    lensInnerMapInv ε (lensInnerMap ε u) = u := by
  have h1me : (0 : ℝ) < 1 - ε := by linarith
  have hrad_pos : 0 < 1 - u 0 ^ 2 + ε ^ 2 := by linarith
  have hden_pos : 0 < 1 - ((1 - ε) * u 0) ^ 2 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - u 0 ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have hu0_eq : (1 - ε) * u 0 / (1 - ε) = u 0 := mul_div_cancel_left₀ (u 0) h1me.ne'
  ext i; fin_cases i
  · change (1 - ε) * u 0 / (1 - ε) = u 0; exact hu0_eq
  · change ((1 - ε) * (1 - ((1 - ε) * u 0) ^ 2) / Real.sqrt (1 - u 0 ^ 2 + ε ^ 2) * u 1) *
        Real.sqrt (1 - ((1 - ε) * u 0 / (1 - ε)) ^ 2 + ε ^ 2) /
        ((1 - ε) * (1 - ((1 - ε) * u 0) ^ 2)) = u 1
    rw [hu0_eq, div_eq_iff (mul_ne_zero h1me.ne' hden_pos.ne'),
      div_mul_eq_mul_div, mul_assoc, div_mul_cancel₀ _ hsqrt_pos.ne']
    ring

lemma lensInnerMap_lensInnerMapInv {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {p : Euc 2}
    (hp0 : p 0 ^ 2 < 1) (hrad : (p 0 / (1 - ε)) ^ 2 < 1 + ε ^ 2) :
    lensInnerMap ε (lensInnerMapInv ε p) = p := by
  have h1me : (0 : ℝ) < 1 - ε := by linarith
  have hrad_pos : 0 < 1 - (p 0 / (1 - ε)) ^ 2 + ε ^ 2 := by linarith
  have hden_pos : 0 < 1 - p 0 ^ 2 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - (p 0 / (1 - ε)) ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have hp0_eq : (1 - ε) * (p 0 / (1 - ε)) = p 0 := mul_div_cancel₀ (p 0) h1me.ne'
  ext i; fin_cases i
  · change (1 - ε) * (p 0 / (1 - ε)) = p 0; exact hp0_eq
  · change (1 - ε) * (1 - ((1 - ε) * (p 0 / (1 - ε))) ^ 2) /
        Real.sqrt (1 - (p 0 / (1 - ε)) ^ 2 + ε ^ 2) *
        (p 1 * Real.sqrt (1 - (p 0 / (1 - ε)) ^ 2 + ε ^ 2) / ((1 - ε) * (1 - p 0 ^ 2))) = p 1
    rw [hp0_eq]
    have hmul : (1 - ε) * (1 - p 0 ^ 2) / Real.sqrt (1 - (p 0 / (1 - ε)) ^ 2 + ε ^ 2) *
        (p 1 * Real.sqrt (1 - (p 0 / (1 - ε)) ^ 2 + ε ^ 2) / ((1 - ε) * (1 - p 0 ^ 2))) =
        ((1 - ε) * (1 - p 0 ^ 2) / ((1 - ε) * (1 - p 0 ^ 2))) *
          (Real.sqrt (1 - (p 0 / (1 - ε)) ^ 2 + ε ^ 2) / Real.sqrt (1 - (p 0 / (1 - ε)) ^ 2 + ε ^ 2)) * p 1 := by ring
    rw [hmul, div_self (mul_ne_zero h1me.ne' hden_pos.ne'), div_self hsqrt_pos.ne', one_mul, one_mul]

lemma lensInnerMapInv_contDiffOn {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ContDiffOn ℝ ∞ (lensInnerMapInv ε)
      {p : Euc 2 | p 0 ^ 2 < 1 ∧ (p 0 / (1 - ε)) ^ 2 < 1 + ε ^ 2} := by
  let S : Set (Euc 2) := {p : Euc 2 | p 0 ^ 2 < 1 ∧ (p 0 / (1 - ε)) ^ 2 < 1 + ε ^ 2}
  have h1me : (0 : ℝ) < 1 - ε := by linarith
  have hp0 : ContDiffOn ℝ ∞ (fun p : Euc 2 => p 0) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
  have hp1 : ContDiffOn ℝ ∞ (fun p : Euc 2 => p 1) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
  have hu0 : ContDiffOn ℝ ∞ (fun p : Euc 2 => p 0 / (1 - ε)) S := hp0.div_const (1 - ε)
  have hrad : ContDiffOn ℝ ∞ (fun p : Euc 2 => 1 - (p 0 / (1 - ε)) ^ 2 + ε ^ 2) S :=
    (contDiffOn_const.sub (hu0.pow 2)).add contDiffOn_const
  have hsqrt : ContDiffOn ℝ ∞ (fun p : Euc 2 => Real.sqrt (1 - (p 0 / (1 - ε)) ^ 2 + ε ^ 2)) S :=
    hrad.sqrt fun p hp => (by linarith [hp.2] : 1 - (p 0 / (1 - ε)) ^ 2 + ε ^ 2 ≠ 0)
  have hden : ContDiffOn ℝ ∞ (fun p : Euc 2 => (1 - ε) * (1 - p 0 ^ 2)) S :=
    contDiffOn_const.mul (contDiffOn_const.sub (hp0.pow 2))
  have hpi : ContDiffOn ℝ ∞ (fun p : Euc 2 => fun k : Fin 2 => lensInnerMapInv ε p k) S := by
    rw [contDiffOn_pi]; intro k; fin_cases k
    · exact hu0
    · exact (hp1.mul hsqrt).div hden fun p hp => (mul_pos h1me (by linarith [hp.1])).ne'
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn hpi

lemma lensInnerMap_bijective_fderiv {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {u : Euc 2}
    (hu0 : u 0 ^ 2 < 1 + ε ^ 2) (hp0 : ((1 - ε) * u 0) ^ 2 < 1) :
    Function.Bijective (fderiv ℝ (lensInnerMap ε) u) := by
  have h1me : (0 : ℝ) < 1 - ε := by linarith
  have hS1_open : IsOpen {v : Euc 2 | v 0 ^ 2 < 1 + ε ^ 2} :=
    isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2) continuous_const
  have hS2_open : IsOpen {p : Euc 2 | p 0 ^ 2 < 1 ∧ (p 0 / (1 - ε)) ^ 2 < 1 + ε ^ 2} :=
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2) continuous_const).inter
      (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.div_const (1 - ε)).pow 2) continuous_const)
  have hmem2 : lensInnerMap ε u ∈ {p : Euc 2 | p 0 ^ 2 < 1 ∧ (p 0 / (1 - ε)) ^ 2 < 1 + ε ^ 2} := by
    refine ⟨hp0, ?_⟩
    change ((1 - ε) * u 0 / (1 - ε)) ^ 2 < 1 + ε ^ 2
    rw [mul_div_cancel_left₀ (u 0) h1me.ne']; exact hu0
  have hd1 : DifferentiableAt ℝ (lensInnerMap ε) u :=
    ((lensInnerMap_contDiffOn hε0).contDiffAt (hS1_open.mem_nhds hu0)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (lensInnerMapInv ε) (lensInnerMap ε u) :=
    ((lensInnerMapInv_contDiffOn hε0 hε1).contDiffAt (hS2_open.mem_nhds hmem2)).differentiableAt (by simp)
  have hcomp_ev : (lensInnerMapInv ε ∘ lensInnerMap ε) =ᶠ[𝓝 u] id := by
    have hU : IsOpen ({v : Euc 2 | v 0 ^ 2 < 1 + ε ^ 2} ∩ {v : Euc 2 | ((1 - ε) * v 0) ^ 2 < 1}) :=
      hS1_open.inter (isOpen_lt ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).pow 2) continuous_const)
    filter_upwards [hU.mem_nhds ⟨hu0, hp0⟩] with v hv
    exact lensInnerMapInv_lensInnerMap hε0 hε1 hv.1 hv.2
  have hcomp : (fderiv ℝ (lensInnerMapInv ε) (lensInnerMap ε u)).comp (fderiv ℝ (lensInnerMap ε) u) =
      ContinuousLinearMap.id ℝ (Euc 2) := by
    have h1 := (hd2.hasFDerivAt.comp u hd1.hasFDerivAt).fderiv
    rw [hcomp_ev.fderiv_eq, fderiv_id] at h1
    exact h1.symm
  have hinj : Function.Injective (fderiv ℝ (lensInnerMap ε) u) := fun a b hab => by
    have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L a) hcomp
    have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L b) hcomp
    dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, hab, h2]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Every point `lensInnerMap ε u` (`u ∈ closedBall 0 1`) over `|p 0| ≤ 1/2` stays strictly below
the top arc `1 - p 0 ^ 2` by at least `(3/4) * ε`! -/
lemma lensInnerMap_top_margin {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    {u : Euc 2} (hu : u ∈ Metric.closedBall (0 : Euc 2) 1)
    (hs : |lensInnerMap ε u 0| ≤ 1 / 2) :
    (3 / 4 : ℝ) * ε < 1 - (lensInnerMap ε u 0) ^ 2 - lensInnerMap ε u 1 := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 ≤ 1 := by
    have h1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
    have h2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  have hp0_sq : (lensInnerMap ε u 0) ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (lensInnerMap ε u 0), hs]
  have hden_pos : 0 < Real.sqrt (1 - u 0 ^ 2 + ε ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (u 1), sq_pos_of_pos hε0])
  have hu1_lt : |u 1| < Real.sqrt (1 - u 0 ^ 2 + ε ^ 2) := by
    have h1 : u 1 ^ 2 < 1 - u 0 ^ 2 + ε ^ 2 := by nlinarith [sq_pos_of_pos hε0]
    have h2 : |u 1| ^ 2 < (Real.sqrt (1 - u 0 ^ 2 + ε ^ 2)) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (by nlinarith [sq_nonneg (u 1), sq_pos_of_pos hε0])]; exact h1
    nlinarith [abs_nonneg (u 1), hden_pos]
  have hfrac_lt1 : |u 1| / Real.sqrt (1 - u 0 ^ 2 + ε ^ 2) < 1 := (div_lt_one hden_pos).mpr hu1_lt
  have hA : 3 / 4 ≤ 1 - (lensInnerMap ε u 0) ^ 2 := by linarith
  have hB : 0 < (1 - ε) * (1 - (lensInnerMap ε u 0) ^ 2) := mul_pos (by linarith) (by linarith)
  have hp1_le : lensInnerMap ε u 1 < (1 - ε) * (1 - (lensInnerMap ε u 0) ^ 2) := by
    have habs : |lensInnerMap ε u 1| < (1 - ε) * (1 - (lensInnerMap ε u 0) ^ 2) := by
      change |(1 - ε) * (1 - ((1 - ε) * u 0) ^ 2) / Real.sqrt (1 - u 0 ^ 2 + ε ^ 2) * u 1| < _
      have hp0_eq : lensInnerMap ε u 0 = (1 - ε) * u 0 := rfl
      rw [← hp0_eq, abs_mul, abs_div, abs_mul, abs_of_pos (by linarith : 0 < 1 - ε),
        abs_of_pos (by linarith : 0 < 1 - (lensInnerMap ε u 0) ^ 2), abs_of_pos hden_pos]
      have hEq : (1 - ε) * (1 - (lensInnerMap ε u 0) ^ 2) / Real.sqrt (1 - u 0 ^ 2 + ε ^ 2) * |u 1| =
          (1 - ε) * (1 - (lensInnerMap ε u 0) ^ 2) * (|u 1| / Real.sqrt (1 - u 0 ^ 2 + ε ^ 2)) := by ring
      rw [hEq]; nlinarith only [hfrac_lt1, hB]
    exact (abs_lt.mp habs).2
  nlinarith only [hp1_le, hA, hε0]

/-- Every point `z ∈ Metric.thickening ρ parabLens4D` whose 2D projection `(z 1, z 2)` lies outside
`lensInnerMap ε '' Metric.ball 0 (1 - ε^2)` lies inside `Metric.thickening (15 * ε + ρ) parabLensBdry4D`! -/
lemma thickening_parabLens4D_compl_sub_bdry {ε ρ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 8) (hρ : 0 < ρ)
    {z : Euc4} (hz : z ∈ Metric.thickening ρ parabLens4D)
    (hout : (WithLp.toLp 2 ![z 1, z 2] : Euc 2) ∉ lensInnerMap ε '' Metric.ball (0 : Euc 2) (1 - ε ^ 2)) :
    z ∈ Metric.thickening (15 * ε + ρ) parabLensBdry4D := by
  rcases Metric.mem_thickening_iff.mp hz with ⟨w, hw, hzw⟩
  let p : Euc 2 := WithLp.toLp 2 ![z 1, z 2]
  let q_w : Euc 2 := WithLp.toLp 2 ![w 1, w 2]
  have hqw_mem : q_w ∈ parabLens2D := ⟨hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2⟩
  by_cases hp_in : p ∈ parabLens2D
  · obtain ⟨b, hb, hpb⟩ := lensInnerMap_compl_close_bdry hε0 hε1 hp_in hout
    let b4 : Euc4 := WithLp.toLp 2 ![(0 : ℝ), b 0, b 1, 0]
    have hb4 : b4 ∈ parabLensBdry4D := ⟨rfl, rfl, hb.1, hb.2⟩
    refine Metric.mem_thickening_iff.mpr ⟨b4, hb4, ?_⟩
    have hzd : dist z b4 ≤ dist p b + dist z (WithLp.toLp 2 ![(0 : ℝ), z 1, z 2, 0]) := by
      have h1 : dist z b4 ≤ dist z (WithLp.toLp 2 ![(0 : ℝ), z 1, z 2, 0]) +
          dist (WithLp.toLp 2 ![(0 : ℝ), z 1, z 2, 0]) b4 := dist_triangle _ _ _
      have h2 : dist (WithLp.toLp 2 ![(0 : ℝ), z 1, z 2, 0]) b4 = dist p b := by
        rw [dist_eq_norm, dist_eq_norm]
        have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), z 1, z 2, 0] : Euc4) - b4‖ ^ 2 = ‖p - b‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [b4, p]
        nlinarith [norm_nonneg ((WithLp.toLp 2 ![(0 : ℝ), z 1, z 2, 0] : Euc4) - b4), norm_nonneg (p - b)]
      linarith
    have hproj : dist z (WithLp.toLp 2 ![(0 : ℝ), z 1, z 2, 0]) ≤ dist z w := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsq : ‖z - (WithLp.toLp 2 ![(0 : ℝ), z 1, z 2, 0] : Euc4)‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
        simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, sub_zero, sub_self,
          Real.norm_eq_abs, sq_abs, hw.1, hw.2.1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        nlinarith [sq_nonneg (z 1 - w 1), sq_nonneg (z 2 - w 2)]
      nlinarith [norm_nonneg (z - WithLp.toLp 2 ![(0 : ℝ), z 1, z 2, 0]), norm_nonneg (z - w)]
    linarith
  · -- `p ∉ parabLens2D`, while `q_w ∈ parabLens2D`: segment `[q_w, p]` crosses `parabLensBdry2D`!
    -- Project `p` along the straight segment from `q_w` to `p` by IVT on `φ(t) = max(|s(t)| - 1, s(t)² - 1 - y(t), y(t) - (1 - s(t)²))`!
    let seg : ℝ → Euc 2 := fun t => (1 - t) • q_w + t • p
    let φ : ℝ → ℝ := fun t =>
      max (|seg t 0| - 1) (max ((seg t 0) ^ 2 - 1 - seg t 1) (seg t 1 - (1 - (seg t 0) ^ 2)))
    have hφ_cont : Continuous φ := by
      have hseg : Continuous seg := ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
      have hs0 : Continuous (fun t => seg t 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hseg
      have hs1 : Continuous (fun t => seg t 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hseg
      exact (hs0.abs.sub continuous_const).max
        ((((hs0.pow 2).sub continuous_const).sub hs1).max (hs1.sub (continuous_const.sub (hs0.pow 2))))
    have hφ0 : φ 0 ≤ 0 := by
      have hseg0 : seg 0 = q_w := by simp [seg]
      dsimp only [φ]; rw [hseg0]
      exact max_le (by linarith [hqw_mem.1]) (max_le (by linarith [hqw_mem.2.1]) (by linarith [hqw_mem.2.2]))
    have hφ1 : 0 < φ 1 := by
      have hseg1 : seg 1 = p := by simp [seg]
      dsimp only [φ]; rw [hseg1]
      by_contra hle; push Not at hle
      have h1 : |p 0| ≤ 1 := by
        linarith [le_max_left (|p 0| - 1) (max (p 0 ^ 2 - 1 - p 1) (p 1 - (1 - p 0 ^ 2)))]
      have h2 : p 0 ^ 2 - 1 ≤ p 1 := by
        linarith [(le_max_left (p 0 ^ 2 - 1 - p 1) (p 1 - (1 - p 0 ^ 2))).trans
          (le_max_right (|p 0| - 1) (max (p 0 ^ 2 - 1 - p 1) (p 1 - (1 - p 0 ^ 2))))]
      have h3 : p 1 ≤ 1 - p 0 ^ 2 := by
        linarith [(le_max_right (p 0 ^ 2 - 1 - p 1) (p 1 - (1 - p 0 ^ 2))).trans
          (le_max_right (|p 0| - 1) (max (p 0 ^ 2 - 1 - p 1) (p 1 - (1 - p 0 ^ 2))))]
      exact hp_in ⟨h1, h2, h3⟩
    obtain ⟨t, ht_Icc, ht_zero⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
      hφ_cont.continuousOn ⟨hφ0, hφ1.le⟩
    let b : Euc 2 := seg t
    have hb_mem : b ∈ parabLensBdry2D := by
      have hle0 : φ t ≤ 0 := ht_zero.le
      have h1 : |b 0| ≤ 1 := by
        linarith [le_max_left (|b 0| - 1) (max (b 0 ^ 2 - 1 - b 1) (b 1 - (1 - b 0 ^ 2)))]
      have h2 : b 0 ^ 2 - 1 ≤ b 1 := by
        linarith [(le_max_left (b 0 ^ 2 - 1 - b 1) (b 1 - (1 - b 0 ^ 2))).trans
          (le_max_right (|b 0| - 1) (max (b 0 ^ 2 - 1 - b 1) (b 1 - (1 - b 0 ^ 2))))]
      have h3 : b 1 ≤ 1 - b 0 ^ 2 := by
        linarith [(le_max_right (b 0 ^ 2 - 1 - b 1) (b 1 - (1 - b 0 ^ 2))).trans
          (le_max_right (|b 0| - 1) (max (b 0 ^ 2 - 1 - b 1) (b 1 - (1 - b 0 ^ 2))))]
      refine ⟨h1, ?_⟩
      -- Since `φ t = 0`, one of the three terms in `max` equals `0`!
      have hcases : |b 0| - 1 = 0 ∨ b 0 ^ 2 - 1 - b 1 = 0 ∨ b 1 - (1 - b 0 ^ 2) = 0 := by
        rcases eq_or_lt_of_le (le_max_left (|b 0| - 1) (max (b 0 ^ 2 - 1 - b 1) (b 1 - (1 - b 0 ^ 2)))) with hA | hA
        · left; linarith
        · right
          have hmax : max (b 0 ^ 2 - 1 - b 1) (b 1 - (1 - b 0 ^ 2)) = 0 := by
            have := ht_zero; dsimp only [φ] at this
            rcases max_choice (|b 0| - 1) (max (b 0 ^ 2 - 1 - b 1) (b 1 - (1 - b 0 ^ 2))) with hL | hR
            · exfalso; linarith
            · linarith
          rcases max_choice (b 0 ^ 2 - 1 - b 1) (b 1 - (1 - b 0 ^ 2)) with hL | hR
          · left; linarith
          · right; linarith
      rcases hcases with hA | hB | hC
      · have hsq1 : b 0 ^ 2 = 1 := by
          have habs : |b 0| = 1 := by linarith
          rw [← sq_abs, habs]; norm_num
        left; linarith
      · left; linarith
      · right; linarith
    let b4 : Euc4 := WithLp.toLp 2 ![(0 : ℝ), b 0, b 1, 0]
    have hb4 : b4 ∈ parabLensBdry4D := ⟨rfl, rfl, hb_mem.1, hb_mem.2⟩
    refine Metric.mem_thickening_iff.mpr ⟨b4, hb4, ?_⟩
    -- Since `b = (1 - t) q_w + t p` with `t ∈ [0, 1]`, `‖p - b‖ = (1 - t) ‖p - q_w‖ ≤ ‖p - q_w‖`!
    have hpb_le : ‖p - b‖ ≤ ‖p - q_w‖ := by
      have hdiff : p - b = (1 - t) • (p - q_w) := by dsimp only [b, seg]; module
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht_Icc.2])]
      nlinarith [ht_Icc.1, norm_nonneg (p - q_w)]
    have hzb_le : dist z b4 ≤ dist z w := by
      rw [dist_eq_norm, dist_eq_norm]
      have h1 : ‖z - b4‖ ^ 2 = z 0 ^ 2 + ‖p - b‖ ^ 2 + z 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [b4, p]; ring
      have h2 : ‖z - w‖ ^ 2 = z 0 ^ 2 + ‖p - q_w‖ ^ 2 + z 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [q_w, p, hw.1, hw.2.1]; ring
      have hsq : ‖z - b4‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
        rw [h1, h2]; nlinarith [hpb_le, norm_nonneg (p - b), norm_nonneg (p - q_w)]
      nlinarith [norm_nonneg (z - b4), norm_nonneg (z - w)]
    linarith

end LensGeometry4D

/-! ## Part 2 — Top-Twist Chart Diffeomorphism & Multi-Twist Collar Map -/

section TopTwistCollar4D

/-- `y ↦ bdyTwistP sgn x y` is globally injective on `[0, ∞)` (ZERO self-intersections!). -/
lemma bdyTwistP_injOn_nonneg (sgn x : ℝ) :
    Set.InjOn (fun y : ℝ => bdyTwistP sgn x y) (Set.Ici (0 : ℝ)) := by
  intro y₁ hy₁ y₂ hy₂ hEq
  set θ := bdyTwistAngle sgn x
  set c := Real.cos θ
  set s := Real.sin θ
  have h0 : bdyTwistH y₁ * (1 - c) = bdyTwistH y₂ * (1 - c) := by
    simpa [bdyTwistP, θ, c] using congrArg (fun v : Euc 3 => v 0) hEq
  have h1 : y₁ * (bdyTwistB y₁ + (1 - bdyTwistB y₁) * c) =
      y₂ * (bdyTwistB y₂ + (1 - bdyTwistB y₂) * c) := by
    simpa [bdyTwistP, θ, c] using congrArg (fun v : Euc 3 => v 1) hEq
  have h2 : y₁ * (1 - bdyTwistB y₁) * s = y₂ * (1 - bdyTwistB y₂) * s := by
    simpa [bdyTwistP, θ, s] using congrArg (fun v : Euc 3 => v 2) hEq
  by_cases hs : s ≠ 0
  · -- Universal algebraic identity: `s * P₁(y) + (1 - c) * P₂(y) = y * s`!
    have hcomb : y₁ * s = y₂ * s := by
      have hid : ∀ y, s * (y * (bdyTwistB y + (1 - bdyTwistB y) * c)) +
          (1 - c) * (y * (1 - bdyTwistB y) * s) = y * s := fun y => by ring
      rw [← hid y₁, ← hid y₂, h1, h2]
    exact mul_right_cancel₀ hs hcomb
  · push Not at hs
    have hc_sq : c ^ 2 = 1 := by
      have := Real.cos_sq_add_sin_sq θ; rw [show Real.sin θ = 0 from hs] at this; linarith
    rcases sq_eq_one_iff.mp hc_sq with hc1 | hcm1
    · -- `c = 1`: `P₁(y) = y`!
      rw [hc1] at h1; linarith
    · -- `c = -1`: `P₀(y) = 2 H(y)`, `P₁(y) = y * (2 B(y) - 1)`.
      rw [hcm1] at h0 h1
      have hH_eq : bdyTwistH y₁ = bdyTwistH y₂ := by linarith
      have hB_eq : y₁ * (2 * bdyTwistB y₁ - 1) = y₂ * (2 * bdyTwistB y₂ - 1) := by linarith
      have hst_half : Real.smoothTransition (1 / 2 : ℝ) = 1 / 2 := by
        unfold Real.smoothTransition
        have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
        rw [h]
        have hpos := expNegInvGlue.pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
        field_simp [hpos.ne']
        ring
      have hB_sign : ∀ y : ℝ, (0 ≤ y → y ≤ 1 → y * (2 * bdyTwistB y - 1) ≤ 0) ∧
          (1 < y → 0 < y * (2 * bdyTwistB y - 1)) := fun y => by
        constructor
        · intro hy0 hy
          have hble : bdyTwistB y ≤ 1 / 2 := by
            unfold bdyTwistB
            by_cases h0' : y - 1 / 2 ≤ 0
            · rw [Real.smoothTransition.zero_of_nonpos h0']; norm_num
            · push Not at h0'
              calc Real.smoothTransition (y - 1 / 2)
                  ≤ Real.smoothTransition (1 / 2) :=
                    strictMonoOn_smoothTransition.monotoneOn ⟨h0'.le, by linarith⟩ ⟨by norm_num, by norm_num⟩ (by linarith)
                _ = 1 / 2 := hst_half
          nlinarith
        · intro hy
          have hbgt : 1 / 2 < bdyTwistB y := by
            unfold bdyTwistB
            by_cases h1' : 1 ≤ y - 1 / 2
            · rw [Real.smoothTransition.one_of_one_le h1']; norm_num
            · push Not at h1'
              calc (1 / 2 : ℝ) = Real.smoothTransition (1 / 2) := hst_half.symm
                _ < Real.smoothTransition (y - 1 / 2) :=
                    strictMonoOn_smoothTransition ⟨by norm_num, by norm_num⟩ ⟨by linarith, h1'.le⟩ (by linarith)
          nlinarith
      have hnonpos : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → y * (2 * bdyTwistB y - 1) ≤ 0 := fun y hy0 hy1 =>
        (hB_sign y).1 hy0 hy1
      by_cases hgt1 : 1 < y₁
      · have hgt2 : 1 < y₂ := by
          by_contra hle2; push Not at hle2
          have := (hB_sign y₁).2 hgt1; have := hnonpos y₂ hy₂ hle2; linarith
        -- Strictly increasing on `(1, ∞)`!
        have hmono : ∀ a b : ℝ, 1 < a → a < b → a * (2 * bdyTwistB a - 1) < b * (2 * bdyTwistB b - 1) := by
          intro a b ha hab
          have hb_le : bdyTwistB a ≤ bdyTwistB b := by
            unfold bdyTwistB
            by_cases hb1 : 1 ≤ b - 1 / 2
            · rw [Real.smoothTransition.one_of_one_le hb1]; exact Real.smoothTransition.le_one _
            · push Not at hb1
              exact strictMonoOn_smoothTransition.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, hb1.le⟩ (by linarith)
          have hpos_a : 0 < 2 * bdyTwistB a - 1 := by
            have := (hB_sign a).2 ha; nlinarith
          nlinarith
        rcases lt_trichotomy y₁ y₂ with hlt | heq | hgt
        · exfalso; linarith [hmono y₁ y₂ hgt1 hlt]
        · exact heq
        · exfalso; linarith [hmono y₂ y₁ hgt2 hgt]
      · push Not at hgt1
        have hle2 : y₂ ≤ 1 := by
          by_contra hgt2; push Not at hgt2
          have := (hB_sign y₂).2 hgt2; have := hnonpos y₁ hy₁ hgt1; linarith
        -- On `[0, 1]`, `bdyTwistH y = Real.smoothTransition ((y - 1/4) / (3/2))`!
        have hH_simp : ∀ y : ℝ, y ≤ 1 → bdyTwistH y = Real.smoothTransition ((y - 1 / 4) / (3 / 2)) := fun y hy => by
          unfold bdyTwistH
          rw [show Real.smoothTransition ((y - 2) / 32) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith),
            sub_zero, mul_one]
        rw [hH_simp y₁ hgt1, hH_simp y₂ hle2] at hH_eq
        by_cases h14 : y₁ ≤ 1 / 4
        · have h24 : y₂ ≤ 1 / 4 := by
            by_contra h2gt; push Not at h2gt
            rw [show Real.smoothTransition ((y₁ - 1 / 4) / (3 / 2)) = 0 from
              Real.smoothTransition.zero_of_nonpos (by linarith)] at hH_eq
            have hpos2 : 0 < Real.smoothTransition ((y₂ - 1 / 4) / (3 / 2)) :=
              Real.smoothTransition.pos_of_pos (by linarith)
            linarith
          have hb1 : bdyTwistB y₁ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
          have hb2 : bdyTwistB y₂ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
          rw [hb1, hb2] at hB_eq; linarith
        · push Not at h14
          have h24 : 1 / 4 < y₂ := by
            by_contra h2le; push Not at h2le
            rw [show Real.smoothTransition ((y₂ - 1 / 4) / (3 / 2)) = 0 from
              Real.smoothTransition.zero_of_nonpos (by linarith)] at hH_eq
            have hpos1 : 0 < Real.smoothTransition ((y₁ - 1 / 4) / (3 / 2)) :=
              Real.smoothTransition.pos_of_pos (by linarith)
            linarith
          have hinj := strictMonoOn_smoothTransition.injOn
            (⟨by linarith, by linarith⟩ : (y₁ - 1 / 4) / (3 / 2) ∈ Set.Icc (0 : ℝ) 1)
            (⟨by linarith, by linarith⟩ : (y₂ - 1 / 4) / (3 / 2) ∈ Set.Icc (0 : ℝ) 1) hH_eq
          linarith

/-- Piecewise-global ambient top-arc boundary-twist chart diffeomorphism `topTwistDiffeo m`:
applies `topBoxToParab ∘ rot23By (multiBdyTwistAngle m) ∘ parabToTopBox` on `{p 2 > 0}`, and
the identity on `{p 2 ≤ 0}`.
On `Metric.thickening ρ_c parabLensBdry4D` (`ρ_c < 1/4`), this is `C^∞`, bijective with inverse
`topTwistDiffeo (-m)`, and fixes EVERY point of `parabSheetF`, `parabSheetG`, and `parabLensBdry4D`! -/
def topTwistDiffeo (m : ℤ) (p : Euc4) : Euc4 :=
  if 0 < p 2 then topBoxToParab (rot23By (multiBdyTwistAngle m) (parabToTopBox p)) else p

lemma topTwistDiffeo_eq_self_of_abs_ge (m : ℤ) {p : Euc4} (hp1 : (1 / 4 : ℝ) ≤ |p 1|) :
    topTwistDiffeo m p = p := by
  unfold topTwistDiffeo
  split_ifs with hp2
  · have hcos : Real.cos (multiBdyTwistAngle m (p 1)) = 1 := by
      rcases le_or_gt 0 (p 1) with h0 | h0
      · rw [abs_of_nonneg h0] at hp1
        rw [multiBdyTwistAngle_end_right m hp1,
          ← zero_add ((m : ℝ) * (2 * Real.pi)), Real.cos_add_int_mul_two_pi, Real.cos_zero]
      · rw [abs_of_neg h0] at hp1
        rw [multiBdyTwistAngle_zero_left m (by linarith), Real.cos_zero]
    have hsin : Real.sin (multiBdyTwistAngle m (p 1)) = 0 := by
      rcases le_or_gt 0 (p 1) with h0 | h0
      · rw [abs_of_nonneg h0] at hp1
        rw [multiBdyTwistAngle_end_right m hp1,
          ← zero_add ((m : ℝ) * (2 * Real.pi)), Real.sin_add_int_mul_two_pi, Real.sin_zero]
      · rw [abs_of_neg h0] at hp1
        rw [multiBdyTwistAngle_zero_left m (by linarith), Real.sin_zero]
    have hrot : rot23By (multiBdyTwistAngle m) (parabToTopBox p) = parabToTopBox p := by
      ext i; fin_cases i <;> simp [rot23By, parabToTopBox, hcos, hsin]
    rw [hrot, topBoxToParab_parabToTopBox]
  · rfl

lemma topTwistDiffeo_fixes_parabSheetF (m : ℤ) (s t : ℝ) :
    topTwistDiffeo m (parabSheetF (WithLp.toLp 2 ![s, t])) = parabSheetF (WithLp.toLp 2 ![s, t]) := by
  by_cases hs : (1 / 4 : ℝ) ≤ |s|
  · exact topTwistDiffeo_eq_self_of_abs_ge m (by simpa [parabSheetF] using hs)
  · push Not at hs
    have hneg : ¬ (0 < (parabSheetF (WithLp.toLp 2 ![s, t])) 2) := by
      change ¬ (0 < s ^ 2 - 1)
      have : s ^ 2 < 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg s, hs]
      linarith
    unfold topTwistDiffeo; rw [if_neg hneg]

lemma topTwistDiffeo_fixes_parabSheetG (m : ℤ) (t s : ℝ) :
    topTwistDiffeo m (parabSheetG (WithLp.toLp 2 ![t, s])) = parabSheetG (WithLp.toLp 2 ![t, s]) := by
  unfold topTwistDiffeo
  split_ifs with hp2
  · have hparab : parabToTopBox (parabSheetG (WithLp.toLp 2 ![t, s])) = WithLp.toLp 2 ![s, t, (0 : ℝ), 0] := by
      ext i; fin_cases i <;> simp [parabToTopBox, parabSheetG]
    rw [hparab, rot23By_fixes_G, topBoxToParab_parabSheetG]
  · rfl

lemma topTwistDiffeo_fixes_parabLensBdry4D (m : ℤ) {p : Euc4} (hp : p ∈ parabLensBdry4D) :
    topTwistDiffeo m p = p := by
  rcases hp with ⟨hp0, hp3, _, h2 | h2⟩
  · have hp_eq : p = parabSheetF (WithLp.toLp 2 ![p 1, 0]) := by
      ext i; fin_cases i <;> simp [parabSheetF, hp0, hp3, h2]
    rw [hp_eq, topTwistDiffeo_fixes_parabSheetF]
  · have hp_eq : p = parabSheetG (WithLp.toLp 2 ![0, p 1]) := by
      ext i; fin_cases i <;> simp [parabSheetG, hp0, hp3, h2]
    rw [hp_eq, topTwistDiffeo_fixes_parabSheetG]

/-- On `Metric.thickening ρ parabLensBdry4D` (`ρ < 1/4`), every point with `|p 1| < 1/4` has `|p 2| > 1/2`! -/
lemma thickening_parabLensBdry4D_abs_coord2_gt_half {ρ : ℝ} (hρ : ρ < 1 / 4)
    {p : Euc4} (hp : p ∈ Metric.thickening ρ parabLensBdry4D) (hp1 : |p 1| < 1 / 4) :
    1 / 2 < |p 2| := by
  rcases Metric.mem_thickening_iff.mp hp with ⟨q, hq, hpq⟩
  have h1 : |p 1 - q 1| < 1 / 4 := by
    have := (Real.norm_eq_abs (p 1 - q 1)).symm.trans_le (PiLp.norm_apply_le (p - q) (1 : Fin 4))
    rw [← dist_eq_norm] at this; linarith
  have h2 : |p 2 - q 2| < 1 / 4 := by
    have := (Real.norm_eq_abs (p 2 - q 2)).symm.trans_le (PiLp.norm_apply_le (p - q) (2 : Fin 4))
    rw [← dist_eq_norm] at this; linarith
  have hq1 : |q 1| < 1 / 2 := by
    have := abs_sub_abs_le_abs_sub (q 1) (p 1); rw [abs_sub_comm] at this; linarith
  have hq1sq : q 1 ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 1), hq1]
  have hq2 : 3 / 4 < |q 2| := by
    rcases hq.2.2.2 with h | h
    · rw [h, abs_of_neg (by linarith)]; linarith
    · rw [h, abs_of_pos (by linarith)]; linarith
  have := abs_sub_abs_le_abs_sub (q 2) (p 2); rw [abs_sub_comm] at this; linarith

lemma topTwistDiffeo_contDiffOn (m : ℤ) {ρ : ℝ} (hρ : ρ < 1 / 4) :
    ContDiffOn ℝ ∞ (topTwistDiffeo m) (Metric.thickening ρ parabLensBdry4D) := by
  intro p hp
  have hth_open : IsOpen (Metric.thickening ρ parabLensBdry4D) := Metric.isOpen_thickening
  by_cases hgt : 0 < p 2
  · have hU : IsOpen {z : Euc4 | 0 < z 2} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
    have hev : topTwistDiffeo m =ᶠ[𝓝 p]
        (fun z => topBoxToParab (rot23By (multiBdyTwistAngle m) (parabToTopBox z))) :=
      Filter.eventually_of_mem (hU.mem_nhds hgt) fun z hz => by unfold topTwistDiffeo; exact if_pos hz
    have hsm : ContDiff ℝ ∞ (fun z => topBoxToParab (rot23By (multiBdyTwistAngle m) (parabToTopBox z))) :=
      topBoxToParab_contDiff.comp ((rot23By_contDiff (multiBdyTwistAngle_contDiff m)).comp parabToTopBox_contDiff)
    exact (hsm.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  · by_cases hlt : p 2 < 0
    · have hU : IsOpen {z : Euc4 | z 2 < 0} :=
        isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const
      have hev : topTwistDiffeo m =ᶠ[𝓝 p] id :=
        Filter.eventually_of_mem (hU.mem_nhds hlt) fun z hz => by
          unfold topTwistDiffeo; exact if_neg (not_lt.mpr hz.le)
      exact (contDiffAt_id.congr_of_eventuallyEq hev).contDiffWithinAt
    · -- `p 2 = 0`: then `|p 1| ≥ 1/4` (in fact `> 1/4` on a neighborhood inside `thickening ρ`!)
      have hp20 : p 2 = 0 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have hp1_gt : 1 / 4 < |p 1| := by
        by_contra hle; push Not at hle
        rcases lt_or_eq_of_le hle with hlt1 | heq1
        · have := thickening_parabLensBdry4D_abs_coord2_gt_half hρ hp hlt1
          rw [hp20, abs_zero] at this; norm_num at this
        · -- `|p 1| = 1/4`, `p 2 = 0`: check distance to `parabLensBdry4D`!
          rcases Metric.mem_thickening_iff.mp hp with ⟨q, hq, hpq⟩
          have h1 : |p 1 - q 1| < 1 / 4 := by
            have := (Real.norm_eq_abs (p 1 - q 1)).symm.trans_le (PiLp.norm_apply_le (p - q) (1 : Fin 4))
            rw [← dist_eq_norm] at this; linarith
          have h2 : |p 2 - q 2| < 1 / 4 := by
            have := (Real.norm_eq_abs (p 2 - q 2)).symm.trans_le (PiLp.norm_apply_le (p - q) (2 : Fin 4))
            rw [← dist_eq_norm] at this; linarith
          have hq1 : |q 1| < 1 / 2 := by
            have := abs_sub_abs_le_abs_sub (q 1) (p 1); rw [abs_sub_comm] at this; linarith
          have hq1sq : q 1 ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 1), hq1]
          have hq2 : 3 / 4 < |q 2| := by
            rcases hq.2.2.2 with h | h
            · rw [h, abs_of_neg (by linarith)]; linarith
            · rw [h, abs_of_pos (by linarith)]; linarith
          rw [hp20, zero_sub, abs_neg] at h2; linarith
      have hU : IsOpen {z : Euc4 | (1 / 4 : ℝ) < |z 1|} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs
      have hev : topTwistDiffeo m =ᶠ[𝓝 p] id :=
        Filter.eventually_of_mem (hU.mem_nhds hp1_gt) fun z hz => topTwistDiffeo_eq_self_of_abs_ge m hz.le
      exact (contDiffAt_id.congr_of_eventuallyEq hev).contDiffWithinAt

lemma topTwistDiffeo_bijective_fderiv (m : ℤ) {ρ : ℝ} (hρ : ρ < 1 / 4)
    {p : Euc4} (hp : p ∈ Metric.thickening ρ parabLensBdry4D) :
    Function.Bijective (fderiv ℝ (topTwistDiffeo m) p) := by
  by_cases hgt : 0 < p 2
  · have hU : IsOpen {z : Euc4 | 0 < z 2} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
    have hev : topTwistDiffeo m =ᶠ[𝓝 p]
        (topBoxToParab ∘ rot23By (multiBdyTwistAngle m) ∘ parabToTopBox) :=
      Filter.eventually_of_mem (hU.mem_nhds hgt) fun z hz => by unfold topTwistDiffeo; exact if_pos hz
    rw [hev.fderiv_eq]
    have hd1 := parabToTopBox_contDiff.differentiable (by simp) p
    have hd2 := (rot23By_contDiff (multiBdyTwistAngle_contDiff m)).differentiable (by simp) (parabToTopBox p)
    have hd3 := topBoxToParab_contDiff.differentiable (by simp) (rot23By (multiBdyTwistAngle m) (parabToTopBox p))
    have hchain : fderiv ℝ (topBoxToParab ∘ rot23By (multiBdyTwistAngle m) ∘ parabToTopBox) p =
        (fderiv ℝ topBoxToParab (rot23By (multiBdyTwistAngle m) (parabToTopBox p))).comp
          ((fderiv ℝ (rot23By (multiBdyTwistAngle m)) (parabToTopBox p)).comp (fderiv ℝ parabToTopBox p)) :=
      (hd3.hasFDerivAt.comp p (hd2.hasFDerivAt.comp p hd1.hasFDerivAt)).fderiv
    rw [hchain]
    have hpb_bij : Function.Bijective (fderiv ℝ parabToTopBox p) := by
      have hid : fderiv ℝ topBoxToParab (parabToTopBox p) ∘L fderiv ℝ parabToTopBox p =
          ContinuousLinearMap.id ℝ Euc4 := by
        have h := ((topBoxToParab_contDiff.differentiable (by simp) (parabToTopBox p)).hasFDerivAt.comp
          p hd1.hasFDerivAt).fderiv
        have hEq : topBoxToParab ∘ parabToTopBox = id := funext topBoxToParab_parabToTopBox
        rw [hEq, fderiv_id] at h; exact h.symm
      have hinj : Function.Injective (fderiv ℝ parabToTopBox p) := fun a b hab => by
        have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hid
        have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hid
        dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
        rw [← h1, hab, h2]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    exact (topBoxToParab_bijective_fderiv _).comp
      ((rot23By_bijective_fderiv (multiBdyTwistAngle_contDiff m) _).comp hpb_bij)
  · by_cases hlt : p 2 < 0
    · have hU : IsOpen {z : Euc4 | z 2 < 0} :=
        isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const
      have hev : topTwistDiffeo m =ᶠ[𝓝 p] id :=
        Filter.eventually_of_mem (hU.mem_nhds hlt) fun z hz => by unfold topTwistDiffeo; exact if_neg (not_lt.mpr hz.le)
      rw [hev.fderiv_eq, fderiv_id]; exact Function.bijective_id
    · have hp20 : p 2 = 0 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have hp1_gt : 1 / 4 < |p 1| := by
        by_contra hle; push Not at hle
        rcases Metric.mem_thickening_iff.mp hp with ⟨q, hq, hpq⟩
        have h1 : |p 1 - q 1| < 1 / 4 := by
          have := (Real.norm_eq_abs (p 1 - q 1)).symm.trans_le (PiLp.norm_apply_le (p - q) (1 : Fin 4))
          rw [← dist_eq_norm] at this; linarith
        have h2 : |p 2 - q 2| < 1 / 4 := by
          have := (Real.norm_eq_abs (p 2 - q 2)).symm.trans_le (PiLp.norm_apply_le (p - q) (2 : Fin 4))
          rw [← dist_eq_norm] at this; linarith
        have hq1 : |q 1| < 1 / 2 := by
          have := abs_sub_abs_le_abs_sub (q 1) (p 1); rw [abs_sub_comm] at this; linarith
        have hq1sq : q 1 ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 1), hq1]
        have hq2 : 3 / 4 < |q 2| := by
          rcases hq.2.2.2 with h | h
          · rw [h, abs_of_neg (by linarith)]; linarith
          · rw [h, abs_of_pos (by linarith)]; linarith
        rw [hp20, zero_sub, abs_neg] at h2; linarith
      have hU : IsOpen {z : Euc4 | (1 / 4 : ℝ) < |z 1|} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs
      have hev : topTwistDiffeo m =ᶠ[𝓝 p] id :=
        Filter.eventually_of_mem (hU.mem_nhds hp1_gt) fun z hz => topTwistDiffeo_eq_self_of_abs_ge m hz.le
      rw [hev.fderiv_eq, fderiv_id]; exact Function.bijective_id

lemma multiBdyTwistAngle_neg (m : ℤ) (x : ℝ) :
    multiBdyTwistAngle (-m) x = -multiBdyTwistAngle m x := by
  by_cases hm : m = 0
  · subst hm; simp [multiBdyTwistAngle]
  · unfold multiBdyTwistAngle
    have hnat : (-m).natAbs = m.natAbs := Int.natAbs_neg m
    have hsgn : (if 0 ≤ -m then (1 : ℝ) else -1) = -(if 0 ≤ m then (1 : ℝ) else -1) := by
      split_ifs with h1 h2
      · exfalso; exact hm (le_antisymm (by linarith) h2)
      · ring
      · ring
      · exfalso; linarith
    have hba : ∀ (sgn t : ℝ), bdyTwistAngle (-sgn) t = -bdyTwistAngle sgn t := fun sgn t => by
      unfold bdyTwistAngle; ring
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (finCongr hnat) _ _ fun r => ?_
    simp only [finCongr_apply, Fin.val_cast, hnat, hsgn, hba]

lemma topTwistDiffeo_inv_on_thickening (m : ℤ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) :
    ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ min ρ (1 / 8) ∧
      topTwistDiffeo m '' Metric.thickening ρ' parabLensBdry4D ⊆ Metric.thickening ρ parabLensBdry4D ∧
      (∀ z ∈ Metric.thickening ρ' parabLensBdry4D, topTwistDiffeo (-m) (topTwistDiffeo m z) = z) ∧
      Set.InjOn (topTwistDiffeo m) (Metric.thickening ρ' parabLensBdry4D) := by
  have hcont : ContinuousOn (topTwistDiffeo m) (Metric.thickening ρ parabLensBdry4D) :=
    (topTwistDiffeo_contDiffOn m hρ).continuousOn
  have hpt : ∀ q : Euc4, ∃ r : ℝ, 0 < r ∧ (q ∈ parabLensBdry4D →
      2 * r ≤ min ρ (1 / 8) ∧
      topTwistDiffeo m '' Metric.ball q (2 * r) ⊆ Metric.thickening ρ parabLensBdry4D) := fun q => by
    by_cases hq : q ∈ parabLensBdry4D
    · have hq_in : q ∈ Metric.thickening ρ parabLensBdry4D :=
        Metric.mem_thickening_iff.mpr ⟨q, hq, by simpa using hρ0⟩
      have hopen : IsOpen (Metric.thickening ρ parabLensBdry4D ∩
          topTwistDiffeo m ⁻¹' Metric.thickening ρ parabLensBdry4D) :=
        hcont.isOpen_inter_preimage Metric.isOpen_thickening Metric.isOpen_thickening
      have hq_mem : q ∈ Metric.thickening ρ parabLensBdry4D ∩
          topTwistDiffeo m ⁻¹' Metric.thickening ρ parabLensBdry4D :=
        ⟨hq_in, by change topTwistDiffeo m q ∈ Metric.thickening ρ parabLensBdry4D; rw [topTwistDiffeo_fixes_parabLensBdry4D m hq]; exact hq_in⟩
      obtain ⟨rad, hrad, hsub⟩ := Metric.isOpen_iff.mp hopen q hq_mem
      have hmr_pos : 0 < min ρ (1 / 8) := lt_min hρ0 (by norm_num)
      let r := min (rad / 3) (min ρ (1 / 8) / 3)
      refine ⟨r, lt_min (by positivity) (by positivity),
        fun _ => ⟨by dsimp [r]; linarith [min_le_right (rad / 3) (min ρ (1 / 8) / 3)], ?_⟩⟩
      rintro _ ⟨z, hz, rfl⟩
      exact (hsub (Metric.ball_subset_ball (by dsimp [r]; linarith [min_le_left (rad / 3) (min ρ (1 / 8) / 3)]) hz)).2
    · exact ⟨1, zero_lt_one, fun h => False.elim (hq h)⟩
  choose r hr_pos hr_spec using hpt
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := isCompact_parabLensBdry4D.elim_finite_subcover_image
    (fun _ _ => Metric.isOpen_ball) (fun q hq => mem_iUnion₂.mpr ⟨q, hq, Metric.mem_ball_self (hr_pos q)⟩)
  let sFin := hs_fin.toFinset
  have hsFin_ne : sFin.Nonempty := by
    have hq0 : WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0] ∈ parabLensBdry4D := ⟨rfl, rfl, by norm_num, Or.inl (by norm_num)⟩
    rcases mem_iUnion₂.mp (hs_cov hq0) with ⟨q, hqs, _⟩
    exact ⟨q, hs_fin.mem_toFinset.mpr hqs⟩
  let ρ' : ℝ := min (sFin.inf' hsFin_ne r) (min ρ (1 / 8))
  have hρ'_pos : 0 < ρ' := lt_min ((Finset.lt_inf'_iff hsFin_ne).mpr fun q _ => hr_pos q) (lt_min hρ0 (by norm_num))
  have hρ'_le : ρ' ≤ min ρ (1 / 8) := min_le_right _ _
  have hmaps : topTwistDiffeo m '' Metric.thickening ρ' parabLensBdry4D ⊆ Metric.thickening ρ parabLensBdry4D := by
    rintro _ ⟨z, hz, rfl⟩
    rcases Metric.mem_thickening_iff.mp hz with ⟨q, hq, hzq⟩
    rcases mem_iUnion₂.mp (hs_cov hq) with ⟨a, has, hqa⟩
    have hza : z ∈ Metric.ball a (2 * r a) := by
      rw [Metric.mem_ball] at hqa ⊢
      have hle : ρ' ≤ r a := (min_le_left _ _).trans (Finset.inf'_le r (hs_fin.mem_toFinset.mpr has))
      calc dist z a ≤ dist z q + dist q a := dist_triangle _ _ _
        _ < ρ' + r a := add_lt_add hzq hqa
        _ ≤ 2 * r a := by linarith
    exact (hr_spec a (hs_sub has)).2 ⟨z, hza, rfl⟩
  have hleft_inv : ∀ z ∈ Metric.thickening ρ' parabLensBdry4D, topTwistDiffeo (-m) (topTwistDiffeo m z) = z := by
    intro z hz
    by_cases hz1 : (1 / 4 : ℝ) ≤ |z 1|
    · rw [topTwistDiffeo_eq_self_of_abs_ge m hz1, topTwistDiffeo_eq_self_of_abs_ge (-m) hz1]
    · push Not at hz1
      by_cases hz2 : 0 < z 2
      · -- Show `0 < (topTwistDiffeo m z) 2`!
        rcases Metric.mem_thickening_iff.mp hz with ⟨q, hq, hzq⟩
        have hzq8 : dist z q < 1 / 8 := lt_of_lt_of_le hzq (hρ'_le.trans (min_le_right _ _))
        have hd1 : |z 1 - q 1| < 1 / 8 := by
          have := (Real.norm_eq_abs (z 1 - q 1)).symm.trans_le (PiLp.norm_apply_le (z - q) (1 : Fin 4))
          rw [← dist_eq_norm] at this; linarith
        have hd2 : |z 2 - q 2| < 1 / 8 := by
          have := (Real.norm_eq_abs (z 2 - q 2)).symm.trans_le (PiLp.norm_apply_le (z - q) (2 : Fin 4))
          rw [← dist_eq_norm] at this; linarith
        have hd3 : |z 3| < 1 / 8 := by
          have := (Real.norm_eq_abs (z 3 - q 3)).symm.trans_le (PiLp.norm_apply_le (z - q) (3 : Fin 4))
          rw [hq.2.1, sub_zero, ← dist_eq_norm] at this; linarith
        have hq1 : |q 1| < 3 / 8 := by
          have := abs_sub_abs_le_abs_sub (q 1) (z 1); rw [abs_sub_comm] at this; linarith
        have hq1sq : q 1 ^ 2 < 9 / 64 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 1), hq1]
        have hq2_top : q 2 = 1 - q 1 ^ 2 := by
          rcases hq.2.2.2 with hbot | htop
          · exfalso; have := (abs_lt.mp hd2).2; linarith
          · exact htop
        have hdiff_sq : |q 1 ^ 2 - z 1 ^ 2| < 5 / 64 := by
          have hfac : q 1 ^ 2 - z 1 ^ 2 = (q 1 - z 1) * (q 1 + z 1) := by ring
          rw [hfac, abs_mul]
          have hsum : |q 1 + z 1| < 5 / 8 := (abs_add_le (q 1) (z 1)).trans_lt (by linarith)
          have hsub : |q 1 - z 1| < 1 / 8 := by rw [abs_sub_comm]; exact hd1
          nlinarith [abs_nonneg (q 1 - z 1), abs_nonneg (q 1 + z 1)]
        have hy_abs : |1 - z 1 ^ 2 - z 2| < 1 / 4 := by
          have hEq : 1 - z 1 ^ 2 - z 2 = (q 2 - z 2) + (q 1 ^ 2 - z 1 ^ 2) := by rw [hq2_top]; ring
          rw [hEq]
          calc |(q 2 - z 2) + (q 1 ^ 2 - z 1 ^ 2)| ≤ |q 2 - z 2| + |q 1 ^ 2 - z 1 ^ 2| := abs_add_le _ _
            _ < 1 / 8 + 5 / 64 := add_lt_add (by rw [abs_sub_comm]; exact hd2) hdiff_sq
            _ < 1 / 4 := by norm_num
        let w := topTwistDiffeo m z
        have hw_eq : w = topBoxToParab (rot23By (multiBdyTwistAngle m) (parabToTopBox z)) := by
          dsimp only [w]; unfold topTwistDiffeo; exact if_pos hz2
        have hw2_pos : 0 < w 2 := by
          have hnorm_eq : (1 - z 1 ^ 2 - w 2) ^ 2 + w 3 ^ 2 = (1 - z 1 ^ 2 - z 2) ^ 2 + z 3 ^ 2 := by
            have hw2_f : 1 - z 1 ^ 2 - w 2 =
                Real.cos (multiBdyTwistAngle m (z 1)) * (1 - z 1 ^ 2 - z 2) -
                Real.sin (multiBdyTwistAngle m (z 1)) * z 3 := by
              rw [hw_eq]; simp [topBoxToParab, rot23By, parabToTopBox]
            have hw3_f : w 3 =
                Real.sin (multiBdyTwistAngle m (z 1)) * (1 - z 1 ^ 2 - z 2) +
                Real.cos (multiBdyTwistAngle m (z 1)) * z 3 := by
              rw [hw_eq]; simp [topBoxToParab, rot23By, parabToTopBox]
            rw [hw2_f, hw3_f]
            linear_combination ((1 - z 1 ^ 2 - z 2) ^ 2 + z 3 ^ 2) *
              Real.cos_sq_add_sin_sq (multiBdyTwistAngle m (z 1))
          have hsq_lt : (1 - z 1 ^ 2 - w 2) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
            have hy2 : (1 - z 1 ^ 2 - z 2) ^ 2 < 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg (1 - z 1 ^ 2 - z 2), hy_abs]
            have hz32 : z 3 ^ 2 < 1 / 64 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3), hd3]
            nlinarith [sq_nonneg (w 3)]
          have habs_lt : |1 - z 1 ^ 2 - w 2| < 1 / 2 := by
            rw [← sq_abs] at hsq_lt; nlinarith [abs_nonneg (1 - z 1 ^ 2 - w 2)]
          have hz1sq : z 1 ^ 2 < 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz1]
          linarith [(abs_lt.mp habs_lt).2]
        change topTwistDiffeo (-m) w = z
        unfold topTwistDiffeo
        rw [if_pos hw2_pos, hw_eq, parabToTopBox_topBoxToParab]
        have hneg_fn : multiBdyTwistAngle (-m) = fun s => -multiBdyTwistAngle m s :=
          funext (multiBdyTwistAngle_neg m)
        rw [hneg_fn, rot23By_inv, topBoxToParab_parabToTopBox]
      · unfold topTwistDiffeo; rw [if_neg hz2, if_neg hz2]
  exact ⟨ρ', hρ'_pos, hρ'_le, hmaps, hleft_inv, fun a ha b hb hEq => by
    rw [← hleft_inv a ha, ← hleft_inv b hb, hEq]⟩

/-- Normal-plane rotation `rotNormalMap m p` rotating `(p 0, p 3)` by `-multiBdyTwistAngle m (p 1)`
on the upper half `{p 2 > 0}` and fixing `{p 2 ≤ 0}` and `{|p 1| ≥ 1/4}`! Matches `collarTwistMap m lam_box`
identically on `{1 - p 1^2 - p 2 > 34 * lam_box}`! -/
def rotNormalMap (m : ℤ) (p : Euc4) : Euc4 :=
  if 0 < p 2 then
    let θ := multiBdyTwistAngle m (p 1)
    WithLp.toLp 2 ![Real.cos θ * p 0 + Real.sin θ * p 3, p 1, p 2,
      -Real.sin θ * p 0 + Real.cos θ * p 3]
  else p

lemma rotNormalMap_eq_self_of_abs_ge (m : ℤ) {p : Euc4} (hp1 : (1 / 4 : ℝ) ≤ |p 1|) :
    rotNormalMap m p = p := by
  unfold rotNormalMap
  split_ifs with hp2
  · have hcos : Real.cos (multiBdyTwistAngle m (p 1)) = 1 := by
      rcases le_or_gt 0 (p 1) with h0 | h0
      · rw [abs_of_nonneg h0] at hp1
        rw [multiBdyTwistAngle_end_right m hp1,
          ← zero_add ((m : ℝ) * (2 * Real.pi)), Real.cos_add_int_mul_two_pi, Real.cos_zero]
      · rw [abs_of_neg h0] at hp1
        rw [multiBdyTwistAngle_zero_left m (by linarith), Real.cos_zero]
    have hsin : Real.sin (multiBdyTwistAngle m (p 1)) = 0 := by
      rcases le_or_gt 0 (p 1) with h0 | h0
      · rw [abs_of_nonneg h0] at hp1
        rw [multiBdyTwistAngle_end_right m hp1,
          ← zero_add ((m : ℝ) * (2 * Real.pi)), Real.sin_add_int_mul_two_pi, Real.sin_zero]
      · rw [abs_of_neg h0] at hp1
        rw [multiBdyTwistAngle_zero_left m (by linarith), Real.sin_zero]
    ext i; fin_cases i <;> simp [hcos, hsin]
  · rfl

lemma rotNormalMap_inv (m : ℤ) (p : Euc4) :
    rotNormalMap (-m) (rotNormalMap m p) = p := by
  unfold rotNormalMap
  split_ifs with h1 h2
  · have hneg : multiBdyTwistAngle (-m) (p 1) = -multiBdyTwistAngle m (p 1) := multiBdyTwistAngle_neg m (p 1)
    ext i; fin_cases i
    · change Real.cos (multiBdyTwistAngle (-m) (p 1)) *
          (Real.cos (multiBdyTwistAngle m (p 1)) * p 0 + Real.sin (multiBdyTwistAngle m (p 1)) * p 3) +
        Real.sin (multiBdyTwistAngle (-m) (p 1)) *
          (-Real.sin (multiBdyTwistAngle m (p 1)) * p 0 + Real.cos (multiBdyTwistAngle m (p 1)) * p 3) = p 0
      rw [hneg, Real.cos_neg, Real.sin_neg]
      linear_combination p 0 * Real.cos_sq_add_sin_sq (multiBdyTwistAngle m (p 1))
    · rfl
    · rfl
    · change -Real.sin (multiBdyTwistAngle (-m) (p 1)) *
          (Real.cos (multiBdyTwistAngle m (p 1)) * p 0 + Real.sin (multiBdyTwistAngle m (p 1)) * p 3) +
        Real.cos (multiBdyTwistAngle (-m) (p 1)) *
          (-Real.sin (multiBdyTwistAngle m (p 1)) * p 0 + Real.cos (multiBdyTwistAngle m (p 1)) * p 3) = p 3
      rw [hneg, Real.cos_neg, Real.sin_neg]
      linear_combination p 3 * Real.cos_sq_add_sin_sq (multiBdyTwistAngle m (p 1))
  · exfalso; exact h2 h1
  · rfl

lemma rotNormalMap_contDiffOn (m : ℤ) {ρ : ℝ} (hρ : ρ < 1 / 4) :
    ContDiffOn ℝ ∞ (rotNormalMap m) (Metric.thickening ρ parabLensBdry4D) := by
  intro p hp
  have hz : ∀ k : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => z k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  by_cases hgt : 0 < p 2
  · have hU : IsOpen {z : Euc4 | 0 < z 2} := isOpen_lt continuous_const (hz 2).continuous
    have hc : ContDiff ℝ ∞ (fun z : Euc4 => Real.cos (multiBdyTwistAngle m (z 1))) :=
      Real.contDiff_cos.comp ((multiBdyTwistAngle_contDiff m).comp (hz 1))
    have hs : ContDiff ℝ ∞ (fun z : Euc4 => Real.sin (multiBdyTwistAngle m (z 1))) :=
      Real.contDiff_sin.comp ((multiBdyTwistAngle_contDiff m).comp (hz 1))
    let f_top : Euc4 → Euc4 := fun z =>
      WithLp.toLp 2 ![Real.cos (multiBdyTwistAngle m (z 1)) * z 0 + Real.sin (multiBdyTwistAngle m (z 1)) * z 3,
        z 1, z 2, -Real.sin (multiBdyTwistAngle m (z 1)) * z 0 + Real.cos (multiBdyTwistAngle m (z 1)) * z 3]
    have hf_sm : ContDiff ℝ ∞ f_top :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
        fin_cases k
        · exact (hc.mul (hz 0)).add (hs.mul (hz 3))
        · exact hz 1
        · exact hz 2
        · exact ((hs.neg).mul (hz 0)).add (hc.mul (hz 3)))
    have hev : rotNormalMap m =ᶠ[𝓝 p] f_top :=
      Filter.eventually_of_mem (hU.mem_nhds hgt) fun z hzg => by unfold rotNormalMap; exact if_pos hzg
    exact (hf_sm.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  · by_cases hlt : p 2 < 0
    · have hU : IsOpen {z : Euc4 | z 2 < 0} := isOpen_lt (hz 2).continuous continuous_const
      have hev : rotNormalMap m =ᶠ[𝓝 p] id :=
        Filter.eventually_of_mem (hU.mem_nhds hlt) fun z hzl => by unfold rotNormalMap; exact if_neg (not_lt.mpr hzl.le)
      exact (contDiffAt_id.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hp20 : p 2 = 0 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have hp1_gt : 1 / 4 < |p 1| := by
        by_contra hle; push Not at hle
        rcases Metric.mem_thickening_iff.mp hp with ⟨q, hq, hpq⟩
        have h1 : |p 1 - q 1| < 1 / 4 := by
          have := (Real.norm_eq_abs (p 1 - q 1)).symm.trans_le (PiLp.norm_apply_le (p - q) (1 : Fin 4))
          rw [← dist_eq_norm] at this; linarith
        have h2 : |p 2 - q 2| < 1 / 4 := by
          have := (Real.norm_eq_abs (p 2 - q 2)).symm.trans_le (PiLp.norm_apply_le (p - q) (2 : Fin 4))
          rw [← dist_eq_norm] at this; linarith
        have hq1 : |q 1| < 1 / 2 := by
          have := abs_sub_abs_le_abs_sub (q 1) (p 1); rw [abs_sub_comm] at this; linarith
        have hq1sq : q 1 ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 1), hq1]
        have hq2 : 3 / 4 < |q 2| := by
          rcases hq.2.2.2 with h | h
          · rw [h, abs_of_neg (by linarith)]; linarith
          · rw [h, abs_of_pos (by linarith)]; linarith
        rw [hp20, zero_sub, abs_neg] at h2; linarith
      have hU : IsOpen {z : Euc4 | (1 / 4 : ℝ) < |z 1|} := isOpen_lt continuous_const (hz 1).continuous.abs
      have hev : rotNormalMap m =ᶠ[𝓝 p] id :=
        Filter.eventually_of_mem (hU.mem_nhds hp1_gt) fun z hzg => rotNormalMap_eq_self_of_abs_ge m hzg.le
      exact (contDiffAt_id.congr_of_eventuallyEq hev).contDiffWithinAt

lemma rotNormalMap_bijective_fderiv (m : ℤ) {ρ : ℝ} (hρ : ρ < 1 / 4)
    {p : Euc4} (hp : p ∈ Metric.thickening ρ parabLensBdry4D) :
    Function.Bijective (fderiv ℝ (rotNormalMap m) p) := by
  have hd1 := ((rotNormalMap_contDiffOn m hρ).contDiffAt (Metric.isOpen_thickening.mem_nhds hp)).differentiableAt (by simp)
  -- `rotNormalMap m` preserves Euclidean distance to `parabLensBdry4D` in `(p 0, p 3)`, wait: even simpler,
  -- `rotNormalMap (-m)` is smooth on an open nhd of `rotNormalMap m p` because `rotNormalMap m` fixes `(p 1, p 2)` and preserves `p 0² + p 3²`!
  have hmem_im : rotNormalMap m p ∈ Metric.thickening ρ parabLensBdry4D := by
    rcases Metric.mem_thickening_iff.mp hp with ⟨q, hq, hpq⟩
    refine Metric.mem_thickening_iff.mpr ⟨q, hq, ?_⟩
    have hnorm : ‖rotNormalMap m p - q‖ = ‖p - q‖ := by
      have hsq : ‖rotNormalMap m p - q‖ ^ 2 = ‖p - q‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
        unfold rotNormalMap; split_ifs
        · simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hq.1, hq.2.1, sub_zero,
            Real.norm_eq_abs, sq_abs]
          linear_combination (p 0 ^ 2 + p 3 ^ 2) * Real.cos_sq_add_sin_sq (multiBdyTwistAngle m (p 1))
        · rfl
      nlinarith [norm_nonneg (rotNormalMap m p - q), norm_nonneg (p - q)]
    simpa [dist_eq_norm, hnorm] using hpq
  have hd2 := ((rotNormalMap_contDiffOn (-m) hρ).contDiffAt (Metric.isOpen_thickening.mem_nhds hmem_im)).differentiableAt (by simp)
  have hcomp : (fderiv ℝ (rotNormalMap (-m)) (rotNormalMap m p)).comp (fderiv ℝ (rotNormalMap m) p) =
      ContinuousLinearMap.id ℝ Euc4 := by
    have h1 := (hd2.hasFDerivAt.comp p hd1.hasFDerivAt).fderiv
    have hEq : rotNormalMap (-m) ∘ rotNormalMap m = id := funext (rotNormalMap_inv m)
    rw [hEq, fderiv_id] at h1; exact h1.symm
  have hinj : Function.Injective (fderiv ℝ (rotNormalMap m) p) := fun a b hab => by
    have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
    have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
    dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, hab, h2]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Multi-twist collar map `collarTwistMap m lam_box p` in `parabLens4D` coordinates:
applies `topBoxToParab ∘ multiBdyTwist4D m lam_box` on the top half `{p 2 > 0}` and `id` on `{p 2 ≤ 0}`!
- Equals `id` on `{|p 1| ≥ 1/4}` and on `{p 2 ≤ 0}`,
- Equals `topTwistDiffeo m` on `{1 - p 1^2 - p 2 ≤ lam_box / 4}`,
- Equals `rotNormalMap m` on `{34 * lam_box < 1 - p 1^2 - p 2}`,
- Core `(0, s, y, 0)` on `parabLens2D` is globally injective (ZERO self-intersections!). -/
def collarTwistMap (m : ℤ) (lam_box : ℝ) (p : Euc4) : Euc4 :=
  if 0 < p 2 then
    topBoxToParab (multiBdyTwist4D m lam_box (WithLp.toLp 2 ![p 1, 1 - p 1 ^ 2 - p 2, p 0, p 3]))
  else p

lemma collarTwistMap_eq_self_of_abs_ge (m : ℤ) {lam_box : ℝ} (hlam : lam_box ≠ 0) {p : Euc4}
    (hp1 : (1 / 4 : ℝ) ≤ |p 1|) : collarTwistMap m lam_box p = p := by
  unfold collarTwistMap
  split_ifs with hp2
  · rw [multiBdyTwist4D_outside_x m hlam (by simpa using hp1)]
    ext i; fin_cases i <;> simp [topBoxToParab]
  · rfl

lemma collarTwistMap_eq_topTwistDiffeo (m : ℤ) {lam_box : ℝ} (hlam : 0 < lam_box) {p : Euc4}
    (hy : 1 - p 1 ^ 2 - p 2 ≤ lam_box / 4) :
    collarTwistMap m lam_box p = topTwistDiffeo m p := by
  unfold collarTwistMap topTwistDiffeo
  split_ifs with hp2
  · rw [multiBdyTwist4D_low_y m hlam (by simpa using hy)]
    rfl
  · rfl

lemma collarTwistMap_eq_rotNormalMap (m : ℤ) {lam_box : ℝ} (hlam : 0 < lam_box) {p : Euc4}
    (hy : 34 * lam_box < 1 - p 1 ^ 2 - p 2) :
    collarTwistMap m lam_box p = rotNormalMap m p := by
  unfold collarTwistMap rotNormalMap
  split_ifs with hp2
  · rw [multiBdyTwist4D_high_y m hlam (by simpa using hy)]
    ext i; fin_cases i <;> simp [topBoxToParab]
  · rfl

lemma collarTwistMap_contDiffOn (m : ℤ) {lam_box ρ : ℝ} (hlam : 0 < lam_box) (hρ : ρ < 1 / 4) :
    ContDiffOn ℝ ∞ (collarTwistMap m lam_box)
      (Metric.thickening ρ parabLensBdry4D ∩
        {p : Euc4 | 0 < p 2 → |p 1| ≤ 1 / 4 → -(lam_box / 8) < 1 - p 1 ^ 2 - p 2}) := by
  intro p hp
  have hz : ∀ k : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => z k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  by_cases hp1 : (1 / 4 : ℝ) < |p 1|
  · have hU : IsOpen {z : Euc4 | (1 / 4 : ℝ) < |z 1|} := isOpen_lt continuous_const (hz 1).continuous.abs
    have hev : collarTwistMap m lam_box =ᶠ[𝓝 p] id :=
      Filter.eventually_of_mem (hU.mem_nhds hp1) fun z hz1 => collarTwistMap_eq_self_of_abs_ge m hlam.ne' hz1.le
    exact (contDiffAt_id.congr_of_eventuallyEq hev).contDiffWithinAt
  · push Not at hp1
    by_cases hgt : 0 < p 2
    · have hU : IsOpen ({z : Euc4 | 0 < z 2} ∩ {z : Euc4 | -(lam_box / 8) < 1 - z 1 ^ 2 - z 2}) :=
        (isOpen_lt continuous_const (hz 2).continuous).inter
          (isOpen_lt continuous_const ((continuous_const.sub ((hz 1).continuous.pow 2)).sub (hz 2).continuous))
      let argMap : Euc4 → Euc4 := fun z => WithLp.toLp 2 ![z 1, 1 - z 1 ^ 2 - z 2, z 0, z 3]
      have harg_sm : ContDiff ℝ ∞ argMap :=
        (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
          fin_cases k
          · exact hz 1
          · exact (contDiff_const.sub ((hz 1).pow 2)).sub (hz 2)
          · exact hz 0
          · exact hz 3)
      have hS_open : IsOpen {w : Euc4 | -(lam_box / 8) < w 1} := isOpen_lt continuous_const (hz 1).continuous
      have hcomp : ContDiffAt ℝ ∞ (topBoxToParab ∘ multiBdyTwist4D m lam_box ∘ argMap) p :=
        topBoxToParab_contDiff.contDiffAt.comp p
          (((multiBdyTwist4D_contDiffOn m hlam).contDiffAt
            (hS_open.mem_nhds (by simpa [argMap] using hp.2 hgt hp1))).comp p harg_sm.contDiffAt)
      have hev : collarTwistMap m lam_box =ᶠ[𝓝 p] (topBoxToParab ∘ multiBdyTwist4D m lam_box ∘ argMap) :=
        Filter.eventually_of_mem (hU.mem_nhds ⟨hgt, hp.2 hgt hp1⟩) fun z hzm => by
          dsimp only [Function.comp_def, argMap]
          unfold collarTwistMap
          rw [ite_eq_left (show 0 < z 2 from hzm.1)]
      exact (hcomp.congr_of_eventuallyEq hev).contDiffWithinAt
    · by_cases hlt : p 2 < 0
      · have hU : IsOpen {z : Euc4 | z 2 < 0} := isOpen_lt (hz 2).continuous continuous_const
        have hev : collarTwistMap m lam_box =ᶠ[𝓝 p] id :=
          Filter.eventually_of_mem (hU.mem_nhds hlt) fun z hzl => by unfold collarTwistMap; exact if_neg (not_lt.mpr hzl.le)
        exact (contDiffAt_id.congr_of_eventuallyEq hev).contDiffWithinAt
      · exfalso
        have hp20 : p 2 = 0 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        rcases Metric.mem_thickening_iff.mp hp.1 with ⟨q, hq, hpq⟩
        have h1 : |p 1 - q 1| < 1 / 4 := by
          have := (Real.norm_eq_abs (p 1 - q 1)).symm.trans_le (PiLp.norm_apply_le (p - q) (1 : Fin 4))
          rw [← dist_eq_norm] at this; linarith
        have h2 : |p 2 - q 2| < 1 / 4 := by
          have := (Real.norm_eq_abs (p 2 - q 2)).symm.trans_le (PiLp.norm_apply_le (p - q) (2 : Fin 4))
          rw [← dist_eq_norm] at this; linarith
        have hq1 : |q 1| < 1 / 2 := by
          have := abs_sub_abs_le_abs_sub (q 1) (p 1); rw [abs_sub_comm] at this; linarith
        have hq1sq : q 1 ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 1), hq1]
        have hq2 : 3 / 4 < |q 2| := by
          rcases hq.2.2.2 with h | h
          · rw [h, abs_of_neg (by linarith)]; linarith
          · rw [h, abs_of_pos (by linarith)]; linarith
        rw [hp20, zero_sub, abs_neg] at h2; linarith

lemma collarTwistMap_bijective_fderiv_core (m : ℤ) {lam_box ρ : ℝ} (hlam : 0 < lam_box) (hρ : ρ < 1 / 4)
    {s y : ℝ} (hmem : (WithLp.toLp 2 ![(0 : ℝ), s, y, 0] : Euc4) ∈ Metric.thickening ρ parabLensBdry4D)
    (hy_cond : 0 < y → |s| ≤ 1 / 4 → -(lam_box / 8) < 1 - s ^ 2 - y) :
    Function.Bijective (fderiv ℝ (collarTwistMap m lam_box) (WithLp.toLp 2 ![(0 : ℝ), s, y, 0])) := by
  let p : Euc4 := WithLp.toLp 2 ![(0 : ℝ), s, y, 0]
  have hz : ∀ k : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => z k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  by_cases hp1 : (1 / 4 : ℝ) < |s|
  · have hU : IsOpen {z : Euc4 | (1 / 4 : ℝ) < |z 1|} := isOpen_lt continuous_const (hz 1).continuous.abs
    have hev : collarTwistMap m lam_box =ᶠ[𝓝 p] id :=
      Filter.eventually_of_mem (hU.mem_nhds hp1) fun z hz1 => collarTwistMap_eq_self_of_abs_ge m hlam.ne' hz1.le
    rw [hev.fderiv_eq, fderiv_id]; exact Function.bijective_id
  · push Not at hp1
    by_cases hgt : 0 < y
    · have hU : IsOpen ({z : Euc4 | 0 < z 2} ∩ {z : Euc4 | -(lam_box / 8) < 1 - z 1 ^ 2 - z 2}) :=
        (isOpen_lt continuous_const (hz 2).continuous).inter
          (isOpen_lt continuous_const ((continuous_const.sub ((hz 1).continuous.pow 2)).sub (hz 2).continuous))
      let argMap : Euc4 → Euc4 := fun z => WithLp.toLp 2 ![z 1, 1 - z 1 ^ 2 - z 2, z 0, z 3]
      let argInv : Euc4 → Euc4 := fun w => WithLp.toLp 2 ![w 2, w 0, 1 - w 0 ^ 2 - w 1, w 3]
      have harg_sm : ContDiff ℝ ∞ argMap :=
        (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
          fin_cases k
          · exact hz 1
          · exact (contDiff_const.sub ((hz 1).pow 2)).sub (hz 2)
          · exact hz 0
          · exact hz 3)
      have harginv_sm : ContDiff ℝ ∞ argInv :=
        (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
          fin_cases k
          · exact hz 2
          · exact hz 0
          · exact (contDiff_const.sub ((hz 0).pow 2)).sub (hz 1)
          · exact hz 3)
      have harg_inv : ∀ z, argInv (argMap z) = z := fun z => by ext i; fin_cases i <;> simp [argInv, argMap]
      have harg_bij : Function.Bijective (fderiv ℝ argMap p) := by
        have hid : (fderiv ℝ argInv (argMap p)).comp (fderiv ℝ argMap p) = ContinuousLinearMap.id ℝ Euc4 := by
          have h := ((harginv_sm.differentiable (by simp) (argMap p)).hasFDerivAt.comp p
            (harg_sm.differentiable (by simp) p).hasFDerivAt).fderiv
          have hEq : argInv ∘ argMap = id := funext harg_inv
          rw [hEq, fderiv_id] at h; exact h.symm
        have hinj : Function.Injective (fderiv ℝ argMap p) := fun a b hab => by
          have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hid
          have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hid
          dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
          rw [← h1, hab, h2]
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      have hS_open : IsOpen {w : Euc4 | -(lam_box / 8) < w 1} := isOpen_lt continuous_const (hz 1).continuous
      have harg_p : argMap p = WithLp.toLp 2 ![s, 1 - s ^ 2 - y, (0 : ℝ), 0] := by ext i; fin_cases i <;> simp [argMap, p]
      have hev : collarTwistMap m lam_box =ᶠ[𝓝 p] (topBoxToParab ∘ multiBdyTwist4D m lam_box ∘ argMap) :=
        Filter.eventually_of_mem (hU.mem_nhds ⟨hgt, hy_cond hgt hp1⟩) fun z hzm => by
          dsimp only [Function.comp_def, argMap]
          unfold collarTwistMap
          rw [ite_eq_left (show 0 < z 2 from hzm.1)]
      rw [hev.fderiv_eq]
      have hd1 := harg_sm.differentiable (by simp) p
      have hd2 := ((multiBdyTwist4D_contDiffOn m hlam).contDiffAt
        (hS_open.mem_nhds (show -(lam_box / 8) < (argMap p) 1 by rw [harg_p]; exact hy_cond hgt hp1))).differentiableAt (by simp)
      have hd3 := topBoxToParab_contDiff.differentiable (by simp) (multiBdyTwist4D m lam_box (argMap p))
      have hchain : fderiv ℝ (topBoxToParab ∘ multiBdyTwist4D m lam_box ∘ argMap) p =
          (fderiv ℝ topBoxToParab (multiBdyTwist4D m lam_box (argMap p))).comp
            ((fderiv ℝ (multiBdyTwist4D m lam_box) (argMap p)).comp (fderiv ℝ argMap p)) :=
        (hd3.hasFDerivAt.comp p (hd2.hasFDerivAt.comp p hd1.hasFDerivAt)).fderiv
      rw [hchain, harg_p]
      exact (topBoxToParab_bijective_fderiv _).comp
        ((multiBdyTwist4D_bijective_fderiv_core m hlam s (1 - s ^ 2 - y) (hy_cond hgt hp1)).comp harg_bij)
    · by_cases hlt : y < 0
      · have hU : IsOpen {z : Euc4 | z 2 < 0} := isOpen_lt (hz 2).continuous continuous_const
        have hev : collarTwistMap m lam_box =ᶠ[𝓝 p] id :=
          Filter.eventually_of_mem (hU.mem_nhds hlt) fun z hzl => by unfold collarTwistMap; exact if_neg (not_lt.mpr hzl.le)
        rw [hev.fderiv_eq, fderiv_id]; exact Function.bijective_id
      · exfalso
        have hp20 : y = 0 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        rcases Metric.mem_thickening_iff.mp hmem with ⟨q, hq, hpq⟩
        have h1 : |s - q 1| < 1 / 4 := by
          have := (Real.norm_eq_abs (p 1 - q 1)).symm.trans_le (PiLp.norm_apply_le (p - q) (1 : Fin 4))
          rw [← dist_eq_norm] at this; simpa [p] using lt_of_le_of_lt this (lt_trans hpq hρ)
        have h2 : |y - q 2| < 1 / 4 := by
          have := (Real.norm_eq_abs (p 2 - q 2)).symm.trans_le (PiLp.norm_apply_le (p - q) (2 : Fin 4))
          rw [← dist_eq_norm] at this; simpa [p] using lt_of_le_of_lt this (lt_trans hpq hρ)
        have hq1 : |q 1| < 1 / 2 := by
          have := abs_sub_abs_le_abs_sub (q 1) s; rw [abs_sub_comm] at this; linarith
        have hq1sq : q 1 ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 1), hq1]
        have hq2 : 3 / 4 < |q 2| := by
          rcases hq.2.2.2 with h | h
          · rw [h, abs_of_neg (by linarith)]; linarith
          · rw [h, abs_of_pos (by linarith)]; linarith
        rw [hp20, zero_sub, abs_neg] at h2; linarith

/-- Core `(0, s, y, 0)` of `collarTwistMap m lam_box` on `parabLens2D` (`lam_box < 1/1000`) is
globally INJECTIVE (`ZERO` self-intersections!). -/
lemma collarTwistMap_core_injOn (m : ℤ) {lam_box : ℝ} (hlam0 : 0 < lam_box) (hlam1 : lam_box < 1 / 1000) :
    Set.InjOn (fun q : Euc 2 => collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0])) parabLens2D := by
  intro q₁ hq₁ q₂ hq₂ hEq
  dsimp only at hEq
  -- Coordinate `1` of `collarTwistMap m lam_box (0, s, y, 0)` is ALWAYS `s`!
  have hcoord1 : ∀ q : Euc 2, (collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0])) 1 = q 0 := fun q => by
    unfold collarTwistMap
    split_ifs with hpos
    · change (multiBdyTwist4D m lam_box (WithLp.toLp 2 ![q 0, 1 - q 0 ^ 2 - q 1, (0 : ℝ), 0])) 0 = q 0
      by_cases hm : m = 0
      · unfold multiBdyTwist4D; rw [ite_eq_left hm]; rfl
      · unfold multiBdyTwist4D; rw [ite_eq_right hm]; dsimp only
        cases h : (List.finRange m.natAbs).find? _ with
        | none => rfl
        | some r =>
          dsimp only
          have hn_pos : (0 : ℝ) < (m.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hm
          have hw_ne : (1 / (2 * (m.natAbs : ℝ))) ≠ 0 := by positivity
          have hpre : bdyTwistPreRot (if 0 ≤ m then 1 else -1)
              (WithLp.toLp 2 ![(q 0 - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ)))) / (1 / (2 * (m.natAbs : ℝ))),
                (1 - q 0 ^ 2 - q 1) / lam_box, 0 / lam_box, 0 / lam_box]) =
              WithLp.toLp 2 ![(q 0 - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ)))) / (1 / (2 * (m.natAbs : ℝ))),
                (1 - q 0 ^ 2 - q 1) / lam_box, 0, 0] := by
            ext i; fin_cases i <;> simp [bdyTwistPreRot]
          change (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ))) +
              (1 / (2 * (m.natAbs : ℝ))) * (bdyTwistCollarMap _ 1 _) 0 = q 0
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons]
          rw [bdyTwistCollarMap, hpre]
          change (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ))) +
              (1 / (2 * (m.natAbs : ℝ))) * ((q 0 - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ)))) / (1 / (2 * (m.natAbs : ℝ)))) = q 0
          rw [mul_div_cancel₀ _ hw_ne]; ring
    · rfl
  have hs_eq : q₁ 0 = q₂ 0 := by
    have := congrArg (fun v : Euc4 => v 1) hEq
    rwa [hcoord1 q₁, hcoord1 q₂] at this
  -- Now prove `q₁ 1 = q₂ 1`!
  set s := q₁ 0
  have hq20 : q₂ 0 = s := hs_eq.symm
  -- Helper: if `|s| < 1/4` and `q 1 > 0` and `q ∈ parabLens2D`, then `(collarTwistMap ...) 2 > 0`!
  have hpos_stays_pos : ∀ q : Euc 2, q ∈ parabLens2D → |q 0| < 1 / 4 → 0 < q 1 →
      0 < (collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0])) 2 := fun q hq hqs hqy => by
    by_cases hbig : 34 * lam_box < 1 - q 0 ^ 2 - q 1
    · rw [collarTwistMap_eq_rotNormalMap m hlam0 (by simpa using hbig)]
      unfold rotNormalMap; rw [if_pos (by simpa using hqy)]; exact hqy
    · push Not at hbig
      have hclose := multiBdyTwist4D_core_close m hlam0 (q 0) (1 - q 0 ^ 2 - q 1) (by linarith [hq.2.2]) (by linarith)
      unfold collarTwistMap; rw [if_pos (by simpa using hqy)]
      change 0 < 1 - ((multiBdyTwist4D m lam_box (WithLp.toLp 2 ![q 0, 1 - q 0 ^ 2 - q 1, (0 : ℝ), 0])) 0) ^ 2 -
        (multiBdyTwist4D m lam_box (WithLp.toLp 2 ![q 0, 1 - q 0 ^ 2 - q 1, (0 : ℝ), 0])) 2
      have h0 : (multiBdyTwist4D m lam_box (WithLp.toLp 2 ![q 0, 1 - q 0 ^ 2 - q 1, (0 : ℝ), 0])) 0 = q 0 := by
        have := hcoord1 q; unfold collarTwistMap at this; rw [if_pos (by simpa using hqy)] at this; exact this
      rw [h0]
      have hd2 : |(multiBdyTwist4D m lam_box (WithLp.toLp 2 ![q 0, 1 - q 0 ^ 2 - q 1, (0 : ℝ), 0])) 2 - (1 - q 0 ^ 2 - q 1)| ≤ 81 * lam_box := by
        have := (Real.norm_eq_abs _).symm.trans_le
          (PiLp.norm_apply_le (multiBdyTwist4D m lam_box (WithLp.toLp 2 ![q 0, 1 - q 0 ^ 2 - q 1, (0 : ℝ), 0]) -
            WithLp.toLp 2 ![q 0, (0 : ℝ), 1 - q 0 ^ 2 - q 1, 0]) (2 : Fin 4))
        exact this.trans hclose
      have hq0sq : q 0 ^ 2 < 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 0), hqs]
      linarith [(abs_le.mp hd2).2]
  have hy_eq : q₁ 1 = q₂ 1 := by
    by_cases hs14 : (1 / 4 : ℝ) ≤ |s|
    · rw [collarTwistMap_eq_self_of_abs_ge m hlam0.ne' (by simpa [s] using hs14),
        collarTwistMap_eq_self_of_abs_ge m hlam0.ne' (by simpa [hq20, s] using hs14)] at hEq
      simpa using congrArg (fun v : Euc4 => v 2) hEq
    · push Not at hs14
      by_cases h1 : 0 < q₁ 1
      · have h2 : 0 < q₂ 1 := by
          by_contra h2le; push Not at h2le
          have hgt := hpos_stays_pos q₁ hq₁ hs14 h1
          have hle : (collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), q₂ 0, q₂ 1, 0])) 2 ≤ 0 := by
            unfold collarTwistMap; rw [if_neg (not_lt.mpr (by simpa using h2le))]; exact h2le
          rw [hEq] at hgt; linarith
        -- Both `q₁ 1 > 0` and `q₂ 1 > 0`!
        unfold collarTwistMap at hEq
        rw [ite_eq_left (by simpa using h1), ite_eq_left (by simpa using h2)] at hEq
        have hmt := congrArg parabToTopBox hEq
        rw [parabToTopBox_topBoxToParab, parabToTopBox_topBoxToParab, hq20] at hmt
        have harg_q : ∀ y : ℝ,
            (WithLp.toLp 2 ![(WithLp.toLp 2 ![(0 : ℝ), s, y, 0] : Euc4) 1,
              1 - (WithLp.toLp 2 ![(0 : ℝ), s, y, 0] : Euc4) 1 ^ 2 - (WithLp.toLp 2 ![(0 : ℝ), s, y, 0] : Euc4) 2,
              (WithLp.toLp 2 ![(0 : ℝ), s, y, 0] : Euc4) 0, (WithLp.toLp 2 ![(0 : ℝ), s, y, 0] : Euc4) 3] : Euc4) =
            WithLp.toLp 2 ![s, 1 - s ^ 2 - y, (0 : ℝ), 0] := fun y => by ext i; fin_cases i <;> simp
        rw [harg_q (q₁ 1), harg_q (q₂ 1)] at hmt
        set y₁ := 1 - s ^ 2 - q₁ 1; set y₂ := 1 - s ^ 2 - q₂ 1
        have hy₁_nn : 0 ≤ y₁ := by linarith [hq₁.2.2]
        have hy₂_nn : 0 ≤ y₂ := by have := hq₂.2.2; rw [hq20] at this; linarith
        suffices hy12 : y₁ = y₂ by linarith
        by_cases hm : m = 0
        · unfold multiBdyTwist4D at hmt; rw [ite_eq_left hm, ite_eq_left hm] at hmt
          simpa using congrArg (fun v : Euc4 => v 2) hmt
        · by_cases hslot : ∃ r : Fin m.natAbs,
              |s - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ)))| < 1 / (4 * (m.natAbs : ℝ))
          · rcases hslot with ⟨r, hr⟩
            rw [multiBdyTwist4D_slot_core_bdyTwistP hm (lam_box := lam_box) r hr,
              multiBdyTwist4D_slot_core_bdyTwistP hm (lam_box := lam_box) r hr] at hmt
            dsimp only at hmt
            set c_r := -(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ))
            set w_x := 1 / (2 * (m.natAbs : ℝ))
            have hP_eq : bdyTwistP (if 0 ≤ m then 1 else -1) ((s - c_r) / w_x) (y₁ / lam_box) =
                bdyTwistP (if 0 ≤ m then 1 else -1) ((s - c_r) / w_x) (y₂ / lam_box) := by
              have h1' := congrArg (fun v : Euc4 => v 1) hmt
              have h2' := congrArg (fun v : Euc4 => v 2) hmt
              have h3' := congrArg (fun v : Euc4 => v 3) hmt
              ext i; fin_cases i
              · exact mul_left_cancel₀ hlam0.ne' h1'
              · exact mul_left_cancel₀ hlam0.ne' h2'
              · exact mul_left_cancel₀ hlam0.ne' h3'
            have hdiv_eq := bdyTwistP_injOn_nonneg (if 0 ≤ m then 1 else -1) ((s - c_r) / w_x)
              (div_nonneg hy₁_nn hlam0.le) (div_nonneg hy₂_nn hlam0.le) hP_eq
            exact div_left_inj' hlam0.ne' |>.mp hdiv_eq
          · push Not at hslot
            rw [multiBdyTwist4D_none_eq' hm (fun r => by simpa using not_lt.mpr (hslot r)),
              multiBdyTwist4D_none_eq' hm (fun r => by simpa using not_lt.mpr (hslot r))] at hmt
            simpa using congrArg (fun v : Euc4 => v 2) hmt
      · push Not at h1
        have h2 : q₂ 1 ≤ 0 := by
          by_contra h2gt; push Not at h2gt
          have hgt := hpos_stays_pos q₂ hq₂ (by rw [hq20]; exact hs14) h2gt
          have hle : (collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), q₁ 0, q₁ 1, 0])) 2 ≤ 0 := by
            unfold collarTwistMap; rw [if_neg (not_lt.mpr (by simpa using h1))]; exact h1
          rw [← hEq] at hgt; linarith
        unfold collarTwistMap at hEq
        rw [if_neg (not_lt.mpr (by simpa using h1)), if_neg (not_lt.mpr (by simpa using h2))] at hEq
        simpa using congrArg (fun v : Euc4 => v 2) hEq
  ext i; fin_cases i <;> assumption

set_option maxHeartbeats 400000 in
/-- Core `(0, s, y, 0)` of `collarTwistMap m lam_box` on `int(parabLens2D)` NEVER hits `parabSheetF`,
and hits `parabSheetG` ONLY at the `|m|` explicit slot centers `(s = c_r, y = 1 - c_r² - lam_box)`! -/
lemma collarTwistMap_core_meet_sheets (m : ℤ) {lam_box : ℝ} (hlam0 : 0 < lam_box) (hlam1 : lam_box < 1 / 1000)
    {s y : ℝ} (hs : |s| < 1) (hy_lo : s ^ 2 - 1 < y) (hy_hi : y < 1 - s ^ 2) :
    (∀ p : Euc 2, collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), s, y, 0]) ≠ parabSheetF p) ∧
    ((∃ q : Euc 2, collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), s, y, 0]) = parabSheetG q) ↔
      ∃ r : Fin m.natAbs, s = -(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ)) ∧
        y = 1 - s ^ 2 - lam_box) := by
  have hmem : (WithLp.toLp 2 ![s, y] : Euc 2) ∈ parabLens2D := ⟨hs.le, hy_lo.le, hy_hi.le⟩
  constructor
  · intro p hEq
    by_cases hcase : 0 < y ∧ |s| < 1 / 4
    · rcases hcase with ⟨hy0, hs14⟩
      by_cases hbig : 34 * lam_box < 1 - s ^ 2 - y
      · rw [collarTwistMap_eq_rotNormalMap m hlam0 (by simpa using hbig)] at hEq
        unfold rotNormalMap at hEq; rw [if_pos (by simpa using hy0)] at hEq
        have h1 : s = p 0 := by simpa [parabSheetF] using congrArg (fun v : Euc4 => v 1) hEq
        have h2 : y = p 0 ^ 2 - 1 := by simpa [parabSheetF] using congrArg (fun v : Euc4 => v 2) hEq
        rw [← h1] at h2; linarith
      · push Not at hbig
        have hclose := multiBdyTwist4D_core_close m hlam0 s (1 - s ^ 2 - y) (by linarith) (by linarith)
        unfold collarTwistMap at hEq; rw [ite_eq_left (by simpa using hy0)] at hEq
        have harg_s : (WithLp.toLp 2 ![(WithLp.toLp 2 ![(0 : ℝ), s, y, 0] : Euc4) 1,
            1 - (WithLp.toLp 2 ![(0 : ℝ), s, y, 0] : Euc4) 1 ^ 2 - (WithLp.toLp 2 ![(0 : ℝ), s, y, 0] : Euc4) 2,
            (WithLp.toLp 2 ![(0 : ℝ), s, y, 0] : Euc4) 0, (WithLp.toLp 2 ![(0 : ℝ), s, y, 0] : Euc4) 3] : Euc4) =
            WithLp.toLp 2 ![s, 1 - s ^ 2 - y, (0 : ℝ), 0] := by ext i; fin_cases i <;> simp
        rw [harg_s] at hEq
        have h2_gt : 0 < (topBoxToParab (multiBdyTwist4D m lam_box (WithLp.toLp 2 ![s, 1 - s ^ 2 - y, (0 : ℝ), 0]))) 2 := by
          have hd2 : |(multiBdyTwist4D m lam_box (WithLp.toLp 2 ![s, 1 - s ^ 2 - y, (0 : ℝ), 0])) 2 - (1 - s ^ 2 - y)| ≤ 81 * lam_box := by
            have := (Real.norm_eq_abs _).symm.trans_le
              (PiLp.norm_apply_le (multiBdyTwist4D m lam_box (WithLp.toLp 2 ![s, 1 - s ^ 2 - y, (0 : ℝ), 0]) -
                WithLp.toLp 2 ![s, (0 : ℝ), 1 - s ^ 2 - y, 0]) (2 : Fin 4))
            exact this.trans hclose
          have h0 : (multiBdyTwist4D m lam_box (WithLp.toLp 2 ![s, 1 - s ^ 2 - y, (0 : ℝ), 0])) 0 = s := by
            by_cases hm : m = 0
            · unfold multiBdyTwist4D; rw [ite_eq_left hm]; rfl
            · unfold multiBdyTwist4D; rw [ite_eq_right hm]; dsimp only
              cases h : (List.finRange m.natAbs).find? _ with
              | none => rfl
              | some r =>
                dsimp only
                have hn_pos : (0 : ℝ) < (m.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hm
                have hw_ne : (1 / (2 * (m.natAbs : ℝ))) ≠ 0 := by positivity
                have hpre : bdyTwistPreRot (if 0 ≤ m then 1 else -1)
                    (WithLp.toLp 2 ![(s - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ)))) / (1 / (2 * (m.natAbs : ℝ))),
                      (1 - s ^ 2 - y) / lam_box, 0 / lam_box, 0 / lam_box]) =
                    WithLp.toLp 2 ![(s - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ)))) / (1 / (2 * (m.natAbs : ℝ))),
                      (1 - s ^ 2 - y) / lam_box, 0, 0] := by ext i; fin_cases i <;> simp [bdyTwistPreRot]
                change (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ))) +
                    (1 / (2 * (m.natAbs : ℝ))) * (bdyTwistCollarMap _ 1 _) 0 = s
                simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
                  Matrix.head_cons, Matrix.tail_cons]
                rw [bdyTwistCollarMap, hpre]
                change (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ))) +
                    (1 / (2 * (m.natAbs : ℝ))) * ((s - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ)))) / (1 / (2 * (m.natAbs : ℝ)))) = s
                rw [mul_div_cancel₀ _ hw_ne]; ring
          change 0 < 1 - ((multiBdyTwist4D m lam_box (WithLp.toLp 2 ![s, 1 - s ^ 2 - y, (0 : ℝ), 0])) 0) ^ 2 -
            (multiBdyTwist4D m lam_box (WithLp.toLp 2 ![s, 1 - s ^ 2 - y, (0 : ℝ), 0])) 2
          rw [h0]
          have hssq : s ^ 2 < 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg s, hs14]
          linarith [(abs_le.mp hd2).2]
        have hp0 : p 0 = s := by
          have h1 := congrArg (fun v : Euc4 => v 1) hEq
          have h0 : (topBoxToParab (multiBdyTwist4D m lam_box (WithLp.toLp 2 ![s, 1 - s ^ 2 - y, (0 : ℝ), 0]))) 1 = s := by
            by_cases hm : m = 0
            · unfold multiBdyTwist4D; rw [ite_eq_left hm]; rfl
            · change (multiBdyTwist4D m lam_box (WithLp.toLp 2 ![s, 1 - s ^ 2 - y, (0 : ℝ), 0])) 0 = s
              unfold multiBdyTwist4D; rw [ite_eq_right hm]; dsimp only
              cases h : (List.finRange m.natAbs).find? _ with
              | none => rfl
              | some r =>
                dsimp only
                have hn_pos : (0 : ℝ) < (m.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hm
                have hw_ne : (1 / (2 * (m.natAbs : ℝ))) ≠ 0 := by positivity
                have hpre : bdyTwistPreRot (if 0 ≤ m then 1 else -1)
                    (WithLp.toLp 2 ![(s - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ)))) / (1 / (2 * (m.natAbs : ℝ))),
                      (1 - s ^ 2 - y) / lam_box, 0 / lam_box, 0 / lam_box]) =
                    WithLp.toLp 2 ![(s - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ)))) / (1 / (2 * (m.natAbs : ℝ))),
                      (1 - s ^ 2 - y) / lam_box, 0, 0] := by ext i; fin_cases i <;> simp [bdyTwistPreRot]
                change (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ))) +
                    (1 / (2 * (m.natAbs : ℝ))) * (bdyTwistCollarMap _ 1 _) 0 = s
                simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
                  Matrix.head_cons, Matrix.tail_cons]
                rw [bdyTwistCollarMap, hpre]
                change (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ))) +
                    (1 / (2 * (m.natAbs : ℝ))) * ((s - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ)))) / (1 / (2 * (m.natAbs : ℝ)))) = s
                rw [mul_div_cancel₀ _ hw_ne]; ring
          rw [h0] at h1; exact h1.symm
        have h2_eq := congrArg (fun v : Euc4 => v 2) hEq
        change _ = p 0 ^ 2 - 1 at h2_eq
        rw [hp0] at h2_eq
        have hssq : s ^ 2 < 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg s, hs14]
        linarith
    · have hself : collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), s, y, 0]) = WithLp.toLp 2 ![(0 : ℝ), s, y, 0] := by
        by_cases hy0 : 0 < y
        · exact collarTwistMap_eq_self_of_abs_ge m hlam0.ne' (by simpa using not_lt.mp (fun h => hcase ⟨hy0, h⟩))
        · unfold collarTwistMap; exact if_neg (by simpa using hy0)
      rw [hself] at hEq
      have h1 : s = p 0 := by simpa [parabSheetF] using congrArg (fun v : Euc4 => v 1) hEq
      have h2 : y = p 0 ^ 2 - 1 := by simpa [parabSheetF] using congrArg (fun v : Euc4 => v 2) hEq
      rw [← h1] at h2; linarith
  · constructor
    · rintro ⟨q, hEq⟩
      by_cases hcase : 0 < y ∧ |s| < 1 / 4
      · rcases hcase with ⟨hy0, hs14⟩
        unfold collarTwistMap at hEq; rw [ite_eq_left (by simpa using hy0)] at hEq
        have harg_s : (WithLp.toLp 2 ![(WithLp.toLp 2 ![(0 : ℝ), s, y, 0] : Euc4) 1,
            1 - (WithLp.toLp 2 ![(0 : ℝ), s, y, 0] : Euc4) 1 ^ 2 - (WithLp.toLp 2 ![(0 : ℝ), s, y, 0] : Euc4) 2,
            (WithLp.toLp 2 ![(0 : ℝ), s, y, 0] : Euc4) 0, (WithLp.toLp 2 ![(0 : ℝ), s, y, 0] : Euc4) 3] : Euc4) =
            WithLp.toLp 2 ![s, 1 - s ^ 2 - y, (0 : ℝ), 0] := by ext i; fin_cases i <;> simp
        rw [harg_s] at hEq
        have hmt := congrArg parabToTopBox hEq
        rw [parabToTopBox_topBoxToParab] at hmt
        have hG_top : parabToTopBox (parabSheetG q) = WithLp.toLp 2 ![q 1, q 0, (0 : ℝ), 0] := by
          ext i; fin_cases i <;> simp [parabToTopBox, parabSheetG]
        rw [hG_top] at hmt
        by_cases hm : m = 0
        · unfold multiBdyTwist4D at hmt; rw [ite_eq_left hm] at hmt
          have h20 := congrArg (fun v : Euc4 => v 2) hmt
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons] at h20
          linarith
        · by_cases hslot : ∃ r : Fin m.natAbs,
              |s - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ)))| < 1 / (4 * (m.natAbs : ℝ))
          · rcases hslot with ⟨r, hr⟩
            rw [multiBdyTwist4D_slot_eq' hm r (by simpa using hr)] at hmt
            dsimp only at hmt
            simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hmt
            set c_r := -(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ))
            set w_x := 1 / (2 * (m.natAbs : ℝ))
            have hn_pos : (0 : ℝ) < (m.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hm
            have hw_pos : 0 < w_x := by positivity
            have h20 := congrArg (fun v : Euc4 => v 2) hmt
            have h30 := congrArg (fun v : Euc4 => v 3) hmt
            simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_div] at h20 h30
            have h2' : (bdyTwistCollarMap (if 0 ≤ m then 1 else -1) 1
                (WithLp.toLp 2 ![(s - c_r) / w_x, (1 - s ^ 2 - y) / lam_box, (0 : ℝ), 0])) 2 = 0 :=
              (mul_eq_zero.mp h20).resolve_left hlam0.ne'
            have h3' : (bdyTwistCollarMap (if 0 ≤ m then 1 else -1) 1
                (WithLp.toLp 2 ![(s - c_r) / w_x, (1 - s ^ 2 - y) / lam_box, (0 : ℝ), 0])) 3 = 0 :=
              (mul_eq_zero.mp h30).resolve_left hlam0.ne'
            have hsgn : (if 0 ≤ m then (1 : ℝ) else -1) = 1 ∨ (if 0 ≤ m then (1 : ℝ) else -1) = -1 := by
              split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
            obtain ⟨hx0, hy1⟩ := (bdyTwistCollarMap_core_meet_G_iff hsgn 1 _ _ (div_pos (by linarith) hlam0)).mp ⟨h2', h3'⟩
            have hs_eq : s = c_r := by have := (div_eq_zero_iff.mp hx0).resolve_right hw_pos.ne'; linarith
            have hy_eq : y = 1 - s ^ 2 - lam_box := by
              have := (div_eq_one_iff_eq hlam0.ne').mp hy1; linarith
            exact ⟨r, hs_eq, hy_eq⟩
          · push Not at hslot
            rw [multiBdyTwist4D_none_eq' hm (fun r => by simpa using not_lt.mpr (hslot r))] at hmt
            have h20 := congrArg (fun v : Euc4 => v 2) hmt
            simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
              Matrix.head_cons, Matrix.tail_cons] at h20
            linarith
      · exfalso
        have hself : collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), s, y, 0]) = WithLp.toLp 2 ![(0 : ℝ), s, y, 0] := by
          by_cases hy0 : 0 < y
          · exact collarTwistMap_eq_self_of_abs_ge m hlam0.ne' (by simpa using not_lt.mp (fun h => hcase ⟨hy0, h⟩))
          · unfold collarTwistMap; exact if_neg (by simpa using hy0)
        rw [hself] at hEq
        have h1 : s = q 1 := by simpa [parabSheetG] using congrArg (fun v : Euc4 => v 1) hEq
        have h2 : y = 1 - q 1 ^ 2 := by simpa [parabSheetG] using congrArg (fun v : Euc4 => v 2) hEq
        rw [← h1] at h2; linarith
    · rintro ⟨r, rfl, rfl⟩
      have hm : m ≠ 0 := fun h0 => Fin.elim0 (by rw [h0] at r; exact r)
      have hn_pos : (0 : ℝ) < (m.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hm
      set c_r := -(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ))
      set w_x := 1 / (2 * (m.natAbs : ℝ))
      have hw_pos : 0 < w_x := by positivity
      have hc_abs : |c_r| < 1 / 4 := by
        have hr_lt : (r.1 : ℝ) + 1 ≤ (m.natAbs : ℝ) := by exact_mod_cast r.2
        have hr_nn : (0 : ℝ) ≤ (r.1 : ℝ) := Nat.cast_nonneg _
        rw [abs_lt]; constructor
        · have : 0 < ((r.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ)) := by positivity
          dsimp [c_r]; linarith
        · have : ((r.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ)) < 1 / 2 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
          dsimp [c_r]; linarith
      have hy_pos : 0 < 1 - c_r ^ 2 - lam_box := by
        have : c_r ^ 2 < 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg c_r, hc_abs]
        linarith
      have hslot : |c_r - c_r| < 1 / (4 * (m.natAbs : ℝ)) := by rw [sub_self, abs_zero]; positivity
      have hsgn : (if 0 ≤ m then (1 : ℝ) else -1) = 1 ∨ (if 0 ≤ m then (1 : ℝ) else -1) = -1 := by
        split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
      obtain ⟨h20, h30⟩ := (bdyTwistCollarMap_core_meet_G_iff hsgn 1 0 1 zero_lt_one).mpr ⟨rfl, rfl⟩
      let out0 := bdyTwistCollarMap (if 0 ≤ m then 1 else -1) 1 (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0])
      refine ⟨WithLp.toLp 2 ![lam_box * out0 1, c_r], ?_⟩
      unfold collarTwistMap; rw [ite_eq_left (by simpa using hy_pos)]
      have harg : (WithLp.toLp 2 ![(WithLp.toLp 2 ![(0 : ℝ), c_r, 1 - c_r ^ 2 - lam_box, 0] : Euc4) 1,
          1 - (WithLp.toLp 2 ![(0 : ℝ), c_r, 1 - c_r ^ 2 - lam_box, 0] : Euc4) 1 ^ 2 -
            (WithLp.toLp 2 ![(0 : ℝ), c_r, 1 - c_r ^ 2 - lam_box, 0] : Euc4) 2,
          (WithLp.toLp 2 ![(0 : ℝ), c_r, 1 - c_r ^ 2 - lam_box, 0] : Euc4) 0,
          (WithLp.toLp 2 ![(0 : ℝ), c_r, 1 - c_r ^ 2 - lam_box, 0] : Euc4) 3] : Euc4) =
          WithLp.toLp 2 ![c_r, lam_box, (0 : ℝ), 0] := by ext i; fin_cases i <;> simp
      rw [harg]
      have hmt := multiBdyTwist4D_slot_core_eq' hm (lam_box := lam_box) (x := c_r) (y := lam_box) r hslot
      dsimp only at hmt
      have hloc_eq : (WithLp.toLp 2 ![(c_r - c_r) / w_x, lam_box / lam_box, (0 : ℝ), 0] : Euc4) =
          WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0] := by
        ext i; fin_cases i <;> simp [div_self hlam0.ne']
      rw [hloc_eq] at hmt
      have hout0_0 : out0 0 = 0 := by
        have hpre : bdyTwistPreRot (if 0 ≤ m then 1 else -1) (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) =
            WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0] := by ext i; fin_cases i <;> simp [bdyTwistPreRot]
        change (bdyTwistCollarMap _ 1 (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0])) 0 = 0
        rw [bdyTwistCollarMap, hpre]; rfl
      rw [hmt]
      have hout0_eq : bdyTwistCollarMap (if 0 ≤ m then 1 else -1) 1 (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) = out0 := rfl
      rw [hout0_eq, hout0_0, show out0 2 = 0 from h20, show out0 3 = 0 from h30]
      ext i; fin_cases i <;> simp [topBoxToParab, parabSheetG, c_r]

end TopTwistCollar4D

/-! ## Part 3 — Block-Triangular Bijectivity & Upper-Triangular Normal Frame Blend -/

section NormalFrameBlend4D

/-- **4×4 Block-Triangular Bijectivity**: if `L : Euc4 →L[ℝ] Euc4` sends the `(0, 1)`-plane (`u`-tangents)
into `span{e₁, e₂}` injectively (with `0` in coordinates `0, 3`), and its `2×2` normal block
`M = [[(L e₂) 0, (L e₃) 0], [(L e₂) 3, (L e₃) 3]]` has `det M ≠ 0`, then `L` is BIJECTIVE! -/
lemma bijective_of_block_normal_det_ne_zero (L : Euc4 →L[ℝ] Euc4)
    (he0_n : L (EuclideanSpace.single 0 1) 0 = 0 ∧ L (EuclideanSpace.single 0 1) 3 = 0)
    (he1_n : L (EuclideanSpace.single 1 1) 0 = 0 ∧ L (EuclideanSpace.single 1 1) 3 = 0)
    (htan_inj : ∀ a b : ℝ,
      a * L (EuclideanSpace.single 0 1) 1 + b * L (EuclideanSpace.single 1 1) 1 = 0 →
      a * L (EuclideanSpace.single 0 1) 2 + b * L (EuclideanSpace.single 1 1) 2 = 0 →
      a = 0 ∧ b = 0)
    (hdet : L (EuclideanSpace.single 2 1) 0 * L (EuclideanSpace.single 3 1) 3 -
      L (EuclideanSpace.single 3 1) 0 * L (EuclideanSpace.single 2 1) 3 ≠ 0) :
    Function.Bijective L := by
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let e := fun k : Fin 4 => EuclideanSpace.single k (1 : ℝ)
    have hv_exp : v = v 0 • e 0 + v 1 • e 1 + v 2 • e 2 + v 3 • e 3 := by
      ext i; fin_cases i <;> simp [e, EuclideanSpace.single]
    rw [hv_exp, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul] at hv
    have h0 := congrArg (fun w : Euc4 => w 0) hv
    have h3 := congrArg (fun w : Euc4 => w 3) hv
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, e,
      he0_n.1, he0_n.2, he1_n.1, he1_n.2, mul_zero, zero_add] at h0 h3
    have hv2 : v 2 = 0 := by
      have hmul : (L (e 2) 0 * L (e 3) 3 - L (e 3) 0 * L (e 2) 3) * v 2 = 0 := by
        dsimp only [e]; linear_combination L (e 3) 3 * h0 - L (e 3) 0 * h3
      exact (mul_eq_zero.mp hmul).resolve_left hdet
    have hv3 : v 3 = 0 := by
      have hmul : (L (e 2) 0 * L (e 3) 3 - L (e 3) 0 * L (e 2) 3) * v 3 = 0 := by
        dsimp only [e]; linear_combination L (e 2) 0 * h3 - L (e 2) 3 * h0
      exact (mul_eq_zero.mp hmul).resolve_left hdet
    rw [hv2, hv3, zero_smul, zero_smul, add_zero, add_zero] at hv
    have h1 := congrArg (fun w : Euc4 => w 1) hv
    have h2 := congrArg (fun w : Euc4 => w 2) hv
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, e] at h1 h2
    obtain ⟨hv0, hv1⟩ := htan_inj (v 0) (v 1) h1 h2
    ext i; fin_cases i <;> assumption
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Converse extraction: if `L : Euc4 →L[ℝ] Euc4` is bijective and sends `e₀, e₁` into `{w 0 = 0, w 3 = 0}`,
then the `2×2` normal block `M = [[(L e₂) 0, (L e₃) 0], [(L e₂) 3, (L e₃) 3]]` has `det M ≠ 0`! -/
lemma normal_det_ne_zero_of_bijective (L : Euc4 →L[ℝ] Euc4) (hbij : Function.Bijective L)
    (he0_n : L (EuclideanSpace.single 0 1) 0 = 0 ∧ L (EuclideanSpace.single 0 1) 3 = 0)
    (he1_n : L (EuclideanSpace.single 1 1) 0 = 0 ∧ L (EuclideanSpace.single 1 1) 3 = 0) :
    L (EuclideanSpace.single 2 1) 0 * L (EuclideanSpace.single 3 1) 3 -
      L (EuclideanSpace.single 3 1) 0 * L (EuclideanSpace.single 2 1) 3 ≠ 0 := by
  intro hdet
  let e := fun k : Fin 4 => EuclideanSpace.single k (1 : ℝ)
  set a := L (e 2) 0; set b := L (e 3) 0; set c := L (e 2) 3; set d := L (e 3) 3
  -- Look at the linear map `v ↦ (L v 0, L v 3)`: by `hbij.2`, it must be surjective onto `ℝ × ℝ`!
  -- Wait: for ANY `v`, `(L v 0, L v 3) = (a * v 2 + b * v 3, c * v 2 + d * v 3)`.
  have hproj : ∀ v : Euc4, L v 0 = a * v 2 + b * v 3 ∧ L v 3 = c * v 2 + d * v 3 := fun v => by
    have hv_exp : v = v 0 • e 0 + v 1 • e 1 + v 2 • e 2 + v 3 • e 3 := by
      ext i; fin_cases i <;> simp [e, EuclideanSpace.single]
    have hL : L v = v 0 • L (e 0) + v 1 • L (e 1) + v 2 • L (e 2) + v 3 • L (e 3) := by
      conv_lhs => rw [hv_exp]
      simp only [map_add, map_smul]
    constructor
    · have := congrArg (fun w : Euc4 => w 0) hL
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e, he0_n.1, he1_n.1, mul_zero, zero_add] at this
      dsimp only [a, b, e]; linarith
    · have := congrArg (fun w : Euc4 => w 3) hL
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e, he0_n.2, he1_n.2, mul_zero, zero_add] at this
      dsimp only [c, d, e]; linarith
  obtain ⟨vA, hvA⟩ := hbij.2 (EuclideanSpace.single (0 : Fin 4) 1)
  obtain ⟨vB, hvB⟩ := hbij.2 (EuclideanSpace.single (3 : Fin 4) 1)
  have hA0 : a * vA 2 + b * vA 3 = 1 := by
    have := (hproj vA).1; rw [hvA] at this; simpa [EuclideanSpace.single] using this.symm
  have hA3 : c * vA 2 + d * vA 3 = 0 := by
    have := (hproj vA).2; rw [hvA] at this; simpa [EuclideanSpace.single] using this.symm
  have hB0 : a * vB 2 + b * vB 3 = 0 := by
    have := (hproj vB).1; rw [hvB] at this; simpa [EuclideanSpace.single] using this.symm
  have hB3 : c * vB 2 + d * vB 3 = 1 := by
    have := (hproj vB).2; rw [hvB] at this; simpa [EuclideanSpace.single] using this.symm
  have hdet_eq : (a * d - b * c) * (vA 2 * vB 3 - vA 3 * vB 2) =
      (a * vA 2 + b * vA 3) * (c * vB 2 + d * vB 3) - (a * vB 2 + b * vB 3) * (c * vA 2 + d * vA 3) := by ring
  rw [hA0, hB3, hB0, hA3, hdet] at hdet_eq; norm_num at hdet_eq

/-- Positive-diagonal upper-triangular `2×2` matrix convex blend: if `a > 0`, `c = 0`, `d > 0`, then
for ALL `χ ∈ [0, 1]`, `det ((1 - χ) [[a, b], [c, d]] + χ I₂) = ((1 - χ) a + χ) ((1 - χ) d + χ) > 0`! -/
lemma upper_triangular_convex_blend_det_pos {a b d χ : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) :
    0 < ((1 - χ) * a + χ) * ((1 - χ) * d + χ) - ((1 - χ) * b) * ((1 - χ) * 0) := by
  have h1 : 0 < (1 - χ) * a + χ := by
    by_cases h : χ = 0
    · subst h; linarith
    · have : 0 < χ := lt_of_le_of_ne hχ0 (Ne.symm h)
      nlinarith
  have h2 : 0 < (1 - χ) * d + χ := by
    by_cases h : χ = 0
    · subst h; linarith
    · have : 0 < χ := lt_of_le_of_ne hχ0 (Ne.symm h)
      nlinarith
  nlinarith

/-- **Conjugate-Triangular Convex Blend Positivity**: for ANY `2×2` matrix `M = [[a, b], [c, d]]`
with `det M = a d - b c > 0` and unit column-1 direction `(cs, sn) = (a / r, c / r)` (`r = √(a² + c²) > 0`),
right-multiplying `M` by `Rot(-α) = [[cs, sn], [-sn, cs]]` gives a matrix `M₂` whose convex blend
`(1 - χ) M₂ + χ I₂` has **STRICTLY POSITIVE DETERMINANT** for ALL `χ ∈ [0, 1]`! -/
lemma rot_neg_alpha_convex_blend_det_pos {a b c d cs sn r χ : ℝ}
    (hdet : 0 < a * d - b * c) (hr : 0 < r)
    (hcs : cs = a / r) (hsn : sn = c / r) (hunit : cs ^ 2 + sn ^ 2 = 1)
    (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) :
    let m00 := a * cs - b * sn
    let m01 := a * sn + b * cs
    let m10 := c * cs - d * sn
    let m11 := c * sn + d * cs
    0 < ((1 - χ) * m00 + χ) * ((1 - χ) * m11 + χ) - ((1 - χ) * m01) * ((1 - χ) * m10) := by
  dsimp only
  have hdet2 : (a * cs - b * sn) * (c * sn + d * cs) - (a * sn + b * cs) * (c * cs - d * sn) =
      a * d - b * c := by
    linear_combination (a * d - b * c) * hunit
  have htr : (a * cs - b * sn) + (c * sn + d * cs) = (a ^ 2 + c ^ 2 + (a * d - b * c)) / r := by
    rw [hcs, hsn]; field_simp [hr.ne']; ring
  have htr_pos : 0 < (a * cs - b * sn) + (c * sn + d * cs) := by
    rw [htr]; exact div_pos (by nlinarith [sq_nonneg a, sq_nonneg c]) hr
  have hexp : ((1 - χ) * (a * cs - b * sn) + χ) * ((1 - χ) * (c * sn + d * cs) + χ) -
      ((1 - χ) * (a * sn + b * cs)) * ((1 - χ) * (c * cs - d * sn)) =
      (1 - χ) ^ 2 * ((a * cs - b * sn) * (c * sn + d * cs) - (a * sn + b * cs) * (c * cs - d * sn)) +
      χ * (1 - χ) * ((a * cs - b * sn) + (c * sn + d * cs)) + χ ^ 2 := by ring
  rw [hexp, hdet2]
  by_cases hχ : χ = 0
  · subst hχ; linarith
  · have hχp : 0 < χ := lt_of_le_of_ne hχ0 (Ne.symm hχ)
    have h1 : 0 ≤ (1 - χ) ^ 2 * (a * d - b * c) := mul_nonneg (sq_nonneg _) hdet.le
    have h2 : 0 ≤ χ * (1 - χ) * (a * cs - b * sn + (c * sn + d * cs)) :=
      mul_nonneg (mul_nonneg hχ0 (by linarith)) htr_pos.le
    have h3 : 0 < χ ^ 2 := sq_pos_of_pos hχp
    linarith

end NormalFrameBlend4D

/-! ## Part 4 — Unified Framed Immersed Whitney Disc Builder (`exists_framed_whitney_disc_on_collar_4d`) -/

section FramedWhitneyDiscOnCollar4D

set_option maxHeartbeats 600000 in
/-- **Step 4.1 (`exists_inner_generic_immersed_disc_on_collar_4d`)**:
Given a collar chart `Φ_col` on `Metric.thickening ρ_c parabLensBdry4D`, fills the inner smooth
circle `γ_ε(z) = Φ_col (0, lensInnerMap ε ((1 - ε²/2) • z), 0)` via `h1c`, glues the outer smooth
collar annulus `{1 - ε²/2 ≤ ‖u‖ ≤ 1}`, smooth-approximates rel `{1 - ε²/4 ≤ ‖u‖ ≤ 1}`, and
perturbs rel `{1 - ε²/8 ≤ ‖u‖}` via `exists_rel_generic_immersion_2_4` to produce a `C^∞`
self-transverse immersed disc `g : Euc 2 → M` completely disjoint from `K_fill ∪ Φ_col '' parabLensBdry4D`,
transverse to `surf`, and avoiding `P_pts` and `curve`! -/
lemma exists_inner_generic_immersed_disc_on_collar_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r)
    {δ_loop δ_fill δ_1 : ControlRadius}
    (hδ_loop_le : ∀ t, δ_loop t ≤ δ_fill t)
    (hδ_chain : ∀ t, δ_fill t ≤ chainControlRadius δ_1 2 (by omega) t)
    {K_fill : Set M} (hK_fill : IsClosed K_fill)
    (h1c : IsDeltaEtaOneConnected (fun x : {y : M // y ∉ K_fill} => r x.1) δ_loop δ_fill)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_small : HasControlDiameter r δ_loop (Φ_col '' Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_int_disj : Disjoint (Φ_col '' (parabLensInt4D ∩ Metric.thickening ρ_c parabLensBdry4D)) K_fill)
    {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ min (ρ_c / 64) (1 / 32))
    {B : ℕ} {surf : Fin B → Euc 2 → M}
    (hsurf_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf j))
    {P_pts : Set M} (hP_fin : P_pts.Finite)
    {C : ℕ} {K_c : Fin C → Set (Euc 1)} {curve : Fin C → Euc 1 → M}
    (hKc_cpt : ∀ c, IsCompact (K_c c))
    (hcurve_sm : ∀ c, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve c)) :
    ∃ (g : Euc 2 → M) (V : Set (Euc 2)),
      IsOpen V ∧ Metric.closedBall (0 : Euc 2) 1 ⊆ V ∧
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g V ∧
      (∀ u ∈ V, 1 - ε ^ 2 / 8 ≤ ‖u‖ →
        g u = Φ_col (WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε u 0, lensInnerMap ε u 1, 0])) ∧
      Disjoint (g '' Metric.closedBall (0 : Euc 2) 1) (K_fill ∪ Φ_col '' parabLensBdry4D) ∧
      HasControlDiameter r δ_1 (g '' Metric.closedBall (0 : Euc 2) 1) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldImmersionAt 2 4 g x) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 2) 1, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1, x ≠ y →
        IsManifoldTransverseAt 4 g g x y) ∧
      {p : Euc 2 × Euc 2 | p.1 ∈ Metric.closedBall (0 : Euc 2) 1 ∧ p.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
        p.1 ≠ p.2 ∧ g p.1 = g p.2}.Finite ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 2) 1, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1, x ≠ y →
        g x = g y → ‖x‖ < 1 ∧ ‖y‖ < 1) ∧
      (∀ (j : Fin B), ∀ x ∈ Metric.closedBall (0 : Euc 2) (1 - ε ^ 2 / 4),
        ∀ y ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 g (surf j) x y) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 2) (1 - ε ^ 2 / 4), g x ∉ P_pts) ∧
      (∀ (c : Fin C), ∀ x ∈ Metric.closedBall (0 : Euc 2) (1 - ε ^ 2 / 4), ∀ t ∈ K_c c, g x ≠ curve c t) := by
  classical
  have hε_rho : ε ≤ ρ_c / 64 := hε_le.trans (min_le_left _ _)
  have hε_32 : ε ≤ 1 / 32 := hε_le.trans (min_le_right _ _)
  have hε1 : ε < 1 / 8 := by linarith
  have hε_sq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hε_sq_small : ε ^ 2 < 1 / 100 := by nlinarith
  let r_cut : ℝ := 1 - ε ^ 2 / 2
  have hr_cut_pos : 0 < r_cut := by dsimp [r_cut]; linarith
  have hr_cut_lt1 : r_cut < 1 := by dsimp [r_cut]; linarith
  let embL : Euc 2 → Euc4 := fun u => WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε u 0, lensInnerMap ε u 1, 0]
  -- Check `embL u ∈ Metric.thickening (ρ_c / 2) parabLensBdry4D` on the annulus `1 - ε² ≤ ‖u‖ ≤ 1 + ε²/4`!
  have hembL_dom : ∀ u : Euc 2, ‖u‖ ≤ 1 + ε ^ 2 / 4 → u 0 ^ 2 < 1 + ε ^ 2 ∧ ((1 - ε) * u 0) ^ 2 < 1 := by
    intro u hu
    have hu0 : |u 0| ≤ 1 + ε ^ 2 / 4 :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u (0 : Fin 2) : |u 0| ≤ ‖u‖).trans hu
    constructor
    · rw [← sq_abs (u 0)]; nlinarith [abs_nonneg (u 0), hε_sq_small, hε_sq_pos]
    · have h1 : |(1 - ε) * u 0| < 1 := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - ε)]; nlinarith [hε0, hε_32, hε_sq_small]
      rw [← sq_abs]; nlinarith [abs_nonneg ((1 - ε) * u 0)]
  have hembL_thick_unit : ∀ u : Euc 2, 1 - ε ^ 2 ≤ ‖u‖ → ‖u‖ ≤ 1 →
      embL u ∈ Metric.thickening (ρ_c / 4) parabLensBdry4D := fun u hu1 hu2 => by
    have hp_lens : lensInnerMap ε u ∈ parabLens2D := by
      have h := lensInnerMap_mem_intLens hε0 (by linarith) (mem_closedBall_zero_iff.mpr hu2)
      exact ⟨h.1.le, h.2.1.le, h.2.2.le⟩
    have hout : lensInnerMap ε u ∉ lensInnerMap ε '' Metric.ball (0 : Euc 2) (1 - ε ^ 2) := by
      rintro ⟨v, hv, hEq⟩
      have hvu := lensInnerMap_injOn hε0 (by linarith) (hembL_dom v (by have := mem_ball_zero_iff.mp hv; linarith))
        (hembL_dom u (by linarith)) hEq
      have : ‖u‖ < 1 - ε ^ 2 := by rw [← hvu]; exact mem_ball_zero_iff.mp hv
      linarith
    obtain ⟨q, hq, hpq⟩ := lensInnerMap_compl_close_bdry hε0 hε1 hp_lens hout
    refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0], ⟨rfl, rfl, hq.1, hq.2⟩, ?_⟩
    have hdist : dist (embL u) (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) = dist (lensInnerMap ε u) q := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsq : ‖embL u - WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]‖ ^ 2 = ‖lensInnerMap ε u - q‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [embL]
      nlinarith [norm_nonneg (embL u - WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]), norm_nonneg (lensInnerMap ε u - q)]
    rw [hdist]; linarith
  -- Extend `embL` slightly past `‖u‖ = 1` into `Metric.thickening ρ_c parabLensBdry4D` via compactness!
  have hembL_sm : ContDiffOn ℝ ∞ embL {u : Euc 2 | u 0 ^ 2 < 1 + ε ^ 2} := by
    have hL := lensInnerMap_contDiffOn hε0
    have hpi : ContDiffOn ℝ ∞ (fun u : Euc 2 => fun k : Fin 4 => embL u k) {u : Euc 2 | u 0 ^ 2 < 1 + ε ^ 2} := by
      rw [contDiffOn_pi]; intro k; fin_cases k
      · exact contDiffOn_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hL
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hL
      · exact contDiffOn_const
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp_contDiffOn hpi
  have hρ_ext_ex : ∃ δ_ext : ℝ, 0 < δ_ext ∧ δ_ext ≤ ε ^ 2 / 16 ∧
      ∀ u : Euc 2, 1 - ε ^ 2 ≤ ‖u‖ → ‖u‖ ≤ 1 + δ_ext →
        embL u ∈ Metric.thickening (ρ_c / 2) parabLensBdry4D := by
    let A1 : Set (Euc 2) := {u : Euc 2 | 1 - ε ^ 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
    have hA1_cpt : IsCompact A1 := (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun u hu => mem_closedBall_zero_iff.mpr hu.2)
    have hUdom : IsOpen {u : Euc 2 | u 0 ^ 2 < 1 + ε ^ 2} :=
      isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2) continuous_const
    have hopen : IsOpen ({u : Euc 2 | u 0 ^ 2 < 1 + ε ^ 2} ∩ embL ⁻¹' Metric.thickening (ρ_c / 2) parabLensBdry4D) :=
      hembL_sm.continuousOn.isOpen_inter_preimage hUdom Metric.isOpen_thickening
    have hsub : A1 ⊆ {u : Euc 2 | u 0 ^ 2 < 1 + ε ^ 2} ∩ embL ⁻¹' Metric.thickening (ρ_c / 2) parabLensBdry4D :=
      fun u hu => ⟨(hembL_dom u (by linarith [hu.2])).1,
        Metric.thickening_mono (by linarith) _ (hembL_thick_unit u hu.1 hu.2)⟩
    obtain ⟨δ_e, hδe_pos, hδe_sub⟩ := hA1_cpt.exists_thickening_subset_open hopen hsub
    refine ⟨min (δ_e / 2) (ε ^ 2 / 16), lt_min (half_pos hδe_pos) (by positivity), min_le_right _ _, fun u hu1 hu2 => ?_⟩
    by_cases hle1 : ‖u‖ ≤ 1
    · exact (hsub ⟨hu1, hle1⟩).2
    · push Not at hle1
      have hu_pos : 0 < ‖u‖ := lt_trans zero_lt_one hle1
      let u1 : Euc 2 := ‖u‖⁻¹ • u
      have hu1_norm : ‖u1‖ = 1 := by
        dsimp only [u1]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
      have hu1_A1 : u1 ∈ A1 := ⟨by rw [hu1_norm]; linarith, hu1_norm.le⟩
      have hdist : dist u u1 < δ_e := by
        rw [dist_eq_norm]
        have hdiff : u - u1 = (1 - ‖u‖⁻¹) • u := by dsimp only [u1]; module
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hle1))]
        have hEq : (1 - ‖u‖⁻¹) * ‖u‖ = ‖u‖ - 1 := by field_simp [hu_pos.ne']
        rw [hEq]; linarith [min_le_left (δ_e / 2) (ε ^ 2 / 16)]
      exact (hδe_sub (Metric.mem_thickening_iff.mpr ⟨u1, hu1_A1, hdist⟩)).2
  obtain ⟨δ_ext, hδext_pos, hδext_le, hembL_ext_thick⟩ := hρ_ext_ex
  -- Step A: Fill the inner loop `γ_cut : BoundaryS1 → M \ K_fill` at radius `r_cut = 1 - ε²/2`!
  have hγ_avoid : ∀ z : BoundaryS1, Φ_col (embL (r_cut • z.1)) ∉ K_fill := fun z => by
    have hnorm : ‖r_cut • (z.1 : Euc 2)‖ = r_cut := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_cut_pos, mem_sphere_zero_iff_norm.mp z.2, mul_one]
    have hint : embL (r_cut • z.1) ∈ parabLensInt4D := by
      have h := lensInnerMap_mem_intLens hε0 (by linarith) (mem_closedBall_zero_iff.mpr (by rw [hnorm]; exact hr_cut_lt1.le))
      exact ⟨rfl, rfl, h.1, h.2.1, h.2.2⟩
    have hth : embL (r_cut • z.1) ∈ Metric.thickening ρ_c parabLensBdry4D :=
      Metric.thickening_mono (by linarith) _
        (hembL_thick_unit (r_cut • z.1) (by rw [hnorm]; dsimp [r_cut]; linarith) (by rw [hnorm]; exact hr_cut_lt1.le))
    exact Set.disjoint_left.mp hΦ_int_disj ⟨embL (r_cut • z.1), ⟨hint, hth⟩, rfl⟩
  let γ_cut : C(BoundaryS1, {y : M // y ∉ K_fill}) :=
    ⟨fun z => ⟨Φ_col (embL (r_cut • z.1)), hγ_avoid z⟩, by
      refine Continuous.subtype_mk ?_ _
      have hsc : Continuous (fun z : BoundaryS1 => r_cut • (z.1 : Euc 2)) :=
        (continuous_const : Continuous fun _ : BoundaryS1 => r_cut).smul continuous_subtype_val
      have hemb_cont : Continuous (fun z : BoundaryS1 => embL (r_cut • z.1)) :=
        hembL_sm.continuousOn.comp_continuous hsc fun z => by
          have hn : ‖r_cut • (z.1 : Euc 2)‖ = r_cut := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_cut_pos, mem_sphere_zero_iff_norm.mp z.2, mul_one]
          exact (hembL_dom _ (by rw [hn]; linarith)).1
      exact hΦ_sm.continuousOn.comp_continuous hemb_cont fun z => by
        have hn : ‖r_cut • (z.1 : Euc 2)‖ = r_cut := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_cut_pos, mem_sphere_zero_iff_norm.mp z.2, mul_one]
        exact Metric.thickening_mono (by linarith) _
          (hembL_thick_unit _ (by rw [hn]; dsimp [r_cut]; linarith) (by rw [hn]; exact hr_cut_lt1.le))⟩
  have hγ_small : HasControlDiameter (fun x : {y : M // y ∉ K_fill} => r x.1) δ_loop (Set.range γ_cut) := by
    rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
    have hm : ∀ z : BoundaryS1, Φ_col (embL (r_cut • z.1)) ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D := fun z => by
      have hn : ‖r_cut • (z.1 : Euc 2)‖ = r_cut := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_cut_pos, mem_sphere_zero_iff_norm.mp z.2, mul_one]
      exact ⟨embL (r_cut • z.1), Metric.thickening_mono (by linarith) _
        (hembL_thick_unit _ (by rw [hn]; dsimp [r_cut]; linarith) (by rw [hn]; exact hr_cut_lt1.le)), rfl⟩
    exact hΦ_small _ (hm z₁) _ (hm z₂)
  obtain ⟨D_in, hDin_bdy, hDin_small⟩ := h1c γ_cut hγ_small
  -- Step B: Glue `D_in` (on `‖u‖ ≤ r_cut`) with `Φ_col ∘ embL` (on `r_cut ≤ ‖u‖ ≤ 1 + δ_ext`, clamped radially)!
  let clampIn : Euc 2 → ClosedD2 := fun u =>
    ⟨(1 / max r_cut ‖u‖) • u, by
      have hpos : 0 < max r_cut ‖u‖ := lt_of_lt_of_le hr_cut_pos (le_max_left _ _)
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos),
        one_div_mul_eq_div, div_le_one hpos]
      exact le_max_right _ _⟩
  have hclamp_cont : Continuous clampIn := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_const.div (continuous_const.max continuous_norm) fun u =>
      (lt_of_lt_of_le hr_cut_pos (le_max_left _ _)).ne').smul continuous_id
  let squash : Euc 2 → Euc 2 := fun u =>
    if ‖u‖ ≤ 1 + δ_ext then u else ((1 + δ_ext) / ‖u‖) • u
  have hsq_norm : ∀ u : Euc 2, ‖squash u‖ ≤ 1 + δ_ext := fun u => by
    dsimp only [squash]; split_ifs with h
    · exact h
    · have hp : 0 < ‖u‖ := lt_trans (by linarith) (not_le.mp h)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hp), div_mul_cancel₀ _ hp.ne']
  have hsq_ge : ∀ u : Euc 2, r_cut ≤ ‖u‖ → r_cut ≤ ‖squash u‖ := fun u hu => by
    dsimp only [squash]; split_ifs with h
    · exact hu
    · have hp : 0 < ‖u‖ := lt_trans (by linarith) (not_le.mp h)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hp), div_mul_cancel₀ _ hp.ne']; linarith
  have hsq_cont : Continuous squash := by
    let S₁ : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ 1 + δ_ext}
    let S₂ : Set (Euc 2) := {u : Euc 2 | 1 + δ_ext ≤ ‖u‖}
    have h1 : ContinuousOn squash S₁ := continuousOn_id.congr fun u hu => by
      dsimp only [squash]; exact ite_eq_left hu
    have h2 : ContinuousOn squash S₂ :=
      ((continuousOn_const.div continuous_norm.continuousOn fun u hu =>
        (lt_of_lt_of_le (by linarith : (0 : ℝ) < 1 + δ_ext) hu).ne').smul continuousOn_id).congr fun u hu => by
        dsimp only [squash]; by_cases hle : ‖u‖ ≤ 1 + δ_ext
        · rw [ite_eq_left hle]; have h : ‖u‖ = 1 + δ_ext := le_antisymm hle hu
          change u = ((1 + δ_ext) / ‖u‖) • u
          rw [h, div_self (by linarith), one_smul]
        · exact ite_eq_right hle
    have hcont := h1.union_of_isClosed h2 (isClosed_le continuous_norm continuous_const)
      (isClosed_le continuous_const continuous_norm)
    rw [show S₁ ∪ S₂ = Set.univ by ext u; simp [S₁, S₂, le_total]] at hcont
    exact continuousOn_univ.mp hcont
  let D_raw : Euc 2 → M := fun u =>
    if ‖u‖ ≤ r_cut then (D_in (clampIn u)).1 else Φ_col (embL (squash u))
  have hDraw_agree : ∀ u : Euc 2, ‖u‖ = r_cut → (D_in (clampIn u)).1 = Φ_col (embL (squash u)) := fun u hu => by
    have hsq_u : squash u = u := by dsimp only [squash]; rw [if_pos (by linarith)]
    let z : BoundaryS1 := ⟨r_cut⁻¹ • u, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_cut_pos, hu,
        inv_mul_cancel₀ hr_cut_pos.ne']⟩
    have hcl_eq : clampIn u = boundaryS1ToD2 z := by
      ext i; simp [clampIn, boundaryS1ToD2, z, hu, one_div]
    rw [hcl_eq, hDin_bdy z, hsq_u]
    change Φ_col (embL (r_cut • (r_cut⁻¹ • u))) = Φ_col (embL u)
    rw [smul_smul, mul_inv_cancel₀ hr_cut_pos.ne', one_smul]
  have hDraw_cont : Continuous D_raw := by
    let C₁ : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ r_cut}
    let C₂ : Set (Euc 2) := {u : Euc 2 | r_cut ≤ ‖u‖}
    have hf1 : ContinuousOn D_raw C₁ :=
      (continuous_subtype_val.comp (D_in.continuous.comp hclamp_cont)).continuousOn.congr fun u hu => by
        dsimp only [D_raw]; exact ite_eq_left hu
    have hf2 : ContinuousOn D_raw C₂ := by
      have hemb_c : ContinuousOn (fun u => embL (squash u)) C₂ :=
        hembL_sm.continuousOn.comp hsq_cont.continuousOn fun u _ => (hembL_dom (squash u) (by linarith [hsq_norm u])).1
      refine (hΦ_sm.continuousOn.comp hemb_c fun u hu =>
        Metric.thickening_mono (by linarith) _
          (hembL_ext_thick (squash u) (by have := hsq_ge u hu; dsimp [r_cut] at this; linarith) (hsq_norm u))).congr fun u hu => ?_
      dsimp only [D_raw]; by_cases hle : ‖u‖ ≤ r_cut
      · rw [ite_eq_left hle]; exact hDraw_agree u (le_antisymm hle hu)
      · exact ite_eq_right hle
    have hcont := hf1.union_of_isClosed hf2 (isClosed_le continuous_norm continuous_const)
      (isClosed_le continuous_const continuous_norm)
    rw [show C₁ ∪ C₂ = Set.univ by ext u; simp [C₁, C₂, le_total]] at hcont
    exact continuousOn_univ.mp hcont
  have hDraw_disjK : Disjoint (D_raw '' Metric.closedBall (0 : Euc 2) 1) K_fill := by
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hxK
    dsimp only [D_raw] at hxK; split_ifs at hxK with hle
    · exact (D_in (clampIn u)).2 hxK
    · have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
      have hsq_u : squash u = u := by dsimp only [squash]; rw [if_pos (by linarith)]
      rw [hsq_u] at hxK
      have hint : embL u ∈ parabLensInt4D := by
        have h := lensInnerMap_mem_intLens hε0 (by linarith) hu
        exact ⟨rfl, rfl, h.1, h.2.1, h.2.2⟩
      have hth : embL u ∈ Metric.thickening ρ_c parabLensBdry4D :=
        Metric.thickening_mono (by linarith) _
          (hembL_thick_unit u (by have := not_le.mp hle; dsimp [r_cut] at this; linarith) hu1)
      exact Set.disjoint_left.mp hΦ_int_disj ⟨embL u, ⟨hint, hth⟩, rfl⟩ hxK
  -- 2-hop control diameter of `D_raw '' closedBall 0 1`: `D_in` (`< δ_fill`) + collar (`< δ_loop ≤ δ_fill`) meeting at `u₀`!
  have hDraw_small : HasControlDiameter r δ_1 (D_raw '' Metric.closedBall (0 : Euc 2) 1) := by
    let p_anchor : M := Φ_col (embL (WithLp.toLp 2 ![r_cut, (0 : ℝ)]))
    have hu0_norm : ‖(WithLp.toLp 2 ![r_cut, (0 : ℝ)] : Euc 2)‖ = r_cut := by
      have hsq : ‖(WithLp.toLp 2 ![r_cut, (0 : ℝ)] : Euc 2)‖ ^ 2 = r_cut ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ![r_cut, (0 : ℝ)] : Euc 2), hr_cut_pos]
    have hpa_in : p_anchor ∈ Set.range (fun z : ClosedD2 => (D_in z).1) := by
      refine ⟨clampIn (WithLp.toLp 2 ![r_cut, (0 : ℝ)]), ?_⟩
      have hsq_u : squash (WithLp.toLp 2 ![r_cut, (0 : ℝ)]) = WithLp.toLp 2 ![r_cut, (0 : ℝ)] := by
        dsimp only [squash]; rw [if_pos (by rw [hu0_norm]; linarith)]
      change (D_in (clampIn (WithLp.toLp 2 ![r_cut, (0 : ℝ)]))).1 = p_anchor
      rw [hDraw_agree _ hu0_norm, hsq_u]
    have hpa_col : p_anchor ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D :=
      ⟨embL (WithLp.toLp 2 ![r_cut, (0 : ℝ)]), Metric.thickening_mono (by linarith) _
        (hembL_thick_unit _ (by rw [hu0_norm]; dsimp [r_cut]; linarith) (by rw [hu0_norm]; exact hr_cut_lt1.le)), rfl⟩
    have hhop : ∀ x ∈ D_raw '' Metric.closedBall (0 : Euc 2) 1,
        dist (r x) (r p_anchor) < δ_fill (r x) ∧ dist (r p_anchor) (r x) < δ_fill (r p_anchor) := by
      rintro _ ⟨u, hu, rfl⟩
      dsimp only [D_raw]; split_ifs with hle
      · rcases hpa_in with ⟨za, hza⟩
        constructor
        · rw [← hza]; exact hDin_small (D_in (clampIn u)) ⟨clampIn u, rfl⟩ (D_in za) ⟨za, rfl⟩
        · rw [← hza]; exact hDin_small (D_in za) ⟨za, rfl⟩ (D_in (clampIn u)) ⟨clampIn u, rfl⟩
      · have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
        have hsq_u : squash u = u := by dsimp only [squash]; rw [if_pos (by linarith)]
        rw [hsq_u]
        have hx_col : Φ_col (embL u) ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D :=
          ⟨embL u, Metric.thickening_mono (by linarith) _
            (hembL_thick_unit u (by have := not_le.mp hle; dsimp [r_cut] at this; linarith) hu1), rfl⟩
        exact ⟨lt_of_lt_of_le (hΦ_small _ hx_col _ hpa_col) (hδ_loop_le _),
          lt_of_lt_of_le (hΦ_small _ hpa_col _ hx_col) (hδ_loop_le _)⟩
    refine hasControlDiameter_of_chain (N := 2) (by omega) fun x hx y hy => ?_
    obtain ⟨hx1, _⟩ := hhop x hx
    obtain ⟨_, hy2⟩ := hhop y hy
    refine ⟨![x, p_anchor, y], rfl, rfl, fun k => ?_⟩
    fin_cases k
    · exact lt_of_lt_of_le hx1 (hδ_chain (r x))
    · exact lt_of_lt_of_le hy2 (hδ_chain (r p_anchor))
  -- Step C: Smooth-approximate `D_raw` rel `A_sm := {1 - 3 * ε²/8 ≤ ‖u‖ ≤ 1 + δ_ext/2}` inside `V₀ := {r_cut < ‖u‖ < 1 + δ_ext}`!
  let V₀ : Set (Euc 2) := {u : Euc 2 | r_cut < ‖u‖ ∧ ‖u‖ < 1 + δ_ext}
  let A_sm : Set (Euc 2) := {u : Euc 2 | 1 - 3 * ε ^ 2 / 8 ≤ ‖u‖ ∧ ‖u‖ ≤ 1 + δ_ext / 2}
  have hV₀_open : IsOpen V₀ :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hAsm_cl : IsClosed A_sm :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hAsm_sub : A_sm ⊆ V₀ := fun u hu => ⟨by dsimp [r_cut]; linarith [hu.1], by linarith [hu.2]⟩
  have hDraw_V0 : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ D_raw V₀ := by
    have hEq : Set.EqOn D_raw (Φ_col ∘ embL) V₀ := fun u hu => by
      dsimp only [D_raw]; rw [if_neg (not_le.mpr hu.1)]
      have hsq_u : squash u = u := by dsimp only [squash]; rw [if_pos hu.2.le]
      rw [hsq_u]; rfl
    have hemb_V0 : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ embL V₀ :=
      (hembL_sm.mono fun u hu => (hembL_dom u (by linarith [hu.2])).1).contMDiffOn
    exact (hΦ_sm.comp hemb_V0 fun u hu =>
      Metric.thickening_mono (by linarith) _
        (hembL_ext_thick u (by have h1 : r_cut < ‖u‖ := hu.1; dsimp [r_cut] at h1; linarith) hu.2.le)).congr hEq
  obtain ⟨D_sm, V, hV_open, hD2V, hV0V, _, hDsm_sm, hDsm_fix, hDsm_disjK, hDsm_small, _⟩ :=
    exists_smooth_disc_approx_controlled_4d hr hK_fill hDraw_cont hDraw_disjK hDraw_small
      hAsm_cl hV₀_open hAsm_sub hDraw_V0 zero_lt_one
  -- Step D: Verify `D_sm` is a smooth embedding on the collar `{1 - ε²/4 ≤ ‖u‖ ≤ 1}` and perturb via `exists_rel_generic_immersion_2_4`!
  let r₁ : ℝ := 1 - ε ^ 2 / 4
  let r₂ : ℝ := 1 - ε ^ 2 / 8
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₂_lt1 : r₂ < 1 := by dsimp [r₂]; linarith
  have hDsm_eq_col : ∀ u : Euc 2, 1 - 3 * ε ^ 2 / 8 ≤ ‖u‖ → ‖u‖ ≤ 1 + δ_ext / 2 → D_sm u = Φ_col (embL u) := fun u h1 h2 => by
    rw [hDsm_fix u ⟨h1, h2⟩]; dsimp only [D_raw]; rw [if_neg (not_le.mpr (by dsimp [r_cut]; linarith))]
    have hsq_u : squash u = u := by dsimp only [squash]; rw [if_pos (by linarith)]
    rw [hsq_u]
  have hDsm_col_imm : ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, r₁ ≤ ‖u‖ → IsManifoldImmersionAt 2 4 D_sm u := by
    intro u hu1 hu_ge
    have hu_le : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu1
    have hU : IsOpen {z : Euc 2 | 1 - 3 * ε ^ 2 / 8 < ‖z‖ ∧ ‖z‖ < 1 + δ_ext / 2} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have huU : u ∈ {z : Euc 2 | 1 - 3 * ε ^ 2 / 8 < ‖z‖ ∧ ‖z‖ < 1 + δ_ext / 2} :=
      ⟨by dsimp [r₁] at hu_ge; linarith, by linarith⟩
    have hev : (chartAt Euc4 (D_sm u) ∘ D_sm) =ᶠ[𝓝 u] (chartAt Euc4 (Φ_col (embL u)) ∘ Φ_col ∘ embL) := by
      have hEq_u : D_sm u = Φ_col (embL u) := hDsm_eq_col u (by linarith [huU.1]) (by linarith [huU.2])
      rw [hEq_u]
      exact Filter.eventually_of_mem (hU.mem_nhds huU) fun z hz => by
        change chartAt Euc4 (Φ_col (embL u)) (D_sm z) = chartAt Euc4 (Φ_col (embL u)) (Φ_col (embL z))
        rw [hDsm_eq_col z hz.1.le hz.2.le]
    have hmem_th : embL u ∈ Metric.thickening ρ_c parabLensBdry4D :=
      Metric.thickening_mono (by linarith) _
        (hembL_thick_unit u (by dsimp [r₁] at hu_ge; linarith) hu_le)
    have hdom_u := hembL_dom u (by linarith)
    have hd_emb : DifferentiableAt ℝ embL u := by
      have hUdom : IsOpen {z : Euc 2 | z 0 ^ 2 < 1 + ε ^ 2} :=
        isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2) continuous_const
      exact ((hembL_sm.contDiffAt (hUdom.mem_nhds hdom_u.1))).differentiableAt (by simp)
    have hd_Φ : DifferentiableAt ℝ (chartAt Euc4 (Φ_col (embL u)) ∘ Φ_col) (embL u) :=
      (contDiffAt_chart_comp_of_contMDiffAt (hΦ_sm.contMDiffAt (Metric.isOpen_thickening.mem_nhds hmem_th))).differentiableAt (by simp)
    have hchain : fderiv ℝ (chartAt Euc4 (Φ_col (embL u)) ∘ Φ_col ∘ embL) u =
        (fderiv ℝ (chartAt Euc4 (Φ_col (embL u)) ∘ Φ_col) (embL u)).comp (fderiv ℝ embL u) :=
      (hd_Φ.hasFDerivAt.comp u hd_emb.hasFDerivAt).fderiv
    have hemb_inj : Function.Injective (fderiv ℝ embL u) := by
      have hL_bij := lensInnerMap_bijective_fderiv hε0 (by linarith) hdom_u.1 hdom_u.2
      -- Coordinate `(1, 2)` of `embL` IS `lensInnerMap ε`!
      let proj12 : Euc4 →L[ℝ] Euc 2 :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun k : Fin 2 =>
            if k = 0 then EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
            else EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4))
      have hcomp_L : proj12 ∘ embL = lensInnerMap ε := by
        funext z; ext i; fin_cases i <;> simp [proj12, embL]
      have hfd_L : proj12.comp (fderiv ℝ embL u) = fderiv ℝ (lensInnerMap ε) u := by
        have h1 := (proj12.hasFDerivAt.comp u hd_emb.hasFDerivAt).fderiv
        rw [hcomp_L] at h1; exact h1.symm
      intro a b hab
      apply hL_bij.1
      have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L a) hfd_L
      have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L b) hfd_L
      dsimp only [ContinuousLinearMap.comp_apply] at h1 h2
      rw [← h1, ← h2, hab]
    show Function.Injective (fderiv ℝ (chartAt Euc4 (D_sm u) ∘ D_sm) u)
    rw [hev.fderiv_eq, hchain]
    exact (hΦ_bij (embL u) hmem_th).1.comp hemb_inj
  have hDsm_col_inj : Set.InjOn D_sm {u : Euc 2 | r₁ ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := by
    intro u hu v hv hEq
    rw [hDsm_eq_col u (by dsimp [r₁] at hu; linarith [hu.1]) (by linarith [hu.2]),
      hDsm_eq_col v (by dsimp [r₁] at hv; linarith [hv.1]) (by linarith [hv.2])] at hEq
    have hmem_u : embL u ∈ Metric.thickening ρ_c parabLensBdry4D :=
      Metric.thickening_mono (by linarith) _
        (hembL_thick_unit u (by dsimp [r₁] at hu; linarith [hu.1]) hu.2)
    have hmem_v : embL v ∈ Metric.thickening ρ_c parabLensBdry4D :=
      Metric.thickening_mono (by linarith) _
        (hembL_thick_unit v (by dsimp [r₁] at hv; linarith [hv.1]) hv.2)
    have hemb_eq := hΦ_inj hmem_u hmem_v hEq
    have hL_eq : lensInnerMap ε u = lensInnerMap ε v := by
      ext i; fin_cases i
      · simpa [embL] using congrArg (fun w : Euc4 => w 1) hemb_eq
      · simpa [embL] using congrArg (fun w : Euc4 => w 2) hemb_eq
    exact lensInnerMap_injOn hε0 (by linarith) (hembL_dom u (by linarith [hu.2]))
      (hembL_dom v (by linarith [hv.2])) hL_eq
  -- Append the two boundary curves `parabSheetF (sin t, 0)` and `parabSheetG (0, sin t)` on `[-π/2, π/2]`!
  let K_arc : Set (Euc 1) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Set.Icc (-(Real.pi / 2)) (Real.pi / 2)
  have hKarc_cpt : IsCompact K_arc := by
    have hEq : K_arc = (fun t : ℝ => (WithLp.toLp 2 ![t] : Euc 1)) '' Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      ext v; constructor
      · intro hv; exact ⟨v 0, hv, by ext i; fin_cases i; rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ht
    rw [hEq]
    have hcont : Continuous (fun t : ℝ => (WithLp.toLp 2 ![t] : Euc 1)) :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun i => by fin_cases i; exact continuous_id)
    exact isCompact_Icc.image hcont
  let cF : Euc 1 → M := fun t => Φ_col (parabSheetF (WithLp.toLp 2 ![Real.sin (t 0), (0 : ℝ)]))
  let cG : Euc 1 → M := fun t => Φ_col (parabSheetG (WithLp.toLp 2 ![(0 : ℝ), Real.sin (t 0)]))
  have hcF_sm : ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ cF := by
    have h1 : ContDiff ℝ ∞ (fun t : Euc 1 => parabSheetF (WithLp.toLp 2 ![Real.sin (t 0), (0 : ℝ)])) :=
      parabSheetF_contDiff.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
        fin_cases k
        · exact Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
        · exact contDiff_const))
    exact hΦ_sm.comp_contMDiff h1.contMDiff fun t =>
      Metric.mem_thickening_iff.mpr ⟨parabSheetF (WithLp.toLp 2 ![Real.sin (t 0), (0 : ℝ)]),
        ⟨rfl, rfl, Real.abs_sin_le_one (t 0), Or.inl rfl⟩, by simpa using hρc0⟩
  have hcG_sm : ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ cG := by
    have h1 : ContDiff ℝ ∞ (fun t : Euc 1 => parabSheetG (WithLp.toLp 2 ![(0 : ℝ), Real.sin (t 0)])) :=
      parabSheetG_contDiff.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
        fin_cases k
        · exact contDiff_const
        · exact Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff))
    exact hΦ_sm.comp_contMDiff h1.contMDiff fun t =>
      Metric.mem_thickening_iff.mpr ⟨parabSheetG (WithLp.toLp 2 ![(0 : ℝ), Real.sin (t 0)]),
        ⟨rfl, rfl, Real.abs_sin_le_one (t 0), Or.inr rfl⟩, by simpa using hρc0⟩
  let K_c1 : Fin (C + 1) → Set (Euc 1) := Fin.snoc K_c K_arc
  let curve1 : Fin (C + 1) → Euc 1 → M := Fin.snoc curve cF
  let K_c2 : Fin (C + 2) → Set (Euc 1) := Fin.snoc K_c1 K_arc
  let curve2 : Fin (C + 2) → Euc 1 → M := Fin.snoc curve1 cG
  have hKc2_cpt : ∀ c : Fin (C + 2), IsCompact (K_c2 c) := fun c =>
    Fin.lastCases (by simpa [K_c2, Fin.snoc_last] using hKarc_cpt)
      (fun c1 => Fin.lastCases (by simpa [K_c2, K_c1, Fin.snoc_castSucc, Fin.snoc_last] using hKarc_cpt)
        (fun j => by simpa [K_c2, K_c1, Fin.snoc_castSucc] using hKc_cpt j) c1) c
  have hcurve2_sm : ∀ c : Fin (C + 2), ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve2 c) := fun c =>
    Fin.lastCases (by simpa [curve2, Fin.snoc_last] using hcG_sm)
      (fun c1 => Fin.lastCases (by simpa [curve2, curve1, Fin.snoc_castSucc, Fin.snoc_last] using hcF_sm)
        (fun j => by simpa [curve2, curve1, Fin.snoc_castSucc] using hcurve_sm j) c1) c
  -- Uniform positive distance between compact `D_sm '' {r₁ ≤ ‖u‖ ≤ 1}` and compact `Φ_col '' parabLensBdry4D`!
  let A_col1 : Set (Euc 2) := {u : Euc 2 | r₁ ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
  have hAcol1_cpt : IsCompact A_col1 := (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (fun u hu => mem_closedBall_zero_iff.mpr hu.2)
  have hBdry_cpt : IsCompact (Φ_col '' parabLensBdry4D) :=
    isCompact_parabLensBdry4D.image_of_continuousOn
      (hΦ_sm.continuousOn.mono fun q hq => Metric.mem_thickening_iff.mpr ⟨q, hq, by simpa using hρc0⟩)
  have hAcol_disj_bdry : Disjoint (D_sm '' A_col1) (Φ_col '' parabLensBdry4D) := by
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨q, hq, hEq⟩
    rw [hDsm_eq_col u (by have h1 : r₁ ≤ ‖u‖ := hu.1; dsimp [r₁] at h1; linarith) (by linarith [hu.2])] at hEq
    have hmem_u : embL u ∈ Metric.thickening ρ_c parabLensBdry4D :=
      Metric.thickening_mono (by linarith) _
        (hembL_thick_unit u (by have h1 : r₁ ≤ ‖u‖ := hu.1; dsimp [r₁] at h1; linarith) hu.2)
    have hmem_q : q ∈ Metric.thickening ρ_c parabLensBdry4D :=
      Metric.mem_thickening_iff.mpr ⟨q, hq, by simpa using hρc0⟩
    have hemb_q : embL u = q := hΦ_inj hmem_u hmem_q hEq.symm
    have hint := lensInnerMap_mem_intLens hε0 (by linarith) (mem_closedBall_zero_iff.mpr hu.2)
    rcases hq.2.2.2 with hbot | htop
    · have h1 : embL u 1 = q 1 := congrArg (fun w : Euc4 => w 1) hemb_q
      have h2 : embL u 2 = q 2 := congrArg (fun w : Euc4 => w 2) hemb_q
      change lensInnerMap ε u 0 = q 1 at h1; change lensInnerMap ε u 1 = q 2 at h2
      rw [← h1] at hbot; linarith [hint.2.1]
    · have h1 : embL u 1 = q 1 := congrArg (fun w : Euc4 => w 1) hemb_q
      have h2 : embL u 2 = q 2 := congrArg (fun w : Euc4 => w 2) hemb_q
      change lensInnerMap ε u 0 = q 1 at h1; change lensInnerMap ε u 1 = q 2 at h2
      rw [← h1] at htop; linarith [hint.2.2]
  obtain ⟨ε_bdry, hεbdry_pos, hεbdry_sub⟩ :=
    (hAcol1_cpt.image_of_continuousOn (hDsm_sm.continuousOn.mono fun u hu => hD2V (mem_closedBall_zero_iff.mpr hu.2))).exists_thickening_subset_open
      hBdry_cpt.isClosed.isOpen_compl (Set.subset_compl_iff_disjoint_right.mpr hAcol_disj_bdry)
  -- Invoke `exists_rel_generic_immersion_2_4` with `C^0` margin `ε_bdry`!
  obtain ⟨g, hg_sm, hg_fix, hg_cl, hg_disjK, hg_small, hg_imm, hg_self, hg_fin, hg_dp_open,
    hg_surf, hg_pts, hg_curve2⟩ :=
    exists_rel_generic_immersion_2_4 hr hK_fill hr₁_pos hr₁₂ hr₂_lt1 hV_open hD2V hDsm_sm
      hDsm_disjK hDsm_small hDsm_col_imm hDsm_col_inj hsurf_sm hP_fin hKc2_cpt hcurve2_sm hεbdry_pos
  let V' : Set (Euc 2) := V ∩ Metric.ball (0 : Euc 2) (1 + δ_ext / 2)
  have hV'_open : IsOpen V' := hV_open.inter Metric.isOpen_ball
  have hD2V' : Metric.closedBall (0 : Euc 2) 1 ⊆ V' := fun u hu =>
    ⟨hD2V hu, Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith [mem_closedBall_zero_iff.mp hu])⟩
  have hg_disj_all : Disjoint (g '' Metric.closedBall (0 : Euc 2) 1) (K_fill ∪ Φ_col '' parabLensBdry4D) := by
    rw [Set.disjoint_union_right]
    refine ⟨hg_disjK, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨q, hq, hEq⟩
    by_cases hu1 : ‖u‖ ≤ r₁
    · have hq1_le : |q 1| ≤ 1 := hq.2.2.1
      let θ : ℝ := Real.arcsin (q 1)
      have hθ_mem : (WithLp.toLp 2 ![θ] : Euc 1) ∈ K_arc := by
        change θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)
        exact ⟨Real.neg_pi_div_two_le_arcsin (q 1), Real.arcsin_le_pi_div_two (q 1)⟩
      have hsin_θ : Real.sin θ = q 1 := Real.sin_arcsin (abs_le.mp hq1_le).1 (abs_le.mp hq1_le).2
      rcases hq.2.2.2 with hbot | htop
      · have hq_eq : q = parabSheetF (WithLp.toLp 2 ![Real.sin θ, (0 : ℝ)]) := by
          ext i; fin_cases i <;> simp [parabSheetF, hq.1, hq.2.1, hsin_θ, hbot]
        have hcF_eq : curve2 (Fin.last C).castSucc (WithLp.toLp 2 ![θ]) = Φ_col q := by
          simp only [curve2, curve1, Fin.snoc_castSucc, Fin.snoc_last]; rw [hq_eq]; rfl
        exact hg_curve2 (Fin.last C).castSucc u (mem_closedBall_zero_iff.mpr hu1) (WithLp.toLp 2 ![θ])
          (by simpa [K_c2, K_c1, Fin.snoc_castSucc, Fin.snoc_last] using hθ_mem) (hEq.symm.trans hcF_eq.symm)
      · have hq_eq : q = parabSheetG (WithLp.toLp 2 ![(0 : ℝ), Real.sin θ]) := by
          ext i; fin_cases i <;> simp [parabSheetG, hq.1, hq.2.1, hsin_θ, htop]
        have hcG_eq : curve2 (Fin.last (C + 1)) (WithLp.toLp 2 ![θ]) = Φ_col q := by
          simp only [curve2, Fin.snoc_last]; rw [hq_eq]; rfl
        exact hg_curve2 (Fin.last (C + 1)) u (mem_closedBall_zero_iff.mpr hu1) (WithLp.toLp 2 ![θ])
          (by simpa [K_c2, Fin.snoc_last] using hθ_mem) (hEq.symm.trans hcG_eq.symm)
    · have huA : u ∈ A_col1 := ⟨(not_le.mp hu1).le, mem_closedBall_zero_iff.mp hu⟩
      have hmem_th : g u ∈ Metric.thickening ε_bdry (D_sm '' A_col1) :=
        Metric.mem_thickening_iff.mpr ⟨D_sm u, ⟨u, huA, rfl⟩, hg_cl u hu⟩
      exact hεbdry_sub hmem_th ⟨q, hq, hEq⟩
  refine ⟨g, V', hV'_open, hD2V', hg_sm.mono Set.inter_subset_left, ?_, hg_disj_all, hg_small,
    hg_imm, hg_self, hg_fin, hg_dp_open, hg_surf, hg_pts, ?_⟩
  · intro u hu hu_ge
    rw [hg_fix u hu_ge]
    exact hDsm_eq_col u (by linarith) (mem_ball_zero_iff.mp hu.2).le
  · intro c x hx t ht
    simpa [K_c2, K_c1, curve2, curve1, Fin.snoc_castSucc] using
      hg_curve2 c.castSucc.castSucc x hx t (by simpa [K_c2, K_c1, Fin.snoc_castSucc] using ht)

/-- Shrinks an open domain `V ⊇ closedBall 0 1` of a `C^∞` map `g : Euc 2 → M` that is an immersion
on `closedBall 0 1` to an open neighborhood `U_imm ⊆ V` of `closedBall 0 1` where `g` is an immersion
EVERYWHERE on `U_imm`. -/
private lemma exists_open_immersion_nhd_2_4
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {V : Set (Euc 2)} (hV : IsOpen V) (hD2V : Metric.closedBall (0 : Euc 2) 1 ⊆ V)
    {g : Euc 2 → M} (hg : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g V)
    (himm : ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldImmersionAt 2 4 g x) :
    ∃ U_imm : Set (Euc 2), IsOpen U_imm ∧ Metric.closedBall (0 : Euc 2) 1 ⊆ U_imm ∧ U_imm ⊆ V ∧
      ∀ x ∈ U_imm, IsManifoldImmersionAt 2 4 g x := by
  classical
  have hloc : ∀ a ∈ Metric.closedBall (0 : Euc 2) 1, ∃ r : ℝ, 0 < r ∧
      Metric.ball a r ⊆ V ∧ ∀ x ∈ Metric.ball a r, IsManifoldImmersionAt 2 4 g x := by
    intro a ha
    let ea := chartAt Euc4 (g a)
    have hea : ea ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas (g a)
    have hopen : IsOpen (V ∩ g ⁻¹' ea.source) := hg.continuousOn.isOpen_inter_preimage hV ea.open_source
    obtain ⟨ra, hra, hra_sub⟩ := Metric.isOpen_iff.mp hopen a ⟨hD2V ha, mem_chart_source Euc4 (g a)⟩
    have hcd : ContDiffOn ℝ ∞ (ea ∘ g) (Metric.ball a ra) :=
      contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas hea).comp
        (hg.mono fun z hz => (hra_sub hz).1) fun z hz => (hra_sub hz).2)
    let L := fderiv ℝ (ea ∘ g) a
    have hL_inj : Function.Injective L := himm a ha
    have hS_ne : (Metric.sphere (0 : Euc 2) 1).Nonempty :=
      ⟨EuclideanSpace.single (0 : Fin 2) 1, by simp [PiLp.norm_single]⟩
    obtain ⟨u₀, hu₀S, hu₀_min⟩ := (isCompact_sphere (0 : Euc 2) 1).exists_isMinOn hS_ne
      (continuous_norm.comp L.continuous).continuousOn
    have hm_pos : 0 < ‖L u₀‖ := norm_pos_iff.mpr fun h0 => by
      have hu0 := (injective_iff_map_eq_zero _).mp hL_inj u₀ h0
      have h1 : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀S; rw [hu0, norm_zero] at h1; norm_num at h1
    have hL_lb : ∀ u : Euc 2, ‖L u₀‖ * ‖u‖ ≤ ‖L u‖ := fun u => by
      by_cases hu : u = 0
      · subst hu; simp
      · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
        have h1 : ‖L u₀‖ ≤ ‖L (‖u‖⁻¹ • u)‖ := hu₀_min (show ‖u‖⁻¹ • u ∈ Metric.sphere (0 : Euc 2) 1 by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne'])
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_eq_div, le_div_iff₀ hpos] at h1; exact h1
    have hfd_cont := hcd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)
    have hopen_fd : IsOpen (Metric.ball a ra ∩ {z : Euc 2 | ‖fderiv ℝ (ea ∘ g) z - L‖ < ‖L u₀‖ / 2}) :=
      (continuous_norm.comp_continuousOn (hfd_cont.sub (continuousOn_const (c := L)))).isOpen_inter_preimage
        Metric.isOpen_ball (isOpen_Iio (a := ‖L u₀‖ / 2))
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_fd a ⟨Metric.mem_ball_self hra, by
      show ‖fderiv ℝ (ea ∘ g) a - L‖ < ‖L u₀‖ / 2; rw [sub_self, norm_zero]; positivity⟩
    refine ⟨r, hr_pos, fun z hz => (hra_sub (hr_sub hz).1).1, fun x hx => ?_⟩
    refine (isManifoldImmersionAt_iff_chart (hg.contMDiffAt (hV.mem_nhds (hra_sub (hr_sub hx).1).1))
      hea (hra_sub (hr_sub hx).1).2).mpr ?_
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hbd : ‖(fderiv ℝ (ea ∘ g) x - L) u‖ ≤ ‖fderiv ℝ (ea ∘ g) x - L‖ * ‖u‖ :=
      ContinuousLinearMap.le_opNorm _ u
    have hdiff : (fderiv ℝ (ea ∘ g) x - L) u = -L u := by simp [hu]
    rw [hdiff, norm_neg] at hbd
    have hlt : ‖fderiv ℝ (ea ∘ g) x - L‖ < ‖L u₀‖ / 2 := (hr_sub hx).2
    exact norm_eq_zero.mp (by nlinarith only [hbd, hlt, hL_lb u, hm_pos, norm_nonneg u])
  let U_imm : Set (Euc 2) := ⋃ (a : Euc 2) (ha : a ∈ Metric.closedBall (0 : Euc 2) 1), Metric.ball a (hloc a ha).choose
  refine ⟨U_imm, isOpen_iUnion fun a => isOpen_iUnion fun ha => Metric.isOpen_ball,
    fun a ha => mem_iUnion₂.mpr ⟨a, ha, Metric.mem_ball_self (hloc a ha).choose_spec.1⟩,
    fun x hx => ?_, fun x hx => ?_⟩
  · rcases mem_iUnion₂.mp hx with ⟨a, ha, hxa⟩; exact (hloc a ha).choose_spec.2.1 hxa
  · rcases mem_iUnion₂.mp hx with ⟨a, ha, hxa⟩; exact (hloc a ha).choose_spec.2.2 x hxa

/-- **FTC Winding Cancellation Lemma (`exists_zero_winding_angle_after_top_twist`)**:
Given ANY `C^∞` angle lift `α : ℝ → ℝ` with integer winding `k : ℤ` (`α (t + 2π) = α t + k * 2π`)
and scale `R > 1/2`, shifts `α` by the top-half multi-boundary-twist angle `multiBdyTwistAngle k (R cos t)`
(active ONLY on `sin t > 0`), producing a globally `C^∞` **`2π`-periodic** angle `α_tw : ℝ → ℝ`
matching `α t + multiBdyTwistAngle k (R cos t)` (mod `2π`) on `sin t > 0` and `α t` (mod `2π`) on `sin t ≤ 0`! -/
private lemma exists_zero_winding_angle_after_top_twist (k : ℤ) {R : ℝ} (hR : 1 / 2 < R)
    {α : ℝ → ℝ} (hα_sm : ContDiff ℝ ∞ α) (hα_per : ∀ t, α (t + 2 * Real.pi) = α t + (k : ℝ) * (2 * Real.pi)) :
    ∃ α_tw : ℝ → ℝ,
      ContDiff ℝ ∞ α_tw ∧
      (∀ t, α_tw (t + 2 * Real.pi) = α_tw t) ∧
      (∀ t, 0 < Real.sin t →
        Real.cos (α_tw t) = Real.cos (α t + multiBdyTwistAngle k (R * Real.cos t)) ∧
        Real.sin (α_tw t) = Real.sin (α t + multiBdyTwistAngle k (R * Real.cos t))) ∧
      (∀ t, Real.sin t ≤ 0 →
        Real.cos (α_tw t) = Real.cos (α t) ∧
        Real.sin (α_tw t) = Real.sin (α t)) := by
  let f_ang : ℝ → ℝ := fun t => multiBdyTwistAngle k (R * Real.cos t)
  have hf_sm : ContDiff ℝ ∞ f_ang :=
    (multiBdyTwistAngle_contDiff k).comp (contDiff_const.mul Real.contDiff_cos)
  have hf_per : ∀ t, f_ang (t + 2 * Real.pi) = f_ang t := fun t => by
    dsimp only [f_ang]; rw [Real.cos_add_two_pi]
  have hf_deriv_zero_far : ∀ t : ℝ, (1 / 4 : ℝ) < |R * Real.cos t| → deriv f_ang t = 0 := fun t ht => by
    rcases lt_or_gt_of_ne (abs_pos.mp (lt_trans (by norm_num) ht)) with hneg | hpos
    · have hlt : R * Real.cos t < -(1 / 4 : ℝ) := by rw [abs_of_neg hneg] at ht; linarith
      have hU : IsOpen {τ : ℝ | R * Real.cos τ < -(1 / 4 : ℝ)} :=
        isOpen_lt (continuous_const.mul Real.continuous_cos) continuous_const
      have hev : f_ang =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hU.mem_nhds hlt) fun τ hτ => multiBdyTwistAngle_zero_left k hτ.le
      rw [hev.deriv_eq, deriv_const]
    · have hgt : (1 / 4 : ℝ) < R * Real.cos t := by rw [abs_of_pos hpos] at ht; linarith
      have hU : IsOpen {τ : ℝ | (1 / 4 : ℝ) < R * Real.cos τ} :=
        isOpen_lt continuous_const (continuous_const.mul Real.continuous_cos)
      have hev : f_ang =ᶠ[𝓝 t] fun _ => (k : ℝ) * (2 * Real.pi) :=
        Filter.eventually_of_mem (hU.mem_nhds hgt) fun τ hτ => multiBdyTwistAngle_end_right k hτ.le
      rw [hev.deriv_eq, deriv_const]
  let dψ : ℝ → ℝ := fun t => if 0 < Real.sin t then deriv f_ang t else 0
  have hdψ_sm : ContDiff ℝ ∞ dψ := by
    rw [contDiff_iff_contDiffAt]; intro t
    by_cases hgt : 0 < Real.sin t
    · have hU : IsOpen {τ : ℝ | 0 < Real.sin τ} := isOpen_lt continuous_const Real.continuous_sin
      have hev : dψ =ᶠ[𝓝 t] deriv f_ang :=
        Filter.eventually_of_mem (hU.mem_nhds hgt) fun τ hτ => if_pos hτ
      have hfd : ContDiff ℝ ∞ (deriv f_ang) :=
        contDiffOn_univ.mp (hf_sm.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
      exact hfd.contDiffAt.congr_of_eventuallyEq hev
    · by_cases hlt : Real.sin t < 0
      · have hU : IsOpen {τ : ℝ | Real.sin τ < 0} := isOpen_lt Real.continuous_sin continuous_const
        have hev : dψ =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (hU.mem_nhds hlt) fun τ hτ => if_neg (not_lt.mpr hτ.le)
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · have hs0 : Real.sin t = 0 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        have hcs1 : |Real.cos t| = 1 := by
          have hsq : Real.cos t ^ 2 = 1 := by nlinarith [Real.cos_sq_add_sin_sq t, hs0]
          rw [← sq_abs] at hsq; nlinarith [abs_nonneg (Real.cos t)]
        have hfar : (1 / 4 : ℝ) < |R * Real.cos t| := by
          rw [abs_mul, abs_of_pos (by linarith : 0 < R), hcs1, mul_one]; linarith
        have hU : IsOpen {τ : ℝ | (1 / 4 : ℝ) < |R * Real.cos τ|} :=
          isOpen_lt continuous_const (continuous_const.mul Real.continuous_cos).abs
        have hev : dψ =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (hU.mem_nhds hfar) fun τ hτ => by
            dsimp only [dψ]; split_ifs
            · exact hf_deriv_zero_far τ hτ
            · rfl
        exact contDiffAt_const.congr_of_eventuallyEq hev
  have hdψ_per : ∀ t, dψ (t + 2 * Real.pi) = dψ t := fun t => by
    have hdf_per : deriv f_ang (t + 2 * Real.pi) = deriv f_ang t := by
      have h1 := (hf_sm.differentiable (by simp) (t + 2 * Real.pi)).hasDerivAt.comp t
        ((hasDerivAt_id t).add_const (2 * Real.pi))
      rw [mul_one] at h1
      have hEq : (f_ang ∘ fun x => id x + 2 * Real.pi) = f_ang := funext hf_per
      rw [hEq] at h1
      exact h1.unique (hf_sm.differentiable (by simp) t).hasDerivAt
    dsimp only [dψ]; rw [Real.sin_add_two_pi, hdf_per]
  let ψ : ℝ → ℝ := fun t => ∫ τ in (0 : ℝ)..t, dψ τ
  have hψ_hd : ∀ t, HasDerivAt ψ (dψ t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hdψ_sm.continuous.intervalIntegrable 0 t)
      (hdψ_sm.continuous.stronglyMeasurableAtFilter _ _) hdψ_sm.continuous.continuousAt
  have hψ_sm : ContDiff ℝ ∞ ψ := by
    rw [contDiff_infty]; intro n
    cases n with
    | zero =>
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun t => (hψ_hd t).continuousAt
    | succ m =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun t => (hψ_hd t).differentiableAt, by simp, ?_⟩
      have hEq : deriv ψ = dψ := funext fun t => (hψ_hd t).deriv
      rw [hEq]; exact hdψ_sm.of_le (WithTop.coe_le_coe.mpr le_top)
  -- Evaluate `ψ` on `[0, π]` and `[π, 2π]`!
  have hψ_top : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, ψ t = f_ang t - (k : ℝ) * (2 * Real.pi) := fun t ht => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := f_ang) (f' := deriv f_ang) (a := 0) (b := t)
      (fun τ _ => (hf_sm.differentiable (by simp) τ).hasDerivAt)
      ((hf_sm.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv le_rfl |>.intervalIntegrable 0 t)
    have hcongr : ∫ τ in (0 : ℝ)..t, dψ τ = ∫ τ in (0 : ℝ)..t, deriv f_ang τ := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [Set.uIcc_of_le ht.1] at hτ
      by_cases hgt : 0 < Real.sin τ
      · dsimp only [dψ]; exact if_pos hgt
      · dsimp only [dψ]; rw [if_neg hgt]
        have hsin0 : Real.sin τ = 0 := le_antisymm (not_lt.mp hgt) (Real.sin_nonneg_of_mem_Icc ⟨hτ.1, hτ.2.trans ht.2⟩)
        have hcs1 : |Real.cos τ| = 1 := by
          have hsq : Real.cos τ ^ 2 = 1 := by nlinarith [Real.cos_sq_add_sin_sq τ, hsin0]
          rw [← sq_abs] at hsq; nlinarith [abs_nonneg (Real.cos τ)]
        have hfar : (1 / 4 : ℝ) < |R * Real.cos τ| := by
          rw [abs_mul, abs_of_pos (by linarith : 0 < R), hcs1, mul_one]; linarith
        exact (hf_deriv_zero_far τ hfar).symm
    have hf0 : f_ang 0 = (k : ℝ) * (2 * Real.pi) := by
      dsimp only [f_ang]; rw [Real.cos_zero, mul_one]
      exact multiBdyTwistAngle_end_right k (by linarith)
    dsimp only [ψ]; rw [hcongr, hftc, hf0]
  have hψ_bot : ∀ t ∈ Set.Icc Real.pi (2 * Real.pi), ψ t = -((k : ℝ) * (2 * Real.pi)) := fun t ht => by
    have hsplit : ψ t = ψ Real.pi + ∫ τ in Real.pi..t, dψ τ := by
      dsimp only [ψ]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hdψ_sm.continuous.intervalIntegrable 0 Real.pi)
        (hdψ_sm.continuous.intervalIntegrable Real.pi t)).symm
    have hpi : ψ Real.pi = -((k : ℝ) * (2 * Real.pi)) := by
      rw [hψ_top Real.pi ⟨Real.pi_pos.le, le_rfl⟩]
      have hfpi : f_ang Real.pi = 0 := by
        dsimp only [f_ang]; rw [Real.cos_pi, mul_neg_one]
        exact multiBdyTwistAngle_zero_left k (by linarith)
      rw [hfpi]; ring
    have hzero : ∫ τ in Real.pi..t, dψ τ = 0 := by
      have hcongr : ∫ τ in Real.pi..t, dψ τ = ∫ _ in Real.pi..t, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun τ hτ => ?_
        rw [Set.uIcc_of_le ht.1] at hτ
        have hle0 : Real.sin τ ≤ 0 := by
          have hsub : τ - Real.pi ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith [hτ.1], by linarith [hτ.2, ht.2]⟩
          have hnn := Real.sin_nonneg_of_mem_Icc hsub
          have hsin : Real.sin τ = -Real.sin (τ - Real.pi) := by rw [Real.sin_sub_pi]; ring
          linarith
        dsimp only [dψ]; exact if_neg (not_lt.mpr hle0)
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hsplit, hpi, hzero, add_zero]
  have hψ_per : ∀ t, ψ (t + 2 * Real.pi) = ψ t - (k : ℝ) * (2 * Real.pi) := fun t => by
    let δf : ℝ → ℝ := fun τ => ψ (τ + 2 * Real.pi) - ψ τ
    have hδ_hd : ∀ τ, HasDerivAt δf 0 τ := fun τ => by
      have h1 := (hψ_hd (τ + 2 * Real.pi)).comp τ ((hasDerivAt_id τ).add_const (2 * Real.pi))
      rw [mul_one] at h1
      have h2 := h1.fun_sub (hψ_hd τ)
      rw [hdψ_per τ, sub_self] at h2; exact h2
    have hconst := is_const_of_deriv_eq_zero (fun τ => (hδ_hd τ).differentiableAt) (fun τ => (hδ_hd τ).deriv) t 0
    have h0 : δf 0 = -((k : ℝ) * (2 * Real.pi)) := by
      dsimp only [δf, ψ]; rw [zero_add, intervalIntegral.integral_same, sub_zero]
      exact hψ_bot (2 * Real.pi) ⟨by linarith [Real.pi_pos], le_rfl⟩
    change ψ (t + 2 * Real.pi) - ψ t = δf 0 at hconst; rw [h0] at hconst; linarith
  let α_tw : ℝ → ℝ := fun t => α t + ψ t
  have hαtw_per : ∀ t, α_tw (t + 2 * Real.pi) = α_tw t := fun t => by
    dsimp only [α_tw]; rw [hα_per t, hψ_per t]; ring
  have hshift_int : ∀ (n : ℤ) (t : ℝ), α_tw (t + (n : ℝ) * (2 * Real.pi)) = α_tw t := fun n => by
    induction n using Int.induction_on with
    | zero => intro t; simp
    | succ m ih =>
      intro t
      have : t + (((m : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) = (t + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      rw [this, hαtw_per]; exact ih t
    | pred m ih =>
      intro t
      have : (t + (((-(m : ℤ)) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
          t + ((-(m : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [← hαtw_per, this]; exact ih t
  have hα_shift_int : ∀ (n : ℤ) (t : ℝ),
      Real.cos (α (t + (n : ℝ) * (2 * Real.pi))) = Real.cos (α t) ∧
      Real.sin (α (t + (n : ℝ) * (2 * Real.pi))) = Real.sin (α t) := fun n => by
    induction n using Int.induction_on with
    | zero => intro t; simp
    | succ m ih =>
      intro t
      have h1 : t + (((m : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) = (t + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      rw [h1, hα_per, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
      exact ih t
    | pred m ih =>
      intro t
      have h1 : (t + (((-(m : ℤ)) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
          t + ((-(m : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      have h2 := hα_per (t + (((-(m : ℤ)) - 1 : ℤ) : ℝ) * (2 * Real.pi))
      rw [h1] at h2
      have h3 : α (t + (((-(m : ℤ)) - 1 : ℤ) : ℝ) * (2 * Real.pi)) =
          α (t + ((-(m : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [h2]; push_cast; ring
      rw [h3, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
      exact ih t
  -- Reduce any `t : ℝ` to `t₀ ∈ [0, 2π)` via `n = ⌊t / (2π)⌋`!
  refine ⟨α_tw, hα_sm.add hψ_sm, hαtw_per, ?_, ?_⟩
  · intro t ht
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let n : ℤ := Int.floor (t / (2 * Real.pi))
    let t₀ : ℝ := t - (n : ℝ) * (2 * Real.pi)
    have ht_eq : t = t₀ + (n : ℝ) * (2 * Real.pi) := by dsimp [t₀]; ring
    have ht₀_0 : 0 ≤ t₀ := by
      have := Int.floor_le (t / (2 * Real.pi)); dsimp [t₀, n]; rw [le_div_iff₀ h2pi] at this; linarith
    have ht₀_lt : t₀ < 2 * Real.pi := by
      have := Int.lt_floor_add_one (t / (2 * Real.pi)); dsimp [t₀, n]; rw [div_lt_iff₀ h2pi] at this; linarith
    have ht₀_sin : 0 < Real.sin t₀ := by
      rw [ht_eq, Real.sin_add_int_mul_two_pi] at ht; exact ht
    have ht₀_le_pi : t₀ ≤ Real.pi := by
      by_contra hgt; push Not at hgt
      have hnn := Real.sin_nonneg_of_mem_Icc (show t₀ - Real.pi ∈ Set.Icc (0 : ℝ) Real.pi from ⟨by linarith, by linarith⟩)
      have hsin : Real.sin t₀ = -Real.sin (t₀ - Real.pi) := by rw [Real.sin_sub_pi]; ring
      linarith
    have hψ_t0 : ψ t₀ = f_ang t₀ - (k : ℝ) * (2 * Real.pi) := hψ_top t₀ ⟨ht₀_0, ht₀_le_pi⟩
    have hcos_t : Real.cos t = Real.cos t₀ := by rw [ht_eq, Real.cos_add_int_mul_two_pi]
    have hα_cs := hα_shift_int n t₀
    rw [← ht_eq] at hα_cs
    have hαtw_eq : α_tw t = α_tw t₀ := by rw [ht_eq, hshift_int]
    rw [hαtw_eq, hcos_t]
    have hEq_ang : α_tw t₀ = α t₀ + f_ang t₀ + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
      dsimp only [α_tw]; rw [hψ_t0]; push_cast; ring
    rw [hEq_ang, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    rw [Real.cos_add, Real.cos_add, Real.sin_add, Real.sin_add, hα_cs.1, hα_cs.2]; exact ⟨rfl, rfl⟩
  · intro t ht
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let n : ℤ := Int.floor (t / (2 * Real.pi))
    let t₀ : ℝ := t - (n : ℝ) * (2 * Real.pi)
    have ht_eq : t = t₀ + (n : ℝ) * (2 * Real.pi) := by dsimp [t₀]; ring
    have ht₀_0 : 0 ≤ t₀ := by
      have := Int.floor_le (t / (2 * Real.pi)); dsimp [t₀, n]; rw [le_div_iff₀ h2pi] at this; linarith
    have ht₀_lt : t₀ < 2 * Real.pi := by
      have := Int.lt_floor_add_one (t / (2 * Real.pi)); dsimp [t₀, n]; rw [div_lt_iff₀ h2pi] at this; linarith
    have ht₀_sin : Real.sin t₀ ≤ 0 := by
      rw [ht_eq, Real.sin_add_int_mul_two_pi] at ht; exact ht
    have hα_cs := hα_shift_int n t₀
    rw [← ht_eq] at hα_cs
    have hαtw_eq : α_tw t = α_tw t₀ := by rw [ht_eq, hshift_int]
    rw [hαtw_eq]
    by_cases ht0 : t₀ = 0
    · have hψ0 : ψ t₀ = 0 := by rw [ht0]; exact intervalIntegral.integral_same
      dsimp only [α_tw]; rw [hψ0, add_zero, hα_cs.1, hα_cs.2]; exact ⟨rfl, rfl⟩
    · have ht₀_ge_pi : Real.pi ≤ t₀ := by
        by_contra hlt; push Not at hlt
        have := Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne ht₀_0 (Ne.symm ht0)) hlt; linarith
      have hψ_t0 : ψ t₀ = ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hψ_bot t₀ ⟨ht₀_ge_pi, ht₀_lt.le⟩]; push_cast; ring
      dsimp only [α_tw]; rw [hψ_t0, Real.cos_add_int_mul_two_pi,
        Real.sin_add_int_mul_two_pi, hα_cs.1, hα_cs.2]; exact ⟨rfl, rfl⟩

/-- Differential of a convex blend `z ↦ (1 - χ u) • H₂ z + χ u • H_flat z` at `v = 0`
where `H₂ (u, 0) = H_flat (u, 0) = embL u` (so `∇χ` drops out identically!). -/
private lemma fderiv_convex_blend_at_core
    {H₂ H_flat : Euc4 → Euc4} {χ : Euc4 → ℝ} {z₀ : Euc4}
    (hH₂ : DifferentiableAt ℝ H₂ z₀) (hHf : DifferentiableAt ℝ H_flat z₀)
    (hχ : DifferentiableAt ℝ χ z₀) (hEq : H₂ z₀ = H_flat z₀) :
    fderiv ℝ (fun z => (1 - χ z) • H₂ z + χ z • H_flat z) z₀ =
      (1 - χ z₀) • fderiv ℝ H₂ z₀ + χ z₀ • fderiv ℝ H_flat z₀ := by
  have h1 : HasFDerivAt (fun z => (1 - χ z) • H₂ z)
      ((1 - χ z₀) • fderiv ℝ H₂ z₀ + (-(fderiv ℝ χ z₀)).smulRight (H₂ z₀)) z₀ := by
    have h1' := ((hasFDerivAt_const (1 : ℝ) z₀).fun_sub hχ.hasFDerivAt).smul hH₂.hasFDerivAt
    rw [zero_sub] at h1'
    exact h1'
  have h2 : HasFDerivAt (fun z => χ z • H_flat z)
      (χ z₀ • fderiv ℝ H_flat z₀ + (fderiv ℝ χ z₀).smulRight (H_flat z₀)) z₀ :=
    hχ.hasFDerivAt.smul hHf.hasFDerivAt
  have hsum := h1.fun_add h2
  rw [hsum.fderiv]
  apply ContinuousLinearMap.ext; intro v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.neg_apply, hEq]
  module

set_option maxHeartbeats 1200000 in
/-- **Step 4.2a (`exists_unwound_framing_and_band_4d`)**:
Constructs the globally `C^∞` unwound tubular framing `E₂`, collar lift `H₂ = rotNormalMap (-m) ∘ Φ_inv ∘ E₂`,
integer winding `m : ℤ`, and positive-determinant convex-blend band `[r₀ - δ_b, r₀ + δ_b]`. -/
private lemma exists_unwound_framing_and_band_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) {δ_1 : ControlRadius}
    {K_fill : Set M} (hK_fill : IsClosed K_fill)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ min (ρ_c / 64) (1 / 32))
    {V : Set (Euc 2)} (hV : IsOpen V) (hD2V : Metric.closedBall (0 : Euc 2) 1 ⊆ V)
    {g : Euc 2 → M} (hg_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g V)
    (hg_col : ∀ u ∈ V, 1 - ε ^ 2 / 8 ≤ ‖u‖ →
      g u = Φ_col (WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε u 0, lensInnerMap ε u 1, 0]))
    (hg_disj : Disjoint (g '' Metric.closedBall (0 : Euc 2) 1) (K_fill ∪ Φ_col '' parabLensBdry4D))
    (hg_small : HasControlDiameter r δ_1 (g '' Metric.closedBall (0 : Euc 2) 1))
    (hg_imm : ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldImmersionAt 2 4 g x) :
    let r₀ : ℝ := 1 - ε ^ 2 / 32
    ∃ (m : ℤ) (r_u_pad δ_b : ℝ) (E₂ : Euc4 → M) (H₂ : Euc4 → Euc4),
      0 < r_u_pad ∧ r_u_pad ≤ ε ^ 2 / 256 ∧
      0 < δ_b ∧ δ_b < ε ^ 2 / 128 ∧ δ_b < r_u_pad / 4 ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E₂ ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) 1, E₂ (euc2ProdToEuc4 (u, 0)) = g u) ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        Function.Bijective (fderiv ℝ (chartAt Euc4 (E₂ z) ∘ E₂) z)) ∧
      ContDiffOn ℝ ∞ H₂ {z : Euc4 | 1 - ε ^ 2 / 16 - r_u_pad < ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ < 1 - ε ^ 2 / 64 + r_u_pad ∧ ‖(euc4ToEuc2Prod z).2‖ < 1} ∧
      (∀ z : Euc4, 1 - ε ^ 2 / 16 - r_u_pad < ‖(euc4ToEuc2Prod z).1‖ →
        ‖(euc4ToEuc2Prod z).1‖ < 1 - ε ^ 2 / 64 + r_u_pad → ‖(euc4ToEuc2Prod z).2‖ < 1 →
        Φ_col (rotNormalMap m (H₂ z)) = E₂ z) ∧
      (∀ u : Euc 2, 1 - ε ^ 2 / 16 - r_u_pad < ‖u‖ → ‖u‖ < 1 - ε ^ 2 / 64 + r_u_pad →
        H₂ (euc2ProdToEuc4 (u, 0)) = WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε u 0, lensInnerMap ε u 1, 0]) ∧
      (∀ u : Euc 2, r₀ - δ_b ≤ ‖u‖ → ‖u‖ ≤ r₀ + δ_b → ∀ χ ∈ Set.Icc (0 : ℝ) 1,
        let L := fderiv ℝ H₂ (euc2ProdToEuc4 (u, 0))
        0 < ((1 - χ) * L (EuclideanSpace.single 2 1) 0 + χ) *
            ((1 - χ) * L (EuclideanSpace.single 3 1) 3 + χ) -
          ((1 - χ) * L (EuclideanSpace.single 3 1) 0) *
            ((1 - χ) * L (EuclideanSpace.single 2 1) 3)) := by
  classical
  have hε_rho : ε ≤ ρ_c / 64 := hε_le.trans (min_le_left _ _)
  have hε_32 : ε ≤ 1 / 32 := hε_le.trans (min_le_right _ _)
  have hε1 : ε < 1 / 8 := by linarith
  have hε_sq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hε_sq_small : ε ^ 2 < 1 / 100 := by nlinarith
  let r₀ : ℝ := 1 - ε ^ 2 / 32
  have hr0_gt : 3 / 4 < r₀ := by dsimp [r₀]; linarith
  have hr0_lt1 : r₀ < 1 := by dsimp [r₀]; linarith
  let embL : Euc 2 → Euc4 := fun u => WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε u 0, lensInnerMap ε u 1, 0]
  have hembL_dom : ∀ u : Euc 2, ‖u‖ ≤ 1 → u 0 ^ 2 < 1 + ε ^ 2 ∧ ((1 - ε) * u 0) ^ 2 < 1 := fun u hu => by
    have hu0 : |u 0| ≤ 1 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u (0 : Fin 2) : |u 0| ≤ ‖u‖).trans hu
    constructor
    · rw [← sq_abs (u 0)]; nlinarith [abs_nonneg (u 0), hε_sq_pos]
    · have h1 : |(1 - ε) * u 0| < 1 := by rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - ε)]; nlinarith
      rw [← sq_abs]; nlinarith [abs_nonneg ((1 - ε) * u 0)]
  have hembL_thick : ∀ u : Euc 2, 1 - ε ^ 2 ≤ ‖u‖ → ‖u‖ ≤ 1 →
      embL u ∈ Metric.thickening (ρ_c / 4) parabLensBdry4D := fun u hu1 hu2 => by
    have hp_lens : lensInnerMap ε u ∈ parabLens2D := by
      have h := lensInnerMap_mem_intLens hε0 (by linarith) (mem_closedBall_zero_iff.mpr hu2)
      exact ⟨h.1.le, h.2.1.le, h.2.2.le⟩
    have hout : lensInnerMap ε u ∉ lensInnerMap ε '' Metric.ball (0 : Euc 2) (1 - ε ^ 2) := by
      rintro ⟨v, hv, hEq⟩
      have hvu := lensInnerMap_injOn hε0 (by linarith) (hembL_dom v (by have := mem_ball_zero_iff.mp hv; linarith))
        (hembL_dom u hu2) hEq
      have : ‖u‖ < 1 - ε ^ 2 := by rw [← hvu]; exact mem_ball_zero_iff.mp hv
      linarith
    obtain ⟨q, hq, hpq⟩ := lensInnerMap_compl_close_bdry hε0 hε1 hp_lens hout
    refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0], ⟨rfl, rfl, hq.1, hq.2⟩, ?_⟩
    have hdist : dist (embL u) (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) = dist (lensInnerMap ε u) q := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsq : ‖embL u - WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]‖ ^ 2 = ‖lensInnerMap ε u - q‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]; simp [embL]
      nlinarith [norm_nonneg (embL u - WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]), norm_nonneg (lensInnerMap ε u - q)]
    rw [hdist]; linarith
  -- Step 1: Global tubular framing `E_raw : Euc4 → M` of `g` via `exists_manifold_tubular_framing_of_immersion_2_4`!
  obtain ⟨U_imm, hUimm_open, hD2Uimm, hUimm_V, hg_imm_U⟩ := exists_open_immersion_nhd_2_4 hV hD2V hg_sm hg_imm
  have hBdry_cpt : IsCompact (Φ_col '' parabLensBdry4D) :=
    isCompact_parabLensBdry4D.image_of_continuousOn
      (hΦ_sm.continuousOn.mono fun q hq => Metric.mem_thickening_iff.mpr ⟨q, hq, by simpa using hρc0⟩)
  have hObs_cl : IsClosed (K_fill ∪ Φ_col '' parabLensBdry4D) := hK_fill.union hBdry_cpt.isClosed
  obtain ⟨E_raw, hEraw_sm, hEraw_core, hEraw_compl, hEraw_small, hEraw_bij_e, _⟩ :=
    exists_manifold_tubular_framing_of_immersion_2_4 hr hUimm_open (hg_sm.mono hUimm_V) hg_imm_U hD2Uimm
      hObs_cl.isOpen_compl (Set.subset_compl_iff_disjoint_right.mpr hg_disj) hg_small
  -- Convert `hEraw_bij_e` (in some maximal atlas chart `e`) to `chartAt Euc4 (E_raw z)`!
  have hEraw_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_raw (handleToEuc4 p)) ∘ E_raw) (handleToEuc4 p)) := by
    intro p
    obtain ⟨e, he_max, hp_src, hbij_e⟩ := hEraw_bij_e p
    let c := chartAt Euc4 (E_raw (handleToEuc4 p))
    have hc_max : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
    have hp_c : E_raw (handleToEuc4 p) ∈ c.source := mem_chart_source Euc4 _
    have htr_cd : ContDiffAt ℝ ∞ (c ∘ e.symm) (e (E_raw (handleToEuc4 p))) := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (c ∘ e.symm) (e (E_raw (handleToEuc4 p))) :=
        ((contMDiffOn_of_mem_maximalAtlas hc_max).contMDiffAt
          (c.open_source.mem_nhds (by rwa [e.left_inv hp_src]))).comp _
          ((contMDiffOn_symm_of_mem_maximalAtlas he_max).contMDiffAt
            (e.open_target.mem_nhds (e.map_source hp_src)))
      exact contMDiffAt_iff_contDiffAt.mp hmd
    have hinv_cd : ContDiffAt ℝ ∞ (e ∘ c.symm) (c (E_raw (handleToEuc4 p))) := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ c.symm) (c (E_raw (handleToEuc4 p))) :=
        ((contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt
          (e.open_source.mem_nhds (by rwa [c.left_inv hp_c]))).comp _
          ((contMDiffOn_symm_of_mem_maximalAtlas hc_max).contMDiffAt
            (c.open_target.mem_nhds (c.map_source hp_c)))
      exact contMDiffAt_iff_contDiffAt.mp hmd
    have htr_bij : Function.Bijective (fderiv ℝ (c ∘ e.symm) (e (E_raw (handleToEuc4 p)))) := by
      have hcomp_ev : ((e ∘ c.symm) ∘ (c ∘ e.symm)) =ᶠ[𝓝 (e (E_raw (handleToEuc4 p)))] id := by
        have hopen : IsOpen (e.target ∩ e.symm ⁻¹' c.source) :=
          (e.continuousOn_invFun).isOpen_inter_preimage e.open_target c.open_source
        filter_upwards [hopen.mem_nhds ⟨e.map_source hp_src, by
          change e.symm (e (E_raw (handleToEuc4 p))) ∈ c.source
          rwa [e.left_inv hp_src]⟩] with y hy
        change e (c.symm (c (e.symm y))) = y
        rw [c.left_inv hy.2, e.right_inv hy.1]
      have hce : (c ∘ e.symm) (e (E_raw (handleToEuc4 p))) = c (E_raw (handleToEuc4 p)) := by
        change c (e.symm (e (E_raw (handleToEuc4 p)))) = _; rw [e.left_inv hp_src]
      have hd1 := htr_cd.differentiableAt (by simp)
      have hd2 := hinv_cd.differentiableAt (by simp)
      rw [← hce] at hd2
      have hcomp := (hd2.hasFDerivAt.comp _ hd1.hasFDerivAt).fderiv
      rw [hcomp_ev.fderiv_eq, fderiv_id] at hcomp
      have hinj : Function.Injective (fderiv ℝ (c ∘ e.symm) (e (E_raw (handleToEuc4 p)))) := fun a b hab => by
        have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp.symm
        have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp.symm
        dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
        rw [← h1, hab, h2]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hev : (c ∘ E_raw) =ᶠ[𝓝 (handleToEuc4 p)] ((c ∘ e.symm) ∘ (e ∘ E_raw)) := by
      filter_upwards [(e.open_source.preimage hEraw_sm.continuous).mem_nhds hp_src] with z hz
      change c (E_raw z) = c (e.symm (e (E_raw z))); rw [e.left_inv hz]
    have hd_eE : DifferentiableAt ℝ (e ∘ E_raw) (handleToEuc4 p) := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ E_raw) (handleToEuc4 p) :=
        ((contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt (e.open_source.mem_nhds hp_src)).comp _
          hEraw_sm.contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
    have hcomp : fderiv ℝ ((c ∘ e.symm) ∘ (e ∘ E_raw)) (handleToEuc4 p) =
        (fderiv ℝ (c ∘ e.symm) (e (E_raw (handleToEuc4 p)))).comp (fderiv ℝ (e ∘ E_raw) (handleToEuc4 p)) :=
      ((htr_cd.differentiableAt (by simp)).hasFDerivAt.comp (handleToEuc4 p) hd_eE.hasFDerivAt).fderiv
    rw [hev.fderiv_eq, hcomp]
    exact htr_bij.comp hbij_e
  -- Step 2: Smooth inverse `Φ_inv` of `Φ_col` on `Φ_col '' Metric.thickening ρ_c parabLensBdry4D`, and normal scaling `η₁`!
  obtain ⟨Φ_inv, hΦim_open, hΦinv_sm, hΦinv_left, hΦinv_right, hΦinv_mem⟩ :=
    exists_smooth_inverse_of_injOn_immersion Metric.isOpen_thickening hΦ_sm hΦ_bij hΦ_inj
  -- Open neighborhood of the collar annulus `A_g := {1 - ε²/16 ≤ ‖u‖ ≤ 1 - ε²/64}` where `E_raw (u, v)` lands in `Φ_col '' thickening (ρ_c/2)`!
  let A_g : Set (Euc 2) := {u : Euc 2 | 1 - ε ^ 2 / 16 ≤ ‖u‖ ∧ ‖u‖ ≤ 1 - ε ^ 2 / 64}
  have hAg_cpt : IsCompact A_g := (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (fun u hu => mem_closedBall_zero_iff.mpr (by linarith [hu.2]))
  have hΦhalf_open : IsOpen (Φ_col '' Metric.thickening (ρ_c / 2) parabLensBdry4D) := by
    obtain ⟨_, ho, _, _, _, _⟩ := exists_smooth_inverse_of_injOn_immersion Metric.isOpen_thickening
      (hΦ_sm.mono (Metric.thickening_mono (by linarith : ρ_c / 2 ≤ ρ_c) parabLensBdry4D))
      (fun z hz => hΦ_bij z (Metric.thickening_mono (by linarith : ρ_c / 2 ≤ ρ_c) parabLensBdry4D hz))
      (hΦ_inj.mono (Metric.thickening_mono (by linarith : ρ_c / 2 ≤ ρ_c) parabLensBdry4D))
    exact ho
  have hAg_maps : E_raw '' (euc2ProdToEuc4 '' (A_g ×ˢ {(0 : Euc 2)})) ⊆
      Φ_col '' Metric.thickening (ρ_c / 2) parabLensBdry4D := by
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv0⟩, rfl⟩, rfl⟩
    have hv0' : v = 0 := Set.mem_singleton_iff.mp hv0
    subst hv0'
    have hu1 : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by linarith [hu.2])
    have hcore := hEraw_core ⟨u, hu1⟩
    change E_raw (euc2ProdToEuc4 (u, 0)) = g u at hcore
    rw [hcore, hg_col u (hD2V hu1) (by linarith [hu.1])]
    exact ⟨embL u, Metric.thickening_mono (by linarith) _
      (hembL_thick u (by linarith [hu.1]) (by linarith [hu.2])), rfl⟩
  have hAg0_cpt : IsCompact (euc2ProdToEuc4 '' (A_g ×ˢ {(0 : Euc 2)})) :=
    (hAg_cpt.prod isCompact_singleton).image euc2ProdToEuc4_contDiff.continuous
  obtain ⟨r_nb, hrnb_pos, hrnb_sub⟩ := hAg0_cpt.exists_thickening_subset_open
    (hΦhalf_open.preimage hEraw_sm.continuous) (fun z hz => hAg_maps ⟨z, hz, rfl⟩)
  let η₁ : ℝ := min (r_nb / 4) (1 / 2)
  have hη1_pos : 0 < η₁ := lt_min (by positivity) (by norm_num)
  have hη1_le : η₁ ≤ 1 / 2 := min_le_right _ _
  -- Step 3: Extract smooth `2×2` normal transition matrix `M(u)` of `H(u, v) = Φ_inv (E_raw (u, η₁ • v))`!
  let E_sc : ℝ → Euc4 → M := fun sgn_v z =>
    E_raw (WithLp.toLp 2 ![z 0, z 1, η₁ * z 2, sgn_v * η₁ * z 3])
  have hEsc_sm : ∀ sgn_v : ℝ, ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (E_sc sgn_v) := fun sgn_v => by
    have hz : ∀ j : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => z j) := fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
    have hlin : ContDiff ℝ ∞ (fun z : Euc4 => (WithLp.toLp 2 ![z 0, z 1, η₁ * z 2, sgn_v * η₁ * z 3] : Euc4)) :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k : Fin 4 => by
        fin_cases k
        · exact hz 0
        · exact hz 1
        · exact contDiff_const.mul (hz 2)
        · exact (contDiff_const : ContDiff ℝ ∞ (fun _ : Euc4 => sgn_v * η₁)).mul (hz 3))
    exact hEraw_sm.comp hlin.contMDiff
  -- Open neighborhood `U_H` of `A_g × {0}` on which `E_sc sgn_v z ∈ Φ_col '' thickening (ρ_c / 2)` for `|sgn_v| = 1`!
  let r_u_pad : ℝ := min (r_nb / 4) (ε ^ 2 / 256)
  have hrupad_pos : 0 < r_u_pad := lt_min (by positivity) (by positivity)
  let U_H : Set Euc4 :=
    {z : Euc4 | 1 - ε ^ 2 / 16 - r_u_pad < ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ < 1 - ε ^ 2 / 64 + r_u_pad ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}
  have hUH_open : IsOpen U_H :=
    (isOpen_lt continuous_const (continuous_fst.comp euc4ToEuc2Prod_contDiff.continuous).norm).inter
      ((isOpen_lt (continuous_fst.comp euc4ToEuc2Prod_contDiff.continuous).norm continuous_const).inter
        (isOpen_lt (continuous_snd.comp euc4ToEuc2Prod_contDiff.continuous).norm continuous_const))
  have hUH_maps : ∀ {sgn_v : ℝ}, |sgn_v| = 1 → ∀ z ∈ U_H,
      E_sc sgn_v z ∈ Φ_col '' Metric.thickening (ρ_c / 2) parabLensBdry4D := by
    intro sgn_v hsgn z hz
    -- Project `(euc4ToEuc2Prod z).1` radially onto `A_g`!
    let u := (euc4ToEuc2Prod z).1
    have hu_pos : 0 < ‖u‖ := by
      have : 0 < 1 - ε ^ 2 / 16 - r_u_pad := by
        have := min_le_right (r_nb / 4) (ε ^ 2 / 256); dsimp [r_u_pad]; linarith
      linarith [hz.1]
    let rad_cl : ℝ := min (max ‖u‖ (1 - ε ^ 2 / 16)) (1 - ε ^ 2 / 64)
    let u_cl : Euc 2 := (rad_cl / ‖u‖) • u
    have hucl_norm : ‖u_cl‖ = rad_cl := by
      have hrc_pos : 0 < rad_cl := lt_min (lt_of_lt_of_le (by linarith) (le_max_right _ _)) (by linarith)
      dsimp only [u_cl]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hrc_pos hu_pos), div_mul_cancel₀ _ hu_pos.ne']
    have hucl_Ag : u_cl ∈ A_g := by
      refine ⟨?_, ?_⟩
      · rw [hucl_norm]; exact le_min (le_max_right _ _) (by linarith)
      · rw [hucl_norm]; exact min_le_right _ _
    have hdu : ‖u - u_cl‖ < r_u_pad := by
      have hdiff : u - u_cl = (1 - rad_cl / ‖u‖) • u := by dsimp only [u_cl]; module
      have hEq : (1 - rad_cl / ‖u‖) * ‖u‖ = ‖u‖ - rad_cl := by field_simp [hu_pos.ne']
      have hnorm_eq : ‖u - u_cl‖ = |‖u‖ - rad_cl| := by
        rw [hdiff, norm_smul, Real.norm_eq_abs, ← abs_of_pos hu_pos, ← abs_mul, abs_of_pos hu_pos, hEq]
      rw [hnorm_eq, abs_lt]
      have hlo : 1 - ε ^ 2 / 16 - r_u_pad < ‖u‖ := hz.1
      have hhi : ‖u‖ < 1 - ε ^ 2 / 64 + r_u_pad := hz.2.1
      dsimp only [rad_cl]
      constructor
      · by_cases h1 : ‖u‖ ≤ 1 - ε ^ 2 / 16
        · rw [max_eq_right h1, min_eq_left (by linarith)]; linarith
        · push Not at h1; rw [max_eq_left h1.le]
          by_cases h2 : ‖u‖ ≤ 1 - ε ^ 2 / 64
          · rw [min_eq_left h2]; linarith
          · push Not at h2; rw [min_eq_right h2.le]; linarith
      · by_cases h1 : ‖u‖ ≤ 1 - ε ^ 2 / 16
        · rw [max_eq_right h1, min_eq_left (by linarith)]; linarith
        · push Not at h1; rw [max_eq_left h1.le]
          by_cases h2 : ‖u‖ ≤ 1 - ε ^ 2 / 64
          · rw [min_eq_left h2]; linarith
          · push Not at h2; rw [min_eq_right h2.le]; linarith
    let w_arg : Euc4 := WithLp.toLp 2 ![z 0, z 1, η₁ * z 2, sgn_v * η₁ * z 3]
    have hdist_w : dist w_arg (euc2ProdToEuc4 (u_cl, 0)) < r_nb := by
      rw [dist_eq_norm]
      have hsq : ‖w_arg - euc2ProdToEuc4 (u_cl, 0)‖ ^ 2 = ‖u - u_cl‖ ^ 2 + η₁ ^ 2 * ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        have hsgn2 : sgn_v ^ 2 = 1 := by rw [← sq_abs, hsgn]; norm_num
        simp only [PiLp.sub_apply, w_arg, euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc2, mkEuc4, u, WithLp.ofLp_toLp,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, sub_zero, Real.norm_eq_abs, sq_abs, PiLp.zero_apply]
        linear_combination (η₁ ^ 2 * z 3 ^ 2) * hsgn2
      have hv_lt : ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 1 := by nlinarith [hz.2.2, norm_nonneg (euc4ToEuc2Prod z).2]
      have hru_le : r_u_pad ≤ r_nb / 4 := min_le_left _ _
      have hη_le : η₁ ≤ r_nb / 4 := min_le_left _ _
      have hsq_lt : ‖w_arg - euc2ProdToEuc4 (u_cl, 0)‖ ^ 2 < r_nb ^ 2 := by
        rw [hsq]; nlinarith [hdu, hru_le, hη_le, hv_lt, norm_nonneg (u - u_cl), hrupad_pos, hη1_pos, hrnb_pos]
      nlinarith [norm_nonneg (w_arg - euc2ProdToEuc4 (u_cl, 0)), hrnb_pos]
    exact hrnb_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u_cl, 0), ⟨(u_cl, 0), ⟨hucl_Ag, rfl⟩, rfl⟩, hdist_w⟩)
  -- Pick `sgn_v ∈ {1, -1}` so that `det M(u) > 0` everywhere on `U_H ∩ {v = 0}`!
  have hH_det_ne : ∀ {sgn_v : ℝ}, |sgn_v| = 1 → ∀ u : Euc 2,
      1 - ε ^ 2 / 16 - r_u_pad < ‖u‖ → ‖u‖ < 1 - ε ^ 2 / 64 + r_u_pad →
      let H := Φ_inv ∘ E_sc sgn_v
      let L := fderiv ℝ H (euc2ProdToEuc4 (u, 0))
      L (EuclideanSpace.single 2 1) 0 * L (EuclideanSpace.single 3 1) 3 -
        L (EuclideanSpace.single 3 1) 0 * L (EuclideanSpace.single 2 1) 3 ≠ 0 := by
    intro sgn_v hsgn u hu1 hu2
    let H := Φ_inv ∘ E_sc sgn_v
    have hz_UH : euc2ProdToEuc4 (u, 0) ∈ U_H := ⟨by simpa using hu1, by simpa using hu2, by simp⟩
    have hH_sm : ContDiffOn ℝ ∞ H U_H :=
      contMDiffOn_iff_contDiffOn.mp ((hΦinv_sm.comp (hEsc_sm sgn_v).contMDiffOn fun z hz =>
        Set.image_mono (Metric.thickening_mono (by linarith) _) (hUH_maps hsgn z hz)))
    have hH_core : ∀ w : Euc 2, 1 - ε ^ 2 / 16 - r_u_pad < ‖w‖ → ‖w‖ < 1 - ε ^ 2 / 64 + r_u_pad →
        H (euc2ProdToEuc4 (w, 0)) = embL w := fun w hw1 hw2 => by
      have hw1' : ‖w‖ ≤ 1 := by
        have := min_le_right (r_nb / 4) (ε ^ 2 / 256); dsimp [r_u_pad] at hw2; linarith
      have hw_cl : w ∈ ClosedD2 := mem_closedBall_zero_iff.mpr hw1'
      have hcore : E_sc sgn_v (euc2ProdToEuc4 (w, 0)) = g w := by
        have harg : (WithLp.toLp 2 ![euc2ProdToEuc4 (w, 0) 0, euc2ProdToEuc4 (w, 0) 1,
            η₁ * euc2ProdToEuc4 (w, 0) 2, sgn_v * η₁ * euc2ProdToEuc4 (w, 0) 3] : Euc4) =
            handleToEuc4 (⟨w, hw_cl⟩, ⟨0, Metric.mem_closedBall_self zero_le_one⟩) := by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4, handleToEuc4]
        change E_raw _ = g w; rw [harg]; exact hEraw_core ⟨w, hw_cl⟩
      have hw_ge : 1 - ε ^ 2 / 8 ≤ ‖w‖ := by
        have := min_le_right (r_nb / 4) (ε ^ 2 / 256); dsimp [r_u_pad] at hw1; linarith
      dsimp only [H, Function.comp_def]
      rw [hcore, hg_col w (hD2V hw_cl) hw_ge]
      exact hΦinv_left (embL w) (Metric.thickening_mono (by linarith) _
        (hembL_thick w (by linarith) hw1'))
    -- `fderiv H (u, 0)` is bijective (composition of bijective `fderiv Φ_inv` and bijective `fderiv E_sc`)!
    have hL_bij : Function.Bijective (fderiv ℝ H (euc2ProdToEuc4 (u, 0))) := by
      -- Since `Φ_col ∘ H = E_sc sgn_v` on `U_H`, `fderiv (c ∘ Φ_col) ∘ fderiv H = fderiv (c ∘ E_sc)`!
      let z0 := euc2ProdToEuc4 (u, 0)
      let c := chartAt Euc4 (E_sc sgn_v z0)
      have hev : (c ∘ Φ_col ∘ H) =ᶠ[𝓝 z0] (c ∘ E_sc sgn_v) :=
        Filter.eventually_of_mem (hUH_open.mem_nhds hz_UH) fun z hz => by
          change c (Φ_col (Φ_inv (E_sc sgn_v z))) = c (E_sc sgn_v z)
          rw [hΦinv_right _ (Set.image_mono (Metric.thickening_mono (by linarith) _) (hUH_maps hsgn z hz))]
      have hHz0_mem : H z0 ∈ Metric.thickening ρ_c parabLensBdry4D :=
        hΦinv_mem _ (Set.image_mono (Metric.thickening_mono (by linarith) _) (hUH_maps hsgn z0 hz_UH))
      have hΦHz0 : Φ_col (H z0) = E_sc sgn_v z0 :=
        hΦinv_right _ (Set.image_mono (Metric.thickening_mono (by linarith) _) (hUH_maps hsgn z0 hz_UH))
      have hd_H : DifferentiableAt ℝ H z0 := (hH_sm.contDiffAt (hUH_open.mem_nhds hz_UH)).differentiableAt (by simp)
      have hd_cΦ : DifferentiableAt ℝ (c ∘ Φ_col) (H z0) := by
        have h1 : c = chartAt Euc4 (Φ_col (H z0)) := by rw [hΦHz0]
        rw [h1]
        exact (contDiffAt_chart_comp_of_contMDiffAt (hΦ_sm.contMDiffAt (Metric.isOpen_thickening.mem_nhds hHz0_mem))).differentiableAt (by simp)
      have hchain : fderiv ℝ (c ∘ E_sc sgn_v) z0 = (fderiv ℝ (c ∘ Φ_col) (H z0)).comp (fderiv ℝ H z0) := by
        rw [← hev.fderiv_eq]; exact (hd_cΦ.hasFDerivAt.comp z0 hd_H.hasFDerivAt).fderiv
      have hcΦ_bij : Function.Bijective (fderiv ℝ (c ∘ Φ_col) (H z0)) := by
        have h1 : c = chartAt Euc4 (Φ_col (H z0)) := by rw [hΦHz0]
        rw [h1]; exact hΦ_bij (H z0) hHz0_mem
      have hEsc_bij : Function.Bijective (fderiv ℝ (c ∘ E_sc sgn_v) z0) := by
        let diagL : Euc4 →L[ℝ] Euc4 :=
          (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun k : Fin 4 =>
              if k = 0 then EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)
              else if k = 1 then EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
              else if k = 2 then η₁ • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
              else (sgn_v * η₁) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4))
        have hEsc_eq : E_sc sgn_v = E_raw ∘ diagL := by
          funext z; change E_raw _ = E_raw (diagL z); congr 1; ext i; fin_cases i <;> simp [diagL]
        have hu1' : ‖u‖ ≤ 1 := by have := min_le_right (r_nb / 4) (ε ^ 2 / 256); dsimp [r_u_pad] at hu2; linarith
        have hdiag_z0 : diagL z0 = handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr hu1'⟩, ⟨0, Metric.mem_closedBall_self zero_le_one⟩) := by
          ext i; fin_cases i <;> simp [diagL, z0, euc2ProdToEuc4, handleToEuc4]
        have hc_eq : c = chartAt Euc4 (E_raw (diagL z0)) := by dsimp only [c]; rw [hEsc_eq]; rfl
        have hd_raw : DifferentiableAt ℝ (c ∘ E_raw) (diagL z0) := by
          rw [hc_eq]; exact (contDiffAt_chart_comp_of_contMDiffAt hEraw_sm.contMDiffAt).differentiableAt (by simp)
        have hch : fderiv ℝ (c ∘ E_sc sgn_v) z0 = (fderiv ℝ (c ∘ E_raw) (diagL z0)).comp diagL := by
          have : c ∘ E_sc sgn_v = (c ∘ E_raw) ∘ diagL := by rw [hEsc_eq]; rfl
          rw [this]; exact (hd_raw.hasFDerivAt.comp z0 diagL.hasFDerivAt).fderiv
        have hdiag_bij : Function.Bijective diagL := by
          have hsgn_ne : sgn_v ≠ 0 := fun h0 => by rw [h0, abs_zero] at hsgn; norm_num at hsgn
          have hinj : Function.Injective diagL := fun a b hab => by
            ext i; fin_cases i
            · simpa [diagL] using congrArg (fun v : Euc4 => v 0) hab
            · simpa [diagL] using congrArg (fun v : Euc4 => v 1) hab
            · exact mul_left_cancel₀ hη1_pos.ne' (by simpa [diagL] using congrArg (fun v : Euc4 => v 2) hab)
            · exact mul_left_cancel₀ (mul_ne_zero hsgn_ne hη1_pos.ne')
                (by simpa [diagL] using congrArg (fun v : Euc4 => v 3) hab)
          exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
        rw [hch]
        have hraw_bij : Function.Bijective (fderiv ℝ (c ∘ E_raw) (diagL z0)) := by
          rw [hc_eq, hdiag_z0]; exact hEraw_bij (⟨u, mem_closedBall_zero_iff.mpr hu1'⟩, ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
        exact hraw_bij.comp hdiag_bij
      have hinj : Function.Injective (fderiv ℝ H z0) := fun a b hab => by
        apply hEsc_bij.1
        rw [hchain]; dsimp only [ContinuousLinearMap.comp_apply]; rw [hab]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    -- Check `L e₀` and `L e₁` have `0` in coordinates `0` and `3`!
    have hdir03 : ∀ (k : Fin 2) (j : Fin 4), j = 0 ∨ j = 3 →
        fderiv ℝ H (euc2ProdToEuc4 (u, 0)) (EuclideanSpace.single ⟨k.1, by omega⟩ 1) j = 0 := by
      intro k j hj
      let ek : Euc4 := EuclideanSpace.single ⟨k.1, by omega⟩ (1 : ℝ)
      let z0 := euc2ProdToEuc4 (u, 0)
      have hd_H : DifferentiableAt ℝ H z0 := (hH_sm.contDiffAt (hUH_open.mem_nhds hz_UH)).differentiableAt (by simp)
      have hline : HasDerivAt (fun t : ℝ => z0 + t • ek) ek 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) z0).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const ek)
      have h0 : z0 + (0 : ℝ) • ek = z0 := by simp
      have hfd := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp z0 hd_H.hasFDerivAt)
      rw [← h0] at hfd
      have hcomp := hfd.comp_hasDerivAt 0 hline
      rw [h0] at hcomp
      have hev_line : (fun t : ℝ => H (z0 + t • ek) j) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
        have hopen_t : IsOpen {t : ℝ | 1 - ε ^ 2 / 16 - r_u_pad < ‖u + t • EuclideanSpace.single k (1 : ℝ)‖ ∧
            ‖u + t • EuclideanSpace.single k (1 : ℝ)‖ < 1 - ε ^ 2 / 64 + r_u_pad} :=
          (isOpen_lt continuous_const (continuous_const.add (continuous_id.smul continuous_const)).norm).inter
            (isOpen_lt (continuous_const.add (continuous_id.smul continuous_const)).norm continuous_const)
        filter_upwards [hopen_t.mem_nhds ⟨by simpa using hu1, by simpa using hu2⟩] with t ht
        have hpt : z0 + t • ek = euc2ProdToEuc4 (u + t • EuclideanSpace.single k (1 : ℝ), 0) := by
          ext i; fin_cases k <;> fin_cases i <;> simp [z0, ek, euc2ProdToEuc4, EuclideanSpace.single]
        rw [hpt, hH_core _ ht.1 ht.2]
        rcases hj with rfl | rfl <;> rfl
      exact (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).unique
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev_line)
    exact normal_det_ne_zero_of_bijective (fderiv ℝ H (euc2ProdToEuc4 (u, 0))) hL_bij
      ⟨hdir03 0 0 (Or.inl rfl), hdir03 0 3 (Or.inr rfl)⟩
      ⟨hdir03 1 0 (Or.inl rfl), hdir03 1 3 (Or.inr rfl)⟩
  -- Choose `sgn_v ∈ {1, -1}` so that `det M(r₀, 0) > 0`!
  let u_base : Euc 2 := WithLp.toLp 2 ![r₀, (0 : ℝ)]
  have hub_norm : ‖u_base‖ = r₀ := by
    have hsq : ‖u_base‖ ^ 2 = r₀ ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u_base]
    nlinarith [norm_nonneg u_base, hr0_gt]
  let L_pos0 := fderiv ℝ (Φ_inv ∘ E_sc 1) (euc2ProdToEuc4 (u_base, 0))
  let det0 := L_pos0 (EuclideanSpace.single 2 1) 0 * L_pos0 (EuclideanSpace.single 3 1) 3 -
    L_pos0 (EuclideanSpace.single 3 1) 0 * L_pos0 (EuclideanSpace.single 2 1) 3
  let sgn_v : ℝ := if 0 < det0 then 1 else -1
  have hsgn_abs : |sgn_v| = 1 := by dsimp only [sgn_v]; split_ifs <;> norm_num
  -- Now work with `E₁ := E_sc sgn_v` and `H := Φ_inv ∘ E₁` (which has `det M > 0` everywhere on the connected annulus!)!
  let E₁ : Euc4 → M := E_sc sgn_v
  let H : Euc4 → Euc4 := Φ_inv ∘ E₁
  have hH_sm : ContDiffOn ℝ ∞ H U_H :=
    contMDiffOn_iff_contDiffOn.mp (hΦinv_sm.comp (hEsc_sm sgn_v).contMDiffOn fun z hz =>
      Set.image_mono (Metric.thickening_mono (by linarith) _) (hUH_maps hsgn_abs z hz))
  let A_ann : Set (Euc 2) := {u : Euc 2 | 1 - ε ^ 2 / 16 - r_u_pad < ‖u‖ ∧ ‖u‖ < 1 - ε ^ 2 / 64 + r_u_pad}
  have hAann_open : IsOpen A_ann :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hH_det_pos : ∀ u ∈ A_ann,
      let L := fderiv ℝ H (euc2ProdToEuc4 (u, 0))
      0 < L (EuclideanSpace.single 2 1) 0 * L (EuclideanSpace.single 3 1) 3 -
        L (EuclideanSpace.single 3 1) 0 * L (EuclideanSpace.single 2 1) 3 := by
    let detFn : Euc 2 → ℝ := fun u =>
      let L := fderiv ℝ H (euc2ProdToEuc4 (u, 0))
      L (EuclideanSpace.single 2 1) 0 * L (EuclideanSpace.single 3 1) 3 -
        L (EuclideanSpace.single 3 1) 0 * L (EuclideanSpace.single 2 1) 3
    have hdet_cont : ContinuousOn detFn A_ann := by
      have hfd_cont : ContinuousOn (fun u : Euc 2 => fderiv ℝ H (euc2ProdToEuc4 (u, 0))) A_ann :=
        (hH_sm.continuousOn_fderiv_of_isOpen hUH_open (by simp)).comp
          (euc2ProdToEuc4_contDiff.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
          fun u hu => ⟨by simpa using hu.1, by simpa using hu.2, by simp⟩
      have hentry : ∀ (k i : Fin 4), ContinuousOn (fun u : Euc 2 => fderiv ℝ H (euc2ProdToEuc4 (u, 0)) (EuclideanSpace.single k 1) i) A_ann :=
        fun k i => ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          (ContinuousLinearMap.apply ℝ Euc4 (EuclideanSpace.single k (1 : ℝ))).continuous).comp_continuousOn hfd_cont
      exact ((hentry 2 0).mul (hentry 3 3)).sub ((hentry 3 0).mul (hentry 2 3))
    have hdet_base : 0 < detFn u_base := by
      have hne0 : det0 ≠ 0 := hH_det_ne (by norm_num : |(1 : ℝ)| = 1) u_base
        (by rw [hub_norm]; dsimp [r₀]; linarith) (by rw [hub_norm]; dsimp [r₀]; linarith)
      dsimp only [detFn, H, E₁, sgn_v]
      split_ifs with hpos
      · exact hpos
      · -- Flipping `z 3 ↦ -z 3` negates `L (e₃)`, negating `det0`!
        let flip3 : Euc4 →L[ℝ] Euc4 :=
          (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun k : Fin 4 =>
              if k = 3 then -(EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4))
              else EuclideanSpace.proj (𝕜 := ℝ) k)
        have hcomp : Φ_inv ∘ E_sc (-1) = (Φ_inv ∘ E_sc 1) ∘ flip3 := by
          funext z; change Φ_inv (E_raw _) = Φ_inv (E_raw _); congr 2; ext i; fin_cases i <;> simp [flip3]
        have hfz : flip3 (euc2ProdToEuc4 (u_base, 0)) = euc2ProdToEuc4 (u_base, 0) := by
          ext i; fin_cases i <;> simp [flip3, euc2ProdToEuc4]
        have hUH_b : euc2ProdToEuc4 (u_base, 0) ∈ U_H :=
          ⟨by simpa [hub_norm] using (by dsimp [r₀]; linarith : 1 - ε ^ 2 / 16 - r_u_pad < r₀),
           by simpa [hub_norm] using (by dsimp [r₀]; linarith : r₀ < 1 - ε ^ 2 / 64 + r_u_pad), by simp⟩
        have hd_pos : DifferentiableAt ℝ (Φ_inv ∘ E_sc 1) (euc2ProdToEuc4 (u_base, 0)) := by
          have hsm1 : ContDiffOn ℝ ∞ (Φ_inv ∘ E_sc 1) U_H :=
            contMDiffOn_iff_contDiffOn.mp (hΦinv_sm.comp (hEsc_sm 1).contMDiffOn fun z hz =>
              Set.image_mono (Metric.thickening_mono (by linarith) _)
                (hUH_maps (by norm_num : |(1 : ℝ)| = 1) z hz))
          exact (hsm1.contDiffAt (hUH_open.mem_nhds hUH_b)).differentiableAt (by simp)
        have hch : fderiv ℝ (Φ_inv ∘ E_sc (-1)) (euc2ProdToEuc4 (u_base, 0)) = L_pos0.comp flip3 := by
          rw [hcomp]
          have h1 := ((by rw [hfz]; exact hd_pos.hasFDerivAt : HasFDerivAt (Φ_inv ∘ E_sc 1) L_pos0 (flip3 _)).comp _ flip3.hasFDerivAt).fderiv
          exact h1
        have hf2 : flip3 (EuclideanSpace.single (2 : Fin 4) 1) = EuclideanSpace.single (2 : Fin 4) 1 := by
          ext i; fin_cases i <;> simp [flip3, EuclideanSpace.single]
        have hf3 : flip3 (EuclideanSpace.single (3 : Fin 4) 1) = -(EuclideanSpace.single (3 : Fin 4) 1) := by
          ext i; fin_cases i <;> simp [flip3, EuclideanSpace.single]
        rw [hch]
        simp only [ContinuousLinearMap.comp_apply, hf2, hf3, map_neg, PiLp.neg_apply]
        have hlt0 : det0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne0
        dsimp only [det0] at hlt0; linarith
    -- Connect any `u ∈ A_ann` to `u_base` by a continuous path inside `A_ann` (polar path: scale radius then rotate angle)!
    intro u hu
    have hu_lo : 1 - ε ^ 2 / 16 - r_u_pad < ‖u‖ := hu.1
    have hu_hi : ‖u‖ < 1 - ε ^ 2 / 64 + r_u_pad := hu.2
    have hu_pos : 0 < ‖u‖ := by
      have := min_le_right (r_nb / 4) (ε ^ 2 / 256); dsimp only [r_u_pad] at hu_lo; linarith
    let zC : ℂ := ⟨u 0, u 1⟩
    have hzC_norm : ‖zC‖ = ‖u‖ := by
      have hsq : ‖zC‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simpa [zC, Real.norm_eq_abs, sq_abs, sq]
      nlinarith [norm_nonneg zC, norm_nonneg u]
    let θu : ℝ := Complex.arg zC
    let γ_path : ℝ → Euc 2 := fun t =>
      ((1 - t) * r₀ + t * ‖u‖) • WithLp.toLp 2 ![Real.cos (t * θu), Real.sin (t * θu)]
    have hγ_cont : Continuous γ_path :=
      (((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)).smul
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => by
          fin_cases k
          · exact Real.continuous_cos.comp (continuous_id.mul continuous_const)
          · exact Real.continuous_sin.comp (continuous_id.mul continuous_const)))
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ_path t ∈ A_ann := fun t ht => by
      have hcs : ‖(WithLp.toLp 2 ![Real.cos (t * θu), Real.sin (t * θu)] : Euc 2)‖ = 1 := by
        have hsq : ‖(WithLp.toLp 2 ![Real.cos (t * θu), Real.sin (t * θu)] : Euc 2)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.cos_sq_add_sin_sq]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (t * θu), Real.sin (t * θu)] : Euc 2)]
      have hrad_pos : 0 < (1 - t) * r₀ + t * ‖u‖ := by
        have hm_pos : 0 < min r₀ ‖u‖ := lt_min (by linarith) hu_pos
        nlinarith [ht.1, ht.2, min_le_left r₀ ‖u‖, min_le_right r₀ ‖u‖, hm_pos]
      have hnorm : ‖γ_path t‖ = (1 - t) * r₀ + t * ‖u‖ := by
        dsimp only [γ_path]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrad_pos, hcs, mul_one]
      refine ⟨?_, ?_⟩ <;> rw [hnorm]
      · have hr0_lo : 1 - ε ^ 2 / 16 - r_u_pad < r₀ := by dsimp [r₀]; linarith
        have hmin : 1 - ε ^ 2 / 16 - r_u_pad < min r₀ ‖u‖ := lt_min hr0_lo hu_lo
        nlinarith only [ht.1, ht.2, hmin, min_le_left r₀ ‖u‖, min_le_right r₀ ‖u‖]
      · have hr0_hi : r₀ < 1 - ε ^ 2 / 64 + r_u_pad := by dsimp [r₀]; linarith
        have hmax : max r₀ ‖u‖ < 1 - ε ^ 2 / 64 + r_u_pad := max_lt hr0_hi hu_hi
        nlinarith only [ht.1, ht.2, hmax, le_max_left r₀ ‖u‖, le_max_right r₀ ‖u‖]
    have hγ0 : γ_path 0 = u_base := by ext i; fin_cases i <;> simp [γ_path, u_base]
    have hγ1 : γ_path 1 = u := by
      have hzne : zC ≠ 0 := fun h0 => by rw [h0, norm_zero] at hzC_norm; linarith
      ext i; fin_cases i
      · change ((1 - 1) * r₀ + 1 * ‖u‖) * Real.cos (1 * Complex.arg zC) = u 0
        rw [sub_self, zero_mul, zero_add, one_mul, one_mul, Complex.cos_arg hzne, hzC_norm,
          mul_div_cancel₀ _ hu_pos.ne']
      · change ((1 - 1) * r₀ + 1 * ‖u‖) * Real.sin (1 * Complex.arg zC) = u 1
        rw [sub_self, zero_mul, zero_add, one_mul, one_mul, Complex.sin_arg, hzC_norm,
          mul_div_cancel₀ _ hu_pos.ne']
    by_contra hle; push Not at hle
    have hle' : detFn u ≤ 0 := by dsimp only [detFn]; linarith
    have hcomp_cont : ContinuousOn (detFn ∘ γ_path) (Set.Icc (0 : ℝ) 1) :=
      hdet_cont.comp hγ_cont.continuousOn hγ_mem
    obtain ⟨t, ht_Icc, ht_zero⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
      hcomp_cont ⟨by simpa [hγ1] using hle', by simpa [hγ0] using hdet_base.le⟩
    exact hH_det_ne hsgn_abs (γ_path t) (hγ_mem t ht_Icc).1 (hγ_mem t ht_Icc).2 ht_zero
  -- Step 4: Winding number `m : ℤ` on the circle `u_circ(t) = r₀ • (cos t, sin t)`, then unwind & blend!
  let u_circ : ℝ → Euc 2 := fun t => WithLp.toLp 2 ![r₀ * Real.cos t, r₀ * Real.sin t]
  have huc_norm : ∀ t : ℝ, ‖u_circ t‖ = r₀ := fun t => by
    have hsq : ‖u_circ t‖ ^ 2 = r₀ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [u_circ, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      linear_combination r₀ ^ 2 * Real.cos_sq_add_sin_sq t
    nlinarith [norm_nonneg (u_circ t), hr0_gt]
  have huc_sm : ContDiff ℝ ∞ u_circ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
      fin_cases k
      · exact contDiff_const.mul Real.contDiff_cos
      · exact contDiff_const.mul Real.contDiff_sin)
  have huc_Aann : ∀ t : ℝ, u_circ t ∈ A_ann := fun t => by
    rw [show A_ann = _ from rfl]; refine ⟨?_, ?_⟩ <;> rw [huc_norm t] <;> dsimp [r₀] <;> linarith
  have hfdH_sm : ContDiffOn ℝ ∞ (fderiv ℝ H) U_H := hH_sm.fderiv_of_isOpen hUH_open (by simp)
  have huc_emb_sm : ContDiff ℝ ∞ (fun t : ℝ => euc2ProdToEuc4 (u_circ t, 0)) :=
    euc2ProdToEuc4_contDiff.comp (huc_sm.prodMk contDiff_const)
  have hfdH_circ_sm : ContDiff ℝ ∞ (fun t : ℝ => fderiv ℝ H (euc2ProdToEuc4 (u_circ t, 0))) :=
    hfdH_sm.comp_contDiff huc_emb_sm fun t => ⟨by simpa using (huc_Aann t).1, by simpa using (huc_Aann t).2, by simp⟩
  let a_c : ℝ → ℝ := fun t => fderiv ℝ H (euc2ProdToEuc4 (u_circ t, 0)) (EuclideanSpace.single 2 1) 0
  let c_c : ℝ → ℝ := fun t => fderiv ℝ H (euc2ProdToEuc4 (u_circ t, 0)) (EuclideanSpace.single 2 1) 3
  have hac_sm : ContDiff ℝ ∞ a_c :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp
      (ContinuousLinearMap.apply ℝ Euc4 (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))).contDiff).comp hfdH_circ_sm
  have hcc_sm : ContDiff ℝ ∞ c_c :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.comp
      (ContinuousLinearMap.apply ℝ Euc4 (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))).contDiff).comp hfdH_circ_sm
  have huc_per : ∀ t : ℝ, u_circ (t + 2 * Real.pi) = u_circ t := fun t => by
    ext i; fin_cases i <;> simp [u_circ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hrad_pos_c : ∀ t : ℝ, 0 < a_c t ^ 2 + c_c t ^ 2 := fun t => by
    by_contra hle; push Not at hle
    have ha0 : a_c t = 0 := by nlinarith [sq_nonneg (a_c t), sq_nonneg (c_c t)]
    have hc0 : c_c t = 0 := by nlinarith [sq_nonneg (a_c t), sq_nonneg (c_c t)]
    have hdet := hH_det_pos (u_circ t) (huc_Aann t)
    dsimp only [a_c, c_c] at ha0 hc0; dsimp only at hdet; rw [ha0, hc0] at hdet; norm_num at hdet
  let norm_c : ℝ → ℝ := fun t => Real.sqrt (a_c t ^ 2 + c_c t ^ 2)
  have hnorm_c_pos : ∀ t, 0 < norm_c t := fun t => Real.sqrt_pos.mpr (hrad_pos_c t)
  have hnorm_c_sm : ContDiff ℝ ∞ norm_c :=
    ((hac_sm.pow 2).add (hcc_sm.pow 2)).sqrt fun t => (hrad_pos_c t).ne'
  obtain ⟨α, m, hα_sm, hα_cs, _, hα_per⟩ :=
    exists_smooth_angle_lift_of_unit_loop
      (hac_sm.div hnorm_c_sm fun t => (hnorm_c_pos t).ne')
      (hcc_sm.div hnorm_c_sm fun t => (hnorm_c_pos t).ne')
      (fun t => by
        dsimp only [Pi.div_apply, norm_c]
        have hp := hrad_pos_c t
        rw [div_pow, div_pow, Real.sq_sqrt hp.le, ← add_div, div_self hp.ne'])
      (fun t => by simp only [Pi.div_apply, a_c, c_c, norm_c, huc_per])
      (fun t => by simp only [Pi.div_apply, a_c, c_c, norm_c, huc_per])
  have hR_gt : 1 / 2 < (1 - ε) * r₀ := by nlinarith [hε_32, hr0_gt]
  obtain ⟨α_tw, hαtw_sm, hαtw_per, hαtw_top, hαtw_bot⟩ :=
    exists_zero_winding_angle_after_top_twist m hR_gt hα_sm hα_per
  obtain ⟨θ_rot, hθrot_sm, _, hθrot_out⟩ :=
    exists_smooth_euc2_angle_of_zero_winding hαtw_sm hαtw_per
  -- Step 5: Pre-rotate `E₁` by `-θ_rot u` to obtain `E₂` and `H₂ := rotNormalMap (-m) ∘ Φ_inv ∘ E₂`!
  let rotPre : Euc4 → Euc4 := fun z =>
    let θ := θ_rot (euc4ToEuc2Prod z).1
    WithLp.toLp 2 ![z 0, z 1, Real.cos θ * z 2 + Real.sin θ * z 3, -Real.sin θ * z 2 + Real.cos θ * z 3]
  let rotPreInv : Euc4 → Euc4 := fun z =>
    let θ := θ_rot (euc4ToEuc2Prod z).1
    WithLp.toLp 2 ![z 0, z 1, Real.cos θ * z 2 - Real.sin θ * z 3, Real.sin θ * z 2 + Real.cos θ * z 3]
  have hrotPre_sm : ContDiff ℝ ∞ rotPre := by
    have hz : ∀ k : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => z k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
    have hθz : ContDiff ℝ ∞ (fun z : Euc4 => θ_rot (euc4ToEuc2Prod z).1) :=
      hθrot_sm.comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff)
    have hc := Real.contDiff_cos.comp hθz; have hs := Real.contDiff_sin.comp hθz
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
      fin_cases k
      · exact hz 0
      · exact hz 1
      · exact (hc.mul (hz 2)).add (hs.mul (hz 3))
      · exact ((hs.neg).mul (hz 2)).add (hc.mul (hz 3)))
  have hrotPreInv_sm : ContDiff ℝ ∞ rotPreInv := by
    have hz : ∀ k : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => z k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
    have hθz : ContDiff ℝ ∞ (fun z : Euc4 => θ_rot (euc4ToEuc2Prod z).1) :=
      hθrot_sm.comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff)
    have hc := Real.contDiff_cos.comp hθz; have hs := Real.contDiff_sin.comp hθz
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
      fin_cases k
      · exact hz 0
      · exact hz 1
      · exact (hc.mul (hz 2)).sub (hs.mul (hz 3))
      · exact (hs.mul (hz 2)).add (hc.mul (hz 3)))
  have hrotPre_inv : ∀ z : Euc4, rotPreInv (rotPre z) = z := fun z => by
    have hu_eq : (euc4ToEuc2Prod (rotPre z)).1 = (euc4ToEuc2Prod z).1 := by
      ext i; fin_cases i <;> rfl
    ext i; fin_cases i
    · rfl
    · rfl
    · change Real.cos (θ_rot (euc4ToEuc2Prod (rotPre z)).1) *
          (Real.cos (θ_rot (euc4ToEuc2Prod z).1) * z 2 + Real.sin (θ_rot (euc4ToEuc2Prod z).1) * z 3) -
        Real.sin (θ_rot (euc4ToEuc2Prod (rotPre z)).1) *
          (-Real.sin (θ_rot (euc4ToEuc2Prod z).1) * z 2 + Real.cos (θ_rot (euc4ToEuc2Prod z).1) * z 3) = z 2
      rw [hu_eq]; linear_combination z 2 * Real.cos_sq_add_sin_sq (θ_rot (euc4ToEuc2Prod z).1)
    · change Real.sin (θ_rot (euc4ToEuc2Prod (rotPre z)).1) *
          (Real.cos (θ_rot (euc4ToEuc2Prod z).1) * z 2 + Real.sin (θ_rot (euc4ToEuc2Prod z).1) * z 3) +
        Real.cos (θ_rot (euc4ToEuc2Prod (rotPre z)).1) *
          (-Real.sin (θ_rot (euc4ToEuc2Prod z).1) * z 2 + Real.cos (θ_rot (euc4ToEuc2Prod z).1) * z 3) = z 3
      rw [hu_eq]; linear_combination z 3 * Real.cos_sq_add_sin_sq (θ_rot (euc4ToEuc2Prod z).1)
  have hrotPre_pres_norm : ∀ z : Euc4,
      (euc4ToEuc2Prod (rotPre z)).1 = (euc4ToEuc2Prod z).1 ∧
      ‖(euc4ToEuc2Prod (rotPre z)).2‖ = ‖(euc4ToEuc2Prod z).2‖ := fun z => by
    refine ⟨by ext i; fin_cases i <;> rfl, ?_⟩
    have hsq : ‖(euc4ToEuc2Prod (rotPre z)).2‖ ^ 2 = ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      generalize hθ : θ_rot (euc4ToEuc2Prod z).1 = θ
      have h2 : (euc4ToEuc2Prod (rotPre z)).2 0 = Real.cos θ * z 2 + Real.sin θ * z 3 := by
        change Real.cos (θ_rot (euc4ToEuc2Prod z).1) * z 2 + Real.sin (θ_rot (euc4ToEuc2Prod z).1) * z 3 = _
        rw [hθ]
      have h3 : (euc4ToEuc2Prod (rotPre z)).2 1 = -Real.sin θ * z 2 + Real.cos θ * z 3 := by
        change -Real.sin (θ_rot (euc4ToEuc2Prod z).1) * z 2 + Real.cos (θ_rot (euc4ToEuc2Prod z).1) * z 3 = _
        rw [hθ]
      rw [h2, h3]
      simp only [euc4ToEuc2Prod, mkEuc2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      linear_combination (z 2 ^ 2 + z 3 ^ 2) * Real.cos_sq_add_sin_sq θ
    nlinarith [norm_nonneg (euc4ToEuc2Prod (rotPre z)).2, norm_nonneg (euc4ToEuc2Prod z).2]
  have hrotPre_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ rotPre z) := fun z => by
    have hid : (fderiv ℝ rotPreInv (rotPre z)).comp (fderiv ℝ rotPre z) = ContinuousLinearMap.id ℝ Euc4 := by
      have h := ((hrotPreInv_sm.differentiable (by simp) (rotPre z)).hasFDerivAt.comp z
        (hrotPre_sm.differentiable (by simp) z).hasFDerivAt).fderiv
      have hEq : rotPreInv ∘ rotPre = id := funext hrotPre_inv
      rw [hEq, fderiv_id] at h; exact h.symm
    have hinj : Function.Injective (fderiv ℝ rotPre z) := fun a b hab => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hid
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hid
      dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, hab, h2]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let E₂ : Euc4 → M := E₁ ∘ rotPre
  have hE2_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E₂ := (hEsc_sm sgn_v).comp hrotPre_sm.contMDiff
  have hE2_core : ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, E₂ (euc2ProdToEuc4 (u, 0)) = g u := fun u hu => by
    have harg : (WithLp.toLp 2 ![rotPre (euc2ProdToEuc4 (u, 0)) 0, rotPre (euc2ProdToEuc4 (u, 0)) 1,
        η₁ * rotPre (euc2ProdToEuc4 (u, 0)) 2, sgn_v * η₁ * rotPre (euc2ProdToEuc4 (u, 0)) 3] : Euc4) =
        handleToEuc4 (⟨u, hu⟩, ⟨0, Metric.mem_closedBall_self zero_le_one⟩) := by
      ext i; fin_cases i <;> simp [rotPre, euc2ProdToEuc4, handleToEuc4]
    change E_raw _ = g u; rw [harg]; exact hEraw_core ⟨u, hu⟩
  have hE2_bij : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E₂ z) ∘ E₂) z) := fun z hu hv => by
    let diagL : Euc4 →L[ℝ] Euc4 :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k : Fin 4 =>
          if k = 0 then EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)
          else if k = 1 then EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
          else if k = 2 then η₁ • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
          else (sgn_v * η₁) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4))
    have hE2_eq : E₂ = E_raw ∘ diagL ∘ rotPre := by
      funext w; change E_raw _ = E_raw (diagL (rotPre w)); congr 1; ext i; fin_cases i <;> simp [diagL]
    have hdiag_bij : Function.Bijective diagL := by
      have hsgn_ne : sgn_v ≠ 0 := fun h0 => by rw [h0, abs_zero] at hsgn_abs; norm_num at hsgn_abs
      have hinj : Function.Injective diagL := fun a b hab => by
        ext i; fin_cases i
        · simpa [diagL] using congrArg (fun v : Euc4 => v 0) hab
        · simpa [diagL] using congrArg (fun v : Euc4 => v 1) hab
        · exact mul_left_cancel₀ hη1_pos.ne' (by simpa [diagL] using congrArg (fun v : Euc4 => v 2) hab)
        · exact mul_left_cancel₀ (mul_ne_zero hsgn_ne hη1_pos.ne')
            (by simpa [diagL] using congrArg (fun v : Euc4 => v 3) hab)
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    let w := diagL (rotPre z)
    have hw_v : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by
      have hw2 : (euc4ToEuc2Prod w).2 0 = η₁ * rotPre z 2 := by simp [w, diagL, euc4ToEuc2Prod]
      have hw3 : (euc4ToEuc2Prod w).2 1 = sgn_v * η₁ * rotPre z 3 := by simp [w, diagL, euc4ToEuc2Prod]
      have hsq : ‖(euc4ToEuc2Prod w).2‖ ^ 2 = η₁ ^ 2 * ‖(euc4ToEuc2Prod (rotPre z)).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, hw2, hw3]
        have hsgn2 : sgn_v ^ 2 = 1 := by rw [← sq_abs, hsgn_abs]; norm_num
        simp only [euc4ToEuc2Prod, mkEuc2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        linear_combination (η₁ ^ 2 * rotPre z 3 ^ 2) * hsgn2
      rw [(hrotPre_pres_norm z).2] at hsq
      have hv2 : ‖(euc4ToEuc2Prod z).2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (euc4ToEuc2Prod z).2, hv]
      have hη2 : η₁ ^ 2 ≤ 1 := by nlinarith [hη1_pos, hη1_le]
      nlinarith [norm_nonneg (euc4ToEuc2Prod w).2, sq_nonneg ‖(euc4ToEuc2Prod z).2‖, hsq, hv2, hη2]
    have hw_u : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 := by
      have : (euc4ToEuc2Prod w).1 = (euc4ToEuc2Prod z).1 := by
        ext i; fin_cases i <;> simp [w, diagL, rotPre, euc4ToEuc2Prod]
      rw [this]; exact hu
    let p_h : StandardHandle := (⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr hw_u⟩,
      ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hw_v⟩)
    have hph : handleToEuc4 p_h = w := by ext i; fin_cases i <;> rfl
    have hc_eq : chartAt Euc4 (E₂ z) = chartAt Euc4 (E_raw w) := by dsimp only [w]; rw [hE2_eq]; rfl
    have hd_raw : DifferentiableAt ℝ (chartAt Euc4 (E₂ z) ∘ E_raw) w := by
      rw [hc_eq]; exact (contDiffAt_chart_comp_of_contMDiffAt hEraw_sm.contMDiffAt).differentiableAt (by simp)
    have hchain : fderiv ℝ (chartAt Euc4 (E₂ z) ∘ E₂) z =
        (fderiv ℝ (chartAt Euc4 (E₂ z) ∘ E_raw) w).comp (diagL.comp (fderiv ℝ rotPre z)) := by
      have : chartAt Euc4 (E₂ z) ∘ E₂ = (chartAt Euc4 (E₂ z) ∘ E_raw) ∘ (diagL ∘ rotPre) := by rw [hE2_eq]; rfl
      rw [this]
      exact (hd_raw.hasFDerivAt.comp z (diagL.hasFDerivAt.comp z (hrotPre_sm.differentiable (by simp) z).hasFDerivAt)).fderiv
    rw [hchain]
    have hraw_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (E₂ z) ∘ E_raw) w) := by
      rw [hc_eq, ← hph]; exact hEraw_bij p_h
    exact hraw_bij.comp (hdiag_bij.comp (hrotPre_bij z))
  -- Step 6: `H₂ := rotNormalMap (-m) ∘ Φ_inv ∘ E₂` on `U_H`, and convex blend across `[r₀ - δ_b, r₀ + δ_b]`!
  let H₂ : Euc4 → Euc4 := rotNormalMap (-m) ∘ Φ_inv ∘ E₂
  have hUH_rot : ∀ z ∈ U_H, rotPre z ∈ U_H := fun z hz => by
    have hp := hrotPre_pres_norm z; exact ⟨by rw [hp.1]; exact hz.1, by rw [hp.1]; exact hz.2.1, by rw [hp.2]; exact hz.2.2⟩
  have hH2_sm : ContDiffOn ℝ ∞ H₂ U_H := by
    have h1 : ContDiffOn ℝ ∞ (Φ_inv ∘ E₂) U_H := hH_sm.comp hrotPre_sm.contDiffOn hUH_rot
    refine (rotNormalMap_contDiffOn (-m) (by linarith : ρ_c / 2 < 1 / 4)).comp h1 fun z hz => ?_
    rcases hUH_maps hsgn_abs (rotPre z) (hUH_rot z hz) with ⟨q, hq, hEq⟩
    have hleft := hΦinv_left q (Metric.thickening_mono (by linarith) _ hq)
    change Φ_inv (E_sc sgn_v (rotPre z)) ∈ _
    rw [← hEq, hleft]; exact hq
  -- Verify `det ((1 - χ) M₂(u) + χ I₂) > 0` for ALL `u ∈ sphere 0 r₀` and ALL `χ ∈ [0, 1]`!
  let blendDet : Euc 2 × ℝ → ℝ := fun q =>
    let L := fderiv ℝ H₂ (euc2ProdToEuc4 (q.1, 0))
    let m00 := L (EuclideanSpace.single 2 1) 0
    let m01 := L (EuclideanSpace.single 3 1) 0
    let m10 := L (EuclideanSpace.single 2 1) 3
    let m11 := L (EuclideanSpace.single 3 1) 3
    ((1 - q.2) * m00 + q.2) * ((1 - q.2) * m11 + q.2) - ((1 - q.2) * m01) * ((1 - q.2) * m10)
  have hblendDet_cont : ContinuousOn blendDet (A_ann ×ˢ Set.univ) := by
    have hfd : ContinuousOn (fun u : Euc 2 => fderiv ℝ H₂ (euc2ProdToEuc4 (u, 0))) A_ann :=
      (hH2_sm.continuousOn_fderiv_of_isOpen hUH_open (by simp)).comp
        (euc2ProdToEuc4_contDiff.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
        fun u hu => ⟨by simpa using hu.1, by simpa using hu.2, by simp⟩
    have he : ∀ (k i : Fin 4), ContinuousOn (fun q : Euc 2 × ℝ =>
        fderiv ℝ H₂ (euc2ProdToEuc4 (q.1, 0)) (EuclideanSpace.single k 1) i) (A_ann ×ˢ Set.univ) := fun k i =>
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (ContinuousLinearMap.apply ℝ Euc4 (EuclideanSpace.single k (1 : ℝ))).continuous).comp_continuousOn hfd).comp
        continuous_fst.continuousOn fun _ hq => hq.1
    have hχc : ContinuousOn (fun q : Euc 2 × ℝ => q.2) (A_ann ×ˢ Set.univ) := continuous_snd.continuousOn
    exact ((((continuousOn_const.sub hχc).mul (he 2 0)).add hχc).mul
      (((continuousOn_const.sub hχc).mul (he 3 3)).add hχc)).sub
      (((continuousOn_const.sub hχc).mul (he 3 0)).mul ((continuousOn_const.sub hχc).mul (he 2 3)))
  have hblendDet_pos_circ : ∀ u ∈ Metric.sphere (0 : Euc 2) r₀, ∀ χ ∈ Set.Icc (0 : ℝ) 1, 0 < blendDet (u, χ) := by
    intro u hu χ hχ
    -- Write `u = u_circ t`!
    have hu_n : ‖u‖ = r₀ := mem_sphere_zero_iff_norm.mp hu
    let zC : ℂ := ⟨u 0, u 1⟩
    have hzC_n : ‖zC‖ = r₀ := by
      have hsq : ‖zC‖ ^ 2 = r₀ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, ← hu_n, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simpa [zC, Real.norm_eq_abs, sq_abs, sq]
      nlinarith [norm_nonneg zC, hr0_gt]
    let t : ℝ := Complex.arg zC
    have hu_eq : u = u_circ t := by
      have hzne : zC ≠ 0 := fun h0 => by rw [h0, norm_zero] at hzC_n; linarith
      ext i; fin_cases i
      · change u 0 = r₀ * Real.cos (Complex.arg zC); rw [Complex.cos_arg hzne, hzC_n, mul_div_cancel₀ _ (by linarith)]
      · change u 1 = r₀ * Real.sin (Complex.arg zC); rw [Complex.sin_arg, hzC_n, mul_div_cancel₀ _ (by linarith)]
    rw [hu_eq]
    -- Compute `fderiv H₂ (u_circ t, 0)` on `e₂, e₃` directly via the chain rule!
    let z0 := euc2ProdToEuc4 (u_circ t, 0)
    have hz0_UH : z0 ∈ U_H := ⟨by simpa [z0] using (huc_Aann t).1, by simpa [z0] using (huc_Aann t).2, by simp [z0]⟩
    have hrot_z0 : rotPre z0 = z0 := by ext i; fin_cases i <;> simp [rotPre, z0, euc2ProdToEuc4]
    have hHz0 : H z0 = embL (u_circ t) := by
      have hcore : E₁ z0 = g (u_circ t) := by
        have hu1 : u_circ t ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by rw [huc_norm t]; exact hr0_lt1.le)
        have harg : (WithLp.toLp 2 ![z0 0, z0 1, η₁ * z0 2, sgn_v * η₁ * z0 3] : Euc4) =
            handleToEuc4 (⟨u_circ t, hu1⟩, ⟨0, Metric.mem_closedBall_self zero_le_one⟩) := by
          ext i; fin_cases i <;> simp [z0, euc2ProdToEuc4, handleToEuc4]
        change E_raw _ = g (u_circ t); rw [harg]; exact hEraw_core ⟨u_circ t, hu1⟩
      dsimp only [H, Function.comp_def]
      rw [hcore, hg_col (u_circ t) (hD2V (mem_closedBall_zero_iff.mpr (by rw [huc_norm t]; exact hr0_lt1.le)))
        (by rw [huc_norm t]; dsimp [r₀]; linarith)]
      exact hΦinv_left (embL (u_circ t)) (Metric.thickening_mono (by linarith) _
        (hembL_thick (u_circ t) (by rw [huc_norm t]; dsimp [r₀]; linarith) (by rw [huc_norm t]; exact hr0_lt1.le)))
    have hHz0_th : H z0 ∈ Metric.thickening (ρ_c / 2) parabLensBdry4D := by
      rw [hHz0]
      exact Metric.thickening_mono (by linarith) _
        (hembL_thick (u_circ t) (by rw [huc_norm t]; dsimp [r₀]; linarith) (by rw [huc_norm t]; exact hr0_lt1.le))
    have hd_rot : DifferentiableAt ℝ rotPre z0 := hrotPre_sm.differentiable (by simp) z0
    have hd_H : DifferentiableAt ℝ H z0 := (hH_sm.contDiffAt (hUH_open.mem_nhds hz0_UH)).differentiableAt (by simp)
    have hd_rN : DifferentiableAt ℝ (rotNormalMap (-m)) (H z0) :=
      ((rotNormalMap_contDiffOn (-m) (by linarith : ρ_c / 2 < 1 / 4)).contDiffAt
        (Metric.isOpen_thickening.mem_nhds hHz0_th)).differentiableAt (by simp)
    have hchain : fderiv ℝ H₂ z0 =
        (fderiv ℝ (rotNormalMap (-m)) (H z0)).comp ((fderiv ℝ H z0).comp (fderiv ℝ rotPre z0)) := by
      have hEq : H₂ = rotNormalMap (-m) ∘ H ∘ rotPre := rfl
      rw [hEq]
      have hd_H' : DifferentiableAt ℝ H (rotPre z0) := by rwa [hrot_z0]
      have hd_rN' : DifferentiableAt ℝ (rotNormalMap (-m)) (H (rotPre z0)) := by rwa [hrot_z0]
      have h1 := (hd_rN'.hasFDerivAt.comp z0 (hd_H'.hasFDerivAt.comp z0 hd_rot.hasFDerivAt)).fderiv
      rw [hrot_z0] at h1; exact h1
    -- Compute `fderiv rotPre z0` on `e₂, e₃` (`z₀ 2 = z₀ 3 = 0`, so `∇θ_rot` drops out!):
    have hθ_eq : θ_rot (u_circ t) = α_tw t := hθrot_out r₀ t hr0_gt.le
    have hfd_rot_v : ∀ (w2 w3 : ℝ),
        fderiv ℝ rotPre z0 (WithLp.toLp 2 ![(0 : ℝ), 0, w2, w3]) =
          WithLp.toLp 2 ![(0 : ℝ), 0, Real.cos (α_tw t) * w2 + Real.sin (α_tw t) * w3,
            -Real.sin (α_tw t) * w2 + Real.cos (α_tw t) * w3] := fun w2 w3 => by
      let w : Euc4 := WithLp.toLp 2 ![(0 : ℝ), 0, w2, w3]
      have hline : HasDerivAt (fun s : ℝ => z0 + s • w) w 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) z0).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const w)
      have h0 : z0 + (0 : ℝ) • w = z0 := by simp
      have hfd := hd_rot.hasFDerivAt
      rw [← h0] at hfd
      have hcomp := hfd.comp_hasDerivAt 0 hline
      rw [h0] at hcomp
      have hfun : (fun s : ℝ => rotPre (z0 + s • w)) = fun s =>
          WithLp.toLp 2 ![u_circ t 0, u_circ t 1,
            s * (Real.cos (α_tw t) * w2 + Real.sin (α_tw t) * w3),
            s * (-Real.sin (α_tw t) * w2 + Real.cos (α_tw t) * w3)] := by
        funext s
        have hu' : (euc4ToEuc2Prod (z0 + s • w)).1 = u_circ t := by ext i; fin_cases i <;> simp [z0, w, euc2ProdToEuc4, euc4ToEuc2Prod]
        ext i; fin_cases i
        · simp [rotPre, z0, w, euc2ProdToEuc4]
        · simp [rotPre, z0, w, euc2ProdToEuc4]
        · change Real.cos (θ_rot (euc4ToEuc2Prod (z0 + s • w)).1) * (z0 2 + s * w 2) +
            Real.sin (θ_rot (euc4ToEuc2Prod (z0 + s • w)).1) * (z0 3 + s * w 3) = _
          rw [hu', hθ_eq]; simp [z0, w, euc2ProdToEuc4]; ring
        · change -Real.sin (θ_rot (euc4ToEuc2Prod (z0 + s • w)).1) * (z0 2 + s * w 2) +
            Real.cos (θ_rot (euc4ToEuc2Prod (z0 + s • w)).1) * (z0 3 + s * w 3) = _
          rw [hu', hθ_eq]; simp [z0, w, euc2ProdToEuc4]; ring
      have hda : HasDerivAt (fun s : ℝ => rotPre (z0 + s • w))
          (WithLp.toLp 2 ![(0 : ℝ), 0, Real.cos (α_tw t) * w2 + Real.sin (α_tw t) * w3,
            -Real.sin (α_tw t) * w2 + Real.cos (α_tw t) * w3]) 0 := by
        rw [hfun, hasDerivAt_iff_hasFDerivAt]
        have hpi : HasFDerivAt (fun s : ℝ => fun i : Fin 4 =>
            (![u_circ t 0, u_circ t 1, s * (Real.cos (α_tw t) * w2 + Real.sin (α_tw t) * w3),
              s * (-Real.sin (α_tw t) * w2 + Real.cos (α_tw t) * w3)] : Fin 4 → ℝ) i)
            (ContinuousLinearMap.pi fun i : Fin 4 =>
              ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
                ((![(0 : ℝ), 0, Real.cos (α_tw t) * w2 + Real.sin (α_tw t) * w3,
                  -Real.sin (α_tw t) * w2 + Real.cos (α_tw t) * w3] : Fin 4 → ℝ) i)) 0 := by
          rw [hasFDerivAt_pi]; intro i; fin_cases i
          · exact (hasDerivAt_const (0 : ℝ) _).hasFDerivAt
          · exact (hasDerivAt_const (0 : ℝ) _).hasFDerivAt
          · exact ((hasDerivAt_id (0 : ℝ)).mul_const (Real.cos (α_tw t) * w2 + Real.sin (α_tw t) * w3)).hasFDerivAt.congr_fderiv
              (by ext s; simp)
          · exact ((hasDerivAt_id (0 : ℝ)).mul_const (-Real.sin (α_tw t) * w2 + Real.cos (α_tw t) * w3)).hasFDerivAt.congr_fderiv
              (by ext s; simp)
        have h1 := (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp 0 hpi
        convert h1 using 1
        · funext s; ext i; rfl
        · apply ContinuousLinearMap.ext; intro s; ext i; fin_cases i <;> simp
      exact (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).unique hda
    -- Compute `fderiv (rotNormalMap (-m)) (H z0)` on coordinates `(0, 3)` (`H z0 0 = H z0 3 = 0`, so `∇θ_m` drops out!)!
    let ψ_ang : ℝ := if 0 < Real.sin t then multiBdyTwistAngle m ((1 - ε) * r₀ * Real.cos t) else 0
    have hfd_rN_03 : ∀ v : Euc4,
        (fderiv ℝ (rotNormalMap (-m)) (H z0) v) 0 = Real.cos ψ_ang * v 0 - Real.sin ψ_ang * v 3 ∧
        (fderiv ℝ (rotNormalMap (-m)) (H z0) v) 3 = Real.sin ψ_ang * v 0 + Real.cos ψ_ang * v 3 := by
      intro v
      have hHz0_0 : H z0 0 = 0 := by rw [hHz0]; rfl
      have hHz0_3 : H z0 3 = 0 := by rw [hHz0]; rfl
      have hHz0_1 : H z0 1 = (1 - ε) * r₀ * Real.cos t := by rw [hHz0]; change (1 - ε) * (r₀ * Real.cos t) = _; ring
      have hHz0_2_sgn : (0 < H z0 2 ↔ 0 < Real.sin t) := by
        rw [hHz0]
        change 0 < (1 - ε) * (1 - ((1 - ε) * (r₀ * Real.cos t)) ^ 2) /
          Real.sqrt (1 - (r₀ * Real.cos t) ^ 2 + ε ^ 2) * (r₀ * Real.sin t) ↔ 0 < Real.sin t
        have hc1 : 0 < (1 - ε) * (1 - ((1 - ε) * (r₀ * Real.cos t)) ^ 2) /
            Real.sqrt (1 - (r₀ * Real.cos t) ^ 2 + ε ^ 2) := by
          have hrc : |r₀ * Real.cos t| ≤ 1 := by
            rw [abs_mul, abs_of_pos (by linarith : 0 < r₀)]
            have := Real.abs_cos_le_one t; nlinarith [hr0_lt1]
          have hrc2 : (r₀ * Real.cos t) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (r₀ * Real.cos t)]
          have h1me : ((1 - ε) * (r₀ * Real.cos t)) ^ 2 < 1 := by
            have : |(1 - ε) * (r₀ * Real.cos t)| < 1 := by rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - ε)]; nlinarith
            rw [← sq_abs]; nlinarith [abs_nonneg ((1 - ε) * (r₀ * Real.cos t))]
          exact div_pos (mul_pos (by linarith) (by linarith)) (Real.sqrt_pos.mpr (by linarith [hε_sq_pos]))
        have hc2 : 0 < (1 - ε) * (1 - ((1 - ε) * (r₀ * Real.cos t)) ^ 2) /
            Real.sqrt (1 - (r₀ * Real.cos t) ^ 2 + ε ^ 2) * r₀ := mul_pos hc1 (by linarith)
        rw [← mul_assoc]
        exact mul_pos_iff_of_pos_left hc2
      -- Distinguish `0 < Real.sin t` vs `Real.sin t < 0` vs `Real.sin t = 0`!
      have hline : HasDerivAt (fun s : ℝ => H z0 + s • v) v 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (H z0)).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
      have h0 : H z0 + (0 : ℝ) • v = H z0 := by simp
      have hfd := hd_rN.hasFDerivAt; rw [← h0] at hfd
      have hcomp := hfd.comp_hasDerivAt 0 hline; rw [h0] at hcomp
      by_cases hgt : 0 < Real.sin t
      · have hHz2_pos : 0 < H z0 2 := hHz0_2_sgn.mpr hgt
        have hψ_eq : ψ_ang = multiBdyTwistAngle m ((1 - ε) * r₀ * Real.cos t) := if_pos hgt
        have hU : IsOpen {w : Euc4 | 0 < w 2} := isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
        have hev : (fun s : ℝ => rotNormalMap (-m) (H z0 + s • v)) =ᶠ[𝓝 (0 : ℝ)] fun s =>
            let θ := multiBdyTwistAngle m (H z0 1 + s * v 1)
            WithLp.toLp 2 ![Real.cos θ * (s * v 0) - Real.sin θ * (s * v 3), H z0 1 + s * v 1, H z0 2 + s * v 2,
              Real.sin θ * (s * v 0) + Real.cos θ * (s * v 3)] := by
          filter_upwards [hline.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa using hHz2_pos))] with s hs
          unfold rotNormalMap; rw [ite_eq_left (show 0 < (H z0 + s • v) 2 from hs)]
          have hneg : multiBdyTwistAngle (-m) ((H z0 + s • v) 1) = -multiBdyTwistAngle m (H z0 1 + s * v 1) := by
            rw [multiBdyTwistAngle_neg]; rfl
          ext i; fin_cases i
          · change Real.cos (multiBdyTwistAngle (-m) ((H z0 + s • v) 1)) * (H z0 0 + s * v 0) +
                Real.sin (multiBdyTwistAngle (-m) ((H z0 + s • v) 1)) * (H z0 3 + s * v 3) =
              Real.cos (multiBdyTwistAngle m (H z0 1 + s * v 1)) * (s * v 0) -
                Real.sin (multiBdyTwistAngle m (H z0 1 + s * v 1)) * (s * v 3)
            rw [hneg, Real.cos_neg, Real.sin_neg, hHz0_0, hHz0_3, zero_add, zero_add]; ring
          · rfl
          · rfl
          · change -Real.sin (multiBdyTwistAngle (-m) ((H z0 + s • v) 1)) * (H z0 0 + s * v 0) +
                Real.cos (multiBdyTwistAngle (-m) ((H z0 + s • v) 1)) * (H z0 3 + s * v 3) =
              Real.sin (multiBdyTwistAngle m (H z0 1 + s * v 1)) * (s * v 0) +
                Real.cos (multiBdyTwistAngle m (H z0 1 + s * v 1)) * (s * v 3)
            rw [hneg, Real.cos_neg, Real.sin_neg, hHz0_0, hHz0_3, zero_add, zero_add]; ring
        -- Compute coordinate 0 and 3 derivatives via product rule at `s = 0` (`s * v 0 = 0` kills `θ'`!)
        have hθs_da : DifferentiableAt ℝ (fun s => multiBdyTwistAngle m (H z0 1 + s * v 1)) 0 :=
          ((multiBdyTwistAngle_contDiff m).differentiable (by simp) _).comp 0
            ((differentiableAt_const _).add (differentiableAt_id.mul (differentiableAt_const _)))
        have hcos_da := Real.differentiable_cos.differentiableAt.comp 0 hθs_da
        have hsin_da := Real.differentiable_sin.differentiableAt.comp 0 hθs_da
        have hmul0 : ∀ (f : ℝ → ℝ) (c : ℝ), DifferentiableAt ℝ f 0 →
            HasDerivAt (fun s => f s * (s * c)) (f 0 * c) 0 := fun f c hf => by
          have h1 := hf.hasDerivAt.fun_mul ((hasDerivAt_id (0 : ℝ)).mul_const c)
          simpa using h1
        have hd0 := ((hmul0 _ (v 0) hcos_da).fun_sub (hmul0 _ (v 3) hsin_da)).congr_of_eventuallyEq
          (hev.mono fun s hs => congrArg (fun w : Euc4 => w 0) hs)
        have hd3 := ((hmul0 _ (v 0) hsin_da).fun_add (hmul0 _ (v 3) hcos_da)).congr_of_eventuallyEq
          (hev.mono fun s hs => congrArg (fun w : Euc4 => w 3) hs)
        have hc0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp_hasDerivAt 0
          (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl))).unique hd0
        have hc3 := ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp_hasDerivAt 0
          (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl))).unique hd3
        rw [hψ_eq, ← hHz0_1]
        simpa using And.intro hc0 hc3
      · have hψ_eq : ψ_ang = 0 := if_neg hgt
        -- When `Real.sin t ≤ 0`, either `Real.sin t < 0` (`H z0 2 < 0`, locally `id`) OR `Real.sin t = 0` (`|H z0 1| = (1-ε) r₀ > 1/2 > 1/4`, locally `id`)!
        have hev_id : rotNormalMap (-m) =ᶠ[𝓝 (H z0)] id := by
          by_cases hlt : Real.sin t < 0
          · have hHz2_neg : H z0 2 < 0 := by
              have hnot := hHz0_2_sgn.not.mpr hgt
              have hne : H z0 2 ≠ 0 := by
                rw [hHz0]
                change (1 - ε) * (1 - ((1 - ε) * (r₀ * Real.cos t)) ^ 2) /
                  Real.sqrt (1 - (r₀ * Real.cos t) ^ 2 + ε ^ 2) * (r₀ * Real.sin t) ≠ 0
                have hrc : |r₀ * Real.cos t| ≤ 1 := by
                  rw [abs_mul, abs_of_pos (by linarith only [hr0_gt] : 0 < r₀)]
                  nlinarith only [Real.abs_cos_le_one t, abs_nonneg (Real.cos t), hr0_gt, hr0_lt1]
                have hrc2 : (r₀ * Real.cos t) ^ 2 ≤ 1 := by
                  rw [← sq_abs]; nlinarith only [abs_nonneg (r₀ * Real.cos t), hrc]
                have h1me : ((1 - ε) * (r₀ * Real.cos t)) ^ 2 < 1 := by
                  have h1' : |(1 - ε) * (r₀ * Real.cos t)| < 1 := by
                    rw [abs_mul, abs_of_pos (by linarith only [hε_32] : 0 < 1 - ε)]
                    nlinarith only [hε0, hε_32, hrc, abs_nonneg (r₀ * Real.cos t)]
                  rw [← sq_abs]; nlinarith only [abs_nonneg ((1 - ε) * (r₀ * Real.cos t)), h1']
                have hnum : (1 - ε) * (1 - ((1 - ε) * (r₀ * Real.cos t)) ^ 2) ≠ 0 :=
                  (mul_pos (by linarith only [hε_32]) (by linarith only [h1me])).ne'
                have hden : Real.sqrt (1 - (r₀ * Real.cos t) ^ 2 + ε ^ 2) ≠ 0 :=
                  (Real.sqrt_pos.mpr (by linarith only [hrc2, hε_sq_pos])).ne'
                exact mul_ne_zero (div_ne_zero hnum hden) (mul_ne_zero (by linarith only [hr0_gt]) hlt.ne)
              exact lt_of_le_of_ne (not_lt.mp hnot) hne
            have hU : IsOpen {w : Euc4 | w 2 < 0} := isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const
            exact Filter.eventually_of_mem (hU.mem_nhds hHz2_neg) fun w hw => by unfold rotNormalMap; exact ite_eq_right (not_lt.mpr hw.le)
          · have hs0 : Real.sin t = 0 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
            have hcs1 : |Real.cos t| = 1 := by
              have hsq : Real.cos t ^ 2 = 1 := by nlinarith only [Real.cos_sq_add_sin_sq t, hs0]
              rw [← sq_abs] at hsq; nlinarith only [abs_nonneg (Real.cos t), hsq]
            have hfar : (1 / 4 : ℝ) < |H z0 1| := by
              rw [hHz0_1, abs_mul, abs_of_pos (by linarith only [hR_gt] : 0 < (1 - ε) * r₀), hcs1, mul_one]; linarith only [hR_gt]
            have hU : IsOpen {w : Euc4 | (1 / 4 : ℝ) < |w 1|} :=
              isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs
            exact Filter.eventually_of_mem (hU.mem_nhds hfar) fun w hw => rotNormalMap_eq_self_of_abs_ge (-m) hw.le
        rw [hev_id.fderiv_eq, fderiv_id, hψ_eq]; simp
    -- Now assemble `M_tw = Rot(+ψ_ang) * M(u_circ t)` and apply `rot_neg_alpha_convex_blend_det_pos`!
    set L0 := fderiv ℝ H z0
    set a0 := L0 (EuclideanSpace.single 2 1) 0
    set b0 := L0 (EuclideanSpace.single 3 1) 0
    set c0 := L0 (EuclideanSpace.single 2 1) 3
    set d0 := L0 (EuclideanSpace.single 3 1) 3
    set a_tw := Real.cos ψ_ang * a0 - Real.sin ψ_ang * c0
    set b_tw := Real.cos ψ_ang * b0 - Real.sin ψ_ang * d0
    set c_tw := Real.sin ψ_ang * a0 + Real.cos ψ_ang * c0
    set d_tw := Real.sin ψ_ang * b0 + Real.cos ψ_ang * d0
    have hdet_tw : 0 < a_tw * d_tw - b_tw * c_tw := by
      have h1 : a_tw * d_tw - b_tw * c_tw = a0 * d0 - b0 * c0 := by
        dsimp only [a_tw, b_tw, c_tw, d_tw]
        linear_combination (a0 * d0 - b0 * c0) * Real.cos_sq_add_sin_sq ψ_ang
      rw [h1]; exact hH_det_pos (u_circ t) (huc_Aann t)
    have hcs_tw : Real.cos (α_tw t) = a_tw / norm_c t ∧ Real.sin (α_tw t) = c_tw / norm_c t := by
      have hα1 := (hα_cs t).1; have hα2 := (hα_cs t).2
      change Real.cos (α t) = a0 / norm_c t at hα1
      change Real.sin (α t) = c0 / norm_c t at hα2
      by_cases hgt : 0 < Real.sin t
      · have hψ_eq : ψ_ang = multiBdyTwistAngle m ((1 - ε) * r₀ * Real.cos t) := if_pos hgt
        obtain ⟨h1, h2⟩ := hαtw_top t hgt
        rw [h1, h2, ← hψ_eq, Real.cos_add, Real.sin_add, hα1, hα2]
        constructor <;> (dsimp only [a_tw, c_tw]; ring)
      · have hψ_eq : ψ_ang = 0 := if_neg hgt
        obtain ⟨h1, h2⟩ := hαtw_bot t (not_lt.mp hgt)
        rw [h1, h2, hα1, hα2]
        dsimp only [a_tw, c_tw]; rw [hψ_eq]; simp
    have hM2_entries :
        fderiv ℝ H₂ z0 (EuclideanSpace.single 2 1) 0 = a_tw * Real.cos (α_tw t) - b_tw * Real.sin (α_tw t) ∧
        fderiv ℝ H₂ z0 (EuclideanSpace.single 3 1) 0 = a_tw * Real.sin (α_tw t) + b_tw * Real.cos (α_tw t) ∧
        fderiv ℝ H₂ z0 (EuclideanSpace.single 2 1) 3 = c_tw * Real.cos (α_tw t) - d_tw * Real.sin (α_tw t) ∧
        fderiv ℝ H₂ z0 (EuclideanSpace.single 3 1) 3 = c_tw * Real.sin (α_tw t) + d_tw * Real.cos (α_tw t) := by
      have he2 : EuclideanSpace.single (2 : Fin 4) (1 : ℝ) = WithLp.toLp 2 ![(0 : ℝ), 0, 1, 0] := by
        ext i; fin_cases i <;> simp [EuclideanSpace.single]
      have he3 : EuclideanSpace.single (3 : Fin 4) (1 : ℝ) = WithLp.toLp 2 ![(0 : ℝ), 0, 0, 1] := by
        ext i; fin_cases i <;> simp [EuclideanSpace.single]
      have hrot2 : fderiv ℝ rotPre z0 (EuclideanSpace.single 2 1) =
          Real.cos (α_tw t) • EuclideanSpace.single 2 1 + (-Real.sin (α_tw t)) • EuclideanSpace.single 3 1 := by
        rw [he2, hfd_rot_v 1 0]; ext i; fin_cases i <;> simp [EuclideanSpace.single]
      have hrot3 : fderiv ℝ rotPre z0 (EuclideanSpace.single 3 1) =
          Real.sin (α_tw t) • EuclideanSpace.single 2 1 + Real.cos (α_tw t) • EuclideanSpace.single 3 1 := by
        rw [he3, hfd_rot_v 0 1]; ext i; fin_cases i <;> simp [EuclideanSpace.single]
      rw [hchain]
      simp only [ContinuousLinearMap.comp_apply, hrot2, hrot3, map_add, map_smul]
      have h2_03 := hfd_rN_03 (L0 (EuclideanSpace.single 2 1))
      have h3_03 := hfd_rN_03 (L0 (EuclideanSpace.single 3 1))
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h2_03.1, h3_03.1]; dsimp only [a_tw, b_tw, a0, b0, c0, d0]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h2_03.1, h3_03.1]; dsimp only [a_tw, b_tw, a0, b0, c0, d0]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h2_03.2, h3_03.2]; dsimp only [c_tw, d_tw, a0, b0, c0, d0]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h2_03.2, h3_03.2]; dsimp only [c_tw, d_tw, a0, b0, c0, d0]; ring
    dsimp only [blendDet]
    rw [hM2_entries.1, hM2_entries.2.1, hM2_entries.2.2.1, hM2_entries.2.2.2]
    exact rot_neg_alpha_convex_blend_det_pos hdet_tw (hnorm_c_pos t) hcs_tw.1 hcs_tw.2
      (Real.cos_sq_add_sin_sq (α_tw t)) hχ.1 hχ.2
  -- Step 7: Pick `δ_b > 0` by compactness of `sphere 0 r₀ × [0, 1]` so `blendDet > 0` on `[r₀ - δ_b, r₀ + δ_b] × [0, 1]`!
  have hδb_ex : ∃ δ_b : ℝ, 0 < δ_b ∧ δ_b < min (ε ^ 2 / 128) (r_u_pad / 4) ∧
      ∀ u : Euc 2, r₀ - δ_b ≤ ‖u‖ → ‖u‖ ≤ r₀ + δ_b → ∀ χ ∈ Set.Icc (0 : ℝ) 1, 0 < blendDet (u, χ) := by
    have hK_cpt : IsCompact (Metric.sphere (0 : Euc 2) r₀ ×ˢ Set.Icc (0 : ℝ) 1) :=
      (isCompact_sphere (0 : Euc 2) r₀).prod isCompact_Icc
    have hopen_pos : IsOpen ((A_ann ×ˢ Set.univ) ∩ blendDet ⁻¹' Set.Ioi (0 : ℝ)) :=
      hblendDet_cont.isOpen_inter_preimage (hAann_open.prod isOpen_univ) isOpen_Ioi
    have hsub : Metric.sphere (0 : Euc 2) r₀ ×ˢ Set.Icc (0 : ℝ) 1 ⊆
        (A_ann ×ˢ Set.univ) ∩ blendDet ⁻¹' Set.Ioi (0 : ℝ) := fun q hq =>
      ⟨⟨⟨by rw [mem_sphere_zero_iff_norm.mp hq.1]; dsimp [r₀]; linarith,
         by rw [mem_sphere_zero_iff_norm.mp hq.1]; dsimp [r₀]; linarith⟩, trivial⟩,
       hblendDet_pos_circ q.1 hq.1 q.2 hq.2⟩
    obtain ⟨δ_t, hδt_pos, hδt_sub⟩ := hK_cpt.exists_thickening_subset_open hopen_pos hsub
    let δ_b : ℝ := min (δ_t / 2) (min (ε ^ 2 / 128) (r_u_pad / 4) / 2)
    have hδb_pos : 0 < δ_b := lt_min (half_pos hδt_pos) (half_pos (lt_min (by positivity) (by positivity)))
    refine ⟨δ_b, hδb_pos, lt_of_le_of_lt (min_le_right _ _) (half_lt_self (lt_min (by positivity) (by positivity))),
      fun u hu1 hu2 χ hχ => ?_⟩
    have hu_pos : 0 < ‖u‖ := by
      have : δ_b < ε ^ 2 / 128 := lt_of_le_of_lt (min_le_right _ _) (half_lt_self (lt_min (by positivity) (by positivity))) |>
        fun h => lt_of_lt_of_le h (min_le_left _ _)
      linarith [hr0_gt]
    let u0 : Euc 2 := (r₀ / ‖u‖) • u
    have hu0_S : u0 ∈ Metric.sphere (0 : Euc 2) r₀ := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hu_pos),
        div_mul_cancel₀ _ hu_pos.ne']
    have hdu : dist (u, χ) (u0, χ) < δ_t := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
      have hdiff : u - u0 = (1 - r₀ / ‖u‖) • u := by dsimp only [u0]; module
      have hEq : (1 - r₀ / ‖u‖) * ‖u‖ = ‖u‖ - r₀ := by field_simp [hu_pos.ne']
      have habs_mul : |1 - r₀ / ‖u‖| * ‖u‖ = |(1 - r₀ / ‖u‖) * ‖u‖| := by rw [abs_mul, abs_of_pos hu_pos]
      rw [hdiff, norm_smul, Real.norm_eq_abs, habs_mul, hEq]
      have habs : |‖u‖ - r₀| ≤ δ_b := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith [min_le_left (δ_t / 2) (min (ε ^ 2 / 128) (r_u_pad / 4) / 2)]
    exact (hδt_sub (Metric.mem_thickening_iff.mpr ⟨(u0, χ), ⟨hu0_S, hχ⟩, hdu⟩)).2
  obtain ⟨δ_b, hδb_pos, hδb_lt, hblendDet_band⟩ := hδb_ex
  have hδb_eps : δ_b < ε ^ 2 / 128 := lt_of_lt_of_le hδb_lt (min_le_left _ _)
  have hδb_pad : δ_b < r_u_pad / 4 := lt_of_lt_of_le hδb_lt (min_le_right _ _)
  have hru_le_eps : r_u_pad ≤ ε ^ 2 / 256 := min_le_right _ _
  have hH2_eq_E2 : ∀ z ∈ U_H, Φ_col (rotNormalMap m (H₂ z)) = E₂ z := fun z hz => by
    dsimp only [H₂, Function.comp_def]
    have hinv := rotNormalMap_inv (-m) (Φ_inv (E₂ z))
    simp only [neg_neg] at hinv
    rw [hinv]
    exact hΦinv_right _ (Set.image_mono (Metric.thickening_mono (by linarith only [hρc0] : ρ_c / 2 ≤ ρ_c) parabLensBdry4D)
      (hUH_maps hsgn_abs (rotPre z) (hUH_rot z hz)))
  have hH2_core_out : ∀ u ∈ A_ann, H₂ (euc2ProdToEuc4 (u, 0)) = embL u := fun u hu => by
    have hu1 : ‖u‖ ≤ 1 := by linarith only [hu.2, hru_le_eps, hε_sq_pos]
    have hE2u : E₂ (euc2ProdToEuc4 (u, 0)) = Φ_col (embL u) := by
      rw [hE2_core u (mem_closedBall_zero_iff.mpr hu1)]
      exact hg_col u (hD2V (mem_closedBall_zero_iff.mpr hu1)) (by linarith only [hu.1, hru_le_eps, hε_sq_pos])
    dsimp only [H₂, Function.comp_def]
    rw [hE2u, hΦinv_left (embL u) (Metric.thickening_mono (by linarith only [hρc0]) _
      (hembL_thick u (by linarith only [hu.1, hru_le_eps, hε_sq_pos]) hu1))]
    unfold rotNormalMap; split_ifs <;> (ext i; fin_cases i <;> simp [embL])
  exact ⟨m, r_u_pad, δ_b, E₂, H₂, hrupad_pos, hru_le_eps, hδb_pos, hδb_eps, hδb_pad,
    hE2_sm, hE2_core, hE2_bij, hH2_sm, fun z h1 h2 h3 => hH2_eq_E2 z ⟨h1, h2, h3⟩,
    fun u h1 h2 => hH2_core_out u ⟨h1, h2⟩, hblendDet_band⟩

set_option maxHeartbeats 800000 in
/-- **Step 4.2 (`exists_aligned_framing_on_lens_4d`)**:
Given the generic immersed disc `g : Euc 2 → M` agreeing with `Φ_col ∘ embL` on `{1 - ε²/8 ≤ ‖u‖}`,
invokes `exists_unwound_framing_and_band_4d` and blends smoothly into `Φ_col ∘ rotNormalMap m`
across `{r_0 - δ_b ≤ ‖u‖ ≤ r_0 + δ_b}` (`r_0 = 1 - ε²/32`)! -/
lemma exists_aligned_framing_on_lens_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) {δ_1 : ControlRadius}
    {K_fill : Set M} (hK_fill : IsClosed K_fill)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ min (ρ_c / 64) (1 / 32))
    {V : Set (Euc 2)} (hV : IsOpen V) (hD2V : Metric.closedBall (0 : Euc 2) 1 ⊆ V)
    {g : Euc 2 → M} (hg_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g V)
    (hg_col : ∀ u ∈ V, 1 - ε ^ 2 / 8 ≤ ‖u‖ →
      g u = Φ_col (WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε u 0, lensInnerMap ε u 1, 0]))
    (hg_disj : Disjoint (g '' Metric.closedBall (0 : Euc 2) 1) (K_fill ∪ Φ_col '' parabLensBdry4D))
    (hg_small : HasControlDiameter r δ_1 (g '' Metric.closedBall (0 : Euc 2) 1))
    (hg_imm : ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldImmersionAt 2 4 g x) :
    let r₀ : ℝ := 1 - ε ^ 2 / 32
    ∃ (m : ℤ) (δ_b η_f : ℝ) (E_bl : Euc4 → M),
      0 < δ_b ∧ δ_b < ε ^ 2 / 128 ∧ 0 < η_f ∧ η_f ≤ min (ρ_c / 8) 1 ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_bl
        {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < r₀ + 2 * δ_b ∧ ‖(euc4ToEuc2Prod z).2‖ < 2 * η_f} ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) (r₀ + δ_b),
        E_bl (euc2ProdToEuc4 (u, 0)) = g u) ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ r₀ + δ_b → ‖(euc4ToEuc2Prod z).2‖ ≤ η_f →
        Function.Bijective (fderiv ℝ (chartAt Euc4 (E_bl z) ∘ E_bl) z)) ∧
      (∀ z : Euc4, r₀ + δ_b ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < r₀ + 2 * δ_b →
        ‖(euc4ToEuc2Prod z).2‖ < 2 * η_f →
        E_bl z = Φ_col (rotNormalMap m (WithLp.toLp 2 ![z 2, lensInnerMap ε (euc4ToEuc2Prod z).1 0,
          lensInnerMap ε (euc4ToEuc2Prod z).1 1, z 3]))) ∧
      Disjoint (E_bl '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ r₀ + δ_b ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ η_f})
        (K_fill ∪ Φ_col '' parabLensBdry4D) ∧
      HasControlDiameter r δ_1
        (E_bl '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ r₀ + δ_b ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ η_f}) := by
  classical
  have hε_rho : ε ≤ ρ_c / 64 := hε_le.trans (min_le_left _ _)
  have hε_32 : ε ≤ 1 / 32 := hε_le.trans (min_le_right _ _)
  have hε1 : ε < 1 / 8 := by linarith only [hε_32]
  have hε_sq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hε_sq_small : ε ^ 2 < 1 / 100 := by nlinarith only [hε0, hε_32]
  let r₀ : ℝ := 1 - ε ^ 2 / 32
  have hr0_gt : 3 / 4 < r₀ := by dsimp [r₀]; linarith only [hε_sq_small]
  have hr0_lt1 : r₀ < 1 := by dsimp [r₀]; linarith only [hε_sq_pos]
  let embL : Euc 2 → Euc4 := fun u => WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε u 0, lensInnerMap ε u 1, 0]
  have hembL_dom : ∀ u : Euc 2, ‖u‖ ≤ 1 → u 0 ^ 2 < 1 + ε ^ 2 ∧ ((1 - ε) * u 0) ^ 2 < 1 := fun u hu => by
    have hu0 : |u 0| ≤ 1 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u (0 : Fin 2) : |u 0| ≤ ‖u‖).trans hu
    constructor
    · rw [← sq_abs (u 0)]; nlinarith only [abs_nonneg (u 0), hu0, hε_sq_pos]
    · have h1 : |(1 - ε) * u 0| < 1 := by rw [abs_mul, abs_of_pos (by linarith only [hε_32] : 0 < 1 - ε)]; nlinarith only [hε0, hε_32, hu0, abs_nonneg (u 0)]
      rw [← sq_abs]; nlinarith only [abs_nonneg ((1 - ε) * u 0), h1]
  have hembL_thick : ∀ u : Euc 2, 1 - ε ^ 2 ≤ ‖u‖ → ‖u‖ ≤ 1 →
      embL u ∈ Metric.thickening (ρ_c / 4) parabLensBdry4D := fun u hu1 hu2 => by
    have hp_lens : lensInnerMap ε u ∈ parabLens2D := by
      have h := lensInnerMap_mem_intLens hε0 (by linarith only [hε1]) (mem_closedBall_zero_iff.mpr hu2)
      exact ⟨h.1.le, h.2.1.le, h.2.2.le⟩
    have hout : lensInnerMap ε u ∉ lensInnerMap ε '' Metric.ball (0 : Euc 2) (1 - ε ^ 2) := by
      rintro ⟨v, hv, hEq⟩
      have hvu := lensInnerMap_injOn hε0 (by linarith only [hε1])
        (hembL_dom v (by have := mem_ball_zero_iff.mp hv; linarith only [this, hε_sq_pos]))
        (hembL_dom u hu2) hEq
      have : ‖u‖ < 1 - ε ^ 2 := by rw [← hvu]; exact mem_ball_zero_iff.mp hv
      linarith only [hu1, this]
    obtain ⟨q, hq, hpq⟩ := lensInnerMap_compl_close_bdry hε0 hε1 hp_lens hout
    refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0], ⟨rfl, rfl, hq.1, hq.2⟩, ?_⟩
    have hdist : dist (embL u) (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) = dist (lensInnerMap ε u) q := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsq : ‖embL u - WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]‖ ^ 2 = ‖lensInnerMap ε u - q‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]; simp [embL]
      nlinarith only [hsq, norm_nonneg (embL u - WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]), norm_nonneg (lensInnerMap ε u - q)]
    rw [hdist]; linarith only [hpq, hε_rho, hρc0]
  have hBdry_cpt : IsCompact (Φ_col '' parabLensBdry4D) :=
    isCompact_parabLensBdry4D.image_of_continuousOn
      (hΦ_sm.continuousOn.mono fun q hq => Metric.mem_thickening_iff.mpr ⟨q, hq, by simpa using hρc0⟩)
  have hObs_cl : IsClosed (K_fill ∪ Φ_col '' parabLensBdry4D) := hK_fill.union hBdry_cpt.isClosed
  obtain ⟨m, r_u_pad, δ_b, E₂, H₂, hrupad_pos, hru_le_eps, hδb_pos, hδb_eps, hδb_pad,
    hE2_sm, hE2_core, hE2_bij, hH2_sm, hH2_eq_E2, hH2_core, hblendDet_band⟩ :=
    exists_unwound_framing_and_band_4d hr hK_fill hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hε0 hε_le
      hV hD2V hg_sm hg_col hg_disj hg_small hg_imm
  let U_H : Set Euc4 :=
    {z : Euc4 | 1 - ε ^ 2 / 16 - r_u_pad < ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ < 1 - ε ^ 2 / 64 + r_u_pad ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}
  have hUH_open : IsOpen U_H :=
    (isOpen_lt continuous_const (continuous_fst.comp euc4ToEuc2Prod_contDiff.continuous).norm).inter
      ((isOpen_lt (continuous_fst.comp euc4ToEuc2Prod_contDiff.continuous).norm continuous_const).inter
        (isOpen_lt (continuous_snd.comp euc4ToEuc2Prod_contDiff.continuous).norm continuous_const))
  let A_ann : Set (Euc 2) := {u : Euc 2 | 1 - ε ^ 2 / 16 - r_u_pad < ‖u‖ ∧ ‖u‖ < 1 - ε ^ 2 / 64 + r_u_pad}
  have hAann_open : IsOpen A_ann :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  -- Step 8: Define the blended map `E_bl` and choose uniform normal fiber thickness `η_f`!
  let χ_rad : Euc4 → ℝ := fun z => Real.smoothTransition ((‖(euc4ToEuc2Prod z).1‖ - (r₀ - δ_b)) / (2 * δ_b))
  let H_flat : Euc4 → Euc4 := fun z =>
    WithLp.toLp 2 ![z 2, lensInnerMap ε (euc4ToEuc2Prod z).1 0, lensInnerMap ε (euc4ToEuc2Prod z).1 1, z 3]
  let H_blend : Euc4 → Euc4 := fun z => (1 - χ_rad z) • H₂ z + χ_rad z • H_flat z
  let E_bl : Euc4 → M := fun z =>
    if ‖(euc4ToEuc2Prod z).1‖ ≤ r₀ - δ_b then E₂ z else Φ_col (rotNormalMap m (H_blend z))
  -- Check `H_blend` smoothness and bijective differential along `{r₀ - δ_b ≤ ‖u‖ ≤ r₀ + 2 * δ_b, v = 0}`!
  have hHflat_sm : ContDiffOn ℝ ∞ H_flat U_H := by
    have hz : ∀ k : Fin 4, ContDiffOn ℝ ∞ (fun z : Euc4 => z k) U_H := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffOn
    have hL : ContDiffOn ℝ ∞ (fun z : Euc4 => lensInnerMap ε (euc4ToEuc2Prod z).1) U_H :=
      (lensInnerMap_contDiffOn hε0).comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff).contDiffOn fun z hz => by
        have hu1 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 := by linarith only [hz.2.1, hru_le_eps, hε_sq_pos]
        exact (hembL_dom _ hu1).1
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun k => by
      fin_cases k
      · exact hz 2
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hL
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hL
      · exact hz 3)
  have hχ_sm : ContDiffOn ℝ ∞ χ_rad U_H := by
    have hne0 : ∀ z ∈ U_H, (euc4ToEuc2Prod z).1 ≠ 0 := fun z hz => by
      have : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith only [hz.1, hru_le_eps, hε_sq_small]
      exact norm_pos_iff.mp this
    have hn_sm : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) U_H :=
      fun z hz => ((contDiffAt_norm ℝ (hne0 z hz)).comp z (contDiff_fst.comp euc4ToEuc2Prod_contDiff).contDiffAt).contDiffWithinAt
    exact Real.smoothTransition.contDiff.comp_contDiffOn ((hn_sm.sub contDiffOn_const).div_const (2 * δ_b))
  have hHbl_sm : ContDiffOn ℝ ∞ H_blend U_H :=
    ((contDiffOn_const.sub hχ_sm).smul hH2_sm).add (hχ_sm.smul hHflat_sm)
  -- At `v = 0` on `A_ann`: `H₂ (u, 0) = embL u = H_flat (u, 0)`, hence `H_blend (u, 0) = embL u`!
  have hHflat_core : ∀ u : Euc 2, H_flat (euc2ProdToEuc4 (u, 0)) = embL u := fun u => by
    ext i; fin_cases i <;> rfl
  have hHbl_core : ∀ u ∈ A_ann, H_blend (euc2ProdToEuc4 (u, 0)) = embL u := fun u hu => by
    dsimp only [H_blend]; rw [hH2_core u hu.1 hu.2, hHflat_core u]; module
  -- Bijectivity of `fderiv ℝ H_blend (u, 0)` on `{r₀ - δ_b ≤ ‖u‖ ≤ r₀ + 2 * δ_b}`!
  have hHbl_bij_core : ∀ u : Euc 2, r₀ - δ_b ≤ ‖u‖ → ‖u‖ ≤ r₀ + 2 * δ_b →
      Function.Bijective (fderiv ℝ H_blend (euc2ProdToEuc4 (u, 0))) := by
    intro u hu1 hu2
    have hu_A : u ∈ A_ann := ⟨by dsimp [r₀] at hu1; linarith only [hu1, hδb_eps, hrupad_pos, hε_sq_pos],
      by dsimp [r₀] at hu2; linarith only [hu2, hδb_eps, hrupad_pos, hε_sq_pos]⟩
    let z0 := euc2ProdToEuc4 (u, 0)
    have hz0_UH : z0 ∈ U_H := ⟨by simpa [z0] using hu_A.1, by simpa [z0] using hu_A.2, by simp [z0]⟩
    have hfd_eq := fderiv_convex_blend_at_core
      ((hH2_sm.contDiffAt (hUH_open.mem_nhds hz0_UH)).differentiableAt (by simp))
      ((hHflat_sm.contDiffAt (hUH_open.mem_nhds hz0_UH)).differentiableAt (by simp))
      ((hχ_sm.contDiffAt (hUH_open.mem_nhds hz0_UH)).differentiableAt (by simp))
      ((hH2_core u hu_A.1 hu_A.2).trans (hHflat_core u).symm)
    -- Directional derivatives of `H_blend` along `e₀, e₁` at `z0` equal `(0, fderiv L_in u, 0)`!
    have hu1_le : ‖u‖ ≤ 1 := by dsimp [r₀] at hu2; linarith only [hu2, hδb_eps, hε_sq_pos]
    have hL_bij := lensInnerMap_bijective_fderiv hε0 (by linarith only [hε1]) (hembL_dom u hu1_le).1 (hembL_dom u hu1_le).2
    have hdir_u : ∀ k : Fin 2, fderiv ℝ H_blend z0 (EuclideanSpace.single ⟨k.1, by omega⟩ 1) =
        WithLp.toLp 2 ![(0 : ℝ), fderiv ℝ (lensInnerMap ε) u (EuclideanSpace.single k 1) 0,
          fderiv ℝ (lensInnerMap ε) u (EuclideanSpace.single k 1) 1, 0] := fun k => by
      let ek : Euc4 := EuclideanSpace.single ⟨k.1, by omega⟩ 1
      let ek2 : Euc 2 := EuclideanSpace.single k 1
      have hd_bl := (hHbl_sm.contDiffAt (hUH_open.mem_nhds hz0_UH)).differentiableAt (by simp)
      have hline : HasDerivAt (fun s : ℝ => z0 + s • ek) ek 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) z0).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const ek)
      have h0 : z0 + (0 : ℝ) • ek = z0 := by simp
      have hfd := hd_bl.hasFDerivAt; rw [← h0] at hfd
      have hcomp := (hfd.comp_hasDerivAt 0 hline); rw [h0] at hcomp
      have hev : (fun s : ℝ => H_blend (z0 + s • ek)) =ᶠ[𝓝 (0 : ℝ)] fun s => embL (u + s • ek2) := by
        have hopen_s : IsOpen {s : ℝ | u + s • ek2 ∈ A_ann} :=
          hAann_open.preimage (continuous_const.add (continuous_id.smul continuous_const))
        filter_upwards [hopen_s.mem_nhds (by simpa using hu_A)] with s hs
        have hpt : z0 + s • ek = euc2ProdToEuc4 (u + s • ek2, 0) := by
          ext i; fin_cases k <;> fin_cases i <;> simp [z0, ek, ek2, euc2ProdToEuc4, EuclideanSpace.single]
        rw [hpt, hHbl_core _ hs]
      have hUdom : IsOpen {w : Euc 2 | w 0 ^ 2 < 1 + ε ^ 2} :=
        isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2) continuous_const
      have hd_L : DifferentiableAt ℝ (lensInnerMap ε) u :=
        ((lensInnerMap_contDiffOn hε0).contDiffAt (hUdom.mem_nhds (hembL_dom u hu1_le).1)).differentiableAt (by simp)
      have hline2 : HasDerivAt (fun s : ℝ => u + s • ek2) ek2 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) u).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const ek2)
      have h02 : u + (0 : ℝ) • ek2 = u := by simp
      have hd_L' := hd_L.hasFDerivAt; rw [← h02] at hd_L'
      have hcomp2 := hd_L'.comp_hasDerivAt 0 hline2; rw [h02] at hcomp2
      have hda_emb : HasDerivAt (fun s : ℝ => embL (u + s • ek2))
          (WithLp.toLp 2 ![(0 : ℝ), fderiv ℝ (lensInnerMap ε) u ek2 0, fderiv ℝ (lensInnerMap ε) u ek2 1, 0]) 0 := by
        rw [hasDerivAt_iff_hasFDerivAt]
        have hpi : HasFDerivAt (fun s : ℝ => fun i : Fin 4 => embL (u + s • ek2) i)
            (ContinuousLinearMap.pi fun i : Fin 4 =>
              ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
                ((![(0 : ℝ), fderiv ℝ (lensInnerMap ε) u ek2 0, fderiv ℝ (lensInnerMap ε) u ek2 1, 0] : Fin 4 → ℝ) i)) 0 := by
          rw [hasFDerivAt_pi]; intro i; fin_cases i
          · exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasFDerivAt
          · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hcomp2).hasFDerivAt
          · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hcomp2).hasFDerivAt
          · exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasFDerivAt
        have h1 := (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp 0 hpi
        convert h1 using 1
        · funext s; ext i; rfl
        · apply ContinuousLinearMap.ext; intro s; ext i; fin_cases i <;> simp
      exact (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).unique
        (hda_emb.congr_of_eventuallyEq hev)
    have hdir_u0 : fderiv ℝ H_blend z0 (EuclideanSpace.single (0 : Fin 4) 1) =
        WithLp.toLp 2 ![(0 : ℝ), fderiv ℝ (lensInnerMap ε) u (EuclideanSpace.single 0 1) 0,
          fderiv ℝ (lensInnerMap ε) u (EuclideanSpace.single 0 1) 1, 0] := hdir_u 0
    have hdir_u1 : fderiv ℝ H_blend z0 (EuclideanSpace.single (1 : Fin 4) 1) =
        WithLp.toLp 2 ![(0 : ℝ), fderiv ℝ (lensInnerMap ε) u (EuclideanSpace.single 1 1) 0,
          fderiv ℝ (lensInnerMap ε) u (EuclideanSpace.single 1 1) 1, 0] := hdir_u 1
    -- Normal `2×2` block of `fderiv H_flat z0` is `I₂`, so normal `2×2` block of `fderiv H_blend z0` has `det > 0`!
    have hHf_v : ∀ (k : Fin 4) (j : Fin 4), (k = 2 ∨ k = 3) → (j = 0 ∨ j = 3) →
        fderiv ℝ H_flat z0 (EuclideanSpace.single k 1) j =
          if (k = 2 ∧ j = 0) ∨ (k = 3 ∧ j = 3) then 1 else 0 := by
      intro k j hk hj
      have hproj_eq : ∀ w : Euc4, H_flat w j = if j = 0 then w 2 else w 3 := fun w => by
        rcases hj with rfl | rfl <;> rfl
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp z0
        ((hHflat_sm.contDiffAt (hUH_open.mem_nhds hz0_UH)).differentiableAt (by simp)).hasFDerivAt).fderiv
      have h2 : fderiv ℝ (fun w => H_flat w j) z0 =
          if j = 0 then EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4) else EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4) := by
        have hEq : (fun w => H_flat w j) = fun w => (if j = 0 then EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
            else EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) w := funext fun w => by
          rw [hproj_eq w]; split_ifs <;> rfl
        rw [hEq, ContinuousLinearMap.fderiv]
      have h3 := congrArg (fun L : Euc4 →L[ℝ] ℝ => L (EuclideanSpace.single k 1)) (h1.symm.trans h2)
      rcases hk with rfl | rfl <;> rcases hj with rfl | rfl <;> simpa [EuclideanSpace.single] using h3
    have hHf20 : fderiv ℝ H_flat z0 (EuclideanSpace.single 2 1) 0 = 1 := by
      simpa using hHf_v 2 0 (Or.inl rfl) (Or.inl rfl)
    have hHf33 : fderiv ℝ H_flat z0 (EuclideanSpace.single 3 1) 3 = 1 := by
      simpa using hHf_v 3 3 (Or.inr rfl) (Or.inr rfl)
    have hHf30 : fderiv ℝ H_flat z0 (EuclideanSpace.single 3 1) 0 = 0 := by
      simpa using hHf_v 3 0 (Or.inr rfl) (Or.inl rfl)
    have hHf23 : fderiv ℝ H_flat z0 (EuclideanSpace.single 2 1) 3 = 0 := by
      simpa using hHf_v 2 3 (Or.inl rfl) (Or.inr rfl)
    have hdet_pos : 0 < fderiv ℝ H_blend z0 (EuclideanSpace.single 2 1) 0 *
        fderiv ℝ H_blend z0 (EuclideanSpace.single 3 1) 3 -
        fderiv ℝ H_blend z0 (EuclideanSpace.single 3 1) 0 *
        fderiv ℝ H_blend z0 (EuclideanSpace.single 2 1) 3 := by
      change 0 < fderiv ℝ (fun z => (1 - χ_rad z) • H₂ z + χ_rad z • H_flat z) z0 (EuclideanSpace.single 2 1) 0 * _ - _
      rw [hfd_eq]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, hHf20, hHf33, hHf30, hHf23, mul_one, mul_zero, add_zero]
      by_cases hle : ‖u‖ ≤ r₀ + δ_b
      · exact hblendDet_band u hu1 hle (χ_rad z0) ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      · push Not at hle
        have hχ1 : χ_rad z0 = 1 := by
          dsimp only [χ_rad, z0]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          exact Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by linarith only [hle]))
        rw [hχ1]; norm_num
    refine bijective_of_block_normal_det_ne_zero (fderiv ℝ H_blend z0)
      ⟨by rw [hdir_u0]; rfl, by rw [hdir_u0]; rfl⟩
      ⟨by rw [hdir_u1]; rfl, by rw [hdir_u1]; rfl⟩ ?_ hdet_pos.ne'
    intro a b h1 h2
    rw [hdir_u0, hdir_u1] at h1 h2
    have hL_zero : fderiv ℝ (lensInnerMap ε) u (WithLp.toLp 2 ![a, b]) = 0 := by
      have hexp : (WithLp.toLp 2 ![a, b] : Euc 2) =
          a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 := by
        ext i; fin_cases i <;> simp [EuclideanSpace.single]
      rw [hexp, map_add, map_smul, map_smul]
      ext i; fin_cases i
      · simpa using h1
      · simpa using h2
    have hab0 := (injective_iff_map_eq_zero _).mp hL_bij.1 (WithLp.toLp 2 ![a, b]) hL_zero
    exact ⟨by simpa using congrArg (fun w : Euc 2 => w 0) hab0, by simpa using congrArg (fun w : Euc 2 => w 1) hab0⟩
  -- Step 9: Compactness choice of `η_f ∈ (0, min (ρ_c / 8) (1 / 2)]`!
  let A_bl : Set (Euc 2) := {u : Euc 2 | r₀ - δ_b ≤ ‖u‖ ∧ ‖u‖ ≤ r₀ + 2 * δ_b}
  have hAbl_cpt : IsCompact A_bl := (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (fun u hu => mem_closedBall_zero_iff.mpr (by dsimp only [A_bl, r₀] at hu; linarith only [hu.2, hδb_eps, hε_sq_pos]))
  have hAbl_Aann : A_bl ⊆ A_ann := fun u hu =>
    ⟨by dsimp only [A_bl, r₀] at hu; linarith only [hu.1, hδb_eps, hrupad_pos, hε_sq_pos],
     by dsimp only [A_bl, r₀] at hu; linarith only [hu.2, hδb_eps, hrupad_pos, hε_sq_pos]⟩
  have hrot_maps_open : IsOpen (Metric.thickening (ρ_c / 2) parabLensBdry4D ∩
      rotNormalMap m ⁻¹' Metric.thickening ρ_c parabLensBdry4D) :=
    (rotNormalMap_contDiffOn m (by linarith only [hρc1])).continuousOn.isOpen_inter_preimage Metric.isOpen_thickening Metric.isOpen_thickening
  have hdet_cont_bl : ContinuousOn (fun z => LinearMap.det (fderiv ℝ H_blend z).toLinearMap) U_H := by
    have hfd_c := hHbl_sm.continuousOn_fderiv_of_isOpen hUH_open (by simp)
    have hdet_clm : Continuous (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) := by
      have hmat : (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) =
          fun L => Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap) := funext fun L => by rw [LinearMap.det_toMatrix]
      rw [hmat]; simp_rw [Matrix.det_apply']
      refine continuous_finsetSum _ fun σ _ => continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)
      have hentry : (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap (σ i) i) =
          fun L => (L ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i)) (σ i) := by
        funext L; rw [LinearMap.toMatrix_apply]; rfl
      rw [hentry]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (σ i)).continuous.comp
        (ContinuousLinearMap.apply ℝ Euc4 ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i)).continuous
    exact hdet_clm.comp_continuousOn hfd_c
  let W_good : Set Euc4 :=
    (U_H ∩ H_blend ⁻¹' (Metric.thickening (ρ_c / 2) parabLensBdry4D ∩
      rotNormalMap m ⁻¹' Metric.thickening ρ_c parabLensBdry4D)) ∩
    (U_H ∩ (fun z => LinearMap.det (fderiv ℝ H_blend z).toLinearMap) ⁻¹' {x : ℝ | x ≠ 0})
  have hWgood_open : IsOpen W_good :=
    (hHbl_sm.continuousOn.isOpen_inter_preimage hUH_open hrot_maps_open).inter
      (hdet_cont_bl.isOpen_inter_preimage hUH_open (isOpen_ne (x := (0 : ℝ))))
  have hAbl_Wgood : euc2ProdToEuc4 '' (A_bl ×ˢ {(0 : Euc 2)}) ⊆ W_good := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv0⟩, rfl⟩
    have hv0' : v = 0 := Set.mem_singleton_iff.mp hv0
    subst hv0'
    have hu_A := hAbl_Aann hu
    have hz_UH : euc2ProdToEuc4 (u, 0) ∈ U_H := ⟨by simpa using hu_A.1, by simpa using hu_A.2, by simp⟩
    have hbl_eq : H_blend (euc2ProdToEuc4 (u, 0)) = embL u := hHbl_core u hu_A
    have hemb_half : embL u ∈ Metric.thickening (ρ_c / 2) parabLensBdry4D :=
      Metric.thickening_mono (by linarith only [hρc0] : ρ_c / 4 ≤ ρ_c / 2) parabLensBdry4D
        (hembL_thick u (by dsimp only [A_bl, r₀] at hu; linarith only [hu.1, hδb_eps, hε_sq_pos])
          (by dsimp only [A_bl, r₀] at hu; linarith only [hu.2, hδb_eps, hε_sq_pos]))
    have hrot_fix : rotNormalMap m (embL u) = embL u := by
      unfold rotNormalMap; split_ifs <;> (ext i; fin_cases i <;> simp [embL])
    refine ⟨⟨hz_UH, ?_, ?_⟩, hz_UH, ?_⟩
    · show H_blend (euc2ProdToEuc4 (u, 0)) ∈ Metric.thickening (ρ_c / 2) parabLensBdry4D
      rw [hbl_eq]; exact hemb_half
    · show rotNormalMap m (H_blend (euc2ProdToEuc4 (u, 0))) ∈ Metric.thickening ρ_c parabLensBdry4D
      rw [hbl_eq, hrot_fix]; exact Metric.thickening_mono (by linarith only [hρc0] : ρ_c / 2 ≤ ρ_c) parabLensBdry4D hemb_half
    · exact det_ne_zero_of_bijective4D (hHbl_bij_core u hu.1 hu.2)
  obtain ⟨r_bl, hrbl_pos, hrbl_sub⟩ := ((hAbl_cpt.prod isCompact_singleton).image euc2ProdToEuc4_contDiff.continuous).exists_thickening_subset_open
    hWgood_open hAbl_Wgood
  -- Also ensure `E_bl` avoids `K_fill ∪ Φ_col '' parabLensBdry4D` and stays `< ε_ctrl` from `g`!
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hD1_univ_cpt : IsCompact (Set.univ : Set ClosedD2) := isCompact_univ
  obtain ⟨ε_ctrl, hεctrl_pos, hεctrl_sub⟩ :=
    exists_c0_margin_preserve_hasControlDiameter hr hD1_univ_cpt
      (continuousOn_iff_continuous_restrict.mp (hg_sm.continuousOn.mono hD2V))
      (by convert hg_small using 1; ext y; simp [Set.restrict])
  obtain ⟨ε_obs, hεobs_pos, hεobs_sub⟩ :=
    ((isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn (hg_sm.continuousOn.mono hD2V)).exists_thickening_subset_open
      hObs_cl.isOpen_compl (Set.subset_compl_iff_disjoint_right.mpr hg_disj)
  let ε_c0 : ℝ := min ε_ctrl ε_obs
  have hεc0_pos : 0 < ε_c0 := lt_min hεctrl_pos hεobs_pos
  -- Choose `η_f > 0` so `2 * η_f < min r_bl (min (ρ_c / 4) 1)` AND `dist (E_bl (u, v)) (g u) < ε_c0` on `{‖u‖ ≤ r₀ + δ_b, ‖v‖ ≤ η_f}`!
  let η_cap : ℝ := min (r_bl / 3) (min (ρ_c / 8) (1 / 2))
  have hηcap_pos : 0 < η_cap := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hEbl_sm_cap : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_bl
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < r₀ + 2 * δ_b ∧ ‖(euc4ToEuc2Prod z).2‖ < 2 * η_cap} := by
    intro z hz
    have hv_rbl : ‖(euc4ToEuc2Prod z).2‖ < r_bl := by
      have := min_le_left (r_bl / 3) (min (ρ_c / 8) (1 / 2)); dsimp [η_cap] at hz; linarith
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < r₀ - δ_b
    · have hU : IsOpen {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < r₀ - δ_b} :=
        isOpen_lt (continuous_fst.comp euc4ToEuc2Prod_contDiff.continuous).norm continuous_const
      have hev : E_bl =ᶠ[𝓝 z] E₂ := Filter.eventually_of_mem (hU.mem_nhds hlt) fun w hw => by
        dsimp only [E_bl]; exact if_pos hw.le
      exact (hE2_sm.contMDiffAt.congr_of_eventuallyEq hev).contMDiffWithinAt
    · push Not at hlt
      -- On `r₀ - δ_b ≤ ‖u‖ < r₀ + 2 * δ_b` and `‖v‖ < 2 * η_cap`: `z ∈ W_good`, and on an open nhd of `z`
      -- (even for `‖u‖ = r₀ - δ_b`!), `E_bl` agrees with `Φ_col ∘ rotNormalMap m ∘ H_blend`!
      have hz_Abl : (euc4ToEuc2Prod z).1 ∈ A_bl := ⟨hlt, hz.1.le⟩
      have hz_W : z ∈ W_good := by
        apply hrbl_sub; refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0),
          ⟨((euc4ToEuc2Prod z).1, 0), ⟨hz_Abl, rfl⟩, rfl⟩, ?_⟩
        rw [dist_eq_norm]
        have hsq : ‖z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)‖ ^ 2 = ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [euc2ProdToEuc4, euc4ToEuc2Prod]
        have hEq : ‖z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)‖ = ‖(euc4ToEuc2Prod z).2‖ := by
          nlinarith [norm_nonneg (z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)), norm_nonneg (euc4ToEuc2Prod z).2]
        rw [hEq]; exact hv_rbl
      have hev : E_bl =ᶠ[𝓝 z] (Φ_col ∘ rotNormalMap m ∘ H_blend) := by
        filter_upwards [hWgood_open.mem_nhds hz_W] with w hw
        dsimp only [E_bl]; split_ifs with hwle
        · have hχ0 : χ_rad w = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [hwle]) (by positivity))
          have hbl_w : H_blend w = H₂ w := by dsimp only [H_blend]; rw [hχ0]; simp
          change E₂ w = Φ_col (rotNormalMap m (H_blend w))
          rw [hbl_w]; exact (hH2_eq_E2 w hw.1.1.1 hw.1.1.2.1 hw.1.1.2.2).symm
        · rfl
      have hcomp_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_col ∘ rotNormalMap m ∘ H_blend) z := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ H_blend z :=
          (hHbl_sm.contDiffAt (hUH_open.mem_nhds hz_W.1.1)).contMDiffAt
        have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (rotNormalMap m) (H_blend z) :=
          ((rotNormalMap_contDiffOn m (by linarith)).contDiffAt (Metric.isOpen_thickening.mem_nhds hz_W.1.2.1)).contMDiffAt
        have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (rotNormalMap m (H_blend z)) :=
          hΦ_sm.contMDiffAt (Metric.isOpen_thickening.mem_nhds hz_W.1.2.2)
        exact h3.comp z (h2.comp z h1)
      exact (hcomp_sm.congr_of_eventuallyEq hev).contMDiffWithinAt
  -- Bijectivity of `fderiv (chartAt ∘ E_bl) z` on `{‖u‖ ≤ r₀ + δ_b, ‖v‖ ≤ η_cap}`!
  have hEbl_bij_cap : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ r₀ + δ_b → ‖(euc4ToEuc2Prod z).2‖ ≤ η_cap →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_bl z) ∘ E_bl) z) := by
    intro z hu hv
    have hv_rbl : ‖(euc4ToEuc2Prod z).2‖ < r_bl := by
      have := min_le_left (r_bl / 3) (min (ρ_c / 8) (1 / 2)); dsimp [η_cap] at hv; linarith
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < r₀ - δ_b
    · have hU : IsOpen {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < r₀ - δ_b} :=
        isOpen_lt (continuous_fst.comp euc4ToEuc2Prod_contDiff.continuous).norm continuous_const
      have hEz : E_bl z = E₂ z := by dsimp only [E_bl]; exact if_pos hlt.le
      have hev : (chartAt Euc4 (E_bl z) ∘ E_bl) =ᶠ[𝓝 z] (chartAt Euc4 (E₂ z) ∘ E₂) :=
        Filter.eventually_of_mem (hU.mem_nhds hlt) fun w hw => by
          change chartAt Euc4 (E_bl z) (E_bl w) = _; rw [hEz]; dsimp only [E_bl]; rw [ite_eq_left hw.le]; rfl
      rw [hev.fderiv_eq]
      exact hE2_bij z (by dsimp [r₀] at hu; linarith) (hv.trans ((min_le_right _ _).trans (min_le_right _ _) |>.trans (by norm_num)))
    · push Not at hlt
      have hz_Abl : (euc4ToEuc2Prod z).1 ∈ A_bl := ⟨hlt, by linarith⟩
      have hz_W : z ∈ W_good := by
        apply hrbl_sub; refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0),
          ⟨((euc4ToEuc2Prod z).1, 0), ⟨hz_Abl, rfl⟩, rfl⟩, ?_⟩
        rw [dist_eq_norm]
        have hsq : ‖z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)‖ ^ 2 = ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [euc2ProdToEuc4, euc4ToEuc2Prod]
        have hEq : ‖z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)‖ = ‖(euc4ToEuc2Prod z).2‖ := by
          nlinarith [norm_nonneg (z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)), norm_nonneg (euc4ToEuc2Prod z).2]
        rw [hEq]; exact hv_rbl
      have hEz : E_bl z = Φ_col (rotNormalMap m (H_blend z)) := by
        dsimp only [E_bl]; split_ifs with hle
        · have hχ0 : χ_rad z = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [hle]) (by positivity))
          have hbl_z : H_blend z = H₂ z := by dsimp only [H_blend]; rw [hχ0]; simp
          rw [hbl_z]; exact (hH2_eq_E2 z hz_W.1.1.1 hz_W.1.1.2.1 hz_W.1.1.2.2).symm
        · rfl
      have hev : (chartAt Euc4 (E_bl z) ∘ E_bl) =ᶠ[𝓝 z] (chartAt Euc4 (Φ_col (rotNormalMap m (H_blend z))) ∘ Φ_col ∘ rotNormalMap m ∘ H_blend) := by
        filter_upwards [hWgood_open.mem_nhds hz_W] with w hw
        change chartAt Euc4 (E_bl z) (E_bl w) = _; rw [hEz]
        dsimp only [E_bl]; split_ifs with hwle
        · have hχ0 : χ_rad w = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [hwle]) (by positivity))
          have hbl_w : H_blend w = H₂ w := by dsimp only [H_blend]; rw [hχ0]; simp
          congr 1; change E₂ w = Φ_col (rotNormalMap m (H_blend w))
          rw [hbl_w]; exact (hH2_eq_E2 w hw.1.1.1 hw.1.1.2.1 hw.1.1.2.2).symm
        · rfl
      rw [hev.fderiv_eq]
      have hd1 := (hHbl_sm.contDiffAt (hUH_open.mem_nhds hz_W.1.1)).differentiableAt (by simp)
      have hd2 := ((rotNormalMap_contDiffOn m (by linarith)).contDiffAt (Metric.isOpen_thickening.mem_nhds hz_W.1.2.1)).differentiableAt (by simp)
      have hd3 := (contDiffAt_chart_comp_of_contMDiffAt (hΦ_sm.contMDiffAt (Metric.isOpen_thickening.mem_nhds hz_W.1.2.2))).differentiableAt (by simp)
      have hchain : fderiv ℝ (chartAt Euc4 (Φ_col (rotNormalMap m (H_blend z))) ∘ Φ_col ∘ rotNormalMap m ∘ H_blend) z =
          (fderiv ℝ (chartAt Euc4 (Φ_col (rotNormalMap m (H_blend z))) ∘ Φ_col) (rotNormalMap m (H_blend z))).comp
            ((fderiv ℝ (rotNormalMap m) (H_blend z)).comp (fderiv ℝ H_blend z)) :=
        (hd3.hasFDerivAt.comp z (hd2.hasFDerivAt.comp z hd1.hasFDerivAt)).fderiv
      rw [hchain]
      exact (hΦ_bij _ hz_W.1.2.2).comp ((rotNormalMap_bijective_fderiv m (by linarith) hz_W.1.2.1).comp
        (bijective_of_det_ne_zero4D hz_W.2.2))
  -- Core agreement `E_bl (u, 0) = g u` on `closedBall 0 (r₀ + δ_b)`!
  have hEbl_core : ∀ u ∈ Metric.closedBall (0 : Euc 2) (r₀ + δ_b), E_bl (euc2ProdToEuc4 (u, 0)) = g u := fun u hu => by
    have hu1 : ‖u‖ ≤ 1 := (mem_closedBall_zero_iff.mp hu).trans (by dsimp [r₀]; linarith)
    dsimp only [E_bl]; split_ifs with hle
    · exact hE2_core u (mem_closedBall_zero_iff.mpr hu1)
    · have hgt : r₀ - δ_b < ‖u‖ := by simpa using not_le.mp hle
      have hu_A : u ∈ A_ann := ⟨by dsimp [r₀] at hgt; linarith only [hgt, hδb_eps, hrupad_pos, hε_sq_pos],
        by have h1 := mem_closedBall_zero_iff.mp hu; dsimp [r₀] at h1; linarith only [h1, hδb_eps, hrupad_pos, hε_sq_pos]⟩
      rw [hHbl_core u hu_A]
      have hrot : rotNormalMap m (embL u) = embL u := by unfold rotNormalMap; split_ifs <;> (ext i; fin_cases i <;> simp [embL])
      rw [hrot]
      exact (hg_col u (hD2V (mem_closedBall_zero_iff.mpr hu1)) (by dsimp [r₀] at hgt; linarith only [hgt, hδb_eps, hε_sq_pos])).symm
  -- Choose `0 < η_f ≤ η_cap` so `dist (E_bl (u, v)) (g u) < ε_prod` on `{‖u‖ ≤ r₀ + δ_b, ‖v‖ ≤ η_f}`!
  let K_prod : Set (ClosedD2 × ClosedD2) := Set.univ
  have hKprod_cpt : IsCompact K_prod := isCompact_univ
  let g_prod : ClosedD2 × ClosedD2 → M := fun p => g ((r₀ + δ_b) • p.1.1)
  have hgprod_cont : Continuous g_prod :=
    (hg_sm.continuousOn.mono hD2V).comp_continuous ((continuous_const_smul (r₀ + δ_b)).comp (continuous_subtype_val.comp continuous_fst)) fun p =>
      mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have h1 : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
        have h2 : r₀ + δ_b ≤ 1 := by dsimp [r₀]; linarith
        nlinarith [norm_nonneg (p.1 : Euc 2)])
  have hgprod_small : HasControlDiameter r δ_1 (g_prod '' K_prod) :=
    hg_small.mono (by
      rintro _ ⟨p, _, rfl⟩
      exact ⟨(r₀ + δ_b) • p.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have h1 : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
        have h2 : r₀ + δ_b ≤ 1 := by dsimp [r₀]; linarith
        nlinarith [norm_nonneg (p.1 : Euc 2)]), rfl⟩)
  obtain ⟨ε_pr, hεpr_pos, hεpr_sub⟩ := exists_c0_margin_preserve_hasControlDiameter hr hKprod_cpt hgprod_cont hgprod_small
  let ε_use : ℝ := min ε_pr ε_obs
  have hεuse_pos : 0 < ε_use := lt_min hεpr_pos hεobs_pos
  have hηf_ex : ∃ η_f : ℝ, 0 < η_f ∧ η_f ≤ η_cap ∧
      ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ r₀ + δ_b → ‖(euc4ToEuc2Prod z).2‖ ≤ η_f →
        dist (E_bl z) (g (euc4ToEuc2Prod z).1) < ε_use := by
    let domOpen : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < r₀ + 2 * δ_b ∧ ‖(euc4ToEuc2Prod z).2‖ < 2 * η_cap}
    have hdom_open : IsOpen domOpen :=
      (isOpen_lt (continuous_fst.comp euc4ToEuc2Prod_contDiff.continuous).norm continuous_const).inter
        (isOpen_lt (continuous_snd.comp euc4ToEuc2Prod_contDiff.continuous).norm continuous_const)
    have hdist_cont : ContinuousOn (fun z : Euc4 => dist (E_bl z) (g (euc4ToEuc2Prod z).1)) domOpen :=
      continuous_dist.comp_continuousOn (hEbl_sm_cap.continuousOn.prodMk
        (hg_sm.continuousOn.comp (continuous_fst.comp euc4ToEuc2Prod_contDiff.continuous).continuousOn
          fun z hz => hD2V (mem_closedBall_zero_iff.mpr (by
            change ‖(euc4ToEuc2Prod z).1‖ ≤ 1
            dsimp only [domOpen, r₀] at hz
            linarith only [hz.1, hδb_eps, hε_sq_pos]))))
    have hopen_lt : IsOpen (domOpen ∩ (fun z : Euc4 => dist (E_bl z) (g (euc4ToEuc2Prod z).1)) ⁻¹' Set.Iio ε_use) :=
      hdist_cont.isOpen_inter_preimage hdom_open isOpen_Iio
    let K0 : Set Euc4 := euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc 2) (r₀ + δ_b) ×ˢ {(0 : Euc 2)})
    have hK0_cpt : IsCompact K0 := ((isCompact_closedBall _ _).prod isCompact_singleton).image euc2ProdToEuc4_contDiff.continuous
    have hK0_sub : K0 ⊆ domOpen ∩ (fun z : Euc4 => dist (E_bl z) (g (euc4ToEuc2Prod z).1)) ⁻¹' Set.Iio ε_use := by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv0⟩, rfl⟩
      rw [Set.mem_singleton_iff] at hv0; subst hv0
      refine ⟨⟨by simpa using (by linarith [mem_closedBall_zero_iff.mp hu] : ‖u‖ < r₀ + 2 * δ_b), by simpa using mul_pos two_pos hηcap_pos⟩, ?_⟩
      change dist (E_bl (euc2ProdToEuc4 (u, 0))) (g (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1) < ε_use
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hEbl_core u hu, dist_self]; exact hεuse_pos
    obtain ⟨r_d, hrd_pos, hrd_sub⟩ := hK0_cpt.exists_thickening_subset_open hopen_lt hK0_sub
    refine ⟨min (r_d / 2) η_cap, lt_min (half_pos hrd_pos) hηcap_pos, min_le_right _ _, fun z hu hv => ?_⟩
    have hmem : z ∈ Metric.thickening r_d K0 := by
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0),
        ⟨((euc4ToEuc2Prod z).1, 0), ⟨mem_closedBall_zero_iff.mpr hu, rfl⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)‖ ^ 2 = ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, euc4ToEuc2Prod]
      have hEq : ‖z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)‖ = ‖(euc4ToEuc2Prod z).2‖ := by
        nlinarith [norm_nonneg (z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)), norm_nonneg (euc4ToEuc2Prod z).2]
      rw [hEq]; linarith [min_le_left (r_d / 2) η_cap]
    exact (hrd_sub hmem).2
  obtain ⟨η_f, hηf_pos, hηf_le_cap, hηf_close⟩ := hηf_ex
  refine ⟨m, δ_b, η_f, E_bl, hδb_pos, hδb_eps, hηf_pos,
    hηf_le_cap.trans ((min_le_right _ _).trans (min_le_min le_rfl (by norm_num))),
    hEbl_sm_cap.mono (fun z hz => ⟨hz.1, by linarith [hz.2, hηf_le_cap]⟩),
    hEbl_core,
    fun z hu hv => hEbl_bij_cap z hu (hv.trans hηf_le_cap), ?_, ?_, ?_⟩
  · intro z hu1 hu2 hv
    dsimp only [E_bl]; rw [ite_eq_right (not_le.mpr (by dsimp only [r₀]; linarith only [hu1, hδb_pos]))]
    have hχ1 : χ_rad z = 1 := Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by dsimp only [r₀]; linarith only [hu1, hδb_pos]))
    have hbl_eq : H_blend z = H_flat z := by dsimp only [H_blend]; rw [hχ1]; simp
    rw [hbl_eq]
  · rw [Set.disjoint_left]; rintro _ ⟨z, ⟨hu, hv⟩, rfl⟩ hxObs
    have hdist := lt_of_lt_of_le (hηf_close z hu hv) (min_le_right _ _)
    have hu1 : (euc4ToEuc2Prod z).1 ∈ Metric.closedBall (0 : Euc 2) 1 :=
      mem_closedBall_zero_iff.mpr (by linarith only [hu, hδb_eps, hε_sq_pos])
    exact hεobs_sub (Metric.mem_thickening_iff.mpr ⟨g (euc4ToEuc2Prod z).1, ⟨_, hu1, rfl⟩, hdist⟩) hxObs
  · let F_prod : ClosedD2 × ClosedD2 → M := fun p => E_bl (euc2ProdToEuc4 ((r₀ + δ_b) • p.1.1, η_f • p.2.1))
    have hF_small : HasControlDiameter r δ_1 (F_prod '' K_prod) := hεpr_sub F_prod fun p _ => by
      have hu : ‖(r₀ + δ_b) • (p.1 : Euc 2)‖ ≤ r₀ + δ_b := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
        nlinarith [mem_closedBall_zero_iff.mp p.1.2, norm_nonneg (p.1 : Euc 2)]
      have hv : ‖η_f • (p.2 : Euc 2)‖ ≤ η_f := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hηf_pos]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]
      have hcl := hηf_close (euc2ProdToEuc4 ((r₀ + δ_b) • p.1.1, η_f • p.2.1)) (by simpa using hu) (by simpa using hv)
      rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hcl
      exact lt_of_lt_of_le hcl (min_le_left _ _)
    refine hF_small.mono ?_
    rintro _ ⟨z, ⟨hu, hv⟩, rfl⟩
    let u1 : ClosedD2 := ⟨(r₀ + δ_b)⁻¹ • (euc4ToEuc2Prod z).1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith only [hr0_gt, hδb_pos])]
      exact (inv_mul_le_iff₀ (by linarith only [hr0_gt, hδb_pos])).mpr (by dsimp only [r₀]; linarith only [hu])⟩
    let v1 : ClosedD2 := ⟨η_f⁻¹ • (euc4ToEuc2Prod z).2, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hηf_pos]
      exact (inv_mul_le_iff₀ hηf_pos).mpr (by linarith)⟩
    refine ⟨(u1, v1), trivial, ?_⟩
    dsimp only [F_prod, u1, v1]
    rw [smul_smul, mul_inv_cancel₀ (by linarith : r₀ + δ_b ≠ 0), one_smul,
      smul_smul, mul_inv_cancel₀ hηf_pos.ne', one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]

end FramedWhitneyDiscOnCollar4D

end Poincare4DModern.Core
