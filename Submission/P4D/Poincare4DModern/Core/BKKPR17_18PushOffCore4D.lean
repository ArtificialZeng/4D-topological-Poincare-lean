import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SymContractGlue4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18AmbientTransv4D
import Mathlib.Analysis.Real.Pi.Bounds

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Chapters 17–18 — Smooth 4D Plateau Shifts & Torus Push-Off Diffeomorphisms (`BKKPR17_18PushOffCore4D`)

Provides the core `SmoothDiffeo4D M` building blocks for pushing external sheets/caps off a
symmetrically contracted surface stage (`symmetricContractSurfaceStage`):
1. **Universal Smooth 1D Plateau & 4D Coordinate-Shift Diffeomorphism**
   (`smoothPlateau1D`, `coordShift4D`, `exists_openEmb_plateauShift4D`):
   Compactly supported `C^∞` coordinate shift along any axis `k : Fin 4` in any smooth open
   embedding `(W, F, inv)` with exact rigid core, coordinate preservation for `j ≠ k`,
   monotonicity, and sign preservation.
2. **Global `C^∞` Torus Angle & Polar-Normal Charts**
   (`torusAngleChart4D`, `torusPolarAngleChart4D`, `torusV0Shift4D`, `exists_torusV0Shift_diffeo`):
   Branch-cut-free `2 * Real.arctan (-(θ 1) / (1 - θ 0))` angle charts on `(-π, π)² × B(0, 2)`
   plus a `φ`-uniform (resp. `θ`-uniform) sheared `v₀`-shift diffeomorphism `exists_torusV0Shift_diffeo`
   whose upper cutoff matches the exact sphere `‖v‖ = R`.
3. **Torus Band Push-Off Diffeomorphisms (`pushOff_CA_band_diffeo`, `pushOff_CB_band_diffeo`)**:
   Composes the 2 polar `g_+`, `g_-` angle pushes with `exists_torusV0Shift_diffeo` so every point
   in the `C_A` (resp. `C_B`) push-off tube avoids `Set.range C.disc.framing` via Clauses 2–6 of
   `SymTorusInvariant` and the B-wall bound!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Part 1 — Smooth 1D Plateau & Universal 4D Coordinate-Shift Diffeomorphism -/

section SmoothPlateauAndCoordShift

/-- Smooth 1D plateau equal to `1` on `[a₁, b₁]` and `0` outside `(a₀, b₀)`
(whenever `a₀ < a₁ ≤ b₁ < b₀`). -/
def smoothPlateau1D (a₀ a₁ b₁ b₀ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a₀) / (a₁ - a₀)) * Real.smoothTransition ((b₀ - t) / (b₀ - b₁))

lemma contDiff_smoothPlateau1D (a₀ a₁ b₁ b₀ : ℝ) :
    ContDiff ℝ ∞ (smoothPlateau1D a₀ a₁ b₁ b₀) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

lemma smoothPlateau1D_bounds (a₀ a₁ b₁ b₀ t : ℝ) :
    0 ≤ smoothPlateau1D a₀ a₁ b₁ b₀ t ∧ smoothPlateau1D a₀ a₁ b₁ b₀ t ≤ 1 := by
  unfold smoothPlateau1D
  refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), ?_⟩
  exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

lemma smoothPlateau1D_eq_one {a₀ a₁ b₁ b₀ t : ℝ} (ha : a₀ < a₁) (hb : b₁ < b₀)
    (ht1 : a₁ ≤ t) (ht2 : t ≤ b₁) :
    smoothPlateau1D a₀ a₁ b₁ b₀ t = 1 := by
  unfold smoothPlateau1D
  have h1 : 1 ≤ (t - a₀) / (a₁ - a₀) := (one_le_div (by linarith only [ha])).mpr (by linarith only [ht1])
  have h2 : 1 ≤ (b₀ - t) / (b₀ - b₁) := (one_le_div (by linarith only [hb])).mpr (by linarith only [ht2])
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]

lemma smoothPlateau1D_eq_zero {a₀ a₁ b₁ b₀ t : ℝ} (ha : a₀ < a₁) (hb : b₁ < b₀)
    (ht : t ∉ Set.Ioo a₀ b₀) :
    smoothPlateau1D a₀ a₁ b₁ b₀ t = 0 := by
  unfold smoothPlateau1D
  rcases le_or_gt t a₀ with hle | hgt
  · have h0 : (t - a₀) / (a₁ - a₀) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hle]) (by linarith only [ha])
    rw [Real.smoothTransition.zero_of_nonpos h0, zero_mul]
  · have hge : b₀ ≤ t := not_lt.mp fun hlt => ht ⟨hgt, hlt⟩
    have h0 : (b₀ - t) / (b₀ - b₁) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hge]) (by linarith only [hb])
    rw [Real.smoothTransition.zero_of_nonpos h0, mul_zero]

lemma deriv_smoothPlateau1D_bound {a₀ a₁ b₁ b₀ : ℝ} (ha : a₀ < a₁) (hab : a₁ ≤ b₁) (hb : b₁ < b₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |deriv (smoothPlateau1D a₀ a₁ b₁ b₀) t| ≤ C := by
  have hcd : ContDiff ℝ ∞ (smoothPlateau1D a₀ a₁ b₁ b₀) := contDiff_smoothPlateau1D a₀ a₁ b₁ b₀
  have hcont : Continuous (deriv (smoothPlateau1D a₀ a₁ b₁ b₀)) :=
    (contDiff_one_iff_deriv.mp (hcd.of_le (by simp))).2
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a₀ - 1) (b := b₀ + 1)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (a₀ - 1) (b₀ + 1)
  · exact le_trans (by simpa [Real.norm_eq_abs] using hB t ht) (le_max_right _ _)
  · have hev : smoothPlateau1D a₀ a₁ b₁ b₀ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      have hopen : IsOpen (Set.Icc a₀ b₀)ᶜ := isClosed_Icc.isOpen_compl
      have hmem : t ∈ (Set.Icc a₀ b₀)ᶜ := fun h => ht ⟨by linarith only [h.1], by linarith only [h.2]⟩
      filter_upwards [hopen.mem_nhds hmem] with s hs
      exact smoothPlateau1D_eq_zero ha hb fun h => hs (Set.Ioo_subset_Icc_self h)
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact le_trans zero_le_one (le_max_left _ _)

/-- Elementary smooth 4D coordinate shift along axis `k : Fin 4` supported in `∏ i, (a₀ i, b₀ i)`. -/
def coordShift4D (k : Fin 4) (a₀ a₁ b₁ b₀ : Fin 4 → ℝ) (c : ℝ) (z : Euc4) : Euc4 :=
  WithLp.toLp 2 fun i : Fin 4 =>
    if i = k then z k + c * ∏ j : Fin 4, smoothPlateau1D (a₀ j) (a₁ j) (b₁ j) (b₀ j) (z j)
    else z i

lemma contDiff_coordShift4D (k : Fin 4) (a₀ a₁ b₁ b₀ : Fin 4 → ℝ) (c : ℝ) :
    ContDiff ℝ ∞ (coordShift4D k a₀ a₁ b₁ b₀ c) := by
  unfold coordShift4D
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  split_ifs
  · refine (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.add (contDiff_const.mul ?_)
    have hp : ∀ j : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => smoothPlateau1D (a₀ j) (a₁ j) (b₁ j) (b₀ j) (z j)) :=
      fun j => (contDiff_smoothPlateau1D (a₀ j) (a₁ j) (b₁ j) (b₀ j)).comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
    have hEq : (fun z : Euc4 => ∏ j : Fin 4, smoothPlateau1D (a₀ j) (a₁ j) (b₁ j) (b₀ j) (z j)) =
        fun z => smoothPlateau1D (a₀ 0) (a₁ 0) (b₁ 0) (b₀ 0) (z 0) *
          smoothPlateau1D (a₀ 1) (a₁ 1) (b₁ 1) (b₀ 1) (z 1) *
          smoothPlateau1D (a₀ 2) (a₁ 2) (b₁ 2) (b₀ 2) (z 2) *
          smoothPlateau1D (a₀ 3) (a₁ 3) (b₁ 3) (b₀ 3) (z 3) := by
      ext z; simp [Fin.prod_univ_four]
    rw [hEq]
    exact (((hp 0).mul (hp 1)).mul (hp 2)).mul (hp 3)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

lemma coordShift4D_apply_other {k : Fin 4} {a₀ a₁ b₁ b₀ : Fin 4 → ℝ} {c : ℝ} {z : Euc4}
    {i : Fin 4} (hi : i ≠ k) :
    coordShift4D k a₀ a₁ b₁ b₀ c z i = z i := by
  change (if i = k then _ else z i) = z i
  simp [hi]

lemma coordShift4D_apply_coord (k : Fin 4) (a₀ a₁ b₁ b₀ : Fin 4 → ℝ) (c : ℝ) (z : Euc4) :
    coordShift4D k a₀ a₁ b₁ b₀ c z k =
      z k + c * ∏ j : Fin 4, smoothPlateau1D (a₀ j) (a₁ j) (b₁ j) (b₀ j) (z j) := by
  change (if k = k then _ else z k) = _
  simp

lemma coordShift4D_eq_id_outside {k : Fin 4} {a₀ a₁ b₁ b₀ : Fin 4 → ℝ} {c : ℝ}
    (ha : ∀ i, a₀ i < a₁ i) (hb : ∀ i, b₁ i < b₀ i) {z : Euc4}
    (hz : ∃ i : Fin 4, z i ∉ Set.Ioo (a₀ i) (b₀ i)) :
    coordShift4D k a₀ a₁ b₁ b₀ c z = z := by
  rcases hz with ⟨i₀, hi₀⟩
  have hprod : ∏ j : Fin 4, smoothPlateau1D (a₀ j) (a₁ j) (b₁ j) (b₀ j) (z j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i₀) (smoothPlateau1D_eq_zero (ha i₀) (hb i₀) hi₀)
  ext i
  by_cases hik : i = k
  · subst hik; rw [coordShift4D_apply_coord, hprod, mul_zero, add_zero]
  · exact coordShift4D_apply_other hik

lemma coordShift4D_eq_add_on_core {k : Fin 4} {a₀ a₁ b₁ b₀ : Fin 4 → ℝ} {c : ℝ}
    (ha : ∀ i, a₀ i < a₁ i) (hb : ∀ i, b₁ i < b₀ i) {z : Euc4}
    (hz : ∀ i : Fin 4, z i ∈ Set.Icc (a₁ i) (b₁ i)) :
    coordShift4D k a₀ a₁ b₁ b₀ c z k = z k + c := by
  have hprod : ∏ j : Fin 4, smoothPlateau1D (a₀ j) (a₁ j) (b₁ j) (b₀ j) (z j) = 1 :=
    Finset.prod_eq_one fun j _ => smoothPlateau1D_eq_one (ha j) (hb j) (hz j).1 (hz j).2
  rw [coordShift4D_apply_coord, hprod, mul_one]

lemma coordShift4D_sign_coord (k : Fin 4) (a₀ a₁ b₁ b₀ : Fin 4 → ℝ) (c : ℝ) (z : Euc4) :
    (0 ≤ c → z k ≤ coordShift4D k a₀ a₁ b₁ b₀ c z k) ∧
    (c ≤ 0 → coordShift4D k a₀ a₁ b₁ b₀ c z k ≤ z k) := by
  have hprod : 0 ≤ ∏ j : Fin 4, smoothPlateau1D (a₀ j) (a₁ j) (b₁ j) (b₀ j) (z j) :=
    Finset.prod_nonneg fun j _ => (smoothPlateau1D_bounds _ _ _ _ _).1
  rw [coordShift4D_apply_coord]
  exact ⟨fun hc => by nlinarith only [hc, hprod], fun hc => by nlinarith only [hc, hprod]⟩

/-- Helper 1D slice map of `coordShift4D` with `j ≠ k` fixed. -/
private def coordShiftSlice1D (k : Fin 4) (a₀ a₁ b₁ b₀ : Fin 4 → ℝ) (c : ℝ) (z : Euc4) (s : ℝ) : ℝ :=
  s + (c * ∏ j ∈ Finset.univ.erase k, smoothPlateau1D (a₀ j) (a₁ j) (b₁ j) (b₀ j) (z j)) *
    smoothPlateau1D (a₀ k) (a₁ k) (b₁ k) (b₀ k) s

private lemma coordShift4D_eq_slice1D (k : Fin 4) (a₀ a₁ b₁ b₀ : Fin 4 → ℝ) (c : ℝ) (z : Euc4) :
    coordShift4D k a₀ a₁ b₁ b₀ c z k = coordShiftSlice1D k a₀ a₁ b₁ b₀ c z (z k) := by
  rw [coordShift4D_apply_coord]
  unfold coordShiftSlice1D
  have hsplit := Finset.mul_prod_erase Finset.univ
    (fun j : Fin 4 => smoothPlateau1D (a₀ j) (a₁ j) (b₁ j) (b₀ j) (z j)) (Finset.mem_univ k)
  rw [← hsplit]; ring

lemma coordShift4D_is_diffeo {k : Fin 4} {a₀ a₁ b₁ b₀ : Fin 4 → ℝ} {c Ck : ℝ}
    (hCk : ∀ t : ℝ, |deriv (smoothPlateau1D (a₀ k) (a₁ k) (b₁ k) (b₀ k)) t| ≤ Ck)
    (hcC : |c| * Ck ≤ 1 / 2) :
    Function.Bijective (coordShift4D k a₀ a₁ b₁ b₀ c) ∧
    (∀ z : Euc4, Function.Bijective (fderiv ℝ (coordShift4D k a₀ a₁ b₁ b₀ c) z)) ∧
    (∀ z₁ z₂ : Euc4, (∀ j ≠ k, z₁ j = z₂ j) → z₁ k ≤ z₂ k →
      coordShift4D k a₀ a₁ b₁ b₀ c z₁ k ≤ coordShift4D k a₀ a₁ b₁ b₀ c z₂ k) := by
  let fac : Euc4 → ℝ := fun z =>
    c * ∏ j ∈ Finset.univ.erase k, smoothPlateau1D (a₀ j) (a₁ j) (b₁ j) (b₀ j) (z j)
  have hfac_abs : ∀ z : Euc4, |fac z| ≤ |c| := fun z => by
    dsimp only [fac]
    rw [abs_mul]
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.univ.erase k, smoothPlateau1D (a₀ j) (a₁ j) (b₁ j) (b₀ j) (z j) :=
      Finset.prod_nonneg fun j _ => (smoothPlateau1D_bounds _ _ _ _ _).1
    have hprod_le_gen : ∀ s : Finset (Fin 4),
        ∏ j ∈ s, smoothPlateau1D (a₀ j) (a₁ j) (b₁ j) (b₀ j) (z j) ≤ 1 := fun s => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih =>
        rw [Finset.prod_cons]
        exact (mul_le_of_le_one_left (Finset.prod_nonneg fun j _ => (smoothPlateau1D_bounds _ _ _ _ _).1)
          (smoothPlateau1D_bounds _ _ _ _ _).2).trans ih
    have hprod_le : ∏ j ∈ Finset.univ.erase k, smoothPlateau1D (a₀ j) (a₁ j) (b₁ j) (b₀ j) (z j) ≤ 1 :=
      hprod_le_gen _
    rw [abs_of_nonneg hprod_nn]
    exact mul_le_of_le_one_right (abs_nonneg c) hprod_le
  have h1d_deriv : ∀ (z : Euc4) (t : ℝ),
      HasDerivAt (coordShiftSlice1D k a₀ a₁ b₁ b₀ c z)
        (1 + fac z * deriv (smoothPlateau1D (a₀ k) (a₁ k) (b₁ k) (b₀ k)) t) t ∧
      1 / 2 ≤ 1 + fac z * deriv (smoothPlateau1D (a₀ k) (a₁ k) (b₁ k) (b₀ k)) t := fun z t => by
    have hd : HasDerivAt (smoothPlateau1D (a₀ k) (a₁ k) (b₁ k) (b₀ k))
        (deriv (smoothPlateau1D (a₀ k) (a₁ k) (b₁ k) (b₀ k)) t) t :=
      ((contDiff_smoothPlateau1D _ _ _ _).differentiable (by simp) t).hasDerivAt
    refine ⟨(hasDerivAt_id t).add (hd.const_mul (fac z)), ?_⟩
    have habs : |fac z * deriv (smoothPlateau1D (a₀ k) (a₁ k) (b₁ k) (b₀ k)) t| ≤ 1 / 2 := by
      rw [abs_mul]
      exact (mul_le_mul (hfac_abs z) (hCk t) (abs_nonneg _) (abs_nonneg _)).trans hcC
    linarith only [(abs_le.mp habs).1]
  have h1d_sm : ∀ z : Euc4, StrictMono (coordShiftSlice1D k a₀ a₁ b₁ b₀ c z) := fun z =>
    strictMono_of_deriv_pos fun t => by
      have h := h1d_deriv z t; rw [h.1.deriv]; linarith only [h.2]
  have h1d_surj : ∀ z : Euc4, Function.Surjective (coordShiftSlice1D k a₀ a₁ b₁ b₀ c z) := fun z y => by
    have hcont : Continuous (coordShiftSlice1D k a₀ a₁ b₁ b₀ c z) :=
      continuous_id.add (continuous_const.mul (contDiff_smoothPlateau1D _ _ _ _).continuous)
    have hlo : coordShiftSlice1D k a₀ a₁ b₁ b₀ c z (y - |c| - 1) ≤ y := by
      unfold coordShiftSlice1D
      have hpb := smoothPlateau1D_bounds (a₀ k) (a₁ k) (b₁ k) (b₀ k) (y - |c| - 1)
      have habs : |fac z * smoothPlateau1D (a₀ k) (a₁ k) (b₁ k) (b₀ k) (y - |c| - 1)| ≤ |c| := by
        rw [abs_mul, abs_of_nonneg hpb.1]
        exact (mul_le_of_le_one_right (abs_nonneg _) hpb.2).trans (hfac_abs z)
      linarith only [(abs_le.mp habs).2]
    have hhi : y ≤ coordShiftSlice1D k a₀ a₁ b₁ b₀ c z (y + |c| + 1) := by
      unfold coordShiftSlice1D
      have hpb := smoothPlateau1D_bounds (a₀ k) (a₁ k) (b₁ k) (b₀ k) (y + |c| + 1)
      have habs : |fac z * smoothPlateau1D (a₀ k) (a₁ k) (b₁ k) (b₀ k) (y + |c| + 1)| ≤ |c| := by
        rw [abs_mul, abs_of_nonneg hpb.1]
        exact (mul_le_of_le_one_right (abs_nonneg _) hpb.2).trans (hfac_abs z)
      linarith only [(abs_le.mp habs).1]
    have hmem : y ∈ Set.Icc (coordShiftSlice1D k a₀ a₁ b₁ b₀ c z (y - |c| - 1))
        (coordShiftSlice1D k a₀ a₁ b₁ b₀ c z (y + |c| + 1)) := ⟨hlo, hhi⟩
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith only [abs_nonneg c]) hcont.continuousOn hmem
    exact ⟨t, ht⟩
  have hfac_eq : ∀ z₁ z₂ : Euc4, (∀ j ≠ k, z₁ j = z₂ j) →
      coordShiftSlice1D k a₀ a₁ b₁ b₀ c z₁ = coordShiftSlice1D k a₀ a₁ b₁ b₀ c z₂ := fun z₁ z₂ h => by
    ext s; unfold coordShiftSlice1D
    congr 2; congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [h j (Finset.ne_of_mem_erase hj)]
  have hmono : ∀ z₁ z₂ : Euc4, (∀ j ≠ k, z₁ j = z₂ j) → z₁ k ≤ z₂ k →
      coordShift4D k a₀ a₁ b₁ b₀ c z₁ k ≤ coordShift4D k a₀ a₁ b₁ b₀ c z₂ k := fun z₁ z₂ h hle => by
    rw [coordShift4D_eq_slice1D, coordShift4D_eq_slice1D, hfac_eq z₁ z₂ h]
    exact (h1d_sm z₂).monotone hle
  have hbij : Function.Bijective (coordShift4D k a₀ a₁ b₁ b₀ c) := by
    constructor
    · intro z₁ z₂ hEq
      have hoth : ∀ j ≠ k, z₁ j = z₂ j := fun j hj => by
        have h := congrArg (fun w : Euc4 => w j) hEq
        rwa [coordShift4D_apply_other hj, coordShift4D_apply_other hj] at h
      have hk := congrArg (fun w : Euc4 => w k) hEq
      rw [coordShift4D_eq_slice1D, coordShift4D_eq_slice1D, hfac_eq z₁ z₂ hoth] at hk
      have hzk : z₁ k = z₂ k := (h1d_sm z₂).injective hk
      ext i
      by_cases hi : i = k
      · subst hi; exact hzk
      · exact hoth i hi
    · intro y
      obtain ⟨t, ht⟩ := h1d_surj y (y k)
      let z : Euc4 := WithLp.toLp 2 fun i => if i = k then t else y i
      have hz_oth : ∀ j ≠ k, z j = y j := fun j hj => by simp [z, hj]
      have hz_k : z k = t := by simp [z]
      refine ⟨z, ?_⟩
      ext i
      by_cases hi : i = k
      · subst hi
        rw [coordShift4D_eq_slice1D, hfac_eq z y hz_oth, hz_k, ht]
      · rw [coordShift4D_apply_other hi, hz_oth i hi]
  refine ⟨hbij, fun z => ?_, hmono⟩
  have hinj : Function.Injective (fderiv ℝ (coordShift4D k a₀ a₁ b₁ b₀ c) z) := by
    rw [injective_iff_map_eq_zero]; intro ξ hξ
    have hdiff := (contDiff_coordShift4D k a₀ a₁ b₁ b₀ c).differentiable (by simp) z
    have hξ_oth : ∀ j ≠ k, ξ j = 0 := fun j hj => by
      have hfun : (EuclideanSpace.proj (𝕜 := ℝ) j) ∘ coordShift4D k a₀ a₁ b₁ b₀ c =
          EuclideanSpace.proj (𝕜 := ℝ) j := by
        ext w; exact coordShift4D_apply_other hj
      have hfd := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp z hdiff.hasFDerivAt
      rw [hfun] at hfd
      have hev := DFunLike.congr_fun (hfd.unique (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt) ξ
      simpa [hξ] using hev.symm
    let ek : Euc4 := WithLp.toLp 2 fun i : Fin 4 => if i = k then (1 : ℝ) else 0
    let line : ℝ → Euc4 := fun s => z + s • ek
    have hline_0 : line 0 = z := by simp [line]
    have hline_d : HasDerivAt line ek 0 := by
      have h1 : HasDerivAt (fun s : ℝ => s • ek) ((1 : ℝ) • ek) 0 := (hasDerivAt_id (0 : ℝ)).smul_const ek
      exact (h1.const_add z).congr_deriv (one_smul ℝ ek)
    have hcomp_fd : HasFDerivAt ((EuclideanSpace.proj (𝕜 := ℝ) k) ∘ coordShift4D k a₀ a₁ b₁ b₀ c)
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ (coordShift4D k a₀ a₁ b₁ b₀ c) z)) (line 0) := by
      rw [hline_0]; exact (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z hdiff.hasFDerivAt
    have hcomp_d := hcomp_fd.comp_hasDerivAt (0 : ℝ) hline_d
    have hval_eq : (((EuclideanSpace.proj (𝕜 := ℝ) k) ∘ coordShift4D k a₀ a₁ b₁ b₀ c) ∘ line) =
        fun s => coordShiftSlice1D k a₀ a₁ b₁ b₀ c z (z k + s) := by
      ext s
      change coordShift4D k a₀ a₁ b₁ b₀ c (line s) k = coordShiftSlice1D k a₀ a₁ b₁ b₀ c z (z k + s)
      rw [coordShift4D_eq_slice1D]
      have hlo : ∀ j ≠ k, line s j = z j := fun j hj => by simp [line, ek, hj]
      have hlk : line s k = z k + s := by simp [line, ek]
      rw [hfac_eq (line s) z hlo, hlk]
    have hzk_add : HasDerivAt (fun s : ℝ => z k + s) 1 0 :=
      ((hasDerivAt_const (0 : ℝ) (z k)).add (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
    have hderiv_s : HasDerivAt (fun s => coordShiftSlice1D k a₀ a₁ b₁ b₀ c z (z k + s))
        (1 + fac z * deriv (smoothPlateau1D (a₀ k) (a₁ k) (b₁ k) (b₀ k)) (z k)) 0 := by
      have h1 := (h1d_deriv z (z k)).1
      rw [← add_zero (z k)] at h1
      exact (h1.comp (0 : ℝ) hzk_add).congr_deriv (by rw [add_zero, mul_one])
    rw [hval_eq] at hcomp_d
    have huniq := hcomp_d.unique hderiv_s
    have hξ_ek : ξ = (ξ k) • ek := by
      ext i
      by_cases hi : i = k
      · subst hi; simp [ek]
      · simp [ek, hi, hξ_oth i hi]
    have hzero_k : (ξ k) * (1 + fac z * deriv (smoothPlateau1D (a₀ k) (a₁ k) (b₁ k) (b₀ k)) (z k)) = 0 := by
      have h1 : ((fderiv ℝ (coordShift4D k a₀ a₁ b₁ b₀ c) z) ek) k =
          1 + fac z * deriv (smoothPlateau1D (a₀ k) (a₁ k) (b₁ k) (b₀ k)) (z k) := huniq
      have h2 : ((fderiv ℝ (coordShift4D k a₀ a₁ b₁ b₀ c) z) ((ξ k) • ek)) k = 0 := by
        rw [← hξ_ek, hξ]; rfl
      rw [map_smul, PiLp.smul_apply, smul_eq_mul, h1] at h2
      exact h2
    have hpos : 0 < 1 + fac z * deriv (smoothPlateau1D (a₀ k) (a₁ k) (b₁ k) (b₀ k)) (z k) := by
      linarith only [(h1d_deriv z (z k)).2]
    have hξk : ξ k = 0 := (mul_eq_zero.mp hzero_k).resolve_right hpos.ne'
    rw [hξ_ek, hξk, zero_smul]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Universal Smooth Open-Embedding Coordinate-Shift Diffeomorphism (`exists_openEmb_plateauShift4D`)**:
In ANY smooth open embedding `(W, F, inv)` into `M`, along ANY coordinate `k : Fin 4`, shifts
`z k` rigidly by `Δ` on `[lo, hi]` (for every `(∀ j ≠ k, z j ∈ [a₁ j, b₁ j])`), fixing everything
outside `F '' {z | ∀ i, z i ∈ (a₀ i, b₀ i)}`, preserving every coordinate `j ≠ k` identically,
monotone in `z k`, and preserving the sign of the shift (`0 ≤ Δ ⇒ z k ≤ z' k`, `Δ ≤ 0 ⇒ z' k ≤ z k`). -/
theorem exists_openEmb_plateauShift4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {W : Set Euc4} {F : Euc4 → M} {inv : M → Euc4}
    (hW_open : IsOpen W) (hFW_open : IsOpen (F '' W))
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W)
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W))
    (hleft : ∀ z ∈ W, inv (F z) = z)
    (hright : ∀ y ∈ F '' W, F (inv y) = y)
    (k : Fin 4) (a₀ a₁ b₁ b₀ : Fin 4 → ℝ)
    (ha : ∀ i, a₀ i < a₁ i) (hab : ∀ i, a₁ i ≤ b₁ i) (hb : ∀ i, b₁ i < b₀ i)
    (hbox_sub : {z : Euc4 | ∀ i : Fin 4, z i ∈ Set.Icc (a₀ i) (b₀ i)} ⊆ W)
    {lo hi Δ : ℝ} (hlo1 : a₁ k ≤ lo) (hhi1 : hi ≤ b₁ k)
    (hlo2 : a₁ k ≤ lo + Δ) (hhi2 : hi + Δ ≤ b₁ k) :
    ∃ Φ : SmoothDiffeo4D M,
      (∀ x : M, x ∉ F '' {z : Euc4 | ∀ i : Fin 4, z i ∈ Set.Ioo (a₀ i) (b₀ i)} → Φ x = x) ∧
      (∀ z ∈ W, ∃ z' ∈ W, Φ (F z) = F z' ∧
        (∀ j ≠ k, z' j = z j) ∧
        (0 ≤ Δ → z k ≤ z' k) ∧
        (Δ ≤ 0 → z' k ≤ z k) ∧
        (z k ∈ Set.Ioo (a₀ k) (b₀ k) → z' k ∈ Set.Ioo (a₀ k) (b₀ k))) ∧
      (∀ z₁ ∈ W, ∀ z₂ ∈ W, (∀ j ≠ k, z₁ j = z₂ j) → z₁ k ≤ z₂ k →
        (inv (Φ (F z₁))) k ≤ (inv (Φ (F z₂))) k) ∧
      (∀ z : Euc4, (∀ j ≠ k, z j ∈ Set.Icc (a₁ j) (b₁ j)) → z k ∈ Set.Icc lo hi →
        ∃ z' ∈ W, Φ (F z) = F z' ∧ (∀ j ≠ k, z' j = z j) ∧ z' k = z k + Δ) := by
  classical
  obtain ⟨Ck, hCk_pos, hCk⟩ := deriv_smoothPlateau1D_bound (ha k) (hab k) (hb k)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * |Δ| * Ck)
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let step : ℝ := Δ / (N : ℝ)
  have hstep_le : |step| * Ck ≤ 1 / 2 := by
    dsimp only [step]
    rw [abs_div, abs_of_pos hN_pos, div_mul_eq_mul_div, div_le_iff₀ hN_pos]
    have hlt : (N₀ : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self N₀
    nlinarith only [hN₀, hlt, hCk_pos, abs_nonneg Δ]
  have hstep_sign : (0 ≤ Δ → 0 ≤ step) ∧ (Δ ≤ 0 → step ≤ 0) :=
    ⟨fun h => div_nonneg h hN_pos.le, fun h => div_nonpos_of_nonpos_of_nonneg h hN_pos.le⟩
  let g : Euc4 → Euc4 := coordShift4D k a₀ a₁ b₁ b₀ step
  have hg_cd : ContDiff ℝ ∞ g := contDiff_coordShift4D k a₀ a₁ b₁ b₀ step
  obtain ⟨hg_bij, hg_fd, hg_mono⟩ := coordShift4D_is_diffeo hCk hstep_le
  obtain ⟨g_inv, hginv_cd, hg_left, hg_right⟩ := exists_global_contDiff_inv_euc4 hg_cd hg_bij hg_fd
  let K_box : Set Euc4 := {z : Euc4 | ∀ i : Fin 4, z i ∈ Set.Icc (a₀ i) (b₀ i)}
  have hKbox_cpt : IsCompact K_box := by
    have hpi : IsCompact (Set.univ.pi fun i : Fin 4 => Set.Icc (a₀ i) (b₀ i)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hEq : K_box = (EuclideanSpace.equiv (Fin 4) ℝ).symm ''
        (Set.univ.pi fun i : Fin 4 => Set.Icc (a₀ i) (b₀ i)) := by
      ext z; constructor
      · intro hz; exact ⟨z.ofLp, fun i _ => hz i, rfl⟩
      · rintro ⟨w, hw, rfl⟩ i; exact hw i (mem_univ i)
    rw [hEq]; exact hpi.image (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous
  have hg_id_out : ∀ z : Euc4, z ∉ {w : Euc4 | ∀ i : Fin 4, w i ∈ Set.Ioo (a₀ i) (b₀ i)} → g z = z := by
    intro z hz
    have hex : ∃ i : Fin 4, z i ∉ Set.Ioo (a₀ i) (b₀ i) := by
      by_contra hall; push Not at hall; exact hz hall
    exact coordShift4D_eq_id_outside ha hb hex
  have hg_id_K : ∀ z : Euc4, z ∉ K_box → g z = z := fun z hz =>
    hg_id_out z fun ho => hz fun i => Set.Ioo_subset_Icc_self (ho i)
  have hg_maps_W : ∀ z ∈ W, g z ∈ W := fun z hz => by
    by_cases hK : z ∈ K_box
    · by_contra hnot
      have h1 := hg_id_K (g z) fun h => hnot (hbox_sub h)
      have h2 := congrArg g_inv h1
      rw [hg_left, hg_left] at h2
      exact hnot (by rw [h2]; exact hz)
    · rw [hg_id_K z hK]; exact hz
  have hg_Ioo : ∀ z : Euc4, z k ∈ Set.Ioo (a₀ k) (b₀ k) → g z k ∈ Set.Ioo (a₀ k) (b₀ k) := fun z hzk => by
    let z_lo : Euc4 := WithLp.toLp 2 fun i => if i = k then a₀ k else z i
    let z_hi : Euc4 := WithLp.toLp 2 fun i => if i = k then b₀ k else z i
    have hlo_oth : ∀ j ≠ k, z_lo j = z j := fun j hj => by simp [z_lo, hj]
    have hhi_oth : ∀ j ≠ k, z j = z_hi j := fun j hj => by simp [z_hi, hj]
    have hlo_id : g z_lo = z_lo := hg_id_out z_lo fun h => by
      have h1 := (h k).1; simp [z_lo] at h1
    have hhi_id : g z_hi = z_hi := hg_id_out z_hi fun h => by
      have h1 := (h k).2; simp [z_hi] at h1
    have hle1 : a₀ k ≤ g z k := by
      have h : g z_lo k ≤ g z k := hg_mono z_lo z hlo_oth (by simp [z_lo, hzk.1.le])
      rw [hlo_id] at h; simpa [z_lo] using h
    have hle2 : g z k ≤ b₀ k := by
      have h : g z k ≤ g z_hi k := hg_mono z z_hi hhi_oth (by simp [z_hi, hzk.2.le])
      rw [hhi_id] at h; simpa [z_hi] using h
    have hne1 : g z k ≠ a₀ k := fun hEq => by
      have h1 : g z = g z_lo := by
        ext i; by_cases hi : i = k
        · subst hi; rw [hEq, hlo_id]; simp [z_lo]
        · rw [coordShift4D_apply_other hi, hlo_id, hlo_oth i hi]
      have h2 := congrArg (fun w : Euc4 => w k) (hg_bij.1 h1)
      simp [z_lo] at h2; linarith only [h2, hzk.1]
    have hne2 : g z k ≠ b₀ k := fun hEq => by
      have h1 : g z = g z_hi := by
        ext i; by_cases hi : i = k
        · subst hi; rw [hEq, hhi_id]; simp [z_hi]
        · rw [coordShift4D_apply_other hi, hhi_id, ← hhi_oth i hi]
      have h2 := congrArg (fun w : Euc4 => w k) (hg_bij.1 h1)
      simp [z_hi] at h2; linarith only [h2, hzk.2]
    exact ⟨lt_of_le_of_ne hle1 hne1.symm, lt_of_le_of_ne hle2 hne2⟩
  obtain ⟨φ, hφ_on, _, hφ_out_K⟩ := SmoothDiffeo4D.ofOpenEmb hW_open hKbox_cpt hbox_sub
    hFW_open hF_cd hinv_cd hleft hright g g_inv hg_cd hginv_cd hg_left hg_right hg_id_K
  have hφ_out : ∀ x : M, x ∉ F '' {z : Euc4 | ∀ i : Fin 4, z i ∈ Set.Ioo (a₀ i) (b₀ i)} → φ x = x := by
    intro x hx
    by_cases hK : x ∈ F '' K_box
    · rcases hK with ⟨z, hzK, rfl⟩
      have hnot_oo : z ∉ {w : Euc4 | ∀ i : Fin 4, w i ∈ Set.Ioo (a₀ i) (b₀ i)} :=
        fun hoo => hx ⟨z, hoo, rfl⟩
      rw [hφ_on z (hbox_sub hzK), hg_id_out z hnot_oo]
    · exact hφ_out_K x hK
  have hit_props : ∀ m : ℕ,
      (∀ z ∈ W, g^[m] z ∈ W ∧ (φ.iterate m) (F z) = F (g^[m] z) ∧
        (∀ j ≠ k, (g^[m] z) j = z j) ∧
        (0 ≤ Δ → z k ≤ (g^[m] z) k) ∧
        (Δ ≤ 0 → (g^[m] z) k ≤ z k) ∧
        (z k ∈ Set.Ioo (a₀ k) (b₀ k) → (g^[m] z) k ∈ Set.Ioo (a₀ k) (b₀ k))) ∧
      (∀ z₁ z₂ : Euc4, (∀ j ≠ k, z₁ j = z₂ j) → z₁ k ≤ z₂ k → (g^[m] z₁) k ≤ (g^[m] z₂) k) := by
    intro m; induction m with
    | zero =>
      exact ⟨fun z hz => ⟨hz, rfl, fun _ _ => rfl, fun _ => le_rfl, fun _ => le_rfl, id⟩,
        fun _ _ _ hle => hle⟩
    | succ m ih =>
      constructor
      · intro z hz
        obtain ⟨hmW, hmEq, hmOth, hmPos, hmNeg, hmOo⟩ := ih.1 z hz
        refine ⟨by rw [Function.iterate_succ_apply']; exact hg_maps_W _ hmW, ?_, ?_, ?_, ?_, ?_⟩
        · rw [SmoothDiffeo4D.iterate_succ_apply, hmEq, hφ_on _ hmW, Function.iterate_succ_apply']
        · intro j hj; rw [Function.iterate_succ_apply', coordShift4D_apply_other hj, hmOth j hj]
        · intro hΔ; rw [Function.iterate_succ_apply']
          exact (hmPos hΔ).trans ((coordShift4D_sign_coord k a₀ a₁ b₁ b₀ step _).1 (hstep_sign.1 hΔ))
        · intro hΔ; rw [Function.iterate_succ_apply']
          exact ((coordShift4D_sign_coord k a₀ a₁ b₁ b₀ step _).2 (hstep_sign.2 hΔ)).trans (hmNeg hΔ)
        · intro hoo; rw [Function.iterate_succ_apply']; exact hg_Ioo _ (hmOo hoo)
      · intro z₁ z₂ hoth hle
        have hm_oth : ∀ j ≠ k, (g^[m] z₁) j = (g^[m] z₂) j := fun j hj => by
          have hStep : ∀ n : ℕ, ∀ w : Euc4, (g^[n] w) j = w j := fun n => by
            induction n with
            | zero => intro _; rfl
            | succ n ihn => intro w; rw [Function.iterate_succ_apply', coordShift4D_apply_other hj, ihn w]
          rw [hStep m z₁, hStep m z₂, hoth j hj]
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hg_mono _ _ hm_oth (ih.2 z₁ z₂ hoth hle)
  have hcore : ∀ m : ℕ, m ≤ N → ∀ z : Euc4,
      (∀ j ≠ k, z j ∈ Set.Icc (a₁ j) (b₁ j)) → z k ∈ Set.Icc lo hi →
      (∀ j ≠ k, (g^[m] z) j = z j) ∧ (g^[m] z) k = z k + (m : ℝ) * step := by
    intro m; induction m with
    | zero => intro _ _ _ _; exact ⟨fun _ _ => rfl, by simp⟩
    | succ m ih =>
      intro hmN z hoth hzk
      obtain ⟨hmo, hmk⟩ := ih (Nat.le_of_succ_le hmN) z hoth hzk
      have hm_lt : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_succ_le hmN
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hzk_in : (g^[m] z) k ∈ Set.Icc (a₁ k) (b₁ k) := by
        rw [hmk]
        have ht : (m : ℝ) * step = ((m : ℝ) / (N : ℝ)) * Δ := by dsimp only [step]; ring
        rw [ht]
        have hq0 : 0 ≤ (m : ℝ) / (N : ℝ) := div_nonneg hm_nn hN_pos.le
        have hq1 : (m : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hm_lt
        constructor
        · have h1 : a₁ k ≤ z k := hlo1.trans hzk.1
          have h2 : a₁ k ≤ z k + Δ := by linarith only [hlo2, hzk.1]
          nlinarith only [h1, h2, hq0, hq1]
        · have h1 : z k ≤ b₁ k := hzk.2.trans hhi1
          have h2 : z k + Δ ≤ b₁ k := by linarith only [hhi2, hzk.2]
          nlinarith only [h1, h2, hq0, hq1]
      have hall : ∀ i : Fin 4, (g^[m] z) i ∈ Set.Icc (a₁ i) (b₁ i) := fun i => by
        by_cases hi : i = k
        · subst hi; exact hzk_in
        · rw [hmo i hi]; exact hoth i hi
      refine ⟨fun j hj => by rw [Function.iterate_succ_apply', coordShift4D_apply_other hj, hmo j hj], ?_⟩
      rw [Function.iterate_succ_apply', coordShift4D_eq_add_on_core ha hb hall, hmk]
      push_cast; ring
  refine ⟨φ.iterate N,
    fun x hx => SmoothDiffeo4D.iterate_eq_self φ (hφ_out x hx) N,
    fun z hz => by
      obtain ⟨hW, hEq, hoth, hpos, hneg, hoo⟩ := (hit_props N).1 z hz
      exact ⟨g^[N] z, hW, hEq, hoth, hpos, hneg, hoo⟩,
    fun z₁ hz₁ z₂ hz₂ hoth hle => by
      obtain ⟨hW1, hEq1, -⟩ := (hit_props N).1 z₁ hz₁
      obtain ⟨hW2, hEq2, -⟩ := (hit_props N).1 z₂ hz₂
      rw [hEq1, hEq2, hleft _ hW1, hleft _ hW2]
      exact (hit_props N).2 z₁ z₂ hoth hle,
    fun z hoth hzk => ?_⟩
  have hz_box : z ∈ K_box := fun i => by
    by_cases hi : i = k
    · subst hi; exact ⟨(ha i).le.trans (hlo1.trans hzk.1), (hzk.2.trans hhi1).trans (hb i).le⟩
    · exact ⟨(ha i).le.trans (hoth i hi).1, (hoth i hi).2.trans (hb i).le⟩
  obtain ⟨hW, hEq, -⟩ := (hit_props N).1 z (hbox_sub hz_box)
  obtain ⟨hoN, hkN⟩ := hcore N le_rfl z hoth hzk
  refine ⟨g^[N] z, hW, hEq, hoN, ?_⟩
  rw [hkN]; dsimp only [step]; field_simp [hN_pos.ne']

end SmoothPlateauAndCoordShift

/-! ## Part 2 — Global `C^∞` Torus Angle & Polar Charts and Sheared `v₀`-Shift -/

section TorusAngleChartsAndV0Shift

/-- Angle `α ∈ (-π, π)` of a unit vector `θ ∈ S¹ \ {(1, 0)}` centered at `torusAntiE0 = (-1, 0)`:
`torusUnitAngle θ = 2 * Real.arctan (-(θ 1) / (1 - θ 0))`. -/
def torusUnitAngle (θ : Euc2) : ℝ :=
  2 * Real.arctan (-(θ 1) / (1 - θ 0))

lemma contDiffOn_torusUnitAngle :
    ContDiffOn ℝ ∞ torusUnitAngle {θ : Euc2 | θ 0 < 1} := by
  unfold torusUnitAngle
  have h0 : ContDiffOn ℝ ∞ (fun θ : Euc2 => θ 0) {θ : Euc2 | θ 0 < 1} :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
  have h1 : ContDiffOn ℝ ∞ (fun θ : Euc2 => θ 1) {θ : Euc2 | θ 0 < 1} :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
  refine contDiffOn_const.mul (Real.contDiff_arctan.comp_contDiffOn ?_)
  exact h1.neg.div (contDiffOn_const.sub h0) fun θ hθ => by
    change θ 0 < 1 at hθ; linarith only [hθ]

lemma torusUnitAngle_rotAngle2D {α : ℝ} (hα : |α| < Real.pi) :
    torusUnitAngle (rotAngle2D α torusAntiE0) = α := by
  have h1 : -(Real.pi / 2) < α / 2 := by linarith only [(abs_lt.mp hα).1]
  have h2 : α / 2 < Real.pi / 2 := by linarith only [(abs_lt.mp hα).2]
  have hcos_pos : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
  have hsin : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    have := Real.sin_two_mul (α / 2); rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at this
  have hcos : 1 + Real.cos α = 2 * Real.cos (α / 2) ^ 2 := by
    have := Real.cos_two_mul (α / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at this; linarith only [this]
  unfold torusUnitAngle rotAngle2D torusAntiE0
  simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_one,
    mul_zero, sub_zero, add_zero, neg_neg, sub_neg_eq_add]
  have hdiv : Real.sin α / (1 + Real.cos α) = Real.tan (α / 2) := by
    rw [hsin, hcos, Real.tan_eq_sin_div_cos]; field_simp [hcos_pos.ne']
  rw [hdiv, Real.arctan_tan h1 h2]; ring

lemma rotAngle2D_torusUnitAngle {θ : Euc2} (hθn : ‖θ‖ = 1) (hθ0 : θ 0 < 1) :
    rotAngle2D (torusUnitAngle θ) torusAntiE0 = θ := by
  have hsq : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
    have h := euc2_norm_sq_expand θ; rw [hθn] at h; linarith only [h]
  let t : ℝ := -(θ 1) / (1 - θ 0)
  have hden : 1 - θ 0 ≠ 0 := by linarith only [hθ0]
  have h1t : 1 + t ^ 2 = 2 / (1 - θ 0) := by
    dsimp only [t]; field_simp [hden]; nlinarith only [hsq]
  have h1t_pos : 0 < 1 + t ^ 2 := by positivity
  have hcos_a : Real.cos (Real.arctan t) = (√(1 + t ^ 2))⁻¹ := by
    rw [Real.cos_arctan, inv_eq_one_div]
  have hsin_a : Real.sin (Real.arctan t) = t / √(1 + t ^ 2) := Real.sin_arctan t
  have hcos2 : Real.cos (2 * Real.arctan t) = -(θ 0) := by
    rw [Real.cos_two_mul', hcos_a, hsin_a]
    have hs : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt h1t_pos.le
    change (√(1 + t ^ 2))⁻¹ ^ 2 - (t / √(1 + t ^ 2)) ^ 2 = -(θ 0)
    rw [inv_pow, div_pow t (√(1 + t ^ 2)), hs]
    have : (1 + t ^ 2)⁻¹ - t ^ 2 / (1 + t ^ 2) = (1 - t ^ 2) / (1 + t ^ 2) := by
      rw [inv_eq_one_div]; ring
    rw [this, h1t]
    dsimp only [t]; field_simp [hden]; nlinarith only [hsq]
  have hsin2 : Real.sin (2 * Real.arctan t) = -(θ 1) := by
    rw [Real.sin_two_mul, hsin_a, hcos_a]
    have hs : √(1 + t ^ 2) * √(1 + t ^ 2) = 1 + t ^ 2 := Real.mul_self_sqrt h1t_pos.le
    have : 2 * (t / √(1 + t ^ 2)) * (√(1 + t ^ 2))⁻¹ = (2 * t) / (√(1 + t ^ 2) * √(1 + t ^ 2)) := by ring
    rw [this, hs, h1t]
    dsimp only [t]; field_simp [hden]
  ext i; fin_cases i
  · change Real.cos (2 * Real.arctan t) * (-1) - Real.sin (2 * Real.arctan t) * 0 = θ 0
    rw [hcos2]; ring
  · change Real.sin (2 * Real.arctan t) * (-1) + Real.cos (2 * Real.arctan t) * 0 = θ 1
    rw [hsin2]; ring

lemma torusUnitAngle_abs_lt_pi (θ : Euc2) : |torusUnitAngle θ| < Real.pi := by
  unfold torusUnitAngle
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan (-(θ 1) / (1 - θ 0)),
    Real.arctan_lt_pi_div_two (-(θ 1) / (1 - θ 0))⟩
  linarith only [h]

/-- Global `C^∞` polar-angle torus chart `torusPolarAngleChart4D s (α, β, r, γ)` (`s = ±1`)
sending `(α, β, r, γ)` to `torusThickMap (rotAngle2D α (-e₀)) (rotAngle2D β (-e₀)) ![s*r*cos γ, s*r*sin γ]`. -/
def torusPolarAngleChart4D (s : ℝ) (q : Euc4) : Euc4 :=
  torusThickMap
    (rotAngle2D (q 0) torusAntiE0)
    (rotAngle2D (q 1) torusAntiE0)
    (WithLp.toLp 2 ![s * q 2 * Real.cos (q 3), s * q 2 * Real.sin (q 3)])

/-- Open domain of `torusPolarAngleChart4D s`: `|α| < π, |β| < π, r ∈ (1/4, 2), |γ| < π/2`. -/
def torusPolarAngleDom : Set Euc4 :=
  {q : Euc4 | |q 0| < Real.pi ∧ |q 1| < Real.pi ∧ 1 / 4 < q 2 ∧ q 2 < 2 ∧ |q 3| < Real.pi / 2}

/-- Open image of `torusPolarAngleChart4D s` inside `torusThickOpenDom`. -/
def torusPolarAngleImg (s : ℝ) : Set Euc4 :=
  {w : Euc4 | w ∈ torusThickOpenDom ∧
    (torusThickInvTheta w) 0 < 1 ∧ (torusThickInvPhi w) 0 < 1 ∧
    1 / 4 < ‖torusThickInvV w‖ ∧ ‖torusThickInvV w‖ < 2 ∧ 0 < s * (torusThickInvV w) 0}

/-- Explicit `C^∞` inverse of `torusPolarAngleChart4D s` on `torusPolarAngleImg s`. -/
def torusPolarAngleChartInv4D (w : Euc4) : Euc4 :=
  WithLp.toLp 2 ![
    torusUnitAngle (torusThickInvTheta w),
    torusUnitAngle (torusThickInvPhi w),
    ‖torusThickInvV w‖,
    Real.arctan ((torusThickInvV w) 1 / (torusThickInvV w) 0)]

lemma isOpen_torusPolarAngleDom : IsOpen torusPolarAngleDom := by
  have hp : ∀ i : Fin 4, Continuous (fun q : Euc4 => q i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hEq : torusPolarAngleDom =
      {q : Euc4 | |q 0| < Real.pi} ∩ {q : Euc4 | |q 1| < Real.pi} ∩
      {q : Euc4 | 1 / 4 < q 2} ∩ {q : Euc4 | q 2 < 2} ∩ {q : Euc4 | |q 3| < Real.pi / 2} := by
    ext q; simp only [torusPolarAngleDom, mem_inter_iff, mem_setOf_eq]; tauto
  rw [hEq]
  exact ((((isOpen_lt (hp 0).abs continuous_const).inter (isOpen_lt (hp 1).abs continuous_const)).inter
    (isOpen_lt continuous_const (hp 2))).inter (isOpen_lt (hp 2) continuous_const)).inter
    (isOpen_lt (hp 3).abs continuous_const)

lemma isOpen_torusPolarAngleImg (s : ℝ) : IsOpen (torusPolarAngleImg s) := by
  have hθ0 : ContinuousOn (fun w => (torusThickInvTheta w) 0) torusThickOpenDom :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
      (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn
  have hφ0 : ContinuousOn (fun w => (torusThickInvPhi w) 0) torusThickOpenDom :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
      ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
  have hv : ContinuousOn torusThickInvV torusThickOpenDom :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
  have hvn : ContinuousOn (fun w => ‖torusThickInvV w‖) torusThickOpenDom :=
    continuous_norm.comp_continuousOn hv
  have hv0 : ContinuousOn (fun w => s * (torusThickInvV w) 0) torusThickOpenDom :=
    continuousOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hv)
  have hEq : torusPolarAngleImg s =
      (torusThickOpenDom ∩ {w | (torusThickInvTheta w) 0 < 1}) ∩
      (torusThickOpenDom ∩ {w | (torusThickInvPhi w) 0 < 1}) ∩
      (torusThickOpenDom ∩ {w | 1 / 4 < ‖torusThickInvV w‖}) ∩
      (torusThickOpenDom ∩ {w | ‖torusThickInvV w‖ < 2}) ∩
      (torusThickOpenDom ∩ {w | 0 < s * (torusThickInvV w) 0}) := by
    ext w; simp only [torusPolarAngleImg, mem_inter_iff, mem_setOf_eq]; tauto
  rw [hEq]
  exact ((((hθ0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio).inter
    (hφ0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio)).inter
    (hvn.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Ioi)).inter
    (hvn.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio)).inter
    (hv0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Ioi)

lemma contDiff_torusPolarAngleChart4D (s : ℝ) : ContDiff ℝ ∞ (torusPolarAngleChart4D s) := by
  have hp : ∀ i : Fin 4, ContDiff ℝ ∞ (fun q : Euc4 => q i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hrot : ∀ i : Fin 4, ContDiff ℝ ∞ (fun q : Euc4 => rotAngle2D (q i) torusAntiE0) := fun i => by
    have hEq : (fun q : Euc4 => rotAngle2D (q i) torusAntiE0) =
        fun q => WithLp.toLp 2 ![-Real.cos (q i), -Real.sin (q i)] := by
      ext q j; fin_cases j <;> simp [rotAngle2D, torusAntiE0]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j => ?_)
    fin_cases j
    · exact (Real.contDiff_cos.comp (hp i)).neg
    · exact (Real.contDiff_sin.comp (hp i)).neg
  have hv : ContDiff ℝ ∞ (fun q : Euc4 =>
      (WithLp.toLp 2 ![s * q 2 * Real.cos (q 3), s * q 2 * Real.sin (q 3)] : Euc2)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j => ?_)
    fin_cases j
    · exact (contDiff_const.mul (hp 2)).mul (Real.contDiff_cos.comp (hp 3))
    · exact (contDiff_const.mul (hp 2)).mul (Real.contDiff_sin.comp (hp 3))
  unfold torusPolarAngleChart4D torusThickMap
  have hv0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hv
  have hv1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hv
  exact euc2ProdToEuc4CLM.contDiff.comp
    (((contDiff_const.add (contDiff_const.mul hv0)).smul (hrot 0)).prodMk
      ((contDiff_const.add (contDiff_const.mul hv1)).smul (hrot 1)))

lemma contDiffOn_torusPolarAngleChartInv4D (s : ℝ) :
    ContDiffOn ℝ ∞ torusPolarAngleChartInv4D (torusPolarAngleImg s) := by
  have hsub : torusPolarAngleImg s ⊆ torusThickOpenDom := fun _ hw => hw.1
  have hθ : ContDiffOn ℝ ∞ torusThickInvTheta (torusPolarAngleImg s) :=
    (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).mono hsub
  have hφ : ContDiffOn ℝ ∞ torusThickInvPhi (torusPolarAngleImg s) :=
    ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).mono hsub
  have hv : ContDiffOn ℝ ∞ torusThickInvV (torusPolarAngleImg s) :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).mono hsub
  have hv0 : ContDiffOn ℝ ∞ (fun w => (torusThickInvV w) 0) (torusPolarAngleImg s) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hv
  have hv1 : ContDiffOn ℝ ∞ (fun w => (torusThickInvV w) 1) (torusPolarAngleImg s) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hv
  unfold torusPolarAngleChartInv4D
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
  fin_cases i
  · exact contDiffOn_torusUnitAngle.comp hθ fun w hw => hw.2.1
  · exact contDiffOn_torusUnitAngle.comp hφ fun w hw => hw.2.2.1
  · intro w hw
    have hne : torusThickInvV w ≠ 0 := norm_ne_zero_iff.mp (by linarith only [hw.2.2.2.1])
    exact (contDiffAt_norm ℝ hne).comp_contDiffWithinAt w (hv w hw)
  · refine Real.contDiff_arctan.comp_contDiffOn (hv1.div hv0 fun w hw h0 => ?_)
    have := hw.2.2.2.2.2; rw [h0, mul_zero] at this; exact lt_irrefl 0 this

lemma torusPolarAngleChart4D_maps {s : ℝ} (hs : s = 1 ∨ s = -1) {q : Euc4} (hq : q ∈ torusPolarAngleDom) :
    torusPolarAngleChart4D s q ∈ torusPolarAngleImg s ∧
    torusPolarAngleChartInv4D (torusPolarAngleChart4D s q) = q := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hθn : ‖rotAngle2D (q 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D]; have h : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
    nlinarith only [h, norm_nonneg torusAntiE0]
  have hφn : ‖rotAngle2D (q 1) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D]; have h : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
    nlinarith only [h, norm_nonneg torusAntiE0]
  let v : Euc2 := WithLp.toLp 2 ![s * q 2 * Real.cos (q 3), s * q 2 * Real.sin (q 3)]
  have hvn : ‖v‖ = q 2 := by
    have hsq : ‖v‖ ^ 2 = q 2 ^ 2 := by
      rw [euc2_norm_sq_expand]; simp only [v, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcs := Real.cos_sq_add_sin_sq (q 3)
      calc (s * q 2 * Real.cos (q 3)) ^ 2 + (s * q 2 * Real.sin (q 3)) ^ 2
          = s ^ 2 * q 2 ^ 2 * (Real.cos (q 3) ^ 2 + Real.sin (q 3) ^ 2) := by ring
        _ = q 2 ^ 2 := by rw [hs2, hcs]; ring
    nlinarith only [hsq, norm_nonneg v, hq.2.2.1]
  have hv_le2 : ‖v‖ < 2 := by rw [hvn]; exact hq.2.2.2.1
  have hdom : torusPolarAngleChart4D s q ∈ torusThickOpenDom := by
    change 1 / 2 < ‖(euc4ToEuc2Prod (torusPolarAngleChart4D s q)).1‖ ∧
      ‖(euc4ToEuc2Prod (torusPolarAngleChart4D s q)).1‖ < 3 / 2 ∧
      1 / 2 < ‖(euc4ToEuc2Prod (torusPolarAngleChart4D s q)).2‖ ∧
      ‖(euc4ToEuc2Prod (torusPolarAngleChart4D s q)).2‖ < 3 / 2
    unfold torusPolarAngleChart4D torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h0 := lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)) hv_le2
    have h1 := lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)) hv_le2
    have hp0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith only [(abs_lt.mp h0).1]
    have hp1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith only [(abs_lt.mp h1).1]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp0, hθn, mul_one,
      norm_smul, Real.norm_eq_abs, abs_of_pos hp1, hφn, mul_one]
    refine ⟨by linarith only [(abs_lt.mp h0).1],
      by linarith only [(abs_lt.mp h0).2],
      by linarith only [(abs_lt.mp h1).1],
      by linarith only [(abs_lt.mp h1).2]⟩
  have hinv_θ : torusThickInvTheta (torusPolarAngleChart4D s q) = rotAngle2D (q 0) torusAntiE0 := by
    unfold torusPolarAngleChart4D torusThickMap torusThickInvTheta
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h0 := PiLp.norm_apply_le v (0 : Fin 2); rw [Real.norm_eq_abs] at h0
    have hp0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith only [(abs_le.mp (h0.trans hv_le2.le)).1]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp0, hθn, mul_one, smul_smul, inv_mul_cancel₀ hp0.ne', one_smul]
  have hinv_φ : torusThickInvPhi (torusPolarAngleChart4D s q) = rotAngle2D (q 1) torusAntiE0 := by
    unfold torusPolarAngleChart4D torusThickMap torusThickInvPhi
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h1 := PiLp.norm_apply_le v (1 : Fin 2); rw [Real.norm_eq_abs] at h1
    have hp1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith only [(abs_le.mp (h1.trans hv_le2.le)).1]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp1, hφn, mul_one, smul_smul, inv_mul_cancel₀ hp1.ne', one_smul]
  have hinv_v : torusThickInvV (torusPolarAngleChart4D s q) = v := by
    unfold torusPolarAngleChart4D torusThickMap torusThickInvV
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h0 := PiLp.norm_apply_le v (0 : Fin 2); rw [Real.norm_eq_abs] at h0
    have h1 := PiLp.norm_apply_le v (1 : Fin 2); rw [Real.norm_eq_abs] at h1
    have hp0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith only [(abs_le.mp (h0.trans hv_le2.le)).1]
    have hp1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith only [(abs_le.mp (h1.trans hv_le2.le)).1]
    ext i; fin_cases i
    · change 4 * (‖(1 + 1 / 4 * v 0) • rotAngle2D (q 0) torusAntiE0‖ - 1) = v 0
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp0, hθn, mul_one]; ring
    · change 4 * (‖(1 + 1 / 4 * v 1) • rotAngle2D (q 1) torusAntiE0‖ - 1) = v 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp1, hφn, mul_one]; ring
  have hcos3 : 0 < Real.cos (q 3) := Real.cos_pos_of_mem_Ioo (abs_lt.mp hq.2.2.2.2)
  have hθ0_lt : (rotAngle2D (q 0) torusAntiE0) 0 < 1 := by
    change Real.cos (q 0) * (-1) - Real.sin (q 0) * 0 < 1
    have hc : -(1 : ℝ) < Real.cos (q 0) := by
      have hne : Real.cos (q 0) ≠ -1 := fun h => by
        have hsq := Real.cos_sq_add_sin_sq (q 0)
        have hsin0 : Real.sin (q 0) = 0 := by nlinarith only [h, hsq]
        rcases Real.sin_eq_zero_iff_cos_eq.mp hsin0 with hc1 | hc1
        · linarith only [h, hc1]
        · have hpi := Real.cos_eq_neg_one_iff.mp h
          rcases hpi with ⟨k, hk⟩
          have hlt := abs_lt.mp hq.1
          have : k = 0 ∨ k = -1 ∨ k ≤ -2 ∨ 1 ≤ k := by omega
          rcases this with rfl | rfl | hk2 | hk1
          · simp at hk; linarith only [hk, hlt.2]
          · simp at hk; linarith only [hk, hlt.1]
          · have : (k : ℝ) ≤ -2 := by exact_mod_cast hk2
            nlinarith only [hk, hlt.1, this, Real.pi_pos]
          · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            nlinarith only [hk, hlt.2, this, Real.pi_pos]
      exact lt_of_le_of_ne (Real.neg_one_le_cos _) hne.symm
    linarith only [hc]
  have hφ0_lt : (rotAngle2D (q 1) torusAntiE0) 0 < 1 := by
    change Real.cos (q 1) * (-1) - Real.sin (q 1) * 0 < 1
    have hc : -(1 : ℝ) < Real.cos (q 1) := by
      have hne : Real.cos (q 1) ≠ -1 := fun h => by
        rcases Real.cos_eq_neg_one_iff.mp h with ⟨k, hk⟩
        have hlt := abs_lt.mp hq.2.1
        have : k = 0 ∨ k = -1 ∨ k ≤ -2 ∨ 1 ≤ k := by omega
        rcases this with rfl | rfl | hk2 | hk1
        · simp at hk; linarith only [hk, hlt.2]
        · simp at hk; linarith only [hk, hlt.1]
        · have : (k : ℝ) ≤ -2 := by exact_mod_cast hk2
          nlinarith only [hk, hlt.1, this, Real.pi_pos]
        · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          nlinarith only [hk, hlt.2, this, Real.pi_pos]
      exact lt_of_le_of_ne (Real.neg_one_le_cos _) hne.symm
    linarith only [hc]
  have hsv0 : 0 < s * v 0 := by
    change 0 < s * (s * q 2 * Real.cos (q 3))
    have : s * (s * q 2 * Real.cos (q 3)) = s ^ 2 * (q 2 * Real.cos (q 3)) := by ring
    rw [this, hs2, one_mul]; exact mul_pos (by linarith only [hq.2.2.1]) hcos3
  refine ⟨⟨hdom, hinv_θ ▸ hθ0_lt, hinv_φ ▸ hφ0_lt, hinv_v ▸ hvn.symm ▸ hq.2.2.1, hinv_v ▸ hv_le2, hinv_v ▸ hsv0⟩, ?_⟩
  ext i; fin_cases i
  · change torusUnitAngle (torusThickInvTheta (torusPolarAngleChart4D s q)) = q 0
    rw [hinv_θ, torusUnitAngle_rotAngle2D hq.1]
  · change torusUnitAngle (torusThickInvPhi (torusPolarAngleChart4D s q)) = q 1
    rw [hinv_φ, torusUnitAngle_rotAngle2D hq.2.1]
  · change ‖torusThickInvV (torusPolarAngleChart4D s q)‖ = q 2
    rw [hinv_v, hvn]
  · change Real.arctan ((torusThickInvV (torusPolarAngleChart4D s q)) 1 /
        (torusThickInvV (torusPolarAngleChart4D s q)) 0) = q 3
    rw [hinv_v]
    have hne : s * q 2 ≠ 0 := by
      have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      exact mul_ne_zero hs0 (by linarith only [hq.2.2.1])
    have hdiv : v 1 / v 0 = Real.tan (q 3) := by
      change (s * q 2 * Real.sin (q 3)) / (s * q 2 * Real.cos (q 3)) = Real.tan (q 3)
      rw [Real.tan_eq_sin_div_cos, mul_div_mul_left _ _ hne]
    rw [hdiv, Real.arctan_tan (abs_lt.mp hq.2.2.2.2).1 (abs_lt.mp hq.2.2.2.2).2]

lemma torusPolarAngleChart4D_rightInv {s : ℝ} (hs : s = 1 ∨ s = -1) {w : Euc4} (hw : w ∈ torusPolarAngleImg s) :
    torusPolarAngleChartInv4D w ∈ torusPolarAngleDom ∧
    torusPolarAngleChart4D s (torusPolarAngleChartInv4D w) = w := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h1 : 0 < ‖(euc4ToEuc2Prod w).1‖ := by linarith only [hw.1.1]
  have h2 : 0 < ‖(euc4ToEuc2Prod w).2‖ := by linarith only [hw.1.2.2.1]
  have hθn : ‖torusThickInvTheta w‖ = 1 := by
    unfold torusThickInvTheta
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1, inv_mul_cancel₀ h1.ne']
  have hφn : ‖torusThickInvPhi w‖ = 1 := by
    unfold torusThickInvPhi
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2, inv_mul_cancel₀ h2.ne']
  refine ⟨⟨torusUnitAngle_abs_lt_pi _, torusUnitAngle_abs_lt_pi _, hw.2.2.2.1, hw.2.2.2.2.1,
    abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩⟩, ?_⟩
  unfold torusPolarAngleChart4D torusPolarAngleChartInv4D
  simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [rotAngle2D_torusUnitAngle hθn hw.2.1, rotAngle2D_torusUnitAngle hφn hw.2.2.1]
  let v := torusThickInvV w
  have hsv0 : 0 < s * v 0 := hw.2.2.2.2.2
  have hv0_ne : v 0 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hsv0; exact lt_irrefl 0 hsv0
  have hvn_pos : 0 < ‖v‖ := by linarith only [hw.2.2.2.1]
  have hsq : √(1 + (v 1 / v 0) ^ 2) = ‖v‖ / (s * v 0) := by
    have hrhs : 0 ≤ ‖v‖ / (s * v 0) := div_nonneg hvn_pos.le hsv0.le
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) hrhs]
    have hve := (euc2_norm_sq_expand v).symm
    have hsv2 : (s * v 0) ^ 2 = v 0 ^ 2 := by
      calc (s * v 0) ^ 2 = s ^ 2 * v 0 ^ 2 := by ring
        _ = v 0 ^ 2 := by rw [hs2, one_mul]
    rw [div_pow, div_pow, hsv2, ← hve]; field_simp [hv0_ne]
  have hvEq : (WithLp.toLp 2 ![s * ‖v‖ * Real.cos (Real.arctan (v 1 / v 0)),
      s * ‖v‖ * Real.sin (Real.arctan (v 1 / v 0))] : Euc2) = v := by
    ext i; fin_cases i
    · change s * ‖v‖ * Real.cos (Real.arctan (v 1 / v 0)) = v 0
      rw [Real.cos_arctan, hsq]
      calc s * ‖v‖ * (1 / (‖v‖ / (s * v 0))) = s ^ 2 * v 0 := by field_simp [hvn_pos.ne', hsv0.ne']
        _ = v 0 := by rw [hs2, one_mul]
    · change s * ‖v‖ * Real.sin (Real.arctan (v 1 / v 0)) = v 1
      rw [Real.sin_arctan, hsq]
      calc s * ‖v‖ * (v 1 / v 0 / (‖v‖ / (s * v 0))) = s ^ 2 * v 1 := by field_simp [hvn_pos.ne', hsv0.ne', hv0_ne]
        _ = v 1 := by rw [hs2, one_mul]
  rw [hvEq, torusThickMap_torusThickInv hw.1]

/-- Sheared `v₀`-shift on `torusThickOpenDom` uniform over ALL `φ ∈ S¹` (when `usePhi = false`)
or over ALL `θ ∈ S¹` (when `usePhi = true`), with exact spherical cutoff `‖v‖ = R` (`s = ±1`)! -/
def torusV0ShiftRaw (usePhi : Bool) (s R : ℝ) (a₀ a₁ b₁ b₀ : Fin 3 → ℝ) (c : ℝ) (w : Euc4) : Euc4 :=
  let angV := if usePhi then torusThickInvPhi w else torusThickInvTheta w
  let v := torusThickInvV w
  let u := v 0 - s * (√(R ^ 2 - (v 1) ^ 2) - 1)
  let fac := c * smoothPlateau1D (a₀ 0) (a₁ 0) (b₁ 0) (b₀ 0) (torusUnitAngle angV) *
      smoothPlateau1D (a₀ 2) (a₁ 2) (b₁ 2) (b₀ 2) (v 1)
  let v0' := v 0 + fac * smoothPlateau1D (a₀ 1) (a₁ 1) (b₁ 1) (b₀ 1) u
  torusThickMap (torusThickInvTheta w) (torusThickInvPhi w) (WithLp.toLp 2 ![v0', v 1])

/-- **Uniform-Over-`S¹` Sheared `v₀`-Shift Diffeomorphism (`exists_torusV0Shift_diffeo`)**:
Shifts `v₀` rigidly by `Δ` on the core plateau (uniformly over ALL `φ ∈ S¹` when `usePhi = false`,
or ALL `θ ∈ S¹` when `usePhi = true`), fixing EVERY point outside the sheared box
`ang ∈ (a₀ 0, b₀ 0) ∧ u ∈ (a₀ 1, b₀ 1) ∧ v₁ ∈ (a₀ 2, b₀ 2)` where
`u = v₀ - s * (√(R² - v₁²) - 1)`, preserving `θ`, `φ`, and `v₁` IDENTICALLY! -/
theorem exists_torusV0Shift_diffeo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {W_tor : Set Euc4} {F : Euc4 → M} {inv : M → Euc4}
    (hW_open : IsOpen W_tor) (hW_dom : W_tor ⊆ torusThickOpenDom) (hFW_open : IsOpen (F '' W_tor))
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W_tor)
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W_tor))
    (hleft : ∀ z ∈ W_tor, inv (F z) = z)
    (hright : ∀ y ∈ F '' W_tor, F (inv y) = y)
    (usePhi : Bool) {s R : ℝ} (hs : s = 1 ∨ s = -1) (hR1 : 1 ≤ R) (hR2 : R ≤ 5 / 4)
    (a₀ a₁ b₁ b₀ : Fin 3 → ℝ)
    (ha : ∀ i, a₀ i < a₁ i) (hab : ∀ i, a₁ i ≤ b₁ i) (hb : ∀ i, b₁ i < b₀ i)
    (hang_bd : -1 / 4 ≤ a₀ 0 ∧ b₀ 0 ≤ 1 / 4)
    (hu_bd : -1 ≤ a₀ 1 ∧ b₀ 1 ≤ 1)
    (hv1_bd : -1 / 4 ≤ a₀ 2 ∧ b₀ 2 ≤ 1 / 4)
    (hsupp_W : ∀ (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 →
      (if usePhi then φ else θ) 0 < 1 →
      torusUnitAngle (if usePhi then φ else θ) ∈ Set.Icc (a₀ 0) (b₀ 0) →
      v 0 - s * (√(R ^ 2 - (v 1) ^ 2) - 1) ∈ Set.Icc (a₀ 1) (b₀ 1) →
      v 1 ∈ Set.Icc (a₀ 2) (b₀ 2) →
      torusThickMap θ φ v ∈ W_tor)
    {lo hi Δ : ℝ} (hlo1 : a₁ 1 ≤ lo) (hhi1 : hi ≤ b₁ 1)
    (hlo2 : a₁ 1 ≤ lo + Δ) (hhi2 : hi + Δ ≤ b₁ 1) :
    ∃ Φ : SmoothDiffeo4D M,
      (∀ x : M, x ∉ F '' {w : Euc4 | w ∈ W_tor ∧
          (if usePhi then torusThickInvPhi w else torusThickInvTheta w) 0 < 1 ∧
          torusUnitAngle (if usePhi then torusThickInvPhi w else torusThickInvTheta w) ∈ Set.Ioo (a₀ 0) (b₀ 0) ∧
          (torusThickInvV w) 0 - s * (√(R ^ 2 - ((torusThickInvV w) 1) ^ 2) - 1) ∈ Set.Ioo (a₀ 1) (b₀ 1) ∧
          (torusThickInvV w) 1 ∈ Set.Ioo (a₀ 2) (b₀ 2)} → Φ x = x) ∧
      (∀ w ∈ W_tor, ∃ w' ∈ W_tor, Φ (F w) = F w' ∧
        torusThickInvTheta w' = torusThickInvTheta w ∧
        torusThickInvPhi w' = torusThickInvPhi w ∧
        (torusThickInvV w') 1 = (torusThickInvV w) 1 ∧
        (0 ≤ Δ → (torusThickInvV w) 0 ≤ (torusThickInvV w') 0) ∧
        (Δ ≤ 0 → (torusThickInvV w') 0 ≤ (torusThickInvV w) 0) ∧
        ((torusThickInvV w) 0 - s * (√(R ^ 2 - ((torusThickInvV w) 1) ^ 2) - 1) ∈ Set.Ioo (a₀ 1) (b₀ 1) →
          (torusThickInvV w') 0 - s * (√(R ^ 2 - ((torusThickInvV w') 1) ^ 2) - 1) ∈ Set.Ioo (a₀ 1) (b₀ 1))) ∧
      (∀ w ∈ W_tor,
        (if usePhi then torusThickInvPhi w else torusThickInvTheta w) 0 < 1 →
        torusUnitAngle (if usePhi then torusThickInvPhi w else torusThickInvTheta w) ∈ Set.Icc (a₁ 0) (b₁ 0) →
        (torusThickInvV w) 0 - s * (√(R ^ 2 - ((torusThickInvV w) 1) ^ 2) - 1) ∈ Set.Icc lo hi →
        (torusThickInvV w) 1 ∈ Set.Icc (a₁ 2) (b₁ 2) →
        ∃ w' ∈ W_tor, Φ (F w) = F w' ∧
          torusThickInvTheta w' = torusThickInvTheta w ∧
          torusThickInvPhi w' = torusThickInvPhi w ∧
          (torusThickInvV w') 1 = (torusThickInvV w) 1 ∧
          (torusThickInvV w') 0 = (torusThickInvV w) 0 + Δ) := by
  classical
  obtain ⟨Cu, hCu_pos, hCu⟩ := deriv_smoothPlateau1D_bound (ha 1) (hab 1) (hb 1)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * |Δ| * Cu)
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let step : ℝ := Δ / (N : ℝ)
  have hstep_le : |step| * Cu ≤ 1 / 2 := by
    dsimp only [step]
    rw [abs_div, abs_of_pos hN_pos, div_mul_eq_mul_div, div_le_iff₀ hN_pos]
    have hlt : (N₀ : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self N₀
    nlinarith only [hN₀, hlt, hCu_pos, abs_nonneg Δ]
  let angVec : Euc4 → Euc2 := fun w => if usePhi then torusThickInvPhi w else torusThickInvTheta w
  let shiftOf : ℝ → ℝ := fun v1 => s * (√(R ^ 2 - v1 ^ 2) - 1)
  have hshift_bd : ∀ v1 : ℝ, |v1| ≤ 1 / 2 → |shiftOf v1| ≤ 1 / 2 := fun v1 hv1 => by
    dsimp only [shiftOf]
    have hsq1 : (3 / 4 : ℝ) ≤ R ^ 2 - v1 ^ 2 := by
      have hv12 : v1 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [hv1, abs_nonneg v1]
      nlinarith only [hR1, hv12]
    have hsq2 : R ^ 2 - v1 ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by nlinarith only [hR1, hR2, sq_nonneg v1]
    have hrt1 : (1 / 2 : ℝ) ≤ √(R ^ 2 - v1 ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by linarith only [hsq1])
    have hrt2 : √(R ^ 2 - v1 ^ 2) ≤ 5 / 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
      exact Real.sqrt_le_sqrt hsq2
    rw [abs_mul]
    have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [hs1, one_mul, abs_le]; constructor <;> linarith only [hrt1, hrt2]
  let U_dom : Set Euc4 :=
    torusThickOpenDom ∩ {w : Euc4 | (angVec w) 0 < 1 ∧ |(torusThickInvV w) 1| < 1 / 2}
  have hUdom_open : IsOpen U_dom := by
    have hang_c : ContinuousOn (fun w => (angVec w) 0) torusThickOpenDom := by
      cases usePhi
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
          (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
          ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have hv1_c : ContinuousOn (fun w => |(torusThickInvV w) 1|) torusThickOpenDom :=
      continuous_abs.comp_continuousOn ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
        ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn)
    have hEq : U_dom = (torusThickOpenDom ∩ {w | (angVec w) 0 < 1}) ∩
        (torusThickOpenDom ∩ {w | |(torusThickInvV w) 1| < 1 / 2}) := by
      ext w; simp only [U_dom, mem_inter_iff, mem_setOf_eq]; tauto
    rw [hEq]
    exact (hang_c.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio).inter
      (hv1_c.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio)
  let K_g : Set Euc4 :=
    {w : Euc4 | w ∈ U_dom ∧ torusUnitAngle (angVec w) ∈ Set.Icc (a₀ 0) (b₀ 0) ∧
      (torusThickInvV w) 0 - shiftOf ((torusThickInvV w) 1) ∈ Set.Icc (a₀ 1) (b₀ 1) ∧
      (torusThickInvV w) 1 ∈ Set.Icc (a₀ 2) (b₀ 2)}
  have hKg_sub_W : K_g ⊆ W_tor := fun w hw => by
    have h1 : 0 < ‖(euc4ToEuc2Prod w).1‖ := by linarith only [hw.1.1.1]
    have h2 : 0 < ‖(euc4ToEuc2Prod w).2‖ := by linarith only [hw.1.1.2.2.1]
    have hθn : ‖torusThickInvTheta w‖ = 1 := by
      unfold torusThickInvTheta
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1, inv_mul_cancel₀ h1.ne']
    have hφn : ‖torusThickInvPhi w‖ = 1 := by
      unfold torusThickInvPhi
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2, inv_mul_cancel₀ h2.ne']
    rw [← torusThickMap_torusThickInv hw.1.1]
    exact hsupp_W _ _ _ hθn hφn hw.1.2.1 hw.2.1 hw.2.2.1 hw.2.2.2
  have hKg_cpt : IsCompact K_g := by
    let S_box : Set ((((ℝ × BoundaryS1) × ℝ) × ℝ)) :=
      ((Set.Icc (a₀ 0) (b₀ 0) ×ˢ (Set.univ : Set BoundaryS1)) ×ˢ Set.Icc (a₀ 1) (b₀ 1)) ×ˢ Set.Icc (a₀ 2) (b₀ 2)
    haveI : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have hSbox_cpt : IsCompact S_box :=
      ((isCompact_Icc.prod isCompact_univ).prod isCompact_Icc).prod isCompact_Icc
    let buildW : (((ℝ × BoundaryS1) × ℝ) × ℝ) → Euc4 := fun q =>
      let rot := rotAngle2D q.1.1.1 torusAntiE0
      let oth := q.1.1.2.1
      let v : Euc2 := WithLp.toLp 2 ![q.1.2 + shiftOf q.2, q.2]
      if usePhi then torusThickMap oth rot v else torusThickMap rot oth v
    have hbuild_cont : Continuous buildW := by
      have hrot : Continuous (fun q : (((ℝ × BoundaryS1) × ℝ) × ℝ) => rotAngle2D q.1.1.1 torusAntiE0) := by
        have hEq : (fun q : (((ℝ × BoundaryS1) × ℝ) × ℝ) => rotAngle2D q.1.1.1 torusAntiE0) =
            fun q => WithLp.toLp 2 ![-Real.cos q.1.1.1, -Real.sin q.1.1.1] := by
          ext q i; fin_cases i <;> simp [rotAngle2D, torusAntiE0]
        rw [hEq]
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact (Real.continuous_cos.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))).neg
        · exact (Real.continuous_sin.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))).neg
      have hoth : Continuous (fun q : (((ℝ × BoundaryS1) × ℝ) × ℝ) => q.1.1.2.1) :=
        continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))
      have hv : Continuous (fun q : (((ℝ × BoundaryS1) × ℝ) × ℝ) =>
          (WithLp.toLp 2 ![q.1.2 + shiftOf q.2, q.2] : Euc2)) := by
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact (continuous_snd.comp continuous_fst).add
            (continuous_const.mul ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_snd.pow 2))).sub continuous_const))
        · exact continuous_snd
      have hv0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hv
      have hv1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hv
      cases usePhi
      · exact euc2ProdToEuc4CLM.continuous.comp
          (((continuous_const.add (continuous_const.mul hv0)).smul hrot).prodMk
            ((continuous_const.add (continuous_const.mul hv1)).smul hoth))
      · exact euc2ProdToEuc4CLM.continuous.comp
          (((continuous_const.add (continuous_const.mul hv0)).smul hoth).prodMk
            ((continuous_const.add (continuous_const.mul hv1)).smul hrot))
    have hEq : K_g = buildW '' S_box := by
      ext w; constructor
      · intro hw
        have h1 : 0 < ‖(euc4ToEuc2Prod w).1‖ := by linarith only [hw.1.1.1]
        have h2 : 0 < ‖(euc4ToEuc2Prod w).2‖ := by linarith only [hw.1.1.2.2.1]
        have hθn : ‖torusThickInvTheta w‖ = 1 := by
          unfold torusThickInvTheta
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1, inv_mul_cancel₀ h1.ne']
        have hφn : ‖torusThickInvPhi w‖ = 1 := by
          unfold torusThickInvPhi
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2, inv_mul_cancel₀ h2.ne']
        let othS : BoundaryS1 := if usePhi then ⟨torusThickInvTheta w, mem_sphere_zero_iff_norm.mpr hθn⟩
          else ⟨torusThickInvPhi w, mem_sphere_zero_iff_norm.mpr hφn⟩
        refine ⟨(((torusUnitAngle (angVec w), othS),
          (torusThickInvV w) 0 - shiftOf ((torusThickInvV w) 1)), (torusThickInvV w) 1),
          ⟨⟨⟨hw.2.1, trivial⟩, hw.2.2.1⟩, hw.2.2.2⟩, ?_⟩
        have hvEq : (WithLp.toLp 2 ![((torusThickInvV w) 0 - shiftOf ((torusThickInvV w) 1)) +
            shiftOf ((torusThickInvV w) 1), (torusThickInvV w) 1] : Euc2) = torusThickInvV w := by
          ext i; fin_cases i <;> simp
        dsimp only [buildW]
        rw [hvEq]
        cases usePhi
        · change torusThickMap (rotAngle2D (torusUnitAngle (torusThickInvTheta w)) torusAntiE0)
            (torusThickInvPhi w) (torusThickInvV w) = w
          rw [rotAngle2D_torusUnitAngle hθn hw.1.2.1, torusThickMap_torusThickInv hw.1.1]
        · change torusThickMap (torusThickInvTheta w)
            (rotAngle2D (torusUnitAngle (torusThickInvPhi w)) torusAntiE0) (torusThickInvV w) = w
          rw [rotAngle2D_torusUnitAngle hφn hw.1.2.1, torusThickMap_torusThickInv hw.1.1]
      · rintro ⟨q, hq, rfl⟩
        have hq0_abs : |q.1.1.1| < Real.pi := by
          have h1 : |q.1.1.1| ≤ 1 / 4 := abs_le.mpr ⟨by linarith only [hang_bd.1, hq.1.1.1.1], by linarith only [hang_bd.2, hq.1.1.1.2]⟩
          linarith only [h1, Real.pi_gt_d2]
        have hq2_abs : |q.2| ≤ 1 / 4 := abs_le.mpr ⟨by linarith only [hv1_bd.1, hq.2.1], by linarith only [hv1_bd.2, hq.2.2]⟩
        have hsh := hshift_bd q.2 (by linarith only [hq2_abs])
        have hv0_abs : |q.1.2 + shiftOf q.2| ≤ 3 / 2 := by
          have hq1_abs : |q.1.2| ≤ 1 := abs_le.mpr ⟨by linarith only [hu_bd.1, hq.1.2.1], by linarith only [hu_bd.2, hq.1.2.2]⟩
          exact (abs_add_le _ _).trans (by linarith only [hq1_abs, hsh])
        have hrotn : ‖rotAngle2D q.1.1.1 torusAntiE0‖ = 1 := by
          rw [norm_rotAngle2D]; have h : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
          nlinarith only [h, norm_nonneg torusAntiE0]
        have hothn : ‖(q.1.1.2 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.1.1.2.2
        have hrot0 : (rotAngle2D q.1.1.1 torusAntiE0) 0 < 1 := by
          change Real.cos q.1.1.1 * (-1) - Real.sin q.1.1.1 * 0 < 1
          have hcos : 1 / 2 ≤ Real.cos q.1.1.1 := by
            have h1 : |q.1.1.1| ≤ 1 / 4 := abs_le.mpr ⟨by linarith only [hang_bd.1, hq.1.1.1.1], by linarith only [hang_bd.2, hq.1.1.1.2]⟩
            have hsq : q.1.1.1 ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [h1, abs_nonneg q.1.1.1]
            linarith only [hsq, Real.one_sub_sq_div_two_le_cos (x := q.1.1.1)]
          linarith only [hcos]
        let v : Euc2 := WithLp.toLp 2 ![q.1.2 + shiftOf q.2, q.2]
        have hp0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by change 0 < 1 + 1 / 4 * (q.1.2 + shiftOf q.2); linarith only [(abs_le.mp hv0_abs).1]
        have hp1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by change 0 < 1 + 1 / 4 * q.2; linarith only [(abs_le.mp hq2_abs).1]
        have hdom_mk : ∀ θ φ : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 →
            torusThickMap θ φ v ∈ torusThickOpenDom ∧
            torusThickInvTheta (torusThickMap θ φ v) = θ ∧
            torusThickInvPhi (torusThickMap θ φ v) = φ ∧
            torusThickInvV (torusThickMap θ φ v) = v := fun θ φ hθ hφ => by
          refine ⟨?_, ?_, ?_, ?_⟩
          · change 1 / 2 < ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ ∧
              ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ < 3 / 2 ∧
              1 / 2 < ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ ∧
              ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ < 3 / 2
            unfold torusThickMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp0, hθ, mul_one,
              norm_smul, Real.norm_eq_abs, abs_of_pos hp1, hφ, mul_one]
            exact ⟨by change _ < 1 + 1 / 4 * (q.1.2 + shiftOf q.2); linarith only [(abs_le.mp hv0_abs).1],
              by change 1 + 1 / 4 * (q.1.2 + shiftOf q.2) < _; linarith only [(abs_le.mp hv0_abs).2],
              by change _ < 1 + 1 / 4 * q.2; linarith only [(abs_le.mp hq2_abs).1],
              by change 1 + 1 / 4 * q.2 < _; linarith only [(abs_le.mp hq2_abs).2]⟩
          · unfold torusThickMap torusThickInvTheta; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp0, hθ, mul_one, smul_smul, inv_mul_cancel₀ hp0.ne', one_smul]
          · unfold torusThickMap torusThickInvPhi; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp1, hφ, mul_one, smul_smul, inv_mul_cancel₀ hp1.ne', one_smul]
          · unfold torusThickMap torusThickInvV; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            ext i; fin_cases i
            · change 4 * (‖(1 + 1 / 4 * v 0) • θ‖ - 1) = v 0
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp0, hθ, mul_one]; ring
            · change 4 * (‖(1 + 1 / 4 * v 1) • φ‖ - 1) = v 1
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp1, hφ, mul_one]; ring
        cases usePhi
        · have hm := hdom_mk _ _ hrotn hothn
          refine ⟨⟨hm.1, ?_, ?_⟩, ?_, ?_, ?_⟩
          · dsimp only [angVec, buildW]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hm.2.1]; exact hrot0
          · dsimp only [buildW]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hm.2.2.2]; change |q.2| < 1 / 2; linarith only [hq2_abs]
          · dsimp only [angVec, buildW]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hm.2.1, torusUnitAngle_rotAngle2D hq0_abs]; exact hq.1.1.1
          · dsimp only [buildW]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hm.2.2.2]; change (q.1.2 + shiftOf q.2) - shiftOf q.2 ∈ _; simpa using hq.1.2
          · dsimp only [buildW]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hm.2.2.2]; exact hq.2
        · have hm := hdom_mk _ _ hothn hrotn
          refine ⟨⟨hm.1, ?_, ?_⟩, ?_, ?_, ?_⟩
          · dsimp only [angVec, buildW]; simp only [↓reduceIte]; rw [hm.2.2.1]; exact hrot0
          · dsimp only [buildW]; simp only [↓reduceIte]; rw [hm.2.2.2]; change |q.2| < 1 / 2; linarith only [hq2_abs]
          · dsimp only [angVec, buildW]; simp only [↓reduceIte]; rw [hm.2.2.1, torusUnitAngle_rotAngle2D hq0_abs]; exact hq.1.1.1
          · dsimp only [buildW]; simp only [↓reduceIte]; rw [hm.2.2.2]; change (q.1.2 + shiftOf q.2) - shiftOf q.2 ∈ _; simpa using hq.1.2
          · dsimp only [buildW]; simp only [↓reduceIte]; rw [hm.2.2.2]; exact hq.2
    rw [hEq]; exact hSbox_cpt.image hbuild_cont
  -- Global smooth self-diffeomorphism `g : Euc4 → Euc4` equal to `torusV0ShiftRaw` on `U_dom` and `id` outside `K_g`!
  let g : Euc4 → Euc4 := fun w => if w ∈ U_dom then torusV0ShiftRaw usePhi s R a₀ a₁ b₁ b₀ step w else w
  have hg_raw_id : ∀ w ∈ U_dom, w ∉ K_g → torusV0ShiftRaw usePhi s R a₀ a₁ b₁ b₀ step w = w := fun w hw hnot => by
    have hor : torusUnitAngle (angVec w) ∉ Set.Ioo (a₀ 0) (b₀ 0) ∨
        (torusThickInvV w) 0 - shiftOf ((torusThickInvV w) 1) ∉ Set.Ioo (a₀ 1) (b₀ 1) ∨
        (torusThickInvV w) 1 ∉ Set.Ioo (a₀ 2) (b₀ 2) := by
      by_contra hall; push Not at hall
      exact hnot ⟨hw, Set.Ioo_subset_Icc_self hall.1, Set.Ioo_subset_Icc_self hall.2.1, Set.Ioo_subset_Icc_self hall.2.2⟩
    unfold torusV0ShiftRaw
    have hzero : step * smoothPlateau1D (a₀ 0) (a₁ 0) (b₁ 0) (b₀ 0) (torusUnitAngle (angVec w)) *
        smoothPlateau1D (a₀ 2) (a₁ 2) (b₁ 2) (b₀ 2) ((torusThickInvV w) 1) *
        smoothPlateau1D (a₀ 1) (a₁ 1) (b₁ 1) (b₀ 1) ((torusThickInvV w) 0 - shiftOf ((torusThickInvV w) 1)) = 0 := by
      rcases hor with h0 | h1 | h2
      · rw [smoothPlateau1D_eq_zero (ha 0) (hb 0) h0]; ring
      · rw [smoothPlateau1D_eq_zero (ha 1) (hb 1) h1]; ring
      · rw [smoothPlateau1D_eq_zero (ha 2) (hb 2) h2]; ring
    have hvEq : (WithLp.toLp 2 ![(torusThickInvV w) 0 +
        step * smoothPlateau1D (a₀ 0) (a₁ 0) (b₁ 0) (b₀ 0) (torusUnitAngle (angVec w)) *
        smoothPlateau1D (a₀ 2) (a₁ 2) (b₁ 2) (b₀ 2) ((torusThickInvV w) 1) *
        smoothPlateau1D (a₀ 1) (a₁ 1) (b₁ 1) (b₀ 1) ((torusThickInvV w) 0 - shiftOf ((torusThickInvV w) 1)),
        (torusThickInvV w) 1] : Euc2) = torusThickInvV w := by
      rw [hzero, add_zero]; ext i; fin_cases i <;> rfl
    change torusThickMap (torusThickInvTheta w) (torusThickInvPhi w) _ = w
    rw [hvEq, torusThickMap_torusThickInv hw.1]
  have hg_id_K : ∀ w : Euc4, w ∉ K_g → g w = w := fun w hw => by
    dsimp only [g]; split_ifs with hU
    · exact hg_raw_id w hU hw
    · rfl
  have hg_raw_cd : ContDiffOn ℝ ∞ (torusV0ShiftRaw usePhi s R a₀ a₁ b₁ b₀ step) U_dom := by
    have hsub : U_dom ⊆ torusThickOpenDom := inter_subset_left
    have hθ : ContDiffOn ℝ ∞ torusThickInvTheta U_dom := (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).mono hsub
    have hφ : ContDiffOn ℝ ∞ torusThickInvPhi U_dom := ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).mono hsub
    have hv : ContDiffOn ℝ ∞ torusThickInvV U_dom := ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).mono hsub
    have hv0 : ContDiffOn ℝ ∞ (fun w => (torusThickInvV w) 0) U_dom := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hv
    have hv1 : ContDiffOn ℝ ∞ (fun w => (torusThickInvV w) 1) U_dom := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hv
    have hang_cd : ContDiffOn ℝ ∞ (fun w => torusUnitAngle (angVec w)) U_dom := by
      refine contDiffOn_torusUnitAngle.comp ?_ fun w hw => hw.2.1
      cases usePhi
      · exact hθ
      · exact hφ
    have hsh_cd : ContDiffOn ℝ ∞ (fun w => shiftOf ((torusThickInvV w) 1)) U_dom := by
      have hrad : ContDiffOn ℝ ∞ (fun w => R ^ 2 - ((torusThickInvV w) 1) ^ 2) U_dom :=
        contDiffOn_const.sub (hv1.pow 2)
      have hsqrt : ContDiffOn ℝ ∞ (fun w => √(R ^ 2 - ((torusThickInvV w) 1) ^ 2)) U_dom := fun w hw => by
        have hpos : 0 < R ^ 2 - ((torusThickInvV w) 1) ^ 2 := by
          have hv12 : ((torusThickInvV w) 1) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
            rw [← sq_abs]; nlinarith only [hw.2.2, abs_nonneg ((torusThickInvV w) 1)]
          nlinarith only [hR1, hv12]
        exact (contDiffAt_id.sqrt hpos.ne').comp_contDiffWithinAt w (hrad w hw)
      exact contDiffOn_const.mul (hsqrt.sub contDiffOn_const)
    have hu_cd : ContDiffOn ℝ ∞ (fun w => (torusThickInvV w) 0 - shiftOf ((torusThickInvV w) 1)) U_dom := hv0.sub hsh_cd
    have hv0'_cd : ContDiffOn ℝ ∞ (fun w => (torusThickInvV w) 0 +
        (step * smoothPlateau1D (a₀ 0) (a₁ 0) (b₁ 0) (b₀ 0) (torusUnitAngle (angVec w)) *
          smoothPlateau1D (a₀ 2) (a₁ 2) (b₁ 2) (b₀ 2) ((torusThickInvV w) 1)) *
        smoothPlateau1D (a₀ 1) (a₁ 1) (b₁ 1) (b₀ 1) ((torusThickInvV w) 0 - shiftOf ((torusThickInvV w) 1))) U_dom :=
      hv0.add (((contDiffOn_const.mul ((contDiff_smoothPlateau1D _ _ _ _).comp_contDiffOn hang_cd)).mul
        ((contDiff_smoothPlateau1D _ _ _ _).comp_contDiffOn hv1)).mul
        ((contDiff_smoothPlateau1D _ _ _ _).comp_contDiffOn hu_cd))
    unfold torusV0ShiftRaw torusThickMap
    exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      (((contDiffOn_const.add (contDiffOn_const.mul hv0'_cd)).smul hθ).prodMk
        ((contDiffOn_const.add (contDiffOn_const.mul hv1)).smul hφ))
  have hg_cd : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]; intro w
    by_cases hU : w ∈ U_dom
    · have hev : g =ᶠ[𝓝 w] torusV0ShiftRaw usePhi s R a₀ a₁ b₁ b₀ step :=
        Filter.eventually_of_mem (hUdom_open.mem_nhds hU) fun z hz => by dsimp only [g]; rw [if_pos hz]
      exact (hg_raw_cd.contDiffAt (hUdom_open.mem_nhds hU)).congr_of_eventuallyEq hev
    · have hnotK : w ∉ K_g := fun hK => hU hK.1
      have hev : g =ᶠ[𝓝 w] id :=
        Filter.eventually_of_mem (hKg_cpt.isClosed.isOpen_compl.mem_nhds hnotK) fun z hz => hg_id_K z hz
      exact contDiffAt_id.congr_of_eventuallyEq hev
  -- 1D slice properties along `v₀` at fixed `(θ, φ, v₁)`:
  let sliceV0 : Euc2 → ℝ → ℝ → ℝ := fun angV v1 x =>
    x + (step * smoothPlateau1D (a₀ 0) (a₁ 0) (b₁ 0) (b₀ 0) (torusUnitAngle angV) *
      smoothPlateau1D (a₀ 2) (a₁ 2) (b₁ 2) (b₀ 2) v1) *
      smoothPlateau1D (a₀ 1) (a₁ 1) (b₁ 1) (b₀ 1) (x - shiftOf v1)
  have h1d_deriv : ∀ (angV : Euc2) (v1 x : ℝ),
      HasDerivAt (sliceV0 angV v1)
        (1 + (step * smoothPlateau1D (a₀ 0) (a₁ 0) (b₁ 0) (b₀ 0) (torusUnitAngle angV) *
          smoothPlateau1D (a₀ 2) (a₁ 2) (b₁ 2) (b₀ 2) v1) *
          deriv (smoothPlateau1D (a₀ 1) (a₁ 1) (b₁ 1) (b₀ 1)) (x - shiftOf v1)) x ∧
      1 / 2 ≤ 1 + (step * smoothPlateau1D (a₀ 0) (a₁ 0) (b₁ 0) (b₀ 0) (torusUnitAngle angV) *
          smoothPlateau1D (a₀ 2) (a₁ 2) (b₁ 2) (b₀ 2) v1) *
          deriv (smoothPlateau1D (a₀ 1) (a₁ 1) (b₁ 1) (b₀ 1)) (x - shiftOf v1) := fun angV v1 x => by
    have hd : HasDerivAt (fun t : ℝ => smoothPlateau1D (a₀ 1) (a₁ 1) (b₁ 1) (b₀ 1) (t - shiftOf v1))
        (deriv (smoothPlateau1D (a₀ 1) (a₁ 1) (b₁ 1) (b₀ 1)) (x - shiftOf v1)) x := by
      have h1 := ((contDiff_smoothPlateau1D (a₀ 1) (a₁ 1) (b₁ 1) (b₀ 1)).differentiable (by simp) (x - shiftOf v1)).hasDerivAt
      exact (h1.comp x ((hasDerivAt_id x).sub_const (shiftOf v1))).congr_deriv (mul_one _)
    refine ⟨(hasDerivAt_id x).add (hd.const_mul _), ?_⟩
    have hb0 := smoothPlateau1D_bounds (a₀ 0) (a₁ 0) (b₁ 0) (b₀ 0) (torusUnitAngle angV)
    have hb2 := smoothPlateau1D_bounds (a₀ 2) (a₁ 2) (b₁ 2) (b₀ 2) v1
    have hfac_abs : |step * smoothPlateau1D (a₀ 0) (a₁ 0) (b₁ 0) (b₀ 0) (torusUnitAngle angV) *
        smoothPlateau1D (a₀ 2) (a₁ 2) (b₁ 2) (b₀ 2) v1| ≤ |step| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hb0.1, abs_of_nonneg hb2.1]
      exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hb0.1) hb2.2).trans
        (mul_le_of_le_one_right (abs_nonneg _) hb0.2)
    have habs : |(step * smoothPlateau1D (a₀ 0) (a₁ 0) (b₁ 0) (b₀ 0) (torusUnitAngle angV) *
        smoothPlateau1D (a₀ 2) (a₁ 2) (b₁ 2) (b₀ 2) v1) *
        deriv (smoothPlateau1D (a₀ 1) (a₁ 1) (b₁ 1) (b₀ 1)) (x - shiftOf v1)| ≤ 1 / 2 := by
      rw [abs_mul]
      exact (mul_le_mul hfac_abs (hCu _) (abs_nonneg _) (abs_nonneg _)).trans hstep_le
    linarith only [(abs_le.mp habs).1]
  have h1d_sm : ∀ angV v1, StrictMono (sliceV0 angV v1) := fun angV v1 =>
    strictMono_of_deriv_pos fun x => by have h := h1d_deriv angV v1 x; rw [h.1.deriv]; linarith only [h.2]
  have h1d_maps_Icc : ∀ angV v1 x, x - shiftOf v1 ∈ Set.Icc (a₀ 1) (b₀ 1) →
      sliceV0 angV v1 x - shiftOf v1 ∈ Set.Icc (a₀ 1) (b₀ 1) := fun angV v1 x hx => by
    have hlo : sliceV0 angV v1 (a₀ 1 + shiftOf v1) = a₀ 1 + shiftOf v1 := by
      dsimp only [sliceV0]; rw [add_sub_cancel_right, smoothPlateau1D_eq_zero (ha 1) (hb 1) (fun h => h.1.ne rfl), mul_zero, add_zero]
    have hhi : sliceV0 angV v1 (b₀ 1 + shiftOf v1) = b₀ 1 + shiftOf v1 := by
      dsimp only [sliceV0]; rw [add_sub_cancel_right, smoothPlateau1D_eq_zero (ha 1) (hb 1) (fun h => h.2.ne rfl), mul_zero, add_zero]
    have h1 := (h1d_sm angV v1).monotone (show a₀ 1 + shiftOf v1 ≤ x by linarith only [hx.1])
    have h2 := (h1d_sm angV v1).monotone (show x ≤ b₀ 1 + shiftOf v1 by linarith only [hx.2])
    rw [hlo] at h1; rw [hhi] at h2
    exact ⟨by linarith only [h1], by linarith only [h2]⟩
  have h1d_maps_Ioo : ∀ angV v1 x, x - shiftOf v1 ∈ Set.Ioo (a₀ 1) (b₀ 1) →
      sliceV0 angV v1 x - shiftOf v1 ∈ Set.Ioo (a₀ 1) (b₀ 1) := fun angV v1 x hx => by
    have hlo : sliceV0 angV v1 (a₀ 1 + shiftOf v1) = a₀ 1 + shiftOf v1 := by
      dsimp only [sliceV0]; rw [add_sub_cancel_right, smoothPlateau1D_eq_zero (ha 1) (hb 1) (fun h => h.1.ne rfl), mul_zero, add_zero]
    have hhi : sliceV0 angV v1 (b₀ 1 + shiftOf v1) = b₀ 1 + shiftOf v1 := by
      dsimp only [sliceV0]; rw [add_sub_cancel_right, smoothPlateau1D_eq_zero (ha 1) (hb 1) (fun h => h.2.ne rfl), mul_zero, add_zero]
    have h1 := h1d_sm angV v1 (show a₀ 1 + shiftOf v1 < x by linarith only [hx.1])
    have h2 := h1d_sm angV v1 (show x < b₀ 1 + shiftOf v1 by linarith only [hx.2])
    rw [hlo] at h1; rw [hhi] at h2
    exact ⟨by linarith only [h1], by linarith only [h2]⟩
  have hg_pres : ∀ w ∈ W_tor,
      g w ∈ W_tor ∧
      torusThickInvTheta (g w) = torusThickInvTheta w ∧
      torusThickInvPhi (g w) = torusThickInvPhi w ∧
      (torusThickInvV (g w)) 1 = (torusThickInvV w) 1 ∧
      (w ∈ K_g → (torusThickInvV (g w)) 0 = sliceV0 (angVec w) ((torusThickInvV w) 1) ((torusThickInvV w) 0)) ∧
      (w ∈ K_g → g w ∈ K_g) := fun w hwW => by
    by_cases hK : w ∈ K_g
    · have hU : w ∈ U_dom := hK.1
      have h1 : 0 < ‖(euc4ToEuc2Prod w).1‖ := by linarith only [hU.1.1]
      have h2 : 0 < ‖(euc4ToEuc2Prod w).2‖ := by linarith only [hU.1.2.2.1]
      have hθn : ‖torusThickInvTheta w‖ = 1 := by
        unfold torusThickInvTheta; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1, inv_mul_cancel₀ h1.ne']
      have hφn : ‖torusThickInvPhi w‖ = 1 := by
        unfold torusThickInvPhi; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2, inv_mul_cancel₀ h2.ne']
      have hu' := h1d_maps_Icc (angVec w) ((torusThickInvV w) 1) ((torusThickInvV w) 0) hK.2.2.1
      have hv1_abs : |(torusThickInvV w) 1| ≤ 1 / 4 := abs_le.mpr ⟨by linarith only [hv1_bd.1, hK.2.2.2.1], by linarith only [hv1_bd.2, hK.2.2.2.2]⟩
      have hsh := hshift_bd ((torusThickInvV w) 1) (by linarith only [hv1_abs])
      have hv0'_abs : |sliceV0 (angVec w) ((torusThickInvV w) 1) ((torusThickInvV w) 0)| ≤ 3 / 2 := by
        have hu'_abs : |sliceV0 (angVec w) ((torusThickInvV w) 1) ((torusThickInvV w) 0) - shiftOf ((torusThickInvV w) 1)| ≤ 1 :=
          abs_le.mpr ⟨by linarith only [hu_bd.1, hu'.1], by linarith only [hu_bd.2, hu'.2]⟩
        have hEq : sliceV0 (angVec w) ((torusThickInvV w) 1) ((torusThickInvV w) 0) =
            (sliceV0 (angVec w) ((torusThickInvV w) 1) ((torusThickInvV w) 0) - shiftOf ((torusThickInvV w) 1)) + shiftOf ((torusThickInvV w) 1) := by ring
        rw [hEq]; exact (abs_add_le _ _).trans (by linarith only [hu'_abs, hsh])
      let v' : Euc2 := WithLp.toLp 2 ![sliceV0 (angVec w) ((torusThickInvV w) 1) ((torusThickInvV w) 0), (torusThickInvV w) 1]
      have hgEq : g w = torusThickMap (torusThickInvTheta w) (torusThickInvPhi w) v' := by
        dsimp only [g]; rw [if_pos hU]; rfl
      have hp0 : 0 < 1 + (1 / 4 : ℝ) * v' 0 := by change 0 < 1 + 1 / 4 * sliceV0 _ _ _; linarith only [(abs_le.mp hv0'_abs).1]
      have hp1 : 0 < 1 + (1 / 4 : ℝ) * v' 1 := by change 0 < 1 + 1 / 4 * (torusThickInvV w) 1; linarith only [(abs_le.mp hv1_abs).1]
      have hdom' : g w ∈ torusThickOpenDom := by
        rw [hgEq]
        change 1 / 2 < ‖(euc4ToEuc2Prod (torusThickMap (torusThickInvTheta w) (torusThickInvPhi w) v')).1‖ ∧
          ‖(euc4ToEuc2Prod (torusThickMap (torusThickInvTheta w) (torusThickInvPhi w) v')).1‖ < 3 / 2 ∧
          1 / 2 < ‖(euc4ToEuc2Prod (torusThickMap (torusThickInvTheta w) (torusThickInvPhi w) v')).2‖ ∧
          ‖(euc4ToEuc2Prod (torusThickMap (torusThickInvTheta w) (torusThickInvPhi w) v')).2‖ < 3 / 2
        unfold torusThickMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp0, hθn, mul_one,
          norm_smul, Real.norm_eq_abs, abs_of_pos hp1, hφn, mul_one]
        exact ⟨by change _ < 1 + 1 / 4 * sliceV0 _ _ _; linarith only [(abs_le.mp hv0'_abs).1],
          by change 1 + 1 / 4 * sliceV0 _ _ _ < _; linarith only [(abs_le.mp hv0'_abs).2],
          by change _ < 1 + 1 / 4 * (torusThickInvV w) 1; linarith only [(abs_le.mp hv1_abs).1],
          by change 1 + 1 / 4 * (torusThickInvV w) 1 < _; linarith only [(abs_le.mp hv1_abs).2]⟩
      have hθ' : torusThickInvTheta (g w) = torusThickInvTheta w := by
        rw [hgEq]
        change ‖(euc4ToEuc2Prod (torusThickMap (torusThickInvTheta w) (torusThickInvPhi w) v')).1‖⁻¹ •
          (euc4ToEuc2Prod (torusThickMap (torusThickInvTheta w) (torusThickInvPhi w) v')).1 = torusThickInvTheta w
        unfold torusThickMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp0, hθn, mul_one, smul_smul, inv_mul_cancel₀ hp0.ne', one_smul]
      have hφ' : torusThickInvPhi (g w) = torusThickInvPhi w := by
        rw [hgEq]
        change ‖(euc4ToEuc2Prod (torusThickMap (torusThickInvTheta w) (torusThickInvPhi w) v')).2‖⁻¹ •
          (euc4ToEuc2Prod (torusThickMap (torusThickInvTheta w) (torusThickInvPhi w) v')).2 = torusThickInvPhi w
        unfold torusThickMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp1, hφn, mul_one, smul_smul, inv_mul_cancel₀ hp1.ne', one_smul]
      have hv' : torusThickInvV (g w) = v' := by
        rw [hgEq]; unfold torusThickMap torusThickInvV; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        ext i; fin_cases i
        · change 4 * (‖(1 + 1 / 4 * v' 0) • torusThickInvTheta w‖ - 1) = v' 0
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp0, hθn, mul_one]; ring
        · change 4 * (‖(1 + 1 / 4 * v' 1) • torusThickInvPhi w‖ - 1) = v' 1
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp1, hφn, mul_one]; ring
      have hang' : angVec (g w) = angVec w := by dsimp only [angVec]; rw [hθ', hφ']
      have hK' : g w ∈ K_g := ⟨⟨hdom', hang' ▸ hU.2.1, by rw [hv']; exact hU.2.2⟩,
        hang' ▸ hK.2.1, by rw [hv']; exact hu', by rw [hv']; exact hK.2.2.2⟩
      exact ⟨hKg_sub_W hK', hθ', hφ', by rw [hv']; rfl, fun _ => by rw [hv']; rfl, fun _ => hK'⟩
    · rw [hg_id_K w hK]
      exact ⟨hwW, rfl, rfl, rfl, fun h => absurd h hK, fun h => absurd h hK⟩
  have hg_bij : Function.Bijective g := by
    constructor
    · intro w₁ w₂ hEq
      by_cases hK1 : w₁ ∈ K_g
      · by_cases hK2 : w₂ ∈ K_g
        · have hp1 := hg_pres w₁ (hKg_sub_W hK1)
          have hp2 := hg_pres w₂ (hKg_sub_W hK2)
          have hθ : torusThickInvTheta w₁ = torusThickInvTheta w₂ := by rw [← hp1.2.1, hEq, hp2.2.1]
          have hφ : torusThickInvPhi w₁ = torusThickInvPhi w₂ := by rw [← hp1.2.2.1, hEq, hp2.2.2.1]
          have hv1 : (torusThickInvV w₁) 1 = (torusThickInvV w₂) 1 := by rw [← hp1.2.2.2.1, hEq, hp2.2.2.2.1]
          have hang : angVec w₁ = angVec w₂ := by dsimp only [angVec]; rw [hθ, hφ]
          have hv0s : sliceV0 (angVec w₂) ((torusThickInvV w₂) 1) ((torusThickInvV w₁) 0) =
              sliceV0 (angVec w₂) ((torusThickInvV w₂) 1) ((torusThickInvV w₂) 0) := by
            calc sliceV0 (angVec w₂) ((torusThickInvV w₂) 1) ((torusThickInvV w₁) 0)
                = sliceV0 (angVec w₁) ((torusThickInvV w₁) 1) ((torusThickInvV w₁) 0) := by rw [hang, hv1]
              _ = (torusThickInvV (g w₁)) 0 := (hp1.2.2.2.2.1 hK1).symm
              _ = (torusThickInvV (g w₂)) 0 := by rw [hEq]
              _ = sliceV0 (angVec w₂) ((torusThickInvV w₂) 1) ((torusThickInvV w₂) 0) := hp2.2.2.2.2.1 hK2
          have hv0 : (torusThickInvV w₁) 0 = (torusThickInvV w₂) 0 := (h1d_sm _ _).injective hv0s
          have hv : torusThickInvV w₁ = torusThickInvV w₂ := by ext i; fin_cases i <;> assumption
          rw [← torusThickMap_torusThickInv hK1.1.1, ← torusThickMap_torusThickInv hK2.1.1, hθ, hφ, hv]
        · rw [hg_id_K w₂ hK2] at hEq
          exact absurd (hEq ▸ (hg_pres w₁ (hKg_sub_W hK1)).2.2.2.2.2 hK1) hK2
      · by_cases hK2 : w₂ ∈ K_g
        · rw [hg_id_K w₁ hK1] at hEq
          exact absurd (hEq.symm ▸ (hg_pres w₂ (hKg_sub_W hK2)).2.2.2.2.2 hK2) hK1
        · rwa [hg_id_K w₁ hK1, hg_id_K w₂ hK2] at hEq
    · intro y
      by_cases hKy : y ∈ K_g
      · have hcont : Continuous (sliceV0 (angVec y) ((torusThickInvV y) 1)) :=
          continuous_id.add (continuous_const.mul ((contDiff_smoothPlateau1D _ _ _ _).continuous.comp
            (continuous_id.sub continuous_const)))
        have hlo : sliceV0 (angVec y) ((torusThickInvV y) 1) (a₀ 1 + shiftOf ((torusThickInvV y) 1)) ≤ (torusThickInvV y) 0 := by
          dsimp only [sliceV0]; rw [add_sub_cancel_right, smoothPlateau1D_eq_zero (ha 1) (hb 1) (fun h => h.1.ne rfl), mul_zero, add_zero]
          linarith only [hKy.2.2.1.1]
        have hhi : (torusThickInvV y) 0 ≤ sliceV0 (angVec y) ((torusThickInvV y) 1) (b₀ 1 + shiftOf ((torusThickInvV y) 1)) := by
          dsimp only [sliceV0]; rw [add_sub_cancel_right, smoothPlateau1D_eq_zero (ha 1) (hb 1) (fun h => h.2.ne rfl), mul_zero, add_zero]
          linarith only [hKy.2.2.1.2]
        obtain ⟨x₀, hx₀Icc, hx₀Eq⟩ := intermediate_value_Icc
          (by linarith only [ha 1, hab 1, hb 1]) hcont.continuousOn ⟨hlo, hhi⟩
        let v_pre : Euc2 := WithLp.toLp 2 ![x₀, (torusThickInvV y) 1]
        let w_pre : Euc4 := torusThickMap (torusThickInvTheta y) (torusThickInvPhi y) v_pre
        have h1 : 0 < ‖(euc4ToEuc2Prod y).1‖ := by linarith only [hKy.1.1.1]
        have h2 : 0 < ‖(euc4ToEuc2Prod y).2‖ := by linarith only [hKy.1.1.2.2.1]
        have hθn : ‖torusThickInvTheta y‖ = 1 := by
          unfold torusThickInvTheta; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1, inv_mul_cancel₀ h1.ne']
        have hφn : ‖torusThickInvPhi y‖ = 1 := by
          unfold torusThickInvPhi; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2, inv_mul_cancel₀ h2.ne']
        have hv1_abs : |(torusThickInvV y) 1| ≤ 1 / 4 := abs_le.mpr ⟨by linarith only [hv1_bd.1, hKy.2.2.2.1], by linarith only [hv1_bd.2, hKy.2.2.2.2]⟩
        have hx₀_abs : |x₀| ≤ 3 / 2 := by
          have hsh := hshift_bd ((torusThickInvV y) 1) (by linarith only [hv1_abs])
          have hu_abs : |x₀ - shiftOf ((torusThickInvV y) 1)| ≤ 1 :=
            abs_le.mpr ⟨by linarith only [hu_bd.1, hx₀Icc.1], by linarith only [hu_bd.2, hx₀Icc.2]⟩
          have : x₀ = (x₀ - shiftOf ((torusThickInvV y) 1)) + shiftOf ((torusThickInvV y) 1) := by ring
          rw [this]; exact (abs_add_le _ _).trans (by linarith only [hu_abs, hsh])
        have hp0 : 0 < 1 + (1 / 4 : ℝ) * v_pre 0 := by change 0 < 1 + 1 / 4 * x₀; linarith only [(abs_le.mp hx₀_abs).1]
        have hp1 : 0 < 1 + (1 / 4 : ℝ) * v_pre 1 := by change 0 < 1 + 1 / 4 * (torusThickInvV y) 1; linarith only [(abs_le.mp hv1_abs).1]
        have hdom_pre : w_pre ∈ torusThickOpenDom := by
          change 1 / 2 < ‖(euc4ToEuc2Prod w_pre).1‖ ∧ ‖(euc4ToEuc2Prod w_pre).1‖ < 3 / 2 ∧
            1 / 2 < ‖(euc4ToEuc2Prod w_pre).2‖ ∧ ‖(euc4ToEuc2Prod w_pre).2‖ < 3 / 2
          unfold w_pre torusThickMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp0, hθn, mul_one,
            norm_smul, Real.norm_eq_abs, abs_of_pos hp1, hφn, mul_one]
          exact ⟨by change _ < 1 + 1 / 4 * x₀; linarith only [(abs_le.mp hx₀_abs).1],
            by change 1 + 1 / 4 * x₀ < _; linarith only [(abs_le.mp hx₀_abs).2],
            by change _ < 1 + 1 / 4 * (torusThickInvV y) 1; linarith only [(abs_le.mp hv1_abs).1],
            by change 1 + 1 / 4 * (torusThickInvV y) 1 < _; linarith only [(abs_le.mp hv1_abs).2]⟩
        have hθ_pre : torusThickInvTheta w_pre = torusThickInvTheta y := by
          change ‖(euc4ToEuc2Prod w_pre).1‖⁻¹ • (euc4ToEuc2Prod w_pre).1 = torusThickInvTheta y
          unfold w_pre torusThickMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp0, hθn, mul_one, smul_smul, inv_mul_cancel₀ hp0.ne', one_smul]
        have hφ_pre : torusThickInvPhi w_pre = torusThickInvPhi y := by
          change ‖(euc4ToEuc2Prod w_pre).2‖⁻¹ • (euc4ToEuc2Prod w_pre).2 = torusThickInvPhi y
          unfold w_pre torusThickMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp1, hφn, mul_one, smul_smul, inv_mul_cancel₀ hp1.ne', one_smul]
        have hv_pre : torusThickInvV w_pre = v_pre := by
          unfold w_pre torusThickMap torusThickInvV; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          ext i; fin_cases i
          · change 4 * (‖(1 + 1 / 4 * v_pre 0) • torusThickInvTheta y‖ - 1) = v_pre 0
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp0, hθn, mul_one]; ring
          · change 4 * (‖(1 + 1 / 4 * v_pre 1) • torusThickInvPhi y‖ - 1) = v_pre 1
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp1, hφn, mul_one]; ring
        have hU_pre : w_pre ∈ U_dom := ⟨hdom_pre, by dsimp only [angVec]; rw [hθ_pre, hφ_pre]; exact hKy.1.2.1,
          by rw [hv_pre]; exact hKy.1.2.2⟩
        refine ⟨w_pre, ?_⟩
        dsimp only [g]; rw [if_pos hU_pre]
        unfold torusV0ShiftRaw
        rw [hθ_pre, hφ_pre, hv_pre]
        have hv_eq : (WithLp.toLp 2 ![sliceV0 (angVec y) ((torusThickInvV y) 1) x₀, (torusThickInvV y) 1] : Euc2) = torusThickInvV y := by
          rw [hx₀Eq]; ext i; fin_cases i <;> rfl
        have hcond : (if usePhi then torusThickInvPhi y else torusThickInvTheta y) = angVec y := rfl
        change torusThickMap (torusThickInvTheta y) (torusThickInvPhi y)
          (WithLp.toLp 2 ![sliceV0 (angVec y) ((torusThickInvV y) 1) x₀, (torusThickInvV y) 1]) = y
        rw [hv_eq, torusThickMap_torusThickInv hKy.1.1]
      · exact ⟨y, hg_id_K y hKy⟩
  have hg_fd : ∀ w : Euc4, Function.Bijective (fderiv ℝ g w) := fun w => by
    by_cases hU : w ∈ U_dom
    · have hinj : Function.Injective (fderiv ℝ g w) := by
        rw [injective_iff_map_eq_zero]; intro ξ hξ
        have hdiff := hg_cd.differentiable (by simp) w
        have hθ_d : DifferentiableAt ℝ torusThickInvTheta w :=
          (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hU.1) |>.differentiableAt (by simp)
        have hφ_d : DifferentiableAt ℝ torusThickInvPhi w :=
          ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hU.1) |>.differentiableAt (by simp)
        have hv_d : DifferentiableAt ℝ torusThickInvV w :=
          ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hU.1) |>.differentiableAt (by simp)
        have hθ_ev : torusThickInvTheta ∘ g =ᶠ[𝓝 w] torusThickInvTheta := by
          filter_upwards [hUdom_open.mem_nhds hU] with z hz
          by_cases hKz : z ∈ K_g
          · exact (hg_pres z (hKg_sub_W hKz)).2.1
          · simp only [Function.comp_apply, hg_id_K z hKz]
        have hφ_ev : torusThickInvPhi ∘ g =ᶠ[𝓝 w] torusThickInvPhi := by
          filter_upwards [hUdom_open.mem_nhds hU] with z hz
          by_cases hKz : z ∈ K_g
          · exact (hg_pres z (hKg_sub_W hKz)).2.2.1
          · simp only [Function.comp_apply, hg_id_K z hKz]
        have hv1_ev : (fun z => (torusThickInvV (g z)) 1) =ᶠ[𝓝 w] (fun z => (torusThickInvV z) 1) := by
          filter_upwards [hUdom_open.mem_nhds hU] with z hz
          by_cases hKz : z ∈ K_g
          · exact (hg_pres z (hKg_sub_W hKz)).2.2.2.1
          · simp only [hg_id_K z hKz]
        have hgw_dom : g w ∈ torusThickOpenDom := by
          by_cases hKw : w ∈ K_g
          · exact hW_dom (hg_pres w (hKg_sub_W hKw)).1
          · rw [hg_id_K w hKw]; exact hU.1
        have hθ_dg : DifferentiableAt ℝ torusThickInvTheta (g w) :=
          (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hgw_dom) |>.differentiableAt (by simp)
        have hφ_dg : DifferentiableAt ℝ torusThickInvPhi (g w) :=
          ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hgw_dom) |>.differentiableAt (by simp)
        have hv_dg : DifferentiableAt ℝ torusThickInvV (g w) :=
          ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hgw_dom) |>.differentiableAt (by simp)
        have hξθ : fderiv ℝ torusThickInvTheta w ξ = 0 := by
          have hc := (hθ_dg.hasFDerivAt.comp w hdiff.hasFDerivAt).congr_of_eventuallyEq hθ_ev.symm
          have h := DFunLike.congr_fun (hc.unique hθ_d.hasFDerivAt) ξ
          simp only [ContinuousLinearMap.comp_apply, hξ, map_zero] at h; exact h.symm
        have hξφ : fderiv ℝ torusThickInvPhi w ξ = 0 := by
          have hc := (hφ_dg.hasFDerivAt.comp w hdiff.hasFDerivAt).congr_of_eventuallyEq hφ_ev.symm
          have h := DFunLike.congr_fun (hc.unique hφ_d.hasFDerivAt) ξ
          simp only [ContinuousLinearMap.comp_apply, hξ, map_zero] at h; exact h.symm
        have hξv1 : (fderiv ℝ torusThickInvV w ξ) 1 = 0 := by
          have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp (g w) hv_dg.hasFDerivAt).comp w hdiff.hasFDerivAt
          have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp w hv_d.hasFDerivAt
          have hc := h1.congr_of_eventuallyEq hv1_ev.symm
          have h := DFunLike.congr_fun (hc.unique h2) ξ
          simp only [ContinuousLinearMap.comp_apply, hξ, map_zero] at h; exact h.symm
        -- Express `ξ` from differentiating `torusThickMap (θ z) (φ z) (v z) = z` at `w`:
        let c₀ : ℝ := (fderiv ℝ torusThickInvV w ξ) 0
        have hξ_eq : ξ = c₀ • euc2ProdToEuc4 ((1 / 4 : ℝ) • torusThickInvTheta w, 0) := by
          have hv0_d : HasFDerivAt (fun z => 1 + (1 / 4 : ℝ) * (torusThickInvV z) 0)
              ((1 / 4 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (fderiv ℝ torusThickInvV w))) w := by
            have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp w hv_d.hasFDerivAt).const_mul (1 / 4 : ℝ)
            exact ((hasFDerivAt_const (1 : ℝ) w).add h1).congr_fderiv (zero_add _)
          have hv1_d : HasFDerivAt (fun z => 1 + (1 / 4 : ℝ) * (torusThickInvV z) 1)
              ((1 / 4 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (fderiv ℝ torusThickInvV w))) w := by
            have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp w hv_d.hasFDerivAt).const_mul (1 / 4 : ℝ)
            exact ((hasFDerivAt_const (1 : ℝ) w).add h1).congr_fderiv (zero_add _)
          have h1_ev : (fun z => (1 + (1 / 4 : ℝ) * (torusThickInvV z) 0) • torusThickInvTheta z) =ᶠ[𝓝 w]
              euc4FstCLM := by
            filter_upwards [isOpen_torusThickOpenDom.mem_nhds hU.1] with z hz
            have h := congrArg (fun p : Euc4 => (euc4ToEuc2Prod p).1) (torusThickMap_torusThickInv hz)
            simpa [torusThickMap, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h
          have h2_ev : (fun z => (1 + (1 / 4 : ℝ) * (torusThickInvV z) 1) • torusThickInvPhi z) =ᶠ[𝓝 w]
              euc4SndCLM := by
            filter_upwards [isOpen_torusThickOpenDom.mem_nhds hU.1] with z hz
            have h := congrArg (fun p : Euc4 => (euc4ToEuc2Prod p).2) (torusThickMap_torusThickInv hz)
            simpa [torusThickMap, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h
          have hfd1 := (hv0_d.smul hθ_d.hasFDerivAt).congr_of_eventuallyEq h1_ev.symm
          have hfd2 := (hv1_d.smul hφ_d.hasFDerivAt).congr_of_eventuallyEq h2_ev.symm
          have hfst : (euc4ToEuc2Prod ξ).1 = c₀ • ((1 / 4 : ℝ) • torusThickInvTheta w) := by
            have hu := DFunLike.congr_fun (hfd1.unique euc4FstCLM.hasFDerivAt) ξ
            simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
              ContinuousLinearMap.comp_apply, hξθ, smul_zero, zero_add] at hu
            change euc4FstCLM ξ = _; rw [← hu, smul_smul]; congr 1
            change (1 / 4 : ℝ) * c₀ = c₀ * (1 / 4 : ℝ); ring
          have hsnd : (euc4ToEuc2Prod ξ).2 = 0 := by
            have hu := DFunLike.congr_fun (hfd2.unique euc4SndCLM.hasFDerivAt) ξ
            simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
              ContinuousLinearMap.comp_apply, hξφ, smul_zero, zero_add] at hu
            change ((1 / 4 : ℝ) * (fderiv ℝ torusThickInvV w ξ) 1) • torusThickInvPhi w = euc4SndCLM ξ at hu
            rw [hξv1, mul_zero, zero_smul] at hu
            exact hu.symm
          conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod ξ]
          rw [show euc4ToEuc2Prod ξ = ((euc4ToEuc2Prod ξ).1, (euc4ToEuc2Prod ξ).2) from rfl, hfst, hsnd]
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        -- Differentiate along `curve t := torusThickMap (θ w) (φ w) ![v₀ + t, v₁]`:
        let curve : ℝ → Euc4 := fun t =>
          torusThickMap (torusThickInvTheta w) (torusThickInvPhi w)
            (WithLp.toLp 2 ![(torusThickInvV w) 0 + t, (torusThickInvV w) 1])
        have hcurve_0 : curve 0 = w := by
          have hvEq : (WithLp.toLp 2 ![(torusThickInvV w) 0 + 0, (torusThickInvV w) 1] : Euc2) = torusThickInvV w := by
            ext i; fin_cases i <;> simp
          dsimp only [curve]; rw [hvEq, torusThickMap_torusThickInv hU.1]
        have hcurve_d : HasDerivAt curve (euc2ProdToEuc4 ((1 / 4 : ℝ) • torusThickInvTheta w, 0)) 0 := by
          have hlin : curve = fun t => w + t • euc2ProdToEuc4 ((1 / 4 : ℝ) • torusThickInvTheta w, 0) := by
            funext t
            conv_rhs => arg 1; rw [← torusThickMap_torusThickInv hU.1]
            dsimp only [curve, torusThickMap]
            change euc2ProdToEuc4CLM _ = euc2ProdToEuc4CLM _ + t • euc2ProdToEuc4CLM _
            rw [← map_smul, ← map_add]
            congr 1; apply Prod.ext
            · simp only [Prod.fst_add, Prod.smul_fst, Matrix.cons_val_zero]
              rw [smul_smul, ← add_smul]; congr 1; ring
            · simp only [Prod.snd_add, Prod.smul_snd, Matrix.cons_val_one, Matrix.cons_val_zero, smul_zero, add_zero]
          rw [hlin]
          have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (euc2ProdToEuc4 ((1 / 4 : ℝ) • torusThickInvTheta w, 0))
          exact (h1.const_add w).congr_deriv (one_smul ℝ _)
        have hv0_curve_ev : (fun t => (torusThickInvV (g (curve t))) 0) =ᶠ[𝓝 (0 : ℝ)]
            (fun t => sliceV0 (angVec w) ((torusThickInvV w) 1) ((torusThickInvV w) 0 + t)) := by
          have h1 : 0 < ‖(euc4ToEuc2Prod w).1‖ := by linarith only [hU.1.1]
          have h2 : 0 < ‖(euc4ToEuc2Prod w).2‖ := by linarith only [hU.1.2.2.1]
          have hθn : ‖torusThickInvTheta w‖ = 1 := by
            unfold torusThickInvTheta; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1, inv_mul_cancel₀ h1.ne']
          have hφn : ‖torusThickInvPhi w‖ = 1 := by
            unfold torusThickInvPhi; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2, inv_mul_cancel₀ h2.ne']
          have hp0_w : 0 < 1 + (1 / 4 : ℝ) * (torusThickInvV w) 0 := by
            change 0 < 1 + (1 / 4 : ℝ) * (4 * (‖(euc4ToEuc2Prod w).1‖ - 1)); linarith only [h1]
          have hp1_w : 0 < 1 + (1 / 4 : ℝ) * (torusThickInvV w) 1 := by
            change 0 < 1 + (1 / 4 : ℝ) * (4 * (‖(euc4ToEuc2Prod w).2‖ - 1)); linarith only [h2]
          have hcont_c : ContinuousAt curve 0 := hcurve_d.continuousAt
          have hball_nhds : Metric.ball (0 : ℝ) (2 * (1 + (1 / 4 : ℝ) * (torusThickInvV w) 0)) ∈ 𝓝 (0 : ℝ) :=
            Metric.ball_mem_nhds 0 (by positivity)
          filter_upwards [hcont_c.preimage_mem_nhds (hUdom_open.mem_nhds (hcurve_0.symm ▸ hU)), hball_nhds] with t ht htb
          have ht_abs : |t| < 2 * (1 + (1 / 4 : ℝ) * (torusThickInvV w) 0) := by simpa [Metric.mem_ball, Real.dist_eq] using htb
          have hp0_t : 0 < 1 + (1 / 4 : ℝ) * ((torusThickInvV w) 0 + t) := by linarith only [(abs_lt.mp ht_abs).1, hp0_w]
          have hθt : torusThickInvTheta (curve t) = torusThickInvTheta w := by
            change ‖(euc4ToEuc2Prod (curve t)).1‖⁻¹ • (euc4ToEuc2Prod (curve t)).1 = torusThickInvTheta w
            unfold curve torusThickMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            simp only [Matrix.cons_val_zero]
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp0_t, hθn, mul_one, smul_smul, inv_mul_cancel₀ hp0_t.ne', one_smul]
          have hφt : torusThickInvPhi (curve t) = torusThickInvPhi w := by
            change ‖(euc4ToEuc2Prod (curve t)).2‖⁻¹ • (euc4ToEuc2Prod (curve t)).2 = torusThickInvPhi w
            unfold curve torusThickMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp1_w, hφn, mul_one, smul_smul, inv_mul_cancel₀ hp1_w.ne', one_smul]
          have hvt : torusThickInvV (curve t) = WithLp.toLp 2 ![(torusThickInvV w) 0 + t, (torusThickInvV w) 1] := by
            unfold curve torusThickMap torusThickInvV; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            ext i; fin_cases i
            · change 4 * (‖(1 + 1 / 4 * ((torusThickInvV w) 0 + t)) • torusThickInvTheta w‖ - 1) = (torusThickInvV w) 0 + t
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp0_t, hθn, mul_one]; ring
            · change 4 * (‖(1 + 1 / 4 * (torusThickInvV w) 1) • torusThickInvPhi w‖ - 1) = (torusThickInvV w) 1
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp1_w, hφn, mul_one]; ring
          have hangt : angVec (curve t) = angVec w := by dsimp only [angVec]; rw [hθt, hφt]
          by_cases hKt : curve t ∈ K_g
          · have hpt := (hg_pres (curve t) (hKg_sub_W hKt)).2.2.2.2.1 hKt
            rw [hpt, hangt, hvt]; rfl
          · rw [hg_id_K (curve t) hKt, hvt]
            have hnot_oo : torusUnitAngle (angVec w) ∉ Set.Ioo (a₀ 0) (b₀ 0) ∨
                ((torusThickInvV w) 0 + t) - shiftOf ((torusThickInvV w) 1) ∉ Set.Ioo (a₀ 1) (b₀ 1) ∨
                (torusThickInvV w) 1 ∉ Set.Ioo (a₀ 2) (b₀ 2) := by
              by_contra hall; push Not at hall
              apply hKt
              refine ⟨ht, hangt ▸ Set.Ioo_subset_Icc_self hall.1, ?_, ?_⟩
              · rw [hvt]; exact Set.Ioo_subset_Icc_self hall.2.1
              · rw [hvt]; exact Set.Ioo_subset_Icc_self hall.2.2
            dsimp only [sliceV0]
            simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero]
            rcases hnot_oo with h0 | h1' | h2'
            · rw [smoothPlateau1D_eq_zero (ha 0) (hb 0) h0]; ring
            · rw [smoothPlateau1D_eq_zero (ha 1) (hb 1) h1']; ring
            · rw [smoothPlateau1D_eq_zero (ha 2) (hb 2) h2']; ring
        have hcomp_d : HasDerivAt (fun t => (torusThickInvV (g (curve t))) 0)
            (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (fderiv ℝ torusThickInvV (g w))).comp (fderiv ℝ g w)
              (euc2ProdToEuc4 ((1 / 4 : ℝ) • torusThickInvTheta w, 0))) 0 := by
          have h1 : HasFDerivAt (fun z => (torusThickInvV (g z)) 0)
              (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (fderiv ℝ torusThickInvV (g w))).comp (fderiv ℝ g w)) (curve 0) := by
            rw [hcurve_0]
            exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp (g w) hv_dg.hasFDerivAt).comp w hdiff.hasFDerivAt
          exact h1.comp_hasDerivAt (0 : ℝ) hcurve_d
        have hsl_d : HasDerivAt (fun t => sliceV0 (angVec w) ((torusThickInvV w) 1) ((torusThickInvV w) 0 + t))
            (1 + (step * smoothPlateau1D (a₀ 0) (a₁ 0) (b₁ 0) (b₀ 0) (torusUnitAngle (angVec w)) *
              smoothPlateau1D (a₀ 2) (a₁ 2) (b₁ 2) (b₀ 2) ((torusThickInvV w) 1)) *
              deriv (smoothPlateau1D (a₀ 1) (a₁ 1) (b₁ 1) (b₀ 1)) ((torusThickInvV w) 0 - shiftOf ((torusThickInvV w) 1))) 0 := by
          have h1 := (h1d_deriv (angVec w) ((torusThickInvV w) 1) ((torusThickInvV w) 0)).1
          have hadd : HasDerivAt (fun t : ℝ => (torusThickInvV w) 0 + t) 1 0 :=
            ((hasDerivAt_const (0 : ℝ) _).add (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
          rw [← add_zero ((torusThickInvV w) 0)] at h1
          exact (h1.comp (0 : ℝ) hadd).congr_deriv (by rw [add_zero, mul_one])
        have huniq := (hcomp_d.congr_of_eventuallyEq hv0_curve_ev.symm).unique hsl_d
        have hpos : 0 < 1 + (step * smoothPlateau1D (a₀ 0) (a₁ 0) (b₁ 0) (b₀ 0) (torusUnitAngle (angVec w)) *
            smoothPlateau1D (a₀ 2) (a₁ 2) (b₁ 2) (b₀ 2) ((torusThickInvV w) 1)) *
            deriv (smoothPlateau1D (a₀ 1) (a₁ 1) (b₁ 1) (b₀ 1)) ((torusThickInvV w) 0 - shiftOf ((torusThickInvV w) 1)) := by
          linarith only [(h1d_deriv (angVec w) ((torusThickInvV w) 1) ((torusThickInvV w) 0)).2]
        have hzero : c₀ * (1 + (step * smoothPlateau1D (a₀ 0) (a₁ 0) (b₁ 0) (b₀ 0) (torusUnitAngle (angVec w)) *
            smoothPlateau1D (a₀ 2) (a₁ 2) (b₁ 2) (b₀ 2) ((torusThickInvV w) 1)) *
            deriv (smoothPlateau1D (a₀ 1) (a₁ 1) (b₁ 1) (b₀ 1)) ((torusThickInvV w) 0 - shiftOf ((torusThickInvV w) 1))) = 0 := by
          rw [← huniq]
          have hmap : (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (fderiv ℝ torusThickInvV (g w))).comp (fderiv ℝ g w)) ξ = 0 := by
            simp only [ContinuousLinearMap.comp_apply, hξ, map_zero]
          rw [hξ_eq, map_smul, smul_eq_mul] at hmap
          exact hmap
        have hc₀ : c₀ = 0 := (mul_eq_zero.mp hzero).resolve_right hpos.ne'
        rw [hξ_eq, hc₀, zero_smul]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    · have hnotK : w ∉ K_g := fun hK => hU hK.1
      have hev : g =ᶠ[𝓝 w] id :=
        Filter.eventually_of_mem (hKg_cpt.isClosed.isOpen_compl.mem_nhds hnotK) fun z hz => hg_id_K z hz
      rw [hev.fderiv_eq, fderiv_id]; exact Function.bijective_id
  obtain ⟨g_inv, hginv_cd, hg_left, hg_right⟩ := exists_global_contDiff_inv_euc4 hg_cd hg_bij hg_fd
  obtain ⟨φ, hφ_on, _, hφ_out_K⟩ := SmoothDiffeo4D.ofOpenEmb hW_open hKg_cpt hKg_sub_W
    hFW_open hF_cd hinv_cd hleft hright g g_inv hg_cd hginv_cd hg_left hg_right hg_id_K
  let U_supp : Set Euc4 := {w : Euc4 | w ∈ W_tor ∧ (angVec w) 0 < 1 ∧
    torusUnitAngle (angVec w) ∈ Set.Ioo (a₀ 0) (b₀ 0) ∧
    (torusThickInvV w) 0 - shiftOf ((torusThickInvV w) 1) ∈ Set.Ioo (a₀ 1) (b₀ 1) ∧
    (torusThickInvV w) 1 ∈ Set.Ioo (a₀ 2) (b₀ 2)}
  have hg_id_out : ∀ w ∈ W_tor, w ∉ U_supp → g w = w := fun w hwW hnot => by
    by_cases hK : w ∈ K_g
    · have hor : torusUnitAngle (angVec w) ∉ Set.Ioo (a₀ 0) (b₀ 0) ∨
          (torusThickInvV w) 0 - shiftOf ((torusThickInvV w) 1) ∉ Set.Ioo (a₀ 1) (b₀ 1) ∨
          (torusThickInvV w) 1 ∉ Set.Ioo (a₀ 2) (b₀ 2) := by
        by_contra hall; push Not at hall
        exact hnot ⟨hwW, hK.1.2.1, hall.1, hall.2.1, hall.2.2⟩
      have hU := hK.1
      dsimp only [g]; rw [if_pos hU]; unfold torusV0ShiftRaw
      have hzero : step * smoothPlateau1D (a₀ 0) (a₁ 0) (b₁ 0) (b₀ 0) (torusUnitAngle (angVec w)) *
          smoothPlateau1D (a₀ 2) (a₁ 2) (b₁ 2) (b₀ 2) ((torusThickInvV w) 1) *
          smoothPlateau1D (a₀ 1) (a₁ 1) (b₁ 1) (b₀ 1) ((torusThickInvV w) 0 - shiftOf ((torusThickInvV w) 1)) = 0 := by
        rcases hor with h0 | h1 | h2
        · rw [smoothPlateau1D_eq_zero (ha 0) (hb 0) h0]; ring
        · rw [smoothPlateau1D_eq_zero (ha 1) (hb 1) h1]; ring
        · rw [smoothPlateau1D_eq_zero (ha 2) (hb 2) h2]; ring
      have hvEq : (WithLp.toLp 2 ![(torusThickInvV w) 0 +
          step * smoothPlateau1D (a₀ 0) (a₁ 0) (b₁ 0) (b₀ 0) (torusUnitAngle (angVec w)) *
          smoothPlateau1D (a₀ 2) (a₁ 2) (b₁ 2) (b₀ 2) ((torusThickInvV w) 1) *
          smoothPlateau1D (a₀ 1) (a₁ 1) (b₁ 1) (b₀ 1) ((torusThickInvV w) 0 - shiftOf ((torusThickInvV w) 1)),
          (torusThickInvV w) 1] : Euc2) = torusThickInvV w := by
        rw [hzero, add_zero]; ext i; fin_cases i <;> rfl
      change torusThickMap (torusThickInvTheta w) (torusThickInvPhi w) _ = w
      rw [hvEq, torusThickMap_torusThickInv hU.1]
    · exact hg_id_K w hK
  have hφ_out : ∀ x : M, x ∉ F '' U_supp → φ x = x := fun x hx => by
    by_cases hK : x ∈ F '' K_g
    · rcases hK with ⟨w, hwK, rfl⟩
      rw [hφ_on w (hKg_sub_W hwK), hg_id_out w (hKg_sub_W hwK) fun hu => hx ⟨w, hu, rfl⟩]
    · exact hφ_out_K x hK
  have hstep_sign : (0 ≤ Δ → 0 ≤ step) ∧ (Δ ≤ 0 → step ≤ 0) :=
    ⟨fun h => div_nonneg h hN_pos.le, fun h => div_nonpos_of_nonpos_of_nonneg h hN_pos.le⟩
  have hstep_v0 : ∀ w ∈ W_tor,
      (0 ≤ Δ → (torusThickInvV w) 0 ≤ (torusThickInvV (g w)) 0) ∧
      (Δ ≤ 0 → (torusThickInvV (g w)) 0 ≤ (torusThickInvV w) 0) ∧
      ((torusThickInvV w) 0 - shiftOf ((torusThickInvV w) 1) ∈ Set.Ioo (a₀ 1) (b₀ 1) →
        (torusThickInvV (g w)) 0 - shiftOf ((torusThickInvV (g w)) 1) ∈ Set.Ioo (a₀ 1) (b₀ 1)) := fun w hwW => by
    by_cases hK : w ∈ K_g
    · have hp := hg_pres w hwW
      rw [hp.2.2.2.2.1 hK, hp.2.2.2.1]
      have h0b := (smoothPlateau1D_bounds (a₀ 0) (a₁ 0) (b₁ 0) (b₀ 0) (torusUnitAngle (angVec w))).1
      have h1b := (smoothPlateau1D_bounds (a₀ 1) (a₁ 1) (b₁ 1) (b₀ 1) ((torusThickInvV w) 0 - shiftOf ((torusThickInvV w) 1))).1
      have h2b := (smoothPlateau1D_bounds (a₀ 2) (a₁ 2) (b₁ 2) (b₀ 2) ((torusThickInvV w) 1)).1
      refine ⟨fun hΔ => ?_, fun hΔ => ?_, fun hoo => h1d_maps_Ioo _ _ _ hoo⟩
      · dsimp only [sliceV0]
        have hfac : 0 ≤ step * smoothPlateau1D (a₀ 0) (a₁ 0) (b₁ 0) (b₀ 0) (torusUnitAngle (angVec w)) *
            smoothPlateau1D (a₀ 2) (a₁ 2) (b₁ 2) (b₀ 2) ((torusThickInvV w) 1) *
            smoothPlateau1D (a₀ 1) (a₁ 1) (b₁ 1) (b₀ 1) ((torusThickInvV w) 0 - shiftOf ((torusThickInvV w) 1)) :=
          mul_nonneg (mul_nonneg (mul_nonneg (hstep_sign.1 hΔ) h0b) h2b) h1b
        linarith only [hfac]
      · dsimp only [sliceV0]
        have hfac : step * smoothPlateau1D (a₀ 0) (a₁ 0) (b₁ 0) (b₀ 0) (torusUnitAngle (angVec w)) *
            smoothPlateau1D (a₀ 2) (a₁ 2) (b₁ 2) (b₀ 2) ((torusThickInvV w) 1) *
            smoothPlateau1D (a₀ 1) (a₁ 1) (b₁ 1) (b₀ 1) ((torusThickInvV w) 0 - shiftOf ((torusThickInvV w) 1)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (hstep_sign.2 hΔ) h0b) h2b) h1b
        linarith only [hfac]
    · rw [hg_id_K w hK]; exact ⟨fun _ => le_rfl, fun _ => le_rfl, id⟩
  have hit_props : ∀ m : ℕ, ∀ w ∈ W_tor,
      g^[m] w ∈ W_tor ∧ (φ.iterate m) (F w) = F (g^[m] w) ∧
      torusThickInvTheta (g^[m] w) = torusThickInvTheta w ∧
      torusThickInvPhi (g^[m] w) = torusThickInvPhi w ∧
      (torusThickInvV (g^[m] w)) 1 = (torusThickInvV w) 1 ∧
      (0 ≤ Δ → (torusThickInvV w) 0 ≤ (torusThickInvV (g^[m] w)) 0) ∧
      (Δ ≤ 0 → (torusThickInvV (g^[m] w)) 0 ≤ (torusThickInvV w) 0) ∧
      ((torusThickInvV w) 0 - shiftOf ((torusThickInvV w) 1) ∈ Set.Ioo (a₀ 1) (b₀ 1) →
        (torusThickInvV (g^[m] w)) 0 - shiftOf ((torusThickInvV (g^[m] w)) 1) ∈ Set.Ioo (a₀ 1) (b₀ 1)) := by
    intro m; induction m with
    | zero => intro w hw; exact ⟨hw, rfl, rfl, rfl, rfl, fun _ => le_rfl, fun _ => le_rfl, id⟩
    | succ m ih =>
      intro w hw
      obtain ⟨hW, hEq, hθ, hφ, hv1, hpos, hneg, hoo⟩ := ih w hw
      have hp := hg_pres _ hW
      have hsv := hstep_v0 _ hW
      refine ⟨by rw [Function.iterate_succ_apply']; exact hp.1, ?_, by rw [Function.iterate_succ_apply', hp.2.1, hθ],
        by rw [Function.iterate_succ_apply', hp.2.2.1, hφ],
        by rw [Function.iterate_succ_apply', hp.2.2.2.1, hv1],
        fun hΔ => (hpos hΔ).trans (by rw [Function.iterate_succ_apply']; exact hsv.1 hΔ),
        fun hΔ => le_trans (by rw [Function.iterate_succ_apply']; exact hsv.2.1 hΔ) (hneg hΔ),
        fun h => by rw [Function.iterate_succ_apply']; exact hsv.2.2 (hoo h)⟩
      rw [SmoothDiffeo4D.iterate_succ_apply, hEq, hφ_on _ hW, Function.iterate_succ_apply']
  have hcore : ∀ m : ℕ, m ≤ N → ∀ w ∈ W_tor,
      (angVec w) 0 < 1 →
      torusUnitAngle (angVec w) ∈ Set.Icc (a₁ 0) (b₁ 0) →
      (torusThickInvV w) 0 - shiftOf ((torusThickInvV w) 1) ∈ Set.Icc lo hi →
      (torusThickInvV w) 1 ∈ Set.Icc (a₁ 2) (b₁ 2) →
      (torusThickInvV (g^[m] w)) 0 = (torusThickInvV w) 0 + (m : ℝ) * step := by
    intro m; induction m with
    | zero => intro _ _ _ _ _ _ _; simp
    | succ m ih =>
      intro hmN w hwW hang0 hang hu hv1
      have hprev := ih (Nat.le_of_succ_le hmN) w hwW hang0 hang hu hv1
      obtain ⟨hW, _, hθ, hφ, hv1m, -, -, -⟩ := hit_props m w hwW
      have hm_le : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_succ_le hmN
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hum_in : (torusThickInvV (g^[m] w)) 0 - shiftOf ((torusThickInvV (g^[m] w)) 1) ∈ Set.Icc (a₁ 1) (b₁ 1) := by
        rw [hprev, hv1m]
        have hstep_eq : (m : ℝ) * step = ((m : ℝ) / (N : ℝ)) * Δ := by dsimp only [step]; ring
        have hq0 : 0 ≤ (m : ℝ) / (N : ℝ) := div_nonneg hm_nn hN_pos.le
        have hq1 : (m : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hm_le
        have hrew : (torusThickInvV w) 0 + (m : ℝ) * step - shiftOf ((torusThickInvV w) 1) =
            ((torusThickInvV w) 0 - shiftOf ((torusThickInvV w) 1)) + ((m : ℝ) / (N : ℝ)) * Δ := by rw [hstep_eq]; ring
        rw [hrew]
        constructor
        · have h1 : a₁ 1 ≤ (torusThickInvV w) 0 - shiftOf ((torusThickInvV w) 1) := hlo1.trans hu.1
          have h2 : a₁ 1 ≤ ((torusThickInvV w) 0 - shiftOf ((torusThickInvV w) 1)) + Δ := by linarith only [hlo2, hu.1]
          nlinarith only [h1, h2, hq0, hq1]
        · have h1 : (torusThickInvV w) 0 - shiftOf ((torusThickInvV w) 1) ≤ b₁ 1 := hu.2.trans hhi1
          have h2 : ((torusThickInvV w) 0 - shiftOf ((torusThickInvV w) 1)) + Δ ≤ b₁ 1 := by linarith only [hhi2, hu.2]
          nlinarith only [h1, h2, hq0, hq1]
      have hangm : angVec (g^[m] w) = angVec w := by dsimp only [angVec]; rw [hθ, hφ]
      have hKm : g^[m] w ∈ K_g := by
        have hv1_abs : |(torusThickInvV w) 1| < 1 / 2 := by
          have : |(torusThickInvV w) 1| ≤ 1 / 4 := abs_le.mpr ⟨by linarith only [hv1_bd.1, ha 2, hv1.1], by linarith only [hv1_bd.2, hb 2, hv1.2]⟩
          linarith only [this]
        refine ⟨⟨hW_dom hW, hangm ▸ hang0, hv1m ▸ hv1_abs⟩,
          hangm ▸ ⟨(ha 0).le.trans hang.1, hang.2.trans (hb 0).le⟩,
          ⟨(ha 1).le.trans hum_in.1, hum_in.2.trans (hb 1).le⟩,
          hv1m ▸ ⟨(ha 2).le.trans hv1.1, hv1.2.trans (hb 2).le⟩⟩
      rw [Function.iterate_succ_apply', (hg_pres _ hW).2.2.2.2.1 hKm]
      dsimp only [sliceV0]
      rw [hangm, hv1m, smoothPlateau1D_eq_one (ha 0) (hb 0) hang.1 hang.2,
        smoothPlateau1D_eq_one (ha 2) (hb 2) hv1.1 hv1.2,
        smoothPlateau1D_eq_one (ha 1) (hb 1) (hv1m ▸ hum_in.1) (hv1m ▸ hum_in.2), hprev]
      push_cast; ring
  refine ⟨φ.iterate N,
    fun x hx => SmoothDiffeo4D.iterate_eq_self φ (hφ_out x hx) N,
    fun w hw => by
      obtain ⟨hW, hEq, hθ, hφ, hv1, hpos, hneg, hoo⟩ := hit_props N w hw
      exact ⟨g^[N] w, hW, hEq, hθ, hφ, hv1, hpos, hneg, hoo⟩,
    fun w hw hang0 hang hu hv1 => ?_⟩
  obtain ⟨hW, hEq, hθ, hφ, hv1N, -, -, -⟩ := hit_props N w hw
  have hv0N := hcore N le_rfl w hw hang0 hang hu hv1
  refine ⟨g^[N] w, hW, hEq, hθ, hφ, hv1N, ?_⟩
  rw [hv0N]; dsimp only [step]; field_simp [hN_pos.ne']

end TorusAngleChartsAndV0Shift

/-! ## Part 3 — `C_A` & `C_B` Torus Band Push-Off Diffeomorphisms -/

section TorusBandPushOff

/-- Helper: for `|α| ≤ 1/4`, `rotAngle2D α torusAntiE0` has `θ₀ < -1/2` and `|θ₁| ≤ |α|`. -/
lemma rotAngle2D_anti_bounds {α : ℝ} (hα : |α| ≤ 1 / 4) :
    (rotAngle2D α torusAntiE0) 0 ≤ -(15 / 16 : ℝ) ∧
    |(rotAngle2D α torusAntiE0) 1| ≤ |α| := by
  have hcos : 15 / 16 ≤ Real.cos α := by
    have hsq : α ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [hα, abs_nonneg α]
    linarith only [hsq, Real.one_sub_sq_div_two_le_cos (x := α)]
  constructor
  · change Real.cos α * (-1) - Real.sin α * 0 ≤ -(15 / 16 : ℝ); linarith only [hcos]
  · change |Real.sin α * (-1) + Real.cos α * 0| ≤ |α|
    simpa [abs_neg] using Real.abs_sin_le_abs

/-- Helper: `‖torusThickInvV w‖ ≤ 1 + ρ₀ / 2`, `|v₁| ≤ 1/24`, `0 ≤ v₀` implies the sheared
coordinate `u = v₀ - (√(R² - v₁²) - 1)` lies in `[15/16, 1 - ρ₀ / 6]` (for `R = 1 + 3*ρ₀/4`, `1 < ‖v‖`, `ρ₀ ≤ 1/16`). -/
lemma sheared_u_bounds_pos {ρ₀ v₀ v₁ : ℝ} (hρ0 : 0 < ρ₀) (hρ16 : ρ₀ ≤ 1 / 16)
    (hv0_nn : 0 ≤ v₀) (hv1 : |v₁| ≤ 1 / 24)
    (hvn_gt : 1 < √(v₀ ^ 2 + v₁ ^ 2)) (hvn_le : √(v₀ ^ 2 + v₁ ^ 2) ≤ 1 + ρ₀ / 2) :
    let R := 1 + 3 * ρ₀ / 4
    15 / 16 ≤ v₀ - (√(R ^ 2 - v₁ ^ 2) - 1) ∧ v₀ - (√(R ^ 2 - v₁ ^ 2) - 1) ≤ 1 - ρ₀ / 6 := by
  intro R
  have hv1_sq : v₁ ^ 2 ≤ (1 / 24 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [hv1, abs_nonneg v₁]
  have hv_sq_gt : 1 < v₀ ^ 2 + v₁ ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ v₀ ^ 2 + v₁ ^ 2)
    nlinarith only [hvn_gt, this]
  have hv_sq_le : v₀ ^ 2 + v₁ ^ 2 ≤ (1 + ρ₀ / 2) ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ v₀ ^ 2 + v₁ ^ 2)
    nlinarith only [hvn_le, this, Real.sqrt_nonneg (v₀ ^ 2 + v₁ ^ 2)]
  have hR_pos : 0 < R := by dsimp only [R]; linarith only [hρ0]
  have hRv1_pos : 0 < R ^ 2 - v₁ ^ 2 := by dsimp only [R]; nlinarith only [hρ0, hv1_sq]
  have hsqrt_le_R : √(R ^ 2 - v₁ ^ 2) ≤ R :=
    (Real.sqrt_le_sqrt (by linarith only [sq_nonneg v₁])).trans_eq (Real.sqrt_sq hR_pos.le)
  have hv0_ge : 63 / 64 ≤ v₀ := by nlinarith only [hv_sq_gt, hv1_sq, hv0_nn]
  constructor
  · dsimp only [R] at hsqrt_le_R; linarith only [hv0_ge, hsqrt_le_R, hρ16]
  · have hdiff : v₀ + ρ₀ / 6 ≤ √(R ^ 2 - v₁ ^ 2) := by
      rw [Real.le_sqrt (by linarith only [hv0_nn, hρ0]) hRv1_pos.le]
      have hv0_le : v₀ ≤ 1 + ρ₀ / 2 := by nlinarith only [hv_sq_le, sq_nonneg v₁, hv0_nn, hρ0]
      dsimp only [R]
      nlinarith only [hv_sq_le, hv0_le, hρ0, hρ16]
    linarith only [hdiff]

/-- Helper: `‖torusThickInvV w‖ ≤ 1 + ρ₀ / 2`, `|v₁| ≤ 1/24`, `v₀ ≤ 0` implies the sheared
coordinate `u = v₀ + (√(R² - v₁²) - 1)` lies in `[-1 + ρ₀ / 6, -15/16]`. -/
lemma sheared_u_bounds_neg {ρ₀ v₀ v₁ : ℝ} (hρ0 : 0 < ρ₀) (hρ16 : ρ₀ ≤ 1 / 16)
    (hv0_np : v₀ ≤ 0) (hv1 : |v₁| ≤ 1 / 24)
    (hvn_gt : 1 < √(v₀ ^ 2 + v₁ ^ 2)) (hvn_le : √(v₀ ^ 2 + v₁ ^ 2) ≤ 1 + ρ₀ / 2) :
    let R := 1 + 3 * ρ₀ / 4;
    -(1 : ℝ) + ρ₀ / 6 ≤ v₀ + (√(R ^ 2 - v₁ ^ 2) - 1) ∧ v₀ + (√(R ^ 2 - v₁ ^ 2) - 1) ≤ -(15 / 16 : ℝ) := by
  intro R
  have hpos := sheared_u_bounds_pos hρ0 hρ16 (v₀ := -v₀) (v₁ := v₁) (by linarith) hv1
    (by simpa [neg_sq] using hvn_gt) (by simpa [neg_sq] using hvn_le)
  constructor <;> linarith only [hpos.1, hpos.2]

set_option maxHeartbeats 1200000 in
/-- **3-Step `C_A` Band Push-Off Diffeomorphism (`pushOff_CA_band_diffeo`)**:
Composes `g_+`, `g_-` (in `torusPolarAngleChart4D 1`, pushing `|β| ≥ 85/1024` into the `R_tube / 3`
puncture window `[π - R_tube / 12, π - R_tube / 24)`) with `Φ_drop_A` (`exists_torusV0Shift_diffeo`,
uniform over ALL `φ ∈ S¹` with exact spherical cutoff `‖v‖ = 1 + 3*ρ₀/4`), guaranteeing:
- Fixes everything outside `S.torusMap j '' {w ∈ W_tor | θ₀ < 1 ∧ |α| < R_tube / 4 ∧ ‖v‖ < 1 + ρ₀}`,
- On the `r_v`-taper zone `1 + 3*ρ₀/4 ≤ ‖v‖ < 1 + ρ₀`: preserves `‖v‖`, `v₁`, and does not decrease `|β|`,
- On the active zone `1 + 2*ε_min ≤ ‖v‖ < 1 + 3*ρ₀/4` (`|α| ≤ R_tube / 16`, `|β| ≤ 3/16`, `|γ| ≤ 3/16`):
  - `|v₁| ≥ 1/24` ⇒ `¬ SymTorusInvariant R_tube w'` AND `|v₁'| ≥ 1/24`,
  - `|v₁| < 1/24 ∧ |β| ≥ 85/1024` ⇒ `¬ SymTorusInvariant R_tube w'` AND `3 < |β'|`,
  - `|v₁| < 1/24 ∧ ‖v‖ ≤ 1 + ρ₀ / 2` ⇒ `¬ SymTorusInvariant R_tube w'` AND `‖v'‖ < 1` (`w' ∈ modelPuncturedTorus4DInt`)! -/
theorem pushOff_CA_band_diffeo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {W_tor : Set Euc4} {F : Euc4 → M} {inv : M → Euc4}
    (hW_open : IsOpen W_tor) (hW_dom : W_tor ⊆ torusThickOpenDom) (hFW_open : IsOpen (F '' W_tor))
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W_tor)
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W_tor))
    (hleft : ∀ z ∈ W_tor, inv (F z) = z)
    (hright : ∀ y ∈ F '' W_tor, F (inv y) = y)
    {R_tube ρ₀ ε_min : ℝ} (hR0 : 0 < R_tube) (hR1024 : R_tube ≤ 1 / 1024)
    (hρ0 : 0 < ρ₀) (hρ16 : ρ₀ ≤ 1 / 16) (hε0 : 0 < ε_min) (hε_le : ε_min ≤ ρ₀ / 8)
    (hW_cover : ∀ (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → θ 0 < 1 →
      |torusUnitAngle θ| ≤ 1 / 4 → ‖v‖ ≤ 1 + ρ₀ → torusThickMap θ φ v ∈ W_tor) :
    ∃ Φ : SmoothDiffeo4D M,
      (∀ x : M, x ∉ F '' {w : Euc4 | w ∈ W_tor ∧ (torusThickInvTheta w) 0 < 1 ∧
          |torusUnitAngle (torusThickInvTheta w)| < R_tube / 4 ∧ ‖torusThickInvV w‖ < 1 + ρ₀} → Φ x = x) ∧
      (∀ w ∈ W_tor, ∃ w' ∈ W_tor, Φ (F w) = F w') ∧
      (∀ w ∈ W_tor, w ∈ torusPolarAngleImg 1 →
        |torusUnitAngle (torusThickInvTheta w)| ≤ R_tube / 16 →
        |torusUnitAngle (torusThickInvPhi w)| ≤ 3 / 16 →
        |Real.arctan ((torusThickInvV w) 1 / (torusThickInvV w) 0)| ≤ 3 / 16 →
        1 + 3 * ρ₀ / 4 ≤ ‖torusThickInvV w‖ → ‖torusThickInvV w‖ < 1 + ρ₀ →
        ∃ w' ∈ W_tor, Φ (F w) = F w' ∧
          ‖torusThickInvV w'‖ = ‖torusThickInvV w‖ ∧
          0 < (torusThickInvV w') 0 ∧
          (torusThickInvV w') 1 = (torusThickInvV w) 1 ∧
          (torusThickInvPhi w') 0 < 1 ∧
          |torusUnitAngle (torusThickInvPhi w)| ≤ |torusUnitAngle (torusThickInvPhi w')|) ∧
      (∀ w ∈ W_tor, w ∈ torusPolarAngleImg 1 →
        |torusUnitAngle (torusThickInvTheta w)| ≤ R_tube / 16 →
        |torusUnitAngle (torusThickInvPhi w)| ≤ 3 / 16 →
        |Real.arctan ((torusThickInvV w) 1 / (torusThickInvV w) 0)| ≤ 3 / 16 →
        1 + 2 * ε_min ≤ ‖torusThickInvV w‖ → ‖torusThickInvV w‖ < 1 + 3 * ρ₀ / 4 →
        ∃ w' ∈ W_tor, Φ (F w) = F w' ∧
          ‖torusThickInvV w'‖ < 1 + 3 * ρ₀ / 4 ∧
          -(15 / 16 : ℝ) < (torusThickInvV w') 0 ∧
          torusThickInvTheta w' = torusThickInvTheta w ∧
          (torusThickInvV w') 1 = (torusThickInvV w) 1 ∧
          ((1 / 24 : ℝ) ≤ |(torusThickInvV w) 1| → ¬ SymTorusInvariant R_tube w' ∧ (1 / 24 : ℝ) ≤ |(torusThickInvV w') 1|) ∧
          (|(torusThickInvV w) 1| < 1 / 24 → 85 / 1024 ≤ |torusUnitAngle (torusThickInvPhi w)| →
            ¬ SymTorusInvariant R_tube w' ∧ (torusThickInvPhi w') 0 < 1 ∧ 3 < |torusUnitAngle (torusThickInvPhi w')|) ∧
          (|(torusThickInvV w) 1| < 1 / 24 → ‖torusThickInvV w‖ ≤ 1 + ρ₀ / 2 →
            ¬ SymTorusInvariant R_tube w' ∧ ‖torusThickInvV w'‖ < 1)) := by
  classical
  -- Step 1: Polar-angle chart embedding `(W_pol, F_pol, inv_pol)` inside `(W_tor, F, inv)`!
  let W_pol : Set Euc4 := torusPolarAngleDom ∩ torusPolarAngleChart4D 1 ⁻¹' W_tor
  have hWpol_open : IsOpen W_pol :=
    isOpen_torusPolarAngleDom.inter (hW_open.preimage (contDiff_torusPolarAngleChart4D 1).continuous)
  let F_pol : Euc4 → M := F ∘ torusPolarAngleChart4D 1
  let inv_pol : M → Euc4 := torusPolarAngleChartInv4D ∘ inv
  have hFpol_img : F_pol '' W_pol = F '' (W_tor ∩ torusPolarAngleImg 1) := by
    ext y; constructor
    · rintro ⟨q, ⟨hqD, hqW⟩, rfl⟩
      exact ⟨torusPolarAngleChart4D 1 q, ⟨hqW, (torusPolarAngleChart4D_maps (Or.inl rfl) hqD).1⟩, rfl⟩
    · rintro ⟨w, ⟨hwW, hwI⟩, rfl⟩
      have hr := torusPolarAngleChart4D_rightInv (Or.inl rfl) hwI
      exact ⟨torusPolarAngleChartInv4D w, ⟨hr.1, by change torusPolarAngleChart4D 1 _ ∈ W_tor; rw [hr.2]; exact hwW⟩,
        by change F (torusPolarAngleChart4D 1 _) = F w; rw [hr.2]⟩
  have hFpol_open : IsOpen (F_pol '' W_pol) := by
    rw [hFpol_img]
    have hEq : F '' (W_tor ∩ torusPolarAngleImg 1) = F '' W_tor ∩ inv ⁻¹' torusPolarAngleImg 1 := by
      ext y; constructor
      · rintro ⟨w, ⟨hwW, hwI⟩, rfl⟩
        refine ⟨⟨w, hwW, rfl⟩, ?_⟩
        change inv (F w) ∈ torusPolarAngleImg 1; rw [hleft w hwW]; exact hwI
      · rintro ⟨hyW, hyI⟩; exact ⟨inv y, ⟨by rcases hyW with ⟨w, hw, rfl⟩; rwa [hleft w hw], hyI⟩, hright y hyW⟩
    rw [hEq]
    exact hinv_cd.continuousOn.isOpen_inter_preimage hFW_open (isOpen_torusPolarAngleImg 1)
  have hFpol_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_pol W_pol :=
    hF_cd.comp (contDiff_torusPolarAngleChart4D 1).contMDiff.contMDiffOn fun _ hq => hq.2
  have hinv_pol_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_pol (F_pol '' W_pol) := by
    have hsub : F_pol '' W_pol ⊆ F '' W_tor := by rw [hFpol_img]; exact image_mono inter_subset_left
    exact (contDiffOn_torusPolarAngleChartInv4D 1).contMDiffOn.comp (hinv_cd.mono hsub) fun y hy => by
      rw [hFpol_img] at hy; rcases hy with ⟨w, ⟨hwW, hwI⟩, rfl⟩
      change inv (F w) ∈ torusPolarAngleImg 1; rwa [hleft w hwW]
  have hleft_pol : ∀ q ∈ W_pol, inv_pol (F_pol q) = q := fun q hq => by
    change torusPolarAngleChartInv4D (inv (F (torusPolarAngleChart4D 1 q))) = q
    rw [hleft _ hq.2, (torusPolarAngleChart4D_maps (Or.inl rfl) hq.1).2]
  have hright_pol : ∀ y ∈ F_pol '' W_pol, F_pol (inv_pol y) = y := fun y hy => by
    rw [hFpol_img] at hy; rcases hy with ⟨w, ⟨hwW, hwI⟩, rfl⟩
    change F (torusPolarAngleChart4D 1 (torusPolarAngleChartInv4D (inv (F w)))) = F w
    rw [hleft w hwW, (torusPolarAngleChart4D_rightInv (Or.inl rfl) hwI).2]
  have hpi3 : (31 / 10 : ℝ) < Real.pi := by linarith only [Real.pi_gt_d2]
  have hpol_box_sub : ∀ (a₀ b₀ : Fin 4 → ℝ),
      -1 / 4 ≤ a₀ 0 → b₀ 0 ≤ 1 / 4 →
      -(Real.pi - R_tube / 48) ≤ a₀ 1 → b₀ 1 ≤ Real.pi - R_tube / 48 →
      1 / 2 ≤ a₀ 2 → b₀ 2 ≤ 1 + ρ₀ →
      -1 / 4 ≤ a₀ 3 → b₀ 3 ≤ 1 / 4 →
      {q : Euc4 | ∀ i : Fin 4, q i ∈ Set.Icc (a₀ i) (b₀ i)} ⊆ W_pol := fun a₀ b₀ h0l h0u h1l h1u h2l h2u h3l h3u q hq => by
    have hq0 : |q 0| ≤ 1 / 4 := abs_le.mpr ⟨by linarith only [h0l, (hq 0).1], by linarith only [h0u, (hq 0).2]⟩
    have hq1 : |q 1| < Real.pi := abs_lt.mpr ⟨by linarith only [h1l, (hq 1).1, hR0], by linarith only [h1u, (hq 1).2, hR0]⟩
    have hq2l : 1 / 4 < q 2 := by linarith only [h2l, (hq 2).1]
    have hq2u : q 2 < 2 := by linarith only [h2u, (hq 2).2, hρ16]
    have hq3 : |q 3| < Real.pi / 2 := by
      have : |q 3| ≤ 1 / 4 := abs_le.mpr ⟨by linarith only [h3l, (hq 3).1], by linarith only [h3u, (hq 3).2]⟩
      linarith only [this, hpi3]
    have hqD : q ∈ torusPolarAngleDom := ⟨by linarith only [hq0, hpi3], hq1, hq2l, hq2u, hq3⟩
    refine ⟨hqD, ?_⟩
    have hθn : ‖rotAngle2D (q 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D]; have h : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [h, norm_nonneg torusAntiE0]
    have hφn : ‖rotAngle2D (q 1) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D]; have h : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [h, norm_nonneg torusAntiE0]
    have hθ0 : (rotAngle2D (q 0) torusAntiE0) 0 < 1 := by
      have := (rotAngle2D_anti_bounds hq0).1; linarith only [this]
    have hvn : ‖(WithLp.toLp 2 ![1 * q 2 * Real.cos (q 3), 1 * q 2 * Real.sin (q 3)] : Euc2)‖ = q 2 := by
      have hsq : ‖(WithLp.toLp 2 ![1 * q 2 * Real.cos (q 3), 1 * q 2 * Real.sin (q 3)] : Euc2)‖ ^ 2 = q 2 ^ 2 := by
        rw [euc2_norm_sq_expand]; simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
        nlinarith only [Real.cos_sq_add_sin_sq (q 3)]
      nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![1 * q 2 * Real.cos (q 3), 1 * q 2 * Real.sin (q 3)] : Euc2), hq2l]
    exact hW_cover _ _ _ hθn hφn hθ0 (by rw [torusUnitAngle_rotAngle2D hqD.1]; exact hq0) (by rw [hvn]; exact (hq 2).2.trans h2u)
  -- Step 2: `g_+` pushing `β ∈ [85/1024, π - R_tube / 24)` into `[π - R_tube / 12, π - R_tube / 24)`!
  let a₀p : Fin 4 → ℝ := ![-(R_tube / 4), 81 / 1024, 1 + ε_min, -(1 / 4)]
  let a₁p : Fin 4 → ℝ := ![-(R_tube / 8), 85 / 1024, 1 + 2 * ε_min, -(3 / 16)]
  let b₁p : Fin 4 → ℝ := ![R_tube / 8, Real.pi - R_tube / 12, 1 + 3 * ρ₀ / 4, 3 / 16]
  let b₀p : Fin 4 → ℝ := ![R_tube / 4, Real.pi - R_tube / 24, 1 + ρ₀, 1 / 4]
  have hbox_p : {q : Euc4 | ∀ i : Fin 4, q i ∈ Set.Icc (a₀p i) (b₀p i)} ⊆ W_pol :=
    hpol_box_sub a₀p b₀p
      (by dsimp [a₀p]; linarith only [hR0, hR1024]) (by dsimp [b₀p]; linarith only [hR0, hR1024])
      (by dsimp [a₀p]; linarith only [hR0, hR1024, hpi3]) (by dsimp [b₀p]; linarith only [hR0])
      (by dsimp [a₀p]; linarith only [hε0]) (by dsimp [b₀p]; exact le_rfl)
      (by dsimp [a₀p]; norm_num) (by dsimp [b₀p]; norm_num)
  obtain ⟨g_pos, hgp_out, hgp_pres, hgp_mono, hgp_core⟩ := exists_openEmb_plateauShift4D
    hWpol_open hFpol_open hFpol_cd hinv_pol_cd hleft_pol hright_pol
    (1 : Fin 4) a₀p a₁p b₁p b₀p
    (fun i => by fin_cases i <;> dsimp [a₀p, a₁p] <;> linarith only [hR0, hε0])
    (fun i => by fin_cases i <;> dsimp [a₁p, b₁p] <;> linarith only [hR0, hR1024, hε0, hε_le, hρ0, hpi3])
    (fun i => by fin_cases i <;> dsimp [b₁p, b₀p] <;> linarith only [hR0, hρ0])
    hbox_p
    (lo := 85 / 1024) (hi := 85 / 1024) (Δ := (Real.pi - R_tube / 12) - 85 / 1024)
    (by dsimp [a₁p]; norm_num) (by dsimp [b₁p]; linarith only [hR1024, hpi3])
    (by dsimp [a₁p]; linarith only [hR1024, hpi3]) (by dsimp [b₁p]; linarith)
  -- Step 3: `g_-` pushing `β ∈ (-π + R_tube / 24, -85/1024]` into `(-π + R_tube / 24, -π + R_tube / 12]`!
  let a₀m : Fin 4 → ℝ := ![-(R_tube / 4), -(Real.pi - R_tube / 24), 1 + ε_min, -(1 / 4)]
  let a₁m : Fin 4 → ℝ := ![-(R_tube / 8), -(Real.pi - R_tube / 12), 1 + 2 * ε_min, -(3 / 16)]
  let b₁m : Fin 4 → ℝ := ![R_tube / 8, -(85 / 1024), 1 + 3 * ρ₀ / 4, 3 / 16]
  let b₀m : Fin 4 → ℝ := ![R_tube / 4, -(81 / 1024), 1 + ρ₀, 1 / 4]
  have hbox_m : {q : Euc4 | ∀ i : Fin 4, q i ∈ Set.Icc (a₀m i) (b₀m i)} ⊆ W_pol :=
    hpol_box_sub a₀m b₀m
      (by dsimp [a₀m]; linarith only [hR0, hR1024]) (by dsimp [b₀m]; linarith only [hR0, hR1024])
      (by dsimp [a₀m]; linarith only [hR0]) (by dsimp [b₀m]; linarith only [hR0, hR1024, hpi3])
      (by dsimp [a₀m]; linarith only [hε0]) (by dsimp [b₀m]; exact le_rfl)
      (by dsimp [a₀m]; norm_num) (by dsimp [b₀m]; norm_num)
  obtain ⟨g_neg, hgm_out, hgm_pres, hgm_mono, hgm_core⟩ := exists_openEmb_plateauShift4D
    hWpol_open hFpol_open hFpol_cd hinv_pol_cd hleft_pol hright_pol
    (1 : Fin 4) a₀m a₁m b₁m b₀m
    (fun i => by fin_cases i <;> dsimp [a₀m, a₁m] <;> linarith only [hR0, hε0])
    (fun i => by fin_cases i <;> dsimp [a₁m, b₁m] <;> linarith only [hR0, hR1024, hε0, hε_le, hρ0, hpi3])
    (fun i => by fin_cases i <;> dsimp [b₁m, b₀m] <;> linarith only [hR0, hρ0])
    hbox_m
    (lo := -(85 / 1024)) (hi := -(85 / 1024)) (Δ := -(Real.pi - R_tube / 12) - (-(85 / 1024)))
    (by dsimp [a₁m]; linarith only [hR1024, hpi3]) (by dsimp [b₁m]; norm_num)
    (by dsimp [a₁m]; linarith) (by dsimp [b₁m]; linarith only [hR1024, hpi3])
  -- Step 4: `Φ_drop` via `exists_torusV0Shift_diffeo` (`usePhi = false`, `s = 1`, `R = 1 + 3*ρ₀/4`)!
  let R : ℝ := 1 + 3 * ρ₀ / 4
  let a₀d : Fin 3 → ℝ := ![-(R_tube / 8), -(7 / 8), -(1 / 16)]
  let a₁d : Fin 3 → ℝ := ![-(R_tube / 16), -(13 / 16), -(1 / 24)]
  let b₁d : Fin 3 → ℝ := ![R_tube / 16, 1 - ρ₀ / 6, 1 / 24]
  let b₀d : Fin 3 → ℝ := ![R_tube / 8, 1, 1 / 16]
  have hsupp_d : ∀ (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → θ 0 < 1 →
      torusUnitAngle θ ∈ Set.Icc (a₀d 0) (b₀d 0) →
      v 0 - 1 * (√(R ^ 2 - (v 1) ^ 2) - 1) ∈ Set.Icc (a₀d 1) (b₀d 1) →
      v 1 ∈ Set.Icc (a₀d 2) (b₀d 2) → torusThickMap θ φ v ∈ W_tor := fun θ φ v hθn hφn hθ0 hang hu hv1 => by
    have ha4 : |torusUnitAngle θ| ≤ 1 / 4 := abs_le.mpr
      ⟨by dsimp [a₀d] at hang; linarith only [hang.1, hR1024], by dsimp [b₀d] at hang; linarith only [hang.2, hR1024]⟩
    have hv1_abs : |v 1| ≤ 1 / 16 := abs_le.mpr ⟨hv1.1, hv1.2⟩
    have hv1_sq : (v 1) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [hv1_abs, abs_nonneg (v 1)]
    have hRv1_nn : 0 ≤ R ^ 2 - (v 1) ^ 2 := by dsimp only [R]; nlinarith only [hρ0, hv1_sq]
    have hrt_ge1 : 1 - 1 / 16 ≤ √(R ^ 2 - (v 1) ^ 2) := by
      rw [Real.le_sqrt (by norm_num) hRv1_nn]; dsimp only [R]; nlinarith only [hρ0, hv1_sq]
    have hv0_hi : v 0 ≤ √(R ^ 2 - (v 1) ^ 2) := by dsimp [b₀d] at hu; linarith only [hu.2]
    have hv0_lo : -(15 / 16 : ℝ) ≤ v 0 := by dsimp [a₀d] at hu; linarith only [hu.1, hrt_ge1]
    have hvn_le : ‖v‖ ≤ 1 + ρ₀ := by
      have hsq : ‖v‖ ^ 2 ≤ (1 + ρ₀) ^ 2 := by
        rw [euc2_norm_sq_expand]
        have hv0_sq : (v 0) ^ 2 ≤ max ((15 / 16 : ℝ) ^ 2) (R ^ 2 - (v 1) ^ 2) := by
          rcases le_or_gt 0 (v 0) with hnn | hneg
          · refine le_trans ?_ (le_max_right _ _)
            have := Real.sq_sqrt hRv1_nn; nlinarith only [hnn, hv0_hi, this]
          · refine le_trans ?_ (le_max_left _ _); nlinarith only [hneg, hv0_lo]
        rcases max_cases ((15 / 16 : ℝ) ^ 2) (R ^ 2 - (v 1) ^ 2) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm] at hv0_sq; nlinarith only [hv0_sq, hv1_sq, hρ0]
        · rw [hm] at hv0_sq; dsimp only [R] at hv0_sq; nlinarith only [hv0_sq, hρ0]
      nlinarith only [hsq, norm_nonneg v, hρ0]
    exact hW_cover θ φ v hθn hφn hθ0 ha4 hvn_le
  obtain ⟨Φ_drop, hdrop_out, hdrop_pres, hdrop_core⟩ := exists_torusV0Shift_diffeo
    hW_open hW_dom hFW_open hF_cd hinv_cd hleft hright
    false (s := 1) (R := R) (Or.inl rfl) (by dsimp [R]; linarith only [hρ0]) (by dsimp [R]; linarith only [hρ16])
    a₀d a₁d b₁d b₀d
    (fun i => by fin_cases i <;> dsimp [a₀d, a₁d] <;> linarith only [hR0])
    (fun i => by fin_cases i <;> dsimp [a₁d, b₁d] <;> linarith only [hR0, hρ16])
    (fun i => by fin_cases i <;> dsimp [b₁d, b₀d] <;> linarith only [hR0, hρ0])
    (by dsimp [a₀d, b₀d]; constructor <;> linarith only [hR0, hR1024])
    (by dsimp [a₀d, b₀d]; norm_num)
    (by dsimp [a₀d, b₀d]; norm_num)
    hsupp_d
    (lo := 15 / 16) (hi := 1 - ρ₀ / 6) (Δ := -(27 / 16))
    (by dsimp [a₁d]; norm_num) (by dsimp [b₁d]; exact le_rfl)
    (by dsimp [a₁d]; norm_num) (by dsimp [b₁d]; linarith only [hρ0, hρ16])
  let Φ : SmoothDiffeo4D M := (g_pos.trans g_neg).trans Φ_drop
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · -- Support bound:
    intro x hx
    have hgp_x : g_pos x = x := hgp_out x fun ⟨q, hq, hqEq⟩ => by
      have hqW : q ∈ W_pol := hbox_p fun i => Set.Ioo_subset_Icc_self (hq i)
      have hm := torusPolarAngleChart4D_maps (Or.inl rfl) hqW.1
      have hα := congrArg (fun z : Euc4 => z 0) hm.2
      have hrv := congrArg (fun z : Euc4 => z 2) hm.2
      refine hx ⟨torusPolarAngleChart4D 1 q, ⟨hqW.2, hm.1.2.1, ?_, ?_⟩, hqEq⟩
      · change |torusUnitAngle (torusThickInvTheta (torusPolarAngleChart4D 1 q))| < R_tube / 4
        change torusUnitAngle (torusThickInvTheta (torusPolarAngleChart4D 1 q)) = q 0 at hα
        rw [hα]; exact abs_lt.mpr (hq 0)
      · change ‖torusThickInvV (torusPolarAngleChart4D 1 q)‖ < 1 + ρ₀
        change ‖torusThickInvV (torusPolarAngleChart4D 1 q)‖ = q 2 at hrv
        rw [hrv]; exact (hq 2).2
    have hgm_x : g_neg x = x := hgm_out x fun ⟨q, hq, hqEq⟩ => by
      have hqW : q ∈ W_pol := hbox_m fun i => Set.Ioo_subset_Icc_self (hq i)
      have hm := torusPolarAngleChart4D_maps (Or.inl rfl) hqW.1
      have hα := congrArg (fun z : Euc4 => z 0) hm.2
      have hrv := congrArg (fun z : Euc4 => z 2) hm.2
      refine hx ⟨torusPolarAngleChart4D 1 q, ⟨hqW.2, hm.1.2.1, ?_, ?_⟩, hqEq⟩
      · change torusUnitAngle (torusThickInvTheta (torusPolarAngleChart4D 1 q)) = q 0 at hα
        rw [hα]; exact abs_lt.mpr (hq 0)
      · change ‖torusThickInvV (torusPolarAngleChart4D 1 q)‖ = q 2 at hrv
        rw [hrv]; exact (hq 2).2
    have hd_x : Φ_drop x = x := hdrop_out x fun ⟨w, ⟨hwW, hθ0, hang, hu, hv1⟩, hwEq⟩ => by
      have hv1_abs : |(torusThickInvV w) 1| < 1 / 16 := abs_lt.mpr hv1
      have hv1_sq : ((torusThickInvV w) 1) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [hv1_abs, abs_nonneg ((torusThickInvV w) 1)]
      have hRv1_nn : 0 ≤ R ^ 2 - ((torusThickInvV w) 1) ^ 2 := by dsimp only [R]; nlinarith only [hρ0, hv1_sq]
      have hrt_ge1 : 1 - 1 / 16 ≤ √(R ^ 2 - ((torusThickInvV w) 1) ^ 2) := by
        rw [Real.le_sqrt (by norm_num) hRv1_nn]; dsimp only [R]; nlinarith only [hρ0, hv1_sq]
      have hv0_hi : (torusThickInvV w) 0 < √(R ^ 2 - ((torusThickInvV w) 1) ^ 2) := by dsimp [b₀d] at hu; linarith only [hu.2]
      have hv0_lo : -(15 / 16 : ℝ) < (torusThickInvV w) 0 := by dsimp [a₀d] at hu; linarith only [hu.1, hrt_ge1]
      have hvn_lt : ‖torusThickInvV w‖ < 1 + ρ₀ := by
        have hsq : ‖torusThickInvV w‖ ^ 2 < (1 + ρ₀) ^ 2 := by
          rw [euc2_norm_sq_expand]
          rcases le_or_gt 0 ((torusThickInvV w) 0) with hnn | hneg
          · have h1 : ((torusThickInvV w) 0) ^ 2 < R ^ 2 - ((torusThickInvV w) 1) ^ 2 := by
              have := Real.sq_sqrt hRv1_nn; nlinarith only [hnn, hv0_hi, this, Real.sqrt_nonneg (R ^ 2 - ((torusThickInvV w) 1) ^ 2)]
            dsimp only [R] at h1; nlinarith only [h1, hρ0]
          · nlinarith only [hneg, hv0_lo, hv1_sq, hρ0]
        nlinarith only [hsq, norm_nonneg (torusThickInvV w), hρ0]
      exact hx ⟨w, ⟨hwW, hθ0, abs_lt.mpr ⟨by dsimp [a₀d] at hang; linarith only [hang.1, hR0],
        by dsimp [b₀d] at hang; linarith only [hang.2, hR0]⟩, hvn_lt⟩, hwEq⟩
    change Φ_drop (g_neg (g_pos x)) = x; rw [hgp_x, hgm_x, hd_x]
  · -- Preserves `F '' W_tor`:
    intro w hwW
    have hstep1 : ∃ w1 ∈ W_tor, g_pos (F w) = F w1 := by
      by_cases hI : w ∈ torusPolarAngleImg 1
      · have hr := torusPolarAngleChart4D_rightInv (Or.inl rfl) hI
        have hqW : torusPolarAngleChartInv4D w ∈ W_pol := ⟨hr.1, by change torusPolarAngleChart4D 1 _ ∈ W_tor; rw [hr.2]; exact hwW⟩
        obtain ⟨q1, hq1W, hEq1, -⟩ := hgp_pres _ hqW
        exact ⟨torusPolarAngleChart4D 1 q1, hq1W.2, by rw [← hr.2]; exact hEq1⟩
      · refine ⟨w, hwW, hgp_out (F w) fun ⟨q, hq, hqEq⟩ => ?_⟩
        have hqW : q ∈ W_pol := hbox_p fun i => Set.Ioo_subset_Icc_self (hq i)
        have hweq : torusPolarAngleChart4D 1 q = w := by
          have := congrArg inv hqEq; dsimp only [F_pol, Function.comp_apply] at this
          rwa [hleft _ hqW.2, hleft w hwW] at this
        exact hI (hweq ▸ (torusPolarAngleChart4D_maps (Or.inl rfl) hqW.1).1)
    obtain ⟨w1, hw1W, hEq1⟩ := hstep1
    have hstep2 : ∃ w2 ∈ W_tor, g_neg (F w1) = F w2 := by
      by_cases hI : w1 ∈ torusPolarAngleImg 1
      · have hr := torusPolarAngleChart4D_rightInv (Or.inl rfl) hI
        have hqW : torusPolarAngleChartInv4D w1 ∈ W_pol := ⟨hr.1, by change torusPolarAngleChart4D 1 _ ∈ W_tor; rw [hr.2]; exact hw1W⟩
        obtain ⟨q2, hq2W, hEq2, -⟩ := hgm_pres _ hqW
        exact ⟨torusPolarAngleChart4D 1 q2, hq2W.2, by rw [← hr.2]; exact hEq2⟩
      · refine ⟨w1, hw1W, hgm_out (F w1) fun ⟨q, hq, hqEq⟩ => ?_⟩
        have hqW : q ∈ W_pol := hbox_m fun i => Set.Ioo_subset_Icc_self (hq i)
        have hweq : torusPolarAngleChart4D 1 q = w1 := by
          have := congrArg inv hqEq; dsimp only [F_pol, Function.comp_apply] at this
          rwa [hleft _ hqW.2, hleft w1 hw1W] at this
        exact hI (hweq ▸ (torusPolarAngleChart4D_maps (Or.inl rfl) hqW.1).1)
    obtain ⟨w2, hw2W, hEq2⟩ := hstep2
    obtain ⟨w3, hw3W, hEq3, -⟩ := hdrop_pres w2 hw2W
    exact ⟨w3, hw3W, by change Φ_drop (g_neg (g_pos (F w))) = F w3; rw [hEq1, hEq2, hEq3]⟩
  · -- Outer `r_v`-taper zone (`1 + 3*ρ₀/4 ≤ ‖v‖ < 1 + ρ₀`):
    intro w hwW hwI hα hβ hγ hr_ge hr_lt
    have hr := torusPolarAngleChart4D_rightInv (Or.inl rfl) hwI
    let q := torusPolarAngleChartInv4D w
    have hqW : q ∈ W_pol := ⟨hr.1, by change torusPolarAngleChart4D 1 q ∈ W_tor; rw [hr.2]; exact hwW⟩
    obtain ⟨q1, hq1W, hEq1, hq1_oth, hq1_pos, -, -⟩ := hgp_pres q hqW
    obtain ⟨q2, hq2W, hEq2, hq2_oth, -, hq2_neg, -⟩ := hgm_pres q1 hq1W
    let w2 := torusPolarAngleChart4D 1 q2
    have hm2 := torusPolarAngleChart4D_maps (Or.inl rfl) hq2W.1
    have hvn2 : ‖torusThickInvV w2‖ = ‖torusThickInvV w‖ := by
      have h1 : ‖torusThickInvV w2‖ = q2 2 := congrArg (fun z : Euc4 => z 2) hm2.2
      rw [h1, hq2_oth 2 (by decide), hq1_oth 2 (by decide)]; rfl
    have hv1_2 : (torusThickInvV w2) 1 = (torusThickInvV w) 1 := by
      have hv_eq : torusThickInvV w2 = torusThickInvV w := by
        have h2 : q2 2 = q 2 := (hq2_oth 2 (by decide)).trans (hq1_oth 2 (by decide))
        have h3 : q2 3 = q 3 := (hq2_oth 3 (by decide)).trans (hq1_oth 3 (by decide))
        have htr := congrArg torusThickInvV hr.2
        have hsame : torusThickInvV w2 = torusThickInvV (torusPolarAngleChart4D 1 q) := by
          unfold w2 torusPolarAngleChart4D torusThickMap torusThickInvV
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, h2, h3]
          have hn0 : ∀ a : ℝ, ‖rotAngle2D a torusAntiE0‖ = 1 := fun a => by
            rw [norm_rotAngle2D]; have h : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
            nlinarith only [h, norm_nonneg torusAntiE0]
          ext i; fin_cases i <;>
            simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, norm_smul, hn0, mul_one]
        rw [hsame, htr]
      rw [hv_eq]
    -- Show `Φ_drop` fixes `F w2` because `‖v(w2)‖ ≥ R` and `v₀(w2) > 0` ⇒ `u(w2) ≥ 1`!
    have hdrop_fix : Φ_drop (F w2) = F w2 := hdrop_out (F w2) fun ⟨w', hw', hEq'⟩ => by
      have hw'eq : w' = w2 := by
        have := congrArg inv hEq'; rwa [hleft w' hw'.1, hleft w2 hq2W.2] at this
      subst hw'eq
      have hv0_pos : 0 < (torusThickInvV w2) 0 := by
        have := hm2.1.2.2.2.2.2; linarith only [this]
      have hsq : R ^ 2 ≤ ((torusThickInvV w2) 0) ^ 2 + ((torusThickInvV w2) 1) ^ 2 := by
        rw [← euc2_norm_sq_expand, hvn2]; dsimp only [R]; nlinarith only [hr_ge, hρ0]
      have hrt_le : √(R ^ 2 - ((torusThickInvV w2) 1) ^ 2) ≤ (torusThickInvV w2) 0 := by
        rw [Real.sqrt_le_iff]; exact ⟨hv0_pos.le, by linarith only [hsq]⟩
      have hu_lt := hw'.2.2.2.1.2
      dsimp [b₀d] at hu_lt; linarith only [hrt_le, hu_lt]
    -- Show `|q 1| ≤ |q2 1|` (since `g_pos` acts only on `β > 81/1024` upward, `g_neg` only on `β < -81/1024` downward):
    have hβ_mono : |q 1| ≤ |q2 1| := by
      have hΔp : 0 ≤ (Real.pi - R_tube / 12) - 85 / 1024 := by linarith only [hR1024, hpi3]
      have hΔm : -(Real.pi - R_tube / 12) - -(85 / 1024) ≤ 0 := by linarith only [hR1024, hpi3]
      by_cases h1 : 81 / 1024 < q 1
      · have hq1_ge : q 1 ≤ q1 1 := hq1_pos hΔp
        have hgm_id : g_neg (F_pol q1) = F_pol q1 := hgm_out (F_pol q1) fun ⟨z, hz, hzEq⟩ => by
          have hzW : z ∈ W_pol := hbox_m fun i => Set.Ioo_subset_Icc_self (hz i)
          have hzq : z = q1 := by have := congrArg inv_pol hzEq; rwa [hleft_pol z hzW, hleft_pol q1 hq1W] at this
          have := (hz 1).2; rw [hzq] at this; dsimp [b₀m] at this; linarith only [h1, hq1_ge, this]
        have hq21 : q2 = q1 := by
          have := congrArg inv_pol (hEq2.symm.trans hgm_id); rwa [hleft_pol q2 hq2W, hleft_pol q1 hq1W] at this
        rw [hq21, abs_of_pos (by linarith only [h1]), abs_of_pos (by linarith only [h1, hq1_ge])]; exact hq1_ge
      · by_cases h2 : q 1 < -(81 / 1024)
        · have hgp_id : g_pos (F_pol q) = F_pol q := hgp_out (F_pol q) fun ⟨z, hz, hzEq⟩ => by
            have hzW : z ∈ W_pol := hbox_p fun i => Set.Ioo_subset_Icc_self (hz i)
            have hzq : z = q := by have := congrArg inv_pol hzEq; rwa [hleft_pol z hzW, hleft_pol q hqW] at this
            have := (hz 1).1; rw [hzq] at this; dsimp [a₀p] at this; linarith only [h2, this]
          have hq1q : q1 = q := by
            have := congrArg inv_pol (hEq1.symm.trans hgp_id); rwa [hleft_pol q1 hq1W, hleft_pol q hqW] at this
          have hq2_le : q2 1 ≤ q 1 := by rw [← hq1q]; exact hq2_neg hΔm
          rw [abs_of_neg (by linarith only [h2]), abs_of_neg (by linarith only [h2, hq2_le])]; linarith only [hq2_le]
        · have hgp_id : g_pos (F_pol q) = F_pol q := hgp_out (F_pol q) fun ⟨z, hz, hzEq⟩ => by
            have hzW : z ∈ W_pol := hbox_p fun i => Set.Ioo_subset_Icc_self (hz i)
            have hzq : z = q := by have := congrArg inv_pol hzEq; rwa [hleft_pol z hzW, hleft_pol q hqW] at this
            have := (hz 1).1; rw [hzq] at this; dsimp [a₀p] at this; exact h1 this
          have hq1q : q1 = q := by
            have := congrArg inv_pol (hEq1.symm.trans hgp_id); rwa [hleft_pol q1 hq1W, hleft_pol q hqW] at this
          have hgm_id : g_neg (F_pol q1) = F_pol q1 := hgm_out (F_pol q1) fun ⟨z, hz, hzEq⟩ => by
            have hzW : z ∈ W_pol := hbox_m fun i => Set.Ioo_subset_Icc_self (hz i)
            have hzq : z = q1 := by have := congrArg inv_pol hzEq; rwa [hleft_pol z hzW, hleft_pol q1 hq1W] at this
            have := (hz 1).2; rw [hzq, hq1q] at this; dsimp [b₀m] at this; exact h2 this
          have hq2q : q2 = q := by
            have := congrArg inv_pol (hEq2.symm.trans hgm_id); rw [hleft_pol q2 hq2W, hleft_pol q1 hq1W] at this; exact this.trans hq1q
          rw [hq2q]
    have hv0_2_pos : 0 < (torusThickInvV w2) 0 := by have := hm2.1.2.2.2.2.2; linarith only [this]
    refine ⟨w2, hq2W.2, ?_, hvn2, hv0_2_pos, hv1_2, hm2.1.2.2.1, ?_⟩
    · change Φ_drop (g_neg (g_pos (F w))) = F w2
      have hFw : F w = F_pol q := by change F w = F (torusPolarAngleChart4D 1 q); rw [hr.2]
      have hFw2 : F_pol q2 = F w2 := rfl
      rw [hFw, hEq1, hEq2, hFw2, hdrop_fix]
    · have hβ2 : torusUnitAngle (torusThickInvPhi w2) = q2 1 := congrArg (fun z : Euc4 => z 1) hm2.2
      rw [hβ2]; exact hβ_mono
  · -- Active zone (`1 + 2*ε_min ≤ ‖v‖ < 1 + 3*ρ₀/4`):
    intro w hwW hwI hα hβ hγ hr_ge hr_lt
    have hr := torusPolarAngleChart4D_rightInv (Or.inl rfl) hwI
    let q := torusPolarAngleChartInv4D w
    have hqW : q ∈ W_pol := ⟨hr.1, by change torusPolarAngleChart4D 1 q ∈ W_tor; rw [hr.2]; exact hwW⟩
    obtain ⟨q1, hq1W, hEq1, hq1_oth, hq1_pos, -, hq1_oo⟩ := hgp_pres q hqW
    obtain ⟨q2, hq2W, hEq2, hq2_oth, -, hq2_neg, hq2_oo⟩ := hgm_pres q1 hq1W
    let w2 := torusPolarAngleChart4D 1 q2
    have hm2 := torusPolarAngleChart4D_maps (Or.inl rfl) hq2W.1
    have hθ2 : torusThickInvTheta w2 = torusThickInvTheta w := by
      have h0 : q2 0 = q 0 := (hq2_oth 0 (by decide)).trans (hq1_oth 0 (by decide))
      have hα2 : torusUnitAngle (torusThickInvTheta w2) = q 0 := by
        rw [← h0]; exact congrArg (fun z : Euc4 => z 0) hm2.2
      have h1 : 0 < ‖(euc4ToEuc2Prod w).1‖ := by linarith only [hwI.1.1]
      have h1' : 0 < ‖(euc4ToEuc2Prod w2).1‖ := by linarith only [hm2.1.1.1]
      have hθn : ‖torusThickInvTheta w‖ = 1 := by
        unfold torusThickInvTheta; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1, inv_mul_cancel₀ h1.ne']
      have hθn2 : ‖torusThickInvTheta w2‖ = 1 := by
        unfold torusThickInvTheta; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1', inv_mul_cancel₀ h1'.ne']
      rw [← rotAngle2D_torusUnitAngle hθn2 hm2.1.2.1, hα2]
      exact rotAngle2D_torusUnitAngle hθn hwI.2.1
    have hv2 : torusThickInvV w2 = torusThickInvV w := by
      have h2 : q2 2 = q 2 := (hq2_oth 2 (by decide)).trans (hq1_oth 2 (by decide))
      have h3 : q2 3 = q 3 := (hq2_oth 3 (by decide)).trans (hq1_oth 3 (by decide))
      have htr := congrArg torusThickInvV hr.2
      have hsame : torusThickInvV w2 = torusThickInvV (torusPolarAngleChart4D 1 q) := by
        unfold w2 torusPolarAngleChart4D torusThickMap torusThickInvV
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, h2, h3]
        have hn0 : ∀ a : ℝ, ‖rotAngle2D a torusAntiE0‖ = 1 := fun a => by
          rw [norm_rotAngle2D]; have h : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
          nlinarith only [h, norm_nonneg torusAntiE0]
        ext i; fin_cases i <;>
          simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, norm_smul, hn0, mul_one]
      rw [hsame, htr]
    obtain ⟨w3, hw3W, hEq3, hθ3, hφ3, hv1_3, -, hv0_3_le, hu3_oo⟩ := hdrop_pres w2 hq2W.2
    have hθ3_eq : torusThickInvTheta w3 = torusThickInvTheta w := hθ3.trans hθ2
    have hv1_3_eq : (torusThickInvV w3) 1 = (torusThickInvV w) 1 := hv1_3.trans (congrArg (fun v : Euc2 => v 1) hv2)
    have hΦ_eq : Φ (F w) = F w3 := by
      change Φ_drop (g_neg (g_pos (F w))) = F w3
      have hFw : F w = F_pol q := by change F w = F (torusPolarAngleChart4D 1 q); rw [hr.2]
      have hFw2 : F_pol q2 = F w2 := rfl
      rw [hFw, hEq1, hEq2, hFw2, hEq3]
    have hθ_bds : (torusThickInvTheta w3) 0 ≤ -(15 / 16 : ℝ) ∧ |(torusThickInvTheta w3) 1| ≤ 1 / 128 := by
      have h1 : 0 < ‖(euc4ToEuc2Prod w).1‖ := by linarith only [hwI.1.1]
      have hθn : ‖torusThickInvTheta w‖ = 1 := by
        unfold torusThickInvTheta; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1, inv_mul_cancel₀ h1.ne']
      rw [hθ3_eq, ← rotAngle2D_torusUnitAngle hθn hwI.2.1]
      have hb := rotAngle2D_anti_bounds (hα.trans (by linarith only [hR1024]))
      exact ⟨hb.1, hb.2.trans (hα.trans (by linarith only [hR1024]))⟩
    -- Norm bound `‖v(w3)‖ < R = 1 + 3*ρ₀/4` AND `-(15/16) < v₀(w3)`:
    have hvn3_and_v0 : ‖torusThickInvV w3‖ < R ∧ -(15 / 16 : ℝ) < (torusThickInvV w3) 0 := by
      by_cases hv1_big : 1 / 16 ≤ |(torusThickInvV w) 1|
      · have hfix : Φ_drop (F w2) = F w2 := hdrop_out (F w2) fun ⟨w', hw', hEq'⟩ => by
          have hw'eq : w' = w2 := by have := congrArg inv hEq'; rwa [hleft w' hw'.1, hleft w2 hq2W.2] at this
          have hv1_oo : (torusThickInvV w2) 1 ∈ Set.Ioo (a₀d 2) (b₀d 2) := hw'eq ▸ hw'.2.2.2.2
          rw [hv2] at hv1_oo; have := abs_lt.mpr hv1_oo; dsimp [a₀d, b₀d] at this; linarith only [hv1_big, this]
        have hw32 : w3 = w2 := by have := congrArg inv (hEq3.symm.trans hfix); rwa [hleft w3 hw3W, hleft w2 hq2W.2] at this
        have hv0_pos : 0 < (torusThickInvV w) 0 := by have := hwI.2.2.2.2.2; linarith only [this]
        rw [hw32, hv2]; exact ⟨hr_lt, by linarith only [hv0_pos]⟩
      · push Not at hv1_big
        have hv1_sq : ((torusThickInvV w) 1) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [hv1_big, abs_nonneg ((torusThickInvV w) 1)]
        have hRv1_pos : 0 < R ^ 2 - ((torusThickInvV w) 1) ^ 2 := by dsimp only [R]; nlinarith only [hρ0, hv1_sq]
        have hv0_2_pos : 0 < (torusThickInvV w) 0 := by have := hwI.2.2.2.2.2; linarith only [this]
        have hu2_oo : (torusThickInvV w2) 0 - 1 * (√(R ^ 2 - ((torusThickInvV w2) 1) ^ 2) - 1) ∈ Set.Ioo (a₀d 1) (b₀d 1) := by
          rw [hv2]
          have hsq : ((torusThickInvV w) 0) ^ 2 + ((torusThickInvV w) 1) ^ 2 < R ^ 2 := by
            rw [← euc2_norm_sq_expand]; dsimp only [R]; nlinarith only [hr_lt, norm_nonneg (torusThickInvV w), hρ0]
          have hv0_lt_rt : (torusThickInvV w) 0 < √(R ^ 2 - ((torusThickInvV w) 1) ^ 2) := by
            rw [Real.lt_sqrt hv0_2_pos.le]; linarith only [hsq]
          have hrt_le_R : √(R ^ 2 - ((torusThickInvV w) 1) ^ 2) ≤ R :=
            (Real.sqrt_le_sqrt (by linarith only [sq_nonneg ((torusThickInvV w) 1)])).trans_eq
              (Real.sqrt_sq (show (0 : ℝ) ≤ R by dsimp [R]; linarith only [hρ0]))
          dsimp [a₀d, b₀d]; constructor
          · dsimp only [R] at hrt_le_R; linarith only [hv0_2_pos, hrt_le_R, hρ16]
          · linarith only [hv0_lt_rt]
        have hu3 := hu3_oo hu2_oo
        rw [hv1_3_eq] at hu3
        have hrt_ge1 : 1 - 1 / 16 ≤ √(R ^ 2 - ((torusThickInvV w) 1) ^ 2) := by
          rw [Real.le_sqrt (by norm_num) hRv1_pos.le]; dsimp only [R]; nlinarith only [hρ0, hv1_sq]
        have hv0_3_hi : (torusThickInvV w3) 0 < √(R ^ 2 - ((torusThickInvV w) 1) ^ 2) := by dsimp [b₀d] at hu3; linarith only [hu3.2]
        have hv0_3_lo : -(15 / 16 : ℝ) < (torusThickInvV w3) 0 := by dsimp [a₀d] at hu3; linarith only [hu3.1, hrt_ge1]
        have hsq : ‖torusThickInvV w3‖ ^ 2 < R ^ 2 := by
          rw [euc2_norm_sq_expand, hv1_3_eq]
          rcases le_or_gt 0 ((torusThickInvV w3) 0) with hnn | hneg
          · have := Real.sq_sqrt hRv1_pos.le
            nlinarith only [hnn, hv0_3_hi, this, Real.sqrt_nonneg (R ^ 2 - ((torusThickInvV w) 1) ^ 2)]
          · dsimp only [R]; nlinarith only [hneg, hv0_3_lo, hv1_sq, hρ0]
        exact ⟨by nlinarith only [hsq, norm_nonneg (torusThickInvV w3), show 0 < R by dsimp [R]; linarith only [hρ0]], hv0_3_lo⟩
    have hvn3_lt : ‖torusThickInvV w3‖ < R := hvn3_and_v0.1
    have hv0_3_gt : -(15 / 16 : ℝ) < (torusThickInvV w3) 0 := hvn3_and_v0.2
    have hvn3_32 : ‖torusThickInvV w3‖ ≤ 3 / 2 := by dsimp [R] at hvn3_lt; linarith only [hvn3_lt, hρ16]
    refine ⟨w3, hw3W, hΦ_eq, hvn3_lt, hv0_3_gt, hθ3_eq, hv1_3_eq, ?_, ?_, ?_⟩
    · -- Subcase 3a: `1/24 ≤ |v₁|` → violates Clause 2!
      intro hv1_ge
      refine ⟨fun hinv => ?_, by rwa [hv1_3_eq]⟩
      have h2 := hinv.2.1 ⟨hvn3_32, Or.inl (by linarith only [hθ_bds.1])⟩
      rw [hv1_3_eq] at h2; linarith only [hv1_ge, h2]
    · -- Subcase 3b: `|v₁| < 1/24 ∧ 85/1024 ≤ |β|` → `g_+`/`g_-` puts `|β'| ∈ [π - R_tube/12, π - R_tube/24)` → Clause 3 / Clause 6!
      intro hv1_lt hβ_ge
      have hβ2_range : Real.pi - R_tube / 12 ≤ |q2 1| ∧ |q2 1| < Real.pi - R_tube / 24 := by
        have hoth_p : ∀ j ≠ (1 : Fin 4), q j ∈ Set.Icc (a₁p j) (b₁p j) := fun j hj => by
          fin_cases j
          · exact abs_le.mp (hα.trans (by linarith only [hR0]))
          · exact absurd rfl hj
          · exact ⟨hr_ge, hr_lt.le⟩
          · exact abs_le.mp hγ
        have hoth_m : ∀ j ≠ (1 : Fin 4), q j ∈ Set.Icc (a₁m j) (b₁m j) := fun j hj => by
          fin_cases j
          · exact abs_le.mp (hα.trans (by linarith only [hR0]))
          · exact absurd rfl hj
          · exact ⟨hr_ge, hr_lt.le⟩
          · exact abs_le.mp hγ
        have hα_q : |q 0| ≤ R_tube / 16 := hα
        have hβ_q : |q 1| ≤ 3 / 16 := hβ
        have hr_ge_q : 1 + 2 * ε_min ≤ q 2 := hr_ge
        have hr_lt_q : q 2 < 1 + 3 * ρ₀ / 4 := hr_lt
        have hγ_q : |q 3| ≤ 3 / 16 := hγ
        have hβ_ge_q : 85 / 1024 ≤ |q 1| := hβ_ge
        rcases le_or_gt 0 (q 1) with hpos | hneg
        · have hq1_ge : 85 / 1024 ≤ q 1 := by rwa [abs_of_nonneg hpos] at hβ_ge_q
          let q_lo : Euc4 := WithLp.toLp 2 ![q 0, 85 / 1024, q 2, q 3]
          have hlo_oth : ∀ j ≠ (1 : Fin 4), q_lo j = q j := fun j hj => by fin_cases j <;> simp [q_lo] at hj ⊢
          have hlo_a1 : ∀ j ≠ (1 : Fin 4), q_lo j ∈ Set.Icc (a₁p j) (b₁p j) := fun j hj => by rw [hlo_oth j hj]; exact hoth_p j hj
          have hloW : q_lo ∈ W_pol := hbox_p fun i => by
            fin_cases i
            · exact ⟨by dsimp [q_lo, a₀p]; linarith only [(abs_le.mp hα_q).1, hR0], by dsimp [q_lo, b₀p]; linarith only [(abs_le.mp hα_q).2, hR0]⟩
            · exact ⟨by dsimp [q_lo, a₀p]; norm_num, by dsimp [q_lo, b₀p]; linarith only [hR1024, hpi3]⟩
            · exact ⟨by dsimp [q_lo, a₀p]; linarith only [hr_ge_q, hε0], by dsimp [q_lo, b₀p]; linarith only [hr_lt_q, hρ0]⟩
            · exact ⟨by dsimp [q_lo, a₀p]; linarith only [(abs_le.mp hγ_q).1], by dsimp [q_lo, b₀p]; linarith only [(abs_le.mp hγ_q).2]⟩
          obtain ⟨q_lo', hqlo'W, hlo'Eq, -, hlo'1⟩ := hgp_core q_lo hlo_a1 ⟨le_rfl, le_rfl⟩
          have hmono := hgp_mono q_lo hloW q hqW hlo_oth (by simpa [q_lo] using hq1_ge)
          rw [hlo'Eq, hEq1, hleft_pol _ hqlo'W, hleft_pol _ hq1W, hlo'1] at hmono
          have hq1_ge_pi : Real.pi - R_tube / 12 ≤ q1 1 := by
            have : q_lo 1 = 85 / 1024 := rfl
            rw [this] at hmono; linarith only [hmono]
          have hq1_oo' := hq1_oo ⟨by dsimp [a₀p]; linarith only [hq1_ge], by dsimp [b₀p]; linarith only [(abs_le.mp hβ_q).2, hR1024, hpi3]⟩
          have hgm_id : g_neg (F_pol q1) = F_pol q1 := hgm_out (F_pol q1) fun ⟨z, hz, hzEq⟩ => by
            have hzW : z ∈ W_pol := hbox_m fun i => Set.Ioo_subset_Icc_self (hz i)
            have hzq : z = q1 := by have := congrArg inv_pol hzEq; rwa [hleft_pol z hzW, hleft_pol q1 hq1W] at this
            have := (hz 1).2; rw [hzq] at this; dsimp [b₀m] at this; linarith only [hq1_ge_pi, this, hR1024, hpi3]
          have hq21 : q2 = q1 := by
            have := congrArg inv_pol (hEq2.symm.trans hgm_id); rwa [hleft_pol q2 hq2W, hleft_pol q1 hq1W] at this
          rw [hq21, abs_of_pos (by linarith only [hq1_ge_pi, hR1024, hpi3])]
          exact ⟨hq1_ge_pi, hq1_oo'.2⟩
        · have hq1_le : q 1 ≤ -(85 / 1024) := by rw [abs_of_neg hneg] at hβ_ge_q; linarith only [hβ_ge_q]
          have hgp_id : g_pos (F_pol q) = F_pol q := hgp_out (F_pol q) fun ⟨z, hz, hzEq⟩ => by
            have hzW : z ∈ W_pol := hbox_p fun i => Set.Ioo_subset_Icc_self (hz i)
            have hzq : z = q := by have := congrArg inv_pol hzEq; rwa [hleft_pol z hzW, hleft_pol q hqW] at this
            have := (hz 1).1; rw [hzq] at this; dsimp [a₀p] at this; linarith only [hq1_le, this]
          have hq1q : q1 = q := by
            have := congrArg inv_pol (hEq1.symm.trans hgp_id); rwa [hleft_pol q1 hq1W, hleft_pol q hqW] at this
          let q_hi : Euc4 := WithLp.toLp 2 ![q 0, -(85 / 1024), q 2, q 3]
          have hhi_oth : ∀ j ≠ (1 : Fin 4), q1 j = q_hi j := fun j hj => by rw [hq1q]; fin_cases j <;> simp [q_hi] at hj ⊢
          have hhi_a1 : ∀ j ≠ (1 : Fin 4), q_hi j ∈ Set.Icc (a₁m j) (b₁m j) := fun j hj => by
            rw [← hhi_oth j hj, hq1q]; exact hoth_m j hj
          have hhiW : q_hi ∈ W_pol := hbox_m fun i => by
            fin_cases i
            · exact ⟨by dsimp [q_hi, a₀m]; linarith only [(abs_le.mp hα_q).1, hR0], by dsimp [q_hi, b₀m]; linarith only [(abs_le.mp hα_q).2, hR0]⟩
            · exact ⟨by dsimp [q_hi, a₀m]; linarith only [hR1024, hpi3], by dsimp [q_hi, b₀m]; norm_num⟩
            · exact ⟨by dsimp [q_hi, a₀m]; linarith only [hr_ge_q, hε0], by dsimp [q_hi, b₀m]; linarith only [hr_lt_q, hρ0]⟩
            · exact ⟨by dsimp [q_hi, a₀m]; linarith only [(abs_le.mp hγ_q).1], by dsimp [q_hi, b₀m]; linarith only [(abs_le.mp hγ_q).2]⟩
          obtain ⟨q_hi', hqhi'W, hhi'Eq, -, hhi'1⟩ := hgm_core q_hi hhi_a1 ⟨le_rfl, le_rfl⟩
          have hmono := hgm_mono q1 hq1W q_hi hhiW hhi_oth (by rw [hq1q]; simpa [q_hi] using hq1_le)
          rw [hEq2, hhi'Eq, hleft_pol _ hq2W, hleft_pol _ hqhi'W, hhi'1] at hmono
          have hq2_le_pi : q2 1 ≤ -(Real.pi - R_tube / 12) := by
            have : q_hi 1 = -(85 / 1024) := rfl
            rw [this] at hmono; linarith only [hmono]
          have hq2_oo' := hq2_oo (by rw [hq1q]; exact ⟨by dsimp [a₀m]; linarith only [(abs_le.mp hβ_q).1, hR1024, hpi3], by dsimp [b₀m]; linarith only [hq1_le]⟩)
          rw [abs_of_neg (by linarith only [hq2_le_pi, hR1024, hpi3])]
          exact ⟨by linarith only [hq2_le_pi], by dsimp [a₀m] at hq2_oo'; linarith only [hq2_oo'.1]⟩
      have hφ3_0 : (torusThickInvPhi w3) 0 < 1 := by rw [hφ3]; exact hm2.1.2.2.1
      have hβ3_eq : torusUnitAngle (torusThickInvPhi w3) = q2 1 := by rw [hφ3]; exact congrArg (fun z : Euc4 => z 1) hm2.2
      refine ⟨fun hinv => ?_, hφ3_0, by rw [hβ3_eq]; linarith only [hβ2_range.1, hR1024, hpi3]⟩
      -- If `‖v(w3)‖ ≤ 1`, violates Clause 3 (`torusLocalChart4D` hole); if `1 < ‖v(w3)‖`, violates Clause 6!
      by_cases hvn1 : ‖torusThickInvV w3‖ ≤ 1
      · apply hinv.2.2.1
        let y_ang : ℝ := if 0 ≤ q2 1 then q2 1 - Real.pi else q2 1 + Real.pi
        have hy_abs : |y_ang| ≤ R_tube / 12 := by
          dsimp only [y_ang]; split_ifs with hp
          · rw [abs_of_nonpos (by rw [abs_of_nonneg hp] at hβ2_range; linarith only [hβ2_range.2, hR0])]
            rw [abs_of_nonneg hp] at hβ2_range; linarith only [hβ2_range.1]
          · push Not at hp
            rw [abs_of_nonneg (by rw [abs_of_neg hp] at hβ2_range; linarith only [hβ2_range.2, hR0])]
            rw [abs_of_neg hp] at hβ2_range; linarith only [hβ2_range.1]
        let qloc : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![q 0, y_ang], torusThickInvV w3)
        refine ⟨qloc, ⟨?_, by simpa [qloc, euc4ToEuc2Prod_euc2ProdToEuc4] using hvn1⟩, ?_⟩
        · have hsq : ‖(euc4ToEuc2Prod qloc).1‖ ^ 2 ≤ (R_tube / 3) ^ 2 := by
            rw [show (euc4ToEuc2Prod qloc).1 = WithLp.toLp 2 ![q 0, y_ang] by simp [qloc, euc4ToEuc2Prod_euc2ProdToEuc4]]
            rw [euc2_norm_sq_expand]; simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
            have h1 : (q 0) ^ 2 ≤ (R_tube / 16) ^ 2 := by
              have hα_q : |q 0| ≤ R_tube / 16 := hα
              rw [← sq_abs]; nlinarith only [hα_q, abs_nonneg (q 0)]
            have h2 : y_ang ^ 2 ≤ (R_tube / 12) ^ 2 := by rw [← sq_abs]; nlinarith only [hy_abs, abs_nonneg y_ang]
            nlinarith only [h1, h2, hR0]
          nlinarith only [hsq, norm_nonneg (euc4ToEuc2Prod qloc).1, hR0]
        · unfold torusLocalChart4D
          rw [show (euc4ToEuc2Prod qloc).1 = WithLp.toLp 2 ![q 0, y_ang] by simp [qloc, euc4ToEuc2Prod_euc2ProdToEuc4],
            show (euc4ToEuc2Prod qloc).2 = torusThickInvV w3 by simp [qloc, euc4ToEuc2Prod_euc2ProdToEuc4]]
          have hθ_eq : rotAngle2D (q 0) torusAntiE0 = torusThickInvTheta w3 := by
            have h1 : 0 < ‖(euc4ToEuc2Prod w).1‖ := by linarith only [hwI.1.1]
            have hθn : ‖torusThickInvTheta w‖ = 1 := by
              unfold torusThickInvTheta; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1, inv_mul_cancel₀ h1.ne']
            rw [hθ3_eq]; exact rotAngle2D_torusUnitAngle hθn hwI.2.1
          have hφ_eq : rotAngle2D y_ang torusBaseE0 = torusThickInvPhi w3 := by
            have h1 : 0 < ‖(euc4ToEuc2Prod w2).2‖ := by linarith only [hm2.1.1.2.2.1]
            have hφn2 : ‖torusThickInvPhi w2‖ = 1 := by
              unfold torusThickInvPhi; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1, inv_mul_cancel₀ h1.ne']
            rw [hφ3, ← rotAngle2D_torusUnitAngle hφn2 hm2.1.2.2.1,
              show torusUnitAngle (torusThickInvPhi w2) = q2 1 from congrArg (fun z : Euc4 => z 1) hm2.2]
            ext i; dsimp only [y_ang]; split_ifs
            · fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0, Real.cos_sub_pi, Real.sin_sub_pi]
            · fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0, Real.cos_add_pi, Real.sin_add_pi]
          simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [hθ_eq, hφ_eq, torusThickMap_torusThickInv (hW_dom hw3W)]
      · push Not at hvn1
        -- `1 < ‖v(w3)‖ ≤ 3/2`, `|v₁| < 1/24` ⇒ `v₀(w3) > 3/4` (since `v₀(w3) ≤ v₀(w2)`)? Wait: check `v₀(w3) ≥ 3/4` or `v₀(w3) ≤ -3/4`!
        have hv1_sq : ((torusThickInvV w3) 1) ^ 2 ≤ (1 / 24 : ℝ) ^ 2 := by
          rw [hv1_3_eq, ← sq_abs]; nlinarith only [hv1_lt, abs_nonneg ((torusThickInvV w) 1)]
        have hv0_sq : (3 / 4 : ℝ) ^ 2 < ((torusThickInvV w3) 0) ^ 2 := by
          have := euc2_norm_sq_expand (torusThickInvV w3)
          nlinarith only [hvn1, this, hv1_sq]
        rcases le_or_gt 0 ((torusThickInvV w3) 0) with hnn | hneg
        · have hv0_ge : 3 / 4 ≤ (torusThickInvV w3) 0 := by nlinarith only [hv0_sq, hnn]
          have h6 := hinv.2.2.2.2.2 ⟨hvn3_32, by linarith only [hθ_bds.1], hv0_ge⟩
          have hφ_pos : 0 < (torusThickInvPhi w3) 0 := by
            have h1 : 0 < ‖(euc4ToEuc2Prod w2).2‖ := by linarith only [hm2.1.1.2.2.1]
            have hφn2 : ‖torusThickInvPhi w2‖ = 1 := by
              unfold torusThickInvPhi; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1, inv_mul_cancel₀ h1.ne']
            rw [hφ3, ← rotAngle2D_torusUnitAngle hφn2 hm2.1.2.2.1,
              show torusUnitAngle (torusThickInvPhi w2) = q2 1 from congrArg (fun z : Euc4 => z 1) hm2.2]
            change 0 < Real.cos (q2 1) * (-1) - Real.sin (q2 1) * 0
            have hcos_neg : Real.cos (q2 1) < 0 := by
              rcases le_or_gt 0 (q2 1) with hp | hn
              · rw [abs_of_nonneg hp] at hβ2_range
                exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith only [hβ2_range.1, hR1024, hpi3])
                  (by linarith only [hβ2_range.2, hR0, hpi3])
              · rw [abs_of_neg hn] at hβ2_range; rw [← Real.cos_neg]
                exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith only [hβ2_range.1, hR1024, hpi3])
                  (by linarith only [hβ2_range.2, hR0, hpi3])
            linarith only [hcos_neg]
          linarith only [h6, hφ_pos]
        · have hv0_le : (torusThickInvV w3) 0 < -(5 / 8 : ℝ) := by nlinarith only [hv0_sq, hneg]
          have h4 := hinv.2.2.2.1 ⟨hvn3_32, hθ_bds.2, by linarith only [hθ_bds.1]⟩
          linarith only [hv0_le, h4]
    · -- Subcase 3c: `|v₁| < 1/24 ∧ ‖v‖ ≤ 1 + ρ₀/2` → `Φ_drop` drops `v₀` rigidly to `[-7/8, -41/64]` → Clause 4!
      intro hv1_lt hvn_le
      have hv0_pos : 0 ≤ (torusThickInvV w) 0 := by have := hwI.2.2.2.2.2; linarith only [this]
      have hvn_sq : ‖torusThickInvV w‖ = √(((torusThickInvV w) 0) ^ 2 + ((torusThickInvV w) 1) ^ 2) := by
        rw [← euc2_norm_sq_expand, Real.sqrt_sq (norm_nonneg _)]
      have hub := sheared_u_bounds_pos hρ0 hρ16 hv0_pos hv1_lt.le
        (by rw [← hvn_sq]; linarith only [hr_ge, hε0]) (by rw [← hvn_sq]; exact hvn_le)
      have hα2 : torusUnitAngle (torusThickInvTheta w2) ∈ Set.Icc (a₁d 0) (b₁d 0) := by
        rw [hθ2]; exact abs_le.mp hα
      have hu2 : (torusThickInvV w2) 0 - 1 * (√(R ^ 2 - ((torusThickInvV w2) 1) ^ 2) - 1) ∈ Set.Icc (15 / 16) (1 - ρ₀ / 6) := by
        rw [hv2]; exact ⟨by linarith only [hub.1], by linarith only [hub.2]⟩
      have hv1_2 : (torusThickInvV w2) 1 ∈ Set.Icc (a₁d 2) (b₁d 2) := by
        rw [hv2]; exact abs_le.mp hv1_lt.le
      obtain ⟨w3', hw3'W, hEq3', -, -, hv1_3', hv0_3'⟩ := hdrop_core w2 hq2W.2 hm2.1.2.1 hα2 hu2 hv1_2
      have hw3_eq : w3 = w3' := by
        have := congrArg inv (hEq3.symm.trans hEq3'); rwa [hleft w3 hw3W, hleft w3' hw3'W] at this
      rw [hw3_eq] at hθ_bds hvn3_32 hv1_3_eq ⊢
      have hv0_eq : (torusThickInvV w3') 0 = (torusThickInvV w) 0 - 27 / 16 := by
        rw [hv0_3', hv2]; ring
      have hv0_le : (torusThickInvV w3') 0 < -(5 / 8 : ℝ) := by
        have h0n := PiLp.norm_apply_le (torusThickInvV w) (0 : Fin 2)
        rw [Real.norm_eq_abs] at h0n
        have hv0_w_le : (torusThickInvV w) 0 ≤ 1 + ρ₀ / 2 := (abs_le.mp (h0n.trans hvn_le)).2
        linarith only [hv0_eq, hv0_w_le, hρ16]
      have hv0_ge : -(7 / 8 : ℝ) < (torusThickInvV w3') 0 := by
        have hv1_sq : ((torusThickInvV w) 1) ^ 2 ≤ (1 / 24 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [hv1_lt, abs_nonneg ((torusThickInvV w) 1)]
        have hv0_w_ge : 15 / 16 ≤ (torusThickInvV w) 0 := by
          have := euc2_norm_sq_expand (torusThickInvV w)
          nlinarith only [hr_ge, hε0, this, hv1_sq, hv0_pos]
        linarith only [hv0_eq, hv0_w_ge]
      have hvn_lt1 : ‖torusThickInvV w3'‖ < 1 := by
        have hsq : ‖torusThickInvV w3'‖ ^ 2 < 1 := by
          rw [euc2_norm_sq_expand, hv1_3_eq]
          have hv1_sq : ((torusThickInvV w) 1) ^ 2 ≤ (1 / 24 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [hv1_lt, abs_nonneg ((torusThickInvV w) 1)]
          nlinarith only [hv0_le, hv0_ge, hv1_sq]
        nlinarith only [hsq, norm_nonneg (torusThickInvV w3')]
      exact ⟨fun hinv => by linarith only [hv0_le, hinv.2.2.2.1 ⟨hvn3_32, hθ_bds.2, by linarith only [hθ_bds.1]⟩], hvn_lt1⟩

set_option maxHeartbeats 1200000 in
/-- **3-Step `C_B` Band Push-Off Diffeomorphism (`pushOff_CB_band_diffeo`)**:
Exact symmetric mirror of `pushOff_CA_band_diffeo` for `C_B` (`s = -1`, `usePhi = true`):
- `g_+`, `g_-` in `torusPolarAngleChart4D (-1)` push `|α| ≥ 85/1024` into `[2, 5/2)` (where `θ₀ > 0 > -1/2`,
  violating the B-wall bound from `symmetricContractSurfaceStage` for ALL `v₀`!),
- `Φ_lift` (`exists_torusV0Shift_diffeo`, uniform over ALL `θ ∈ S¹` with exact spherical cutoff `‖v‖ = 1 + 3*ρ₀/4`)
  lifts `v₀ ∈ [-1 - ρ₀/2, -15/16]` rigidly to `[-1/16, 1/8]` (`v₀' > -1/6`, `‖v'‖ < 1`), violating Clause 5! -/
theorem pushOff_CB_band_diffeo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {W_tor : Set Euc4} {F : Euc4 → M} {inv : M → Euc4}
    (hW_open : IsOpen W_tor) (hW_dom : W_tor ⊆ torusThickOpenDom) (hFW_open : IsOpen (F '' W_tor))
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W_tor)
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W_tor))
    (hleft : ∀ z ∈ W_tor, inv (F z) = z)
    (hright : ∀ y ∈ F '' W_tor, F (inv y) = y)
    {R_tube ρ₀ ε_min : ℝ} (hR0 : 0 < R_tube) (hR1024 : R_tube ≤ 1 / 1024)
    (hρ0 : 0 < ρ₀) (hρ16 : ρ₀ ≤ 1 / 16) (hε0 : 0 < ε_min) (hε_le : ε_min ≤ ρ₀ / 8)
    (hW_cover : ∀ (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → φ 0 < 1 →
      |torusUnitAngle φ| ≤ 1 / 4 → ‖v‖ ≤ 1 + ρ₀ → torusThickMap θ φ v ∈ W_tor) :
    ∃ Φ : SmoothDiffeo4D M,
      (∀ x : M, x ∉ F '' {w : Euc4 | w ∈ W_tor ∧ (torusThickInvPhi w) 0 < 1 ∧
          |torusUnitAngle (torusThickInvPhi w)| < 1 / 128 ∧ ‖torusThickInvV w‖ < 1 + ρ₀} → Φ x = x) ∧
      (∀ w ∈ W_tor, ∃ w' ∈ W_tor, Φ (F w) = F w') ∧
      (∀ w ∈ W_tor, w ∈ torusPolarAngleImg (-1) →
        |torusUnitAngle (torusThickInvPhi w)| ≤ 1 / 512 →
        |torusUnitAngle (torusThickInvTheta w)| ≤ 3 / 16 →
        |Real.arctan ((torusThickInvV w) 1 / (torusThickInvV w) 0)| ≤ 3 / 16 →
        1 + 3 * ρ₀ / 4 ≤ ‖torusThickInvV w‖ → ‖torusThickInvV w‖ < 1 + ρ₀ →
        ∃ w' ∈ W_tor, Φ (F w) = F w' ∧
          ‖torusThickInvV w'‖ = ‖torusThickInvV w‖ ∧
          (torusThickInvV w') 0 < 0 ∧
          (torusThickInvV w') 1 = (torusThickInvV w) 1 ∧
          (torusThickInvTheta w') 0 < 1 ∧
          |torusUnitAngle (torusThickInvTheta w)| ≤ |torusUnitAngle (torusThickInvTheta w')|) ∧
      (∀ w ∈ W_tor, w ∈ torusPolarAngleImg (-1) →
        |torusUnitAngle (torusThickInvPhi w)| ≤ 1 / 512 →
        |torusUnitAngle (torusThickInvTheta w)| ≤ 3 / 16 →
        |Real.arctan ((torusThickInvV w) 1 / (torusThickInvV w) 0)| ≤ 3 / 16 →
        1 + 2 * ε_min ≤ ‖torusThickInvV w‖ → ‖torusThickInvV w‖ < 1 + 3 * ρ₀ / 4 →
        ∃ w' ∈ W_tor, Φ (F w) = F w' ∧
          ‖torusThickInvV w'‖ < 1 + 3 * ρ₀ / 4 ∧
          (torusThickInvV w') 0 < 5 / 16 ∧
          torusThickInvPhi w' = torusThickInvPhi w ∧
          (torusThickInvV w') 1 = (torusThickInvV w) 1 ∧
          ((1 / 24 : ℝ) ≤ |(torusThickInvV w) 1| → ¬ SymTorusInvariant R_tube w' ∧ (1 / 24 : ℝ) ≤ |(torusThickInvV w') 1|) ∧
          (|(torusThickInvV w) 1| < 1 / 24 → 85 / 1024 ≤ |torusUnitAngle (torusThickInvTheta w)| →
            ¬ (‖torusThickInvV w'‖ ≤ 3 / 2 → (torusThickInvPhi w') 0 ≤ -(15 / 16 : ℝ) →
                |(torusThickInvPhi w') 1| ≤ 1 / 64 → (torusThickInvTheta w') 0 < -(1 / 2 : ℝ)) ∧
              (torusThickInvTheta w') 0 < 1 ∧ 2 ≤ |torusUnitAngle (torusThickInvTheta w')|) ∧
          (|(torusThickInvV w) 1| < 1 / 24 → ‖torusThickInvV w‖ ≤ 1 + ρ₀ / 2 →
            ¬ SymTorusInvariant R_tube w' ∧ ‖torusThickInvV w'‖ < 1)) := by
  classical
  let W_pol : Set Euc4 := torusPolarAngleDom ∩ torusPolarAngleChart4D (-1) ⁻¹' W_tor
  have hWpol_open : IsOpen W_pol :=
    isOpen_torusPolarAngleDom.inter (hW_open.preimage (contDiff_torusPolarAngleChart4D (-1)).continuous)
  let F_pol : Euc4 → M := F ∘ torusPolarAngleChart4D (-1)
  let inv_pol : M → Euc4 := torusPolarAngleChartInv4D ∘ inv
  have hFpol_img : F_pol '' W_pol = F '' (W_tor ∩ torusPolarAngleImg (-1)) := by
    ext y; constructor
    · rintro ⟨q, ⟨hqD, hqW⟩, rfl⟩
      exact ⟨torusPolarAngleChart4D (-1) q, ⟨hqW, (torusPolarAngleChart4D_maps (Or.inr rfl) hqD).1⟩, rfl⟩
    · rintro ⟨w, ⟨hwW, hwI⟩, rfl⟩
      have hr := torusPolarAngleChart4D_rightInv (Or.inr rfl) hwI
      exact ⟨torusPolarAngleChartInv4D w, ⟨hr.1, by change torusPolarAngleChart4D (-1) _ ∈ W_tor; rw [hr.2]; exact hwW⟩,
        by change F (torusPolarAngleChart4D (-1) _) = F w; rw [hr.2]⟩
  have hFpol_open : IsOpen (F_pol '' W_pol) := by
    rw [hFpol_img]
    have hEq : F '' (W_tor ∩ torusPolarAngleImg (-1)) = F '' W_tor ∩ inv ⁻¹' torusPolarAngleImg (-1) := by
      ext y; constructor
      · rintro ⟨w, ⟨hwW, hwI⟩, rfl⟩
        refine ⟨⟨w, hwW, rfl⟩, ?_⟩
        change inv (F w) ∈ torusPolarAngleImg (-1); rw [hleft w hwW]; exact hwI
      · rintro ⟨hyW, hyI⟩; exact ⟨inv y, ⟨by rcases hyW with ⟨w, hw, rfl⟩; rwa [hleft w hw], hyI⟩, hright y hyW⟩
    rw [hEq]
    exact hinv_cd.continuousOn.isOpen_inter_preimage hFW_open (isOpen_torusPolarAngleImg (-1))
  have hFpol_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_pol W_pol :=
    hF_cd.comp (contDiff_torusPolarAngleChart4D (-1)).contMDiff.contMDiffOn fun _ hq => hq.2
  have hinv_pol_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_pol (F_pol '' W_pol) := by
    have hsub : F_pol '' W_pol ⊆ F '' W_tor := by rw [hFpol_img]; exact image_mono inter_subset_left
    exact (contDiffOn_torusPolarAngleChartInv4D (-1)).contMDiffOn.comp (hinv_cd.mono hsub) fun y hy => by
      rw [hFpol_img] at hy; rcases hy with ⟨w, ⟨hwW, hwI⟩, rfl⟩
      change inv (F w) ∈ torusPolarAngleImg (-1); rwa [hleft w hwW]
  have hleft_pol : ∀ q ∈ W_pol, inv_pol (F_pol q) = q := fun q hq => by
    change torusPolarAngleChartInv4D (inv (F (torusPolarAngleChart4D (-1) q))) = q
    rw [hleft _ hq.2, (torusPolarAngleChart4D_maps (Or.inr rfl) hq.1).2]
  have hright_pol : ∀ y ∈ F_pol '' W_pol, F_pol (inv_pol y) = y := fun y hy => by
    rw [hFpol_img] at hy; rcases hy with ⟨w, ⟨hwW, hwI⟩, rfl⟩
    change F (torusPolarAngleChart4D (-1) (torusPolarAngleChartInv4D (inv (F w)))) = F w
    rw [hleft w hwW, (torusPolarAngleChart4D_rightInv (Or.inr rfl) hwI).2]
  have hpi3 : (31 / 10 : ℝ) < Real.pi := by linarith only [Real.pi_gt_d2]
  have hpol_box_sub : ∀ (a₀ b₀ : Fin 4 → ℝ),
      -(5 / 2 : ℝ) ≤ a₀ 0 → b₀ 0 ≤ 5 / 2 →
      -1 / 4 ≤ a₀ 1 → b₀ 1 ≤ 1 / 4 →
      1 / 2 ≤ a₀ 2 → b₀ 2 ≤ 1 + ρ₀ →
      -1 / 4 ≤ a₀ 3 → b₀ 3 ≤ 1 / 4 →
      {q : Euc4 | ∀ i : Fin 4, q i ∈ Set.Icc (a₀ i) (b₀ i)} ⊆ W_pol := fun a₀ b₀ h0l h0u h1l h1u h2l h2u h3l h3u q hq => by
    have hq0 : |q 0| < Real.pi := abs_lt.mpr ⟨by linarith only [h0l, (hq 0).1, hpi3], by linarith only [h0u, (hq 0).2, hpi3]⟩
    have hq1 : |q 1| ≤ 1 / 4 := abs_le.mpr ⟨by linarith only [h1l, (hq 1).1], by linarith only [h1u, (hq 1).2]⟩
    have hq2l : 1 / 4 < q 2 := by linarith only [h2l, (hq 2).1]
    have hq2u : q 2 < 2 := by linarith only [h2u, (hq 2).2, hρ16]
    have hq3 : |q 3| < Real.pi / 2 := by
      have : |q 3| ≤ 1 / 4 := abs_le.mpr ⟨by linarith only [h3l, (hq 3).1], by linarith only [h3u, (hq 3).2]⟩
      linarith only [this, hpi3]
    have hqD : q ∈ torusPolarAngleDom := ⟨hq0, by linarith only [hq1, hpi3], hq2l, hq2u, hq3⟩
    refine ⟨hqD, ?_⟩
    have hθn : ‖rotAngle2D (q 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D]; have h : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [h, norm_nonneg torusAntiE0]
    have hφn : ‖rotAngle2D (q 1) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D]; have h : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [h, norm_nonneg torusAntiE0]
    have hφ0 : (rotAngle2D (q 1) torusAntiE0) 0 < 1 := by
      have := (rotAngle2D_anti_bounds hq1).1; linarith only [this]
    have hvn : ‖(WithLp.toLp 2 ![-1 * q 2 * Real.cos (q 3), -1 * q 2 * Real.sin (q 3)] : Euc2)‖ = q 2 := by
      have hsq : ‖(WithLp.toLp 2 ![-1 * q 2 * Real.cos (q 3), -1 * q 2 * Real.sin (q 3)] : Euc2)‖ ^ 2 = q 2 ^ 2 := by
        rw [euc2_norm_sq_expand]; simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith only [Real.cos_sq_add_sin_sq (q 3)]
      nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![-1 * q 2 * Real.cos (q 3), -1 * q 2 * Real.sin (q 3)] : Euc2), hq2l]
    exact hW_cover _ _ _ hθn hφn hφ0 (by rw [torusUnitAngle_rotAngle2D hqD.2.1]; exact hq1) (by rw [hvn]; exact (hq 2).2.trans h2u)
  let a₀p : Fin 4 → ℝ := ![81 / 1024, -(1 / 128), 1 + ε_min, -(1 / 4)]
  let a₁p : Fin 4 → ℝ := ![85 / 1024, -(1 / 256), 1 + 2 * ε_min, -(3 / 16)]
  let b₁p : Fin 4 → ℝ := ![2, 1 / 256, 1 + 3 * ρ₀ / 4, 3 / 16]
  let b₀p : Fin 4 → ℝ := ![5 / 2, 1 / 128, 1 + ρ₀, 1 / 4]
  have hbox_p : {q : Euc4 | ∀ i : Fin 4, q i ∈ Set.Icc (a₀p i) (b₀p i)} ⊆ W_pol :=
    hpol_box_sub a₀p b₀p
      (by dsimp [a₀p]; norm_num) (by dsimp [b₀p]; norm_num)
      (by dsimp [a₀p]; norm_num) (by dsimp [b₀p]; norm_num)
      (by dsimp [a₀p]; linarith only [hε0]) (by dsimp [b₀p]; exact le_rfl)
      (by dsimp [a₀p]; norm_num) (by dsimp [b₀p]; norm_num)
  obtain ⟨g_pos, hgp_out, hgp_pres, hgp_mono, hgp_core⟩ := exists_openEmb_plateauShift4D
    hWpol_open hFpol_open hFpol_cd hinv_pol_cd hleft_pol hright_pol
    (0 : Fin 4) a₀p a₁p b₁p b₀p
    (fun i => by fin_cases i <;> dsimp [a₀p, a₁p] <;> linarith only [hε0])
    (fun i => by fin_cases i <;> dsimp [a₁p, b₁p] <;> linarith only [hε0, hε_le, hρ0])
    (fun i => by fin_cases i <;> dsimp [b₁p, b₀p] <;> linarith only [hρ0])
    hbox_p
    (lo := 85 / 1024) (hi := 85 / 1024) (Δ := 2 - 85 / 1024)
    (by dsimp [a₁p]; norm_num) (by dsimp [b₁p]; norm_num)
    (by dsimp [a₁p]; norm_num) (by dsimp [b₁p]; norm_num)
  let a₀m : Fin 4 → ℝ := ![-(5 / 2), -(1 / 128), 1 + ε_min, -(1 / 4)]
  let a₁m : Fin 4 → ℝ := ![-2, -(1 / 256), 1 + 2 * ε_min, -(3 / 16)]
  let b₁m : Fin 4 → ℝ := ![-(85 / 1024), 1 / 256, 1 + 3 * ρ₀ / 4, 3 / 16]
  let b₀m : Fin 4 → ℝ := ![-(81 / 1024), 1 / 128, 1 + ρ₀, 1 / 4]
  have hbox_m : {q : Euc4 | ∀ i : Fin 4, q i ∈ Set.Icc (a₀m i) (b₀m i)} ⊆ W_pol :=
    hpol_box_sub a₀m b₀m
      (by dsimp [a₀m]; norm_num) (by dsimp [b₀m]; norm_num)
      (by dsimp [a₀m]; norm_num) (by dsimp [b₀m]; norm_num)
      (by dsimp [a₀m]; linarith only [hε0]) (by dsimp [b₀m]; exact le_rfl)
      (by dsimp [a₀m]; norm_num) (by dsimp [b₀m]; norm_num)
  obtain ⟨g_neg, hgm_out, hgm_pres, hgm_mono, hgm_core⟩ := exists_openEmb_plateauShift4D
    hWpol_open hFpol_open hFpol_cd hinv_pol_cd hleft_pol hright_pol
    (0 : Fin 4) a₀m a₁m b₁m b₀m
    (fun i => by fin_cases i <;> dsimp [a₀m, a₁m] <;> linarith only [hε0])
    (fun i => by fin_cases i <;> dsimp [a₁m, b₁m] <;> linarith only [hε0, hε_le, hρ0])
    (fun i => by fin_cases i <;> dsimp [b₁m, b₀m] <;> linarith only [hρ0])
    hbox_m
    (lo := -(85 / 1024)) (hi := -(85 / 1024)) (Δ := -2 - (-(85 / 1024)))
    (by dsimp [a₁m]; norm_num) (by dsimp [b₁m]; norm_num)
    (by dsimp [a₁m]; norm_num) (by dsimp [b₁m]; norm_num)
  let R : ℝ := 1 + 3 * ρ₀ / 4
  let a₀d : Fin 3 → ℝ := ![-(1 / 256), -1, -(1 / 16)]
  let a₁d : Fin 3 → ℝ := ![-(1 / 512), -1 + ρ₀ / 6, -(1 / 24)]
  let b₁d : Fin 3 → ℝ := ![1 / 512, 1 / 8, 1 / 24]
  let b₀d : Fin 3 → ℝ := ![1 / 256, 1 / 4, 1 / 16]
  have hsupp_d : ∀ (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → φ 0 < 1 →
      torusUnitAngle φ ∈ Set.Icc (a₀d 0) (b₀d 0) →
      v 0 - (-1) * (√(R ^ 2 - (v 1) ^ 2) - 1) ∈ Set.Icc (a₀d 1) (b₀d 1) →
      v 1 ∈ Set.Icc (a₀d 2) (b₀d 2) → torusThickMap θ φ v ∈ W_tor := fun θ φ v hθn hφn hφ0 hang hu hv1 => by
    have ha4 : |torusUnitAngle φ| ≤ 1 / 4 := abs_le.mpr
      ⟨by dsimp [a₀d] at hang; linarith only [hang.1], by dsimp [b₀d] at hang; linarith only [hang.2]⟩
    have hv1_abs : |v 1| ≤ 1 / 16 := abs_le.mpr ⟨hv1.1, hv1.2⟩
    have hv1_sq : (v 1) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [hv1_abs, abs_nonneg (v 1)]
    have hRv1_nn : 0 ≤ R ^ 2 - (v 1) ^ 2 := by dsimp only [R]; nlinarith only [hρ0, hv1_sq]
    have hrt_ge1 : 1 - 1 / 16 ≤ √(R ^ 2 - (v 1) ^ 2) := by
      rw [Real.le_sqrt (by norm_num) hRv1_nn]; dsimp only [R]; nlinarith only [hρ0, hv1_sq]
    have hv0_lo : -√(R ^ 2 - (v 1) ^ 2) ≤ v 0 := by dsimp [a₀d] at hu; linarith only [hu.1]
    have hv0_hi : v 0 ≤ 5 / 16 := by dsimp [b₀d] at hu; linarith only [hu.2, hrt_ge1]
    have hvn_le : ‖v‖ ≤ 1 + ρ₀ := by
      have hsq : ‖v‖ ^ 2 ≤ (1 + ρ₀) ^ 2 := by
        rw [euc2_norm_sq_expand]
        rcases le_or_gt 0 (v 0) with hnn | hneg
        · nlinarith only [hnn, hv0_hi, hv1_sq, hρ0]
        · have := Real.sq_sqrt hRv1_nn
          have hv0_sq : (v 0) ^ 2 ≤ R ^ 2 - (v 1) ^ 2 := by nlinarith only [hneg, hv0_lo, this, Real.sqrt_nonneg (R ^ 2 - (v 1) ^ 2)]
          dsimp only [R] at hv0_sq; nlinarith only [hv0_sq, hρ0]
      nlinarith only [hsq, norm_nonneg v, hρ0]
    exact hW_cover θ φ v hθn hφn hφ0 ha4 hvn_le
  obtain ⟨Φ_lift, hlift_out, hlift_pres, hlift_core⟩ := exists_torusV0Shift_diffeo
    hW_open hW_dom hFW_open hF_cd hinv_cd hleft hright
    true (s := -1) (R := R) (Or.inr rfl) (by dsimp [R]; linarith only [hρ0]) (by dsimp [R]; linarith only [hρ16])
    a₀d a₁d b₁d b₀d
    (fun i => by fin_cases i <;> dsimp [a₀d, a₁d] <;> linarith only [hρ0])
    (fun i => by fin_cases i <;> dsimp [a₁d, b₁d] <;> linarith only [hρ16])
    (fun i => by fin_cases i <;> dsimp [b₁d, b₀d] <;> norm_num)
    (by dsimp [a₀d, b₀d]; norm_num)
    (by dsimp [a₀d, b₀d]; norm_num)
    (by dsimp [a₀d, b₀d]; norm_num)
    hsupp_d
    (lo := -1 + ρ₀ / 6) (hi := -(15 / 16)) (Δ := 15 / 16)
    (by dsimp [a₁d]; exact le_rfl) (by dsimp [b₁d]; norm_num)
    (by dsimp [a₁d]; linarith only [hρ0, hρ16]) (by dsimp [b₁d]; norm_num)
  let Φ : SmoothDiffeo4D M := (g_pos.trans g_neg).trans Φ_lift
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hgp_x : g_pos x = x := hgp_out x fun ⟨q, hq, hqEq⟩ => by
      have hqW : q ∈ W_pol := hbox_p fun i => Set.Ioo_subset_Icc_self (hq i)
      have hm := torusPolarAngleChart4D_maps (Or.inr rfl) hqW.1
      have hβ := congrArg (fun z : Euc4 => z 1) hm.2
      have hrv := congrArg (fun z : Euc4 => z 2) hm.2
      refine hx ⟨torusPolarAngleChart4D (-1) q, ⟨hqW.2, hm.1.2.2.1, ?_, ?_⟩, hqEq⟩
      · change torusUnitAngle (torusThickInvPhi (torusPolarAngleChart4D (-1) q)) = q 1 at hβ
        rw [hβ]; exact abs_lt.mpr (hq 1)
      · change ‖torusThickInvV (torusPolarAngleChart4D (-1) q)‖ = q 2 at hrv
        rw [hrv]; exact (hq 2).2
    have hgm_x : g_neg x = x := hgm_out x fun ⟨q, hq, hqEq⟩ => by
      have hqW : q ∈ W_pol := hbox_m fun i => Set.Ioo_subset_Icc_self (hq i)
      have hm := torusPolarAngleChart4D_maps (Or.inr rfl) hqW.1
      have hβ := congrArg (fun z : Euc4 => z 1) hm.2
      have hrv := congrArg (fun z : Euc4 => z 2) hm.2
      refine hx ⟨torusPolarAngleChart4D (-1) q, ⟨hqW.2, hm.1.2.2.1, ?_, ?_⟩, hqEq⟩
      · change torusUnitAngle (torusThickInvPhi (torusPolarAngleChart4D (-1) q)) = q 1 at hβ
        rw [hβ]; exact abs_lt.mpr (hq 1)
      · change ‖torusThickInvV (torusPolarAngleChart4D (-1) q)‖ = q 2 at hrv
        rw [hrv]; exact (hq 2).2
    have hl_x : Φ_lift x = x := hlift_out x fun ⟨w, ⟨hwW, hφ0, hang, hu, hv1⟩, hwEq⟩ => by
      have hv1_abs : |(torusThickInvV w) 1| < 1 / 16 := abs_lt.mpr hv1
      have hv1_sq : ((torusThickInvV w) 1) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [hv1_abs, abs_nonneg ((torusThickInvV w) 1)]
      have hRv1_nn : 0 ≤ R ^ 2 - ((torusThickInvV w) 1) ^ 2 := by dsimp only [R]; nlinarith only [hρ0, hv1_sq]
      have hrt_ge1 : 1 - 1 / 16 ≤ √(R ^ 2 - ((torusThickInvV w) 1) ^ 2) := by
        rw [Real.le_sqrt (by norm_num) hRv1_nn]; dsimp only [R]; nlinarith only [hρ0, hv1_sq]
      have hv0_lo : -√(R ^ 2 - ((torusThickInvV w) 1) ^ 2) < (torusThickInvV w) 0 := by dsimp [a₀d] at hu; linarith only [hu.1]
      have hv0_hi : (torusThickInvV w) 0 < 5 / 16 := by dsimp [b₀d] at hu; linarith only [hu.2, hrt_ge1]
      have hvn_lt : ‖torusThickInvV w‖ < 1 + ρ₀ := by
        have hsq : ‖torusThickInvV w‖ ^ 2 < (1 + ρ₀) ^ 2 := by
          rw [euc2_norm_sq_expand]
          rcases le_or_gt 0 ((torusThickInvV w) 0) with hnn | hneg
          · nlinarith only [hnn, hv0_hi, hv1_sq, hρ0]
          · have := Real.sq_sqrt hRv1_nn
            have h1 : ((torusThickInvV w) 0) ^ 2 < R ^ 2 - ((torusThickInvV w) 1) ^ 2 := by
              nlinarith only [hneg, hv0_lo, this, Real.sqrt_nonneg (R ^ 2 - ((torusThickInvV w) 1) ^ 2)]
            dsimp only [R] at h1; nlinarith only [h1, hρ0]
        nlinarith only [hsq, norm_nonneg (torusThickInvV w), hρ0]
      exact hx ⟨w, ⟨hwW, hφ0, abs_lt.mpr ⟨by dsimp [a₀d] at hang; linarith only [hang.1],
        by dsimp [b₀d] at hang; linarith only [hang.2]⟩, hvn_lt⟩, hwEq⟩
    change Φ_lift (g_neg (g_pos x)) = x; rw [hgp_x, hgm_x, hl_x]
  · intro w hwW
    have hstep1 : ∃ w1 ∈ W_tor, g_pos (F w) = F w1 := by
      by_cases hI : w ∈ torusPolarAngleImg (-1)
      · have hr := torusPolarAngleChart4D_rightInv (Or.inr rfl) hI
        have hqW : torusPolarAngleChartInv4D w ∈ W_pol := ⟨hr.1, by change torusPolarAngleChart4D (-1) _ ∈ W_tor; rw [hr.2]; exact hwW⟩
        obtain ⟨q1, hq1W, hEq1, -⟩ := hgp_pres _ hqW
        exact ⟨torusPolarAngleChart4D (-1) q1, hq1W.2, by rw [← hr.2]; exact hEq1⟩
      · refine ⟨w, hwW, hgp_out (F w) fun ⟨q, hq, hqEq⟩ => ?_⟩
        have hqW : q ∈ W_pol := hbox_p fun i => Set.Ioo_subset_Icc_self (hq i)
        have hweq : torusPolarAngleChart4D (-1) q = w := by
          have := congrArg inv hqEq; dsimp only [F_pol, Function.comp_apply] at this
          rwa [hleft _ hqW.2, hleft w hwW] at this
        exact hI (hweq ▸ (torusPolarAngleChart4D_maps (Or.inr rfl) hqW.1).1)
    obtain ⟨w1, hw1W, hEq1⟩ := hstep1
    have hstep2 : ∃ w2 ∈ W_tor, g_neg (F w1) = F w2 := by
      by_cases hI : w1 ∈ torusPolarAngleImg (-1)
      · have hr := torusPolarAngleChart4D_rightInv (Or.inr rfl) hI
        have hqW : torusPolarAngleChartInv4D w1 ∈ W_pol := ⟨hr.1, by change torusPolarAngleChart4D (-1) _ ∈ W_tor; rw [hr.2]; exact hw1W⟩
        obtain ⟨q2, hq2W, hEq2, -⟩ := hgm_pres _ hqW
        exact ⟨torusPolarAngleChart4D (-1) q2, hq2W.2, by rw [← hr.2]; exact hEq2⟩
      · refine ⟨w1, hw1W, hgm_out (F w1) fun ⟨q, hq, hqEq⟩ => ?_⟩
        have hqW : q ∈ W_pol := hbox_m fun i => Set.Ioo_subset_Icc_self (hq i)
        have hweq : torusPolarAngleChart4D (-1) q = w1 := by
          have := congrArg inv hqEq; dsimp only [F_pol, Function.comp_apply] at this
          rwa [hleft _ hqW.2, hleft w1 hw1W] at this
        exact hI (hweq ▸ (torusPolarAngleChart4D_maps (Or.inr rfl) hqW.1).1)
    obtain ⟨w2, hw2W, hEq2⟩ := hstep2
    obtain ⟨w3, hw3W, hEq3, -⟩ := hlift_pres w2 hw2W
    exact ⟨w3, hw3W, by change Φ_lift (g_neg (g_pos (F w))) = F w3; rw [hEq1, hEq2, hEq3]⟩
  · intro w hwW hwI hβ hα hγ hr_ge hr_lt
    have hr := torusPolarAngleChart4D_rightInv (Or.inr rfl) hwI
    let q := torusPolarAngleChartInv4D w
    have hqW : q ∈ W_pol := ⟨hr.1, by change torusPolarAngleChart4D (-1) q ∈ W_tor; rw [hr.2]; exact hwW⟩
    obtain ⟨q1, hq1W, hEq1, hq1_oth, hq1_pos, -, -⟩ := hgp_pres q hqW
    obtain ⟨q2, hq2W, hEq2, hq2_oth, -, hq2_neg, -⟩ := hgm_pres q1 hq1W
    let w2 := torusPolarAngleChart4D (-1) q2
    have hm2 := torusPolarAngleChart4D_maps (Or.inr rfl) hq2W.1
    have hvn2 : ‖torusThickInvV w2‖ = ‖torusThickInvV w‖ := by
      have h1 : ‖torusThickInvV w2‖ = q2 2 := congrArg (fun z : Euc4 => z 2) hm2.2
      rw [h1, hq2_oth 2 (by decide), hq1_oth 2 (by decide)]; rfl
    have hv1_2 : (torusThickInvV w2) 1 = (torusThickInvV w) 1 := by
      have h2 : q2 2 = q 2 := (hq2_oth 2 (by decide)).trans (hq1_oth 2 (by decide))
      have h3 : q2 3 = q 3 := (hq2_oth 3 (by decide)).trans (hq1_oth 3 (by decide))
      have htr := congrArg torusThickInvV hr.2
      have hsame : torusThickInvV w2 = torusThickInvV (torusPolarAngleChart4D (-1) q) := by
        unfold w2 torusPolarAngleChart4D torusThickMap torusThickInvV
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, h2, h3]
        have hn0 : ∀ a : ℝ, ‖rotAngle2D a torusAntiE0‖ = 1 := fun a => by
          rw [norm_rotAngle2D]; have h : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
          nlinarith only [h, norm_nonneg torusAntiE0]
        ext i; fin_cases i <;>
          simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, norm_smul, hn0, mul_one]
      rw [hsame, htr]
    have hlift_fix : Φ_lift (F w2) = F w2 := hlift_out (F w2) fun ⟨w', hw', hEq'⟩ => by
      have hw'eq : w' = w2 := by have := congrArg inv hEq'; rwa [hleft w' hw'.1, hleft w2 hq2W.2] at this
      subst hw'eq
      have hv0_neg : (torusThickInvV w2) 0 < 0 := by have := hm2.1.2.2.2.2.2; linarith only [this]
      have hsq : R ^ 2 ≤ ((torusThickInvV w2) 0) ^ 2 + ((torusThickInvV w2) 1) ^ 2 := by
        rw [← euc2_norm_sq_expand, hvn2]; dsimp only [R]; nlinarith only [hr_ge, hρ0]
      have hrt_le : √(R ^ 2 - ((torusThickInvV w2) 1) ^ 2) ≤ -((torusThickInvV w2) 0) := by
        rw [Real.sqrt_le_iff]; exact ⟨by linarith only [hv0_neg], by nlinarith only [hsq]⟩
      have hu_gt := hw'.2.2.2.1.1
      dsimp [a₀d] at hu_gt; linarith only [hrt_le, hu_gt]
    have hα_mono : |q 0| ≤ |q2 0| := by
      by_cases h1 : 81 / 1024 < q 0
      · have hq1_ge : q 0 ≤ q1 0 := hq1_pos (by norm_num)
        have hgm_id : g_neg (F_pol q1) = F_pol q1 := hgm_out (F_pol q1) fun ⟨z, hz, hzEq⟩ => by
          have hzW : z ∈ W_pol := hbox_m fun i => Set.Ioo_subset_Icc_self (hz i)
          have hzq : z = q1 := by have := congrArg inv_pol hzEq; rwa [hleft_pol z hzW, hleft_pol q1 hq1W] at this
          have := (hz 0).2; rw [hzq] at this; dsimp [b₀m] at this; linarith only [h1, hq1_ge, this]
        have hq21 : q2 = q1 := by
          have := congrArg inv_pol (hEq2.symm.trans hgm_id); rwa [hleft_pol q2 hq2W, hleft_pol q1 hq1W] at this
        rw [hq21, abs_of_pos (by linarith only [h1]), abs_of_pos (by linarith only [h1, hq1_ge])]; exact hq1_ge
      · by_cases h2 : q 0 < -(81 / 1024)
        · have hgp_id : g_pos (F_pol q) = F_pol q := hgp_out (F_pol q) fun ⟨z, hz, hzEq⟩ => by
            have hzW : z ∈ W_pol := hbox_p fun i => Set.Ioo_subset_Icc_self (hz i)
            have hzq : z = q := by have := congrArg inv_pol hzEq; rwa [hleft_pol z hzW, hleft_pol q hqW] at this
            have := (hz 0).1; rw [hzq] at this; dsimp [a₀p] at this; linarith only [h2, this]
          have hq1q : q1 = q := by
            have := congrArg inv_pol (hEq1.symm.trans hgp_id); rwa [hleft_pol q1 hq1W, hleft_pol q hqW] at this
          have hq2_le : q2 0 ≤ q 0 := by rw [← hq1q]; exact hq2_neg (by norm_num)
          rw [abs_of_neg (by linarith only [h2]), abs_of_neg (by linarith only [h2, hq2_le])]; linarith only [hq2_le]
        · have hgp_id : g_pos (F_pol q) = F_pol q := hgp_out (F_pol q) fun ⟨z, hz, hzEq⟩ => by
            have hzW : z ∈ W_pol := hbox_p fun i => Set.Ioo_subset_Icc_self (hz i)
            have hzq : z = q := by have := congrArg inv_pol hzEq; rwa [hleft_pol z hzW, hleft_pol q hqW] at this
            have := (hz 0).1; rw [hzq] at this; dsimp [a₀p] at this; exact h1 this
          have hq1q : q1 = q := by
            have := congrArg inv_pol (hEq1.symm.trans hgp_id); rwa [hleft_pol q1 hq1W, hleft_pol q hqW] at this
          have hgm_id : g_neg (F_pol q1) = F_pol q1 := hgm_out (F_pol q1) fun ⟨z, hz, hzEq⟩ => by
            have hzW : z ∈ W_pol := hbox_m fun i => Set.Ioo_subset_Icc_self (hz i)
            have hzq : z = q1 := by have := congrArg inv_pol hzEq; rwa [hleft_pol z hzW, hleft_pol q1 hq1W] at this
            have := (hz 0).2; rw [hzq, hq1q] at this; dsimp [b₀m] at this; exact h2 this
          have hq2q : q2 = q := by
            have := congrArg inv_pol (hEq2.symm.trans hgm_id); rw [hleft_pol q2 hq2W, hleft_pol q1 hq1W] at this; exact this.trans hq1q
          rw [hq2q]
    have hv0_2_neg : (torusThickInvV w2) 0 < 0 := by have := hm2.1.2.2.2.2.2; linarith only [this]
    refine ⟨w2, hq2W.2, ?_, hvn2, hv0_2_neg, hv1_2, hm2.1.2.1, ?_⟩
    · change Φ_lift (g_neg (g_pos (F w))) = F w2
      have hFw : F w = F_pol q := by change F w = F (torusPolarAngleChart4D (-1) q); rw [hr.2]
      have hFw2 : F_pol q2 = F w2 := rfl
      rw [hFw, hEq1, hEq2, hFw2, hlift_fix]
    · have hα2 : torusUnitAngle (torusThickInvTheta w2) = q2 0 := congrArg (fun z : Euc4 => z 0) hm2.2
      rw [hα2]; exact hα_mono
  · intro w hwW hwI hβ hα hγ hr_ge hr_lt
    have hr := torusPolarAngleChart4D_rightInv (Or.inr rfl) hwI
    let q := torusPolarAngleChartInv4D w
    have hqW : q ∈ W_pol := ⟨hr.1, by change torusPolarAngleChart4D (-1) q ∈ W_tor; rw [hr.2]; exact hwW⟩
    obtain ⟨q1, hq1W, hEq1, hq1_oth, hq1_pos, -, hq1_oo⟩ := hgp_pres q hqW
    obtain ⟨q2, hq2W, hEq2, hq2_oth, -, hq2_neg, hq2_oo⟩ := hgm_pres q1 hq1W
    let w2 := torusPolarAngleChart4D (-1) q2
    have hm2 := torusPolarAngleChart4D_maps (Or.inr rfl) hq2W.1
    have hφ2 : torusThickInvPhi w2 = torusThickInvPhi w := by
      have h1 : q2 1 = q 1 := (hq2_oth 1 (by decide)).trans (hq1_oth 1 (by decide))
      have hβ2 : torusUnitAngle (torusThickInvPhi w2) = q 1 := by
        rw [← h1]; exact congrArg (fun z : Euc4 => z 1) hm2.2
      have h2 : 0 < ‖(euc4ToEuc2Prod w).2‖ := by linarith only [hwI.1.2.2.1]
      have h2' : 0 < ‖(euc4ToEuc2Prod w2).2‖ := by linarith only [hm2.1.1.2.2.1]
      have hφn : ‖torusThickInvPhi w‖ = 1 := by
        unfold torusThickInvPhi; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2, inv_mul_cancel₀ h2.ne']
      have hφn2 : ‖torusThickInvPhi w2‖ = 1 := by
        unfold torusThickInvPhi; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2', inv_mul_cancel₀ h2'.ne']
      rw [← rotAngle2D_torusUnitAngle hφn2 hm2.1.2.2.1, hβ2]
      exact rotAngle2D_torusUnitAngle hφn hwI.2.2.1
    have hv2 : torusThickInvV w2 = torusThickInvV w := by
      have h2 : q2 2 = q 2 := (hq2_oth 2 (by decide)).trans (hq1_oth 2 (by decide))
      have h3 : q2 3 = q 3 := (hq2_oth 3 (by decide)).trans (hq1_oth 3 (by decide))
      have htr := congrArg torusThickInvV hr.2
      have hsame : torusThickInvV w2 = torusThickInvV (torusPolarAngleChart4D (-1) q) := by
        unfold w2 torusPolarAngleChart4D torusThickMap torusThickInvV
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, h2, h3]
        have hn0 : ∀ a : ℝ, ‖rotAngle2D a torusAntiE0‖ = 1 := fun a => by
          rw [norm_rotAngle2D]; have h : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
          nlinarith only [h, norm_nonneg torusAntiE0]
        ext i; fin_cases i <;>
          simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, norm_smul, hn0, mul_one]
      rw [hsame, htr]
    obtain ⟨w3, hw3W, hEq3, hθ3, hφ3, hv1_3, -, -, hu3_oo⟩ := hlift_pres w2 hq2W.2
    have hφ3_eq : torusThickInvPhi w3 = torusThickInvPhi w := hφ3.trans hφ2
    have hv1_3_eq : (torusThickInvV w3) 1 = (torusThickInvV w) 1 := hv1_3.trans (congrArg (fun v : Euc2 => v 1) hv2)
    have hΦ_eq : Φ (F w) = F w3 := by
      change Φ_lift (g_neg (g_pos (F w))) = F w3
      have hFw : F w = F_pol q := by change F w = F (torusPolarAngleChart4D (-1) q); rw [hr.2]
      have hFw2 : F_pol q2 = F w2 := rfl
      rw [hFw, hEq1, hEq2, hFw2, hEq3]
    have hφ_bds : (torusThickInvPhi w3) 0 ≤ -(15 / 16 : ℝ) ∧ |(torusThickInvPhi w3) 1| ≤ 1 / 64 := by
      have h2 : 0 < ‖(euc4ToEuc2Prod w).2‖ := by linarith only [hwI.1.2.2.1]
      have hφn : ‖torusThickInvPhi w‖ = 1 := by
        unfold torusThickInvPhi; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2, inv_mul_cancel₀ h2.ne']
      rw [hφ3_eq, ← rotAngle2D_torusUnitAngle hφn hwI.2.2.1]
      have hb := rotAngle2D_anti_bounds (hβ.trans (by norm_num))
      exact ⟨hb.1, hb.2.trans (hβ.trans (by norm_num))⟩
    have hvn3_and_v0 : ‖torusThickInvV w3‖ < R ∧ (torusThickInvV w3) 0 < 5 / 16 := by
      by_cases hv1_big : 1 / 16 ≤ |(torusThickInvV w) 1|
      · have hfix : Φ_lift (F w2) = F w2 := hlift_out (F w2) fun ⟨w', hw', hEq'⟩ => by
          have hw'eq : w' = w2 := by have := congrArg inv hEq'; rwa [hleft w' hw'.1, hleft w2 hq2W.2] at this
          have hv1_oo : (torusThickInvV w2) 1 ∈ Set.Ioo (a₀d 2) (b₀d 2) := hw'eq ▸ hw'.2.2.2.2
          rw [hv2] at hv1_oo; have := abs_lt.mpr hv1_oo; dsimp [a₀d, b₀d] at this; linarith only [hv1_big, this]
        have hw32 : w3 = w2 := by have := congrArg inv (hEq3.symm.trans hfix); rwa [hleft w3 hw3W, hleft w2 hq2W.2] at this
        have hv0_neg : (torusThickInvV w) 0 < 0 := by have := hwI.2.2.2.2.2; linarith only [this]
        rw [hw32, hv2]; exact ⟨hr_lt, by linarith only [hv0_neg]⟩
      · push Not at hv1_big
        have hv1_sq : ((torusThickInvV w) 1) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [hv1_big, abs_nonneg ((torusThickInvV w) 1)]
        have hRv1_pos : 0 < R ^ 2 - ((torusThickInvV w) 1) ^ 2 := by dsimp only [R]; nlinarith only [hρ0, hv1_sq]
        have hv0_2_neg : (torusThickInvV w) 0 < 0 := by have := hwI.2.2.2.2.2; linarith only [this]
        have hu2_oo : (torusThickInvV w2) 0 - (-1) * (√(R ^ 2 - ((torusThickInvV w2) 1) ^ 2) - 1) ∈ Set.Ioo (a₀d 1) (b₀d 1) := by
          rw [hv2]
          have hsq : ((torusThickInvV w) 0) ^ 2 + ((torusThickInvV w) 1) ^ 2 < R ^ 2 := by
            rw [← euc2_norm_sq_expand]; dsimp only [R]; nlinarith only [hr_lt, norm_nonneg (torusThickInvV w), hρ0]
          have hv0_gt_rt : -√(R ^ 2 - ((torusThickInvV w) 1) ^ 2) < (torusThickInvV w) 0 := by
            have : -((torusThickInvV w) 0) < √(R ^ 2 - ((torusThickInvV w) 1) ^ 2) := by
              rw [Real.lt_sqrt (by linarith only [hv0_2_neg])]; nlinarith only [hsq]
            linarith only [this]
          have hrt_le_R : √(R ^ 2 - ((torusThickInvV w) 1) ^ 2) ≤ R :=
            (Real.sqrt_le_sqrt (by linarith only [sq_nonneg ((torusThickInvV w) 1)])).trans_eq
              (Real.sqrt_sq (show (0 : ℝ) ≤ R by dsimp [R]; linarith only [hρ0]))
          dsimp [a₀d, b₀d]; constructor
          · linarith only [hv0_gt_rt]
          · dsimp only [R] at hrt_le_R; linarith only [hv0_2_neg, hrt_le_R, hρ16]
        have hu3 := hu3_oo hu2_oo
        rw [hv1_3_eq] at hu3
        have hrt_ge1 : 1 - 1 / 16 ≤ √(R ^ 2 - ((torusThickInvV w) 1) ^ 2) := by
          rw [Real.le_sqrt (by norm_num) hRv1_pos.le]; dsimp only [R]; nlinarith only [hρ0, hv1_sq]
        have hv0_3_lo : -√(R ^ 2 - ((torusThickInvV w) 1) ^ 2) < (torusThickInvV w3) 0 := by dsimp [a₀d] at hu3; linarith only [hu3.1]
        have hv0_3_hi : (torusThickInvV w3) 0 < 5 / 16 := by dsimp [b₀d] at hu3; linarith only [hu3.2, hrt_ge1]
        have hsq : ‖torusThickInvV w3‖ ^ 2 < R ^ 2 := by
          rw [euc2_norm_sq_expand, hv1_3_eq]
          rcases le_or_gt 0 ((torusThickInvV w3) 0) with hnn | hneg
          · dsimp only [R]; nlinarith only [hnn, hv0_3_hi, hv1_sq, hρ0]
          · have := Real.sq_sqrt hRv1_pos.le
            nlinarith only [hneg, hv0_3_lo, this, Real.sqrt_nonneg (R ^ 2 - ((torusThickInvV w) 1) ^ 2)]
        exact ⟨by nlinarith only [hsq, norm_nonneg (torusThickInvV w3), show 0 < R by dsimp [R]; linarith only [hρ0]], hv0_3_hi⟩
    have hvn3_lt : ‖torusThickInvV w3‖ < R := hvn3_and_v0.1
    have hv0_3_lt : (torusThickInvV w3) 0 < 5 / 16 := hvn3_and_v0.2
    have hvn3_32 : ‖torusThickInvV w3‖ ≤ 3 / 2 := by dsimp [R] at hvn3_lt; linarith only [hvn3_lt, hρ16]
    refine ⟨w3, hw3W, hΦ_eq, hvn3_lt, hv0_3_lt, hφ3_eq, hv1_3_eq, ?_, ?_, ?_⟩
    · intro hv1_ge
      refine ⟨fun hinv => ?_, by rwa [hv1_3_eq]⟩
      have h2 := hinv.2.1 ⟨hvn3_32, Or.inr (by linarith only [hφ_bds.1])⟩
      rw [hv1_3_eq] at h2; linarith only [hv1_ge, h2]
    · intro hv1_lt hα_ge
      have hα2_range : (2 : ℝ) ≤ |q2 0| ∧ |q2 0| < 5 / 2 := by
        have hoth_p : ∀ j ≠ (0 : Fin 4), q j ∈ Set.Icc (a₁p j) (b₁p j) := fun j hj => by
          fin_cases j
          · exact absurd rfl hj
          · exact abs_le.mp (hβ.trans (by norm_num))
          · exact ⟨hr_ge, hr_lt.le⟩
          · exact abs_le.mp hγ
        have hoth_m : ∀ j ≠ (0 : Fin 4), q j ∈ Set.Icc (a₁m j) (b₁m j) := fun j hj => by
          fin_cases j
          · exact absurd rfl hj
          · exact abs_le.mp (hβ.trans (by norm_num))
          · exact ⟨hr_ge, hr_lt.le⟩
          · exact abs_le.mp hγ
        have hα_q : |q 0| ≤ 3 / 16 := hα
        have hβ_q : |q 1| ≤ 1 / 512 := hβ
        have hr_ge_q : 1 + 2 * ε_min ≤ q 2 := hr_ge
        have hr_lt_q : q 2 < 1 + 3 * ρ₀ / 4 := hr_lt
        have hγ_q : |q 3| ≤ 3 / 16 := hγ
        have hα_ge_q : 85 / 1024 ≤ |q 0| := hα_ge
        rcases le_or_gt 0 (q 0) with hpos | hneg
        · have hq0_ge : 85 / 1024 ≤ q 0 := by rwa [abs_of_nonneg hpos] at hα_ge_q
          let q_lo : Euc4 := WithLp.toLp 2 ![85 / 1024, q 1, q 2, q 3]
          have hlo_oth : ∀ j ≠ (0 : Fin 4), q_lo j = q j := fun j hj => by fin_cases j <;> simp [q_lo] at hj ⊢
          have hlo_a1 : ∀ j ≠ (0 : Fin 4), q_lo j ∈ Set.Icc (a₁p j) (b₁p j) := fun j hj => by rw [hlo_oth j hj]; exact hoth_p j hj
          have hloW : q_lo ∈ W_pol := hbox_p fun i => by
            fin_cases i
            · exact ⟨by dsimp [q_lo, a₀p]; norm_num, by dsimp [q_lo, b₀p]; norm_num⟩
            · exact ⟨by dsimp [q_lo, a₀p]; linarith only [(abs_le.mp hβ_q).1], by dsimp [q_lo, b₀p]; linarith only [(abs_le.mp hβ_q).2]⟩
            · exact ⟨by dsimp [q_lo, a₀p]; linarith only [hr_ge_q, hε0], by dsimp [q_lo, b₀p]; linarith only [hr_lt_q, hρ0]⟩
            · exact ⟨by dsimp [q_lo, a₀p]; linarith only [(abs_le.mp hγ_q).1], by dsimp [q_lo, b₀p]; linarith only [(abs_le.mp hγ_q).2]⟩
          obtain ⟨q_lo', hqlo'W, hlo'Eq, -, hlo'0⟩ := hgp_core q_lo hlo_a1 ⟨le_rfl, le_rfl⟩
          have hmono := hgp_mono q_lo hloW q hqW hlo_oth (by simpa [q_lo] using hq0_ge)
          rw [hlo'Eq, hEq1, hleft_pol _ hqlo'W, hleft_pol _ hq1W, hlo'0] at hmono
          have hq1_ge2 : (2 : ℝ) ≤ q1 0 := by have : q_lo 0 = 85 / 1024 := rfl; rw [this] at hmono; linarith only [hmono]
          have hq1_oo' := hq1_oo ⟨by dsimp [a₀p]; linarith only [hq0_ge], by dsimp [b₀p]; linarith only [(abs_le.mp hα_q).2]⟩
          have hgm_id : g_neg (F_pol q1) = F_pol q1 := hgm_out (F_pol q1) fun ⟨z, hz, hzEq⟩ => by
            have hzW : z ∈ W_pol := hbox_m fun i => Set.Ioo_subset_Icc_self (hz i)
            have hzq : z = q1 := by have := congrArg inv_pol hzEq; rwa [hleft_pol z hzW, hleft_pol q1 hq1W] at this
            have := (hz 0).2; rw [hzq] at this; dsimp [b₀m] at this; linarith only [hq1_ge2, this]
          have hq21 : q2 = q1 := by
            have := congrArg inv_pol (hEq2.symm.trans hgm_id); rwa [hleft_pol q2 hq2W, hleft_pol q1 hq1W] at this
          rw [hq21, abs_of_pos (by linarith only [hq1_ge2])]; exact ⟨hq1_ge2, hq1_oo'.2⟩
        · have hq0_le : q 0 ≤ -(85 / 1024) := by rw [abs_of_neg hneg] at hα_ge_q; linarith only [hα_ge_q]
          have hgp_id : g_pos (F_pol q) = F_pol q := hgp_out (F_pol q) fun ⟨z, hz, hzEq⟩ => by
            have hzW : z ∈ W_pol := hbox_p fun i => Set.Ioo_subset_Icc_self (hz i)
            have hzq : z = q := by have := congrArg inv_pol hzEq; rwa [hleft_pol z hzW, hleft_pol q hqW] at this
            have := (hz 0).1; rw [hzq] at this; dsimp [a₀p] at this; linarith only [hq0_le, this]
          have hq1q : q1 = q := by
            have := congrArg inv_pol (hEq1.symm.trans hgp_id); rwa [hleft_pol q1 hq1W, hleft_pol q hqW] at this
          let q_hi : Euc4 := WithLp.toLp 2 ![-(85 / 1024), q 1, q 2, q 3]
          have hhi_oth : ∀ j ≠ (0 : Fin 4), q1 j = q_hi j := fun j hj => by rw [hq1q]; fin_cases j <;> simp [q_hi] at hj ⊢
          have hhi_a1 : ∀ j ≠ (0 : Fin 4), q_hi j ∈ Set.Icc (a₁m j) (b₁m j) := fun j hj => by
            rw [← hhi_oth j hj, hq1q]; exact hoth_m j hj
          have hhiW : q_hi ∈ W_pol := hbox_m fun i => by
            fin_cases i
            · exact ⟨by dsimp [q_hi, a₀m]; norm_num, by dsimp [q_hi, b₀m]; norm_num⟩
            · exact ⟨by dsimp [q_hi, a₀m]; linarith only [(abs_le.mp hβ_q).1], by dsimp [q_hi, b₀m]; linarith only [(abs_le.mp hβ_q).2]⟩
            · exact ⟨by dsimp [q_hi, a₀m]; linarith only [hr_ge_q, hε0], by dsimp [q_hi, b₀m]; linarith only [hr_lt_q, hρ0]⟩
            · exact ⟨by dsimp [q_hi, a₀m]; linarith only [(abs_le.mp hγ_q).1], by dsimp [q_hi, b₀m]; linarith only [(abs_le.mp hγ_q).2]⟩
          obtain ⟨q_hi', hqhi'W, hhi'Eq, -, hhi'0⟩ := hgm_core q_hi hhi_a1 ⟨le_rfl, le_rfl⟩
          have hmono := hgm_mono q1 hq1W q_hi hhiW hhi_oth (by rw [hq1q]; simpa [q_hi] using hq0_le)
          rw [hEq2, hhi'Eq, hleft_pol _ hq2W, hleft_pol _ hqhi'W, hhi'0] at hmono
          have hq2_le2 : q2 0 ≤ -2 := by have : q_hi 0 = -(85 / 1024) := rfl; rw [this] at hmono; linarith only [hmono]
          have hq2_oo' := hq2_oo (by rw [hq1q]; exact ⟨by dsimp [a₀m]; linarith only [(abs_le.mp hα_q).1], by dsimp [b₀m]; linarith only [hq0_le]⟩)
          rw [abs_of_neg (by linarith only [hq2_le2])]; exact ⟨by linarith only [hq2_le2], by dsimp [a₀m] at hq2_oo'; linarith only [hq2_oo'.1]⟩
      have hθ3_0 : (torusThickInvTheta w3) 0 < 1 := by rw [hθ3]; exact hm2.1.2.1
      have hα3_eq : torusUnitAngle (torusThickInvTheta w3) = q2 0 := by rw [hθ3]; exact congrArg (fun z : Euc4 => z 0) hm2.2
      refine ⟨fun hbwall => ?_, hθ3_0, by rw [hα3_eq]; exact hα2_range.1⟩
      have hθ_lt := hbwall hvn3_32 hφ_bds.1 hφ_bds.2
      have hθ_pos : 0 < (torusThickInvTheta w3) 0 := by
        have h1 : 0 < ‖(euc4ToEuc2Prod w2).1‖ := by linarith only [hm2.1.1.1]
        have hθn2 : ‖torusThickInvTheta w2‖ = 1 := by
          unfold torusThickInvTheta; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1, inv_mul_cancel₀ h1.ne']
        rw [hθ3, ← rotAngle2D_torusUnitAngle hθn2 hm2.1.2.1,
          show torusUnitAngle (torusThickInvTheta w2) = q2 0 from congrArg (fun z : Euc4 => z 0) hm2.2]
        change 0 < Real.cos (q2 0) * (-1) - Real.sin (q2 0) * 0
        have hcos_neg : Real.cos (q2 0) < 0 := by
          have hpi4 : Real.pi < 4 := by linarith only [Real.pi_lt_d2]
          rcases le_or_gt 0 (q2 0) with hp | hn
          · rw [abs_of_nonneg hp] at hα2_range
            exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith only [hα2_range.1, hpi4])
              (by linarith only [hα2_range.2, hpi3])
          · rw [abs_of_neg hn] at hα2_range; rw [← Real.cos_neg]
            exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith only [hα2_range.1, hpi4])
              (by linarith only [hα2_range.2, hpi3])
        linarith only [hcos_neg]
      linarith only [hθ_lt, hθ_pos]
    · intro hv1_lt hvn_le
      have hv0_np : (torusThickInvV w) 0 ≤ 0 := by have := hwI.2.2.2.2.2; linarith only [this]
      have hvn_sq : ‖torusThickInvV w‖ = √(((torusThickInvV w) 0) ^ 2 + ((torusThickInvV w) 1) ^ 2) := by
        rw [← euc2_norm_sq_expand, Real.sqrt_sq (norm_nonneg _)]
      have hub := sheared_u_bounds_neg hρ0 hρ16 hv0_np hv1_lt.le
        (by rw [← hvn_sq]; linarith only [hr_ge, hε0]) (by rw [← hvn_sq]; exact hvn_le)
      have hβ2 : torusUnitAngle (torusThickInvPhi w2) ∈ Set.Icc (a₁d 0) (b₁d 0) := by
        rw [hφ2]; exact abs_le.mp hβ
      have hu2 : (torusThickInvV w2) 0 - (-1) * (√(R ^ 2 - ((torusThickInvV w2) 1) ^ 2) - 1) ∈
          Set.Icc (-1 + ρ₀ / 6) (-(15 / 16)) := by
        rw [hv2]; exact ⟨by linarith only [hub.1], by linarith only [hub.2]⟩
      have hv1_2 : (torusThickInvV w2) 1 ∈ Set.Icc (a₁d 2) (b₁d 2) := by
        rw [hv2]; exact abs_le.mp hv1_lt.le
      obtain ⟨w3', hw3'W, hEq3', -, -, hv1_3', hv0_3'⟩ := hlift_core w2 hq2W.2 hm2.1.2.2.1 hβ2 hu2 hv1_2
      have hw3_eq : w3 = w3' := by
        have := congrArg inv (hEq3.symm.trans hEq3'); rwa [hleft w3 hw3W, hleft w3' hw3'W] at this
      rw [hw3_eq] at hφ_bds hvn3_32 hv1_3_eq ⊢
      have hv0_eq : (torusThickInvV w3') 0 = (torusThickInvV w) 0 + 15 / 16 := by
        rw [hv0_3', hv2]
      have hv0_ge : -(1 / 6 : ℝ) ≤ (torusThickInvV w3') 0 := by
        have h0n := PiLp.norm_apply_le (torusThickInvV w) (0 : Fin 2)
        rw [Real.norm_eq_abs] at h0n
        have hv0_w_ge : -(1 + ρ₀ / 2) ≤ (torusThickInvV w) 0 := (abs_le.mp (h0n.trans hvn_le)).1
        linarith only [hv0_eq, hv0_w_ge, hρ16]
      have hv0_le : (torusThickInvV w3') 0 ≤ 1 / 4 := by
        have hv1_sq : ((torusThickInvV w) 1) ^ 2 ≤ (1 / 24 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [hv1_lt, abs_nonneg ((torusThickInvV w) 1)]
        have hv0_w_le : (torusThickInvV w) 0 ≤ -(15 / 16 : ℝ) := by
          have := euc2_norm_sq_expand (torusThickInvV w)
          nlinarith only [hr_ge, hε0, this, hv1_sq, hv0_np]
        linarith only [hv0_eq, hv0_w_le]
      have hvn_lt1 : ‖torusThickInvV w3'‖ < 1 := by
        have hsq : ‖torusThickInvV w3'‖ ^ 2 < 1 := by
          rw [euc2_norm_sq_expand, hv1_3_eq]
          have hv1_sq : ((torusThickInvV w) 1) ^ 2 ≤ (1 / 24 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [hv1_lt, abs_nonneg ((torusThickInvV w) 1)]
          nlinarith only [hv0_ge, hv0_le, hv1_sq]
        nlinarith only [hsq, norm_nonneg (torusThickInvV w3')]
      exact ⟨fun hinv => by linarith only [hv0_ge, hinv.2.2.2.2.1 ⟨hvn3_32, hφ_bds.1, hφ_bds.2⟩], hvn_lt1⟩

end TorusBandPushOff

end Poincare4DModern.Core
