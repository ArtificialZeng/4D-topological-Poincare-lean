import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SmoothSurgeryCore4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Fixed-Outer-Annulus 2D Multi-Disc Moving, Multi-Puncture Stage Constructor & V3B Transport
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_07B_HalfIdMultiPuncture4D`)

Zero-duplication core geometry for Cluster A (`V3B` Path Alpha):
1. `Sub24V3BStageClearAt st R_out K_bB`: the locked 4-field `V3B` per-stage `K_bB`-clearance
   invariant (`hTor_clear`, `hOuter_clear` on `{R_out ≤ ‖u‖ < 1}`, `hFiber_iff`, `hPath_clear`),
   with monotonicity in `R_out` (`R_out = 1/2` implies `R_out = 3/4` implies any `R' ≥ R_out`).
2. `sub24_07B_exists_2d_disc_moving_diffeo_fixedOutside`: conjugates `exists_2d_disc_moving_diffeo`
   by `z ↦ R_fix⁻¹ • z` so that `ψ : SmoothEucDiffeo 2` fixes ALL `{R_fix ≤ ‖z‖}` pointwise
   (e.g., `R_fix = 1/2` or `3/4`, bypassing stock `ofMultiPuncturedBase`'s `1 - η/4 ≥ 15/16` cap).
3. `sub24_07B_exists_2d_disc_moving_diffeo_outerAnnulus`: for ANY `0 < R_src < 1` and ANY
   `1/4 < R_out < 1`, composes `fixedOutside` with `exists_local_radial_scale_2d 0` to map
   `{R_out ≤ ‖z‖ < 1}` into `{R_src ≤ ‖w‖ < 1}`, fix `S¹` and `{1 ≤ ‖z‖}`, and send each canonical
   `(punctureCenter g j, punctureRadius g)` affinely onto `(u j, δ j)` with NO bound `R_src ≤ 1/2`.
4. `sub24_07B_ofMultiPuncturedBase_outerAnnulus`: builds a literal `SmoothModelSurfaceStage4D b`
   carrying exact `baseMap = F ∘ Ψ4`, `torusMap`, `thickening`, `basisA`, `basisB`, plus the
   outer-annulus mapping property.
5. `sub24_07B_v3bStageClear_of_outerAnnulus`: automatically transports all 4 fields of
   `Sub24V3BStageClearAt S R_out K_bB` from pre-reparam `(F, u, δ, torusMap)` onto `S`.
6. `sub24_07B_puncturedOpenD2_pathConnected` & `sub24_07B_v3bStageClear_of_openThick_disj`:
   discharges `Sub24V3BStageClearAt st R_out K_bB` in 1 call for every `.localFill` or
   `K_bB`-disjoint Stage-2 surface.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Topology unitInterval Manifold ContDiff BigOperators Classical
open private contDiff_rotAngle2D_base torusBasis_mem_and_disjoint isEmbedding_torusBasisMap from
  Submission.P4D.Poincare4DModern.Core.BKKPR17_18SmoothSurgeryCore4D

/-! ## Section 1: Parameterized 4-Field `V3B` Per-Stage Clearance Invariant -/

section V3BStageClearDef

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Parameterized 4-field `V3B` per-stage `K_bB`-clearance invariant (`R_out = 1/2` or `3/4`). -/
structure Sub24V3BStageClearAt {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) (R_out : ℝ) (K_bB : Set M) : Prop where
  hTor_clear : ∀ j₂ : Fin st.toThickened.genus,
    Disjoint (st.torusMap j₂ '' modelPuncturedTorus4D) K_bB
  hOuter_clear : ∀ (u : Euc 2) (v : ClosedD2), R_out ≤ ‖u‖ → ‖u‖ < 1 →
    st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ K_bB
  hFiber_iff : ∀ (u : Euc 2), ‖u‖ < 1 →
    (∀ j₂ : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
    ∀ v : ClosedD2,
      st.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ K_bB ↔
      st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB
  hPath_clear : ∀ (u₀ u₁ : Euc 2), ‖u₀‖ < 1 → ‖u₁‖ < 1 →
    (∀ j₂ : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus < ‖u₀ - punctureCenter st.toThickened.genus j₂‖) →
    (∀ j₂ : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus < ‖u₁ - punctureCenter st.toThickened.genus j₂‖) →
    st.baseMap (euc2ProdToEuc4 (u₀, 0)) ∉ K_bB →
    st.baseMap (euc2ProdToEuc4 (u₁, 0)) ∉ K_bB →
    ∃ α : C(unitInterval, Euc 2), α 0 = u₀ ∧ α 1 = u₁ ∧
      ∀ s : unitInterval, ‖α s‖ < 1 ∧
        (∀ j₂ : Fin st.toThickened.genus,
          punctureRadius st.toThickened.genus < ‖α s - punctureCenter st.toThickened.genus j₂‖) ∧
        st.baseMap (euc2ProdToEuc4 (α s, 0)) ∉ K_bB

lemma Sub24V3BStageClearAt.mono_radius {K' : Set M} {b : FramedDiskBoundary M K'}
    {st : SmoothModelSurfaceStage4D b} {R₁ R₂ : ℝ} {K_bB : Set M}
    (hR : R₁ ≤ R₂) (h : Sub24V3BStageClearAt st R₁ K_bB) :
    Sub24V3BStageClearAt st R₂ K_bB where
  hTor_clear := h.hTor_clear
  hOuter_clear := fun u v hu1 hu2 => h.hOuter_clear u v (hR.trans hu1) hu2
  hFiber_iff := h.hFiber_iff
  hPath_clear := h.hPath_clear

end V3BStageClearDef

/-! ## Section 2: Rescaled Fixed-Outside & Outer-Annulus 2D Multi-Disc Moving Diffeomorphisms -/

section FixedOutsideDiscMoving2D

/-- Conjugates `exists_2d_disc_moving_diffeo` by `z ↦ R_fix⁻¹ • z` so that `ψ` fixes
**ALL of `{z | R_fix ≤ ‖z‖}` pointwise** while mapping each `closedBall (v j) (ρ j)` affinely
onto `closedBall (u j) (δ j)`. -/
theorem sub24_07B_exists_2d_disc_moving_diffeo_fixedOutside {m : ℕ} {R_fix : ℝ} (hR : 0 < R_fix)
    (u v : Fin m → Euc2) (δ ρ : Fin m → ℝ)
    (hδ0 : ∀ j, 0 < δ j) (hρ0 : ∀ j, 0 < ρ j)
    (hu_in : ∀ j, ‖u j‖ + δ j < R_fix) (hv_in : ∀ j, ‖v j‖ + ρ j < R_fix)
    (hu_disj : Pairwise fun j₁ j₂ => δ j₁ + δ j₂ < ‖u j₁ - u j₂‖)
    (hv_disj : Pairwise fun j₁ j₂ => ρ j₁ + ρ j₂ < ‖v j₁ - v j₂‖) :
    ∃ ψ : SmoothEucDiffeo 2,
      (∀ z : Euc2, R_fix ≤ ‖z‖ → ψ.toEquiv z = z) ∧
      (∀ z : Euc2, ‖ψ.toEquiv z‖ < R_fix ↔ ‖z‖ < R_fix) ∧
      (∀ (j : Fin m) (w : Euc2), ‖w‖ ≤ 1 →
        ψ.toEquiv (v j + ρ j • w) = u j + δ j • w) := by
  let u' : Fin m → Euc2 := fun j => R_fix⁻¹ • u j
  let v' : Fin m → Euc2 := fun j => R_fix⁻¹ • v j
  let δ' : Fin m → ℝ := fun j => R_fix⁻¹ * δ j
  let ρ' : Fin m → ℝ := fun j => R_fix⁻¹ * ρ j
  have hRinv : 0 < R_fix⁻¹ := inv_pos.mpr hR
  have hδ'0 : ∀ j, 0 < δ' j := fun j => mul_pos hRinv (hδ0 j)
  have hρ'0 : ∀ j, 0 < ρ' j := fun j => mul_pos hRinv (hρ0 j)
  have hu'_lt1 : ∀ j, ‖u' j‖ + δ' j < 1 := fun j => by
    dsimp only [u', δ']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRinv, ← mul_add]
    calc R_fix⁻¹ * (‖u j‖ + δ j) < R_fix⁻¹ * R_fix := mul_lt_mul_of_pos_left (hu_in j) hRinv
      _ = 1 := inv_mul_cancel₀ hR.ne'
  have hv'_lt1 : ∀ j, ‖v' j‖ + ρ' j < 1 := fun j => by
    dsimp only [v', ρ']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRinv, ← mul_add]
    calc R_fix⁻¹ * (‖v j‖ + ρ j) < R_fix⁻¹ * R_fix := mul_lt_mul_of_pos_left (hv_in j) hRinv
      _ = 1 := inv_mul_cancel₀ hR.ne'
  let gaps : Finset ℝ :=
    insert (1 / 2 : ℝ)
      ((Finset.univ.image fun j : Fin m => 1 - (‖u' j‖ + δ' j)) ∪
       (Finset.univ.image fun j : Fin m => 1 - (‖v' j‖ + ρ' j)))
  have hgne : gaps.Nonempty := Finset.insert_nonempty _ _
  let η : ℝ := (gaps.min' hgne) / 2
  have hη0 : 0 < η := by
    dsimp only [η]; apply half_pos; rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · norm_num
    · rcases Finset.mem_union.mp hx1 with hxU | hxV
      · rcases Finset.mem_image.mp hxU with ⟨j, -, rfl⟩; linarith [hu'_lt1 j]
      · rcases Finset.mem_image.mp hxV with ⟨j, -, rfl⟩; linarith [hv'_lt1 j]
  have hη1 : η < 1 := by
    have hle : gaps.min' hgne ≤ 1 / 2 := Finset.min'_le gaps _ (Finset.mem_insert_self _ _)
    dsimp only [η]; linarith
  have hu'_in : ∀ j, ‖u' j‖ + δ' j < 1 - η := fun j => by
    have hle : gaps.min' hgne ≤ 1 - (‖u' j‖ + δ' j) :=
      Finset.min'_le gaps _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)))
    have hpos_m : 0 < gaps.min' hgne := by dsimp only [η] at hη0; linarith
    dsimp only [η]; linarith
  have hv'_in : ∀ j, ‖v' j‖ + ρ' j < 1 - η := fun j => by
    have hle : gaps.min' hgne ≤ 1 - (‖v' j‖ + ρ' j) :=
      Finset.min'_le gaps _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)))
    have hpos_m : 0 < gaps.min' hgne := by dsimp only [η] at hη0; linarith
    dsimp only [η]; linarith
  have hu'_disj : Pairwise fun j₁ j₂ => δ' j₁ + δ' j₂ < ‖u' j₁ - u' j₂‖ := fun j₁ j₂ hne => by
    dsimp only [u', δ']
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hRinv, ← mul_add]
    exact mul_lt_mul_of_pos_left (hu_disj hne) hRinv
  have hv'_disj : Pairwise fun j₁ j₂ => ρ' j₁ + ρ' j₂ < ‖v' j₁ - v' j₂‖ := fun j₁ j₂ hne => by
    dsimp only [v', ρ']
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hRinv, ← mul_add]
    exact mul_lt_mul_of_pos_left (hv_disj hne) hRinv
  obtain ⟨ψ₀, hψ₀_fix, hψ₀_map⟩ := exists_2d_disc_moving_diffeo hη0 hη1 u' v' δ' ρ'
    hδ'0 hρ'0 hu'_in hv'_in hu'_disj hv'_disj
  let ψ : SmoothEucDiffeo 2 :=
    { toEquiv :=
        { toFun := fun z => R_fix • ψ₀.toEquiv (R_fix⁻¹ • z)
          invFun := fun z => R_fix • ψ₀.toEquiv.symm (R_fix⁻¹ • z)
          left_inv := fun z => by
            simp only [smul_smul, inv_mul_cancel₀ hR.ne', one_smul,
              ψ₀.toEquiv.symm_apply_apply, mul_inv_cancel₀ hR.ne']
          right_inv := fun z => by
            simp only [smul_smul, inv_mul_cancel₀ hR.ne', one_smul,
              ψ₀.toEquiv.apply_symm_apply, mul_inv_cancel₀ hR.ne'] }
      contDiff_toFun :=
        (R_fix • ContinuousLinearMap.id ℝ Euc2).contDiff.comp
          (ψ₀.contDiff_toFun.comp (R_fix⁻¹ • ContinuousLinearMap.id ℝ Euc2).contDiff)
      contDiff_invFun :=
        (R_fix • ContinuousLinearMap.id ℝ Euc2).contDiff.comp
          (ψ₀.contDiff_invFun.comp (R_fix⁻¹ • ContinuousLinearMap.id ℝ Euc2).contDiff) }
  have hψ_fix : ∀ z : Euc2, R_fix ≤ ‖z‖ → ψ.toEquiv z = z := fun z hz => by
    change R_fix • ψ₀.toEquiv (R_fix⁻¹ • z) = z
    have hge1 : 1 - η / 4 ≤ ‖R_fix⁻¹ • z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRinv]
      have h1 : (1 : ℝ) ≤ R_fix⁻¹ * ‖z‖ := by
        calc (1 : ℝ) = R_fix⁻¹ * R_fix := (inv_mul_cancel₀ hR.ne').symm
          _ ≤ R_fix⁻¹ * ‖z‖ := mul_le_mul_of_nonneg_left hz hRinv.le
      linarith
    rw [hψ₀_fix _ hge1, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  refine ⟨ψ, hψ_fix, fun z => ?_, fun j w hw => ?_⟩
  · constructor <;> intro hlt
    · by_contra hge; push Not at hge
      rw [hψ_fix z hge] at hlt; exact lt_irrefl _ (hlt.trans_le hge)
    · by_contra hge; push Not at hge
      have hfix := hψ_fix (ψ.toEquiv z) hge
      have hzEq : ψ.toEquiv z = z := ψ.toEquiv.injective hfix
      rw [hzEq] at hge; exact lt_irrefl _ (hlt.trans_le hge)
  · change R_fix • ψ₀.toEquiv (R_fix⁻¹ • (v j + ρ j • w)) = u j + δ j • w
    have hin : R_fix⁻¹ • (v j + ρ j • w) = v' j + ρ' j • w := by
      simp only [smul_add, smul_smul, v', ρ']
    rw [hin, hψ₀_map j w hw]
    simp only [smul_add, smul_smul, u', δ', mul_inv_cancel₀ hR.ne', one_smul, ← mul_assoc, one_mul]

/-- **Universal Outer-Annulus 2D Multi-Disc Moving Diffeomorphism**:
For ANY `1 ≤ g`, ANY source radius `0 < R_src < 1` with `∀ j, ‖u j‖ + δ j < R_src`, and ANY
target outer-collar radius `1/4 < R_out < 1` (e.g. `R_out = 1/2` OR `R_out = 3/4`), constructs
`ψ : SmoothEucDiffeo 2` such that:
1. `ψ` fixes `{(1 + max R_out R_src) / 2 ≤ ‖z‖}` pointwise (hence fixes `S¹` and `{1 ≤ ‖z‖}`),
2. `ψ` maps `{R_out ≤ ‖z‖ < 1}` **into** `{R_src ≤ ‖w‖ < 1}`,
3. `ψ` maps every canonical puncture disc `(punctureCenter g j, punctureRadius g)` affinely onto
   `(u j, δ j)`! -/
theorem sub24_07B_exists_2d_disc_moving_diffeo_outerAnnulus {g : ℕ} (hg : 1 ≤ g)
    {R_src R_out : ℝ} (hRsrc0 : 0 < R_src) (hRsrc1 : R_src < 1)
    (hRout_gt : (1 / 4 : ℝ) < R_out) (hRout1 : R_out < 1)
    (u : Fin g → Euc2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j)
    (hu_in : ∀ j, ‖u j‖ + δ j < R_src)
    (hu_disj : Pairwise fun j₁ j₂ => δ j₁ + δ j₂ < ‖u j₁ - u j₂‖) :
    ∃ ψ : SmoothEucDiffeo 2,
      (∀ z : Euc2, (1 + max R_out R_src) / 2 ≤ ‖z‖ → ψ.toEquiv z = z) ∧
      (∀ z : Euc2, R_out ≤ ‖z‖ → R_src ≤ ‖ψ.toEquiv z‖) ∧
      (∀ (j : Fin g) (w : Euc2), ‖w‖ ≤ 1 →
        ψ.toEquiv (punctureCenter g j + punctureRadius g • w) = u j + δ j • w) := by
  have hRout0 : 0 < R_out := by linarith
  let lam : ℝ := R_out / R_src
  have hlam0 : 0 < lam := div_pos hRout0 hRsrc0
  let u₁ : Fin g → Euc2 := fun j => lam • u j
  let δ₁ : Fin g → ℝ := fun j => lam * δ j
  have hδ₁0 : ∀ j, 0 < δ₁ j := fun j => mul_pos hlam0 (hδ0 j)
  have hu₁_in : ∀ j, ‖u₁ j‖ + δ₁ j < R_out := fun j => by
    dsimp only [u₁, δ₁]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam0, ← mul_add]
    calc lam * (‖u j‖ + δ j) < lam * R_src := mul_lt_mul_of_pos_left (hu_in j) hlam0
      _ = R_out := div_mul_cancel₀ R_out hRsrc0.ne'
  have hu₁_disj : Pairwise fun j₁ j₂ => δ₁ j₁ + δ₁ j₂ < ‖u₁ j₁ - u₁ j₂‖ := fun j₁ j₂ hne => by
    dsimp only [u₁, δ₁]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hlam0, ← mul_add]
    exact mul_lt_mul_of_pos_left (hu_disj hne) hlam0
  have hv_in : ∀ j : Fin g, ‖punctureCenter g j‖ + punctureRadius g < R_out := fun j =>
    (punctureCenter_norm_add_radius_lt_quarter hg j).trans hRout_gt
  have hv_disj : Pairwise fun j₁ j₂ : Fin g =>
      punctureRadius g + punctureRadius g < ‖punctureCenter g j₁ - punctureCenter g j₂‖ :=
    fun j₁ j₂ hne => by
      have hsep := punctureCenter_sep hg hne
      have hrad : punctureRadius g = 1 / (16 * (g : ℝ)) := rfl
      have hpos : (0 : ℝ) < 1 / (16 * (g : ℝ)) := by positivity
      rw [hrad] at hsep ⊢; linarith
  obtain ⟨ψ_in, hψin_fix, _, hψin_map⟩ :=
    sub24_07B_exists_2d_disc_moving_diffeo_fixedOutside hRout0 u₁ (punctureCenter g) δ₁
      (fun _ => punctureRadius g) hδ₁0 (fun _ => punctureRadius_pos hg)
      hu₁_in hv_in hu₁_disj hv_disj
  let R_mid : ℝ := (1 + max R_out R_src) / 2
  have hmax_lt : max R_out R_src < R_mid := by
    have hlt1 : max R_out R_src < 1 := max_lt hRout1 hRsrc1
    dsimp only [R_mid]; linarith
  obtain ⟨φ_rad, hφ_fix, hφ_sc⟩ := exists_local_radial_scale_2d (0 : Euc2) hRout0 hRsrc0 hmax_lt
  let ψ : SmoothEucDiffeo 2 := ψ_in.trans φ_rad
  have hRout_le_Rmid : R_out ≤ R_mid := (le_max_left R_out R_src).trans hmax_lt.le
  refine ⟨ψ, fun z hz => ?_, fun z hz => ?_, fun j w hw => ?_⟩
  · change φ_rad.toEquiv (ψ_in.toEquiv z) = z
    rw [hψin_fix z (hRout_le_Rmid.trans hz)]
    exact hφ_fix z (by simpa only [sub_zero] using hz)
  · change R_src ≤ ‖φ_rad.toEquiv (ψ_in.toEquiv z)‖
    rw [hψin_fix z hz]
    by_contra hlt; push Not at hlt
    let z' : Euc2 := (R_out / R_src) • φ_rad.toEquiv z
    have hz'_le : ‖z'‖ ≤ R_out := by
      dsimp only [z']
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hRout0 hRsrc0)]
      calc (R_out / R_src) * ‖φ_rad.toEquiv z‖
          ≤ (R_out / R_src) * R_src := mul_le_mul_of_nonneg_left hlt.le (div_pos hRout0 hRsrc0).le
        _ = R_out := div_mul_cancel₀ R_out hRsrc0.ne'
    have hφz' : φ_rad.toEquiv z' = φ_rad.toEquiv z := by
      have hsc := hφ_sc z' hz'_le
      simp only [zero_add] at hsc
      rw [hsc]
      dsimp only [z']
      rw [smul_smul, div_mul_div_cancel₀ hRout0.ne', div_self hRsrc0.ne', one_smul]
    have hzz' : z' = z := φ_rad.toEquiv.injective hφz'
    have hz'_lt : ‖z'‖ < R_out := by
      dsimp only [z']
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hRout0 hRsrc0)]
      calc (R_out / R_src) * ‖φ_rad.toEquiv z‖
          < (R_out / R_src) * R_src := mul_lt_mul_of_pos_left hlt (div_pos hRout0 hRsrc0)
        _ = R_out := div_mul_cancel₀ R_out hRsrc0.ne'
    rw [hzz'] at hz'_lt
    exact lt_irrefl _ (hz'_lt.trans_le hz)
  · change φ_rad.toEquiv (ψ_in.toEquiv (punctureCenter g j + punctureRadius g • w)) = u j + δ j • w
    rw [hψin_map j w hw]
    have hnorm_le : ‖u₁ j + δ₁ j • w‖ ≤ R_out := by
      have hn2 : ‖δ₁ j • w‖ = δ₁ j * ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδ₁0 j)]
      calc ‖u₁ j + δ₁ j • w‖ ≤ ‖u₁ j‖ + ‖δ₁ j • w‖ := norm_add_le _ _
        _ = ‖u₁ j‖ + δ₁ j * ‖w‖ := by rw [hn2]
        _ ≤ ‖u₁ j‖ + δ₁ j := by nlinarith [hδ₁0 j]
        _ ≤ R_out := (hu₁_in j).le
    have hsc := hφ_sc (u₁ j + δ₁ j • w) hnorm_le
    simp only [zero_add] at hsc
    rw [hsc]
    dsimp only [u₁, δ₁, lam]
    rw [smul_add, smul_smul, smul_smul, ← mul_assoc, div_mul_div_cancel₀ hRout0.ne',
      div_self hRsrc0.ne', one_smul, one_mul]

end FixedOutsideDiscMoving2D

/-! ## Section 3: Outer-Annulus Multi-Puncture `SmoothModelSurfaceStage4D` & Automatic V3B Transport -/

section OuterAnnulusMultiPunctureStage

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Universal Outer-Annulus Multi-Puncture Stage Constructor
(`sub24_07B_ofMultiPuncturedBase_outerAnnulus`)**:
Identical to `SmoothModelSurfaceStage4D.ofMultiPuncturedBase`, except it uses
`sub24_07B_exists_2d_disc_moving_diffeo_outerAnnulus` for ANY `0 < R_src < 1` (containing all
punctures `‖u j‖ + δ j < R_src`) and ANY target outer-collar radius `1/4 < R_out < 1`
(e.g. `R_out = 1/2` or `3/4`), returning the exact `SmoothEucDiffeo 2` `ψ` alongside `S` so that
`S.baseMap (u, v) = F (ψ u, v)`, `S.torusMap = torusMap`, and `R_out ≤ ‖u‖ < 1 → R_src ≤ ‖ψ u‖ < 1`. -/
def sub24_07B_ofMultiPuncturedBase_outerAnnulus
    {K : Set M} {b : FramedDiskBoundary M K}
    {g : ℕ} (hg : 1 ≤ g)
    {R_src R_out : ℝ} (hRsrc0 : 0 < R_src) (hRsrc1 : R_src < 1)
    (hRout_gt : (1 / 4 : ℝ) < R_out) (hRout1 : R_out < 1)
    (u : Fin g → Euc2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j)
    (hu_in : ∀ j, ‖u j‖ + δ j < R_src)
    (hu_disj : Pairwise fun j₁ j₂ => δ j₁ + δ j₂ < ‖u j₁ - u j₂‖)
    (F : Euc4 → M) (UF : Set Euc4)
    (hUF_open : IsOpen UF)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hF_bij : ∀ x ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F x) ∘ F) x))
    (hF_dom : handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖} ⊆ UF)
    (hF_inj : Set.InjOn F (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖}))
    (hF_K : Disjoint (F '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖})) K)
    (hF_b : ∀ p : attachingRegion, F (handleToEuc4 p.1) = b.map p)
    (torusMap : Fin g → Euc4 → M) (torusOpenDom : Fin g → Set Euc4)
    (htor_open : ∀ j, IsOpen (torusOpenDom j))
    (htor_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap j) (torusOpenDom j))
    (htor_bij : ∀ j, ∀ x ∈ torusOpenDom j,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap j x) ∘ torusMap j) x))
    (htor_dom : ∀ j, modelPuncturedTorus4D ⊆ torusOpenDom j)
    (htor_inj : ∀ j, Set.InjOn (torusMap j) modelPuncturedTorus4D)
    (htor_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint (torusMap j₁ '' modelPuncturedTorus4D) (torusMap j₂ '' modelPuncturedTorus4D))
    (htor_K : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) K)
    (seamParam : Fin g → (BoundaryS1 ≃ₜ torusPuncturedBdry))
    (hseam_glue : ∀ (j : Fin g) (p : attachingRegion),
      F (handleToEuc4 (⟨u j + δ j • (p.1.1 : Euc2), by
        rw [mem_closedBall_zero_iff]
        calc ‖u j + δ j • (p.1.1 : Euc2)‖ ≤ ‖u j‖ + ‖δ j • (p.1.1 : Euc2)‖ := norm_add_le _ _
          _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδ0 j),
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := ((hu_in j).trans hRsrc1).le⟩, p.1.2)) =
      torusMap j (torusThickMap
        (seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
        (seamParam j ⟨p.1.1.1, p.2⟩).1.2.1
        p.1.2.1))
    (hbase_inter_torus : ∀ j : Fin g,
      (F '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc2) - u l‖})) ∩
        (torusMap j '' modelPuncturedTorus4D) =
      F '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - u j‖ = δ j}))
    (hseam_open : ∀ (j : Fin g) (p : StandardHandle),
      ‖(p.1 : Euc2) - u j‖ = δ j → (p.2 : Euc2) ∈ OpenD2 →
      ∃ W : Set M, IsOpen W ∧ F (handleToEuc4 p) ∈ W ∧
        W ⊆ F '' (handleToEuc4 '' (handleInterior ∩ {q : StandardHandle | ∀ l : Fin g, δ l < ‖(q.1 : Euc2) - u l‖})) ∪
          (torusMap j '' modelPuncturedTorus4DInt) ∪
          F '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc2) - u j‖ = δ j} ∩ {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2}))) :
    { S : SmoothModelSurfaceStage4D b //
      ∃ (hG : S.toThickened.genus = g) (ψ : SmoothEucDiffeo 2),
        (∀ z : Euc2, (1 + max R_out R_src) / 2 ≤ ‖z‖ → ψ.toEquiv z = z) ∧
        (∀ z : Euc2, R_out ≤ ‖z‖ → R_src ≤ ‖ψ.toEquiv z‖) ∧
        (∀ (j : Fin g) (w : Euc2), ‖w‖ ≤ 1 →
          ψ.toEquiv (punctureCenter g j + punctureRadius g • w) = u j + δ j • w) ∧
        (∀ z : Euc4, S.baseMap z = F (euc2ProdToEuc4 (ψ.toEquiv (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))) ∧
        (∀ j : Fin g, S.torusMap (j.cast hG.symm) = torusMap j) ∧
        S.toThickened.thickening =
          F '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖}) ∪
          ⋃ j : Fin g, torusMap j '' modelPuncturedTorus4D ∧
        (∀ (j : Fin g) (p : attachingRegion),
          (S.toThickened.basisA (j.cast hG.symm)).map p = torusMap j (torusBasisAMap p)) ∧
        (∀ (j : Fin g) (p : attachingRegion),
          (S.toThickened.basisB (j.cast hG.symm)).map p = torusMap j (torusBasisBMap p)) } := by
  have hψ_ex := sub24_07B_exists_2d_disc_moving_diffeo_outerAnnulus hg hRsrc0 hRsrc1 hRout_gt hRout1
    u δ hδ0 hu_in hu_disj
  let ψ : SmoothEucDiffeo 2 := hψ_ex.choose
  have hψ_fix := hψ_ex.choose_spec.1
  have hψ_outer := hψ_ex.choose_spec.2.1
  have hψ_map := hψ_ex.choose_spec.2.2
  have hRmid_lt1 : (1 + max R_out R_src) / 2 < 1 := by
    have hlt1 : max R_out R_src < 1 := max_lt hRout1 hRsrc1
    linarith
  -- 4D lift `Ψ4 (u, v) = (ψ u, v)`
  let Ψ4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (ψ.toEquiv (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let Ψ4Inv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (ψ.toEquiv.symm (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hΨ4_cd : ContDiff ℝ ∞ Ψ4 :=
    euc2ProdToEuc4CLM.contDiff.comp ((ψ.contDiff_toFun.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have hΨ4Inv_cd : ContDiff ℝ ∞ Ψ4Inv :=
    euc2ProdToEuc4CLM.contDiff.comp ((ψ.contDiff_invFun.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have hΨ4_left : ∀ z, Ψ4Inv (Ψ4 z) = z := fun z => by
    dsimp only [Ψ4Inv, Ψ4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, ψ.toEquiv.symm_apply_apply]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hΨ4_bij_fd : ∀ z : Euc4, Function.Bijective (fderiv ℝ Ψ4 z) := fun z => by
    have h1 := (hΨ4_cd.differentiable (by simp)) z
    have h2 := (hΨ4Inv_cd.differentiable (by simp)) (Ψ4 z)
    have hcomp : fderiv ℝ Ψ4Inv (Ψ4 z) ∘L fderiv ℝ Ψ4 z = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z h2 h1]
      have hId : (Ψ4Inv ∘ Ψ4) = id := funext hΨ4_left
      rw [hId, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ Ψ4 z) := fun w₁ w₂ hw => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w₁) hcomp
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w₂) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hw, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hψ_norm_le1 : ∀ z : Euc2, ‖ψ.toEquiv z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := fun z => by
    constructor <;> intro h
    · by_contra hgt; push Not at hgt
      have hfix := hψ_fix z (by linarith)
      rw [hfix] at h; linarith
    · by_contra hgt; push Not at hgt
      have hfix := hψ_fix (ψ.toEquiv z) (by linarith)
      have hzEq : ψ.toEquiv z = z := ψ.toEquiv.injective hfix
      rw [hzEq] at hgt; linarith
  have hψ_norm_lt1 : ∀ z : Euc2, ‖ψ.toEquiv z‖ < 1 ↔ ‖z‖ < 1 := fun z => by
    constructor <;> intro h
    · by_contra hge; push Not at hge
      have hfix := hψ_fix z (by linarith)
      rw [hfix] at h; linarith
    · by_contra hge; push Not at hge
      have hfix := hψ_fix (ψ.toEquiv z) (by linarith)
      have hzEq : ψ.toEquiv z = z := ψ.toEquiv.injective hfix
      rw [hzEq] at hge; linarith
  have hψ_ball_iff : ∀ (j : Fin g) (z : Euc2),
      ‖ψ.toEquiv z - u j‖ < δ j ↔ ‖z - punctureCenter g j‖ < punctureRadius g := fun j z => by
    constructor
    · intro hlt
      let w : Euc2 := (δ j)⁻¹ • (ψ.toEquiv z - u j)
      have hw1 : ‖w‖ < 1 := by
        dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hδ0 j),
          inv_mul_eq_div, div_lt_one (hδ0 j)]; exact hlt
      have hmap := hψ_map j w hw1.le
      have hEq : u j + δ j • w = ψ.toEquiv z := by
        dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ (hδ0 j).ne', one_smul, add_sub_cancel]
      rw [hEq] at hmap
      have hzEq : punctureCenter g j + punctureRadius g • w = z := ψ.toEquiv.injective hmap
      rw [← hzEq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg)]
      nlinarith [punctureRadius_pos hg]
    · intro hlt
      let w : Euc2 := (punctureRadius g)⁻¹ • (z - punctureCenter g j)
      have hw1 : ‖w‖ < 1 := by
        dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos hg),
          inv_mul_eq_div, div_lt_one (punctureRadius_pos hg)]; exact hlt
      have hzEq : punctureCenter g j + punctureRadius g • w = z := by
        dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos hg).ne', one_smul, add_sub_cancel]
      rw [← hzEq, hψ_map j w hw1.le, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hδ0 j)]
      nlinarith [hδ0 j]
  have hψ_sphere_iff : ∀ (j : Fin g) (z : Euc2),
      ‖ψ.toEquiv z - u j‖ = δ j ↔ ‖z - punctureCenter g j‖ = punctureRadius g := fun j z => by
    constructor
    · intro heq
      let w : Euc2 := (δ j)⁻¹ • (ψ.toEquiv z - u j)
      have hw1 : ‖w‖ = 1 := by
        dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hδ0 j), heq, inv_mul_cancel₀ (hδ0 j).ne']
      have hmap := hψ_map j w hw1.le
      have hEq : u j + δ j • w = ψ.toEquiv z := by
        dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ (hδ0 j).ne', one_smul, add_sub_cancel]
      rw [hEq] at hmap
      have hzEq : punctureCenter g j + punctureRadius g • w = z := ψ.toEquiv.injective hmap
      rw [← hzEq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg), hw1, mul_one]
    · intro heq
      let w : Euc2 := (punctureRadius g)⁻¹ • (z - punctureCenter g j)
      have hw1 : ‖w‖ = 1 := by
        dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos hg),
          heq, inv_mul_cancel₀ (punctureRadius_pos hg).ne']
      have hzEq : punctureCenter g j + punctureRadius g • w = z := by
        dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos hg).ne', one_smul, add_sub_cancel]
      rw [← hzEq, hψ_map j w hw1.le, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hδ0 j), hw1, mul_one]
  let baseM : Euc4 → M := F ∘ Ψ4
  let baseDom : Set Euc4 := Ψ4 ⁻¹' UF
  have hbaseDom_open : IsOpen baseDom := hUF_open.preimage hΨ4_cd.continuous
  have hbaseM_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ baseM baseDom :=
    hF_cd.comp hΨ4_cd.contMDiff.contMDiffOn fun _ hz => hz
  have hbaseM_bij : ∀ x ∈ baseDom,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (baseM x) ∘ baseM) x) := fun x hx => by
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (F (Ψ4 x)) ∘ F) (Ψ4 x) := by
      have hcd := hF_cd.contMDiffAt (hUF_open.mem_nhds hx)
      have hch := (contMDiffAt_iff.mp hcd).2
      simpa [modelWithCornersSelf_coe, Function.comp_def] using
        (hch.differentiableWithinAt (by simp)).differentiableAt (by simp [modelWithCornersSelf_coe])
    have h2 : DifferentiableAt ℝ Ψ4 x := (hΨ4_cd.differentiable (by simp)) x
    have hcomp : fderiv ℝ (chartAt Euc4 (baseM x) ∘ baseM) x =
        fderiv ℝ (chartAt Euc4 (F (Ψ4 x)) ∘ F) (Ψ4 x) ∘L fderiv ℝ Ψ4 x :=
      fderiv_comp x h1 h2
    rw [hcomp]
    exact (hF_bij (Ψ4 x) hx).comp (hΨ4_bij_fd x)
  let puncSrc : Set StandardHandle := {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖}
  have hΨ4_punc_img : Ψ4 '' (handleToEuc4 '' puncturedDiscBase g hg) = handleToEuc4 '' puncSrc := by
    ext y; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      let q : StandardHandle := (⟨ψ.toEquiv (p.1 : Euc2),
        mem_closedBall_zero_iff.mpr ((hψ_norm_le1 _).mpr (mem_closedBall_zero_iff.mp p.1.2))⟩, p.2)
      refine ⟨q, fun j => ?_, by simp [Ψ4, handleToEuc4, q]⟩
      exact not_lt.mp fun hlt => not_lt.mpr (hp j) ((hψ_ball_iff j p.1.1).mp hlt)
    · rintro ⟨q, hq, rfl⟩
      let p : StandardHandle := (⟨ψ.toEquiv.symm (q.1 : Euc2),
        mem_closedBall_zero_iff.mpr ((hψ_norm_le1 _).mp (by rw [ψ.toEquiv.apply_symm_apply]; exact mem_closedBall_zero_iff.mp q.1.2))⟩, q.2)
      refine ⟨handleToEuc4 p, ⟨p, fun j => ?_, rfl⟩, ?_⟩
      · exact not_lt.mp fun hlt => not_lt.mpr (hq j) (by
          have h1 := (hψ_ball_iff j (ψ.toEquiv.symm (q.1 : Euc2))).mpr hlt
          rwa [ψ.toEquiv.apply_symm_apply] at h1)
      · simp [Ψ4, handleToEuc4, p]
  have hbase_sub_dom : handleToEuc4 '' puncturedDiscBase g hg ⊆ baseDom := fun z hz =>
    hF_dom (hΨ4_punc_img ▸ ⟨z, hz, rfl⟩)
  have hbase_inj : Set.InjOn baseM (handleToEuc4 '' puncturedDiscBase g hg) := fun x₁ hx₁ x₂ hx₂ hEq => by
    have h1 := hF_inj (hΨ4_punc_img ▸ ⟨x₁, hx₁, rfl⟩) (hΨ4_punc_img ▸ ⟨x₂, hx₂, rfl⟩) hEq
    have := congrArg Ψ4Inv h1; rwa [hΨ4_left, hΨ4_left] at this
  have hbase_img_eq : baseM '' (handleToEuc4 '' puncturedDiscBase g hg) = F '' (handleToEuc4 '' puncSrc) := by
    rw [Set.image_comp, hΨ4_punc_img]
  have hagrees_b : ∀ p : attachingRegion, baseM (handleToEuc4 p.1) = b.map p := fun p => by
    have hfix : ψ.toEquiv (p.1.1 : Euc2) = (p.1.1 : Euc2) :=
      hψ_fix _ (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)
    have hΨp : Ψ4 (handleToEuc4 p.1) = handleToEuc4 p.1 := by
      simp [Ψ4, handleToEuc4, hfix]
    change F (Ψ4 (handleToEuc4 p.1)) = b.map p
    rw [hΨp, hF_b p]
  have hΨ4_seam_img : ∀ j : Fin g,
      Ψ4 '' (handleToEuc4 '' punctureSeam g j) =
        handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - u j‖ = δ j} := fun j => by
    ext y; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      let q : StandardHandle := (⟨ψ.toEquiv (p.1 : Euc2),
        mem_closedBall_zero_iff.mpr ((hψ_norm_le1 _).mpr (mem_closedBall_zero_iff.mp p.1.2))⟩, p.2)
      exact ⟨q, (hψ_sphere_iff j p.1.1).mpr hp, by simp [Ψ4, handleToEuc4, q]⟩
    · rintro ⟨q, hq, rfl⟩
      let p : StandardHandle := (⟨ψ.toEquiv.symm (q.1 : Euc2),
        mem_closedBall_zero_iff.mpr ((hψ_norm_le1 _).mp (by rw [ψ.toEquiv.apply_symm_apply]; exact mem_closedBall_zero_iff.mp q.1.2))⟩, q.2)
      refine ⟨handleToEuc4 p, ⟨p, (hψ_sphere_iff j (ψ.toEquiv.symm q.1.1)).mp (by rwa [ψ.toEquiv.apply_symm_apply]), rfl⟩,
        by simp [Ψ4, handleToEuc4, p]⟩
  have hseam_glue' : ∀ (j : Fin g) (p : attachingRegion),
      baseM (handleToEuc4 (punctureSeamMap g hg j p)) =
        torusMap j (torusThickMap
          (seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
          (seamParam j ⟨p.1.1.1, p.2⟩).1.2.1
          p.1.2.1) := fun j p => by
    change F (Ψ4 (handleToEuc4 (punctureSeamMap g hg j p))) = _
    have hmap : ψ.toEquiv (punctureCenter g j + punctureRadius g • (p.1.1 : Euc2)) = u j + δ j • (p.1.1 : Euc2) :=
      hψ_map j (p.1.1 : Euc2) (mem_sphere_zero_iff_norm.mp p.2).le
    have hΨeq : Ψ4 (handleToEuc4 (punctureSeamMap g hg j p)) =
        handleToEuc4 (⟨u j + δ j • (p.1.1 : Euc2), by
          rw [mem_closedBall_zero_iff]
          calc ‖u j + δ j • (p.1.1 : Euc2)‖ ≤ ‖u j‖ + ‖δ j • (p.1.1 : Euc2)‖ := norm_add_le _ _
            _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδ0 j),
                mem_sphere_zero_iff_norm.mp p.2, mul_one]
            _ ≤ 1 := ((hu_in j).trans hRsrc1).le⟩, p.1.2) := by
      simp [Ψ4, handleToEuc4, punctureSeamMap, hmap]
    rw [hΨeq]; exact hseam_glue j p
  have hbase_inter_torus' : ∀ j : Fin g,
      (baseM '' (handleToEuc4 '' puncturedDiscBase g hg)) ∩ (torusMap j '' modelPuncturedTorus4D) =
        baseM '' (handleToEuc4 '' punctureSeam g j) := fun j => by
    rw [hbase_img_eq, hbase_inter_torus j, Set.image_comp, hΨ4_seam_img j]
  let thickSet : Set M :=
    baseM '' (handleToEuc4 '' puncturedDiscBase g hg) ∪ ⋃ j : Fin g, torusMap j '' modelPuncturedTorus4D
  have hcpt_t : IsCompact modelPuncturedTorus4D := by
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
    have hcl : IsClosed torusPunctured2D :=
      isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
         (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    have hcont : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
        torusThickMap p.1.1.1 p.1.2.1 p.2.1) := by
      unfold torusThickMap
      exact contDiff_euc2ProdToEuc4.continuous.comp
        (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
         ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
    exact (hcl.isCompact.prod isCompact_univ).image hcont
  have hthick_cpt : IsCompact thickSet :=
    (((isCompact_puncturedDiscBase g hg).image isEmbedding_handleToEuc4.continuous).image_of_continuousOn
        (hbaseM_cd.continuousOn.mono hbase_sub_dom)).union
      (isCompact_iUnion fun j => hcpt_t.image_of_continuousOn ((htor_cd j).continuousOn.mono (htor_dom j)))
  have hthick_K : Disjoint thickSet K :=
    Disjoint.union_left (hbase_img_eq ▸ hF_K) (disjoint_iUnion_left.mpr htor_K)
  let intSet' : Set M :=
    baseM '' (handleToEuc4 '' (handleInterior ∩
      {p : StandardHandle | ∀ j : Fin g, punctureRadius g < ‖(p.1 : Euc2) - punctureCenter g j‖})) ∪
    (⋃ j : Fin g, torusMap j '' modelPuncturedTorus4DInt) ∪
    (⋃ j : Fin g, baseM '' (handleToEuc4 ''
      (punctureSeam g j ∩ {p : StandardHandle | (p.2 : Euc2) ∈ OpenD2})))
  have hΨ4_baseInt_img :
      Ψ4 '' (handleToEuc4 '' (handleInterior ∩
        {p : StandardHandle | ∀ j : Fin g, punctureRadius g < ‖(p.1 : Euc2) - punctureCenter g j‖})) =
      handleToEuc4 '' (handleInterior ∩ {q : StandardHandle | ∀ l : Fin g, δ l < ‖(q.1 : Euc2) - u l‖}) := by
    ext y; constructor
    · rintro ⟨_, ⟨p, ⟨⟨hp1, hp2⟩, hpr⟩, rfl⟩, rfl⟩
      let q : StandardHandle := (⟨ψ.toEquiv p.1.1,
        mem_closedBall_zero_iff.mpr ((hψ_norm_le1 _).mpr (mem_closedBall_zero_iff.mp p.1.2))⟩, p.2)
      refine ⟨q, ⟨⟨mem_ball_zero_iff.mpr ((hψ_norm_lt1 _).mpr (mem_ball_zero_iff.mp hp1)), hp2⟩, fun l => ?_⟩,
        by simp [Ψ4, handleToEuc4, q]⟩
      have hge : δ l ≤ ‖ψ.toEquiv p.1.1 - u l‖ :=
        not_lt.mp fun hlt => not_lt.mpr (hpr l).le ((hψ_ball_iff l p.1.1).mp hlt)
      have hne : ‖ψ.toEquiv p.1.1 - u l‖ ≠ δ l := fun heq =>
        (hpr l).ne' ((hψ_sphere_iff l p.1.1).mp heq)
      exact lt_of_le_of_ne hge hne.symm
    · rintro ⟨q, ⟨⟨hq1, hq2⟩, hqr⟩, rfl⟩
      let p : StandardHandle := (⟨ψ.toEquiv.symm q.1.1,
        mem_closedBall_zero_iff.mpr ((hψ_norm_le1 _).mp (by rw [ψ.toEquiv.apply_symm_apply]; exact mem_closedBall_zero_iff.mp q.1.2))⟩, q.2)
      refine ⟨handleToEuc4 p, ⟨p, ⟨⟨mem_ball_zero_iff.mpr ((hψ_norm_lt1 _).mp (by rw [ψ.toEquiv.apply_symm_apply]; exact mem_ball_zero_iff.mp hq1)), hq2⟩, fun l => ?_⟩, rfl⟩,
        by simp [Ψ4, handleToEuc4, p]⟩
      have hge : punctureRadius g ≤ ‖ψ.toEquiv.symm q.1.1 - punctureCenter g l‖ :=
        not_lt.mp fun hlt => not_lt.mpr (hqr l).le (by
          have := (hψ_ball_iff l (ψ.toEquiv.symm q.1.1)).mpr hlt; rwa [ψ.toEquiv.apply_symm_apply] at this)
      have hne : ‖ψ.toEquiv.symm q.1.1 - punctureCenter g l‖ ≠ punctureRadius g := fun heq =>
        (hqr l).ne' (by have := (hψ_sphere_iff l (ψ.toEquiv.symm q.1.1)).mpr heq; rwa [ψ.toEquiv.apply_symm_apply] at this)
      exact lt_of_le_of_ne hge hne.symm
  have hΨ4_seamOpen_img : ∀ j : Fin g,
      Ψ4 '' (handleToEuc4 '' (punctureSeam g j ∩ {p : StandardHandle | (p.2 : Euc2) ∈ OpenD2})) =
      handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc2) - u j‖ = δ j} ∩ {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2}) := fun j => by
    ext y; constructor
    · rintro ⟨_, ⟨p, ⟨hps, hpv⟩, rfl⟩, rfl⟩
      let q : StandardHandle := (⟨ψ.toEquiv p.1.1,
        mem_closedBall_zero_iff.mpr ((hψ_norm_le1 _).mpr (mem_closedBall_zero_iff.mp p.1.2))⟩, p.2)
      exact ⟨q, ⟨(hψ_sphere_iff j p.1.1).mpr hps, hpv⟩, by simp [Ψ4, handleToEuc4, q]⟩
    · rintro ⟨q, ⟨hqs, hqv⟩, rfl⟩
      let p : StandardHandle := (⟨ψ.toEquiv.symm q.1.1,
        mem_closedBall_zero_iff.mpr ((hψ_norm_le1 _).mp (by rw [ψ.toEquiv.apply_symm_apply]; exact mem_closedBall_zero_iff.mp q.1.2))⟩, q.2)
      exact ⟨handleToEuc4 p, ⟨p, ⟨(hψ_sphere_iff j (ψ.toEquiv.symm q.1.1)).mp (by rwa [ψ.toEquiv.apply_symm_apply]), hqv⟩, rfl⟩,
        by simp [Ψ4, handleToEuc4, p]⟩
  have hint_open : IsOpen intSet' := by
    have hopen_baseInt : IsOpen (baseM '' (handleToEuc4 '' (handleInterior ∩
        {p : StandardHandle | ∀ j : Fin g, punctureRadius g < ‖(p.1 : Euc2) - punctureCenter g j‖}))) := by
      let W0 : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 ∧
        ∀ j : Fin g, punctureRadius g < ‖(euc4ToEuc2Prod z).1 - punctureCenter g j‖}
      have hW0_open : IsOpen W0 := by
        have hEq : W0 = {z : Euc4 | ‖euc4FstCLM z‖ < 1} ∩ ({z : Euc4 | ‖euc4SndCLM z‖ < 1} ∩
            ⋂ j : Fin g, {z : Euc4 | punctureRadius g < ‖euc4FstCLM z - punctureCenter g j‖}) := by
          ext z; simp [W0, euc4FstCLM, euc4SndCLM]
        rw [hEq]
        exact (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
          ((isOpen_lt euc4SndCLM.continuous.norm continuous_const).inter
            (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
              (euc4FstCLM.continuous.sub continuous_const).norm))
      have hW0_eq : handleToEuc4 '' (handleInterior ∩
          {p : StandardHandle | ∀ j : Fin g, punctureRadius g < ‖(p.1 : Euc2) - punctureCenter g j‖}) = W0 := by
        ext z; constructor
        · rintro ⟨p, ⟨⟨hp1, hp2⟩, hpr⟩, rfl⟩
          exact ⟨by simpa [handleToEuc4] using mem_ball_zero_iff.mp hp1,
            by simpa [handleToEuc4] using mem_ball_zero_iff.mp hp2,
            fun j => by simpa [handleToEuc4] using hpr j⟩
        · rintro ⟨hz1, hz2, hzr⟩
          let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz1.le⟩,
            ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz2.le⟩)
          exact ⟨p, ⟨⟨mem_ball_zero_iff.mpr hz1, mem_ball_zero_iff.mpr hz2⟩, hzr⟩,
            euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      have hW0_sub : W0 ⊆ baseDom := by
        rw [← hW0_eq]
        exact (Set.image_mono (show handleInterior ∩
          {p : StandardHandle | ∀ j : Fin g, punctureRadius g < ‖(p.1 : Euc2) - punctureCenter g j‖} ⊆
          puncturedDiscBase g hg from fun p hp j => (hp.2 j).le)).trans hbase_sub_dom
      rw [hW0_eq]
      exact isOpen_image_of_contMDiffOn_bijective_fderiv hbaseDom_open hbaseM_cd hbaseM_bij hW0_open hW0_sub
    have hopen_torInt : ∀ j : Fin g, IsOpen (torusMap j '' modelPuncturedTorus4DInt) := fun j => by
      let Wt : Set Euc4 := {z : Euc4 |
        (3 / 4 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧
        (3 / 4 : ℝ) < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 5 / 4 ∧
        (4 * (‖(euc4ToEuc2Prod z).1‖ - 1)) ^ 2 + (4 * (‖(euc4ToEuc2Prod z).2‖ - 1)) ^ 2 < 1 ∧
        (1 / 16 : ℝ) < ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1 - torusBaseE0‖ ^ 2 +
          ‖‖(euc4ToEuc2Prod z).2‖⁻¹ • (euc4ToEuc2Prod z).2 - torusBaseE0‖ ^ 2}
      have hWt_eq : modelPuncturedTorus4DInt = Wt := by
        ext z; constructor
        · rintro ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv_open⟩, rfl⟩
          have hvlt : ‖(v : Euc2)‖ < 1 := mem_ball_zero_iff.mp hv_open
          have hvsq : (v : Euc2) 0 ^ 2 + (v : Euc2) 1 ^ 2 < 1 := by
            rw [← euc2_norm_sq_expand]; nlinarith [norm_nonneg (v : Euc2)]
          have hv0_abs : |(v : Euc2) 0| < 1 := by
            rw [abs_lt]; constructor <;> nlinarith [sq_nonneg ((v : Euc2) 1)]
          have hv1_abs : |(v : Euc2) 1| < 1 := by
            rw [abs_lt]; constructor <;> nlinarith [sq_nonneg ((v : Euc2) 0)]
          have hr0 : 0 < 1 + (1 / 4 : ℝ) * (v : Euc2) 0 := by linarith [(abs_lt.mp hv0_abs).1]
          have hr1 : 0 < 1 + (1 / 4 : ℝ) * (v : Euc2) 1 := by linarith [(abs_lt.mp hv1_abs).1]
          have hn1 : ‖(1 + (1 / 4 : ℝ) * (v : Euc2) 0) • (θ : Euc2)‖ = 1 + (1 / 4 : ℝ) * (v : Euc2) 0 := by
            rw [norm_smul, Real.norm_of_nonneg hr0.le, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
          have hn2 : ‖(1 + (1 / 4 : ℝ) * (v : Euc2) 1) • (φ : Euc2)‖ = 1 + (1 / 4 : ℝ) * (v : Euc2) 1 := by
            rw [norm_smul, Real.norm_of_nonneg hr1.le, mem_sphere_zero_iff_norm.mp φ.2, mul_one]
          have hu1 : (1 + (1 / 4 : ℝ) * (v : Euc2) 0)⁻¹ • ((1 + (1 / 4 : ℝ) * (v : Euc2) 0) • (θ : Euc2)) = θ.1 := by
            rw [smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
          have hu2 : (1 + (1 / 4 : ℝ) * (v : Euc2) 1)⁻¹ • ((1 + (1 / 4 : ℝ) * (v : Euc2) 1) • (φ : Euc2)) = φ.1 := by
            rw [smul_smul, inv_mul_cancel₀ hr1.ne', one_smul]
          simp only [Wt, Set.mem_ofPred_eq, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, hn1, hn2, hu1, hu2]
          refine ⟨by linarith [(abs_lt.mp hv0_abs).1], by linarith [(abs_lt.mp hv0_abs).2],
            by linarith [(abs_lt.mp hv1_abs).1], by linarith [(abs_lt.mp hv1_abs).2], ?_, hq⟩
          have hcalc : (4 * (1 + 1 / 4 * (v : Euc2) 0 - 1)) ^ 2 + (4 * (1 + 1 / 4 * (v : Euc2) 1 - 1)) ^ 2 =
              (v : Euc2) 0 ^ 2 + (v : Euc2) 1 ^ 2 := by ring
          linarith
        · rintro ⟨h1lo, h1hi, h2lo, h2hi, hvsq, hq⟩
          have h1pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
          have h2pos : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith
          let θ : BoundaryS1 := ⟨‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1,
            mem_sphere_zero_iff_norm.mpr (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1pos, inv_mul_cancel₀ h1pos.ne'])⟩
          let φ : BoundaryS1 := ⟨‖(euc4ToEuc2Prod z).2‖⁻¹ • (euc4ToEuc2Prod z).2,
            mem_sphere_zero_iff_norm.mpr (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2pos, inv_mul_cancel₀ h2pos.ne'])⟩
          let v0 : Euc2 := WithLp.toLp 2 ![4 * (‖(euc4ToEuc2Prod z).1‖ - 1), 4 * (‖(euc4ToEuc2Prod z).2‖ - 1)]
          have hv0_lt : ‖v0‖ < 1 := by
            have hsq : ‖v0‖ ^ 2 < 1 := by rw [euc2_norm_sq_expand]; simpa [v0] using hvsq
            nlinarith [norm_nonneg v0]
          let v : ClosedD2 := ⟨v0, mem_closedBall_zero_iff.mpr hv0_lt.le⟩
          refine ⟨((θ, φ), v), ⟨hq, mem_ball_zero_iff.mpr hv0_lt⟩, ?_⟩
          unfold torusThickMap
          have hc1 : 1 + (1 / 4 : ℝ) * (v : Euc2) 0 = ‖(euc4ToEuc2Prod z).1‖ := by
            change 1 + (1 / 4 : ℝ) * (4 * (‖(euc4ToEuc2Prod z).1‖ - 1)) = ‖(euc4ToEuc2Prod z).1‖; ring
          have hc2 : 1 + (1 / 4 : ℝ) * (v : Euc2) 1 = ‖(euc4ToEuc2Prod z).2‖ := by
            change 1 + (1 / 4 : ℝ) * (4 * (‖(euc4ToEuc2Prod z).2‖ - 1)) = ‖(euc4ToEuc2Prod z).2‖; ring
          dsimp only; rw [hc1, hc2]
          simp only [θ, φ, smul_smul, mul_inv_cancel₀ h1pos.ne', mul_inv_cancel₀ h2pos.ne', one_smul]
          exact euc2ProdToEuc4_euc4ToEuc2Prod z
      have hWt_open : IsOpen Wt := by
        let A : Set Euc4 := {z : Euc4 | (3 / 4 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧
          (3 / 4 : ℝ) < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 5 / 4}
        have hA_open : IsOpen A :=
          (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
            ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
              ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
                (isOpen_lt euc4SndCLM.continuous.norm continuous_const)))
        have hA_cont1 : ContinuousOn (fun z : Euc4 => ‖euc4FstCLM z‖⁻¹ • euc4FstCLM z) A :=
          (euc4FstCLM.continuous.norm.continuousOn.inv₀ fun z hz => by
            change ‖(euc4ToEuc2Prod z).1‖ ≠ 0; linarith [hz.1]).smul euc4FstCLM.continuous.continuousOn
        have hA_cont2 : ContinuousOn (fun z : Euc4 => ‖euc4SndCLM z‖⁻¹ • euc4SndCLM z) A :=
          (euc4SndCLM.continuous.norm.continuousOn.inv₀ fun z hz => by
            change ‖(euc4ToEuc2Prod z).2‖ ≠ 0; linarith [hz.2.2.1]).smul euc4SndCLM.continuous.continuousOn
        have hV1 : IsOpen {z : Euc4 | (4 * (‖euc4FstCLM z‖ - 1)) ^ 2 + (4 * (‖euc4SndCLM z‖ - 1)) ^ 2 < 1} :=
          isOpen_lt (((continuous_const.mul (euc4FstCLM.continuous.norm.sub continuous_const)).pow 2).add
            ((continuous_const.mul (euc4SndCLM.continuous.norm.sub continuous_const)).pow 2)) continuous_const
        have hA_q : ContinuousOn (fun z : Euc4 =>
            ‖‖euc4FstCLM z‖⁻¹ • euc4FstCLM z - torusBaseE0‖ ^ 2 +
            ‖‖euc4SndCLM z‖⁻¹ • euc4SndCLM z - torusBaseE0‖ ^ 2) A :=
          ((hA_cont1.sub continuousOn_const).norm.pow 2).add ((hA_cont2.sub continuousOn_const).norm.pow 2)
        have hEq : Wt = (A ∩ {z : Euc4 | (1 / 16 : ℝ) <
            ‖‖euc4FstCLM z‖⁻¹ • euc4FstCLM z - torusBaseE0‖ ^ 2 +
            ‖‖euc4SndCLM z‖⁻¹ • euc4SndCLM z - torusBaseE0‖ ^ 2}) ∩
            {z : Euc4 | (4 * (‖euc4FstCLM z‖ - 1)) ^ 2 + (4 * (‖euc4SndCLM z‖ - 1)) ^ 2 < 1} := by
          ext z; simp only [Wt, A, Set.mem_inter_iff, Set.mem_ofPred_eq, euc4FstCLM, euc4SndCLM,
            ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
          tauto
        rw [hEq]
        exact (hA_q.isOpen_inter_preimage hA_open isOpen_Ioi).inter hV1
      have hWt_sub : Wt ⊆ torusOpenDom j := by
        rw [← hWt_eq]
        exact (Set.image_mono (show torusPuncturedInt2D ×ˢ {v : ClosedD2 | (v : Euc2) ∈ OpenD2} ⊆
          torusPunctured2D ×ˢ Set.univ from fun p hp => ⟨torusPuncturedInt2D_subset hp.1, trivial⟩)).trans (htor_dom j)
      rw [hWt_eq]
      exact isOpen_image_of_contMDiffOn_bijective_fderiv (htor_open j) (htor_cd j) (htor_bij j) hWt_open hWt_sub
    rw [isOpen_iff_mem_nhds]
    rintro y ((hy | hy) | hy)
    · exact Filter.mem_of_superset (hopen_baseInt.mem_nhds hy) (subset_union_of_subset_left subset_union_left _)
    · rcases mem_iUnion.mp hy with ⟨j, hyj⟩
      exact Filter.mem_of_superset ((hopen_torInt j).mem_nhds hyj)
        (subset_union_of_subset_left (subset_union_of_subset_right
          (subset_iUnion (fun l : Fin g => torusMap l '' modelPuncturedTorus4DInt) j) _) _)
    · rcases mem_iUnion.mp hy with ⟨j, _, ⟨p, ⟨hps, hpv⟩, rfl⟩, rfl⟩
      let q : StandardHandle := (⟨ψ.toEquiv p.1.1,
        mem_closedBall_zero_iff.mpr ((hψ_norm_le1 _).mpr (mem_closedBall_zero_iff.mp p.1.2))⟩, p.2)
      have hqs : ‖(q.1 : Euc2) - u j‖ = δ j := (hψ_sphere_iff j p.1.1).mpr hps
      obtain ⟨W, hW_open, hFqW, hW_sub⟩ := hseam_open j q hqs hpv
      have hFq_eq : F (handleToEuc4 q) = baseM (handleToEuc4 p) := by
        change F (handleToEuc4 q) = F (Ψ4 (handleToEuc4 p))
        congr 1; simp [Ψ4, handleToEuc4, q]
      refine Filter.mem_of_superset (hW_open.mem_nhds (hFq_eq ▸ hFqW)) (hW_sub.trans ?_)
      rintro z ((hz | hz) | hz)
      · exact Or.inl (Or.inl (by rwa [Set.image_comp, hΨ4_baseInt_img]))
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hz⟩))
      · exact Or.inr (mem_iUnion.mpr ⟨j, by rwa [Set.image_comp, hΨ4_seamOpen_img j]⟩)
  have hint_sub_thick : intSet' ⊆ thickSet := by
    rintro y ((⟨z, ⟨p, hp, rfl⟩, rfl⟩ | hy) | hy)
    · exact Or.inl ⟨handleToEuc4 p, ⟨p, fun j => (hp.2 j).le, rfl⟩, rfl⟩
    · rcases mem_iUnion.mp hy with ⟨j, z, ⟨q, ⟨hq, -⟩, rfl⟩, rfl⟩
      exact Or.inr (mem_iUnion.mpr ⟨j, _, ⟨q, ⟨torusPuncturedInt2D_subset hq, trivial⟩, rfl⟩, rfl⟩)
    · rcases mem_iUnion.mp hy with ⟨j, z, ⟨p, ⟨hps, -⟩, rfl⟩, rfl⟩
      exact Or.inl ⟨handleToEuc4 p, ⟨p, punctureSeam_subset_puncturedDiscBase hg j hps, rfl⟩, rfl⟩
  let coreSet : Set M :=
    baseM '' (handleToEuc4 '' (puncturedDiscBase g hg ∩ {q : StandardHandle | (q.2 : Euc2) = 0})) ∪
    ⋃ j : Fin g, torusMap j '' modelPuncturedTorusCore
  have hcore_sub_thick : coreSet ⊆ thickSet :=
    union_subset (subset_union_of_subset_left (Set.image_mono (Set.image_mono inter_subset_left)) _)
      (subset_union_of_subset_right (iUnion_mono fun j => Set.image_mono (by
        rintro _ ⟨q, hq, rfl⟩; exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩)) _)
  have hcore_cpt : IsCompact coreSet := by
    have hcpt_b : IsCompact (handleToEuc4 '' (puncturedDiscBase g hg ∩ {q : StandardHandle | (q.2 : Euc2) = 0})) :=
      ((isCompact_puncturedDiscBase g hg).inter_right
        (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)).image
        isEmbedding_handleToEuc4.continuous
    have hcpt_tc : IsCompact modelPuncturedTorusCore := by
      have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
      have hcl : IsClosed torusPunctured2D :=
        isClosed_le continuous_const
          ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
           (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
      have hcont : Continuous (fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) := by
        unfold torusThickMap; simp only [PiLp.zero_apply, mul_zero, add_zero, one_smul]
        exact contDiff_euc2ProdToEuc4.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
      exact hcl.isCompact.image hcont
    exact (hcpt_b.image_of_continuousOn (hbaseM_cd.continuousOn.mono
        ((Set.image_mono inter_subset_left).trans hbase_sub_dom))).union
      (isCompact_iUnion fun j => hcpt_tc.image_of_continuousOn ((htor_cd j).continuousOn.mono
        ((show modelPuncturedTorusCore ⊆ modelPuncturedTorus4D from by
          rintro _ ⟨q, hq, rfl⟩; exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩).trans
          (htor_dom j))))
  have hcore_trace : IsSmooth2DTrace coreSet := by
    have hbase_trace : IsSmooth2DTrace (baseM '' (handleToEuc4 '' (puncturedDiscBase g hg ∩
        {q : StandardHandle | (q.2 : Euc2) = 0}))) := by
      let emb0 : Euc2 → Euc4 := fun x => euc2ProdToEuc4 (x, 0)
      have hemb0_cd : ContDiff ℝ ∞ emb0 := contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)
      let Ab : Set Euc2 := {x : Euc2 | ‖x‖ ≤ 1 ∧ ∀ j : Fin g, punctureRadius g ≤ ‖x - punctureCenter g j‖}
      have hAb_eq : baseM '' (handleToEuc4 '' (puncturedDiscBase g hg ∩ {q : StandardHandle | (q.2 : Euc2) = 0})) =
          (baseM ∘ emb0) '' Ab := by
        ext y; constructor
        · rintro ⟨_, ⟨q, ⟨hqp, hqv⟩, rfl⟩, rfl⟩
          refine ⟨q.1.1, ⟨mem_closedBall_zero_iff.mp q.1.2, hqp⟩, ?_⟩
          change baseM (euc2ProdToEuc4 (q.1.1, 0)) = baseM (handleToEuc4 q)
          unfold handleToEuc4; rw [show (q.2 : Euc2) = 0 from hqv]
        · rintro ⟨x, ⟨hx1, hxp⟩, rfl⟩
          let q : StandardHandle := (⟨x, mem_closedBall_zero_iff.mpr hx1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
          exact ⟨handleToEuc4 q, ⟨q, ⟨hxp, rfl⟩, rfl⟩, rfl⟩
      have hAb_sub : Ab ⊆ emb0 ⁻¹' baseDom := fun x hx =>
        hbase_sub_dom ⟨(⟨x, mem_closedBall_zero_iff.mpr hx.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩), hx.2, rfl⟩
      rw [hAb_eq]
      exact isSmooth2DTrace_of_contMDiffOn_euc2 (hbaseDom_open.preimage hemb0_cd.continuous) hAb_sub
        (hbaseM_cd.comp hemb0_cd.contMDiff.contMDiffOn fun _ hz => hz)
    have htor_trace : ∀ j : Fin g, IsSmooth2DTrace (torusMap j '' modelPuncturedTorusCore) := fun j => by
      let paramT : Euc2 → Euc4 := fun t =>
        torusThickMap (rotAngle2D (t 0) torusBaseE0) (rotAngle2D (t 1) torusBaseE0) 0
      have hparamT_cd : ContDiff ℝ ∞ paramT := by
        unfold paramT torusThickMap; simp only [PiLp.zero_apply, mul_zero, add_zero, one_smul]
        exact contDiff_euc2ProdToEuc4.comp
          ((contDiff_rotAngle2D_base.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).prodMk
           (contDiff_rotAngle2D_base.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))
      let At : Set Euc2 := paramT ⁻¹' modelPuncturedTorusCore
      have hAt_sub : At ⊆ paramT ⁻¹' torusOpenDom j := fun t ht => htor_dom j (by
        rcases ht with ⟨q, hq, hEq⟩
        exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, hEq⟩)
      have hAt_eq : torusMap j '' modelPuncturedTorusCore = (torusMap j ∘ paramT) '' At := by
        ext y; constructor
        · rintro ⟨_, ⟨⟨θ, φ⟩, hq, rfl⟩, rfl⟩
          have hex : ∀ x : BoundaryS1, ∃ a : ℝ, rotAngle2D a torusBaseE0 = (x : Euc2) := fun x => by
            let z : ℂ := ⟨(x : Euc2) 0, (x : Euc2) 1⟩
            have hzn : ‖z‖ = 1 := by
              have h1 := EuclideanSpace.norm_sq_eq (x : Euc2)
              rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.mp x.2] at h1
              simp only [Real.norm_eq_abs, sq_abs] at h1
              have h2 : ‖z‖ ^ 2 = ((x : Euc2) 0) ^ 2 + ((x : Euc2) 1) ^ 2 := by
                rw [Complex.sq_norm, Complex.normSq_apply]; simp [z, sq]
              nlinarith [norm_nonneg z]
            refine ⟨z.arg, ?_⟩
            ext i; fin_cases i
            · simpa [rotAngle2D, torusBaseE0, z, hzn] using
                Complex.cos_arg (show z ≠ 0 by intro h; rw [h, norm_zero] at hzn; norm_num at hzn)
            · simpa [rotAngle2D, torusBaseE0, z, hzn] using Complex.sin_arg z
          obtain ⟨a, ha⟩ := hex θ; obtain ⟨c, hc⟩ := hex φ
          let t : Euc2 := WithLp.toLp 2 ![a, c]
          have htEq : paramT t = torusThickMap θ.1 φ.1 0 := by
            simp only [paramT, t, Matrix.cons_val_zero, Matrix.cons_val_one, ha, hc]
          exact ⟨t, ⟨(θ, φ), hq, htEq.symm⟩, by simp [htEq]⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨paramT t, ht, rfl⟩
      rw [hAt_eq]
      exact isSmooth2DTrace_of_contMDiffOn_euc2 ((htor_open j).preimage hparamT_cd.continuous) hAt_sub
        ((htor_cd j).comp hparamT_cd.contMDiff.contMDiffOn fun _ hz => hz)
    have hUnion_eq : (⋃ j : Fin g, torusMap j '' modelPuncturedTorusCore) =
        ⋃ j ∈ (Finset.univ : Finset (Fin g)), torusMap j '' modelPuncturedTorusCore := by ext y; simp
    exact hbase_trace.union (hUnion_eq ▸ isSmooth2DTrace_biUnion_finset Finset.univ fun j _ => htor_trace j)
  have hTB := torusBasis_mem_and_disjoint
  have hTE := isEmbedding_torusBasisMap
  have htor_emb : ∀ j : Fin g, Topology.IsEmbedding (modelPuncturedTorus4D.domRestrict (torusMap j)) := fun j => by
    have : CompactSpace modelPuncturedTorus4D := isCompact_iff_compactSpace.mp hcpt_t
    exact ((((htor_cd j).continuousOn.mono (htor_dom j)).domRestrict).isClosedEmbedding
      (Set.injOn_iff_injective.mp (htor_inj j))).isEmbedding
  let basisA' : Fin g → FramedDiskBoundary M K := fun j =>
    { map := fun p => torusMap j (torusBasisAMap p)
      isEmbedding := by
        let gA : attachingRegion → modelPuncturedTorus4D := fun p => ⟨torusBasisAMap p, (hTB.1 p).1⟩
        have hgA_emb : Topology.IsEmbedding gA := (Topology.IsEmbedding.subtypeVal.of_comp_iff).mp hTE.1
        exact (htor_emb j).comp hgA_emb
      disjoint_obstacle := (htor_K j).mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨torusBasisAMap p, (hTB.1 p).1, rfl⟩) }
  let basisB' : Fin g → FramedDiskBoundary M K := fun j =>
    { map := fun p => torusMap j (torusBasisBMap p)
      isEmbedding := by
        let gB : attachingRegion → modelPuncturedTorus4D := fun p => ⟨torusBasisBMap p, (hTB.2.1 p).1⟩
        have hgB_emb : Topology.IsEmbedding gB := (Topology.IsEmbedding.subtypeVal.of_comp_iff).mp hTE.2
        exact (htor_emb j).comp hgB_emb
      disjoint_obstacle := (htor_K j).mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨torusBasisBMap p, (hTB.2.1 p).1, rfl⟩) }
  have htor_not_int : ∀ (j : Fin g) {z : Euc4}, z ∈ modelPuncturedTorus4D →
      z ∉ modelPuncturedTorus4DInt →
      z ∉ (fun q : BoundaryS1 × BoundaryS1 × ClosedD2 =>
        torusThickMap q.1.1 q.2.1.1 q.2.2.1) '' {q | (q.1, q.2.1) ∈ torusPuncturedBdry} →
      torusMap j z ∉ intSet' := by
    intro j z hz_tor hz_nint hz_nbd
    rintro ((⟨x, ⟨p, ⟨⟨hp1, hp2⟩, hpr⟩, rfl⟩, hEq⟩ | hy) | hy)
    · have hmem : torusMap j z ∈ (baseM '' (handleToEuc4 '' puncturedDiscBase g hg)) ∩
          (torusMap j '' modelPuncturedTorus4D) :=
        ⟨⟨handleToEuc4 p, ⟨p, fun l => (hpr l).le, rfl⟩, hEq⟩, ⟨z, hz_tor, rfl⟩⟩
      rw [hbase_inter_torus' j] at hmem
      rcases hmem with ⟨_, ⟨p', hp's, rfl⟩, hEq'⟩
      have hp_eq := hbase_inj ⟨p, fun l => (hpr l).le, rfl⟩
        ⟨p', punctureSeam_subset_puncturedDiscBase hg j hp's, rfl⟩ (hEq.trans hEq'.symm)
      have hpp := isEmbedding_handleToEuc4.injective hp_eq
      subst hpp; exact (hpr j).ne' hp's
    · rcases mem_iUnion.mp hy with ⟨j', z', hz'int, hEq⟩
      by_cases hjj : j' = j
      · subst hjj
        have hz'tor : z' ∈ modelPuncturedTorus4D := by
          rcases hz'int with ⟨q, ⟨hq, -⟩, rfl⟩; exact ⟨q, ⟨torusPuncturedInt2D_subset hq, trivial⟩, rfl⟩
        exact hz_nint (htor_inj j' hz'tor hz_tor hEq ▸ hz'int)
      · exact Set.disjoint_left.mp (htor_pw hjj)
          ⟨z', (by rcases hz'int with ⟨q, ⟨hq, -⟩, rfl⟩; exact ⟨q, ⟨torusPuncturedInt2D_subset hq, trivial⟩, rfl⟩), hEq⟩
          ⟨z, hz_tor, rfl⟩
    · rcases mem_iUnion.mp hy with ⟨j', _, ⟨p', ⟨hp's, -⟩, rfl⟩, hEq⟩
      let θ' : BoundaryS1 := ⟨(punctureRadius g)⁻¹ • ((p'.1 : Euc2) - punctureCenter g j'),
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos hg),
            hp's, inv_mul_cancel₀ (punctureRadius_pos hg).ne'])⟩
      let q_att : attachingRegion := ⟨(⟨θ'.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp θ'.2).le⟩, p'.2), θ'.2⟩
      have hp'_eq : punctureSeamMap g hg j' q_att = p' := by
        apply Prod.ext
        · apply Subtype.ext; change punctureCenter g j' + punctureRadius g • θ'.1 = p'.1.1
          dsimp only [θ']; rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos hg).ne', one_smul, add_sub_cancel]
        · rfl
      rw [← hp'_eq, hseam_glue' j' q_att] at hEq
      have hz'_tor : torusThickMap (seamParam j' ⟨q_att.1.1.1, q_att.2⟩).1.1.1
          (seamParam j' ⟨q_att.1.1.1, q_att.2⟩).1.2.1 q_att.1.2.1 ∈ modelPuncturedTorus4D :=
        ⟨((seamParam j' ⟨q_att.1.1.1, q_att.2⟩).1, q_att.1.2),
          ⟨(seamParam j' ⟨q_att.1.1.1, q_att.2⟩).2.ge, trivial⟩, rfl⟩
      by_cases hjj : j' = j
      · subst hjj
        have hz_eq := htor_inj j' hz'_tor hz_tor hEq
        exact hz_nbd ⟨((seamParam j' ⟨q_att.1.1.1, q_att.2⟩).1.1,
          (seamParam j' ⟨q_att.1.1.1, q_att.2⟩).1.2, q_att.1.2),
          (seamParam j' ⟨q_att.1.1.1, q_att.2⟩).2, hz_eq⟩
      · exact Set.disjoint_left.mp (htor_pw hjj) ⟨_, hz'_tor, hEq⟩ ⟨z, hz_tor, rfl⟩
  have hbasisA_bdry : ∀ j : Fin g, Set.range (basisA' j).map ⊆ torusMap j '' modelPuncturedTorus4D \ intSet' := fun j => by
    rintro _ ⟨p, rfl⟩
    exact ⟨⟨torusBasisAMap p, (hTB.1 p).1, rfl⟩, htor_not_int j (hTB.1 p).1 (hTB.1 p).2.1 (hTB.1 p).2.2⟩
  have hbasisB_bdry : ∀ j : Fin g, Set.range (basisB' j).map ⊆ torusMap j '' modelPuncturedTorus4D \ intSet' := fun j => by
    rintro _ ⟨p, rfl⟩
    exact ⟨⟨torusBasisBMap p, (hTB.2.1 p).1, rfl⟩, htor_not_int j (hTB.2.1 p).1 (hTB.2.1 p).2.1 (hTB.2.1 p).2.2⟩
  let T' : ThickenedSurface4D b :=
    { genus := g
      thickening := thickSet
      isCompact_thickening := hthick_cpt
      disjoint_K := hthick_K
      bdry_subset := by
        rintro _ ⟨p, rfl⟩
        rw [← hagrees_b p]
        refine Or.inl ⟨handleToEuc4 p.1, ⟨p.1, fun j => ?_, rfl⟩, rfl⟩
        by_contra hlt; push Not at hlt
        have h1 := punctureBall_norm_lt_quarter hg j hlt.le
        have h2 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
        linarith
      intSet := intSet'
      isOpen_intSet := hint_open
      intSet_subset := hint_sub_thick
      coreSurface := coreSet
      isCompact_coreSurface := hcore_cpt
      coreSurface_subset := hcore_sub_thick
      isSmooth2DTrace_core := hcore_trace
      core_bdry_subset := by
        rintro _ ⟨x, -, rfl⟩
        let p : attachingRegion := ⟨(boundaryS1ToD2 x, ⟨0, mem_closedBall_self zero_le_one⟩), x.2⟩
        change b.map p ∈ coreSet
        rw [← hagrees_b p]
        refine Or.inl ⟨handleToEuc4 p.1, ⟨p.1, ⟨fun j => ?_, rfl⟩, rfl⟩, rfl⟩
        by_contra hlt; push Not at hlt
        have h1 := punctureBall_norm_lt_quarter hg j hlt.le
        have h2 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
        linarith
      basisA := basisA'
      basisB := basisB'
      basisA_subset := fun j => (hbasisA_bdry j).trans (sdiff_subset.trans
        (subset_union_of_subset_right (subset_iUnion (fun j' => torusMap j' '' modelPuncturedTorus4D) j) _))
      basisB_subset := fun j => (hbasisB_bdry j).trans (sdiff_subset.trans
        (subset_union_of_subset_right (subset_iUnion (fun j' => torusMap j' '' modelPuncturedTorus4D) j) _))
      basis_pairwiseDisjoint := by
        intro x y hxy
        rcases x with j₁ | j₁ <;> rcases y with j₂ | j₂
        · have hne : j₁ ≠ j₂ := fun h => hxy (congrArg Sum.inl h)
          exact (htor_pw hne).mono ((hbasisA_bdry j₁).trans sdiff_subset) ((hbasisA_bdry j₂).trans sdiff_subset)
        · by_cases hEqj : j₁ = j₂
          · subst hEqj
            rw [Set.disjoint_left]; rintro _ ⟨pA, rfl⟩ ⟨pB, hEq⟩
            have h := htor_inj j₁ (hTB.2.1 pB).1 (hTB.1 pA).1 hEq
            exact Set.disjoint_left.mp hTB.2.2 ⟨pA, rfl⟩ ⟨pB, h⟩
          · exact (htor_pw hEqj).mono ((hbasisA_bdry j₁).trans sdiff_subset) ((hbasisB_bdry j₂).trans sdiff_subset)
        · by_cases hEqj : j₁ = j₂
          · subst hEqj
            rw [Set.disjoint_left]; rintro _ ⟨pB, rfl⟩ ⟨pA, hEq⟩
            have h := htor_inj j₁ (hTB.1 pA).1 (hTB.2.1 pB).1 hEq
            exact Set.disjoint_left.mp hTB.2.2 ⟨pA, h⟩ ⟨pB, rfl⟩
          · exact (htor_pw hEqj).mono ((hbasisB_bdry j₁).trans sdiff_subset) ((hbasisA_bdry j₂).trans sdiff_subset)
        · have hne : j₁ ≠ j₂ := fun h => hxy (congrArg Sum.inr h)
          exact (htor_pw hne).mono ((hbasisB_bdry j₁).trans sdiff_subset) ((hbasisB_bdry j₂).trans sdiff_subset) }
  let S : SmoothModelSurfaceStage4D b :=
    { toThickened := T'
      genus_pos := hg
      baseMap := baseM
      baseOpenDom := baseDom
      isOpen_baseOpenDom := hbaseDom_open
      contMDiffOn_baseMap := hbaseM_cd
      bij_fderiv_baseMap := hbaseM_bij
      base_subset_dom := hbase_sub_dom
      injOn_base := hbase_inj
      agrees_b := hagrees_b
      torusMap := torusMap
      torusOpenDom := torusOpenDom
      isOpen_torusOpenDom := htor_open
      contMDiffOn_torusMap := htor_cd
      bij_fderiv_torusMap := htor_bij
      torus_subset_dom := htor_dom
      injOn_torus := htor_inj
      torus_pw_disjoint := htor_pw
      seamParam := seamParam
      seam_glue := hseam_glue'
      base_inter_torus := hbase_inter_torus'
      thickening_eq := rfl
      intSet_eq := rfl
      coreSurface_eq := rfl
      basisA_subset_bdry := hbasisA_bdry
      basisB_subset_bdry := hbasisB_bdry
      basisA_eq := fun _ _ => rfl
      basisB_eq := fun _ _ => rfl }
  exact ⟨S, rfl, ψ, hψ_fix, hψ_outer, hψ_map, fun _ => rfl, fun _ => rfl,
    by change thickSet = _; dsimp only [thickSet]; rw [hbase_img_eq],
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- **Automatic 4-Field `V3B` Transport (`sub24_07B_v3bStageClear_of_outerAnnulus`)**:
Given ANY `S : SmoothModelSurfaceStage4D b` produced by `sub24_07B_ofMultiPuncturedBase_outerAnnulus`
(or any `S, ψ` satisfying its 5 reparam identities), automatically proves
`Sub24V3BStageClearAt S R_out K_bB` (works for BOTH `R_out = 1/2` AND `R_out = 3/4` AND ANY
source collar `0 < R_src < 1`) from pre-reparam `(F, u, δ, torusMap)`! -/
theorem sub24_07B_v3bStageClear_of_outerAnnulus
    {K' : Set M} {b : FramedDiskBoundary M K'}
    {g : ℕ} (hg : 1 ≤ g)
    {R_src R_out : ℝ} (hRsrc1 : R_src < 1) (hRout1 : R_out < 1)
    (u : Fin g → Euc2) (δ : Fin g → ℝ) (hδ0 : ∀ j, 0 < δ j)
    (F : Euc4 → M) (torusMap : Fin g → Euc4 → M)
    (S : SmoothModelSurfaceStage4D b) (hG : S.toThickened.genus = g)
    (ψ : SmoothEucDiffeo 2)
    (hψ_fix : ∀ z : Euc2, (1 + max R_out R_src) / 2 ≤ ‖z‖ → ψ.toEquiv z = z)
    (hψ_outer : ∀ z : Euc2, R_out ≤ ‖z‖ → R_src ≤ ‖ψ.toEquiv z‖)
    (hψ_map : ∀ (j : Fin g) (w : Euc2), ‖w‖ ≤ 1 →
      ψ.toEquiv (punctureCenter g j + punctureRadius g • w) = u j + δ j • w)
    (hBase_eq : ∀ z : Euc4, S.baseMap z = F (euc2ProdToEuc4 (ψ.toEquiv (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)))
    (hTor_eq : ∀ j : Fin g, S.torusMap (j.cast hG.symm) = torusMap j)
    {K_bB : Set M}
    (hTor_pre : ∀ j : Fin g, Disjoint (torusMap j '' modelPuncturedTorus4D) K_bB)
    (hOuter_pre : ∀ (u' : Euc 2) (v : ClosedD2), R_src ≤ ‖u'‖ → ‖u'‖ < 1 →
      F (euc2ProdToEuc4 (u', v.1)) ∉ K_bB)
    (hFiber_pre : ∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin g, δ j ≤ ‖u' - u j‖) →
      ∀ v : ClosedD2, F (euc2ProdToEuc4 (u', v.1)) ∈ K_bB ↔ F (euc2ProdToEuc4 (u', 0)) ∈ K_bB)
    (hPath_pre : ∀ (u₀' u₁' : Euc 2), ‖u₀'‖ < 1 → ‖u₁'‖ < 1 →
      (∀ j : Fin g, δ j < ‖u₀' - u j‖) → (∀ j : Fin g, δ j < ‖u₁' - u j‖) →
      F (euc2ProdToEuc4 (u₀', 0)) ∉ K_bB → F (euc2ProdToEuc4 (u₁', 0)) ∉ K_bB →
      ∃ β : C(unitInterval, Euc 2), β 0 = u₀' ∧ β 1 = u₁' ∧
        ∀ s : unitInterval, ‖β s‖ < 1 ∧ (∀ j : Fin g, δ j < ‖β s - u j‖) ∧
          F (euc2ProdToEuc4 (β s, 0)) ∉ K_bB) :
    Sub24V3BStageClearAt S R_out K_bB := by
  have hRmid_lt1 : (1 + max R_out R_src) / 2 < 1 := by
    have hlt1 : max R_out R_src < 1 := max_lt hRout1 hRsrc1
    linarith
  have hψ_norm_lt1 : ∀ z : Euc2, ‖ψ.toEquiv z‖ < 1 ↔ ‖z‖ < 1 := fun z => by
    constructor <;> intro h
    · by_contra hge; push Not at hge
      rw [hψ_fix z (by linarith)] at h; linarith
    · by_contra hge; push Not at hge
      have hfix := hψ_fix (ψ.toEquiv z) (by linarith)
      have hzEq : ψ.toEquiv z = z := ψ.toEquiv.injective hfix
      rw [hzEq] at hge; linarith
  have hψ_ball_iff : ∀ (j : Fin g) (z : Euc2),
      ‖ψ.toEquiv z - u j‖ < δ j ↔ ‖z - punctureCenter g j‖ < punctureRadius g := fun j z => by
    constructor
    · intro hlt
      let w : Euc2 := (δ j)⁻¹ • (ψ.toEquiv z - u j)
      have hw1 : ‖w‖ < 1 := by
        dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hδ0 j),
          inv_mul_eq_div, div_lt_one (hδ0 j)]; exact hlt
      have hmap := hψ_map j w hw1.le
      have hEq : u j + δ j • w = ψ.toEquiv z := by
        dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ (hδ0 j).ne', one_smul, add_sub_cancel]
      rw [hEq] at hmap
      have hzEq : punctureCenter g j + punctureRadius g • w = z := ψ.toEquiv.injective hmap
      rw [← hzEq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg)]
      nlinarith [punctureRadius_pos hg]
    · intro hlt
      let w : Euc2 := (punctureRadius g)⁻¹ • (z - punctureCenter g j)
      have hw1 : ‖w‖ < 1 := by
        dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos hg),
          inv_mul_eq_div, div_lt_one (punctureRadius_pos hg)]; exact hlt
      have hzEq : punctureCenter g j + punctureRadius g • w = z := by
        dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos hg).ne', one_smul, add_sub_cancel]
      rw [← hzEq, hψ_map j w hw1.le, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hδ0 j)]
      nlinarith [hδ0 j]
  have hψ_sphere_iff : ∀ (j : Fin g) (z : Euc2),
      ‖ψ.toEquiv z - u j‖ = δ j ↔ ‖z - punctureCenter g j‖ = punctureRadius g := fun j z => by
    constructor
    · intro heq
      let w : Euc2 := (δ j)⁻¹ • (ψ.toEquiv z - u j)
      have hw1 : ‖w‖ = 1 := by
        dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hδ0 j), heq, inv_mul_cancel₀ (hδ0 j).ne']
      have hmap := hψ_map j w hw1.le
      have hEq : u j + δ j • w = ψ.toEquiv z := by
        dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ (hδ0 j).ne', one_smul, add_sub_cancel]
      rw [hEq] at hmap
      have hzEq : punctureCenter g j + punctureRadius g • w = z := ψ.toEquiv.injective hmap
      rw [← hzEq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg), hw1, mul_one]
    · intro heq
      let w : Euc2 := (punctureRadius g)⁻¹ • (z - punctureCenter g j)
      have hw1 : ‖w‖ = 1 := by
        dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos hg),
          heq, inv_mul_cancel₀ (punctureRadius_pos hg).ne']
      have hzEq : punctureCenter g j + punctureRadius g • w = z := by
        dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos hg).ne', one_smul, add_sub_cancel]
      rw [← hzEq, hψ_map j w hw1.le, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hδ0 j), hw1, mul_one]
  have hψ_gt_iff : ∀ (j : Fin g) (z : Euc2),
      δ j < ‖ψ.toEquiv z - u j‖ ↔ punctureRadius g < ‖z - punctureCenter g j‖ := fun j z => by
    constructor <;> intro hlt
    · have hle : punctureRadius g ≤ ‖z - punctureCenter g j‖ :=
        not_lt.mp fun h => not_lt.mpr hlt.le ((hψ_ball_iff j z).mpr h)
      have hne : ‖z - punctureCenter g j‖ ≠ punctureRadius g := fun heq =>
        hlt.ne' ((hψ_sphere_iff j z).mpr heq)
      exact lt_of_le_of_ne hle hne.symm
    · have hle : δ j ≤ ‖ψ.toEquiv z - u j‖ :=
        not_lt.mp fun h => not_lt.mpr hlt.le ((hψ_ball_iff j z).mp h)
      have hne : ‖ψ.toEquiv z - u j‖ ≠ δ j := fun heq =>
        hlt.ne' ((hψ_sphere_iff j z).mp heq)
      exact lt_of_le_of_ne hle hne.symm
  have hBase_pt : ∀ (z : Euc2) (v : Euc2),
      S.baseMap (euc2ProdToEuc4 (z, v)) = F (euc2ProdToEuc4 (ψ.toEquiv z, v)) := fun z v => by
    rw [hBase_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hCenter_cast : ∀ (j : Fin g),
      punctureCenter S.toThickened.genus (j.cast hG.symm) = punctureCenter g j := fun j => by
    simp [punctureCenter, hG]
  have hRad_eq : punctureRadius S.toThickened.genus = punctureRadius g := by
    simp [punctureRadius, hG]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j₂
    have hcast : (j₂.cast hG).cast hG.symm = j₂ := by ext; rfl
    rw [← hcast, hTor_eq (j₂.cast hG)]
    exact hTor_pre (j₂.cast hG)
  · intro u_pt v hu_ge hu_lt
    rw [hBase_pt u_pt v.1]
    exact hOuter_pre (ψ.toEquiv u_pt) v (hψ_outer u_pt hu_ge) ((hψ_norm_lt1 u_pt).mpr hu_lt)
  · intro u_pt hu_lt hu_punc v
    rw [hBase_pt u_pt v.1, hBase_pt u_pt 0]
    refine hFiber_pre (ψ.toEquiv u_pt) ((hψ_norm_lt1 u_pt).mpr hu_lt) (fun j => ?_) v
    have hge := hu_punc (j.cast hG.symm)
    rw [hRad_eq, hCenter_cast j] at hge
    exact not_lt.mp fun hlt => not_lt.mpr hge ((hψ_ball_iff j u_pt).mp hlt)
  · intro u₀ u₁ hu₀_lt hu₁_lt hu₀_p hu₁_p hu₀_cl hu₁_cl
    rw [hBase_pt u₀ 0] at hu₀_cl
    rw [hBase_pt u₁ 0] at hu₁_cl
    have h0_p' : ∀ j : Fin g, δ j < ‖ψ.toEquiv u₀ - u j‖ := fun j => by
      have hgt := hu₀_p (j.cast hG.symm); rw [hRad_eq, hCenter_cast j] at hgt
      exact (hψ_gt_iff j u₀).mpr hgt
    have h1_p' : ∀ j : Fin g, δ j < ‖ψ.toEquiv u₁ - u j‖ := fun j => by
      have hgt := hu₁_p (j.cast hG.symm); rw [hRad_eq, hCenter_cast j] at hgt
      exact (hψ_gt_iff j u₁).mpr hgt
    obtain ⟨β, hβ0, hβ1, hβ_prop⟩ := hPath_pre (ψ.toEquiv u₀) (ψ.toEquiv u₁)
      ((hψ_norm_lt1 u₀).mpr hu₀_lt) ((hψ_norm_lt1 u₁).mpr hu₁_lt)
      h0_p' h1_p' hu₀_cl hu₁_cl
    let α : C(unitInterval, Euc 2) :=
      ⟨fun s => ψ.toEquiv.symm (β s), ψ.contDiff_invFun.continuous.comp β.continuous⟩
    refine ⟨α, ?_, ?_, fun s => ?_⟩
    · change ψ.toEquiv.symm (β 0) = u₀; rw [hβ0, ψ.toEquiv.symm_apply_apply]
    · change ψ.toEquiv.symm (β 1) = u₁; rw [hβ1, ψ.toEquiv.symm_apply_apply]
    · have hs := hβ_prop s
      have hψα : ψ.toEquiv (α s) = β s := ψ.toEquiv.apply_symm_apply (β s)
      refine ⟨(hψ_norm_lt1 (α s)).mp (hψα.symm ▸ hs.1), fun j₂ => ?_, ?_⟩
      · have hcast : (j₂.cast hG).cast hG.symm = j₂ := by ext; rfl
        rw [← hcast, hRad_eq, hCenter_cast (j₂.cast hG)]
        exact (hψ_gt_iff (j₂.cast hG) (α s)).mp (hψα.symm ▸ hs.2.1 (j₂.cast hG))
      · rw [hBase_pt (α s) 0, hψα]; exact hs.2.2

end OuterAnnulusMultiPunctureStage

/-! ## Section 4: Path Connectivity of Punctured `OpenD2` & Automatic Clearance for Open-Disjoint Stages -/

section OpenThickDisjV3B

/-- Elementary path connectivity of the canonical `g`-punctured open unit disc
`{u ∈ OpenD2 | ∀ j, punctureRadius g < ‖u - punctureCenter g j‖}`: every point connects to
`(1/2 : ℝ) • torusBaseE0` by at most a vertical exit from `ball 0 (1/4)`, a radial slide to
`‖z‖ = 1/2`, and a circular arc along `‖z‖ = 1/2`. -/
theorem sub24_07B_puncturedOpenD2_pathConnected {g : ℕ} (hg : 1 ≤ g)
    {u₀ u₁ : Euc 2} (hu₀_lt : ‖u₀‖ < 1) (hu₁_lt : ‖u₁‖ < 1)
    (hu₀_p : ∀ j : Fin g, punctureRadius g < ‖u₀ - punctureCenter g j‖)
    (hu₁_p : ∀ j : Fin g, punctureRadius g < ‖u₁ - punctureCenter g j‖) :
    ∃ α : C(unitInterval, Euc 2), α 0 = u₀ ∧ α 1 = u₁ ∧
      ∀ s : unitInterval, ‖α s‖ < 1 ∧
        ∀ j : Fin g, punctureRadius g < ‖α s - punctureCenter g j‖ := by
  let pStar : Euc2 := (1 / 2 : ℝ) • torusBaseE0
  -- Helper: concatenate two continuous paths on `unitInterval`
  have hConcat : ∀ {a b c : Euc2} (γ₁ γ₂ : C(unitInterval, Euc 2)),
      γ₁ 0 = a → γ₁ 1 = b → γ₂ 0 = b → γ₂ 1 = c →
      (∀ s, ‖γ₁ s‖ < 1 ∧ ∀ j : Fin g, punctureRadius g < ‖γ₁ s - punctureCenter g j‖) →
      (∀ s, ‖γ₂ s‖ < 1 ∧ ∀ j : Fin g, punctureRadius g < ‖γ₂ s - punctureCenter g j‖) →
      ∃ γ : C(unitInterval, Euc 2), γ 0 = a ∧ γ 1 = c ∧
        ∀ s, ‖γ s‖ < 1 ∧ ∀ j : Fin g, punctureRadius g < ‖γ s - punctureCenter g j‖ := by
    intro a b c γ₁ γ₂ h10 h11 h20 h21 hP1 hP2
    let P1 : Path a b := ⟨γ₁, h10, h11⟩
    let P2 : Path b c := ⟨γ₂, h20, h21⟩
    let P12 : Path a c := P1.trans P2
    refine ⟨P12.toContinuousMap, P12.source, P12.target, fun s => ?_⟩
    change (‖P12 s‖ < 1 ∧ ∀ j : Fin g, punctureRadius g < ‖P12 s - punctureCenter g j‖)
    rw [Path.trans_apply]
    split_ifs with h
    · exact hP1 _
    · exact hP2 _
  -- Helper: connect any `w` with `1/4 ≤ ‖w‖ < 1` to `pStar` staying inside `{1/4 ≤ ‖z‖ < 1}`
  have hAnn_to_star : ∀ (w : Euc2), (1 / 4 : ℝ) ≤ ‖w‖ → ‖w‖ < 1 →
      ∃ γ : C(unitInterval, Euc 2), γ 0 = w ∧ γ 1 = pStar ∧
        ∀ s, ‖γ s‖ < 1 ∧ ∀ j : Fin g, punctureRadius g < ‖γ s - punctureCenter g j‖ := by
    intro w hw_lo hw_hi
    have hw_pos : 0 < ‖w‖ := by linarith
    let e_w : Euc2 := ‖w‖⁻¹ • w
    have hew_norm : ‖e_w‖ = 1 := by
      dsimp only [e_w]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne']
    let w_mid : Euc2 := (1 / 2 : ℝ) • e_w
    -- Step A: radial segment from `w` to `w_mid`
    let γ₁ : C(unitInterval, Euc 2) :=
      ⟨fun s => ((1 - (s : ℝ)) * ‖w‖ + (s : ℝ) * (1 / 2 : ℝ)) • e_w,
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)).smul continuous_const⟩
    have hγ₁_0 : γ₁ 0 = w := by
      change ((1 - (0 : ℝ)) * ‖w‖ + (0 : ℝ) * (1 / 2)) • (‖w‖⁻¹ • w) = w
      simp only [sub_zero, one_mul, zero_mul, add_zero, smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
    have hγ₁_1 : γ₁ 1 = w_mid := by
      change ((1 - (1 : ℝ)) * ‖w‖ + (1 : ℝ) * (1 / 2)) • e_w = (1 / 2 : ℝ) • e_w
      simp only [sub_self, zero_mul, one_mul, zero_add]
    have hγ₁_P : ∀ s : unitInterval, ‖γ₁ s‖ < 1 ∧ ∀ j : Fin g, punctureRadius g < ‖γ₁ s - punctureCenter g j‖ := by
      intro s
      have hs0 : (0 : ℝ) ≤ s := s.2.1
      have hs1 : (s : ℝ) ≤ 1 := s.2.2
      have hc_lo : (1 / 4 : ℝ) ≤ (1 - (s : ℝ)) * ‖w‖ + (s : ℝ) * (1 / 2) := by nlinarith
      have hc_hi : (1 - (s : ℝ)) * ‖w‖ + (s : ℝ) * (1 / 2) < 1 := by nlinarith
      have hnorm : ‖γ₁ s‖ = (1 - (s : ℝ)) * ‖w‖ + (s : ℝ) * (1 / 2) := by
        change ‖((1 - (s : ℝ)) * ‖w‖ + (s : ℝ) * (1 / 2)) • e_w‖ = _
        rw [norm_smul, Real.norm_of_nonneg (by linarith), hew_norm, mul_one]
      refine ⟨hnorm ▸ hc_hi, fun j => ?_⟩
      by_contra hle; push Not at hle
      have hlt4 := punctureBall_norm_lt_quarter hg j hle
      linarith
    -- Step B: circular arc from `w_mid` to `pStar` on `‖z‖ = 1/2`
    let zC : ℂ := ⟨e_w 0, e_w 1⟩
    have hzC_norm : ‖zC‖ = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq e_w
      rw [Fin.sum_univ_two, hew_norm] at h1
      simp only [Real.norm_eq_abs, sq_abs] at h1
      have h2 : ‖zC‖ ^ 2 = (e_w 0) ^ 2 + (e_w 1) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [zC, sq]
      nlinarith [norm_nonneg zC]
    have hrot_ew : rotAngle2D zC.arg torusBaseE0 = e_w := by
      ext i; fin_cases i
      · simpa [rotAngle2D, torusBaseE0, zC, hzC_norm] using
          Complex.cos_arg (show zC ≠ 0 by intro h; rw [h, norm_zero] at hzC_norm; norm_num at hzC_norm)
      · simpa [rotAngle2D, torusBaseE0, zC, hzC_norm] using Complex.sin_arg zC
    let γ₂ : C(unitInterval, Euc 2) :=
      ⟨fun s => (1 / 2 : ℝ) • rotAngle2D ((1 - (s : ℝ)) * zC.arg) torusBaseE0,
        (contDiff_rotAngle2D_base.continuous.comp
          ((continuous_const.sub continuous_subtype_val).mul continuous_const)).const_smul (1 / 2 : ℝ)⟩
    have hγ₂_0 : γ₂ 0 = w_mid := by
      change (1 / 2 : ℝ) • rotAngle2D ((1 - (0 : ℝ)) * zC.arg) torusBaseE0 = (1 / 2 : ℝ) • e_w
      simp only [sub_zero, one_mul, hrot_ew]
    have hγ₂_1 : γ₂ 1 = pStar := by
      change (1 / 2 : ℝ) • rotAngle2D ((1 - (1 : ℝ)) * zC.arg) torusBaseE0 = (1 / 2 : ℝ) • torusBaseE0
      simp only [sub_self, zero_mul, rotAngle2D_zero]
    have hγ₂_P : ∀ s : unitInterval, ‖γ₂ s‖ < 1 ∧ ∀ j : Fin g, punctureRadius g < ‖γ₂ s - punctureCenter g j‖ := by
      intro s
      have hnorm : ‖γ₂ s‖ = 1 / 2 := by
        change ‖(1 / 2 : ℝ) • rotAngle2D ((1 - (s : ℝ)) * zC.arg) torusBaseE0‖ = 1 / 2
        have htb : ‖torusBaseE0‖ = 1 := by
          have hsq : ‖torusBaseE0‖ ^ 2 = 1 := by
            rw [euc2_norm_sq_expand]; simp [torusBaseE0]
          nlinarith [norm_nonneg torusBaseE0]
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_rotAngle2D, htb, mul_one]
      refine ⟨by linarith, fun j => ?_⟩
      by_contra hle; push Not at hle
      have hlt4 := punctureBall_norm_lt_quarter hg j hle
      linarith
    exact hConcat γ₁ γ₂ hγ₁_0 hγ₁_1 hγ₂_0 hγ₂_1 hγ₁_P hγ₂_P
  -- Helper: connect ANY valid `u` to `pStar`
  have hAny_to_star : ∀ (u : Euc2), ‖u‖ < 1 →
      (∀ j : Fin g, punctureRadius g < ‖u - punctureCenter g j‖) →
      ∃ γ : C(unitInterval, Euc 2), γ 0 = u ∧ γ 1 = pStar ∧
        ∀ s, ‖γ s‖ < 1 ∧ ∀ j : Fin g, punctureRadius g < ‖γ s - punctureCenter g j‖ := by
    intro u hu_lt hu_p
    by_cases h14 : (1 / 4 : ℝ) ≤ ‖u‖
    · exact hAnn_to_star u h14 hu_lt
    · push Not at h14
      have hu_sq : (u 0) ^ 2 + (u 1) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
        rw [← euc2_norm_sq_expand]; nlinarith [norm_nonneg u]
      have hu1_abs : |u 1| < 1 / 4 := by
        rw [abs_lt]; constructor <;> nlinarith [sq_nonneg (u 0)]
      let y_end : ℝ := if 0 ≤ u 1 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)
      let u_end : Euc2 := WithLp.toLp 2 ![u 0, y_end]
      have hu_end_lo : (1 / 4 : ℝ) ≤ ‖u_end‖ := by
        have hsq : (1 / 4 : ℝ) ^ 2 ≤ ‖u_end‖ ^ 2 := by
          rw [euc2_norm_sq_expand]
          change (1 / 4 : ℝ) ^ 2 ≤ (u 0) ^ 2 + y_end ^ 2
          have hy2 : y_end ^ 2 = (1 / 4 : ℝ) ^ 2 := by dsimp only [y_end]; split_ifs <;> ring
          nlinarith [sq_nonneg (u 0)]
        nlinarith [norm_nonneg u_end]
      have hu_end_hi : ‖u_end‖ < 1 := by
        have hsq : ‖u_end‖ ^ 2 < 1 := by
          rw [euc2_norm_sq_expand]
          change (u 0) ^ 2 + y_end ^ 2 < 1
          have hy2 : y_end ^ 2 = (1 / 4 : ℝ) ^ 2 := by dsimp only [y_end]; split_ifs <;> ring
          nlinarith [sq_nonneg (u 1)]
        nlinarith [norm_nonneg u_end]
      let γ_v : C(unitInterval, Euc 2) :=
        ⟨fun s => (1 - (s : ℝ)) • u + (s : ℝ) • u_end,
          ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
            (continuous_subtype_val.smul continuous_const)⟩
      have hγv_0 : γ_v 0 = u := by
        change (1 - (0 : ℝ)) • u + (0 : ℝ) • u_end = u; simp
      have hγv_1 : γ_v 1 = u_end := by
        change (1 - (1 : ℝ)) • u + (1 : ℝ) • u_end = u_end; simp
      have hγv_P : ∀ s : unitInterval, ‖γ_v s‖ < 1 ∧
          ∀ j : Fin g, punctureRadius g < ‖γ_v s - punctureCenter g j‖ := by
        intro s
        have hs0 : (0 : ℝ) ≤ s := s.2.1
        have hs1 : (s : ℝ) ≤ 1 := s.2.2
        have hc0 : (γ_v s) 0 = u 0 := by
          change (1 - (s : ℝ)) * u 0 + (s : ℝ) * u_end 0 = u 0
          have he0 : u_end 0 = u 0 := rfl
          rw [he0]; ring
        have hc1 : (γ_v s) 1 = (1 - (s : ℝ)) * u 1 + (s : ℝ) * y_end := by
          change (1 - (s : ℝ)) * u 1 + (s : ℝ) * u_end 1 = _; rfl
        have hy_sq_ge : (u 1) ^ 2 ≤ ((γ_v s) 1) ^ 2 := by
          rw [hc1]; dsimp only [y_end]; split_ifs with hnn
          · have hge : u 1 ≤ (1 - (s : ℝ)) * u 1 + (s : ℝ) * (1 / 4) := by
              nlinarith [(abs_lt.mp hu1_abs).2]
            nlinarith
          · have hle : (1 - (s : ℝ)) * u 1 + (s : ℝ) * (-(1 / 4)) ≤ u 1 := by
              nlinarith [(abs_lt.mp hu1_abs).1]
            nlinarith
        have hnorm_lt : ‖γ_v s‖ < 1 := by
          calc ‖γ_v s‖ ≤ ‖(1 - (s : ℝ)) • u‖ + ‖(s : ℝ) • u_end‖ := norm_add_le _ _
            _ = (1 - (s : ℝ)) * ‖u‖ + (s : ℝ) * ‖u_end‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0]
            _ < (1 - (s : ℝ)) * 1 + (s : ℝ) * 1 := by
              have h1 : (1 - (s : ℝ)) * ‖u‖ + (s : ℝ) * ‖u_end‖ ≤
                  (1 - (s : ℝ)) * (1 / 4) + (s : ℝ) * ‖u_end‖ := by nlinarith
              nlinarith
            _ = 1 := by ring
        refine ⟨hnorm_lt, fun j => ?_⟩
        have hsq_gt : (punctureRadius g) ^ 2 < ‖γ_v s - punctureCenter g j‖ ^ 2 := by
          have h1 : (punctureRadius g) ^ 2 < ‖u - punctureCenter g j‖ ^ 2 := by
            have := hu_p j
            nlinarith [punctureRadius_pos hg, norm_nonneg (u - punctureCenter g j)]
          rw [euc2_norm_sq_expand] at h1 ⊢
          have hcy : (punctureCenter g j) 1 = 0 := rfl
          have hsub0 : (γ_v s - punctureCenter g j) 0 = (u - punctureCenter g j) 0 := by
            change (γ_v s) 0 - (punctureCenter g j) 0 = u 0 - (punctureCenter g j) 0
            rw [hc0]
          have hsub1 : (γ_v s - punctureCenter g j) 1 = (γ_v s) 1 := by
            change (γ_v s) 1 - (punctureCenter g j) 1 = (γ_v s) 1; rw [hcy, sub_zero]
          have hu_sub1 : (u - punctureCenter g j) 1 = u 1 := by
            change u 1 - (punctureCenter g j) 1 = u 1; rw [hcy, sub_zero]
          rw [hsub0, hsub1]
          rw [hu_sub1] at h1
          linarith
        nlinarith [punctureRadius_pos hg, norm_nonneg (γ_v s - punctureCenter g j)]
      obtain ⟨γ_a, hγa_0, hγa_1, hγa_P⟩ := hAnn_to_star u_end hu_end_lo hu_end_hi
      exact hConcat γ_v γ_a hγv_0 hγv_1 hγa_0 hγa_1 hγv_P hγa_P
  obtain ⟨γ₀, hγ₀0, hγ₀1, hγ₀P⟩ := hAny_to_star u₀ hu₀_lt hu₀_p
  obtain ⟨γ₁, hγ₁0, hγ₁1, hγ₁P⟩ := hAny_to_star u₁ hu₁_lt hu₁_p
  let γ₁_rev : C(unitInterval, Euc 2) :=
    ⟨fun s => γ₁ (unitInterval.symm s), γ₁.continuous.comp unitInterval.continuous_symm⟩
  have hrev0 : γ₁_rev 0 = pStar := by
    change γ₁ (unitInterval.symm 0) = pStar; rw [unitInterval.symm_zero]; exact hγ₁1
  have hrev1 : γ₁_rev 1 = u₁ := by
    change γ₁ (unitInterval.symm 1) = u₁; rw [unitInterval.symm_one]; exact hγ₁0
  exact hConcat γ₀ γ₁_rev hγ₀0 hγ₀1 hrev0 hrev1 hγ₀P (fun s => hγ₁P (unitInterval.symm s))

/-- **Automatic `V3B` Clearance for Open-Thickening-Disjoint Stages**:
Whenever a `SmoothModelSurfaceStage4D b` has `Disjoint (st.toThickened.thickening \ Set.range b.map) K_bB`
(true unconditionally for every `.localFill` branch and every `K_bB`-clear `.embedded` branch),
`Sub24V3BStageClearAt st R_out K_bB` holds automatically for EVERY `(1 / 4 : ℝ) ≤ R_out`! -/
theorem sub24_07B_v3bStageClear_of_openThick_disj
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b)
    {R_out : ℝ} (hRout : (1 / 4 : ℝ) ≤ R_out) {K_bB : Set M}
    (hOpen : Disjoint (st.toThickened.thickening \ Set.range b.map) K_bB) :
    Sub24V3BStageClearAt st R_out K_bB := by
  have hBasePt_not_bdry : ∀ (p : StandardHandle),
      p ∈ puncturedDiscBase st.toThickened.genus st.genus_pos →
      ‖(p.1 : Euc2)‖ < 1 →
      st.baseMap (handleToEuc4 p) ∈ st.toThickened.thickening \ Set.range b.map := by
    intro p hp hp_lt
    refine ⟨?_, ?_⟩
    · rw [st.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨q, hq⟩
      have hq_punc : q.1 ∈ puncturedDiscBase st.toThickened.genus st.genus_pos := fun j => by
        by_contra hlt; push Not at hlt
        have h1 := punctureBall_norm_lt_quarter st.genus_pos j hlt.le
        have h2 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
        linarith
      have hEq : st.baseMap (handleToEuc4 q.1) = st.baseMap (handleToEuc4 p) := by
        rw [st.agrees_b q, hq]
      have hqp := isEmbedding_handleToEuc4.injective
        (st.injOn_base ⟨q.1, hq_punc, rfl⟩ ⟨p, hp, rfl⟩ hEq)
      have hnorm : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
      rw [hqp] at hnorm; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j₂
    refine hOpen.mono_left ?_
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [st.thickening_eq]
      exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, z, hz, rfl⟩)
    · rintro ⟨q, hq⟩
      have hq_punc : q.1 ∈ puncturedDiscBase st.toThickened.genus st.genus_pos := fun j => by
        by_contra hlt; push Not at hlt
        have h1 := punctureBall_norm_lt_quarter st.genus_pos j hlt.le
        have h2 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
        linarith
      have hmem : st.torusMap j₂ z ∈
          (st.baseMap '' (handleToEuc4 '' puncturedDiscBase st.toThickened.genus st.genus_pos)) ∩
          (st.torusMap j₂ '' modelPuncturedTorus4D) :=
        ⟨⟨handleToEuc4 q.1, ⟨q.1, hq_punc, rfl⟩, by rw [st.agrees_b q, hq]⟩, ⟨z, hz, rfl⟩⟩
      rw [st.base_inter_torus j₂] at hmem
      rcases hmem with ⟨_, ⟨p', hp', rfl⟩, hEq⟩
      have hqp := isEmbedding_handleToEuc4.injective
        (st.injOn_base ⟨q.1, hq_punc, rfl⟩
          ⟨p', punctureSeam_subset_puncturedDiscBase st.genus_pos j₂ hp', rfl⟩
          (by rw [st.agrees_b q, hq, ← hEq]))
      have h1 := punctureBall_norm_lt_quarter st.genus_pos j₂ hp'.le
      have h2 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
      rw [hqp] at h2; linarith
  · intro u v hu_ge hu_lt
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_lt.le⟩, v)
    have hp : p ∈ puncturedDiscBase st.toThickened.genus st.genus_pos := fun j => by
      by_contra hlt; push Not at hlt
      have h1 := punctureBall_norm_lt_quarter st.genus_pos j hlt.le
      change ‖u‖ < 1 / 4 at h1
      linarith
    exact Set.disjoint_left.mp hOpen (hBasePt_not_bdry p hp hu_lt)
  · intro u hu_lt hu_p v
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_lt.le⟩, v)
    let p0 : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_lt.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hnv : st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ K_bB :=
      Set.disjoint_left.mp hOpen (hBasePt_not_bdry p hu_p hu_lt)
    have hn0 : st.baseMap (euc2ProdToEuc4 (u, 0)) ∉ K_bB :=
      Set.disjoint_left.mp hOpen (hBasePt_not_bdry p0 hu_p hu_lt)
    exact iff_of_false hnv hn0
  · intro u₀ u₁ hu₀_lt hu₁_lt hu₀_p hu₁_p _ _
    obtain ⟨α, hα0, hα1, hαP⟩ :=
      sub24_07B_puncturedOpenD2_pathConnected st.genus_pos hu₀_lt hu₁_lt hu₀_p hu₁_p
    refine ⟨α, hα0, hα1, fun s => ⟨(hαP s).1, (hαP s).2, ?_⟩⟩
    let ps : StandardHandle := (⟨α s, mem_closedBall_zero_iff.mpr (hαP s).1.le⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩)
    exact Set.disjoint_left.mp hOpen (hBasePt_not_bdry ps (fun j => ((hαP s).2 j).le) (hαP s).1)

end OpenThickDisjV3B

#print axioms sub24_07B_exists_2d_disc_moving_diffeo_fixedOutside
#print axioms sub24_07B_exists_2d_disc_moving_diffeo_outerAnnulus
#print axioms sub24_07B_ofMultiPuncturedBase_outerAnnulus
#print axioms sub24_07B_v3bStageClear_of_outerAnnulus
#print axioms sub24_07B_puncturedOpenD2_pathConnected
#print axioms sub24_07B_v3bStageClear_of_openThick_disj

end Poincare4DModern.Core
