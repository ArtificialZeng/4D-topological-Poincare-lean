import LocalLevelUnclasp
import CircleContraction

/-!
# Disk-fixing local unclasping (Freedman Lemma 8.1 for level-type stages)

Lemma 8.1 (p. 427, Diagram 8.2): the shrinking homeomorphisms of the hairs "consist of an unclasping (away from `d`)
followed by an ambient isotopy which may be taken to be the identity near `d`". In the chart of a hair-stage torus the
threading disk is, after straightening, the transverse plane `relPlane = {θ = locθ₀, y₁ = -1/64}`, and the child is
`relLocalTube`: the local tube with its second strand pushed off the plane near `θ = locθ₀` (`shiftMap`), so that the
plane meets the child only in the meridional disk `Dz` of the first strand ("the points `w, x, y` are not
intersections since `d` and `S_n` have distinct 4-coordinates there").

This file: compactness of the loop and the tubes; the configuration; the plane-intersection lemma; then (later parts)
the disk-fixing contractions and `exists_localRel`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Topology Function Real

/-! ### Compactness -/

theorem continuous_lpt_t (w : ℂ) : Continuous fun t : ℝ => lpt t w :=
  Real.Angle.continuous_coe.prodMk continuous_const

theorem continuous_lpt_w (t : ℝ) {f : ℝ → ℂ} (hf : Continuous f) : Continuous fun s : ℝ => lpt t (f s) :=
  continuous_const.prodMk hf

theorem isCompact_levelLoop : IsCompact levelLoop := by
  have hconn : ∀ w₀ w₁ : ℂ, Continuous fun s : ℝ => (1 - s) • w₀ + s • w₁ := fun w₀ w₁ =>
    ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
  unfold levelLoop lStrandR lStrandL lHookALeg lHookABar lHookBLeg lHookBBar lConn
  exact (((((((((((isCompact_Icc.image (continuous_lpt_t _)).union
    (isCompact_Icc.image (continuous_lpt_t _))).union
    (isCompact_Icc.image (continuous_lpt_t _))).union
    (isCompact_Icc.image (continuous_lpt_t _))).union
    (isCompact_Icc.image (continuous_lpt_t _))).union
    (isCompact_Icc.image (continuous_lpt_t _))).union
    (isCompact_Icc.image (continuous_lpt_w _ Complex.continuous_ofReal))).union
    (isCompact_Icc.image (continuous_lpt_t _))).union
    (isCompact_Icc.image (continuous_lpt_t _))).union
    (isCompact_Icc.image (continuous_lpt_w _ (Complex.continuous_ofReal.mul continuous_const)))).union
    (isCompact_Icc.image (continuous_lpt_w _ (hconn _ _)))).union
    (isCompact_Icc.image (continuous_lpt_w _ (hconn _ _)))

theorem isCompact_levelTube {r : ℝ} (hr : 0 ≤ r) : IsCompact (levelTube r) := by
  have h : levelTube r = cthickening r levelLoop := (isCompact_levelLoop.cthickening_eq_biUnion_closedBall hr).symm
  rw [h]
  exact isCompact_levelLoop.cthickening

theorem isCompact_localTube : IsCompact localTube := by
  have h : localTube = (fun x : (Real.Angle × ℂ) × ℝ => (x.1.1, (x.2, x.1.2))) ''
      (levelTube (1 / 64) ×ˢ Icc (-(1 / 32)) 0) := by
    ext p
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨((p.1, p.2.2), p.2.1), ⟨h1, h2, h3⟩, rfl⟩
    · rintro ⟨x, ⟨hx1, hx2, hx3⟩, rfl⟩
      exact ⟨hx1, hx2, hx3⟩
  rw [h]
  exact ((isCompact_levelTube (by norm_num)).prod isCompact_Icc).image
    (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd))

/-! ### The configuration: plane, disk and the shift of the second strand -/

/-- The level of the threading plane. -/
def cz : ℝ := -(1 / 64)

/-- The threading plane `{θ = locθ₀, y₁ = cz}` (at the centre of the local box). -/
def relPlane : Set Ambient := {p | p.1 = locθ₀ ∧ p.2.1 = cz}

/-- The meridional disk of the first strand (`w = 1/4`) in the threading plane. -/
def Dz : Set Ambient := {p | p ∈ relPlane ∧ ‖p.2.2 - lq‖ ≤ 1 / 64}

theorem locθ₀_toReal : locθ₀.toReal = π - 1 / 4 := by
  unfold locθ₀
  rw [Real.Angle.toReal_coe_eq_self_iff]
  constructor <;> linarith [Real.two_le_pi]

/-- Away from the right strands, points of the loop are far from the plane's angle. -/
theorem lt_norm_locθ₀_sub {t : ℝ} (h1 : -π ≤ t) (h2 : t ≤ 3 / 8) : 1 / 64 < ‖locθ₀ - (t : Real.Angle)‖ := by
  unfold locθ₀
  rw [← Real.Angle.coe_sub]
  have hπ := Real.two_le_pi
  have hπ4 := Real.pi_le_four
  rcases le_or_gt (π - 1 / 4 - t) π with h | h
  · rw [norm_angle_coe (by rw [abs_le]; constructor <;> linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [show π - 1 / 4 - t = (π - 1 / 4 - t - 2 * π) + 2 * π by ring, Real.Angle.coe_add, Real.Angle.coe_two_pi,
      add_zero, norm_angle_coe (by rw [abs_le]; constructor <;> linarith), abs_of_nonpos (by linarith)]
    linarith

/-- At the plane's angle the `1/64`-tube consists of the two strands' meridional disks. -/
theorem strand_cases_of_mem_levelTube {w : ℂ} (h : (locθ₀, w) ∈ levelTube (1 / 64)) :
    ‖w - lq‖ ≤ 1 / 64 ∨ ‖w + lq‖ ≤ 1 / 64 := by
  simp only [levelTube, mem_iUnion] at h
  obtain ⟨x, hx, hqx⟩ := h
  have hd : dist (locθ₀, w) x ≤ 1 / 64 := mem_closedBall.1 hqx
  have hπ := Real.two_le_pi
  have hfar : ∀ {t : ℝ} {w' : ℂ}, -π ≤ t → t ≤ 3 / 8 → dist (locθ₀, w) (lpt t w') ≤ 1 / 64 → False :=
    fun h1 h2 hd' => absurd (dist_lpt_le hd').1 (not_le.2 (lt_norm_locθ₀_sub h1 h2))
  simp only [levelLoop, lStrandR, lStrandL, lHookALeg, lHookABar, lHookBLeg, lHookBBar, lConn, mem_union,
    mem_image, or_assoc] at hx
  rcases hx with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ |
    ⟨s, -, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨s, -, rfl⟩ | ⟨s, -, rfl⟩ | ⟨s, -, rfl⟩
  · exact Or.inl (dist_lpt_le hd).2
  · have h := (dist_lpt_le hd).2
    rw [sub_neg_eq_add] at h
    exact Or.inr h
  · exact (hfar ht.1 (by linarith [ht.2]) hd).elim
  · exact (hfar ht.1 (by linarith [ht.2]) hd).elim
  · exact (hfar (by linarith [ht.1]) (by linarith [ht.2]) hd).elim
  · exact (hfar (by linarith [ht.1]) (by linarith [ht.2]) hd).elim
  · exact (hfar (by linarith) (by norm_num) hd).elim
  · exact (hfar (by linarith [ht.1]) ht.2 hd).elim
  · exact (hfar (by linarith [ht.1]) ht.2 hd).elim
  · exact (hfar (by linarith) (by norm_num) hd).elim
  · exact (hfar (by linarith) le_rfl hd).elim
  · exact (hfar (by linarith) le_rfl hd).elim

/-- The shift bump: `1` near the second strand at the plane's angle, `0` away from it. -/
def shiftB (q : Real.Angle × ℂ) : ℝ := cut (1 / 16) (1 / 8) ‖q.1 - locθ₀‖ * cut (1 / 32) (1 / 16) ‖q.2 + lq‖

theorem shiftB_nonneg (q : Real.Angle × ℂ) : 0 ≤ shiftB q := mul_nonneg (cut_nonneg _ _ _) (cut_nonneg _ _ _)

theorem shiftB_le_one (q : Real.Angle × ℂ) : shiftB q ≤ 1 := by
  unfold shiftB
  calc cut (1 / 16) (1 / 8) ‖q.1 - locθ₀‖ * cut (1 / 32) (1 / 16) ‖q.2 + lq‖ ≤ 1 * 1 :=
        mul_le_mul (cut_le_one _ _ _) (cut_le_one _ _ _) (cut_nonneg _ _ _) zero_le_one
    _ = 1 := one_mul 1

theorem shiftB_eq_zero_of_far {q : Real.Angle × ℂ} (h : 1 / 16 ≤ ‖q.2 + lq‖) : shiftB q = 0 := by
  unfold shiftB
  rw [cut_of_le_abs (r := 1 / 32) (s := 1 / 16) (t := ‖q.2 + lq‖) (by norm_num) (by rw [abs_norm]; exact h),
    mul_zero]

theorem shiftB_eq_zero_of_angle {q : Real.Angle × ℂ} (h : 1 / 8 ≤ ‖q.1 - locθ₀‖) : shiftB q = 0 := by
  unfold shiftB
  rw [cut_of_le_abs (r := 1 / 16) (s := 1 / 8) (t := ‖q.1 - locθ₀‖) (by norm_num) (by rw [abs_norm]; exact h),
    zero_mul]

/-- The shift bump as a `LevelBump`. -/
def shiftBump : LevelBump where
  b := shiftB
  continuous := ((continuous_cut _ _).comp (continuous_fst.sub continuous_const).norm).mul
    ((continuous_cut _ _).comp (continuous_snd.add continuous_const).norm)
  nonneg := shiftB_nonneg
  le_one := shiftB_le_one
  vanish q hq := by
    refine shiftB_eq_zero_of_far ?_
    have h1 : ‖q.2‖ ≤ ‖q.2 + lq‖ + ‖lq‖ := by
      calc ‖q.2‖ = ‖(q.2 + lq) - lq‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖q.2 + lq‖ + ‖lq‖ := _root_.norm_sub_le _ _
    rw [norm_lq] at h1
    linarith

/-- The shift of the second strand: raise the levels near `(locθ₀, -1/4)` by `1/16`. -/
def shiftMap : Ambient ≃ₜ Ambient := levelLift shiftBump (1 / 16) (by norm_num) le_rfl

/-- **The child in the relative chart.** -/
def relLocalTube : Set Ambient := shiftMap '' localTube

theorem shiftMap_apply_of_mem {p : Ambient} (hp : p ∈ localTube) :
    shiftMap p = (p.1, (p.2.1 + 1 / 16 * shiftB (p.1, p.2.2), p.2.2)) := by
  unfold shiftMap
  rw [levelLift_apply, tap_of_abs_le (by rw [abs_le]; constructor <;> linarith [hp.2.1, hp.2.2])]
  rfl

theorem isCompact_relLocalTube : IsCompact relLocalTube := isCompact_localTube.image shiftMap.continuous

/-- **The plane meets the child only in the first strand's meridional disk.** -/
theorem norm_sub_lq_le_of_mem_relLocalTube_of_mem_relPlane {q : Ambient} (hq : q ∈ relLocalTube)
    (hP : q ∈ relPlane) : ‖q.2.2 - lq‖ ≤ 1 / 64 := by
  obtain ⟨p, hp, rfl⟩ := hq
  rw [shiftMap_apply_of_mem hp] at hP ⊢
  obtain ⟨h1, h2⟩ := hP
  have h1' : p.1 = locθ₀ := h1
  have htube : (locθ₀, p.2.2) ∈ levelTube (1 / 64) := by rw [← h1']; exact hp.1
  rcases strand_cases_of_mem_levelTube htube with hA | hB
  · exact hA
  · exfalso
    have hb : shiftB (p.1, p.2.2) = 1 := by
      simp only [shiftB]
      rw [h1', sub_self, norm_zero, cut_of_abs_le (by norm_num) (by rw [abs_zero]; norm_num),
        cut_of_abs_le (by norm_num) (by rw [abs_norm]; linarith), one_mul]
    have h2' : p.2.1 + 1 / 16 * shiftB (p.1, p.2.2) = cz := h2
    rw [hb] at h2'
    unfold cz at h2'
    linarith [hp.2.1]

/-! ### The unclasping fixes the plane; the moved child fits the contraction box -/

theorem localLift_apply_of_mem_relPlane {p : Ambient} (hp : p ∈ relPlane) : localLift p = p := by
  unfold localLift
  refine levelLift_apply_of_eq_zero localBump _ _ ?_
  show taper ‖p.2.2‖ * βLoc p.1.toReal p.2.2 = 0
  rw [hp.1, locθ₀_toReal, βLoc_eq_zero _ (by rw [abs_of_pos (by linarith [Real.two_le_pi])]; linarith [Real.two_le_pi]),
    mul_zero]

theorem localTwist_apply_of_mem_relPlane {p : Ambient} (hp : p ∈ relPlane) : localTwist p = p := by
  refine circleShear_apply_of_eq_zero _ _ ?_
  unfold ψLoc
  rw [hp.2, clamp01_of_nonpos (by unfold cz; norm_num)]
  ring

/-- The angle bound in the box centred at `locθ₀`. -/
theorem norm_coe_sub_locθ₀_le {v : ℝ} (hv : (-π ≤ v ∧ v ≤ -(23 / 64)) ∨ (-(9 / 64) ≤ v ∧ v ≤ π)) :
    ‖((v : ℝ) : Real.Angle) - locθ₀‖ ≤ π - 7 / 64 := by
  have hπ := Real.two_le_pi
  unfold locθ₀
  rw [← Real.Angle.coe_sub]
  rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [show v - (π - 1 / 4) = (v - (π - 1 / 4) + 2 * π) - 2 * π by ring, Real.Angle.coe_sub (v - (π - 1 / 4) + 2 * π),
      Real.Angle.coe_two_pi, sub_zero, norm_angle_coe (by rw [abs_le]; constructor <;> linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · rw [norm_angle_coe (by rw [abs_le]; constructor <;> linarith), abs_le]
    constructor <;> linarith

/-- After the shift and the unclasping, the child lies in the contraction box with norm `≤ 125/128`, and its fibre
coordinate is within `33/64` of the first strand. -/
theorem moved_relLocalTube_bounds {q : Ambient} (hq : q ∈ relLocalTube) :
    cNorm locθ₀ cz locR₁ (3 / 2) (localTwist (localLift q)) ≤ 125 / 128 ∧
      ‖(localTwist (localLift q)).2.2 - lq‖ ≤ 33 / 64 := by
  obtain ⟨p, hp, rfl⟩ := hq
  have hw := norm_snd_snd_le_of_mem_localTube hp
  have hy1 : -(1 / 32) ≤ p.2.1 := hp.2.1
  have hy2 : p.2.1 ≤ 0 := hp.2.2
  have hπ := Real.two_le_pi
  have hπ4 := Real.pi_le_four
  set bS := shiftB (p.1, p.2.2) with hbS
  have hbS0 : 0 ≤ bS := shiftB_nonneg _
  have hbS1 : bS ≤ 1 := shiftB_le_one _
  set β := βLoc p.1.toReal p.2.2 with hβdef
  have hβ0 : 0 ≤ β := βLoc_nonneg _ _
  have hβ1 : β ≤ 1 := βLoc_le_one _ _
  -- at most one of the two bumps is active
  have hdisj : bS = 0 ∨ β = 0 := by
    by_cases hfar : 1 / 8 ≤ ‖p.1 - locθ₀‖
    · exact Or.inl (shiftB_eq_zero_of_angle hfar)
    · right
      push Not at hfar
      have hu : |p.1.toReal - (π - 1 / 4)| < 1 / 8 := by
        set δ := (p.1 - locθ₀).toReal with hδ
        have hδ' : |δ| < 1 / 8 := by rw [hδ, ← norm_angle_eq_abs_toReal]; exact hfar
        have hrepr : p.1 = ((π - 1 / 4 + δ : ℝ) : Real.Angle) := by
          rw [Real.Angle.coe_add, hδ, Real.Angle.coe_toReal]; unfold locθ₀; abel
        have htr : p.1.toReal = π - 1 / 4 + δ := by
          rw [hrepr, Real.Angle.toReal_coe_eq_self_iff]
          rw [abs_lt] at hδ'
          constructor <;> linarith
        rw [htr, add_sub_cancel_left]
        exact hδ'
      exact βLoc_eq_zero _ (by rw [abs_lt] at hu; rw [abs_of_pos (by linarith)]; linarith)
  have hlev0 : |p.2.1 + 1 / 16 * bS| ≤ 3 / 4 := by rw [abs_le]; constructor <;> nlinarith
  have hshift : shiftMap p = (p.1, (p.2.1 + 1 / 16 * bS, p.2.2)) := shiftMap_apply_of_mem hp
  have hlift : localLift (shiftMap p) = (p.1, (p.2.1 + 1 / 16 * bS + 1 / 16 * β, p.2.2)) := by
    rw [hshift]
    unfold localLift
    rw [levelLift_apply, localBump_b_of_le (q := (p.1, p.2.2)) (by linarith), tap_of_abs_le hlev0]
  have hlev : |p.2.1 + 1 / 16 * bS + 1 / 16 * β| ≤ 3 / 4 := by rw [abs_le]; constructor <;> nlinarith
  set κ := clamp01 (32 * (p.2.1 + 1 / 16 * bS + 1 / 16 * β)) with hκdef
  have hκ0 : 0 ≤ κ := clamp01_nonneg _
  have hκ1 : κ ≤ 1 := clamp01_le_one _
  have htw : localTwist (localLift (shiftMap p)) =
      (((p.1.toReal - κ / 2 : ℝ) : Real.Angle), (p.2.1 + 1 / 16 * bS + 1 / 16 * β, p.2.2)) := by
    rw [hlift]
    unfold localTwist
    rw [circleShear_apply, ψLoc_of_le hlev (by linarith)]
    congr 1
    rw [show p.1.toReal - κ / 2 = p.1.toReal + -(1 / 2) * κ by ring, Real.Angle.coe_add, Real.Angle.coe_toReal]
  -- the angle avoids the arc
  have hv : (-π ≤ p.1.toReal - κ / 2 ∧ p.1.toReal - κ / 2 ≤ -(23 / 64)) ∨
      (-(9 / 64) ≤ p.1.toReal - κ / 2 ∧ p.1.toReal - κ / 2 ≤ π) := by
    rcases hdisj with h0 | h0
    · have hmem := localAngle_mem hp
      simp only at hmem
      rw [← hβdef] at hmem
      rw [hκdef, h0, mul_zero, add_zero]
      exact hmem
    · by_cases hfar : 1 / 8 ≤ ‖p.1 - locθ₀‖
      · have hb0 : bS = 0 := shiftB_eq_zero_of_angle hfar
        have hmem := localAngle_mem hp
        simp only at hmem
        rw [← hβdef] at hmem
        rw [hκdef, hb0, mul_zero, add_zero]
        exact hmem
      · push Not at hfar
        right
        have hθ1 : π - 3 / 8 < p.1.toReal := by
          have hrepr : p.1 = (((π - 1 / 4) + (p.1 - locθ₀).toReal : ℝ) : Real.Angle) := by
            rw [Real.Angle.coe_add, Real.Angle.coe_toReal]; unfold locθ₀; abel
          have hδ' : |(p.1 - locθ₀).toReal| < 1 / 8 := by rw [← norm_angle_eq_abs_toReal]; exact hfar
          rw [abs_lt] at hδ'
          have htr : p.1.toReal = π - 1 / 4 + (p.1 - locθ₀).toReal := by
            conv_lhs => rw [hrepr]
            rw [Real.Angle.toReal_coe_eq_self_iff]
            constructor <;> linarith
          rw [htr]; linarith
        have hθ2 : p.1.toReal ≤ π := Real.Angle.toReal_le_pi _
        constructor <;> linarith
  rw [htw]
  constructor
  · show max (‖((p.1.toReal - κ / 2 : ℝ) : Real.Angle) - locθ₀‖ / locR₁)
      (|(p.2.1 + 1 / 16 * bS + 1 / 16 * β) - cz| / (3 / 2)) ≤ 125 / 128
    refine max_le ?_ ?_
    · rw [div_le_iff₀ locR₁_pos]
      unfold locR₁
      have := norm_coe_sub_locθ₀_le hv
      nlinarith
    · rw [div_le_iff₀ (by norm_num)]
      unfold cz
      have hsum : 1 / 16 * bS + 1 / 16 * β ≤ 1 / 16 := by
        rcases hdisj with h0 | h0 <;> rw [h0] <;> nlinarith
      rw [abs_le]; constructor <;> nlinarith
  · show ‖p.2.2 - lq‖ ≤ 33 / 64
    calc ‖p.2.2 - lq‖ ≤ ‖p.2.2‖ + ‖lq‖ := _root_.norm_sub_le _ _
      _ ≤ 17 / 64 + 1 / 4 := by rw [norm_lq]; linarith
      _ = 33 / 64 := by norm_num

/-! ### The compactness bound near the plane -/

/-- The moved child. -/
def movedRel : Set Ambient := (fun q => localTwist (localLift q)) '' relLocalTube

theorem isCompact_movedRel : IsCompact movedRel :=
  isCompact_relLocalTube.image (localTwist.continuous.comp localLift.continuous)

theorem norm_sub_lq_le_of_mem_movedRel_of_mem_relPlane {x : Ambient} (hx : x ∈ movedRel) (hP : x ∈ relPlane) :
    ‖x.2.2 - lq‖ ≤ 1 / 64 := by
  obtain ⟨q, hq, hqx⟩ := hx
  have hfix : localTwist (localLift x) = x := by
    rw [localLift_apply_of_mem_relPlane hP, localTwist_apply_of_mem_relPlane hP]
  have e1 : localTwist (localLift q) = localTwist (localLift x) := hqx.trans hfix.symm
  have hqx' : q = x := localLift.injective (localTwist.injective e1)
  rw [hqx'] at hq
  exact norm_sub_lq_le_of_mem_relLocalTube_of_mem_relPlane hq hP

theorem cNorm_eq_zero_imp {x : Ambient} (h : cNorm locθ₀ cz locR₁ (3 / 2) x = 0) : x ∈ relPlane := by
  unfold cNorm at h
  have h1 : ‖x.1 - locθ₀‖ / locR₁ ≤ 0 := h ▸ le_max_left _ _
  have h2 : |x.2.1 - cz| / (3 / 2) ≤ 0 := h ▸ le_max_right _ _
  rw [div_le_iff₀ locR₁_pos, zero_mul] at h1
  rw [div_le_iff₀ (by norm_num), zero_mul] at h2
  exact ⟨sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h1 (norm_nonneg _))),
    sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h2 (abs_nonneg _)))⟩

/-- Near the plane, the moved child is near the first strand's meridional disk. -/
theorem exists_deltaZ {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ movedRel, cNorm locθ₀ cz locR₁ (3 / 2) x < δ → ‖x.2.2 - lq‖ ≤ 1 / 64 + η := by
  set K := movedRel ∩ {x : Ambient | 1 / 64 + η ≤ ‖x.2.2 - lq‖} with hK
  have hKc : IsCompact K :=
    isCompact_movedRel.inter_right (isClosed_le continuous_const (continuous_snd.snd.sub continuous_const).norm)
  have hcont : Continuous (cNorm locθ₀ cz locR₁ (3 / 2)) := continuous_cNorm _ _ _ _
  rcases K.eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, one_pos, fun x hx _ => ?_⟩
    by_contra hlt
    push Not at hlt
    have : x ∈ K := ⟨hx, hlt.le⟩
    rw [hempty] at this
    exact this.elim
  · obtain ⟨x₀, hx₀K, hmin⟩ := hKc.exists_isMinOn hne hcont.continuousOn
    refine ⟨cNorm locθ₀ cz locR₁ (3 / 2) x₀, ?_, fun x hx hlt => ?_⟩
    · rcases (cNorm_nonneg locθ₀ cz locR₁_pos x₀).lt_or_eq with h | h
      · exact h
      · exfalso
        have hP := cNorm_eq_zero_imp h.symm
        have h1 := norm_sub_lq_le_of_mem_movedRel_of_mem_relPlane hx₀K.1 hP
        have h2 : 1 / 64 + η ≤ ‖x₀.2.2 - lq‖ := hx₀K.2
        linarith
    · by_contra hlt'
      push Not at hlt'
      have hxK : x ∈ K := ⟨hx, hlt'.le⟩
      exact absurd hlt (not_lt.2 (hmin hxK))

/-! ### The disk-fixing contractions -/

/-- The box norm of the circle contraction towards `(locθ₀, cz)`. -/
def uNormZ (q : Real.Angle × ℝ) : ℝ := max (‖q.1 - locθ₀‖ / locR₁) (|q.2 - cz| / (3 / 2))

theorem continuous_uNormZ : Continuous uNormZ :=
  ((continuous_fst.sub continuous_const).norm.div_const _).max ((continuous_snd.sub continuous_const).abs.div_const _)

theorem uNormZ_nonneg (q : Real.Angle × ℝ) : 0 ≤ uNormZ q :=
  le_max_of_le_left (div_nonneg (norm_nonneg _) locR₁_pos.le)

theorem cNorm_eq_uNormZ (p : Ambient) : cNorm locθ₀ cz locR₁ (3 / 2) p = uNormZ (p.1, p.2.1) := rfl

theorem uNormZ_of_mem_relPlane {p : Ambient} (hp : p ∈ relPlane) : uNormZ (p.1, p.2.1) = 0 := by
  unfold uNormZ
  simp only
  rw [hp.1, hp.2, sub_self, sub_self, norm_zero, abs_zero, zero_div, zero_div, max_self]

/-- The bump in the box norm: `0` for `r ≤ δ/2`, `1` on `[δ, 125/128]`, `0` for `r ≥ 1`. -/
def bumpZ (δ r : ℝ) : ℝ := rcut (δ / 2) δ r * cut (125 / 128) 1 r

theorem continuous_bumpZ (δ : ℝ) : Continuous (bumpZ δ) := (continuous_rcut _ _).mul (continuous_cut _ _)
theorem bumpZ_nonneg (δ r : ℝ) : 0 ≤ bumpZ δ r := mul_nonneg (rcut_nonneg _ _ _) (cut_nonneg _ _ _)
theorem bumpZ_le_one (δ r : ℝ) : bumpZ δ r ≤ 1 :=
  calc bumpZ δ r ≤ 1 * 1 := mul_le_mul (rcut_le_one _ _ _) (cut_le_one _ _ _) (cut_nonneg _ _ _) zero_le_one
    _ = 1 := one_mul 1

theorem bumpZ_of_le_half {δ r : ℝ} (hδ : 0 < δ) (hr0 : 0 ≤ r) (hr : r ≤ δ / 2) : bumpZ δ r = 0 := by
  rw [bumpZ, rcut_of_abs_le (by linarith) (by rw [abs_of_nonneg hr0]; exact hr), zero_mul]

theorem bumpZ_of_one_le {δ r : ℝ} (hr0 : 0 ≤ r) (hr : 1 ≤ r) : bumpZ δ r = 0 := by
  rw [bumpZ, cut_of_le_abs (by norm_num) (by rw [abs_of_nonneg hr0]; exact hr), mul_zero]

theorem bumpZ_of_mem {δ r : ℝ} (hδ : 0 < δ) (hr1 : δ ≤ r) (hr2 : r ≤ 125 / 128) : bumpZ δ r = 1 := by
  have hr0 : 0 ≤ r := hδ.le.trans hr1
  rw [bumpZ, rcut_of_le_abs (by linarith) (by rw [abs_of_nonneg hr0]; exact hr1),
    cut_of_abs_le (by norm_num) (by rw [abs_of_nonneg hr0]; exact hr2), one_mul]

/-- The factor of the fibre contraction: `1` near the plane and far away, `l` on the moved child away from it. -/
def ℓ₁Z (δ l : ℝ) (q : Real.Angle × ℝ) : ℝ := 1 - (1 - l) * bumpZ δ (uNormZ q)

theorem continuous_ℓ₁Z (δ l : ℝ) : Continuous (ℓ₁Z δ l) :=
  continuous_const.sub (continuous_const.mul ((continuous_bumpZ δ).comp continuous_uNormZ))

theorem ℓ₁Z_le_one {δ l : ℝ} (hl1 : l ≤ 1) (q : Real.Angle × ℝ) : ℓ₁Z δ l q ≤ 1 := by
  unfold ℓ₁Z
  have := mul_nonneg (sub_nonneg.2 hl1) (bumpZ_nonneg δ (uNormZ q))
  linarith

theorem le_ℓ₁Z {δ l : ℝ} (hl1 : l ≤ 1) (q : Real.Angle × ℝ) : l ≤ ℓ₁Z δ l q := by
  unfold ℓ₁Z
  have := mul_le_mul_of_nonneg_left (bumpZ_le_one δ (uNormZ q)) (sub_nonneg.2 hl1)
  linarith

theorem ℓ₁Z_of_le_half {δ l : ℝ} (hδ : 0 < δ) {q : Real.Angle × ℝ} (h : uNormZ q ≤ δ / 2) : ℓ₁Z δ l q = 1 := by
  rw [ℓ₁Z, bumpZ_of_le_half hδ (uNormZ_nonneg q) h, mul_zero, sub_zero]

theorem ℓ₁Z_of_one_le {δ l : ℝ} {q : Real.Angle × ℝ} (h : 1 ≤ uNormZ q) : ℓ₁Z δ l q = 1 := by
  rw [ℓ₁Z, bumpZ_of_one_le (uNormZ_nonneg q) h, mul_zero, sub_zero]

theorem ℓ₁Z_of_mem {δ l : ℝ} (hδ : 0 < δ) {q : Real.Angle × ℝ} (h1 : δ ≤ uNormZ q) (h2 : uNormZ q ≤ 125 / 128) :
    ℓ₁Z δ l q = l := by
  rw [ℓ₁Z, bumpZ_of_mem hδ h1 h2, mul_one]; ring

/-- The factor of the circle contraction: `l'` near the first strand, `1` far from it. -/
def ℓ₂Z (l' : ℝ) (w : ℂ) : ℝ := 1 - (1 - l') * cut 1 (5 / 4) ‖w - lq‖

theorem continuous_ℓ₂Z (l' : ℝ) : Continuous (ℓ₂Z l') :=
  continuous_const.sub (continuous_const.mul ((continuous_cut _ _).comp (continuous_id.sub continuous_const).norm))

theorem ℓ₂Z_le_one {l' : ℝ} (hl1 : l' ≤ 1) (w : ℂ) : ℓ₂Z l' w ≤ 1 := by
  unfold ℓ₂Z
  have := mul_nonneg (sub_nonneg.2 hl1) (cut_nonneg 1 (5 / 4) ‖w - lq‖)
  linarith

theorem le_ℓ₂Z {l' : ℝ} (hl1 : l' ≤ 1) (w : ℂ) : l' ≤ ℓ₂Z l' w := by
  unfold ℓ₂Z
  have := mul_le_mul_of_nonneg_left (cut_le_one 1 (5 / 4) ‖w - lq‖) (sub_nonneg.2 hl1)
  linarith

theorem ℓ₂Z_of_le {l' : ℝ} {w : ℂ} (h : ‖w - lq‖ ≤ 1) : ℓ₂Z l' w = l' := by
  rw [ℓ₂Z, cut_of_abs_le (by norm_num) (by rw [abs_of_nonneg (norm_nonneg _)]; exact h), mul_one]; ring

theorem ℓ₂Z_of_ge {l' : ℝ} {w : ℂ} (h : 5 / 4 ≤ ‖w - lq‖) : ℓ₂Z l' w = 1 := by
  rw [ℓ₂Z, cut_of_le_abs (by norm_num) (by rw [abs_of_nonneg (norm_nonneg _)]; exact h), mul_zero, sub_zero]

section ContractionsZ

variable (δ : ℝ) {l : ℝ} (hδ : 0 < δ) (hl : 0 < l) (hl1 : l ≤ 1)

/-- The fibre contraction towards the first strand. -/
def relZH₁ : Ambient ≃ₜ Ambient :=
  fibreContraction lq (ℓ₁Z δ l) (R := 3 / 2) (by norm_num) hl (le_ℓ₁Z hl1) (ℓ₁Z_le_one hl1) (continuous_ℓ₁Z δ l)

include hδ in
theorem relZH₁_apply_of_mem_relPlane {p : Ambient} (hp : p ∈ relPlane) : relZH₁ δ hl hl1 p = p :=
  fibreContraction_apply_of_eq_one lq (ℓ₁Z δ l) (by norm_num) hl (le_ℓ₁Z hl1) (ℓ₁Z_le_one hl1) (continuous_ℓ₁Z δ l)
    (ℓ₁Z_of_le_half hδ (by rw [uNormZ_of_mem_relPlane hp]; positivity))

theorem relZH₁_fst (p : Ambient) : (relZH₁ δ hl hl1 p).1 = p.1 := rfl
theorem relZH₁_snd_fst (p : Ambient) : (relZH₁ δ hl hl1 p).2.1 = p.2.1 := rfl

theorem relZH₁_apply_of_notMem {p : Ambient} (hp : p ∉ solidTorus 2) : relZH₁ δ hl hl1 p = p := by
  refine fibreContraction_apply_of_notMem_solidTorus lq (ℓ₁Z δ l) (by norm_num) hl (le_ℓ₁Z hl1) (ℓ₁Z_le_one hl1)
    (continuous_ℓ₁Z δ l) (by rw [norm_lq]; norm_num) (fun q hq => ℓ₁Z_of_one_le ?_) hp
  unfold uNormZ
  refine le_max_of_le_right ?_
  rw [le_div_iff₀ (by norm_num), one_mul]
  have := abs_sub_abs_le_abs_sub q.2 cz
  rw [show |cz| = 1 / 64 by unfold cz; norm_num] at this
  linarith

theorem relZH₁_mem_solidTorus {r : ℝ} (hr : 7 / 4 ≤ r) {p : Ambient} (hp : p ∈ solidTorus r) :
    relZH₁ δ hl hl1 p ∈ solidTorus r :=
  fibreContraction_mem_solidTorus lq (ℓ₁Z δ l) (by norm_num) hl (le_ℓ₁Z hl1) (ℓ₁Z_le_one hl1) (continuous_ℓ₁Z δ l)
    (by rw [norm_lq]; linarith) hp

theorem norm_sub_relZH₁_le (p : Ambient) : ‖(relZH₁ δ hl hl1 p).2.2 - lq‖ ≤ ‖p.2.2 - lq‖ :=
  norm_sub_fibreContraction_le lq (ℓ₁Z δ l) (by norm_num) hl (le_ℓ₁Z hl1) (ℓ₁Z_le_one hl1) (continuous_ℓ₁Z δ l) p

include hδ in
theorem norm_sub_relZH₁_of_mem {p : Ambient} (h1 : δ ≤ uNormZ (p.1, p.2.1)) (h2 : uNormZ (p.1, p.2.1) ≤ 125 / 128)
    (hw : ‖p.2.2 - lq‖ ≤ 3 / 4) : ‖(relZH₁ δ hl hl1 p).2.2 - lq‖ = l * ‖p.2.2 - lq‖ := by
  unfold relZH₁
  rw [norm_sub_fibreContraction_of_le_half _ _ _ _ _ _ _
    (by unfold fibreNorm; rw [div_le_iff₀ (by norm_num)]; linarith), ℓ₁Z_of_mem hδ h1 h2]

variable {l' : ℝ} (hl' : 0 < l') (hl'1 : l' ≤ 1)

/-- The circle contraction towards `(locθ₀, cz)`. -/
def relZH₂ : Ambient ≃ₜ Ambient :=
  circleContraction locθ₀ cz (ℓ₂Z l') locR₁_pos locR₁_lt_pi (by norm_num : (0 : ℝ) < 3 / 2) (continuous_ℓ₂Z l') hl'
    (le_ℓ₂Z hl'1) (ℓ₂Z_le_one hl'1)

theorem relZH₂_apply_of_mem_relPlane {p : Ambient} (hp : p ∈ relPlane) : relZH₂ hl' hl'1 p = p :=
  circleContraction_apply_of_mem_plane locθ₀ cz (ℓ₂Z l') locR₁_pos locR₁_lt_pi (by norm_num : (0 : ℝ) < 3 / 2)
    (continuous_ℓ₂Z l') hl' (le_ℓ₂Z hl'1) (ℓ₂Z_le_one hl'1) hp.1 hp.2

theorem relZH₂_snd_snd (p : Ambient) : (relZH₂ hl' hl'1 p).2.2 = p.2.2 := rfl

theorem relZH₂_apply_of_notMem {p : Ambient} (hp : p ∉ solidTorus 2) : relZH₂ hl' hl'1 p = p := by
  refine circleContraction_apply_of_notMem_solidTorus locθ₀ cz (ℓ₂Z l') locR₁_pos locR₁_lt_pi
    (by norm_num : (0 : ℝ) < 3 / 2) (continuous_ℓ₂Z l') hl' (le_ℓ₂Z hl'1) (ℓ₂Z_le_one hl'1)
    (by rw [show |cz| = 1 / 64 by unfold cz; norm_num]; norm_num) (fun w hw => ℓ₂Z_of_ge ?_) hp
  have := norm_sub_norm_le w lq
  rw [norm_lq] at this
  linarith

theorem relZH₂_mem_solidTorus {r : ℝ} (hr : 1 / 64 ≤ r) {p : Ambient} (hp : p ∈ solidTorus r) :
    relZH₂ hl' hl'1 p ∈ solidTorus r :=
  circleContraction_mem_solidTorus locθ₀ cz (ℓ₂Z l') locR₁_pos locR₁_lt_pi (by norm_num : (0 : ℝ) < 3 / 2)
    (continuous_ℓ₂Z l') hl' (le_ℓ₂Z hl'1) (ℓ₂Z_le_one hl'1)
    (by rw [show |cz| = 1 / 64 by unfold cz; norm_num]; exact hr) hp

theorem uNormZ_relZH₂ (p : Ambient) :
    uNormZ ((relZH₂ hl' hl'1 p).1, (relZH₂ hl' hl'1 p).2.1) = profile (ℓ₂Z l' p.2.2) (uNormZ (p.1, p.2.1)) :=
  cNorm_circleContraction locθ₀ cz (ℓ₂Z l') locR₁_pos locR₁_lt_pi (by norm_num : (0 : ℝ) < 3 / 2)
    (continuous_ℓ₂Z l') hl' (le_ℓ₂Z hl'1) (ℓ₂Z_le_one hl'1) p

/-- The iterated circle contraction. -/
def relZH₂Iter (m : ℕ) : Ambient ≃ₜ Ambient :=
  Nat.rec (Homeomorph.refl Ambient) (fun _ h => h.trans (relZH₂ hl' hl'1)) m

theorem relZH₂Iter_succ_apply (m : ℕ) (p : Ambient) :
    relZH₂Iter hl' hl'1 (m + 1) p = relZH₂ hl' hl'1 (relZH₂Iter hl' hl'1 m p) := rfl

theorem relZH₂Iter_snd_snd (m : ℕ) (p : Ambient) : (relZH₂Iter hl' hl'1 m p).2.2 = p.2.2 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [relZH₂Iter_succ_apply, relZH₂_snd_snd, ih]

theorem uNormZ_relZH₂Iter (m : ℕ) (p : Ambient) :
    uNormZ ((relZH₂Iter hl' hl'1 m p).1, (relZH₂Iter hl' hl'1 m p).2.1) =
      (profile (ℓ₂Z l' p.2.2))^[m] (uNormZ (p.1, p.2.1)) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [relZH₂Iter_succ_apply, uNormZ_relZH₂, relZH₂Iter_snd_snd, ih, Function.iterate_succ_apply']

theorem relZH₂Iter_apply_of_mem_relPlane (m : ℕ) {p : Ambient} (hp : p ∈ relPlane) :
    relZH₂Iter hl' hl'1 m p = p := by
  induction m with
  | zero => rfl
  | succ m ih => rw [relZH₂Iter_succ_apply, ih, relZH₂_apply_of_mem_relPlane hl' hl'1 hp]

theorem relZH₂Iter_apply_of_notMem (m : ℕ) {p : Ambient} (hp : p ∉ solidTorus 2) :
    relZH₂Iter hl' hl'1 m p = p := by
  induction m with
  | zero => rfl
  | succ m ih => rw [relZH₂Iter_succ_apply, ih, relZH₂_apply_of_notMem hl' hl'1 hp]

theorem relZH₂Iter_mem_solidTorus (m : ℕ) {r : ℝ} (hr : 1 / 64 ≤ r) {p : Ambient} (hp : p ∈ solidTorus r) :
    relZH₂Iter hl' hl'1 m p ∈ solidTorus r := by
  induction m with
  | zero => exact hp
  | succ m ih => rw [relZH₂Iter_succ_apply]; exact relZH₂_mem_solidTorus hl' hl'1 hr ih

end ContractionsZ

/-! ### The disk-fixing local unclasping -/

/-- Projection onto a closed disk: a point within `ρ + η` of `c` is within `η` of the closed `ρ`-disk around `c`. -/
theorem exists_near_closedBall {v c : ℂ} {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 ≤ η) (h : ‖v - c‖ ≤ ρ + η) :
    ∃ w', ‖w' - c‖ ≤ ρ ∧ ‖v - w'‖ ≤ η := by
  by_cases hv : ‖v - c‖ ≤ ρ
  · exact ⟨v, hv, by rw [sub_self, norm_zero]; exact hη⟩
  · push Not at hv
    have hn : 0 < ‖v - c‖ := lt_trans hρ hv
    refine ⟨c + (ρ / ‖v - c‖) • (v - c), ?_, ?_⟩
    · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρ hn), div_mul_cancel₀ _ hn.ne']
    · have e : v - (c + (ρ / ‖v - c‖) • (v - c)) = (1 - ρ / ‖v - c‖) • (v - c) := by
        rw [sub_smul, one_smul]; abel
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by rw [sub_nonneg, div_le_one hn]; exact hv.le), sub_mul,
        one_mul, div_mul_cancel₀ _ hn.ne']
      linarith

/-- **Disk-fixing local unclasping (Lemma 8.1 on the level model).** For every `s > 0` there is a homeomorphism of
the model fixing the threading plane `relPlane` pointwise, the identity outside `solidTorus 2`, preserving every
`solidTorus r` with `r ≥ 2`, which carries every point of the child `relLocalTube` to within `s` of the first strand's
meridional disk `Dz`. -/
theorem exists_localRel {s : ℝ} (hs : 0 < s) :
    ∃ g : Ambient ≃ₜ Ambient, (∀ p ∈ relPlane, g p = p) ∧ (∀ p, p ∉ solidTorus 2 → g p = p) ∧
      (∀ r, 2 ≤ r → ∀ p ∈ solidTorus r, g p ∈ solidTorus r) ∧
      ∀ p ∈ relLocalTube, ∃ q ∈ Dz, dist (g p) q ≤ s := by
  have hπ := Real.two_le_pi
  have hπ4 := Real.pi_le_four
  obtain ⟨δ₀, hδ₀, hδ₀K⟩ := exists_deltaZ (by positivity : 0 < s / 4)
  set δ := min δ₀ (125 / 128) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ128 : δ ≤ 125 / 128 := min_le_right _ _
  set l : ℝ := min (1 / 2) (s / 3) with hldef
  have hl : 0 < l := lt_min (by norm_num) (by positivity)
  have hl1 : l ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hls : l * (3 / 4) ≤ s / 4 := by
    calc l * (3 / 4) ≤ (s / 3) * (3 / 4) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by norm_num)
      _ = s / 4 := by ring
  have hl' : (0 : ℝ) < 1 / 2 := by norm_num
  have hl'1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨m, hm⟩ := exists_iterate_profile_le_half hl' (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (125 / 128 : ℝ) < 1)
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < s / 16) (by norm_num : (1 / 2 : ℝ) < 1)
  set g : Ambient ≃ₜ Ambient :=
    ((localLift.trans localTwist).trans (relZH₁ δ hl hl1)).trans (relZH₂Iter hl' hl'1 (j + m)) with hg
  have hg_apply : ∀ p, g p = relZH₂Iter hl' hl'1 (j + m) (relZH₁ δ hl hl1 (localTwist (localLift p))) :=
    fun p => rfl
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hg_apply, localLift_apply_of_mem_relPlane hp, localTwist_apply_of_mem_relPlane hp,
      relZH₁_apply_of_mem_relPlane δ hδ hl hl1 hp, relZH₂Iter_apply_of_mem_relPlane hl' hl'1 _ hp]
  · intro p hp
    have hp' : p ∉ solidTorus (7 / 8) := fun h => hp (solidTorus_mono (by norm_num) h)
    have hlp : localLift p = p := levelLift_apply_of_notMem localBump _ _ hp'
    rw [hg_apply, hlp, localTwist_apply_of_notMem hp', relZH₁_apply_of_notMem δ hl hl1 hp,
      relZH₂Iter_apply_of_notMem hl' hl'1 _ hp]
  · intro r hr p hp
    rw [hg_apply]
    refine relZH₂Iter_mem_solidTorus hl' hl'1 _ (by linarith) (relZH₁_mem_solidTorus δ hl hl1 (by linarith) ?_)
    unfold localTwist
    rw [circleShear_mem_solidTorus_iff]
    exact levelLift_mem_solidTorus localBump _ _ (by linarith) hp
  · intro p hp
    set x := localTwist (localLift p) with hx
    have hxK : x ∈ movedRel := ⟨p, hp, rfl⟩
    obtain ⟨hu, hw⟩ := moved_relLocalTube_bounds hp
    rw [← hx, cNorm_eq_uNormZ] at hu
    rw [← hx] at hw
    -- after the fibre contraction
    set x₁ := relZH₁ δ hl hl1 x with hx₁
    have hx₁w : ‖x₁.2.2 - lq‖ ≤ 1 / 64 + s / 4 := by
      by_cases hδx : δ ≤ uNormZ (x.1, x.2.1)
      · rw [hx₁, norm_sub_relZH₁_of_mem δ hδ hl hl1 hδx hu (hw.trans (by norm_num))]
        calc l * ‖x.2.2 - lq‖ ≤ l * (3 / 4) := mul_le_mul_of_nonneg_left (hw.trans (by norm_num)) hl.le
          _ ≤ s / 4 := hls
          _ ≤ 1 / 64 + s / 4 := by linarith
      · push Not at hδx
        have h := hδ₀K x hxK (by rw [cNorm_eq_uNormZ]; exact hδx.trans_le (min_le_left _ _))
        exact (norm_sub_relZH₁_le δ hl hl1 x).trans h
    have hx₁u : uNormZ (x₁.1, x₁.2.1) = uNormZ (x.1, x.2.1) := by rw [hx₁, relZH₁_fst, relZH₁_snd_fst]
    have hℓ₂ : ℓ₂Z (1 / 2) x₁.2.2 = 1 / 2 :=
      ℓ₂Z_of_le ((norm_sub_relZH₁_le δ hl hl1 x).trans (hw.trans (by norm_num)))
    -- after the iterated circle contraction
    set x₂ := relZH₂Iter hl' hl'1 (j + m) x₁ with hx₂
    have hx₂w : x₂.2.2 = x₁.2.2 := relZH₂Iter_snd_snd hl' hl'1 _ x₁
    have hx₂u : uNormZ (x₂.1, x₂.2.1) ≤ (1 / 2) ^ j * (1 / 2) := by
      rw [hx₂, uNormZ_relZH₂Iter, hℓ₂, hx₁u, Function.iterate_add_apply]
      have hhalf : (profile (1 / 2))^[m] (uNormZ (x.1, x.2.1)) ≤ 1 / 2 := hm _ (uNormZ_nonneg _) hu
      have h0 : 0 ≤ (profile (1 / 2))^[m] (uNormZ (x.1, x.2.1)) :=
        iterate_profile_nonneg hl'.le (uNormZ_nonneg _) m
      calc (profile (1 / 2))^[j] ((profile (1 / 2))^[m] (uNormZ (x.1, x.2.1)))
          ≤ (1 / 2) ^ j * (profile (1 / 2))^[m] (uNormZ (x.1, x.2.1)) :=
            iterate_profile_le_pow' hl'.le hl'1 h0 hhalf j
        _ ≤ (1 / 2) ^ j * (1 / 2) := mul_le_mul_of_nonneg_left hhalf (by positivity)
    have hsmall : 4 * ((1 / 2 : ℝ) ^ j * (1 / 2)) ≤ s / 4 := by
      calc 4 * ((1 / 2 : ℝ) ^ j * (1 / 2)) = 2 * (1 / 2) ^ j := by ring
        _ ≤ s / 4 := by linarith
    have hθ : ‖x₂.1 - locθ₀‖ ≤ s / 4 := by
      have h := norm_sub_le_cNorm locθ₀ cz locR₁_pos (R₂ := 3 / 2) x₂
      rw [cNorm_eq_uNormZ] at h
      have hR : locR₁ ≤ 4 := by unfold locR₁; linarith
      calc ‖x₂.1 - locθ₀‖ ≤ locR₁ * uNormZ (x₂.1, x₂.2.1) := h
        _ ≤ 4 * ((1 / 2) ^ j * (1 / 2)) := mul_le_mul hR hx₂u (uNormZ_nonneg _) (by norm_num)
        _ ≤ s / 4 := hsmall
    have hy : |x₂.2.1 - cz| ≤ s / 4 := by
      have h := abs_sub_le_cNorm locθ₀ cz (by norm_num : (0 : ℝ) < 3 / 2) (R₁ := locR₁) x₂
      rw [cNorm_eq_uNormZ] at h
      calc |x₂.2.1 - cz| ≤ 3 / 2 * uNormZ (x₂.1, x₂.2.1) := h
        _ ≤ 4 * ((1 / 2) ^ j * (1 / 2)) := mul_le_mul (by norm_num) hx₂u (uNormZ_nonneg _) (by norm_num)
        _ ≤ s / 4 := hsmall
    -- the nearest point of the disk
    obtain ⟨w', hw'1, hw'2⟩ := exists_near_closedBall (v := x₂.2.2) (c := lq) (by norm_num : (0 : ℝ) < 1 / 64)
      (by positivity : (0 : ℝ) ≤ s / 4) (by rw [hx₂w]; exact hx₁w)
    refine ⟨(locθ₀, (cz, w')), ⟨⟨rfl, rfl⟩, hw'1⟩, ?_⟩
    rw [hg_apply]
    show dist x₂ (locθ₀, (cz, w')) ≤ s
    rw [Prod.dist_eq, Prod.dist_eq, dist_eq_norm, Real.dist_eq, dist_eq_norm]
    exact max_le (hθ.trans (by linarith)) (max_le (hy.trans (by linarith)) (hw'2.trans (by linarith)))

theorem relLocalTube_subset : relLocalTube ⊆ solidTorus 1 := by
  rintro q ⟨p, hp, rfl⟩
  unfold shiftMap
  exact levelLift_mem_solidTorus shiftBump _ _ (by norm_num) (localTube_subset hp)

theorem mem_solidTorus_two_of_mem_Dz {q : Ambient} (hq : q ∈ Dz) : q ∈ solidTorus 2 := by
  obtain ⟨⟨-, h2⟩, h3⟩ := hq
  have hw : ‖q.2.2‖ ≤ 1 / 64 + 1 / 4 := by
    calc ‖q.2.2‖ = ‖(q.2.2 - lq) + lq‖ := by rw [sub_add_cancel]
      _ ≤ ‖q.2.2 - lq‖ + ‖lq‖ := norm_add_le _ _
      _ ≤ 1 / 64 + 1 / 4 := by rw [norm_lq]; linarith
  show ‖q.2‖ ≤ 2
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, h2]
  unfold cz
  constructor
  · norm_num
  · linarith

end Poincare4D.BingShrinking.Whitehead

namespace Poincare4D.BingShrinking

open Set Metric Topology Filter Function Whitehead

/-- **Relative local level stages shrink** (Lemma 8.1 for the design's hairs). Stages carry finitely many pairwise
disjoint charted copies of `solidTorus 2`; inside a charted torus the fixed set lies in the charted threading plane;
every component of the next stage lies in a charted `relLocalTube`; and at deep stages the charted meridional disks
`Dz` are small. Then the stages shrink relative to the fixed set. The stage is chosen before the precision of the
model move, because the charts are long in the circle direction (no uniform equicontinuity is assumed). -/
theorem shrinksInside_rel_of_localLevelStages {X : Type*} [MetricSpace X] {T : ℕ → Set X} {A : Set X}
    (hnest : ∀ k, T (k + 1) ⊆ T k)
    {n : ℕ → ℕ} (φ : ∀ k, Fin (n k) → OpenPartialHomeomorph Ambient X)
    (hsrc : ∀ k m, solidTorus 2 ⊆ (φ k m).source)
    (hsub : ∀ k m, φ k m '' solidTorus 2 ⊆ T k)
    (hdisj : ∀ k, Pairwise fun m m' => Disjoint (φ k m '' solidTorus 2) (φ k m' '' solidTorus 2))
    (hA : ∀ k m, A ∩ φ k m '' solidTorus 2 ⊆ φ k m '' (relPlane ∩ solidTorus 2))
    (hcomp : ∀ k, ∀ x ∈ T (k + 1), ∃ m, connectedComponentIn (T (k + 1)) x ⊆ φ k m '' relLocalTube)
    (hthin : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k, K ≤ k → ∀ m, ∀ q ∈ Dz, ∀ q' ∈ Dz, dist (φ k m q) (φ k m q') < ε) :
    ShrinksInside T A := by
  intro i ε hε
  obtain ⟨K, hK⟩ := hthin (ε / 3) (by positivity)
  set k := max i K with hkdef
  have hki : i ≤ k := le_max_left _ _
  have hkK : K ≤ k := le_max_right _ _
  have hTk : T k ⊆ T i := antitone_nat_of_succ_le hnest hki
  have h12 : solidTorus 1 ⊆ solidTorus 2 := solidTorus_mono (by norm_num)
  -- uniform continuity of the finitely many charts of stage `k` on the compact model torus
  have hunif : ∀ m, ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ solidTorus 2, ∀ q ∈ solidTorus 2,
      dist p q < δ → dist (φ k m p) (φ k m q) < ε / 3 := by
    intro m
    have hc : ContinuousOn (φ k m) (solidTorus 2) := (φ k m).continuousOn.mono (hsrc k m)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_solidTorus 2).uniformContinuousOn_of_continuous hc) (ε / 3) (by positivity)
    exact ⟨δ, hδ, hδ'⟩
  choose δ hδpos hδ using hunif
  obtain ⟨d, hd, hdle⟩ := exists_pos_forall_le_fin δ hδpos
  obtain ⟨g, hgd, hgT, hgtor, hgnear⟩ := exists_localRel (half_pos hd)
  -- the transported moves
  have hmove : ∀ m, ∃ H : X ≃ₜ X, (∀ z ∈ (φ k m).source, H (φ k m z) = φ k m (g z)) ∧
      ∀ x, x ∉ φ k m '' solidTorus 2 → H x = x := fun m =>
    (φ k m).exists_transport' g (isCompact_solidTorus _) (hsrc k m) (fun z hz => hgT z hz)
      (fun z hz => hgtor 2 le_rfl z hz)
  choose H hH using hmove
  have hmaps : ∀ m, ∀ x ∈ φ k m '' solidTorus 2, H m x ∈ φ k m '' solidTorus 2 := by
    rintro m x ⟨z, hz, rfl⟩
    rw [(hH m).1 z (hsrc k m hz)]
    exact ⟨_, hgtor 2 le_rfl z hz, rfl⟩
  obtain ⟨G, hG₁, hG₂⟩ := exists_homeomorph_of_pairwise_disjoint_supports (fun m => φ k m '' solidTorus 2) H
    (hdisj k) hmaps (fun m x hx => (hH m).2 x hx)
  refine ⟨k + 1, G, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases htor : ∃ m, x ∈ φ k m '' solidTorus 2
    · obtain ⟨m, hm⟩ := htor
      obtain ⟨z, ⟨hzd, hz2⟩, rfl⟩ := hA k m ⟨hx, hm⟩
      rw [hG₁ m _ hm, (hH m).1 z (hsrc k m hz2), hgd z hzd]
    · push Not at htor
      exact hG₂ x htor
  · intro x hx
    exact hG₂ x fun m hm => hx (hTk (hsub k m hm))
  · intro x hx
    by_cases htor : ∃ m, x ∈ φ k m '' solidTorus 2
    · obtain ⟨m, hm⟩ := htor
      rw [hG₁ m x hm]
      have hconn : IsConnected (φ k m '' solidTorus 2) :=
        (isConnected_solidTorus (by norm_num)).image _ ((φ k m).continuousOn.mono (hsrc k m))
      exact hconn.isPreconnected.subset_connectedComponentIn hm ((hsub k m).trans hTk) (hmaps m x hm)
    · push Not at htor
      rw [hG₂ x htor]
      exact mem_connectedComponentIn hx
  · intro x hx x' hx'
    obtain ⟨m, hm⟩ := hcomp k x hx
    -- every point of the component ends within `ε/3` of the charted disk
    have key : ∀ y ∈ connectedComponentIn (T (k + 1)) x, ∃ q ∈ Dz, dist (G y) (φ k m q) < ε / 3 := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := hm hy
      have hz2 : z ∈ solidTorus 2 := h12 (relLocalTube_subset hz)
      rw [hG₁ m _ ⟨z, hz2, rfl⟩, (hH m).1 z (hsrc k m hz2)]
      obtain ⟨q, hq, hgq⟩ := hgnear z hz
      refine ⟨q, hq, hδ m (g z) (hgtor 2 le_rfl z hz2) q (mem_solidTorus_two_of_mem_Dz hq) ?_⟩
      calc dist (g z) q ≤ d / 2 := hgq
        _ < d := half_lt_self hd
        _ ≤ δ m := hdle m
    obtain ⟨q, hq, h1⟩ := key x (mem_connectedComponentIn hx)
    obtain ⟨q', hq', h2⟩ := key x' hx'
    have h3 := hK k hkK m q hq q' hq'
    calc dist (G x) (G x') ≤ dist (G x) (φ k m q) + dist (φ k m q) (φ k m q') + dist (φ k m q') (G x') :=
          dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by rw [dist_comm (φ k m q') (G x')]; linarith
      _ = ε := by ring

end Poincare4D.BingShrinking
