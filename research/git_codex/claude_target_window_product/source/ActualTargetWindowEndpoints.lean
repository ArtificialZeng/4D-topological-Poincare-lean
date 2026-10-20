import ActualTargetWindowMarkings
import ActualTargetWindowBandBounds

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.TargetWindowProduct

open Complex Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.BingShrinking.Whitehead

def untwistDisk (u : Real.Angle) (ζ : ℂ) (hζ : ‖ζ‖ ≤ 2) : closedBall (0 : ℂ) 2 :=
  ⟨(u.toCircle : ℂ)⁻¹ ^ 2 * ζ, by
    rw [mem_closedBall_zero_iff, norm_mul, norm_pow, norm_inv, Circle.norm_coe]
    simpa using hζ⟩

theorem norm_untwistDisk (u : Real.Angle) (ζ : ℂ) (hζ : ‖ζ‖ ≤ 2) :
    ‖(untwistDisk u ζ hζ : ℂ)‖ = ‖ζ‖ := by
  dsimp [untwistDisk]
  rw [norm_mul, norm_pow, norm_inv, Circle.norm_coe]
  norm_num

theorem twist_untwistDisk (u : Real.Angle) (ζ : ℂ) (hζ : ‖ζ‖ ≤ 2) :
    (u.toCircle : ℂ) ^ 2 * (untwistDisk u ζ hζ : ℂ) = ζ := by
  dsimp [untwistDisk]
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (Circle.coe_ne_zero _)]
  norm_num

/-- The original longitude and zero-framing transverse parameter of a tube-chart point. -/
def tubeBoundaryParam (u : Real.Angle) (ζ : ℂ) (hζ : ‖ζ‖ ≤ 2) : Parameters :=
  (-u, untwistDisk u ζ hζ)

theorem target_tubeBoundaryParam (s : Bool) (u : Real.Angle) (ζ : ℂ) (hζ : ‖ζ‖ ≤ 2) :
    ((target s true false (tubeBoundaryParam u ζ hζ)).1 : ℂ) =
      4 * bconj (xor s true) (tubeChart (u, ζ)).2 ∧
    ((target s true false (tubeBoundaryParam u ζ hζ)).2 : ℂ) =
      GlobalSelfPlumbing.normalRadius • ((tubeChart (u, ζ)).1.toCircle : ℂ) := by
  have hg : parameterGauge true false (tubeBoundaryParam u ζ hζ) = (u, untwistDisk u ζ hζ) := by
    simp [tubeBoundaryParam, parameterGauge]
  constructor
  · rw [target_base_baseConj, hg]
    change (4 : ℝ) • baseConj s
      (tubeChart (u, (u.toCircle : ℂ) ^ 2 * (untwistDisk u ζ hζ : ℂ))).2 = _
    rw [twist_untwistDisk]
    rfl
  · rw [target_normal, hg]
    change GlobalSelfPlumbing.normalRadius •
      ((tubeChart (u, (u.toCircle : ℂ) ^ 2 * (untwistDisk u ζ hζ : ℂ))).1.toCircle : ℂ) = _
    rw [twist_untwistDisk]

/-- Every actual tube boundary point has a corrected coface parameter on its boundary. -/
theorem tube_boundary_parameter (s : Bool) (u : Real.Angle) (ζ : ℂ) (hζ : ‖ζ‖ = 2) :
    ∃ a : Parameters, ‖(a.2 : ℂ)‖ = 2 ∧
      ((target s true false a).1 : ℂ) = 4 * bconj (xor s true) (tubeChart (u, ζ)).2 ∧
      ((target s true false a).2 : ℂ) =
        GlobalSelfPlumbing.normalRadius • ((tubeChart (u, ζ)).1.toCircle : ℂ) := by
  exact ⟨tubeBoundaryParam u ζ hζ.le, (norm_untwistDisk u ζ hζ.le).trans hζ,
    target_tubeBoundaryParam s u ζ hζ.le⟩

/-- No lateral tube boundary point lies in the deleted transverse interior. -/
theorem tube_boundary_not_interior (s : Bool) (u : Real.Angle) (ζ : ℂ) (hζ : ‖ζ‖ = 2)
    (a : Parameters) (ha : ‖(a.2 : ℂ)‖ < 2)
    (hbase : ((target s true false a).1 : ℂ) = 4 * bconj (xor s true) (tubeChart (u, ζ)).2)
    (hnormal : ((target s true false a).2 : ℂ) =
      GlobalSelfPlumbing.normalRadius • ((tubeChart (u, ζ)).1.toCircle : ℂ)) : False := by
  obtain ⟨b, hb, hq, hv⟩ := tube_boundary_parameter s u ζ hζ
  have he := injective_target s true false
    (Prod.ext (Subtype.ext (hbase.trans hq.symm)) (Subtype.ext (hnormal.trans hv.symm)))
  rw [he, hb] at ha
  exact (lt_irrefl _ ha)

theorem holeI_floor (s : Bool) : holeI s thF' = 1 := by
  rw [holeI, WI_of_ge thF'_ge]
  cases s <;> norm_num [baseConj, lq, map_inv₀, map_ofNat]

theorem holeIII_floor (s : Bool) : holeIII s thF' = -1 := by
  rw [holeIII_eq, holeI_floor]

/-- The actual flat floor pants avoid precisely the open coface disks. -/
theorem floor_page_not_interior (s : Bool) {q : ℂ} (hq : q ∈ floorPage)
    (a : Parameters) (ha : ‖(a.2 : ℂ)‖ < 2)
    (hbase : ((target s true false a).1 : ℂ) = q)
    (hnormal : ((target s true false a).2 : ℂ) =
      GlobalSelfPlumbing.normalRadius • ((Circle.exp thF' : Circle) : ℂ)) : False := by
  have hlevel : thF' ∈ levelRange := by
    change (1 / 4 : ℝ) ≤ thF' ∧ thF' ≤ thF'
    exact ⟨by unfold thF'; linarith [Real.two_le_pi], le_rfl⟩
  rcases target_level_classify s false hlevel a hnormal with hu | hu
  · have he : a = ((((Real.pi - vL thF' : ℝ)) : Real.Angle), a.2) := Prod.ext hu rfl
    have hn := target_hole_arcI s false hlevel a.2
    rw [holeI_floor, ← he, hbase] at hn
    unfold wtr at hn
    nlinarith [hq.2.1]
  · have he : a = ((((vR thF' : ℝ)) : Real.Angle), a.2) := Prod.ext hu rfl
    have hn := target_hole_arcIII s false hlevel a.2
    rw [holeIII_floor, ← he, hbase] at hn
    rw [sub_neg_eq_add] at hn
    unfold wtr at hn
    nlinarith [hq.2.2]

theorem floorSurf_subset_targetWindowCoord (s : Bool) :
    floorSurf (xor s true) ⊆ targetWindowCoord s := by
  intro x hx
  rcases hx with hpage | ⟨p, hp, rfl⟩
  · obtain ⟨θ, q⟩ := x
    obtain ⟨hθ, hq⟩ := hpage
    have hθ' : θ = thF' := hθ
    subst θ
    refine ⟨⟨le_rfl, by unfold thF'; linarith⟩, hq.1, ?_⟩
    rintro ⟨a, ha, hbase, hnormal⟩
    exact floor_page_not_interior s hq a ha hbase hnormal
  · refine ⟨bandLev_mem_windowInterval hp, (norm_bandPt_base _ hp).trans (by norm_num), ?_⟩
    rintro ⟨a, ha, hbase, hnormal⟩
    apply tube_boundary_not_interior s ((p.1 : ℝ) : Real.Angle) p.2 hp.2.2 a ha hbase
    simpa only [tubeChart_band_fst hp, Real.Angle.toCircle_coe, bandPt] using hnormal

theorem windowR_interval (s : Bool) {x : ℝ × ℂ} (hx : x.1 ∈ windowInterval) :
    (windowR s x).1 ∈ windowInterval := by
  change thF' ≤ x.1 ∧ x.1 ≤ 2 * Real.pi + 1 / 4 at hx
  change thF' ≤ 4 * Real.pi - x.1 ∧ 4 * Real.pi - x.1 ≤ 2 * Real.pi + 1 / 4
  unfold thF' at *
  constructor <;> linarith

theorem bconj_mul (c : Bool) (z w : ℂ) : bconj c (z * w) = bconj c z * bconj c w := by
  cases c <;> simp [bconj, map_mul]

theorem exp_four_pi_sub (θ : ℝ) : Circle.exp (4 * Real.pi - θ) = Circle.exp (-θ) := by
  rw [show 4 * Real.pi - θ = (2 * Real.pi + 2 * Real.pi) - θ by ring,
    Circle.exp_sub, Circle.exp_add, Circle.exp_two_pi]
  simp

theorem holeI_ceiling (s : Bool) : holeI s (1 / 4) = bconj (xor s true) Complex.I := by
  rw [holeI, WI_of_le (by norm_num)]
  cases s <;> norm_num [baseConj, bconj, liq, map_inv₀, map_ofNat] <;> ring

theorem holeIII_ceiling (s : Bool) : holeIII s (1 / 4) = -bconj (xor s true) Complex.I := by
  rw [holeIII_eq, holeI_ceiling]

theorem ceiling_page_not_interior (s : Bool) {q : ℂ} (hq : q ∈ floorPage)
    (a : Parameters) (ha : ‖(a.2 : ℂ)‖ < 2)
    (hbase : ((target s true false a).1 : ℂ) = (windowR s (thF', q)).2)
    (hnormal : ((target s true false a).2 : ℂ) =
      GlobalSelfPlumbing.normalRadius • ((Circle.exp (windowR s (thF', q)).1 : Circle) : ℂ)) : False := by
  have hlevel : (1 / 4 : ℝ) ∈ levelRange := by
    change (1 / 4 : ℝ) ≤ 1 / 4 ∧ (1 / 4 : ℝ) ≤ thF'
    exact ⟨le_rfl, by unfold thF'; linarith [Real.two_le_pi]⟩
  have hnormal' : ((target s true false a).2 : ℂ) =
      GlobalSelfPlumbing.normalRadius • ((Circle.exp (1 / 4) : Circle) : ℂ) := by
    simpa only [windowR, show 4 * Real.pi - thF' = 1 / 4 + 2 * Real.pi by unfold thF'; ring,
      Circle.exp_add_two_pi] using hnormal
  rcases target_level_classify s false hlevel a hnormal' with hu | hu
  · have he : a = ((((Real.pi - vL (1 / 4) : ℝ)) : Real.Angle), a.2) := Prod.ext hu rfl
    have hn := target_hole_arcI s false hlevel a.2
    rw [holeI_ceiling, ← he, hbase] at hn
    have hd : ‖(windowR s (thF', q)).2 - bconj (xor s true) Complex.I‖ = ‖q - 1‖ := by
      change ‖bconj (xor s true) Complex.I * q - bconj (xor s true) Complex.I‖ = _
      rw [show bconj (xor s true) Complex.I * q - bconj (xor s true) Complex.I =
        bconj (xor s true) Complex.I * (q - 1) by ring, norm_bconj_I_mul]
    rw [hd] at hn
    unfold wtr at hn
    nlinarith [hq.2.1]
  · have he : a = ((((vR (1 / 4) : ℝ)) : Real.Angle), a.2) := Prod.ext hu rfl
    have hn := target_hole_arcIII s false hlevel a.2
    rw [holeIII_ceiling, ← he, hbase] at hn
    have hd : ‖(windowR s (thF', q)).2 - -bconj (xor s true) Complex.I‖ = ‖q + 1‖ := by
      change ‖bconj (xor s true) Complex.I * q - -bconj (xor s true) Complex.I‖ = _
      rw [show bconj (xor s true) Complex.I * q - -bconj (xor s true) Complex.I =
        bconj (xor s true) Complex.I * (q + 1) by ring, norm_bconj_I_mul]
    rw [hd] at hn
    unfold wtr at hn
    nlinarith [hq.2.2]

theorem ceilingSurf_subset_targetWindowCoord (s : Bool) (f : floorSurf (xor s true)) :
    windowR s (f : ℝ × ℂ) ∈ targetWindowCoord s := by
  have hfloor := floorSurf_subset_targetWindowCoord s f.property
  refine ⟨windowR_interval s hfloor.1, ?_, ?_⟩
  · change ‖bconj (xor s true) Complex.I * (f : ℝ × ℂ).2‖ ≤ 8
    rw [norm_bconj_I_mul]
    exact hfloor.2.1
  · rcases f.property with hpage | ⟨p, hp, he⟩
    · have hθ : (f : ℝ × ℂ).1 = thF' := hpage.1
      have he : (f : ℝ × ℂ) = (thF', (f : ℝ × ℂ).2) := Prod.ext hθ rfl
      rw [he]
      rintro ⟨a, ha, hbase, hnormal⟩
      exact ceiling_page_not_interior s hpage.2 a ha hbase hnormal
    · rintro ⟨a, ha, hbase, hnormal⟩
      rw [← he] at hbase hnormal
      let u : Real.Angle := ((cA + cB - p.1 : ℝ) : Real.Angle)
      have ht := tubeChart_sym hp.1 hp.2.1 p.2
      have htf : (tubeChart (u, p.2)).1 = -((bandLev p : ℝ) : Real.Angle) := by
        rw [ht, tubeChart_band_fst hp]
      have htb : 4 * bconj (xor s true) (tubeChart (u, p.2)).2 =
          (windowR s (bandPt (xor s true) p)).2 := by
        rw [ht]
        dsimp only [windowR, bandPt]
        rw [bconj_mul]
        ring
      apply tube_boundary_not_interior s u p.2 hp.2.2 a ha (hbase.trans htb.symm)
      rw [htf, ← Real.Angle.coe_neg, Real.Angle.toCircle_coe]
      simpa only [windowR, bandPt, exp_four_pi_sub] using hnormal

/-- Typed full-product obligation. No inhabitant is assumed or constructed here. -/
def FullProductExists (s : Bool) : Prop :=
  ∃ Φ : (torSurf × unitInterval) ≃ₜ targetWindowCoord s,
    (∀ m : torSurf, (Φ (m, 0) : ℝ × ℂ) =
      ((floorSurfHomeo (xor s true)).symm m : ℝ × ℂ)) ∧
    (∀ m : torSurf, (Φ (m, 1) : ℝ × ℂ) = windowR s
      ((floorSurfHomeo (xor s true)).symm (rhoSurf s m) : ℝ × ℂ)) ∧
    (∀ f : floorSurf (xor s true), ‖(f : ℝ × ℂ).2‖ = 8 →
      ∀ t : unitInterval, (Φ (floorSurfHomeo (xor s true) f, t) : ℝ × ℂ) =
        (thF' + (t : ℝ) / 2, (f : ℝ × ℂ).2))

end Poincare4D.ActualBoundaryPsi.TargetWindowProduct
