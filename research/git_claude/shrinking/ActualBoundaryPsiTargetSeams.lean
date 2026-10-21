import ActualBoundaryPsiGlueTools

/-!
# CP2.7: the seam data of the gluing

Same task (CL-ACTUAL-BOUNDARY-PSI), `CP2-GLUING-DESIGN.md`, seams. Target-side identifications needed where two pieces
of the target cover meet, and the matching source values.

* `level_window_coincide`: a flat slab level `θ ∈ [1/4, 2π - 1/4]` and a window level `θ' ∈ [2π - 1/4, 2π + 1/4]`
  with the same normal angle are the floor (`θ = θ' = 2π - 1/4`) or the ceiling (`θ = 1/4`, `θ' = 2π + 1/4`).
* `target_floorBand`: on the floor band the corrected coface `(u, z)` is the floor-surface band point
  `bandPt (bandPar (u, z))`. `target_ceilBand`: on the ceiling band the coface `(σ + 3/8, z_C)` is
  `windowR (bandPt (σ, ζ))`. This uses `tubeChart_sym`.
* **`window_longitude`**: a corrected coface point at a window level has its longitude in the floor band range
  `[vR θF, π - vL θF]` or in the ceiling band range `σ + 3/8`, `σ ∈ [sI, sIII]`. The arcs `vR θ`, `π - vL θ` of the
  flat levels meet the window only at their band end points.
* `levelPants_floor`, `levelPants_ceiling`: the flat level pants at the floor is `floorPage`; at the ceiling it is
  `Rq floorPage`.
* `floorChart_outer_mem`: the outer circle `‖q‖ = 8` charts into the closed corner disk. `Achart_symm_outer`: the
  source chart takes it back to the outer page point `Λ_n q`.
* `lowerS_flow_outerPage`, `windowCol_outer`: the flow and the window column over an outer page point are the small
  parent points at the flow phase. The window column phase over it is `θF + t/2`.

Not claimed: the gluing map of ψ, the separation of its pieces, ψ.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualFilledCutBallBoundary
open Poincare4D.ActualCofaceSmallRadiusTransport
open Poincare4D.CoreFramedTubeBridge
open Poincare4D.CassonDesignRealization.ArbitraryFinite (CompactHandle)
open TorusCore (π Tor torSurf)

variable (s : Bool)

section Seams

open Poincare4D.BingShrinking.Whitehead

/-! ### Levels -/

/-- **A flat slab level meets a window level only at the floor or the ceiling.** -/
theorem level_window_coincide {θ θ' : ℝ} (hθ : θ ∈ levelRange) (hθ' : θ' ∈ TargetWindowProduct.windowInterval)
    (h : Circle.exp θ = Circle.exp θ') :
    (θ = TorusCore.thF' ∧ θ' = TorusCore.thF') ∨ (θ = 1 / 4 ∧ θ' = 2 * Real.pi + 1 / 4) := by
  rw [Circle.exp_eq_exp] at h
  obtain ⟨n, hn⟩ := h
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := hθ
  obtain ⟨h3, h4⟩ := hθ'
  unfold TorusCore.thF' at h3 ⊢
  have hn0 : (n : ℝ) ≤ 0 := by
    by_contra hc; rw [not_le] at hc
    have := mul_pos hc (by positivity : (0 : ℝ) < 2 * Real.pi); linarith
  have hn1 : (-1 : ℝ) ≤ n := by
    by_contra hc; rw [not_le] at hc
    have := mul_lt_mul_of_pos_right hc (by positivity : (0 : ℝ) < 2 * Real.pi); linarith
  have hz : n = 0 ∨ n = -1 := by
    have a : n ≤ 0 := by exact_mod_cast hn0
    have b : -1 ≤ n := by exact_mod_cast hn1
    omega
  rcases hz with rfl | rfl
  · left
    rw [Int.cast_zero, zero_mul, add_zero] at hn
    constructor <;> linarith
  · right
    rw [Int.cast_neg, Int.cast_one] at hn
    constructor <;> linarith

/-- Equal normal values have equal normal angles. -/
theorem normal_exp_eq {a b : ℝ}
    (h : GlobalSelfPlumbing.normalRadius • ((Circle.exp a : Circle) : ℂ) =
      GlobalSelfPlumbing.normalRadius • ((Circle.exp b : Circle) : ℂ)) : Circle.exp a = Circle.exp b := by
  have hnr : (GlobalSelfPlumbing.normalRadius : ℂ) ≠ 0 := by norm_num [GlobalSelfPlumbing.normalRadius]
  simp only [Complex.real_smul] at h
  exact Circle.ext (mul_left_cancel₀ hnr h)

/-! ### The corrected coface in tube-chart terms (gauge `true, s`) -/

theorem target_true_base (α : Real.Angle) (z : closedBall (0 : ℂ) 2) :
    ((target s true s (α, z)).1 : ℂ) =
      (4 : ℝ) • baseConj s (tubeChart (-α, (((-α).toCircle : Circle) : ℂ) ^ 2 * gaugeNormal s z)).2 := by
  rw [target_base_baseConj]; rfl

theorem target_true_normal (α : Real.Angle) (z : closedBall (0 : ℂ) 2) :
    ((target s true s (α, z)).2 : ℂ) = GlobalSelfPlumbing.normalRadius •
      (((tubeChart (-α, (((-α).toCircle : Circle) : ℂ) ^ 2 * gaugeNormal s z)).1.toCircle : Circle) : ℂ) := by
  rw [target_normal]; rfl

theorem neg_coe_eq (u : ℝ) : -((u : ℝ) : Real.Angle) = ((2 * Real.pi - u : ℝ) : Real.Angle) := by
  rw [Real.Angle.coe_sub, Real.Angle.coe_two_pi, zero_sub]

theorem toCircle_neg_sq (u : ℝ) :
    (((-((u : ℝ) : Real.Angle)).toCircle : Circle) : ℂ) ^ 2 = Complex.exp ((((-2) * u : ℝ) : ℂ) * Complex.I) := by
  rw [← Real.Angle.coe_neg, Real.Angle.toCircle_coe, Circle.coe_exp, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

/-- **The floor band of the coface** is the floor-surface band point of its tube-chart parameters. -/
theorem target_floorBand (z : closedBall (0 : ℂ) 2) (u : ℝ) (hp : bandPar s z u ∈ TorusCore.Bpar) :
    ((target s true s (((u : ℝ) : Real.Angle), z)).1 : ℂ) = (TorusCore.bandPt (xor s true) (bandPar s z u)).2 ∧
    ((target s true s (((u : ℝ) : Real.Angle), z)).2 : ℂ) = GlobalSelfPlumbing.normalRadius •
      ((Circle.exp (TorusCore.bandPt (xor s true) (bandPar s z u)).1 : Circle) : ℂ) := by
  have hA : (-((u : ℝ) : Real.Angle), (((-((u : ℝ) : Real.Angle)).toCircle : Circle) : ℂ) ^ 2 * gaugeNormal s z) =
      ((((bandPar s z u).1 : ℝ) : Real.Angle), (bandPar s z u).2) := by
    rw [toCircle_neg_sq, neg_coe_eq]; rfl
  constructor
  · rw [target_true_base, hA, baseConj_eq_bconj, Complex.real_smul, Complex.ofReal_ofNat]
    rfl
  · rw [target_true_normal, hA, TorusCore.tubeChart_band_fst hp, Real.Angle.toCircle_coe]
    rfl

/-- **The ceiling band of the coface** is the `windowR` image of a floor-surface band point. -/
theorem target_ceilBand {p : ℝ × ℂ} (hp : p ∈ TorusCore.Bpar) {zC : closedBall (0 : ℂ) 2}
    (hgz : gaugeNormal s zC = Complex.exp (((2 * (p.1 + 3 / 8) : ℝ) : ℂ) * Complex.I) * p.2) :
    ((target s true s ((((p.1 + 3 / 8 : ℝ)) : Real.Angle), zC)).1 : ℂ) =
      (TargetWindowProduct.windowR s (TorusCore.bandPt (xor s true) p)).2 ∧
    ((target s true s ((((p.1 + 3 / 8 : ℝ)) : Real.Angle), zC)).2 : ℂ) = GlobalSelfPlumbing.normalRadius •
      ((Circle.exp (TargetWindowProduct.windowR s (TorusCore.bandPt (xor s true) p)).1 : Circle) : ℂ) := by
  have hang : (((cA + cB - p.1 : ℝ)) : Real.Angle) = -(((p.1 + 3 / 8 : ℝ)) : Real.Angle) := by
    rw [TorusCore.cA_add_cB, show 4 * Real.pi - 3 / 8 - p.1 = -(p.1 + 3 / 8) + 2 * Real.pi + 2 * Real.pi by ring,
      Real.Angle.coe_add (-(p.1 + 3 / 8) + 2 * Real.pi) (2 * Real.pi), Real.Angle.coe_add (-(p.1 + 3 / 8)) (2 * Real.pi),
      Real.Angle.coe_two_pi, add_zero, add_zero, Real.Angle.coe_neg]
  have htw : (((-(((p.1 + 3 / 8 : ℝ)) : Real.Angle)).toCircle : Circle) : ℂ) ^ 2 * gaugeNormal s zC = p.2 := by
    rw [toCircle_neg_sq, hgz, ← mul_assoc, ← Complex.exp_add,
      show ((((-2) * (p.1 + 3 / 8) : ℝ) : ℂ) * Complex.I + (((2 * (p.1 + 3 / 8)) : ℝ) : ℂ) * Complex.I) = 0 by
        push_cast; ring,
      Complex.exp_zero, one_mul]
  have hA : (-(((p.1 + 3 / 8 : ℝ)) : Real.Angle),
      (((-(((p.1 + 3 / 8 : ℝ)) : Real.Angle)).toCircle : Circle) : ℂ) ^ 2 * gaugeNormal s zC) =
      ((((cA + cB - p.1 : ℝ)) : Real.Angle), p.2) := by
    rw [htw, hang]
  have hsym := TorusCore.tubeChart_sym hp.1 hp.2.1 p.2
  constructor
  · rw [target_true_base, hA, hsym, baseConj_eq_bconj, TargetWindowProduct.bconj_mul, Complex.real_smul]
    show _ = TorusCore.bconj (xor s true) Complex.I * (4 * TorusCore.bconj (xor s true)
      (tubeChart ((((p.1 : ℝ)) : Real.Angle), p.2)).2)
    push_cast; ring
  · rw [target_true_normal, hA, hsym, TorusCore.tubeChart_band_fst hp, ← Real.Angle.coe_neg,
      Real.Angle.toCircle_coe]
    show _ = GlobalSelfPlumbing.normalRadius •
      ((Circle.exp (4 * Real.pi - TorusCore.bandLev p) : Circle) : ℂ)
    rw [TargetWindowProduct.exp_four_pi_sub]

/-! ### The longitude of a coface point at a window level -/

/-- **The window longitudes.** A corrected coface point at a window level has its longitude in the floor band range
or in the ceiling band range. -/
theorem window_longitude (a : Parameters) {θ' : ℝ} (hθ' : θ' ∈ TargetWindowProduct.windowInterval)
    (hn : ((target s true s a).2 : ℂ) = GlobalSelfPlumbing.normalRadius • ((Circle.exp θ' : Circle) : ℂ)) :
    (∃ u : ℝ, vR thF ≤ u ∧ u ≤ Real.pi - vL thF ∧ a.1 = ((u : ℝ) : Real.Angle)) ∨
    (∃ x : ℝ, TorusCore.sI ≤ x ∧ x ≤ TorusCore.sIII ∧ a.1 = ((x + 3 / 8 : ℝ) : Real.Angle)) := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  set u := toIcoMod hp ((1 - Real.pi) / 4) a.1.toReal with hu
  have hmem := toIcoMod_mem_Ico hp ((1 - Real.pi) / 4) a.1.toReal
  have hcoe : a.1 = ((u : ℝ) : Real.Angle) := by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, a.1.toReal = u + n • (2 * Real.pi) :=
      ⟨toIcoDiv hp _ a.1.toReal, by rw [hu, toIcoMod]; abel⟩
    conv_lhs => rw [← Real.Angle.coe_toReal a.1]
    rw [hn, Real.Angle.coe_add, Real.Angle.coe_zsmul, Real.Angle.coe_two_pi, smul_zero, add_zero]
  obtain ⟨h1, h2⟩ := hmem
  have hπ := Real.pi_pos
  have hvRF : vR thF = (Real.pi + 1 / 2) / 4 := by unfold vR; rw [thF_eq]; ring
  have hvLF : Real.pi - vL thF = (3 * Real.pi + 1) / 4 := by unfold vL; rw [thF_eq]; ring
  have hsI : TorusCore.sI = (5 * Real.pi - 1) / 4 := rfl
  have hsIII : TorusCore.sIII = (7 * Real.pi - 1 / 2) / 4 := rfl
  have hnormal : ∀ θ : ℝ, ((target s true s a).2 : ℂ) =
      GlobalSelfPlumbing.normalRadius • ((Circle.exp θ : Circle) : ℂ) → θ ∈ levelRange →
      (θ = TorusCore.thF' ∨ θ = 1 / 4) := by
    intro θ hθn hθ
    rw [hn] at hθn
    rcases level_window_coincide hθ hθ' (normal_exp_eq hθn).symm with ⟨e, _⟩ | ⟨e, _⟩
    · exact Or.inl e
    · exact Or.inr e
  have hceil : u = (1 - Real.pi) / 4 → ∃ x : ℝ, TorusCore.sI ≤ x ∧ x ≤ TorusCore.sIII ∧
      a.1 = ((x + 3 / 8 : ℝ) : Real.Angle) := by
    intro he
    refine ⟨TorusCore.sIII, by rw [hsI, hsIII]; linarith, le_rfl, ?_⟩
    rw [hcoe, he, hsIII, show (7 * Real.pi - 1 / 2) / 4 + 3 / 8 = (1 - Real.pi) / 4 + 2 * Real.pi by ring,
      Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
  by_cases c1 : u ≤ (Real.pi + 1 / 2) / 4
  · -- arc III at `θ = 4u + π - 3/4`
    have hθ : 4 * u + Real.pi - 3 / 4 ∈ levelRange := ⟨by linarith, by linarith⟩
    have hvR : vR (4 * u + Real.pi - 3 / 4) = u := by unfold vR; ring
    have hn' := target_normal_arcIII s s hθ a.2
    rw [hvR, ← hcoe] at hn'
    rcases hnormal _ hn' hθ with e | e
    · left
      unfold TorusCore.thF' at e
      exact ⟨u, by rw [hvRF]; linarith, by rw [hvLF]; linarith, hcoe⟩
    · right
      exact hceil (by linarith)
  · rw [not_le] at c1
    by_cases c2 : u ≤ (3 * Real.pi + 1) / 4
    · left
      exact ⟨u, by rw [hvRF]; linarith, by rw [hvLF]; linarith, hcoe⟩
    · rw [not_le] at c2
      by_cases c3 : u ≤ (5 * Real.pi + 1 / 2) / 4
      · -- arc I at `θ = 5π + 3/4 - 4u`
        have hθ : 5 * Real.pi + 3 / 4 - 4 * u ∈ levelRange := ⟨by linarith, by linarith⟩
        have hvL : Real.pi - vL (5 * Real.pi + 3 / 4 - 4 * u) = u := by unfold vL; ring
        have hn' := target_normal_arcI s s hθ a.2
        rw [hvL, ← hcoe] at hn'
        rcases hnormal _ hn' hθ with e | e
        · exfalso
          unfold TorusCore.thF' at e
          linarith
        · right
          refine ⟨u - 3 / 8, by rw [hsI]; linarith, by rw [hsIII]; linarith, ?_⟩
          rw [hcoe, sub_add_cancel]
      · rw [not_le] at c3
        right
        refine ⟨u - 3 / 8, by rw [hsI]; linarith, by rw [hsIII]; linarith, ?_⟩
        rw [hcoe, sub_add_cancel]

/-! ### The flat level pants at the floor and at the ceiling -/

theorem levelPants_floor : levelPants s TorusCore.thF' = TorusCore.floorPage := by
  rw [floorPage_eq_refPants]
  unfold levelPants refPants
  rw [TargetWindowProduct.holeI_floor, TargetWindowProduct.holeIII_floor]

theorem levelPants_ceiling {q : ℂ} (hq : q ∈ levelPants s (1 / 4)) :
    -TorusCore.bconj (xor s true) Complex.I * q ∈ TorusCore.floorPage ∧
      Rq s (-TorusCore.bconj (xor s true) Complex.I * q) = q := by
  set b := TorusCore.bconj (xor s true) Complex.I with hb
  have hb2 : b * b = -1 := TargetWindowProduct.bconj_I_sq _
  have hbn : ‖b‖ = 1 := by rw [hb, TorusCore.norm_bconj, Complex.norm_I]
  obtain ⟨hq8, hqh⟩ := hq
  rw [mem_closedBall_zero_iff] at hq8
  simp only [mem_union, mem_ball_iff_norm, not_or, not_lt] at hqh
  rw [TargetWindowProduct.holeI_ceiling, TargetWindowProduct.holeIII_ceiling, ← hb] at hqh
  obtain ⟨hI, hIII⟩ := hqh
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [norm_mul, norm_neg, hbn, one_mul]; exact hq8
  · have : -b * q - 1 = -b * (q - b) := by linear_combination (-1 : ℂ) * hb2
    rw [this, norm_mul, norm_neg, hbn, one_mul]; exact hI
  · have : -b * q + 1 = -b * (q - -b) := by linear_combination hb2
    rw [this, norm_mul, norm_neg, hbn, one_mul]; exact hIII
  · rw [Rq_eq, ← hb]; linear_combination (-q) * hb2

/-! ### The outer circle -/

theorem floorChart_outer_mem {q : ℂ} (hq : ‖q‖ = 8) : TorusCore.floorChart q ∈ closedCorner := by
  rw [TorusCore.floorChart_ring (by rw [hq]; norm_num) hq.le]
  refine ⟨TorusCore.ringLift q, ?_, rfl⟩
  rw [mem_closedBall_zero_iff, TorusCore.norm_ringLift, hq]; norm_num

theorem outer_mem_floorPage {q : ℂ} (hq : ‖q‖ = 8) : q ∈ TorusCore.floorPage := by
  have h1 := norm_sub_norm_le q 1
  have h2 := norm_sub_norm_le q (-1)
  rw [norm_one] at h1
  rw [norm_neg, norm_one, sub_neg_eq_add] at h2
  refine ⟨hq.le, by linarith, by linarith⟩

/-- **The source chart takes the outer circle back to the outer page points.** -/
theorem Achart_symm_outer (kW : ℤ) (h : HRegion s) {q : ℂ} (hq : ‖q‖ = 8)
    (hm : TorusCore.floorChart q ∈ torSurf) : (Achart s kW h).symm ⟨_, hm⟩ = lamN s kW h q := by
  rw [Achart_symm_page s kW h (outer_mem_floorPage hq) hm, levelNormal_of_far s thF (by rw [hq]; norm_num)]
  exact pageStr_of_not_mem s thF (outerPage_not_mem_range s hq _ ((lamNMap s kW h).outer q hq))

/-- **The flow over an outer page point is the small parent point at the flow phase.** -/
theorem lowerS_flow_outerPage (θ : ℝ) {q : ℂ} (hq : ‖q‖ = 8) :
    lowerS s ((CassonNormalProduct.boundaryAction s (θ, outerPage s hq) :
        GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s) =
      ((smallSourceOuter s (outerParam θ hq) : radiusBoundary s (rho_pos s) (rho_protected s)) :
        GeneratorRadiusChange.Filled s (rho_protected s)) := by
  show _ = normalizedOuter s (rho_protected s) (outerParam θ hq)
  unfold normalizedOuter
  congr 1
  change CassonNormalProduct.parentAction s (θ, ((outerPage s hq : GlobalPlumbingBoundaryDefs.BoundarySpace s) :
    GlobalSelfPlumbing.Space s)) = _
  have hO : ((outerPage s hq : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s) =
      GlobalSelfPlumbing.outsideInclusion s (GeneratorOutsideSurface.outerBase ⟨(3 / 8 : ℝ) • q, outer_three_mem hq⟩,
        ⟨GlobalSelfPlumbing.normalRadius • ((GeneratorOutsideSurface.surfacePhase s
          (GeneratorOutsideSurface.outerBase ⟨(3 / 8 : ℝ) • q, outer_three_mem hq⟩) : Circle) : ℂ),
          rim_circle_mem _⟩) := rfl
  rw [hO, CassonNormalProduct.parentAction_outside]
  change _ = GlobalSelfPlumbing.outsideInclusion s (GlobalSelfPlumbing.outerMarkOutside _)
  congr 1
  have hoc : (FiniteSingleCancellation.outerCoordinates
      (FiniteCorrectedOuterMark.markingTwist (sgn s) (outerParam θ hq))).1 = ⟨(3 / 8 : ℝ) • q, outer_three_mem hq⟩ :=
    Subtype.ext (sourceOuter_q s (outerParam θ hq))
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change (3 / 8 : ℝ) • q = ((FiniteSingleCancellation.outerCoordinates
      (FiniteCorrectedOuterMark.markingTwist (sgn s) (outerParam θ hq))).1 : ℂ)
    rw [hoc]
  · change ((Circle.exp θ : Circle) : ℂ) * (GlobalSelfPlumbing.normalRadius • ((GeneratorOutsideSurface.surfacePhase s
      (GeneratorOutsideSurface.outerBase ⟨(3 / 8 : ℝ) • q, outer_three_mem hq⟩) : Circle) : ℂ)) =
      ((FiniteSingleCancellation.outerCoordinates
        (FiniteCorrectedOuterMark.markingTwist (sgn s) (outerParam θ hq))).2 : ℂ)
    rw [sourceOuter_normal_surfacePhase, hoc]
    change _ = _ * (GlobalSelfPlumbing.normalRadius • ((Circle.exp θ : Circle) : ℂ))
    simp only [Complex.real_smul]
    ring

/-- **The window column over an outer page point** runs at phase `θF + t/2`. -/
theorem windowCol_outer {p : Page s} {q : ℂ} (hq : ‖q‖ = 8)
    (hp : (p : GlobalPlumbingBoundaryDefs.BoundarySpace s) = outerPage s hq) (t : I) :
    windowCol s (p, t) = CassonNormalProduct.boundaryAction s (thF + (t : ℝ) / 2, outerPage s hq) := by
  have hnr : p ∉ range (pageChart s) := outerPage_not_mem_range s hq p hp
  have hτ : pageTau s p = p := by
    refine pageTau_outsidePage s (q := (GeneratorOutsideSurface.outerBase ⟨(3 / 8 : ℝ) • q, outer_three_mem hq⟩,
        ⟨GlobalSelfPlumbing.normalRadius • ((GeneratorOutsideSurface.surfacePhase s
          (GeneratorOutsideSurface.outerBase ⟨(3 / 8 : ℝ) • q, outer_three_mem hq⟩) : Circle) : ℂ),
          rim_circle_mem _⟩)) ?_
    rw [hp]; rfl
  unfold windowCol colH
  rw [hτ, floorAt_of_not_mem s hnr, ceilAt_of_not_mem s hnr, hp]
  congr 2
  rw [thF_eq, thC_eq]; ring

end Seams

end Poincare4D.ActualBoundaryPsi
