import ActualBoundaryPsiTargetNormal

/-!
# E1.3b: the big slab map from a planar pants map

Same task. The level normalization (`levelNormal`, receipt 52) sends every flat target level pants
`levelPants θ = D(8) - (holes about ± holeI θ)` into the fixed reference pants `refPants = D(8) - (holes about ±1)`.
A planar pants map `Λ : PantsMap` from `refPants` to the kept source page, with the prescribed boundary values, gives the
big slab map
  `slabPoint Λ θ q = lower (slabMap θ (Λ (levelNormal θ q)))`,
which this file shows is continuous and injective, and has EXACTLY the prescribed values:
* `slabPoint_arcI`, `slabPoint_arcIII`: on the two hole circles it is the small normalized source coface;
* `slabPoint_outer`: on the outer circle `‖q‖ = 8` it is the small normalized source parent point.

Not claimed: the construction of `Λ` (planar Schoenflies, and the window-compatible pattern), the slab image, E2, ψ.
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

variable (s : Bool)

section SlabMap

open Poincare4D.BingShrinking.Whitehead

/-- The reference pants. -/
def refPants : Set ℂ := closedBall (0 : ℂ) 8 \ (ball 1 (1 / 32) ∪ ball (-1) (1 / 32))

/-- The flat target level pants of level `θ`. -/
def levelPants (θ : ℝ) : Set ℂ := closedBall (0 : ℂ) 8 \ (ball (holeI s θ) (1 / 32) ∪ ball (holeIII s θ) (1 / 32))

theorem norm_levelNormal_le (θ : ℝ) {q : ℂ} (hq : ‖q‖ ≤ 8) : ‖levelNormal s θ q‖ ≤ 8 := by
  by_cases h4 : 4 ≤ ‖q‖
  · rw [levelNormal_of_far s θ h4]; exact hq
  · rw [not_le] at h4
    unfold levelNormal
    set q₁ := innerRot s θ q with hq₁
    have h1 : ‖q₁‖ < 4 := by rw [hq₁]; unfold innerRot; rw [norm_innerRotBy]; exact h4
    set q₂ := holeShear θ q₁ with hq₂
    have h2 : ‖q₂‖ < 5 := by
      rw [hq₂]; unfold holeShear
      calc ‖q₁ + ((shearAmp θ * bump q₁.im * oddProfile (holeMod θ) q₁.re : ℝ) : ℂ)‖
          ≤ ‖q₁‖ + ‖((shearAmp θ * bump q₁.im * oddProfile (holeMod θ) q₁.re : ℝ) : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖q₁‖ + 1 := by
          gcongr
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
          have a1 : |shearAmp θ| ≤ 1 := by
            rw [abs_of_nonneg (shearAmp_nonneg θ)]; linarith [shearAmp_lt θ]
          have a2 : |bump q₁.im| ≤ 1 := by rw [abs_of_nonneg (bump_nonneg _)]; exact clampI_le_one _
          have a3 : |oddProfile (holeMod θ) q₁.re| ≤ 1 := by
            unfold oddProfile
            have b1 := bump_nonneg (q₁.re - holeMod θ)
            have b2 := bump_nonneg (-q₁.re - holeMod θ)
            have b3 : bump (q₁.re - holeMod θ) ≤ 1 := clampI_le_one _
            have b4 : bump (-q₁.re - holeMod θ) ≤ 1 := clampI_le_one _
            rw [abs_le]; constructor <;> linarith
          calc |shearAmp θ| * |bump q₁.im| * |oddProfile (holeMod θ) q₁.re| ≤ 1 * 1 * 1 := by gcongr
            _ = 1 := by norm_num
        _ < 5 := by linarith
    have h3 : ∀ (c : ℂ) (ω : ℝ) (x : ℂ), ‖c‖ = 1 → ‖x‖ < 5 → ‖holeTwist c ω x‖ < 5 := by
      intro c ω x hc hx
      by_cases hf : 1 / 4 ≤ ‖x - c‖
      · rw [holeTwist_of_far c ω hf]; exact hx
      · rw [not_le] at hf
        have := norm_holeTwist_sub c ω x
        calc ‖holeTwist c ω x‖ = ‖(holeTwist c ω x - c) + c‖ := by rw [sub_add_cancel]
          _ ≤ ‖holeTwist c ω x - c‖ + ‖c‖ := norm_add_le _ _
          _ < 5 := by rw [this, hc]; linarith
    have h5 : ‖holeTwist (-1) (omegaIII s θ) q₂‖ < 5 := h3 (-1) _ q₂ (by norm_num) h2
    have h6 := h3 1 (omegaI s θ) (holeTwist (-1) (omegaIII s θ) q₂) (by norm_num) h5
    linarith

theorem rotI_surj (θ : ℝ) (w : ℂ) : ∃ w' : ℂ, rotI s θ w' = w ∧ ‖w'‖ = ‖w‖ := by
  refine ⟨baseConj s (Complex.exp (((connArg θ : ℝ) : ℂ) * Complex.I) *
    baseConj s (Complex.exp (((-omegaI s θ : ℝ) : ℂ) * Complex.I) * w)), ?_, ?_⟩
  · unfold rotI
    rw [baseConj_baseConj, ← mul_assoc, ← Complex.exp_add,
      show -((connArg θ : ℝ) : ℂ) * Complex.I + ((connArg θ : ℝ) : ℂ) * Complex.I = 0 by ring, Complex.exp_zero,
      one_mul, baseConj_baseConj, ← mul_assoc, ← Complex.exp_add,
      show ((omegaI s θ : ℝ) : ℂ) * Complex.I + ((-omegaI s θ : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring,
      Complex.exp_zero, one_mul]
  · rw [norm_baseConj, norm_mul, norm_exp_real_mul_I, one_mul, norm_baseConj, norm_mul, norm_exp_real_mul_I, one_mul]

theorem rotIII_surj (θ : ℝ) (w : ℂ) : ∃ w' : ℂ, rotIII s θ w' = w ∧ ‖w'‖ = ‖w‖ := by
  refine ⟨baseConj s (Complex.exp (((connArg θ : ℝ) : ℂ) * Complex.I) *
    baseConj s (Complex.exp (((-omegaIII s θ : ℝ) : ℂ) * Complex.I) * w)), ?_, ?_⟩
  · unfold rotIII
    rw [baseConj_baseConj, ← mul_assoc, ← Complex.exp_add,
      show -((connArg θ : ℝ) : ℂ) * Complex.I + ((connArg θ : ℝ) : ℂ) * Complex.I = 0 by ring, Complex.exp_zero,
      one_mul, baseConj_baseConj, ← mul_assoc, ← Complex.exp_add,
      show ((omegaIII s θ : ℝ) : ℂ) * Complex.I + ((-omegaIII s θ : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring,
      Complex.exp_zero, one_mul]
  · rw [norm_baseConj, norm_mul, norm_exp_real_mul_I, one_mul, norm_baseConj, norm_mul, norm_exp_real_mul_I, one_mul]

/-- **The normalization sends each level pants into the reference pants.** -/
theorem levelNormal_mem_refPants (θ : ℝ) {q : ℂ} (hq : q ∈ levelPants s θ) : levelNormal s θ q ∈ refPants := by
  obtain ⟨hq8, hqh⟩ := hq
  refine ⟨mem_closedBall_zero_iff.2 (norm_levelNormal_le s θ (mem_closedBall_zero_iff.1 hq8)), ?_⟩
  rintro (h1 | h3)
  · obtain ⟨w', hw', hn⟩ := rotI_surj s θ (levelNormal s θ q - 1)
    have hlt : ‖w'‖ < 1 / 32 := by rw [hn, ← dist_eq_norm]; exact h1
    have heq : levelNormal s θ (holeI s θ + w') = levelNormal s θ q := by
      rw [levelNormal_near_holeI s θ w' hlt.le, hw']; ring
    have := (levelNormal_bijective s θ).injective heq
    apply hqh
    left
    rw [← this, mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hlt
  · obtain ⟨w', hw', hn⟩ := rotIII_surj s θ (levelNormal s θ q - (-1))
    have hlt : ‖w'‖ < 1 / 32 := by rw [hn, ← dist_eq_norm]; exact h3
    have heq : levelNormal s θ (holeIII s θ + w') = levelNormal s θ q := by
      rw [levelNormal_near_holeIII s θ w' hlt.le, hw']; ring
    have := (levelNormal_bijective s θ).injective heq
    apply hqh
    right
    rw [← this, mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hlt

/-! ### The pants-map interface -/

/-- The loop angle of a coface edge point `z`: `homeomorphCircle (loopOf z) = z/2`. -/
def loopOf (z : closedBall (0 : ℂ) 2) (hz : ‖(z : ℂ)‖ = 2) : loopCircle :=
  (AddCircle.homeomorphCircle one_ne_zero).symm
    (circleOf ((1 / 2 : ℝ) • (z : ℂ)) (norm_half_of_edge (a := ((0 : Real.Angle), z)) hz))

theorem homeomorphCircle_loopOf (z : closedBall (0 : ℂ) 2) (hz : ‖(z : ℂ)‖ = 2) :
    ((AddCircle.homeomorphCircle one_ne_zero (loopOf z hz) : Circle) : ℂ) = (1 / 2 : ℝ) • (z : ℂ) := by
  unfold loopOf
  rw [Homeomorph.apply_symm_apply]
  rfl

theorem outer_three_mem {q : ℂ} (hq : ‖q‖ = 8) : (3 / 8 : ℝ) • q ∈ sphere (0 : ℂ) 3 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, hq, Real.norm_of_nonneg (by norm_num)]; norm_num

/-- The source page point over the outer circle point `q`: the library outside Seifert surface over `(3/8)·q`. -/
def outerPage {q : ℂ} (hq : ‖q‖ = 8) : GlobalPlumbingBoundaryDefs.BoundarySpace s :=
  GeneratorOutsideSurface.outsideSurface s (GeneratorOutsideSurface.outerBase ⟨(3 / 8 : ℝ) • q, outer_three_mem hq⟩)

/-- The reference hole-`I` circle point of the gauge normal bit `rN`. -/
def refHoleI (rN : Bool) (z : closedBall (0 : ℂ) 2) : ℂ := 1 + ((4 * wtr : ℝ) : ℂ) * baseConj s (gaugeNormal rN z)

/-- The reference hole-`III` circle point of the gauge normal bit `rN`. -/
def refHoleIII (rN : Bool) (z : closedBall (0 : ℂ) 2) : ℂ :=
  -1 + ((4 * wtr : ℝ) : ℂ) * baseConj s ((starRingEnd ℂ) (gaugeNormal rN z))

/-- **A planar pants map** for the gauge normal bit `rN`: a continuous injection of the reference pants into the kept
Seifert page, with the prescribed values on all three boundary circles. The outer circle goes to the library outside
surface, the hole `+1` to the left kept band edge and the hole `-1` to the right one, at the loop angle read from the
coface edge point. -/
structure PantsMap (rN : Bool) where
  toFun : ℂ → Page s
  continuousOn : ContinuousOn toFun refPants
  injOn : InjOn toFun refPants
  mem_kept : ∀ q ∈ refPants, toFun q ∈ keptPage s
  outer : ∀ (q : ℂ) (hq : ‖q‖ = 8), ((toFun q : Page s) : GlobalPlumbingBoundaryDefs.BoundarySpace s) = outerPage s hq
  holeI : ∀ (z : closedBall (0 : ℂ) 2) (hz : ‖(z : ℂ)‖ = 2),
    toFun (refHoleI s rN z) = pageChart s (loopOf z hz, leftEdge s)
  holeIII : ∀ (z : closedBall (0 : ℂ) 2) (hz : ‖(z : ℂ)‖ = 2),
    toFun (refHoleIII s rN z) = pageChart s (loopOf z hz, rightEdge s)

/-! ### The big slab map -/

/-- **The big slab map**: the flat target point `q` of level `θ` goes to the small filled point of the tilted slab over
the normalized page point. -/
def slabPoint {rN : Bool} (Λ : PantsMap s rN) (θ : ℝ) (q : ℂ) : GeneratorRadiusChange.Filled s (rho_protected s) :=
  adjunctionLower (i := GeneratorRadiusChange.handleAttach (rho s))
    (GeneratorRadiusChange.restrictedTube s (rho_protected s))
    ((slabMap s θ (Λ.toFun (levelNormal s θ q)) : GlobalPlumbingBoundaryDefs.BoundarySpace s) :
      GlobalSelfPlumbing.Space s)

/-- The slab domain: flat target levels over the level range, each with its level pants. -/
def slabDomain : Set (ℝ × ℂ) := {p | p.1 ∈ levelRange ∧ p.2 ∈ levelPants s p.1}

theorem continuousOn_slabPoint {rN : Bool} (Λ : PantsMap s rN) :
    ContinuousOn (fun p : ℝ × ℂ => slabPoint s Λ p.1 p.2) (slabDomain s) := by
  have h1 : Continuous (fun p : ℝ × ℂ => (p.1, levelNormal s p.1 p.2)) :=
    continuous_fst.prodMk (continuous_levelNormal s)
  have h2 : ContinuousOn (fun p : ℝ × ℂ => (p.1, Λ.toFun p.2)) (univ ×ˢ refPants) :=
    continuousOn_fst.prodMk (Λ.continuousOn.comp continuousOn_snd (fun p hp => hp.2))
  have h12 : ContinuousOn (fun p : ℝ × ℂ => (p.1, Λ.toFun (levelNormal s p.1 p.2))) (slabDomain s) :=
    h2.comp h1.continuousOn (fun p hp => ⟨trivial, levelNormal_mem_refPants s p.1 hp.2⟩)
  have h3 := (continuous_slabMap s).comp_continuousOn h12
  exact (continuous_adjunctionLower _ _).comp_continuousOn (continuous_subtype_val.comp_continuousOn h3)

theorem handleAttach_injective (r : ℝ) : Function.Injective (GeneratorRadiusChange.handleAttach r) := by
  intro p q h
  have h1 := congrArg (fun x => ((x.1 : GeneratorRadiusChange.HandleDisk) : ℂ)) h
  have h2 : (GeneratorRadiusChange.handleAttach r p).2 = (GeneratorRadiusChange.handleAttach r q).2 :=
    congrArg Prod.snd h
  exact Prod.ext ((AddCircle.homeomorphCircle one_ne_zero).injective (Circle.ext h1)) h2

/-- **Injectivity of the big slab map** on the slab domain. -/
theorem slabPoint_injOn {rN : Bool} (Λ : PantsMap s rN) {θ θ' : ℝ} {q q' : ℂ} (hp : (θ, q) ∈ slabDomain s)
    (hp' : (θ', q') ∈ slabDomain s) (h : slabPoint s Λ θ q = slabPoint s Λ θ' q') : θ = θ' ∧ q = q' := by
  have hm := levelNormal_mem_refPants s θ hp.2
  have hm' := levelNormal_mem_refPants s θ' hp'.2
  unfold slabPoint at h
  have h1 := Manifold.Attachment.adjunctionLower_injective _ _ (handleAttach_injective (rho s)) h
  obtain ⟨hθ, hΛ⟩ := slabMap_injOn s hp.1 hp'.1 (Λ.mem_kept _ hm) (Λ.mem_kept _ hm') (Subtype.ext h1)
  subst hθ
  refine ⟨rfl, (levelNormal_bijective s θ).injective (Λ.injOn hm hm' hΛ)⟩

/-! ### The exact boundary values -/

theorem sideEdge_false : sideEdge s false = leftEdge s := rfl

theorem sideEdge_true : sideEdge s true = rightEdge s := rfl

/-- **The hole-`I` seam.** On the arc I coface edge of level `θ`, the big slab map is the small normalized source
coface at the SAME parameter `(π - vL θ, z)`. -/
theorem slabPoint_arcI {rN : Bool} (Λ : PantsMap s rN) {θ : ℝ} (hθ : θ ∈ levelRange) (z : closedBall (0 : ℂ) 2)
    (hz : ‖(z : ℂ)‖ = 2) :
    slabPoint s Λ θ ((target s true rN (((Real.pi - vL θ : ℝ) : Real.Angle), z)).1 : ℂ) =
      ((smallSourceCoface s (((Real.pi - vL θ : ℝ) : Real.Angle), z) :
        radiusBoundary s (rho_pos s) (rho_protected s)) : GeneratorRadiusChange.Filled s (rho_protected s)) := by
  unfold slabPoint
  rw [levelNormal_arcI s rN hθ z]
  change adjunctionLower _ ((slabMap s θ (Λ.toFun (refHoleI s rN z)) : GlobalPlumbingBoundaryDefs.BoundarySpace s) :
    GlobalSelfPlumbing.Space s) = _
  rw [Λ.holeI z hz, ← sideEdge_false s, slabMap_cap_seam s hθ (loopOf z hz) false]
  show _ = normalizedCoface s (rho_pos s) (rho_protected s) _
  unfold capSlab normalizedCoface
  congr 1
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · exact homeomorphCircle_loopOf z hz
  · change rho s • ((Circle.exp (sideAngle false θ) : Circle) : ℂ) =
      rho s • (((((Real.pi - vL θ : ℝ) : Real.Angle)).toCircle : Circle) : ℂ)
    rw [Real.Angle.toCircle_coe]
    rfl

/-- **The hole-`III` seam.** On the arc III coface edge of level `θ`, the big slab map is the small normalized source
coface at the SAME parameter `(vR θ, z)`. -/
theorem slabPoint_arcIII {rN : Bool} (Λ : PantsMap s rN) {θ : ℝ} (hθ : θ ∈ levelRange) (z : closedBall (0 : ℂ) 2)
    (hz : ‖(z : ℂ)‖ = 2) :
    slabPoint s Λ θ ((target s true rN (((vR θ : ℝ) : Real.Angle), z)).1 : ℂ) =
      ((smallSourceCoface s (((vR θ : ℝ) : Real.Angle), z) :
        radiusBoundary s (rho_pos s) (rho_protected s)) : GeneratorRadiusChange.Filled s (rho_protected s)) := by
  unfold slabPoint
  rw [levelNormal_arcIII s rN hθ z]
  change adjunctionLower _ ((slabMap s θ (Λ.toFun (refHoleIII s rN z)) : GlobalPlumbingBoundaryDefs.BoundarySpace s) :
    GlobalSelfPlumbing.Space s) = _
  rw [Λ.holeIII z hz, ← sideEdge_true s, slabMap_cap_seam s hθ (loopOf z hz) true]
  show _ = normalizedCoface s (rho_pos s) (rho_protected s) _
  unfold capSlab normalizedCoface
  congr 1
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · exact homeomorphCircle_loopOf z hz
  · change rho s • ((Circle.exp (sideAngle true θ) : Circle) : ℂ) =
      rho s • (((((vR θ : ℝ) : Real.Angle)).toCircle : Circle) : ℂ)
    rw [Real.Angle.toCircle_coe]
    rfl

/-- The outer page point is in the outer collar, so it is not a page-chart point. -/
theorem outerPage_not_mem_range {q : ℂ} (hq : ‖q‖ = 8) (p : Page s)
    (hp : (p : GlobalPlumbingBoundaryDefs.BoundarySpace s) = outerPage s hq) : p ∉ range (pageChart s) := by
  rintro ⟨y, rfl⟩
  have hy : ((y.2 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) (ExplicitProtectedTube.radius s) := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    have h1 := (abs_lt.2 y.2.2).le
    have h2 := rho_le_half_tube s
    have h3 := actualRadius_protected s
    unfold rhoTwo at h1
    linarith
  apply ExplicitProtectedTube.tube_avoids_collar s (y.1, ⟨((y.2 : ℝ) : ℂ), hy⟩)
  have he : ((ExplicitProtectedTube.tube s (y.1, ⟨((y.2 : ℝ) : ℂ), hy⟩) : GlobalPlumbingBoundaryDefs.BoundarySpace s) :
      GlobalSelfPlumbing.Space s) = ((outerPage s hq : GlobalPlumbingBoundaryDefs.BoundarySpace s) :
        GlobalSelfPlumbing.Space s) := by
    rw [← hp]
    rfl
  rw [he]
  refine ⟨((⟨(3 / 8 : ℝ) • q, outer_three_mem hq⟩, ⟨GlobalSelfPlumbing.normalRadius •
    ((GeneratorOutsideSurface.surfacePhase s (GeneratorOutsideSurface.outerBase
      ⟨(3 / 8 : ℝ) • q, outer_three_mem hq⟩) : Circle) : ℂ), ?_⟩), 0), ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (by norm_num [GlobalSelfPlumbing.normalRadius])]
  · rw [GlobalPlumbingCollar.collar_zero]
    rfl

theorem outer8_mem {q : ℂ} (hq : ‖q‖ = 8) : q ∈ sphere (0 : ℂ) (FiniteKinkPorts.outerRadius 1) := by
  rw [mem_sphere_zero_iff_norm, hq]; norm_num [FiniteKinkPorts.outerRadius]

theorem rim_circle_mem (c : Circle) :
    GlobalSelfPlumbing.normalRadius • (c : ℂ) ∈ closedBall (0 : ℂ) GlobalSelfPlumbing.normalRadius := by
  rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (by norm_num [GlobalSelfPlumbing.normalRadius])]

theorem rim_mem (θ : ℝ) :
    GlobalSelfPlumbing.normalRadius • ((Circle.exp θ : Circle) : ℂ) ∈
      closedBall (0 : ℂ) GlobalSelfPlumbing.normalRadius :=
  rim_circle_mem _

/-- The parent torus parameter over the outer circle point `q` of the flat level `θ`: base `q`, normal
`normalRadius · e^{iθ}`. -/
def outerParam (θ : ℝ) {q : ℂ} (hq : ‖q‖ = 8) : FiniteKinkPorts.OuterTorus 1 :=
  (⟨q, outer8_mem hq⟩, ⟨GlobalSelfPlumbing.normalRadius • ((Circle.exp θ : Circle) : ℂ), rim_mem θ⟩)

/-- **The parent seam.** On the outer circle `‖q‖ = 8` of the flat level `θ`, the big slab map is the small normalized
source parent point at the parent parameter `(q, normalRadius · e^{iθ})`. -/
theorem slabPoint_outer {rN : Bool} (Λ : PantsMap s rN) (θ : ℝ) {q : ℂ} (hq : ‖q‖ = 8) :
    slabPoint s Λ θ q = ((smallSourceOuter s (outerParam θ hq) :
        radiusBoundary s (rho_pos s) (rho_protected s)) : GeneratorRadiusChange.Filled s (rho_protected s)) := by
  unfold slabPoint
  rw [levelNormal_of_far s θ (by rw [hq]; norm_num),
    slabMap_of_not_mem_range s θ (outerPage_not_mem_range s hq _ (Λ.outer q hq))]
  show _ = normalizedOuter s (rho_protected s) (outerParam θ hq)
  unfold normalizedOuter
  congr 1
  change CassonNormalProduct.parentAction s (θ, ((Λ.toFun q : Page s) : GlobalSelfPlumbing.Space s)) = _
  have hΛ : ((Λ.toFun q : Page s) : GlobalSelfPlumbing.Space s) =
      ((outerPage s hq : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s) := by
    rw [← Λ.outer q hq]
  rw [hΛ]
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

end SlabMap

end Poincare4D.ActualBoundaryPsi
