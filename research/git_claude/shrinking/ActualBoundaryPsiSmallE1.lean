import SmallBoundaryParameters
import ActualBoundaryPsiSlab

/-!
# E1.2, first step: the small-boundary coface edge against the library capped compression

Uses root's radius consumer `b9979d321` and the Codex transport `61d69555`. The final ψ is
`(actualSmallBoundaryHomeomorph s).trans ψ_small`. This file works on the literal small filled boundary
`radiusBoundary s …` at `ρ = smallRadius (tubeRadius (sgn s))`. There the library's narrow Seifert phase is EXACT on the
whole coface, because `|Re(ρ e^{iu})| ≤ ρ < GeneratorOutsideRibbon.radius`.

* `smallCoface_edge_plumbing`: on the coface edge `‖a.2‖ = 2`, the small coface point IS the folded tube point
  `restrictedTube ρ (θ, ρ e^{iu})`, at the loop angle `θ` read from `a.2/2`.
* **`smallCoface_edge_mem_surfaceSet_iff`** (cap incidence with the library compression surface). That tube point lies
  on the library Seifert surface `surfaceSet` iff `sin u = 0`, i.e. exactly on the two caps `u = 0, π`. It holds for
  every loop angle, local and outside quarters alike.
* `smallTube_first_quarter`, `smallTube_last_quarter`: in the outside quarters the tube point is the outside plumbing
  point at time `1/2 - 2t` or `5/2 - 2t`.
* **`smallCoface_edge_normal`** (phase): there its normal is `normalRadius · surfacePhase(base) · e^{i ρ sin u}`, with
  the LIBRARY `surfacePhase`. So the coface collar has Seifert phase exactly `ρ sin u`.

Not claimed: the parent-side phase, the slab parametrizations, the slab map, rN, E2, ψ.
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

/-- The small attaching radius `ρ = smallRadius r`. -/
abbrev rho : ℝ := GeneratorRadiusChange.smallRadius (rad s)

theorem rho_pos : 0 < rho s := GeneratorRadiusChange.smallRadius_pos (FiniteSingleCancellation.tubeRadius_pos (sgn s))

theorem rho_protected : rho s < ExplicitProtectedTube.radius s :=
  (GeneratorRadiusChange.smallRadius_lt (FiniteSingleCancellation.tubeRadius_pos (sgn s))).trans
    (actualRadius_protected s)

theorem rho_lt_ribbon : rho s < GeneratorOutsideRibbon.radius :=
  GeneratorRadiusChange.smallRadius_lt_ribbon (FiniteSingleCancellation.tubeRadius_pos (sgn s))

theorem small_normal_mem (a : Parameters) :
    rho s • (a.1.toCircle : ℂ) ∈ closedBall (0 : ℂ) (rho s) := by
  rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (rho_pos s).le]

/-- The small coface normal parameter `ρ e^{iu}`. -/
def smallNormal (a : Parameters) : closedBall (0 : ℂ) (rho s) := ⟨rho s • (a.1.toCircle : ℂ), small_normal_mem s a⟩

/-- **The small coface edge is the folded tube point** at the loop angle read from `a.2/2`. -/
theorem smallCoface_edge_plumbing (a : Parameters) (ha : ‖(a.2 : ℂ)‖ = 2) (θ : loopCircle)
    (hθ : (AddCircle.homeomorphCircle one_ne_zero θ : Circle) = circleOf ((1 / 2 : ℝ) • (a.2 : ℂ)) (norm_half_of_edge ha)) :
    ((smallSourceCoface s a : radiusBoundary s (rho_pos s) (rho_protected s)) : GeneratorRadiusChange.Filled s (rho_protected s)) =
      adjunctionLower (i := GeneratorRadiusChange.handleAttach (rho s))
        (GeneratorRadiusChange.restrictedTube s (rho_protected s))
        (GeneratorRadiusChange.restrictedTube s (rho_protected s) (θ, smallNormal s a)) := by
  rw [← adjunction_coherence]
  show normalizedCoface s (rho_pos s) (rho_protected s) a = _
  unfold normalizedCoface
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    change (1/2 : ℝ) • (a.2 : ℂ) = ((AddCircle.homeomorphCircle one_ne_zero θ : Circle) : ℂ)
    rw [hθ]
    rfl
  · rfl

/-- **Cap incidence with the library compression surface.** The folded small coface edge point lies on the library
Seifert surface exactly when `sin u = 0`, i.e. on the two caps. -/
theorem smallCoface_edge_mem_surfaceSet_iff (a : Parameters) (θ : loopCircle) :
    GeneratorRadiusChange.restrictedTube s (rho_protected s) (θ, smallNormal s a) ∈
        GeneratorSeifertSurface.surfaceSet s ↔ Real.Angle.sin a.1 = 0 := by
  rw [GeneratorSeifertSurface.restrictedTube_mem_surfaceSet_iff s (rho_protected s) (rho_lt_ribbon s).le]
  have him : (rho s • (a.1.toCircle : ℂ)).im = rho s * Real.Angle.sin a.1 := by
    rw [Complex.smul_im, Real.Angle.coe_toCircle]
    simp
  change (rho s • (a.1.toCircle : ℂ)).im = 0 ↔ _
  rw [him]
  constructor
  · intro h
    exact (mul_eq_zero.1 h).resolve_left (rho_pos s).ne'
  · intro h
    rw [h, mul_zero]

/-- The small normal disk included in the original tube's normal disk. -/
def smallIncl (w : closedBall (0 : ℂ) (rho s)) : CutGeneratorLift.NormalDisk s :=
  ⟨(w : ℂ), closedBall_subset_closedBall (((rho_protected s).trans (ExplicitProtectedTube.radius_lt s)).le) w.2⟩

/-- The small tube point on the first outside quarter: outside time `1/2 - 2t`. -/
theorem smallTube_first_quarter (t : I) (ht : (t : ℝ) ≤ 1/4) (w : closedBall (0 : ℂ) (rho s)) :
    GeneratorRadiusChange.restrictedTube s (rho_protected s) ((((3/4 + (t : ℝ)) : ℝ) : loopCircle), w) =
      (BoundaryPeriodicFamily.outsideFamily s (⟨1/2 - 2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩,
        ActualCutGeneratorBallTube.tq s (smallIncl s w)) : GlobalSelfPlumbing.Space s) := by
  change ((BoundaryPeriodicFamily.periodicFamily s ((((3/4 + (t : ℝ)) : ℝ) : loopCircle),
    ActualCutGeneratorBallTube.tq s (smallIncl s w))) : GlobalSelfPlumbing.Space s) = _
  rw [periodicFamily_first_quarter s t ht]

/-- The small tube point on the last outside quarter: outside time `5/2 - 2t`. -/
theorem smallTube_last_quarter (t : I) (ht : 3/4 < (t : ℝ)) (w : closedBall (0 : ℂ) (rho s)) :
    GeneratorRadiusChange.restrictedTube s (rho_protected s) ((((3/4 + (t : ℝ)) : ℝ) : loopCircle), w) =
      (BoundaryPeriodicFamily.outsideFamily s (⟨5/2 - 2 * (t : ℝ), by constructor <;> linarith [t.2.2]⟩,
        ActualCutGeneratorBallTube.tq s (smallIncl s w)) : GlobalSelfPlumbing.Space s) := by
  change ((BoundaryPeriodicFamily.periodicFamily s ((((3/4 + (t : ℝ)) : ℝ) : loopCircle),
    ActualCutGeneratorBallTube.tq s (smallIncl s w))) : GlobalSelfPlumbing.Space s) = _
  rw [periodicFamily_last_quarter s t ht]

theorem small_tq (a : Parameters) :
    ((ActualCutGeneratorBallTube.tq s (smallIncl s (smallNormal s a))).1 : ℝ) = rho s * Real.Angle.cos a.1 ∧
      (ActualCutGeneratorBallTube.tq s (smallIncl s (smallNormal s a))).2 = rho s * Real.Angle.sin a.1 := by
  constructor
  · change ((rho s) • (a.1.toCircle : ℂ)).re = _
    rw [Complex.smul_re, Real.Angle.coe_toCircle]
    simp
  · change ((rho s) • (a.1.toCircle : ℂ)).im = _
    rw [Complex.smul_im, Real.Angle.coe_toCircle]
    simp

/-- **The small coface collar phase, with the LIBRARY Seifert phase.** On an outside quarter the normal of the small
coface edge point is `normalRadius · surfacePhase(base) · e^{i ρ sin u}`. -/
theorem smallCoface_edge_normal (a : Parameters) (τ : I) :
    ((BoundaryPeriodicFamily.outsidePoint s τ (ActualCutGeneratorBallTube.tq s (smallIncl s (smallNormal s a)))).2 : ℂ) =
      GlobalSelfPlumbing.normalRadius •
        ((GeneratorOutsideSurface.surfacePhase s (BoundaryPeriodicFamily.outsidePoint s τ
            (ActualCutGeneratorBallTube.tq s (smallIncl s (smallNormal s a)))).1 : ℂ) *
          (Circle.exp (rho s * Real.Angle.sin a.1) : ℂ)) := by
  obtain ⟨hre, him⟩ := small_tq s a
  have hu : |((ActualCutGeneratorBallTube.tq s (smallIncl s (smallNormal s a))).1 : ℝ)| ≤
      GeneratorOutsideRibbon.radius := by
    have hn : |(rho s • (a.1.toCircle : ℂ)).re| ≤ rho s := (Complex.abs_re_le_norm _).trans (by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (rho_pos s).le])
    exact hn.trans (rho_lt_ribbon s).le
  have h := outsidePoint_normal_surfacePhase s τ _ hu
    (BoundaryPeriodicFamily.outsidePoint s τ (ActualCutGeneratorBallTube.tq s (smallIncl s (smallNormal s a)))).1.property
  rw [h, him]
  rfl

/-! ### The parent side: the Seifert phase of the corrected parent torus is `arg a.2` -/

theorem correction_sgn : FiniteCorrectedOuterMark.correction (sgn s) = if s then (2 : ℤ) else -2 := by
  unfold FiniteCorrectedOuterMark.correction
  cases s <;> simp

theorem phaseCoordinate_circleCoordinate (a : FiniteKinkPorts.OuterTorus 1) :
    ((FiniteOuterTorusTwist.phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 1 a.1) : Circle) : ℂ) =
      (FiniteKinkPorts.outerRadius 1)⁻¹ • (a.1 : ℂ) := by
  change ((AddCircle.homeomorphCircle one_ne_zero ((AddCircle.homeomorphCircle one_ne_zero).symm
    (BoundaryPhaseCoordinates.phaseCircleHomeomorph ((BoundaryPhaseCoordinates.sphereScale
      (FiniteKinkPorts.outerRadius 1) (FiniteKinkPorts.outerRadius_pos 1)).symm a.1))) : Circle) : ℂ) = _
  rw [Homeomorph.apply_symm_apply]
  rfl

/-- The phase circle of the parent base point `q = (3/8)·a.1` is the circle coordinate of `a.1`. -/
theorem phase_outerBase (a : FiniteKinkPorts.OuterTorus 1) (hq : ((FiniteSingleCancellation.outerCoordinates
      (FiniteCorrectedOuterMark.markingTwist (sgn s) a)).1 : ℂ) ≠ 0) :
    FramingInvariant.phase ((FiniteSingleCancellation.outerCoordinates
        (FiniteCorrectedOuterMark.markingTwist (sgn s) a)).1 : ℂ) hq =
      FiniteOuterTorusTwist.phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 1 a.1) := by
  apply Subtype.ext
  rw [phaseCoordinate_circleCoordinate]
  change ((FiniteSingleCancellation.outerCoordinates (FiniteCorrectedOuterMark.markingTwist (sgn s) a)).1 : ℂ) /
    ((‖((FiniteSingleCancellation.outerCoordinates (FiniteCorrectedOuterMark.markingTwist (sgn s) a)).1 : ℂ)‖ : ℝ) : ℂ) = _
  rw [mem_sphere_zero_iff_norm.1 (FiniteSingleCancellation.outerCoordinates
    (FiniteCorrectedOuterMark.markingTwist (sgn s) a)).1.2, sourceOuter_q]
  have h8 : (FiniteKinkPorts.outerRadius 1)⁻¹ = (1 / 8 : ℝ) := by norm_num [FiniteKinkPorts.outerRadius]
  rw [h8]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- **The parent torus in the library Seifert phase.** The plumbing normal of the corrected parent point is
`surfacePhase(q) · a.2`. So its relative Seifert phase is exactly `a.2`, and on the normal rim `‖a.2‖ = normalRadius`
it is the target angle `arg a.2` of `parentOuter a`. -/
theorem sourceOuter_normal_surfacePhase (a : FiniteKinkPorts.OuterTorus 1) :
    ((FiniteSingleCancellation.outerCoordinates (FiniteCorrectedOuterMark.markingTwist (sgn s) a)).2 : ℂ) =
      (GeneratorOutsideSurface.surfacePhase s (GeneratorOutsideSurface.outerBase
        (FiniteSingleCancellation.outerCoordinates (FiniteCorrectedOuterMark.markingTwist (sgn s) a)).1) : ℂ) *
        (a.2 : ℂ) := by
  rw [sourceOuter_v, GeneratorOutsideSurface.surfacePhase_outer, correction_sgn]
  congr 3
  exact (phase_outerBase s a _).symm

end Poincare4D.ActualBoundaryPsi
