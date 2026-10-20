import ActualBoundaryPsiWindowBand
import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorAnnulusCut

/-!
# E2.7a: the source monodromy `τ` (time-`2π` flow on the Seifert page), exactly

Same task (CL-ACTUAL-BOUNDARY-PSI), `E2-SIGMA-SOURCE-DESIGN.md`. The library Seifert page is the outside graph
`outsideSurface` together with the local Hopf annulus `annulusInclusion : Icc (-gap) gap × Circle → BoundarySpace`.

* **`boundaryAction_annulusInclusion`**: the time-`2π` flow on the Hopf annulus is the twist
  `(σ, c) ↦ (σ, e^{i hopfTwist σ} c)`, `hopfTwist σ = 2π ε(s) weight σ` (`physicalAction` at `2π`, with the radial
  difference of `annulusPhysical (σ, c)` equal to `σ`).
* **`boundaryAction_outside_two_pi`**: on the outside piece the time-`2π` flow is the identity.
* `annulusTwist_of_ge`, `annulusTwist_of_le`: the twist is the identity for `σ ≥ gap/2` and for `σ ≤ -gap/2`; it is
  one full `ε`-turn across `[-gap/2, gap/2]`.
* On the page (`annulusPage`, `pageTau_annulusPage`, `pageTau_outsidePage`, `page_cases`): `τ` is the identity except on
  the Hopf annulus, where it is the twist.

Not claimed: the source page chart, the normalized pants map, the isotopy, E2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology
open DifferentialGeometry.Topology
open Poincare4D.CoreFramedTubeBridge
open GeneratorCompressionDisk GeneratorAnnulusCut GeneratorSeifertSurface
open Poincare4D.BoundaryPeriodicLocal

variable (s : Bool)

/-- `planeTwist` on unit complex numbers. -/
theorem planeTwist_circle (z : Circle) :
    KinkyPlumbing.planeTwist s (z : ℂ) = ((if s then z⁻¹ else z : Circle) : ℂ) := by
  cases s
  · simp [KinkyPlumbing.planeTwist]
  · change star (z : ℂ) = ((z⁻¹ : Circle) : ℂ)
    rw [Circle.coe_inv_eq_conj]
    rfl

/-- The twist angle of the time-`2π` flow on the Hopf annulus. -/
def hopfTwist (σ : ℝ) : ℝ := 2 * Real.pi * epsilon s * weight σ

/-- The twisted annulus point. -/
def annulusTwist (p : Annulus) : Annulus := (p.1, Circle.exp (hopfTwist s p.1) * p.2)

theorem radialDifference_annulusPhysical (p : Annulus) :
    CassonNormalProduct.radialDifference (annulusPhysical s p) = p.1 := by
  unfold CassonNormalProduct.radialDifference
  rw [(norm_annulusPhysical s p).1, (norm_annulusPhysical s p).2]
  exact LocalPlumbingBoundary.radius_difference _ _

theorem epsilon_mul_self : epsilon s * epsilon s = 1 := by cases s <;> simp [epsilon]

/-- **The time-`2π` physical action on the Hopf annulus.** -/
theorem physicalAction_annulusPhysical (p : Annulus) :
    CassonNormalProduct.physicalAction s (2 * Real.pi) (annulusPhysical s p) =
      annulusPhysical s (annulusTwist s p) := by
  have hr := radialDifference_annulusPhysical s p
  unfold CassonNormalProduct.physicalAction
  rw [hr]
  unfold annulusPhysical annulusTwist hopfTwist
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [Circle.coe_mul, Complex.real_smul, Complex.real_smul,
      show epsilon s * weight (p.1 : ℝ) * (2 * Real.pi) = 2 * Real.pi * epsilon s * weight (p.1 : ℝ) by ring]
    ring
  · dsimp only
    rw [planeTwist_circle, planeTwist_circle, Complex.real_smul, Complex.real_smul]
    have key : Circle.exp ((1 - weight (p.1 : ℝ)) * (2 * Real.pi)) *
        (if s then (Circle.exp (phaseConstant s) * p.2⁻¹)⁻¹ else Circle.exp (phaseConstant s) * p.2⁻¹) =
        (if s then (Circle.exp (phaseConstant s) *
            (Circle.exp (2 * Real.pi * epsilon s * weight (p.1 : ℝ)) * p.2)⁻¹)⁻¹
          else Circle.exp (phaseConstant s) * (Circle.exp (2 * Real.pi * epsilon s * weight (p.1 : ℝ)) * p.2)⁻¹) := by
      have h1 : Circle.exp ((1 - weight (p.1 : ℝ)) * (2 * Real.pi)) =
          Circle.exp (-(2 * Real.pi * weight (p.1 : ℝ))) := by
        rw [show (1 - weight (p.1 : ℝ)) * (2 * Real.pi) = -(2 * Real.pi * weight (p.1 : ℝ)) + 2 * Real.pi by ring,
          Circle.exp_add, Circle.exp_two_pi, mul_one]
      rw [h1]
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte, epsilon, mul_one, mul_inv, Circle.exp_neg]
        rw [mul_left_comm]
      · simp only [↓reduceIte, epsilon, mul_inv, inv_inv, Circle.exp_neg]
        rw [show 2 * Real.pi * (-1 : ℝ) * weight (p.1 : ℝ) = -(2 * Real.pi * weight (p.1 : ℝ)) by ring,
          Circle.exp_neg]
        exact mul_left_comm _ _ _
    rw [← key, Circle.coe_mul]
    ring

/-- `closedRealization` is injective. -/
theorem closedRealization_injective :
    Function.Injective (KinkyPlumbing.closedRealization s
      (by norm_num : GlobalSelfPlumbing.normalRadius ≤ GlobalSelfPlumbing.portRadius)) :=
  fun a b h => (KinkyPlumbing.closedPlumbingHomeomorph s
    (by norm_num : GlobalSelfPlumbing.normalRadius ≤ GlobalSelfPlumbing.portRadius)).injective (Subtype.ext h)

theorem localAction_annulusMap (p : Annulus) :
    CassonNormalProduct.localAction s (2 * Real.pi) (annulusMap s p).val = (annulusMap s (annulusTwist s p)).val := by
  apply closedRealization_injective s
  rw [CassonNormalProduct.localAction_realization, annulusMap_realization, annulusMap_realization]
  exact physicalAction_annulusPhysical s p

/-- **The time-`2π` flow on the Hopf annulus is the twist.** -/
theorem boundaryAction_annulusInclusion (p : Annulus) :
    CassonNormalProduct.boundaryAction s (2 * Real.pi, annulusInclusion s p) = annulusInclusion s (annulusTwist s p) := by
  apply Subtype.ext
  show CassonNormalProduct.parentAction s (2 * Real.pi, GlobalSelfPlumbing.localInclusion s (annulusMap s p).val) =
    GlobalSelfPlumbing.localInclusion s (annulusMap s (annulusTwist s p)).val
  rw [CassonNormalProduct.parentAction_local, localAction_annulusMap]

theorem outsideAction_two_pi (q : GlobalSelfPlumbing.Outside) :
    CassonNormalProduct.outsideAction (2 * Real.pi) q = q := by
  unfold CassonNormalProduct.outsideAction
  refine Prod.ext rfl (Subtype.ext ?_)
  simp only [Circle.exp_two_pi, Circle.coe_one, one_mul]

/-- **On the outside piece the time-`2π` flow is the identity.** -/
theorem boundaryAction_outside_two_pi (q : GlobalSelfPlumbing.Outside)
    (hq : GlobalSelfPlumbing.outsideInclusion s q ∈ GlobalPlumbingBoundaryDefs.boundarySet s) :
    CassonNormalProduct.boundaryAction s (2 * Real.pi, ⟨GlobalSelfPlumbing.outsideInclusion s q, hq⟩) =
      ⟨GlobalSelfPlumbing.outsideInclusion s q, hq⟩ := by
  apply Subtype.ext
  show CassonNormalProduct.parentAction s (2 * Real.pi, GlobalSelfPlumbing.outsideInclusion s q) =
    GlobalSelfPlumbing.outsideInclusion s q
  rw [CassonNormalProduct.parentAction_outside, outsideAction_two_pi]

/-! ### Where the twist is trivial -/

theorem weight_of_ge {σ : ℝ} (h : gap / 2 ≤ σ) : weight σ = 0 := by
  unfold weight
  have hg := gap_pos
  have : (gap / 2 - σ) / gap ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le
  rw [max_eq_left this]; norm_num

theorem weight_of_le {σ : ℝ} (h : σ ≤ -(gap / 2)) : weight σ = 1 := by
  unfold weight
  have hg := gap_pos
  have : 1 ≤ (gap / 2 - σ) / gap := by rw [le_div_iff₀ hg]; linarith
  rw [max_eq_right (by linarith), min_eq_left this]

theorem exp_hopfTwist_of_ge {σ : ℝ} (h : gap / 2 ≤ σ) : Circle.exp (hopfTwist s σ) = 1 := by
  unfold hopfTwist; rw [weight_of_ge h, mul_zero, Circle.exp_zero]

theorem exp_hopfTwist_of_le {σ : ℝ} (h : σ ≤ -(gap / 2)) : Circle.exp (hopfTwist s σ) = 1 := by
  unfold hopfTwist; rw [weight_of_le h, mul_one]
  cases s
  · simp [epsilon, Circle.exp_two_pi]
  · simp [epsilon, Circle.exp_neg, Circle.exp_two_pi]

theorem annulusTwist_of_ge (p : Annulus) (h : gap / 2 ≤ (p.1 : ℝ)) : annulusTwist s p = p := by
  unfold annulusTwist; rw [exp_hopfTwist_of_ge s h, one_mul]

theorem annulusTwist_of_le (p : Annulus) (h : (p.1 : ℝ) ≤ -(gap / 2)) : annulusTwist s p = p := by
  unfold annulusTwist; rw [exp_hopfTwist_of_le s h, one_mul]

/-! ### On the page -/

theorem annulus_mem_surfaceSet (p : Annulus) :
    ((annulusInclusion s p : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s) ∈
      surfaceSet s := by
  rw [surfaceSet_eq_union]
  exact Or.inl ⟨_, (annulusMap s p).property, rfl⟩

/-- The Hopf annulus as page points. -/
def annulusPage (p : Annulus) : Page s := ⟨annulusInclusion s p, annulus_mem_surfaceSet s p⟩

theorem pageTau_annulusPage (p : Annulus) : pageTau s (annulusPage s p) = annulusPage s (annulusTwist s p) := by
  apply Subtype.ext
  show CassonNormalProduct.boundaryAction s (2 * Real.pi, annulusInclusion s p) = annulusInclusion s (annulusTwist s p)
  exact boundaryAction_annulusInclusion s p

/-- An outside page point. -/
theorem pageTau_outsidePage {p : Page s} {q : GlobalSelfPlumbing.Outside}
    (hq : ((p : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s) =
      GlobalSelfPlumbing.outsideInclusion s q) : pageTau s p = p := by
  apply Subtype.ext
  apply Subtype.ext
  have hmem : GlobalSelfPlumbing.outsideInclusion s q ∈ GlobalPlumbingBoundaryDefs.boundarySet s :=
    hq ▸ (p : GlobalPlumbingBoundaryDefs.BoundarySpace s).property
  have hp : (p : GlobalPlumbingBoundaryDefs.BoundarySpace s) = ⟨GlobalSelfPlumbing.outsideInclusion s q, hmem⟩ :=
    Subtype.ext hq
  show ((CassonNormalProduct.boundaryAction s (2 * Real.pi, (p : GlobalPlumbingBoundaryDefs.BoundarySpace s)) :
    GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s) = _
  rw [hp, boundaryAction_outside_two_pi]

/-- **Every page point is a Hopf annulus point or an outside point.** -/
theorem page_cases (p : Page s) :
    (∃ a : Annulus, p = annulusPage s a) ∨
      ∃ q : GlobalSelfPlumbing.Outside, ((p : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s) =
        GlobalSelfPlumbing.outsideInclusion s q := by
  have h := (Set.ext_iff.mp (surfaceSet_eq_union s) _).mp p.property
  rcases h with ⟨x, hx, he⟩ | ⟨q, _, he⟩
  · left
    obtain ⟨a, ha⟩ := surjective_annulusMap s ⟨x, hx⟩
    refine ⟨a, Subtype.ext (Subtype.ext ?_)⟩
    show _ = GlobalSelfPlumbing.localInclusion s (annulusMap s a).val
    rw [ha]; exact he.symm
  · right; exact ⟨q, he.symm⟩

/-- **`τ` is the identity off the twist band `|σ| < gap/2` of the Hopf annulus.** -/
theorem pageTau_eq_self {p : Page s} (hp : ∀ a : Annulus, p = annulusPage s a → gap / 2 ≤ |(a.1 : ℝ)|) :
    pageTau s p = p := by
  rcases page_cases s p with ⟨a, rfl⟩ | ⟨q, hq⟩
  · rw [pageTau_annulusPage]
    have h := hp a rfl
    rcases le_abs'.mp h with h | h
    · rw [annulusTwist_of_le s a (by linarith)]
    · rw [annulusTwist_of_ge s a h]
  · exact pageTau_outsidePage s hq

end Poincare4D.ActualBoundaryPsi
