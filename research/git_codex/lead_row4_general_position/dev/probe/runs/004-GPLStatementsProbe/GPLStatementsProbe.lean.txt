import ArcAnnulusBadDifference
import R34IntersectionDefs

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped ContDiff

namespace Poincare4D.GPL

abbrev E := ℂ × ℂ
abbrev disk : Set ℂ := closedBall 0 1

/-- A genuine common-support isotopy, small in both directions at ALL times. -/
structure SmallIsotopy (H : ℝ → E ≃ₜ E) (K : Set E) (ε : ℝ) : Prop where
  compact : IsCompact K
  forward : ContDiff ℝ ∞ (fun p : ℝ × E => H p.1 p.2)
  inverse : ContDiff ℝ ∞ (fun p : ℝ × E => (H p.1).symm p.2)
  initial : ∀ t ≤ 0, H t = Homeomorph.refl E
  terminal : ∀ t, 1 ≤ t → H t = H 1
  fixed : ∀ t x, x ∉ K → H t x = x ∧ (H t).symm x = x
  small : ∀ t x, dist (H t x) x < ε ∧ dist ((H t).symm x) x < ε

def FixesNear (H : ℝ → E ≃ₜ E) (F : Set E) : Prop :=
  ∃ U : Set E, IsOpen U ∧ F ⊆ U ∧
    ∀ t x, x ∈ U → H t x = x ∧ (H t).symm x = x

/-- Countable differentiable parameter pieces; not arbitrary topological complexes. -/
def translationAvoidanceTarget : Prop :=
  ∀ (ι κ : Type) [Countable ι] [Countable κ]
    (a : ι → ℝ → E) (I : ι → Set ℝ)
    (b : κ → ℝ × ℝ → E) (J : κ → Set (ℝ × ℝ)),
    (∀ i, DifferentiableOn ℝ (a i) (I i)) →
    (∀ j, DifferentiableOn ℝ (b j) (J j)) →
    dimH (⋃ ij : ι × κ,
      ActualArcAnnulusBadDifferenceNext.badDifference (a ij.1) (I ij.1) (b ij.2) (J ij.2)) ≤ 3 ∧
    ∀ ε : ℝ, 0 < ε → ∃ v : E, ‖v‖ < ε ∧
      Disjoint (⋃ i, (fun s => a i s + v) '' I i) (⋃ j, b j '' J j)

/-- Bounded analytic loop result. The explicit homotopy translates the base point;
it is a FREE homotopy, with no compact ambient support or relative claim. -/
def freeLoopAvoidanceTarget : Prop :=
  ∀ (κ : Type) [Countable κ] (a : ℝ → E)
    (b : κ → ℝ × ℝ → E) (J : κ → Set (ℝ × ℝ)),
    a 1 = a 0 → DifferentiableOn ℝ a (Icc 0 1) →
    (∀ j, DifferentiableOn ℝ (b j) (J j)) →
    ∀ ε : ℝ, 0 < ε → ∃ v : E, ‖v‖ < ε ∧
      Continuous (fun p : ↥(Icc (0 : ℝ) 1) × ↥(Icc (0 : ℝ) 1) =>
        a p.2 + (p.1 : ℝ) • v) ∧
      (∀ t : ℝ, a 1 + t • v = a 0 + t • v) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s : ℝ,
        dist (a s + t • v) (a s) < ε) ∧
      Disjoint ((fun s => a s + v) '' Icc 0 1) (⋃ j, b j '' J j)

/-- Ordinary compact parameter/localization data, with no successful move premise. -/
def supportedAvoidanceTarget : Prop :=
  ∀ (ι κ : Type) [Finite ι] [Finite κ]
    (a : ι → ℝ → E) (I : ι → Set ℝ)
    (b : κ → ℝ × ℝ → E) (J : κ → Set (ℝ × ℝ))
    (c : E) (r R ε : ℝ) (F : Set E),
    0 < r → r < R → 0 < ε → Disjoint F (closedBall c R) →
    (∀ i, IsCompact (I i)) → (∀ j, IsCompact (J j)) →
    (∀ i, DifferentiableOn ℝ (a i) (I i)) →
    (∀ j, DifferentiableOn ℝ (b j) (J j)) →
    (⋃ i, a i '' I i) ∩ (⋃ j, b j '' J j) ⊆ ball c r →
    ∃ H : ℝ → E ≃ₜ E, SmallIsotopy H (closedBall c R) ε ∧ FixesNear H F ∧
      Disjoint (⋃ i, (fun s => H 1 (a i s)) '' I i) (⋃ j, b j '' J j)

/-- The based loop version: intermediate loops are in the ambient space. -/
def loopAvoidanceTarget : Prop :=
  ∀ (κ : Type) [Finite κ] (a : ℝ → E)
    (b : κ → ℝ × ℝ → E) (J : κ → Set (ℝ × ℝ))
    (c : E) (r R ε : ℝ) (F : Set E),
    0 < r → r < R → 0 < ε → Disjoint F (closedBall c R) →
    a 0 ∉ closedBall c R → a 1 = a 0 →
    DifferentiableOn ℝ a (Icc 0 1) →
    (∀ j, IsCompact (J j)) → (∀ j, DifferentiableOn ℝ (b j) (J j)) →
    (a '' Icc 0 1) ∩ (⋃ j, b j '' J j) ⊆ ball c r →
    ∃ H : ℝ → E ≃ₜ E, SmallIsotopy H (closedBall c R) ε ∧ FixesNear H F ∧
      (∀ t, H t (a 0) = a 0 ∧ H t (a 1) = a 0) ∧
      Continuous (fun p : ℝ × ↥(Icc (0 : ℝ) 1) => H p.1 (a p.2)) ∧
      Disjoint ((fun s => H 1 (a s)) '' Icc 0 1) (⋃ j, b j '' J j)

/-- The SAME real derivative coprod determinant as R2.intersectionDerivative,
in one fixed oriented chart. Incidence and parameter membership are separate. -/
def SheetTransverse (f g : ℂ → E) (z w : ℂ) : Prop :=
  LinearMap.det ((fderiv ℝ f z).coprod (fderiv ℝ g w)).toLinearMap ≠ 0

def NormalOnDisk (g : ℂ → E) : Prop :=
  (∀ z ∈ disk, Function.Injective (fderiv ℝ g z)) ∧
  {p : ℂ × ℂ | p.1 ∈ disk ∧ p.2 ∈ disk ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2}.Finite ∧
  (∀ z ∈ disk, ∀ w ∈ disk, z ≠ w → g z = g w → SheetTransverse g g z w) ∧
  (∀ z ∈ disk, ∀ w ∈ disk, ∀ u ∈ disk,
    g z = g w → g z = g u → z = w ∨ z = u ∨ w = u)

/-- OPEN relative regular-value requirement. Immersion and good fixed-neighbourhood
data are INPUTS. This is not claimed to follow from the strict dimH estimate.
No claim of a ≤400-line proof is made for this target. -/
def diskTransversalityTarget : Prop :=
  ∀ (f g : ℂ → E) (F : Set E) (ε : ℝ),
    ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    (∀ z ∈ disk, Function.Injective (fderiv ℝ f z)) → NormalOnDisk g →
    IsClosed F → 0 < ε →
    (f '' sphere 0 1 ⊆ F) →
    (∃ U : Set E, IsOpen U ∧ F ⊆ U ∧
      ∀ z ∈ disk, ∀ w ∈ disk, f z ∈ U → f z = g w → SheetTransverse f g z w) →
    ∃ (H : ℝ → E ≃ₜ E) (K : Set E),
      SmallIsotopy H K ε ∧ Disjoint K F ∧ FixesNear H F ∧
      {p : ℂ × ℂ | p.1 ∈ disk ∧ p.2 ∈ disk ∧ H 1 (f p.1) = g p.2}.Finite ∧
      (∀ z ∈ disk, ∀ w ∈ disk, H 1 (f z) = g w →
        SheetTransverse (fun x => H 1 (f x)) g z w)

end Poincare4D.GPL
