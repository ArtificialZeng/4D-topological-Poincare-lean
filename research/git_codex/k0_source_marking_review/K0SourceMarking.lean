import TowerConsumer
import Poincare4D.FiniteKinkCoreFibers

/-! Necessary source-marking conditions for the exact frozen CL-005 K0 statement.
This file neither supplies a `KinkyImmersion` counterexample nor asserts `¬ K0Statement`.
The target snapshot is the actual 0fc9f7a4 blob; its K0 section is byte-identical to eb24fd83. -/

noncomputable section
set_option autoImplicit false

namespace K0SourceMarkingReview

open Set Metric Function
open Poincare4D Poincare4D.Consumers
open scoped Manifold ContDiff

abbrev UnitDisk := Metric.closedBall (0 : ℂ) 1

/-- The exact source rescaling in the candidate loses no source information. -/
theorem scaleToSource_injective (n : ℕ) : Injective (scaleToSource n) := by
  intro x y h
  have hv : FiniteKinkPorts.outerRadius n • (x : ℂ) =
      FiniteKinkPorts.outerRadius n • (y : ℂ) := congrArg Subtype.val h
  have hz : FiniteKinkPorts.outerRadius n • ((x : ℂ) - (y : ℂ)) = 0 := by
    rw [smul_sub, hv, sub_self]
  have hxy : (x : ℂ) - (y : ℂ) = 0 :=
    (smul_eq_zero.mp hz).resolve_left (ne_of_gt (FiniteKinkPorts.outerRadius_pos n))
  exact Subtype.ext (sub_eq_zero.mp hxy)

/-- Injectivity of the ambient neighbourhood map forces every nontrivial source
fiber to be precisely one of the model's prescribed pairs, at the fixed scale. -/
theorem canonical_pair_of_fixed_source_marking {Y : Type*} {n : ℕ}
    (sign : Fin n → Bool) (H : FiniteKinkPlumbing.Space sign → Y)
    (hH : Injective H) (f : ℂ → Y)
    (hmark : ∀ x : UnitDisk, H (FiniteKinkCore.coreDisk sign (scaleToSource n x)) = f x)
    (x y : UnitDisk) (hne : x ≠ y) (heq : f x = f y) :
    ∃ k s, scaleToSource n x = FiniteKinkCore.sourceCenter (k, s) ∧
      scaleToSource n y = FiniteKinkCore.sourceCenter (k, !s) := by
  have hcore : FiniteKinkCore.coreDisk sign (scaleToSource n x) =
      FiniteKinkCore.coreDisk sign (scaleToSource n y) := by
    apply hH
    rw [hmark, hmark, heq]
  rcases (FiniteKinkCore.core_eq_iff sign _ _).mp hcore with h | h
  · exact (hne (scaleToSource_injective n h)).elim
  · exact h

/-- In unscaled physical coordinates these are the actual rescaled model centres. -/
theorem rescaled_pair_of_fixed_source_marking {Y : Type*} {n : ℕ}
    (sign : Fin n → Bool) (H : FiniteKinkPlumbing.Space sign → Y)
    (hH : Injective H) (f : ℂ → Y)
    (hmark : ∀ x : UnitDisk, H (FiniteKinkCore.coreDisk sign (scaleToSource n x)) = f x)
    (x y : UnitDisk) (hne : x ≠ y) (heq : f x = f y) :
    ∃ (k : Fin n) (s : Bool), (x : ℂ) = (FiniteKinkPorts.outerRadius n)⁻¹ • FiniteKinkPorts.center (k, s) ∧
      (y : ℂ) = (FiniteKinkPorts.outerRadius n)⁻¹ • FiniteKinkPorts.center (k, !s) := by
  obtain ⟨k, s, hx, hy⟩ := canonical_pair_of_fixed_source_marking sign H hH f hmark x y hne heq
  have hR : FiniteKinkPorts.outerRadius n ≠ 0 := ne_of_gt (FiniteKinkPorts.outerRadius_pos n)
  refine ⟨k, s, ?_, ?_⟩
  · have h := congrArg (fun z : FiniteKinkCore.SourceDisk n =>
        (FiniteKinkPorts.outerRadius n)⁻¹ • (z : ℂ)) hx
    simpa [scaleToSource, FiniteKinkCore.sourceCenter, smul_smul, hR] using h
  · have h := congrArg (fun z : FiniteKinkCore.SourceDisk n =>
        (FiniteKinkPorts.outerRadius n)⁻¹ • (z : ℂ)) hy
    simpa [scaleToSource, FiniteKinkCore.sourceCenter, smul_smul, hR] using h

/-- The fixed marking forces both members of every double pair onto the real axis. -/
theorem double_pair_im_zero_of_fixed_source_marking {Y : Type*} {n : ℕ}
    (sign : Fin n → Bool) (H : FiniteKinkPlumbing.Space sign → Y)
    (hH : Injective H) (f : ℂ → Y)
    (hmark : ∀ x : UnitDisk, H (FiniteKinkCore.coreDisk sign (scaleToSource n x)) = f x)
    (x y : UnitDisk) (hne : x ≠ y) (heq : f x = f y) :
    (x : ℂ).im = 0 ∧ (y : ℂ).im = 0 := by
  obtain ⟨k, s, hx, hy⟩ := rescaled_pair_of_fixed_source_marking sign H hH f hmark x y hne heq
  rw [hx, hy]
  simp [FiniteKinkPorts.center]

/-- An injective ambient map cannot add a third point to a model double fiber. -/
theorem fiber_at_most_two_of_fixed_source_marking {Y : Type*} {n : ℕ}
    (sign : Fin n → Bool) (H : FiniteKinkPlumbing.Space sign → Y)
    (hH : Injective H) (f : ℂ → Y)
    (hmark : ∀ x : UnitDisk, H (FiniteKinkCore.coreDisk sign (scaleToSource n x)) = f x)
    (x y : UnitDisk) (hne : x ≠ y) (heq : f x = f y)
    (z : UnitDisk) (hz : f z = f x) : z = x ∨ z = y := by
  obtain ⟨k, s, hx, hy⟩ := canonical_pair_of_fixed_source_marking sign H hH f hmark x y hne heq
  have hcore : FiniteKinkCore.coreDisk sign (scaleToSource n z) =
      FiniteKinkCore.coreDisk sign (scaleToSource n x) := by
    apply hH
    rw [hmark, hmark, hz]
  rw [hx] at hcore
  cases s
  · change FiniteKinkCore.coreDisk sign (scaleToSource n z) =
      FiniteKinkCore.doublePoint sign k at hcore
    rcases (FiniteKinkCore.core_eq_doublePoint_iff sign k _).mp hcore with h | h
    · exact Or.inl (scaleToSource_injective n (h.trans hx.symm))
    · exact Or.inr (scaleToSource_injective n (h.trans hy.symm))
  · have hcore' : FiniteKinkCore.coreDisk sign (scaleToSource n z) =
        FiniteKinkCore.doublePoint sign k :=
      hcore.trans (FiniteKinkCore.core_centers_eq sign k).symm
    rcases (FiniteKinkCore.core_eq_doublePoint_iff sign k _).mp hcore' with h | h
    · exact Or.inr (scaleToSource_injective n (h.trans hy.symm))
    · exact Or.inl (scaleToSource_injective n (h.trans hx.symm))

section ActualCandidate

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Euclidean4 N]

/-- A necessary condition on the *actual* `K0Statement`, not a substituted contract. -/
theorem K0Statement_doublePoints_on_real_axis (hK0 : K0Statement N)
    (φ : KinkyImmersion N) {p : ℂ × ℂ} (hp : p ∈ doublePoints N φ.f) :
    p.1.im = 0 ∧ p.2.im = 0 := by
  obtain ⟨n, sign, H, hH, hmark, _⟩ := hK0 φ
  rcases hp with ⟨hp1, hp2, hne, heq⟩
  exact double_pair_im_zero_of_fixed_source_marking sign H hH.injective φ.f hmark
    ⟨p.1, hp1⟩ ⟨p.2, hp2⟩ (fun h => hne (congrArg Subtype.val h)) heq

/-- The output also forces a simple-double-fiber property absent from the input fields. -/
theorem K0Statement_no_third_source (hK0 : K0Statement N)
    (φ : KinkyImmersion N) (x y z : UnitDisk) (hne : x ≠ y)
    (hxy : φ.f x = φ.f y) (hz : φ.f z = φ.f x) : z = x ∨ z = y := by
  obtain ⟨n, sign, H, hH, hmark, _⟩ := hK0 φ
  exact fiber_at_most_two_of_fixed_source_marking sign H hH.injective φ.f hmark x y hne hxy z hz

end ActualCandidate

/-! An explicit algebraic obstruction, deliberately short of a full `KinkyImmersion`
instance: no analytic immersion/transversality claim is hidden in this example. -/

def offAxisPlus : UnitDisk := ⟨Complex.I / 2, by
  rw [mem_closedBall_zero_iff]
  norm_num [norm_div]⟩

def offAxisMinus : UnitDisk := ⟨-(Complex.I / 2), by
  rw [mem_closedBall_zero_iff, norm_neg]
  norm_num [norm_div]⟩

def offAxisPolynomial (z : ℂ) : ℂ × ℂ :=
  (z ^ 2, z * (z ^ 2 - (Complex.I / 2) ^ 2))

theorem offAxisPlus_ne_minus : offAxisPlus ≠ offAxisMinus := by
  intro h
  have hi := congrArg (fun x : UnitDisk => (x : ℂ).im) h
  norm_num [offAxisPlus, offAxisMinus] at hi

theorem offAxisPolynomial_pair :
    offAxisPolynomial offAxisPlus = offAxisPolynomial offAxisMinus := by
  change ((Complex.I / 2) ^ 2, (Complex.I / 2) * ((Complex.I / 2) ^ 2 - (Complex.I / 2) ^ 2)) =
    ((-(Complex.I / 2)) ^ 2,
      (-(Complex.I / 2)) * ((-(Complex.I / 2)) ^ 2 - (Complex.I / 2) ^ 2))
  ext <;> ring

/-- A fully checked obstruction to this precise fixed-source marking for an
explicit polynomial. This is not, by itself, a counterexample to `K0Statement`. -/
theorem offAxisPolynomial_no_fixed_source_marking {n : ℕ} (sign : Fin n → Bool)
    (H : FiniteKinkPlumbing.Space sign → ℂ × ℂ) (hH : Injective H) :
    ¬ ∀ x : UnitDisk,
      H (FiniteKinkCore.coreDisk sign (scaleToSource n x)) = offAxisPolynomial x := by
  intro hmark
  have hi := (double_pair_im_zero_of_fixed_source_marking sign H hH offAxisPolynomial
    hmark offAxisPlus offAxisMinus offAxisPlus_ne_minus offAxisPolynomial_pair).1
  norm_num [offAxisPlus] at hi

end K0SourceMarkingReview
