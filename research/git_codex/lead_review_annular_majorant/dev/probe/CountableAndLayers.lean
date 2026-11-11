import NullStarLikeRel
import StarLikeSubtype
import Mathlib.Topology.MetricSpace.HausdorffDistance
noncomputable section
set_option autoImplicit false
open Set
open Poincare4D Poincare4D.BingShrinking
namespace Review
-- Countability is a consequence of the actual finite-large-fibre condition.
theorem countable_nontrivial {X Y : Type} [MetricSpace X] (f : X → Y)
    (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues f δ).Finite) :
    {y | (f ⁻¹' {y}).Nontrivial}.Countable := by
  apply (Set.countable_iUnion (fun n : ℕ =>
    (hnull (1 / (n + 1)) (by positivity)).countable)).mono
  intro y hy
  obtain ⟨x, hx, z, hz, hxz⟩ := hy
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hxz)
  exact mem_iUnion.mpr ⟨n, x, z, hx, hz, hn.le⟩

-- Exact local chart transfer needed for a nontrivial fibre in a closed layer.
theorem chart_in_band {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f) (G : Y → ℝ) (hG : Continuous G)
    (a b : ℝ) (y : Y) (hy : a < G y ∧ G y < b)
    (hne : (f ⁻¹' {y}).Nonempty) (hc : Nonempty (StarLikeChart (f ⁻¹' {y}))) :
    Nonempty (StarLikeChart (Subtype.val ⁻¹' (f ⁻¹' {y}) :
      Set ↥{x : X | a ≤ G (f x) ∧ G (f x) ≤ b})) := by
  apply Poincare4D.StarLikeSubtype.starLikeSubtype_holds.1
    (U := {x : X | a < G (f x) ∧ G (f x) < b})
    (isOpen_lt continuous_const (hG.comp hf) |>.inter
      (isOpen_lt (hG.comp hf) continuous_const))
  · intro x hx
    change f x = y at hx
    change a < G (f x) ∧ G (f x) < b
    rwa [hx]
  · intro x hx
    exact ⟨hx.1.le, hx.2.le⟩
  · exact hne
  · exact hc

-- The reciprocal-interval recipe in TASK:55 fails when V=Y and G=1.
theorem missing_top (a : ℕ → ℝ) (ha : ∀ k, a k < 1) :
    ¬ ∃ k, a (k+1) ≤ 1 ∧ 1 ≤ a k := by
  rintro ⟨k, _, hk⟩
  exact (not_lt_of_ge hk) (ha k)
#print axioms Review.countable_nontrivial
#print axioms Review.chart_in_band
end Review
