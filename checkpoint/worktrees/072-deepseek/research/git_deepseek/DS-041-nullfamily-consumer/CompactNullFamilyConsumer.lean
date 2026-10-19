import CompactNullImage
import Theorem81Assembly
set_option autoImplicit false

noncomputable section
open Set Metric

open Poincare4D.BingShrinking

namespace Poincare4D.BingShrinking

variable {X Y Z ι : Type*} [MetricSpace X] [MetricSpace Y]

theorem nullFamily_iff_finite_large_diam_of_compact
    {d : ι → Set X} {K : Set X} (hK : IsCompact K)
    (hdK : ∀ i, d i ⊆ K) :
    NullFamily d ↔ ∀ ε : ℝ, 0 < ε → {i | ε ≤ Metric.diam (d i)}.Finite := by
  constructor
  · intro hd ε hε
    refine (hd (ε / 2) (by positivity)).subset ?_
    intro i hi
    by_contra hmem
    simp only [mem_setOf_eq, not_exists, not_and, not_le] at hmem
    have hi' : ε ≤ Metric.diam (d i) := hi
    have hle : Metric.diam (d i) ≤ ε / 2 :=
      Metric.diam_le_of_forall_dist_le (by positivity)
        (fun x hx x' hx' => le_of_lt (hmem x hx x' hx'))
    linarith [hi', hle, hε]
  · intro h ε hε
    refine (h ε hε).subset ?_
    intro i hi
    simp only [mem_setOf_eq] at hi ⊢
    obtain ⟨x, hx, x', hx', hdist⟩ := hi
    have hbdd : Bornology.IsBounded (d i) := hK.isBounded.subset (hdK i)
    exact le_trans hdist (Metric.dist_le_diam_of_mem hbdd hx hx')

theorem NullFamily.image_of_continuousOn_compact
    {d : ι → Set X} (hd : NullFamily d) {K : Set X}
    (hK : IsCompact K) (hdK : ∀ i, d i ⊆ K)
    {f : X → Y} (hf : ContinuousOn f K) :
    NullFamily (fun i => f '' d i) := by
  rw [nullFamily_iff_finite_large_diam_of_compact (hK.image_of_continuousOn hf)]
  · intro ε hε
    exact FreedmanCompactNullImage.finite_large_diam_image_of_compact
      K hK f hf d hdK
      (fun ε hε => (nullFamily_iff_finite_large_diam_of_compact hK hdK).mp hd ε hε)
      ε hε
  · intro i
    exact Set.image_mono (hdK i)

theorem largeFiberValues_finite_of_nullFamily_of_continuousOn_compact
    {d : ι → Set X} (hd : NullFamily d) {K : Set X}
    (hK : IsCompact K) (hdK : ∀ i, d i ⊆ K)
    {f : X → Y} (hf : ContinuousOn f K) {π : Y → Z}
    (hfib : ∀ i, ∃ y, π ⁻¹' {y} = f '' d i)
    (hnt : ∀ y, (π ⁻¹' {y}).Nontrivial → ∃ i, π ⁻¹' {y} = f '' d i)
    {δ : ℝ} (hδ : 0 < δ) :
    (Poincare4D.LargeFiberValues π δ).Finite :=
  largeFiberValues_finite_of_nullFamily (f := id)
    (NullFamily.image_of_continuousOn_compact hd hK hdK hf)
    uniformContinuous_id
    (fun i => by obtain ⟨y, hy⟩ := hfib i; exact ⟨y, by simpa using hy⟩)
    (fun y hy => by obtain ⟨i, hi⟩ := hnt y hy; exact ⟨i, by simpa using hi⟩)
    hδ

end Poincare4D.BingShrinking

#print axioms Poincare4D.BingShrinking.nullFamily_iff_finite_large_diam_of_compact
#print axioms Poincare4D.BingShrinking.NullFamily.image_of_continuousOn_compact
#print axioms Poincare4D.BingShrinking.largeFiberValues_finite_of_nullFamily_of_continuousOn_compact
