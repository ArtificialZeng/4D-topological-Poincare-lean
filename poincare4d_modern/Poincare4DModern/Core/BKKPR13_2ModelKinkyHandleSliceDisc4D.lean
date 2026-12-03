import Poincare4DModern.Core.BKKPR18_28KirbyStageHomeo4D
import Poincare4DModern.Decomposition.ParallelBingWhitehead

/-!
# Framing requirements for exact Whitehead traces

The balance condition controls the algebraic kink count of the *attaching*
disc. Each trace must separately carry the zero framing of its *carved*
disc. The latter condition applies even at a node with cancelling signs.

For the coordinates of `whiteheadEmb`, write `r = 3/16`, and let `θ` be
the lifted longitudinal coordinate. A spanning 2-chain of the core consists
of the strip on `1/8 ≤ θ ≤ 7/8`, rotating its transverse segment from
the y-axis to the x-axis, and the two half-discs closing the strip.
The low half-disc lies in `x = 0`, the high one in `y = 0`.
Orient them by `dy ∧ dθ` and `dx ∧ dθ`, respectively. The chain
projects to the solid torus because the half-discs are taken modulo one.

Push off in the first input disc coordinate, by `64 ε` with
`0 < ε < 1/64`. On the strip this moves the two sides in the rotated
normal direction. On the low end it translates the semicircle by
`x = ε`, and on the high end by `y = -ε`. The push-off meets the
chain in two places:

* At the low tip `(ε, 0, -1/16)`, the phase `15/16` lies in the high
  half-disc because `ε² + (1/16)² < (3/16)²`. The direction of the
  pushed curve is positive y, giving intersection sign −1 in
  `(x, y, θ)` orientation.
* At the high tip `(0, -ε, 17/16)`, the phase `1/16` lies in the
  low half-disc by the same inequality. The direction is negative x,
  also giving sign −1.

The interiors of the two end intervals are disjoint from the strip
interval in phase, and each end translation misses its own half-disc.
Thus the product longitude of `whiteheadEmb` has linking number −2
with its core in this orientation. Reflection reverses the sign and
keeps the chosen input push-off. The positive affine meridional
coordinate maps in `parallelCopy` leave these local intersection
counts unchanged.

A `SliceDiscCarvedHandle4D` with these exact traces would bound the core
and push-off by disjoint proper discs, using two constant first
coordinates in a *single* carved ball. Their boundary linking would
then vanish. The coordinate calculation above is a geometric framing
obstruction. The Lean results below verify the required disc condition
and the separate arithmetic balance condition. A meridional
reparametrization of winding +2 for the displayed embedding and −2 for
its reflection cancels the respective longitude linking. This keeps each
solid torus as a set and changes the maps composed at the next level.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.Decomposition

/-- At a balanced node the two sign classes have the same size, so the number
of kinks is even and at least two if it is positive. -/
theorem balanced_kink_sign_counts {m : ℕ} (hm : 0 < m) (sgn : Fin m → Bool)
    (hbal : 2 * (Finset.univ.filter (fun j => sgn j = true)).card = m) :
    (Finset.univ.filter (fun j => sgn j = true)).card =
      (Finset.univ.filter (fun j => sgn j = false)).card ∧ Even m ∧ 2 ≤ m := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m))) (p := fun j => sgn j = true)
  have hneg : (Finset.univ.filter (fun j => ¬ sgn j = true)) =
      Finset.univ.filter (fun j => sgn j = false) := by
    ext j
    cases sgn j <;> simp
  rw [hneg, Finset.card_univ, Fintype.card_fin] at hsplit
  refine ⟨by omega, ⟨(Finset.univ.filter (fun j => sgn j = true)).card, by omega⟩, by omega⟩

/-- For relative Euler framing zero, the coefficient (e + 2μ) is zero
at a balanced node, where (μ) is the signed count of kinks. -/
theorem balanced_kink_zero_framing {m : ℕ} (hm : 0 < m) (sgn : Fin m → Bool)
    (hbal : 2 * (Finset.univ.filter (fun j => sgn j = true)).card = m) (e : ℤ) (he : e = 0) :
    e + 2 * (((Finset.univ.filter (fun j => sgn j = true)).card : ℤ) -
      ((Finset.univ.filter (fun j => sgn j = false)).card : ℤ)) = 0 := by
  rw [he, (balanced_kink_sign_counts hm sgn hbal).1]
  simp

private def fixedMeridianDisc {ι : Type*} [Fintype ι] (C : SliceDiscCarvedHandle4D ι)
    (i : ι) (z : ClosedD2) (w : ClosedD2) : StandardHandleH :=
  C.ballEmb i (z, w)

/-- Two distinct meridional points of the same trace bound disjoint properly
embedded discs. Their boundary parametrizations are exactly those of the trace. -/
theorem SliceDiscCarvedHandle4D.exists_disjoint_discs_of_exact_trace
    {ι : Type*} [Fintype ι] (C : SliceDiscCarvedHandle4D ι) (i : ι)
    (z₀ z₁ : ClosedD2) (hne : z₀ ≠ z₁) :
    ∃ d₀ d₁ : ClosedD2 → StandardHandleH,
      IsEmbedding d₀ ∧ IsEmbedding d₁ ∧ Disjoint (range d₀) (range d₁) ∧
      (∀ w, d₀ w ∈ HandleBoundary ↔ ‖(w : Euc2)‖ = 1) ∧
      (∀ w, d₁ w ∈ HandleBoundary ↔ ‖(w : Euc2)‖ = 1) ∧
      (∀ θ : BoundaryS1, d₀ (boundaryS1ToD2 θ) =
        solidTorusToHandle ((C.ballEmb_verticalTrace_emb i).toFun (z₀, θ))) ∧
      (∀ θ : BoundaryS1, d₁ (boundaryS1ToD2 θ) =
        solidTorusToHandle ((C.ballEmb_verticalTrace_emb i).toFun (z₁, θ))) := by
  have hEmb (z : ClosedD2) : IsEmbedding (fixedMeridianDisc C i z) := by
    apply (C.ballEmb_isEmbedding i).comp
    have hc : Continuous (fun w : ClosedD2 => (z, w)) :=
      continuous_const.prodMk continuous_id
    exact (hc.isClosedEmbedding (fun _ _ h => congrArg Prod.snd h)).isEmbedding
  refine ⟨fixedMeridianDisc C i z₀, fixedMeridianDisc C i z₁, hEmb _, hEmb _, ?_,
    fun w => C.ballEmb_mem_handleBoundary_iff i (z₀, w),
    fun w => C.ballEmb_mem_handleBoundary_iff i (z₁, w),
    fun θ => C.ballEmb_verticalTrace_eq i (z₀, θ),
    fun θ => C.ballEmb_verticalTrace_eq i (z₁, θ)⟩
  rw [Set.disjoint_left]
  rintro _ ⟨w₀, rfl⟩ ⟨w₁, h⟩
  exact hne (congrArg Prod.fst ((C.ballEmb_isEmbedding i).injective h)).symm

#print axioms balanced_kink_sign_counts
#print axioms balanced_kink_zero_framing
#print axioms SliceDiscCarvedHandle4D.exists_disjoint_discs_of_exact_trace

end Poincare4DModern.Core
