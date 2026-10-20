import AmbientCollarEmbedding

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.CollarPairAmbientGluing

variable {W : Type*} [TopologicalSpace W] {A C B : Set W}

/-- The same literal signed ambient collar preserves two independently specified
markers and stays in one common ambient control set. All gluing data are exactly
those in `D`; the conclusion does not provide a missing one-sided collar. -/
theorem exists_ambient_collar_two_markers (D : ClosedCollarPair A C B)
    (O Ebottom Etop : Set W)
    (hAO : ∀ q, (D.left q : W) ∈ O) (hCO : ∀ q, (D.right q : W) ∈ O)
    (hAbottom : ∀ q, (D.left q : W) ∈ Ebottom ↔ (q.1 : W) ∈ Ebottom)
    (hCbottom : ∀ q, (D.right q : W) ∈ Ebottom ↔ (q.1 : W) ∈ Ebottom)
    (hAtop : ∀ q, (D.left q : W) ∈ Etop ↔ (q.1 : W) ∈ Etop)
    (hCtop : ∀ q, (D.right q : W) ∈ Etop ↔ (q.1 : W) ∈ Etop) :
    ∃ c : C(B × SignedTime, W),
      IsOpenEmbedding c ∧
      (∀ b, c (b, signedZero) = (b : W)) ∧
      (∀ q, c q ∈ B ↔ (q.2 : ℝ) = 0) ∧
      range c = range (leftMap D) ∪ range (rightMap D) ∧
      range c ⊆ O ∧
      (∀ q, c q ∈ Ebottom ↔ (q.1 : W) ∈ Ebottom) ∧
      (∀ q, c q ∈ Etop ↔ (q.1 : W) ∈ Etop) := by
  exact ⟨gluedCollar D, isOpenEmbedding_gluedCollar D, gluedCollar_zero D,
    gluedCollar_boundary_iff D, range_gluedCollar D,
    range_gluedCollar_subset D O hAO hCO,
    gluedCollar_marker D Ebottom hAbottom hCbottom,
    gluedCollar_marker D Etop hAtop hCtop⟩

end Poincare4D.CollarPairAmbientGluing
