import WhiteheadSpanningDiskFlat

noncomputable section
set_option autoImplicit false
open Set
open Poincare4D.BingShrinking
open Poincare4D.BingShrinking.Whitehead

-- Exact committed interface: the ambient type and standard plane are unchanged.
example {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) {H : ℝ × ℝ → ℝ}
    (hH : Continuous H)
    (hsep : ∀ r ∈ Icc (-(1 / 8) : ℝ) (1 / 8), H (r, 0) ≠ H (r + 2 * Real.pi, 0)) :
    ∃ φ : Poincare4D.BingShrinking.E4 → (Real.Angle × (ℝ × ℂ)),
      Topology.IsOpenEmbedding φ ∧
      φ '' (plane ∩ Metric.closedBall (0 : Poincare4D.BingShrinking.E4) 1) =
        heightLift H '' truncDisk R :=
  isFlatTwoCell_heightLift_truncDisk hR0 hR hH hsep

example {R W : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) (hW : 0 < W) (L : ℝ) :
    IsFlatTwoCell (boxLift W L '' truncDisk R) :=
  isFlatTwoCell_boxLift hR0 hR hW L

#print axioms Poincare4D.BingShrinking.Whitehead.isFlatTwoCell_heightLift_truncDisk
#print axioms Poincare4D.BingShrinking.Whitehead.isFlatTwoCell_boxLift
#print axioms Poincare4D.BingShrinking.Whitehead.flatChart_image_planeDisk
#print axioms Poincare4D.BingShrinking.Whitehead.exists_clasp_margin
