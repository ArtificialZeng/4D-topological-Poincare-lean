import OriginalResidualWhiskerTarget

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped Classical
namespace Poincare4D.ActualOriginalResidualWhiskerLabels
open DifferentialGeometry.Topology (CellBoundary)
open ActualCapCoordHemisphereIdentification (disk lowerHomeomorph upperHomeomorph)

/-- The actual sphere latitude and its affine-height path between the two
retained hemisphere inverse points at the cut. -/
def residualMeridianLatitudeTarget : Prop :=
∀ α : Circle, ∃ lat : Icc (-1 : ℝ) 1 → CellBoundary 3,
    Continuous lat ∧
    (∀ h : Icc (-1 : ℝ) 1,
      CompressionSphere.sh (lat h) = h.val ∧
      CompressionSphere.sxy (lat h) = Real.sqrt (1-h.val^2) • (α : ℂ)) ∧
    ∀ κ : ℝ, 0 < κ → κ < 1/4 →
      let r := 1-κ/2
      let hstar := Real.sqrt (1-((Real.sqrt 3/2)*r)^2)
      ∃ (_hLow : 1/2 < hstar) (_hHigh : hstar < 1) (z : disk),
        z.val = r • (α : ℂ) ∧
        lat ⟨-hstar, by constructor <;> linarith⟩ = (lowerHomeomorph.symm z).val ∧
        lat ⟨hstar, by constructor <;> linarith⟩ = (upperHomeomorph.symm z).val ∧
        ∃ P : Path (lowerHomeomorph.symm z).val (upperHomeomorph.symm z).val,
          ∀ t : unitInterval,
            let h := (1-(t:ℝ))*(-hstar)+(t:ℝ)*hstar
            ∃ hh : h ∈ Icc (-1 : ℝ) 1,
              P t = lat ⟨h,hh⟩ ∧
              CompressionSphere.sh (P t) = h ∧
              CompressionSphere.sxy (P t) = Real.sqrt (1-h^2) • (α : ℂ)

#print axioms residualMeridianLatitudeTarget
end Poincare4D.ActualOriginalResidualWhiskerLabels
