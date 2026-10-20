import OriginalComplementHomeomorph
import ActualFullLevelSmoothFactor

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCriticalSmoothComplementTransport
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalBeltBarrier ActualCriticalSafeSlab
open ActualRadialExteriorPatch ActualCriticalComplementInverse ActualSmoothMorseNormalProducts
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open ActualRegularMiddleLevelSmooth
open CountableMorseSupplier

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {c ρ : ℝ}
  (Dq : MorseChart 5 2 two_le_five c fiveModel g) (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)

/-- The literal open complement in the original FULL endpoint level. Its
smooth structure will be inherited from that level's actual canonical atlas. -/
def levelComplementOpen (d : ℝ) : Opens (FullLevel U g d) :=
  ⟨{x | x.val∉closedChartBall Dq (barrierRadius Dq ρ)},
    ((closedChartBall_closed Dq (barrierRadius_lt_chart_radii Dq hρ hρr).1.le).isOpen_compl.preimage
      continuous_subtype_val)⟩

/-- Only reassociation of the two literal subtype conditions; no change of
the original point, level, excluded ball or topology. -/
def ambientComplementHomeomorph (d : ℝ) :
    originalLevelComplement Dq ρ d ≃ₜ levelComplementOpen Dq hρ hρr d where
  toFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  invFun x := ⟨x.val.val,⟨x.val.property,x.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
@[simp] theorem ambientComplementHomeomorph_apply_val (d : ℝ)
    (x : originalLevelComplement Dq ρ d) :
    (ambientComplementHomeomorph Dq hρ hρr d x).val.val=x.val := rfl

variable {Dq} {f₀ : P→ℝ} {f₁ : U→ℝ}
  {F : ActualRadialExteriorField Dq (safeSlab Dq ρ) (matchingAnnulus Dq ρ)}
  (Φ : ActualRadialExteriorFlow F) (D₀ : OriginalMorseData U g f₀ f₁)

/-- The already-proved positive/negative-time homeomorphism, transported to the open subsets
of the SAME original full endpoint levels. -/
def canonicalComplementHomeomorph :
    levelComplementOpen Dq hρ hρr (c-handleHeight Dq) ≃ₜ
      levelComplementOpen Dq hρ hρr (c+handleHeight Dq/2) :=
  (ambientComplementHomeomorph Dq hρ hρr (c-handleHeight Dq)).symm.trans
    ((protectedComplementHomeomorph Φ D₀ hρ hρr).trans
      (ambientComplementHomeomorph Dq hρ hρr (c+handleHeight Dq/2)))

@[simp] theorem canonicalComplementHomeomorph_apply_val
    (x : levelComplementOpen Dq hρ hρr (c-handleHeight Dq)) :
    (canonicalComplementHomeomorph hρ hρr Φ D₀ x).val.val=
      Φ.flow x.val.val ((c+handleHeight Dq/2)-(c-handleHeight Dq)) := rfl

@[simp] theorem canonicalComplementHomeomorph_symm_apply_val
    (x : levelComplementOpen Dq hρ hρr (c+handleHeight Dq/2)) :
    ((canonicalComplementHomeomorph hρ hρr Φ D₀).symm x).val.val=
      Φ.flow x.val.val (-((c+handleHeight Dq/2)-(c-handleHeight Dq))) := rfl

end Poincare4D.ActualCriticalSmoothComplementTransport
