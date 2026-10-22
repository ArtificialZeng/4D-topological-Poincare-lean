import TubeCorrectionTarget

/-!
# CL-ACTUAL-FREE-FACE-LEVEL-ISOTOPY: frozen raw target L2/L3 (radial suspension)

The final raw consumer stays the unchanged `fullTubeCorrectionTarget`, which CHOOSES `S` existentially. This target
freezes the suspension leaf of the route.

From ORIGINAL data and an actual interior point `p` with `k(p) = 2`, it asks for the actual rounding `A`, with its
smooth normalized family and terminal formula, and ONE genuine `GeneralComparisonSuspension S` of `normalizedFamily A`.
- `S` keeps the original deep cut out of its active set and fixes it.
- Its literal endpoint `E = S.endpointHomeomorph` sends every actual cut free-face point
  `χ (freeFaceModel A p q)` to the SAME-chart radial point
  `χ (recombine (√(2ε+r²) • x) (√((2ε+r²)‖x‖² + 2ε) • y))`.
  This keeps the negative coordinate and the positive direction, and lands on the outgoing level
  `g = c + ε = c + b/4`.

No suspension, field, flow, radial law, matching or isotopy is an input.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualFreeFaceLevelIsotopy
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ActualJointGlobalRegularFamily NativeJointSuspension ActualTubeCorrection RelativeMarkedTrace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- **L2/L3, the actual radial suspension.** -/
def radialSuspensionTarget : Prop :=
  ∀ (F : JointFamily U g f₀ f₁ u v N)
    (_ : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (_ : c ∈ allCriticalValues F) (η : ℝ) (_ : 0 < η)
    (_ : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (_ : ∀ a : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x ≤ a})
    (_ : ∀ x : P, g (bottom (U : Set P) x) = f₀ x)
    (_ : ∀ x : U, g (top (U : Set P) x) = f₁ x)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (_ : F.interior.k p.val = 2),
  ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ η ∧ ∃ A : JointRoundings F c ρ,
    ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (normalizedFamily A) ∧
    (∀ x, normalizedFamily A (x,1) = g x - c - A.b/4) ∧
    ∃ S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200),
      (∀ x, g x ≤ c - A.b → x ∉ S.active) ∧
      (∀ x, g x ≤ c - A.b → S.endpointHomeomorph x = x ∧ S.endpointHomeomorph.symm x = x) ∧
      (∀ q ∈ cutFreeFace F c p,
        S.endpointHomeomorph ((A.DI p).χ (freeFaceModel A p q)) =
          (A.DI p).χ (recombine (F.interior.hk p.val)
            (Real.sqrt (2*(A.qI p).ε+(A.qI p).r^2) • (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))))
            (Real.sqrt ((2*(A.qI p).ε+(A.qI p).r^2)*‖(q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val)))‖^2 +
                2*(A.qI p).ε) •
              (q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val))))))

end Poincare4D.ActualFreeFaceLevelIsotopy

#print Poincare4D.ActualFreeFaceLevelIsotopy.radialSuspensionTarget
