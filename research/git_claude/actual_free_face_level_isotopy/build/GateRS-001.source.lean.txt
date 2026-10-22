import RadialSuspension
import Lean

/-! Strict all-owned gate for CL-ACTUAL-FREE-FACE-LEVEL-ISOTOPY L2/L3 (contract `7028a9838`, frozen target `ee878456a`).
It audits ALL declarations, including private and generated ones, in the owned modules. It THROWS on a nonstandard
axiom dependency, an owned axiom, or an unsafe/partial/implementedBy declaration.

The final examples are expanded raw consumers. The ORIGINAL-data consumer starts from the actual joint family and an
ACTUAL index-two interior point. It produces the actual rounding `A` and ONE genuine suspension `S` of
`normalizedFamily A` that fixes the deep cut. Its literal endpoint carries EVERY cut free-face point to the
SAME-chart radial point with the same negative coordinate and positive direction. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`RadialSuspension, `RadialSuspensionTarget]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom declaration: {n}"
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

#check @Poincare4D.ActualFreeFaceLevelIsotopy.radialSuspensionTarget_holds
#print axioms Poincare4D.ActualFreeFaceLevelIsotopy.radialSuspensionTarget_holds
#print axioms Poincare4D.ActualFreeFaceLevelIsotopy.radial_trajectory
#print axioms Poincare4D.ActualFreeFaceLevelIsotopy.radial_suspension_endpoint
#print axioms Poincare4D.ActualFreeFaceLevelIsotopy.integralCurve_eq_flow_on_Icc
#print axioms Poincare4D.ActualFreeFaceLevelIsotopy.normalizedFamily_chart_formula

open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D Poincare4D.ProperCobordism Poincare4D.NativeComparisonTransport Poincare4D.CountableMorseSupplier
open Poincare4D.ProperJointHandles Poincare4D.AllStrataCommonCut Poincare4D.ActualJointRoundingContract
open Poincare4D.HCAllStrataCriticalValueContract Poincare4D.ActualJointGlobalRegularFamily
open Poincare4D.NativeJointSuspension Poincare4D.RelativeMarkedTrace Poincare4D.ActualTubeCorrection
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment
open Poincare4D.ActualFreeFaceLevelIsotopy

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! Expanded raw consumers. -/
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} :
    radialSuspensionTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) :=
  radialSuspensionTarget_holds

/-- From ORIGINAL joint data at an ACTUAL index-two point: one genuine suspension of the actual normalized family,
deep-fixing, whose literal endpoint keeps the negative coordinate and the positive direction of every cut free-face
point and lands at positive radius squared `‖u‖² + 2ε`. -/
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (hc : c ∈ allCriticalValues F) (η : ℝ) (hη : 0 < η)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ a : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x ≤ a})
    (hbottom : ∀ x : P, g (bottom (U : Set P) x) = f₀ x) (htop : ∀ x : U, g (top (U : Set P) x) = f₁ x)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (hk2 : F.interior.k p.val = 2) :
    ∃ (ρ : ℝ) (A : JointRoundings F c ρ) (S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200)),
      ρ ≤ η ∧
      (∀ x, g x ≤ c - A.b → S.endpointHomeomorph x = x) ∧
      ∀ q ∈ cutFreeFace F c p,
        S.endpointHomeomorph ((A.DI p).χ (freeFaceModel A p q)) =
          (A.DI p).χ (recombine (F.interior.hk p.val)
            (Real.sqrt (2*(A.qI p).ε+(A.qI p).r^2) • (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))))
            (Real.sqrt ((2*(A.qI p).ε+(A.qI p).r^2)*‖(q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val)))‖^2 +
                2*(A.qI p).ε) •
              (q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val))))) := by
  obtain ⟨ρ, -, hρη, A, -, -, S, -, hfix, hend⟩ :=
    radialSuspensionTarget_holds F hends c hc η hη hg hsub hbottom htop p hk2
  exact ⟨ρ, A, S, hρη, fun x hx => (hfix x hx).1, hend⟩
