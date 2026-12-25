import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.Logarithm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Basic.Real.Basic
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.PiNat
import Lean

/-!
Compatibility layer for the 4.36.0 port.

Mathlib #45063 replaced `irreducible_def` by `@[no_expose] def`. That only protects files that use the module
system, so in this project's ordinary files `Real.add`, `fderiv`, `nhds`, … became unfoldable, which causes
elaboration time-outs. This restores the 4.35.0 behaviour. Reducibility hints only affect elaboration; the kernel
ignores them, and no axiom or definition is added here.
-/

/-! Names for the `ContDiff` versions of the renamed `ContDiffAt` lemmas. -/
alias ContDiff.hasStrictFDerivAt_fderiv := ContDiff.hasStrictFDerivAt
alias ContDiff.hasStrictDerivAt_deriv := ContDiff.hasStrictDerivAt

/-- `Topology.IsInducing.subtypeVal` for a subtype given by a predicate rather than by a set. -/
theorem Topology.IsInducing.subtypeVal' {X : Type*} [TopologicalSpace X] {p : X → Prop} :
    Topology.IsInducing (Subtype.val : Subtype p → X) := ⟨rfl⟩

open Lean Elab Command in
set_option allowUnsafeReducibility true in
run_cmd do
  let env ← getEnv
  let targets : List (Name × Name) := [
    (`Mathlib.Algebra.BigOperators.Finprod, `finsum),
    (`Mathlib.Algebra.BigOperators.Finprod, `finprod),
    (`Mathlib.Analysis.Asymptotics.Defs, `IsBigOWith),
    (`Mathlib.Analysis.Asymptotics.Defs, `IsBigO),
    (`Mathlib.Analysis.Asymptotics.Defs, `IsLittleO),
    (`Mathlib.Analysis.Calculus.FDeriv.Defs, `fderivWithin),
    (`Mathlib.Analysis.Calculus.FDeriv.Defs, `fderiv),
    (`Mathlib.Analysis.Calculus.FDeriv.Symmetric, `minSmoothness),
    (`Mathlib.Analysis.Calculus.TangentCone.Defs, `tangentConeAt),
    (`Mathlib.Analysis.Complex.Exponential, `exp),
    (`Mathlib.Analysis.InnerProductSpace.Orientation, `volumeForm),
    (`Mathlib.Analysis.InnerProductSpace.PiL2, `stdOrthonormalBasis),
    (`Mathlib.Analysis.InnerProductSpace.PiL2, `DirectSum.IsInternal.sigmaOrthonormalBasisIndexEquiv),
    (`Mathlib.Analysis.InnerProductSpace.PiL2, `DirectSum.IsInternal.subordinateOrthonormalBasis),
    (`Mathlib.Analysis.InnerProductSpace.PiL2, `DirectSum.IsInternal.subordinateOrthonormalBasisIndex),
    (`Mathlib.Analysis.InnerProductSpace.Spectrum, `eigenvalues),
    (`Mathlib.Analysis.InnerProductSpace.Spectrum, `eigenvectorBasis),
    (`Mathlib.Analysis.InnerProductSpace.TwoDim, `areaForm),
    (`Mathlib.Analysis.InnerProductSpace.TwoDim, `rightAngleRotationAux₁),
    (`Mathlib.Analysis.InnerProductSpace.TwoDim, `rightAngleRotation),
    (`Mathlib.Analysis.Normed.Algebra.Exponential, `exp),
    (`Mathlib.Analysis.Normed.Algebra.Logarithm, `log),
    (`Mathlib.Analysis.Normed.Module.FiniteDimension, `lipschitzExtensionConstant),
    (`Mathlib.Analysis.Normed.Operator.Banach, `nonlinearRightInverseOfSurjective),
    (`Mathlib.Basic.Real.Basic, `zero),
    (`Mathlib.Basic.Real.Basic, `one),
    (`Mathlib.Basic.Real.Basic, `add),
    (`Mathlib.Basic.Real.Basic, `neg),
    (`Mathlib.Basic.Real.Basic, `mul),
    (`Mathlib.Basic.Real.Basic, `inv'),
    (`Mathlib.Basic.Real.Basic, `lt),
    (`Mathlib.Basic.Real.Basic, `le),
    (`Mathlib.Basic.Real.Basic, `sup),
    (`Mathlib.Basic.Real.Basic, `inf),
    (`Mathlib.Geometry.Manifold.Instances.Icc, `oneTangentSpaceIcc),
    (`Mathlib.Geometry.Manifold.Riemannian.PathELength, `pathELength),
    (`Mathlib.Geometry.Manifold.Riemannian.PathELength, `riemannianEDist),
    (`Mathlib.GroupTheory.FreeGroup.IsFreeGroup, `mulEquiv),
    (`Mathlib.LinearAlgebra.Determinant, `detAux),
    (`Mathlib.LinearAlgebra.Determinant, `det),
    (`Mathlib.LinearAlgebra.Dimension.Basic, `Module.rank),
    (`Mathlib.LinearAlgebra.Finsupp.LinearCombination, `Span.repr),
    (`Mathlib.MeasureTheory.Integral.Bochner.Basic, `integral),
    (`Mathlib.MeasureTheory.Integral.Bochner.L1, `integral),
    (`Mathlib.MeasureTheory.Integral.Lebesgue.Basic, `lintegral),
    (`Mathlib.MeasureTheory.Measure.Map, `map),
    (`Mathlib.MeasureTheory.Measure.MeasureSpaceDef, `toMeasurable),
    (`Mathlib.MeasureTheory.Measure.Prod, `prod),
    (`Mathlib.Topology.Algebra.InfiniteSum.Defs, `tprod),
    (`Mathlib.Topology.Defs.Filter, `nhds),
    (`Mathlib.Topology.FiberBundle.Constructions, `pullbackTopology),
    (`Mathlib.Topology.MetricSpace.HausdorffDistance, `hausdorffEDist),
    (`Mathlib.Topology.MetricSpace.PiNat, `firstDiff)]
  for (mod, short) in targets do
    let some i := env.getModuleIdx? mod | throwError "no module {mod}"
    let mut found := false
    for c in env.header.moduleData[i]!.constNames do
      let u := (privateToUserName? c).getD c
      if u == short || short.isSuffixOf u then
        if let some (.defnInfo _) := env.find? c then
          liftCoreM <| setReducibilityStatus c .irreducible
          found := true
    unless found do
      if mod ∈ [`Mathlib.Basic.Real.Basic, `Mathlib.Analysis.Calculus.FDeriv.Defs,
          `Mathlib.LinearAlgebra.Determinant, `Mathlib.Topology.Defs.Filter] then
        throwError "not found: {mod} {short}"
