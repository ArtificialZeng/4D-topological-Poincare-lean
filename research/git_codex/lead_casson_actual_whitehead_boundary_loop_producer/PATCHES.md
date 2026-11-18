# Overlay repairs

## Derived-neighborhood fundamental group inclusion

The pinned source failed in `DifferentialGeometry.Topology.PiecewiseLinear.derivedNeighborhoodFundamentalGroupInclusionEquiv_apply`, line 677 of `DerivedNeighborhoodRetraction.lean`. After `mapOfEq_apply`, Lean 4.35 requires an equality of `End` wrappers while the old proof supplies a heterogeneous equality on the underlying path quotients.

The overlay changes only the final proof step. `CategoryTheory.End.ext` reduces the goal to path-quotient equality and `Path.Homotopic.Quotient.cast_rfl_rfl` proves it. The statement and source imports are identical to the pin. [Failed build](build/runs/DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodRetraction/001.log) · [Successful rebuild](build/runs/DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodRetraction/002.json)

## Free homotopy injection

The pinned `DifferentialGeometry.Topology.circleToPath_homotopic_of_free` constructed three path quotient representatives directly at type `FundamentalGroup X x`. The overlay inserts `FundamentalGroup.fromPath` for the three representatives, applies `End.ext` to the commuting square and projects the final equality with `FundamentalGroup.toPath`. The statement and imports are identical to the pin. [Failed build](build/runs/DifferentialGeometry.Topology.LoopSpace.FreeHomotopyInjection/001.log) · [Successful rebuild](build/runs/DifferentialGeometry.Topology.LoopSpace.FreeHomotopyInjection/002.json)

## Singular cell

The pin failed in `FreeLoop.fundamentalGroupRepresentative`, `basedCircleFundamentalGroupClass`, `isConj_circleToPath_of_freeHomotopic`, and `loopRepresentativeAlong_pathToCircle` on the same path-quotient/fundamental-group distinction. The one bounded overlay repair used `fromPath` and `End.ext` there and adapted the basepoint conjugacy computation. It still fails at line 236 of `DifferentialGeometry.Topology.FreeLoop.conjugacyClass_eq_mk_loopRepresentativeAlong`. At the remaining associativity goal, `simp only [Path.Homotopic.Quotient.mk_trans]` makes no progress and reports a transparency-sensitive mismatch between the raw quotient and `Path.Homotopic.Quotient`. [Pinned failure](build/runs/DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SingularCell/001.log) · [Repair failure](build/runs/DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SingularCell/002.log)

## Covering lifts

The pinned `IsCoveringMap.injective_fundamentalGroup_map`, `fundamentalGroup_stabilizer_eq_range`, `monodromy_eq_iff_mem_range` and `fundamentalGroupMulAction_isPretransitive` used the previous representation of a fundamental-group element as a path quotient. The overlay wraps paths with `fromPath`, projects with `toPath`, and proves fundamental-group equalities via `End.ext`. The monodromy statement uses the existing projection `γ.toPath` at the argument that Lean 4.35 requires to be a path class. [Pinned failure](build/runs/DifferentialGeometry.Topology.PiecewiseLinear.CoveringLift/001.log) · [Successful rebuild](build/runs/DifferentialGeometry.Topology.PiecewiseLinear.CoveringLift/002.json)

### Explicitly authorized resumption of the singular-cell repair

Attempt 003 uses fully typed `Path.Homotopic.Quotient.mk` applications at the associativity goal. It composes `mk_trans` on the outer composition, the inner `mk_trans` under `congrArg`, and the reverse of `trans_assoc`. The theorem statement is identical to attempt 002. Lean 4.35 compiled the full module in 7.4 seconds at 3.06 GiB. [Successful resumption](build/runs/DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SingularCell/003.json)

## Loop powers

The resumed full build found a path-quotient representation error in `DifferentialGeometry.Topology.fromPath_loopPow` and `exists_homotopic_loopZPow_of_forall_exists_zpow`. The one authorized new repair uses the existing `FundamentalGroup.fromPath` wrapper at the successor step and projects the final equality with `FundamentalGroup.toPath`. Both theorem statements and all imports are identical to the pin. [Pinned failure](build/runs/DifferentialGeometry.Topology.FundamentalGroup.LoopPower/001.log) · [Successful repair](build/runs/DifferentialGeometry.Topology.FundamentalGroup.LoopPower/002.json)
