# Preserved compiler recursion implementations

The exact accepted old native umbrella produces 18,432 owned declarations. Sixteen old generated names have `partial=true`, `unsafe=false`, `implemented_by=null`. Each is an `_unsafe_rec` compiler implementation of an existing recursive definition. Their complete type/value/levels and flags/axioms are compared across old baseline, fresh and native loads. This is a historical implementation inventory, not permission for any new partial declaration.

The separate `old-recursion-parents/verification.json` query reads every corresponding logical parent. All sixteen parents have unsafe=false, partial=false and implemented_by=null, and no parent value references any generated `_unsafe_rec`. Their actual logical values use the safe kernel recursors/wrappers listed below; every parent's exact full raw value is retained. The initial FinitePinchedNullity.collapse case uses Nat.brecOn with its safe `_f` helper, whereas its generated `_unsafe_rec` is self-recursive. Its ordinary source is Poincare4D/FiniteIntervalCollapse.lean:81.

| Old generated implementation | Actual original module owner | Logical parent recursion |
|---|---|---|
| `Poincare4D.CassonDesignRealization.ArbitraryTree.Windows.collapse._unsafe_rec` | `Poincare4D.Freedman.Casson.TreeRealization.FiniteCorrectedWindows` | `Nat.brecOn` |
| `Poincare4D.CassonDesignRealization.ArbitraryTree.Windows.piece._unsafe_rec` | `Poincare4D.Freedman.Casson.TreeRealization.FiniteCorrectedWindows` | `Nat.brecOn` |
| `Poincare4D.CassonDesignRealization.ArbitraryTree.nodeEmbedding._unsafe_rec` | `Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions` | `Nat.brecOn` |
| `Poincare4D.CassonGeometricControl.firstChildPath._unsafe_rec` | `Poincare4D.Freedman.Casson.TreeRealization.ActualTreeEnds` | `Nat.brecOn` |
| `Poincare4D.FiniteActualTower.Boundary.physicalBoundary._unsafe_rec` | `Poincare4D.FiniteTowerBoundary` | `Nat.brecOn` |
| `Poincare4D.FiniteActualTower.Linear.presentation._unsafe_rec` | `Poincare4D.FiniteActualPlumbingTower` | `Nat.brecOn` |
| `Poincare4D.FiniteBranchingPlumbingTower.physicalBoundary._unsafe_rec` | `Poincare4D.BranchingBoundary` | `Nat.brecOn` |
| `Poincare4D.FiniteBranchingPlumbingTower.presentation._unsafe_rec` | `Poincare4D.BranchingTower` | `Nat.brecOn` |
| `Poincare4D.FiniteKinkCoreTower.stage._unsafe_rec` | `Poincare4D.FiniteKinkCoreTower` | `Nat.brecOn` |
| `Poincare4D.FiniteKinkFundamentalGroup.freeGroupEquivPinched._unsafe_rec` | `Poincare4D.FinitePinchedRecursion` | `Nat.brecOn` |
| `Poincare4D.FiniteKinkFundamentalGroup.pinchedBasedLoop._unsafe_rec` | `Poincare4D.FinitePinchedGenerators` | `Nat.brecOn` |
| `Poincare4D.FinitePinchedNullity.collapse._unsafe_rec` | `Poincare4D.FiniteIntervalCollapse` | `Nat.brecOn` |
| `PunctureSmoothing.Microbundle.composeBase._unsafe_rec` | `Poincare4D.Freedman.Smoothing.Microbundle.LocallyFiniteLiftComposition` | `List.brecOn` |
| `PunctureSmoothing.Microbundle.composeRepresentatives._unsafe_rec` | `Poincare4D.Freedman.Smoothing.Microbundle.LocallyFiniteLiftComposition` | `List.brecOn` |
| `_private.Poincare4D.AlternatingShrinking.0.Poincare4D.AlternatingShrinking.stages._unsafe_rec` | `Poincare4D.AlternatingShrinking` | `Nat.brecOn` |
| `_private.Poincare4D.RelativeSphereShrinking.0.Poincare4D.RelativeSphereShrinking.stages._unsafe_rec` | `Poincare4D.RelativeSphereShrinking` | `Nat.brecOn` |

Only the implementation helpers carry the historical partial marker. All project-owned axiom dependencies remain within propext/Classical.choice/Quot.sound; every newly owned declaration must additionally pass the strict no-own-axiom/no-unsafe/no-partial/no-implemented_by test. No old proof or compiler artifact was changed to suppress this inventory.

The first expanded safety query stopped at the first old helper, after the ten complete-source compiles had succeeded. Its evidence is preserved. An additional sorted-import-only baseline query changed generated owner selection; it was rejected, preserved in old-initial-sorted-imports/, and replaced with the exact accepted old umbrella import order. No whole proof source was recompiled for either metadata correction.
