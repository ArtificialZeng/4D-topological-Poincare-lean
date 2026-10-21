# Original finite-address subtree ambient producer

Use the existing `FiniteBranchingPlumbingTower.LevelTree`, `Vertex T d`, and original `CassonDesignRealization.ArbitraryTree.{RootHandle,NodeHandle,nodeEmbedding,region,rootOuter}` from `ActualTreeRegions`. No replacement tree/address/carrier is introduced. The original `nodeEmbedding` recursion is literally parent `nodeEmbedding` composed with original `cap (T.sign d parent) port (T.kinkCount (d+1) v)`.

Precise target:

```lean
extendSubtree (T : LevelTree) (d : ℕ) (v : Vertex T d)
  (h : NodeHandle T d v ≃ₜ NodeHandle T d v)
  (hh : ActualCapRelativeExtension.FixesOuter h) :
  RootHandle T ≃ₜ RootHandle T
```

Prove for every point of the whole original node handle:

```lean
extendSubtree T d v h hh (nodeEmbedding T d v x) =
  nodeEmbedding T d v (h x)
∀ x ∉ region T d v, extendSubtree T d v h hh x = x
∀ a, extendSubtree T d v h hh (rootOuter T a) = rootOuter T a
(extendSubtree T d v h hh).symm =
  extendSubtree T d v h.symm (fixesOuter_symm h hh)
```

At the original root address `d=0, v=rootVertex T`, the actual constructed map must equal h. Lift the given h up the original parent chain using frozen single-cap `extendCap` (commit `7b91b99448632907241bfd272ba0c14aa4e9a8bb`); its full-parent-outer law supplies the next relative proof, with no new input. This one-address consumer requires single-cap lifting, not simultaneous family assembly. The family package may supply composition support; any actual import/call will be reported honestly.

Use the existing original node embedding injectivity and actual region nesting/disjointness for support and incomparable whole-subtree formulas. Any ancestry notation must be only iterated original `CassonGeometricControl.parent T` on the existing original `Vertex`; do not invent another tree. Full relative composition/uniqueness are useful only once the actual root producer and its support are proved.

No omitted real/interior coordinate, boundary-only projection, redefined stage, presumed desired extension, all-depth conjugacy, shrinking or six-stage/CH claim. Only this new exclusive scope is writable. Old sources, frozen family, Claude/DS/native stay read-only. Official435 new-source build, one all-owned/std3/safety gate, bounded semantics check. Root owns Git.
