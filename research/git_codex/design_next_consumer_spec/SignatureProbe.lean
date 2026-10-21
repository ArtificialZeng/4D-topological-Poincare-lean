import ResidualQuotient
import ActualFilledCutBallBoundary

/-! Signature-only probe. The quantified Props below are targets, not proofs,
axioms, or supplied hypotheses for an output theorem. No mathematical source
in an author scope is edited. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualDepthDesign
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

#check (∀ {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (m : ℕ)
  (x : Poincare4D.CassonDesignRealization.ArbitraryFinite.CompactHandle m),
  Poincare4D.CassonDesignRealization.ArbitraryTree.cap sign k m x ∈ boundarySet n ↔
  x ∈ range (cofaceParam m))

#check (∀ {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (m : ℕ)
  (x : Poincare4D.CassonDesignRealization.ArbitraryFinite.CompactHandle m),
  Poincare4D.CassonDesignRealization.ArbitraryTree.cap sign k m x ∈ range (cofaceParam n) ↔
  x ∈ range (cofaceParam m))

#check (∀ (T : LevelTree) (d : ℕ) (_hd : 0 < d) (w : Vertex T d)
  (x : Poincare4D.CassonDesignRealization.ArbitraryFinite.CompactHandle (T.kinkCount d w)),
  Poincare4D.CassonDesignRealization.ArbitraryTree.nodeEmbedding T d w x ∈ boundarySet (rootN T) ↔
  x ∈ range (cofaceParam (T.kinkCount d w)))

#check (∀ (T : LevelTree) (x y : BoundarySphere (rootN T)),
  (Poincare4D.CassonDesignRealization.ArbitraryTree.actualRegions T).Related x.val y.val ↔
  (Poincare4D.ActualResidualQuotient.rootActualRegions T).Related x y)

#check (∀ T : LevelTree,
  ∃ J : (Poincare4D.ActualResidualQuotient.rootActualRegions T).Space ≃ₜ
    ((Poincare4D.CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap ''
      boundarySet (rootN T)),
  ∀ x : BoundarySphere (rootN T),
    (J ((Poincare4D.ActualResidualQuotient.rootActualRegions T).quotientMap x)).val =
      (Poincare4D.CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap x.val)

#check Poincare4D.ActualMultiChildFramed.cap_cofaceParam
#check Poincare4D.ActualMultiChildFramed.multiCoface_mem_boundary
#check Poincare4D.ActualMultiChildFramed.block_mem_boundary_iff
#check Poincare4D.ActualFilledCutBallBoundary.cell_mem_filledBoundary_iff
#check Poincare4D.ActualFilledCutBallBoundary.childPoint_mem_boundary_iff
#check Poincare4D.ActualFilledCutBallBoundary.homeomorph_mem_bidiskBoundary_iff
#check Poincare4D.CassonDesignRealization.ArbitraryFinite.filledBlock_child
#check Poincare4D.CassonDesignRealization.ArbitraryFinite.localChildCoordinates
#check Poincare4D.CassonDesignRealization.ArbitraryFinite.localPair

-- Consumer of the already proved root quotient comparison, after the missing trace bridge.
#check (∀ T : LevelTree,
  ∃ J : (Poincare4D.ActualResidualQuotient.rootStdRegions T).Space ≃ₜ
    ((Poincare4D.CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap ''
      boundarySet (rootN T)),
    (∀ b : Poincare4D.ActualResidualQuotient.TreeBranch T,
      (J ((Poincare4D.ActualResidualQuotient.rootStdRegions T).endPoint b)).val =
        (Poincare4D.CassonDesignRealization.ArbitraryTree.actualRegions T).endPoint b) ∧
    (∀ p : Poincare4D.FiniteKinkPorts.OuterTorus (rootN T),
      (J ((Poincare4D.ActualResidualQuotient.rootStdRegions T).quotientMap
        (Poincare4D.ActualMultiChildFramed.parentOuterN p))).val =
        (Poincare4D.CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap
          (Poincare4D.CassonDesignRealization.ArbitraryTree.rootOuter T p)))

