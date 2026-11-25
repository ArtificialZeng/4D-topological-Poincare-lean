import A9GCoreDisjoint
import A9GComplementConn
import A9GCrossingsAndBase
import A9GGeneralGeometryR2
import A9ZInhabitantsR2
import Lean

/-!
Comprehensive audit probe for LEAD-R18-D (`A9G*`):
1. Imports all 4 scope modules together with `A9ZInhabitantsR2`.
2. Checks exact frozen type of `generalCollarGeometryR2` (T1) derived from `unaryCollarGeometryR2`.
3. Prints axioms of T1, T2, and all 4 graded clauses (a)–(d).
4. Walks every constant defined in all 4 `A9G*` modules checking:
   - no `_unsafe_rec`,
   - no `isUnsafe`,
   - no `implemented_by`,
   - no `sorryAx`, and only `{propext, Classical.choice, Quot.sound}` in the axiom closure.
-/

set_option autoImplicit false

-- Exact type match check for T1
noncomputable example :
    ∀ {Q : Poincare4D.FiniteBranchingPlumbingTower.LevelTree}
      (S : Poincare4D.PlacementContractR3.SmoothStage Q 2)
      (_hSeam : Poincare4D.A9Y.SeamRead S)
      (_a₀ : Poincare4D.FiniteBranchingPlumbingTower.PortIndex Q 1)
      (C : Poincare4D.Thm51Rows34.R2.OrientedCharts Poincare4D.A9Y.FourSpace
        (Poincare4D.PlacementContractR3.Handle Q)),
      Poincare4D.Thm51Rows34.R2.RootChartsCompatible S C →
      (∀ x : Poincare4D.PlacementContractR3.Stage Q 2,
        x ∉ Poincare4D.PlacementContractR3.physicalBoundary Q 2 → x.val ∈ C.regular) →
      Poincare4D.A9X.Row3GeometryR32 Q S Poincare4D.A9Y.joinSupportR2 :=
  @Poincare4D.A9G.generalCollarGeometryR2

-- Exact type checks for all 4 graded clauses and T2
#check @Poincare4D.A9G.collarCore_disjoint
#check @Poincare4D.A9G.joinedTorus_disjoint_collarCore
#check @Poincare4D.A9G.collarCore_normalCrossings_general
#check @Poincare4D.A9G.collarCore_based
#check @Poincare4D.A9G.generalCollarGeometryR2
#check @Poincare4D.A9G.anyTreeGeometryR2
#check @Poincare4D.A9G.multiPortGeometryR2

#print axioms Poincare4D.A9G.collarCore_disjoint
#print axioms Poincare4D.A9G.joinedTorus_disjoint_collarCore
#print axioms Poincare4D.A9G.collarCore_normalCrossings_general
#print axioms Poincare4D.A9G.collarCore_based
#print axioms Poincare4D.A9G.complement_joined
#print axioms Poincare4D.A9G.generalCollarGeometryR2
#print axioms Poincare4D.A9G.anyTreeGeometryR2
#print axioms Poincare4D.A9G.multiPortGeometryR2
#print axioms Poincare4D.A9G.multiPortA_ne_multiPortB
#print axioms Poincare4D.A9G.multiPortA_sign
#print axioms Poincare4D.A9G.multiPortB_sign
#print axioms Poincare4D.A9G.multiPortA_childCount
#print axioms Poincare4D.A9G.multiPortB_childCount
#print axioms Poincare4D.A9G.multiPortC_childCount

open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  let mods : List Name := [`A9GCoreDisjoint, `A9GComplementConn, `A9GCrossingsAndBase, `A9GGeneralGeometryR2]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut totalConsts : Nat := 0
  let mut bad : List String := []
  for m in mods do
    let some idx := env.getModuleIdx? m
      | throwError s!"module not found: {m}"
    let mdata := env.header.moduleData[idx.toNat]!
    for cname in mdata.constNames do
      totalConsts := totalConsts + 1
      let s := cname.toString
      if s.endsWith "_unsafe_rec" then
        bad := bad ++ [s!"_unsafe_rec: {s}"]
      if let some cinfo := env.find? cname then
        if cinfo.isUnsafe then
          bad := bad ++ [s!"isUnsafe: {s}"]
        if (Lean.Compiler.getImplementedBy? env cname).isSome then
          bad := bad ++ [s!"implemented_by: {s}"]
      let axs ← Lean.collectAxioms cname
      for ax in axs do
        if !(allowed.contains ax) then
          bad := bad ++ [s!"bad axiom {ax} in {s}"]
  -- Also verify defEq between T1 type and unaryCollarGeometryR2 type with 3 binders stripped
  let some uInfo := env.find? `Poincare4D.A9Y.unaryCollarGeometryR2
    | throwError "unaryCollarGeometryR2 not found"
  let some gInfo := env.find? `Poincare4D.A9G.generalCollarGeometryR2
    | throwError "generalCollarGeometryR2 not found"
  let okType ← forallTelescope uInfo.type fun uArgs uBody => do
    -- uArgs = #[Q, S, hSeam, a₀, hport, k₀, hk, C, hC, hcover]
    let stripped := #[uArgs[0]!, uArgs[1]!, uArgs[2]!, uArgs[3]!, uArgs[7]!, uArgs[8]!, uArgs[9]!]
    let expectedTy ← mkForallFVars stripped uBody
    isDefEq gInfo.type expectedTy
  if !okType then
    bad := bad ++ ["T1 type is NOT defEq to unaryCollarGeometryR2 with hport/k₀/hk removed!"]
  IO.println s!"AUDIT SUMMARY: checked {totalConsts} constants across {mods.length} modules; T1_type_exact={okType}; violations={bad.length}"
  for b in bad do
    IO.println s!"VIOLATION: {b}"
  if !bad.isEmpty then
    throwError "AUDIT FAILED"
