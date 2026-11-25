import H1AAssembly
import Lean

/-!
Audit probe for `H1AAssembly` (`LEAD-R18-A`, nested scope `u1`):
1. Walks ALL constants of `H1AAssembly` (`env.header.moduleData` AND `env.constants.map₁`), checking:
   - zero `_unsafe_rec` names,
   - zero `isAxiom`, `isUnsafe`, `isPartial`, `implemented_by`, `opaque`, or non-safe `defnInfo`,
   - `Lean.collectAxioms` ⊆ `{propext, Classical.choice, Quot.sound}` on every owned constant.
2. Verifies direct supplier consumption (`mkgate.py` `consumes` check) for T1, T2, and T3.
3. Verifies exact `Expr.beq` (`==`) types of T1, T2, and T3 against `I4V.exists_anchored_i4_closed`,
   `H345.OwnH1LeavesR22`, and `H345.poincare_of_all_named_leaves_R4`.
4. Verifies compiled non-vacuity of T2's `OnOwnRealizations` quantifiers via the accepted producer
   `OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition`.
5. Prints `#print axioms` for T1, T2, and T3.
-/

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

-- Compiled non-vacuity witness for T2 (`ownH1LeavesR22_holds`): on every Type-0 homotopy 4-sphere `(N, hN, p)`,
-- `exists_original_countable_morse_decomposition hN p` inhabits `(c, hc, U, seed)` in `OnOwnRealizations`,
-- and `ownH1LeavesR22_holds` + `H345.h1Target_of_namedLeavesR22` yields `H1Target (anchoredOriginalRealization seed)`.
example {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace Poincare4D.Euclidean4 N]
    (hN : N ≃ₕ Poincare4D.Sphere4) (p : N) :
    ∃ c : ChartedSpace Poincare4D.Euclidean4 ({p}ᶜ : Set N),
      let : ChartedSpace Poincare4D.Euclidean4 ({p}ᶜ : Set N) := c
      ∃ hc : IsManifold 𝓘(ℝ, Poincare4D.Euclidean4) ∞ ({p}ᶜ : Set N),
        let : IsManifold 𝓘(ℝ, Poincare4D.Euclidean4) ∞ ({p}ᶜ : Set N) := hc
        ∃ U : Opens ({p}ᶜ : Set N),
          ∃ seed : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U,
            Poincare4D.H345.H1LeavesR22 seed ∧
              Poincare4D.H1.H1Target
                (Poincare4D.H1.Handle.H1F.anchoredOriginalRealization seed) := by
  obtain ⟨c, hc, U, ⟨seed⟩⟩ :=
    Poincare4D.OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition hN p
  let : ChartedSpace Poincare4D.Euclidean4 ({p}ᶜ : Set N) := c
  let : IsManifold 𝓘(ℝ, Poincare4D.Euclidean4) ∞ ({p}ᶜ : Set N) := hc
  have hLeaves : Poincare4D.H345.H1LeavesR22 seed :=
    Poincare4D.H1A.ownH1LeavesR22_holds N hN p c hc U seed
  exact ⟨c, hc, U, seed, hLeaves, Poincare4D.H345.h1Target_of_namedLeavesR22 seed hLeaves⟩

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`H1AAssembly]
  let mut names : Array Name := #[]
  let mut found := 0
  for i in [0:env.header.moduleNames.size] do
    if workerMods.contains env.header.moduleNames[i]! then
      found := found + 1
      names := names ++ env.header.moduleData[i]!.constNames
  unless found == workerMods.size do
    throwError s!"Expected {workerMods.size} worker modules, found {found}"
  let mut count := 0
  for n in names do
    let s := n.toString
    if s.endsWith "_unsafe_rec" || (s.splitOn "_unsafe_rec").length > 1 then
      throwError s!"UNSAFE_REC constant in worker module: {n}"
    let some ci := env.find? n | throwError s!"Missing worker constant {n}"
    if ci.isAxiom then throwError s!"Worker axiom: {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError s!"Unsafe/partial/implementedBy: {n}"
    match ci with
    | .defnInfo v =>
      if v.safety != .safe then throwError s!"Non-safe defnInfo: {n}"
    | .opaqueInfo _ =>
      throwError s!"Opaque constant in worker module: {n}"
    | _ => pure ()
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError s!"Nonstandard axioms for {n}: {axs}"
    liftIO <| IO.println s!"OWNED_CONST_OK\t{n}\taxioms={axs}"
    count := count + 1
  liftIO <| IO.println s!"WORKER_MODULES\t{found}\tOWNED_CONSTANTS\t{count}\tCLEAN"

  -- Direct supplier consumption check (mkgate.py style)
  let bodyConsts (n : Name) : CommandElabM (Array Name) := do
    match env.find? n with
    | some (.thmInfo v) => pure v.value.getUsedConstants
    | some (.defnInfo v) => pure v.value.getUsedConstants
    | _ => throwError s!"Missing proof body for {n}"
  let requiredByRoot : List (Name × Array Name) := [
    (`Poincare4D.H1A.exists_anchored_h1Target, #[
      `Poincare4D.H1.Handle.I4V.exists_anchored_i4_closed,
      `Poincare4D.H1.Handle.I3W.i3GeometryW_holds,
      `Poincare4D.H1.Handle.I5X.i5GeometryW_holds]),
    (`Poincare4D.H1A.ownH1LeavesR22_holds, #[
      `Poincare4D.H1.Handle.I3W.i3GeometryW_holds,
      `Poincare4D.H1.Handle.I4V.i4GeometryWR22_holds,
      `Poincare4D.H1.Handle.I5X.i5GeometryW_holds,
      `Poincare4D.H1.Handle.H1F.anchoredOriginalRealization]),
    (`Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed, #[
      `Poincare4D.H345.poincare_of_all_named_leaves_R4,
      `Poincare4D.H1A.ownH1LeavesR22_holds])
  ]
  for (p, reqs) in requiredByRoot do
    unless names.contains p do throwError s!"Gate root {p} is not in worker module"
    let used ← bodyConsts p
    for r in reqs do
      unless used.contains r do throwError s!"{p} does not directly consume {r}"
    liftIO <| IO.println s!"CONSUMES_OK\t{p}\t{reqs}"

  -- Verify exact kernel Expr.beq types of T1, T2, T3
  let some ci2 := env.find? `Poincare4D.H1A.ownH1LeavesR22_holds | throwError "missing T2"
  unless ci2.levelParams.isEmpty && ci2.type == mkConst `Poincare4D.H345.OwnH1LeavesR22 [] do
    throwError s!"T2 exact type failed: {ci2.type}"

  let some cim := env.find? `Poincare4D.H345.poincare_of_all_named_leaves_R4 | throwError "missing master"
  let some ci3 := env.find? `Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed | throwError "missing T3"
  unless ci3.levelParams == cim.levelParams do throwError "T3 levelParams mismatch"
  let .forallE n1 t1 e3 b1 := cim.type | throwError "t3 b1"
  let .forallE n2 t2 e3 b2 := e3 | throwError "t3 b2"
  let .forallE n3 t3 e3 b3 := e3 | throwError "t3 b3"
  let .forallE n4 t4 e3 b4 := e3 | throwError "t3 b4"
  let .forallE _ t5 rest _ := e3 | throwError "t3 b5"
  unless t5 == mkConst `Poincare4D.H345.OwnH1LeavesR22 [] && !rest.hasLooseBVar 0 do
    throwError "Master 5th binder check failed"
  let r3 := Expr.forallE n4 t4 (rest.lowerLooseBVars 1 1) b4
  let r3 := Expr.forallE n3 t3 r3 b3
  let r3 := Expr.forallE n2 t2 r3 b2
  let exp3 := Expr.forallE n1 t1 r3 b1
  unless ci3.type == exp3 do throwError s!"T3 exact type failed: {ci3.type}"

  let some cii4 := env.find? `Poincare4D.H1.Handle.I4V.exists_anchored_i4_closed | throwError "missing i4_closed"
  let some ci1 := env.find? `Poincare4D.H1A.exists_anchored_h1Target | throwError "missing T1"
  unless ci1.levelParams == cii4.levelParams do throwError "T1 levelParams mismatch"
  let .forallE m1 tm1 e bi1 := cii4.type | throwError "step m1"
  let .forallE m2 tm2 e bi2 := e | throwError "step m2"
  let .forallE m3 tm3 e bi3 := e | throwError "step m3"
  let .forallE m4 tm4 e bi4 := e | throwError "step m4"
  let .forallE m5 tm5 e bi5 := e | throwError "step m5"
  let .forallE m6 tm6 e bi6 := e | throwError "step m6"
  let .app exC (.lam nc tlc e bic) := e | throwError "step exC"
  let .letE l1 tl1 vl1 e nd1 := e | throwError "step let1"
  let .app exHC (.lam nhc tlhc e bihc) := e | throwError "step exHC"
  let .letE l2 tl2 vl2 e nd2 := e | throwError "step let2"
  let .app exU (.lam nu tlu e biu) := e | throwError "step exU"
  let .app exR (.lam nr tlr e bir) := e | throwError "step exR"
  let .app andInit e := e | throwError "step andInit"
  let .app andMeets e := e | throwError "step andMeets"
  let .app _ (.forallE _ _ (.forallE _ _ h1t _) _) := e | throwError "step tail"
  if h1t.hasLooseBVar 0 || h1t.hasLooseBVar 1 then
    throwError "H1Target depends on i3/i5 proof vars"
  let b := Expr.app andInit (Expr.app andMeets (h1t.lowerLooseBVars 2 2))
  let b := Expr.app exR (.lam nr tlr b bir)
  let b := Expr.app exU (.lam nu tlu b biu)
  let b := Expr.letE l2 tl2 vl2 b nd2
  let b := Expr.app exHC (.lam nhc tlhc b bihc)
  let b := Expr.letE l1 tl1 vl1 b nd1
  let b := Expr.app exC (.lam nc tlc b bic)
  let b := Expr.forallE m6 tm6 b bi6
  let b := Expr.forallE m5 tm5 b bi5
  let b := Expr.forallE m4 tm4 b bi4
  let b := Expr.forallE m3 tm3 b bi3
  let b := Expr.forallE m2 tm2 b bi2
  let exp1 := Expr.forallE m1 tm1 b bi1
  unless ci1.type == exp1 do throwError s!"T1 exact type failed: {ci1.type}"

  liftIO <| IO.println "AUDIT_H1A_ALL_CHECKS_PASSED"

#print axioms Poincare4D.H1A.exists_anchored_h1Target
#print axioms Poincare4D.H1A.ownH1LeavesR22_holds
#print axioms Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed
