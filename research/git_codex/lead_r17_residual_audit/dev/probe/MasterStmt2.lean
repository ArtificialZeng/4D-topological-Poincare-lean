import H345MasterR4
/-! Probe (no receipt). Statement closure (types, def bodies, constructors; NOT theorem proofs)
and proof closure (also theorem proofs) of the master frame, restricted to non-library modules.
Writes dev/master_closure.tsv : kind, name, module, inStatement, inProof, propValued. -/
open Lean Elab Command

def RAUp.modOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `_current

def RAUp.isLib (m : Name) : Bool :=
  let r := m.getRoot
  r == `Mathlib || r == `Init || r == `Std || r == `Lean || r == `Batteries || r == `Aesop ||
  r == `Qq || r == `DifferentialGeometry || r == `PoincareLib || r == `ClassifyingBundles || r == `Lake || r == `Plausible || r == `ProofWidgets || r == `LeanSearchClient || r == `ImportGraph

def RAUp.nexts (env : Environment) (n : Name) (proofs : Bool) : Array Name :=
  match env.find? n with
  | none => #[]
  | some ci =>
    let t := ci.type.getUsedConstants
    let v := match ci with
      | .defnInfo d => d.value.getUsedConstants
      | .thmInfo d => if proofs then d.value.getUsedConstants else #[]
      | .inductInfo d => d.ctors.toArray
      | .ctorInfo d => #[d.induct]
      | .opaqueInfo d => d.value.getUsedConstants
      | _ => #[]
    (t ++ v).filter fun m => match env.find? m with
      | some (.thmInfo _) => false
      | _ => true

def RAUp.closure (env : Environment) (proofs : Bool) : Nat → Array Name → NameSet → NameSet
  | 0, _, s => s
  | fuel+1, work, s =>
    if work.isEmpty then s else
    let (work', s') := work.foldl (fun (acc : Array Name × NameSet) n =>
       (RAUp.nexts env n proofs).foldl (fun (acc2 : Array Name × NameSet) m =>
          if acc2.2.contains m || RAUp.isLib (RAUp.modOf env m) then acc2
          else (acc2.1.push m, acc2.2.insert m)) acc) (#[], s)
    RAUp.closure env proofs fuel work' s'

def RAUp.kind : ConstantInfo → String
  | .defnInfo _ => "def" | .thmInfo _ => "thm" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor"
  | .axiomInfo _ => "AXIOM" | .opaqueInfo _ => "opaque" | .recInfo _ => "rec" | .quotInfo _ => "quot"

run_cmd do
  let envMods := (← getEnv).header.moduleNames.toList.filter fun m => !RAUp.isLib m
  IO.FS.writeFile "../master_imports.txt" (String.intercalate "\n" (envMods.map toString) ++ "\n")
  let env ← getEnv
  let root := `Poincare4D.H345.poincare_of_all_named_leaves_R4
  let s := RAUp.closure env false 100000 #[root] (NameSet.empty.insert root)
  let p := s
  let mut lines : Array String := #[]
  for n in p.toList do
    if n.isInternal then continue
    match env.find? n with
    | none => pure ()
    | some ci =>
      let pv := ci.type.getForallBody.isProp
      lines := lines.push s!"{RAUp.kind ci}\t{n}\t{RAUp.modOf env n}\t{s.contains n}\t{p.contains n}\t{pv}"
  let mods := (lines.map fun l => (l.splitOn "\t")[2]!).toList.eraseDups
  IO.FS.writeFile "../master_stmt.tsv" (String.intercalate "\n" lines.toList ++ "\n")
  IO.FS.writeFile "../master_stmt_modules.txt" (String.intercalate "\n" mods ++ "\n")
  logInfo m!"stmt={s.size} proof={p.size} lines={lines.size} modules={mods.length}"
