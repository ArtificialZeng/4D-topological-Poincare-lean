import Lean
/-! Diagnostic: find the smallest subproofs that are expensive for the kernel. -/
open Lean Meta
namespace KSlow
/-- Print at once, shortened, so that something is visible even if the run is cut off. -/
def say (m : MessageData) : MetaM Unit := do
  let s ← (← addMessageContextFull m).toString
  let o ← IO.FS.Handle.mk "/tmp/kslow.out" .append; o.putStrLn ((s.take 1800).toString); o.flush
def ms (type value : Expr) : MetaM Nat := do
  let type ← instantiateMVars type; let value ← instantiateMVars value
  let env ← getEnv
  let s := (collectLevelParams (collectLevelParams {} type) value).params.toList
  let decl : Declaration ← if ← isProp type then pure (.thmDecl { name := `kslow_tmp, levelParams := s, type, value })
    else pure (.opaqueDecl { name := `kslow_tmp, levelParams := s, type, value, isUnsafe := false, all := [`kslow_tmp] })
  let t0 ← IO.monoMsNow
  -- Stop after 5 s of wall time: heartbeats hardly grow while real numbers are being unfolded.
  let tk ← IO.CancelToken.new
  let _ ← IO.asTask (prio := .dedicated) do
    for _ in [0:50] do IO.sleep 100
    tk.set
  let hb := (← IO.getNumHeartbeats) + 1000000000
  let r := env.addDeclCore (USize.ofNat hb) 100000 decl (some tk)
  let dt := (← IO.monoMsNow) - t0
  if dt > 20000 then say m!"(one test took {dt} ms)"
  match r with
  | .ok e => if e.contains `kslow_tmp then return (← IO.monoMsNow) - t0 else return 0
  | .error .deterministicTimeout => return 999999
  | .error .deepRecursion => return 888888
  | .error .interrupted => return 777777
  | .error e => say m!"kernel: {e.toMessageData {}}"; return 0
def test (e : Expr) (expected? : Option Expr := none) : MetaM Nat := do
  let type ← match expected? with | some t => pure t | none => inferType e
  let lctx ← getLCtx
  let fv := (lctx.getFVarIds.filter fun f => !(lctx.get! f).isAuxDecl).map Expr.fvar
  -- keep only what is needed, closed under dependencies
  let mut need : Std.HashSet FVarId := {}
  let mut st := (collectFVars (collectFVars {} type) e).fvarSet
  let mut keep : Array Expr := #[]
  for x in fv.reverse do
    if st.contains x.fvarId! then
      keep := keep.push x
      let d := lctx.get! x.fvarId!
      let mut c := collectFVars { fvarSet := st } d.type
      if let some v := d.value? then c := collectFVars c v
      st := c.fvarSet
  let _ := need
  let xs := keep.reverse
  ms (← mkForallFVars xs type) (← mkLambdaFVars xs e)
partial def go (lim : Nat) (depth : Nat) (e : Expr) : MetaM Unit := do
  match e with
  | .mdata _ b => go lim depth b
  | .lam .. => lambdaTelescope e fun _ b => go lim depth b
  | .letE n t v b nd =>
    if !(← isType v) && (← test v t) > lim then
      if (← test v) > lim then say m!"{depth} slow have {n} : {t}"; go lim (depth+1) v
      else say m!"@@MISMATCH depth {depth} have {n}\nstated: {t}\nproved: {← inferType v}"
    let vslow := !(← isType v) && (← test v t) > lim
    do
      -- `have`: hide the proof, so that the rest is judged on its own.
      let k (x : Expr) : MetaM Unit := do
        let b := b.instantiate1 x
        let tb ← test b
        if tb > lim then go lim depth b
        else if vslow then return
        else if !(← isType v) && (← isProof v) then say m!"@@INTERPLAY depth {depth} have {n} : {t}\nrest is fast ({tb} ms) once this is hidden; tail type {← inferType b}"
        else say m!"@@INTERPLAY depth {depth} let {n} : {t} := {v}\nrest ({tb} ms): {b}"
      if nd || (← isProof v) then withLocalDeclD n t k else withLetDecl n t v k
  | _ =>
    unless e.isApp do return
    let mut hit := false
    let mut fty ← inferType e.getAppFn
    for a in e.getAppArgs do
      unless fty.isForall do fty ← whnf fty
      let dom := if fty.isForall then fty.bindingDomain! else fty
      fty := if fty.isForall then fty.bindingBody!.instantiate1 a else fty
      if a.isApp || a.isLambda || a.isLet || a.isMData then
        if ← (try return !(← isType a) catch _ => pure false) then
          if (← test a dom) > lim then
            hit := true
            if (← test a) > lim then go lim (depth+1) a
            else say m!"@@MISMATCH depth {depth} argument of {e.getAppFn}\nexpected: {dom}\nactual: {← inferType a}\nterm: {a}"
    let f := e.getAppFn
    if f.isLambda then
      hit := true; go lim depth f
    unless hit do
      say m!"@@SLOW depth {depth}, {← test e} ms: {f}\ntype: {← inferType e}\nterm: {e}"
def run (n : Name) (lim : Nat := 3000) : MetaM Unit := withOptions (fun o => (o.set `pp.maxSteps 400).set `pp.proofs false) do
  let some c := (← getEnv).find? n | throwError "no {n}"
  let some v := c.value? (allowOpaque := true) | throwError "no value"
  let t ← ms c.type v
  if t > lim then
    say m!"{n}: total {t} ms"
    -- walk through the leading binders, keeping the stated type
    let rec root (e ty : Expr) : MetaM Unit := do
      match e, ty with
      | .lam n d b bi, .forallE _ _ tb _ => withLocalDecl n bi d fun x => root (b.instantiate1 x) (tb.instantiate1 x)
      | .mdata _ b, _ => root b ty
      | .letE .., _ => go lim 0 e
      | _, _ =>
        if (← test e) > lim then go lim 0 e
        else say m!"@@MISMATCH root\nstated: {ty}\nproved: {← inferType e}\nterm: {e}"
    root v c.type
end KSlow
namespace KSlow
open Lean Meta
def runS (s : String) (lim : Nat := 3000) : MetaM Unit := do
  let mut found := #[]
  for (n, c) in (← getEnv).constants.map₂.toList do
    if (((privateToUserName? n).getD n).toString.splitOn s).length > 1 && (c.value? (allowOpaque := true)).isSome then found := found.push n
  if found.isEmpty then say m!"KSlow: {s} not found"
  for n in found do run n lim
end KSlow
