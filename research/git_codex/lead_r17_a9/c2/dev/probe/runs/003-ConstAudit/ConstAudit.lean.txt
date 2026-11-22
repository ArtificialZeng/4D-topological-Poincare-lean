import Lean
import A9ZSupportMono
import A9ZSupportR2
import A9ZProfilesR2
import A9ZLocalArcMath
import A9ZConeMath
import A9ZLocalArcRank
import A9ZCollarCoreDef
import A9ZCollarCyl
import A9ZFirstHalf
import A9ZCollarTrack
import A9ZCollarFullTrack
import A9ZCollarCore
import A9ZCollarSeam
import A9ZCollarRegularCore
import A9ZCollarRegular
import A9ZCollarInjBounds
import A9ZCollarInjPairs
import A9ZCollarInjective
import A9ZCollarTorusUnique
import A9ZCollarTorus
import A9ZInhabitantsR2
import A9ZAudit

open Lean

#eval show MetaM Unit from do
  let env ← getEnv
  let modNames := env.header.moduleNames
  let modData := env.header.moduleData
  let mut checkedMods : Nat := 0
  let mut checkedConsts : Nat := 0
  let mut bad : Array String := #[]
  for i in [:modNames.size] do
    let mname := modNames[i]!
    let mstr := mname.toString
    if mstr.startsWith "A9Z" then
      checkedMods := checkedMods + 1
      let md := modData[i]!
      for cname in md.constNames do
        checkedConsts := checkedConsts + 1
        let cstr := cname.toString
        if cstr.endsWith "_unsafe_rec" then
          bad := bad.push s!"_unsafe_rec constant in {mstr}: {cstr}"
        if (Lean.Compiler.getImplementedBy? env cname).isSome then
          bad := bad.push s!"implemented_by constant in {mstr}: {cstr}"
        match env.find? cname with
        | none =>
          bad := bad.push s!"missing constant in {mstr}: {cstr}"
        | some ci =>
          if ci.isUnsafe then
            bad := bad.push s!"unsafe constant in {mstr}: {cstr}"
          match ci with
          | .axiomInfo _ =>
            bad := bad.push s!"custom axiom in {mstr}: {cstr}"
          | .defnInfo di =>
            if di.safety != .safe then
              bad := bad.push s!"non-safe def in {mstr}: {cstr}"
          | _ => pure ()
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Name := #[
    `Poincare4D.A9Y.Row3GeometryR32.mono,
    `Poincare4D.A9Y.joinSupportR2,
    `Poincare4D.A9Y.joinSupportR2_closed,
    `Poincare4D.A9Y.joinSupport_subset_R2,
    `Poincare4D.A9Y.unaryCollarGeometryR2,
    `Poincare4D.A9Y.negativePinnedGeometryR2,
    `Poincare4D.A9Y.positivePinnedGeometryR2
  ]
  for t in targets do
    let axs ← Lean.collectAxioms t
    for ax in axs do
      if !allowed.contains ax then
        bad := bad.push s!"disallowed axiom {ax} in {t}"
    IO.println s!"AXIOMS {t}: {axs.toList}"
  IO.println s!"CHECKED_A9Z_MODULES={checkedMods} CHECKED_CONSTANTS={checkedConsts} VIOLATIONS={bad.size}"
  if checkedMods != 22 then
    throwError s!"Expected 22 A9Z modules, found {checkedMods}"
  if !bad.isEmpty then
    throwError s!"Audit violations:\n{String.intercalate "\n" bad.toList}"
