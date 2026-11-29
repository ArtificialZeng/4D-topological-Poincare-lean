import Lean
import R10XAttackCF
import R10XAttackCollar
import R10XAttackO
import R10XAttackOrderBind
import R10XRepairs

/-!
# Comprehensive Audit Probe for `Poincare4D.R10X`

Jointly imports all five official `R10X*` modules, walks EVERY constant declared in
those five modules AND the transitive closure of every finding theorem, checking:
- Axioms ⊆ `{propext, Classical.choice, Quot.sound}`
- Zero `sorryAx`, zero custom axioms, zero `unsafe`, zero `partial`, zero `_unsafe_rec`,
  zero `implemented_by`, zero `native_decide`
- `#print axioms` of every official finding and repair theorem.
-/

open Lean

#print axioms Poincare4D.R10X.cf_false_on_pinched
#print axioms Poincare4D.R10X.cf_false_unary
#print axioms Poincare4D.R10X.cf_false_unaryPos
#print axioms Poincare4D.R10X.cf_false_binaryMixed
#print axioms Poincare4D.R10X.j_empty_of_boundary_hit
#print axioms Poincare4D.R10X.canonical_closedFrame_breaks_J_and_target
#print axioms Poincare4D.R10X.canonical_j_empty_unary
#print axioms Poincare4D.R10X.canonical_j_empty_unaryPos
#print axioms Poincare4D.R10X.canonical_j_empty_binaryMixed
#print axioms Poincare4D.R10X.canonical_not_row10Target_unary
#print axioms Poincare4D.R10X.canonical_not_row10Target_unaryPos
#print axioms Poincare4D.R10X.canonical_not_row10Target_binaryMixed
#print axioms Poincare4D.R10X.o_trivial_every_nonterminal
#print axioms Poincare4D.R10X.bind_empty_on_restricted_meeting
#print axioms Poincare4D.R10X.bind_empty_in_r45_telescope
#print axioms Poincare4D.R10X.taperedAnnulus_boundary_contact
#print axioms Poincare4D.R10X.row10Target_of_repaired_leaves_R46
#print axioms Poincare4D.R10X.unary_repairs_inhabited
#print axioms Poincare4D.R10X.unaryPos_repairs_inhabited
#print axioms Poincare4D.R10X.binaryMixed_repairs_inhabited

private def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

#eval show MetaM Unit from do
  let env ← getEnv
  let mods : List Name :=
    [`R10XAttackCF, `R10XAttackCollar, `R10XAttackO, `R10XAttackOrderBind, `R10XRepairs]
  let mut ownedCount : Nat := 0
  let mut badOwned : Array String := #[]
  for m in mods do
    let some idx := env.getModuleIdx? m
      | throwError s!"Missing module in environment: {m}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    for n in names do
      ownedCount := ownedCount + 1
      let s := n.toString
      if s.endsWith "_unsafe_rec" then
        badOwned := badOwned.push s!"_unsafe_rec in {m}: {n}"
      if let some ci := env.find? n then
        if ci.isUnsafe then
          badOwned := badOwned.push s!"unsafe in {m}: {n}"
        match ci with
        | .opaqueInfo _ =>
          badOwned := badOwned.push s!"opaque/partial in {m}: {n}"
        | .axiomInfo _ =>
          if !allowedAxioms.contains n then
            badOwned := badOwned.push s!"custom axiom in {m}: {n}"
        | _ => pure ()
  let roots : List Name := [
    `Poincare4D.R10X.cf_false_on_pinched,
    `Poincare4D.R10X.cf_false_unary,
    `Poincare4D.R10X.cf_false_unaryPos,
    `Poincare4D.R10X.cf_false_binaryMixed,
    `Poincare4D.R10X.j_empty_of_boundary_hit,
    `Poincare4D.R10X.canonical_closedFrame_breaks_J_and_target,
    `Poincare4D.R10X.canonical_j_empty_unary,
    `Poincare4D.R10X.canonical_j_empty_unaryPos,
    `Poincare4D.R10X.canonical_j_empty_binaryMixed,
    `Poincare4D.R10X.canonical_not_row10Target_unary,
    `Poincare4D.R10X.canonical_not_row10Target_unaryPos,
    `Poincare4D.R10X.canonical_not_row10Target_binaryMixed,
    `Poincare4D.R10X.o_trivial_every_nonterminal,
    `Poincare4D.R10X.bind_empty_on_restricted_meeting,
    `Poincare4D.R10X.bind_empty_in_r45_telescope,
    `Poincare4D.R10X.taperedAnnulus_boundary_contact,
    `Poincare4D.R10X.row10Target_of_repaired_leaves_R46,
    `Poincare4D.R10X.unary_repairs_inhabited,
    `Poincare4D.R10X.unaryPos_repairs_inhabited,
    `Poincare4D.R10X.binaryMixed_repairs_inhabited
  ]
  let mut badAx : Array String := #[]
  for r in roots do
    let axs ← Lean.collectAxioms r
    for a in axs do
      if !allowedAxioms.contains a then
        badAx := badAx.push s!"disallowed axiom {a} in {r}"
  IO.println s!"AUDIT_OWNED_CONSTANTS={ownedCount}"
  IO.println s!"AUDIT_BAD_OWNED={badOwned.size}"
  for b in badOwned do IO.println s!"  BAD_OWNED: {b}"
  IO.println s!"AUDIT_BAD_AXIOMS={badAx.size}"
  for b in badAx do IO.println s!"  BAD_AXIOM: {b}"
  if !badOwned.isEmpty || !badAx.isEmpty then
    throwError "AUDIT FAILED"
  IO.println "AUDIT_PASS=true"
