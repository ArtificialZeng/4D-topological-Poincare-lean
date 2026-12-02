import B7ActualBasedPresentation
import B7BasedLeftRetraction
import Lean

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Set Topology unitInterval
open Poincare4D B7Based B7PositiveRoot B7PositiveFaceCover
open B7Roof (sign rootBlock)
open FiniteBranchingPlumbingTower (LevelTree rootVertex)

section
variable (Q : LevelTree) (k : Fin (Q.kinkCount 0 (rootVertex Q)))
variable {G : Type} [Group G] (f : A Q k →* G) (g : B Q k →* G) (t : G)

#check (noCross Q k false true : false ≠ true → (pW Q k false ⟶ pW Q k true) → False)
#check (compatible_iff Q k f g t :
  (wL Q k ⋙ leftCocone Q k f = wR Q k ⋙ rightCocone Q k g t) ↔
    ∀ e (d : End (pW Q k e)),
      f (leftEndMap Q k e d) = endWeight t e * g (rightEndMap Q k e d) * (endWeight t e)⁻¹)
#check (based_universal Q k f g t :
  EndRelations Q k f g t → ∃! d : P Q k →* G,
    d.comp (ambientLeft Q k) = f ∧ d.comp (ambientRight Q k) = g ∧ d (stableLoop Q k) = t)
#check (rightFalseEquiv Q k : End (pW Q k false) ≃* B Q k)
#check (motion_middle_phase Q k :
  ∀ (u : I) (z : B7Based.spaceV Q k),
    ((roofVRead Q k).symm (roofVMotion Q k (u,z))).1 = ((roofVRead Q k).symm z).1)
#check (cutVertical_original Q k :
  ∀ (q : TorusPhases) (u : I),
    (cutVerticalPath Q k q u).val =
      positiveBoundaryRoofHomeo Q (actualVerticalEndPath (sign Q) k q (cutTime u).val))
#check originalVertical_naturality Q k
#check cutVertical_naturality Q k
#check signed_endpoint_ports Q k
#check leftRetract_signed_loop Q k
#check leftRetract_native_end Q k
#check leftCoreGroup_read Q k
#check (actualWordUniversal Q k f t :
  (∀ d : End (pW Q k true), f (leftEndMap Q k true d) = t * f (rightRelator Q k d) * t⁻¹) →
    ∃! d : P Q k →* G, d.comp (ambientLeft Q k) = f ∧ d (stableLoop Q k) = t)
#check (roofBasedPresentation Q k :
  FundamentalGroup (B7Based.spaceX Q) (roofObject Q k false) ≃*
    (Monoid.Coprod (A Q k) (FreeGroup PUnit) ⧸
      Subgroup.normalClosure (range (wordsRelation (leftEndMap Q k true) (rightRelator Q k)))))
#check roofBasedPresentation_return Q k
#check leftVertexCore Q k
#check wordsRead_left Q k
#check wordsRead_stable Q k
#check wordsIn_left Q k
#check wordsIn_stable Q k
#check wordsRead_wordsIn Q k
#check wordsIn_wordsRead Q k
end

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut owned := #[]
  for mod in #[`B7TwoPointGroupoids,`B7BasedRoofGroupoids,`B7BasedVerticalPaths,`B7BasedRoofCocone,
      `B7OneLetterWords,`B7BasedBandGroups,`B7BasedLeftRetraction,`B7ActualBasedPresentation] do
    let some i := env.header.moduleNames.idxOf? mod | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[i]!.constNames
  for key in #[`compatible_iff,`based_universal,`cutVertical_original,`originalVertical_naturality,
      `rightFalseEquiv,`leftCoreGroup,`leftRetract_signed_loop,`actualWordUniversal,`roofBasedPresentation,
      `wordsRead_wordsIn,`wordsIn_wordsRead] do
    unless owned.contains (`Poincare4D.B7Based ++ key) do throwError "Missing owned terminal {key}"
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  for n in owned do
    let some ci := env.find? n | throwError "Missing declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
      (Lean.Compiler.getImplementedBy? env n).isSome then throwError "Forbidden owned declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Unexpected axioms of {n}: {axs}"
  let suppliers := #[
    (`Poincare4D.B7PositiveFaceCover.roofMarkedPushout,`B7OriginalPositiveFaceCover),
    (`Poincare4D.B7PositiveFaceCover.roofNativeUWhisker,`B7OriginalPositiveFaceCover),
    (`Poincare4D.B7PositiveFaceCover.roofOverlap_marks_not_joined,`B7OriginalPositiveFaceCover),
    (`Poincare4D.B7PositiveFaceCover.roofOverlap_pathComponent,`B7OriginalPositiveFaceCover),
    (`Poincare4D.B7PositiveFaceCover.roof_endMark,`B7OriginalPositiveFaceCover),
    (`Poincare4D.B7PositiveFaceCover.roofUMotion,`B7OriginalPositiveFaceCover),
    (`Poincare4D.B7PositiveFaceCover.roofVMotion,`B7OriginalPositiveFaceCover),
    (`Poincare4D.B7PositiveRoot.verticalEndSquare,`B7VerticalEndRelation),
    (`Poincare4D.B7PositiveRoot.cylinderEnd_verticalEndPort,`B7VerticalEndGeometry)]
  for (n,mod) in suppliers do
    let some i := env.getModuleIdxFor? n | throwError "Missing supplier declaration {n}"
    unless env.header.moduleNames[i.toNat]! == mod do throwError "Wrong supplier for {n}, expected {mod}"
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axs : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Missing dependency {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Forbidden safety flag for {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Forbidden axiom in closure {n}"
        axs := axs.insert n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  for (n,_) in suppliers do
    unless seen.contains n do throwError "Required proof dependency absent: {n}"
  if seen.contains `Poincare4D.B7RoofCover.portPushout then
    throwError "Connected port pushout in proof closure"
  unless allowed.all axs.contains do throwError "Unexpected closure axiom set {axs.toArray}"
  logInfo m!"B7_ACTUAL_BASED_PRESENTATION_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axs.toArray}"

#print axioms Poincare4D.B7Based.based_universal
#print axioms Poincare4D.B7Based.originalVertical_naturality
#print axioms Poincare4D.B7Based.rightFalseEquiv
#print axioms Poincare4D.B7Based.leftRetract_signed_loop
#print axioms Poincare4D.B7Based.actualWordUniversal
#print axioms Poincare4D.B7Based.roofBasedPresentation
