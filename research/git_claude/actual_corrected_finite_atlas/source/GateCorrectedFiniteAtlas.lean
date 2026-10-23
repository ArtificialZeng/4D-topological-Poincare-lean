import CorrectedFiniteAtlas
import CorrectedFiniteAtlasRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-CORRECTED-FINITE-ATLAS.

It audits ALL declarations of the owned modules:
- the frozen `CorrectedFiniteAtlasTarget` and `CorrectedFiniteAtlasRaw`;
- `CorrectedAtlasParent`, `CorrectedAtlasChild` and `CorrectedAtlasCommon` (checkpoint b);
- `CorrectedFiniteAtlas` (checkpoint c);
- this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN raw consumer (`@exactRaw`).
- The producer closure USES: the explicit tubes and both tube collars (explicit and old chosen); the corrected twist
  formula; root's retained boundary and its mark lemmas; the canonical single-generator atlas with `edgeModel`; the
  finite blocks' own atlases; the generic off-trace cases.
- It AVOIDS the old finite attachment's atlas, its old chosen finite tubes and the trace reparametrization
  `reparamHomeomorph`.
- No regular-neighbourhood, collaring or transversality theorem name occurs in the closure.

NOT claimed: piecewise-smooth mapping-cylinder structure, annular shadows, prescribed Kirby zero-framing, the full actual
Stage, Lemma 4.3/4.4, DET, the product. -/

#print axioms Poincare4D.ActualCorrectedFiniteAtlasProof.correctedFiniteAtlasTarget_holds
#print axioms Poincare4D.ActualCorrectedFiniteAtlasProof.consequences

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open scoped Manifold
namespace Poincare4D.ActualCorrectedFiniteAtlasGate
open Poincare4D.ActualCorrectedFiniteAtlasNext
open Poincare4D.ActualCorrectedFiniteAtlasProof (correctedFiniteAtlasTarget_holds)

example : correctedFiniteAtlasTarget := correctedFiniteAtlasTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_correctedFiniteAtlas : correctedFiniteAtlasTarget := correctedFiniteAtlasTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw correctedFiniteAtlasTarget_holds

/-- The consequences on the SAME literal space and SAME `retainedBoundary`, all `n`, signs and counts. -/
theorem gate_consequences {n : ℕ} (sign : Fin n → Bool) (count : Fin n → ℕ) (childSign : ∀ k, Fin (count k) → Bool) :
    letI := Poincare4D.ActualCorrectedFiniteAtlasProof.chartedSpace sign count childSign
    (𝓡∂ 4).boundary (Poincare4D.CoreFramedTubeBridge.CorrectedNext sign count childSign) =
        Poincare4D.ActualCorrectedAttachmentBoundary.retainedBoundary sign count childSign ∧
      (𝓡∂ 4).interior (Poincare4D.CoreFramedTubeBridge.CorrectedNext sign count childSign) =
        (Poincare4D.ActualCorrectedAttachmentBoundary.retainedBoundary sign count childSign)ᶜ ∧
      IsManifold (𝓡∂ 4) 0 (Poincare4D.CoreFramedTubeBridge.CorrectedNext sign count childSign) :=
  Poincare4D.ActualCorrectedFiniteAtlasProof.consequences sign count childSign

end Poincare4D.ActualCorrectedFiniteAtlasGate

/-! ## The audit, run LAST so it also covers every declaration of this gate -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CorrectedFiniteAtlasTarget, `CorrectedFiniteAtlasRaw, `CorrectedAtlasParent,
    `CorrectedAtlasChild, `CorrectedAtlasCommon, `CorrectedFiniteAtlas, `GateCorrectedFiniteAtlas]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateCorrectedFiniteAtlas
    if owned.contains moduleName then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
      if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unsafe/partial/implementedBy: {n}"
      if ci.isAxiom then throwError "Owned axiom declaration: {n}"
      count := count + 1
      counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
      liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  -- the TRANSITIVE constant closure of the producer
  let root := `Poincare4D.ActualCorrectedFiniteAtlasProof.correctedFiniteAtlasTarget_holds
  unless env.contains root do throwError "Missing producer"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[root]
  let mut implBy : Nat := 0
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      match env.find? n with
      | some ci =>
        -- the kernel already rejects unsafe constants in theorems; `implemented_by` there is core compiler data
        if ci.isUnsafe then throwError "Unsafe constant in the producer closure: {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then implBy := implBy + 1
        let vals : Array Expr := match ci with
          | .thmInfo v => #[v.value]
          | .defnInfo v => #[v.value]
          | .opaqueInfo v => #[v.value]
          | _ => #[]
        for e in vals.push ci.type do
          for m in e.getUsedConstants do
            unless seen.contains m do stack := stack.push m
      | none => throwError "Unknown constant in the producer closure: {n}"
  -- NOT routed through the OLD finite attachment (old chosen finite tubes) or its finished atlas
  let forbidden : Array Name := #[`Poincare4D.FiniteKinkAttachmentAtlas.exists_compatible_chart,
    `Poincare4D.FiniteKinkAttachmentAtlas.commonNewMap,
    `Poincare4D.FiniteKinkAttachmentAtlas.physicalBoundary,
    `Poincare4D.FiniteKinkActualChildren.attachMap,
    `Poincare4D.CoreFramedTubeBridge.reparamHomeomorph]
  for f in forbidden do
    unless env.contains f do throwError "Forbidden name not in the environment (typo guard): {f}"
    if seen.contains f then throwError "A forbidden producer is used: {f}"
    liftIO <| IO.println s!"AVOIDS\t{f}"
  let required : Array Name := #[`Poincare4D.CoreFramedTubeBridge.explicitAttachMap,
    `Poincare4D.CoreFramedTubeBridge.correctedChildMark,
    `Poincare4D.ActualCorrectedAttachmentBoundary.retainedBoundary,
    `Poincare4D.ActualCorrectedAttachmentBoundary.injective_parentMark,
    `Poincare4D.ActualCorrectedAttachmentBoundary.childMark_mem_kept_iff,
    `Poincare4D.ActualCorrectedAttachmentBoundary.parentMark_mem_kept_iff,
    `Poincare4D.ExplicitPeriodicTube.isOpenEmbedding_interiorTube,
    `Poincare4D.BoundaryPeriodicTube.isOpenEmbedding_interiorTube,
    `Poincare4D.GlobalPlumbingInwardCollar.isOpenEmbedding_collarToSpace,
    `Poincare4D.ActualAttachmentBoundary.inwardCollar_mem_boundary_iff,
    `Poincare4D.FiniteCorrectedOuterMark.markingTwist_normal,
    `Poincare4D.OpenAdjunctionCoordinates.isOpenEmbedding_map,
    `Poincare4D.FiniteKinkAttachmentAtlas.exists_model_chart,
    `Poincare4D.FiniteKinkAttachmentAtlas.oldModelHomeomorph_boundary_iff,
    `Poincare4D.ActualAttachmentBoundary.exists_compatible_chart,
    `Poincare4D.AttachmentEdgeAtlas.edgeModel,
    `Poincare4D.FiniteKinkBoundary.exists_chart,
    `Poincare4D.AdjunctionOffTrace.point_cases]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  -- no regular-neighbourhood / collaring / transversality THEOREM name anywhere in the producer closure
  for n in seen.toList do
    let str := n.toString
    for bad in ["egularNeighbo", "ollaring", "BrownCollar", "Transversality.exists"] do
      if (str.splitOn bad).length > 1 then throwError "Suspicious name in the producer closure: {n}"
  liftIO <| IO.println s!"NO-RNBHD\tregularNeighbo/collaring/BrownCollar/Transversality.exists"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"
