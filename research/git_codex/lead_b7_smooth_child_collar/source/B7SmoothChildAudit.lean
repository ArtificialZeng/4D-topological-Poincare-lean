import B7SmoothInterior
import B7SmoothChildConsumer
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContDiff Manifold
open Poincare4D
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage GeometricTower SmoothStage RootTorus rootMark physicalBoundary)
open SmoothStageLead SeamCompression
open B7BBranch (seamPort closedStripImage)
open Row4Design (branchSet Reembedding)

namespace Poincare4D.B7SmoothChild

example (h lam t : ℝ) :
    ρ h lam t = lam + (1 - lam) * Real.smoothTransition ((t - h / 3) / (2 * h / 3)) := rfl

example (h lam : ℝ) (p : ℂ × ℂ) :
    normal h lam p = (p.1, ρ h lam p.1.im • p.2) ∧
    reciprocal h lam p = (p.1, (ρ h lam p.1.im)⁻¹ • p.2) := ⟨rfl, rfl⟩

example (δ h lam : ℝ) :
    imageStrip δ h lam = {q : ℂ × ℂ | 0 ≤ q.1.im ∧ q.1.im ≤ h ∧ ‖q.2‖ ≤ ρ h lam q.1.im * δ} := rfl

example (n : ℕ) (h lam : ℝ) (hp : 0 < lam) (hl : lam < 1) (p : ℂ × ℂ) :
    childDiffeo n h lam hp hl p = (p.1, ρ h lam (FiniteKinkPorts.outerRadius n - ‖p.1‖) • p.2) ∧
    (childDiffeo n h lam hp hl).symm p =
      (p.1, (ρ h lam (FiniteKinkPorts.outerRadius n - ‖p.1‖))⁻¹ • p.2) := ⟨rfl, rfl⟩

#check (profile_bounds :
  ∀ {h lam : ℝ}, 0 < lam → lam < 1 → ∀ t : ℝ,
    0 < lam ∧ lam ≤ ρ h lam t ∧ ρ h lam t ≤ 1)
#check (profile_lt_one :
  ∀ {h lam t : ℝ}, 0 < h → lam < 1 → t < h → ρ h lam t < 1)
#check (profile_low :
  ∀ {h lam t : ℝ}, 0 < h → t ≤ h / 3 → ρ h lam t = lam)
#check (profile_high :
  ∀ {h lam t : ℝ}, 0 < h → h ≤ t → ρ h lam t = 1)
#check (profile_smooth : ∀ h lam : ℝ, ContDiff ℝ ∞ (ρ h lam))
#check (normal_rank : ∀ {h lam : ℝ}, 0 < lam → lam < 1 →
  ∀ p : ℂ × ℂ, Function.Injective (fderiv ℝ (normal h lam) p))

section
variable {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
variable {h lam : ℝ}
variable (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
variable (hp : 0 < lam) (hl : lam < 1) (hs : s.d = 0)

local notation "T" => B7A.tree Q (seamPort s)
local notation "F" => B7A.into Q (seamPort s) m

#check (isEmbedding_canonical C hh hhε hp hl hs :
  IsEmbedding (canonical C hh hhε hp hl hs))

#check (range_canonical C hh hhε hp hl hs :
  range (canonical C hh hhε hp hl hs) =
    (C.Γ '' imageStrip s.delta h lam) ∪ (branchSet Q m (seamPort s) \ closedStripImage C h))

#check (canonical_rootMark C hh hhε hp hl hs :
  ∀ p : RootTorus T, canonical C hh hhε hp hl hs (rootMark T m p) =
    F (rootMark T m (compressMark lam hp hl p)) ∧
    canonical C hh hhε hp hl hs (rootMark T m p) ∉ physicalBoundary Q (m + 1))

#check (canonical_interior_smooth C hs hh hhε hp hl :
  ∀ (G : GeometricTower Q (m + 1)) (S : SmoothStage T m),
    InteriorTarget C hs hh hhε hp hl G S)

#check (canonical_cutoff_smooth C hs hh hhε hp hl :
  ∀ (G : GeometricTower Q (m + 1)) (S : SmoothStage T m)
    (q : ℂ × ℂ), q.1.im = h → ‖q.2‖ < s.delta →
    letI := S.charts
    letI := G.smoothStage.charts
    ∃ x : Stage T m, F x = C.Γ q ∧ canonical C hh hhε hp hl hs x = C.Γ q ∧
      ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (canonical C hh hhε hp hl hs) x ∧
      Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (canonical C hh hhε hp hl hs) x))

#check (adjusted_disjoint_boundary C hh hhε hp hl hs :
  ∀ {G : GeometricTower T m} {n : ℕ} (J : Reembedding G n),
    Disjoint (range (adjusted C hh hhε hp hl hs J)) (physicalBoundary Q (m + 1)))

end
end Poincare4D.B7SmoothChild

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut owned := #[]
  for mod in #[`B7SmoothProfile, `B7SmoothBranch, `B7SmoothInteriorTarget,
      `B7SmoothInterior, `B7SmoothChildConsumer] do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden owned declaration {n}"
    let axioms ← collectAxioms n
    unless axioms.all allowed.contains do throwError "Forbidden transitive axioms for {n}: {axioms}"
    logInfo m!"{n}: {axioms}"
  let sc := `Poincare4D.SmoothStageLead.SeamCompression
  let pinned := #[
    (mkPrivateNameCore `B7BSeamCollarCompression (sc ++ `descend_apply), `B7BSeamCollarCompression),
    (mkPrivateNameCore `B7BSeamCollarCompression (sc ++ `continuousOn_descend), `B7BSeamCollarCompression),
    (mkPrivateNameCore `B7BSeamCollarCompression (sc ++ `mark_lift), `B7BSeamCollarCompression),
    (sc ++ `compressionMap_childMark, `B7BSeamCollarCompression),
    (`Poincare4D.B7BBranch.strip_overlap_cutoff, `B7BPastedBranch),
    (`Poincare4D.B7BBranch.into_boundary_pullback, `B7BBranchBoundary),
    (`Poincare4D.B7A.exists_strip_protects_branch_spines, `B7ProtectedSpines),
    (`Poincare4D.B7A.into_block_interior_smooth, `B7ABlockInclusionSmooth)]
  for (n, mod) in pinned do
    let some idx := env.getModuleIdxFor? n | throwError "Missing supplier {n}"
    unless env.header.moduleNames[idx.toNat]! == mod do
      throwError "Wrong source for {n}, expected {mod}"
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Missing dependency {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Forbidden safety flag in dependency {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Forbidden axiom in closure {n}"
        axioms := axioms.insert n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  for (n, _) in pinned.pop do
    unless seen.contains n do throwError "Required geometry dependency absent: {n}"
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toArray}"
  logInfo m!"B7_SMOOTH_CHILD_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.toArray}"
