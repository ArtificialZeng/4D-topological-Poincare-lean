import ModelFiveDCollar
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-MODEL-FIVED-COLLAR (contract integration `2e90a5c61`, target
`562fe2cb`).

It audits ALL declarations, including private and generated ones, of the owned modules: the byte-identical target copy
`ModelFiveDCollarTarget`, the core `MobiusCollar`, the proof `ModelFiveDCollar`, and this gate. Per the contract, no
old bank is rebuilt and no old gate is repeated. Axiom collection is TRANSITIVE, so every supplier declaration that an
owned declaration uses is covered.

The audit runs at the END of this file. It THROWS on a nonstandard axiom dependency, an owned axiom, or an
unsafe/partial/implementedBy declaration.

The expanded raw consumer `modelFiveDCollar_consumer` USES the proved frozen target. For EVERY open `Ω₀` of the
literal intermediate frontier containing both WHOLE marked faces, it gives everything in the target and, in addition:
- every marked-face point `m` is the zero-time point of a collar fibre, and `V` is a FIVE-dimensional neighbourhood of
  `m` in `Pt`. Along that fibre the point lies in `slab ∪ H2` exactly for `τ ≤ 0`, so it has both sides;
- the literal frontier inside `V` is EXACTLY the zero-time slice: a collar point on the frontier has time `0`, and
  every zero-time point is a frontier point with `t ≥ 0`.

So `V` is a genuine two-sided bicollar of the frontier, not a renamed `3D → 4D` collar. -/

#print axioms Poincare4D.ActualModelFiveDCollarProof.modelFiveDCollarTarget_holds
#print axioms Poincare4D.ActualModelFiveDCollarProof.exists_bicollar
#print axioms Poincare4D.ActualModelFiveDCollarProof.TT_flow
#print axioms Poincare4D.ActualModelFiveDCollarProof.flow_comp

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace

namespace Poincare4D.ActualModelFiveDCollarGate
open Poincare4D.Geometric23Cancellation Poincare4D.ActualRelativeFaceFootprint
open Poincare4D.ActualReferenceRelativeAdjunction Poincare4D.ActualModelFiveDCollar
open Poincare4D.ActualModelFiveDCollarProof (modelFiveDCollarTarget_holds)

example : modelFiveDCollarTarget := modelFiveDCollarTarget_holds

set_option maxHeartbeats 1600000 in
/-- Expanded raw consumer (see the module docstring). -/
theorem modelFiveDCollar_consumer :
    ∀ Ω₀ : Opens referenceIntermediateFrontier,
      referenceMarkedFaces ⊆
        (Subtype.val : referenceIntermediateFrontier → StandardPair.Pt) '' (Ω₀ : Set _) →
      ∃ ε : ℝ, ∃ hε : 0 < ε,
      ∃ Ω : Opens referenceIntermediateFrontier,
        (Ω : Set referenceIntermediateFrontier) ⊆ (Ω₀ : Set referenceIntermediateFrontier) ∧
        referenceMarkedFaces ⊆
          (Subtype.val : referenceIntermediateFrontier → StandardPair.Pt) '' (Ω : Set _) ∧
        ∃ V : Opens StandardPair.Pt,
        ∃ C : ((Ioo (-ε) ε : Set ℝ) × Ω) ≃ₜ V,
          (∀ x : Ω, (C (⟨0, by constructor <;> linarith⟩, x)).val = x.val.val) ∧
          (∀ p : (Ioo (-ε) ε : Set ℝ) × Ω,
            (C p).val ∈ modelLowerRegion ↔ p.1.val ≤ 0) ∧
          -- every marked point: a five-dimensional neighbourhood, and BOTH sides along its fibre
          (∀ m ∈ referenceMarkedFaces, ∃ x : Ω, x.val.val = m ∧ (V : Set StandardPair.Pt) ∈ 𝓝 m ∧
            ∀ (τ : ℝ) (hτ : τ ∈ Ioo (-ε) ε), (C (⟨τ, hτ⟩, x)).val ∈ modelLowerRegion ↔ τ ≤ 0) ∧
          -- the literal frontier inside `V` is EXACTLY the zero-time slice
          (∀ p : (Ioo (-ε) ε : Set ℝ) × Ω, (C p).val ∈ frontier modelLowerRegion → p.1.val = 0) ∧
          (∀ x : Ω, (C (⟨0, by constructor <;> linarith⟩, x)).val ∈ referenceIntermediateFrontier) := by
  intro Ω₀ hΩ₀
  obtain ⟨ε, hε, Ω, hΩ, hfaces, V, C, hzero, hside⟩ := modelFiveDCollarTarget_holds Ω₀ hΩ₀
  -- images of time-half-spaces are open in the five-dimensional `Pt`
  have himg : ∀ U : Set ((Ioo (-ε) ε : Set ℝ) × Ω), IsOpen U →
      IsOpen ((Subtype.val : V → StandardPair.Pt) '' (C '' U)) := fun U hU =>
    (IsOpen.isOpenEmbedding_subtypeVal V.isOpen).isOpenMap _ (C.isOpenMap _ hU)
  have hneg : IsOpen {q : (Ioo (-ε) ε : Set ℝ) × Ω | q.1.val < 0} :=
    isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const
  have hpos : IsOpen {q : (Ioo (-ε) ε : Set ℝ) × Ω | 0 < q.1.val} :=
    isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)
  refine ⟨ε, hε, Ω, hΩ, hfaces, V, C, hzero, hside, fun m hm => ?_, fun p hp => ?_, fun x => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hfaces hm
    refine ⟨⟨x, hx⟩, rfl, ?_, fun τ hτ => hside (⟨τ, hτ⟩, ⟨x, hx⟩)⟩
    have h0 := hzero ⟨x, hx⟩
    exact V.isOpen.mem_nhds (by rw [← h0]; exact (C _).2)
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- strictly inside the lower region: an open five-dimensional neighbourhood lies in it
      apply hp.2
      refine mem_interior.mpr ⟨_, ?_, himg _ hneg, ⟨C p, ⟨p, hlt, rfl⟩, rfl⟩⟩
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact (hside q).mpr hq.le
    · -- strictly outside: an open five-dimensional neighbourhood misses it
      have hcl := hp.1
      rw [mem_closure_iff] at hcl
      obtain ⟨z, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, hz⟩ := hcl _ (himg _ hpos) ⟨C p, ⟨p, hgt, rfl⟩, rfl⟩
      exact absurd ((hside q).mp hz) (not_le.mpr hq)
  · rw [hzero x]; exact x.val.2

end Poincare4D.ActualModelFiveDCollarGate

/-! ## The audit, run LAST so it also covers every declaration of this gate -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ModelFiveDCollarTarget, `MobiusCollar, `ModelFiveDCollar, `GateModelFiveDCollar]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateModelFiveDCollar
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
  unless env.contains `Poincare4D.ActualModelFiveDCollarProof.modelFiveDCollarTarget_holds do
    throwError "Missing producer"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"
