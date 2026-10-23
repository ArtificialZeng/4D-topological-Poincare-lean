import BoxCP3Main
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoxCP3Transfer
open Set Topology Geometric23Cancellation StandardPair

/-- The codomain is the placed lower block. It is not the original union. -/
def placedCP3Conclusion {X L : Type} [TopologicalSpace X] [TopologicalSpace L]
    {Z : Set X} (ΨZ : Z ≃ₜ Body) (Ψlow : L ≃ₜ Box) (jl : L → X) : Prop :=
  ∃ r : Body ≃ₜ Box,
    (∀ p : Body, (r p).val.1 = p.val.1) ∧
    (∀ p : Body, p.val.2 = -1 → (r p).val = p.val) ∧
    (∀ p : Body, φstd p.val.1 = 0 → (r p).val = p.val) ∧
    ∃ J : Z ≃ₜ range jl,
      (∀ p : Z, (J p).val = jl (Ψlow.symm (r (ΨZ p)))) ∧
      (∀ p : Z, (ΨZ p).val.2 = -1 → (J p).val = p.val) ∧
      (∀ p : Z, φstd (ΨZ p).val.1 = 0 → (J p).val = p.val) ∧
      (∀ p : Z, (2 ≤ ‖(ΨZ p).val.1.1‖ ∨ 2 ≤ ‖(ΨZ p).val.1.2‖) →
        (J p).val = p.val)

/-- Transfer the already proved reference product through the supplied exact chart.
The chart and placement laws are explicit here; the original consumer must supply them. -/
theorem exists_placedCP3 {X L : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace L] {Z : Set X} (ΨZ : Z ≃ₜ Body) (Ψlow : L ≃ₜ Box)
    (jl : L → X) (hc : Continuous jl) (hi : Function.Injective jl)
    (hz : ∀ x, jl x ∈ Z)
    (hl : ∀ x, (ΨZ ⟨jl x, hz x⟩).val = (Ψlow x).val) :
    placedCP3Conclusion ΨZ Ψlow jl := by
  obtain ⟨_, _, _, _, r, _, hb, hbot, hoff, hwall⟩ := boxCP3Target_holds
  let : CompactSpace Box := isCompact_iff_compactSpace.mp
    ActualPairBoxChartTools.isCompact_box
  let : CompactSpace L := Ψlow.symm.compactSpace
  let e : L ≃ₜ range jl := (Equiv.ofInjective jl hi).toHomeomorphOfContinuousClosed
    (hc.subtype_mk _) (hc.subtype_mk _).isClosedMap
  let J : Z ≃ₜ range jl := ΨZ.trans (r.trans (Ψlow.symm.trans e))
  have hval (p : Z) : (J p).val = jl (Ψlow.symm (r (ΨZ p))) := rfl
  have hfix (p : Z) (hr : (r (ΨZ p)).val = (ΨZ p).val) : (J p).val = p.val := by
    let x := Ψlow.symm (r (ΨZ p))
    have he : ΨZ ⟨jl x, hz x⟩ = ΨZ p := by
      apply Subtype.ext
      exact (hl x).trans ((congrArg (fun q : Box => (q : Pt))
        (Ψlow.apply_symm_apply (r (ΨZ p)))).trans hr)
    exact congrArg (fun q : Z => (q : X)) (ΨZ.injective he)
  exact ⟨r, hb, hbot, hoff, J, hval, fun p hp => hfix p (hbot _ hp),
    fun p hp => hfix p (hoff _ hp), fun p hp => hfix p (hwall _ hp)⟩

#print axioms exists_placedCP3
end Poincare4D.ActualBoxCP3Transfer
