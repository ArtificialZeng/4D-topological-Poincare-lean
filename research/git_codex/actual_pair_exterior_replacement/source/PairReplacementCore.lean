import PairReplacementDef
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPairExteriorReplacement
open Set Topology Geometric23Cancellation StandardPair ActualBoxCP3Transfer

/-- The literal preimage in S of a subset Z contained in S, with both point laws. -/
def insideEquiv {W : Type} [TopologicalSpace W] (S Z : Set W) (hZS : Z ⊆ S) :
    ({x : S | x.val ∈ Z} : Set S) ≃ₜ Z where
  toFun x := ⟨x.val.val,x.property⟩
  invFun z := ⟨⟨z.val,hZS z.property⟩,z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem body_height (p : Body) : -1 ≤ p.val.2 := by
  rcases p.property with (hb | h2) | h3
  · exact hb.1.1
  · exact le_trans (by norm_num) h2.1
  · exact le_trans (by norm_num) h3.1

/-- Transport and paste the SAME placed CP3 map inside S. The original consumer
supplies compactness, containment, and openness, rather than assuming extension. -/
theorem extend_placedCP3 {W L : Type} [TopologicalSpace W] [T2Space W]
    [TopologicalSpace L] (S : Set W) {Z : Set W}
    (ΨZ : Z ≃ₜ Body) (Ψlow : L ≃ₜ Box) (jl : L → W)
    (hZS : Z ⊆ S) (hZ : IsCompact Z) (hlZ : range jl ⊆ Z)
    (hopen : IsOpen {x : S | ∃ hz : x.val ∈ Z,
      -1 < (ΨZ ⟨x.val,hz⟩).val.2 ∧ ‖(ΨZ ⟨x.val,hz⟩).val.1.1‖ < 2 ∧
        ‖(ΨZ ⟨x.val,hz⟩).val.1.2‖ < 2})
    (hCP3 : placedCP3Conclusion ΨZ Ψlow jl) :
    exteriorReplacementConclusion S ΨZ Ψlow jl := by
  classical
  obtain ⟨r, hb, hbot, hoff, J, hval, hJbot, hJoff, hJwall⟩ := hCP3
  let ZS : Set S := {x | x.val ∈ Z}
  let LS : Set S := {x | x.val ∈ range jl}
  let O : Set S := {x | ∃ hz : x.val ∈ Z,
      -1 < (ΨZ ⟨x.val,hz⟩).val.2 ∧ ‖(ΨZ ⟨x.val,hz⟩).val.1.1‖ < 2 ∧
        ‖(ΨZ ⟨x.val,hz⟩).val.1.2‖ < 2}
  let eZ := insideEquiv S Z hZS
  let eL := insideEquiv S (range jl) (hlZ.trans hZS)
  let JS : ZS ≃ₜ LS := eZ.trans (J.trans eL.symm)
  let : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
  let : CompactSpace ZS := eZ.symm.compactSpace
  have hcZS : IsCompact ZS := isCompact_iff_compactSpace.mpr inferInstance
  have hLS : LS ⊆ ZS := fun x hx => hlZ hx
  have hOS : O ⊆ ZS := fun x hx => hx.choose
  have hfix (z : ZS) (hz : z.val ∉ O) : (JS z).val = z.val := by
    apply Subtype.ext
    change (J (eZ z)).val = z.val.val
    have hn : ¬ (-1 < (ΨZ (eZ z)).val.2 ∧
        ‖(ΨZ (eZ z)).val.1.1‖ < 2 ∧ ‖(ΨZ (eZ z)).val.1.2‖ < 2) :=
      fun h => hz ⟨z.property,h⟩
    by_cases ht : -1 < (ΨZ (eZ z)).val.2
    · by_cases ha : ‖(ΨZ (eZ z)).val.1.1‖ < 2
      · exact hJwall _ (Or.inr (le_of_not_gt (fun hc => hn ⟨ht,ha,hc⟩)))
      · exact hJwall _ (Or.inl (le_of_not_gt ha))
    · exact hJbot _ (le_antisymm (le_of_not_gt ht) (body_height _))
  obtain ⟨K, hKZ, hKoff⟩ := CompactPieceReplacement.compactPieceReplacementTarget_holds
    ZS LS O hcZS hLS hopen hOS JS hfix
  refine ⟨r,hb,hbot,hoff,J,hval,hJbot,hJoff,hJwall,K,?_,?_⟩
  · intro z hs
    exact congrArg (fun x : S => x.val) (hKZ ⟨⟨z.val,hs⟩,z.property⟩)
  · intro x hx
    exact congrArg (fun x : S => x.val) (hKoff x hx)

#print axioms extend_placedCP3
end Poincare4D.ActualPairExteriorReplacement
