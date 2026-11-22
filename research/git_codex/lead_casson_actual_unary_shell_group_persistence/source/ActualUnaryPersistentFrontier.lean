import ActualUnaryPuncturedInjection
import ActualEndPuncturedControl

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Function Topology
open scoped unitInterval
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)
open CassonDesignRealization.ArbitraryTree (actualRegions)
open CoreCassonTarget (NoTerminalVertices)
open ActualStableStage (definingData)
open CorrectedPresentation (actualRegularLocus)
open ActualSignedRamifiedDesignBridge (Parameters)
open ActualDesignDatum
open ActualDesignComplement (standardEnds)
open ActualDesignComponents (componentRel)

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private theorem innerPeripheral_has_nontrivial :
    ∃ g : FundamentalGroup InnerBoundaryParameters innerPeripheralBase, g ≠ 1 := by
  let p := innerPeripheralBase
  let w := AddCircle.windingNumberIso p.1
  let g := w.symm (Multiplicative.ofAdd (1 : ℤ))
  have h : g ≠ 1 := by
    intro hg
    have he := w.apply_symm_apply (Multiplicative.ofAdd (1 : ℤ))
    change w g = _ at he
    rw [hg,map_one] at he
    have hz := congrArg Multiplicative.toAdd he
    norm_num at hz
  let s : C(Real.Angle,InnerBoundaryParameters) := ⟨fun x => (x,p.2),continuous_id.prodMk continuous_const⟩
  let projection : C(InnerBoundaryParameters,Real.Angle) := ContinuousMap.fst
  refine ⟨FundamentalGroup.map s p.1 g,?_⟩
  · intro hg
    apply h
    have hs := fundamentalGroup_map_comp_apply s projection p.1 g
    change FundamentalGroup.map (ContinuousMap.id Real.Angle) p.1 g = _ at hs
    rw [unary_fundamentalGroup_map_id_apply] at hs
    exact hs.trans (by rw [hg,map_one])

/-- The exact persistent loop obstruction for an eventual unary tail.
The geometrically furnished based squares and the original outer meridian
orders are explicit hypotheses. The loops use the original quotient. -/
theorem not_regularEnd_of_unary_tail_amalgam
    {T : LevelTree} (hT : NoTerminalVertices T) (b : End T) (d : ℕ)
    (hu : UnarySignedTail T b d)
    (hleft : ∀ e, PathConnectedSpace (signedFiniteShell T b d e))
    (hright : ∀ k ≥ d, PathConnectedSpace (signedClosedShell T b k))
    (hP : ∀ e, UnaryClosedShellBasedPushout T b d e (hu (d+e) (by omega)))
    (hmer : ∀ (s : Bool) (k : ℤ), actualOuterMeridian s ^ k = 1 → k = 0) :
    (definingData T hT).q ((actualRegions T).branchPoint b) ∉ actualRegularLocus (definingData T hT) := by
  apply not_regularEnd_of_persistent_frontier_loops hT b
  intro a ha
  refine ⟨d,?_⟩
  intro n
  let k := max d n + 1
  have hdk : d < k := Nat.lt_succ_of_le (le_max_left _ _)
  have hnk : n < k := Nat.lt_succ_of_le (le_max_right _ _)
  let mark := signedClosedShellInnerMark T b k (hu k hdk.le)
  let z := mark innerPeripheralBase
  let f := signedClosedShellToPuncturedNeighborhood ha hu hdk
  have hfinj := signedClosedShell_pi1_injective_in_puncturedNeighborhood ha hu hdk hleft hright hP hmer z
  obtain ⟨g,hg⟩ := innerPeripheral_has_nontrivial
  let u := FundamentalGroup.map mark innerPeripheralBase g
  have hne : u ≠ 1 := by
    intro h
    apply hg
    exact signedClosedShellInnerMark_pi1_injective T b k (hu k hdk.le) (h.trans (map_one _).symm)
  obtain ⟨p,hp⟩ := Quotient.mk_surjective u.toPath
  have hpu : FundamentalGroup.fromPath ⟦p⟧ = u := by rw [hp]
  let p₁ := p.map f.continuous
  let p₂ := p₁.map continuous_subtype_val
  refine ⟨(f z).val,p₂,?_ ,?_⟩
  · intro t
    have hs := signedClosedShell_subset_signedPuncturedSource T b hnk (p t).property
    change (f (p t)).val ∈ signedPuncturedNeighborhood T b n a
    rw [signedClosedShellToPuncturedNeighborhood_read]
    change (p t).val ∈ Quot.mk (componentRel (standardEnds T)) ⁻¹' signedPuncturedNeighborhood T b n a
    rwa [signedPuncturedNeighborhood_preimage ha]
  · rintro ⟨H,hH⟩
    let J : p₁.Homotopy (.refl (f z)) :=
      { toFun := fun q => ⟨H q,hH q⟩
        continuous_toFun := H.continuous.subtype_mk _
        map_zero_left := fun t => Subtype.ext (H.apply_zero t)
        map_one_left := fun t => Subtype.ext (H.apply_one t)
        prop' := fun s t ht => Subtype.ext (H.eq_fst s ht) }
    have hnul : FundamentalGroup.map f z u = 1 := by
      rw [← hpu]
      exact congrArg FundamentalGroup.fromPath (Quotient.sound (show p₁.Homotopic (.refl (f z)) from ⟨J⟩))
    exact hne (hfinj (hnul.trans (map_one _).symm))

end Poincare4D.ActualFrontier
