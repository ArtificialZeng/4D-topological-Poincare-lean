import ControlledExhaustion
import ActualWPackage

/-! Instantiate the simultaneous end control on the SAME actual capped W
constructed from the original homotopy-four-sphere hypotheses. These are
compact cofinal neighborhoods, not yet regular Morse neighborhoods. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
namespace Poincare4D.ProperEndExhaustion
open ProperCobordism ActualProductConsumer
universe u

/-- The actual original cobordism admits the five simultaneous end controls
at every consecutive stage, with actual proper end inverses retained. -/
theorem exists_actual_controlled_ends
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ U : TopologicalSpace.Opens ({p}ᶜ : Set M), Nonempty (U ≃ₜ Euclidean4) ∧
      ContractibleSpace (CappedCylinder (U : Set ({p}ᶜ : Set M))) ∧
      ∃ (r : C(CappedCylinder (U : Set ({p}ᶜ : Set M)),({p}ᶜ : Set M)))
        (s : C(CappedCylinder (U : Set ({p}ᶜ : Set M)),U))
        (L : (r.comp (bottom (U : Set ({p}ᶜ : Set M)))).Homotopy
          (ContinuousMap.id ({p}ᶜ : Set M)))
        (R : ((bottom (U : Set ({p}ᶜ : Set M))).comp r).Homotopy
          (ContinuousMap.id (CappedCylinder (U : Set ({p}ᶜ : Set M)))))
        (T : (s.comp (top (U : Set ({p}ᶜ : Set M)))).Homotopy (ContinuousMap.id U))
        (S : ((top (U : Set ({p}ᶜ : Set M))).comp s).Homotopy
          (ContinuousMap.id (CappedCylinder (U : Set ({p}ᶜ : Set M)))))
        (E : CompactExhaustion (CappedCylinder (U : Set ({p}ᶜ : Set M)))),
        IsProperMap (bottom (U : Set ({p}ᶜ : Set M))) ∧
        IsProperMap (top (U : Set ({p}ᶜ : Set M))) ∧
        IsProperMap r ∧ IsProperMap s ∧ IsProperMap L ∧ IsProperMap R ∧
        IsProperMap T ∧ IsProperMap S ∧
        ∀ n, StepControl (bottom (U : Set ({p}ᶜ : Set M)))
          (top (U : Set ({p}ᶜ : Set M))) R.toContinuousMap S.toContinuousMap
          (E n) (E (n+1)) := by
  obtain ⟨U,_,hUe,hcontract,_,hsci,hends,_⟩ := exists_actual_W_package h p
  obtain ⟨⟨r,L,R,hi,hr,hL,hR⟩,⟨s,T,S,hj,hs,hT,hS⟩⟩ := hends
  have hP : SimplyConnectedAtInfinity ({p}ᶜ : Set M) :=
    simplyConnectedAtInfinity_compl_singleton_of_homotopyEquiv_sphere4 h p
  have hU : SimplyConnectedAtInfinity U :=
    ProperEndTransport.simplyConnectedAtInfinity_of_proper_domination
      (top (U : Set ({p}ᶜ : Set M))) s hj hs T hT hsci
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) :=
    TopologicalSpace.Opens.instChartedSpace (s := ⟨{p}ᶜ,isOpen_compl_singleton⟩)
  let : LocallyCompactSpace ({p}ᶜ : Set M) :=
    ChartedSpace.locallyCompactSpace Euclidean4 ({p}ᶜ : Set M)
  let : LocallyCompactSpace (CappedCylinder (U : Set ({p}ᶜ : Set M))) :=
    (isOpen_capped U.isOpen).locallyCompactSpace
  let : SecondCountableTopology M := secondCountableTopology_of_homotopyEquiv_sphere4 h
  obtain ⟨E,_,hE⟩ := exists_controlled_exhaustion
    (bottom (U : Set ({p}ᶜ : Set M))) (top (U : Set ({p}ᶜ : Set M))) hi hj
    R.toContinuousMap S.toContinuousMap hR hS hsci hP hU
    (CompactExhaustion.choice (CappedCylinder (U : Set ({p}ᶜ : Set M))))
  exact ⟨U,hUe,hcontract,r,s,L,R,T,S,E,hi,hj,hr,hs,hL,hR,hT,hS,hE⟩

end Poincare4D.ProperEndExhaustion
