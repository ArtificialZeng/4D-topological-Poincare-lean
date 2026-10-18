import ActualBothStrongDeformations
import ActualWPackage
import ControlledExhaustion

/-! Feed the actual end-fixed deformations into simultaneous end control.
Exactly one original-hypotheses cap is selected. The two relative homotopies
retain their id-to-retraction direction in every StepControl clause. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ProperStrongEndControl
open Set Topology DifferentialGeometry.Topology
open ProperCobordism ProperEndExhaustion ActualProductConsumer
open scoped ContinuousMap
universe u

/-- Both exact, end-fixed proper deformations on one actual W, together with
its derived topology and a compact exhaustion controlling these SAME maps. -/
theorem exists_actual_strong_controlled_ends
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ U : TopologicalSpace.Opens ({p}ᶜ : Set M),
      (U : Set ({p}ᶜ : Set M)).Nonempty ∧ Nonempty (U ≃ₜ Euclidean4) ∧
      (∃ b : Disk 4 → ({p}ᶜ : Set M), IsClosedEmbedding b ∧
        b '' diskInterior 4 = (U : Set ({p}ᶜ : Set M)) ∧
        ∃ φ : OpenPartialHomeomorph ({p}ᶜ : Set M) Euclidean4,
          φ.source = (U : Set ({p}ᶜ : Set M)) ∧ φ.target = UnitCap Euclidean4) ∧
      ContractibleSpace (CappedCylinder (U : Set ({p}ᶜ : Set M))) ∧
      SimplyConnectedSpace (CappedCylinder (U : Set ({p}ᶜ : Set M))) ∧
      SimplyConnectedAtInfinity (CappedCylinder (U : Set ({p}ᶜ : Set M))) ∧
      ∃ (r : C(CappedCylinder (U : Set ({p}ᶜ : Set M)),({p}ᶜ : Set M)))
        (s : C(CappedCylinder (U : Set ({p}ᶜ : Set M)),U))
        (R : (ContinuousMap.id (CappedCylinder (U : Set ({p}ᶜ : Set M)))).HomotopyRel
          ((bottom (U : Set ({p}ᶜ : Set M))).comp r) (range (bottom (U : Set ({p}ᶜ : Set M)))))
        (S : (ContinuousMap.id (CappedCylinder (U : Set ({p}ᶜ : Set M)))).HomotopyRel
          ((top (U : Set ({p}ᶜ : Set M))).comp s) (range (top (U : Set ({p}ᶜ : Set M)))))
        (E : CompactExhaustion (CappedCylinder (U : Set ({p}ᶜ : Set M)))),
        r.comp (bottom (U : Set ({p}ᶜ : Set M))) = ContinuousMap.id ({p}ᶜ : Set M) ∧
        s.comp (top (U : Set ({p}ᶜ : Set M))) = ContinuousMap.id U ∧
        IsProperMap (bottom (U : Set ({p}ᶜ : Set M))) ∧
        IsProperMap (top (U : Set ({p}ᶜ : Set M))) ∧
        IsProperMap r ∧ IsProperMap s ∧ IsProperMap R ∧ IsProperMap S ∧
        ∀ n, StepControl (bottom (U : Set ({p}ᶜ : Set M))) (top (U : Set ({p}ᶜ : Set M)))
          R.toHomotopy.toContinuousMap S.toHomotopy.toContinuousMap (E n) (E (n+1)) := by
  obtain ⟨U,hU,hUn,⟨b,hb,hbU,φ,hφs,hφt⟩,
    ⟨r,R,hrb,hi,hr,hR⟩,⟨s,S,hst,hj,hs,hS⟩⟩ := exists_actual_both_strong_deformations h p
  let Uo : TopologicalSpace.Opens ({p}ᶜ : Set M) := ⟨U,hU⟩
  let L := (ContinuousMap.Homotopy.refl (ContinuousMap.id ({p}ᶜ : Set M))).cast hrb.symm rfl
  let T := (ContinuousMap.Homotopy.refl (ContinuousMap.id U)).cast hst.symm rfl
  have hT : IsProperMap T := isProperMap_snd_of_compactSpace
  let : ContractibleSpace ({p}ᶜ : Set M) :=
    contractibleSpace_compl_singleton_of_homotopyEquiv_sphere4 h p
  let e : CappedCylinder U ≃ₕ ({p}ᶜ : Set M) := {
    toFun := r
    invFun := bottom U
    left_inv := ⟨R.toHomotopy.symm⟩
    right_inv := ⟨L⟩ }
  have hc : ContractibleSpace (CappedCylinder U) := e.contractibleSpace
  let : ContractibleSpace (CappedCylinder U) := hc
  have hsc : SimplyConnectedSpace (CappedCylinder U) := inferInstance
  have hP : SimplyConnectedAtInfinity ({p}ᶜ : Set M) :=
    simplyConnectedAtInfinity_compl_singleton_of_homotopyEquiv_sphere4 h p
  have hW : SimplyConnectedAtInfinity (CappedCylinder U) :=
    ProperEndTransport.simplyConnectedAtInfinity_of_proper_domination r (bottom U) hr hi
      R.toHomotopy.symm (proper_homotopy_symm R.toHomotopy hR) hP
  have hQ : SimplyConnectedAtInfinity U :=
    ProperEndTransport.simplyConnectedAtInfinity_of_proper_domination (top U) s hj hs T hT hW
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) :=
    TopologicalSpace.Opens.instChartedSpace (s := ⟨{p}ᶜ,isOpen_compl_singleton⟩)
  let : LocallyCompactSpace ({p}ᶜ : Set M) :=
    ChartedSpace.locallyCompactSpace Euclidean4 ({p}ᶜ : Set M)
  let : LocallyCompactSpace (CappedCylinder U) := (isOpen_capped hU).locallyCompactSpace
  let : SecondCountableTopology M := secondCountableTopology_of_homotopyEquiv_sphere4 h
  obtain ⟨E,_,hE⟩ := exists_controlled_exhaustion (bottom U) (top U) hi hj
    R.toHomotopy.toContinuousMap S.toHomotopy.toContinuousMap hR hS hW hP hQ
    (CompactExhaustion.choice (CappedCylinder U))
  exact ⟨Uo,hUn,⟨capHomeomorph U φ hφs hφt⟩,⟨b,hb,hbU,φ,hφs,hφt⟩,
    hc,hsc,hW,r,s,R,S,E,hrb,hst,hi,hj,hr,hs,hR,hS,hE⟩

end Poincare4D.ProperStrongEndControl
