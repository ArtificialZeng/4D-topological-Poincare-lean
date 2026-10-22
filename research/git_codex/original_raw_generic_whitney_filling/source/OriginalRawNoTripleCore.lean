import ProtectedNoTripleStep

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval Classical
namespace Poincare4D.OriginalRawGenericWhitneyFilling
open WholeWhitneyCollar CollarFillingInsertion ManifoldRelativeImmersion ActualCollarImmersionBridge
open ActualImmersionSelfPairs ActualFiniteTripleExclusion
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Execute actual triple exclusion on the ACTUAL CP1 map and its actual
embedded carrier, retaining all original producer choices and concatenating
the actual relative homotopies on the original Lens. -/
theorem originalRawNoTripleWhitneyFillingTarget_holds : originalRawNoTripleWhitneyFillingTarget := by
  intro X _ _ _ _ r s O T Q S a b A D hD
  obtain ⟨C,E,hE,F,hFL,hFR,N,hNo,hNf,hNC,hagree,d,hd,hdimm,hdint,hdtrans,
    _hdpairs,_hdswap,_hdimages,K,hK,hKf,hKN,hKemb,hdC,_hdleft,_hdright,H,hHend,hHfix⟩ :=
    originalRawGenericFinal X r s O T Q S a b A D hD
  obtain ⟨γ,hγ,hγimm,hγint,hγtrans,hrep,hγnone,hγpairs,hγswap,hγimages⟩ :=
    protected_collar_no_triple_step d hd hdimm hdint hdtrans C.map K hK hKf hKemb hdC
  obtain ⟨_hγ,Cγ,_hCγ,_hCγU,_hgγ,G,hGend,hGfix⟩ := hrep
  have hGprotected : ∀ t z, z∈K → G (t,planeCoordinates.symm z)=d (planeCoordinates.symm z) := by
    intro t z hz
    apply hGfix
    intro hu
    apply hu.2
    change planeCoordinates (planeCoordinates.symm z)∈K
    simpa only [planeCoordinates.apply_symm_apply] using hz
  have hγC : ∀ z∈K, γ (planeCoordinates.symm z)=C.map z := by
    intro z hz
    exact ((hGend _).2).symm.trans ((hGprotected 1 z hz).trans (hdC z hz))
  let dL : C(Lens,X) := ⟨fun z=>d (planeCoordinates.symm z.val),
    hd.continuous.comp (planeCoordinates.symm.continuous.comp continuous_subtype_val)⟩
  let γL : C(Lens,X) := ⟨fun z=>γ (planeCoordinates.symm z.val),
    hγ.continuous.comp (planeCoordinates.symm.continuous.comp continuous_subtype_val)⟩
  let G₀ : C(unitInterval×Lens,X) := G.comp
    ⟨fun p=>(p.1,planeCoordinates.symm p.2.val),continuous_fst.prodMk
      (planeCoordinates.symm.continuous.comp (continuous_subtype_val.comp continuous_snd))⟩
  let H₀ : ContinuousMap.Homotopy F dL :=
    { toContinuousMap:=H, map_zero_left:=fun z=>(hHend z).1, map_one_left:=fun z=>(hHend z).2 }
  let H₁ : ContinuousMap.Homotopy dL γL :=
    { toContinuousMap:=G₀, map_zero_left:=fun z=>(hGend _).1, map_one_left:=fun z=>(hGend _).2 }
  refine ⟨C,E,hE,F,hFL,hFR,N,hNo,hNf,hNC,hagree,γ,hγ,hγimm,hγint,hγtrans,hγnone,
    no_three_preimages_of_empty_selfTriples γ _ hγnone,hγpairs,hγswap,hγimages,
    K,hK,hKf,hKN,hKemb,hγC,?_,?_,(H₀.trans H₁).toContinuousMap,?_,?_⟩
  · intro t
    exact (hγC _ (interior_subset (hKf ((lens_frontier_iff (lensDiam t)).mpr (Or.inl rfl))))).trans
      (C.left t t.property)
  · intro t
    exact (hγC _ (interior_subset (hKf ((lens_frontier_iff (lensUpper t)).mpr (Or.inr rfl))))).trans
      (C.right t t.property)
  · intro z
    exact ⟨(H₀.trans H₁).map_zero_left z,(H₀.trans H₁).map_one_left z⟩
  · intro t z hz
    change (H₀.trans H₁) (t,z)=F z
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hHfix _ z hz
    · exact (hGprotected _ z.val (interior_subset hz)).trans
        (((hHend z).2).symm.trans (hHfix 1 z hz))

end Poincare4D.OriginalRawGenericWhitneyFilling
