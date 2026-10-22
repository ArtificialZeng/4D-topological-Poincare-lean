import InteriorCorridorTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.InteriorCorridorField
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap NativeRelativeCriticalSwap.NativeLocalRateCutoff
open ActualGlobalSpatialFamilyField ActualUnconditionalSpatialFamilyField
open InteriorCorridorTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- First cutoff yields a compact BUFFER B with K inside its actual open
interior. This uses the open nonzero locus, not openness of the level set 1. -/
theorem exists_compact_buffer
    (K O : Set (CappedCylinder (U:Set P))) (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K⊆O) :
    ∃ B : Set (CappedCylinder (U:Set P)),IsCompact B ∧ K⊆interior B ∧ B⊆O := by
  obtain ⟨β,hs,hb,hone,hc,hsub⟩ := exists_compact_cutoff nativeModel K O hK hO hKO
  refine ⟨tsupport β,hc,?_,hsub⟩
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  have hn : β x≠0 := by rw [hone x hx];norm_num
  have he : ∀ᶠ y in 𝓝 x,β y≠0 := hs.continuous.continuousAt.eventually_ne hn
  filter_upwards [he] with y hy
  exact subset_tsupport β hy

/-- Actual native interior seed on the compact buffer. The existing local
right-inverse and constrained partition suppliers are used directly. Boundary
regularity is required nowhere; sigma compactness is DERIVED from D₀. -/
theorem exists_buffer_seed (D₀ : OriginalMorseData U g f₀ f₁)
    (B O : Set (CappedCylinder (U:Set P))) (hB : IsCompact B) (hBO : B⊆O)
    (hInt : ∀ x∈O,nativeModel.IsInteriorPoint x)
    (hReg : ∀ x∈O,¬IsCriticalPointAt nativeModel g x) :
    ∃ Y : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x,
      ContMDiff nativeModel nativeModel.tangent ∞
        (fun x=>(⟨x,Y x⟩ : TangentBundle nativeModel _)) ∧
      ∀ x∈B,(mfderiv nativeModel 𝓘(ℝ,ℝ) g x (Y x) : ℝ)= -1 := by
  let W := CappedCylinder (U:Set P)
  let H : W×ℝ→ℝ := fun z=>g z.1
  let J : Set (W×ℝ) := B×ˢ({0}:Set ℝ)
  have hH : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H := D₀.smooth.comp contMDiff_fst
  letI : SigmaCompactSpace W := sigmaCompactSpace_of_compact_sublevels D₀.sublevels
  have hl : ∀ z∈J,LocalSpatialFieldAt U H z := by
    intro z hz
    exact interior_local_spatial_field U H hH z (hInt z.1 (hBO hz.1))
      (hReg z.1 (hBO hz.1))
  obtain ⟨S⟩ := spatial_family_field_of_local_inputs U H J (hB.prod isCompact_singleton) hl
  let Y : (x:W)→TangentSpace nativeModel x := fun x=>S.V (x,0)
  refine ⟨Y,S.smooth.comp (contMDiff_id.prodMk contMDiff_const),?_⟩
  intro x hx
  exact S.rate (x,0) ⟨hx,mem_singleton 0⟩

/-- TRUE field checkpoint. The second cutoff is one on the whole compact
buffer; thus the NEGATED seed has exact positive rate on its OPEN interior.
The resulting actual compact support lies in the prescribed interior O. -/
theorem interiorCorridorUnitFieldTarget_holds :
    interiorCorridorUnitFieldTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀ K hK O hO hKO hInt hReg
  obtain ⟨B,hB,hKB,hBO⟩ := exists_compact_buffer K O hK hO hKO
  obtain ⟨Y,hY,hYr⟩ := exists_buffer_seed D₀ B O hB hBO hInt hReg
  obtain ⟨φ,hφ,hφbounds,hφone,hφc,hφO⟩ := exists_compact_cutoff nativeModel B O hB hO hBO
  let V : (x:CappedCylinder (U:Set P))→TangentSpace nativeModel x := fun x=>(-φ x) • Y x
  have hs : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x=>(⟨x,V x⟩ : TangentBundle nativeModel _)) := hφ.neg.smul_section (I:=nativeModel) (F:=Euclidean4×EuclideanSpace ℝ (Fin 1))
        (V:=fun x : CappedCylinder (U:Set P)=>TangentSpace nativeModel x) (s:=Y) hY
  have hsup : tsupport V⊆tsupport φ := by
    apply closure_minimal ?_ (isClosed_tsupport φ)
    intro x hx
    apply subset_tsupport φ
    intro hz
    apply hx
    change (-φ x) • Y x=0
    rw [hz,neg_zero,zero_smul]
  have hVcompact : IsCompact (tsupport V) := hφc.of_isClosed_subset (isClosed_tsupport V) hsup
  have hunit : ∀ x∈interior B,(mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V x) : ℝ)=1 := by
    intro x hx
    change (mfderiv nativeModel 𝓘(ℝ,ℝ) g x ((-φ x) • Y x) : ℝ)=1
    rw [map_smul,hφone x (interior_subset hx),hYr x (interior_subset hx)]
    norm_num
  have hend : range (bottom (U:Set P))∪range (top (U:Set P))⊆(tsupport φ)ᶜ := by
    intro x hx ht
    have hi := hInt x (hφO ht)
    apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp hi
    change x∈nativeModel.boundary (CappedCylinder (U:Set P))
    rw [CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]
    exact hx
  refine ⟨{
    V := V
    smooth := hs
    compact := hVcompact
    support := hsup.trans hφO
    N := interior B
    openN := isOpen_interior
    contains := hKB
    subset := interior_subset.trans hBO
    unitNative := hunit
    unitFive := ?_
    endOpen := (tsupport φ)ᶜ
    openEnd := (isClosed_tsupport φ).isOpen_compl
    containsEnds := hend
    zeroEnds := ?_ }⟩
  · intro x hx
    rw [toFiveField_rate g D₀.smooth]
    change (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V x) : ℝ)=1
    exact hunit x hx
  · intro x hx
    change (-φ x) • Y x=0
    rw [image_eq_zero_of_notMem_tsupport hx,neg_zero,zero_smul]

#print axioms interiorCorridorUnitFieldTarget_holds
end Poincare4D.InteriorCorridorField
