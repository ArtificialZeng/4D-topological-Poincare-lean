import CompactBandPatch

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.CompactBandField
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap RegularLevelSmoothTransport VariableRateSpeedTargets PrescribedBandTargets CompactBandTargets CompactBandPatch PrescribedBandField
open ActualNativeRegularSlabProducts NativeFlow NativeBoundaryFlow
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- Reusable autonomous assembly for ANY actual old slab field and two
internally produced whole-compact patches. No new completeness pipeline. -/
theorem assemble {lo hi : ℝ} {K0 K1 : Set (CappedCylinder (U:Set P))}
    {X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x}
    {O0 O1 : Set (CappedCylinder (U:Set P))} (V : SlabField g lo hi)
    (h : CompactRooms g lo hi K0 K1 X0 X1 O0 O1)
    (A0 : CompactNormalizedPatch g K0 X0 O0) (A1 : CompactNormalizedPatch g K1 X1 O1) :
    Nonempty (CompactPlacement g lo hi K0 K1 X0 X1 O0 O1) := by
  have hz1 : ∀x∈O0,A1.p x=0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    exact disjoint_left.mp h.disjoint hx (A1.support ht)
  have hz0 : ∀x∈O1,A0.p x=0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    exact disjoint_left.mp h.disjoint (A0.support ht) hx
  let Y : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x :=
    fun x=>A0.p x • A0.Z x+A1.p x • A1.Z x+(1-A0.p x-A1.p x) • V.V x
  have hs : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x=>(⟨x,Y x⟩ : TangentBundle nativeModel _)) :=
    ((A0.smoothP.smul_section (I:=nativeModel) (F:=Euclidean4×EuclideanSpace ℝ (Fin 1))
      (V:=fun x : CappedCylinder (U:Set P)=>TangentSpace nativeModel x) (s:=A0.Z) A0.smoothZ).add_section
      (A1.smoothP.smul_section (I:=nativeModel) (F:=Euclidean4×EuclideanSpace ℝ (Fin 1))
        (V:=fun x : CappedCylinder (U:Set P)=>TangentSpace nativeModel x) (s:=A1.Z) A1.smoothZ)).add_section
      (((contMDiff_const.sub A0.smoothP).sub A1.smoothP).smul_section (I:=nativeModel)
        (F:=Euclidean4×EuclideanSpace ℝ (Fin 1))
        (V:=fun x : CappedCylinder (U:Set P)=>TangentSpace nativeModel x) (s:=V.V) V.smooth)
  let K := tsupport A0.p∪tsupport A1.p
  have hK : IsCompact K := A0.compact.union A1.compact
  have hKO : K⊆O0∪O1 := union_subset_union A0.support A1.support
  have hsame : ∀x,x∉K→Y x=V.V x := by
    intro x hx
    have h0 : A0.p x=0 := image_eq_zero_of_notMem_tsupport (fun ht=>hx (Or.inl ht))
    have h1 : A1.p x=0 := image_eq_zero_of_notMem_tsupport (fun ht=>hx (Or.inr ht))
    dsimp [Y]
    rw [h0,h1]
    simp
  have hsup : tsupport Y⊆K∪tsupport V.V := by
    apply closure_minimal ?_ (hK.union V.compact).isClosed
    intro x hx
    by_contra hn
    have hy := hsame x (fun ht=>hn (Or.inl ht))
    have hv : V.V x=0 := image_eq_zero_of_notMem_tsupport (fun ht=>hn (Or.inr ht))
    exact hx (hy.trans hv)
  have hr0 : ∀x∈tsupport A0.p,
      NormedSpace.fromTangentSpace (g x) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (A0.Z x))= -1 ∧
      NormedSpace.fromTangentSpace (g x) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V.V x))= -1 := by
    intro x hx
    have hb := h.band0 x (A0.support hx)
    exact ⟨normalized_rate A0 h.positive0 x hx,V.rate x ⟨hb.1.le,hb.2.le⟩⟩
  have hr1 : ∀x∈tsupport A1.p,
      NormedSpace.fromTangentSpace (g x) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (A1.Z x))= -1 ∧
      NormedSpace.fromTangentSpace (g x) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V.V x))= -1 := by
    intro x hx
    have hb := h.band1 x (A1.support hx)
    exact ⟨normalized_rate A1 h.positive1 x hx,V.rate x ⟨hb.1.le,hb.2.le⟩⟩
  have hrate : ∀x,NormedSpace.fromTangentSpace (g x) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (Y x))=
      NormedSpace.fromTangentSpace (g x) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V.V x)) := by
    intro x
    have he : NormedSpace.fromTangentSpace (g x) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (Y x))=
        A0.p x*NormedSpace.fromTangentSpace (g x) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (A0.Z x))+
        A1.p x*NormedSpace.fromTangentSpace (g x) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (A1.Z x))+
        (1-A0.p x-A1.p x)*NormedSpace.fromTangentSpace (g x) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V.V x)) := by
      let L : TangentSpace nativeModel x→L[ℝ]ℝ :=
        (NormedSpace.fromTangentSpace (g x)).toContinuousLinearMap.comp (mfderiv nativeModel 𝓘(ℝ,ℝ) g x)
      change L (A0.p x • A0.Z x+A1.p x • A1.Z x+(1-A0.p x-A1.p x) • V.V x)=
        A0.p x*L (A0.Z x)+A1.p x*L (A1.Z x)+(1-A0.p x-A1.p x)*L (V.V x)
      simp only [map_add,map_smul,smul_eq_mul]
    rw [he]
    by_cases h0 : A0.p x=0
    · rw [h0]
      by_cases h1 : A1.p x=0
      · simp [h1]
      · obtain ⟨hz,hv⟩ := hr1 x (subset_tsupport A1.p h1)
        rw [hz,hv]
        ring
    · have ht := subset_tsupport A0.p h0
      rw [hz1 x (A0.support ht)]
      obtain ⟨hz,hv⟩ := hr0 x ht
      rw [hz,hv]
      ring
  have hend : range (bottom (U:Set P))∪range (top (U:Set P))⊆Kᶜ := by
    intro x hx ht
    have hint : nativeModel.IsInteriorPoint x := by
      rcases hKO ht with h0 | h1
      · exact h.interior0 x h0
      · exact h.interior1 x h1
    apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp hint
    change x∈nativeModel.boundary (CappedCylinder (U:Set P))
    rw [CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]
    exact hx
  refine ⟨{
    old:=V
    new:={
      V:=Y,smooth:=hs,
      compact:=(hK.union V.compact).of_isClosed_subset (isClosed_tsupport Y) hsup,
      rate:=fun x hx=>(hrate x).trans (V.rate x hx),bounds:=?_,tangent:=?_},
    patch:=K,compactPatch:=hK,subsetPatch:=hKO,unchanged:=hsame,rateIdentity:=hrate,endRoom:=Kᶜ,
    openEnd:=hK.isClosed.isOpen_compl,containsEnds:=hend,unchangedEnds:=hsame,
    H0:=A0.H,H1:=A1.H,open0:=A0.openH,open1:=A1.openH,
    contains0:=A0.contains,contains1:=A1.contains,subset0:=A0.subset,subset1:=A1.subset,
    normalized0:=?_,normalized1:=?_}⟩
  · intro x
    change (-1:ℝ)≤NormedSpace.fromTangentSpace (g x) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (Y x)) ∧
      NormedSpace.fromTangentSpace (g x) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (Y x))≤(0:ℝ)
    rw [hrate x]
    exact V.bounds x
  · intro x hx
    rw [hsame x (hend hx)]
    exact V.tangent x hx
  · intro x hx
    change Y x=(modelSpeed g X0 x)⁻¹ • X0 x
    have ht : x∈tsupport A0.p := subset_tsupport A0.p (by change A0.p x≠0;rw [A0.one x hx];norm_num)
    dsimp [Y]
    rw [A0.one x hx,hz1 x (A0.subset hx)]
    simpa using A0.normalized x ht
  · intro x hx
    change Y x=(modelSpeed g X1 x)⁻¹ • X1 x
    have ht : x∈tsupport A1.p := subset_tsupport A1.p (by change A1.p x≠0;rw [A1.one x hx];norm_num)
    dsimp [Y]
    rw [A1.one x hx,hz0 x (A1.subset hx)]
    simpa using A1.normalized x ht

/-- Raw original-data terminal: actual finite compact cutoffs and both
normalized patches are produced internally, with no nonempty premise. -/
theorem compactPrescribedBandFieldTarget_holds :
    compactPrescribedBandFieldTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀ lo hi hlo R K0 K1 X0 X1 O0 O1 h
  obtain ⟨V⟩ := PrescribedBandField.exists_base D₀ R
  obtain ⟨A0⟩ := exists_normalized_patch D₀ K0 X0 h.smooth0 O0 h.compact0 h.open0 h.subset0 h.positive0
  obtain ⟨A1⟩ := exists_normalized_patch D₀ K1 X1 h.smooth1 O1 h.compact1 h.open1 h.subset1 h.positive1
  exact assemble V h A0 A1

#print axioms assemble
#print axioms compactPrescribedBandFieldTarget_holds
end Poincare4D.CompactBandField
