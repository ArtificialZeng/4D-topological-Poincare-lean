import B2CCompactWindowBackgroundR3
import B2CBandFlowR3

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {g : W U → ℝ}
abbrev b2cNativeRateR3b (g : W U → ℝ) (V : (x : W U) → TangentSpace nativeModel x)
    (x : W U) : ℝ :=
  NormedSpace.fromTangentSpace (g x) ((mfderiv nativeModel 𝓘(ℝ,ℝ) g x) (V x))

omit [T2Space P] in
private theorem local_rate_smoothR3b (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    {V : (x : W U) → TangentSpace nativeModel x}
    {O : Set (W U)}
    (hV : ContMDiffOn nativeModel nativeModel.tangent ∞
      (fun x => (⟨x,V x⟩ : TangentBundle nativeModel (W U))) O) :
    ContMDiffOn nativeModel 𝓘(ℝ,ℝ) ∞ (b2cNativeRateR3b g V) O := by
  have ht := (hg.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn hV
  have hs : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun y : ModelProd ℝ ℝ => y.2) := by
    rw [← modelWithCornersSelf_prod]
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff
  exact (hs.comp (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ,ℝ)))).comp_contMDiffOn ht

/-- Preserve the direction of a smooth local descending field on a
compact set of regular interior points, with unit height drop there. -/
theorem native_background_normalizes_local_fieldR3b
    [SigmaCompactSpace (W U)] (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    {R K Oref : Set (W U)} (F : NativeRegularBackground U g R) (hK : IsCompact K)
    (V : (x : W U) → TangentSpace nativeModel x) (hOref : IsOpen Oref)
    (hV : ContMDiffOn nativeModel nativeModel.tangent ∞
      (fun x => (⟨x,V x⟩ : TangentBundle nativeModel (W U))) Oref)
    (hKOref : K ⊆ Oref) (hInterior : ∀ x ∈ Oref, nativeModel.IsInteriorPoint x)
    (hNeg : ∀ x ∈ K, b2cNativeRateR3b g V x < 0) :
    ∃ F' : NativeRegularBackground U g R, ∀ x ∈ K,
      F'.V x = (-b2cNativeRateR3b g V x)⁻¹ • V x := by
  let r := b2cNativeRateR3b g V
  have hr := local_rate_smoothR3b hg hV
  let N := Oref ∩ r ⁻¹' Iio 0
  have hN : IsOpen N := hr.continuousOn.isOpen_inter_preimage hOref isOpen_Iio
  have hKN : K ⊆ N := fun x hx => ⟨hKOref hx,hNeg x hx⟩
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) := nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  obtain ⟨O,hOo,hKO,hON,hOc⟩ := exists_open_between_and_isCompact_closure hK hN hKN
  obtain ⟨ν,hν0,hν1,hν01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed nativeModel
    (n := ⊤) hOo.isClosed_compl hK.isClosed
    (disjoint_left.mpr (fun _ h h' => h (hKO h')))
  obtain ⟨O₀,hO₀,hcO₀,hνO₀⟩ := eventually_nhdsSet_iff_exists.mp hν0
  obtain ⟨O₁,hO₁,hKO₁,hνO₁⟩ := eventually_nhdsSet_iff_exists.mp hν1
  let weight : W U → ℝ := fun x => ν x / (-r x)
  have hWeight : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ weight := by
    intro x
    by_cases hx : x ∈ N
    · exact (ν.contMDiff.contMDiffAt.div₀ (hr.contMDiffAt (hOref.mem_nhds hx.1)).neg (neg_ne_zero.mpr (ne_of_lt hx.2)))
    · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hxO : x ∉ O := fun h => hx (hON (subset_closure h))
      filter_upwards [hO₀.mem_nhds (hcO₀ hxO)] with y hy
      simp [weight,hνO₀ y hy]
  let V' (x : W U) : TangentSpace nativeModel x := weight x • V x + (1 - ν x) • F.V x
  have hSmooth₁ : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x => (⟨x,weight x • V x⟩ : TangentBundle nativeModel (W U))) := by
    intro x
    by_cases hx : x ∈ N
    · exact ContMDiffAt.smul_section (I := nativeModel)
        (F := Euclidean4 × EuclideanSpace ℝ (Fin 1))
        (V := fun x : W U => TangentSpace nativeModel x)
        hWeight.contMDiffAt (hV.contMDiffAt (hOref.mem_nhds hx.1))
    · have hzero : ContMDiff nativeModel nativeModel.tangent ∞
          (fun x => (⟨x,0⟩ : TangentBundle nativeModel (W U))) :=
        Bundle.contMDiff_zeroSection ℝ (TangentSpace nativeModel : W U → Type _)
      apply (hzero x).congr_of_eventuallyEq
      have hxO : x ∉ O := fun h => hx (hON (subset_closure h))
      filter_upwards [hO₀.mem_nhds (hcO₀ hxO)] with y hy
      simp [weight,hνO₀ y hy,Bundle.zeroSection]
  have hn : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ (fun x => 1 - ν x) :=
    contMDiff_const.sub ν.contMDiff
  have hSmooth₂ := ContMDiff.smul_section (I := nativeModel)
    (F := Euclidean4 × EuclideanSpace ℝ (Fin 1))
    (V := fun x : W U => TangentSpace nativeModel x)
    (f := fun x => 1 - ν x) (s := F.V) hn F.smooth
  have hvSmooth : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x => (⟨x,V' x⟩ : TangentBundle nativeModel (W U))) :=
    ContMDiff.add_section (I := nativeModel)
      (F := Euclidean4 × EuclideanSpace ℝ (Fin 1))
      (V := fun x : W U => TangentSpace nativeModel x) hSmooth₁ hSmooth₂
  have hvOff {x : W U} (hx : x ∉ O) : V' x = F.V x := by
    have hz := hνO₀ x (hcO₀ hx)
    simp [V',weight,hz]
  have hvSup : Function.support V' ⊆ tsupport F.V ∪ closure O := by
    intro x hx
    by_cases hxO : x ∈ O
    · exact Or.inr (subset_closure hxO)
    · exact Or.inl (subset_tsupport _ (fun h => hx ((hvOff hxO).trans h)))
  have hvComp := (F.compact.union hOc).of_isClosed_subset (isClosed_tsupport V')
    (closure_minimal hvSup (F.compact.isClosed.union isClosed_closure))
  have hr' {x : W U} (hx : x ∈ O) :
      b2cNativeRateR3b g V' x = -ν x + (1 - ν x) * b2cNativeRateR3b g F.V x := by
    have hneg : r x < 0 := (hON (subset_closure hx)).2
    have hα : weight x * r x = -ν x := by
      dsimp [weight]
      field_simp [ne_of_lt hneg]
    change (mfderiv nativeModel 𝓘(ℝ,ℝ) g x) (weight x • V x + (1 - ν x) • F.V x) = _
    rw [map_add,map_smul,map_smul]
    change weight x * r x + (1 - ν x) * b2cNativeRateR3b g F.V x = _
    rw [hα]
  refine ⟨{
    V := V'
    smooth := hvSmooth
    compact := hvComp
    rate := ?_
    bounds := ?_
    tangent_ends := ?_
  },?_⟩
  · intro x hx
    change b2cNativeRateR3b g V' x = -1
    by_cases hxO : x ∈ O
    · rw [hr' hxO, show b2cNativeRateR3b g F.V x = -1 from F.rate x hx]
      ring
    · unfold b2cNativeRateR3b
      rw [hvOff hxO]
      exact F.rate x hx
  · intro x
    change -1 ≤ b2cNativeRateR3b g V' x ∧ b2cNativeRateR3b g V' x ≤ 0
    by_cases hxO : x ∈ O
    · rw [hr' hxO]
      have hν := hν01 x
      have hs := sub_nonneg.mpr hν.2
      refine ⟨?_,add_nonpos (neg_nonpos.mpr hν.1) (mul_nonpos_of_nonneg_of_nonpos hs (F.bounds x).2)⟩
      have h := mul_le_mul_of_nonneg_left (F.bounds x).1 hs
      linarith
    · unfold b2cNativeRateR3b
      rw [hvOff hxO]
      exact F.bounds x
  · intro x hx
    have hb : x ∈ nativeModel.boundary (W U) := by
      rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) U]
      exact hx
    have hxO : x ∉ O := fun h =>
      ((nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp
        (hInterior x (hON (subset_closure h)).1)) hb
    rw [hvOff hxO]
    exact F.tangent_ends x hx
  · intro x hx
    have hOne := hνO₁ x (hKO₁ hx)
    simp [V',weight,hOne,r,one_div]

end Poincare4D.B2S
