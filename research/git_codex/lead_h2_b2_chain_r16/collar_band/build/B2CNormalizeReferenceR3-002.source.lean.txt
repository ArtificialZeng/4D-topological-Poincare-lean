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
private abbrev nativeRate (g : W U → ℝ) (V : (x : W U) → TangentSpace nativeModel x)
    (x : W U) : ℝ :=
  NormedSpace.fromTangentSpace (g x) ((mfderiv nativeModel 𝓘(ℝ,ℝ) g x) (V x))

omit [T2Space P] in
private theorem nativeRate_smooth (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    {V : (x : W U) → TangentSpace nativeModel x}
    (hV : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x => (⟨x,V x⟩ : TangentBundle nativeModel (W U)))) :
    ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ (nativeRate g V) := by
  have ht := (hg.contMDiff_tangentMap (m := ∞) (by simp)).comp hV
  have hs : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun y : ModelProd ℝ ℝ => y.2) := by
    rw [← modelWithCornersSelf_prod]
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff
  exact (hs.comp (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ,ℝ)))).comp ht

/-- Splice the exact unit field on the compact protected active region into
a normalized background. The new part is smooth and compactly supported in
native interior. The prescribed end tangencies are therefore retained. -/
theorem native_background_fixed_at_tangent_unit_field
    [SigmaCompactSpace (W U)] (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    {R K : Set (W U)} (F : NativeRegularBackground U g R) (hK : IsCompact K)
    (V : (x : W U) → TangentSpace nativeModel x)
    (hV : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x => (⟨x,V x⟩ : TangentBundle nativeModel (W U))))
    (Oref : Set (W U)) (hOref : IsOpen Oref) (hKOref : K ⊆ Oref)
    (hEnds : ∀ x ∈ Oref, x ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P)) →
      (mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) x (V x) : ℝ) = 0)
    (hUnit : ∀ x ∈ K, nativeRate g V x = -1) :
    ∃ F' : NativeRegularBackground U g R, ∀ x ∈ K, F'.V x = V x := by
  let r := nativeRate g V
  have hr := nativeRate_smooth hg hV
  let N := {x | r x < 0} ∩ Oref
  have hN : IsOpen N := (isOpen_Iio.preimage hr.continuous).inter hOref
  have hKN : K ⊆ N := fun x hx => ⟨by change nativeRate g V x < 0; rw [hUnit x hx]; norm_num,hKOref hx⟩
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
    · exact (ν.contMDiff.contMDiffAt.div₀ hr.neg.contMDiffAt (neg_ne_zero.mpr (ne_of_lt hx.1)))
    · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hxO : x ∉ O := fun h => hx (hON (subset_closure h))
      filter_upwards [hO₀.mem_nhds (hcO₀ hxO)] with y hy
      simp [weight,hνO₀ y hy]
  let V' (x : W U) : TangentSpace nativeModel x := weight x • V x + (1 - ν x) • F.V x
  have hSmooth₁ := ContMDiff.smul_section (I := nativeModel)
    (F := Euclidean4 × EuclideanSpace ℝ (Fin 1))
    (V := fun x : W U => TangentSpace nativeModel x) (f := weight) (s := V) hWeight hV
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
      nativeRate g V' x = -ν x + (1 - ν x) * nativeRate g F.V x := by
    have hneg : r x < 0 := (hON (subset_closure hx)).1
    have hα : weight x * r x = -ν x := by
      dsimp [weight]
      field_simp [ne_of_lt hneg]
    change (mfderiv nativeModel 𝓘(ℝ,ℝ) g x) (weight x • V x + (1 - ν x) • F.V x) = _
    rw [map_add,map_smul,map_smul]
    change weight x * r x + (1 - ν x) * nativeRate g F.V x = _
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
    change nativeRate g V' x = -1
    by_cases hxO : x ∈ O
    · rw [hr' hxO, show nativeRate g F.V x = -1 from F.rate x hx]
      ring
    · unfold nativeRate
      rw [hvOff hxO]
      exact F.rate x hx
  · intro x
    change -1 ≤ nativeRate g V' x ∧ nativeRate g V' x ≤ 0
    by_cases hxO : x ∈ O
    · rw [hr' hxO]
      have hν := hν01 x
      have hs := sub_nonneg.mpr hν.2
      refine ⟨?_,add_nonpos (neg_nonpos.mpr hν.1) (mul_nonpos_of_nonneg_of_nonpos hs (F.bounds x).2)⟩
      have h := mul_le_mul_of_nonneg_left (F.bounds x).1 hs
      linarith
    · unfold nativeRate
      rw [hvOff hxO]
      exact F.bounds x
  · intro x hx
    by_cases hxO : x ∈ O
    · have hR : x ∈ Oref := (hON (subset_closure hxO)).2
      change mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) x
        (weight x • V x + (1 - ν x) • F.V x) = 0
      rw [map_add,map_smul,map_smul]
      have hVx := hEnds x hR hx
      have hFx := F.tangent_ends x hx
      change mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) x (V x) = 0 at hVx
      change mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) x (F.V x) = 0 at hFx
      rw [hVx,hFx,smul_zero,smul_zero,add_zero]
    · rw [hvOff hxO]
      exact F.tangent_ends x hx
  · intro x hx
    have hOne := hνO₁ x (hKO₁ hx)
    have hrate := hUnit x hx
    simp [V',weight,hOne,show r x = -1 from hrate]

theorem native_background_fixed_at_unit_field
    [SigmaCompactSpace (W U)] (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    {R K : Set (W U)} (F : NativeRegularBackground U g R) (hK : IsCompact K)
    (V : (x : W U) → TangentSpace nativeModel x)
    (hV : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x => (⟨x,V x⟩ : TangentBundle nativeModel (W U))))
    (hPhys : ∀ x ∈ K, nativeModel.IsInteriorPoint x)
    (hUnit : ∀ x ∈ K, nativeRate g V x = -1) :
    ∃ F' : NativeRegularBackground U g R, ∀ x ∈ K, F'.V x = V x := by
  apply native_background_fixed_at_tangent_unit_field hg F hK V hV
    (nativeModel.interior (W U)) (nativeModel.isOpen_interior (n := ∞) (by simp)) hPhys
  · intro x hx hb
    have hb' : x ∈ nativeModel.boundary (W U) := by
      rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) U]
      exact hb
    exact ((nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp hx hb').elim
  · exact hUnit

end Poincare4D.B2S
