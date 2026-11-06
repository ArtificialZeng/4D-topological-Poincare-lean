import NativeWhitneyInteriorSelfTransLiteral
import LensBoundaryFacts
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneyInteriorSelfTrans
open ManifoldRelativeImmersion (IPlane JFour RelativeReplacement)
open WholeWhitneyCollar (Plane lens planeModel)
open CollarFillingInsertion (isClosed_lens)
open ActualCollarImmersionBridge (planeCoordinates compact_coordinate_preimage isCompact_lens rank_to_complex)
open ActualImmersionSelfPairs
open ActualFiniteSelfTransversality (finiteSelfTransversalityTarget_holds)
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

private def nativeDerivative {X : Type}
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (f : ℂ → X) (z : ℂ) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  mfderiv IPlane JFour f z

private theorem transport_comp_eq {X : Type}
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    {a b : X} (h : a = b) (D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) :
    let T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (tangentTransport h).toContinuousLinearMap
    T.comp D = D := by
  cases h
  ext v
  rfl

private theorem native_ranges_iff {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f : ℂ → X) (S : Set ℂ) :
    NativeSelfTransverse f S ↔
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x = f y →
        let A := (nativeDerivative f x).toLinearMap.range
        let B := (nativeDerivative f y).toLinearMap.range
        Disjoint A B ∧ A ⊔ B = ⊤ := by
  constructor
  · intro h x hx y hy hxy he
    let T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (tangentTransport he.symm).toContinuousLinearMap
    let A := (nativeDerivative f x).toLinearMap.range
    have hc := h x hx y hy hxy he
    change Disjoint A (T.comp (nativeDerivative f y)).toLinearMap.range ∧
      A ⊔ (T.comp (nativeDerivative f y)).toLinearMap.range = ⊤ at hc
    have hT : T.comp (nativeDerivative f y) = nativeDerivative f y :=
      transport_comp_eq he.symm (nativeDerivative f y)
    rw [hT] at hc
    exact hc
  · intro h x hx y hy hxy he
    let T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (tangentTransport he.symm).toContinuousLinearMap
    let A := (nativeDerivative f x).toLinearMap.range
    change Disjoint A (T.comp (nativeDerivative f y)).toLinearMap.range ∧
      A ⊔ (T.comp (nativeDerivative f y)).toLinearMap.range = ⊤
    have hT : T.comp (nativeDerivative f y) = nativeDerivative f y :=
      transport_comp_eq he.symm (nativeDerivative f y)
    rw [hT]
    exact h x hx y hy hxy he

private theorem mapped_complementary_iff {E F : Type}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (hL : Bijective L) (A B : Submodule ℝ E) :
    (Disjoint (A.map L) (B.map L) ∧ A.map L ⊔ B.map L = ⊤) ↔
    (Disjoint A B ∧ A ⊔ B = ⊤) := by
  have htop : Submodule.map L ⊤ = ⊤ := (Submodule.map_top L).trans
    (LinearMap.range_eq_top_of_surjective L hL.2)
  have hmap := Submodule.map_injective_of_injective hL.1
  constructor
  · rintro ⟨hd,hs⟩
    constructor
    · rw [disjoint_iff, ← Submodule.map_inf L hL.1, ← Submodule.map_bot L] at hd
      exact disjoint_iff.mpr (hmap hd)
    · apply hmap
      rw [Submodule.map_sup,htop]
      exact hs
  · rintro ⟨hd,hs⟩
    exact ⟨Submodule.disjoint_map hL.1 hd,by rw [← Submodule.map_sup,hs,htop]⟩

/-- The actual inclusion of an open region preserves and reflects
complementarity at a genuine self-pair. -/
theorem native_selfTransverse_open_inclusion_iff {X : Type}
    [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X] (Ω : TopologicalSpace.Opens X) (f : ℂ → Ω)
    (hf : ContMDiff IPlane JFour ∞ f) (S : Set ℂ) :
    NativeSelfTransverse ((Subtype.val : Ω → X) ∘ f) S ↔ NativeSelfTransverse f S := by
  let j : Ω → X := Subtype.val
  have hjS : ContMDiff JFour JFour ∞ j := contMDiff_subtype_val (U := Ω)
  have hjL : IsLocalDiffeomorph JFour JFour ∞ j :=
    DifferentialGeometry.isLocalDiffeomorph_subtype_val Ω
  let D (z : ℂ) : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (nativeDerivative f z).toLinearMap
  let L (w : Ω) : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (mfderiv JFour JFour j w).toLinearMap
  have hD (z : ℂ) :
      (nativeDerivative (j ∘ f) z).toLinearMap = (L (f z)).comp (D z) := by
    unfold nativeDerivative
    rw [mfderiv_comp z (hjS.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
    rfl
  have hpair (x y : ℂ) (he : f x = f y) :
      (Disjoint (nativeDerivative (j ∘ f) x).toLinearMap.range
          (nativeDerivative (j ∘ f) y).toLinearMap.range ∧
        (nativeDerivative (j ∘ f) x).toLinearMap.range ⊔
          (nativeDerivative (j ∘ f) y).toLinearMap.range = ⊤) ↔
      (Disjoint (D x).range (D y).range ∧ (D x).range ⊔ (D y).range = ⊤) := by
    rw [hD x,hD y,←he]
    simp only [LinearMap.range_comp]
    exact mapped_complementary_iff _ (hjL.isInvertible_mfderiv (by simp) (f x)).bijective _ _
  rw [native_ranges_iff,native_ranges_iff]
  constructor
  · intro h x hx y hy hxy he
    exact (hpair x y he).1 (h x hx y hy hxy (congrArg j he))
  · intro h x hx y hy hxy he
    have he' : f x = f y := Subtype.ext he
    exact (hpair x y he').2 (h x hx y hy hxy he')

theorem nativeWhitneyInteriorSelfTransTarget_holds : nativeWhitneyInteriorSelfTransTarget := by
  intro X _ _ _ _ d W hd hInterior hRank hW hFW hEmb
  let S : Set ℂ := planeCoordinates ⁻¹' lens
  have hFront : IsCompact (frontier lens) :=
    isCompact_lens.of_isClosed_subset isClosed_frontier
      (fun z hz => isClosed_lens.closure_eq ▸ hz.1)
  obtain ⟨V,hV,hFV,hVW,hVK⟩ :=
    exists_open_between_and_isCompact_closure hFront hW hFW
  let K := closure V
  have hFK : frontier lens ⊆ interior K := hFV.trans
    ((subset_interior_iff_isOpen.mpr hV).trans (interior_mono subset_closure))
  let P : Set ℂ := planeCoordinates ⁻¹' K
  let U : Set ℂ := (planeCoordinates ⁻¹' interior lens) \ P
  have hU : IsOpen U := (isOpen_interior.preimage planeCoordinates.continuous).sdiff
    (isClosed_closure.preimage planeCoordinates.continuous)
  have hProtect : S \ U ⊆ P := by
    intro z hz
    by_cases hi : planeCoordinates z ∈ interior lens
    · by_contra hn
      exact hz.2 ⟨hi,hn⟩
    · change planeCoordinates z ∈ K
      exact interior_subset (hFK ⟨subset_closure hz.1,hi⟩)
  have hdInj : InjOn d W := injOn_iff_injective.mpr hEmb.injective
  let Ω : TopologicalSpace.Opens X :=
    ⟨{x | JFour.IsInteriorPoint x},JFour.isOpen_interior (n:=∞) (by simp)⟩
  let j : Ω → X := Subtype.val
  let f : ℂ → Ω := fun z => ⟨d (planeCoordinates z),hInterior _⟩
  have hjS : ContMDiff JFour JFour ∞ j := contMDiff_subtype_val (U:=Ω)
  have hjL : IsLocalDiffeomorph JFour JFour ∞ j :=
    DifferentialGeometry.isLocalDiffeomorph_subtype_val Ω
  have hf : ContMDiff IPlane JFour ∞ f := by
    intro z
    exact (ContMDiffAt.subtypeVal_comp_iff Ω f z).mp
      ((hd.comp planeCoordinates.contDiff.contMDiff).contMDiffAt)
  have hfRank (z : ℂ) (hz : z ∈ S) : Injective (mfderiv IPlane JFour f z) := by
    have hr := rank_to_complex d z hd.contMDiffAt (hRank _ hz)
    change Injective (mfderiv IPlane JFour (j ∘ f) z) at hr
    rw [mfderiv_comp z (hjS.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))] at hr
    intro v w he
    exact hr (congrArg (mfderiv JFour JFour j (f z)) he)
  have hfInterior (z : ℂ) : JFour.IsInteriorPoint (f z) :=
    JFour.isInteriorPoint_iff_isInteriorPoint_val.mpr (f z).property
  have hfProtect : InjOn f (S \ U) := by
    intro x hx y hy he
    exact planeCoordinates.injective
      (hdInj (hVW (hProtect hx)) (hVW (hProtect hy)) (congrArg j he))
  obtain ⟨g,hg,hgRank,_,hRep,hgTrans,hgPairs,hgSwap,_⟩ :=
    finiteSelfTransversalityTarget_holds Ω f hf S U (compact_coordinate_preimage isCompact_lens)
      hU hfRank (fun z _ => hfInterior z) hfProtect
  obtain ⟨_,C,hC,hCU,hGerm,G,hEnd,hFix⟩ := hRep
  let β : ℂ → X := j ∘ g
  have hβ : ContMDiff IPlane JFour ∞ β := hjS.comp hg
  have hβRank (z : ℂ) (hz : z ∈ S) : Injective (mfderiv IPlane JFour β z) := by
    rw [mfderiv_comp z (hjS.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))]
    exact (hjL.isInvertible_mfderiv (by simp) (g z)).injective.comp (hgRank z hz)
  have hPairs : selfPairs β S = selfPairs g S := by
    ext p
    unfold selfPairs
    simp only [mem_ofPred_eq]
    exact and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right
      (fun _ => ⟨Subtype.ext,congrArg j⟩)))
  have hPairsFin : (selfPairs β S).Finite := hPairs.symm ▸ hgPairs
  have hSwap : ActualPairInvolution β S := by
    unfold ActualPairInvolution at *
    rwa [hPairs]
  have hKβ (z : Plane) (hz : z ∈ K) : β (planeCoordinates.symm z) = d z := by
    let w := planeCoordinates.symm z
    have hw : w ∉ U := by
      intro hwU
      exact hwU.2 (by simpa only [P,w,mem_preimage,planeCoordinates.apply_symm_apply] using hz)
    have he : g w = f w := ((hEnd w).2).symm.trans (hFix 1 w hw)
    change j (g w) = d z
    rw [he]
    change d (planeCoordinates (planeCoordinates.symm z)) = d z
    rw [planeCoordinates.apply_symm_apply]
  have hEmbK : IsClosedEmbedding (fun z : K => β (planeCoordinates.symm z.val)) := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hVK
    have hEq : (fun z : K => β (planeCoordinates.symm z.val)) = fun z : K => d z.val :=
      funext fun z => hKβ z.val z.property
    rw [hEq]
    exact (hd.continuous.comp continuous_subtype_val).isClosedEmbedding
      (fun x y he => Subtype.ext (hdInj (hVW x.property) (hVW y.property) he))
  let H : C(unitInterval × ℂ,X) := (⟨j,continuous_subtype_val⟩ : C(Ω,X)).comp G
  refine ⟨K,β,hVK,hFK,hVW,hEmbK,hβ,fun z => (g z).property,hβRank,
    (native_selfTransverse_open_inclusion_iff Ω g hg S).2 hgTrans,hPairsFin,hSwap,
    (hPairsFin.image Prod.fst).image β,hKβ,C,H,hC,hCU,?_,?_,?_,?_⟩
  · intro z hz
    filter_upwards [hGerm z hz] with w hw
    exact congrArg j hw
  · intro z
    exact ⟨congrArg j (hEnd z).1,congrArg j (hEnd z).2⟩
  · intro p
    exact (G p).property
  · intro t z hz
    exact congrArg j (hFix t z hz)

end Poincare4D.ActualNativeWhitneyInteriorSelfTrans
#print axioms Poincare4D.ActualNativeWhitneyInteriorSelfTrans.nativeWhitneyInteriorSelfTransTarget_holds
