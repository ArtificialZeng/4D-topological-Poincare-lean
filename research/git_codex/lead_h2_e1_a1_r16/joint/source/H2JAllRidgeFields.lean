import H2JTopRidge
import H2JBottomRidge

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def pushedRidge (O : AnchoredOutput seed) (i n : ℕ) :
    H1.Handle.Side → Set (W U)
  | .bottom => pushedBottomRidge O i n
  | .top => pushedTopRidge O i n

/-- This measures the actual raw ridge before deciding its contacts with
the pointwise fixed slabs. The ambient field is calibrated all along it. -/
structure RawRidgeField (O : AnchoredOutput seed) (i n : ℕ) (s : H1.Handle.Side) where
  depth : W U → ℝ
  field : NativeField U
  region : Set (W U)
  container : Set (W U)
  depth_smooth : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ depth
  field_smooth : ContMDiff nativeModel nativeModel.tangent ∞
    (fun x => (⟨x,field x⟩ : TangentBundle nativeModel (W U)))
  region_open : IsOpen region
  container_compact : IsCompact container
  region_in : region ⊆ interior container
  in_collar : container ⊆ range (boundaryCollar U).map
  compact_support : IsCompact (tsupport field)
  support_in : tsupport field ⊆ container
  ridge_nonempty : (pushedRidge O i n s).Nonempty
  covers_ridge : pushedRidge O i n s ⊆ region
  zero_iff : ∀ x ∈ container,
    (depth x,pushedInwardDepth O i s x) = (0,0) ↔ x ∈ pushedRidge O i n s
  calibrated : ∀ x ∈ region, field x ∈ inwardDirections depth (pushedInwardDepth O i s) x

/-- Both ends of every actual positive cut have the global calibrated
field, including the actual two shared ridges at index zero. -/
theorem rawRidgeField_nonempty (O : AnchoredOutput seed) (i n : ℕ)
    (hn : 0 < n) (s : H1.Handle.Side) : Nonempty (RawRidgeField O i n s) := by
  let D := canonicalFit O i
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) := nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  cases s
  · let G := level U ⁻¹' Ioo (0:ℝ) (1/4)
    have hG : IsOpen G := isOpen_Ioo.preimage (continuous_level U)
    have hR : pushedBottomRidge O i n ⊆ G := by
      rintro _ ⟨p,_,rfl⟩
      change level U (bottomSlice U D.b_pos D.b_le p) ∈ Ioo (0:ℝ) (1/4)
      rw [bottomSlice_level]
      exact ⟨by linarith [D.b_pos],by linarith [D.b_le]⟩
    have hcol : G ⊆ range (boundaryCollar U).map := by
      rw [range_boundaryCollar,range_bottomStrip]
      exact fun x hx => Or.inl (show level U x ≤ 1/4 from hx.2.le)
    obtain ⟨C,hC,hrC,hCG⟩ := exists_compact_between (pushedBottomRidge_compact O i n) hG hR
    obtain ⟨f,V,K,R,hf,_,hV,hVC,hVc,_,hRo,hKR,hRC,hrK,hzero,hcal⟩ :=
      actualBottomField O i n hn hC hrC
    exact ⟨⟨f,V,R,C,hf,hV,hRo,hC,hRC,hCG.trans hcol,hVc,hVC,
      pushedBottomRidge_nonempty O i hn,hrK.trans (interior_subset.trans hKR),
      fun x _ => hzero x,hcal⟩⟩
  · let G := backedByCap U ∩ level U ⁻¹' Ioo (3/4:ℝ) 1
    have hG : IsOpen G := (backedByCap_open U).inter (isOpen_Ioo.preimage (continuous_level U))
    have hR : pushedTopRidge O i n ⊆ G := by
      rintro _ ⟨p,_,rfl⟩
      refine ⟨p.property,?_⟩
      change level U (topSlice U D.b_pos D.b_le p) ∈ Ioo (3/4:ℝ) 1
      rw [topSlice_level]
      exact ⟨by linarith [D.b_le],by linarith [D.b_pos]⟩
    have hcol : G ⊆ range (boundaryCollar U).map := by
      rw [range_boundaryCollar,range_topStrip]
      exact fun x hx => Or.inr ⟨hx.1,show 3/4 ≤ level U x from hx.2.1.le⟩
    obtain ⟨C,hC,hrC,hCG⟩ := exists_compact_between (pushedTopRidge_compact O i n) hG hR
    obtain ⟨f,V,K,R,hf,_,hV,hVC,hVc,_,hRo,hKR,hRC,hrK,hzero,hcal⟩ :=
      actualTopField O i n hC (hCG.trans inter_subset_left) hrC
    exact ⟨⟨f,V,R,C,hf,hV,hRo,hC,hRC,hCG.trans hcol,hVc,hVC,
      pushedTopRidge_nonempty O i hn,hrK.trans (interior_subset.trans hKR),hzero,hcal⟩⟩

theorem indexZeroSharedFields_nonempty (O : AnchoredOutput seed) (s : H1.Handle.Side) :
    Nonempty (RawRidgeField O 0 ((canonicalWindows O).middle 0) s) :=
  rawRidgeField_nonempty O 0 _ (Nat.zero_lt_of_lt ((canonical_selection O).1.2.2.1 0).1) s

end Poincare4D.H2J
