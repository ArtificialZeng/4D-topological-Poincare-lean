import H2JBottomRidge
import H2JFixedRidge

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def indexZeroBottomRidge (O : AnchoredOutput seed) : Set (W U) :=
  pushedBottomRidge O 0 ((canonicalWindows O).middle 0)

/-- The entire actual index-zero ridge has an inward field inside the
collar. Slab separation is a separate requirement for its diagonal motion. -/
theorem indexZeroBottomField (O : AnchoredOutput seed) :
    let g := pushedInwardDepth O 0 .bottom
    ∃ (f : W U → ℝ) (V : NativeField U) (R : Set (W U)),
      (indexZeroBottomRidge O).Nonempty ∧ IsOpen R ∧ indexZeroBottomRidge O ⊆ R ∧
      ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ f ∧
      ContMDiff nativeModel nativeModel.tangent ∞ (fun x => (⟨x,V x⟩ : TangentBundle nativeModel (W U))) ∧
      IsCompact (tsupport V) ∧ tsupport V ⊆ range (boundaryCollar U).map ∧
      (∀ x, (f x,g x) = (0,0) ↔ x ∈ indexZeroBottomRidge O) ∧
      ∀ x ∈ R, V x ∈ inwardDirections f g x := by
  let i := (0:ℕ)
  let n := (canonicalWindows O).middle 0
  let D := canonicalFit O i
  let S := level U ⁻¹' Ioo (0:ℝ) (1/4)
  have hS : IsOpen S := isOpen_Ioo.preimage (continuous_level U)
  have hs : pushedBottomRidge O i n ⊆ S := by
    rintro _ ⟨p,_,rfl⟩
    change level U (bottomSlice U D.b_pos D.b_le p) ∈ Ioo (0:ℝ) (1/4)
    rw [bottomSlice_level]
    exact ⟨by linarith [D.b_pos],by linarith [D.b_le]⟩
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) := nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  obtain ⟨C,hC,hrC,hCS⟩ := exists_compact_between (pushedBottomRidge_compact O i n) hS hs
  have hn : 0 < n := Nat.zero_lt_of_lt ((canonical_selection O).1.2.2.1 0).1
  obtain ⟨f,V,K,R,hfs,_,hVs,hVC,hVcmp,_,hR,hKR,_,hrK,hzero,hv⟩ := actualBottomField O i n hn hC hrC
  refine ⟨f,V,R,pushedBottomRidge_nonempty O i hn,hR,hrK.trans (interior_subset.trans hKR),
    hfs,hVs,hVcmp,hVC.trans (hCS.trans ?_),hzero,hv⟩
  rw [range_boundaryCollar,range_bottomStrip]
  exact fun x hx => Or.inl (show level U x ≤ 1/4 from hx.2.le)

/-- Clearance is necessary for a positive-width diagonal motion on this
actual ridge, independently of how the two depth functions are produced. -/
theorem indexZeroDiagonal_requires_clearance (O : AnchoredOutput seed) (B X : ℕ → RelTriad U)
    (M : SlabPreservingMotion O B X 0) (d : W U → ℝ × ℝ) {ε : ℝ} (hε : 0 < ε)
    (hzero : ∀ x ∈ indexZeroBottomRidge O, d x = (0,0))
    (hprofile : ∀ x ∈ indexZeroBottomRidge O, d (M.finish x) = diagonalChamferPush ε (1,d x)) :
    Disjoint (indexZeroBottomRidge O)
      (((canonicalSlabs O B X).Yslabs 0).carrier ∪ ((canonicalSlabs O B X).Qslabs 0).carrier) := by
  refine disjoint_left.2 fun x hx hs => ?_
  exact fixed_vertex_incompatible hε (M.on_slabs 1 x hs) (hzero x hx) (hprofile x hx)

end Poincare4D.H2J
