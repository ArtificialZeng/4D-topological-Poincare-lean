import H2KFootprints
import H2JTopDepth
import H2JBottomField

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J H2R5 A2X NativeComparisonTransport

theorem coordinateFootprint_denseInterior {D : Type} [TopologicalSpace D]
    [ChartedSpace Euclidean4 D] (B : CoordinateFootprint D) :
    B.carrier ⊆ closure (interior B.carrier) := by
  let e := chartAt Euclidean4 B.centre
  let a := e B.centre
  let C := Metric.ball a B.radius
  have hc : closure C = Metric.closedBall a B.radius :=
    closure_ball _ B.positive.ne'
  have hC : C ⊆ e.target := Metric.ball_subset_closedBall.trans B.target
  have hs : e.symm '' C ⊆ interior B.carrier :=
    interior_maximal (image_mono Metric.ball_subset_closedBall)
      (e.isOpen_image_symm_of_subset_target Metric.isOpen_ball hC)
  rintro _ ⟨z,hz,rfl⟩
  have hz' : z ∈ closure C := by rw [hc]; exact hz
  exact closure_mono hs (((e.symm.continuousOn z (B.target hz)).mono hC).mem_closure_image hz')

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem baseFor_denseInterior (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole) :
    baseFor O i j ⊆ closure (interior (baseFor O i j)) := by
  let D := designedFit O i
  cases j
  · change D.yAway ⊆ closure (interior D.yAway)
    rw [D.bottom_eq]
    apply union_subset
    · exact (coordinateFootprint_denseInterior D.bottomResident).trans
        (closure_mono (interior_mono subset_union_left))
    · have h : D.bottomExtra.elim ∅ CoordinateFootprint.carrier ⊆
          closure (interior (D.bottomExtra.elim ∅ CoordinateFootprint.carrier)) := by
        cases D.bottomExtra with
        | none => exact empty_subset _
        | some B => exact coordinateFootprint_denseInterior B
      exact h.trans (closure_mono (interior_mono subset_union_right))
  · change D.yToward ⊆ closure (interior D.yToward)
    rw [D.yt_eq]
    exact coordinateFootprint_denseInterior D.upperY
  · change D.qAway ⊆ closure (interior D.qAway)
    rw [D.qa_eq]
    exact coordinateFootprint_denseInterior D.upperQAway
  · change D.qToward ⊆ closure (interior D.qToward)
    rw [D.qt_eq]
    exact coordinateFootprint_denseInterior D.upperQToward

theorem collar_open_image_shallow {S : Set ((P ⊕ U) × WidthTwo)} (ho : IsOpen S)
    (hd : ∀ a ∈ S, (a.2:ℝ) < 2) : IsOpen ((boundaryCollar U).map '' S) := by
  let K := boundaryCollar U
  let G := level U ⁻¹' Iio (1/4:ℝ) ∪ (backedByCap U ∩ level U ⁻¹' Ioi (3/4:ℝ))
  have hG : IsOpen G := (isOpen_Iio.preimage (continuous_level U)).union
    ((backedByCap_open U).inter (isOpen_Ioi.preimage (continuous_level U)))
  have hGr : G ⊆ range K.map := by
    change G ⊆ range (boundaryCollar U).map
    rw [range_boundaryCollar,range_bottomStrip,range_topStrip]
    intro x hx
    rcases hx with h | h
    · exact Or.inl (show level U x ≤ 1/4 from h.le)
    · exact Or.inr ⟨h.1,show 3/4 ≤ level U x from h.2.le⟩
  have himg : K.map '' S ⊆ G := by
    rintro _ ⟨⟨p,a⟩,ha,rfl⟩
    have hlt := hd _ ha
    cases p with
    | inl p =>
      exact Or.inl (show (a:ℝ)/8 < 1/4 by linarith)
    | inr p =>
      exact Or.inr ⟨p.property,show 3/4 < 1-(a:ℝ)/8 by linarith⟩
  obtain ⟨T,hT,hST⟩ := K.embedding.isInducing.isOpen_iff.mp ho
  have he : K.map '' S = T ∩ G := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨?_,himg (mem_image_of_mem _ hz)⟩
      rw [← hST] at hz
      exact hz
    · rintro ⟨hx,hxG⟩
      obtain ⟨z,rfl⟩ := hGr hxG
      have hz : z ∈ S := by rw [← hST]; exact hx
      exact mem_image_of_mem _ hz
  rw [he]
  exact hT.inter hG

/-- Every point of every actual carved slab is approached by ambient
interior points. In particular no isolated fixed strand is possible. -/
theorem slab_denseInterior (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole) :
    (slabTriad O i j).carrier ⊆ closure (interior (slabTriad O i j).carrier) := by
  let A := baseFor O i j
  let K := boundaryCollar U
  let I := Ioo collarZero (shortDepth O i)
  let S := interior A ×ˢ I
  have hSo : IsOpen S := isOpen_interior.prod isOpen_Ioo
  have hS : K.map '' S ⊆ interior (slabTriad O i j).carrier := by
    apply interior_maximal
    · apply image_mono
      exact fun z hz => ⟨interior_subset hz.1,Ioo_subset_Icc_self hz.2⟩
    · refine collar_open_image_shallow hSo (fun z hz => ?_)
      have h : (z.2:ℝ) < (shortDepth O i:ℝ) := hz.2.2
      change (z.2:ℝ) < 2*squeezeScale O i at h
      linarith [squeezeScale_le O i]
  rintro _ ⟨⟨p,a⟩,⟨hp,ha⟩,rfl⟩
  have hz : (p,a) ∈ closure S := by
    change (p,a) ∈ closure (interior A ×ˢ Ioo collarZero (shortDepth O i))
    rw [closure_prod_eq,closure_Ioo (shortDepth_pos O i).ne]
    exact ⟨baseFor_denseInterior O i j hp,ha⟩
  exact closure_mono hS ((image_closure_subset_closure_image K.map.continuous) (mem_image_of_mem _ hz))

/-- The fresh slab uses the same scalar read for its physical cap, vertical
side and opposite cap. On the cap disks the height is precisely 0 or 1. -/
def slabHeight (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole) (x : W U) : ℝ :=
  stripDepth (slabSide O i j) x / (shortDepth O i:ℝ)

theorem slabHeight_smooth (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole) :
    ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ (slabHeight O i j) := by
  unfold slabHeight
  generalize slabSide O i j = s
  cases s
  · exact (contMDiff_const.mul level_smooth).div_const _
  · exact (contMDiff_const.mul (contMDiff_const.sub level_smooth)).div_const _

theorem slabHeight_read (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole)
    {p : P ⊕ U} (hp : p ∈ baseFor O i j) (a : WidthTwo) :
    slabHeight O i j ((boundaryCollar U).map (p,a)) = (a:ℝ)/(shortDepth O i:ℝ) := by
  rw [slabHeight,stripDepth_on (baseFor_side O i j hp)]

theorem slabHeight_marks (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole) :
    (∀ x ∈ (slabTriad O i j).lower, slabHeight O i j x = 0) ∧
    (∀ x ∈ (slabTriad O i j).upper, slabHeight O i j x = 1) ∧
    ∀ x : (slabTriad O i j).side,
      slabHeight O i j x.val = (((slabTriad O i j).side_chart x).2:ℝ) := by
  constructor
  · rintro _ ⟨⟨p,a⟩,⟨hp,rfl⟩,rfl⟩
    rw [slabHeight_read O i j hp]
    exact zero_div _
  constructor
  · rintro _ ⟨⟨p,a⟩,⟨hp,rfl⟩,rfl⟩
    rw [slabHeight_read O i j hp]
    exact div_self (show 0 < (shortDepth O i:ℝ) from shortDepth_pos O i).ne'
  · intro x
    let C := frontier (baseFor O i j) ×ˢ Icc collarZero (shortDepth O i)
    let E := (boundaryCollar U).embedding.homeomorphImage C
    obtain ⟨q,rfl⟩ := E.surjective x
    have hp := (baseFor_compact O i j).isClosed.frontier_subset q.property.1
    change slabHeight O i j ((boundaryCollar U).map (q.val.1,q.val.2)) =
      (((E.symm (E q)).val.2:ℝ)-(collarZero:ℝ))/((shortDepth O i:ℝ)-(collarZero:ℝ))
    rw [slabHeight_read O i j hp,E.symm_apply_apply]
    change _ = ((q.val.2:ℝ)-0)/((shortDepth O i:ℝ)-0)
    simp

end Poincare4D.H2K
