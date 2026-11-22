import H2JEveryFirst
import H2JTransportedMarks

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

variable {O : AnchoredOutput seed} {B X : ℕ → RelTriad U} {i : ℕ}
    (M : SlabPreservingMotion O B X i)

theorem finish_continuous : Continuous M.finish :=
  M.move.continuous.comp (continuous_const.prodMk continuous_id)

private theorem finish_injective : Injective M.finish := M.injective 1

private theorem finish_mem_image {S : Set (W U)} {x : W U} :
    M.finish x ∈ M.finish '' S ↔ x ∈ S := by
  constructor
  · rintro ⟨y,hy,h⟩
    exact finish_injective M h ▸ hy
  · exact mem_image_of_mem _

private def faceImageHomeo {S : Set (W U)} (hc : IsCompact S) :
    S ≃ₜ (M.finish '' S : Set (W U)) := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hc
  let F : S → W U := M.finish ∘ Subtype.val
  have hF : Continuous F := (finish_continuous M).comp continuous_subtype_val
  have hi : Injective F := (finish_injective M).comp Subtype.val_injective
  have hs : range F = M.finish '' S := by dsimp [F]; rw [range_comp,Subtype.range_coe]
  exact (hF.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)

@[simp] private theorem faceImageHomeo_val {S : Set (W U)} (hc : IsCompact S) (x : S) :
    (faceImageHomeo M hc x).val = M.finish x.val := by
  rfl

private theorem edge_compact (A : RelTriad U) : IsCompact A.edge := by
  rw [A.edge_eq]
  exact A.side_compact.inter_right A.lower_compact.isClosed

/-- Topological transport suffices for frozen A2. The product reading on
the side is preserved here to keep track of the actual A3 obstruction. -/
def transportTriad (A : RelTriad U) : RelTriad U where
  carrier := M.finish '' A.carrier
  lower := M.finish '' A.lower
  upper := M.finish '' A.upper
  side := M.finish '' A.side
  edge := M.finish '' A.edge
  boundary := M.finish '' A.boundary
  compact := A.compact.image (finish_continuous M)
  lower_compact := A.lower_compact.image (finish_continuous M)
  upper_compact := A.upper_compact.image (finish_continuous M)
  side_compact := A.side_compact.image (finish_continuous M)
  lower_in := image_mono A.lower_in
  upper_in := image_mono A.upper_in
  side_in := image_mono A.side_in
  boundary_eq := by rw [A.boundary_eq,image_union,image_union]
  edge_eq := by rw [A.edge_eq,image_inter (finish_injective M)]
  side_chart := (faceImageHomeo M A.side_compact).symm.trans (A.side_chart.trans
    ((faceImageHomeo M (edge_compact A)).prodCongr (Homeomorph.refl unitInterval)))
  side_lower := by
    intro x
    obtain ⟨y,rfl⟩ := (faceImageHomeo M A.side_compact).surjective x
    rw [faceImageHomeo_val,finish_mem_image M]
    simpa using A.side_lower y
  side_upper := by
    intro x
    obtain ⟨y,rfl⟩ := (faceImageHomeo M A.side_compact).surjective x
    rw [faceImageHomeo_val,finish_mem_image M]
    simpa using A.side_upper y

theorem transportTriad_side_read (A : RelTriad U) (x : A.side) :
    ∃ h : M.finish x.val ∈ (transportTriad M A).side,
      (((transportTriad M A).side_chart ⟨M.finish x.val,h⟩).2:ℝ) = ((A.side_chart x).2:ℝ) := by
  refine ⟨mem_image_of_mem _ x.property,?_⟩
  have hx : (⟨M.finish x.val,mem_image_of_mem _ x.property⟩ : (M.finish '' A.side : Set (W U)))
      = faceImageHomeo M A.side_compact x := Subtype.ext (faceImageHomeo_val M _ x).symm
  change ((A.side_chart ((faceImageHomeo M A.side_compact).symm
    ⟨M.finish x.val,mem_image_of_mem _ x.property⟩)).2:ℝ) = ((A.side_chart x).2:ℝ)
  rw [hx,(faceImageHomeo M A.side_compact).symm_apply_apply]

/-- The first-cut component has a single common A2 carrier family. Its
partial marks are transported, so it is an intermediate producer. -/
def firstCorrection (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) : JointCorrection O B X where
  motion := firstCutMotion O B X
  Y := fun j => transportTriad (firstCutMotion O B X j) (canonicalY O j)
  Q := fun j => transportTriad (firstCutMotion O B X j) (canonicalQ O j)
  Z := fun j => transportTriad (firstCutMotion O B X j) (canonicalZ O j)
  Y_image := fun _ => rfl
  Q_image := fun _ => rfl
  Z_image := fun _ => rfl

theorem a2_on_firstCorrection (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    let J := firstCorrection O B X
    A2TargetR2 (jointLayoutFrom J) (jointSlabsFrom J) (jointPushFrom J) :=
  a2_from_jointCorrection (firstCorrection O B X)

theorem firstCorrection_changes_Y (O : AnchoredOutput seed) (B X : ℕ → RelTriad U)
    {j : ℕ} (hj : 0 < j) :
    ∃ x ∈ designatedFirstRidge O j, x ∈ (canonicalY O j).carrier ∧
      x ∉ ((jointLayoutFrom (firstCorrection O B X)).Yplus j).carrier := by
  change ∃ x ∈ designatedFirstRidge O j, x ∈ (canonicalY O j).carrier ∧
    x ∉ (firstCutMotion O B X j).finish '' (canonicalY O j).carrier
  rw [firstCutMotion_positive O B X hj]
  exact (chosenFirstRidge O B X hj).genuine

theorem firstCorrection_markSupply_empty (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    IsEmpty (JointMarkSupply (firstCorrection O B X)) :=
  no_jointMarkSupply_with_inherited_Q (firstCorrection O B X) 0
    (fun _ hx => mem_image_of_mem _ hx)
    (transportTriad_side_read (firstCutMotion O B X 0) (canonicalQ O 0))

end Poincare4D.H2J
