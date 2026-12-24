import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.AlphaFour
import Mathlib.Topology.CompactOpen

noncomputable section

/-! The actual alpha-conjugated family from an open neighborhood of the
original cube inclusion. Range membership and uniform height control are
produced by compact-open neighborhoods, not supplied as certificates. -/

noncomputable section
set_option autoImplicit false

namespace EdwardsKirbyPeriodization
open Set Topology Function
open scoped ContinuousMap

local instance : Fact (0 < (8 : ℝ)) := ⟨by norm_num⟩

abbrev Emb4 := {h : C(alphaCube 4, AlphaFourSpace) // Injective h}
abbrev AlphaClosedCylinder := Cylinder AlphaFourTorus

theorem isCompact_alphaCube (a : ℝ) : IsCompact (alphaCube a) := by
  have he : alphaCube a = Set.pi univ (fun _ : Fin 4 => Icc (-a) a) := by
    ext x
    constructor
    · intro hx i _
      exact abs_le.mp (hx i)
    · intro hx i
      exact abs_le.mpr (hx i (mem_univ i))
  rw [he]
  exact isCompact_univ_pi (fun _ : Fin 4 => isCompact_Icc)

theorem isCompact_alphaCube_four : IsCompact (alphaCube 4) := isCompact_alphaCube 4

private instance : CompactSpace (alphaCube 4) :=
  isCompact_iff_compactSpace.mp isCompact_alphaCube_four

private instance : CompactSpace (alphaCube 2) :=
  isCompact_iff_compactSpace.mp (isCompact_alphaCube 2)

private theorem alphaCubeTwoInFour_mem (x : alphaCube 2) : x.1 ∈ alphaCube 4 :=
  fun i => (x.property i).trans (by norm_num)

/-- The actual inclusion of the smaller original cube, with unchanged points. -/
def alphaCubeTwoInFour : C(alphaCube 2, alphaCube 4) :=
  ⟨fun x => ⟨x.1, alphaCubeTwoInFour_mem x⟩,
    continuous_subtype_val.subtype_mk alphaCubeTwoInFour_mem⟩

private def alphaCentralOpenCube : Set AlphaFourSpace := {x | ∀ i, |x i| < 3}

private theorem isOpen_alphaCentralOpenCube : IsOpen alphaCentralOpenCube := by
  simpa only [alphaCentralOpenCube, Set.ofPred_forall, Function.comp_def] using
    (isOpen_iInter_of_finite fun i : Fin 4 =>
      isOpen_lt (continuous_abs.comp (continuous_apply i : Continuous (fun x : AlphaFourSpace => x i)))
        continuous_const)

private def alphaCentralNeighborhood : TopologicalSpace.Opens Emb4 :=
  ⟨{h | MapsTo h.1 (range alphaCubeTwoInFour) alphaCentralOpenCube},
    (ContinuousMap.isOpen_setOfPred_mapsTo
      (isCompact_range alphaCubeTwoInFour.continuous)
      isOpen_alphaCentralOpenCube).preimage continuous_subtype_val⟩

/-- The original inclusion, with no additional embedding choice. -/
def alphaEmbeddingInclusion : Emb4 :=
  ⟨⟨Subtype.val, continuous_subtype_val⟩, Subtype.val_injective⟩

private theorem alphaCylinder_interval (q : AlphaClosedCylinder) :
    (q.1 : ℝ) ∈ alphaInterval := by
  change -6 < (q.1 : ℝ) ∧ (q.1 : ℝ) < 6
  have hq := q.1.property
  constructor <;> linarith [hq.1, hq.2]

/-- The entire original closed cylinder actually lies in the alpha source. -/
def alphaCylinderSource : C(AlphaClosedCylinder, AlphaFourSource) :=
  ⟨fun q => (⟨q.1, alphaCylinder_interval q⟩, q.2),
    ((continuous_subtype_val.comp continuous_fst).subtype_mk alphaCylinder_interval).prodMk
      continuous_snd⟩

private theorem alphaCylinder_mem_cube (q : AlphaClosedCylinder) :
    alphaFour (alphaCylinderSource q) ∈ alphaCube 4 :=
  fun i => (alphaFour_bounds (alphaCylinderSource q) i).le

/-- The actual alpha cylinder is a map into the original closed four-cube. -/
def alphaCylinderCube : C(AlphaClosedCylinder, alphaCube 4) :=
  ⟨fun q => ⟨alphaFour (alphaCylinderSource q), alphaCylinder_mem_cube q⟩,
    (alphaFour.continuous.comp alphaCylinderSource.continuous).subtype_mk alphaCylinder_mem_cube⟩

theorem injective_alphaCylinderCube : Injective alphaCylinderCube := by
  intro q r he
  have hs := injective_alphaFour (congrArg Subtype.val he)
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun z : AlphaFourSource => (z.1 : ℝ)) hs
  · exact congrArg (fun z : AlphaFourSource => z.2) hs

/-- This inverse is defined only on the true image of the actual alpha. -/
def alphaImageInverse : C(range alphaFour, AlphaFourSource) :=
  ⟨isOpenEmbedding_alphaFour.isEmbedding.toHomeomorph.symm,
    isOpenEmbedding_alphaFour.isEmbedding.toHomeomorph.symm.continuous⟩

@[simp] theorem alphaImageInverse_apply (y : range alphaFour) :
    alphaFour (alphaImageInverse y) = y.1 := by
  exact congrArg Subtype.val
    (isOpenEmbedding_alphaFour.isEmbedding.toHomeomorph.apply_symm_apply y)

/-- A compact-open neighborhood really forces the original cube map to carry
all of the actual closed alpha cylinder into the open alpha image. -/
def alphaRangeNeighborhood : TopologicalSpace.Opens Emb4 :=
  ⟨{h | MapsTo h.1 (range alphaCylinderCube) (range alphaFour)},
    (ContinuousMap.isOpen_setOfPred_mapsTo
      (isCompact_range alphaCylinderCube.continuous)
      isOpenEmbedding_alphaFour.isOpen_range).preimage continuous_subtype_val⟩

theorem alphaEmbeddingInclusion_mem_rangeNeighborhood :
    alphaEmbeddingInclusion ∈ alphaRangeNeighborhood := by
  rintro x ⟨q, rfl⟩
  exact ⟨alphaCylinderSource q, rfl⟩

private def alphaRangeInclusion : alphaRangeNeighborhood :=
  ⟨alphaEmbeddingInclusion, alphaEmbeddingInclusion_mem_rangeNeighborhood⟩

private def alphaCylinderEval :
    C(alphaRangeNeighborhood × AlphaClosedCylinder, AlphaFourSpace) :=
  ⟨fun p => p.1.1.1 (alphaCylinderCube p.2),
    continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (alphaCylinderCube.continuous.comp continuous_snd))⟩

private theorem alphaCylinderEval_mem (p : alphaRangeNeighborhood × AlphaClosedCylinder) :
    alphaCylinderEval p ∈ range alphaFour :=
  p.1.property ⟨p.2, rfl⟩

private def alphaConjugatedRaw :
    C(alphaRangeNeighborhood × AlphaClosedCylinder, AlphaFourSource) :=
  alphaImageInverse.comp
    ⟨fun p => ⟨alphaCylinderEval p, alphaCylinderEval_mem p⟩,
      alphaCylinderEval.continuous.subtype_mk alphaCylinderEval_mem⟩

private theorem alphaConjugatedRaw_formula (h : alphaRangeNeighborhood)
    (q : AlphaClosedCylinder) :
    alphaFour (alphaConjugatedRaw (h, q)) = h.1.1 (alphaCylinderCube q) :=
  alphaImageInverse_apply _

private theorem alphaConjugatedRaw_inclusion (q : AlphaClosedCylinder) :
    alphaConjugatedRaw (alphaRangeInclusion, q) = alphaCylinderSource q := by
  apply injective_alphaFour
  rw [alphaConjugatedRaw_formula]
  rfl

private def alphaConjugatedHeightError :
    C(alphaRangeNeighborhood × AlphaClosedCylinder, ℝ) :=
  ⟨fun p => ((alphaConjugatedRaw p).1 : ℝ) - (p.2.1 : ℝ), by fun_prop⟩

private def alphaSmallSet : Set alphaRangeNeighborhood :=
  {h | MapsTo (alphaConjugatedHeightError.curry h) univ
    (Ioo (-(1 / 100 : ℝ)) (1 / 100))}

private theorem isOpen_alphaSmallSet : IsOpen alphaSmallSet :=
  (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_Ioo).preimage
    alphaConjugatedHeightError.curry.continuous

private theorem alphaRangeInclusion_mem_smallSet : alphaRangeInclusion ∈ alphaSmallSet := by
  intro q _
  change -(1 / 100 : ℝ) < ((alphaConjugatedRaw (alphaRangeInclusion, q)).1 : ℝ) - q.1 ∧
    ((alphaConjugatedRaw (alphaRangeInclusion, q)).1 : ℝ) - q.1 < 1 / 100
  rw [alphaConjugatedRaw_inclusion]
  change -(1 / 100 : ℝ) < (q.1 : ℝ) - q.1 ∧ (q.1 : ℝ) - q.1 < 1 / 100
  constructor <;> norm_num

/-- The actual small original-embedding neighborhood; both range and height
conditions have been produced from the inclusion and compactness. -/
def alphaEmbeddingNeighborhood : TopologicalSpace.Opens Emb4 :=
  ⟨(Subtype.val '' alphaSmallSet) ∩ (alphaCentralNeighborhood : Set Emb4),
    (alphaRangeNeighborhood.isOpen.isOpenMap_subtype_val _ isOpen_alphaSmallSet).inter
      alphaCentralNeighborhood.isOpen⟩

theorem alphaEmbeddingInclusion_mem_neighborhood :
    alphaEmbeddingInclusion ∈ alphaEmbeddingNeighborhood := by
  refine ⟨⟨alphaRangeInclusion, alphaRangeInclusion_mem_smallSet, rfl⟩, ?_⟩
  rintro x ⟨y, rfl⟩ i
  exact lt_of_le_of_lt (y.property i) (by norm_num)

/-- The original small embedding sends the entire original two-cube strictly
inside the three-cube, independently of the height-only conjugate estimate. -/
theorem alphaEmbeddingNeighborhood_central_image (h : alphaEmbeddingNeighborhood)
    (x : alphaCube 2) (i : Fin 4) : |h.1.1 (alphaCubeTwoInFour x) i| < 3 :=
  h.property.2 ⟨x, rfl⟩ i

/-- The genuine inclusion parameter in the actual open neighborhood. -/
def alphaInclusionParameter : alphaEmbeddingNeighborhood :=
  ⟨alphaEmbeddingInclusion, alphaEmbeddingInclusion_mem_neighborhood⟩

private theorem alphaNeighborhood_mem_range (h : alphaEmbeddingNeighborhood) :
    h.1 ∈ alphaRangeNeighborhood := by
  obtain ⟨h₀, _, he⟩ := h.property.1
  exact he ▸ h₀.property

private def alphaSmallToRange : C(alphaEmbeddingNeighborhood, alphaRangeNeighborhood) :=
  ⟨fun h => ⟨h.1, alphaNeighborhood_mem_range h⟩,
    continuous_subtype_val.subtype_mk alphaNeighborhood_mem_range⟩

private theorem alphaSmallToRange_mem_small (h : alphaEmbeddingNeighborhood) :
    alphaSmallToRange h ∈ alphaSmallSet := by
  obtain ⟨h₀, hh₀, he⟩ := h.property.1
  have he' : h₀ = alphaSmallToRange h := Subtype.ext he
  exact he' ▸ hh₀

/-- The actual source-valued conjugate; every image-inverse membership is proved. -/
def alphaConjugatedSource :
    C(alphaEmbeddingNeighborhood × AlphaClosedCylinder, AlphaFourSource) :=
  alphaConjugatedRaw.comp
    ⟨fun p => (alphaSmallToRange p.1, p.2),
      (alphaSmallToRange.continuous.comp continuous_fst).prodMk continuous_snd⟩

/-- The original requested real-cylinder family, jointly continuous in the
original small embedding rather than separately chosen fibre maps. -/
def alphaConjugatedFamily :
    C(alphaEmbeddingNeighborhood × AlphaClosedCylinder, ℝ × AlphaFourTorus) :=
  ⟨fun p => (((alphaConjugatedSource p).1 : ℝ), (alphaConjugatedSource p).2), by fun_prop⟩

theorem alphaConjugatedSource_formula (h : alphaEmbeddingNeighborhood)
    (q : AlphaClosedCylinder) :
    alphaFour (alphaConjugatedSource (h, q)) = h.1.1 (alphaCylinderCube q) :=
  alphaConjugatedRaw_formula (alphaSmallToRange h) q

theorem alphaConjugatedFamily_mem_interval (h : alphaEmbeddingNeighborhood)
    (q : AlphaClosedCylinder) : (alphaConjugatedFamily (h, q)).1 ∈ alphaInterval :=
  (alphaConjugatedSource (h, q)).1.property

/-- This is the exact original alpha-inverse conjugation equation. -/
theorem alphaConjugatedFamily_formula (h : alphaEmbeddingNeighborhood)
    (q : AlphaClosedCylinder) :
    alphaFour (⟨(alphaConjugatedFamily (h, q)).1,
        alphaConjugatedFamily_mem_interval h q⟩,
      (alphaConjugatedFamily (h, q)).2) = h.1.1 (alphaCylinderCube q) :=
  alphaConjugatedSource_formula h q

theorem injective_alphaConjugatedFamily (h : alphaEmbeddingNeighborhood) :
    Injective (fun q => alphaConjugatedFamily (h, q)) := by
  intro q r he
  have hs : alphaConjugatedSource (h, q) = alphaConjugatedSource (h, r) := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst he
    · exact congrArg (fun z : ℝ × AlphaFourTorus => z.2) he
  apply injective_alphaCylinderCube
  apply h.1.property
  rw [← alphaConjugatedSource_formula, ← alphaConjugatedSource_formula, hs]

theorem alphaConjugatedFamily_height_lt (h : alphaEmbeddingNeighborhood)
    (q : AlphaClosedCylinder) :
    |(alphaConjugatedFamily (h, q)).1 - (q.1 : ℝ)| < 1 / 100 := by
  have hb : alphaConjugatedHeightError.curry (alphaSmallToRange h) q ∈
      Ioo (-(1 / 100 : ℝ)) (1 / 100) := alphaSmallToRange_mem_small h (mem_univ q)
  exact abs_lt.mpr hb

theorem alphaConjugatedFamily_height_bound (h : alphaEmbeddingNeighborhood)
    (q : AlphaClosedCylinder) :
    |(alphaConjugatedFamily (h, q)).1 - (q.1 : ℝ)| ≤ 1 / 100 :=
  (alphaConjugatedFamily_height_lt h q).le

/-- The parameter given by the original inclusion produces literal cylinder inclusion. -/
@[simp] theorem alphaConjugatedFamily_inclusion (q : AlphaClosedCylinder) :
    alphaConjugatedFamily (alphaInclusionParameter, q) = ((q.1 : ℝ), q.2) := by
  have he : alphaSmallToRange alphaInclusionParameter = alphaRangeInclusion := rfl
  change (((alphaConjugatedRaw (alphaSmallToRange alphaInclusionParameter, q)).1 : ℝ),
    (alphaConjugatedRaw (alphaSmallToRange alphaInclusionParameter, q)).2) = _
  rw [he, alphaConjugatedRaw_inclusion]
  rfl

end EdwardsKirbyPeriodization
