import SmoothPieceLocalizationTarget
import SmoothPieceLocalizationRaw
import AnnulusOneChartLocalization

/-! Proof of CL-ACTUAL-SMOOTH-PIECE-LOCALIZATION: arbitrary finite smooth chart pieces of the ORIGINAL finite quotient,
restricted to one chosen compact region `K` of one chosen canonical chart `i`.

Route (generalizing cf1c23d39's same-point restriction):
- `chartMap i '' (val⁻¹' K)` is compact (cf1c23d39 `isCompact_chartImage`), hence closed in the T2 original quotient;
- `D' j` is the ORIGINAL-point preimage of it under the chart readout, which is continuous on the `D j` subtype (no
  global chart map is needed);
- `b j = transition (c j) i ∘ f j` is C∞ (cf1c23d39 `transition_contDiff`); canonical `chartMap_overlap_transition`
  gives exact coordinate equality, hence `b j '' D' j ⊆ K`, the mark, and the exact union equality. -/

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSmoothPieceLocalizationProof
open Set Topology GlobalSelfPlumbing
open scoped ContDiff
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap transition)
open ActualSmoothPieceLocalizationNext

theorem smoothPieceLocalizationTarget_holds : smoothPieceLocalizationTarget := by
  intro E _ _ ι _ n sign c D f i K hD hf hfs hK hKs
  classical
  let C : Set (FiniteKinkPlumbing.Space sign) := chartMap sign i '' (Subtype.val ⁻¹' K)
  have hCc : IsClosed C :=
    (ActualAnnulusOneChartLocalizationProof.isCompact_chartImage sign i hK hKs).isClosed
  -- the ORIGINAL chart readout, continuous on the `D j` subtype
  let g : ∀ j, D j → FiniteKinkPlumbing.Space sign := fun j x =>
    chartMap sign (c j) ⟨f j x, hfs j (mem_image_of_mem (f j) x.2)⟩
  have hg : ∀ j, Continuous (g j) := fun j =>
    (FiniteOrientationTransitions.isOpenEmbedding_chartMap sign (c j)).continuous.comp
      (((hf j).continuous.comp continuous_subtype_val).subtype_mk _)
  let D' : ι → Set E := fun j => Subtype.val '' (g j ⁻¹' C)
  let b : ι → E → Ambient := fun j => transition sign (c j) i ∘ f j
  have hD' : ∀ j, D' j ⊆ D j := by
    rintro j _ ⟨x, -, rfl⟩
    exact x.2
  -- (4) exact original-point membership
  have hmem : ∀ j x (hx : x ∈ D j), x ∈ D' j ↔
      chartMap sign (c j) ⟨f j x, hfs j (mem_image_of_mem (f j) hx)⟩ ∈ C := by
    intro j x hx
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro h
      exact ⟨⟨x, hx⟩, h, rfl⟩
  -- the canonical overlap law
  have key : ∀ j x (hx : x ∈ D' j), ∃ q : sourceSet i, (q : Ambient) ∈ K ∧ (q : Ambient) = b j x ∧
      chartMap sign i q = chartMap sign (c j) ⟨f j x, hfs j (mem_image_of_mem (f j) (hD' j hx))⟩ := by
    intro j x hx
    obtain ⟨q, hqK, hq⟩ := (hmem j x (hD' j hx)).mp hx
    exact ⟨q, hqK, FiniteOrientationTransitions.chartMap_overlap_transition sign (c j) i _ q hq.symm, hq⟩
  have hbK : ∀ j x, x ∈ D' j → b j x ∈ K := by
    intro j x hx
    obtain ⟨q, hqK, hqe, -⟩ := key j x hx
    rw [← hqe]
    exact hqK
  have hmark : ∀ j x (hx : x ∈ D' j), chartMap sign i ⟨b j x, hKs (hbK j x hx)⟩ =
      chartMap sign (c j) ⟨f j x, hfs j (mem_image_of_mem (f j) (hD' j hx))⟩ := by
    intro j x hx
    obtain ⟨q, -, hqe, hq⟩ := key j x hx
    rw [show (⟨b j x, hKs (hbK j x hx)⟩ : sourceSet i) = q from Subtype.ext hqe.symm]
    exact hq
  refine ⟨D', b, hD', fun j x hx => hKs (hbK j x hx), ?_, fun j => rfl, ?_, ?_, hmem, hmark, ?_⟩
  · intro j
    have : CompactSpace (D j) := isCompact_iff_compactSpace.mp (hD j)
    exact (hCc.preimage (hg j)).isCompact.image continuous_subtype_val
  · exact fun j => (ActualAnnulusOneChartLocalizationProof.transition_contDiff sign (c j) i).comp (hf j)
  · rintro j _ ⟨x, hx, rfl⟩
    exact hbK j x hx
  · ext y
    constructor
    · intro hy
      obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.mp hy
      obtain ⟨x, hx, hxq⟩ := hq
      obtain ⟨q', hq'K, hq'e, hq'⟩ := key j x hx
      have hqq : q = q' := Subtype.ext (hxq.symm.trans hq'e.symm)
      subst hqq
      exact ⟨mem_iUnion.mpr ⟨j, ⟨f j x, hfs j (mem_image_of_mem (f j) (hD' j hx))⟩,
        ⟨x, hD' j hx, rfl⟩, hq'.symm⟩, ⟨q, hq'K, rfl⟩⟩
    · rintro ⟨hy, hyC⟩
      obtain ⟨j, q', hq', rfl⟩ := mem_iUnion.mp hy
      obtain ⟨x, hx, hxq⟩ := hq'
      have hqx : q' = ⟨f j x, hfs j (mem_image_of_mem (f j) hx)⟩ := Subtype.ext hxq.symm
      subst hqx
      have hxD' : x ∈ D' j := (hmem j x hx).mpr hyC
      exact mem_iUnion.mpr ⟨j, ⟨b j x, hKs (hbK j x hxD')⟩, ⟨x, hxD', rfl⟩, hmark j x hxD'⟩

/-- The exact frozen raw consumer, applied to the real producer. -/
theorem exact_consumer : smoothPieceLocalizationTarget := exactRaw smoothPieceLocalizationTarget_holds

end Poincare4D.ActualSmoothPieceLocalizationProof

#print axioms Poincare4D.ActualSmoothPieceLocalizationProof.smoothPieceLocalizationTarget_holds
