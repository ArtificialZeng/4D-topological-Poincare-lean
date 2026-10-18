import Poincare4D.Freedman.Casson.FiniteCancellation.ActualFiniteStandardPair

/-!
The actual setwise finite pair induces an honest homeomorphism of the WHOLE
attaching parameter spaces. This is not a prescribed normal/framing formula.
It is precisely the trace change needed for replacement in an adjunction.
Freedman (1982), p.394 footnote 8, uses a relative ball/solid-torus pair.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonGeneralConsumer
open Set Metric Topology
open DifferentialGeometry.Topology
open CassonStandardHandle CassonFiniteStandardPair

abbrev OriginalTrace := FiniteKinkPorts.OuterTorus 1
abbrev StandardTrace := loopCircle × Disk
abbrev Bidisk := Disk × Disk

/-- The actual full attaching map is an embedding into the same finite filling. -/
theorem isClosedEmbedding_correctedInclusion (sign : Fin 1 → Bool) :
    IsClosedEmbedding (correctedInclusion sign) :=
  (CoreFramedTubeBridge.isClosedEmbedding_parentInclusion sign
    FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns).comp
    (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark sign)

/-- The independent standard attaching region includes its entire normal rim. -/
theorem isClosedEmbedding_standardAttaching : IsClosedEmbedding standardAttaching := by
  have hc : Continuous standardAttaching := by
    unfold standardAttaching
    exact (((continuous_subtype_val.comp
      FiniteOuterTorusTwist.phaseCoordinate.continuous).comp continuous_fst).subtype_mk
        (fun p => by simp)).prodMk continuous_snd
  apply hc.isClosedEmbedding
  intro a b h
  apply Prod.ext
  · apply FiniteOuterTorusTwist.phaseCoordinate.injective
    apply Subtype.ext
    exact congrArg (fun p : Bidisk => (p.1 : ℂ)) h
  · exact congrArg (fun p : Bidisk => p.2) h

/-- Choose the existing theorem's map; no new recognition hypothesis. -/
def finitePair (sign : Fin 1 → Bool) : FiniteSingleCancellation.Filled sign ≃ₜ Bidisk :=
  (exists_actual_finite_standard_pair sign).choose

theorem finitePair_image (sign : Fin 1 → Bool) :
    finitePair sign '' range (correctedInclusion sign) = range standardAttaching :=
  (exists_actual_finite_standard_pair sign).choose_spec

/-- The parameter change is DERIVED from the setwise pair theorem via the two
closed embeddings. Its value is not claimed to be the prescribed marking. -/
def finiteTrace (sign : Fin 1 → Bool) : OriginalTrace ≃ₜ StandardTrace :=
  ((isClosedEmbedding_correctedInclusion sign).isEmbedding.toHomeomorph.trans
    ((finitePair sign).isEmbedding.homeomorphImage (range (correctedInclusion sign)))).trans
      ((Homeomorph.setCongr (finitePair_image sign)).trans
        isClosedEmbedding_standardAttaching.isEmbedding.toHomeomorph.symm)

/-- Exact commutation on every original attaching parameter, including the rim.
The right-hand parameter is explicitly allowed to change. -/
theorem finiteTrace_commutes (sign : Fin 1 → Bool) (a : OriginalTrace) :
    finitePair sign (correctedInclusion sign a) = standardAttaching (finiteTrace sign a) := by
  have h := isClosedEmbedding_standardAttaching.isEmbedding.toHomeomorph.apply_symm_apply
    ((Homeomorph.setCongr (finitePair_image sign))
      ((finitePair sign).isEmbedding.homeomorphImage (range (correctedInclusion sign))
        ((isClosedEmbedding_correctedInclusion sign).isEmbedding.toHomeomorph a)))
  exact (congrArg Subtype.val h).symm

end Poincare4D.CassonGeneralConsumer
