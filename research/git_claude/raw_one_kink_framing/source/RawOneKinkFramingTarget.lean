import CandidateTargets

/-!
# CL-CASSON-RAW-ONE-KINK-FRAMING, frozen target: original raw one-kink full marked filling

Freedman (1982), p. 394, footnote 8:

> "The zero-framings are the unique framings so that the pair (k ∪ H₁ ∪ … ∪ Hₙ, ∂⁻k)
> is the 4-ball B⁴ with the unknotted solid torus imbedded in ∂B⁴."

This is the n = 1 calibration test of that criterion on the ORIGINAL raw model.
- `CoreCassonTarget.FilledParent sign` is `FiniteKinkActualChildren.Next sign 0 elim0`: the actual
  one-kink parent with a zero-kink child attached by the RAW child mark along the OLD chosen
  parent tube (`FiniteKinkGeneratorTubes.tube`, transported from `BoundaryPeriodicTube.tube`).
- The conclusion is the full-parameter marked pair. Every point of the entire corrected outer solid
  torus must go to its literal standard position: core circle AND whole normal disk.

The target is word for word the statement proposed in
`codex-desk/research/git_codex/casson_framing_dispatch/REPORT.md` §5 (commit 9956c2314). It is
also the `n = 1` instance of `CoreCassonTarget.CandidateFiniteCancellation`.

No framing, comparison, homeomorphism, isotopy or cancellation certificate is an input. It is NOT
asserted here. In particular, `ArbitraryFinite.exists_actual_finite_marked_pair` has the different
domain `CorrectedNext` (explicit parent tube), so it does not prove this target by itself.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.RawOneKinkFramingTargets

/-- Frozen raw target: the original one-kink filled parent is the standard compact handle as a
FULLY marked pair, for either sign of the single self-plumbing. -/
def rawOneKinkFillingMarkedTarget : Prop :=
  ∀ sign : Fin 1 → Bool,
    ∃ h : Poincare4D.CoreCassonTarget.FilledParent sign ≃ₜ
        Poincare4D.CoreCassonTarget.StandardCompactHandle 1,
      ∀ a : Poincare4D.FiniteKinkPorts.OuterTorus 1,
        h (Poincare4D.FiniteKinkActualChildren.parentInclusion sign
            (fun _ => 0) (fun _ => Fin.elim0)
            (Poincare4D.FiniteCorrectedOuterMark.correctedMark sign a)) =
          (⟨a.1.val, Metric.sphere_subset_closedBall a.1.property⟩, a.2)

end Poincare4D.RawOneKinkFramingTargets

#print Poincare4D.RawOneKinkFramingTargets.rawOneKinkFillingMarkedTarget
#print Poincare4D.CoreCassonTarget.FilledParent
#print Poincare4D.FiniteKinkActualChildren.attachMap
