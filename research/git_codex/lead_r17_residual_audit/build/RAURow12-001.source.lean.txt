import H345MasterR4
import RelativeCancellationAssembly

/-! Row 12 (Actual 2/3-handle finite geometric cancellation):
compiled T3 connection terms and exact T3 gap propositions. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.RAU

open OriginalCountableMorseDecomposition Section10Skeleton Section10H6
open H2R5 H3 H345

/-! ## T3 CONNECTED terms (Row 12 accepted theorems -> Frame consumer inputs) -/

/-- Row 12's `Section10H6.cancellationProductTarget_holds` (`H6CModelFinish`) connects
directly to every certified exchanged chunk `H345.R4.ExchangedChunk F i` (and is already
wired into `H345.R4.Action.source` at `H345H6R4.lean:104`). -/
theorem r12_cancellationProduct_on_exchangedChunk_connected
    {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
    {R : OriginalRealization U} {O : H1.H1Output R}
    {B : BlueprintR21 O} {Φ : FlowExportR3 B}
    {Pk : PackageR3 B Φ} {H : R2.H4Read Pk}
    (F : R4.Action Pk H) (i : ℕ) (Xc : R4.ExchangedChunk F i) :
    Nonempty (TriadProduct Xc.triad) :=
  cancellationProductTarget_holds Xc.triad Xc.certificate Xc.presentation

/-- Row 12's one-pair smooth actual-W cancellation theorem
`ActualRelativeCancellationAssemblyProof.relativeCancellationAssemblyTarget_holds`
is compiled in the master environment (parametric in smooth original Morse data,
moved-singleton `ψ`, isotopy `Ψ`, and single-cell hypotheses). -/
theorem r12_smooth_onePair_cancellation_compiled :
    Poincare4D.ActualRelativeCancellationAssemblyNext.relativeCancellationAssemblyTarget :=
  Poincare4D.ActualRelativeCancellationAssemblyProof.relativeCancellationAssemblyTarget_holds

/-! ## T3 GAP propositions (exact missing statements for Row 12 consumers) -/

/-- GAP R12.1: Constructing an intrinsically collared, cancelling exchanged chunk
`H345.R4.ExchangedChunk F i` (`oneChunkExchangeTarget F i`, i.e., `SideRetentionLeaf`,
`TopCertificate`, and `CancellingPresentation` reading `F.descending` / `F.ascending`). -/
def R12Gap_OneChunkExchange : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
    {R : OriginalRealization U} {O : H1.H1Output R}
    {B : BlueprintR21 O} {Φ : FlowExportR3 B}
    {Pk : PackageR3 B Φ} {H : R2.H4Read Pk}
    (F : R4.Action Pk H) (i : ℕ),
    R4.oneChunkExchangeTarget F i

/-- GAP R12.2: Producing H2's finite handle-cancellation leaves (`B2Target` on `Yrounded`/`Qrounded`,
`B3aTargetR2`/`B3bTargetR2`, `C2Target`, `D1TargetR2`, `D2Target`) for an actual anchored H2 frame
`F : H2F.FrameDataR2 O labels`. -/
def R12Gap_H2HandleCancellationAndSlides (labels : H2F.Diagram106Labels) : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
    (seed : OriginalRealization U) (O : H2F.AnchoredOutput seed),
    ∃ F : H2F.FrameDataR2 O labels,
      (∀ i, H2F.B2Target (F.Yrounded i) (F.Ystate i)) ∧
      (∀ i, H2F.B2Target (F.Qrounded i) (F.Qstate i)) ∧
      (∀ i, H2F.B3aTargetR2 (F.Ynative i)) ∧
      (∀ i, H2F.B3aTargetR2 (F.Qnative i)) ∧
      (∀ i, H2F.B3bTargetR2 (F.Ynative i)) ∧
      (∀ i, H2F.B3bTargetR2 (F.Qnative i)) ∧
      (∀ i, H2F.C2Target (F.B i)) ∧
      (∀ i, H2F.D1TargetR2 (F.layout.Z i) (F.X i)) ∧
      (∀ i, H2F.D2Target (F.X i))

end Poincare4D.RAU
