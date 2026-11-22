import B2CSupportedZeroOneHeightR3b

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
  {Z : RelTriad U} {D : BoundaryData Z}

/-- Supported axial height movement and a native active strip on an ordered
state with distinct critical values. All state-field and tube gluing is proved. -/
def B2CSeparatedZeroOneIsolationSupplyR3b (A : AdmissibleInputR3 D) : Prop :=
  Pi1Data Z → ∀ S : AdmissibleState A, Ordered S.val → InjOn S.val.f (Crit S.val) →
    0 < countIndex S.val 0 → Nonempty (B2CSupportedZeroOneHeightR3b S)

theorem supported_zero_one_isolation_of_separated_heightR3b [SecondCountableTopology P]
    {A : AdmissibleInputR3 D} (supply : B2CSeparatedZeroOneIsolationSupplyR3b A) :
    B2CSupportedZeroOneIsolationR3b A := by
  letI : SigmaCompactSpace (W U) := b2c_ambient_sigmaCompactR3b
  intro hπ S hOrder hpos
  obtain ⟨S',hPrep,hCrit,hIndex,hDistinct,hBand,hCompare⟩ :=
    split_banded_critical_heights A.toPredecessor S.val S.property
      (fun _ hx => state_critical_native_interior S.val hx)
  have hOrd' : Ordered S' := by
    intro p hp q hq h
    have hP : p ∈ Crit S.val := hCrit ▸ hp
    have hQ : q ∈ Crit S.val := hCrit ▸ hq
    exact hCompare p hP q hQ (hOrder p hP q hQ (by rwa [hIndex p hp,hIndex q hq] at h))
  have hCounts := b2c_countIndex_reordered hCrit hIndex
  let S'B : AdmissibleState A := ⟨S',hBand⟩
  obtain ⟨H⟩ := supply hπ S'B hOrd' hDistinct ((hCounts 0).symm ▸ hpos)
  obtain ⟨T,hChange,hO,hC,hW⟩ := isolated_window_of_supported_heightR3b H
  exact ⟨T,b2c_changes_trans hPrep hChange,hO,fun k => (hC k).trans (hCounts k),hW⟩

theorem b2s3R3b_of_separated_supported_height [SecondCountableTopology P]
    {A : AdmissibleInputR3 D} (supply : B2CSeparatedZeroOneIsolationSupplyR3b A) : B2S3R3b A :=
  b2s3R3b_of_supported_isolation (supported_zero_one_isolation_of_separated_heightR3b supply)

end Poincare4D.B2S.StandaloneR3b
