import OriginalUpperTransport

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Poincare4D.NativeSuspensionFlow
open ProperCobordism NativeComparisonTransport NativeCriticalAttachment
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment ProperMorseHandleCharts
variable {P:Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U:Opens P}
variable {g:CappedCylinder (U:Set P)→ℝ} {f₀:P→ℝ} {f₁:U→ℝ}
  {k:ℕ} {hk:k≤5} {c a:ℝ} {D:MorseChart 5 k hk c fiveModel g}
  {S:Set (CappedCylinder (U:Set P))} {T:InteriorRounding U g f₀ f₁ D S a}
  {C:ComparisonSuspension U T}

/-- The actual lower/handle adjunction now maps homeomorphically onto the
ENTIRE ORIGINAL upper sublevel. Both maps and all continuity are constructed,
by composing the accepted rounded attachment with the actual native flow. -/
def SuspensionDynamics.originalHandleAttachment (F:SuspensionDynamics U C) :
    Handle.AdjunctionSpace k (5-k) (roundingAttaching (roundingChart D) T.q) ≃ₜ
      SublevelSpace g (c+T.q.ε) :=
  T.attachment.trans F.roundedToOriginalUpper

theorem SuspensionDynamics.originalHandleAttachment_point (F:SuspensionDynamics U C)
    (z:Handle.AdjunctionSpace k (5-k) (roundingAttaching (roundingChart D) T.q)) :
    (F.originalHandleAttachment z).val=(F.flow ((T.attachment z).val,0) 1).1 := rfl

theorem SuspensionDynamics.originalHandleAttachment_inverse (F:SuspensionDynamics U C)
    (z:SublevelSpace g (c+T.q.ε)) :
    F.originalHandleAttachment.symm z=T.attachment.symm (F.roundedToOriginalUpper.symm z) := rfl

theorem SuspensionDynamics.originalHandleAttachment_lower (F:SuspensionDynamics U C)
    (x:SublevelSpace g (c-T.q.ε)) :
    (F.originalHandleAttachment (Handle.lower (roundingAttaching (roundingChart D) T.q) x)).val =
      (F.flow (morseCapRoundedLowerRound hk c T.q.ε T.q.r T.q.δ T.q.θ (roundingChart D) x.val,0) 1).1 := by
  rw [F.originalHandleAttachment_point,T.lower_point]

theorem SuspensionDynamics.originalHandleAttachment_handle (F:SuspensionDynamics U C)
    (d:Handle.StandardHandle k (5-k)) :
    (F.originalHandleAttachment (Handle.cell (roundingAttaching (roundingChart D) T.q) d)).val =
      (F.flow (handleRoundEmbedding hk c T.q.ε T.q.r T.q.δ T.q.θ (roundingChart D) d,0) 1).1 := by
  rw [F.originalHandleAttachment_point,T.handle_point]

/-- Separate bottom preimage control on the original attaching quotient. -/
theorem SuspensionDynamics.originalHandleAttachment_bottom (F:SuspensionDynamics U C)
    (hB:range (bottom (U:Set P))⊆S)
    (z:Handle.AdjunctionSpace k (5-k) (roundingAttaching (roundingChart D) T.q)) :
    (F.originalHandleAttachment z).val∈range (bottom (U:Set P)) ↔
      ∃x:SublevelSpace g (c-T.q.ε),x.val∈range (bottom (U:Set P)) ∧
        z=Handle.lower (roundingAttaching (roundingChart D) T.q) x :=
  ((F.roundedToOriginalUpper_ends (T.attachment z)).1).trans
    (T.protected_preimage _ hB z)

/-- Separate top preimage control on the original attaching quotient. -/
theorem SuspensionDynamics.originalHandleAttachment_top (F:SuspensionDynamics U C)
    (hT:range (top (U:Set P))⊆S)
    (z:Handle.AdjunctionSpace k (5-k) (roundingAttaching (roundingChart D) T.q)) :
    (F.originalHandleAttachment z).val∈range (top (U:Set P)) ↔
      ∃x:SublevelSpace g (c-T.q.ε),x.val∈range (top (U:Set P)) ∧
        z=Handle.lower (roundingAttaching (roundingChart D) T.q) x :=
  ((F.roundedToOriginalUpper_ends (T.attachment z)).2).trans
    (T.protected_preimage _ hT z)

/-- Construct the true crossing for the already constructed actual
suspension. The chosen homeomorphism is explicitly the proved composition. -/
theorem exists_original_handle_attachment (C:ComparisonSuspension U T) :
    ∃F:SuspensionDynamics U C,
      ∃A:Handle.AdjunctionSpace k (5-k) (roundingAttaching (roundingChart D) T.q) ≃ₜ
          SublevelSpace g (c+T.q.ε),
        A=T.attachment.trans F.roundedToOriginalUpper := by
  obtain ⟨F⟩ := exists_comparison_suspension_dynamics U C
  exact ⟨F,F.originalHandleAttachment,rfl⟩
end Poincare4D.NativeSuspensionFlow
