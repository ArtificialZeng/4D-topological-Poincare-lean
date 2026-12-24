import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.TwoScaleProp16InterfaceV3_4D
import Submission.P4D.Poincare4DModern.Core.SmoothGropeSurgeryAndKirby13_2

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual open smooth extension of the closed V3 Whitney collar. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Topology Manifold ContDiff

/-- The regular extension specified at the V3 handoff, which is injective
on the closed handle annulus, is smoothly invertible on an open
neighborhood of that entire annulus. In particular the inverse coordinates
include the inner seam, not just the open annular interior. -/
theorem P1BGeometricHandoffV3.exists_openCollarChart
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ) :
    ∃ (W : Set Euc4) (inv : M → Euc4),
      IsOpen W ∧
      (∀ p : outerCollarAnnulus, handleToEuc4 p.1 ∈ W) ∧
      W ⊆ Q.collarDomain k ∧
      InjOn (Q.collarExt k) W ∧
      IsOpen (Q.collarExt k '' W) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (Q.collarExt k '' W) ∧
      (∀ z ∈ W, inv (Q.collarExt k z) = z) ∧
      (∀ y ∈ Q.collarExt k '' W, Q.collarExt k (inv y) = y) ∧
      (∀ p : outerCollarAnnulus, inv ((OG.outerCollar k).collarMap p) = handleToEuc4 p.1) := by
  let A : Set Euc4 := range (fun p : outerCollarAnnulus => handleToEuc4 p.1)
  have hcpt : CompactSpace outerCollarAnnulus := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace StandardHandle := inferInstance
    have hcl : IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖} :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  have hA : IsCompact A :=
    isCompact_range (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)
  have hsub : A ⊆ Q.collarDomain k := by
    rintro _ ⟨p, rfl⟩
    exact Q.collarDomain_contains k p
  have hinj : InjOn (Q.collarExt k) A := by
    rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ heq
    rw [Q.collarExt_eq,Q.collarExt_eq] at heq
    rw [(OG.outerCollar k).isEmbedding.injective heq]
  obtain ⟨W,inv,hW,hAW,hWU,hIW,hopen,hcd,hleft,hright⟩ :=
    exists_open_diffeo_of_compact_injOn
      (Q.collarDomain_open k) hA hsub (Q.collarExt_smooth k)
      (Q.collarExt_regular k) hinj
  have hmem (p : outerCollarAnnulus) : handleToEuc4 p.1 ∈ W := hAW ⟨p,rfl⟩
  refine ⟨W,inv,hW,hmem,hWU,hIW,hopen,hcd,hleft,hright,fun p => ?_⟩
  rw [← Q.collarExt_eq k p]
  exact hleft _ (hmem p)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.P1BGeometricHandoffV3.exists_openCollarChart
