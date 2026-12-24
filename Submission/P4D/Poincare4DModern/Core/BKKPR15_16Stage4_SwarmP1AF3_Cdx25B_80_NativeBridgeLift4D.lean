import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_79_ExitTurnModelLift4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Lift a regular seam model into the native base domain, obtaining
global cross-piece separation from the radial certificate. This
does not assert existence or avoidance of the seam model itself. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

theorem cdx25B_lift_native_radial_bridge
    {F : Euc4 → M} {U_nat : Set Euc4} (hU : IsOpen U_nat)
    (hFcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U_nat)
    (hFbij : ∀ p ∈ U_nat, Function.Bijective (fderiv ℝ (chartAt Euc4 (F p) ∘ F) p))
    (hFinj : InjOn F U_nat)
    (A : Cdx25B2RegularAnnulus M) {R : ℝ}
    (hA : A.F '' cdx25B_openAnnulus ⊆ F '' (U_nat ∩ {p | R < ‖(euc4ToEuc2Prod p).2‖}))
    {V : Set Euc4} {Φ : Euc4 → Euc4}
    (hV : IsOpen V) (hAnn : cdx25B_annulus ⊆ V)
    (hΦcd : ContDiffOn ℝ ∞ Φ V)
    (hΦbij : ∀ p ∈ V, Function.Bijective (fderiv ℝ Φ p))
    (hΦinj : InjOn Φ cdx25B_annulus)
    (hΦsub : Φ '' cdx25B_annulus ⊆ U_nat ∩ {p | ‖(euc4ToEuc2Prod p).2‖ ≤ R}) :
    ∃ E : Cdx25B2RegularAnnulus M,
      E.F = F ∘ Φ ∧
      Disjoint (A.F '' cdx25B_openAnnulus) (E.F '' cdx25B_annulus) ∧
      E.F '' cdx25B_annulus ⊆ F '' (U_nat ∩ {p | ‖(euc4ToEuc2Prod p).2‖ ≤ R}) := by
  obtain ⟨hO,hcd,hbij⟩ := cdx25B2_precomp_regular hV hU hFcd hFbij hΦcd hΦbij
  let E : Cdx25B2RegularAnnulus M := {
    U := V ∩ Φ ⁻¹' U_nat
    F := F ∘ Φ
    hU := hO
    hSub := fun p hp => ⟨hAnn hp,(hΦsub ⟨p,hp,rfl⟩).1⟩
    hcd := hcd
    hbij := hbij
    hinj := fun p hp q hq he =>
      hΦinj hp hq (hFinj (hΦsub ⟨p,hp,rfl⟩).1 (hΦsub ⟨q,hq,rfl⟩).1 he) }
  have hE : E.F '' cdx25B_annulus ⊆ F '' (U_nat ∩ {p | ‖(euc4ToEuc2Prod p).2‖ ≤ R}) := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨Φ p,hΦsub ⟨p,hp,rfl⟩,rfl⟩
  exact ⟨E,rfl,cdx25B_native_radial_separation hFinj hA hE,hE⟩

#print axioms cdx25B_lift_native_radial_bridge
end Poincare4DModern.Core
