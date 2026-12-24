import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3MixedStripCollars4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3AnchoredWhitneyEnvelopes4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Compact controlled carriers of the actual framed mixed Whitney discs.
Unlike an arbitrary control-small filling, these carriers contain the
entire framed image of a uniform closed thickening of the model lens and
contain both original arcs exactly. -/

set_option autoImplicit false

noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section FramedCarrier

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δW : ControlRadius} {K_fill : Set M}
  {ρ_c : ℝ} {Φ_col : Euc4 → M}

/-- Reserve half the positive normal radius to obtain a compact carrier
with all core and boundary points and additional room for local moves. -/
def FramedWhitneyDiscOnCollar4D.compactCarrier
    (W : FramedWhitneyDiscOnCollar4D r δW K_fill ρ_c Φ_col) : Set M :=
  W.Ψ_W '' Metric.cthickening (W.r_W / 2) parabLens4D

theorem FramedWhitneyDiscOnCollar4D.compactCarrier_sub
    (W : FramedWhitneyDiscOnCollar4D r δW K_fill ρ_c Φ_col) :
    W.compactCarrier ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D :=
  Set.image_mono (Metric.cthickening_subset_thickening' W.hrW_pos (half_lt_self W.hrW_pos) _)

theorem FramedWhitneyDiscOnCollar4D.isCompact_compactCarrier
    (W : FramedWhitneyDiscOnCollar4D r δW K_fill ρ_c Φ_col) :
    IsCompact W.compactCarrier := by
  refine isCompact_parabLens4D.cthickening.image_of_continuousOn ?_
  exact W.contMDiffOn_Ψ.continuousOn.mono
    (Metric.cthickening_subset_thickening' W.hrW_pos (half_lt_self W.hrW_pos) _)

theorem FramedWhitneyDiscOnCollar4D.compactCarrier_small
    (W : FramedWhitneyDiscOnCollar4D r δW K_fill ρ_c Φ_col) :
    HasControlDiameter r δW W.compactCarrier :=
  W.small.mono W.compactCarrier_sub

theorem FramedWhitneyDiscOnCollar4D.compactCarrier_disjoint
    (W : FramedWhitneyDiscOnCollar4D r δW K_fill ρ_c Φ_col) :
    Disjoint W.compactCarrier K_fill :=
  W.disj_K.mono_left W.compactCarrier_sub

lemma FramedWhitneyDiscOnCollar4D.image_lens_subset_compactCarrier
    (W : FramedWhitneyDiscOnCollar4D r δW K_fill ρ_c Φ_col) :
    W.Ψ_W '' parabLens4D ⊆ W.compactCarrier :=
  Set.image_mono (Metric.self_subset_cthickening _)

end FramedCarrier

section ActualMixed

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}

namespace Stage3MixedWhitneyArcs

variable (D : Stage3MixedWhitneyArcs S)

/-- Every point of the chosen disc/sphere arc in the actual ambient
manifold belongs to the compact carrier of the framed Whitney filling
whose collar is normalized to the selected strips. -/
theorem image_subset_framedWhitney_compactCarrier
    (k : D.κ) {δW : ControlRadius} {ρ : ℝ} {Φ : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ)
    (hρ : 0 < ρ)
    (hF : ∀ s t : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
      Φ (parabSheetF (WithLp.toLp 2 ![s,t])) = D.discStripMap k (WithLp.toLp 2 ![s,t,(0:ℝ),0]))
    (hG : ∀ t s : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
      Φ (parabSheetG (WithLp.toLp 2 ![t,s])) = D.sphereStripMap k (WithLp.toLp 2 ![t,s,(0:ℝ),0])) :
    D.image k ⊆ W.compactCarrier := by
  intro x hx
  rcases hx with ⟨u,rfl⟩ | ⟨u,rfl⟩
  · let s : ℝ := 2 * (u : ℝ) - 1
    have hs : s ∈ Set.Icc (-1 : ℝ) 1 := by
      constructor <;> dsimp [s] <;> linarith [u.2.1,u.2.2]
    have hsabs : |s| ≤ 1 := abs_le.mpr hs
    have hu : stripClock s hs = u := by
      apply Subtype.ext
      change (s+1)/2 = (u:ℝ)
      dsimp [s]
      ring
    have hz : parabSheetF (WithLp.toLp 2 ![s,(0:ℝ)]) ∈ parabLens4D := by
      have hsq : s^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
      simp [parabLens4D, parabSheetF, hsabs] <;> linarith
    apply W.image_lens_subset_compactCarrier
    refine ⟨_,hz,?_⟩
    rw [W.eq_parabSheetF s 0 (by linarith [W.hrtop_pos,hsabs]) (by rw [abs_zero]; exact div_pos W.hrtop_pos (by norm_num)),
      hF s 0 (by linarith [hsabs]) (by rw [abs_zero]; exact div_pos hρ (by norm_num)), D.discStripMap_on_arc k s hs,hu]
  · let s : ℝ := 2 * (u : ℝ) - 1
    have hs : s ∈ Set.Icc (-1 : ℝ) 1 := by
      constructor <;> dsimp [s] <;> linarith [u.2.1,u.2.2]
    have hsabs : |s| ≤ 1 := abs_le.mpr hs
    have hu : stripClock s hs = u := by
      apply Subtype.ext
      change (s+1)/2 = (u:ℝ)
      dsimp [s]
      ring
    have hz : parabSheetG (WithLp.toLp 2 ![(0:ℝ),s]) ∈ parabLens4D := by
      have hsq : s^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
      simp [parabLens4D, parabSheetG, hsabs] <;> linarith
    apply W.image_lens_subset_compactCarrier
    refine ⟨_,hz,?_⟩
    rw [W.eq_parabSheetG 0 s (by linarith [W.hrtop_pos,hsabs]) (by rw [abs_zero]; exact div_pos W.hrtop_pos (by norm_num)),
      hG 0 s (by linarith [hsabs]) (by rw [abs_zero]; exact div_pos hρ (by norm_num)), D.sphereStripMap_on_arc k s hs,hu]

end Stage3MixedWhitneyArcs

end ActualMixed

#print axioms FramedWhitneyDiscOnCollar4D.isCompact_compactCarrier
#print axioms FramedWhitneyDiscOnCollar4D.compactCarrier_small
#print axioms Stage3MixedWhitneyArcs.image_subset_framedWhitney_compactCarrier

end Poincare4DModern.Core
