import OriginalLowerExtension
import CapAttachmentBoundary
import EndModelSupport

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped NNReal
namespace Poincare4D.CompactLowerNormalExtension
open PositiveConeGauge PositiveConeCompactCollar EndRoundingSameCut EndLocalRounding
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment
variable {n k : ℕ} (hk : k≤n) (c ε : ℝ) (hε : 0<ε)

theorem lowerForward_moved_bounds (C : Config) (D : ℝ) (hD : 0<D) (s : unitInterval)
    (z : lowerCone hk c ε) (hm : lowerForward hk c ε hε C D hD s z≠z) :
    lowerDepth hk ε z.1<D ∧ energy (lowerToCoordinates hk c ε hε z).2.1<C.outer^2 := by
  constructor
  · exact lt_of_not_ge (fun hz => hm (lowerForward_deep_fixed hk c ε hε C D hD s z hz))
  · exact lt_of_not_ge (fun hz => hm (lowerForward_outer_fixed hk c ε hε C D hD s z hz))

/-- Exact identity in the ORIGINAL Morse coordinates and ORIGINAL real inward
time. This controls the full vector/time region, not merely the positive block. -/
theorem lower_ambient_quadratic_identity (z : lowerCone hk c ε) :
    morseNorm n z.1.1^2+2*z.1.2=
      2*ε+2*energy (lowerToCoordinates hk c ε hε z).2.1+lowerDepth hk ε z.1 := by
  rw [morseNorm_sq_split hk]
  change ‖posPart hk z.1.1‖^2+‖negPart hk z.1.1‖^2+2*z.1.2=
    2*ε+2*(‖posPart hk z.1.1‖^2+2*z.1.2)+
      (‖negPart hk z.1.1‖^2-2*ε-‖posPart hk z.1.1‖^2-2*z.1.2)
  ring

theorem lowerForward_moved_size_lt (C : Config) (D : ℝ) (hD : 0<D) (s : unitInterval)
    (z : lowerCone hk c ε) (hm : lowerForward hk c ε hε C D hD s z≠z) :
    morseNorm n z.1.1^2+2*z.1.2<2*ε+2*C.outer^2+D := by
  obtain ⟨hd,he⟩ := lowerForward_moved_bounds hk c ε hε C D hD s z hm
  rw [lower_ambient_quadratic_identity hk c ε hε z]
  linarith only [hd,he]

theorem lowerForward_moved_image_size_lt (C : Config) (D : ℝ) (hD : 0<D) (s : unitInterval)
    (z : lowerCone hk c ε) (hm : lowerForward hk c ε hε C D hD s z≠z) :
    morseNorm n (lowerForward hk c ε hε C D hD s z).1.1^2+
      2*(lowerForward hk c ε hε C D hD s z).1.2<2*ε+2*C.outer^2+D := by
  apply lowerForward_moved_size_lt hk c ε hε C D hD s
  intro hfixed
  exact hm ((lowerHomeomorph hk c ε hε C D hD s).injective hfixed)

theorem normalValue_eq_depth (z : lowerCone hk c ε) :
    morseNormalForm hk c z.1.1+z.1.2=c-ε-lowerDepth hk ε z.1/2 := by
  rw [morseNormalForm_split]
  dsimp [lowerDepth]
  ring

theorem lowerForward_preserves_value (C : Config) (D : ℝ) (hD : 0<D) (s : unitInterval)
    (z : lowerCone hk c ε) :
    morseNormalForm hk c (lowerForward hk c ε hε C D hD s z).1.1+
      (lowerForward hk c ε hε C D hD s z).1.2=morseNormalForm hk c z.1.1+z.1.2 := by
  rw [normalValue_eq_depth hk c ε,normalValue_eq_depth hk c ε,
    lowerForward_depth hk c ε hε]

/-- Ambient difference uses the original vector and real-time coordinates,
without assigning an artificial group structure to the lower sublevel. -/
def lowerDisplacement (C : Config) (D : ℝ) (hD : 0<D) (s : unitInterval)
    (z : lowerCone hk c ε) : MorseModel n × ℝ :=
  ((lowerForward hk c ε hε C D hD s z).1.1-z.1.1,
    (lowerForward hk c ε hε C D hD s z).1.2-z.1.2)

def supportQuadraticBound (C : Config) (D : ℝ) : ℝ := 2*ε+2*C.outer^2+D

include hε in
theorem supportQuadraticBound_pos (C : Config) (D : ℝ) (hD : 0<D) :
    0<supportQuadraticBound ε C D := by
  dsimp [supportQuadraticBound]
  positivity

theorem lower_compact_support_region (C : Config) (D : ℝ) :
    IsCompact ((Subtype.val : lowerCone hk c ε → MorseModel n × ℝ) ⁻¹'
      endRegion n (Real.sqrt (supportQuadraticBound ε C D))) := by
  exact (IsClosed.isClosedEmbedding_subtypeVal (isClosed_lowerCone hk c ε)).isCompact_preimage
    (endRegion_isCompact n _ (Real.sqrt_nonneg _))

theorem lowerDisplacement_tsupport_subset (C : Config) (D : ℝ) (hD : 0<D) (s : unitInterval) :
    tsupport (lowerDisplacement hk c ε hε C D hD s)⊆
      (Subtype.val : lowerCone hk c ε → MorseModel n × ℝ) ⁻¹'
        endRegion n (Real.sqrt (supportQuadraticBound ε C D)) := by
  have hK := lower_compact_support_region hk c ε C D
  apply closure_minimal _ hK.isClosed
  intro z hz
  have hm : lowerForward hk c ε hε C D hD s z≠z := by
    intro heq
    exact hz (by simp [lowerDisplacement,heq])
  have hsize := lowerForward_moved_size_lt hk c ε hε C D hD s z hm
  change 0≤z.1.2 ∧ morseNorm n z.1.1^2+2*z.1.2≤
    Real.sqrt (supportQuadraticBound ε C D)^2
  rw [Real.sq_sqrt (supportQuadraticBound_pos ε hε C D hD).le]
  exact ⟨z.2.1,hsize.le⟩

theorem lowerDisplacement_hasCompactSupport (C : Config) (D : ℝ) (hD : 0<D) (s : unitInterval) :
    HasCompactSupport (lowerDisplacement hk c ε hε C D hD s) :=
  (lower_compact_support_region hk c ε C D).of_isClosed_subset isClosed_closure
    (lowerDisplacement_tsupport_subset hk c ε hε C D hD s)

#print axioms lowerForward_moved_size_lt
#print axioms lowerDisplacement_hasCompactSupport
end Poincare4D.CompactLowerNormalExtension
