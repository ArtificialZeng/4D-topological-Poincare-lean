import Poincare4D.FiniteNormalCharts
import Poincare4D.FiniteCommonGeneratorBlocks
import Poincare4D.PlumbingOrientationTransitions
import Poincare4D.FiniteKinkBoundaryDefs

/-! Actual full seam charts for every finite kink. The common open quotient
transports the entire one-kink seam chart, including its gluing level. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteOrientationTransitions
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing
open GlobalPlumbingSeam
variable {n : ℕ}

theorem highOutside_mem_corridor (b : Bool) (p : highPiece) :
    ((highOutside b p).1 : Plane) ∈ TwoKinkGeneratorTubes.corridor := by
  have hz := p.1.2.2.1
  have hn := norm_add_le (GlobalSelfPlumbing.center b) (p.1 : Ambient).1
  rw [norm_center] at hn
  norm_num [portRadius, GlobalPlumbingSeam.width] at hz
  constructor
  · change |(GlobalSelfPlumbing.center b + (p.1 : Ambient).1).re| < 11 / 8
    exact (Complex.abs_re_le_norm _).trans_lt (by linarith)
  · change |(GlobalSelfPlumbing.center b + (p.1 : Ambient).1).im| < 1 / 2
    have hi := Complex.abs_im_le_norm (p.1 : Ambient).1
    cases b <;> simp only [GlobalSelfPlumbing.center, Bool.false_eq_true, ↓reduceIte,
      Complex.add_im, Complex.one_im, Complex.neg_im, neg_zero, zero_add] <;> linarith

def highCorridor (b : Bool) (p : highPiece) : TwoKinkGeneratorTubes.CorridorOutside :=
  (⟨(highOutside b p).1, highOutside_mem_corridor b p⟩, (highOutside b p).2)

theorem seam_mem_common (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) (p : Source) :
    (⟨a.1, seamMap (sign a.1) a.2 p⟩ : Σ k, Space (sign k)) ∈
      range (FiniteKinkGeneratorTubes.oldMap sign) := by
  by_cases hp : p ∈ lowPiece
  · rw [seamMap_low (sign a.1) a.2 ⟨p, hp⟩]
    exact FiniteKinkGeneratorTubes.local_mem_oldMap sign a.1 _
  · rw [seamMap_high (sign a.1) a.2 ⟨p, not_low_mem_high hp⟩]
    exact FiniteKinkGeneratorTubes.outside_mem_oldMap sign a.1 _
      (highOutside_mem_corridor a.2 _)

def commonRangeHomeomorph (sign : Fin n → Bool) :
    FiniteKinkGeneratorTubes.CommonSpace sign ≃ₜ range (FiniteKinkGeneratorTubes.oldMap sign) :=
  (FiniteKinkGeneratorTubes.isOpenEmbedding_oldMap sign).isEmbedding.toHomeomorph

def seamLift (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) :
    Source → FiniteKinkGeneratorTubes.CommonSpace sign := fun p =>
  (commonRangeHomeomorph sign).symm ⟨⟨a.1, seamMap (sign a.1) a.2 p⟩, seam_mem_common sign a p⟩

theorem oldMap_seamLift (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) (p : Source) :
    FiniteKinkGeneratorTubes.oldMap sign (seamLift sign a p) = ⟨a.1, seamMap (sign a.1) a.2 p⟩ :=
  congrArg Subtype.val ((commonRangeHomeomorph sign).apply_symm_apply _)

theorem isOpenEmbedding_seamLift (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) :
    IsOpenEmbedding (seamLift sign a) := by
  apply IsOpenEmbedding.of_comp _ (FiniteKinkGeneratorTubes.isOpenEmbedding_oldMap sign)
  have he : FiniteKinkGeneratorTubes.oldMap sign ∘ seamLift sign a =
      fun p => (⟨a.1, seamMap (sign a.1) a.2 p⟩ : Σ k, Space (sign k)) :=
    funext (oldMap_seamLift sign a)
  rw [he]
  exact IsOpenEmbedding.sigmaMk.comp (GlobalPlumbingSeamOpen.isOpenEmbedding_seamMap (sign a.1) a.2)

def finiteSeamMap (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) :
    Source → FiniteKinkPlumbing.Space sign :=
  FiniteKinkGeneratorTubes.actualMap sign ∘ seamLift sign a

theorem isOpenEmbedding_finiteSeamMap (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) :
    IsOpenEmbedding (finiteSeamMap sign a) :=
  (FiniteKinkGeneratorTubes.isOpenEmbedding_actualMap sign).comp (isOpenEmbedding_seamLift sign a)

theorem seamLift_low (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) (p : lowPiece) :
    seamLift sign a p.1 = adjunctionCell _ FiniteKinkGeneratorTubes.commonPort
      ⟨a.1, tubeMap (sign a.1) a.2 (lowTube p)⟩ := by
  apply (FiniteKinkGeneratorTubes.isOpenEmbedding_oldMap sign).injective
  rw [oldMap_seamLift, FiniteKinkGeneratorTubes.oldMap_local, seamMap_low]
  rfl

theorem seamLift_high (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) (p : highPiece) :
    seamLift sign a p.1 = adjunctionLower (i := FiniteKinkPlumbing.localPorts sign)
      FiniteKinkGeneratorTubes.commonPort ⟨a.1, highCorridor a.2 p⟩ := by
  apply (FiniteKinkGeneratorTubes.isOpenEmbedding_oldMap sign).injective
  rw [oldMap_seamLift, FiniteKinkGeneratorTubes.oldMap_outside, seamMap_high]
  rfl

theorem finiteSeamMap_low (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) (p : lowPiece) :
    finiteSeamMap sign a p.1 =
      FiniteKinkPlumbing.localInclusion sign a.1 (tubeMap (sign a.1) a.2 (lowTube p)) := by
  change FiniteKinkGeneratorTubes.actualMap sign (seamLift sign a p.1) = _
  rw [seamLift_low, FiniteKinkGeneratorTubes.actualMap_local]

theorem finiteSeamMap_high (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) (p : highPiece) :
    finiteSeamMap sign a p.1 = FiniteKinkPlumbing.outsideInclusion sign
      (FiniteKinkGeneratorTubes.translatedOutside a.1 (highCorridor a.2 p)) := by
  change FiniteKinkGeneratorTubes.actualMap sign (seamLift sign a p.1) = _
  rw [seamLift_high, FiniteKinkGeneratorTubes.actualMap_outside]

theorem finiteSeamMap_high_coordinates (a : FiniteKinkPorts.Label n)
    (p : highPiece) :
    FiniteNormalGerms.outsideCoordinates
      (FiniteKinkGeneratorTubes.translatedOutside a.1 (highCorridor a.2 p)) =
        (FiniteKinkPorts.center a + (p.1 : Ambient).1, (p.1 : Ambient).2) := by
  apply Prod.ext
  · exact FiniteKinkGeneratorTubes.translation_hole a.1 a.2 _
  · rfl

theorem finiteSeamMap_eq_label (sign : Fin n → Bool) (a b : FiniteKinkPorts.Label n)
    (p q : Source) (h : finiteSeamMap sign a p = finiteSeamMap sign b q) : a = b := by
  have he := congrArg (FiniteKinkGeneratorTubes.oldMap sign)
    ((FiniteKinkGeneratorTubes.isOpenEmbedding_actualMap sign).injective h)
  rw [oldMap_seamLift, oldMap_seamLift] at he
  have hk : a.1 = b.1 := congrArg Sigma.fst he
  rcases a with ⟨k,c⟩
  rcases b with ⟨j,d⟩
  dsimp only at hk
  subst j
  have hs := PlumbingOrientationTransitions.seamMap_eq_index (sign k) c d p q
    (eq_of_heq (Sigma.mk.inj he).2)
  exact Prod.ext rfl hs

end Poincare4D.FiniteOrientationTransitions
