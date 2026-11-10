import HoleTubeStrip

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology Filter
open Poincare4D.BingShrinking.Whitehead

abbrev BodyParams (a b : ℝ) := Real.Angle × (↥(Metric.closedBall (0 : ℂ) 2) × ↥(Icc a b))

def bodyTube {a b : ℝ} (p : BodyParams a b) : TubeDomain :=
  ⟨(p.1, p.2.1.val), by
    have h := mem_closedBall_zero_iff.mp p.2.1.property
    dsimp only
    linarith⟩

def bodyLift (H : ℝ × ℝ → ℝ) {a b : ℝ} (p : BodyParams a b) : Strip :=
  tubeStrip H (bodyTube p) p.2.2.val

theorem continuous_bodyLift {H : ℝ × ℝ → ℝ} (hH : Continuous H) (a b : ℝ) :
    Continuous (bodyLift H : BodyParams a b → Strip) := by
  have ht : Continuous (bodyTube : BodyParams a b → TubeDomain) := by
    apply Continuous.subtype_mk
    exact continuous_fst.prodMk (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  have hh : Continuous (fun p : BodyParams a b => p.2.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hm : Continuous (fun p : BodyParams a b => (bodyTube p, p.2.2.val)) := ht.prodMk hh
  have hc := (continuous_tubeStrip hH).comp hm
  change Continuous (fun p : BodyParams a b => tubeStrip H (bodyTube p) p.2.2.val) at hc
  exact hc

theorem compact_bodyLift {H : ℝ × ℝ → ℝ} (hH : Continuous H) (a b : ℝ) :
    IsCompact (Set.range (bodyLift H : BodyParams a b → Strip)) := by
  let : CompactSpace (Metric.closedBall (0 : ℂ) 2) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact isCompact_range (continuous_bodyLift hH a b)


end Poincare4D.IdealDesign.HoleParam
