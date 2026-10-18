import Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockQuotient
import Poincare4D.FiniteKinkBoundaryAtlas

/-!
Read-only contract regression checks for a source-level geometric decision.
Every declaration below reuses an accepted theorem, with its complete type
spelled out. These are NOT new Whitehead, framing, smoothness, or Casson
standardness producers. In particular no independent Whitehead link is
defined by a comparison image.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace CassonWhiteheadContractCheck
open Set Metric Topology
open Poincare4D
open GlobalSelfPlumbing
open CassonDesignRealization

def finitePairContract {n : ℕ} (sign : Fin n → Bool) :
    ArbitraryFinite.Filled sign ≃ₜ ArbitraryFinite.CompactHandle n :=
  ArbitraryFinite.finitePair sign

theorem finitePairWholeOuterContract {n : ℕ} (sign : Fin n → Bool)
    (a : FiniteKinkPorts.OuterTorus n) :
    finitePairContract sign (ArbitraryFinite.outerIn sign a) =
      (⟨a.1, sphere_subset_closedBall a.1.property⟩, a.2) :=
  ArbitraryFinite.finitePair_outer sign a

def infiniteQuotientContract (T : FiniteBranchingPlumbingTower.LevelTree) :
    ArbitraryTree.InfiniteCorrected.BlockUnion T ≃ₜ
      ArbitraryTree.InfiniteCorrected.Complement T :=
  ArbitraryTree.InfiniteCorrected.homeomorph T

theorem capWholeTraceContract {n : ℕ} (sign : Fin n → Bool)
    (k : Fin n) (q : ℕ) (a : FiniteKinkPorts.OuterTorus q) :
    ArbitraryTree.cap sign k q (⟨a.1, sphere_subset_closedBall a.1.property⟩, a.2) =
      ArbitraryTree.block sign (CoreFramedTubeBridge.explicitAttachMap sign (fun _ => q) k a) :=
  ArbitraryTree.cap_trace sign k q a

theorem wholeGeneratorContract (negative : Bool) {r : ℝ} (hr : 0 < r)
    (hle : r ≤ ExplicitPeriodicTube.radius negative)
    (p : AddCircle (1 : ℝ) × ReferenceCancellation.NormalDisk r) :
    SingleKinkCancellation.parentComparison negative
      (SingleKinkCancellation.restrictedTube negative hle p) =
      StandardDottedComplement.referenceTube (by norm_num : (0 : ℝ) < 1 / 2)
        hr (hle.trans_lt (SingleKinkCancellation.radius_lt_one negative))
        (SingleKinkCancellation.restricted_reference_margin negative hr hle).le
        (SingleKinkCancellation.angleShift p.1, p.2) :=
  SingleKinkCancellation.parentComparison_restrictedTube negative hr hle p

theorem wholePortContract (negative side : Bool) (a : Torus) :
    CoreFramedTubeBridge.GeneratorHopfBand.hopfProduct negative
      (if side then KinkyPlumbing.signedSwap negative ((a.1 : Plane), (a.2 : Plane))
        else ((a.1 : Plane), (a.2 : Plane))) =
      (a.1 : Plane) * KinkyPlumbing.planeTwist negative (a.2 : Plane) :=
  CoreFramedTubeBridge.GeneratorHopfBand.full_port_hopfProduct negative side a

theorem correctedOuterRangeContract {n : ℕ} (sign : Fin n → Bool) :
    range (FiniteCorrectedOuterMark.correctedMark sign) =
      range (FiniteKinkPlumbing.outerMark sign) :=
  FiniteCorrectedOuterMark.range_correctedMark sign

end CassonWhiteheadContractCheck
