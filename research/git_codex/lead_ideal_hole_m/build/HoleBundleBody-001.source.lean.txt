import HoleTubeGauge
import HoleBundleCompact

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead

def bodyBundle {a b : ℝ} (p : BodyParams a b) : Bundle := tubeBundle (bodyTube p) p.2.2.val
def bundleHole (a b : ℝ) : Set Bundle := range (bodyBundle : BodyParams a b → Bundle)
def bundleDisk (H : ℝ × ℝ → ℝ) : Set Bundle := range (diskBundle H)

theorem continuous_tubeBundle : Continuous (fun p : TubeDomain × ℝ => tubeBundle p.1 p.2) := by
  have ha : Continuous (fun p : TubeDomain × ℝ => tubeAngleLift p.1) := tubeAngleLift.continuous.comp continuous_fst
  have hz : Continuous (fun p : TubeDomain × ℝ => (tubeChart p.1).2 / WI (tubeAngleLift p.1)) :=
    ((continuous_snd.comp (continuous_tubeDomain.comp continuous_fst)).div
      (continuous_WI.comp ha) (fun p => (norm_pos_iff.mp (norm_WI_pos _))))
  have hp : Continuous (fun p : TubeDomain × ℝ => (tubeBundle p.1 p.2).1) :=
    (ha.prodMk (Complex.continuous_re.comp hz)).subtype_mk _
  exact hp.prodMk (continuous_snd.prodMk (Complex.continuous_im.comp hz))

theorem continuous_bodyBundle (a b : ℝ) : Continuous (bodyBundle : BodyParams a b → Bundle) := by
  have ht : Continuous (bodyTube : BodyParams a b → TubeDomain) := by
    apply Continuous.subtype_mk
    exact continuous_fst.prodMk (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  have hh : Continuous (fun p : BodyParams a b => p.2.2.val) := continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hm : Continuous (fun p : BodyParams a b => (bodyTube p, p.2.2.val)) := ht.prodMk hh
  have hc := continuous_tubeBundle.comp hm
  change Continuous (fun p : BodyParams a b => tubeBundle (bodyTube p) p.2.2.val) at hc
  exact hc

theorem compact_bundleHole (a b : ℝ) : IsCompact (bundleHole a b) := by
  let : CompactSpace (Metric.closedBall (0 : ℂ) 2) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact isCompact_range (continuous_bodyBundle a b)

theorem continuous_diskBundle {H : ℝ × ℝ → ℝ} (hH : Continuous H) : Continuous (diskBundle H) := by
  exact continuous_diskRegionMap.prodMk ((hH.comp continuous_subtype_val).prodMk continuous_const)

theorem compact_bundleDisk {H : ℝ × ℝ → ℝ} (hH : Continuous H) : IsCompact (bundleDisk H) := by
  let : CompactSpace (truncDisk 2) := isCompact_iff_compactSpace.mp
    (isCompact_truncDisk (by norm_num : (0 : ℝ) ≤ 2) le_rfl)
  exact isCompact_range (continuous_diskBundle hH)

theorem bundleDisk_eq_zero (H : ℝ × ℝ → ℝ) {j : ℝ} (hj : 0 < j) :
    bundleDisk H = {b : Bundle | bundleRadius H j b = 0} := by
  ext b
  change b ∈ bundleDisk H ↔ bundleRadius H j b = 0
  rw [bundleRadius_zero_iff H hj]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.property, rfl, rfl⟩
  · rintro ⟨hd, hh, hn⟩
    refine ⟨⟨b.1.val, hd⟩, ?_⟩
    apply Prod.ext
    · exact Subtype.ext rfl
    · exact Prod.ext hh.symm hn.symm

theorem relative_image_bundleBody (H : ℝ × ℝ → ℝ) (a b : ℝ) :
    relativeBundle H '' (bundleDisk H ∪ bundleHole a b) = liftedCompact H a b := by
  rw [image_union, bundleDisk, bundleHole, ← range_comp, ← range_comp]
  have hd : (relativeBundle H ∘ diskBundle H) = fun p : truncDisk 2 => diskLift p.val := by
    funext p
    exact relativeBundle_disk H p
  have ht : (relativeBundle H ∘ (bodyBundle : BodyParams a b → Bundle)) = bodyLift H := by
    funext p
    exact relativeBundle_tube H _ _
  rw [hd, ht]
  change range (fun p : truncDisk 2 => diskLift p.val) ∪ range (bodyLift H) =
    diskLift '' truncDisk 2 ∪ range (bodyLift H)
  change range (diskLift ∘ (Subtype.val : truncDisk 2 → ℝ × ℝ)) ∪ _ = _
  rw [range_comp, Subtype.range_val]

theorem bundleHole_radius_le_one {H : ℝ × ℝ → ℝ} {m j : ℝ} (hj : 0 < j)
    (hH : ∀ p ∈ truncEdge 2, H p = m) :
    bundleHole (m-j) (m+j) ⊆ {b : Bundle | bundleRadius H j b ≤ 1} := by
  rintro b ⟨p, rfl⟩
  exact bundleRadius_tube_le_one hj hH _ _ (mem_closedBall_zero_iff.mp p.2.1.property) p.2.2.property

end Poincare4D.IdealDesign.HoleParam
