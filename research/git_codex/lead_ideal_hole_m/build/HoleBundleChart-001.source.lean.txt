import HoleBundleGauge
import HoleCoreParam

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead

def bundleShuffle : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ₜ Strip where
  toFun b := (b.1.1, b.2.1, (b.1.2 : ℂ) + (b.2.2 : ℂ) * Complex.I)
  invFun x := ((x.1, x.2.2.re), x.2.1, x.2.2.im)
  left_inv b := by simp
  right_inv x := by simp [Complex.re_add_im]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def bundleToStrip (b : Bundle) : Strip :=
  (b.1.val.1, b.2.1, (b.1.val.2 : ℂ) + (b.2.2 : ℂ) * Complex.I)

theorem open_bundleToStrip : Topology.IsOpenEmbedding bundleToStrip :=
  bundleShuffle.isOpenEmbedding.comp (isOpen_planarDomain.isOpenEmbedding_subtypeVal.prodMap Topology.IsOpenEmbedding.id)

def heightShift {H : ℝ × ℝ → ℝ} (hH : Continuous H) : Strip ≃ₜ Strip where
  toFun x := (x.1, x.2.1 + H (x.1, x.2.2.re), x.2.2)
  invFun x := (x.1, x.2.1 - H (x.1, x.2.2.re), x.2.2)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def relativeBundle (H : ℝ × ℝ → ℝ) (b : Bundle) : Strip :=
  (b.1.val.1, b.2.1 - H b.1.val, (b.1.val.2 : ℂ) + (b.2.2 : ℂ) * Complex.I)

theorem open_relativeBundle {H : ℝ × ℝ → ℝ} (hH : Continuous H) : Topology.IsOpenEmbedding (relativeBundle H) := by
  have he : relativeBundle H = (heightShift hH).symm ∘ bundleToStrip := by
    funext b
    simp [relativeBundle, heightShift, bundleToStrip]
  rw [he]
  exact (heightShift hH).symm.isOpenEmbedding.comp open_bundleToStrip

def bundleAmbient (b : Bundle) : Ambient := stripMap (fun _ => 0) (bundleToStrip b)

theorem stripMap_relativeBundle (H : ℝ × ℝ → ℝ) (b : Bundle) : stripMap H (relativeBundle H b) = bundleAmbient b := by
  simp [stripMap, relativeBundle, bundleAmbient, bundleToStrip, angleCover, flatShear]

def diskBundle (H : ℝ × ℝ → ℝ) (p : truncDisk 2) : Bundle :=
  (⟨p.val, disk_subset_planarDomain p.property⟩, H p.val, 0)

theorem relativeBundle_disk (H : ℝ × ℝ → ℝ) (p : truncDisk 2) : relativeBundle H (diskBundle H p) = diskLift p.val := by
  simp [relativeBundle, diskBundle, diskLift]

def tubeBundle (x : TubeDomain) (h : ℝ) : Bundle :=
  let z := (tubeChart x).2 / WI (tubeAngleLift x)
  (⟨(tubeAngleLift x, z.re), by
    change planarProj (tubeStrip (fun _ => 0) x h) ∈ planarDomain
    rw [planarProj_tubeStrip]
    exact Or.inr ⟨baseParam x, rfl⟩⟩, h, z.im)

theorem bundleToStrip_tube (x : TubeDomain) (h : ℝ) : bundleToStrip (tubeBundle x h) = tubeStrip (fun _ => 0) x h := by
  simp [bundleToStrip, tubeBundle, tubeStrip, Complex.re_add_im]

theorem relativeBundle_tube (H : ℝ × ℝ → ℝ) (x : TubeDomain) (h : ℝ) :
    relativeBundle H (tubeBundle x h) = tubeStrip H x h := by
  simp [relativeBundle, tubeBundle, tubeStrip, Complex.re_add_im]

theorem bundleAmbient_tube (x : TubeDomain) (h : ℝ) :
    bundleAmbient (tubeBundle x h) = ((tubeChart x).1, h, (tubeChart x).2) := by
  rw [bundleAmbient, bundleToStrip_tube, stripMap_tubeStrip]

theorem bundleAmbient_disk (H : ℝ × ℝ → ℝ) (p : truncDisk 2) : bundleAmbient (diskBundle H p) = heightLift H p.val := by
  rw [← stripMap_relativeBundle H, relativeBundle_disk, stripMap_diskLift]

theorem compact_lift_in_relative_range (H : ℝ × ℝ → ℝ) (a b : ℝ) :
    liftedCompact H a b ⊆ range (relativeBundle H) := by
  rintro x (hx | hx)
  · obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨diskBundle H ⟨p, hp⟩, relativeBundle_disk H _⟩
  · obtain ⟨p, rfl⟩ := hx
    exact ⟨tubeBundle (bodyTube p) p.2.2.val, relativeBundle_tube H _ _⟩

/-- Relative-strip M2 charts induce open bundle charts with the physical-height coordinates. -/
theorem bundle_chart_of_relative {H : ℝ × ℝ → ℝ} (hH : Continuous H)
    {V : Set Strip} (hV : IsOpen V) (F : Strip → Ambient)
    (hF : Topology.IsOpenEmbedding (V.domRestrict F)) :
    Topology.IsOpenEmbedding ((relativeBundle H ⁻¹' V).domRestrict (F ∘ relativeBundle H)) := by
  have hs : IsOpen (relativeBundle H ⁻¹' V) := hV.preimage (open_relativeBundle hH).continuous
  have hm : Set.MapsTo (relativeBundle H) (relativeBundle H ⁻¹' V) V := fun _ h => h
  exact hF.comp ((open_relativeBundle hH).restrict hm hs)

end Poincare4D.IdealDesign.HoleParam
