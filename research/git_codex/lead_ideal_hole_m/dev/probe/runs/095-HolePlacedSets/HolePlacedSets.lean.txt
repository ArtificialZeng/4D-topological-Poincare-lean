import HoleConeAmbient

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapCentre gapHalfWidth)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

theorem placed_bundleDisk (q : List Step) (st : Step) (H : ℝ × ℝ → ℝ) :
    placedBundle q st '' bundleDisk H = placedDisk (q ++ [st]) H := by
  rw [bundleDisk, ← range_comp]
  have he : placedBundle q st ∘ diskBundle H = fun x : truncDisk 2 =>
      lift4 (placeMap q st) (heightLift H x.val) := by
    funext x
    exact congrArg (lift4 (placeMap q st)) (bundleAmbient_disk H x)
  rw [he,placedDisk,placeOf_concat]
  change range ((lift4 (placeMap q st) ∘ heightLift H) ∘ (Subtype.val : truncDisk 2 → ℝ × ℝ)) = _
  rw [range_comp,Subtype.range_val,image_comp]

theorem placed_bundleHole (q : List Step) (st : Step) (e : List Bool) :
    placedBundle q st '' bundleHole (leftEndpoint e) (rightEndpoint e) = closedHole e (q ++ [st]) := by
  have he : bundleAmbient '' bundleHole (leftEndpoint e) (rightEndpoint e) = modelHole (leftEndpoint e) (rightEndpoint e) := by
    ext X
    constructor
    · rintro ⟨b,⟨p,rfl⟩,rfl⟩
      rw [bodyBundle,bundleAmbient_tube]
      exact ⟨⟨(bodyTube p).val,⟨mem_univ _,p.2.1.property⟩,rfl⟩,p.2.2.property⟩
    · intro hX
      obtain ⟨⟨u,w⟩,⟨_,hw⟩,he⟩ := hX.1
      let p : BodyParams (leftEndpoint e) (rightEndpoint e) := (u,⟨w,hw⟩,⟨X.2.1,hX.2⟩)
      refine ⟨bodyBundle p,⟨p,rfl⟩,?_⟩
      rw [bodyBundle,bundleAmbient_tube]
      have he1 := congrArg (fun z : Real.Angle × ℂ => z.1) he
      have he2 := congrArg (fun z : Real.Angle × ℂ => z.2) he
      exact Prod.ext he1 (Prod.ext rfl he2)
  change (lift4 (placeMap q st) ∘ bundleAmbient) '' _ = _
  rw [image_comp,he,placed_modelHole]

theorem bundleDisk_preimage (q : List Step) (st : Step) (H : ℝ × ℝ → ℝ)
    {B : Set Bundle} (hDB : bundleDisk H ⊆ B)
    (hi : Topology.IsOpenEmbedding (B.domRestrict (placedBundle q st)))
    {b : Bundle} (hb : b ∈ B) :
    placedBundle q st b ∈ placedDisk (q ++ [st]) H ↔ b ∈ bundleDisk H := by
  rw [← placed_bundleDisk]
  constructor
  · rintro ⟨c,hc,he⟩
    have hbc : c = b := congrArg Subtype.val (hi.injective (show
      B.domRestrict (placedBundle q st) ⟨c,hDB hc⟩ = B.domRestrict (placedBundle q st) ⟨b,hb⟩ from he))
    exact hbc ▸ hc
  · intro h
    exact ⟨b,h,rfl⟩

end Poincare4D.IdealDesign.HoleParam
