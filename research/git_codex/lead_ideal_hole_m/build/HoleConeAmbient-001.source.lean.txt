import HoleBundleBody
import HoleRayCoordinates

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapCentre gapHalfWidth gapHalfWidth_pos)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

def placedBundle (q : List Step) (st : Step) (b : Bundle) : Ambient :=
  lift4 (placeMap q st) (bundleAmbient b)

theorem placedBundle_eq (q : List Step) (st : Step) (H : ℝ × ℝ → ℝ) :
    placedBundle q st = (lift4 (placeMap q st) ∘ stripMap H) ∘ relativeBundle H := by
  funext b
  rw [Function.comp_apply, Function.comp_apply, stripMap_relativeBundle]
  rfl

theorem placed_bundleBody (q : List Step) (st : Step) (e : List Bool) (H : ℝ × ℝ → ℝ) :
    placedBundle q st '' (bundleDisk H ∪ bundleHole (leftEndpoint e) (rightEndpoint e)) =
      placedDisk (q ++ [st]) H ∪ closedHole e (q ++ [st]) := by
  rw [placedBundle_eq q st H, image_comp, relative_image_bundleBody, placed_image_liftedCompact]

/-- The model has a compact level base, and the actual hole and disk have an open
bundle neighbourhood in coreU on which its geometric parametrization is injective.
The off-zero cone homeomorphism is `bundleConeHomeomorph`. -/
theorem ambient_bundle_neighbourhood {P : List Bool → Set (List Step)}
    (hne : ∀ e, ([] : List Step) ∉ P e)
    {rho eps kap : List Bool → ℝ} {W0 : List Bool → List Step → ℝ}
    {H : List Bool → List Step → ℝ × ℝ → ℝ}
    (hrho : ∀ e, rho e < rightEndpoint e - leftEndpoint e) (hD : IsDiskFamily P rho eps kap W0 H)
    {e : List Bool} {p : List Step} (hp : p ∈ P e) :
    ∃ (q : List Step) (st : Step) (B : Set Bundle), p = q ++ [st] ∧ IsOpen B ∧
      (bundleDisk (H e p) ∪ bundleHole (leftEndpoint e) (rightEndpoint e)) ⊆ B ∧
      B ⊆ {b : Bundle | bundleRadius (H e p) (gapHalfWidth e) b < 9/8} ∧
      Topology.IsOpenEmbedding (B.domRestrict (placedBundle q st)) ∧
      placedBundle q st '' B ⊆ coreU ∧
      (placedDisk p (H e p) ∪ closedHole e p) ⊆ placedBundle q st '' B ∧
      IsCompact {b : Bundle | bundleRadius (H e p) (gapHalfWidth e) b = 1} := by
  rcases hD.2.1 e p hp with ⟨_, _, _, _, hH, _, _, hEdge, _⟩
  obtain ⟨q, st, V, hpq, hV, hKV, hi, _, hcore⟩ := core_neighbourhood hne hrho hD hp
  let A := relativeBundle (H e p) ⁻¹' V
  let B := A ∩ {b : Bundle | bundleRadius (H e p) (gapHalfWidth e) b < 9/8}
  have hA : IsOpen A := hV.preimage (open_relativeBundle hH).continuous
  have hB : IsOpen B := hA.inter (isOpen_lt (continuous_bundleRadius hH _) continuous_const)
  have hKA : bundleDisk (H e p) ∪ bundleHole (leftEndpoint e) (rightEndpoint e) ⊆ A := by
    intro b hb
    exact hKV (by rw [← relative_image_bundleBody]; exact ⟨b, hb, rfl⟩)
  have hgap1 : leftEndpoint e = gapCentre e - gapHalfWidth e := by
    rw [gapCentre_eq, gapHalfWidth_eq]
    ring
  have hgap2 : rightEndpoint e = gapCentre e + gapHalfWidth e := by
    rw [gapCentre_eq, gapHalfWidth_eq]
    ring
  have hKB : bundleDisk (H e p) ∪ bundleHole (leftEndpoint e) (rightEndpoint e) ⊆ B := by
    intro b hb
    refine ⟨hKA hb, ?_⟩
    rcases hb with hb | hb
    · have hz := (show b ∈ {b : Bundle | bundleRadius (H e p) (gapHalfWidth e) b = 0} from
        (bundleDisk_eq_zero (H e p) (gapHalfWidth_pos e)) ▸ hb)
      change bundleRadius (H e p) (gapHalfWidth e) b < 9/8
      rw [hz]
      norm_num
    · rw [hgap1, hgap2] at hb
      have hN : bundleRadius (H e p) (gapHalfWidth e) b ≤ 1 := bundleHole_radius_le_one (gapHalfWidth_pos e) hEdge hb
      change bundleRadius (H e p) (gapHalfWidth e) b < 9/8
      linarith
  have hiA : Topology.IsOpenEmbedding (A.domRestrict (placedBundle q st)) := by
    rw [placedBundle_eq q st (H e p)]
    exact bundle_chart_of_relative hH hV _ hi
  have hiB : Topology.IsOpenEmbedding (B.domRestrict (placedBundle q st)) :=
    hiA.comp (Topology.IsOpenEmbedding.inclusion inter_subset_left (hB.preimage continuous_subtype_val))
  refine ⟨q, st, B, hpq, hB, hKB, inter_subset_right, hiB, ?_, ?_, compact_bundleBase hH (gapHalfWidth_pos e)⟩
  · rintro _ ⟨b, hb, rfl⟩
    rw [placedBundle_eq q st (H e p)]
    exact hcore ⟨relativeBundle (H e p) b, hb.1, rfl⟩
  · have him := placed_bundleBody q st e (H e p)
    rw [← hpq] at him
    rw [← him]
    exact image_mono hKB

end Poincare4D.IdealDesign.HoleParam
