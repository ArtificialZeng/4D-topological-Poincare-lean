import I3CFreshProjectedFeet
import I3CClearLowerEmbedding
import I3CClearUpperEmbedding
import I3CClearUpperRegular

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I3DiskSource I3Collar I3Middle I3StrictLower I3SmoothMiddle I3UpperSide
open I3AttachingAnnulus I3AttachingCircle
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
variable {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {AP : Presentation X}

/-- Retain the original contraction and its two comparison tracks, and
produce a new admitted collar clear of the given batch. The projection
avoidance removes both same-stratum and cross-stratum collisions. -/
theorem anchored_entry_avoiding_projected_boundaries (h : OriginalDisks R m b AP)
    (F : AnchoredCollarBatch R m b N AP) (i : Fin AP.count) :
    ∃ C : AnchoredBoundaryEntry R m b N AP i,
      MapsTo (haPi U) C.image F.projectedBoundariesᶜ := by
  obtain ⟨δ,Δ,D,hδ,hD,hRead,_,hLower,hUpper⟩ := h
  let s := (AP.mark i).side
  let p := (AP.mark i).left.val
  let q := (AP.mark i).right.val
  let γ := AP.ambientMark i
  let B := H1.band R m b
  have hγ (t : unitInterval) : γ t ∈ X ∩ B :=
    ⟨((AP.mark i).path t).property,hLower i t ▸ hD i (lowerSemicircle t)⟩
  have hδi (t : unitInterval) : δ i t ∈ sideSet U s ∩ B :=
    ⟨hδ i t,hUpper i t ▸ hD i (upperSemicircle t)⟩
  have hΔ (z : I3DiskSource.Square) : Δ i z ∈ B := hRead i z ▸ hD i (diskQuotient z)
  have hp : p ∈ X ∩ (B ∩ sideSet U s) := by
    have h₁ := hγ 0
    have h₂ := hδi 0
    rw [γ.source] at h₁
    rw [(δ i).source] at h₂
    exact ⟨h₁.1,h₁.2,h₂.1⟩
  have hq : q ∈ X ∩ (B ∩ sideSet U s) := by
    have h₁ := hγ 1
    have h₂ := hδi 1
    rw [γ.target] at h₁
    rw [(δ i).target] at h₂
    exact ⟨h₁.1,h₁.2,h₂.1⟩
  obtain ⟨p',q',hpq,hpZ,hqZ,hpStr,hqStr,left,right,hLeft,hRight⟩ :=
    fresh_strict_feet_outside_projection N (original_band_open R m b) s hp hq
      F.projectedBoundaries_dense_compl
  let κ := (left.trans γ).trans right
  let τ := (left.trans (δ i)).trans right
  have hκ : ∀ t, κ t ∈ X ∩ B := whiskered_path_mem _ _ _
    (fun t => ⟨(hLeft t).1.1,(hLeft t).2⟩) hγ
    (fun t => ⟨(hRight t).1.1,(hRight t).2⟩)
  have hτ : ∀ t, τ t ∈ sideSet U s ∩ B := whiskered_path_mem _ _ _
    (fun t => ⟨(hLeft t).1.2,(hLeft t).2⟩) hδi
    (fun t => ⟨(hRight t).1.2,(hRight t).2⟩)
  obtain ⟨L,η,hη,hLStr,hLInt⟩ := strict_lower_representatives_interior R m b N
    (fun _ : Unit => p') (fun _ : Unit => q') (fun _ => κ) (fun _ => hκ)
    (fun _ => hpStr) (fun _ => hqStr)
  let Z := haPi U ⁻¹' F.projectedBoundaries
  have hZ : IsClosed Z :=
    F.projectedBoundaries_compact.isClosed.preimage haPi_smooth.continuous
  obtain ⟨T,hTipL,hTipR⟩ :=
    prepare_original_tip_pair_away R m b N s hpq (L ()) τ (hLStr ()) (hLInt ()) hτ hZ hpZ hqZ
  obtain ⟨D₀,E,hClearL⟩ := full_lower_embedding_clear F hTipL hTipR
  obtain ⟨K₀,hClearU₀⟩ := full_upper_embedding_clear F T hTipL hTipR
  obtain ⟨K,hReg,_,hClearU⟩ := regular_upper_embedding_away K₀ hZ hClearU₀
  obtain ⟨M₀⟩ := markedAnnulusLeaf_holds E K
  obtain ⟨M,_,_,had⟩ := admit_actual_marked_annulus_of_boundary_regular M₀
    (marked_boundary_regular_of_upper E K hReg)
  obtain ⟨v,hv,hv₁,G,hBand,hShell,hEmb,hLow,hUp⟩ :=
    M.fill_original_marked_disk (Δ i) left right (η ()) T E K (hη ()) hLeft hRight hΔ
  let C : I3A.CollaredDisk R m b X N s γ (δ i) (Δ i) :=
    ⟨p',q',left,right,hLeft,hRight,L (),η (),hη (),T,D₀,E,K,M,v,hv,hv₁,G,hBand,hShell,hEmb,hLow,hUp⟩
  obtain ⟨G',hG'B,hG'I,hG'S⟩ := marked_filling_with_interior_read M hv hv₁ G hBand hShell
  let D' : ActualAdmittedCollar C :=
    ⟨K,hReg,fun _ _ => rfl,M,had,v,hv,hv₁,G',hG'B,hG'I,hG'S⟩
  refine ⟨⟨δ i,Δ i,C,D'⟩,?_⟩
  intro w hw
  change w ∈ D'.diskTwo.seed '' sphere 0 1 at hw
  rw [D'.boundary_image_eq_lower_union_upper,longitudePath_range,longitudePath_range] at hw
  rcases hw with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · exact hClearL t
  · exact hClearU t

theorem anchoredBoundaryExtensionLeaf_holds (R : OriginalRealization U) :
    AnchoredBoundaryExtensionLeaf R := by
  intro m b X N AP h F J _ i _
  obtain ⟨D,hD⟩ := anchored_entry_avoiding_projected_boundaries h F i
  refine ⟨D,fun j _ => disjoint_left.mpr ?_⟩
  intro w hw hw'
  exact hD hw (F.image_projects_into_obstacles j hw')

end Poincare4D.H1.Handle.I3C
