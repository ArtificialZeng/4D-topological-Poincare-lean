import Mathlib.Topology.Maps.Proper.CompactlyGenerated

noncomputable section
set_option autoImplicit false
open Set Function Topology
namespace Poincare4D.CompactlySupportedHomotopyProper

-- Pure topology helper. Actual F/K producer belongs to Codex separate scope.

variable {T X : Type*}
variable [TopologicalSpace T] [CompactSpace T]
variable [TopologicalSpace X] [T2Space X]
variable {H : T × X → X}
variable {K : Set X}

/-- A homotopy of a compactly supported (relative to a compact set `K`) family:
if `H` is jointly continuous and fixes every point outside `K` at every time,
then the preimage under `H` of any compact subset of `X` is compact.

This is the pure topology input for properness of compactly supported homotopies.
No compact support/closedness certificate on a whole image is required. -/
theorem supported_homotopy_isCompact_preimage
    (hH : Continuous H) (hK : IsCompact K)
    (hfix : ∀ t x, x ∉ K → H (t, x) = x) :
    ∀ C : Set X, IsCompact C → IsCompact (H ⁻¹' C) := by
  intro C hC
  have hclosed : IsClosed (H ⁻¹' C) := hC.isClosed.preimage hH
  have hsubset : H ⁻¹' C ⊆ (univ : Set T) ×ˢ (K ∪ C) := by
    rintro ⟨t, x⟩ hx
    by_cases hxK : x ∈ K
    · exact ⟨trivial, Or.inl hxK⟩
    · exact ⟨trivial, Or.inr (by simpa [hfix t x hxK] using hx)⟩
  have hA : IsCompact ((univ : Set T) ×ˢ (K ∪ C)) :=
    isCompact_univ.prod (hK.union hC)
  exact hA.of_isClosed_subset hclosed hsubset

/-- A jointly continuous compactly supported homotopy is proper when the target
is compactly coherent (in particular for locally compact Hausdorff targets). -/
theorem supported_homotopy_isProperMap [CompactlyCoherentSpace X]
    (hH : Continuous H) (hK : IsCompact K)
    (hfix : ∀ t x, x ∉ K → H (t, x) = x) :
    IsProperMap H :=
  isProperMap_iff_isCompact_preimage.2
    ⟨hH, supported_homotopy_isCompact_preimage hH hK hfix⟩

omit [CompactSpace T] in
/-- Every fixed-time map of a jointly continuous compactly supported homotopy
is proper, with the same compact bound `K ∪ C` and no extra support hypothesis. -/
theorem supported_homotopy_fixedTime_isProperMap [CompactlyCoherentSpace X]
    (hH : Continuous H) (hK : IsCompact K)
    (hfix : ∀ t x, x ∉ K → H (t, x) = x) (t : T) :
    IsProperMap (fun x => H (t, x)) := by
  have ht : Continuous fun x => H (t, x) :=
    hH.comp (continuous_const.prodMk continuous_id)
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨ht, ?_⟩
  intro C hC
  have hclosed : IsClosed ((fun x => H (t, x)) ⁻¹' C) := hC.isClosed.preimage ht
  have hsubset : (fun x => H (t, x)) ⁻¹' C ⊆ K ∪ C := by
    intro x hx
    by_cases hxK : x ∈ K
    · exact Or.inl hxK
    · exact Or.inr (by simpa [hfix t x hxK] using hx)
  exact (hK.union hC).of_isClosed_subset hclosed hsubset

end Poincare4D.CompactlySupportedHomotopyProper
