import ChartSupportedExtensionTarget
import DifferentialGeometry.Topology.Homeomorph.CompactSupportExtension


/-!
# CL-ACTUAL-FINITE-CHART-SUPPORTED-EXTENSION: proof

A compactly supported Ambient homeomorphism of an ACTUAL canonical interior chart domain, extended to the SAME
original finite quotient.

- **Preservation is derived.** A homeomorphism fixing `Kᶜ` maps `K` into `K` (`maps_K`): if `h x ∉ K`, then
  `h (h x) = h x`, so `h x = x ∈ K`. The same holds for `h.symm`. Hence `h '' K = K`, and `h` preserves every
  superset of `K`, in particular `sourceSet i`.
- **Extension, not rewritten.** `restrict` (`Homeomorph.subtype`) is extended by the identity through the actual
  `chartMap sign i` (`isOpenEmbedding_chartMap`) with DG's `exists_homeomorph_extension_of_isOpenEmbedding`
  (`Homeomorph/CompactSupportExtension.lean:82`). The compactness of `val⁻¹' K` comes from `Subtype.isCompact_iff`.
- **Boundary.** `chartMap_not_mem_boundary`: the literal compact image misses the WHOLE physical boundary, so `H` and
  `H.symm` fix it.
- **Transport.** `e '' (val⁻¹' A) = val⁻¹' (h '' A)`. Disjointness follows from injectivity of `chartMap`; it is
  not assumed.
- **Availability.** `exists_chartMap` plus the openness of `sourceSet i` give a closed support ball of radius `ε/2`.

NOT claimed: an unconditional ambient move (`h` is root's explicit cutoff input), Stage PS, framing, changed `C_j`
arcs, 4.3, DET.
-/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteChartSupportedExtensionProof
open Set Metric Topology
open GlobalSelfPlumbing (Ambient)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualFiniteChartSupportedExtensionNext

section Preserve
variable {X : Type*} [TopologicalSpace X] {K S : Set X}

/-- A homeomorphism fixing `Kᶜ` pointwise maps `K` into `K`. -/
theorem maps_K (h : X ≃ₜ X) (hfix : ∀ x ∉ K, h x = x) {x : X} (hx : x ∈ K) : h x ∈ K := by
  by_contra hn
  have he : h x = x := h.injective (hfix _ hn)
  exact hn (by rw [he]; exact hx)

theorem symm_fix (h : X ≃ₜ X) (hfix : ∀ x ∉ K, h x = x) : ∀ x ∉ K, h.symm x = x :=
  fun x hx => h.symm_apply_eq.mpr (hfix x hx).symm

/-- **(0)** Preservation of any superset of `K` is DERIVED, both directions. -/
theorem preserve_iff (hKS : K ⊆ S) (h : X ≃ₜ X) (hfix : ∀ x ∉ K, h x = x) (x : X) : x ∈ S ↔ h x ∈ S := by
  by_cases hx : x ∈ K
  · exact ⟨fun _ => hKS (maps_K h hfix hx), fun _ => hKS hx⟩
  · rw [hfix x hx]

theorem image_K (h : X ≃ₜ X) (hfix : ∀ x ∉ K, h x = x) : h '' K = K := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact maps_K h hfix hx
  · intro y hy
    exact ⟨h.symm y, maps_K h.symm (symm_fix h hfix) hy, h.apply_symm_apply y⟩

end Preserve

section Extension
variable {n : ℕ} (sign : Fin n → Bool) (i : ChartIndex n) {K : Set Ambient}

/-- The restriction of `h` to the ACTUAL chart domain. -/
def restrict (hKs : K ⊆ sourceSet i) (h : Ambient ≃ₜ Ambient) (hfix : ∀ x ∉ K, h x = x) :
    sourceSet i ≃ₜ sourceSet i :=
  h.subtype (fun x => preserve_iff hKs h hfix x)

theorem restrict_coe (hKs : K ⊆ sourceSet i) (h : Ambient ≃ₜ Ambient) (hfix : ∀ x ∉ K, h x = x)
    (p : sourceSet i) : (restrict i hKs h hfix p : Ambient) = h p := rfl

theorem isCompact_preimage (hK : IsCompact K) (hKs : K ⊆ sourceSet i) :
    IsCompact (Subtype.val ⁻¹' K : Set (sourceSet i)) := by
  rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.mpr hKs]
  exact hK

/-- **The extension** through the actual `chartMap`, with every required law. -/
theorem extension (hK : IsCompact K) (hKs : K ⊆ sourceSet i) (h : Ambient ≃ₜ Ambient) (hfix : ∀ x ∉ K, h x = x) :
    ∃ (hmem : ∀ p : sourceSet i, h (p : Ambient) ∈ sourceSet i)
      (H : FiniteKinkPlumbing.Space sign ≃ₜ FiniteKinkPlumbing.Space sign),
      (∀ p : sourceSet i, H (chartMap sign i p) = chartMap sign i ⟨h (p : Ambient), hmem p⟩) ∧
      (∀ x, x ∉ chartMap sign i '' (Subtype.val ⁻¹' K) → H x = x) ∧
      IsCompact (chartMap sign i '' (Subtype.val ⁻¹' K)) ∧
      closure {x | H x ≠ x} ⊆ chartMap sign i '' (Subtype.val ⁻¹' K) ∧
      (∀ x ∈ FiniteKinkBoundary.boundarySet sign, H x = x) ∧
      (∃ hmem' : ∀ p : sourceSet i, h.symm (p : Ambient) ∈ sourceSet i,
        ∀ p : sourceSet i, H.symm (chartMap sign i p) = chartMap sign i ⟨h.symm (p : Ambient), hmem' p⟩) ∧
      (∀ x, x ∉ chartMap sign i '' (Subtype.val ⁻¹' K) → H.symm x = x) ∧
      (∀ x ∈ FiniteKinkBoundary.boundarySet sign, H.symm x = x) ∧
      (∀ A : Set Ambient, A ⊆ sourceSet i →
        H '' (chartMap sign i '' (Subtype.val ⁻¹' A)) = chartMap sign i '' (Subtype.val ⁻¹' (h '' A))) ∧
      (∀ A B : Set Ambient, A ⊆ sourceSet i → B ⊆ sourceSet i → Disjoint (h '' A) B →
        Disjoint (H '' (chartMap sign i '' (Subtype.val ⁻¹' A))) (chartMap sign i '' (Subtype.val ⁻¹' B))) := by
  let e := restrict i hKs h hfix
  have hK' := isCompact_preimage i hK hKs
  have hfixY : ∀ y ∉ (Subtype.val ⁻¹' K : Set (sourceSet i)), e y = y :=
    fun y hy => Subtype.ext (hfix y hy)
  have hemb := FiniteOrientationTransitions.isOpenEmbedding_chartMap sign i
  obtain ⟨H, hH, hHfix, hHimg⟩ :=
    DifferentialGeometry.Topology.exists_homeomorph_extension_of_isOpenEmbedding hemb e hK' hfixY
  have hmem : ∀ p : sourceSet i, h (p : Ambient) ∈ sourceSet i := fun p => (preserve_iff hKs h hfix p).mp p.2
  have hmem' : ∀ p : sourceSet i, h.symm (p : Ambient) ∈ sourceSet i := fun p =>
    (preserve_iff hKs h hfix _).mpr (by rw [h.apply_symm_apply]; exact p.2)
  have himgc : IsCompact (chartMap sign i '' (Subtype.val ⁻¹' K)) := hK'.image hemb.continuous
  have hbd : ∀ x ∈ FiniteKinkBoundary.boundarySet sign, x ∉ chartMap sign i '' (Subtype.val ⁻¹' K) := by
    rintro x hx ⟨p, -, rfl⟩
    exact FiniteOrientationTransitions.chartMap_not_mem_boundary sign i p hx
  have hpre : ∀ A : Set Ambient, A ⊆ sourceSet i →
      e '' (Subtype.val ⁻¹' A : Set (sourceSet i)) = Subtype.val ⁻¹' (h '' A) := by
    intro A hA
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
    · rintro ⟨x, hx, hq⟩
      exact ⟨⟨x, hA hx⟩, hx, Subtype.ext hq⟩
  have himg : ∀ A : Set Ambient, A ⊆ sourceSet i →
      H '' (chartMap sign i '' (Subtype.val ⁻¹' A)) = chartMap sign i '' (Subtype.val ⁻¹' (h '' A)) := by
    intro A hA
    rw [hHimg, hpre A hA]
  refine ⟨hmem, H, fun p => hH p, hHfix, himgc, ?_, fun x hx => hHfix x (hbd x hx), ⟨hmem', ?_⟩,
    fun x hx => H.symm_apply_eq.mpr (hHfix x hx).symm,
    fun x hx => H.symm_apply_eq.mpr (hHfix x (hbd x hx)).symm, himg, ?_⟩
  · exact closure_minimal (fun x hx => by_contra fun hn => hx (hHfix x hn)) himgc.isClosed
  · intro p
    apply H.injective
    rw [H.apply_symm_apply, hH]
    congr 1
    exact Subtype.ext (h.apply_symm_apply p).symm
  · intro A B hA hB hd
    rw [himg A hA, Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', heq⟩
    have hqq : q' = q := hemb.injective heq
    subst hqq
    exact Set.disjoint_left.mp hd hq hq'

/-- **(5)** Every physical-interior point has an actual chart coordinate with a closed support ball. -/
theorem local_availability (x : FiniteKinkPlumbing.Space sign) (hx : x ∉ FiniteKinkBoundary.boundarySet sign) :
    ∃ (i : ChartIndex n) (p : sourceSet i) (r : ℝ), 0 < r ∧ closedBall (p : Ambient) r ⊆ sourceSet i ∧
      chartMap sign i p = x := by
  obtain ⟨i, p, hp⟩ := FiniteOrientationTransitions.exists_chartMap sign x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (FiniteOrientationTransitions.isOpen_sourceSet i) (p : Ambient) p.2
  exact ⟨i, p, ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hball, hp⟩

end Extension

/-- **The frozen target.** -/
theorem finiteChartSupportedExtensionTarget_holds : finiteChartSupportedExtensionTarget :=
  ⟨fun _ _ _ hKs h hfix => ⟨fun x => preserve_iff hKs h hfix x, image_K h hfix⟩,
    fun _ sign i _ hK hKs h hfix => extension sign i hK hKs h hfix,
    fun _ sign x hx => local_availability sign x hx⟩

end Poincare4D.ActualFiniteChartSupportedExtensionProof

#print axioms Poincare4D.ActualFiniteChartSupportedExtensionProof.finiteChartSupportedExtensionTarget_holds
