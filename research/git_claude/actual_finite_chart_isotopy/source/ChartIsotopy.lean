import ChartIsotopyTarget
import ChartSupportedExtension
import DifferentialGeometry.Topology.Homeomorph.CompactSupportExtension


/-!
# CL-ACTUAL-FINITE-CHART-ISOTOPY: proof

An all-time ambient isotopy of the SAME original finite quotient, extending an explicit LOCAL chart isotopy `h`.
`h` comes from root's cutoff theorem (DG `addLipschitzIsotopy`); this file does no cutoff or vector selection.

- **Lift.** `e t = restrict i hKs (h t) (hfix t)`, using my sealed `restrict`/`preserve_iff` (`cd351e59a`).
  Joint continuity of `e` and `e⁻¹` comes through `IsInducing.subtypeVal` and `restrict_symm_coe`.
- **Extension, not re-proved.** DG `exists_homeomorph_extension_family_of_isOpenEmbedding`
  (`CompactSupportExtension.lean:148`) through the actual `chartMap`. It gives the pointwise law, the common
  support, joint forward/inverse continuity, and `e t = refl → H t = refl`; `H 0 = id` follows from `h 0 = id`.
- **Derived laws.**
  - The inverse marking comes from injectivity.
  - Fixation and boundary fixation come from `chartMap_not_mem_boundary`.
  - Moved closures lie in the closed compact image.
  - Image transport is pointwise.
  - Disjointness transport uses the injectivity of `chartMap`.
  - Terminal stationarity is pointwise on the chart range, and the identity off it. No uniqueness premise is used.

NOT claimed: the local isotopy, glued Stage, corrected `C_j`, Whitney, DET.
-/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteChartIsotopyProof
open Set Metric Topology
open GlobalSelfPlumbing (Ambient)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualFiniteChartIsotopyNext
open ActualFiniteChartSupportedExtensionProof (preserve_iff restrict restrict_coe isCompact_preimage)

section Isotopy
variable {n : ℕ} (sign : Fin n → Bool) (i : ChartIndex n) {K : Set Ambient}

theorem restrict_symm_coe (hKs : K ⊆ sourceSet i) (h : Ambient ≃ₜ Ambient) (hfix : ∀ x ∉ K, h x = x)
    (q : sourceSet i) : (((restrict i hKs h hfix).symm q : sourceSet i) : Ambient) = h.symm q := by
  have hq : h ((restrict i hKs h hfix).symm q : Ambient) = q := by
    rw [← restrict_coe i hKs h hfix, Homeomorph.apply_symm_apply]
  rw [← hq, h.symm_apply_apply]

/-- **The all-time isotopy** on the SAME original finite quotient. -/
theorem isotopy (hK : IsCompact K) (hKs : K ⊆ sourceSet i) (h : ℝ → Ambient ≃ₜ Ambient)
    (hfix : ∀ t, ∀ x ∉ K, h t x = x)
    (hc : Continuous (fun p : ℝ × Ambient => h p.1 p.2)) (hci : Continuous (fun p : ℝ × Ambient => (h p.1).symm p.2))
    (h0 : h 0 = Homeomorph.refl Ambient) :
    ∃ (hmem : ∀ t (p : sourceSet i), h t (p : Ambient) ∈ sourceSet i)
      (hmem' : ∀ t (p : sourceSet i), (h t).symm (p : Ambient) ∈ sourceSet i)
      (H : ℝ → FiniteKinkPlumbing.Space sign ≃ₜ FiniteKinkPlumbing.Space sign),
      (∀ t (p : sourceSet i), H t (chartMap sign i p) = chartMap sign i ⟨h t (p : Ambient), hmem t p⟩) ∧
      (∀ t (p : sourceSet i),
        (H t).symm (chartMap sign i p) = chartMap sign i ⟨(h t).symm (p : Ambient), hmem' t p⟩) ∧
      Continuous (fun p : ℝ × FiniteKinkPlumbing.Space sign => H p.1 p.2) ∧
      Continuous (fun p : ℝ × FiniteKinkPlumbing.Space sign => (H p.1).symm p.2) ∧
      H 0 = Homeomorph.refl (FiniteKinkPlumbing.Space sign) ∧
      IsCompact (chartMap sign i '' (Subtype.val ⁻¹' K)) ∧
      (∀ t x, x ∉ chartMap sign i '' (Subtype.val ⁻¹' K) → H t x = x ∧ (H t).symm x = x) ∧
      (∀ t, closure {x | H t x ≠ x} ⊆ chartMap sign i '' (Subtype.val ⁻¹' K)) ∧
      (∀ t, ∀ x ∈ FiniteKinkBoundary.boundarySet sign, H t x = x ∧ (H t).symm x = x) ∧
      (∀ t (A : Set Ambient), A ⊆ sourceSet i →
        H t '' (chartMap sign i '' (Subtype.val ⁻¹' A)) = chartMap sign i '' (Subtype.val ⁻¹' (h t '' A))) ∧
      (∀ t (A B : Set Ambient), A ⊆ sourceSet i → B ⊆ sourceSet i → Disjoint (h t '' A) B →
        Disjoint (H t '' (chartMap sign i '' (Subtype.val ⁻¹' A))) (chartMap sign i '' (Subtype.val ⁻¹' B))) ∧
      ((∀ t, 1 ≤ t → h t = h 1) → ∀ t, 1 ≤ t → H t = H 1) := by
  let e : ℝ → sourceSet i ≃ₜ sourceSet i := fun t => restrict i hKs (h t) (hfix t)
  have hK' := isCompact_preimage i hK hKs
  have hemb := FiniteOrientationTransitions.isOpenEmbedding_chartMap sign i
  have hfixY : ∀ t (y : sourceSet i), y ∉ (Subtype.val ⁻¹' K : Set (sourceSet i)) → e t y = y :=
    fun t y hy => Subtype.ext (hfix t y hy)
  have he : Continuous (fun p : ℝ × sourceSet i => e p.1 p.2) := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    exact hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have heinv : Continuous (fun p : ℝ × sourceSet i => (e p.1).symm p.2) := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    have hfun : (Subtype.val ∘ fun p : ℝ × sourceSet i => (e p.1).symm p.2) =
        fun p : ℝ × sourceSet i => (h p.1).symm (p.2 : Ambient) := by
      funext p
      exact restrict_symm_coe i hKs (h p.1) (hfix p.1) p.2
    rw [hfun]
    exact hci.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨H, hH, hHfix, hHc, hHinv, hHrefl⟩ :=
    DifferentialGeometry.Topology.exists_homeomorph_extension_family_of_isOpenEmbedding hemb e hK' hfixY he heinv
  have hmem : ∀ t (p : sourceSet i), h t (p : Ambient) ∈ sourceSet i :=
    fun t p => (preserve_iff hKs (h t) (hfix t) p).mp p.2
  have hmem' : ∀ t (p : sourceSet i), (h t).symm (p : Ambient) ∈ sourceSet i := fun t p =>
    (preserve_iff hKs (h t) (hfix t) _).mpr (by rw [(h t).apply_symm_apply]; exact p.2)
  have hmark : ∀ t (p : sourceSet i), H t (chartMap sign i p) = chartMap sign i ⟨h t (p : Ambient), hmem t p⟩ :=
    fun t p => hH t p
  have himgc : IsCompact (chartMap sign i '' (Subtype.val ⁻¹' K)) := hK'.image hemb.continuous
  have hbd : ∀ x ∈ FiniteKinkBoundary.boundarySet sign, x ∉ chartMap sign i '' (Subtype.val ⁻¹' K) := by
    rintro x hx ⟨p, -, rfl⟩
    exact FiniteOrientationTransitions.chartMap_not_mem_boundary sign i p hx
  have hoff : ∀ t x, x ∉ chartMap sign i '' (Subtype.val ⁻¹' K) → H t x = x ∧ (H t).symm x = x :=
    fun t x hx => ⟨hHfix t x hx, (H t).symm_apply_eq.mpr (hHfix t x hx).symm⟩
  have himg : ∀ t (A : Set Ambient), A ⊆ sourceSet i →
      H t '' (chartMap sign i '' (Subtype.val ⁻¹' A)) = chartMap sign i '' (Subtype.val ⁻¹' (h t '' A)) := by
    intro t A hA
    ext z
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨⟨h t (p : Ambient), hmem t p⟩, ⟨p, hp, rfl⟩, (hmark t p).symm⟩
    · rintro ⟨q, ⟨x, hx, hq⟩, rfl⟩
      refine ⟨chartMap sign i ⟨x, hA hx⟩, ⟨⟨x, hA hx⟩, hx, rfl⟩, ?_⟩
      rw [hmark]
      congr 1
      exact Subtype.ext hq
  refine ⟨hmem, hmem', H, hmark, ?_, hHc, hHinv, ?_, himgc, hoff, ?_, ?_, himg, ?_, ?_⟩
  · intro t p
    apply (H t).injective
    rw [(H t).apply_symm_apply, hmark]
    congr 1
    exact Subtype.ext ((h t).apply_symm_apply p).symm
  · apply hHrefl 0
    exact Homeomorph.ext fun y => Subtype.ext (by
      change h 0 (y : Ambient) = y
      rw [h0]
      rfl)
  · exact fun t => closure_minimal (fun x hx => by_contra fun hn => hx (hHfix t x hn)) himgc.isClosed
  · exact fun t x hx => hoff t x (hbd x hx)
  · intro t A B hA hB hd
    rw [himg t A hA, Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', heq⟩
    have hqq : q' = q := hemb.injective heq
    subst hqq
    exact Set.disjoint_left.mp hd hq hq'
  · intro hstat t ht
    apply Homeomorph.ext
    intro x
    by_cases hx : x ∈ range (chartMap sign i)
    · obtain ⟨p, rfl⟩ := hx
      rw [hmark, hmark]
      congr 1
      exact Subtype.ext (by
        change h t (p : Ambient) = h 1 (p : Ambient)
        rw [hstat t ht])
    · have hx' : x ∉ chartMap sign i '' (Subtype.val ⁻¹' K) := fun hm => hx ((image_subset_range _ _) hm)
      rw [hHfix t x hx', hHfix 1 x hx']

end Isotopy

/-- **The frozen target.** -/
theorem finiteChartIsotopyTarget_holds : finiteChartIsotopyTarget :=
  fun _ sign i _ hK hKs h hfix hc hci h0 => isotopy sign i hK hKs h hfix hc hci h0

end Poincare4D.ActualFiniteChartIsotopyProof

#print axioms Poincare4D.ActualFiniteChartIsotopyProof.finiteChartIsotopyTarget_holds
