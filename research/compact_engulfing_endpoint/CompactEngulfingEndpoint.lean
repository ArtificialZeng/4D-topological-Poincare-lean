import TwoOpenCellsReuse
import Poincare4D.PunctureLocalPrerequisites

/-! A genuine conditional outer endpoint: only compact-set engulfing in the
actual puncture is left explicit. A compact complement of a chart at the
missing point supplies a second open Euclidean cell, so the existing two-cell
sphere theorem applies directly. No Brown monotone-union theorem, recognition
axiom, contractibility-as-Euclidean shortcut, or stronger nested engulfing is
assumed here. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CompactEngulfingEndpoint
open Set Metric Topology TopologicalSpace
open scoped ContinuousMap
open DifferentialGeometry.Topology

/-- For a compact metric four-manifold, compact engulfing in a single actual
puncture supplies the two open cells needed by the proved sphere theorem. -/
theorem nonempty_homeomorph_of_compact_engulfing
    {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace Euclidean4 M]
    (p : M)
    (hengulf : ∀ K : Set ({p}ᶜ : Set M), IsCompact K →
      ∃ φ : Euclidean4 → ({p}ᶜ : Set M), IsOpenEmbedding φ ∧ K ⊆ range φ) :
    Nonempty (M ≃ₜ Sphere4) := by
  obtain ⟨u, hu, hup⟩ := exists_openEmbedding_euclidean_at (n := 4) p
  let K : Set M := (range u)ᶜ
  have hK : IsCompact K := hu.isOpen_range.isClosed_compl.isCompact
  have hKP : K ⊆ range (Subtype.val : ({p}ᶜ : Set M) → M) := by
    intro x hx
    refine ⟨⟨x, ?_⟩, rfl⟩
    intro hxp
    exact hx ⟨0, hup.trans hxp.symm⟩
  let KP : Set ({p}ᶜ : Set M) := Subtype.val ⁻¹' K
  have hKPcompact : IsCompact KP :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK hKP
  obtain ⟨v, hv, hKv⟩ := hengulf KP hKPcompact
  let vM : Euclidean4 → M := Subtype.val ∘ v
  have hvM : IsOpenEmbedding vM :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp hv
  have hcover : range u ∪ range vM = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ range u
    · exact Or.inl hx
    · have hxK : x ∈ K := hx
      obtain ⟨xp, hxp⟩ := hKP hxK
      have hxpK : xp ∈ KP := by change xp.val ∈ K; rwa [hxp]
      obtain ⟨a, ha⟩ := hKv hxpK
      exact Or.inr ⟨a, (congrArg Subtype.val ha).trans hxp⟩
  exact nonempty_homeomorph_sphere_of_two_open_cells (by norm_num : 1 ≤ 4) hu hvM hcover

/-- The original benchmark assumptions provide the compact metrizable ambient
space. The sole additional hypothesis is the explicitly unproved compact
engulfing property of this puncture, not a strengthened nested version. -/
theorem nonempty_homeomorph_of_homotopyEquiv_and_compact_engulfing
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M)
    (hengulf : ∀ K : Set ({p}ᶜ : Set M), IsCompact K →
      ∃ φ : Euclidean4 → ({p}ᶜ : Set M), IsOpenEmbedding φ ∧ K ⊆ range φ) :
    Nonempty (M ≃ₜ Sphere4) := by
  let : CompactSpace M := compactSpace_of_homotopyEquiv_sphere4 h
  let : MetrizableSpace M := PunctureCWBridge.metrizableSpace_of_homotopyEquiv_sphere4 h
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  exact nonempty_homeomorph_of_compact_engulfing p hengulf

end Poincare4D.CompactEngulfingEndpoint
