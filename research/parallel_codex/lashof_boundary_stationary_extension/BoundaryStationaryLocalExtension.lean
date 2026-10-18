import UniformLocalTimeRelativeSupport
import CubeExtension

/-!
# Actual boundary-stationary local extension

This supplies the pointwise boundary-stationarity part of Lashof printed p316,
item1. The time-zero ambient family is produced by the actual cubical extension
on the compact closure of the outer source. It is not a caller certificate.
The separate vertical squeezing on printed p317 is not asserted here.
-/

noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped ContinuousMap

namespace LashofBoundaryStationary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [LocallyCompactSpace E]

/-- Actual original-family extension near C, stationary at every point outside
the open outer source and equal to the original time-zero family on its WHOLE
frontier. Only the original full-zero vertex is normalized. -/
theorem exists_boundary_stationary_local_extension
    (h4 : Module.finrank ℝ E = 4) (k : ℕ)
    (Ω W D₂ : TopologicalSpace.Opens E) (hWΩ : W ≤ Ω) (hD₂W : D₂ ≤ W)
    (hcl : IsCompact (closure (D₂ : Set E)))
    (hclW : closure (D₂ : Set E) ⊆ W)
    (h : C(((Fin k → unitInterval) × unitInterval) × W, E))
    (hinj : ∀ q, Injective (fun x : W => h (q, x)))
    (hvalues : ∀ q (x : W), h (q, x) ∈ Ω)
    (hzero : ∀ x : W, h ((0, 0), x) = x.val)
    (C : Set E) (hC : IsCompact C) (hCD₂ : C ⊆ D₂) :
    ∃ V : TopologicalSpace.Opens unitInterval, ∃ hv : (0 : unitInterval) ∈ V,
      ∃ S : Set Ω, IsCompact S ∧
        ∃ N : TopologicalSpace.Opens E, C ⊆ N ∧ (N : Set E) ⊆ D₂ ∧
          ∃ J : (Fin k → unitInterval) × V → Ω ≃ₜ Ω,
            Continuous (fun z : (((Fin k → unitInterval) × V) × Ω) => J z.1 z.2) ∧
            Continuous (fun z : (((Fin k → unitInterval) × V) × Ω) =>
              (J z.1).symm z.2) ∧
            J (0, ⟨0, hv⟩) = Homeomorph.refl Ω ∧
            (∀ q (x : Ω), x ∉ S → J q x = x ∧ (J q).symm x = x) ∧
            (∀ q (x : W), x.val ∈ N →
              (J q ⟨x.val, hWΩ x.property⟩).val = h ((q.1, q.2.val), x)) ∧
            (∀ q (t : V) (x : Ω), x.val ∉ D₂ →
              J (q, t) x = J (q, ⟨0, hv⟩) x) ∧
            (∀ q (x : E) (hx : x ∈ closure (D₂ : Set E)),
              (J (q, ⟨0, hv⟩) ⟨x, hWΩ (hclW hx)⟩).val =
                h ((q, 0), ⟨x, hclW hx⟩)) ∧
            (∀ q (t : V) (x : E) (hx : x ∈ frontier (D₂ : Set E)),
              (J (q, t) ⟨x, hWΩ (hclW (frontier_subset_closure hx))⟩).val =
                h ((q, 0), ⟨x, hclW (frontier_subset_closure hx)⟩)) := by
  let h₀ : C((Fin k → unitInterval) × W, E) :=
    ⟨fun z => h ((z.1, 0), z.2),
      h.continuous.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)⟩
  obtain ⟨Kbase, hKbase, B, hB, hBi, hBzero, hBfix, Nb, hclNb, hNbW, hBagr⟩ :=
    LashofCubeExtension.cubical_extension h4 k Ω W hWΩ h₀
      (fun q => hinj (q, 0)) (fun q => hvalues (q, 0)) hzero
      (closure (D₂ : Set E)) hcl hclW
  have hBs (q : Fin k → unitInterval) (x : W) (hx : x.val ∈ D₂) :
      (B q ⟨x.val, hWΩ x.property⟩).val = h ((q, 0), x) := by
    exact hBagr q ⟨x.val, hclNb (subset_closure hx)⟩
  obtain ⟨V, hv, S, hS, T, _hT, hTD₂, N, hCN, hND₂, J, hJ, hJi,
      hrelative, hJzero, hJfix, hagree, _hnormalized⟩ :=
    LashofUniformLocalTime.exists_uniform_local_time_extension_relative_support
      h4 Ω W D₂ hWΩ hD₂W h hinj hvalues C hC hCD₂ 0
      B hB hBi Kbase hKbase hBfix hBs
  refine ⟨V, hv, S, hS, N, hCN, hND₂, J, hJ, hJi,
    (hJzero 0).trans hBzero, hJfix, hagree, ?_, ?_, ?_⟩
  · intro q t x hx
    have hxT : x.val ∉ T := fun ht => hx (hTD₂ ht)
    rw [hrelative (q, t) x hxT, hJzero q]
  · intro q x hx
    rw [hJzero q]
    exact hBagr q ⟨x, hclNb hx⟩
  · intro q t x hx
    have hxD₂ : x ∉ (D₂ : Set E) := by
      intro he
      exact hx.2 (by simpa only [D₂.isOpen.interior_eq] using he)
    have hxT : x ∉ T := fun ht => hxD₂ (hTD₂ ht)
    rw [hrelative (q, t) ⟨x, hWΩ (hclW (frontier_subset_closure hx))⟩ hxT]
    exact hBagr q ⟨x, hclNb (frontier_subset_closure hx)⟩

end LashofBoundaryStationary
