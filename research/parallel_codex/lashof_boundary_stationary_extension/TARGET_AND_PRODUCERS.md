# Exact two-producer contract

The final consumer has ONLY original geometric/family inputs. The intermediate
uniform producer deliberately still takes an actual slice B, as its original
source does; the final consumer CONSTRUCTS B using cubical_extension on the
original time-zero slice and compact closure D₂. It does not accept B or Kbase.

The strengthened producer exposes its actually constructed compact T⊂N₀ and
R=B off T while retaining all previous fields. The final result has one common
time open, one compact support and one open N⊃C inside D₂. It is pointwise
stationary on all Ω outside D₂; the whole physical frontier lies in W and its
value is exactly the original time-zero h. It additionally returns time-zero
agreement on the whole closure D₂ and normalization at the full zero vertex.

## UniformLocalTimeRelativeSupport

```lean
theorem does not contain.
-/

noncomputable section

open Set Topology Function
open scoped ContinuousMap
open EdwardsKirbyUniformHandle

namespace LashofUniformLocalTime

variable {P E : Type*} [TopologicalSpace P] [CompactSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [LocallyCompactSpace E]

/-- A genuine local time extension, uniform over all of compact `P`, from an
actual ambient extension of the original whole time slice. The optional
normalized-parameter conclusion is identity on the whole time neighborhood,
not only at a vertex. No local extension certificate is an input. -/
theorem exists_uniform_local_time_extension_relative_support
    (h4 : Module.finrank ℝ E = 4)
    (Ω U N₀ : TopologicalSpace.Opens E) (hUΩ : U ≤ Ω) (hN₀U : N₀ ≤ U)
    (f : C((P × unitInterval) × U, E))
    (hinj : ∀ q, Injective (fun x : U => f (q, x)))
    (hland : ∀ q (x : U), f (q, x) ∈ Ω)
    (C : Set E) (hC : IsCompact C) (hCN₀ : C ⊆ N₀) (s : unitInterval)
    (B : P → Ω ≃ₜ Ω)
    (hB : Continuous (fun z : P × Ω => B z.1 z.2))
    (hBi : Continuous (fun z : P × Ω => (B z.1).symm z.2))
    (Kbase : Set Ω) (hKbase : IsCompact Kbase)
    (hBfix : ∀ p (x : Ω), x ∉ Kbase → B p x = x)
    (hBs : ∀ p (x : U), x.val ∈ N₀ →
      (B p ⟨x.val, hUΩ x.property⟩).val = f ((p, s), x)) :
    ∃ V : TopologicalSpace.Opens unitInterval, ∃ hs : s ∈ V,
      ∃ S : Set Ω, IsCompact S ∧
        ∃ T : Set E, IsCompact T ∧ T ⊆ N₀ ∧
        ∃ N : TopologicalSpace.Opens E, C ⊆ N ∧ (N : Set E) ⊆ N₀ ∧
          ∃ R : P × V → Ω ≃ₜ Ω,
            Continuous (fun z : (P × V) × Ω => R z.1 z.2) ∧
            Continuous (fun z : (P × V) × Ω => (R z.1).symm z.2) ∧
            (∀ q (x : Ω), x.val ∉ T → R q x = B q.1 x) ∧
            (∀ p, R (p, ⟨s, hs⟩) = B p) ∧
            (∀ q (x : Ω), x ∉ S → R q x = x ∧ (R q).symm x = x) ∧
            (∀ q (x : U), x.val ∈ N →
              (R q ⟨x.val, hUΩ x.property⟩).val = f ((q.1, q.2.val), x)) ∧
            (∀ p₀, B p₀ = Homeomorph.refl Ω →
              (∀ t (x : U), x.val ∈ N₀ → f ((p₀, t), x) = x.val) →
              ∀ t : V, R (p₀, t) = Homeomorph.refl Ω)
```

## BoundaryStationaryLocalExtension

```lean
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
                h ((q, 0), ⟨x, hclW (frontier_subset_closure hx)⟩))
```
