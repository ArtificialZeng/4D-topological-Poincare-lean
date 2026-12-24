import Submission.P4D.Port436
import Submission.P4D.InitialTimeRescale
import Submission.P4D.UniformLocalTimeRelativeSupport
import Submission.P4D.CubeExtension

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-!
The actual initial collar family, retaining the real correction support T and
the real open time-zero agreement neighborhood Nb. The construction reuses the
original cubical-plus-relative-support argument, not the frozen weak terminal.
No vertical q, q-fixed collar or desired regular-gluing certificate is assumed.
-/

noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped ContinuousMap

namespace LashofInitialCollar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [LocallyCompactSpace E]

/-- Actual original-data initial family on the whole unit interval. The SAME
compact T and open Nb are retained uniformly, and time is explicitly ε*t. -/
theorem exists_initial_collar_extension
    (h4 : Module.finrank ℝ E = 4) (k : ℕ)
    (Ω W D₂ : TopologicalSpace.Opens E) (hWΩ : W ≤ Ω) (hD₂W : D₂ ≤ W)
    (hcl : IsCompact (closure (D₂ : Set E)))
    (hclW : closure (D₂ : Set E) ⊆ W)
    (h : C(((Fin k → unitInterval) × unitInterval) × W, E))
    (hinj : ∀ q, Injective (fun x : W => h (q, x)))
    (hvalues : ∀ q (x : W), h (q, x) ∈ Ω)
    (hzero : ∀ x : W, h ((0, 0), x) = x.val)
    (C : Set E) (hC : IsCompact C) (hCD₂ : C ⊆ D₂) :
    ∃ T : Set E, IsCompact T ∧ T ⊆ D₂ ∧
      ∃ Nb : TopologicalSpace.Opens E, closure (D₂ : Set E) ⊆ Nb ∧ Nb ≤ W ∧
        ∃ V : TopologicalSpace.Opens unitInterval, ∃ hv : (0 : unitInterval) ∈ V,
          ∃ ε : unitInterval, (0 : ℝ) < ε ∧ (ε : ℝ) ≤ 1 ∧
            ∃ r : C(unitInterval, V), r 0 = ⟨0, hv⟩ ∧
              (∀ t : unitInterval, (r t).val = ε * t) ∧
              ∃ S : Set Ω, IsCompact S ∧
                ∃ N : TopologicalSpace.Opens E, C ⊆ N ∧ (N : Set E) ⊆ D₂ ∧
                  ∃ J : ((Fin k → unitInterval) × unitInterval) → Ω ≃ₜ Ω,
                    Continuous (fun z : (((Fin k → unitInterval) × unitInterval) × Ω) =>
                      J z.1 z.2) ∧
                    Continuous (fun z : (((Fin k → unitInterval) × unitInterval) × Ω) =>
                      (J z.1).symm z.2) ∧
                    J (0, 0) = Homeomorph.refl Ω ∧
                    (∀ q (x : Ω), x ∉ S → J q x = x ∧ (J q).symm x = x) ∧
                    (∀ q (x : W), x.val ∈ N →
                      (J q ⟨x.val, hWΩ x.property⟩).val = h ((q.1, ε * q.2), x)) ∧
                    (∀ q t (x : Ω), x.val ∉ T → J (q, t) x = J (q, 0) x) ∧
                    (∀ q (x : W), x.val ∈ Nb →
                      (J (q, 0) ⟨x.val, hWΩ x.property⟩).val = h ((q, 0), x)) := by
  let h₀ : C((Fin k → unitInterval) × W, E) :=
    ⟨fun z => h ((z.1, 0), z.2),
      h.continuous.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)⟩
  obtain ⟨Kbase, hKbase, B, hB, hBi, hBzero, hBfix, Nb, hclNb, hNbW, hBagr⟩ :=
    LashofCubeExtension.cubical_extension h4 k Ω W hWΩ h₀
      (fun q => hinj (q, 0)) (fun q => hvalues (q, 0)) hzero
      (closure (D₂ : Set E)) hcl hclW
  have hBs (q : Fin k → unitInterval) (x : W) (hx : x.val ∈ D₂) :
      (B q ⟨x.val, hWΩ x.property⟩).val = h ((q, 0), x) :=
    hBagr q ⟨x.val, hclNb (subset_closure hx)⟩
  obtain ⟨V, hv, S, hS, T, hT, hTD₂, N, hCN, hND₂, L, hL, hLi,
      hrelative, hLzero, hLfix, hagree, _hnormalized⟩ :=
    LashofUniformLocalTime.exists_uniform_local_time_extension_relative_support
      h4 Ω W D₂ hWΩ hD₂W h hinj hvalues C hC hCD₂ 0
      B hB hBi Kbase hKbase hBfix hBs
  obtain ⟨ε, hε, hεone, r, hrzero, hr⟩ := exists_initial_time_rescale V hv
  let a : C((Fin k → unitInterval) × unitInterval, (Fin k → unitInterval) × V) :=
    ⟨fun q => (q.1, r q.2), continuous_fst.prodMk (r.continuous.comp continuous_snd)⟩
  let J : ((Fin k → unitInterval) × unitInterval) → Ω ≃ₜ Ω := fun q => L (a q)
  have hJ : Continuous (fun z : (((Fin k → unitInterval) × unitInterval) × Ω) =>
      J z.1 z.2) := hL.comp ((a.continuous.comp continuous_fst).prodMk continuous_snd)
  have hJi : Continuous (fun z : (((Fin k → unitInterval) × unitInterval) × Ω) =>
      (J z.1).symm z.2) := hLi.comp ((a.continuous.comp continuous_fst).prodMk continuous_snd)
  refine ⟨T, hT, hTD₂, Nb, hclNb, hNbW, V, hv, ε, hε, hεone,
    r, hrzero, hr, S, hS, N, hCN, hND₂, J, hJ, hJi, ?_, ?_, ?_, ?_, ?_⟩
  · change L (0, r 0) = Homeomorph.refl Ω
    rw [hrzero, hLzero 0, hBzero]
  · exact fun q x hx => hLfix (a q) x hx
  · intro q x hx
    change (L (q.1, r q.2) ⟨x.val, hWΩ x.property⟩).val = _
    simpa only [hr q.2] using hagree (q.1, r q.2) x hx
  · intro q t x hx
    change L (q, r t) x = L (q, r 0) x
    rw [hrelative (q, r t) x hx, hrelative (q, r 0) x hx]
  · intro q x hx
    change (L (q, r 0) ⟨x.val, hWΩ x.property⟩).val = _
    rw [hrzero, hLzero q]
    exact hBagr q ⟨x.val, hx⟩

end LashofInitialCollar
