import NativeRelativeCancelScalar

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCancelTransit
open DifferentialGeometry.Topology Poincare4D.NativeCancelTimeCalculus
open Poincare4D.NativeRelativeCancelScalar
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (Fin n→ℝ) H}
  [IsManifold I ∞ M] [T2Space M] {f : M→ℝ} {a' b' : ℝ}
  {c : SourceData I f a' b'} (T : Transit c)

local notation "e" => profileIso a' b' c.η₀ c.η₀_pos c.two_η₀_lt

def calibrated (x : M) : ℝ := (e).symm (T.g x)

theorem calibrated_of_notMem {x : M} (hx : f x∉Ioo a' b') : calibrated T x=f x := by
  rw [calibrated,T.g_of_notMem hx,inverse_eq_of_notMem a' b' c.η₀ c.η₀_pos c.two_η₀_lt hx]

theorem calibrated_mem_Ioo {x : M} (hx : f x∈Ioo a' b') : calibrated T x∈Ioo a' b' :=
  (inverse_mem_Ioo_iff a' b' c.η₀ c.η₀_pos c.two_η₀_lt (T.g x)).mpr (T.g_mem_Ioo hx)

theorem calibrated_modifiedWithin : ModifiedWithin f a' b' (calibrated T) :=
  ⟨fun _ hx=>calibrated_of_notMem T hx,fun _ hx=>calibrated_mem_Ioo T hx⟩

theorem calibrated_contMDiff : ContMDiff I 𝓘(ℝ,ℝ) ∞ (calibrated T) :=
  (inverse_contDiff a' b' c.η₀ c.η₀_pos c.two_η₀_lt).contMDiff.comp T.contMDiff_g

theorem calibrated_critical_iff (x : M) :
    Morse.IsCriticalPointAt I (calibrated T) x ↔ Morse.IsCriticalPointAt I T.g x := by
  have hcal : MDifferentiableAt I 𝓘(ℝ,ℝ) (calibrated T) x :=
    (calibrated_contMDiff T x).mdifferentiableAt (by simp)
  have hkg : MDifferentiableAt I 𝓘(ℝ,ℝ) T.g x := (T.contMDiff_g x).mdifferentiableAt (by simp)
  constructor
  · intro hc
    have heq : T.g=profile a' b' c.η₀ ∘ calibrated T := by
      funext y
      exact ((e).apply_symm_apply (T.g y)).symm
    change mfderiv I 𝓘(ℝ,ℝ) T.g x=0
    change mfderiv I 𝓘(ℝ,ℝ) (calibrated T) x=0 at hc
    rw [heq,mfderiv_comp x
      (((profile_contDiff a' b' c.η₀ c.η₀_pos c.two_η₀_lt).contMDiff _).mdifferentiableAt (by simp)) hcal,
      hc,ContinuousLinearMap.comp_zero]
  · intro hc
    change mfderiv I 𝓘(ℝ,ℝ) T.g x=0 at hc
    change mfderiv I 𝓘(ℝ,ℝ) ((e).symm ∘ T.g) x=0
    rw [mfderiv_comp x
      (((inverse_contDiff a' b' c.η₀ c.η₀_pos c.two_η₀_lt).contMDiff _).mdifferentiableAt (by simp)) hkg,
      hc,ContinuousLinearMap.comp_zero]

theorem calibrated_not_critical {x : M} (hx : calibrated T x∈Ioo a' b') :
    ¬Morse.IsCriticalPointAt I (calibrated T) x := by
  have hkg : T.g x∈Ioo a' b' := (inverse_mem_Ioo_iff a' b' c.η₀ c.η₀_pos c.two_η₀_lt _).mp hx
  exact fun hc=>T.not_isCriticalPointAt_g hkg ((calibrated_critical_iff T x).mp hc)

theorem calibrated_morseStrip : MorseStrip I (calibrated T) a' b' := by
  refine ⟨calibrated_contMDiff T,c.lt,?_,?_,?_⟩
  · rw [(calibrated_modifiedWithin T).preimage_Icc]
    exact c.compact
  · intro x hx
    have heA : (e).symm a'=a' := inverse_eq_of_notMem a' b' c.η₀ c.η₀_pos c.two_η₀_lt (by simp)
    have heB : (e).symm b'=b' := inverse_eq_of_notMem a' b' c.η₀ c.η₀_pos c.two_η₀_lt (by simp)
    have hgx : T.g x=a' ∨ T.g x=b' := by
      rcases hx with hx|hx
      · exact Or.inl ((e).symm.injective (hx.trans heA.symm))
      · exact Or.inr ((e).symm.injective (hx.trans heB.symm))
    exact fun hc=>T.morseStrip_g.regular x hgx ((calibrated_critical_iff T x).mp hc)
  · intro x hx hc
    exact False.elim (calibrated_not_critical T hx hc)

/-- If the actual chosen transit times are the original height differences,
the calibrated use of the EXISTING interpolation fixes that point literally. -/
theorem calibrated_eq_of_times {x : M} (hx : f x∈Ioo a' b')
    (h₀ : T.τ₀ x=f x-a') (h₁ : T.τ₁ x=b'-f x) : calibrated T x=f x := by
  have hkg : T.g x=profile a' b' c.η₀ (f x) := by
    rw [T.g_of_mem hx,h₀,h₁,profile_of_mem a' b' c.η₀ hx]
  rw [calibrated,hkg,←profileIso_apply a' b' c.η₀ c.η₀_pos c.two_η₀_lt,
    (e).symm_apply_apply]

end Poincare4D.NativeRelativeCancelTransit
