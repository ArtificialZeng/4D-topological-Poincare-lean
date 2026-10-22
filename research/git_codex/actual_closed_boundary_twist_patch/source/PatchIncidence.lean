import PatchEmbedding
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ClosedBoundaryTwistPatch
open ActualBoundaryTwistStrip EndpointFlatTwistStrip

theorem crossing_trig {τ : ℝ} (ht : flatTime τ=1/4) :
    Real.sin (angle τ)=1 ∧ Real.cos (angle τ)=0 := by
  simpa only [angle,ht] using quarter_sin_cos

theorem crossing_value {τ : ℝ} (ht : flatTime τ=1/4) : completePatch (τ,1/2)=![τ,1/2,0,0] := by
  have ht := crossing_trig ht
  ext i
  fin_cases i <;> norm_num [completePatch,amplitude_low (by norm_num : (1/2:ℝ)≤1/2),ht.1,ht.2]

theorem patch_bottom (u : ℝ) : completePatch (u,0)=![u,0,0,0] := by
  simp [completePatch,amplitude_low (by norm_num : (0:ℝ)≤1/2)]

theorem sheet_incidence {τ : ℝ} (ht : flatTime τ=1/4)
    (huτ : ∀ u : ℝ, flatTime u=1/4 ↔ u=τ) (u v : ℝ) (hv : 0≤v) :
    completePatch (u,v)∈sheet ↔ v=0 ∨ (u=τ ∧ v=1/2) := by
  constructor
  · intro hh
    change v+amplitude v*(Real.cos (angle u)-1)=0 ∧
      -amplitude v*Real.sin (angle u)/2+v*amplitude v*(1-Real.cos (angle u))=0 at hh
    by_cases hz : v=0
    · exact Or.inl hz
    have hvp : 0<v := lt_of_le_of_ne hv (Ne.symm hz)
    have hp : amplitude v≠0 := by
      intro he
      apply hz
      simpa [he] using hh.1
    have hm : 1-Real.cos (angle u)≠0 := by
      intro he
      have hc : Real.cos (angle u)=1 := by linarith
      apply hz
      simpa [hc] using hh.1
    have hs : Real.sin (angle u)=2*v*(1-Real.cos (angle u)) := by
      have he : amplitude v*(Real.sin (angle u)-2*v*(1-Real.cos (angle u)))=0 := by nlinarith [hh.2]
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hp)
    have hk : cutoff v*(1-Real.cos (angle u))=1 := by
      have he : v*(cutoff v*(1-Real.cos (angle u))-1)=0 := by
        dsimp [amplitude] at hh; nlinarith [hh.1]
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hz)
    have htr := Real.sin_sq_add_cos_sq (angle u)
    have he : 4*v^2*(1-Real.cos (angle u))=1+Real.cos (angle u) := by
      have hf : (1-Real.cos (angle u))*(4*v^2*(1-Real.cos (angle u))-(1+Real.cos (angle u)))=0 := by
        rw [hs] at htr
        nlinarith [htr]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left hm)
    have hk2 : 1+4*v^2=2*cutoff v := by
      nlinarith [congrArg (fun x : ℝ=>cutoff v*x) he,hk]
    have hvl : v≤1/2 := by have := (cutoff_bounds v).2; nlinarith [sq_nonneg (v-1/2)]
    have hk1 := cutoff_one hvl
    rw [hk1] at hk2 hk
    have hve : v=1/2 := by nlinarith
    have hc : Real.cos (angle u)=0 := by nlinarith [hk]
    have hs1 : Real.sin (angle u)=1 := by rw [hve,hc] at hs; norm_num at hs; exact hs
    have hbounds := flatTime_bounds u
    have hcases := cosine_zero_in_unit hbounds.1 hbounds.2 hc
    have hphase : flatTime u=1/4 := by
      rcases hcases with h|h
      · exact h
      · have hn : Real.sin (angle u)= -1 := by simpa only [angle,h] using threequarter_sin
        linarith
    exact Or.inr ⟨(huτ u).mp hphase,hve⟩
  · rintro (rfl|⟨rfl,rfl⟩)
    · simp [patch_bottom,sheet]
    · rw [crossing_value ht]; simp [sheet]
end Poincare4D.ClosedBoundaryTwistPatch
