import B2CProductMidlevelTangentR3b

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology
open scoped ContDiff
namespace Poincare4D.B2S

def middleCubicR3b (r t : ℝ) : ℝ := t^3 - 3*r^2*t

theorem exists_middle_cubic_inverseR3b {r : ℝ} (hr : 0 < r) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g 0 ∧ g 0 = 0 ∧
      (∀ᶠ y in 𝓝 (0:ℝ), middleCubicR3b r (g y) = y) := by
  let c : ℝ := -(3*r^2)
  have hc : c ≠ 0 := by dsimp [c]; exact neg_ne_zero.mpr (by positivity)
  let L : ℝ ≃L[ℝ] ℝ :=
    { toLinearEquiv :=
        { toFun := fun x => c*x
          invFun := fun x => c⁻¹*x
          left_inv := by intro x; simp [hc]
          right_inv := by intro x; simp [hc]
          map_add' := mul_add c
          map_smul' := by intros; simp [mul_left_comm] }
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hf : ContDiff ℝ ∞ (middleCubicR3b r) :=
    (contDiff_id.pow 3).sub (contDiff_const.mul contDiff_id)
  have hd : HasFDerivAt (middleCubicR3b r) L.toContinuousLinearMap 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).pow 3).sub ((hasDerivAt_id (0:ℝ)).const_mul (3*r^2))
    have h' : HasDerivAt (middleCubicR3b r) c 0 := by
      change HasDerivAt ((id : ℝ → ℝ)^3 - (fun y => 3*r^2*id y)) c 0
      simpa [c] using h
    convert h'.hasFDerivAt using 1
    apply ContinuousLinearMap.ext_ring
    simp [L,mul_comm]
  have hzero : middleCubicR3b r 0 = 0 := by simp [middleCubicR3b]
  let e := hf.contDiffAt.toOpenPartialHomeomorph (middleCubicR3b r) hd (by simp)
  have h0s : 0 ∈ e.source := hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp)
  have h0t : 0 ∈ e.target := hzero ▸ e.map_source h0s
  have hleft : e.symm 0 = 0 := by
    have hh := e.left_inv h0s
    change e.symm (middleCubicR3b r 0) = 0 at hh
    rwa [hzero] at hh
  refine ⟨e.symm,?_,hleft,?_⟩
  · exact e.contDiffAt_symm h0t (by rw [hleft]; exact hd)
      (by rw [hleft]; exact hf.contDiffAt)
  · filter_upwards [e.open_target.mem_nhds h0t] with y hy
    exact e.right_inv hy

/-- Actual graph germs of the same middle level in the expanding and
contracting transverse planes. This is the local level equation, separate
from the global flow limits for these germs. -/
theorem exists_cubic_middle_graphsR3b {r : ℝ} (hr : 0 < r) :
    ∃ u v : (Fin 2 → ℝ) → E5, ContDiffAt ℝ ∞ u 0 ∧ ContDiffAt ℝ ∞ v 0 ∧
      u 0 = 0 ∧ v 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0 : Fin 2 → ℝ), birth (3*r^2) (u z) = 0) ∧
      (∀ᶠ z in 𝓝 (0 : Fin 2 → ℝ), birth (3*r^2) (v z) = 0) ∧
      (∀ z, u z 3 = 0 ∧ u z 4 = 0 ∧ v z 1 = 0 ∧ v z 2 = 0) := by
  obtain ⟨g,hg,hg0,he⟩ := exists_middle_cubic_inverseR3b hr
  let Q := fun z : Fin 2 → ℝ => z 0^2 + z 1^2
  have hQ : ContDiff ℝ ∞ Q :=
    ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).pow 2).add
      ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).pow 2)
  have hQ0 : Q 0 = 0 := by simp [Q]
  have ha : ContDiff ℝ ∞ axis := by
    apply contDiff_pi.mpr
    intro i
    by_cases hi : i = 0
    · subst i
      simp only [axis,ite_true]
      exact contDiff_id
    · simpa [axis,hi] using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℝ)))
  let u := fun z => axis (g (Q z)) + birthExpandingAxesR3b z
  let v := fun z => axis (g (-Q z)) + birthContractingAxesR3b z
  have hs : ContDiffAt ℝ ∞ (g ∘ Q) 0 := by
    apply ContDiffAt.comp _ _ hQ.contDiffAt
    rwa [hQ0]
  have ht : ContDiffAt ℝ ∞ (g ∘ (fun z => -Q z)) 0 := by
    apply ContDiffAt.comp _ _ hQ.neg.contDiffAt
    simpa [hQ0] using hg
  have hz : axis 0 = 0 := by funext i; simp [axis]
  refine ⟨u,v, (ha.contDiffAt.comp 0 hs).add birthExpandingAxesR3b.contDiff.contDiffAt,
    (ha.contDiffAt.comp 0 ht).add birthContractingAxesR3b.contDiff.contDiffAt,
    by simp [u,hQ0,hg0,hz],by simp [v,hQ0,hg0,hz],?_,?_,?_⟩
  · have hQn : Tendsto Q (𝓝 (0 : Fin 2 → ℝ)) (𝓝 0) := hQ0 ▸ hQ.continuous.continuousAt
    filter_upwards [hQn.eventually he] with z hz
    change middleCubicR3b r (g (Q z)) = Q z at hz
    simp [u,birth,axis,birthExpandingAxesR3b]
    unfold middleCubicR3b Q at hz
    linarith only [hz]
  · have hQn : Tendsto (fun z => -Q z) (𝓝 (0 : Fin 2 → ℝ)) (𝓝 0) := by
      have h := hQ.neg.continuous.continuousAt (x := (0 : Fin 2 → ℝ))
      change Tendsto (fun z => -Q z) (𝓝 (0 : Fin 2 → ℝ)) (𝓝 (-Q 0)) at h
      simpa only [hQ0,neg_zero] using h
    filter_upwards [hQn.eventually he] with z hz
    change middleCubicR3b r (g (-Q z)) = -Q z at hz
    simp [v,birth,axis,birthContractingAxesR3b]
    unfold middleCubicR3b Q at hz
    linarith only [hz]
  · intro z
    simp [u,v,axis,birthExpandingAxesR3b,birthContractingAxesR3b]

end Poincare4D.B2S
