import ControlledSelfTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualControlledSelfTransversality
open Set Function Metric

/-- The ACTUAL radial parameter path stays in a controlled family ball at every
time, so the constructed homotopy retains each finite image constraint. -/
theorem family_controlled_homotopy
    {X F : Type} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type} (f : F → ℂ → X) (d : ℂ → X) (η : ℝ)
    (hf : ContinuousOn (uncurry f) (ball 0 η ×ˢ (univ : Set ℂ)))
    (hzero : ∀ z, f 0 z=d z) (C : Set ℂ)
    (hfixed : ∀ w z, z∉C → f w z=d z)
    (B : ι → Set ℂ) (O : ι → Set X)
    (hcontrol : ∀ w : F, ‖w‖<η → ∀ j, MapsTo (f w) (B j) (O j))
    (v : F) (hv : ‖v‖<η) :
    ∃ H : ContinuousMap (unitInterval × ℂ) X,
      (∀ z, H (0,z)=d z ∧ H (1,z)=f v z) ∧
      (∀ t z, z∉C → H (t,z)=d z) ∧
      ∀ t j, MapsTo (fun z => H (t,z)) (B j) (O j) := by
  have htv (t : unitInterval) : ‖(t:ℝ) • v‖<η := by
    rw [norm_smul,Real.norm_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) t.property.2).trans_lt hv
  have hmap (q : unitInterval × ℂ) : ((q.1:ℝ) • v,q.2)∈ball 0 η ×ˢ (univ : Set ℂ) :=
    ⟨by simpa only [mem_ball,dist_zero_right] using htv q.1,mem_univ _⟩
  let H : ContinuousMap (unitInterval × ℂ) X := ⟨fun q => f ((q.1:ℝ) • v) q.2,
    hf.comp_continuous
      (((continuous_subtype_val.comp continuous_fst).smul continuous_const).prodMk continuous_snd) hmap⟩
  refine ⟨H,?_,?_,?_⟩
  · intro z
    constructor
    · change f ((0:ℝ) • v) z=d z
      simpa only [zero_smul] using hzero z
    · change f ((1:ℝ) • v) z=f v z
      rw [one_smul]
  · intro t z hz
    exact hfixed ((t:ℝ) • v) z hz
  · intro t j
    exact hcontrol _ (htv t) j

end Poincare4D.ActualControlledSelfTransversality
#print axioms Poincare4D.ActualControlledSelfTransversality.family_controlled_homotopy
