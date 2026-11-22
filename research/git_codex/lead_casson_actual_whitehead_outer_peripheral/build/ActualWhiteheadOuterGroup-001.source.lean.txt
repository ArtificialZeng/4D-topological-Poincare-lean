import ActualWhiteheadPeripheralGroup

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualDesignDatum
open Set Metric Real Topology
open scoped unitInterval
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀ norm_twist)
open BingShrinking.Whitehead (tubeChart norm_snd_le_of_mem_levelTube tubeChart_mem_levelTube)

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

theorem signedTube_parent_radius_bound (b : Bool) (p : Parameters) :
    ‖((signedTubeParam₀ b p).2 : ℂ)‖ ≤ 1 / 4 + 1 / 64 := by
  have hp : ‖((p.1.toCircle : Circle) : ℂ) ^ 2 * (p.2 : ℂ)‖ ≤ 2 := by
    rw [norm_twist]
    exact mem_closedBall_zero_iff.mp p.2.property
  have h := norm_snd_le_of_mem_levelTube (tubeChart_mem_levelTube
    (x := (p.1,((p.1.toCircle : Circle) : ℂ) ^ 2 * (p.2 : ℂ))) hp)
  cases b
  · exact h
  · simpa only [signedTubeParam₀, Bool.true_eq, ite_true, Complex.norm_conj] using h

/-- The marked outside retains the parent's radius-two circle exactly. -/
def actualOuterBoundary (b : Bool) : C(Real.Angle × Real.Angle, prototypeExterior b) := by
  let p : Real.Angle × Real.Angle → Parameters := fun q =>
    (q.1, ⟨(originalMeridianNormal q.2 : ℂ),
      mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp (originalMeridianNormal q.2).property).le⟩)
  have hp : Continuous p := continuous_fst.prodMk
    ((continuous_subtype_val.comp (continuous_originalMeridianNormal.comp continuous_snd)).subtype_mk _)
  have hpExt (q : Real.Angle × Real.Angle) : p q ∈ prototypeExterior b := by
    intro hq
    obtain ⟨a,ha⟩ := interior_subset hq
    have hm := signedTube_parent_radius_bound b a
    rw [ha] at hm
    change ‖(originalMeridianNormal q.2 : ℂ)‖ ≤ _ at hm
    rw [mem_sphere_zero_iff_norm.mp (originalMeridianNormal q.2).property] at hm
    norm_num at hm
  exact ⟨fun q => ⟨p q,hpExt q⟩,hp.subtype_mk hpExt⟩

def actualOuterAngularProjection (b : Bool) : C(prototypeExterior b,Real.Angle) :=
  ⟨fun p => p.val.1, continuous_fst.comp continuous_subtype_val⟩

theorem actualOuterBoundary_read (b : Bool) (q : Real.Angle × Real.Angle) :
    (actualOuterBoundary b q).val.1 = q.1 ∧
    ((actualOuterBoundary b q).val.2 : ℂ) = (originalMeridianNormal q.2 : ℂ) := ⟨rfl,rfl⟩

abbrev actualOuterBase (b : Bool) : prototypeExterior b := actualOuterBoundary b innerPeripheralPhaseBase

abbrev actualOuterMeridian (b : Bool) : FundamentalGroup (prototypeExterior b) (actualOuterBase b) :=
  FundamentalGroup.map (actualOuterBoundary b) innerPeripheralPhaseBase innerMeridianClass

theorem actualOuterBoundary_winding (b : Bool)
    (x : FundamentalGroup (Real.Angle × Real.Angle) innerPeripheralPhaseBase) :
    angleWindingHom _ (FundamentalGroup.map (actualOuterAngularProjection b) (actualOuterBase b)
      (FundamentalGroup.map (actualOuterBoundary b) innerPeripheralPhaseBase x)) =
        firstPhaseWind innerPeripheralPhaseBase x := by
  rw [← fundamentalGroup_map_comp_apply]
  rfl

/-- An exterior-null outside class is a pure meridian power, with its
original exponent and original basepoint. -/
theorem actualOuterBoundary_null_iff (b : Bool)
    (x : FundamentalGroup (Real.Angle × Real.Angle) innerPeripheralPhaseBase) :
    FundamentalGroup.map (actualOuterBoundary b) innerPeripheralPhaseBase x = 1 ↔
      firstPhaseWind innerPeripheralPhaseBase x = 1 ∧
        actualOuterMeridian b ^ (secondPhaseWind innerPeripheralPhaseBase x).toAdd = 1 := by
  constructor
  · intro hx
    have h := actualOuterBoundary_winding b x
    rw [hx,map_one,map_one] at h
    have hn : (firstPhaseWind innerPeripheralPhaseBase x).toAdd = 0 :=
      congrArg Multiplicative.toAdd h.symm
    have he := innerPeripheral_generators x
    rw [hn,zpow_zero,one_mul] at he
    exact ⟨h.symm, by simpa only [map_zpow] using (congrArg
      (FundamentalGroup.map (actualOuterBoundary b) innerPeripheralPhaseBase) he).symm.trans hx⟩
  · rintro ⟨h₁,h₂⟩
    have hn : (firstPhaseWind innerPeripheralPhaseBase x).toAdd = 0 := congrArg Multiplicative.toAdd h₁
    have he := innerPeripheral_generators x
    rw [hn,zpow_zero,one_mul] at he
    exact (congrArg (FundamentalGroup.map (actualOuterBoundary b) innerPeripheralPhaseBase) he).trans
      ((map_zpow _ _ _).trans h₂)

private theorem phase_power_injective :
    Function.Injective (fun n : ℤ => innerMeridianClass ^ n) := by
  intro n m h
  have hm := congrArg (secondPhaseWind innerPeripheralPhaseBase) h
  rw [map_zpow,map_zpow] at hm
  have hu : secondPhaseWind innerPeripheralPhaseBase innerMeridianClass = Multiplicative.ofAdd 1 :=
    by
      change Multiplicative.ofAdd (angularLoopWinding (innerMeridianGenerator.map continuous_snd)) = _
      congr 1
      let f : C(unitInterval,ℝ) := ⟨meridianRealPhase,continuous_meridianRealPhase⟩
      have hf : ((↑) : ℝ → Real.Angle) ∘ f = innerMeridianGenerator.map continuous_snd := rfl
      apply Int.cast_injective (α := ℝ)
      refine (AddCircle.windingNumber_eq_div _ f hf).trans ?_
      change (meridianRealPhase 1 - meridianRealPhase 0) / (2 * π) = _
      have hΔ : meridianRealPhase 1 - meridianRealPhase 0 = 2 * π := by simp [meridianRealPhase]
      rw [hΔ,div_self (by positivity : (2 * π : ℝ) ≠ 0)]
      norm_num
  rw [hu,multiplicative_int_zpow,multiplicative_int_zpow,mul_one,mul_one] at hm
  exact congrArg Multiplicative.toAdd hm

/-- The exact remaining group-theoretic leaf is infinite order of this
one original outer meridian in the literal exterior. -/
theorem actualOuterBoundary_pi1_injective_iff (b : Bool) :
    Function.Injective (FundamentalGroup.map (actualOuterBoundary b) innerPeripheralPhaseBase) ↔
      (∀ n : ℤ, actualOuterMeridian b ^ n = 1 → n = 0) := by
  constructor
  · intro hi n hn
    have he : innerMeridianClass ^ n = innerMeridianClass ^ (0 : ℤ) := by
      apply hi
      rw [map_zpow,map_zpow,zpow_zero]
      exact hn
    exact phase_power_injective he
  · intro h
    apply (injective_iff_map_eq_one _).mpr
    intro x hx
    obtain ⟨h₁,h₂⟩ := (actualOuterBoundary_null_iff b x).mp hx
    have hn : (firstPhaseWind innerPeripheralPhaseBase x).toAdd = 0 := congrArg Multiplicative.toAdd h₁
    have he := innerPeripheral_generators x
    rw [hn,h _ h₂,zpow_zero,zpow_zero,mul_one] at he
    exact he

end Poincare4D.ActualDesignDatum
