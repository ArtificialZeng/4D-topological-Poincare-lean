import GeneralSuspensionCompleteness

/-! The actual compact native suspension for ANY joint smooth H equipped
with its already proved spatial normalized field on a compact strip.
No affine comparison formula, deep separation or assumed flow is used. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Manifold
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualJointDeepTransport
open NativeJointSuspension

open ProperCobordism BoundaryCompatibleSeed NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)

/-! The original suspension construction, with the actual compact cutoff
chosen in a proved admissible open neighborhood. The support conclusion is
retained explicitly so the original deep sublevel can later be fixed. -/

theorem exists_general_comparison_suspension_in_open
    [SigmaCompactSpace (CappedCylinder (U : Set P))]
    (H : CappedCylinder (U : Set P) × ℝ → ℝ)
    (hH : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H)
    (ε : ℝ) (hε : 0 < ε)
    (hK : IsCompact {z : CappedCylinder (U : Set P) × ℝ |
      |H z| ≤ 2*ε ∧ z.2 ∈ Icc (0:ℝ) 1})
    (V : SpatialFamilyField U H {z | |H z| ≤ 2*ε ∧ z.2 ∈ Icc (0:ℝ) 1}) :
    ∀ (O : Set (CappedCylinder (U : Set P) × ℝ)), IsOpen O →
      {z | |H z| ≤ 2*ε ∧ z.2 ∈ Icc (0:ℝ) 1} ⊆ O →
      ∃ S : GeneralComparisonSuspension U H ε, tsupport S.χ ⊆ O := by
  intro O hO hKO
  let W := CappedCylinder (U : Set P)
  let K : Set (W×ℝ) := {z | |H z| ≤ 2*ε ∧ z.2 ∈ Icc (0:ℝ) 1}
  obtain ⟨χ,hχsm,hχbounds,hχone,hχcompact,hχsub⟩ := exists_native_compact_cutoff
    (nativeModel.prod 𝓘(ℝ,ℝ)) K O hK hO hKO
  let A : Set W := Prod.fst '' tsupport χ
  have hAc : IsCompact A := hχcompact.image continuous_fst
  obtain ⟨ρ,hρsm,hρbounds,hρone,hρcompact,_⟩ := exists_native_compact_cutoff
    (nativeModel.prod 𝓘(ℝ,ℝ)) (A ×ˢ Icc (-1:ℝ) 2) univ
    (hAc.prod isCompact_Icc) isOpen_univ (subset_univ _)
  let dt : W×ℝ → ℝ := parameterDerivative nativeModel H
  have hdt : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ dt :=
    parameterDerivative_smooth nativeModel H hH
  let Z : (z:W×ℝ) → TangentSpace (nativeModel.prod 𝓘(ℝ,ℝ)) z :=
    fun z => (χ z • (dt z • V.V z),ρ z*temporalCutoff z.2)
  have hZsm : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) (nativeModel.prod 𝓘(ℝ,ℝ)).tangent ∞
      (fun z => (⟨z,Z z⟩ : TangentBundle (nativeModel.prod 𝓘(ℝ,ℝ)) (W×ℝ))) := by
    simpa only [mul_smul] using suspension_field_smooth nativeModel V.V V.lift_smooth
      (fun z => χ z*dt z) (fun z => ρ z*temporalCutoff z.2) (hχsm.mul hdt)
      (hρsm.mul (temporalCutoff_smooth.comp (contMDiff_snd (M:=W))))
  have hχout : ∀ z:W×ℝ, z.1 ∉ A → χ z = 0 := by
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hz ⟨z,h,rfl⟩
  have hKA : ∀ z∈K, z.1 ∈ A := by
    intro z hz
    refine ⟨z,subset_closure ?_,rfl⟩
    change χ z ≠ 0
    rw [hχone z hz]
    exact one_ne_zero
  have hρunit : ∀ z:W×ℝ, z.1 ∈ A → z.2 ∈ Icc (0:ℝ) 1 →
      ρ z*temporalCutoff z.2 = 1 := by
    intro z hz hs
    rw [hρone z ⟨hz,⟨by linarith [hs.1],by linarith [hs.2]⟩⟩,
      temporalCutoff_one hs,one_mul]
  refine ⟨{
    positive := hε
    H_smooth := hH
    normalized := V
    χ := χ
    ρ := ρ
    χ_smooth := hχsm
    ρ_smooth := hρsm
    χ_bounds := hχbounds
    ρ_bounds := hρbounds
    χ_compact := hχcompact
    ρ_compact := hρcompact
    χ_one := fun z hz hs => hχone z ⟨hz,hs⟩
    active := A
    active_eq := rfl
    active_compact := hAc
    ρ_one := fun z hz hs => hρone z ⟨hz,hs⟩
    Z := Z
    point_formula := fun _ => rfl
    smooth := hZsm
    compact_support := suspension_support_compact V.V dt χ ρ hχcompact hρcompact
    tangent_ends := ?_
    level_rate_zero := ?_
    time_bounds := ?_
    time_unit_active := hρunit
    spatial_zero_outside := ?_ },hχsub⟩
  · intro z hz
    change (mfderiv nativeModel 𝓘(ℝ,ℝ) (height U) z.1 (χ z • (dt z • V.V z)) : ℝ) = 0
    rw [map_smul,map_smul,V.tangent_ends z hz,smul_zero,smul_zero]
  · intro z hz hs
    have hkz : z∈K := ⟨hz,hs⟩
    have hr : NormedSpace.fromTangentSpace (H z)
        (mfderiv nativeModel 𝓘(ℝ,ℝ) (fun x => H (x,z.2)) z.1 (dt z • V.V z)) = -dt z := by
      rw [map_smul,map_smul]
      have hn : NormedSpace.fromTangentSpace (H z)
          (mfderiv nativeModel 𝓘(ℝ,ℝ) (fun x => H (x,z.2)) z.1 (V.V z)) = -1 := V.rate z hkz
      rw [hn,smul_eq_mul,mul_neg_one]
    change (mfderiv (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) H z
      (χ z • (dt z • V.V z),ρ z*temporalCutoff z.2) : ℝ) = 0
    rw [hχone z hkz,one_smul,hρunit z (hKA z hkz) hs]
    exact (joint_rate nativeModel H hH z (dt z)
      (parameterDerivative_hasDerivAt nativeModel H hH z) (dt z • V.V z) 1).trans
      (by rw [hr,one_mul,neg_add_cancel]; rfl)
  · intro z
    exact ⟨mul_nonneg (hρbounds z).1 (temporalCutoff_bounds z.2).1,
      (mul_le_of_le_one_left (temporalCutoff_bounds z.2).1 (hρbounds z).2).trans
        (temporalCutoff_bounds z.2).2⟩
  · intro z hz
    change χ z • (dt z • V.V z) = 0
    rw [hχout z hz,zero_smul]

end Poincare4D.ActualJointDeepTransport
