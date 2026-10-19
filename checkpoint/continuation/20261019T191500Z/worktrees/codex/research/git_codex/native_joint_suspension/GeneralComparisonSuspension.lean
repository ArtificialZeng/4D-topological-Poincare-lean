import JointParameterDerivative
import CappedComparisonSuspension

/-! The actual compact native suspension for ANY joint smooth H equipped
with its already proved spatial normalized field on a compact strip.
No affine comparison formula, deep separation or assumed flow is used. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Manifold
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeJointSuspension

open ProperCobordism BoundaryCompatibleSeed NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)

/-- Retained actual cutoffs, field and rates on the ORIGINAL native W×R.
No relative deep-fixing or original upper-sublevel comparison is asserted. -/
structure GeneralComparisonSuspension
    (H : CappedCylinder (U : Set P) × ℝ → ℝ) (ε : ℝ) where
  positive : 0 < ε
  H_smooth : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H
  normalized : SpatialFamilyField U H {z | |H z| ≤ 2*ε ∧ z.2 ∈ Icc (0:ℝ) 1}
  χ : CappedCylinder (U : Set P) × ℝ → ℝ
  ρ : CappedCylinder (U : Set P) × ℝ → ℝ
  χ_smooth : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ χ
  ρ_smooth : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ ρ
  χ_bounds : ∀ z, χ z ∈ Icc 0 1
  ρ_bounds : ∀ z, ρ z ∈ Icc 0 1
  χ_compact : IsCompact (tsupport χ)
  ρ_compact : IsCompact (tsupport ρ)
  χ_one : ∀ z, |H z| ≤ 2*ε → z.2 ∈ Icc (0:ℝ) 1 → χ z = 1
  active : Set (CappedCylinder (U : Set P))
  active_eq : active = Prod.fst '' tsupport χ
  active_compact : IsCompact active
  ρ_one : ∀ z, z.1 ∈ active → z.2 ∈ Icc (-1:ℝ) 2 → ρ z = 1
  Z : (z : CappedCylinder (U : Set P) × ℝ) →
    TangentSpace (nativeModel.prod 𝓘(ℝ,ℝ)) z
  point_formula : ∀ z, Z z =
    (χ z • (parameterDerivative nativeModel H z • normalized.V z),ρ z*temporalCutoff z.2)
  smooth : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) (nativeModel.prod 𝓘(ℝ,ℝ)).tangent ∞
    (fun z => (⟨z,Z z⟩ : TangentBundle (nativeModel.prod 𝓘(ℝ,ℝ)) _))
  compact_support : IsCompact (tsupport Z)
  tangent_ends : ∀ z, z.1 ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P)) →
    (mfderiv nativeModel 𝓘(ℝ,ℝ) (height U) z.1 (Z z).1 : ℝ) = 0
  level_rate_zero : ∀ z, |H z| ≤ 2*ε → z.2 ∈ Icc (0:ℝ) 1 →
    (mfderiv (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) H z (Z z) : ℝ) = 0
  time_bounds : ∀ z, (Z z).2 ∈ Icc (0:ℝ) 1
  time_unit_active : ∀ z, z.1 ∈ active → z.2 ∈ Icc (0:ℝ) 1 → (Z z).2 = 1
  spatial_zero_outside : ∀ z, z.1 ∉ active → (Z z).1 = 0

/-- Construct all cutoffs and the genuine compact native suspension from
the actual spatial field, compact parameter strip and arbitrary smooth H.
The time derivative and its smoothness are proved by the CP1 producer. -/
theorem exists_general_comparison_suspension
    [SigmaCompactSpace (CappedCylinder (U : Set P))]
    (H : CappedCylinder (U : Set P) × ℝ → ℝ)
    (hH : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H)
    (ε : ℝ) (hε : 0 < ε)
    (hK : IsCompact {z : CappedCylinder (U : Set P) × ℝ |
      |H z| ≤ 2*ε ∧ z.2 ∈ Icc (0:ℝ) 1})
    (V : SpatialFamilyField U H {z | |H z| ≤ 2*ε ∧ z.2 ∈ Icc (0:ℝ) 1}) :
    Nonempty (GeneralComparisonSuspension U H ε) := by
  let W := CappedCylinder (U : Set P)
  let K : Set (W×ℝ) := {z | |H z| ≤ 2*ε ∧ z.2 ∈ Icc (0:ℝ) 1}
  obtain ⟨χ,hχsm,hχbounds,hχone,hχcompact,_⟩ := exists_native_compact_cutoff
    (nativeModel.prod 𝓘(ℝ,ℝ)) K univ hK isOpen_univ (subset_univ _)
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
    spatial_zero_outside := ?_ }⟩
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

end Poincare4D.NativeJointSuspension

#print axioms Poincare4D.NativeJointSuspension.exists_general_comparison_suspension
