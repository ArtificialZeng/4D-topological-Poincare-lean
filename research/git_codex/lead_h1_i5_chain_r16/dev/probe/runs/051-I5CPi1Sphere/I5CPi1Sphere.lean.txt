import I5CPi1DiskSubdiv
import DifferentialGeometry.Topology.VanKampen.Based
import DifferentialGeometry.Topology.FundamentalGroup.Sphere

/-!
# §10 H1 Improvement 5 (`I5C`) — Cocore 2-sphere simple connectivity & Van Kampen pushout injectivity

Proves:
* `cd2SphereHomeo`, `simplyConnectedSpace_cd2Sphere`: `sphere (0 : CD 2) 1` is simply connected.
* `puncturedBall_homotopyEquiv_sphere`: `ball (0 : E) 1 \ {0} ≃ₕ sphere (0 : E) 1`.
* `vanKampen_left_injective`: if `U₁ ∪ U₂ = univ` open with `U₂` and `U₁ ∩ U₂` simply connected
  and `U₁` path-connected, then `π₁(U₁) → π₁(C)` is injective (via `VanKampen.fundamentalGroup_isPushout`).
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric CategoryTheory
open scoped ContinuousMap
namespace Poincare4D.H1.Handle.I5C
open DifferentialGeometry.Topology

private def cd2LinearEquiv : CD 2 ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let fwd : CD 2 →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun q => (EuclideanSpace.equiv (Fin 3) ℝ).symm ![q.1.ofLp 0, q.1.ofLp 1, q.2]
      map_add' := fun a b => by ext i; fin_cases i <;> rfl
      map_smul' := fun c a => by ext i; fin_cases i <;> rfl }
  let inv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] CD 2 :=
    { toFun := fun w => ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![w.ofLp 0, w.ofLp 1], w.ofLp 2)
      map_add' := fun a b => by ext i; fin_cases i <;> rfl; rfl
      map_smul' := fun c a => by ext i; fin_cases i <;> rfl; rfl }
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := fwd
      invFun := inv
      left_inv := fun q => by ext i; fin_cases i <;> rfl; rfl
      right_inv := fun w => by ext i; fin_cases i <;> rfl }

def cd2SphereHomeo : sphere (0 : CD 2) 1 ≃ₜ SphereTwo := by
  let L := cd2LinearEquiv
  have hL_ne : ∀ x : sphere (0 : CD 2) 1, ‖L x.val‖ ≠ 0 := fun x h => by
    have hx0 : x.val = 0 := L.injective (by simpa [norm_eq_zero] using h)
    have h1 := mem_sphere_zero_iff_norm.mp x.property
    simp [hx0] at h1
  have hLi_ne : ∀ y : SphereTwo, ‖L.symm y.val‖ ≠ 0 := fun y h => by
    have hy0 : y.val = 0 := L.symm.injective (by simpa [norm_eq_zero] using h)
    have h1 := mem_sphere_zero_iff_norm.mp y.property
    simp [hy0] at h1
  refine
    { toFun := fun x => ⟨‖L x.val‖⁻¹ • L x.val, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (hL_ne x)])⟩
      invFun := fun y => ⟨‖L.symm y.val‖⁻¹ • L.symm y.val, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (hLi_ne y)])⟩
      left_inv := fun x => by
        apply Subtype.ext
        have hpos : 0 < ‖L x.val‖ := norm_pos_iff.mpr (fun h => hL_ne x (by simp [h]))
        have h1 : L.symm (‖L x.val‖⁻¹ • L x.val) = ‖L x.val‖⁻¹ • x.val := by
          rw [map_smul, L.symm_apply_apply]
        have h2 : ‖L.symm (‖L x.val‖⁻¹ • L x.val)‖ = ‖L x.val‖⁻¹ := by
          rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
            mem_sphere_zero_iff_norm.mp x.property, mul_one]
        change ‖L.symm (‖L x.val‖⁻¹ • L x.val)‖⁻¹ • L.symm (‖L x.val‖⁻¹ • L x.val) = x.val
        rw [h2, inv_inv, h1, smul_smul, mul_inv_cancel₀ (ne_of_gt hpos), one_smul]
      right_inv := fun y => by
        apply Subtype.ext
        have hpos : 0 < ‖L.symm y.val‖ := norm_pos_iff.mpr (fun h => hLi_ne y (by simp [h]))
        have h1 : L (‖L.symm y.val‖⁻¹ • L.symm y.val) = ‖L.symm y.val‖⁻¹ • y.val := by
          rw [map_smul, L.apply_symm_apply]
        have h2 : ‖L (‖L.symm y.val‖⁻¹ • L.symm y.val)‖ = ‖L.symm y.val‖⁻¹ := by
          rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
            mem_sphere_zero_iff_norm.mp y.property, mul_one]
        change ‖L (‖L.symm y.val‖⁻¹ • L.symm y.val)‖⁻¹ • L (‖L.symm y.val‖⁻¹ • L.symm y.val) = y.val
        rw [h2, inv_inv, h1, smul_smul, mul_inv_cancel₀ (ne_of_gt hpos), one_smul]
      continuous_toFun :=
        (((continuous_norm.comp (L.continuous.comp continuous_subtype_val)).inv₀ hL_ne).smul
          (L.continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun :=
        (((continuous_norm.comp (L.symm.continuous.comp continuous_subtype_val)).inv₀ hLi_ne).smul
          (L.symm.continuous.comp continuous_subtype_val)).subtype_mk _ }

instance simplyConnectedSpace_cd2Sphere : SimplyConnectedSpace (sphere (0 : CD 2) 1) :=
  letI : SimplyConnectedSpace SphereTwo := sphereTwoSimplyConnectedSpace
  cd2SphereHomeo.toHomotopyEquiv.simplyConnectedSpace

theorem puncturedBall_homotopyEquiv_sphere (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Nonempty ((ball (0 : E) 1 \ {0} : Set E) ≃ₕ sphere (0 : E) 1) := by
  let toF : C((ball (0 : E) 1 \ {0} : Set E), sphere (0 : E) 1) :=
    ⟨fun x => ⟨‖x.val‖⁻¹ • x.val, mem_sphere_zero_iff_norm.mpr (by
        have hne : ‖x.val‖ ≠ 0 := norm_ne_zero_iff.mpr x.property.2
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hne])⟩,
      (((continuous_norm.comp continuous_subtype_val).inv₀ (fun x => norm_ne_zero_iff.mpr x.property.2)).smul
        continuous_subtype_val).subtype_mk _⟩
  let invF : C(sphere (0 : E) 1, (ball (0 : E) 1 \ {0} : Set E)) :=
    ⟨fun u => ⟨(1 / 2 : ℝ) • u.val, by
        refine ⟨mem_ball_zero_iff.mpr ?_, fun h0 => ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp u.property]; norm_num
        · have h1 := mem_sphere_zero_iff_norm.mp u.property
          have hu0 : u.val = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
          simp [hu0] at h1⟩,
      continuous_induced_rng.mpr (continuous_const.smul continuous_subtype_val)⟩
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := ⟨{
      toFun := fun p => ⟨((1 - (p.1 : ℝ)) * ((1 / 2 : ℝ) * ‖p.2.val‖⁻¹) + (p.1 : ℝ)) • p.2.val, by
        have hpos : 0 < ‖p.2.val‖ := norm_pos_iff.mpr p.2.property.2
        have hlt : ‖p.2.val‖ < 1 := mem_ball_zero_iff.mp p.2.property.1
        have ht0 := p.1.property.1; have ht1 := p.1.property.2
        have hc_pos : 0 < (1 - (p.1 : ℝ)) * ((1 / 2 : ℝ) * ‖p.2.val‖⁻¹) + (p.1 : ℝ) := by
          rcases eq_or_lt_of_le ht0 with h0 | h0
          · rw [← h0]; positivity
          · have : 0 ≤ (1 - (p.1 : ℝ)) * ((1 / 2 : ℝ) * ‖p.2.val‖⁻¹) := by positivity
            linarith
        have hnorm : ‖((1 - (p.1 : ℝ)) * ((1 / 2 : ℝ) * ‖p.2.val‖⁻¹) + (p.1 : ℝ)) • p.2.val‖ =
            (1 - (p.1 : ℝ)) * (1 / 2 : ℝ) + (p.1 : ℝ) * ‖p.2.val‖ := by
          rw [norm_smul, Real.norm_of_nonneg hc_pos.le, add_mul, mul_assoc, mul_assoc,
            inv_mul_cancel₀ (ne_of_gt hpos), mul_one]
        refine ⟨mem_ball_zero_iff.mpr (by rw [hnorm]; nlinarith), fun h0 => ?_⟩
        rw [h0, norm_zero] at hnorm; nlinarith⟩
      continuous_toFun :=
        continuous_induced_rng.mpr ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (continuous_const.mul ((continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).inv₀
              (fun p => norm_ne_zero_iff.mpr p.2.property.2)))).add
          (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp continuous_snd))
      map_zero_left := fun x => Subtype.ext (by simp [toF, invF, smul_smul])
      map_one_left := fun x => Subtype.ext (by simp) }⟩
    right_inv := by
      have hEq : toF.comp invF = ContinuousMap.id _ := by
        ext u
        change (‖(1 / 2 : ℝ) • u.val‖⁻¹ • ((1 / 2 : ℝ) • u.val)) = u.val
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp u.property,
          mul_one, smul_smul]; norm_num
      rw [hEq] }⟩

theorem vanKampen_left_injective {C : Type*} [TopologicalSpace C]
    (U₁ U₂ : Set C) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : U₁ ∪ U₂ = univ)
    (c₀ : C) (hc₀ : c₀ ∈ U₁ ∩ U₂)
    [PathConnectedSpace U₁] [SimplyConnectedSpace U₂] [SimplyConnectedSpace (↑(U₁ ∩ U₂))] :
    Injective (VanKampen.fundamentalGroupLeftToAmbient U₁ c₀ hc₀.1).hom := by
  have hsq := VanKampen.fundamentalGroup_isPushout U₁ U₂ hU₁ hU₂ hcov c₀ hc₀
  let G₁ := FundamentalGroup U₁ (VanKampen.leftBasepoint U₁ c₀ hc₀.1)
  have hcomm : VanKampen.fundamentalGroupInterToLeft U₁ U₂ c₀ hc₀ ≫ 𝟙 (GrpCat.of G₁) =
      VanKampen.fundamentalGroupInterToRight U₁ U₂ c₀ hc₀ ≫
        GrpCat.ofHom (1 : FundamentalGroup U₂ (VanKampen.rightBasepoint U₂ c₀ hc₀.2) →* G₁) := by
    apply GrpCat.ext
    intro w
    have hw : w = 1 := Subsingleton.elim w 1
    subst hw; simp
  let r := hsq.desc (𝟙 (GrpCat.of G₁)) (GrpCat.ofHom 1) hcomm
  have hli : VanKampen.fundamentalGroupLeftToAmbient U₁ c₀ hc₀.1 ≫ r = 𝟙 (GrpCat.of G₁) :=
    hsq.inl_desc (𝟙 (GrpCat.of G₁)) (GrpCat.ofHom 1) hcomm
  intro a b hab
  have hcongr : r.hom ((VanKampen.fundamentalGroupLeftToAmbient U₁ c₀ hc₀.1).hom a) = a :=
    congrArg (fun k => k.hom a) hli
  have hcongr' : r.hom ((VanKampen.fundamentalGroupLeftToAmbient U₁ c₀ hc₀.1).hom b) = b :=
    congrArg (fun k => k.hom b) hli
  rw [← hcongr, ← hcongr', hab]

end Poincare4D.H1.Handle.I5C
