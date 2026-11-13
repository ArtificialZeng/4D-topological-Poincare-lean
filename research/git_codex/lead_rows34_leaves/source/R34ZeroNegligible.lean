import R34LowSpinePi1
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.Thm51Rows34
open PlacementContractR3
open GlobalSelfPlumbing (normalRadius)
open Reembedding44.ZeroKinkCoreComplement (BaseDisk NormalDisk)
namespace ZeroNegligibility

theorem radius_pos : (0 : ℝ) < normalRadius := by norm_num [normalRadius]

theorem mem_image_iff (m n : ℕ) (x : Stage zeroTree m) :
    x ∈ range (zeroInternal m n).into ↔ ‖((coords m x).2 : ℂ)‖ ≤ scale (coords m x).1 * normalRadius := by
  constructor
  · rintro ⟨y,rfl⟩
    simpa only [zeroInternal,zeroInto_coords] using shrink_norm (coords n y)
  · intro hx
    let p := coords m x
    have hs := (scale_bounds p.1).1
    let q : BaseDisk × NormalDisk := (p.1,⟨(scale p.1)⁻¹ • (p.2 : ℂ),by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
      change (scale p.1)⁻¹ * ‖(p.2 : ℂ)‖ ≤ normalRadius
      exact (inv_mul_le_iff₀ hs).mpr hx⟩)
    refine ⟨(coords n).symm q,(coords m).injective ?_⟩
    change coords m (zeroInto m n ((coords n).symm q)) = p
    rw [zeroInto_coords,Homeomorph.apply_symm_apply]
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change scale p.1 • ((scale p.1)⁻¹ • (p.2 : ℂ)) = _
    simp [hs.ne']

abbrev Core := {p : BaseDisk × NormalDisk // (p.2 : ℂ) ≠ 0}
abbrev Outer := {p : BaseDisk × NormalDisk // scale p.1 * normalRadius < ‖(p.2 : ℂ)‖}

def coreCoordinates (m : ℕ) (D : Spines zeroTree m) : SpineComplement D 0 ≃ₜ Core :=
  (coords m).subtype (fun x => not_congr (lowerSpine_zero_coords m D x))

def outerCoordinates (m n : ℕ) : (zeroInternal m n).Outside ≃ₜ Outer :=
  (coords m).subtype (fun x => by
    change x ∉ range (zeroInternal m n).into ↔ _
    rw [mem_image_iff,not_le])

theorem outer_nonzero (p : Outer) : (p.val.2 : ℂ) ≠ 0 := by
  intro h
  have hp := p.property
  rw [h,norm_zero] at hp
  exact (not_lt_of_ge (mul_nonneg (scale_bounds p.val.1).1.le radius_pos.le)) hp

def inclusion : C(Outer,Core) :=
  ⟨fun p => ⟨p.val,outer_nonzero p⟩,continuous_subtype_val.subtype_mk _⟩

/-- The base moves inward while the normal coordinate moves outward. -/
def radialCoeff (t : unitInterval) (p : Core) : ℝ :=
  1 - (t : ℝ) + (t : ℝ) * (normalRadius / ‖(p.val.2 : ℂ)‖)

theorem radialCoeff_pos (t : unitInterval) (p : Core) : 0 < radialCoeff t p := by
  have hw := norm_pos_iff.mpr p.property
  have hr := radius_pos
  have ht := t.property
  have hd := div_pos hr hw
  unfold radialCoeff
  by_cases h : (t : ℝ) = 0
  · simp [h]
  · have : 0 < (t : ℝ) := lt_of_le_of_ne ht.1 (Ne.symm h)
    nlinarith [ht.2]

theorem radial_norm (t : unitInterval) (p : Core) :
    ‖radialCoeff t p • (p.val.2 : ℂ)‖ = (1-(t : ℝ)) * ‖(p.val.2 : ℂ)‖ + (t : ℝ) * normalRadius := by
  rw [norm_smul,Real.norm_of_nonneg (radialCoeff_pos t p).le]
  unfold radialCoeff
  field_simp [norm_ne_zero_iff.mpr p.property]

def radial (t : unitInterval) (p : Core) : Core :=
  ⟨(⟨(1-(t : ℝ)) • (p.val.1 : ℂ),by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t.property.2)]
      have hb := mem_closedBall_zero_iff.mp p.val.1.property
      nlinarith [norm_nonneg (p.val.1 : ℂ),t.property.1]⟩,
    ⟨radialCoeff t p • (p.val.2 : ℂ),by
      rw [mem_closedBall_zero_iff,radial_norm]
      have hb := mem_closedBall_zero_iff.mp p.val.2.property
      nlinarith [t.property.1,t.property.2]⟩),
    smul_ne_zero (radialCoeff_pos t p).ne' p.property⟩

theorem radial_outer (t : unitInterval) (p : Outer) :
    scale (radial t (inclusion p)).val.1 * normalRadius < ‖((radial t (inclusion p)).val.2 : ℂ)‖ := by
  have hscale : scale (radial t (inclusion p)).val.1 ≤ scale p.val.1 := by
    unfold scale
    change (1 + ‖(1-(t : ℝ)) • (p.val.1 : ℂ)‖ / _) / 2 ≤ _
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t.property.2)]
    have hr := FiniteKinkPorts.outerRadius_pos 0
    have hnorm : (1-(t : ℝ)) * ‖(p.val.1 : ℂ)‖ ≤ ‖(p.val.1 : ℂ)‖ := by
      nlinarith [t.property.1,norm_nonneg (p.val.1 : ℂ)]
    have := (div_le_div_iff_of_pos_right hr).mpr hnorm
    linarith
  have hw := mem_closedBall_zero_iff.mp p.val.2.property
  change scale (radial t (inclusion p)).val.1 * normalRadius < ‖radialCoeff t (inclusion p) • (p.val.2 : ℂ)‖
  have hrnorm : ‖radialCoeff t (inclusion p) • (p.val.2 : ℂ)‖ =
      (1-(t : ℝ)) * ‖(p.val.2 : ℂ)‖ + (t : ℝ) * normalRadius := radial_norm t (inclusion p)
  rw [hrnorm]
  have hmul := mul_le_mul_of_nonneg_right hscale radius_pos.le
  have hp := p.property
  nlinarith [t.property.1]

theorem continuous_radial : Continuous (fun p : unitInterval × Core => radial p.1 p.2) := by
  have hc : Continuous (fun p : unitInterval × Core => radialCoeff p.1 p.2) := by
    unfold radialCoeff
    fun_prop (disch := intro p; exact norm_ne_zero_iff.mpr p.2.property)
  apply Continuous.subtype_mk
  apply Continuous.prodMk <;> apply Continuous.subtype_mk
  · fun_prop
  · exact hc.smul (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))

theorem radial_zero (p : Core) : radial 0 p = p := by
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext <;> simp [radial,radialCoeff]

theorem radial_one_outer (p : Core) : scale (radial 1 p).val.1 * normalRadius < ‖((radial 1 p).val.2 : ℂ)‖ := by
  change scale (radial 1 p).val.1 * normalRadius < ‖radialCoeff 1 p • (p.val.2 : ℂ)‖
  rw [radial_norm]
  have hs : scale (radial 1 p).val.1 = 1/2 := by simp [scale,radial]
  rw [hs]
  norm_num [normalRadius]


def retract : C(Core,Outer) :=
  ⟨fun p => ⟨(radial 1 p).val,radial_one_outer p⟩,
    (continuous_subtype_val.comp (continuous_radial.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩

def coreHomotopy : (ContinuousMap.id Core).Homotopy (inclusion.comp retract) where
  toFun p := radial p.1 p.2
  continuous_toFun := continuous_radial
  map_zero_left := radial_zero
  map_one_left := fun _ => rfl

def outerHomotopy : (ContinuousMap.id Outer).Homotopy (retract.comp inclusion) where
  toFun p := ⟨(radial p.1 (inclusion p.2)).val,radial_outer p.1 p.2⟩
  continuous_toFun := (continuous_subtype_val.comp
    (continuous_radial.comp (continuous_fst.prodMk (inclusion.continuous.comp continuous_snd)))).subtype_mk _
  map_zero_left := fun p => Subtype.ext (congrArg (fun q : Core => q.val) (radial_zero (inclusion p)))
  map_one_left := fun _ => rfl

def homotopyEquiv : Outer ≃ₕ Core where
  toFun := inclusion
  invFun := retract
  left_inv := ⟨outerHomotopy.symm⟩
  right_inv := ⟨coreHomotopy.symm⟩

def coreProduct : Core ≃ₜ BaseDisk × FramingInvariant.PuncturedDisk normalRadius where
  toFun p := (p.val.1,⟨p.val.2,p.property⟩)
  invFun p := ⟨(p.1,p.2.val),p.2.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem core_pathConnected : PathConnectedSpace Core := by
  let e := coreProduct.trans ((Homeomorph.refl BaseDisk).prodCongr (FramingInvariant.polarCoordinates normalRadius))
  have : PathConnectedSpace BaseDisk := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius 0)).isPathConnected
      ⟨0,by simp [(FiniteKinkPorts.outerRadius_pos 0).le]⟩)
  have : PathConnectedSpace (Ioc (0 : ℝ) normalRadius) := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Ioc (0 : ℝ) normalRadius).isPathConnected ⟨normalRadius,radius_pos,le_rfl⟩)
  exact e.symm.pathConnectedSpace

theorem outer_pathConnected : PathConnectedSpace Outer := by
  have := core_pathConnected
  refine ⟨⟨retract (Classical.choice (inferInstance : Nonempty Core))⟩,fun x y => ?_⟩
  have hxy : Joined (retract (inclusion x)) (retract (inclusion y)) :=
    (PathConnectedSpace.joined (inclusion x) (inclusion y)).map retract.continuous
  exact (show Joined x (retract (inclusion x)) from ⟨outerHomotopy.evalAt x⟩).trans
    (hxy.trans (show Joined y (retract (inclusion y)) from ⟨outerHomotopy.evalAt y⟩).symm)

theorem pi1_bijective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (x : X) : Function.Bijective (FundamentalGroup.map e.toFun x) := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  have h : Function.Bijective (E.functor.map (X := FundamentalGroupoid.mk x) (Y := FundamentalGroupoid.mk x)) :=
    ⟨E.functor.map_injective,E.functor.map_surjective⟩
  exact CategoryTheory.End.homEquiv.symm.bijective.comp (h.comp CategoryTheory.End.homEquiv.bijective)
end ZeroNegligibility

/-- The zero internal tower is negligible for every spine presentation on the zero tree. -/
theorem zeroInternal_negligible (m n : ℕ) (D : Spines zeroTree m) :
    (zeroInternal m n).Negligible D := by
  have h : lowerSpine D 0 ⊆ range (zeroInternal m n).into := by
    intro x hx
    apply (ZeroNegligibility.mem_image_iff m n x).mpr
    rw [(lowerSpine_zero_coords m D x).mp hx,norm_zero]
    exact mul_nonneg (scale_bounds _).1.le ZeroNegligibility.radius_pos.le
  have := ZeroNegligibility.outer_pathConnected
  refine ⟨h,(ZeroNegligibility.outerCoordinates m n).symm.pathConnectedSpace,fun x => ?_⟩
  let e := (ZeroNegligibility.outerCoordinates m n).toHomotopyEquiv.trans
    (ZeroNegligibility.homotopyEquiv.trans (ZeroNegligibility.coreCoordinates m D).symm.toHomotopyEquiv)
  have he : e.toFun = (zeroInternal m n).outsideInclusion D h := by
    apply ContinuousMap.ext
    intro p
    apply Subtype.ext
    exact (coords m).symm_apply_apply p.val
  rw [← he]
  exact ZeroNegligibility.pi1_bijective e x
end Poincare4D.Thm51Rows34
