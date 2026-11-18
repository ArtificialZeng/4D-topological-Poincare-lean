import ActualLocalCylinder

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology unitInterval
namespace Poincare4D.B7PositiveRoot

open GlobalSelfPlumbing (Plane normalRadius portRadius LocalPatch)
open BlockSpineConstruction (localCoordinates localRim localBoundary_iff_rim)

abbrev Phase := sphere (0 : Plane) 1
abbrev TorusPhases := Phase × Phase
abbrev TorusCylinder := TorusPhases × I
abbrev RimPort := sphere (0 : Plane) portRadius × sphere (0 : Plane) normalRadius
abbrev SignedBoundary (b : Bool) := ↥(GlobalPlumbingBoundaryDefs.localBoundary b)

private theorem normal_pos : 0 < normalRadius := by norm_num [normalRadius]
private theorem radius_gap : 0 < portRadius - normalRadius := by
  norm_num [normalRadius, portRadius]

def firstRadius (t : I) : ℝ :=
  normalRadius + max 0 (1 - 2 * (t : ℝ)) * (portRadius - normalRadius)

def secondRadius (t : I) : ℝ :=
  normalRadius + max 0 (2 * (t : ℝ) - 1) * (portRadius - normalRadius)

def rimTime (p : KinkyPlumbing.Ambient) : ℝ :=
  (portRadius - ‖p.1‖ + ‖p.2‖ - normalRadius) / (2 * (portRadius - normalRadius))

theorem firstRadius_ge (t : I) : normalRadius ≤ firstRadius t :=
  le_add_of_nonneg_right (mul_nonneg (le_max_left _ _) radius_gap.le)

theorem secondRadius_ge (t : I) : normalRadius ≤ secondRadius t :=
  le_add_of_nonneg_right (mul_nonneg (le_max_left _ _) radius_gap.le)

private theorem radii_mem (t : I) :
    (firstRadius t ≤ portRadius ∧ secondRadius t = normalRadius) ∨
    (firstRadius t = normalRadius ∧ secondRadius t ≤ portRadius) := by
  have ht0 := t.2.1
  have ht1 := t.2.2
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · left
    unfold firstRadius secondRadius
    rw [max_eq_right (by linarith : 0 ≤ 1 - 2 * (t : ℝ)),
      max_eq_left (by linarith : 2 * (t : ℝ) - 1 ≤ 0), zero_mul, add_zero]
    refine ⟨?_, rfl⟩
    calc
      _ ≤ normalRadius + 1 * (portRadius - normalRadius) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) radius_gap.le)
      _ = portRadius := by ring
  · right
    unfold firstRadius secondRadius
    rw [max_eq_left (by linarith : 1 - 2 * (t : ℝ) ≤ 0),
      max_eq_right (by linarith : 0 ≤ 2 * (t : ℝ) - 1), zero_mul, add_zero]
    refine ⟨rfl, ?_⟩
    calc
      _ ≤ normalRadius + 1 * (portRadius - normalRadius) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) radius_gap.le)
      _ = portRadius := by ring

private theorem norm_scale {c : ℝ} (hc : 0 ≤ c) (z : Phase) : ‖c • (z : Plane)‖ = c := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mem_sphere_zero_iff_norm.mp z.2, mul_one]

def unitPhase (z : Plane) (hz : z ≠ 0) : Phase :=
  ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)])⟩

private theorem continuous_unitPhase {X : Type*} [TopologicalSpace X]
    {f : X → Plane} (hf : Continuous f) (h : ∀ x, f x ≠ 0) :
    Continuous (fun x => unitPhase (f x) (h x)) :=
  ((hf.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (h x))).smul hf).subtype_mk _

def rimFromCylinder (x : TorusCylinder) : ↥localRim :=
  ⟨(firstRadius x.2 • (x.1.1 : Plane), secondRadius x.2 • (x.1.2 : Plane)), by
    change normalRadius ≤ ‖firstRadius x.2 • (x.1.1 : Plane)‖ ∧
      normalRadius ≤ ‖secondRadius x.2 • (x.1.2 : Plane)‖ ∧ _
    rw [norm_scale (normal_pos.le.trans (firstRadius_ge _)),
      norm_scale (normal_pos.le.trans (secondRadius_ge _))]
    exact ⟨firstRadius_ge _, secondRadius_ge _, radii_mem _⟩⟩

private theorem rimTime_mem (p : ↥localRim) : rimTime p.val ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hz, hw, h⟩ := p.2
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    norm_num [rimTime, normalRadius, portRadius] at hz hw ha hb ⊢ <;> constructor <;> linarith

def rimToCylinder (p : ↥localRim) : TorusCylinder :=
  ((unitPhase p.val.1 (norm_pos_iff.mp (normal_pos.trans_le p.2.1)),
    unitPhase p.val.2 (norm_pos_iff.mp (normal_pos.trans_le p.2.2.1))),
    ⟨rimTime p.val, rimTime_mem p⟩)

theorem continuous_rimToCylinder : Continuous rimToCylinder := by
  have hz : Continuous (fun p : ↥localRim => p.val.1) := continuous_fst.comp continuous_subtype_val
  have hw : Continuous (fun p : ↥localRim => p.val.2) := continuous_snd.comp continuous_subtype_val
  exact ((continuous_unitPhase hz _).prodMk (continuous_unitPhase hw _)).prodMk
    (((((continuous_const.sub hz.norm).add hw.norm).sub continuous_const).div_const
      (2 * (portRadius - normalRadius))).subtype_mk _)

theorem rimFromCylinder_to (p : ↥localRim) : rimFromCylinder (rimToCylinder p) = p := by
  have hz : ‖p.val.1‖ ≠ 0 := (normal_pos.trans_le p.2.1).ne'
  have hw : ‖p.val.2‖ ≠ 0 := (normal_pos.trans_le p.2.2.1).ne'
  have ha : firstRadius (rimToCylinder p).2 = ‖p.val.1‖ := by
    obtain ⟨h₁, h₂, h⟩ := p.2
    change normalRadius + max 0 (1 - 2 * rimTime p.val) * (portRadius - normalRadius) = _
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [max_eq_right (by norm_num [rimTime, normalRadius, portRadius] at *; linarith)]
      norm_num [rimTime, normalRadius, portRadius] at *
      linarith
    · rw [max_eq_left (by norm_num [rimTime, normalRadius, portRadius] at *; linarith)]
      simp [hu]
  have hb : secondRadius (rimToCylinder p).2 = ‖p.val.2‖ := by
    obtain ⟨h₁, h₂, h⟩ := p.2
    change normalRadius + max 0 (2 * rimTime p.val - 1) * (portRadius - normalRadius) = _
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [max_eq_left (by norm_num [rimTime, normalRadius, portRadius] at *; linarith)]
      simp [hv]
    · rw [max_eq_right (by norm_num [rimTime, normalRadius, portRadius] at *; linarith)]
      norm_num [rimTime, normalRadius, portRadius] at *
      linarith
  apply Subtype.ext
  exact Prod.ext
    (show firstRadius (rimToCylinder p).2 • (‖p.val.1‖⁻¹ • p.val.1) = _ by
      rw [ha, smul_inv_smul₀ hz])
    (show secondRadius (rimToCylinder p).2 • (‖p.val.2‖⁻¹ • p.val.2) = _ by
      rw [hb, smul_inv_smul₀ hw])

theorem rimToCylinder_from (x : TorusCylinder) : rimToCylinder (rimFromCylinder x) = x := by
  have ha := normal_pos.trans_le (firstRadius_ge x.2)
  have hb := normal_pos.trans_le (secondRadius_ge x.2)
  refine Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) (Subtype.ext ?_)
  · change ‖firstRadius x.2 • (x.1.1 : Plane)‖⁻¹ • (firstRadius x.2 • (x.1.1 : Plane)) = _
    rw [norm_scale ha.le, inv_smul_smul₀ ha.ne']
  · change ‖secondRadius x.2 • (x.1.2 : Plane)‖⁻¹ • (secondRadius x.2 • (x.1.2 : Plane)) = _
    rw [norm_scale hb.le, inv_smul_smul₀ hb.ne']
  · change rimTime (rimFromCylinder x).val = (x.2 : ℝ)
    unfold rimTime
    change (portRadius - ‖firstRadius x.2 • (x.1.1 : Plane)‖ +
      ‖secondRadius x.2 • (x.1.2 : Plane)‖ - normalRadius) / (2 * (portRadius - normalRadius)) = _
    rw [norm_scale ha.le, norm_scale hb.le]
    unfold firstRadius secondRadius
    by_cases ht : (x.2 : ℝ) ≤ 1 / 2
    · rw [max_eq_right (by linarith : 0 ≤ 1 - 2 * (x.2 : ℝ)),
        max_eq_left (by linarith : 2 * (x.2 : ℝ) - 1 ≤ 0)]
      norm_num [normalRadius, portRadius]
      ring
    · rw [max_eq_left (by linarith : 1 - 2 * (x.2 : ℝ) ≤ 0),
        max_eq_right (by linarith : 0 ≤ 2 * (x.2 : ℝ) - 1)]
      norm_num [normalRadius, portRadius]
      ring

private theorem localRim_inCross (p : ↥localRim) : p.val ∈
    KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  rcases p.2.2.2 with h | h
  · exact Or.inl ⟨h.1, h.2.le⟩
  · exact Or.inr ⟨h.1.le, h.2⟩

private def localBoundaryToRim (b : Bool) (x : SignedBoundary b) : ↥localRim :=
  ⟨(localCoordinates b x.val).val, (localBoundary_iff_rim b x.val).mp x.2⟩

private def rimToLocalBoundary (b : Bool) (p : ↥localRim) : SignedBoundary b :=
  ⟨(localCoordinates b).symm ⟨p.val, localRim_inCross p⟩, by
    apply (localBoundary_iff_rim b _).mpr
    rw [Homeomorph.apply_symm_apply]
    exact p.2⟩

private def localBoundaryRimEquiv (b : Bool) : SignedBoundary b ≃ ↥localRim where
  toFun := localBoundaryToRim b
  invFun := rimToLocalBoundary b
  left_inv x := Subtype.ext ((localCoordinates b).symm_apply_apply x.val)
  right_inv x := Subtype.ext (congrArg (fun y : KinkyPlumbing.closedCrossSet normalRadius portRadius =>
    y.val) ((localCoordinates b).apply_symm_apply ⟨x.val, localRim_inCross x⟩))

private def rimCylinderEquiv : ↥localRim ≃ TorusCylinder :=
  ⟨rimToCylinder, rimFromCylinder, rimFromCylinder_to, rimToCylinder_from⟩

def signedLocalCylinder (b : Bool) : TorusCylinder ≃ₜ SignedBoundary b :=
  (Continuous.homeoOfEquivCompactToT2
    (f := (localBoundaryRimEquiv b).trans rimCylinderEquiv)
    (continuous_rimToCylinder.comp
      ((continuous_subtype_val.comp ((localCoordinates b).continuous.comp
        continuous_subtype_val)).subtype_mk _))).symm

theorem signedLocalCylinder_symm_coordinates (b : Bool) (p : SignedBoundary b) :
    (signedLocalCylinder b).symm p = rimToCylinder (localBoundaryToRim b p) := rfl

theorem signedLocalCylinder_coordinates (b : Bool) (x : TorusCylinder) :
    KinkyPlumbing.closedRealization b (by norm_num [normalRadius, portRadius])
      (signedLocalCylinder b x).val =
    (firstRadius x.2 • (x.1.1 : Plane), secondRadius x.2 • (x.1.2 : Plane)) :=
  congrArg (fun y : ↥localRim => y.val)
    ((localBoundaryRimEquiv b).apply_symm_apply (rimFromCylinder x))

def rimPortToTorus (p : RimPort) : GlobalSelfPlumbing.Torus :=
  (p.1, ⟨p.2.val, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp p.2.2).le⟩)

def firstPortPhase (p : RimPort) : Phase :=
  unitPhase p.1.val (norm_pos_iff.mp (by
    rw [mem_sphere_zero_iff_norm.mp p.1.2]
    norm_num [portRadius]))

def secondPortPhase (p : RimPort) : Phase :=
  unitPhase p.2.val (norm_pos_iff.mp ((mem_sphere_zero_iff_norm.mp p.2.2).symm ▸ normal_pos))

def twistPhase (b : Bool) (z : Phase) : Phase :=
  ⟨KinkyPlumbing.planeTwist b z.val, mem_sphere_zero_iff_norm.mpr (by
    rw [KinkyPlumbing.norm_planeTwist]
    exact mem_sphere_zero_iff_norm.mp z.2)⟩

/-- The actual false port is the first end. The true port is read in the
same coordinates after the original signed coordinate interchange. -/
def cylinderEnd (b : Bool) (e : Bool) (p : RimPort) : TorusCylinder :=
  if e then ((twistPhase b (secondPortPhase p), twistPhase b (firstPortPhase p)), 1)
  else ((firstPortPhase p, secondPortPhase p), 0)

theorem cylinderEnd_false (b : Bool) (p : RimPort) :
    (((cylinderEnd b false p).1.1 : Plane), ((cylinderEnd b false p).1.2 : Plane),
      (cylinderEnd b false p).2) =
      (portRadius⁻¹ • (p.1 : Plane), normalRadius⁻¹ • (p.2 : Plane), (0 : I)) := by
  simp [cylinderEnd, firstPortPhase, secondPortPhase, unitPhase, mem_sphere_zero_iff_norm.mp p.1.2,
    mem_sphere_zero_iff_norm.mp p.2.2]

theorem cylinderEnd_true (b : Bool) (p : RimPort) :
    ((((cylinderEnd b true p).1.1 : Plane), ((cylinderEnd b true p).1.2 : Plane)),
      (cylinderEnd b true p).2) =
      (KinkyPlumbing.signedSwap b (portRadius⁻¹ • (p.1 : Plane), normalRadius⁻¹ • (p.2 : Plane)), (1 : I)) := by
  simp [cylinderEnd, firstPortPhase, secondPortPhase, twistPhase, unitPhase,
    mem_sphere_zero_iff_norm.mp p.1.2, mem_sphere_zero_iff_norm.mp p.2.2]

theorem signedLocalCylinder_end (b e : Bool) (p : RimPort) :
    (signedLocalCylinder b (cylinderEnd b e p)).val =
      GlobalSelfPlumbing.localPorts b (e, rimPortToTorus p) := by
  apply (localCoordinates b).injective
  apply Subtype.ext
  change KinkyPlumbing.closedRealization b _ (signedLocalCylinder b (cylinderEnd b e p)).val =
    KinkyPlumbing.closedRealization b _ (GlobalSelfPlumbing.localPorts b (e, rimPortToTorus p))
  rw [signedLocalCylinder_coordinates]
  have hR : portRadius ≠ 0 := (normal_pos.trans (by norm_num [normalRadius, portRadius])).ne'
  have hr := normal_pos.ne'
  cases e
  · have h₁ : ((cylinderEnd b false p).1.1 : Plane) = portRadius⁻¹ • (p.1 : Plane) :=
      congrArg Prod.fst (cylinderEnd_false b p)
    have h₂ : ((cylinderEnd b false p).1.2 : Plane) = normalRadius⁻¹ • (p.2 : Plane) :=
      congrArg (fun q => q.2.1) (cylinderEnd_false b p)
    have ht : (cylinderEnd b false p).2 = 0 := congrArg (fun q => q.2.2) (cylinderEnd_false b p)
    rw [h₁, h₂, ht]
    have h0 : firstRadius 0 = portRadius ∧ secondRadius 0 = normalRadius := by
      change normalRadius + max 0 (1 - 2 * (0 : ℝ)) * (portRadius - normalRadius) = portRadius ∧
        normalRadius + max 0 (2 * (0 : ℝ) - 1) * (portRadius - normalRadius) = normalRadius
      norm_num [portRadius, normalRadius]
    rw [h0.1, h0.2, smul_inv_smul₀ hR, smul_inv_smul₀ hr]
    rfl
  · have h₁ : ((cylinderEnd b true p).1.1 : Plane) =
        KinkyPlumbing.planeTwist b (normalRadius⁻¹ • (p.2 : Plane)) :=
      congrArg (fun q => q.1.1) (cylinderEnd_true b p)
    have h₂ : ((cylinderEnd b true p).1.2 : Plane) =
        KinkyPlumbing.planeTwist b (portRadius⁻¹ • (p.1 : Plane)) :=
      congrArg (fun q => q.1.2) (cylinderEnd_true b p)
    have ht : (cylinderEnd b true p).2 = 1 := congrArg Prod.snd (cylinderEnd_true b p)
    rw [h₁, h₂, ht]
    have h1 : firstRadius 1 = normalRadius ∧ secondRadius 1 = portRadius := by
      change normalRadius + max 0 (1 - 2 * (1 : ℝ)) * (portRadius - normalRadius) = normalRadius ∧
        normalRadius + max 0 (2 * (1 : ℝ) - 1) * (portRadius - normalRadius) = portRadius
      norm_num [portRadius, normalRadius]
    rw [h1.1, h1.2]
    simp only [← map_smul, smul_inv_smul₀ hr, smul_inv_smul₀ hR]
    rfl

theorem continuous_rimPortToTorus : Continuous rimPortToTorus :=
  continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

def endTime (e : Bool) : I := if e then 1 else 0

theorem cylinderEnd_time (b e : Bool) (p : RimPort) :
    (cylinderEnd b e p).2 = endTime e := by cases e <;> rfl

private theorem port_pos : 0 < portRadius := by norm_num [portRadius]

private def scalePort (xy : TorusPhases) : RimPort :=
  (⟨portRadius • (xy.1 : Plane), mem_sphere_zero_iff_norm.mpr (norm_scale port_pos.le xy.1)⟩,
   ⟨normalRadius • (xy.2 : Plane), mem_sphere_zero_iff_norm.mpr (norm_scale normal_pos.le xy.2)⟩)

private theorem firstPortPhase_scale (xy : TorusPhases) : firstPortPhase (scalePort xy) = xy.1 := by
  apply Subtype.ext
  change ‖portRadius • (xy.1 : Plane)‖⁻¹ • (portRadius • (xy.1 : Plane)) = _
  rw [norm_scale port_pos.le, inv_smul_smul₀ port_pos.ne']

private theorem secondPortPhase_scale (xy : TorusPhases) : secondPortPhase (scalePort xy) = xy.2 := by
  apply Subtype.ext
  change ‖normalRadius • (xy.2 : Plane)‖⁻¹ • (normalRadius • (xy.2 : Plane)) = _
  rw [norm_scale normal_pos.le, inv_smul_smul₀ normal_pos.ne']

private theorem twistPhase_involutive (b : Bool) (z : Phase) :
    twistPhase b (twistPhase b z) = z :=
  Subtype.ext (KinkyPlumbing.planeTwist_involutive b z.val)

theorem range_cylinderEnd (b e : Bool) :
    range (cylinderEnd b e) = {x : TorusCylinder | x.2 = endTime e} := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact cylinderEnd_time b e p
  · rintro (ht : x.2 = endTime e)
    rcases x with ⟨xy,t⟩
    change t = endTime e at ht
    subst t
    cases e
    · refine ⟨scalePort xy, ?_⟩
      change ((firstPortPhase (scalePort xy), secondPortPhase (scalePort xy)), (0 : I)) = _
      rw [firstPortPhase_scale, secondPortPhase_scale]
      exact Prod.ext (Prod.ext rfl rfl) rfl
    · let uv : TorusPhases := (twistPhase b xy.2, twistPhase b xy.1)
      refine ⟨scalePort uv, ?_⟩
      change ((twistPhase b (secondPortPhase (scalePort uv)),
        twistPhase b (firstPortPhase (scalePort uv))), (1 : I)) = _
      rw [firstPortPhase_scale, secondPortPhase_scale]
      exact Prod.ext (Prod.ext (twistPhase_involutive b xy.1) (twistPhase_involutive b xy.2)) rfl

end Poincare4D.B7PositiveRoot
