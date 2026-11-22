import WhiteheadBoundaryGeometry

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualDesignDatum
open Set Metric Topology
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)
open ActualDesignOpenCharts (toPair)
open ActualBoundaryPsi (continuous_signedTubeParam₀)

def prototypeInnerChartSource (b : Bool) : Set PrototypeAmbient :=
  {a | a ∈ (prototypeOpenChart b).source ∧ ‖(prototypeOpenChart b a).2‖ < 2 ∧ 2 ≤ ‖a.2‖}

def prototypeInnerChartTarget (b : Bool) : Set (prototypeExterior b) :=
  {x | toPair x.val ∈ (prototypeOpenChart b).target ∧ ‖(x.val.2 : ℂ)‖ < 2}

theorem prototypeInnerChartTarget_open (b : Bool) : IsOpen (prototypeInnerChartTarget b) :=
  ((prototypeOpenChart b).open_target.preimage
    (continuous_toPair_parameter.comp continuous_subtype_val)).inter
    (isOpen_lt (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).norm
      continuous_const)

theorem prototypeInnerFace_subset_chartTarget (b : Bool) :
    prototypeInnerFace b ⊆ prototypeInnerChartTarget b := by
  rintro x ⟨p, hp⟩
  change toPair x.val ∈ (prototypeOpenChart b).target ∧ ‖(x.val.2 : ℂ)‖ < 2
  rw [← hp, ← prototypeOpenChart_read]
  exact ⟨(prototypeOpenChart b).map_source (prototypeOpenChart_source b p), by
    linarith [signedTube_parent_radius_bound b p]⟩

/-- The original open chart identifies an open neighborhood of the inner
boundary in the literal exterior with its exterior-side radial half. -/
def prototypeInnerChart (b : Bool) :
    prototypeInnerChartSource b ≃ₜ prototypeInnerChartTarget b := by
  let e := prototypeOpenChart b
  let p : prototypeInnerChartSource b → Parameters := fun a =>
    ((e a.val).1, ⟨(e a.val).2, mem_closedBall_zero_iff.mpr a.property.2.1.le⟩)
  have hp : Continuous p := by
    have h := e.continuousOn.comp_continuous continuous_subtype_val
      (fun a : prototypeInnerChartSource b => a.property.1)
    exact (continuous_fst.comp h).prodMk ((continuous_snd.comp h).subtype_mk _)
  have hpExterior (a : prototypeInnerChartSource b) : p a ∈ prototypeExterior b :=
    (prototypeExterior_chart_iff b a.val (p a) a.property.1 rfl).mpr a.property.2.2
  let f : prototypeInnerChartSource b → prototypeInnerChartTarget b := fun a =>
    ⟨⟨p a, hpExterior a⟩, e.map_source a.property.1, a.property.2.1⟩
  let q : prototypeInnerChartTarget b → PrototypeAmbient := fun x => e.symm (toPair x.val.val)
  have hq (x : prototypeInnerChartTarget b) : e (q x) = toPair x.val.val :=
    e.right_inv x.property.1
  have hqmem (x : prototypeInnerChartTarget b) : q x ∈ prototypeInnerChartSource b := by
    have hs := e.map_target x.property.1
    exact ⟨hs, by rw [hq]; exact x.property.2,
      (prototypeExterior_chart_iff b (q x) x.val.val hs (hq x)).mp x.val.property⟩
  refine
    { toFun := f
      invFun := fun x => ⟨q x, hqmem x⟩
      left_inv := fun a => Subtype.ext (e.left_inv a.property.1)
      right_inv := fun x => Subtype.ext (Subtype.ext (injective_toPair_parameter (hq x)))
      continuous_toFun := (hp.subtype_mk _).subtype_mk _
      continuous_invFun := ?_ }
  exact (e.symm.continuousOn.comp_continuous
    (continuous_toPair_parameter.comp (continuous_subtype_val.comp continuous_subtype_val))
    fun x => x.property.1).subtype_mk _

theorem prototypeInnerChart_boundary (b : Bool) (a : prototypeInnerChartSource b) :
    (prototypeInnerChart b a).val ∈ prototypeBoundaryFaces b ↔ ‖a.val.2‖ = 2 := by
  have hx := (prototypeInnerChart b a).property.2
  have he : prototypeOpenChart b a.val = toPair (prototypeInnerChart b a).val.val := rfl
  have hn : (prototypeInnerChart b a).val ∉ prototypeOuterFace b :=
    fun h => hx.ne (show ‖((prototypeInnerChart b a).val.val.2 : ℂ)‖ = 2 from h)
  change (_ ∈ prototypeOuterFace b ∨ _ ∈ prototypeInnerFace b) ↔ _
  rw [or_iff_right hn]
  exact prototypeInnerFace_chart_iff b a.val _ a.property.1 he

/-- The open parent collar has actual radius in (1, 2], so misses the
entire closed child for either sign. -/
def prototypeOuterCollar (b : Bool) :
    (OuterPhases × Ioc (1 : ℝ) 2) ≃ₜ {x : prototypeExterior b | 1 < ‖(x.val.2 : ℂ)‖} := by
  let normCoord : OuterPhases × Ioc (1 : ℝ) 2 → ℂ := fun z =>
    ((z.2.val / 2) : ℝ) • (originalMeridianNormal z.1.2 : ℂ)
  have hnorm (z : OuterPhases × Ioc (1 : ℝ) 2) : ‖normCoord z‖ = z.2.val := by
    have hp : 0 ≤ z.2.val / 2 := by have h := z.2.property.1; linarith
    change ‖(z.2.val / 2 : ℝ) • (originalMeridianNormal z.1.2 : ℂ)‖ = z.2.val
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp,
      mem_sphere_zero_iff_norm.mp (originalMeridianNormal z.1.2).property]
    ring
  let p : OuterPhases × Ioc (1 : ℝ) 2 → Parameters := fun z =>
    (z.1.1, ⟨normCoord z, mem_closedBall_zero_iff.mpr ((hnorm z).trans_le z.2.property.2)⟩)
  have hp (z : OuterPhases × Ioc (1 : ℝ) 2) : 1 < ‖((p z).2 : ℂ)‖ :=
    (hnorm z).symm ▸ z.2.property.1
  let f : OuterPhases × Ioc (1 : ℝ) 2 → {x : prototypeExterior b | 1 < ‖(x.val.2 : ℂ)‖} :=
    fun z => ⟨⟨p z, prototypeOuterBand_mem_exterior b (p z) (hp z)⟩, hp z⟩
  let R (x : {x : prototypeExterior b | 1 < ‖(x.val.2 : ℂ)‖}) : ℝ := ‖(x.val.val.2 : ℂ)‖
  have hR (x : {x : prototypeExterior b | 1 < ‖(x.val.2 : ℂ)‖}) : 0 < R x :=
    (by norm_num : (0 : ℝ) < 1).trans x.property
  let w (x : {x : prototypeExterior b | 1 < ‖(x.val.2 : ℂ)‖}) : LongitudeNormal :=
    ⟨(2 / R x) • (x.val.val.2 : ℂ), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) (hR x))]
      change 2 / R x * R x = _
      exact div_mul_cancel₀ _ (hR x).ne')⟩
  let g : {x : prototypeExterior b | 1 < ‖(x.val.2 : ℂ)‖} → OuterPhases × Ioc (1 : ℝ) 2 :=
    fun x => ((x.val.val.1, originalMeridianNormalHomeomorph.symm (w x)),
      ⟨R x, x.property, mem_closedBall_zero_iff.mp x.val.val.2.property⟩)
  have hRf : ∀ z, R (f z) = z.2.val := hnorm
  have hw (x : {x : prototypeExterior b | 1 < ‖(x.val.2 : ℂ)‖}) :
      (originalMeridianNormal (g x).1.2 : ℂ) = (2 / R x) • (x.val.val.2 : ℂ) :=
    congrArg (Subtype.val : LongitudeNormal → ℂ) (originalMeridianNormalHomeomorph.apply_symm_apply (w x))
  have hfg (x : {x : prototypeExterior b | 1 < ‖(x.val.2 : ℂ)‖}) : f (g x) = x := by
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext rfl (Subtype.ext ?_)
    change (R x / 2) • (originalMeridianNormal (g x).1.2 : ℂ) = (x.val.val.2 : ℂ)
    rw [hw, smul_smul, show R x / 2 * (2 / R x) = 1 by field_simp [(hR x).ne'], one_smul]
  have hgf (z : OuterPhases × Ioc (1 : ℝ) 2) : g (f z) = z := by
    refine Prod.ext (Prod.ext rfl (originalMeridianNormalHomeomorph.injective (Subtype.ext ?_)))
      (Subtype.ext (hRf z))
    change (originalMeridianNormal (g (f z)).1.2 : ℂ) = (originalMeridianNormal z.1.2 : ℂ)
    rw [hw, hRf]
    change (2 / z.2.val) • ((z.2.val / 2) • (originalMeridianNormal z.1.2 : ℂ)) = _
    rw [smul_smul, show 2 / z.2.val * (z.2.val / 2) = 1 by
      have h := z.2.property.1
      field_simp [show z.2.val ≠ 0 by linarith], one_smul]
  refine
    { toFun := f
      invFun := g
      left_inv := hgf
      right_inv := hfg
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · have hc : Continuous normCoord :=
      ((continuous_subtype_val.comp continuous_snd).div_const 2).smul
        (continuous_subtype_val.comp (continuous_originalMeridianNormal.comp
          (continuous_snd.comp continuous_fst)))
    exact (((continuous_fst.comp continuous_fst).prodMk (hc.subtype_mk _)).subtype_mk _).subtype_mk _
  · have hc : Continuous (fun x : {x : prototypeExterior b | 1 < ‖(x.val.2 : ℂ)‖} =>
        x.val.val) := continuous_subtype_val.comp continuous_subtype_val
    have hz := continuous_subtype_val.comp (continuous_snd.comp hc)
    have hr : Continuous R := hz.norm
    have hwc : Continuous w :=
      ((continuous_const.div hr (fun x => (hR x).ne')).smul hz).subtype_mk _
    exact ((continuous_fst.comp hc).prodMk
      (originalMeridianNormalHomeomorph.symm.continuous.comp hwc)).prodMk (hr.subtype_mk _)

theorem prototypeOuterCollar_boundary (b : Bool) (q : OuterPhases) :
    (prototypeOuterCollar b (q, ⟨2, by norm_num, le_rfl⟩)).val = actualOuterBoundary b q := by
  apply Subtype.ext
  refine Prod.ext rfl (Subtype.ext ?_)
  change ((2 : ℝ) / 2) • (originalMeridianNormal q.2 : ℂ) = _
  rw [div_self (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  rfl

/-- Away from both faces the exterior is the literal open ambient complement. -/
def prototypeExteriorInterior (b : Bool) : Set PrototypeAmbient :=
  {a | ‖a.2‖ < 2} \ range (toPair ∘ signedTubeParam₀ b)

theorem prototypeExteriorInterior_open (b : Bool) : IsOpen (prototypeExteriorInterior b) :=
  (isOpen_lt continuous_snd.norm continuous_const).sdiff
    (isCompact_range (continuous_toPair_parameter.comp (continuous_signedTubeParam₀ b))).isClosed

def prototypeExteriorInteriorChart (b : Bool) :
    ↥((prototypeBoundaryFaces b)ᶜ) ≃ₜ prototypeExteriorInterior b := by
  let f : ↥((prototypeBoundaryFaces b)ᶜ) → prototypeExteriorInterior b := fun x =>
    ⟨toPair x.val.val, by
      have hn : ‖(x.val.val.2 : ℂ)‖ ≠ 2 := fun h => x.property (Or.inl h)
      refine ⟨lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.val.val.2.property) hn, ?_⟩
      rintro ⟨a, ha⟩
      exact x.property (Or.inr ⟨a, injective_toPair_parameter ha⟩)⟩
  let p : prototypeExteriorInterior b → Parameters := fun a =>
    (a.val.1, ⟨a.val.2, mem_closedBall_zero_iff.mpr a.property.1.le⟩)
  have hp (a : prototypeExteriorInterior b) : p a ∉ range (signedTubeParam₀ b) := by
    rintro ⟨q, hq⟩
    exact a.property.2 ⟨q, congrArg toPair hq⟩
  let g : prototypeExteriorInterior b → ↥((prototypeBoundaryFaces b)ᶜ) := fun a =>
    ⟨⟨p a, fun h => hp a (interior_subset h)⟩, fun h => h.elim a.property.1.ne (hp a)⟩
  refine
    { toFun := f
      invFun := g
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_toPair_parameter.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := ?_ }
  have hc : Continuous p :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  exact (hc.subtype_mk _).subtype_mk _

end Poincare4D.ActualDesignDatum
