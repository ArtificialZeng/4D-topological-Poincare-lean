import I5CStatements

/-!
# §10 H1 Improvement 5 (`I5C`) — Path deformation and `π₁` surjectivity for disk attachment

For a closed subset `M` of a T2 space `Z` obtained by attaching a closed unit ball of a proper
real normed space `E` along its sphere:
* `DiskAttachment.open_interior`: the open disk `f '' ball 0 1` equals `Mᶜ` and is open in `Z`.
* `DiskAttachment.puncturedRetract`: explicit radial strong deformation retraction of `{f 0}ᶜ` onto `M`.
* `DiskAttachment.path_homotopic_into`: when `sphere (0 : E) 1` is path-connected, every path in `Z`
  with endpoints in `M` is homotopic rel endpoints to a path in `M`.
* `DiskAttachment.pi1_surjective`: `π₁(M, x) → π₁(Z, x)` is surjective.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped ContinuousMap
namespace Poincare4D.H1.Handle.I5C

structure DiskAttachment (E Z : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [TopologicalSpace Z] [T2Space Z] (M : Set Z) where
  hM : IsClosed M
  f : E → Z
  hf : Continuous f
  hinj : InjOn f (closedBall (0 : E) 1)
  hbdry : f '' sphere (0 : E) 1 ⊆ M
  hdisj : Disjoint (f '' ball (0 : E) 1) M
  hcover : M ∪ f '' closedBall (0 : E) 1 = univ

namespace DiskAttachment

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace Z] [T2Space Z] {M : Set Z} (A : DiskAttachment E Z M)

theorem interior_eq_compl : A.f '' ball (0 : E) 1 = Mᶜ := by
  ext z
  constructor
  · exact fun hz => disjoint_left.mp A.hdisj hz
  · intro hz
    have hmem : z ∈ M ∪ A.f '' closedBall (0 : E) 1 := A.hcover.symm ▸ mem_univ z
    rcases hmem with hm | ⟨x, hx, rfl⟩
    · exact absurd hm hz
    · by_cases hsp : x ∈ sphere (0 : E) 1
      · exact absurd (A.hbdry ⟨x, hsp, rfl⟩) hz
      · refine ⟨x, ?_, rfl⟩
        rw [mem_ball_zero_iff]
        exact lt_of_le_of_ne (mem_closedBall_zero_iff.mp hx)
          (fun h => hsp (mem_sphere_zero_iff_norm.mpr h))

theorem isOpen_interior : IsOpen (A.f '' ball (0 : E) 1) := by
  rw [A.interior_eq_compl]; exact A.hM.isOpen_compl

/-- Compact-to-T2 homeomorphism of the closed unit ball onto its embedded image. -/
def closedBallHomeo : closedBall (0 : E) 1 ≃ₜ A.f '' closedBall (0 : E) 1 := by
  haveI : CompactSpace (closedBall (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let eFun : closedBall (0 : E) 1 → A.f '' closedBall (0 : E) 1 :=
    fun x => ⟨A.f x.val, ⟨x.val, x.property, rfl⟩⟩
  have hbij : Bijective eFun := by
    refine ⟨fun x y h => Subtype.ext (A.hinj x.property y.property (congrArg Subtype.val h)), ?_⟩
    rintro ⟨_, ⟨x, hx, rfl⟩⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  exact (A.hf.comp continuous_subtype_val).subtype_mk _ |>.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective eFun hbij)

theorem closedBallHomeo_apply (x : closedBall (0 : E) 1) :
    (A.closedBallHomeo x).val = A.f x.val := rfl

theorem closedBallHomeo_symm_apply (z : A.f '' closedBall (0 : E) 1) :
    A.f (A.closedBallHomeo.symm z).val = z.val :=
  congrArg Subtype.val (A.closedBallHomeo.apply_symm_apply z)

/-- Explicit radial strong deformation retraction of `U₁ := {f 0}ᶜ` onto `M`. -/
theorem puncturedRetract :
    ∃ H : C(unitInterval × ({A.f 0}ᶜ : Set Z), ({A.f 0}ᶜ : Set Z)),
      (∀ z, H (0, z) = z) ∧
      (∀ z, (H (1, z)).val ∈ M) ∧
      (∀ t z, z.val ∈ M → H (t, z) = z) := by
  classical
  let U₁ : Set Z := {A.f 0}ᶜ
  let A₁ : Set U₁ := Subtype.val ⁻¹' M
  let A₂ : Set U₁ := Subtype.val ⁻¹' (A.f '' closedBall (0 : E) 1)
  have hA₁ : IsClosed A₁ := A.hM.preimage continuous_subtype_val
  have hA₂ : IsClosed A₂ :=
    (((isCompact_closedBall (0 : E) 1).image A.hf).isClosed).preimage continuous_subtype_val
  have hcov : A₁ ∪ A₂ = univ := by
    ext z; simp only [mem_union, mem_preimage, mem_univ, iff_true, A₁, A₂]
    have h : z.val ∈ M ∪ A.f '' closedBall (0 : E) 1 := A.hcover.symm ▸ mem_univ z.val
    exact h
  let rad (t : unitInterval) (x : E) : E := ((1 - (t : ℝ)) + (t : ℝ) * ‖x‖⁻¹) • x
  have hrad_norm : ∀ (t : unitInterval) (x : E), 0 < ‖x‖ → ‖x‖ ≤ 1 →
      ‖rad t x‖ = (1 - (t : ℝ)) * ‖x‖ + (t : ℝ) := by
    intro t x hx0 hx1
    have hcoeff : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) * ‖x‖⁻¹ := by
      have ht0 := t.property.1; have ht1 := t.property.2
      have : 0 ≤ (t : ℝ) * ‖x‖⁻¹ := mul_nonneg ht0 (inv_nonneg.mpr hx0.le)
      linarith
    rw [show rad t x = ((1 - (t : ℝ)) + (t : ℝ) * ‖x‖⁻¹) • x from rfl,
      norm_smul, Real.norm_of_nonneg hcoeff, add_mul, mul_assoc,
      inv_mul_cancel₀ (ne_of_gt hx0), mul_one]
  have hrad_mem : ∀ (t : unitInterval) (x : E), 0 < ‖x‖ → ‖x‖ ≤ 1 →
      rad t x ∈ closedBall (0 : E) 1 ∧ rad t x ≠ 0 := by
    intro t x hx0 hx1
    have hn := hrad_norm t x hx0 hx1
    have ht0 := t.property.1; have ht1 := t.property.2
    refine ⟨mem_closedBall_zero_iff.mpr (by rw [hn]; nlinarith), fun h0 => ?_⟩
    rw [h0, norm_zero] at hn
    nlinarith
  have hraw_val : ∀ (t : unitInterval) (z : U₁) (hz : z ∈ A₂),
      A.f (rad t (A.closedBallHomeo.symm ⟨z.val, hz⟩).val) ∈ U₁ := by
    intro t z hz h0
    let x := (A.closedBallHomeo.symm ⟨z.val, hz⟩).val
    have hx_cb : x ∈ closedBall (0 : E) 1 := (A.closedBallHomeo.symm ⟨z.val, hz⟩).property
    have hx0 : 0 < ‖x‖ := by
      refine norm_pos_iff.mpr fun hx => z.property ?_
      change z.val = A.f 0
      rw [← A.closedBallHomeo_symm_apply ⟨z.val, hz⟩]
      exact congrArg A.f hx
    have hrm := hrad_mem t x hx0 (mem_closedBall_zero_iff.mp hx_cb)
    exact hrm.2 (A.hinj hrm.1 (mem_closedBall_self zero_le_one) h0)
  let Hfun : unitInterval × U₁ → U₁ := fun p =>
    if hz : p.2 ∈ A₂ then
      ⟨A.f (rad p.1 (A.closedBallHomeo.symm ⟨p.2.val, hz⟩).val), hraw_val p.1 p.2 hz⟩
    else p.2
  have hH_on_A₁ : ∀ p : unitInterval × U₁, p.2 ∈ A₁ → Hfun p = p.2 := by
    intro ⟨t, z⟩ hz₁
    dsimp [Hfun]
    split_ifs with hz₂
    · apply Subtype.ext
      let x := (A.closedBallHomeo.symm ⟨z.val, hz₂⟩).val
      have hx_cb : x ∈ closedBall (0 : E) 1 := (A.closedBallHomeo.symm ⟨z.val, hz₂⟩).property
      have hx_norm : ‖x‖ = 1 := by
        apply le_antisymm (mem_closedBall_zero_iff.mp hx_cb)
        by_contra hlt; push Not at hlt
        exact disjoint_left.mp A.hdisj ⟨x, mem_ball_zero_iff.mpr hlt, rfl⟩
          (by rw [A.closedBallHomeo_symm_apply ⟨z.val, hz₂⟩]; exact hz₁)
      have hrad1 : rad t x = x := by
        simp only [rad, hx_norm, inv_one, mul_one, sub_add_cancel, one_smul]
      change A.f (rad t x) = z.val
      rw [hrad1]
      exact A.closedBallHomeo_symm_apply ⟨z.val, hz₂⟩
    · rfl
  have hcont₁ : ContinuousOn Hfun (univ ×ˢ A₁) :=
    continuous_snd.continuousOn.congr fun p hp => hH_on_A₁ p hp.2
  have hcont₂ : ContinuousOn Hfun (univ ×ˢ A₂) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g : ↥(univ ×ˢ A₂) → U₁ := fun q =>
      ⟨A.f (rad q.val.1 (A.closedBallHomeo.symm ⟨q.val.2.val, q.property.2⟩).val),
        hraw_val q.val.1 q.val.2 q.property.2⟩
    have hg : Continuous g := by
      have hval : Continuous (Subtype.val : ↥((univ : Set unitInterval) ×ˢ A₂) → unitInterval × U₁) :=
        continuous_subtype_val
      have hx : Continuous (fun q : ↥((univ : Set unitInterval) ×ˢ A₂) =>
          (A.closedBallHomeo.symm ⟨q.val.2.val, q.property.2⟩).val) :=
        continuous_subtype_val.comp (A.closedBallHomeo.symm.continuous.comp
          ((continuous_subtype_val.comp (continuous_snd.comp hval)).subtype_mk _))
      have ht : Continuous (fun q : ↥((univ : Set unitInterval) ×ˢ A₂) => (q.val.1 : ℝ)) :=
        continuous_subtype_val.comp (continuous_fst.comp hval)
      have hnorm_ne : ∀ q : ↥((univ : Set unitInterval) ×ˢ A₂),
          ‖(A.closedBallHomeo.symm ⟨q.val.2.val, q.property.2⟩).val‖ ≠ 0 := fun q h0 => by
        have hx0 : (A.closedBallHomeo.symm ⟨q.val.2.val, q.property.2⟩).val = 0 := norm_eq_zero.mp h0
        apply q.val.2.property
        change q.val.2.val = A.f 0
        rw [← A.closedBallHomeo_symm_apply ⟨q.val.2.val, q.property.2⟩]
        exact congrArg A.f hx0
      have hcoeff : Continuous (fun q : ↥((univ : Set unitInterval) ×ˢ A₂) =>
          (1 - (q.val.1 : ℝ)) + (q.val.1 : ℝ) * ‖(A.closedBallHomeo.symm ⟨q.val.2.val, q.property.2⟩).val‖⁻¹) :=
        (continuous_const.sub ht).add (ht.mul ((continuous_norm.comp hx).inv₀ hnorm_ne))
      exact (A.hf.comp (hcoeff.smul hx)).subtype_mk _
    exact hg.congr fun q => by dsimp [g, Hfun]; rw [dite_eq_left q.property.2]
  have hH_cont : Continuous Hfun := by
    have hu := hcont₁.union_of_isClosed hcont₂ (isClosed_univ.prod hA₁) (isClosed_univ.prod hA₂)
    rw [← prod_union, hcov, univ_prod_univ, continuousOn_univ] at hu
    exact hu
  refine ⟨⟨Hfun, hH_cont⟩, ?_, ?_, fun t z hz => hH_on_A₁ (t, z) hz⟩
  · intro z
    dsimp [Hfun]
    split_ifs with hz₂
    · apply Subtype.ext
      change A.f (rad 0 (A.closedBallHomeo.symm ⟨z.val, hz₂⟩).val) = z.val
      have hrad0 : rad 0 (A.closedBallHomeo.symm ⟨z.val, hz₂⟩).val =
          (A.closedBallHomeo.symm ⟨z.val, hz₂⟩).val := by
        simp [rad]
      rw [hrad0]
      exact A.closedBallHomeo_symm_apply ⟨z.val, hz₂⟩
    · rfl
  · intro z
    dsimp [Hfun]
    split_ifs with hz₂
    · let x := (A.closedBallHomeo.symm ⟨z.val, hz₂⟩).val
      have hx_cb : x ∈ closedBall (0 : E) 1 := (A.closedBallHomeo.symm ⟨z.val, hz₂⟩).property
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr fun hx => z.property
        (by change z.val = A.f 0; rw [← A.closedBallHomeo_symm_apply ⟨z.val, hz₂⟩]; exact congrArg A.f hx)
      apply A.hbdry
      refine ⟨rad 1 x, mem_sphere_zero_iff_norm.mpr ?_, rfl⟩
      rw [hrad_norm 1 x hx0 (mem_closedBall_zero_iff.mp hx_cb)]; simp
    · exact (A.hcover.symm ▸ mem_univ z.val).resolve_right hz₂

/-! ## Subpath replacement in `U₂` and path deformation into `M` -/

theorem path_in_U2_homotopic_to_U1_inter_U2 [PathConnectedSpace (sphere (0 : E) 1)]
    {a b : Z} (ha : a ∈ ({A.f 0}ᶜ : Set Z) ∩ A.f '' ball (0 : E) 1)
    (hb : b ∈ ({A.f 0}ᶜ : Set Z) ∩ A.f '' ball (0 : E) 1)
    (γ : Path a b) (hγ : ∀ t, γ t ∈ A.f '' ball (0 : E) 1) :
    ∃ σ : Path a b, (∀ t, σ t ∈ ({A.f 0}ᶜ : Set Z)) ∧ γ.Homotopic σ := by
  obtain ⟨xa, hxa, rfl⟩ := ha.2
  obtain ⟨xb, hxb, rfl⟩ := hb.2
  have hxa0 : 0 < ‖xa‖ := norm_pos_iff.mpr fun h => ha.1 (by simp [h])
  have hxb0 : 0 < ‖xb‖ := norm_pos_iff.mpr fun h => hb.1 (by simp [h])
  let ua : sphere (0 : E) 1 := ⟨‖xa‖⁻¹ • xa, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxa0.le), inv_mul_cancel₀ (ne_of_gt hxa0)])⟩
  let ub : sphere (0 : E) 1 := ⟨‖xb‖⁻¹ • xb, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxb0.le), inv_mul_cancel₀ (ne_of_gt hxb0)])⟩
  let pS : Path ua ub := PathConnectedSpace.somePath ua ub
  let rPath : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * ‖xa‖ + (t : ℝ) * ‖xb‖
  have hrPath_pos : ∀ t, 0 < rPath t := fun t => by
    have ht0 := t.property.1; have ht1 := t.property.2
    rcases eq_or_lt_of_le ht0 with h0 | h0
    · simp only [rPath, ← h0, sub_zero, one_mul, zero_mul, add_zero]; exact hxa0
    · nlinarith
  have hrPath_lt : ∀ t, rPath t < 1 := fun t => by
    have ht0 := t.property.1; have ht1 := t.property.2
    have ha1 : ‖xa‖ < 1 := mem_ball_zero_iff.mp hxa
    have hb1 : ‖xb‖ < 1 := mem_ball_zero_iff.mp hxb
    dsimp [rPath]
    rcases eq_or_lt_of_le ht0 with h0 | h0
    · rw [← h0]; linarith
    · nlinarith
  let σE : Path xa xb :=
    { toFun := fun t => rPath t • (pS t).val
      continuous_toFun :=
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)).smul
          (continuous_subtype_val.comp pS.continuous)
      source' := by
        have h0 : rPath 0 = ‖xa‖ := by simp [rPath]
        rw [h0, pS.source]
        exact smul_inv_smul₀ (ne_of_gt hxa0) xa
      target' := by
        have h1 : rPath 1 = ‖xb‖ := by simp [rPath]
        rw [h1, pS.target]
        exact smul_inv_smul₀ (ne_of_gt hxb0) xb }
  have hσE_ball : ∀ t, σE t ∈ ball (0 : E) 1 := fun t => by
    rw [mem_ball_zero_iff]
    change ‖rPath t • (pS t).val‖ < 1
    rw [norm_smul, Real.norm_of_nonneg (hrPath_pos t).le, mem_sphere_zero_iff_norm.mp (pS t).property,
      mul_one]
    exact hrPath_lt t
  have hσE_ne0 : ∀ t, σE t ≠ 0 := fun t h0 => by
    have hnorm : ‖σE t‖ = rPath t := by
      change ‖rPath t • (pS t).val‖ = rPath t
      rw [norm_smul, Real.norm_of_nonneg (hrPath_pos t).le, mem_sphere_zero_iff_norm.mp (pS t).property,
        mul_one]
    rw [h0, norm_zero] at hnorm
    linarith [hrPath_pos t]
  let σ : Path (A.f xa) (A.f xb) := σE.map A.hf
  refine ⟨σ, fun t h0 => hσE_ne0 t (A.hinj (ball_subset_closedBall (hσE_ball t))
    (mem_closedBall_self zero_le_one) h0), ?_⟩
  let γE : Path xa xb :=
    { toFun := fun t => (A.closedBallHomeo.symm ⟨γ t, image_mono ball_subset_closedBall (hγ t)⟩).val
      continuous_toFun := continuous_subtype_val.comp (A.closedBallHomeo.symm.continuous.comp
        (γ.continuous.subtype_mk _))
      source' := A.hinj (A.closedBallHomeo.symm _).property (ball_subset_closedBall hxa)
        ((A.closedBallHomeo_symm_apply _).trans γ.source)
      target' := A.hinj (A.closedBallHomeo.symm _).property (ball_subset_closedBall hxb)
        ((A.closedBallHomeo_symm_apply _).trans γ.target) }
  have hγE_map : γE.map A.hf = γ := by
    ext t; exact A.closedBallHomeo_symm_apply ⟨γ t, image_mono ball_subset_closedBall (hγ t)⟩
  have hhomE : γE.Homotopic σE :=
    ⟨{ toFun := fun p => (1 - (p.1 : ℝ)) • γE p.2 + (p.1 : ℝ) • σE p.2
       continuous_toFun := ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
         (γE.continuous.comp continuous_snd)).add
         ((continuous_subtype_val.comp continuous_fst).smul (σE.continuous.comp continuous_snd))
       map_zero_left := fun t => by simp
       map_one_left := fun t => by simp
       prop' := fun u t ht => by
         rcases ht with rfl | rfl
         · simp [γE.source, σE.source, ← add_smul]
         · simp [γE.target, σE.target, ← add_smul] }⟩
  rw [← hγE_map]
  exact hhomE.map ⟨A.f, A.hf⟩

end DiskAttachment
end Poincare4D.H1.Handle.I5C
