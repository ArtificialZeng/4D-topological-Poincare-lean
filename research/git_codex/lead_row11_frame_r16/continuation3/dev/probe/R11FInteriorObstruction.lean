import R11FReturnedInterior
import R11FModelFit

noncomputable section

namespace Poincare4D.R11F

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

private abbrev wallBase : ℂ := (3 / 4 : ℝ)

def wallCarrier : Set (ℂ × ℂ) := {x | -dist x.1 wallBase ≤ x.2.im}
abbrev WallLevel := wallCarrier
def wallStrict : Set (ℂ × ℂ) := {x | -dist x.1 wallBase < x.2.im}

def wallPoint : WallLevel := ⟨(wallBase,0), by change -dist wallBase wallBase ≤ 0; simp⟩

private theorem wallStrict_open : IsOpen wallStrict :=
  isOpen_lt (continuous_fst.dist continuous_const).neg (Complex.continuous_im.comp continuous_snd)

private def verticalProbe (t : ℝ) : ℂ × ℂ := (wallBase,(t : ℂ) * Complex.I)

private theorem verticalProbe_continuous : Continuous verticalProbe :=
  continuous_const.prodMk (Complex.continuous_ofReal.mul continuous_const)

private theorem verticalProbe_preimage : verticalProbe ⁻¹' wallCarrier = Ici (0 : ℝ) := by
  ext t
  change -dist wallBase wallBase ≤ ((t : ℂ) * Complex.I).im ↔ 0 ≤ t
  simp [Complex.mul_im]

theorem wallPoint_not_in_open_carrier {O : Set (ℂ × ℂ)} (hO : IsOpen O)
    (hsub : O ⊆ wallCarrier) : wallPoint.val ∉ O := by
  intro hx
  have hz : (0 : ℝ) ∈ verticalProbe ⁻¹' O := by
    change verticalProbe 0 ∈ O
    convert hx using 1
    simp [verticalProbe,wallPoint]
  have hs : verticalProbe ⁻¹' O ⊆ Ici (0 : ℝ) := by
    rw [← verticalProbe_preimage]
    exact preimage_mono hsub
  have h := mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset ((hO.preimage verticalProbe_continuous).mem_nhds hz) hs)
  simp at h

attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The explicit point on the level boundary admits no Euclidean open chart. -/
theorem wallPoint_no_chart (e : OpenPartialHomeomorph (ℂ × ℂ) WallLevel) :
    wallPoint ∉ e.target := by
  intro hx
  let O : Opens (ℂ × ℂ) := ⟨e.source,e.open_source⟩
  let f : O → ℂ × ℂ := fun z => (e z.val).val
  have hcont : Continuous f := continuous_subtype_val.comp (e.continuousOn.comp_continuous
    continuous_subtype_val fun z => z.property)
  have hinj : Injective f := fun x y h => Subtype.ext (e.injOn x.property y.property (Subtype.ext h))
  have hopen : IsOpen (range f) := (isOpenMap_of_chart_injection
    𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,ℂ × ℂ) rfl
    (fun _ => BoundarylessManifold.isInteriorPoint) hcont hinj).isOpen_range
  have hsub : range f ⊆ wallCarrier := fun _ ⟨z,hz⟩ => hz ▸ (e z.val).property
  exact wallPoint_not_in_open_carrier hopen hsub
    ⟨⟨e.symm wallPoint,e.map_target hx⟩,congrArg Subtype.val (e.right_inv hx)⟩

private theorem inner_strict (z : disk (1/2 : ℝ) × disk (1/8 : ℝ)) :
    (z.1.val,z.2.val) ∈ wallStrict := by
  have hx := mem_closedBall_zero_iff.mp z.1.property
  have hy := mem_closedBall_zero_iff.mp z.2.property
  have hp : dist wallBase (0 : ℂ) = (3/4 : ℝ) := by
    rw [dist_zero_right]
    norm_num [Complex.norm_real]
  have ht := dist_triangle wallBase z.1.val (0 : ℂ)
  rw [hp,dist_zero_right,dist_comm wallBase z.1.val] at ht
  have hb := (abs_le.mp (Complex.abs_im_le_norm z.2.val)).1
  change -dist z.1.val wallBase < z.2.val.im
  linarith

private def innerIn (z : disk (1/2 : ℝ) × disk (1/8 : ℝ)) : WallLevel :=
  ⟨(z.1.val,z.2.val),by
    change -dist z.1.val wallBase ≤ z.2.val.im
    exact le_of_lt (inner_strict z)⟩

private def wallCenter : C(disk 1,WallLevel) :=
  ⟨fun z => ⟨(z.val,0),by change -dist z.val wallBase ≤ 0; exact neg_nonpos.mpr dist_nonneg⟩,
    (continuous_subtype_val.prodMk continuous_const).subtype_mk
      (fun z => by change -dist z.val wallBase ≤ 0; exact neg_nonpos.mpr dist_nonneg)⟩

private abbrev WallSides (e : (ℂ × ℂ) ≃ₜ Standard) (M : Set Standard) : Set WallLevel :=
  (fun x : WallLevel => e x.val) ⁻¹' M

private theorem center_range_contacts (e : (ℂ × ℂ) ≃ₜ Standard)
    (body : (fun z : ℂ => e (z,0)) '' closedBall 0 1 = referenceDisk)
    (boundary : (fun z : ℂ => e (z,0)) '' sphere 0 1 = referenceDisk ∩ (modelD ∪ modelA)) :
    range wallCenter ∩ (WallSides e modelD ∪ WallSides e modelA) =
      wallCenter '' {z : disk 1 | ‖z.val‖ = 1} := by
  ext x
  constructor
  · rintro ⟨⟨z,rfl⟩,hs⟩
    have he : e (z.val,0) ∈ referenceDisk ∩ (modelD ∪ modelA) :=
      ⟨body ▸ mem_image_of_mem (fun z : ℂ => e (z,0)) z.property,hs⟩
    rw [← boundary] at he
    obtain ⟨w,hw,he⟩ := he
    have hz : w = z.val := congrArg Prod.fst (e.injective he)
    exact ⟨z,mem_sphere_zero_iff_norm.mp (hz ▸ hw),rfl⟩
  · rintro ⟨z,hz,rfl⟩
    have hw : z.val ∈ sphere 0 1 := mem_sphere_zero_iff_norm.mpr hz
    have he : e (z.val,0) ∈ referenceDisk ∩ (modelD ∪ modelA) :=
      boundary ▸ mem_image_of_mem (fun z : ℂ => e (z,0)) hw
    exact ⟨mem_range_self z,he.2⟩

private theorem center_perimeter_strict (z : disk 1) (hz : ‖z.val‖ = 1) :
    (wallCenter z).val ∈ wallStrict := by
  change -dist z.val wallBase < 0
  have hp : ‖(wallBase : ℂ)‖ = (3/4 : ℝ) := by norm_num [Complex.norm_real]
  have hne : z.val ≠ wallBase := fun h => by rw [h,hp] at hz; norm_num at hz
  linarith [dist_pos.mpr hne]

private def strictLift (x : wallStrict) : WallLevel :=
  ⟨x.val,by change -dist x.val.1 wallBase ≤ x.val.2.im; exact le_of_lt x.property⟩

private theorem strictLift_open : IsOpenEmbedding strictLift := by
  have hcont : Continuous strictLift := continuous_subtype_val.subtype_mk
    (fun x => (strictLift x).property)
  have he : IsEmbedding strictLift := by
    apply IsEmbedding.of_comp (g := (Subtype.val : WallLevel → ℂ × ℂ)) hcont continuous_subtype_val
    exact IsEmbedding.subtypeVal
  have hr : range strictLift = (Subtype.val : WallLevel → ℂ × ℂ) ⁻¹' wallStrict := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x.val,hx⟩,Subtype.ext rfl⟩
  exact ⟨he,hr.symm ▸ wallStrict_open.preimage continuous_subtype_val⟩

def wallCollar : OpenPartialHomeomorph (ℂ × ℂ) WallLevel := by
  letI : Nonempty WallLevel := ⟨wallPoint⟩
  letI : Nonempty wallStrict := ⟨⟨(wallBase,Complex.I),by simp [wallStrict]⟩⟩
  exact (wallStrict_open.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : wallStrict → ℂ × ℂ)).symm.trans (strictLift_open.toOpenPartialHomeomorph strictLift)

theorem wallCollar_source : wallCollar.source = wallStrict := by
  unfold wallCollar
  rw [OpenPartialHomeomorph.trans_source]
  simp [IsOpenEmbedding.toOpenPartialHomeomorph_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]

theorem wallCollar_read {z : ℂ × ℂ} (hz : z ∈ wallCollar.source) :
    (wallCollar z).val = z := by
  letI : Nonempty wallStrict := ⟨⟨(wallBase,Complex.I),by simp [wallStrict]⟩⟩
  unfold wallCollar
  let a := wallStrict_open.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : wallStrict → ℂ × ℂ)
  change (a.symm z).val = z
  apply a.right_inv
  rw [← OpenPartialHomeomorph.symm_source]
  rw [wallCollar_source] at hz
  simpa [a,IsOpenEmbedding.toOpenPartialHomeomorph_target] using hz

/-- One strict open region contains the entire perimeter. In the reference
coordinates it reads both sheets there. The marked inner core and disk have
positive radii, yet a point of the added annulus is on the ambient wall. -/
structure WallModel where
  ref : (ℂ × ℂ) ≃ₜ Standard
  returned : C(disk (1/2 : ℝ) × disk (1/8 : ℝ),WallLevel)
  returned_embedded : IsClosedEmbedding returned
  returned_open_chart : ∀ z, (z.1.val,z.2.val) ∈ wallCollar.source ∧
    wallCollar (z.1.val,z.2.val) = returned z
  center : C(disk 1,WallLevel)
  center_embedded : IsClosedEmbedding center
  core_read : ∀ z : disk (1/2 : ℝ),
    center ⟨z.val,mem_closedBall_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp z.property).trans (by norm_num))⟩ =
    returned (z,⟨0,mem_closedBall_self (by norm_num)⟩)
  contact : range center ∩ (WallSides ref modelD ∪ WallSides ref modelA) =
    center '' {z : disk 1 | ‖z.val‖ = 1}
  outer_region : ∀ z : disk 1, ‖z.val‖ = 1 → (center z).val ∈ wallStrict
  shell_point : ∃ z : disk 1, 1/2 < ‖z.val‖ ∧ ‖z.val‖ < 1 ∧ center z = wallPoint

theorem wallModel_nonempty : Nonempty WallModel := by
  obtain ⟨e,hbody,hboundary,_⟩ := reference_disk_model
  let r : C(disk (1/2 : ℝ) × disk (1/8 : ℝ),WallLevel) :=
    ⟨innerIn,((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk (fun x => (innerIn x).property)⟩
  have hr : Injective r := by
    intro x y h
    have hv := congrArg (fun x : WallLevel => x.val) h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hv)) (Subtype.ext (congrArg Prod.snd hv))
  have hc : Injective wallCenter := fun x y h =>
    Subtype.ext (congrArg (fun x : WallLevel => x.val.1) h)
  have hret (z : disk (1/2 : ℝ) × disk (1/8 : ℝ)) :
      (z.1.val,z.2.val) ∈ wallCollar.source ∧ wallCollar (z.1.val,z.2.val) = r z := by
    have h := wallCollar_source.symm ▸ inner_strict z
    exact ⟨h,Subtype.ext (wallCollar_read h)⟩
  refine ⟨⟨e,r,r.continuous.isClosedEmbedding hr,hret,wallCenter,
    wallCenter.continuous.isClosedEmbedding hc,
    fun _ => rfl,center_range_contacts e hbody hboundary,center_perimeter_strict,?_⟩⟩
  have hp : ‖(wallBase : ℂ)‖ = (3/4 : ℝ) := by norm_num [Complex.norm_real]
  exact ⟨⟨wallBase,mem_closedBall_zero_iff.mpr (by rw [hp]; norm_num)⟩,by rw [hp]; norm_num,
    by rw [hp]; norm_num,rfl⟩

/-- The one compatible perimeter chart reads both prescribed reference sheets
on its whole open domain, and contains every actual outer point. -/
theorem wallModel_adapted_perimeter (M : WallModel) :
    ∃ E : OpenPartialHomeomorph Standard WallLevel,
      (∀ z : disk 1, ‖z.val‖ = 1 → M.center z ∈ E.target) ∧
      ∀ x ∈ E.source,
        (E x ∈ WallSides M.ref modelD ↔ x ∈ modelD) ∧
        (E x ∈ WallSides M.ref modelA ↔ x ∈ modelA) := by
  let E := M.ref.symm.toOpenPartialHomeomorph.trans wallCollar
  refine ⟨E,?_,?_⟩
  · intro z hz
    have h : (M.center z).val ∈ wallCollar.source := wallCollar_source.symm ▸ M.outer_region z hz
    let x := M.ref (M.center z).val
    have hs : x ∈ E.source := by
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨mem_univ _,by simpa [x] using h⟩
    have hx : E x = M.center z := by
      apply Subtype.ext
      change (wallCollar (M.ref.symm (M.ref (M.center z).val))).val = _
      rw [M.ref.symm_apply_apply,wallCollar_read h]
    exact hx ▸ E.map_source hs
  · intro x hx
    have hp : M.ref.symm x ∈ wallCollar.source := by
      rw [OpenPartialHomeomorph.trans_source] at hx
      exact hx.2
    have he : M.ref (E x).val = x := by
      change M.ref (wallCollar (M.ref.symm x)).val = x
      rw [wallCollar_read hp,M.ref.apply_symm_apply]
    change (M.ref (E x).val ∈ modelD ↔ x ∈ modelD) ∧
      (M.ref (E x).val ∈ modelA ↔ x ∈ modelA)
    simp [he]

theorem wallModel_no_chart_on_disk (M : WallModel) :
    ¬ ∃ e : OpenPartialHomeomorph (ℂ × ℂ) WallLevel, range M.center ⊆ e.target := by
  obtain ⟨z,_,_,hz⟩ := M.shell_point
  rintro ⟨e,he⟩
  exact wallPoint_no_chart e (hz ▸ he (mem_range_self z))

end Poincare4D.R11F
