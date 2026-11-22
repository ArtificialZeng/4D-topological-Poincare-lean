import I3CDiskCover

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap

namespace Poincare4D.H1.Handle.I3C

namespace ClosedTwoCell

variable {Z : Type*} [TopologicalSpace Z] {X : Set Z} {ι : Type*}

def innerHomeomorph (D : ι → ClosedTwoCell X) (i : ι) : OpenTwoDisk ≃ₜ inner D i := by
  let f (u : OpenTwoDisk) : inner D i := by
    let w := (D i).chart (openToClosed u)
    have hu : ‖u.val‖ < 1 := by
      have h : dist u.val (0 : TwoPlane) < 1 := u.property
      rwa [dist_zero_right] at h
    have hX : w.val ∉ X := by
      intro h
      exact hu.ne (((D i).attaches (openToClosed u)).mp h)
    let a : carrier D := ⟨w.val, Or.inr (mem_iUnion.mpr ⟨i, w.property⟩)⟩
    exact ⟨a, w.property, hX⟩
  let d (z : inner D i) : (D i).disk := ⟨z.val.val, z.property.1⟩
  let g (z : inner D i) : OpenTwoDisk := by
    let v := (D i).chart.symm (d z)
    have hle : ‖v.val‖ ≤ 1 := by
      have h : dist v.val (0 : TwoPlane) ≤ 1 := v.property
      rwa [dist_zero_right] at h
    have hne : ‖v.val‖ ≠ 1 := fun h => z.property.2 (by
      have h' := ((D i).attaches v).mpr h
      change ((D i).chart ((D i).chart.symm (d z))).val ∈ X at h'
      rwa [(D i).chart.apply_symm_apply] at h')
    refine ⟨v.val, ?_⟩
    change dist v.val (0 : TwoPlane) < 1
    rw [dist_zero_right]
    exact lt_of_le_of_ne hle hne
  refine
    { toFun := f
      invFun := g
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro u
    apply Subtype.ext
    change ((D i).chart.symm ((D i).chart (openToClosed u))).val = u.val
    rw [(D i).chart.symm_apply_apply]
    rfl
  · intro z
    apply Subtype.ext
    apply Subtype.ext
    change ((D i).chart ((D i).chart.symm (d z))).val = z.val.val
    rw [(D i).chart.apply_symm_apply]
  · exact ((continuous_subtype_val.comp ((D i).chart.continuous.comp
      openToClosed_continuous)).subtype_mk _).subtype_mk _
  · have hd : Continuous d := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact (continuous_subtype_val.comp ((D i).chart.symm.continuous.comp hd)).subtype_mk _

theorem simplyConnected_inner (D : ι → ClosedTwoCell X) (i : ι) : SimplyConnectedSpace (inner D i) := by
  let : ContractibleSpace OpenTwoDisk :=
    (convex_ball _ _).contractibleSpace ⟨0, by simp⟩
  exact (innerHomeomorph D i).symm.toHomotopyEquiv.simplyConnectedSpace

theorem puncturedOpenDisk_pathConnected :
    IsPathConnected {z : OpenTwoDisk | z.val ≠ 0} := by
  let C := sphere (0 : TwoPlane) 1
  let J := Ioo (0:ℝ) 1
  have hc : IsPathConnected C := by
    apply isPathConnected_sphere _ _ zero_le_one
    rw [← Module.finrank_eq_rank]
    simp
  have hj : IsPathConnected J := (convex_Ioo _ _).isPathConnected ⟨1/2, by norm_num⟩
  have hp : PathConnectedSpace (C × J) := by
    let : PathConnectedSpace C := isPathConnected_iff_pathConnectedSpace.mp hc
    let : PathConnectedSpace J := isPathConnected_iff_pathConnectedSpace.mp hj
    infer_instance
  let f (p : C × J) : OpenTwoDisk :=
    ⟨p.2.val • p.1.val, by
      have hu : ‖p.1.val‖ = 1 := by
        have h : dist p.1.val (0 : TwoPlane) = 1 := p.1.property
        rwa [dist_zero_right] at h
      simp [mem_ball, dist_zero_right, norm_smul, hu, abs_of_pos p.2.property.1, p.2.property.2]⟩
  have hf : Continuous f :=
    ((continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  have he : range f = {z : OpenTwoDisk | z.val ≠ 0} := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      have hu : ‖p.1.val‖ = 1 := by
        have h : dist p.1.val (0 : TwoPlane) = 1 := p.1.property
        rwa [dist_zero_right] at h
      change p.2.val • p.1.val ≠ 0
      apply smul_ne_zero p.2.property.1.ne'
      intro h
      rw [h, norm_zero] at hu
      exact zero_ne_one hu
    · intro hz
      have hz' : z.val ≠ 0 := hz
      have hn : 0 < ‖z.val‖ := norm_pos_iff.mpr hz'
      have ht : ‖z.val‖ < 1 := by
        have h : dist z.val (0 : TwoPlane) < 1 := z.property
        rwa [dist_zero_right] at h
      let u : C := ⟨‖z.val‖⁻¹ • z.val, by
        simp [C, norm_smul, hn.ne']⟩
      refine ⟨(u, ⟨‖z.val‖, hn, ht⟩), ?_⟩
      apply Subtype.ext
      change ‖z.val‖ • (‖z.val‖⁻¹ • z.val) = z.val
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [← he]
  exact isPathConnected_range hf

theorem overlap_pathConnected (D : ι → ClosedTwoCell X)
    (hD : Pairwise (fun i j => Disjoint (D i).disk (D j).disk)) (i : ι) :
    IsPathConnected (outer D ∩ inner D i) := by
  let f : OpenTwoDisk → carrier D := Subtype.val ∘ innerHomeomorph D i
  have hf : Continuous f := continuous_subtype_val.comp (innerHomeomorph D i).continuous
  have he : f '' {z : OpenTwoDisk | z.val ≠ 0} = outer D ∩ inner D i := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨?_, ((innerHomeomorph D i) u).property⟩
      intro h
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      change (f u).val = (D j).center at hj
      have hi : (f u).val ∈ (D i).disk := ((innerHomeomorph D i) u).property.1
      have hj' : (f u).val ∈ (D j).disk := hj.symm ▸ (D j).center_mem
      have hij : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hD hne) hi hj'
      subst j
      have eq : (D i).chart (openToClosed u) = (D i).chart ⟨0, by simp⟩ := Subtype.ext hj
      exact hu (congrArg Subtype.val ((D i).chart.injective eq))
    · rintro ⟨hz, hi⟩
      let v : inner D i := ⟨z, hi⟩
      let u := (innerHomeomorph D i).symm v
      have hfu : f u = z := congrArg Subtype.val ((innerHomeomorph D i).apply_symm_apply v)
      refine ⟨u, ?_, hfu⟩
      intro h
      have hz' : (f u).val = (D i).center := by
        change ((D i).chart (openToClosed u)).val = _
        exact congrArg (fun d : ClosedTwoDisk => ((D i).chart d).val) (Subtype.ext h)
      exact hz (mem_iUnion.mpr ⟨i, (congrArg Subtype.val hfu).symm ▸ hz'⟩)
  rw [← he]
  exact puncturedOpenDisk_pathConnected.image hf

end ClosedTwoCell
end Poincare4D.H1.Handle.I3C
