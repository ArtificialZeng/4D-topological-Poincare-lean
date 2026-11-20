import I3COpenPath
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap

namespace Poincare4D.H1.Handle.I3C

abbrev TwoPlane := EuclideanSpace ℝ (Fin 2)

abbrev ClosedTwoDisk := ↥(closedBall (0 : TwoPlane) 1)
abbrev OpenTwoDisk := ↥(ball (0 : TwoPlane) 1)

/-- A literal closed disk attached along its whole boundary. -/
structure ClosedTwoCell {Z : Type*} [TopologicalSpace Z] (X : Set Z) where
  disk : Set Z
  closed : IsClosed disk
  chart : ClosedTwoDisk ≃ₜ disk
  attaches : ∀ z : ClosedTwoDisk, (chart z).val ∈ X ↔ ‖z.val‖ = 1

namespace ClosedTwoCell

variable {Z : Type*} [TopologicalSpace Z] {X : Set Z} {ι : Type*}

def center (D : ClosedTwoCell X) : Z := (D.chart ⟨0, by simp⟩).val

theorem center_mem (D : ClosedTwoCell X) : D.center ∈ D.disk := (D.chart _).property

theorem center_not_mem (D : ClosedTwoCell X) : D.center ∉ X := by
  intro h
  have hz := (D.attaches ⟨0, by simp⟩).mp h
  simp at hz

abbrev carrier (D : ι → ClosedTwoCell X) : Set Z := X ∪ ⋃ i, (D i).disk

def outer (D : ι → ClosedTwoCell X) : Set (carrier D) :=
  (Subtype.val : carrier D → Z) ⁻¹' (⋃ i, { (D i).center })ᶜ

def inner (D : ι → ClosedTwoCell X) (i : ι) : Set (carrier D) :=
  (Subtype.val : carrier D → Z) ⁻¹' ((D i).disk \ X)

theorem isOpen_outer [Finite ι] (D : ι → ClosedTwoCell X) [T1Space Z] : IsOpen (outer D) :=
  (isClosed_iUnion_of_finite (fun _ => isClosed_singleton)).isOpen_compl.preimage
    continuous_subtype_val

theorem isOpen_inner [Finite ι] (D : ι → ClosedTwoCell X) (hX : IsClosed X)
    (hD : Pairwise (fun i j => Disjoint (D i).disk (D j).disk)) (i : ι) : IsOpen (inner D i) := by
  classical
  let removed : Set Z := X ∪ ⋃ j, if j = i then ∅ else (D j).disk
  have hc : IsClosed removed := hX.union (isClosed_iUnion_of_finite (by
    intro j
    by_cases hj : j = i
    · simp [hj]
    · simpa [hj] using (D j).closed))
  have he : inner D i = Subtype.val ⁻¹' removedᶜ := by
    ext z
    change (z.val ∈ (D i).disk ∧ z.val ∉ X) ↔ z.val ∉ removed
    constructor
    · rintro ⟨hz, hx⟩ (hw | hw)
      · exact hx hw
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hw
        split_ifs at hj with he
        · exact hj
        · exact Set.disjoint_left.mp (hD he) hj hz
    · intro hz
      have hx : z.val ∉ X := fun hw => hz (Or.inl hw)
      obtain ⟨j, hj⟩ := mem_iUnion.mp (z.property.resolve_left hx)
      have he : j = i := by
        by_contra hn
        exact hz (Or.inr (mem_iUnion.mpr ⟨j, by simpa [hn] using hj⟩))
      exact ⟨he ▸ hj, hx⟩
  rw [he]
  exact hc.isOpen_compl.preimage continuous_subtype_val

theorem cover_outer_inner (D : ι → ClosedTwoCell X) :
    outer D ∪ ⋃ i, inner D i = univ := by
  classical
  refine eq_univ_of_forall fun z => ?_
  by_cases hz : z ∈ outer D
  · exact Or.inl hz
  change ¬ z.val ∉ ⋃ i, {(D i).center} at hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp (not_not.mp hz)
  have he : z.val = (D i).center := hi
  have hi' : z ∈ inner D i := by
    change z.val ∈ (D i).disk \ X
    rw [he]
    exact ⟨(D i).center_mem, (D i).center_not_mem⟩
  exact Or.inr (mem_iUnion.mpr ⟨i, hi'⟩)

theorem pairwise_inner (D : ι → ClosedTwoCell X)
    (hD : Pairwise (fun i j => Disjoint (D i).disk (D j).disk)) :
    Pairwise (fun i j => Disjoint (inner D i) (inner D j)) := by
  intro i j hne
  exact Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp (hD hne) hx.1 hy.1)

def openToClosed (z : OpenTwoDisk) : ClosedTwoDisk := ⟨z.val, ball_subset_closedBall z.property⟩

theorem openToClosed_continuous : Continuous openToClosed := continuous_subtype_val.subtype_mk _

def innerHomeomorph (D : ι → ClosedTwoCell X) (i : ι) : OpenTwoDisk ≃ₜ inner D i := by
  let f (u : OpenTwoDisk) : inner D i :=
    ⟨⟨((D i).chart (openToClosed u)).val, Or.inr (mem_iUnion.mpr ⟨i, ((D i).chart _).property⟩)⟩,
      ((D i).chart _).property, fun h => (show ‖u.val‖ < 1 by
        simpa [mem_ball, dist_zero_right] using u.property).ne (((D i).attaches _).mp h)⟩
  let d (z : inner D i) : (D i).disk := ⟨z.val.val, z.property.1⟩
  let g (z : inner D i) : OpenTwoDisk := ⟨((D i).chart.symm (d z)).val, by
    let v := (D i).chart.symm (d z)
    have hle : ‖v.val‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using v.property
    have hne : ‖v.val‖ ≠ 1 := fun h => z.property.2 (by
      have h' := ((D i).attaches v).mpr h
      change ((D i).chart ((D i).chart.symm (d z))).val ∈ X at h'
      rwa [(D i).chart.apply_symm_apply] at h')
    simpa [mem_ball, dist_zero_right] using lt_of_le_of_ne hle hne⟩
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
    rfl
  · exact ((continuous_subtype_val.comp ((D i).chart.continuous.comp
      openToClosed_continuous)).subtype_mk _).subtype_mk _
  · have hd : Continuous d := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact (continuous_subtype_val.comp ((D i).chart.symm.continuous.comp hd)).subtype_mk _

theorem simplyConnected_inner (D : ι → ClosedTwoCell X) (i : ι) : SimplyConnectedSpace (inner D i) := by
  let : ContractibleSpace OpenTwoDisk :=
    (convex_ball _ _).contractibleSpace ⟨0, by simp⟩
  exact (innerHomeomorph D i).toHomotopyEquiv.simplyConnectedSpace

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
      have hu : ‖p.1.val‖ = 1 := by simpa [C, mem_sphere, dist_zero_right] using p.1.property
      simp [mem_ball, dist_zero_right, norm_smul, hu, abs_of_pos p.2.property.1, p.2.property.2]⟩
  have hf : Continuous f :=
    ((continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  have he : range f = {z : OpenTwoDisk | z.val ≠ 0} := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      have hu : ‖p.1.val‖ = 1 := by simpa [C, mem_sphere, dist_zero_right] using p.1.property
      change p.2.val • p.1.val ≠ 0
      apply smul_ne_zero p.2.property.1.ne'
      intro h
      rw [h, norm_zero] at hu
      exact zero_ne_one hu
    · intro hz
      have hz' : z.val ≠ 0 := hz
      have hn : 0 < ‖z.val‖ := norm_pos_iff.mpr hz'
      have ht : ‖z.val‖ < 1 := by simpa [mem_ball, dist_zero_right] using z.property
      let u : C := ⟨‖z.val‖⁻¹ • z.val, by
        simp [C, mem_sphere, dist_zero_right, norm_smul, abs_of_pos (inv_pos.mpr hn), hn.ne']⟩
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
