import HandleSourceReparametrization
import IndexTwoDeformation

/-! The actual index-two deformation becomes a source homeomorphism.
The original two side coordinates and radius-four spatial cube are mapped
explicitly to the unit four-cube; the entire source boundary is checked. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyFiniteGluing
open Set Topology Function Metric
open EdwardsKirbyMultiHandle EdwardsKirbyRelativeHandle
open scoped ContinuousMap

private def sourceCoordinates (p : Source2) : Fin 4 → ℝ :=
  indexTwoCoordinates (((p.1.1 : ℝ),(p.1.2 : ℝ)), (1/4 : ℝ) • p.2.val)

private theorem sourceCoordinates_norm (p : Source2) :
    ‖sourceCoordinates p‖ = max (max |(p.1.1 : ℝ)| |(p.1.2 : ℝ)|) (‖p.2.val‖/4) := by
  rw [sourceCoordinates, indexTwoCoordinates.norm_map, Prod.norm_def, Prod.norm_def,
    Real.norm_eq_abs, Real.norm_eq_abs, norm_smul]
  norm_num
  ring_nf

private theorem sourceCoordinates_mem (p : Source2) :
    sourceCoordinates p ∈ closedBall (0 : Fin 4 → ℝ) 1 := by
  rw [mem_closedBall, dist_zero_right, sourceCoordinates_norm]
  have hp : ‖p.2.val‖ ≤ 4 := by simpa only [mem_closedBall, dist_zero_right] using p.2.property
  exact max_le (max_le (abs_le.mpr p.1.1.property) (abs_le.mpr p.1.2.property)) (by linarith)

private theorem disk_coordinate_bound (x : ClosedDisk (Fin 4 → ℝ)) (i : Fin 4) : |x.val i| ≤ 1 := by
  have hx : ‖x.val‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using x.property
  exact (norm_le_pi_norm x.val i).trans hx

private def sourceFromDisk (x : ClosedDisk (Fin 4 → ℝ)) : Source2 :=
  ((⟨x.val 0,abs_le.mp (disk_coordinate_bound x 0)⟩,
    ⟨x.val 1,abs_le.mp (disk_coordinate_bound x 1)⟩),
    ⟨(4 : ℝ) • ![x.val 2,x.val 3], by
      rw [mem_closedBall, dist_zero_right, norm_smul]
      have hn : ‖(![x.val 2,x.val 3] : Spatial2)‖ ≤ 1 := by
        apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
        intro i
        fin_cases i
        · exact disk_coordinate_bound x 2
        · exact disk_coordinate_bound x 3
      norm_num
      linarith⟩)

/-- Actual weighted-coordinate homeomorphism, not an abstract disk certificate. -/
def source2DiskHomeomorph : Source2 ≃ₜ ClosedDisk (Fin 4 → ℝ) where
  toFun p := ⟨sourceCoordinates p,sourceCoordinates_mem p⟩
  invFun := sourceFromDisk
  left_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      funext i
      fin_cases i <;> simp [sourceFromDisk,sourceCoordinates,indexTwoCoordinates]
  right_inv x := by
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [sourceFromDisk,sourceCoordinates,indexTwoCoordinates]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact indexTwoCoordinates.continuous.comp
      ((((continuous_subtype_val.comp continuous_fst).comp continuous_fst).prodMk
        ((continuous_subtype_val.comp continuous_snd).comp continuous_fst)).prodMk
          ((continuous_subtype_val.comp continuous_snd).const_smul (1/4 : ℝ)))
  continuous_invFun := by
    apply Continuous.prodMk
    · exact (((continuous_apply 0).comp continuous_subtype_val).subtype_mk _).prodMk
        (((continuous_apply 1).comp continuous_subtype_val).subtype_mk _)
    · apply Continuous.subtype_mk
      change Continuous (fun x : ClosedDisk (Fin 4 → ℝ) =>
        (4 : ℝ) • (![x.val 2,x.val 3] : Spatial2))
      apply Continuous.const_smul (c := (4 : ℝ))
      apply continuous_pi
      intro i
      fin_cases i
      · change Continuous (fun x : ClosedDisk (Fin 4 → ℝ) => x.val 2)
        exact (continuous_apply 2).comp continuous_subtype_val
      · change Continuous (fun x : ClosedDisk (Fin 4 → ℝ) => x.val 3)
        exact (continuous_apply 3).comp continuous_subtype_val

theorem source2DiskHomeomorph_boundary (p : Source2) :
    source2DiskHomeomorph p ∈ diskBoundary ↔ p ∈ sourceBoundary2 := by
  change ‖sourceCoordinates p‖ = 1 ↔ _
  rw [sourceCoordinates_norm]
  have ha := abs_le.mpr p.1.1.property
  have hb := abs_le.mpr p.1.2.property
  have hc : ‖p.2.val‖ ≤ 4 := by simpa only [mem_closedBall, dist_zero_right] using p.2.property
  change max (max |(p.1.1 : ℝ)| |(p.1.2 : ℝ)|) (‖p.2.val‖/4) = 1 ↔
    (|(p.1.1 : ℝ)| = 1 ∨ |(p.1.2 : ℝ)| = 1) ∨ ‖p.2.val‖ = 4
  constructor
  · intro he
    by_cases h : max |(p.1.1 : ℝ)| |(p.1.2 : ℝ)| ≤ ‖p.2.val‖/4
    · rw [max_eq_right h] at he
      exact Or.inr (by linarith)
    · rw [max_eq_left (le_of_not_ge h)] at he
      by_cases h' : |(p.1.1 : ℝ)| ≤ |(p.1.2 : ℝ)|
      · exact Or.inl (Or.inr (by rwa [max_eq_right h'] at he))
      · exact Or.inl (Or.inl (by rwa [max_eq_left (le_of_not_ge h')] at he))
  · rintro ((h | h) | h)
    · rw [h, max_eq_left hb, max_eq_left (by linarith)]
    · rw [h, max_eq_right ha, max_eq_left (by linarith)]
    · rw [h]
      norm_num only [show (4 : ℝ)/4 = 1 from by norm_num]
      exact max_eq_right (max_le ha hb)

private def ambientCoordinates : C(Space2,Fin 4 → ℝ) :=
  ⟨fun p => (indexTwoBlockHomeomorph p).val,
    continuous_subtype_val.comp indexTwoBlockHomeomorph.continuous⟩
private theorem ambientCoordinates_injective : Injective ambientCoordinates :=
  Subtype.val_injective.comp indexTwoBlockHomeomorph.injective

private def diskIndexTwoFamily : C(originalIndexTwoNeighborhood × unitInterval ×
    ClosedDisk (Fin 4 → ℝ),Fin 4 → ℝ) :=
  ambientCoordinates.comp ⟨fun q =>
    (originalIndexTwoDeformation (q.1,q.2.1)).val (source2DiskHomeomorph.symm q.2.2),
    continuous_eval.comp
      ((continuous_subtype_val.comp (originalIndexTwoDeformation.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).prodMk
          (source2DiskHomeomorph.symm.continuous.comp (continuous_snd.comp continuous_snd)))⟩

private theorem diskIndexTwoFamily_injective (p : originalIndexTwoNeighborhood) (t : unitInterval) :
    Injective (fun x => diskIndexTwoFamily (p,t,x)) :=
  ambientCoordinates_injective.comp ((originalIndexTwoDeformation (p,t)).property.1.comp
    source2DiskHomeomorph.symm.injective)

private theorem diskIndexTwoFamily_fixed (p : originalIndexTwoNeighborhood) (t : unitInterval)
    (x : ClosedDisk (Fin 4 → ℝ)) (hx : x ∈ diskBoundary) :
    diskIndexTwoFamily (p,t,x) = diskIndexTwoFamily (p,0,x) := by
  have hb : source2DiskHomeomorph.symm x ∈ sourceBoundary2 :=
    (source2DiskHomeomorph_boundary _).mp (by simpa using hx)
  change ambientCoordinates ((originalIndexTwoDeformation (p,t)).val _) =
    ambientCoordinates ((originalIndexTwoDeformation (p,0)).val _)
  rw [originalIndexTwoDeformation_zero,
    originalIndexTwoDeformation_sourceBoundary2 p t hb]

/-- Real source reparametrization of the accepted actual Ψ₂, on the same Source2. -/
def indexTwoSourceReparametrization (p : originalIndexTwoNeighborhood) (t : unitInterval) :
    Source2 ≃ₜ Source2 :=
  (source2DiskHomeomorph.trans (diskSourceReparametrization diskIndexTwoFamily
    diskIndexTwoFamily_injective diskIndexTwoFamily_fixed p t)).trans source2DiskHomeomorph.symm

theorem indexTwoSourceReparametrization_formula (p : originalIndexTwoNeighborhood)
    (t : unitInterval) (x : Source2) :
    p.val.val (indexTwoSourceReparametrization p t x) =
      (originalIndexTwoDeformation (p,t)).val x := by
  apply ambientCoordinates_injective
  have he := diskSourceReparametrization_formula diskIndexTwoFamily
    diskIndexTwoFamily_injective diskIndexTwoFamily_fixed p t (source2DiskHomeomorph x)
  change ambientCoordinates ((originalIndexTwoDeformation (p,0)).val
    (source2DiskHomeomorph.symm
      ((diskSourceReparametrization diskIndexTwoFamily diskIndexTwoFamily_injective
        diskIndexTwoFamily_fixed p t) (source2DiskHomeomorph x)))) =
    ambientCoordinates ((originalIndexTwoDeformation (p,t)).val
      (source2DiskHomeomorph.symm (source2DiskHomeomorph x))) at he
  simpa only [indexTwoSourceReparametrization,Homeomorph.trans_apply,
    originalIndexTwoDeformation_zero,source2DiskHomeomorph.symm_apply_apply] using he

theorem continuous_indexTwoSourceReparametrization : Continuous
    (fun q : originalIndexTwoNeighborhood × unitInterval × Source2 =>
      indexTwoSourceReparametrization q.1 q.2.1 q.2.2) :=
  source2DiskHomeomorph.symm.continuous.comp
    ((continuous_diskSourceReparametrization diskIndexTwoFamily diskIndexTwoFamily_injective
      diskIndexTwoFamily_fixed).comp (continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk
          (source2DiskHomeomorph.continuous.comp (continuous_snd.comp continuous_snd)))))

theorem continuous_indexTwoSourceReparametrization_symm : Continuous
    (fun q : originalIndexTwoNeighborhood × unitInterval × Source2 =>
      (indexTwoSourceReparametrization q.1 q.2.1).symm q.2.2) :=
  source2DiskHomeomorph.symm.continuous.comp
    ((continuous_diskSourceReparametrization_symm diskIndexTwoFamily diskIndexTwoFamily_injective
      diskIndexTwoFamily_fixed).comp (continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk
          (source2DiskHomeomorph.continuous.comp (continuous_snd.comp continuous_snd)))))

theorem indexTwoSourceReparametrization_zero (p : originalIndexTwoNeighborhood) :
    indexTwoSourceReparametrization p 0 = Homeomorph.refl Source2 := by
  apply Homeomorph.ext
  intro x
  apply p.val.property.1
  simpa using indexTwoSourceReparametrization_formula p 0 x

theorem indexTwoSourceReparametrization_boundary (p : originalIndexTwoNeighborhood)
    (t : unitInterval) (x : Source2) (hx : x ∈ sourceBoundary2) :
    indexTwoSourceReparametrization p t x = x := by
  apply p.val.property.1
  exact (indexTwoSourceReparametrization_formula p t x).trans
    (originalIndexTwoDeformation_sourceBoundary2 p t hx)

theorem indexTwoSourceReparametrization_inclusion (t : unitInterval) :
    indexTwoSourceReparametrization
      ⟨inclusionEmbedding2,inclusion_mem_originalIndexTwoNeighborhood⟩ t = Homeomorph.refl Source2 := by
  apply Homeomorph.ext
  intro x
  apply inclusionEmbedding2.property.1
  simpa using indexTwoSourceReparametrization_formula
    ⟨inclusionEmbedding2,inclusion_mem_originalIndexTwoNeighborhood⟩ t x

end EdwardsKirbyFiniteGluing
