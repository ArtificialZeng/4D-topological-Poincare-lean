import R11FGeometry
import MarkedDiskGeometry

noncomputable section

namespace Poincare4D.R11F

open Set Function Topology Metric
open ReferenceWhitneyIsotopy
open ActualAdaptedWhitneyMove (standard_A_iff standard_B_iff)

private def halfDisk : Set ℂ := closedBall 0 1 ∩ {z | 0 ≤ z.im}

private theorem halfDisk_closed : IsClosed halfDisk :=
  isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_im)

private theorem halfDisk_interior :
    interior halfDisk = ball 0 1 ∩ {z | 0 < z.im} := by
  rw [halfDisk, interior_inter, interior_closedBall _ one_ne_zero]
  congr 1
  let e := Complex.equivRealProdCLM.toHomeomorph
  have he : {z : ℂ | 0 ≤ z.im} = e ⁻¹' ((univ : Set ℝ) ×ˢ Ici 0) := by
    ext z
    simp [e]
  rw [he]
  rw [← e.preimage_interior, interior_prod_eq, interior_univ, interior_Ici]
  ext z
  simp [e]

private theorem halfDisk_frontier :
    frontier halfDisk = {z : ℂ | z ∈ halfDisk ∧ (z.im = 0 ∨ ‖z‖ = 1)} := by
  rw [frontier, halfDisk_closed.closure_eq, halfDisk_interior]
  ext z
  change (z ∈ halfDisk ∧ ¬ (z ∈ ball 0 1 ∧ 0 < z.im)) ↔ _
  have hball : z ∈ ball (0 : ℂ) 1 ↔ ‖z‖ < 1 := mem_ball_zero_iff
  rw [hball]
  constructor
  · rintro ⟨hz,h⟩
    have hn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz.1
    have hi : 0 ≤ z.im := hz.2
    exact ⟨hz, by rcases lt_or_eq_of_le hi with hi | hi
                  · exact Or.inr (le_antisymm hn (le_of_not_gt (fun ht => h ⟨ht,hi⟩)))
                  · exact Or.inl hi.symm⟩
  · rintro ⟨hz,hi | hn⟩
    · exact ⟨hz,fun h => (lt_irrefl _) (hi ▸ h.2)⟩
    · exact ⟨hz,fun h => (lt_irrefl _) (hn ▸ h.1)⟩

private theorem halfDisk_straightening :
    ∃ e : ℂ ≃ₜ ℂ, e '' halfDisk = closedBall 0 1 ∧ e '' frontier halfDisk = sphere 0 1 := by
  have hconv : Convex ℝ halfDisk := (convex_closedBall 0 1).inter
    (convex_halfSpace_ge Complex.imCLM.isLinear 0)
  have hne : (interior halfDisk).Nonempty := by
    rw [halfDisk_interior]
    refine ⟨((1 / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      norm_num
    · norm_num [Complex.mul_im]
  have hb : Bornology.IsBounded halfDisk := Metric.isBounded_closedBall.subset inter_subset_left
  obtain ⟨e,_,hball,hfront⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne hb
  rw [halfDisk_closed.closure_eq] at hball
  exact ⟨e,hball,hfront⟩

private def merge : (ℂ × ℂ) ≃ₜ Standard where
  toFun v := ![v.1.re, v.1.im, v.2.re, v.2.im]
  invFun y := (⟨y 0,y 1⟩,⟨y 2,y 3⟩)
  left_inv := by rintro ⟨⟨x₀,x₁⟩,⟨x₂,x₃⟩⟩; rfl
  right_inv := by intro y; funext i; fin_cases i <;> rfl
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact Complex.continuous_re.comp continuous_fst
    · exact Complex.continuous_im.comp continuous_fst
    · exact Complex.continuous_re.comp continuous_snd
    · exact Complex.continuous_im.comp continuous_snd
  continuous_invFun := by
    apply Continuous.prodMk
    · change Continuous (fun y : Standard => Complex.equivRealProdCLM.symm (y 0,y 1))
      exact Complex.equivRealProdCLM.symm.continuous.comp
        ((continuous_apply (0 : Fin 4)).prodMk (continuous_apply 1))
    · change Continuous (fun y : Standard => Complex.equivRealProdCLM.symm (y 2,y 3))
      exact Complex.equivRealProdCLM.symm.continuous.comp
        ((continuous_apply (2 : Fin 4)).prodMk (continuous_apply 3))

private theorem half_disk_read (z : ℂ) :
    merge (z,0) ∈ referenceDisk ↔ z ∈ halfDisk := by
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
  change z.re ^ 2 + z.im ^ 2 ≤ 1 ∧ 0 ≤ z.im ∧ (0 : ℝ) = 0 ∧ (0 : ℝ) = 0 ↔ _
  rw [← hn]
  change (_ ∧ _ ∧ _ ∧ _) ↔ (z ∈ closedBall (0 : ℂ) 1 ∧ 0 ≤ z.im)
  rw [mem_closedBall_zero_iff]
  simp only [and_self, and_true]
  constructor <;> intro h <;> exact ⟨by nlinarith [h.1, norm_nonneg z], h.2⟩

private theorem half_frontier_read (z : ℂ) :
    merge (z,0) ∈ referenceDisk ∩ (modelD ∪ modelA) ↔ z ∈ frontier halfDisk := by
  rw [mem_inter_iff, half_disk_read, mem_union, standard_A_iff, standard_B_iff, halfDisk_frontier]
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
  change (z ∈ halfDisk ∧ (z.im = 0 ∧ (0 : ℝ) = 0 ∨
    z.re ^ 2 + z.im ^ 2 = 1 ∧ (0 : ℝ) = 0)) ↔ z ∈ halfDisk ∧ (z.im = 0 ∨ ‖z‖ = 1)
  simp only [and_true]
  rw [← hn]
  constructor
  · intro h
    exact ⟨h.1, h.2.imp id (fun h => by nlinarith [norm_nonneg z])⟩
  · intro h
    exact ⟨h.1, h.2.imp id (fun h => by rw [h, one_pow])⟩

private theorem reference_disk_zero_dense (y : Standard) (hy : y ∈ referenceDisk) :
    ∃ z : ℂ, merge (z,0) = y := by
  refine ⟨⟨y 0,y 1⟩, ?_⟩
  change _ ∧ _ ∧ y 2 = 0 ∧ y 3 = 0 at hy
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact hy.2.2.1.symm
  · exact hy.2.2.2.symm

/-- An actual Whitney disk model, with a global normal product. The boundary
is exactly the intersection with the two sheet models, and the first and
second normal coordinate read separately on the entire product. -/
theorem reference_disk_model :
    ∃ e : (ℂ × ℂ) ≃ₜ Standard,
      (fun z : ℂ => e (z,0)) '' closedBall 0 1 = referenceDisk ∧
      (fun z : ℂ => e (z,0)) '' sphere 0 1 = referenceDisk ∩ (modelD ∪ modelA) ∧
      ∀ z w : ℂ, coordN (e (z,w)) 2 = w.re ∧ coordN (e (z,w)) 3 = w.im := by
  obtain ⟨h,hball,hboundary⟩ := halfDisk_straightening
  let e := (h.symm.prodCongr (Homeomorph.refl ℂ)).trans merge
  have hset (z : ℂ) : z ∈ closedBall (0 : ℂ) 1 ↔ h.symm z ∈ halfDisk := by
    rw [← hball,h.image_eq_preimage_symm]
    rfl
  have hfront (z : ℂ) : z ∈ sphere (0 : ℂ) 1 ↔ h.symm z ∈ frontier halfDisk := by
    rw [← hboundary,h.image_eq_preimage_symm]
    rfl
  refine ⟨e,?_,?_,fun _ _ => ⟨rfl,rfl⟩⟩
  · ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (half_disk_read _).2 ((hset z).1 hz)
    · intro hy
      obtain ⟨z,hz⟩ := reference_disk_zero_dense y hy
      refine ⟨h z,(hset _).2 ?_,?_⟩
      · rw [h.symm_apply_apply]
        exact (half_disk_read _).1 (hz ▸ hy)
      · change merge (h.symm (h z),0) = y
        rw [h.symm_apply_apply, hz]
  · ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (half_frontier_read _).2 ((hfront z).1 hz)
    · intro hy
      obtain ⟨z,hz⟩ := reference_disk_zero_dense y hy.1
      refine ⟨h z,(hfront _).2 ?_,?_⟩
      · rw [h.symm_apply_apply]
        exact (half_frontier_read _).1 (hz ▸ hy)
      · change merge (h.symm (h z),0) = y
        rw [h.symm_apply_apply, hz]

end Poincare4D.R11F
