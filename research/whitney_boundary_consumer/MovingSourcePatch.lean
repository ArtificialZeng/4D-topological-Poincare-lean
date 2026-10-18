import ActualBoundaryBands
import SingularWhitneyMove

/-! Construct the actual moving source patch from the original surface chart.
The reference patch is explicitly identified with an open plane rectangle;
one radius simultaneously protects the chart, band, and real parameters. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.WhitneyBoundaryConsumer
open Set Filter Metric Topology Function
open CleanArcRealization WhitneyBoundaryRealization
open CoreReembedding.SingularWhitneyMove ReferenceWhitneyIsotopy

def patchCoordinates {η : ℝ} (y : Patch η) : Plane := ⟨y.val 0, y.val 2⟩

def patchRectangle (η : ℝ) : Set Plane :=
  {z | z.re ^ 2 < (1 + η) ^ 2 ∧ |z.im| < η}

private theorem patch_properties {η : ℝ} (y : Patch η) :
    y.val 1 = 0 ∧ y.val 3 = 0 ∧ patchCoordinates y ∈ patchRectangle η := by
  have h1 : y.val 1 = 0 := by simpa [coordN] using y.property.1.1
  have h3 : y.val 3 = 0 := by simpa [coordN] using y.property.1.2 3 (by omega)
  refine ⟨h1, h3, ?_, ?_⟩
  · simpa [patchCoordinates, coordN, h1] using y.property.2.1
  · simpa [patchCoordinates, coordN] using y.property.2.2.2 2 (by omega)

private def rectanglePoint (η : ℝ) (hη : 0 < η) (z : patchRectangle η) : Patch η :=
  ⟨![z.val.re, 0, z.val.im, 0], by
    constructor
    · constructor
      · simp [coordN]
      · intro j hj
        by_cases hj4 : j < 4
        · have hj3 : j = 3 := by omega
          subst j
          simp [coordN]
        · simp [coordN, hj4]
    · refine ⟨?_, ?_, ?_⟩
      · simpa [coordN] using z.property.1
      · simpa [coordN] using hη
      · intro j hj
        by_cases hj4 : j < 4
        · have hj23 : j = 2 ∨ j = 3 := by omega
          rcases hj23 with rfl | rfl
          · simpa [coordN] using z.property.2
          · simpa [coordN] using hη
        · simpa [coordN, hj4] using hη⟩

def patchHomeomorph (η : ℝ) (hη : 0 < η) : Patch η ≃ₜ patchRectangle η where
  toFun y := ⟨patchCoordinates y, (patch_properties y).2.2⟩
  invFun := rectanglePoint η hη
  left_inv y := by
    apply Subtype.ext
    funext i
    have h := patch_properties y
    fin_cases i <;> simp [rectanglePoint, patchCoordinates, h.1, h.2.1]
  right_inv z := by
    apply Subtype.ext
    apply Complex.ext <;> rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hr : Continuous (fun y : Patch η => y.val 0) :=
      (continuous_apply 0).comp continuous_subtype_val
    have hi : Continuous (fun y : Patch η => y.val 2) :=
      (continuous_apply 2).comp continuous_subtype_val
    convert (Complex.continuous_ofReal.comp hr).add
      ((Complex.continuous_ofReal.comp hi).mul
        (continuous_const : Continuous (fun _ : Patch η => Complex.I))) using 1
    funext y
    apply Complex.ext <;> simp [patchCoordinates]
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop

theorem isOpenEmbedding_patchCoordinates (η : ℝ) (hη : 0 < η) :
    IsOpenEmbedding (patchCoordinates (η := η)) := by
  have hrect : IsOpen (patchRectangle η) :=
    (isOpen_lt (Complex.continuous_re.pow 2) continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  exact hrect.isOpenEmbedding_subtypeVal.comp (patchHomeomorph η hη).isOpenEmbedding

private theorem exists_patch_in_open (O : Set Plane) (hO : IsOpen O)
    (hsegment : Complex.ofReal '' Icc (-1 : ℝ) 1 ⊆ O) :
    ∃ a > 0, ∀ η : ℝ, 0 < η → η ≤ a → ∀ y : Patch η, patchCoordinates y ∈ O := by
  let K : Set Plane := Complex.ofReal '' Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  obtain ⟨r, hr, hinside⟩ := hK.exists_cthickening_subset_open hO hsegment
  refine ⟨r / 3, by positivity, ?_⟩
  intro η hη hηa y
  have hp := (patch_properties y).2.2
  have hx : |y.val 0| < 1 + η :=
    abs_lt_of_sq_lt_sq hp.1 (by linarith)
  have hy : |y.val 2| < η := hp.2
  have hclose (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1)
      (hd : |y.val 0 - t| ≤ η) : patchCoordinates y ∈ O := by
    apply hinside
    apply mem_cthickening_of_dist_le (patchCoordinates y) (t : Plane) r K ⟨t, ht, rfl⟩
    rw [dist_eq_norm]
    calc
      ‖patchCoordinates y - (t : Plane)‖ ≤ |y.val 0 - t| + |y.val 2| := by
        simpa [patchCoordinates] using
          Complex.norm_le_abs_re_add_abs_im (patchCoordinates y - (t : Plane))
      _ ≤ 2 * η := by linarith
      _ ≤ r := by linarith
  by_cases hlo : y.val 0 < -1
  · apply hclose (-1) (by norm_num)
    rw [abs_of_neg (by linarith : y.val 0 - (-1) < 0)]
    linarith [(abs_lt.mp hx).1]
  · by_cases hhi : 1 < y.val 0
    · apply hclose 1 (by norm_num)
      rw [abs_of_pos (by linarith : 0 < y.val 0 - 1)]
      linarith [(abs_lt.mp hx).2]
    · apply hclose (y.val 0) ⟨by linarith, by linarith⟩
      simpa using hη.le

/-- One actual shrinking works for every sufficiently small reference patch.
The source map is the original chart inverse, not an assumed embedding. -/
theorem exists_moving_source_patch {N : Type*} [TopologicalSpace N]
    (b : OpenPartialHomeomorph N Plane)
    (hbt : ∀ t ∈ Icc (-1 : ℝ) 1, (t : Plane) ∈ b.target)
    (U : Set FourSpace) (hU : IsOpen U) (hMU : movingZero ⊆ U)
    (J : Set ℝ) (hJ : IsOpen J) (hIJ : Icc (-1 : ℝ) 1 ⊆ J) :
    ∃ a > 0, ∀ η : ℝ, 0 < η → η ≤ a →
    ∃ j : Patch η → N, IsOpenEmbedding j ∧
      (∀ y, j y ∈ b.source) ∧
      (∀ y, b (j y) = (⟨y.val 0, y.val 2⟩ : Plane)) ∧
      (∀ y, j y = b.symm (⟨y.val 0, y.val 2⟩ : Plane)) ∧
      (∀ y : Patch η, ((y.val 0 : Plane), (y.val 2 : Plane)) ∈ U) ∧
      (∀ y : Patch η, y.val 0 ∈ J) := by
  let physical : Plane → FourSpace := fun z => ((z.re : Plane), (z.im : Plane))
  have hphysical : Continuous physical :=
    (Complex.continuous_ofReal.comp Complex.continuous_re).prodMk
      (Complex.continuous_ofReal.comp Complex.continuous_im)
  let O : Set Plane := b.target ∩ ((Complex.re ⁻¹' J) ∩ physical ⁻¹' U)
  have hO : IsOpen O := b.open_target.inter
    ((hJ.preimage Complex.continuous_re).inter (hU.preimage hphysical))
  have hsegment : Complex.ofReal '' Icc (-1 : ℝ) 1 ⊆ O := by
    rintro z ⟨t, ht, rfl⟩
    refine ⟨hbt t ht, ?_, ?_⟩
    · exact hIJ ht
    · exact hMU ⟨t, ht, rfl⟩
  obtain ⟨a, ha, hsmall⟩ := exists_patch_in_open O hO hsegment
  refine ⟨a, ha, ?_⟩
  intro η hη hηa
  have hmem (y : Patch η) : patchCoordinates y ∈ O := hsmall η hη hηa y
  let q : Patch η → b.target := fun y => ⟨patchCoordinates y, (hmem y).1⟩
  have hq : IsOpenEmbedding q :=
    Topology.IsOpenEmbedding.of_comp q b.open_target.isOpenEmbedding_subtypeVal
      (isOpenEmbedding_patchCoordinates η hη)
  let j : Patch η → N := fun y => b.symm (patchCoordinates y)
  have hj : IsOpenEmbedding j := b.symm.isOpenEmbedding_restrict.comp hq
  refine ⟨j, hj, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    exact b.map_target (hmem y).1
  · intro y
    exact b.right_inv (hmem y).1
  · intro y
    rfl
  · intro y
    exact (hmem y).2.2
  · intro y
    exact (hmem y).2.1

end Poincare4D.WhitneyBoundaryConsumer
