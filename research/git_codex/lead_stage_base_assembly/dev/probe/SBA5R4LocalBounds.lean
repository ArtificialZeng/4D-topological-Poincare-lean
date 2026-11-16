import SBA5R4OpenBound
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff
namespace Poincare4D.SBA5.R4
open ThreeStageSmoothAtlas SmoothStageLead ParentCollarLead
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open InteriorHalfSpace (E4)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem local_boundary_sigma_le (P : ParentCollarR2 sign k N) (q : Ambient)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε) (hz : q.1.im = 0)
    (hl : P.η₀ ≤ q.1.re) (hu : q.1.re ≤ 1/2-P.η₀) :
    |localParentCoordinates P 0 0 q 1| ≤ portRadius-normalRadius := by
  obtain ⟨hr,_⟩ := P.local_formula q ⟨hq.1,RevPC.parentPiece_im hq⟩ (parent_regular P hq) hl hu
  let σ := localParentCoordinates P 0 0 q 1
  have hD : (collarCoordR (sign k) P.lam (toCollar q)).1 = 0 := by simp [collarCoordR,toCollar,hz]
  have hr₁ : 0 ≤ collarRadius1 0 σ := by
    simp only [collarRadius1,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq_eq_abs,sub_zero]
    have hn : 0 ≤ normalRadius := by norm_num [normalRadius]
    linarith [neg_abs_le σ]
  have hr₂ : 0 ≤ collarRadius2 0 σ := by
    simp only [collarRadius2,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq_eq_abs,sub_zero]
    have hn : 0 ≤ normalRadius := by norm_num [normalRadius]
    linarith [le_abs_self σ]
  have hn₁ : ‖(collarRealR (sign k) P.lam (toCollar q)).1‖ = collarRadius1 0 σ := by
    change ‖collarRadius1 _ _ • (Circle.exp _ : ℂ)‖ = _
    rw [hD]
    change ‖collarRadius1 0 σ • (Circle.exp _ : ℂ)‖ = _
    rw [norm_smul,Circle.norm_coe,mul_one,Real.norm_of_nonneg hr₁]
  have hn₂ : ‖(collarRealR (sign k) P.lam (toCollar q)).2‖ = collarRadius2 0 σ := by
    change ‖collarRadius2 _ _ • (Circle.exp _ : ℂ)‖ = _
    rw [hD]
    change ‖collarRadius2 0 σ • (Circle.exp _ : ℂ)‖ = _
    rw [norm_smul,Circle.norm_coe,mul_one,Real.norm_of_nonneg hr₂]
  have hR : normalRadius ≤ portRadius := by norm_num [normalRadius,portRadius]
  have hb₁ : collarRadius1 0 σ ≤ portRadius := by
    rcases hr with h|h
    · exact hn₁ ▸ h.1
    · exact (hn₁ ▸ h.1).trans hR
  have hb₂ : collarRadius2 0 σ ≤ portRadius := by
    rcases hr with h|h
    · exact (hn₂ ▸ h.2).trans hR
    · exact hn₂ ▸ h.2
  change |σ| ≤ portRadius-normalRadius
  simp only [collarRadius1,collarRadius2,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq_eq_abs,sub_zero] at hb₁ hb₂
  norm_num [normalRadius,portRadius] at hb₁ hb₂ ⊢
  rcases le_total 0 σ with h|h
  · rw [abs_of_nonneg h] at *; linarith
  · rw [abs_of_nonpos h] at *; linarith

theorem strict_local_boundary_sigma_lt (P : ParentCollarR2 sign k N) (q : Ambient)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε) (hz : q.1.im = 0)
    (hl : P.η₀ < q.1.re) (hu : q.1.re < 1/2-P.η₀) :
    |localParentCoordinates P 0 0 q 1| < portRadius-normalRadius := by
  let F := localParentCoordinates P 0 0
  have hs := local_parent_coordinates_smooth P 0 0 q hq
  obtain ⟨A,hA⟩ := local_coordinate_derivative_invertible P 0 0 q hq
  have hd : HasFDerivAt F (A : Ambient →L[ℝ] E4) q := by
    rw [hA]
    exact (hs.differentiableAt (by simp)).hasFDerivAt
  let e := hs.toOpenPartialHomeomorph F hd (by simp)
  have hqe : q ∈ e.source := hs.mem_toOpenPartialHomeomorph_source hd (by simp)
  let V : Set Ambient := {r | P.η₀ < r.1.re ∧ r.1.re < 1/2-P.η₀ ∧
    ExplicitFiniteGeneratorTubes.radius sign k < ‖r.2‖ ∧ ‖r.2‖ < ExplicitFiniteGeneratorTubes.radius sign k+P.ε}
  have hV : IsOpen V := by
    exact (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
      ((isOpen_lt (Complex.continuous_re.comp continuous_fst) continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd.norm).inter (isOpen_lt continuous_snd.norm continuous_const)))
  have hqV : q ∈ V := ⟨hl,hu,hq.2.resolve_left (by simp only [hz,lt_self_iff_false,not_false_eq_true]),hq.1.2.1⟩
  have hopen := e.isOpen_inter_preimage_symm hV
  have hy : e q ∈ e.target ∩ e.symm ⁻¹' V := by
    refine ⟨e.map_source hqe,?_⟩
    change e.symm (e q) ∈ V
    rw [e.left_inv hqe]
    exact hqV
  apply open_slice_strict_bound _ hopen (e q) hy
  intro z hzU hz0
  let r := e.symm z
  have hrV : r ∈ V := hzU.2
  have her : e r = z := e.right_inv hzU.1
  have hr0 : r.1.im = 0 := by
    have ht := congrArg (fun y : E4 => y 0) her
    change localParentCoordinates P 0 0 r 0 = z 0 at ht
    rw [hz0] at ht
    change localParentCoordinates P 0 0 r 0 = localParentCoordinates P 0 0 q 0 at ht
    change -r.1.im = -q.1.im at ht
    rw [hz] at ht
    linarith
  have hr : r ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε :=
    ⟨⟨by simpa [hr0] using P.ε_pos,hrV.2.2.2,Or.inl (by simp [hr0])⟩,Or.inr hrV.2.2.1⟩
  have hb := local_boundary_sigma_le P r hr hr0 hrV.1.le hrV.2.1.le
  have ht := congrArg (fun y : E4 => y 1) her
  change localParentCoordinates P 0 0 r 1 = z 1 at ht
  simpa only [ht] using hb
end Poincare4D.SBA5.R4
