import ChildBoundaryLocalPieces

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualChildBoundaryPieceCover
open Set Metric Function Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily FIndex fSrc fMap fVal)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualTruncatedThirdCoreIncidence (truncC3Map)
open DifferentialGeometry.Topology (loopCircle)

/-- A finite family of positive widths has a common positive lower bound. -/
theorem finite_width {α : Type*} (s : Finset α) (r : α → ℝ) (hr : ∀ a ∈ s, 0 < r a) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ a ∈ s, η ≤ r a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1/2, by norm_num, by norm_num, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨η, hη, hη1, hηr⟩ := ih (fun b hb => hr b (Finset.mem_insert_of_mem hb))
    refine ⟨min η (r a/2), lt_min hη (by linarith [hr a (Finset.mem_insert_self a s)]),
      lt_of_le_of_lt (min_le_left _ _) hη1, ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact le_trans (min_le_right _ _) (by linarith [hr b (Finset.mem_insert_self b s)])
    · exact le_trans (min_le_left _ _) (hηr b hb)

/-- Every nonzero complex source point has an angle in the compact interval [0,1]. -/
theorem polar_angle (z : ℂ) (hz : 0 < ‖z‖) :
    ∃ τ ∈ Icc (0 : ℝ) 1, ‖z‖ • eArg τ = z := by
  let u : Circle := ⟨‖z‖⁻¹ • z, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hz.ne']⟩
  let x : loopCircle := (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm u
  let τ : ℝ := (AddCircle.equivIco 1 0 x : ℝ)
  have hτ : τ ∈ Ico (0 : ℝ) 1 := by simpa [τ] using (AddCircle.equivIco 1 0 x).2
  have hco : (τ : loopCircle) = x := (AddCircle.equivIco 1 0).symm_apply_apply x
  have he : eArg τ = (u : ℂ) := by
    rw [← phase_eq_eArg, hco]
    exact congrArg (fun p : Circle => (p : ℂ)) ((AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).apply_symm_apply u)
  refine ⟨τ, ⟨hτ.1, hτ.2.le⟩, ?_⟩
  rw [he]
  change ‖z‖ • (‖z‖⁻¹ • z) = z
  rw [smul_smul, mul_inv_cancel₀ hz.ne', one_smul]

/-- The entire original child annulus, with a uniform positive width, has a finite smooth image cover. -/
theorem childBoundaryPieceCoverTarget_holds : childBoundaryPieceCoverTarget := by
  intro T _hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  classical
  choose r hr hrs e K he hK hcover using fun a : Icc (0 : ℝ) 1 => local_piece T w a.1 a.2
  let U : Icc (0 : ℝ) 1 → Set ℝ := fun a => {τ | |τ-a.1| < r a}
  have ho (a : Icc (0 : ℝ) 1) : IsOpen (U a) :=
    isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const
  have hU : Icc (0 : ℝ) 1 ⊆ ⋃ a, U a := by
    intro τ hτ
    exact mem_iUnion.mpr ⟨⟨τ, hτ⟩, by change |τ-τ| < r ⟨τ,hτ⟩; simpa using hr ⟨τ,hτ⟩⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover U ho hU
  obtain ⟨η, hη, hη1, hηr⟩ := finite_width s r (fun a _ => hr a)
  let E := Fintype.equivFin s
  let a : Fin (Fintype.card s) → Icc (0 : ℝ) 1 := fun i => (E.symm i).1
  refine ⟨η, hη, by linarith [radius_four T w], Fintype.card s,
    (fun i => e (a i)), (fun i => K (a i)), (fun i => he (a i)), (fun i => hK (a i)), ?_⟩
  intro z hz
  have hn : ‖(z : ℂ)‖ ≤ R T w := mem_closedBall_zero_iff.mp z.2
  have hn0 : 0 < ‖(z : ℂ)‖ := by linarith [radius_four T w]
  obtain ⟨τ, hτ, hpolar⟩ := polar_angle (z : ℂ) hn0
  obtain ⟨b, hbs, hτb⟩ := mem_iUnion₂.mp (hs hτ)
  let d := R T w - ‖(z : ℂ)‖
  have hd0 : 0 ≤ d := sub_nonneg.mpr hn
  have hdη : d ≤ η := by dsimp [d]; linarith
  have hpoint : (R T w-d) • eArg τ = (z : ℂ) := by
    dsimp [d]
    simpa only [sub_sub_cancel, Complex.real_smul] using hpolar
  have hmem : (R T w-d) • eArg τ ∈ closedBall (0 : ℂ) (R T w) := hpoint ▸ z.2
  have hc := hcover b τ d hτb ⟨hd0, le_trans hdη (hηr b hbs)⟩ hmem
  have heq : (⟨(R T w-d) • eArg τ, hmem⟩ : FiniteKinkCore.SourceDisk (T.kinkCount 2 w)) = z := Subtype.ext hpoint
  rw [heq] at hc
  refine ⟨E ⟨b, hbs⟩, ?_⟩
  simpa only [a, Equiv.symm_apply_apply] using hc
end Poincare4D.ActualChildBoundaryPieceCover
