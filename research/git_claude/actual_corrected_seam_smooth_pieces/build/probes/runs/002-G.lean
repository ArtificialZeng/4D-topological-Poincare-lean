import CorrectedSeamSmoothPiecesTarget
import SeamCornerLocus
import CorrectedMarkSmoothLift

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualCorrectedSeamSmoothPiecesProof
open Set Metric Topology Function
open scoped ContDiff
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualPeriodicBoundarySmoothPieces (Piece cell extension outsidePhysical)
open ActualCorrectedSeamSmoothPiecesNext

section Geometry
variable {n : ℕ} (parentSign : Fin n → Bool) (k : Fin n)

theorem firstHalf_eq (p : ℝ × ℂ) :
    firstHalf parentSign k p =
      (BoundaryPeriodicLocal.leftParameter (parentSign k) + (2 * p.1) *
          (BoundaryPeriodicLocal.rightParameter (parentSign k) - BoundaryPeriodicLocal.leftParameter (parentSign k)),
        (ExplicitFiniteGeneratorTubes.radius parentSign k / normalRadius) * p.2.re,
        (ExplicitFiniteGeneratorTubes.radius parentSign k / normalRadius) * p.2.im) := by
  simp only [firstHalf, scaled, AffineMap.lineMap_apply_ring', Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring_nf

theorem contDiff_firstHalf : ContDiff ℝ ∞ (firstHalf parentSign k) := by
  have he : firstHalf parentSign k = fun p : ℝ × ℂ =>
      (BoundaryPeriodicLocal.leftParameter (parentSign k) + (2 * p.1) *
          (BoundaryPeriodicLocal.rightParameter (parentSign k) - BoundaryPeriodicLocal.leftParameter (parentSign k)),
        (ExplicitFiniteGeneratorTubes.radius parentSign k / normalRadius) * p.2.re,
        (ExplicitFiniteGeneratorTubes.radius parentSign k / normalRadius) * p.2.im) := funext (firstHalf_eq parentSign k)
  rw [he]
  have hre : ContDiff ℝ ∞ (fun p : ℝ × ℂ => p.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ (fun p : ℝ × ℂ => p.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
  exact (contDiff_const.add ((contDiff_const.mul contDiff_fst).mul contDiff_const)).prodMk
    ((contDiff_const.mul hre).prodMk (contDiff_const.mul him))

theorem firstHalf_combo (x y : ℝ × ℂ) (a b : ℝ) (hab : a + b = 1) :
    firstHalf parentSign k (a • x + b • y) = a • firstHalf parentSign k x + b • firstHalf parentSign k y := by
  rw [firstHalf_eq, firstHalf_eq, firstHalf_eq]
  simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, smul_eq_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only
    have hb : b = 1 - a := by linarith
    subst hb
    ring
  · simp only; ring
  · simp only; ring

theorem convex_D : Convex ℝ D := (convex_Icc (0:ℝ) 1).prod (convex_closedBall (0:ℂ) normalRadius)

theorem isClosed_D : IsClosed D := isClosed_Icc.prod isClosed_closedBall

theorem piece_closed (i : Piece ⊕ Unit) : IsClosed (piece parentSign k i) := by
  rcases i with j | u
  · exact (isClosed_D.inter (isClosed_le continuous_fst continuous_const)).inter
      ((ActualPeriodicBoundarySmoothPieces.cell_closed (parentSign k) j).preimage
        (contDiff_firstHalf parentSign k).continuous)
  · exact isClosed_D.inter (isClosed_le continuous_const continuous_fst)

theorem piece_convex (i : Piece ⊕ Unit) : Convex ℝ (piece parentSign k i) := by
  rcases i with j | u
  · refine (convex_D.inter ?_).inter ?_
    · intro x hx y hy a b ha hb hab
      change (a • x + b • y).1 ≤ 1/2
      have hx' : x.1 ≤ 1/2 := hx
      have hy' : y.1 ≤ 1/2 := hy
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      nlinarith
    · intro x hx y hy a b ha hb hab
      change firstHalf parentSign k (a • x + b • y) ∈ cell (parentSign k) j
      rw [firstHalf_combo parentSign k x y a b hab]
      exact ActualPeriodicBoundarySmoothPieces.cell_convex (parentSign k) j hx hy ha hb hab
  · refine convex_D.inter ?_
    intro x hx y hy a b ha hb hab
    change 1/2 ≤ (a • x + b • y).1
    have hx' : 1/2 ≤ x.1 := hx
    have hy' : 1/2 ≤ y.1 := hy
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    nlinarith

theorem contDiff_outsideF : ContDiff ℝ ∞ (outsideF parentSign k) := by
  let A : ℝ × ℂ → ActualPeriodicBoundarySmoothPieces.Coordinates := fun p =>
    (2 - 2 * p.1, (scaled parentSign k p.2).re, (scaled parentSign k p.2).im)
  have hA : ContDiff ℝ ∞ A := by
    have hs : ContDiff ℝ ∞ (fun p : ℝ × ℂ => scaled parentSign k p.2) :=
      (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ)).const_smul
        (ExplicitFiniteGeneratorTubes.radius parentSign k / normalRadius)
    have hre : ContDiff ℝ ∞ (fun p : ℝ × ℂ => (scaled parentSign k p.2).re) := Complex.reCLM.contDiff.comp hs
    have him : ContDiff ℝ ∞ (fun p : ℝ × ℂ => (scaled parentSign k p.2).im) := Complex.imCLM.contDiff.comp hs
    exact (contDiff_const.sub (contDiff_const.mul contDiff_fst)).prodMk (hre.prodMk him)
  have hG := (ActualPeriodicBoundarySmoothPieces.outsidePhysical_contDiff (parentSign k)).comp hA
  exact (contDiff_const.add hG.fst).prodMk hG.snd

theorem physicalMap_contDiff (i : Piece ⊕ Unit) : ContDiff ℝ ∞ (physicalMap parentSign k i) := by
  rcases i with j | u
  · exact (ActualPeriodicBoundarySmoothPieces.extension_contDiff (parentSign k) j).comp (contDiff_firstHalf parentSign k)
  · exact contDiff_outsideF parentSign k

theorem pieces_cover : (⋃ i, piece parentSign k i) = D := by
  ext p
  constructor
  · rintro hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    rcases i with j | u
    · exact hi.1.1
    · exact hi.1
  · intro hp
    by_cases h : p.1 ≤ 1/2
    · have hc : firstHalf parentSign k p ∈ ⋃ j, cell (parentSign k) j := by
        rw [ActualPeriodicBoundarySmoothPieces.cells_cover]; trivial
      obtain ⟨j,hj⟩ := mem_iUnion.mp hc
      exact mem_iUnion.mpr ⟨.inl j,⟨hp,h⟩,hj⟩
    · exact mem_iUnion.mpr ⟨.inr (),hp,le_of_lt (not_le.mp h)⟩

end Geometry
end Poincare4D.ActualCorrectedSeamSmoothPiecesProof
