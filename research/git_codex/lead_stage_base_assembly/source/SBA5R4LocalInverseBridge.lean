import SBA5R4ConeComplete
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff
namespace Poincare4D.SBA5.R4
open ThreeStageSmoothAtlas SmoothStageLead ParentCollarLead
open GlobalSelfPlumbing (Ambient)
open InteriorHalfSpace (E4)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem local_coordinate_derivative_invertible (P : ParentCollarR2 sign k N)
    (α β : ℝ) (q : Ambient)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε) :
    (fderiv ℝ (localParentCoordinates P α β) q).IsInvertible := by
  obtain ⟨Q,hQ⟩ := local_neighborhood_inverse P hq
  let M : E4 → ℝ × ℝ × ℝ × ℝ := fun y => (y 0,y 1,α+y 2,β+y 3)
  let undo : (ℝ × ℂ) × ℝ → Ambient := fun p =>
    (Complex.equivRealProdCLM.symm (p.1.1,-p.2),p.1.2)
  have hM : ContDiff ℝ ∞ M := by unfold M; fun_prop
  have hundo : ContDiff ℝ ∞ undo := by
    exact (Complex.equivRealProdCLM.symm.contDiff.comp
      (contDiff_fst.fst.prodMk contDiff_snd.neg)).prodMk contDiff_fst.snd
  have hMc (r : Ambient) : M (localParentCoordinates P α β r) =
      collarCoordR (sign k) P.lam (toCollar r) := by simp [M,localParentCoordinates]
  have hd := (Filter.Eventually.self_of_nhds hQ).2.1
  rw [← hMc] at hd
  have hgs := hundo.contDiffAt.comp _ (hd.comp _ hM.contDiffAt)
  apply derivative_invertible_of_left (by simp [Module.finrank_prod])
    (local_parent_coordinates_smooth P α β q hq) hgs
  filter_upwards [hQ] with r hr
  change undo (Q (M (localParentCoordinates P α β r))) = r
  rw [hMc,hr.2.2]
  apply Prod.ext
  · apply Complex.ext <;> simp [undo,toCollar]
  · rfl
end Poincare4D.SBA5.R4
