import SBA5R4Statements
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff
namespace Poincare4D.SBA5.R4
open ParentCollarLead ThreeStageSmoothAtlas

theorem junctionBox_isOpen (j : Bool) (δ ρ η : ℝ) : IsOpen (jBoxR2 j δ ρ η) := by
  have hx : Continuous (fun q : ℂ × ℂ => |q.1.re - jTau j|) := by fun_prop
  have hy : Continuous (fun q : ℂ × ℂ => |q.1.im|) := by fun_prop
  have hz : Continuous (fun q : ℂ × ℂ => ‖q.2‖) := by fun_prop
  have hi : Continuous (fun q : ℂ × ℂ => q.1.im) := by fun_prop
  exact (isOpen_lt hx continuous_const).inter ((isOpen_lt hy continuous_const).inter
    ((isOpen_lt hz continuous_const).inter
    ((isOpen_lt hi continuous_const).union (isOpen_lt continuous_const hz))))

theorem smooth_local_inverse {f : ℂ × ℂ → ℂ × ℂ} {q : ℂ × ℂ}
    (hf : ContDiffAt ℝ ∞ f q) (hi : (fderiv ℝ f q).IsInvertible) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ),
      (e : (ℂ × ℂ) → ℂ × ℂ) = f ∧ q ∈ e.source ∧
      ContDiffAt ℝ ∞ (e.symm : (ℂ × ℂ) → ℂ × ℂ) (f q) := by
  obtain ⟨A,hA⟩ := hi
  have hd : HasFDerivAt f (A : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) q := by
    rw [hA]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  let e := hf.toOpenPartialHomeomorph f hd (by simp)
  refine ⟨e,rfl,hf.mem_toOpenPartialHomeomorph_source hd (by simp),?_⟩
  exact hf.to_localInverse hd (by simp)

theorem certified_junction_local_inverse {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}
    (P : ParentCollarR2 sign k N) (hP : ParentJunctionCertified P) :
    ∃ ρ : ℝ, ExplicitFiniteGeneratorTubes.radius sign k + P.ε < ρ ∧ ρ < 1/16 ∧
      ∀ j q, q ∈ jBoxR2 j (ExplicitFiniteGeneratorTubes.radius sign k) ρ P.η₀ → q.1.im ≤ 0 →
      ∃ e : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ),
        (e : (ℂ × ℂ) → ℂ × ℂ) = jPolarR2 (sign k) j P.lam P.η₀ ∧ q ∈ e.source ∧
        ContDiffAt ℝ ∞ (e.symm : (ℂ × ℂ) → ℂ × ℂ)
          (jPolarR2 (sign k) j P.lam P.η₀ q) := by
  obtain ⟨ρ,hρ,hρs,h⟩ := hP
  refine ⟨ρ,hρ,hρs,?_⟩
  intro j q hq hqi
  exact smooth_local_inverse ((h j).1.contDiffAt ((junctionBox_isOpen j _ _ _).mem_nhds hq))
    ((h j).2.2.1 q ⟨hq,hqi⟩)
end Poincare4D.SBA5.R4
