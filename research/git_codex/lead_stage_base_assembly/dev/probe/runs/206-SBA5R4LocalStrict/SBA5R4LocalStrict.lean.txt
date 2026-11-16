import SBA5R4LocalTransition
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff
namespace Poincare4D.SBA5.R4
open ThreeStageSmoothAtlas SmoothStageLead ParentCollarLead
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open InteriorHalfSpace (E4)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem local_zero_radii_inside (σ : ℝ) (hσ : |σ| < portRadius-normalRadius) :
    0 < collarRadius1 0 σ ∧ collarRadius1 0 σ < portRadius ∧
    0 < collarRadius2 0 σ ∧ collarRadius2 0 σ < portRadius := by
  simp only [collarRadius1,collarRadius2,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq_eq_abs,sub_zero]
  norm_num [normalRadius,portRadius] at *
  rcases le_total 0 σ with h|h
  · rw [abs_of_nonneg h] at *; exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rw [abs_of_nonpos h] at *; exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem common_strict_local (P : ParentCollarR2 sign k N) (τ : ℝ) (q : Ambient)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε) (hz : q.1.im = 0)
    (hl : P.η₀ < q.1.re) (hu : q.1.re < 1/2-P.η₀)
    (e : SBase.Chart sign) (he : R2.A1Shape sign e) : HasCommonBoundaryChart P τ e (P.G q) := by
  let c := collarCoordR (sign k) P.lam (toCollar q)
  let σ := c.2.1
  let α := c.2.2.1
  let β := c.2.2.2
  have hσ : |σ| < portRadius-normalRadius := strict_local_boundary_sigma_lt P q hq hz hl hu
  let R := localParentCoordinates P α β
  let W : Set E4 := {y | y 0 < 1 ∧ |y 1-σ| < 1 ∧ |y 2| < Real.pi ∧ |y 3| < Real.pi ∧
    0 < collarRadius1 (y 0) (y 1) ∧ collarRadius1 (y 0) (y 1) < portRadius ∧
    0 < collarRadius2 (y 0) (y 1) ∧ collarRadius2 (y 0) (y 1) < portRadius}
  have hc₁ : Continuous (fun y : E4 => collarRadius1 (y 0) (y 1)) := by unfold collarRadius1; fun_prop
  have hc₂ : Continuous (fun y : E4 => collarRadius2 (y 0) (y 1)) := by unfold collarRadius2; fun_prop
  have h0 : Continuous (fun y : E4 => y 0) := by fun_prop
  have h1 : Continuous (fun y : E4 => |y 1-σ|) := by fun_prop
  have h2 : Continuous (fun y : E4 => |y 2|) := by fun_prop
  have h3 : Continuous (fun y : E4 => |y 3|) := by fun_prop
  have hW : IsOpen W := by
    exact (isOpen_lt h0 continuous_const).inter
      ((isOpen_lt h1 continuous_const).inter
      ((isOpen_lt h2 continuous_const).inter
      ((isOpen_lt h3 continuous_const).inter
      ((isOpen_lt continuous_const hc₁).inter
      ((isOpen_lt hc₁ continuous_const).inter
      ((isOpen_lt continuous_const hc₂).inter (isOpen_lt hc₂ continuous_const)))))))
  have hRq : R q = !₂[0,σ,0,0] := by
    ext i
    fin_cases i <;> simp [R,localParentCoordinates,c,σ,α,β,collarCoordR,toCollar,hz]
  have hqW : R q ∈ W := by
    rw [hRq]
    simpa [W,Real.pi_pos] using (local_zero_radii_inside σ hσ)
  have hRn : ∀ᶠ r : Ambient in 𝓝 q, R r ∈ W :=
    (local_parent_coordinates_smooth P α β q hq).continuousAt.eventually (hW.mem_nhds hqW)
  have hpn : ∀ᶠ r : Ambient in 𝓝 q, P.η₀ < r.1.re ∧ r.1.re < 1/2-P.η₀ :=
    (Complex.continuous_re.comp continuous_fst).continuousAt.eventually (isOpen_Ioo.mem_nhds ⟨hl,hu⟩)
  have hn : ∀ᶠ r : Ambient in 𝓝 q, (P.η₀ < r.1.re ∧ r.1.re < 1/2-P.η₀) ∧ R r ∈ W := hpn.and hRn
  obtain ⟨V,hsub,hV,hqV⟩ := mem_nhds_iff.mp hn
  obtain ⟨U,hU,hcover,hcompat⟩ := local_plumbing_compat_on_window P q.1.re σ 1 α β hσ (by norm_num) V hV (by
    intro r hv _
    obtain ⟨hp,hw⟩ := hsub hv
    refine ⟨hp.1.le,hp.2.le,?_⟩
    intro u hu
    change u.val ∈ W
    rw [hu]
    exact hw)
  have hxU : P.G q ∈ U := hcover q ⟨hq,by simp [phaseWindow]⟩ hqV
  let u : H4 := ⟨R q,by change 0 ≤ -q.1.im; simp [hz]⟩
  have hdom : u ∈ SBase.plumbingDomain σ 1 := hqW
  have hds := (local_parent_plumbing_identity P σ 1 α β hσ (by norm_num) q hq hl.le hu.le u hdom rfl).1
  apply common_boundary_from_centered_phase P τ e q hq
  exact common_from_model_neighborhood P q.1.re _ e _ (parent_center_source P q hq) hds U hU hxU
    hcompat (plumbing_compat_shape k σ 1 α β hσ (by norm_num) e he)
end Poincare4D.SBA5.R4
