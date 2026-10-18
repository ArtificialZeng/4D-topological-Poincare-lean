import FiniteObstacleExitArc
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Select and normalize an actual disk exit arc. Finite source obstacles
are avoided by construction; the boundary parameter is the actual circle.
This is the source-coordinate input to whole-disk Casson clearing. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.CleanDiskExitArc
open Set Filter Metric Topology
open Poincare4D.CleanArcRealization FiniteObstacleExitArc
open scoped ContDiff Manifold

def boundaryCurve (q : ℂ) (u : ℝ) : ℂ := q*Complex.exp ((u : ℂ)*Complex.I)

theorem contDiff_boundaryCurve (q : ℂ) : ContDiff ℝ ∞ (boundaryCurve q) :=
  contDiff_const.mul (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const))

@[simp] theorem boundaryCurve_zero (q : ℂ) : boundaryCurve q 0=q := by simp [boundaryCurve]

theorem deriv_boundaryCurve_zero (q : ℂ) : deriv (boundaryCurve q) 0=q*Complex.I := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp.const_mul q
  change HasDerivAt (boundaryCurve q) (q*(Complex.exp (0*Complex.I)*(1*Complex.I))) 0 at h
  have hd : HasDerivAt (boundaryCurve q) (q*Complex.I) 0 := by
    simpa only [zero_mul,Complex.exp_zero,one_mul] using h
  exact hd.deriv

theorem norm_boundaryCurve {q : ℂ} (hq : ‖q‖=1) (u : ℝ) : ‖boundaryCurve q u‖=1 := by
  simp [boundaryCurve,Complex.norm_exp_mul_I,hq]

theorem normSq_deriv_pos {α : ℝ → ℂ} (hα : ContDiff ℝ ∞ α) {q : ℂ}
    (hq : ‖q‖=1) (hα1 : α 1=q) (hpos : 0<((deriv α 1)/q).re) :
    0<deriv (fun t : ℝ => Complex.normSq (α t)) 1 := by
  have hd : HasDerivAt α (deriv α 1) 1 := (hα.differentiable (by simp) 1).hasDerivAt
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 1 hd
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 1 hd
  have hh := ((hr.mul hr).add (hi.mul hi)).deriv
  change deriv (fun t : ℝ => Complex.normSq (α t)) 1 =
    (deriv α 1).re*(α 1).re+(α 1).re*(deriv α 1).re+
    ((deriv α 1).im*(α 1).im+(α 1).im*(deriv α 1).im) at hh
  rw [hh,hα1]
  simp only [Complex.div_re,Complex.normSq_eq_norm_sq,hq,one_pow,div_one] at hpos
  nlinarith

/-- Every finite obstacle set admits an actual source strip matching the
actual unit-circle boundary, with arbitrary interior and boundary endpoints. -/
theorem exists_finite_avoiding_source_strip (p q : ℂ) (hp : ‖p‖<1) (hq : ‖q‖=1)
    (B : Set ℂ) (hB : B.Finite) :
    ∃ c : ℝ,c≠0 ∧
    ∃ σ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ ℂ ∞,
    ∃ ε : ℝ,0<ε ∧ ContDiff ℝ ∞ (σ : ℂ → ℂ) ∧
      σ 0=p ∧ σ 1=q ∧
      (∀ u : ℝ,σ (1+(u : ℂ)*Complex.I)=boundaryCurve q (c*u)) ∧
      0<deriv (fun t : ℝ => Complex.normSq (σ (t : ℂ))) 1 ∧
      (∀ t∈Ico (0 : ℝ) 1,‖σ (t : ℂ)‖<1) ∧
      (∀ t∈Icc (0 : ℝ) 1,∀ u : ℝ,|u|≤ε → (⟨t,u⟩ : ℂ)∈σ.source) ∧
      (∀ t∈Ioo (0 : ℝ) 1,‖σ (t : ℂ)‖<1 ∧ σ (t : ℂ)∉B) := by
  obtain ⟨α,hα,hαinj,hα0,hα1,hαreg,hrad,htrans,havoid⟩ :=
    exists_finite_avoiding_exit_arc p q hp hq B hB
  have hend : boundaryCurve q 0=α 1 := (boundaryCurve_zero q).trans hα1.symm
  have ht : LinearIndependent ℝ (![deriv α 1,deriv (boundaryCurve q) 0] : Fin 2 → ℂ) := by
    rwa [deriv_boundaryCurve_zero]
  obtain ⟨c,hc,σ,ε,hε,hσ,haxis,hboundary,hbox⟩ := exists_source_boundary_normalization
    hα (contDiff_boundaryCurve q) hαinj.injOn (fun t _ => hαreg t) hend ht
  have hnorm : 0<deriv (fun t : ℝ => Complex.normSq (σ (t : ℂ))) 1 := by
    have he : (fun t : ℝ => Complex.normSq (σ (t : ℂ))) = (fun t : ℝ => Complex.normSq (α t)) :=
      funext (fun t => congrArg Complex.normSq (haxis t))
    rw [he]
    exact normSq_deriv_pos hα hq hα1 hrad
  refine ⟨c,hc,σ,ε,hε,hσ,?_,?_,hboundary,hnorm,?_,hbox,?_⟩
  · exact (haxis 0).trans hα0
  · exact (haxis 1).trans hα1
  · intro t ht
    by_cases ht0 : t=0
    · subst t; rw [haxis 0,hα0]; exact hp
    · rw [haxis]
      exact (havoid t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),ht.2⟩).1
  · intro t ht
    rw [haxis]
    exact havoid t ht

/-- A genuine source partial diffeomorphism has injective actual Euclidean
Fréchet derivative, including at the selected boundary point in the extended
source chart. -/
theorem source_fderiv_injective
    (σ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ ℂ ∞) {z : ℂ} (hz : z∈σ.source) :
    Function.Injective (fderiv ℝ (σ : ℂ → ℂ) z) := by
  have h := σ.isLocalDiffeomorphAt _ _ _ hz
  let C := h.mfderivToContinuousLinearEquiv (by simp)
  let A := NormedSpace.fromTangentSpace (𝕜 := ℝ) z
  let B := NormedSpace.fromTangentSpace (𝕜 := ℝ) (σ z)
  have hc (x : ℂ) : C (A.symm x)=B.symm (fderiv ℝ (σ : ℂ → ℂ) z x) := by
    have hh := congrArg (fun L => L (A.symm x))
      (h.mfderivToContinuousLinearEquiv_coe (by simp))
    rw [mfderiv_eq_fderiv] at hh
    change C (A.symm x)=B.symm (fderiv ℝ (σ : ℂ → ℂ) z (A (A.symm x))) at hh
    simpa only [A.apply_symm_apply] using hh
  intro x y hxy
  apply A.symm.injective
  apply C.injective
  rw [hc,hc,hxy]

/-- Actual disk data produce the clean regular embedded ambient arc and its
full central fibers in the entire closed disk. Only finite interior
intersections and finite exceptional self-fibers are supplied, not an arc.
The ambient parametrization is the actual original disk composed with the
constructed source diffeomorphism. -/
theorem exists_clean_disk_source_strip {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (δ : ℂ → A) (hδ : ContDiff ℝ ∞ δ)
    (hδimm : ∀ z,‖z‖≤1 → Function.Injective (fderiv ℝ δ z))
    (S : Set A) (hintersections : {z : ℂ | ‖z‖<1 ∧ δ z∈S}.Finite)
    (E : Set ℂ) (hE : E.Finite)
    (hunique : ∀ z,‖z‖≤1 → z∉E → ∀ w,‖w‖≤1 → δ w=δ z → w=z)
    (p q : ℂ) (hp : ‖p‖<1) (hq : ‖q‖=1) (hpE : p∉E) (hqE : q∉E) :
    ∃ c : ℝ,c≠0 ∧
    ∃ σ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ ℂ ∞,
    ∃ ε : ℝ,0<ε ∧ ContDiff ℝ ∞ (σ : ℂ → ℂ) ∧
      σ 0=p ∧ σ 1=q ∧
      (∀ u : ℝ,σ (1+(u : ℂ)*Complex.I)=boundaryCurve q (c*u)) ∧
      0<deriv (fun t : ℝ => Complex.normSq (σ (t : ℂ))) 1 ∧
      (∀ t∈Ico (0 : ℝ) 1,‖σ (t : ℂ)‖<1) ∧
      (∀ t∈Icc (0 : ℝ) 1,∀ u : ℝ,|u|≤ε → (⟨t,u⟩ : ℂ)∈σ.source) ∧
      ContDiff ℝ ∞ (δ ∘ σ) ∧
      InjOn (fun t : ℝ => δ (σ (t : ℂ))) (Icc (0 : ℝ) 1) ∧
      (∀ t∈Icc (0 : ℝ) 1,Function.Injective (fderiv ℝ (δ ∘ σ) (t : ℂ))) ∧
      (∀ t∈Ioo (0 : ℝ) 1,δ (σ (t : ℂ))∉S) ∧
      (∀ t∈Icc (0 : ℝ) 1,‖σ (t : ℂ)‖≤1 ∧ σ (t : ℂ)∉E) ∧
      (∀ w,‖w‖≤1 → ∀ t∈Icc (0 : ℝ) 1,δ w=δ (σ (t : ℂ)) → w=σ (t : ℂ)) := by
  let B : Set ℂ := {z : ℂ | ‖z‖<1 ∧ δ z∈S} ∪ E
  obtain ⟨c,hc,σ,ε,hε,hσ,hσ0,hσ1,hboundary,hnorm,hinside,hbox,havoid⟩ :=
    exists_finite_avoiding_source_strip p q hp hq B (hintersections.union hE)
  have haxis (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) : (t : ℂ)∈σ.source := by
    have hh := hbox t ht 0 (by simpa using hε.le)
    exact hh
  have hδaxis (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) :
      ‖σ (t : ℂ)‖≤1 ∧ σ (t : ℂ)∉E := by
    by_cases ht0 : t=0
    · subst t
      simpa only [Complex.ofReal_zero,hσ0] using And.intro hp.le hpE
    by_cases ht1 : t=1
    · subst t
      simpa only [Complex.ofReal_one,hσ1] using And.intro hq.le hqE
    have hi : t∈Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),lt_of_le_of_ne ht.2 ht1⟩
    exact ⟨(havoid t hi).1.le,fun he => (havoid t hi).2 (Or.inr he)⟩
  have hfiber (w : ℂ) (hw : ‖w‖≤1) (t : ℝ) (ht : t∈Icc (0 : ℝ) 1)
      (he : δ w=δ (σ (t : ℂ))) : w=σ (t : ℂ) :=
    hunique _ (hδaxis t ht).1 (hδaxis t ht).2 w hw he
  refine ⟨c,hc,σ,ε,hε,hσ,hσ0,hσ1,hboundary,hnorm,hinside,hbox,hδ.comp hσ,?_,?_,?_,hδaxis,hfiber⟩
  · intro s hs t ht he
    have hh := hfiber (σ (s : ℂ)) (hδaxis s hs).1 t ht he
    have hst := σ.injOn (haxis s hs) (haxis t ht) hh
    exact Complex.ofReal_injective hst
  · intro t ht
    rw [fderiv_comp (t : ℂ) (hδ.differentiable (by simp) _) (hσ.differentiable (by simp) _)]
    exact (hδimm _ (hδaxis t ht).1).comp (source_fderiv_injective σ (haxis t ht))
  · intro t ht hhit
    exact (havoid t ht).2 (Or.inl ⟨(havoid t ht).1,hhit⟩)

end Poincare4D.CoreReembedding.CleanDiskExitArc
