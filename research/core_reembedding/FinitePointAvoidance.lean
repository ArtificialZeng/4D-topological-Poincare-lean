import DoubleCutoffPerturbation
import CountableImageAvoidance

/-! Relative avoidance of an actual countable target set by one smooth disk.
The cutoff and small translation are constructed, while the original immersion
and protected germs are retained. This is a compact-core Euclidean statement. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CoreReembedding.FinitePointAvoidance
open Set Filter Metric Topology
open WhitneyGeneralPosition DoubleCutoffPerturbation
open scoped ContDiff

/-- Construct a smooth immersed disk avoiding a prescribed countable set on
its compact movable core, with arbitrary global C0/C1 control and unchanged
whole germs outside an actual compact subset of the permitted open region. -/
theorem exists_relative_avoiding_countable_set
    (δ : ℂ → Ambient) (hδ : ContDiff ℝ ∞ δ)
    {W K S : Set ℂ} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hWS : W ⊆ S) (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z))
    (B : Set Ambient) (hB : B.Countable) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧
      (∀ z, ‖g z - δ z‖ < ε) ∧
      (∀ z, ‖fderiv ℝ g z - fderiv ℝ δ z‖ < ε) ∧
      (∀ z ∈ K, g z ∉ B) ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ W ∧ ∀ z ∉ C, g =ᶠ[𝓝 z] δ := by
  classical
  let _ : Countable B := hB.to_subtype
  obtain ⟨ρ, hρ, hc, hs, hbound, hone⟩ :=
    RelativeWhitneyFilling.exists_interior_cutoff hK hW hKW
  have hzero : HasCompactSupport (fun _ : ℂ => (0 : ℝ)) := HasCompactSupport.zero
  have hzeroS : tsupport (fun _ : ℂ => (0 : ℝ)) ⊆ S := by simp
  obtain ⟨η, hη, hsmall⟩ := exists_small_immersed_doublePerturbation δ ρ (fun _ => 0)
    hδ hρ contDiff_const hc hzero hbound (by intro z; simp)
    (hs.trans hWS) hzeroS himm hε
  let bad : B → ℂ → Ambient := fun b z => δ z - b.val
  have hbad (b : B) : Differentiable ℝ (bad b) :=
    (hδ.differentiable (by simp)).sub_const b.val
  have hdim : Module.finrank ℝ ℂ < Module.finrank ℝ Ambient := by
    norm_num [Ambient, Module.finrank_prod, Complex.finrank_real_complex]
  obtain ⟨v, hv, havoid⟩ := exists_norm_sub_lt_forall_ne_of_finrank_lt hbad hdim 0 hη
  have hvnorm : ‖v‖ < η := by simpa only [sub_zero] using hv
  have hvpair : ‖(v, (0 : Ambient))‖ < η := by simpa using hvnorm
  obtain ⟨hg, hgimm, hgsmall, hgD, hgfixed⟩ := hsmall (v, 0) hvpair
  let g := doublePerturb δ ρ (fun _ => 0) v 0
  refine ⟨g, hg, hgimm, hgsmall, hgD, ?_, tsupport ρ, hc, hs, ?_⟩
  · intro z hz hb
    let b : B := ⟨g z, hb⟩
    apply havoid b z
    change δ z - g z = v
    have he : g z = δ z - v := by
      simp only [g, doublePerturb, (hone z hz).self_of_nhds,
        one_smul, zero_smul, sub_zero]
    rw [he]
    abel
  · intro z hz
    apply hgfixed z
    simpa using hz

end Poincare4D.CoreReembedding.FinitePointAvoidance
