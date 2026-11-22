import I4XAdjudicate
import I4XCoreBoundary

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

section Calculus
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H)

private theorem critical_sub_const_iff (f : M → ℝ) (a : ℝ) (x : M) (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    Morse.IsCriticalPointAt I (fun y => f y - a) x ↔ Morse.IsCriticalPointAt I f x := by
  unfold Morse.IsCriticalPointAt
  let df : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) f x
  let da : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) (fun _ : M => a) x
  let dp : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) (f - (fun _ => a)) x
  have h : dp = df - da := mfderiv_sub hf mdifferentiableAt_const
  have hz : da = 0 := by
    dsimp [da]
    rw [mfderiv_const]
    rfl
  change dp = 0 ↔ df = 0
  rw [h, hz, sub_zero]

private theorem mul_not_critical_left {f g : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x)
    (hf0 : f x = 0) (hg0 : g x ≠ 0) (hr : ¬ Morse.IsCriticalPointAt I f x) :
    ¬ Morse.IsCriticalPointAt I (f * g) x := by
  intro hp
  unfold Morse.IsCriticalPointAt at hp hr
  let df : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) f x
  let dg : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) g x
  let dp : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) (f * g) x
  have hder : dp = f x • dg + g x • df := (hf.hasMFDerivAt.mul hg.hasMFDerivAt).mfderiv
  have hp0 : dp = 0 := hp
  have hs := hder.symm.trans hp0
  rw [hf0, zero_smul, zero_add] at hs
  exact hr ((smul_eq_zero.mp hs).resolve_left hg0)

private theorem mul_not_critical_right {f g : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x)
    (hf0 : f x ≠ 0) (hg0 : g x = 0) (hr : ¬ Morse.IsCriticalPointAt I g x) :
    ¬ Morse.IsCriticalPointAt I (f * g) x := by
  rw [mul_comm]
  exact mul_not_critical_left I hg hf hg0 hf0 hr
end Calculus

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def cutTail (X : Set (W U)) (g : W U → ℝ) : Set (W U) := X ∩ {x | 0 ≤ g x}

/-- The analytic input for an interior cut. It only asserts smoothness, regularity
and room of the cavity. The cut may be a round ball or a tube. -/
structure InteriorCutFunction (X : Set (W U)) (g : W U → ℝ) : Prop where
  smooth : ContMDiff nativeModel 𝓘(ℝ) ∞ g
  inside : {x | g x ≤ 0} ⊆ interior X
  off_sides : {x | g x ≤ 0} ⊆ interiorStratum U
  regular : ∀ x, g x = 0 → ¬ Morse.IsCriticalPointAt nativeModel g x

def neat_cutTail {X : Set (W U)} (N : NeatFrontier U X)
    (g : W U → ℝ) (H : InteriorCutFunction X g) : NeatFrontier U (cutTail X g) := by
  let f (x : W U) := N.ρ x - N.c
  have hf : ContMDiff nativeModel 𝓘(ℝ) ∞ f := N.smooth.sub contMDiff_const
  have hfpos (x : W U) (hx : g x ≤ 0) : 0 < f x := by
    have hx' := H.inside hx
    rw [neat_interior_eq N] at hx'
    exact sub_pos.mpr hx'
  have hfreg (x : W U) (hx : f x = 0) : ¬ Morse.IsCriticalPointAt nativeModel f x :=
    fun hc => N.regular x (sub_eq_zero.mp hx)
      ((critical_sub_const_iff nativeModel N.ρ N.c x
        (N.smooth.mdifferentiableAt (by simp))).mp hc)
  have hgpos (s : Side) (x : W U) (hx : x ∈ sideSet U s) : 0 < g x :=
    lt_of_not_ge fun hg => interiorStratum_avoids_side s (H.off_sides hg) hx
  refine ⟨f * g, 0, hf.mul H.smooth, ?_, ?_, ?_, ?_⟩
  · ext x
    change (x ∈ X ∧ 0 ≤ g x) ↔ 0 ≤ f x * g x
    have hx : x ∈ X ↔ 0 ≤ f x := by
      rw [N.eq]
      change N.c ≤ N.ρ x ↔ 0 ≤ N.ρ x - N.c
      exact sub_nonneg.symm
    constructor
    · rintro ⟨hX, hg⟩
      exact mul_nonneg (hx.mp hX) hg
    · intro hp
      have hg : 0 ≤ g x := by
        by_contra hn
        have hlt : g x < 0 := lt_of_not_ge hn
        exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg (hfpos x hlt.le) hlt)
      have hf0 : 0 ≤ f x := by
        rcases hg.lt_or_eq with hl | he
        · exact nonneg_of_mul_nonneg_left hp hl
        · exact (hfpos x (le_of_eq he.symm)).le
      exact ⟨hx.mpr hf0, hg⟩
  · intro x hx
    have hd := hf.mdifferentiableAt (by simp) (x := x)
    have hg := H.smooth.mdifferentiableAt (by simp) (x := x)
    rcases mul_eq_zero.mp hx with hzero | hzero
    · have hn : g x ≠ 0 := fun hz => (hfpos x hz.le).ne' hzero
      exact mul_not_critical_left nativeModel hd hg hzero hn (hfreg x hzero)
    · exact mul_not_critical_right nativeModel hd hg
        (hfpos x hzero.le).ne' hzero (H.regular x hzero)
  · intro p hp
    let j := bottom (U : Set P)
    have hgp := hgpos .bottom (j p) ⟨p, rfl⟩
    have hz : f (j p) = 0 := (mul_eq_zero.mp hp).resolve_right hgp.ne'
    have hfd : MDifferentiableAt 𝓘(ℝ,Euclidean4) 𝓘(ℝ) (f ∘ j) p :=
      (hf.comp ha_bottom_smooth).mdifferentiableAt (by simp)
    have hgd : MDifferentiableAt 𝓘(ℝ,Euclidean4) 𝓘(ℝ) (g ∘ j) p :=
      (H.smooth.comp ha_bottom_smooth).mdifferentiableAt (by simp)
    apply mul_not_critical_left 𝓘(ℝ,Euclidean4) hfd hgd hz hgp.ne'
    intro hc
    apply N.bottom_regular p (sub_eq_zero.mp hz)
    exact (critical_sub_const_iff 𝓘(ℝ,Euclidean4) (N.ρ ∘ j) N.c p
      ((N.smooth.comp ha_bottom_smooth).mdifferentiableAt (by simp))).mp hc
  · intro p hp
    let j : C(U, W U) := top (U : Set P)
    have hj : ContMDiff 𝓘(ℝ,Euclidean4) nativeModel ∞ j := ha_top_smooth (U := U)
    have hgp := hgpos .top (j p) ⟨p, rfl⟩
    have hz : f (j p) = 0 := (mul_eq_zero.mp hp).resolve_right hgp.ne'
    have hfd : MDifferentiableAt 𝓘(ℝ,Euclidean4) 𝓘(ℝ) (f ∘ j) p :=
      (hf.comp hj).mdifferentiableAt (by simp)
    have hgd : MDifferentiableAt 𝓘(ℝ,Euclidean4) 𝓘(ℝ) (g ∘ j) p :=
      (H.smooth.comp hj).mdifferentiableAt (by simp)
    apply mul_not_critical_left 𝓘(ℝ,Euclidean4) hfd hgd hz hgp.ne'
    intro hc
    apply N.top_regular p (sub_eq_zero.mp hz)
    exact (critical_sub_const_iff 𝓘(ℝ,Euclidean4) (N.ρ ∘ j) N.c p
      ((N.smooth.comp hj).mdifferentiableAt (by simp))).mp hc

theorem frontier_cutTail {X : Set (W U)} (N : NeatFrontier U X)
    (g : W U → ℝ) (H : InteriorCutFunction X g) :
    frontier (cutTail X g) = frontier X ∪ {x | g x = 0} := by
  rw [neat_frontier_eq (neat_cutTail N g H), neat_frontier_eq N]
  ext x
  change (N.ρ x - N.c) * g x = 0 ↔ N.ρ x = N.c ∨ g x = 0
  simp only [mul_eq_zero, sub_eq_zero]

theorem zeroLevel_clopen_frontier_cutTail {X : Set (W U)} (N : NeatFrontier U X)
    (g : W U → ℝ) (H : InteriorCutFunction X g) :
    IsClopen {x : frontier (cutTail X g) | g x.val = 0} := by
  have hz := frontier_cutTail N g H
  refine ⟨(isClosed_eq H.smooth.continuous continuous_const).preimage continuous_subtype_val, ?_⟩
  have he : {x : frontier (cutTail X g) | g x.val = 0}ᶜ =
      (Subtype.val ⁻¹' frontier X : Set (frontier (cutTail X g))) := by
    ext x
    constructor
    · intro hx
      have h : x.val ∈ frontier X ∪ {x | g x = 0} := hz.subset x.property
      exact h.resolve_right hx
    · intro hx hz'
      have hi := H.inside (show g x.val ≤ 0 from le_of_eq hz')
      exact (show x.val ∈ frontier X from hx).2 hi
  apply isClosed_compl_iff.mp
  rw [he]
  exact isClosed_frontier.preimage continuous_subtype_val

end Poincare4D.H1.Handle.I4X
