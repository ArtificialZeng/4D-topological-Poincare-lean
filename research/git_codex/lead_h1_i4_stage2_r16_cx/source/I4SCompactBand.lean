import I4CCompactH1FG
import I4CStatementsR23
import HA1Mixed

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4S
open Poincare4D.H1 Poincare4D.H1.Handle I4C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

private theorem critical_sub_const_iff {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
    (f : M → ℝ) (c : ℝ) (x : M) (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    Morse.IsCriticalPointAt I (fun y => f y - c) x ↔ Morse.IsCriticalPointAt I f x := by
  unfold Morse.IsCriticalPointAt
  change mfderiv I 𝓘(ℝ) (f - (fun _ => c)) x = 0 ↔ _
  rw [mfderiv_sub hf mdifferentiableAt_const, mfderiv_const]
  let F : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) f x
  change F - 0 = 0 ↔ F = 0
  rw [sub_zero]

private theorem regular_product_of_one_zero {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
    {f g : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x)
    (h : (f x = 0 ∧ g x ≠ 0 ∧ ¬ Morse.IsCriticalPointAt I f x) ∨
      (g x = 0 ∧ f x ≠ 0 ∧ ¬ Morse.IsCriticalPointAt I g x)) :
    ¬ Morse.IsCriticalPointAt I (fun y => f y * g y) x := by
  unfold Morse.IsCriticalPointAt at *
  change ¬ mfderiv I 𝓘(ℝ) (f * g) x = 0
  rw [(hf.hasMFDerivAt.mul hg.hasMFDerivAt).mfderiv]
  let F : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) f x
  let G : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) g x
  change ¬ (f x • G + g x • F = 0)
  change (f x = 0 ∧ g x ≠ 0 ∧ ¬ F = 0) ∨
    (g x = 0 ∧ f x ≠ 0 ∧ ¬ G = 0) at h
  rcases h with ⟨hz,hnz,hr⟩ | ⟨hz,hnz,hr⟩
  · simpa [hz, smul_eq_zero, hnz] using hr
  · simpa [hz, smul_eq_zero, hnz] using hr

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Cut a deep tail at the next original level. The two faces of this compact
set are disjoint, so its defining scalar is the product of the signed scalars. -/
theorem neat_inter_next_exhaustion (R : OriginalRealization U) {X : Set (W U)}
    (N : NeatFrontier U X) (b : ℕ) (hdeep : originalTail R b ⊆ X) :
    Nonempty (NeatFrontier U (X ∩ (R.exhaustion (b+1) : Set (W U)))) := by
  let M : NeatFrontier U (originalTail R (b+1)) := originalNeat R (b+1)
  let M' := negNeat M
  let f : W U → ℝ := fun x => N.ρ x - N.c
  let g : W U → ℝ := fun x => M'.ρ x - M'.c
  have hfs : ContMDiff nativeModel 𝓘(ℝ) ∞ f := N.smooth.sub contMDiff_const
  have hgs : ContMDiff nativeModel 𝓘(ℝ) ∞ g := M'.smooth.sub contMDiff_const
  have hlev : R.inputs.level b < R.inputs.level (b+1) :=
    (R.inputs.lower b).trans (R.inputs.upper b)
  have hstrict (x : W U) (hx : g x ≤ 0) : 0 < f x := by
    have hx' : R.inputs.level (b+1) ≤ R.function x := by
      change -R.function x - (-R.inputs.level (b+1)) ≤ 0 at hx
      linarith
    have hin : x ∈ interior X :=
      interior_maximal (fun w hw => hdeep (le_of_lt hw))
        (isOpen_lt continuous_const R.data.smooth.continuous) (hlev.trans_le hx')
    rw [neat_interior_eq N] at hin
    change N.c < N.ρ x at hin
    exact sub_pos.mpr hin
  have hprod (x : W U) : 0 ≤ f x * g x ↔ 0 ≤ f x ∧ 0 ≤ g x := by
    constructor
    · intro h
      by_cases hfx : 0 ≤ f x
      · exact ⟨hfx, le_of_not_gt (fun hgx =>
          (mul_neg_of_pos_of_neg (hstrict x hgx.le) hgx).not_ge h)⟩
      · have hgx : 0 < g x := lt_of_not_ge fun hgx => hfx (hstrict x hgx).le
        exact False.elim ((mul_neg_of_neg_of_pos (lt_of_not_ge hfx) hgx).not_ge h)
    · exact fun h => mul_nonneg h.1 h.2
  have hKind (x : W U) (hx : f x * g x = 0) :
      (N.ρ x = N.c ∧ g x ≠ 0) ∨ (M'.ρ x = M'.c ∧ f x ≠ 0) := by
    rcases mul_eq_zero.mp hx with h | h
    · exact Or.inl ⟨sub_eq_zero.mp h,fun h' => (hstrict x h'.le).ne' h⟩
    · exact Or.inr ⟨sub_eq_zero.mp h,(hstrict x h.le).ne'⟩
  refine ⟨{
    ρ := fun x => f x * g x
    c := 0
    smooth := hfs.mul hgs
    eq := ?_
    regular := ?_
    bottom_regular := ?_
    top_regular := ?_ }⟩
  · rw [R.exhaustion_eq, N.eq]
    ext x
    change (N.c ≤ N.ρ x ∧ R.function x ≤ R.inputs.level (b+1)) ↔ 0 ≤ f x * g x
    rw [hprod]
    change (_ ∧ _) ↔ 0 ≤ N.ρ x - N.c ∧ 0 ≤ -R.function x - (-R.inputs.level (b+1))
    simp only [sub_nonneg, neg_le_neg_iff]
  · intro x hx
    apply regular_product_of_one_zero nativeModel
      (hfs.mdifferentiableAt (by simp)) (hgs.mdifferentiableAt (by simp))
    rcases hKind x hx with ⟨h,hn⟩ | ⟨h,hn⟩
    · exact Or.inl ⟨sub_eq_zero.mpr h, hn, fun hc =>
        N.regular x h ((critical_sub_const_iff _ _ _ _ (N.smooth.mdifferentiableAt (by simp))).mp hc)⟩
    · exact Or.inr ⟨sub_eq_zero.mpr h, hn, fun hc =>
        M'.regular x h ((critical_sub_const_iff _ _ _ _ (M'.smooth.mdifferentiableAt (by simp))).mp hc)⟩
  · intro p hp
    let e : P → W U := bottom (U : Set P)
    have he : ContMDiff 𝓘(ℝ, Euclidean4) nativeModel ∞ e := by
      exact ha_bottom_smooth
    apply regular_product_of_one_zero 𝓘(ℝ,Euclidean4)
      ((hfs.comp he).mdifferentiableAt (by simp)) ((hgs.comp he).mdifferentiableAt (by simp))
    rcases hKind (e p) hp with ⟨h,hn⟩ | ⟨h,hn⟩
    · exact Or.inl ⟨sub_eq_zero.mpr h, hn, fun hc =>
        N.bottom_regular p h ((critical_sub_const_iff _ _ _ _
          ((N.smooth.comp he).mdifferentiableAt (by simp))).mp hc)⟩
    · exact Or.inr ⟨sub_eq_zero.mpr h, hn, fun hc =>
        M'.bottom_regular p h ((critical_sub_const_iff _ _ _ _
          ((M'.smooth.comp he).mdifferentiableAt (by simp))).mp hc)⟩
  · intro p hp
    let e : U → W U := top (U : Set P)
    have he : ContMDiff 𝓘(ℝ, Euclidean4) nativeModel ∞ e := by
      exact ha_top_smooth
    apply regular_product_of_one_zero 𝓘(ℝ,Euclidean4)
      ((hfs.comp he).mdifferentiableAt (by simp)) ((hgs.comp he).mdifferentiableAt (by simp))
    rcases hKind (e p) hp with ⟨h,hn⟩ | ⟨h,hn⟩
    · exact Or.inl ⟨sub_eq_zero.mpr h, hn, fun hc =>
        N.top_regular p h ((critical_sub_const_iff _ _ _ _
          ((N.smooth.comp he).mdifferentiableAt (by simp))).mp hc)⟩
    · exact Or.inr ⟨sub_eq_zero.mpr h, hn, fun hc =>
        M'.top_regular p h ((critical_sub_const_iff _ _ _ _
          ((M'.smooth.comp he).mdifferentiableAt (by simp))).mp hc)⟩

end Poincare4D.H1.Handle.I4S
