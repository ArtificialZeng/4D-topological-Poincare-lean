import H2JStatements
import A2XSmooth

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance widthTwo_lt : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩

def wallPoint (U : Opens P) (m : P ⊕ U) (t : ℝ) : W U :=
  (boundaryCollar U).map (m,projIcc 0 2 (by norm_num) t)

theorem wallPoint_derivable {F : W U → ℝ} (hF : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ F)
    (m : P ⊕ U) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 2) :
    DifferentiableAt ℝ (fun a => F (wallPoint U m a)) t := by
  let c : WidthTwo → W U := fun a => (boundaryCollar U).map (m,a)
  have hc : ContMDiff (𝓡∂ 1) nativeModel ∞ c :=
    (boundaryCollar_smooth U).comp (contMDiff_const.prodMk contMDiff_id)
  have hs : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun a => F (wallPoint U m a)) (Icc 0 2) :=
    ((hF.comp hc).comp_contMDiffOn contMDiffOn_projIcc)
  exact (contMDiffAt_iff_contDiffAt.mp (hs.contMDiffAt
    (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self))).differentiableAt (by simp)

/-- The endpoint of a linear side band cannot splice to a constant on an
open segment of the same smooth wall. -/
theorem wall_splice_not_smooth {F : W U → ℝ} (m : P ⊕ U) {a b c k : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c ≤ 2) (hk : k ≠ 0)
    (hleft : ∀ t ∈ Icc a b, F (wallPoint U m t) = 1)
    (hright : ∀ t ∈ Icc b c, F (wallPoint U m t) = 1+k*(t-b)) :
    ¬ ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ F := by
  intro hs
  have hd := wallPoint_derivable hs m (t := b) ⟨ha.trans hab,hbc.trans_le hc⟩
  have hL : HasDerivWithinAt (fun t => F (wallPoint U m t)) 0 (Icc a b) b :=
    (hasDerivAt_const b (1:ℝ)).hasDerivWithinAt.congr_of_mem hleft ⟨hab.le,le_rfl⟩
  have hh : HasDerivAt (fun t : ℝ => 1+k*(t-b)) k b := by
    simpa using (((hasDerivAt_id b).sub_const b).const_mul k).const_add 1
  have hR : HasDerivWithinAt (fun t => F (wallPoint U m t)) k (Icc b c) b :=
    hh.hasDerivWithinAt.congr_of_mem hright ⟨le_rfl,hbc.le⟩
  have h₁ := (uniqueDiffOn_Icc hab _ ⟨hab.le,le_rfl⟩).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hL
  have h₂ := (uniqueDiffOn_Icc hbc _ ⟨le_rfl,hbc.le⟩).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hR
  exact hk (h₂.symm.trans h₁)

end Poincare4D.H2J
