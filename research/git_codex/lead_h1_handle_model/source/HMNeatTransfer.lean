import HMNeatRegular

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.HM
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
  {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}

/-- Exact tail equation throughout each closed model region. -/
theorem model_tail_chart_iff (M : HandleModel X N S O) (i : Fin j)
    (w : MS (S i).k) (hw : w ∈ modelRegion (S i).placement (S i).k) :
    M.chart i w ∈ M.tail ↔ 0 ≤ mu1 w := by
  constructor
  · intro h
    rw [model_tail_eq_union M] at h
    rcases h with h | h
    · exact ((M.normal i w hw).mp h).trans (mu0_le_mu1 w)
    · obtain ⟨l,v,hv,he⟩ := mem_iUnion.mp h
      by_cases hil : i = l
      · subst l
        have hvw := M.injOn i hv.1 hw he
        simpa [hvw] using hv.2
      · exact (Set.disjoint_left.mp (M.disjoint hil) ⟨w,hw,rfl⟩ ⟨v,hv.1,he⟩).elim
  · intro h
    exact Or.inr (mem_iUnion.mpr ⟨i,w,⟨hw,h⟩,rfl⟩)

theorem modelOpen_subset_region (p : Placement) (k : ℕ) :
    modelOpen p k ⊆ modelRegion p k := by
  rintro w ⟨hd,hx,hz⟩
  exact ⟨hd,hx.le,hz.le⟩

/-- The precise additional inverse fact required for smooth transport; not asserted for R2 models. -/
def HasSmoothModelInverse (M : HandleModel X N S O) : Prop :=
  ∀ i, ∃ inv : W U → MS (S i).k,
    ContMDiffOn nativeModel 𝓘(ℝ,MS (S i).k) ∞ inv
      (M.chart i '' modelOpen (S i).placement (S i).k) ∧
    ∀ w ∈ modelRegion (S i).placement (S i).k, inv (M.chart i w) = w

/-- With exactly the missing inverse data, μ₁ transports to a smooth local defining function. -/
theorem model_local_defining_of_inverse (M : HandleModel X N S O)
    (hi : HasSmoothModelInverse M) (i : Fin j) :
    ∃ f : W U → ℝ,
      ContMDiffOn nativeModel 𝓘(ℝ) ∞ f (M.chart i '' modelOpen (S i).placement (S i).k) ∧
      ∀ y ∈ M.chart i '' modelOpen (S i).placement (S i).k,
        (y ∈ M.tail ↔ 0 ≤ f y) := by
  obtain ⟨inv,hsm,hl⟩ := hi i
  refine ⟨mu1 ∘ inv, mu1_contDiff.contMDiff.comp_contMDiffOn hsm, ?_⟩
  rintro y ⟨w,hw,rfl⟩
  have hr := modelOpen_subset_region (S i).placement (S i).k hw
  simpa [Function.comp_apply, hl w hr] using model_tail_chart_iff M i w hr

end Poincare4D.H1.Handle.HM
