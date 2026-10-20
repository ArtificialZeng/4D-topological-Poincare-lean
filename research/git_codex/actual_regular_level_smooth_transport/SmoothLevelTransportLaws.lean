import CanonicalBandLevels

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.RegularLevelSmoothTransport
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelSmooth
open ActualRegularMiddleLevelBoundary DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
  (R : RegularBand U g a b) (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
  (B : SmoothRegularFlow U g a b)

/-- Both physical end memberships are preserved by this actual diffeomorphism. -/
theorem between_ends (s : ℝ) (hs : s∈Icc a b) (t : ℝ) (ht : t∈Icc a b)
    (x : FullLevel U g s) :
    let _ := bandLevelChartedSpace R hg s hs
    let _ := bandLevelChartedSpace R hg t ht
    ((between R hg B s hs t ht x).val∈range (bottom (U:Set P)) ↔
      x.val∈range (bottom (U:Set P))) ∧
    ((between R hg B s hs t ht x).val∈range (top (U:Set P)) ↔
      x.val∈range (top (U:Set P))) :=
  B.ends x.val (s-t)

/-- The inverse uses the same original flow at exactly the opposite time. -/
@[simp] theorem between_symm_apply_val
    (s : ℝ) (hs : s∈Icc a b) (t : ℝ) (ht : t∈Icc a b)
    (x : FullLevel U g t) :
    let _ := bandLevelChartedSpace R hg s hs
    let _ := bandLevelChartedSpace R hg t ht
    ((between R hg B s hs t ht).symm x).val=B.flow x.val (t-s) := rfl

/-- A simultaneous family, not pairwise unrelated smooth choices. -/
theorem between_comp (r : ℝ) (hr : r∈Icc a b)
    (s : ℝ) (hs : s∈Icc a b) (t : ℝ) (ht : t∈Icc a b)
    (x : FullLevel U g r) :
    let _ := bandLevelChartedSpace R hg r hr
    let _ := bandLevelChartedSpace R hg s hs
    let _ := bandLevelChartedSpace R hg t ht
    between R hg B s hs t ht (between R hg B r hr s hs x)=
      between R hg B r hr t ht x := by
  apply Subtype.ext
  change B.flow (B.flow x.val (r-s)) (s-t)=B.flow x.val (r-t)
  rw [←B.add,show (s-t)+(r-s)=r-t by ring]

@[simp] theorem between_self (s : ℝ) (hs : s∈Icc a b) (x : FullLevel U g s) :
    let _ := bandLevelChartedSpace R hg s hs
    between R hg B s hs s hs x=x := by
  apply Subtype.ext
  change B.flow x.val (s-s)=x.val
  rw [sub_self,B.zero]

/-- Actual differential transport takes any genuinely smooth map into the
source full level to a smooth map into the target full level. -/
theorem between_comp_smooth
    {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace X] [ChartedSpace H X]
    (s : ℝ) (hs : s∈Icc a b) (t : ℝ) (ht : t∈Icc a b)
    (f : X→FullLevel U g s) :
    let _ := bandLevelChartedSpace R hg s hs
    let _ := bandLevelChartedSpace R hg t ht
    ContMDiff I (𝓡∂ 4) ∞ f →
      ContMDiff I (𝓡∂ 4) ∞ (between R hg B s hs t ht ∘ f) := by
  let _ := bandLevelChartedSpace R hg s hs
  let _ := bandLevelChartedSpace R hg t ht
  change ContMDiff I (𝓡∂ 4) ∞ f →
    ContMDiff I (𝓡∂ 4) ∞ (between R hg B s hs t ht ∘ f)
  intro hf
  exact (between R hg B s hs t ht).contMDiff.comp hf

/-- Actual sphere or tube embeddings remain closed embeddings after transport.
The source may be the old S2; no new embeddedness assumption on the image
is introduced. -/
theorem between_comp_isClosedEmbedding
    {X : Type} [TopologicalSpace X]
    (s : ℝ) (hs : s∈Icc a b) (t : ℝ) (ht : t∈Icc a b)
    (f : X→FullLevel U g s) (hf : IsClosedEmbedding f) :
    let _ := bandLevelChartedSpace R hg s hs
    let _ := bandLevelChartedSpace R hg t ht
    IsClosedEmbedding (between R hg B s hs t ht ∘ f) := by
  let _ := bandLevelChartedSpace R hg s hs
  let _ := bandLevelChartedSpace R hg t ht
  exact (between R hg B s hs t ht).toHomeomorph.isClosedEmbedding.comp hf

include R hg B in
/-- The genuine output is nonvacuous whenever one original level is inhabited;
its actual resident transports to every level in the same regular band. -/
theorem fullLevel_nonempty_iff (s : ℝ) (hs : s∈Icc a b)
    (t : ℝ) (ht : t∈Icc a b) :
    Nonempty (FullLevel U g s) ↔ Nonempty (FullLevel U g t) := by
  let _ := bandLevelChartedSpace R hg s hs
  let _ := bandLevelChartedSpace R hg t ht
  constructor
  · rintro ⟨x⟩
    exact ⟨between R hg B s hs t ht x⟩
  · rintro ⟨x⟩
    exact ⟨(between R hg B s hs t ht).symm x⟩

end Poincare4D.RegularLevelSmoothTransport
