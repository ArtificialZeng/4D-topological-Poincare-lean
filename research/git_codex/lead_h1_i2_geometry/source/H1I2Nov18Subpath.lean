import H1I2Nov18Gap

noncomputable section
open Set Function Topology Metric TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

def FrontierHit {Z : Type} [TopologicalSpace Z] (X : Set Z) {p q : Z}
    (γ : Path p q) : Set ℝ :=
  Icc 0 1 ∩ γ.extend ⁻¹' X

theorem frontierHit_compact {Z : Type} [TopologicalSpace Z] {X : Set Z}
    (hX : IsClosed X) {p q : Z} (γ : Path p q) : IsCompact (FrontierHit X γ) :=
  isCompact_Icc.inter_right (hX.preimage γ.continuous_extend)

/-- The cut is parametrized affinely. Pausing at either end would violate
the exterior condition in ArcRequest. -/
def affineSubpath {Z : Type} [TopologicalSpace Z] {p q : Z}
    (γ : Path p q) (a b : ℝ) : Path (γ.extend a) (γ.extend b) :=
  Path.ofLine
    (γ.continuous_extend.comp (by fun_prop : Continuous (fun t : ℝ => a + (b-a)*t))).continuousOn
    (by simp) (by rw [Function.comp_apply]; congr 1; ring)

theorem affineSubpath_apply {Z : Type} [TopologicalSpace Z] {p q : Z}
    (γ : Path p q) (a b : ℝ) (t : unitInterval) :
    affineSubpath γ a b t = γ.extend (a + (b-a)*t.val) := rfl

theorem affineSubpath_range {Z : Type} [TopologicalSpace Z] {p q : Z}
    (γ : Path p q) (a b : ℝ) :
    range (affineSubpath γ a b) ⊆ range γ := by
  rw [← γ.extend_range]
  rintro z ⟨t,rfl⟩
  exact ⟨a + (b-a)*t.val,rfl⟩

theorem gap_outside {Z : Type} [TopologicalSpace Z] {X : Set Z} {p q : Z}
    {γ : Path p q} {a b : FrontierHit X γ} (hgap : FrontierGap (FrontierHit X γ) a b)
    {t : ℝ} (ht : t ∈ Ioo a.val b.val) : γ.extend t ∉ X := by
  intro htX
  have htI : t ∈ Icc (0:ℝ) 1 :=
    ⟨a.property.1.1.trans ht.1.le,ht.2.le.trans b.property.1.2⟩
  exact Set.disjoint_left.mp hgap.2 ht ⟨htI, htX⟩

theorem gap_endpoint_frontier {Z : Type} [TopologicalSpace Z] {X : Set Z} {p q : Z}
    {γ : Path p q} {a b : FrontierHit X γ} (hgap : FrontierGap (FrontierHit X γ) a b) :
    γ.extend a.val ∈ frontier X ∧ γ.extend b.val ∈ frontier X := by
  have himage : γ.extend '' Ioo a.val b.val ⊆ Xᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    exact gap_outside hgap ht
  have hne : a.val ≠ b.val := hgap.1.ne
  have hlim {t : ℝ} (ht : t ∈ Icc a.val b.val) : γ.extend t ∈ closure Xᶜ := by
    apply closure_mono himage
    apply image_closure_subset_closure_image γ.continuous_extend
    exact ⟨t,by rwa [closure_Ioo hne],rfl⟩
  rw [frontier_eq_closure_inter_closure]
  exact ⟨⟨subset_closure a.property.2,hlim ⟨le_rfl,hgap.1.le⟩⟩,
    ⟨subset_closure b.property.2,hlim ⟨hgap.1.le,le_rfl⟩⟩⟩

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def gapArcRequest {X B : Set (W U)} (hB : IsOpen B) (s : Side) {p q : W U} (γ : Path p q)
    (hγ : ∀ t, γ t ∈ B ∩ sideSet U s) {a b : FrontierHit X γ}
    (hgap : FrontierGap (FrontierHit X γ) a b) (hne : γ.extend a.val ≠ γ.extend b.val) :
    ArcRequest X where
  placement := .half s
  not_mixed := by intro t h; cases h
  support := B
  open_support := hB
  source := γ.extend a.val
  target := γ.extend b.val
  distinct := hne
  path := affineSubpath γ a.val b.val
  in_support := by
    intro z hz
    obtain ⟨t,rfl⟩ := affineSubpath_range γ a.val b.val hz
    exact (hγ t).1
  in_stratum := by
    intro z hz
    obtain ⟨t,rfl⟩ := affineSubpath_range γ a.val b.val hz
    exact (hγ t).2
  source_frontier := (gap_endpoint_frontier hgap).1
  target_frontier := (gap_endpoint_frontier hgap).2
  outside := by
    intro t h0 h1
    have ht0 : 0 < t.val := t.property.1.lt_of_ne (fun h => h0 (Subtype.ext h.symm))
    have ht1 : t.val < 1 := t.property.2.lt_of_ne (fun h => h1 (Subtype.ext h))
    rw [affineSubpath_apply]
    apply gap_outside hgap
    constructor
    · exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hgap.1) ht0)
    · have hh := mul_lt_mul_of_pos_left ht1 (sub_pos.mpr hgap.1)
      linarith

end Poincare4D.H1.Handle.H1I2
