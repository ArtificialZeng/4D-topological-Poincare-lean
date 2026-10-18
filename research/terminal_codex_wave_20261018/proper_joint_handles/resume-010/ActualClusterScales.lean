import ActualCriticalClusters

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeFiniteCluster
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open NativeCriticalAttachment ProperCobordism ProperJointHandles ProperMorseHandleCharts

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)
variable {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
  {u v : ℝ} {N : Set (CappedCylinder (U:Set P))} (F : JointFamily U g f₀ f₁ u v N) (c : ℝ)

/-- Constructed numerical and original-band data, with every point of the
actual value-fiber included. No aggregate regularity, field, or crossing map
is a field of this structure. -/
structure ClusterScales where
  (a b : ℝ)
  a_pos : 0<a
  b_pos : 0<b
  b_le : b≤a
  band : Icc (c-a) (c+a)⊆Ioo u v
  cover : ∀x,g x∈Icc (c-a) (c+a) →
    IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x →
    ∃i : LevelCluster U g u v c,x=(clusterChart U F c i).p
  bottom_regular : ∀x,f₀ x∈Icc (c-a) (c+a) → ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ x
  top_regular : ∀x,f₁ x∈Icc (c-a) (c+a) → ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ x
  q : ∀i : LevelCluster U g u v c,RoundingData (roundingChart (clusterChart U F c i)) a
  scales : ∀i,(q i).ε=b/4 ∧ (q i).r=Real.sqrt b/2 ∧ (q i).δ=b/20 ∧
    (q i).θ=b/20 ∧ (q i).τ=b/200

/-- Original end regularity only aT c suffices: finite original end critical
sets give a common closed end-regular band, without distinct-critical-value
or stronger smoothability assumptions. A genuine selected point supplies
nonemptiness; all points in its value-fiber are used simultaneously. -/
theorem exists_actual_cluster_scales (huc : u<c) (hcv : c<v)
    (p : LevelCluster U g u v c)
    (h₀ : ∀x,f₀ x=c → ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ x)
    (h₁ : ∀x,f₁ x=c → ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ x) :
    Nonempty (ClusterScales U F c) := by
  obtain ⟨ai,hai,habi,hcover⟩ := exists_actual_cluster_band U F huc hcv
  obtain ⟨ab,hab,habb,hfiberb⟩ := exists_finite_value_band f₀
    {x | f₀ x∈Icc u v ∧ IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ x}
    F.bottom.finite huc hcv
  obtain ⟨aT,hat,habt,hfibert⟩ := exists_finite_value_band f₁
    {x | f₁ x∈Icc u v ∧ IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ x}
    F.top.finite huc hcv
  let a := min ai (min ab aT)
  have ha : 0<a := lt_min hai (lt_min hab hat)
  have hsubi : Icc (c-a) (c+a)⊆Icc (c-ai) (c+ai) := by
    have hh : a≤ai := min_le_left _ _
    intro t ht; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hsubb : Icc (c-a) (c+a)⊆Icc (c-ab) (c+ab) := by
    have hh : a≤ab := (min_le_right _ _).trans (min_le_left _ _)
    intro t ht; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hsubt : Icc (c-a) (c+a)⊆Icc (c-aT) (c+aT) := by
    have hh : a≤aT := (min_le_right _ _).trans (min_le_right _ _)
    intro t ht; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  let := clusterFintype U F c
  let : Nonempty (LevelCluster U g u v c) := ⟨p⟩
  obtain ⟨b,hb,hba,q,hq⟩ := exists_uniform_roundings (clusterChart U F c) ha
  refine ⟨{
    a := a
    b := b
    a_pos := ha
    b_pos := hb
    b_le := hba
    band := fun _ hx=>habi (hsubi hx)
    cover := fun x hx=>hcover x (hsubi hx)
    bottom_regular := ?_
    top_regular := ?_
    q := q
    scales := hq }⟩
  · intro x hx hc
    have hx' := hsubb hx
    have hxuv := habb hx'
    exact h₀ x (hfiberb x ⟨⟨hxuv.1.le,hxuv.2.le⟩,hc⟩ hx') hc
  · intro x hx hc
    have hx' := hsubt hx
    have hxuv := habt hx'
    exact h₁ x (hfibert x ⟨⟨hxuv.1.le,hxuv.2.le⟩,hc⟩ hx') hc

end Poincare4D.NativeFiniteCluster
