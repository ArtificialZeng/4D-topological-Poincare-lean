import ClearingPushforwardTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualInteriorClearingPushforward
open ManifoldArcRealization.FiniteFamilyDiskClearing

section Regular
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H H' X Y : Type*} [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
  [ChartedSpace H X] [ChartedSpace H' Y]
  {J : ModelWithCorners ℝ E H} {K : ModelWithCorners ℝ E' H'}
  {HN N : Type*} [TopologicalSpace HN] [TopologicalSpace N] [ChartedSpace HN N]
  [CompactSpace N] {I : ModelWithCorners ℝ ℂ HN}

/-- The very same time family and source support are used after composition.
Properness at every time follows from source compactness. -/
theorem regularStep_postcompose (e : C(Y,X)) (he : IsLocalDiffeomorph K J ∞ e)
    {P : Set N} {fI gI : C(N,Y)} (h : RegularStep (I:=I) (J:=K) P fI gI) :
    RegularStep (I:=I) (J:=J) P (e.comp fI) (e.comp gI) := by
  obtain ⟨G, hs, hi, _, h0, h1, ⟨S, hSc, hS⟩, hP⟩ := h
  refine ⟨fun t => e.comp (G t), he.contMDiff.comp hs, ?_, ?_, ?_, ?_,
    ⟨S, hSc, ?_⟩, ?_⟩
  · intro t x
    exact ((he (G t x)).isDiffImmersionAt (by simp)).comp (hi t x)
  · intro t
    exact (e.comp (G t)).continuous.isProperMap
  · intro x
    exact congrArg e (h0 x)
  · intro x
    exact congrArg e (h1 x)
  · intro t x hx
    exact congrArg e (hS t x hx)
  · intro t x hx
    exact congrArg e (hP t x hx)
end Regular

section Topological
variable {N Y X : Type*} [TopologicalSpace N] [TopologicalSpace Y] [TopologicalSpace X]

theorem homotopyRel_postcompose (e : C(Y,X)) {P : Set N} {fI gI : C(N,Y)}
    (h : Nonempty (fI.HomotopyRel gI P)) :
    Nonempty ((e.comp fI).HomotopyRel (e.comp gI) P) :=
  h.map (fun H => H.compContinuousMap e)

omit [TopologicalSpace N] [TopologicalSpace Y] [TopologicalSpace X] in
theorem protected_points_postcompose (e : Y → X) {P : Set N} {fI gI : N → Y}
    (h : ∀ x ∈ P, gI x = fI x) : ∀ x ∈ P, (e ∘ gI) x = (e ∘ fI) x :=
  fun x hx => congrArg e (h x hx)

variable {ι : Type*}

omit [TopologicalSpace N] [TopologicalSpace Y] [TopologicalSpace X] in
theorem disk_interior_disjoint_postcompose (e : Y → X) (hinj : Injective e)
    {gI : N → Y} {δI : ι → ℂ → Y} {δ : ι → ℂ → X}
    (hδ : ∀ i z, z ∈ closedBall (0:ℂ) 1 → e (δI i z) = δ i z)
    (hclear : ∀ i, Disjoint (range gI) (δI i '' ball (0:ℂ) 1)) :
    ∀ i, Disjoint (range (e ∘ gI)) (δ i '' ball (0:ℂ) 1) := by
  intro i
  apply Set.disjoint_left.mpr
  rintro y ⟨x, rfl⟩ ⟨z, hz, heq⟩
  exact Set.disjoint_left.mp (hclear i) (mem_range_self x)
    ⟨z, hz, hinj ((hδ i z (ball_subset_closedBall hz)).trans heq)⟩

omit [TopologicalSpace Y] [TopologicalSpace X] in
theorem boundaries_eq_image (e : Y → X) {δI : ι → ℂ → Y} {δ : ι → ℂ → X}
    (hδ : ∀ i z, z ∈ closedBall (0:ℂ) 1 → e (δI i z) = δ i z) :
    boundaries δ = e '' boundaries δI := by
  ext y
  constructor
  · intro hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    obtain ⟨z, hz, hzy⟩ := hi
    refine ⟨δI i z, mem_iUnion.mpr ⟨i, ⟨z, hz, rfl⟩⟩, ?_⟩
    exact (hδ i z (sphere_subset_closedBall hz)).trans hzy
  · rintro ⟨yI, hyI, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hyI
    obtain ⟨z, hz, rfl⟩ := hi
    exact mem_iUnion.mpr ⟨i, ⟨z, hz, (hδ i z (sphere_subset_closedBall hz)).symm⟩⟩

omit [TopologicalSpace Y] [TopologicalSpace X] in
/-- Preserve whole boundary fibers and full source-neighborhood equality germs. -/
theorem boundaryAgreement_postcompose (e : Y → X) (hinj : Injective e)
    {fI gI : N → Y} {δI : ι → ℂ → Y} {δ : ι → ℂ → X}
    (hδ : ∀ i z, z ∈ closedBall (0:ℂ) 1 → e (δI i z) = δ i z)
    (h : BoundaryAgreement fI gI δI) : BoundaryAgreement (e ∘ fI) (e ∘ gI) δ := by
  have hb := boundaries_eq_image e hδ
  constructor
  · intro x y hy
    rw [hb] at hy
    obtain ⟨yI, hyI, rfl⟩ := hy
    constructor
    · intro hg
      exact congrArg e ((h.1 x yI hyI).mp (hinj hg))
    · intro hf
      exact congrArg e ((h.1 x yI hyI).mpr (hinj hf))
  · intro x hx
    rw [hb] at hx
    obtain ⟨yI, hyI, heq⟩ := hx
    have hfx : fI x ∈ boundaries δI := (hinj heq) ▸ hyI
    filter_upwards [h.2 x hfx] with z hz
    exact congrArg e hz
end Topological
end Poincare4D.ActualInteriorClearingPushforward
