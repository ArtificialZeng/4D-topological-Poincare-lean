import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Compactness consumers for an actual periodic transverse family. The
geometric core injectivity and local inverse hypotheses must be proved for
the concrete map before these results produce a uniform tube. -/

noncomputable section

namespace Poincare4D.CompactCoreTube

open Set Metric Topology ContinuousMap

variable {K B Y : Type*} [TopologicalSpace K] [CompactSpace K]
  [TopologicalSpace B] [TopologicalSpace Y] [T2Space Y]

def core (b : B) : Set (K × B) := univ ×ˢ {b}

theorem isCompact_core (b : B) : IsCompact (core (K := K) b) :=
  isCompact_univ.prod isCompact_singleton

omit [CompactSpace K] [T2Space Y] in
theorem injOn_core (F : C(K × B, Y)) (b : B)
    (hinj : Function.Injective (fun k => F (k, b))) : InjOn F (core b) := by
  rintro ⟨k, x⟩ ⟨_, rfl⟩ ⟨l, y⟩ ⟨_, rfl⟩ h
  exact Prod.ext (hinj h) rfl

/-- The common transverse neighborhood is derived from core compactness,
actual core injectivity, and actual neighborhood injectivity at every core
point. No uniform injectivity hypothesis is used. -/
theorem exists_uniform_injective_neighborhood (F : C(K × B, Y)) (b : B)
    (hinj : Function.Injective (fun k => F (k, b)))
    (hloc : ∀ k, ∃ U ∈ 𝓝 (k, b), InjOn F U) :
    ∃ V : Set B, IsOpen V ∧ b ∈ V ∧ InjOn F (univ ×ˢ V) := by
  obtain ⟨U, hU, hcU, hFinj⟩ := (injOn_core F b hinj).exists_isOpen_superset
    (isCompact_core b) (fun _ _ => F.continuous.continuousAt) (by
      rintro ⟨k, x⟩ ⟨_, rfl⟩
      exact hloc k)
  obtain ⟨A, V, _, hV, hKA, hbV, hAV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hU hcU
  refine ⟨V, hV, hbV (mem_singleton b), hFinj.mono ?_⟩
  rintro ⟨k, x⟩ ⟨_, hx⟩
  exact hAV ⟨hKA (mem_univ k), hx⟩

variable {X : Type*} [TopologicalSpace X]

def inverseLocus (f : X → Y) : Set X :=
  {x | ∃ U ∈ 𝓝 x, IsOpenEmbedding (U.domRestrict f)}

omit [T2Space Y] in
theorem isOpen_inverseLocus (f : X → Y) : IsOpen (inverseLocus f) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨U, hU, he⟩
  refine Filter.mem_of_superset (mem_interior_iff_mem_nhds.mpr hU |> isOpen_interior.mem_nhds) ?_
  intro y hy
  exact ⟨U, Filter.mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset, he⟩

omit [T2Space Y] in
theorem localHomeomorphOn_inverseLocus (f : X → Y) :
    IsLocalHomeomorphOn f (inverseLocus f) :=
  (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr (fun _ hx => hx)

omit [T2Space Y] in
/-- An injective restriction to an open subset of the actual inverse locus
is an open embedding. -/
theorem isOpenEmbedding_of_injOn (F : C(X, Y)) {U : Set X} (hU : IsOpen U)
    (hUi : U ⊆ inverseLocus F) (hinj : InjOn F U) :
    IsOpenEmbedding (U.domRestrict F) := by
  apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
  refine ⟨F.continuous.comp continuous_subtype_val, hinj.injective, ?_⟩
  apply isOpenMap_iff_nhds_le.mpr
  intro x
  have hF := (localHomeomorphOn_inverseLocus F).map_nhds_eq (hUi x.2)
  have hval := hU.isOpenEmbedding_subtypeVal.map_nhds_eq x
  change 𝓝 (F x) ≤ Filter.map (fun y : U => F y) (𝓝 x)
  rw [show (fun y : U => F y) = F ∘ Subtype.val by rfl, ← Filter.map_map, hval, hF]

/-- Actual local open inverses along an injective compact core yield a
single uniform open transverse product embedded openly in the target. -/
theorem exists_uniform_openEmbedding (F : C(K × B, Y)) (b : B)
    (hinj : Function.Injective (fun k => F (k, b)))
    (hloc : ∀ k, (k, b) ∈ inverseLocus F) :
    ∃ V : Set B, IsOpen V ∧ b ∈ V ∧
      IsOpenEmbedding ((univ ×ˢ V).domRestrict F) := by
  obtain ⟨V, hV, hbV, hFinj⟩ := exists_uniform_injective_neighborhood F b hinj (by
    intro k
    obtain ⟨U, hU, he⟩ := hloc k
    exact ⟨U, hU, Set.injOn_iff_injective.mpr he.injective⟩)
  have hcore : core b ⊆ inverseLocus F := by
    rintro ⟨k, x⟩ ⟨_, rfl⟩
    exact hloc k
  obtain ⟨A, W, _, hW, hKA, hbW, hAW⟩ := generalized_tube_lemma
    isCompact_univ isCompact_singleton (isOpen_inverseLocus F) hcore
  refine ⟨V ∩ W, hV.inter hW, ⟨hbV, hbW (mem_singleton b)⟩,
    isOpenEmbedding_of_injOn F (isOpen_univ.prod (hV.inter hW)) ?_ ?_⟩
  · rintro ⟨k, x⟩ ⟨_, hx⟩
    exact hAW ⟨hKA (mem_univ k), hx.2⟩
  · apply hFinj.mono
    rintro ⟨k, x⟩ ⟨hk, hx⟩
    exact ⟨hk, hx.1⟩

section Metric

variable {D : Type*} [MetricSpace D]

/-- A quantitative closed-ball restriction, with radius produced from the
proved uniform neighborhood rather than supplied as geometric data. -/
theorem exists_uniform_closedBall_injOn (F : C(K × D, Y)) (b : D)
    (hinj : Function.Injective (fun k => F (k, b)))
    (hloc : ∀ k, ∃ U ∈ 𝓝 (k, b), InjOn F U) :
    ∃ ε : ℝ, 0 < ε ∧ InjOn F (univ ×ˢ Metric.closedBall b ε) := by
  obtain ⟨V, hV, hbV, hFinj⟩ := exists_uniform_injective_neighborhood F b hinj hloc
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV b hbV
  refine ⟨ε/2, half_pos hε, hFinj.mono ?_⟩
  rintro ⟨k, x⟩ ⟨hk, hx⟩
  exact ⟨hk, hball ((mem_closedBall.mp hx).trans_lt (half_lt_self hε))⟩

/-- With a proper transverse metric, the actual compact closed product is
closedly embedded. This result alone does not assert open-neighborhood or
framing properties. -/
theorem exists_uniform_closedEmbedding [ProperSpace D] (F : C(K × D, Y)) (b : D)
    (hinj : Function.Injective (fun k => F (k, b)))
    (hloc : ∀ k, ∃ U ∈ 𝓝 (k, b), InjOn F U) :
    ∃ ε : ℝ, 0 < ε ∧
      IsClosedEmbedding ((univ ×ˢ Metric.closedBall b ε).domRestrict F) := by
  obtain ⟨ε, hε, hFinj⟩ := exists_uniform_closedBall_injOn F b hinj hloc
  have : CompactSpace (univ ×ˢ Metric.closedBall b ε : Set (K × D)) :=
    isCompact_iff_compactSpace.mp (isCompact_univ.prod (isCompact_closedBall b ε))
  exact ⟨ε, hε, (F.continuous.comp continuous_subtype_val).isClosedEmbedding hFinj.injective⟩

end Metric

end Poincare4D.CompactCoreTube
