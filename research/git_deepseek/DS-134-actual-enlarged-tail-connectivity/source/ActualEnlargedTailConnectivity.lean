import FiniteNeatTubeFamily

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualEnlargedTailConnectivity
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalDisjointEndTubes
  ActualOriginalTransverseEndTubes ActualRetainedTubePieces ActualOriginalNeatTube
  OriginalFiniteNeatTubeFamily RegularArcSubtube
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
variable {f : M → ℝ} {a : ℝ} {n : ℕ} {D S : Set M}
  {p q : Fin n → M} {γ : Fin n → ℝ → M} {V : Fin n → Set M}
  {T : ∀ i, RegularArcTube D (p i) (q i)}
  {B : TransverseTubeFamily f a D p q γ V T} {C : RetainedTubeFamily B S}

def enlargedTail (F : FiniteNeatTubeFamily C) : Set M :=
  S ∪ ⋃ x : Σ i : Fin n, Fin (C.pieces i).count, range (F.tubes x).map

/-- CP1: the WHOLE outgoing parent axis, including both actual endpoints, is
covered by the literal enlarged physical tail. The outgoing center is the one
whose retained pieces are `C.pieces i`; no pre-push axis is substituted and no
coverage premise is assumed. -/
theorem original_parent_axis_subset_enlargedTail
    (F : FiniteNeatTubeFamily C) (i : Fin n) :
    ((B.push i).outgoing (B.regions i).2.2).center '' Set.Icc (0 : ℝ) 1 ⊆
      enlargedTail F := by
  let P := (B.push i).outgoing (B.regions i).2.2
  rintro x ⟨t, ht, rfl⟩
  by_cases hS : P.center t ∈ S
  · exact Or.inl hS
  · right
    have hm : t ∈ {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ P.center t ∉ S} := ⟨ht, hS⟩
    rw [(C.pieces i).exact_outside] at hm
    obtain ⟨j, hj⟩ := mem_iUnion.mp hm
    set l := (C.pieces i).left j
    set r := (C.pieces i).right j
    have hlr : l < r := ((C.pieces i).bounds j).2.1
    let u := (t - l) / (r - l)
    have hu : u ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · exact div_pos (sub_pos.mpr hj.1) (sub_pos.mpr hlr)
      · exact (div_lt_one (sub_pos.mpr hlr)).mpr (sub_lt_sub_right hj.2 l)
    have htu : affineTime l r u = t := by
      have h := excursionClock_inv_apply hlr t
      simpa [affineTime, excursionClock, u] using h
    have hcenter : ((C.pieces i).piece j).center u = P.center t := by
      have hpiece : ((C.pieces i).piece j) =
          subTube P l r ((C.pieces i).bounds j).1.le hlr
            ((C.pieces i).bounds j).2.2.le := rfl
      rw [hpiece, subTube_center, htu]
    have hmem : P.center t ∈ range (F.tubes ⟨i, j⟩).map := by
      refine ⟨(⟨u, ⟨hu.1.le, hu.2.le⟩⟩,
        ⟨0, Metric.mem_closedBall_self (F.tubes ⟨i, j⟩).radius_pos.le⟩), ?_⟩
      rw [NeatTube.map_axis]
      simpa using hcenter
    exact mem_iUnion.mpr ⟨⟨i, j⟩, hmem⟩

/-- CP2: the actual endpoints `p i` and `q i` of the SAME selected outgoing
parent are joined inside the literal enlarged tail by that parent's true smooth
center restricted to `[0,1]`. No desired `JoinedIn` premise is used. -/
theorem joinedIn_enlargedTail_endpoints
    (F : FiniteNeatTubeFamily C) (i : Fin n) :
    JoinedIn (enlargedTail F) (p i) (q i) := by
  let P := (B.push i).outgoing (B.regions i).2.2
  have hsub : P.center '' Set.Icc (0 : ℝ) 1 ⊆ enlargedTail F :=
    original_parent_axis_subset_enlargedTail F i
  let path : Path (p i) (q i) :=
    ⟨⟨fun t : ↑unitInterval => P.center t,
        P.smooth.continuous.comp continuous_subtype_val⟩,
      by simpa using P.initial, by simpa using P.terminal⟩
  refine ⟨path, ?_⟩
  intro t
  exact hsub ⟨t, t.2, rfl⟩

/-- Every added neat-tube image lies in the actual open ambient region `D`.
This uses only the produced family fields, never a new containment premise. -/
theorem added_tubes_subset_D (F : FiniteNeatTubeFamily C) :
    (⋃ x : Σ i : Fin n, Fin (C.pieces i).count, range (F.tubes x).map) ⊆ D := by
  intro y hy
  rw [mem_iUnion] at hy
  obtain ⟨x, hx⟩ := hy
  exact F.regions_subset x (F.ranges x hx)

/-- CP3: the literal enlarged tail is closed whenever the actual retained set
is closed: a finite union of compact closed normal-domain tube images plus `S`. -/
theorem isClosed_enlargedTail (F : FiniteNeatTubeFamily C) (hS : IsClosed S) :
    IsClosed (enlargedTail F) := by
  have hcompact : ∀ x : Σ i : Fin n, Fin (C.pieces i).count,
      IsCompact (range (F.tubes x).map) :=
    fun x => isCompact_range (F.tubes x).embedding.continuous
  show IsClosed (S ∪ ⋃ x : Σ i : Fin n, Fin (C.pieces i).count,
    range (F.tubes x).map)
  exact hS.union (isCompact_iUnion hcompact).isClosed

end Poincare4D.ActualEnlargedTailConnectivity
