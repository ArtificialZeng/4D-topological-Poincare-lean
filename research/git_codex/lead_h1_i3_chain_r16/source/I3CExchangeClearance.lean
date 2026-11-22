import I3CExchangeSelection

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

def exchangeSafe (mode : Mode) (X : Set (W U)) : Set (W U) :=
  match mode with
  | .attach => interior X
  | .subtract => Xᶜ

theorem exists_isolated_exchange_window {X A D B : Set (W U)} {mode : Mode}
    (hD : IsCompact D) (hB : IsOpen B) (hDB : D ⊆ B)
    (hSep : Disjoint D (closure (A \ (D ∪ exchangeSafe mode X)))) :
    ∃ O : Set (W U), IsOpen O ∧ D ⊆ O ∧ closure O ⊆ B ∧
      A ∩ closure O ⊆ D ∪ exchangeSafe mode X := by
  let : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace Euclidean4 P
  let : LocallyCompactSpace (W U) := (CappedBoundary.cappedOpen U).isOpen.locallyCompactSpace
  let V := B \ closure (A \ (D ∪ exchangeSafe mode X))
  have hV : IsOpen V := hB.sdiff isClosed_closure
  have hDV : D ⊆ V := fun _ hz => ⟨hDB hz,fun hc => disjoint_left.mp hSep hz hc⟩
  obtain ⟨O,hO,hDO,hOV,_⟩ := exists_open_between_and_isCompact_closure hD hV hDV
  exact ⟨O,hO,hDO,hOV.trans diff_subset,fun z hz => by
    by_contra! h
    exact (hOV hz.2).2 (subset_closure (show z ∈ A \ (D ∪ exchangeSafe mode X) from ⟨hz.1,h⟩))⟩

private theorem frontier_outside_exchange {X Y O : Set (W U)} (h : Y \ O = X \ O) :
    frontier Y ∩ (closure O)ᶜ = frontier X ∩ (closure O)ᶜ := by
  let V := (closure O)ᶜ
  have hV : IsOpen V := isClosed_closure.isOpen_compl
  have hDisj (z : W U) (hz : z ∈ V) : z ∉ O := fun hzO => hz (subset_closure hzO)
  have he : Y ∩ V = X ∩ V := by
    ext z
    constructor
    · rintro ⟨hz,hzV⟩
      exact ⟨(h ▸ (show z ∈ Y \ O from ⟨hz,hDisj z hzV⟩)).1,hzV⟩
    · rintro ⟨hz,hzV⟩
      exact ⟨(h.symm ▸ (show z ∈ X \ O from ⟨hz,hDisj z hzV⟩)).1,hzV⟩
  change frontier Y ∩ V = frontier X ∩ V
  rw [← frontier_inter_open_inter hV,he,frontier_inter_open_inter hV]

private theorem safe_avoids_frontier {X : Set (W U)} (hX : IsClosed X) (mode : Mode) :
    Disjoint (exchangeSafe mode X) (frontier X) := by
  cases mode
  · exact disjoint_left.mpr (fun _ hi hf => hf.2 hi)
  · exact disjoint_left.mpr (fun _ hi hf => hi (hX.closure_eq ▸ hf.1))

/-- An isolated exchange changes the frontier on the observed family by
deleting just the portion on the core, for every allowed handle result. -/
theorem exchange_frontier_on_isolated_disks {X Y O D A : Set (W U)} {mode : Mode}
    (hX : IsClosed X) (hY : IsClosed Y) (hOut : Y \ O = X \ O)
    (hNest : Nested mode X Y) (hDone : CoreDone mode D Y) (hDO : D ⊆ O)
    (hClear : A ∩ closure O ⊆ D ∪ exchangeSafe mode X) :
    A ∩ frontier Y = A ∩ (frontier X \ D) := by
  have hSafe : exchangeSafe mode X ⊆ exchangeSafe mode Y := by
    cases mode
    · exact interior_mono hNest
    · exact compl_subset_compl.mpr hNest
  have hCore : D ⊆ exchangeSafe mode Y := by
    cases mode
    · exact hDone
    · exact fun _ hz hy => disjoint_left.mp hDone hz hy
  have hOld := safe_avoids_frontier hX mode
  have hNew := safe_avoids_frontier hY mode
  have hExt := frontier_outside_exchange hOut
  ext z
  constructor
  · rintro ⟨hz,hzF⟩
    classical
    have hp : z ∉ closure O := by
      intro hc
      rcases hClear ⟨hz,hc⟩ with hd | hs
      · exact disjoint_left.mp hNew (hCore hd) hzF
      · exact disjoint_left.mp hNew (hSafe hs) hzF
    exact ⟨hz,(hExt ▸ (show z ∈ frontier Y ∩ (closure O)ᶜ from ⟨hzF,hp⟩)).1,
      fun hd => hp (subset_closure (hDO hd))⟩
  · rintro ⟨hz,hzF,hnD⟩
    classical
    have hp : z ∉ closure O := by
      intro hc
      rcases hClear ⟨hz,hc⟩ with hd | hs
      · exact hnD hd
      · exact disjoint_left.mp hOld hs hzF
    exact ⟨hz,(hExt.symm ▸ (show z ∈ frontier X ∩ (closure O)ᶜ from ⟨hzF,hp⟩)).1⟩

theorem InteriorExchange.frontier_on_isolated_disks {B X : Set (W U)} {N : NeatFrontier U X}
    (M : InteriorExchange B N) (r : M.Result) {A : Set (W U)}
    (hClear : A ∩ closure M.window ⊆ M.site.disk ∪ exchangeSafe M.mode X) :
    A ∩ frontier r.tail = A ∩ (frontier X \ M.site.disk) :=
  exchange_frontier_on_isolated_disks (neat_isClosed N) r.closed r.outside r.nested
    (r.core_done 0) M.disk_in hClear

end Poincare4D.H1.Handle.I3C
