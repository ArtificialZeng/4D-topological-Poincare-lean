import I3VDegenerateCut
import I3CBoundaryEncounter

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3V

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PlanarJordan Schoenflies
open NativeComparisonTransport I3C I3U

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Repaired boundary cut `BoundaryCutR2` and selection theorem -/

/-- A genuine innermost boundary cut whose carrier is the closed Jordan cap of
`range edge ∪ range curved` (not the degenerate 1-dimensional curve), so its open
Jordan interior is nonempty and clear of all frontier contours. -/
structure BoundaryCutR2 {B X : Set (W U)} {N : NeatFrontier U X}
    (E : ExchangeGeometry B N) extends BoundaryCut E where
  carrier_eq_inside : carrier = closure (Schoenflies.inside (range edge ∪ range curved))
  inside_nonempty : (Schoenflies.inside (range edge ∪ range curved)).Nonempty
  inside_in_carrier : Schoenflies.inside (range edge ∪ range curved) ⊆ interior carrier
  carrier_inter_level : carrier ∩ diskFrontierPreimage N (E.disk i).read = range curved
  other_side : ∃ S : Set (Disk 2), IsClosed S ∧
    carrier ∪ S = cutDisk ∧ carrier ∩ S = range curved ∧ carrier ∩ cutCircle = range edge

theorem BoundaryCutR2.inside_clear {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCutR2 E) :
    ∀ z ∈ Schoenflies.inside (range C.edge ∪ range C.curved),
      N.ρ ((E.disk C.i).read z) ≠ N.c :=
  fun z hz => C.carrier_clear z (C.inside_in_carrier hz)

theorem BoundaryCutR2.interior_carrier_nonempty {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCutR2 E) :
    (interior C.carrier).Nonempty :=
  C.inside_nonempty.mono C.inside_in_carrier

/-- `BoundaryCutR2` strictly excludes the degenerate carrier `range curved ∪ range edge`
used to refute the frozen `I3U.LinkedHalfCutUpdateLeaf`. -/
theorem BoundaryCutR2.carrier_ne_degenerate {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCutR2 E) :
    C.carrier ≠ range C.curved ∪ range C.edge := by
  intro hEq
  obtain ⟨z, hz⟩ := C.interior_carrier_nonempty
  rw [hEq, interior_degenerate_carrier_empty C.ordered C.edge C.edge_on_circle C.curved C.curved_level] at hz
  exact hz

/-- In particular, if an interior contour lies inside the open Jordan region of `C.edge ∪ C.curved`,
no `BoundaryCutR2` exists on that arc. -/
theorem BoundaryCutR2.no_contour_inside {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCutR2 E) {z : Disk 2}
    (hzIn : z ∈ Schoenflies.inside (range C.edge ∪ range C.curved))
    (hzLevel : z ∈ diskFrontierPreimage N (E.disk C.i).read) : False :=
  C.inside_clear z hzIn hzLevel.2

private theorem connected_piece_in_unique_closed_side_R2 {K R S P₀ : Set (Disk 2)}
    (hK : IsPreconnected K) (hR : IsClosed R) (hS : IsClosed S)
    (hCover : K ⊆ R ∪ S) (hInter : R ∩ S = P₀) (hAvoid : Disjoint K P₀)
    (hHit : (K ∩ R).Nonempty) : K ⊆ R := by
  obtain ⟨x, hxK, hxR⟩ := hHit
  have hsub : K ⊆ Sᶜ ∪ Rᶜ := by
    intro y hy
    by_cases hyR : y ∈ R
    · exact Or.inl fun hyS => disjoint_left.mp hAvoid hy (hInter ▸ ⟨hyR, hyS⟩)
    · exact Or.inr hyR
  intro y hy
  by_contra hyR
  have hxS : x ∉ S := fun h => disjoint_left.mp hAvoid hxK (hInter ▸ ⟨hxR, h⟩)
  obtain ⟨z, hzK, hzS, hzR⟩ :=
    hK Sᶜ Rᶜ hS.isOpen_compl hR.isOpen_compl hsub ⟨x, hxK, hxS⟩ ⟨y, hy, hyR⟩
  exact (hCover hzK).elim hzR hzS

private theorem upper_crosscut_cap_R2 {edge : unitInterval → Disk 2} (he : IsEmbedding edge)
    (hCircle : ∀ t, edge t ∈ cutCircle) (C : UpperCutArc edge) :
    let R := closure (Schoenflies.inside (C.wall ∪ range C.curve))
    ∃ S : Set (Disk 2), IsCompact R ∧ IsClosed S ∧
      (Schoenflies.inside (C.wall ∪ range C.curve)).Nonempty ∧
      Schoenflies.inside (C.wall ∪ range C.curve) ⊆ interior R ∧
      R ∪ S = cutDisk ∧ R ∩ S = range C.curve ∧
      R ∩ cutCircle = C.wall ∧ frontier R = range C.curve ∪ C.wall := by
  have hp := hCircle C.left
  have hq := hCircle C.right
  have hpq := fun h => C.ordered.ne (he.injective h)
  have hWall := C.wall_arc he
  have hWallSub : C.wall ⊆ cutCircle := by rintro _ ⟨t, _, rfl⟩; exact hCircle t
  obtain ⟨A, B, hCut⟩ := exists_isCutPair unit_circle_isJordanCurve hp hq hpq
  have hChoose : ∃ B', IsCutPair cutCircle (edge C.left) (edge C.right) C.wall B' := by
    rcases eq_or_eq_of_isArcBetween_subset_isCutPair hCut hWall hWallSub with h | h
    · exact ⟨B, h.symm ▸ hCut⟩
    · exact ⟨A, h.symm ▸ hCut.symm⟩
  obtain ⟨B', hChosen⟩ := hChoose
  have hPC : range C.curve \ {edge C.left, edge C.right} ⊆ Schoenflies.inside cutCircle := by
    rw [unit_circle_inside]
    exact C.curve_away_from_ends
  let R := closure (Schoenflies.inside (C.wall ∪ range C.curve))
  let S := closure (Schoenflies.inside (B' ∪ range C.curve))
  have hJ : IsJordanCurve (C.wall ∪ range C.curve) := isJordanCurve_cut_arc_union C.curve_arc hChosen hPC
  have hSep := Schoenflies.jordan_curve_theorem hJ
  obtain ⟨hU, hI⟩ := closed_crosscut_regions unit_circle_isJordanCurve C.curve_arc hChosen hPC
  have hUS : R ∪ S = cutDisk := by
    rw [unit_circle_inside] at hU
    refine hU.trans ?_
    ext z
    change z ∈ sphere (0 : Disk 2) 1 ∪ ball 0 1 ↔ z ∈ closedBall 0 1
    simp only [mem_union, mem_sphere_zero_iff_norm, mem_ball_zero_iff, mem_closedBall_zero_iff]
    exact le_iff_eq_or_lt.symm
  have hRD : R ⊆ cutDisk := by rw [← hUS]; exact subset_union_left
  have hR : IsCompact R := (isCompact_closedBall (0 : Disk 2) 1).of_isClosed_subset isClosed_closure hRD
  have hTrace := (crosscut_regions unit_circle_isJordanCurve C.curve_arc hChosen hPC).2.2.1
  have hFr := frontier_closure_inside hJ
  refine ⟨S, hR, isClosed_closure, hSep.isConnected_inside.nonempty,
    interior_maximal subset_closure hSep.isOpen_inside, hUS, hI, hTrace, hFr.trans (union_comm _ _)⟩

private theorem innermost_upper_arc_cap_R2 {edge : unitInterval → Disk 2} (he : IsEmbedding edge)
    (hCircle : ∀ t, edge t ∈ cutCircle) {k : ℕ} (hk : 0 < k)
    (C : Fin k → UpperCutArc edge)
    (hSep : Pairwise fun i j => Disjoint (range (C i).curve) (range (C j).curve)) :
    ∃ (i : Fin k) (S : Set (Disk 2)),
      let R := closure (Schoenflies.inside ((C i).wall ∪ range (C i).curve))
      IsCompact R ∧ IsClosed S ∧
      (Schoenflies.inside ((C i).wall ∪ range (C i).curve)).Nonempty ∧
      Schoenflies.inside ((C i).wall ∪ range (C i).curve) ⊆ interior R ∧
      R ∪ S = cutDisk ∧ R ∩ S = range (C i).curve ∧
      R ∩ cutCircle = (C i).wall ∧ frontier R = range (C i).curve ∪ (C i).wall ∧
      (∀ j, j ≠ i → Disjoint (range (C j).curve) R) ∧
      ∀ t ∈ Ioo (C i).left (C i).right, edge t ∉ ⋃ j, range (C j).curve := by
  classical
  let span (j : Fin k) := (C j).right.val - (C j).left.val
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ span
    (show (Finset.univ : Finset (Fin k)).Nonempty from ⟨⟨0, hk⟩, Finset.mem_univ _⟩)
  obtain ⟨S, hR, hS, hNE, hInR, hCover, hInter, hTrace, hFr⟩ := upper_crosscut_cap_R2 he hCircle (C i)
  let R := closure (Schoenflies.inside ((C i).wall ∪ range (C i).curve))
  have hCurveIn (j : Fin k) : range (C j).curve ⊆ cutDisk := by
    rintro _ ⟨t, rfl⟩
    by_cases h₀ : t = 0
    · subst t; rw [(C j).curve.source]; exact sphere_subset_closedBall (hCircle (C j).left)
    by_cases h₁ : t = 1
    · subst t; rw [(C j).curve.target]; exact sphere_subset_closedBall (hCircle (C j).right)
    exact ball_subset_closedBall ((C j).inside t h₀ h₁)
  have hOther (j : Fin k) (hji : j ≠ i) : Disjoint (range (C j).curve) R := by
    apply disjoint_left.mpr
    intro z hz hZR
    have hSub := connected_piece_in_unique_closed_side_R2
      ((isConnected_range (C j).curve.continuous).2) hR.isClosed hS
      (hCover.symm ▸ hCurveIn j) hInter (hSep hji) ⟨z, hz, hZR⟩
    have hl : edge (C j).left ∈ R ∩ cutCircle := ⟨hSub ⟨0, (C j).curve.source⟩, hCircle _⟩
    have hr : edge (C j).right ∈ R ∩ cutCircle := ⟨hSub ⟨1, (C j).curve.target⟩, hCircle _⟩
    rw [hTrace] at hl hr
    obtain ⟨a, ha, he₁⟩ := hl
    obtain ⟨d, hd, he₂⟩ := hr
    rw [he.injective he₁] at ha
    rw [he.injective he₂] at hd
    have hne : (C j).left ≠ (C i).left := fun h =>
      disjoint_left.mp (hSep hji) ⟨0, (C j).curve.source⟩
        ⟨0, (C i).curve.source.trans (congrArg edge h).symm⟩
    have hlt : (C i).left.val < (C j).left.val := lt_of_le_of_ne ha.1 (fun e => hne (Subtype.ext e.symm))
    have hle : (C j).right.val ≤ (C i).right.val := hd.2
    have hmin := hi j (Finset.mem_univ j)
    change (C i).right.val - (C i).left.val ≤ (C j).right.val - (C j).left.val at hmin
    linarith
  refine ⟨i, S, hR, hS, hNE, hInR, hCover, hInter, hTrace, hFr, hOther, ?_⟩
  intro t ht hLevel
  obtain ⟨j, hj⟩ := mem_iUnion.mp hLevel
  by_cases h : j = i
  · subst j
    obtain ⟨u, hu⟩ := hj
    by_cases h₀ : u = 0
    · subst u; rw [(C i).curve.source] at hu; exact ht.1.ne (he.injective hu)
    by_cases h₁ : u = 1
    · subst u; rw [(C i).curve.target] at hu; exact ht.2.ne (he.injective hu).symm
    have hIn := (C i).inside u h₀ h₁
    rw [hu, mem_ball_zero_iff] at hIn
    exact hIn.ne (mem_sphere_zero_iff_norm.mp (hCircle t))
  · have hWall : edge t ∈ (C i).wall := ⟨t, Ioo_subset_Icc_self ht, rfl⟩
    rw [← hTrace] at hWall
    exact disjoint_left.mp (hOther j h) hj hWall.1

/-- Complete finite disjoint contour arcs supply a genuine `BoundaryCutR2`. -/
theorem boundaryCutR2_of_complete_arcs {B X : Set (W U)} {N : NeatFrontier U X}
    (E : ExchangeGeometry B N) (i : Fin E.presentation.count) {k : ℕ} (hk : 0 < k)
    (C : Fin k → UpperCutArc actualUpperEdge)
    (hSep : Pairwise fun j l => Disjoint (range (C j).curve) (range (C l).curve))
    (hCover : (⋃ j, range (C j).curve) = diskFrontierPreimage N (E.disk i).read) :
    Nonempty (BoundaryCutR2 E) := by
  obtain ⟨j, S, hR, hS, hNE, hInR, hCoverD, hInter, hTrace, hFr, hOther, hWall⟩ :=
    innermost_upper_arc_cap_R2 actualUpperEdge_embedded actualUpperEdge_circle hk C hSep
  let M := E.boundary i
  let D := C j
  let R := closure (Schoenflies.inside (D.wall ∪ range D.curve))
  have hRD : R ⊆ cutDisk := hCoverD ▸ subset_union_left
  have hsub : Icc D.left.val D.right.val ⊆ Icc (0 : ℝ) 1 :=
    fun _ ht => ⟨D.left.property.1.trans ht.1, ht.2.trans D.right.property.2⟩
  let edge (t : Icc D.left.val D.right.val) := actualUpperEdge ⟨t.val, hsub t.property⟩
  have hRange : range edge = D.wall := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨⟨t.val, hsub t.property⟩, t.property, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t.val, ht⟩, rfl⟩
  have hCurveLevel (t : unitInterval) : D.curve t ∈ diskFrontierPreimage N (E.disk i).read :=
    hCover ▸ mem_iUnion.mpr ⟨j, mem_range_self t⟩
  have haLevel : N.ρ (M.upper D.left.val) = N.c := by
    rw [← actualUpperEdge_read M D.left, ← D.curve.source]; exact (hCurveLevel 0).2
  have hdLevel : N.ρ (M.upper D.right.val) = N.c := by
    rw [← actualUpperEdge_read M D.right, ← D.curve.target]; exact (hCurveLevel 1).2
  have hRInter : R ∩ diskFrontierPreimage N (E.disk i).read = range D.curve := by
    ext z
    constructor
    · rintro ⟨hzR, hzL⟩
      rw [← hCover] at hzL
      obtain ⟨l, hl⟩ := mem_iUnion.mp hzL
      by_cases hlj : l = j
      · subst hlj; exact hl
      · exact False.elim (disjoint_left.mp (hOther l hlj) hl hzR)
    · rintro ⟨t, rfl⟩
      have hSub : range D.curve ⊆ R := hInter ▸ inter_subset_left
      exact ⟨hSub (mem_range_self t), hCurveLevel t⟩
  let base : BoundaryCut E :=
    { i := i, a := D.left.val, d := D.right.val, ordered := D.ordered_real, interval := hsub
      a_level := haLevel, d_level := hdLevel
      off_level := fun t ht he => by
        let u : unitInterval := ⟨t, hsub (Ioo_subset_Icc_self ht)⟩
        apply hWall u ht
        rw [hCover]
        refine ⟨sphere_subset_closedBall (actualUpperEdge_circle u), ?_⟩
        change N.ρ ((E.disk i).read (actualUpperEdge u)) = N.c
        exact (congrArg N.ρ (actualUpperEdge_read M u)).trans he
      edge := edge
      edge_cont := actualUpperEdge_embedded.continuous.comp (continuous_subtype_val.subtype_mk _)
      edge_emb := fun x y h =>
        Subtype.ext (congrArg (Subtype.val : unitInterval → ℝ) (actualUpperEdge_embedded.injective h))
      edge_on_circle := fun t => actualUpperEdge_circle ⟨t.val, hsub t.property⟩
      edge_read := fun t => actualUpperEdge_read M ⟨t.val, hsub t.property⟩
      curved := D.curve, curved_emb := D.embedded, curved_level := hCurveLevel, curved_inside := D.inside
      carrier := R, compact_carrier := hR, carrier_in := hRD
      carrier_boundary := hFr.trans (congrArg (range D.curve ∪ ·) hRange.symm)
      carrier_clear := fun z hz hL => by
        have hIn : z ∈ R ∩ diskFrontierPreimage N (E.disk i).read :=
          ⟨interior_subset hz, hRD (interior_subset hz), hL⟩
        rw [hRInter] at hIn
        have hf : z ∈ frontier R := hFr ▸ Or.inl hIn
        exact hf.2 hz }
  exact ⟨{ toBoundaryCut := base
           carrier_eq_inside := by change R = _; rw [hRange]
           inside_nonempty := by rw [hRange]; exact hNE
           inside_in_carrier := by rw [hRange]; exact hInR
           carrier_inter_level := hRInter
           other_side := ⟨S, hS, hCoverD, hInter, hTrace.trans hRange.symm⟩ }⟩

end Poincare4D.H1.Handle.I3V
