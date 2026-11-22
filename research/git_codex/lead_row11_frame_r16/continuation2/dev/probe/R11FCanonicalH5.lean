import R11FCanonical

noncomputable section

namespace Poincare4D.R11F

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
open OriginalCountableMorseDecomposition Section10Skeleton H2R5Port H2R5PortBridge
open FiniteBranchingPlumbingTower H3 H45 ReferenceWhitneyIsotopy

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} (C : CanonicalReturns seed)

private def moveRoom {S : Type} [TopologicalSpace S] {D A : Set S} {p q : S}
    (c : AdaptedPair S D A p q) : Set S := c.chart '' whitneyDom 4 c.η

structure CanonicalRooms (charts : CanonicalChartFamily C) : Prop where
  b : ∀ i j k, j ≠ k → Disjoint (moveRoom (charts.b i j).adapted) (moveRoom (charts.b i k).adapted)
  x : ∀ i j k, j ≠ k → Disjoint (moveRoom (charts.x i j).adapted) (moveRoom (charts.x i k).adapted)

def canonicalRoomsLeaf : Prop := ∃ charts : CanonicalChartFamily C, CanonicalRooms C charts

abbrev CanonicalBAction :=
  OneMoveActionR4 C.joint.flowExport.flow C.h3.toR3.d C.h4.H C.h4.Hm

structure CanonicalBJoined (charts : CanonicalChartFamily C) where
  side : CanonicalBAction C
  boundary : ∀ m t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (C.h3.toR3.T.Nsmooth m 7) →
    (side.whitney m).map t x = x
  at_zero : ∀ t (x : C.h3.toR3.T.N 0 7), (side.whitney 0).map t x.val = x.val
  agree : ∀ i j t (x : C.h3.toR3.T.N (i+1) 7), x ∈ (charts.bMove C i j).support →
    (side.whitney (i+1)).map t x.val = ((charts.bMove C i j).motion t x).val
  off : ∀ i t (x : C.h3.toR3.T.N (i+1) 7), x ∉ ⋃ j, (charts.bMove C i j).support →
    (side.whitney (i+1)).map t x.val = x.val

structure CanonicalXSide (b : CanonicalBAction C) where
  Xmove : ℕ → Section10SkeletonR2.AmbientIsotopyR2 U
  formula : ∀ i j, C(unitInterval × ThreadingContract.CompactHandle
    ((C.h3.toR3.X.XT i).tree j) (C.h3.toR3.J.Xrequest i j).radius, W U)
  start : ∀ i j z, formula i j (0,z) = ((C.xReturn i j).returned.chart z).val
  action : ∀ i j t z, (Xmove i).map t ((C.xReturn i j).returned.chart z).val = formula i j (t,z)
  support : ∀ i, (Xmove i).support ⊆ ⋃ j, (C.xReturn i j).tube.box.target
  boundary : ∀ i t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (C.h3.toR3.T.M2smooth i) →
    (Xmove i).map t x = x
  level : ∀ i t, (Xmove i).map t '' (C.h3.toR3.T.M2 i) = C.h3.toR3.T.M2 i
  local_supports : LocallyFinite (fun i => (b.Bmove i).support ∪ (Xmove i).support)
  delta : ∀ i k a,
    (C.h3.toR3.N.matching i k = a → ∃ p,
      movedD C.h3.toR3 Xmove i k ∩ movedA C.h3.toR3 b.Bmove i a = {p} ∧
      Nonempty (Section10SkeletonR2.StandardTransversePointR2 (C.h3.toR3.T.M2 i)
        (movedA C.h3.toR3 b.Bmove i a) (movedD C.h3.toR3 Xmove i k) p)) ∧
    (C.h3.toR3.N.matching i k ≠ a →
      Disjoint (movedD C.h3.toR3 Xmove i k) (movedA C.h3.toR3 b.Bmove i a))

structure CanonicalXJoined (charts : CanonicalChartFamily C) (b : CanonicalBAction C) where
  side : CanonicalXSide C b
  transported_sheet : ∀ i j (z : C.h3.toR3.T.M2 i), z ∈ (charts.x i j).adapted.chart.target →
    z.val ∈ movedA C.h3.toR3 b.Bmove i (C.xPair i j).a ↔ z ∈ range (C.xA i j)
  agree : ∀ i j t (x : C.h3.toR3.T.M2 i), x ∈ (charts.xMove C i j).support →
    (side.Xmove i).map t x.val = ((charts.xMove C i j).motion t x).val
  off : ∀ i t (x : C.h3.toR3.T.M2 i), x ∉ ⋃ j, (charts.xMove C i j).support →
    (side.Xmove i).map t x.val = x.val

structure CanonicalExtensions (charts : CanonicalChartFamily C) where
  b : CanonicalBJoined C charts
  x : CanonicalXJoined C charts b.side

def canonicalExtensionsLeaf (charts : CanonicalChartFamily C) : Prop :=
  Nonempty (CanonicalExtensions C charts)

/-- The same repaired belt equations on canonical R4 returns. The B-plus
source is the original A sheet and the B-minus source is the full moved D. -/
structure CanonicalBelts (b : CanonicalBAction C) (x : CanonicalXSide C b) where
  belt : ∀ i, AIndex C.h3.toR3.T i → C(Sphere2,W U)
  honest : ∀ i j, range (belt i (Sum.inl j)) =
    Subtype.val '' (C.h3.toR3.T.Xsystem i).ascendingCarrier (Sum.inl j)
  plus : ∀ i c, AlongFlow C.joint.flowExport.flow
    (fun s : Sphere2 => ((C.h3.toR3.a.bsys i).a ((C.h3.toR3.a.ksrc i).plusIndex c) s).val)
    (belt i (Sum.inr (Sum.inl c)))
  minus : ∀ i c, AlongFlow C.joint.flowExport.flow
    (fun s : Sphere2 => (b.Bmove (i+1)).map 1
      (((C.blueprint.core.raw.Bhandles (i+1)).descending
        ((C.h3.toR3.a.ksrc (i+1)).minusIndex c)) s).val)
    (belt i (Sum.inr (Sum.inr c)))
  embedding : ∀ i a, IsEmbedding (belt i a)
  level : ∀ i a, range (belt i a) ⊆ C.h3.toR3.T.M2 i
  pairing : ∀ i k a,
    let D := movedD C.h3.toR3 x.Xmove i k
    let A := movedA C.h3.toR3 b.Bmove i a
    D ∩ range (belt i a) = D ∩ A ∧
      (C.h3.toR3.N.matching i k = a → ∀ p, D ∩ A = {p} →
        Nonempty (Section10SkeletonR2.StandardTransversePointR2 (C.h3.toR3.T.M2 i)
          (range (belt i a)) D p))

def canonicalFinalBeltsLeaf {charts : CanonicalChartFamily C} (m : CanonicalExtensions C charts) : Prop :=
  Nonempty (CanonicalBelts C m.b.side m.x.side)

structure CanonicalH5Output where
  charts : CanonicalChartFamily C
  rooms : CanonicalRooms C charts
  moves : CanonicalExtensions C charts
  belts : CanonicalBelts C moves.b.side moves.x.side

theorem canonical_h5_of_leaves (charts : CanonicalChartFamily C) (rooms : CanonicalRooms C charts)
    (moves : CanonicalExtensions C charts) (belts : canonicalFinalBeltsLeaf C moves) :
    Nonempty (CanonicalH5Output C) :=
  belts.elim fun L => ⟨⟨charts,rooms,moves,L⟩⟩

end Poincare4D.R11F
