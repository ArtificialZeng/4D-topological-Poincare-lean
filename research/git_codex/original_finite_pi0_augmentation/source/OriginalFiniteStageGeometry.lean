import OriginalForestEndpoints
import ActualHalfhandleEndpointConnections
import ActualWholeHalfhandleTailAdjunction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.OriginalFinitePi0Augmentation
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualPhysicalForestConnectivity ManifoldArcRealization RegularEmbeddedArcTube
  ActualOriginalDisjointEndTubes ActualOriginalTransverseEndTubes ActualRetainedTubePieces
  ActualOriginalNeatTube OriginalCollaredNeatTubeFamily BoundaryCompatibleNeatFamily
  ActualSmoothRetainedHalfhandle ActualWholeCalibratedHalfhandle ActualWholeHalfhandleSeparation
  ActualWholeHalfhandleProtectedTail ActualDisjointNativeHalfhandleTargets

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U)

/-- Faithful storage of EVERY witness supplied by the original bottom
protected-native family. This record does not ask for component improvement. -/
structure BottomNativeGeometry (low mid : ℕ) {nPairs : ℕ} (p q : Fin nPairs → P) where
  γ : Fin nPairs → ℝ → P
  V : Fin nPairs → Set P
  T : ∀ i, RegularArcTube
    {z : P | bottom (U:Set P) z ∈ interior (retainedSet R low)} (p i) (q i)
  B : TransverseTubeFamily R.bottom_function (R.inputs.level mid)
    {z : P | bottom (U:Set P) z ∈ interior (retainedSet R low)} p q γ V T
  C : RetainedTubeFamily B {z : P | bottom (U:Set P) z ∈ retainedSet R mid}
  Q : CollaredFiniteNeatTubeFamily C
  F : BoundaryCompatibleFamily C R.function (bottom (U:Set P))
  G : ∀ x : Σ i : Fin nPairs, Fin (C.pieces i).count,
    BottomSmoothRetainedHalfhandle R mid (F.charted.collars x) (F.halfspaces x)
  N : RestrictedNativeTargetFamily (fun x => (G x).chart)
    (fun x => range (G x).calibrated.map) (interior (retainedSet R low))
  whole_native : ∀ (x : Σ i : Fin nPairs, Fin (C.pieces i).count)
    (z : WholeHalfHandleDomain (G x).calibrated.base.radius),
    ActualWholeHalfhandleNativeExtension.wholeAmbientParameters z ∈ (N.chart x).source ∧
    N.chart x (ActualWholeHalfhandleNativeExtension.wholeAmbientParameters z) =
      (G x).calibrated.map z
  regions_eq : ∀ x, F.charted.family.regions x = Q.family.regions x
  refinement : ∀ x,
    (F.charted.collars x).neat.correction = (Q.collars x).neat.correction ∧
    (F.charted.collars x).neat.radius ≤ (Q.collars x).neat.radius ∧
    range (F.charted.collars x).neat.map ⊆ range (Q.collars x).neat.map ∧
    range (F.charted.family.tubes x).map ⊆ range (Q.family.tubes x).map
  feet_frontier : ∀ (x : Σ i : Fin nPairs, Fin (C.pieces i).count)
    (v : Metric.closedBall (0:Fin 3 → ℝ) (F.charted.collars x).neat.radius),
    bottom (U:Set P) ((F.charted.collars x).neat.map (⟨0,by constructor <;> norm_num⟩,v)) ∈
      frontier (retainedSet R mid) ∧
    bottom (U:Set P) ((F.charted.collars x).neat.map (⟨1,by constructor <;> norm_num⟩,v)) ∈
      frontier (retainedSet R mid)
  images_disjoint : Pairwise fun (x y : Σ i : Fin nPairs, Fin (C.pieces i).count) =>
    Disjoint (range (G x).calibrated.map) (range (G y).calibrated.map)
  base_protected : ∀ (x : Σ i : Fin nPairs, Fin (C.pieces i).count)
    (z : WholeHalfHandleDomain (G x).calibrated.base.radius),
    (G x).calibrated.base_point z ∈ Q.family.regions x
  whole_protected : ∀ (x : Σ i : Fin nPairs, Fin (C.pieces i).count)
    (z : WholeHalfHandleDomain (G x).calibrated.base.radius),
    (G x).calibrated.map z ∈ interior (retainedSet R low)

/-- Faithful storage of EVERY witness supplied by the original top
protected-native family. This record does not ask for component improvement. -/
structure TopNativeGeometry (low mid : ℕ) {nPairs : ℕ} (p q : Fin nPairs → U) where
  γ : Fin nPairs → ℝ → U
  V : Fin nPairs → Set U
  T : ∀ i, RegularArcTube
    {z : U | top (U:Set P) z ∈ interior (retainedSet R low)} (p i) (q i)
  B : TransverseTubeFamily R.top_function (R.inputs.level mid)
    {z : U | top (U:Set P) z ∈ interior (retainedSet R low)} p q γ V T
  C : RetainedTubeFamily B {z : U | top (U:Set P) z ∈ retainedSet R mid}
  Q : CollaredFiniteNeatTubeFamily C
  F : BoundaryCompatibleFamily C R.function (top (U:Set P))
  G : ∀ x : Σ i : Fin nPairs, Fin (C.pieces i).count,
    TopSmoothRetainedHalfhandle R mid (F.charted.collars x) (F.halfspaces x)
  N : RestrictedNativeTargetFamily (fun x => (G x).chart)
    (fun x => range (G x).calibrated.map) (interior (retainedSet R low))
  whole_native : ∀ (x : Σ i : Fin nPairs, Fin (C.pieces i).count)
    (z : WholeHalfHandleDomain (G x).calibrated.base.radius),
    ActualWholeHalfhandleNativeExtension.wholeAmbientParameters z ∈ (N.chart x).source ∧
    N.chart x (ActualWholeHalfhandleNativeExtension.wholeAmbientParameters z) =
      (G x).calibrated.map z
  regions_eq : ∀ x, F.charted.family.regions x = Q.family.regions x
  refinement : ∀ x,
    (F.charted.collars x).neat.correction = (Q.collars x).neat.correction ∧
    (F.charted.collars x).neat.radius ≤ (Q.collars x).neat.radius ∧
    range (F.charted.collars x).neat.map ⊆ range (Q.collars x).neat.map ∧
    range (F.charted.family.tubes x).map ⊆ range (Q.family.tubes x).map
  feet_frontier : ∀ (x : Σ i : Fin nPairs, Fin (C.pieces i).count)
    (v : Metric.closedBall (0:Fin 3 → ℝ) (F.charted.collars x).neat.radius),
    top (U:Set P) ((F.charted.collars x).neat.map (⟨0,by constructor <;> norm_num⟩,v)) ∈
      frontier (retainedSet R mid) ∧
    top (U:Set P) ((F.charted.collars x).neat.map (⟨1,by constructor <;> norm_num⟩,v)) ∈
      frontier (retainedSet R mid)
  images_disjoint : Pairwise fun (x y : Σ i : Fin nPairs, Fin (C.pieces i).count) =>
    Disjoint (range (G x).calibrated.map) (range (G y).calibrated.map)
  base_protected : ∀ (x : Σ i : Fin nPairs, Fin (C.pieces i).count)
    (z : WholeHalfHandleDomain (G x).calibrated.base.radius),
    (G x).calibrated.base_point z ∈ Q.family.regions x
  whole_protected : ∀ (x : Σ i : Fin nPairs, Fin (C.pieces i).count)
    (z : WholeHalfHandleDomain (G x).calibrated.base.radius),
    (G x).calibrated.map z ∈ interior (retainedSet R low)

/-- Exact original family-supply telescope, now packaged without dropping
any native chart, collar, map or geometric witness. -/
def OriginalFamilySupply (j k : ℕ → ℕ) : Prop := ∀ n : ℕ,
  (∀ {nPairs : ℕ} (p q : Fin nPairs → P),
    Injective (FiniteDisjointRegularArcFamily.endpoint p q) →
    (∀ i, bottom (U:Set P) (p i) ∈ retainedSet R (j (n+1))) →
    (∀ i, bottom (U:Set P) (q i) ∈ connectedComponentIn
      (retainedSet R (j (n+1))) (bottom (U:Set P) (p i))) →
    (∀ i, q i ∉ connectedComponentIn
      {z : P | bottom (U:Set P) z ∈ retainedSet R (k n)} (p i)) →
    Nonempty (BottomNativeGeometry R (j n) (k n) p q)) ∧
  (∀ {nPairs : ℕ} (p q : Fin nPairs → U),
    Injective (FiniteDisjointRegularArcFamily.endpoint p q) →
    (∀ i, top (U:Set P) (p i) ∈ retainedSet R (j (n+1))) →
    (∀ i, top (U:Set P) (q i) ∈ connectedComponentIn
      (retainedSet R (j (n+1))) (top (U:Set P) (p i))) →
    (∀ i, q i ∉ connectedComponentIn
      {z : U | top (U:Set P) z ∈ retainedSet R (k n)} (p i)) →
    Nonempty (TopNativeGeometry R (j n) (k n) p q))

/-- The SAME original j/k supply these faithful records; no geometry input is
added and every original family witness is preserved. -/
theorem exists_original_family_supply :
    ∃ j k : ℕ → ℕ, j 0 = 0 ∧ StrictMono j ∧ (∀ m : ℕ, ∃ n : ℕ, m < j n) ∧
      (∀ n : ℕ, j n < k n ∧ k n < j (n + 1)) ∧ OriginalFamilySupply R j k := by
  obtain ⟨j,k,hj0,hjmono,hjcofinal,hjk,hfamilies⟩ :=
    OriginalProtectedNativeHalfhandleFamily.exists_original_protected_native_halfhandle_family R
  refine ⟨j,k,hj0,hjmono,hjcofinal,hjk,?_⟩
  intro n
  constructor
  · intro nPairs p q hinj hp hq hsep
    obtain ⟨γ,V,T,B,C,Q,F,G,N,hwhole,hregions,hrefine,hfeet,hdisj,hbase,hprotected⟩ :=
      (hfamilies n).1 p q hinj hp hq hsep
    exact ⟨{ γ := γ
             V := V
             T := T
             B := B
             C := C
             Q := Q
             F := F
             G := G
             N := N
             whole_native := hwhole
             regions_eq := hregions
             refinement := hrefine
             feet_frontier := hfeet
             images_disjoint := hdisj
             base_protected := hbase
             whole_protected := hprotected }⟩
  · intro nPairs p q hinj hp hq hsep
    obtain ⟨γ,V,T,B,C,Q,F,G,N,hwhole,hregions,hrefine,hfeet,hdisj,hbase,hprotected⟩ :=
      (hfamilies n).2 p q hinj hp hq hsep
    exact ⟨{ γ := γ
             V := V
             T := T
             B := B
             C := C
             Q := Q
             F := F
             G := G
             N := N
             whole_native := hwhole
             regions_eq := hregions
             refinement := hrefine
             feet_frontier := hfeet
             images_disjoint := hdisj
             base_protected := hbase
             whole_protected := hprotected }⟩

/-- Actual data of one finite two-end augmentation, including the exact finite
forest enumeration and ALL originally supplied geometry at both ends. -/
structure FiniteStageGeometry (low mid deep : ℕ) (hmd : mid ≤ deep) where
  bottom_endpoints : ForestEndpointSelection R (bottom (U:Set P)) (bottomForestEdges R hmd)
  top_endpoints : ForestEndpointSelection R (top (U:Set P)) (topForestEdges R hmd)
  bottom_geometry : BottomNativeGeometry R low mid
    (fun i => (bottom_endpoints.p i).val) (fun i => (bottom_endpoints.q i).val)
  top_geometry : TopNativeGeometry R low mid
    (fun i => (top_endpoints.p i).val) (fun i => (top_endpoints.q i).val)

/-- First actual assembly checkpoint: DS147's true endpoint suppliers discharge
ALL original family prerequisites, then that SAME family is instantiated. -/
theorem exists_finite_stage_geometry {j k : ℕ → ℕ}
    (hjk : ∀ n : ℕ, j n < k n ∧ k n < j (n+1))
    (hsupply : OriginalFamilySupply R j k) (n : ℕ) :
    Nonempty (FiniteStageGeometry R (j n) (k n) (j (n+1)) (hjk n).2.le) := by
  obtain ⟨Sb⟩ := exists_bottom_forest_endpoints R (hjk n).2.le
  obtain ⟨St⟩ := exists_top_forest_endpoints R (hjk n).2.le
  obtain ⟨hbp,hbq,hbsep⟩ := bottom_endpoint_prerequisites R (hjk n).2.le Sb
  obtain ⟨htp,htq,htsep⟩ := top_endpoint_prerequisites R (hjk n).2.le St
  obtain ⟨Gb⟩ := (hsupply n).1 _ _ Sb.endpoint_injective hbp hbq hbsep
  obtain ⟨Gt⟩ := (hsupply n).2 _ _ St.endpoint_injective htp htq htsep
  exact ⟨{ bottom_endpoints := Sb
           top_endpoints := St
           bottom_geometry := Gb
           top_geometry := Gt }⟩

end Poincare4D.OriginalFinitePi0Augmentation
