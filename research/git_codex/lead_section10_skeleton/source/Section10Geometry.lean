import OriginalRealizationTerminal
import CofinalFiniteAugmentation
import TowerConsumer
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Relative

/-!
Conditional §10 skeleton: data and DESIGN-OPEN definition signatures only.
The original theorem is INCOMPLETE. No existence or geometric node is proved.
`MissingDefinitions` below is an EXTERNAL parameter, never existentially hidden.
Its relations still require definitions and review; arbitrary interpretations do
not certify Freedman's geometry. See SKELETON.md before using any H1--H6 target.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.Section10Skeleton
open ProperCobordism OriginalCountableMorseDecomposition Consumers FiniteBranchingPlumbingTower
open DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

abbrev W (U : Opens P) := CappedCylinder (U : Set P)

/-- Literal continuous inclusion, so no abstract group-map replacement occurs. -/
def inc {X : Type} [TopologicalSpace X] (A B : Set X) (h : A ⊆ B) : C(A,B) :=
  ⟨fun x => ⟨x.val, h x.property⟩, continuous_subtype_val.subtype_mk _⟩

/-- Includes the component condition; this also works for disconnected slabs. -/
def Pi1Iso {X : Type} [TopologicalSpace X] (A B : Set X) (h : A ⊆ B) : Prop :=
  (∀ y : B, ∃ x : A, Joined (inc A B h x) y) ∧
  (∀ x y : A, Joined (inc A B h x) (inc A B h y) → Joined x y) ∧
  ∀ x : A, Bijective (FundamentalGroup.map (inc A B h) x)

/-- Zero on every actual basepoint group, not an unspecified homomorphism. -/
def Pi1Zero {X : Type} [TopologicalSpace X] (A B : Set X) (h : A ⊆ B) : Prop :=
  ∀ (x : A) (a : FundamentalGroup A x), FundamentalGroup.map (inc A B h) x a = 1

/-- Relative pi1 vanishing as relative-endpoint path deformation into A. -/
def RelativePi1Zero {X : Type} [TopologicalSpace X] (A B : Set X) (h : A ⊆ B) : Prop :=
  ∀ (x y : A) (γ : Path (inc A B h x) (inc A B h y)),
    ∃ δ : Path x y, Path.Homotopic γ (δ.map (inc A B h).continuous)

/-- Actual complement inclusion is pi1-isomorphic, including components. -/
def Pi1Negligible {X : Type} [TopologicalSpace X] (A : Set X) : Prop :=
  Pi1Iso Aᶜ Set.univ (subset_univ _)

/-- A smooth four-piece in the literal W, with boundary, not a boundaryless substitute.
Neatness, corners and compatibility of adjacent pieces are still in MissingDefinitions. -/
structure SmoothFourPiece (U : Opens P) (S : Set (W U)) where
  charts : ChartedSpace (EuclideanHalfSpace 4) S
  manifold : letI := charts; IsManifold (𝓡∂ 4) ∞ S
  inclusion_smooth : letI := charts; ContMDiff (𝓡∂ 4)
    NativeComparisonTransport.nativeModel ∞ (Subtype.val : S → W U)

/-- Data for improvements 1--5. Actual smooth exchange traces are DESIGN-OPEN.
The tails may change under exchanges; equality with an old pi0 augmentation is NOT required. -/
structure ImprovedEnds {U : Opens P} (R : OriginalRealization U) where
  tail : ℕ → Set (W U)
  zero : tail 0 = univ
  closed : ∀ n, IsClosed (tail n)
  nested : ∀ n, tail (n+1) ⊆ interior (tail n)
  compact_complement : ∀ n, IsCompact (closure (tail n)ᶜ)
  cofinal : ∀ K : Set (W U), IsCompact K → ∃ n, Disjoint K (tail n)
  original_comparison : ∀ n, ∃ m, tail m ⊆ (R.exhaustion n)ᶜ
  frontier_smooth : ∀ n, 0 < n → SmoothFourPiece U (frontier (tail n))
  frontier_compact : ∀ n, IsCompact (frontier (tail n))
  no_compact_components : ∀ n, 0 < n → ∀ x : tail n,
    ¬ IsCompact (connectedComponent x : Set (tail n))
  bottom_components : ∀ n, 0 < n →
    (∀ y : tail n, ∃ x : {w : tail n | w.val ∈ range (bottom (U : Set P))},
      Joined x.val y) ∧
    (∀ x y : {w : tail n | w.val ∈ range (bottom (U : Set P))},
      Joined x.val y.val → Joined x y)
  top_components : ∀ n, 0 < n →
    (∀ y : tail n, ∃ x : {w : tail n | w.val ∈ range (top (U : Set P))},
      Joined x.val y) ∧
    (∀ x y : {w : tail n | w.val ∈ range (top (U : Set P))},
      Joined x.val y.val → Joined x y)
  bottom_relative_pi1 : ∀ n, 0 < n → RelativePi1Zero
    (tail n ∩ range (bottom (U : Set P))) (tail n) inter_subset_left
  top_relative_pi1 : ∀ n, 0 < n → RelativePi1Zero
    (tail n ∩ range (top (U : Set P))) (tail n) inter_subset_left
  alternating_h2 : ∀ n, 0 < n → Subsingleton (integralRelativeHomology 2
    {x : tail n | x.val ∈ frontier (tail n) ∪
      (tail n ∩ (if n % 2 = 1 then range (top (U : Set P))
                              else range (bottom (U : Set P))))})
  frontier_pi1 : ∀ n, 0 < n → ∀ x : frontier (tail n),
    Subsingleton (FundamentalGroup (frontier (tail n)) x)
  control : ∀ n, ProperEndExhaustion.StepControl (bottom (U : Set P)) (top (U : Set P))
    R.bottom_deformation.toHomotopy.toContinuousMap R.top_deformation.toHomotopy.toContinuousMap
    (closure (tail n)ᶜ) (closure (tail (n+1))ᶜ)

/-- Marked carrier and faces, including the prescribed side collar.
Intrinsic boundary/neat corners and the Morse-relative bridge remain DESIGN-OPEN. -/
structure RelTriad (U : Opens P) where
  carrier : Set (W U)
  lower : Set (W U)
  upper : Set (W U)
  side : Set (W U)
  edge : Set (W U)
  boundary : Set (W U)
  compact : IsCompact carrier
  lower_compact : IsCompact lower
  upper_compact : IsCompact upper
  side_compact : IsCompact side
  lower_in : lower ⊆ carrier
  upper_in : upper ⊆ carrier
  side_in : side ⊆ carrier
  boundary_eq : boundary = lower ∪ side ∪ upper
  edge_eq : edge = side ∩ lower
  side_chart : side ≃ₜ edge × unitInterval
  side_lower : ∀ x : side, x.val ∈ lower ↔ (side_chart x).2 = 0
  side_upper : ∀ x : side, x.val ∈ upper ↔ (side_chart x).2 = 1

abbrev Sphere2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Actual spheres, normal neighborhoods and chain boundary in one compact middle.
A relative handle filtration and comparison to R.data are not inferred from this record. -/
structure Relative23 {U : Opens P} (Z : RelTriad U) where
  two : ℕ
  three : ℕ
  middle : Set (W U)
  middle_in : middle ⊆ Z.carrier
  middle_compact : IsCompact middle
  smooth : SmoothFourPiece U middle
  ascending : Fin two → C(Sphere2,middle)
  descending : Fin three → C(Sphere2,middle)
  ascending_emb : ∀ j, IsClosedEmbedding (ascending j)
  descending_emb : ∀ k, IsClosedEmbedding (descending k)
  ascending_tube : Fin two → C(Sphere2 × Disk 2,middle)
  descending_tube : Fin three → C(Sphere2 × Disk 2,middle)
  ascending_tube_emb : ∀ j, IsClosedEmbedding (ascending_tube j)
  descending_tube_emb : ∀ k, IsClosedEmbedding (descending_tube k)
  ascending_core : ∀ j s (a : Disk 2), a.val = 0 → ascending_tube j (s,a) = ascending j s
  descending_core : ∀ k s (a : Disk 2), a.val = 0 → descending_tube k (s,a) = descending k s
  boundary : (Fin three → ℤ) →ₗ[ℤ] (Fin two → ℤ)

/-- Seven arrows, EIGHT spaces, with the literal source/target and inclusion maps. -/
structure SevenDeath {U : Opens P} (A B : Set (W U)) where
  stage : Fin 8 → Set (W U)
  first : stage 0 = A
  last : stage 7 = B
  compact : ∀ j, IsCompact (stage j)
  smooth : ∀ j, SmoothFourPiece U (stage j)
  inclusion : ∀ j : Fin 7, stage j.castSucc ⊆ stage j.succ
  death : ∀ j : Fin 7, Pi1Zero (stage j.castSucc) (stage j.succ) (inclusion j)

/-- Concrete carriers for Spec0--5. Diagram incidence, slab attachment, the native
relative handle realization and the geometric meaning of the homology basis are
named separately in MissingDefinitions, rather than supplied as arbitrary proofs. -/
structure Blueprint {U : Opens P} (R : OriginalRealization U) (E : ImprovedEnds R) where
  z : ℕ → RelTriad U
  B : ℕ → RelTriad U
  X : ℕ → RelTriad U
  slabCount : ℕ
  slabs : ℕ → Fin slabCount → RelTriad U
  Bhandles : ∀ i, Relative23 (B i)
  Xhandles : ∀ i, Relative23 (X i)
  B_in : ∀ i, (B i).carrier ⊆ (z i).carrier
  X_closed_carving : ∀ i, (X i).carrier = closure ((z i).carrier \ (B i).carrier)
  B_boundary_zero : ∀ i, (Bhandles i).boundary = 0
  B_pi1_lower : ∀ i, Pi1Iso (B i).lower (B i).carrier (B i).lower_in
  B_pi1_upper : ∀ i, Pi1Iso (B i).upper (B i).carrier (B i).upper_in
  X_pi1_lower : ∀ i, Pi1Iso (X i).lower (X i).carrier (X i).lower_in
  X_pi1_upper : ∀ i, Pi1Iso (X i).upper (X i).carrier (X i).upper_in
  tailIndex : ℕ → ℕ
  tailIndex_strict : StrictMono tailIndex
  homology_basis : ∀ i, Module.Basis (Fin (Bhandles i).three) ℤ
    (integralRelativeHomology 3 {x : E.tail (tailIndex i) |
      x.val ∈ frontier (E.tail (tailIndex i)) ∪
        (E.tail (tailIndex i) ∩ (if tailIndex i % 2 = 1 then range (top (U : Set P))
                                                     else range (bottom (U : Set P))))})
  deathSource : Fin 3 → ℕ → Set (W U)
  deathTarget : Fin 3 → ℕ → Set (W U)
  seven : ∀ f i, SevenDeath (deathSource f i) (deathTarget f i)

/-- A finite family of the EXISTING model towers embedded in an actual four-piece.
Six layers means Stage T 5. Model/Whitney-framing comparisons remain DESIGN-OPEN. -/
structure TowerFamily {U : Opens P} (S : Set (W U)) where
  count : ℕ
  tree : Fin count → LevelTree
  tower : ∀ j, TowerIn S (tree j) 5
  disjoint : Pairwise (fun i j => Disjoint (range (tower i).e) (range (tower j).e))

/-- Both kinds of extended middle levels are subsets of the SAME W. The first
arrow supplies spherical/group-ring data, the other six supply tower existence. -/
structure MiddleTowers {U : Opens P} {R : OriginalRealization U} {E : ImprovedEnds R}
    (B : Blueprint R E) where
  N : ℕ → Fin 8 → Set (W U)
  M : ℕ → Fin 15 → Set (W U)
  Nfirst : ∀ i, N i 0 = (B.Bhandles i).middle
  Mfirst : ∀ i, M i 0 = (B.Xhandles i).middle
  Nsmooth : ∀ i j, SmoothFourPiece U (N i j)
  Msmooth : ∀ i j, SmoothFourPiece U (M i j)
  Nnested : ∀ i (j : Fin 7), N i j.castSucc ⊆ N i j.succ
  Mnested : ∀ i (j : Fin 14), M i j.castSucc ⊆ M i j.succ
  Ndeath : ∀ i (j : Fin 7), Pi1Zero (N i j.castSucc) (N i j.succ) (Nnested i j)
  Mdeath : ∀ i (j : Fin 14), Pi1Zero (M i j.castSucc) (M i j.succ) (Mnested i j)
  BT : ∀ i, TowerFamily (N i 7)
  XT : ∀ i, TowerFamily (M i 14)
  Kplus : ℕ → Set (W U)
  Kminus : ℕ → Set (W U)
  mainSections : ℕ → Set (W U)
  pairing : ∀ i, (Fin (B.Xhandles i).three → ℤ) ≃ₗ[ℤ] (Fin (B.Xhandles i).two → ℤ)

/-- Consumer-level threading on the ACTUAL extended middles; deliberately does
not identify raw/corrected infinite Casson models or claim flatness for free. -/
structure Threaded {U : Opens P} {R : OriginalRealization U} {E : ImprovedEnds R}
    {B : Blueprint R E} (T : MiddleTowers B) : Prop where
  Bhandle : ∀ i j, HandleThrough ((T.BT i).tower j)
  Xhandle : ∀ i j, HandleThrough ((T.XT i).tower j)

/-- A topological isotopy with both joint continuities and a compact support. -/
structure LevelIsotopy {U : Opens P} (S : Set (W U)) where
  map : unitInterval → (S ≃ₜ S)
  joint : Continuous (fun tx : unitInterval × S => map tx.1 tx.2)
  inverse_joint : Continuous (fun tx : unitInterval × S => (map tx.1).symm tx.2)
  initial : ∀ x, map 0 x = x
  support : Set S
  compact_support : IsCompact support
  fixed_outside : ∀ t x, x ∉ support → map t x = x
  boundary : Set S
  fixed_boundary : ∀ t x, x ∈ boundary → map t x = x

/-- Deferred isotopies at all N^1 and M^2. Their geometric action on the
actual handle traces and return along R's gradient tracks is DESIGN-OPEN. -/
structure GrandIsotopy {U : Opens P} {R : OriginalRealization U} {E : ImprovedEnds R}
    {B : Blueprint R E} (T : MiddleTowers B) where
  Bmove : ∀ i, LevelIsotopy (T.N i 7)
  Xmove : ∀ i, LevelIsotopy (T.M i 14)
  local_supports : LocallyFinite (fun i =>
    (Subtype.val '' (Bmove i).support) ∪ (Subtype.val '' (Xmove i).support) : ℕ → Set (W U))

/-- Fully marked product on one triad, respecting its prescribed SIDE coordinates. -/
structure TriadProduct {U : Opens P} (Z : RelTriad U) where
  e : Z.carrier ≃ₜ (Z.lower × unitInterval)
  lower : ∀ x : Z.lower, e ⟨x.val, Z.lower_in x.property⟩ = (x,0)
  upper : ∀ x : Z.carrier, x.val ∈ Z.upper ↔ (e x).2 = 1
  side : ∀ x : Z.side,
    ((e ⟨x.val, Z.side_in x.property⟩).1.val, (e ⟨x.val, Z.side_in x.property⟩).2) =
      ((Z.side_chart x).1.val, (Z.side_chart x).2)

/-- Actual exchanged chunks. NO global target charts or product coordinate is
an input. Face incidence and the precise exchanged handle traces remain open. -/
structure CancelledChunks {U : Opens P} {R : OriginalRealization U} {E : ImprovedEnds R}
    (B : Blueprint R E) where
  Z : ℕ → RelTriad U
  products : ∀ i, TriadProduct (Z i)
  cover : ∀ w : W U, ∃ i, w ∈ (Z i).carrier
  locallyFinite : LocallyFinite (fun i => (Z i).carrier)
  /-- Carriers of the exchanged three-handles of B_i, BEFORE and AFTER exchange. -/
  removed : ℕ → Set (W U)
  added : ℕ → Set (W U)
  exchange : ∀ i, (Z i).carrier = closure ((B.z i).carrier \ removed i) ∪ added i

/-- DESIGN-OPEN signature of precisely the missing interpretations. These are
indexed relations on the above actual data, NOT new axioms and NOT facts.
No theorem in this packet quantifies existentially over this signature.
Defining these fields faithfully (including all listed obligations) is required
before H1--H6 can be treated as finalized mathematical targets. -/
structure MissingDefinitions {U : Opens P} (R : OriginalRealization U) where
  /-- Neat frontiers, finite protected back/forth exchanges, comparisons to R.data,
  preservation of whole-time control, physical boundary and cofinal reindexing. -/
  end_exchanges : ImprovedEnds R → Prop
  /-- Relative 2/3 handle filtrations on each compact triad, including critical
  points on the other physical end, collars, alternating inversion, comparison
  to R.data/inputs/realization. NOT just an index restriction on R.function. -/
  relative_morse : ∀ E : ImprovedEnds R, Blueprint R E → Prop
  /-- Diagram10.6 exact incidence; slabs as relative collars on W; Spec0--2;
  Spec3's C3 basis represented by these handles; Spec4 carving and underneath
  slides; Spec5's THREE specified endpoint inclusions and inherited subdivision. -/
  blueprint_specs : ∀ E : ImprovedEnds R, Blueprint R E → Prop
  /-- Lemma10.2 integral and mod-p duality/primitivity; actual Casson moves;
  group-ring intersections; negligible unions and geometric/even duals; framed
  Whitney circles pairing ALL B intersections and ALL excess X intersections;
  K^+ and K^- pushed along R's tracks, main sections; X handle slides realizing
  delta and the W×I same-pairing argument. Model identification is included. -/
  whitney_towers : ∀ (E : ImprovedEnds R) (B : Blueprint R E), MiddleTowers B → Prop
  /-- The flat framed root-handle coordinates, relative collars and their return
  to original levels along the SAME nonsingular gradient tracks; raw/corrected
  Casson comparison and Theorems5.1/1.1 in their actual consumed form. -/
  flat_framed_return : ∀ (E : ImprovedEnds R) (B : Blueprint R E)
    (T : MiddleTowers B), Threaded T → Prop
  /-- Actual singleton standard transverse delta intersections after the moves,
  B_i and B_(i+1) three-handles off their two-handles, boundary/support matching,
  isotopy of descending three-manifolds and no smooth-category assertion. -/
  whitney_action : ∀ (E : ImprovedEnds R) (B : Blueprint R E)
    (T : MiddleTowers B), GrandIsotopy T → Prop
  /-- Removed/added are the moved B_i and upside-down B_(i+1) handle traces;
  exact shared-face/slab collars and marked endpoints on the actual bottom/top;
  every complete line traverses at most two chunks. NOT a map to P×I. -/
  exchanged_chunk_geometry : ∀ (E : ImprovedEnds R) (B : Blueprint R E),
    CancelledChunks B → Prop

end Poincare4D.Section10Skeleton
