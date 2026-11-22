import I5CStatements

/-!
# §10 H1 Improvement 5 (`I5C`) — Reduction of Risk #1 (`TransverseDiskApproximationLeaf`)

Splits the XL 5D general-position leaf `TransverseDiskApproximationLeaf U` into three smaller,
orthogonal geometric sub-leaves and proves `transverseDiskApproximationLeaf_of_subleaves`:
1. `FrontierEmbeddedGeneratorsLeaf U` (4D frontier loop perturbation to disjoint smooth circles
   in `frontier X ∩ B ∩ interiorStratum U`).
2. `SmoothEmbeddedDisksLeaf U` (5D embedded 2-disk filling of disjoint circles in `B ∩ int W`
   with nonzero radial derivative along `sphere 0 1`).
3. `InteriorTransversalityLeaf U` (compactly supported interior perturbation of pairwise disjoint
   radially-transverse disks to make `N.ρ ∘ D` regular at every frontier intersection).
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I5C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- A smoothly embedded circle in `frontier X ∩ B ∩ interiorStratum U`. -/
structure EmbeddedFrontierCircle (X B : Set (W U)) where
  map : Disk 2 → W U
  smooth : ContMDiff 𝓘(ℝ, Disk 2) nativeModel ∞ map
  injOn : InjOn map (sphere 0 1)
  in_frontier : map '' sphere 0 1 ⊆ frontier X
  in_band : map '' sphere 0 1 ⊆ B
  in_interior : map '' sphere 0 1 ⊆ interiorStratum U

def EmbeddedFrontierCircle.base {X B : Set (W U)} (C : EmbeddedFrontierCircle X B) : frontier X :=
  ⟨C.map (circlePoint 0), C.in_frontier ⟨circlePoint 0, circlePoint_mem_sphere 0, rfl⟩⟩

def EmbeddedFrontierCircle.loop {X B : Set (W U)} (C : EmbeddedFrontierCircle X B) :
    Path C.base C.base :=
  { toFun := fun t => ⟨C.map (circlePoint t), C.in_frontier ⟨circlePoint t, circlePoint_mem_sphere t, rfl⟩⟩
    continuous_toFun := (C.smooth.continuous.comp circlePoint_continuous).subtype_mk _
    source' := rfl
    target' := Subtype.ext (congrArg C.map circlePoint_one) }

/-- A smoothly embedded 2-disk in `B ∩ interiorStratum U` radially transverse to `frontier X`
along `sphere 0 1`, before interior transversality is enforced. -/
structure BoundaryTransverseDisk (X : Set (W U)) (N : NeatFrontier U X) (B : Set (W U)) where
  map : Disk 2 → W U
  smooth : ContMDiff 𝓘(ℝ, Disk 2) nativeModel ∞ map
  injOn : InjOn map (closedBall 0 1)
  immersion : ∀ z ∈ closedBall (0 : Disk 2) 1,
    Injective (mfderiv 𝓘(ℝ, Disk 2) nativeModel map z)
  in_band : map '' closedBall 0 1 ⊆ B
  in_interior : map '' closedBall 0 1 ⊆ interiorStratum U
  boundary_frontier : map '' sphere 0 1 ⊆ frontier X
  transverse_boundary : ∀ z ∈ sphere (0 : Disk 2) 1, fderiv ℝ (N.ρ ∘ map) z z ≠ 0

def BoundaryTransverseDisk.disk {X : Set (W U)} {N : NeatFrontier U X} {B : Set (W U)}
    (D : BoundaryTransverseDisk X N B) : Set (W U) :=
  D.map '' closedBall 0 1

def BoundaryTransverseDisk.boundaryBase {X : Set (W U)} {N : NeatFrontier U X} {B : Set (W U)}
    (D : BoundaryTransverseDisk X N B) : frontier X :=
  ⟨D.map (circlePoint 0), D.boundary_frontier ⟨circlePoint 0, circlePoint_mem_sphere 0, rfl⟩⟩

def BoundaryTransverseDisk.boundaryLoop {X : Set (W U)} {N : NeatFrontier U X} {B : Set (W U)}
    (D : BoundaryTransverseDisk X N B) : Path D.boundaryBase D.boundaryBase :=
  { toFun := fun t => ⟨D.map (circlePoint t),
      D.boundary_frontier ⟨circlePoint t, circlePoint_mem_sphere t, rfl⟩⟩
    continuous_toFun := (D.smooth.continuous.comp circlePoint_continuous).subtype_mk _
    source' := rfl
    target' := Subtype.ext (congrArg D.map circlePoint_one) }

variable (U) in
/-- **Sub-leaf L3a (4D boundary general position, M–L)**: replace generating frontier loops by
pairwise disjoint smoothly embedded circles in `frontier X ∩ B ∩ interiorStratum U`, preserving
normal `π₁` generation and null-homotopy in `B`. -/
def FrontierEmbeddedGeneratorsLeaf : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
    ∀ (B : Set (W U)), IsOpen B →
    ∀ (r : ℕ) (base : Fin r → frontier X) (loop : ∀ i, Path (base i) (base i)),
      GeneratesPi1Normal base loop →
      (∀ i, ∃ F : ((loop i).map continuous_subtype_val).Homotopy (Path.refl (base i).val),
        ∀ z, F z ∈ B) →
      ∃ C : Fin r → EmbeddedFrontierCircle X B,
        Pairwise (fun i j => Disjoint ((C i).map '' sphere 0 1) ((C j).map '' sphere 0 1)) ∧
        GeneratesPi1Normal (fun i => (C i).base) (fun i => (C i).loop) ∧
        (∀ i, ∃ F : (((C i).loop).map continuous_subtype_val).Homotopy (Path.refl (C i).base.val),
          ∀ z, F z ∈ B)

variable (U) in
/-- **Sub-leaf L3b (5D embedded 2-disk filling + boundary collar, L)**: fill pairwise disjoint
embedded circles in `frontier X ∩ B ∩ interiorStratum U` by pairwise disjoint smooth embedded
2-disks in `B ∩ interiorStratum U`, radially transverse along `sphere 0 1`. -/
def SmoothEmbeddedDisksLeaf : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
    ∀ (B : Set (W U)), IsOpen B →
    ∀ (r : ℕ) (C : Fin r → EmbeddedFrontierCircle X B),
      Pairwise (fun i j => Disjoint ((C i).map '' sphere 0 1) ((C j).map '' sphere 0 1)) →
      (∀ i, ∃ F : (((C i).loop).map continuous_subtype_val).Homotopy (Path.refl (C i).base.val),
        ∀ z, F z ∈ B) →
      ∃ D : Fin r → BoundaryTransverseDisk X N B,
        Pairwise (fun i j => Disjoint (D i).disk (D j).disk) ∧
        (∀ i, EqOn (D i).map (C i).map (sphere 0 1))

variable (U) in
/-- **Sub-leaf L3c (Interior Sard transversality, M–L)**: perturb one boundary-transverse embedded
disk inside an arbitrary open neighborhood `O ⊆ B` of its disk (rel `sphere 0 1`) so that `N.ρ ∘ D`
is regular at every frontier point in `closedBall 0 1`. -/
def InteriorTransversalityLeaf : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
    ∀ (B : Set (W U)), IsOpen B →
    ∀ (D : BoundaryTransverseDisk X N B),
      ∃ D' : TransverseInteriorDisk X N B,
        D'.disk ⊆ B ∧ EqOn D'.map D.map (sphere 0 1)

variable (U) in
/-- Version of L3c supporting pairwise disjointness for a finite disk family. -/
def DisjointInteriorTransversalityLeaf : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
    ∀ (B : Set (W U)), IsOpen B →
    ∀ (r : ℕ) (D : Fin r → BoundaryTransverseDisk X N B),
      Pairwise (fun i j => Disjoint (D i).disk (D j).disk) →
      ∃ D' : Fin r → TransverseInteriorDisk X N B,
        Pairwise (fun i j => Disjoint (D' i).disk (D' j).disk) ∧
        (∀ i, EqOn (D' i).map (D i).map (sphere 0 1))

/-- **Compiled Reduction of Risk #1 (XL)**: `TransverseDiskApproximationLeaf U` follows from
L3a (`FrontierEmbeddedGeneratorsLeaf`), L3b (`SmoothEmbeddedDisksLeaf`), and
L3c (`DisjointInteriorTransversalityLeaf`). -/
theorem transverseDiskApproximationLeaf_of_subleaves
    (hL3a : FrontierEmbeddedGeneratorsLeaf U)
    (hL3b : SmoothEmbeddedDisksLeaf U)
    (hL3c : DisjointInteriorTransversalityLeaf U) :
    TransverseDiskApproximationLeaf U := by
  intro X N hX B hB r base loop hgen hnull
  obtain ⟨C, hCdisj, hCgen, hCnull⟩ := hL3a X N hX B hB r base loop hgen hnull
  obtain ⟨D, hDdisj, hDbdry⟩ := hL3b X N hX B hB r C hCdisj hCnull
  obtain ⟨D', hD'disj, hD'bdry⟩ := hL3c X N hX B hB r D hDdisj
  refine ⟨D', hD'disj, ?_⟩
  intro x
  refine top_unique ((hCgen x).symm.le.trans (Subgroup.normalClosure_mono ?_))
  rintro g ⟨i, β, rfl⟩
  have hval : ∀ t, ((C i).loop t) = ((D' i).boundaryLoop t) := fun t => by
    apply Subtype.ext
    have h1 := hD'bdry i (circlePoint_mem_sphere t)
    have h2 := hDbdry i (circlePoint_mem_sphere t)
    exact (h1.trans h2).symm
  have hbase : (C i).base = (D' i).boundaryBase := hval 0
  have haux : ∀ {a b : frontier X} (hab : a = b) (p : Path a a) (q : Path b b) (β : Path x a),
      (∀ t, p t = q t) → ∃ β' : Path x b,
        fundamentalGroupChangeBasepoint β (CategoryTheory.End.of ⟦p⟧) =
          fundamentalGroupChangeBasepoint β' (CategoryTheory.End.of ⟦q⟧) := by
    rintro a _ rfl p q β hpq
    have hpeq : p = q := Path.ext (funext hpq)
    subst hpeq; exact ⟨β, rfl⟩
  obtain ⟨β', hβ'⟩ := haux hbase (C i).loop (D' i).boundaryLoop β hval
  exact ⟨i, β', hβ'⟩

end Poincare4D.H1.Handle.I5C
