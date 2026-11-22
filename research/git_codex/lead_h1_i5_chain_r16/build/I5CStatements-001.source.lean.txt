import H1I2Status
import DifferentialGeometry.Topology.FundamentalGroup.BasepointChange

/-!
# §10 H1 Improvement 5 (`i5GeometryW`) — FROZEN Leaf Statements (`I5C`)

Definitions and frozen leaf interfaces for Freedman's fifth improvement (Freedman 1982, p. 442,
F:3530–3536): back-and-forth trading of interior 5-dimensional 2-handles to make every component
of `frontier X` simply connected while preserving `Inv1–4`.
Nothing here claims any open leaf; original theorem `poincare_4d_topological` is INCOMPLETE.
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

/-! ## Canonical boundary circle loop and normal π₁ generation -/

/-- The unit circle point `(cos(2πt), sin(2πt))` in `Disk 2`. -/
def circlePoint (t : unitInterval) : Disk 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]

theorem circlePoint_norm (t : unitInterval) : ‖circlePoint t‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  change Real.sqrt (Real.cos (2 * Real.pi * t) ^ 2 + Real.sin (2 * Real.pi * t) ^ 2) = 1
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

theorem circlePoint_mem_sphere (t : unitInterval) :
    circlePoint t ∈ sphere (0 : Disk 2) 1 := by
  simp [circlePoint_norm]

theorem circlePoint_continuous : Continuous circlePoint := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)
  · exact Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)

theorem circlePoint_one : circlePoint 1 = circlePoint 0 := by
  ext i
  fin_cases i <;> simp [circlePoint]

/-- Basepoint `(1, 0)` on `sphere (0 : Disk 2) 1`. -/
def circleBase : sphere (0 : Disk 2) 1 :=
  ⟨circlePoint 0, circlePoint_mem_sphere 0⟩

/-- Standard once-around boundary loop on `sphere (0 : Disk 2) 1`. -/
def circleLoop : Path circleBase circleBase where
  toFun t := ⟨circlePoint t, circlePoint_mem_sphere t⟩
  continuous_toFun := circlePoint_continuous.subtype_mk circlePoint_mem_sphere
  source' := rfl
  target' := Subtype.ext circlePoint_one

/-- A finite list of loops in `M` normally generates `π₁(M, x)` at every basepoint `x`.
When `r = 0`, this is equivalent to `∀ x : M, Subsingleton (FundamentalGroup M x)`. -/
def GeneratesPi1Normal {M : Type*} [TopologicalSpace M] {r : ℕ}
    (base : Fin r → M) (loop : ∀ i, Path (base i) (base i)) : Prop :=
  ∀ x : M, Subgroup.normalClosure
    { g : FundamentalGroup M x | ∃ (i : Fin r) (β : Path x (base i)),
      g = fundamentalGroupChangeBasepoint β (CategoryTheory.End.of ⟦loop i⟧) } = ⊤

/-! ## Frontier agreement off support closure and untouched loop lifting -/

theorem frontier_eq_off_closure {X Y O : Set (W U)} (hout : Y \ O = X \ O)
    {w : W U} (hw : w ∉ closure O) : w ∈ frontier Y ↔ w ∈ frontier X := by
  have hG : IsOpen (closure O)ᶜ := isClosed_closure.isOpen_compl
  have hagree : Y ∩ (closure O)ᶜ = X ∩ (closure O)ᶜ := by
    ext z
    constructor
    · rintro ⟨hzY, hzO⟩
      have h1 : z ∈ Y \ O := ⟨hzY, fun h => hzO (subset_closure h)⟩
      rw [hout] at h1
      exact ⟨h1.1, hzO⟩
    · rintro ⟨hzX, hzO⟩
      have h1 : z ∈ X \ O := ⟨hzX, fun h => hzO (subset_closure h)⟩
      rw [← hout] at h1
      exact ⟨h1.1, hzO⟩
  have hcl : w ∈ closure Y ↔ w ∈ closure X :=
    ⟨mem_closure_of_inter_eq hG hagree hw, mem_closure_of_inter_eq hG hagree.symm hw⟩
  have hint : w ∈ interior Y ↔ w ∈ interior X := by
    constructor
    · intro h
      have h1 : w ∈ interior (Y ∩ (closure O)ᶜ) := by
        rw [interior_inter, hG.interior_eq]; exact ⟨h, hw⟩
      rw [hagree, interior_inter] at h1
      exact h1.1
    · intro h
      have h1 : w ∈ interior (X ∩ (closure O)ᶜ) := by
        rw [interior_inter, hG.interior_eq]; exact ⟨h, hw⟩
      rw [← hagree, interior_inter] at h1
      exact h1.1
  exact and_congr hcl (not_congr hint)

/-- Lift basepoints of loops avoiding `closure O` from `frontier X` to `frontier Y`. -/
def liftUntouchedBase {X Y O : Set (W U)} (hout : Y \ O = X \ O)
    {r : ℕ} {base : Fin r → frontier X} {loop : ∀ i, Path (base i) (base i)}
    (hdisj : ∀ i t, (loop i t).val ∉ closure O) (i : Fin r) : frontier Y :=
  ⟨(base i).val, (frontier_eq_off_closure hout (by
    have h0 := hdisj i 0; rw [(loop i).source] at h0; exact h0)).mpr (base i).property⟩

/-- Lift loops avoiding `closure O` from `frontier X` to `frontier Y`. -/
def liftUntouchedLoop {X Y O : Set (W U)} (hout : Y \ O = X \ O)
    {r : ℕ} {base : Fin r → frontier X} {loop : ∀ i, Path (base i) (base i)}
    (hdisj : ∀ i t, (loop i t).val ∉ closure O) (i : Fin r) :
    Path (liftUntouchedBase hout hdisj i) (liftUntouchedBase hout hdisj i) where
  toFun t := ⟨(loop i t).val, (frontier_eq_off_closure hout (hdisj i t)).mpr (loop i t).property⟩
  continuous_toFun := (continuous_subtype_val.comp (loop i).continuous).subtype_mk _
  source' := Subtype.ext (congrArg (Subtype.val : frontier X → W U) (loop i).source)
  target' := Subtype.ext (congrArg (Subtype.val : frontier X → W U) (loop i).target)

/-- Cast `Disk 2` to `Disk k` when `k = 2` (definitionally `id` when `hk = rfl`). -/
def diskCast {k : ℕ} (hk : k = 2) : Disk 2 → Disk k :=
  hk ▸ id

theorem diskCast_mem_sphere {k : ℕ} (hk : k = 2) {z : Disk 2} (hz : z ∈ sphere (0 : Disk 2) 1) :
    diskCast hk z ∈ sphere (0 : Disk k) 1 := by
  subst hk; exact hz

theorem diskCast_continuous {k : ℕ} (hk : k = 2) : Continuous (diskCast hk) := by
  subst hk; exact continuous_id

theorem siteBoundary_mem {X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (S : HandleSiteR2 X N mode) (hp : S.placement = .interior) (hk : S.k = 2)
    (t : unitInterval) : S.core (diskCast hk (circlePoint t)) ∈ frontier X := by
  apply S.attaching
  refine ⟨diskCast hk (circlePoint t), ?_, rfl⟩
  rw [hp]; exact diskCast_mem_sphere hk (circlePoint_mem_sphere t)

/-- Boundary basepoint of an interior 2-handle site. -/
def siteBoundaryBase {X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (S : HandleSiteR2 X N mode) (hp : S.placement = .interior) (hk : S.k = 2) : frontier X :=
  ⟨S.core (diskCast hk (circlePoint 0)), siteBoundary_mem S hp hk 0⟩

/-- Boundary attaching loop of an interior 2-handle site. -/
def siteBoundaryLoop {X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (S : HandleSiteR2 X N mode) (hp : S.placement = .interior) (hk : S.k = 2) :
    Path (siteBoundaryBase S hp hk) (siteBoundaryBase S hp hk) :=
  { toFun := fun t => ⟨S.core (diskCast hk (circlePoint t)), siteBoundary_mem S hp hk t⟩
    continuous_toFun :=
      (S.smooth.continuous.comp ((diskCast_continuous hk).comp circlePoint_continuous)).subtype_mk
        (siteBoundary_mem S hp hk)
    source' := rfl
    target' := Subtype.ext (congrArg (fun z => S.core (diskCast hk z)) circlePoint_one) }

/-! ## Transverse embedded interior 2-disks -/

/-- The opposite side of `X` from `coreSide X mode`. -/
def oppositeSide (X : Set (W U)) : Mode → Set (W U)
  | .attach => interior X
  | .subtract => Xᶜ

/-- A smoothly embedded 2-disk in `B ∩ interiorStratum U` whose boundary lies in `frontier X`,
meeting `frontier X` transversally (both along its boundary and in its interior). -/
structure TransverseInteriorDisk (X : Set (W U)) (N : NeatFrontier U X) (B : Set (W U)) where
  map : Disk 2 → W U
  smooth : ContMDiff 𝓘(ℝ, Disk 2) nativeModel ∞ map
  injOn : InjOn map (closedBall 0 1)
  immersion : ∀ z ∈ closedBall (0 : Disk 2) 1,
    Injective (mfderiv 𝓘(ℝ, Disk 2) nativeModel map z)
  in_band : map '' closedBall 0 1 ⊆ B
  in_interior : map '' closedBall 0 1 ⊆ interiorStratum U
  boundary_frontier : map '' sphere 0 1 ⊆ frontier X
  transverse_level : ∀ z ∈ closedBall (0 : Disk 2) 1, map z ∈ frontier X →
    fderiv ℝ (N.ρ ∘ map) z ≠ 0
  transverse_boundary : ∀ z ∈ sphere (0 : Disk 2) 1, fderiv ℝ (N.ρ ∘ map) z z ≠ 0

def TransverseInteriorDisk.disk {X : Set (W U)} {N : NeatFrontier U X} {B : Set (W U)}
    (D : TransverseInteriorDisk X N B) : Set (W U) :=
  D.map '' closedBall 0 1

def TransverseInteriorDisk.boundaryBase {X : Set (W U)} {N : NeatFrontier U X} {B : Set (W U)}
    (D : TransverseInteriorDisk X N B) : frontier X :=
  ⟨D.map (circlePoint 0), D.boundary_frontier ⟨circlePoint 0, circlePoint_mem_sphere 0, rfl⟩⟩

def TransverseInteriorDisk.boundaryLoop {X : Set (W U)} {N : NeatFrontier U X} {B : Set (W U)}
    (D : TransverseInteriorDisk X N B) : Path D.boundaryBase D.boundaryBase where
  toFun t := ⟨D.map (circlePoint t),
    D.boundary_frontier ⟨circlePoint t, circlePoint_mem_sphere t, rfl⟩⟩
  continuous_toFun := (D.smooth.continuous.comp circlePoint_continuous).subtype_mk _
  source' := rfl
  target' := Subtype.ext (congrArg D.map circlePoint_one)

/-- Interior points of the 2-disk mapped into `frontier X`. -/
def interiorMeet (X : Set (W U)) {N : NeatFrontier U X} {B : Set (W U)}
    (D : TransverseInteriorDisk X N B) : Set (Disk 2) :=
  ball (0 : Disk 2) 1 ∩ D.map ⁻¹' frontier X

/-- Connected components of the interior intersection `interiorMeet X D`. -/
def interiorMeetComps (X : Set (W U)) {N : NeatFrontier U X} {B : Set (W U)}
    (D : TransverseInteriorDisk X N B) : Set (Set (Disk 2)) :=
  { C | ∃ z ∈ interiorMeet X D, C = connectedComponentIn (interiorMeet X D) z }

/-! ## Frozen Leaves (L1–L7) -/

variable (U) in
/-- **L1 (I5a, size M)**: `π₁` of a compact neat frontier is finitely generated across all components. -/
def FrontierPi1FGLeaf : Prop :=
  ∀ (X : Set (W U)), Nonempty (NeatFrontier U X) → IsCompact (frontier X) →
    ∃ (r : ℕ) (base : Fin r → frontier X) (loop : ∀ i, Path (base i) (base i)),
      GeneratesPi1Normal base loop

/-- **L2 (I5b-1, size S)**: Finitely many frontier loops above `level (m+1)` contract in one band `band R m b`. -/
def FiniteFrontierNullHomotopyLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m h : ℕ) (X : Set (W U)), IsClosed X →
    X ⊆ {x | R.inputs.level (m + 1) < R.function x} →
    ∀ (r : ℕ) (base : Fin r → frontier X) (loop : ∀ i, Path (base i) (base i)),
      ∃ b : ℕ, h ≤ b ∧
        ∀ i, ∃ F : ((loop i).map continuous_subtype_val).Homotopy (Path.refl (base i).val),
          ∀ z, F z ∈ band R m b

variable (U) in
/-- **L3 (I5b-2, size XL, RISKIEST)**: Smooth embedded pairwise-disjoint transverse 2-disks in `B ∩ int W`
representing a generating loop family of `π₁(frontier X)`. -/
def TransverseDiskApproximationLeaf : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
    ∀ (B : Set (W U)), IsOpen B →
    ∀ (r : ℕ) (base : Fin r → frontier X) (loop : ∀ i, Path (base i) (base i)),
      GeneratesPi1Normal base loop →
      (∀ i, ∃ F : ((loop i).map continuous_subtype_val).Homotopy (Path.refl (base i).val),
        ∀ z, F z ∈ B) →
      ∃ D : Fin r → TransverseInteriorDisk X N B,
        Pairwise (fun i j => Disjoint (D i).disk (D j).disk) ∧
        GeneratesPi1Normal (fun i => (D i).boundaryBase) (fun i => (D i).boundaryLoop)

variable (U) in
/-- **L4 (I5b-3, size L, HIGH RISK)**: Finiteness of interior intersection components and extraction
of an innermost smoothly embedded sub-disk with a clean opposite-side collar. -/
def InnermostDiskPeelingLeaf : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (B : Set (W U)) (D : TransverseInteriorDisk X N B),
    (interiorMeetComps X D).Finite ∧
    ((interiorMeet X D).Nonempty →
      ∃ (mode : Mode) (e : Disk 2 → Disk 2) (V : Set (Disk 2)),
        ContMDiff 𝓘(ℝ, Disk 2) 𝓘(ℝ, Disk 2) ∞ e ∧
        InjOn e (closedBall 0 1) ∧
        (∀ z ∈ closedBall (0 : Disk 2) 1, Injective (fderiv ℝ e z)) ∧
        e '' closedBall 0 1 ⊆ ball 0 1 ∧
        IsOpen V ∧ V ⊆ ball 0 1 ∧ e '' closedBall 0 1 ⊆ V ∧
        e '' sphere 0 1 ⊆ interiorMeet X D ∧
        D.map '' (e '' ball 0 1) ⊆ coreSide X mode ∧
        (∀ z ∈ sphere (0 : Disk 2) 1, Transverse mode (N.ρ ∘ D.map ∘ e) z) ∧
        D.map '' (V \ e '' closedBall 0 1) ⊆ oppositeSide X mode)

variable (U) in
/-- **L5 (I5c-π₁, size M–L)**: One interior 2-handle move preserves normal `π₁` generation by untouched
frontier loops and kills the attaching boundary loop. -/
def InteriorTwoHandlePi1Leaf : Prop :=
  ∀ (mode : Mode) (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
    ∀ (S : Fin 1 → HandleSiteR2 X N mode)
      (hp : (S 0).placement = .interior) (hk : (S 0).k = 2)
      (O : Set (W U)), IsOpen O → (S 0).disk ⊆ O →
    ∀ (Res : HandleResultR2 X N mode S O),
      (∀ (r : ℕ) (base : Fin r → frontier X) (loop : ∀ i, Path (base i) (base i))
        (hdisj : ∀ i t, (loop i t).val ∉ closure O),
        GeneratesPi1Normal base loop →
        GeneratesPi1Normal (liftUntouchedBase Res.outside hdisj)
          (liftUntouchedLoop Res.outside hdisj)) ∧
      (∀ (r : ℕ) (base : Fin r → frontier X) (loop : ∀ i, Path (base i) (base i))
        (hdisj : ∀ i t, (loop i t).val ∉ closure O),
        GeneratesPi1Normal (Fin.cons (siteBoundaryBase (S 0) hp hk) base)
          (Fin.cons (siteBoundaryLoop (S 0) hp hk) loop) →
        GeneratesPi1Normal (liftUntouchedBase Res.outside hdisj)
          (liftUntouchedLoop Res.outside hdisj))

variable (U) in
/-- **L6 (I5d-123, size M)**: One interior 2-handle move with compact-closure support preserves `Inv1–3`. -/
def InteriorTwoHandleInv123Leaf : Prop :=
  ∀ (mode : Mode) (n : ℕ) (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
    InvUpTo 3 n X →
    ∀ (S : Fin 1 → HandleSiteR2 X N mode),
      (S 0).placement = .interior → (S 0).k = 2 →
      ∀ (O : Set (W U)), IsOpen O → IsCompact (closure O) → (S 0).disk ⊆ O →
    ∀ (Res : HandleResultR2 X N mode S O), InvUpTo 3 n Res.tail

variable (U) in
/-- **L7 (I5d-4, size M–L)**: One interior 2-handle move preserves `Inv4`. -/
def InteriorTwoHandleInv4Leaf : Prop :=
  ∀ (mode : Mode) (n : ℕ) (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
    Inv4 n X →
    ∀ (S : Fin 1 → HandleSiteR2 X N mode),
      (S 0).placement = .interior → (S 0).k = 2 →
      ∀ (O : Set (W U)), IsOpen O → (S 0).disk ⊆ O →
    ∀ (Res : HandleResultR2 X N mode S O), Inv4 n Res.tail

end Poincare4D.H1.Handle.I5C
