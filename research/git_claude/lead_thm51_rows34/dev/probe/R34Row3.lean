import R34Carrier
import TorusCommutatorTarget

/-!
# LEAD-CL-THM51-R34, module 2 (FROZEN): row 3, complement and distinguished dual

Freedman 1982 pp. 386–388 (Lemma 4.1, Lemma 4.2, first sentences of the proof of Theorem 4.1), on the
revision-3 corrected carrier.

Definitions (no choice is made from a desired conclusion):
* `linkingCircle T m d hd v` : the small linking circle to the core of the node `(d,v)`: the normal
  circle of radius `normalRadius/2` over the regular base point `2i` of the outside chart.
* `distinguishedTorus T m d hd v k` : the distinguished torus (p. 377) of the kink `k` of the node
  `(d,v)`: the torus `‖z‖ = normalRadius`, `‖w‖ = normalRadius + gap/2` of the literal plumbing chart.
* `DiskFilling`, `CircleFilling` : a disk with prescribed boundary circle.
* `TorusCompression` : the surgery datum of Lemma 4.2; `TorusCompression.sphere` is the surgered
  sphere, DEFINED from the torus and the cap on the boundary sphere of the solid cylinder.
* `Row3Output D` : what row 3 hands to row 4.

Statements (`...Target : Prop`) are UNPROVED targets.  Nothing in this file proves one of them.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.Thm51Rows34
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount rootVertex)
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open PlacementContractR3

/-! ## Circles, disks -/

abbrev S1 := sphere (0 : ℂ) 1
abbrev UnitDisk := closedBall (0 : ℂ) 1

/-- The boundary point of the unit disk. -/
def rim (z : S1) : UnitDisk := ⟨z.val,sphere_subset_closedBall z.property⟩

theorem continuous_rim : Continuous rim := continuous_subtype_val.subtype_mk _

/-- A disk in `X` whose boundary circle is `γ`. Its existence is a nullhomotopy of `γ`. -/
structure DiskFilling {X : Type*} [TopologicalSpace X] (γ : C(S1,X)) where
  disk : C(UnitDisk,X)
  boundary_eq : ∀ z : S1, disk (rim z) = γ z

/-- A disk in the complement of the low spine `C_{1..j+1}` bounding the stage circle `γ`. -/
structure CircleFilling {T : LevelTree} {m : ℕ} (D : Spines T m) (j : Fin (m+1))
    (γ : C(S1,Stage T m)) where
  disk : C(UnitDisk,SpineComplement D j)
  boundary_eq : ∀ z : S1, (disk (rim z)).val = γ z

/-! ## The small linking circle (p. 388 l. 1311, p. 391 l. 1473) -/

/-- The small linking circle to the core of the node `(d,v)`. -/
def linkingCircle (T : LevelTree) (m d : ℕ) (hd : d ≤ m) (v : Vertex T d) : C(S1,Stage T m) :=
  ⟨fun z => blockIn T m d hd v (FiniteKinkPlumbing.outsideInclusion (T.sign d v)
      (ThreeStageMeridian.meridianOutside (T.kinkCount d v) z)),
    (blockIn T m d hd v).continuous.comp
      ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion _).continuous.comp
        (ThreeStageMeridian.continuous_meridianOutside _))⟩

theorem stageMap_linkingCircle (T : LevelTree) {n m : ℕ} (h : n ≤ m) (d : ℕ) (hd : d ≤ n)
    (v : Vertex T d) (z : S1) :
    stageMap T h (linkingCircle T n d hd v z) = linkingCircle T m d (hd.trans h) v z := rfl

/-! ## The distinguished torus (p. 377 l. 888–890, p. 386 l. 1251–1253) -/

/-- The distinguished torus in the realization coordinates of one plumbing chart. -/
def torusAmbient (p : S1 × S1) : KinkyPlumbing.Ambient :=
  (normalRadius • (p.1 : ℂ),ThreeStageMeridian.faceRadius • (p.2 : ℂ))

theorem torusAmbient_mem (p : S1 × S1) :
    torusAmbient p ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  right
  constructor
  · change ‖normalRadius • (p.1 : ℂ)‖ ≤ normalRadius
    rw [norm_smul,mem_sphere_zero_iff_norm.mp p.1.property,mul_one,
      Real.norm_of_nonneg (by norm_num [normalRadius])]
  · change ‖ThreeStageMeridian.faceRadius • (p.2 : ℂ)‖ ≤ portRadius
    rw [norm_smul,mem_sphere_zero_iff_norm.mp p.2.property,mul_one,
      Real.norm_of_nonneg (by norm_num [ThreeStageMeridian.faceRadius,BoundaryPeriodicLocal.gap,
        portRadius,normalRadius])]
    norm_num [ThreeStageMeridian.faceRadius,BoundaryPeriodicLocal.gap,portRadius,normalRadius]

theorem continuous_torusAmbient : Continuous torusAmbient := by
  unfold torusAmbient
  fun_prop

/-- The distinguished torus of one literal plumbing chart. -/
def torusPatch (negative : Bool) : C(S1 × S1,GlobalSelfPlumbing.LocalPatch negative) :=
  ⟨fun p => (KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius ≤ portRadius)).symm ⟨torusAmbient p,torusAmbient_mem p⟩,
    (KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius ≤ portRadius)).symm.continuous.comp
      (continuous_torusAmbient.subtype_mk torusAmbient_mem)⟩

/-- The distinguished torus of the kink `k` of the node `(d,v)`, in the finite stage. -/
def distinguishedTorus (T : LevelTree) (m d : ℕ) (hd : d ≤ m) (v : Vertex T d)
    (k : Fin (T.kinkCount d v)) : C(S1 × S1,Stage T m) :=
  ⟨fun p => blockIn T m d hd v
      (FiniteKinkPlumbing.localInclusion (T.sign d v) k (torusPatch (T.sign d v k) p)),
    (blockIn T m d hd v).continuous.comp
      ((FiniteKinkPlumbing.isClosedEmbedding_localsInclusion (T.sign d v)).continuous.comp
        (continuous_sigmaMk.comp (torusPatch (T.sign d v k)).continuous))⟩

theorem stageMap_distinguishedTorus (T : LevelTree) {n m : ℕ} (h : n ≤ m) (d : ℕ) (hd : d ≤ n)
    (v : Vertex T d) (k : Fin (T.kinkCount d v)) (p : S1 × S1) :
    stageMap T h (distinguishedTorus T n d hd v k p) =
      distinguishedTorus T m d (hd.trans h) v k p := rfl

/-- The unit of the circle. -/
def one : S1 := ⟨1,by simp⟩

/-! ## Lemma 4.2: compressing a torus (p. 388 l. 1313–1320) -/

/-- The point `c · e^{2πit}` of the circle. -/
def turn (c : S1) (t : unitInterval) : S1 :=
  ⟨(c : ℂ) * (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ),by
    rw [mem_sphere_zero_iff_norm,norm_mul,mem_sphere_zero_iff_norm.mp c.property,
      Circle.norm_coe,mul_one]⟩

theorem turn_zero (c : S1) : turn c 0 = c := by
  apply Subtype.ext
  simp [turn]

theorem turn_one (c : S1) : turn c 1 = c := by
  apply Subtype.ext
  simp [turn,Circle.exp_two_pi]

theorem continuous_turn (c : S1) : Continuous (turn c) :=
  Continuous.subtype_mk (continuous_const.mul (continuous_subtype_val.comp
    (Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)))) _

/-- **Lemma 4.2, surgery datum.** A disk bounding the first generator `u ↦ τ (u,phase)`.
"Use a null homotopy of one generator of τ to surgery τ into an immersed sphere." -/
structure TorusCompression {X : Type*} [TopologicalSpace X] (τ : C(S1 × S1,X)) where
  phase : S1
  cap : C(UnitDisk,X)
  cap_boundary : ∀ u : S1, cap (rim u) = τ (u,phase)

/-- The boundary of the solid cylinder `D² × [0,1]`: a 2-sphere. -/
def cylinderSphere : Set (UnitDisk × unitInterval) :=
  {p | ‖(p.1 : ℂ)‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1}
abbrev CylinderSphere := ↥cylinderSphere

namespace TorusCompression
variable {X : Type*} [TopologicalSpace X] {τ : C(S1 × S1,X)} (K : TorusCompression τ)

def piece : Bool → Set CylinderSphere
  | true => {p | ‖(p.val.1 : ℂ)‖ = 1}
  | false => {p | p.val.2 = 0 ∨ p.val.2 = 1}

theorem isClosed_piece (b : Bool) : IsClosed (piece b) := by
  cases b
  · exact (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const).union
      (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const)
  · exact isClosed_eq (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm
      continuous_const

theorem piece_cover : ⋃ b, piece b = univ := by
  ext p
  simp only [mem_iUnion,mem_univ,iff_true]
  rcases p.property with h | h
  · exact ⟨true,h⟩
  · exact ⟨false,h⟩

/-- On the side of the cylinder the sphere is the torus cut open along `τ (·,phase)`;
on both ends it is the cap. -/
def pieceMap (K : TorusCompression τ) : ∀ b : Bool, C(piece b,X)
  | true => ⟨fun p => τ (⟨(p.val.val.1 : ℂ),mem_sphere_zero_iff_norm.mpr p.property⟩,
        turn K.phase p.val.val.2),
      τ.continuous.comp ((Continuous.subtype_mk (continuous_subtype_val.comp (continuous_fst.comp
        (continuous_subtype_val.comp continuous_subtype_val))) _).prodMk
        ((continuous_turn K.phase).comp (continuous_snd.comp
          (continuous_subtype_val.comp continuous_subtype_val))))⟩
  | false => ⟨fun p => K.cap p.val.val.1,
      K.cap.continuous.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))⟩

theorem pieceMap_side_end (p : CylinderSphere) (hs : p ∈ piece true) (he : p ∈ piece false) :
    K.pieceMap true ⟨p,hs⟩ = K.pieceMap false ⟨p,he⟩ := by
  change τ (⟨(p.val.1 : ℂ),_⟩,turn K.phase p.val.2) = K.cap p.val.1
  have ht : turn K.phase p.val.2 = K.phase := by
    rcases he with h | h
    · rw [h,turn_zero]
    · rw [h,turn_one]
  rw [ht,← K.cap_boundary]
  rfl

theorem pieceMap_compatible (i j : Bool) (p : CylinderSphere) (hi : p ∈ piece i) (hj : p ∈ piece j) :
    K.pieceMap i ⟨p,hi⟩ = K.pieceMap j ⟨p,hj⟩ := by
  cases i <;> cases j
  · rfl
  · exact (K.pieceMap_side_end p hj hi).symm
  · exact K.pieceMap_side_end p hi hj
  · rfl

/-- **The surgered sphere of Lemma 4.2**, defined from the torus and the cap. -/
def sphere : C(CylinderSphere,X) :=
  ContinuousMap.liftClosedCover piece K.pieceMap K.pieceMap_compatible piece_cover isClosed_piece
    (locallyFinite_of_finite _)

end TorusCompression

/-! ## What row 3 hands to row 4 -/

/-- The row-3 output for a three-stage tower with spines `D` (`T₃`, `C₁₋₂ = lowerSpine D 1`).

* `filling`: every small linking circle to `C₂` bounds a disk in `T₃ − C₁₋₂` (Lemma 4.1, last clause).
* `torus`, `torus_eq`: the distinguished tori `τ₂` of the second stage lie in `T₃ − C₁₋₂`.
* `compression`: the surgery datum of Lemma 4.2 for each `τ₂` (first generator).
* `dualCap`, `dualCap_boundary`: a disk for the dual generator `w ↦ τ₂ (1,w)`; it is the null
  homotopy of the Whitney loops of the excess intersection pairs of the surgered sphere. -/
structure Row3Output {T : LevelTree} (D : Spines T 2) where
  filling : ∀ v : Vertex T 1, CircleFilling D 1 (linkingCircle T 2 1 one_le_two v)
  torus : ∀ (v : Vertex T 1) (_k : Fin (T.kinkCount 1 v)), C(S1 × S1,SpineComplement D 1)
  torus_eq : ∀ v k p, (torus v k p).val = distinguishedTorus T 2 1 one_le_two v k p
  compression : ∀ v k, TorusCompression (torus v k)
  dualCap : ∀ (v : Vertex T 1) (_k : Fin (T.kinkCount 1 v)), C(UnitDisk,SpineComplement D 1)
  dualCap_boundary : ∀ v k (w : S1), dualCap v k (rim w) = torus v k (one,w)

/-- The standing hypothesis on a tower of height `m+1`: no terminal vertex up to level `m`. -/
def LowNonterminal (T : LevelTree) (m : ℕ) : Prop := ∀ d, d ≤ m → ∀ v : Vertex T d, 0 < T.kinkCount d v

/-! ## Frozen UNPROVED targets of row 3 -/

/-- **Lemma 4.1, last clause** (p. 388 l. 1310–1312), corrected carrier. -/
def secondMeridianNullTarget : Prop :=
  ∀ T : LevelTree, LowNonterminal T 2 → ∀ v : Vertex T 1,
    Nonempty (CircleFilling (carriedSpines T 2) 1 (linkingCircle T 2 1 one_le_two v))

/-- **Lemma 4.1, second sentence** (p. 387 l. 1274): `π₁(T₃ − C₁₋₂) → π₁(T₃ − C₁)` is an isomorphism,
at every basepoint, and the complement is nonempty. -/
def lowSpinePi1Target : Prop :=
  ∀ T : LevelTree, LowNonterminal T 2 →
    (lowerSpine (carriedSpines T 2) 1)ᶜ.Nonempty ∧
    ∀ x : SpineComplement (carriedSpines T 2) 1,
      Function.Bijective (FundamentalGroup.map
        (spineInclusion (carriedSpines T 2) (j := 0) (k := 1) (by decide)) x)

/-- The second-stage distinguished tori miss `C₁₋₂` (p. 388 l. 1321). -/
def torusOffTarget : Prop :=
  ∀ (T : LevelTree) (v : Vertex T 1) (k : Fin (T.kinkCount 1 v)) (p : S1 × S1),
    distinguishedTorus T 2 1 one_le_two v k p ∉ lowerSpine (carriedSpines T 2) 1

/-- `τ₂` meets the extended third-stage core in exactly one point (Lemma 4.2 hypothesis,
p. 388 l. 1314–1315; p. 384 l. 1176). -/
def torusMeetsOnceTarget : Prop :=
  ∀ (T : LevelTree) (v : Vertex T 1) (k : Fin (T.kinkCount 1 v)),
    ∃! p : S1 × S1, distinguishedTorus T 2 1 one_le_two v k p ∈ lowerSpine (carriedSpines T 2) 2

/-- **Row 3.** The whole output exists for every three-stage tower. -/
def row3OutputTarget : Prop :=
  ∀ T : LevelTree, LowNonterminal T 2 → Nonempty (Row3Output (carriedSpines T 2))

end Poincare4D.Thm51Rows34
