import H3XBandTopology
import R34CylinderSphere

/-! Geometric gluing of two capped belt pieces and the annulus. The closed
patches produce an actual embedded sphere, before the smooth/H2 re-export. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped ContinuousMap
namespace Poincare4D.H3X
open Thm51Rows34 Section10Skeleton

inductive BandPiece
  | left | wall | right
  deriving DecidableEq

instance : Fintype BandPiece where
  elems := {.left,.wall,.right}
  complete x := by cases x <;> simp

private def piece : BandPiece → Set CylinderSphere
  | .left => {p | p.val.2 = 0}
  | .wall => {p | ‖(p.val.1 : ℂ)‖ = 1}
  | .right => {p | p.val.2 = 1}

private theorem piece_closed (b : BandPiece) : IsClosed (piece b) := by
  cases b
  · exact isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  · exact isClosed_eq (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val)).norm continuous_const
  · exact isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const

private theorem piece_cover : (⋃ b, piece b) = Set.univ := by
  ext p
  simp only [mem_iUnion, mem_univ, iff_true]
  rcases p.property with h | h | h
  · exact ⟨.wall,h⟩
  · exact ⟨.left,h⟩
  · exact ⟨.right,h⟩

def leftBandPoint (z : UnitDisk) : CylinderSphere := ⟨(z,0), Or.inr (Or.inl rfl)⟩
def rightBandPoint (z : UnitDisk) : CylinderSphere := ⟨(z,1), Or.inr (Or.inr rfl)⟩
def wallBandPoint (z : S1) (t : unitInterval) : CylinderSphere :=
  ⟨(rim z,t), Or.inl (mem_sphere_zero_iff_norm.mp z.property)⟩

private theorem point_cases (p : CylinderSphere) :
    (∃ z, p = leftBandPoint z) ∨ (∃ z t, p = wallBandPoint z t) ∨
      (∃ z, p = rightBandPoint z) := by
  rcases p.property with h | h | h
  · exact Or.inr (Or.inl ⟨⟨p.val.1.val, mem_sphere_zero_iff_norm.mpr h⟩, p.val.2,
      Subtype.ext rfl⟩)
  · exact Or.inl ⟨p.val.1, Subtype.ext (Prod.ext rfl h)⟩
  · exact Or.inr (Or.inr ⟨p.val.1, Subtype.ext (Prod.ext rfl h)⟩)

variable {Y : Type*} [TopologicalSpace Y]

/-- The two surviving caps and the connecting wall in the literal middle. -/
structure BeltPatch (Y : Type*) [TopologicalSpace Y] where
  left : C(UnitDisk,Y)
  wall : C(S1 × unitInterval,Y)
  right : C(UnitDisk,Y)
  left_mark : ∀ z, wall (z,0) = left (rim z)
  right_mark : ∀ z, wall (z,1) = right (rim z)

private def BeltPatch.pieceMap (G : BeltPatch Y) : ∀ b : BandPiece, C(piece b,Y)
  | .left => G.left.comp ⟨fun p => p.val.val.1,
      continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)⟩
  | .right => G.right.comp ⟨fun p => p.val.val.1,
      continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)⟩
  | .wall => ⟨fun p => G.wall (⟨p.val.val.1.val, mem_sphere_zero_iff_norm.mpr p.property⟩,p.val.val.2),
      G.wall.continuous.comp
        ((continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp
          continuous_subtype_val))).subtype_mk _ |>.prodMk
            (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))⟩

private theorem BeltPatch.side_at_left (G : BeltPatch Y) (p : CylinderSphere)
    (hl : p ∈ piece .left) (hs : p ∈ piece .wall) :
    G.pieceMap .wall ⟨p,hs⟩ = G.pieceMap .left ⟨p,hl⟩ := by
  change p.val.2 = 0 at hl
  change G.wall (⟨p.val.1.val, mem_sphere_zero_iff_norm.mpr hs⟩,p.val.2) = G.left p.val.1
  rw [hl, G.left_mark]
  rfl

private theorem BeltPatch.side_at_right (G : BeltPatch Y) (p : CylinderSphere)
    (hr : p ∈ piece .right) (hs : p ∈ piece .wall) :
    G.pieceMap .wall ⟨p,hs⟩ = G.pieceMap .right ⟨p,hr⟩ := by
  change p.val.2 = 1 at hr
  change G.wall (⟨p.val.1.val, mem_sphere_zero_iff_norm.mpr hs⟩,p.val.2) = G.right p.val.1
  rw [hr, G.right_mark]
  rfl

private theorem interval_endpoints_ne : (0 : unitInterval) ≠ 1 := by
  intro h
  have h' := congrArg (fun x : unitInterval => x.val) h
  change (0 : ℝ) = 1 at h'
  norm_num at h'

private theorem BeltPatch.agree (G : BeltPatch Y) (i j : BandPiece)
    (p : CylinderSphere) (hi : p ∈ piece i) (hj : p ∈ piece j) :
    G.pieceMap i ⟨p,hi⟩ = G.pieceMap j ⟨p,hj⟩ := by
  cases i <;> cases j
  · rfl
  · exact (G.side_at_left p hi hj).symm
  · exact (interval_endpoints_ne (hi.symm.trans hj)).elim
  · exact G.side_at_left p hj hi
  · rfl
  · exact G.side_at_right p hj hi
  · exact (interval_endpoints_ne (hj.symm.trans hi)).elim
  · exact (G.side_at_right p hi hj).symm
  · rfl

def BeltPatch.glue (G : BeltPatch Y) : C(CylinderSphere,Y) :=
  ContinuousMap.liftClosedCover piece G.pieceMap G.agree piece_cover piece_closed
    (locallyFinite_of_finite _)

@[simp] theorem BeltPatch.glue_left (G : BeltPatch Y) (z : UnitDisk) :
    G.glue (leftBandPoint z) = G.left z :=
  ContinuousMap.liftClosedCover_coe (S := piece) (φ := G.pieceMap) (i := .left) ⟨_,rfl⟩

@[simp] theorem BeltPatch.glue_wall (G : BeltPatch Y) (z : S1) (t : unitInterval) :
    G.glue (wallBandPoint z t) = G.wall (z,t) :=
  ContinuousMap.liftClosedCover_coe (S := piece) (φ := G.pieceMap) (i := .wall)
    ⟨_,mem_sphere_zero_iff_norm.mp z.property⟩

@[simp] theorem BeltPatch.glue_right (G : BeltPatch Y) (z : UnitDisk) :
    G.glue (rightBandPoint z) = G.right z :=
  ContinuousMap.liftClosedCover_coe (S := piece) (φ := G.pieceMap) (i := .right) ⟨_,rfl⟩

/-- Local clearance only. Injectivity of the resulting sphere follows from
the injectivity of the three patches and their exact pairwise overlaps. -/
structure CleanBeltPatch (G : BeltPatch Y) : Prop where
  left_inj : Injective G.left
  wall_inj : Injective G.wall
  right_inj : Injective G.right
  left_right : ∀ x y, G.left x ≠ G.right y
  left_wall : ∀ x z t, G.left x = G.wall (z,t) → x = rim z ∧ t = 0
  right_wall : ∀ x z t, G.right x = G.wall (z,t) → x = rim z ∧ t = 1

theorem BeltPatch.glue_injective (G : BeltPatch Y) (c : CleanBeltPatch G) :
    Injective G.glue := by
  intro p q he
  rcases point_cases p with ⟨x,rfl⟩ | ⟨x,t,rfl⟩ | ⟨x,rfl⟩ <;>
    rcases point_cases q with ⟨y,rfl⟩ | ⟨y,u,rfl⟩ | ⟨y,rfl⟩ <;>
      simp only [G.glue_left, G.glue_wall, G.glue_right] at he
  · rw [c.left_inj he]
  · obtain ⟨rfl,rfl⟩ := c.left_wall x y u he
    rfl
  · exact (c.left_right x y he).elim
  · obtain ⟨rfl,rfl⟩ := c.left_wall y x t he.symm
    rfl
  · have h := c.wall_inj he
    cases h
    rfl
  · obtain ⟨rfl,rfl⟩ := c.right_wall y x t he.symm
    rfl
  · exact (c.left_right y x he.symm).elim
  · obtain ⟨rfl,rfl⟩ := c.right_wall x y u he
    rfl
  · rw [c.right_inj he]

theorem BeltPatch.glue_range (G : BeltPatch Y) :
    range G.glue = range G.left ∪ range G.wall ∪ range G.right := by
  ext y
  constructor
  · rintro ⟨q,rfl⟩
    rcases point_cases q with ⟨x,rfl⟩ | ⟨x,t,rfl⟩ | ⟨x,rfl⟩
    · exact Or.inl (Or.inl ⟨x, (G.glue_left x).symm⟩)
    · exact Or.inl (Or.inr ⟨(x,t), (G.glue_wall x t).symm⟩)
    · exact Or.inr ⟨x, (G.glue_right x).symm⟩
  · rintro ((⟨x,rfl⟩ | ⟨⟨x,t⟩,rfl⟩) | ⟨x,rfl⟩)
    · exact ⟨leftBandPoint x, G.glue_left x⟩
    · exact ⟨wallBandPoint x t, G.glue_wall x t⟩
    · exact ⟨rightBandPoint x, G.glue_right x⟩

def BeltPatch.sphere (G : BeltPatch Y) : C(Sphere2,Y) :=
  G.glue.comp ⟨fun p : Sphere2 => cylinderSphereHomeomorph.symm p,
    cylinderSphereHomeomorph.symm.continuous⟩

theorem BeltPatch.sphere_embedded [T2Space Y] (G : BeltPatch Y) (c : CleanBeltPatch G) :
    IsClosedEmbedding G.sphere :=
  G.sphere.continuous.isClosedEmbedding
    (G.glue_injective c |>.comp cylinderSphereHomeomorph.symm.injective)

theorem BeltPatch.sphere_range (G : BeltPatch Y) :
    range G.sphere = range G.left ∪ range G.wall ∪ range G.right := by
  change range (G.glue ∘ cylinderSphereHomeomorph.symm) = _
  rw [range_comp, cylinderSphereHomeomorph.symm.surjective.range_eq, image_univ]
  exact G.glue_range

#print axioms BeltPatch.sphere_embedded
#print axioms BeltPatch.sphere_range
end Poincare4D.H3X
