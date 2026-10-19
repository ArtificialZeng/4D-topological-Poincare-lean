import Poincare4D.FoldBoundaryRecognition
import Poincare4D.CutCocoreCoordinates

/-! The same fold transports the actual S3 complement of both complete
feet homeomorphically to the original physical boundary off the cut. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutFoldBoundaryHomeomorph
open Set Metric Topology
open GlobalSelfPlumbing GlobalPlumbingBoundaryDefs ActualParentKirbyBridge

def ballBoundaryAway (negative : Bool) : Set (ballAway negative) :=
  {p | (p.val:CutParentBall.E4) ∈ sphere 0 1}

def parentBoundaryAway (negative : Bool) : Set (parentAway negative) :=
  {p | p.val ∈ boundarySet negative}

def boundaryHomeomorph (negative : Bool) : ballBoundaryAway negative ≃ₜ parentBoundaryAway negative :=
  (ballFoldAwayHomeomorph negative).sets (by
    ext p
    change (p.val:CutParentBall.E4) ∈ sphere 0 1 ↔
      CutParentBall.ballFold negative p.val ∈ boundarySet negative
    have h := cutBall_boundary_iff negative ((CutParentBall.homeomorph negative).symm p.val) p.property
    simpa only [CutParentBall.ballFold,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      Homeomorph.apply_symm_apply] using h)

abbrev S3 := sphere (0:CutParentBall.E4) 1

def sphereAsBall (p : S3) : closedBall (0:CutParentBall.E4) 1 :=
  ⟨p.val,sphere_subset_closedBall p.property⟩

theorem continuous_sphereAsBall : Continuous sphereAsBall := continuous_subtype_val.subtype_mk _

def sphereFold (negative : Bool) (p : S3) : Space negative :=
  CutParentBall.ballFold negative (sphereAsBall p)

theorem continuous_sphereFold (negative : Bool) : Continuous (sphereFold negative) :=
  (CutParentBall.ballFold negative).continuous.comp continuous_sphereAsBall

theorem sphereFold_cocore (negative b : Bool) (p : Cocore) :
    sphereFold negative (CutParentCocore.sphereCocore negative b p) = cocore negative p :=
  CutParentBall.ballFold_ballCocore negative b p

theorem preimage_sphereFold_cutSet (negative : Bool) :
    sphereFold negative ⁻¹' cutSet negative =
      range (CutParentCocore.sphereCocore negative false) ∪
        range (CutParentCocore.sphereCocore negative true) := by
  ext p
  constructor
  · intro hp
    have h : sphereAsBall p ∈ CutParentBall.ballFold negative ⁻¹' cutSet negative := hp
    rw [preimage_ballFold_cutSet] at h
    rcases h with ⟨q,hq⟩ | ⟨q,hq⟩
    · exact Or.inl ⟨q,Subtype.ext (congrArg
        (fun v : closedBall (0:CutParentBall.E4) 1 => (v:CutParentBall.E4)) hq)⟩
    · exact Or.inr ⟨q,Subtype.ext (congrArg
        (fun v : closedBall (0:CutParentBall.E4) 1 => (v:CutParentBall.E4)) hq)⟩
  · rintro (⟨q,rfl⟩|⟨q,rfl⟩) <;>
      simp only [Set.mem_preimage,sphereFold_cocore] <;> exact mem_range_self q

def sphereAway (negative : Bool) : Set S3 := sphereFold negative ⁻¹' parentAway negative

theorem sphereAway_eq_compl_feet (negative : Bool) :
    sphereAway negative = (range (CutParentCocore.sphereCocore negative false) ∪
      range (CutParentCocore.sphereCocore negative true))ᶜ := by
  rw [← preimage_sphereFold_cutSet]
  rfl

theorem isOpen_sphereAway (negative : Bool) : IsOpen (sphereAway negative) :=
  (isOpen_parentAway negative).preimage (continuous_sphereFold negative)

def sphereBoundaryCoordinates (negative : Bool) : sphereAway negative ≃ₜ ballBoundaryAway negative where
  toFun p := ⟨⟨sphereAsBall p.val,p.property⟩,p.val.property⟩
  invFun p := ⟨⟨(p.val.val:CutParentBall.E4),p.property⟩,p.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_sphereAsBall.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _

def boundarySpaceAway (negative : Bool) : Set (BoundarySpace negative) :=
  {p | p.val ∈ parentAway negative}

theorem isOpen_boundarySpaceAway (negative : Bool) : IsOpen (boundarySpaceAway negative) :=
  (isOpen_parentAway negative).preimage continuous_subtype_val

def parentBoundaryCoordinates (negative : Bool) :
    parentBoundaryAway negative ≃ₜ boundarySpaceAway negative where
  toFun p := ⟨⟨p.val.val,p.property⟩,p.val.property⟩
  invFun p := ⟨⟨p.val.val,p.property⟩,p.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

/-- Full boundary restriction of the original fold, with the actual whole
two feet removed from S3 and the actual whole cut removed from the parent. -/
def foldAwayBoundaryHomeomorph (negative : Bool) : sphereAway negative ≃ₜ boundarySpaceAway negative :=
  (sphereBoundaryCoordinates negative).trans
    ((boundaryHomeomorph negative).trans (parentBoundaryCoordinates negative))

@[simp] theorem foldAwayBoundaryHomeomorph_apply (negative : Bool) (p : sphereAway negative) :
    ((foldAwayBoundaryHomeomorph negative p).val:Space negative) = sphereFold negative p := rfl

/-- The inverse is an inverse for the same original fold, on every
point of the full physical boundary away from the cut. -/
@[simp] theorem sphereFold_foldAwayBoundaryHomeomorph_symm (negative : Bool)
    (p : boundarySpaceAway negative) :
    sphereFold negative ((foldAwayBoundaryHomeomorph negative).symm p) = (p.val:Space negative) := by
  exact congrArg (fun q : boundarySpaceAway negative => (q.val:Space negative))
    ((foldAwayBoundaryHomeomorph negative).apply_symm_apply p)

end Poincare4D.CutFoldBoundaryHomeomorph
