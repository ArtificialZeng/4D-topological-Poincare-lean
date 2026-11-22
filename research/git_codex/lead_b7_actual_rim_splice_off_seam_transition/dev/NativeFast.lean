import B7SpliceRankAtlas

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped ContinuousMap
namespace Poincare4D.B7OffSeam

open FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex rootVertex_unique)
open PlacementContractR3 (Stage GeometricTower blockIn)
open GlobalSelfPlumbing (Ambient)
open Thm51Rows34.R2 (BlockPin)
open Row4Design SmoothStageLead SeamCompression
open DifferentialGeometry.Topology
open PlacementContract (Block)
open B7Thinning B7BBranch B7Theorem42Actual
open B7RimGerm (graftPortSeam originalPortSeam)

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
  (a : PortIndex Q 0)

abbrev OldSource := B7GraftSource.theorem42Tree h41 G pin
abbrev OldChild := ChildTree h41 G pin a

abbrev oldMap : C(Stage (OldSource h41 G pin) 3, Stage Q 3) :=
  (actualPlacement h41 G pin).I.into

omit h41 pin a in
def cylinderMotion :=
  rootMotion (fun i => (certifiedCollars Q).seam i.val) (half Q) (half_pos Q) (half_lt_one Q)

omit h41 pin a in
def cylinderScale :=
  rootScale Q (retained Q (half Q) (half_pos Q) (half_lt_one Q))
    (isCompact_retained Q (half Q) (half_pos Q) (half_lt_one Q))

/-- Literal old root formula in the input G's actual cylinder presentation.
The cylinder time is changed by the scale at the moved boundary point. -/
theorem old_root_cylinder (p : RootPositive Q) (t : unitInterval) :
    let S := rootSpine G
    let b := ((cylinderMotion (Q := Q)).move (t,p)).2
    oldMap h41 G pin (B7GraftSource.rootBlock Q (ChildTree h41 G pin) 2 (rootVertex Q)
      (S.cylinder (mappingCylinderProduct S.collapse (p,t)))) =
      rootIn Q (S.cylinder (mappingCylinderProduct S.collapse
        (b, scaledTime (cylinderScale (Q := Q)).scale (cylinderScale (Q := Q)).pos
          (cylinderScale (Q := Q)).le_one (b,t)))) := by
  dsimp only
  rw [(actualPlacement h41 G pin).readRoot]
  let S := rootSpine G
  let D := cylinderScale (Q := Q)
  let H := cylinderMotion (Q := Q)
  let U := (Homeomorph.prodComm (RootPositive Q) unitInterval).trans
    (H.move.trans (Homeomorph.prodComm unitInterval (RootPositive Q)))
  have hz (z : RootPositive Q) : U (z,0) = (z,0) := by
    change ((H.move (0,z)).2,(H.move (0,z)).1) = _
    rw [H.zero]
  change rootIn Q (S.cylinder (verticalCylinder S.collapse D.scale D.pos D.le_one
    (angularCylinder S.collapse U hz (S.cylinder.symm
      (S.cylinder (mappingCylinderProduct S.collapse (p,t))))))) = _
  rw [Homeomorph.symm_apply_apply,angularCylinder_product,verticalCylinder_product]
  change rootIn Q (S.cylinder (mappingCylinderProduct S.collapse
    ((H.move (t,p)).2, scaledTime D.scale D.pos D.le_one
      ((H.move (t,p)).2,(H.move (t,p)).1)))) = _
  rw [H.time]

variable {B' : StageBase (OldSource h41 G pin) 3}
  (C' : SeamCollar B' (graftPortSeam Q (ChildTree h41 G pin) 2 a))

/-- Literal graft collar points on the nonpositive side belong to the original
root block with its unchanged signature. -/
theorem root_rep {q : Ambient}
    (hq : q ∈ seamModel (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta C'.ε)
    (hσ : q.1.im ≤ 0) :
    ∃ p : RootBlock Q, C'.Γ q =
      B7GraftSource.rootBlock Q (ChildTree h41 G pin) 2 (rootVertex Q) p := by
  obtain ⟨p,hp⟩ := C'.parent q hq hσ
  let v : FiniteBranchingPlumbingTower.Vertex Q 0 :=
    (graftPortSeam Q (ChildTree h41 G pin) 2 a).parent
  change B7GraftSource.rootBlock Q (ChildTree h41 G pin) 2 v p = C'.Γ q at hp
  have he : v = rootVertex Q := rootVertex_unique Q v
  rw [← he]
  exact ⟨p,hp.symm⟩

private theorem cast_surjective {s t : B7GraftSource.Signature} (h : s = t) :
    Surjective (B7GraftSource.blockCast h) := by
  cases h
  exact fun p => ⟨p,rfl⟩

/-- Literal positive-depth points belong to the selected actual child
inclusion, by the original child block chart and the graft block transport. -/
theorem child_rep {q : Ambient}
    (hq : q ∈ seamModel (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta C'.ε)
    (hσ : 0 < q.1.im) :
    ∃ x : Stage (OldChild h41 G pin a) 2, C'.Γ q =
      B7GraftSource.into Q (ChildTree h41 G pin) a 2 x := by
  obtain ⟨o,_,ho⟩ := C'.child q hq hσ
  let T := ChildTree h41 G pin
  let v := rootVertex (T a)
  obtain ⟨p,hp⟩ := cast_surjective
    (B7GraftSource.signature_vertex Q T a 0 v).symm
    (FiniteKinkPlumbing.outsideInclusion _ o)
  refine ⟨blockIn (T a) 2 0 (by decide) v p,?_⟩
  rw [B7GraftSource.into_block]
  change C'.Γ q = blockIn (B7GraftSource.tree Q T) 3 1 (by decide)
    (B7GraftSource.vertex Q T a 0 v) (B7GraftSource.blockCast
      (B7GraftSource.signature_vertex Q T a 0 v).symm p)
  rw [hp]
  exact ho

omit C' in
/-- The actual unadjusted child map used before cutoff compression. -/
def unadjusted : C(Stage (OldChild h41 G pin a) 2, Stage Q 3) :=
  (theorem42Branches G pin a).reembeddingInto ((theorem42ChildReembeddings h41 G pin).J a)

omit C' in
abbrev oldAdjusted := (adjustedFamily h41 G pin (certifiedCollars Q)).child a

omit C' in
abbrev oldHost := B7FullRim.placementHostCollar Q a

omit C' in
private theorem adjust_map_eq {B : StageBase Q 3} {s : SeamIndex Q 3}
    (C : SeamCollar B s) (hs : s.d = 0) (ha : seamPort s = a)
    (J : Reembedding (theorem42Branches G pin a).tower 2)
    (ag : J.AgreesUpTo 1 (by decide) (by decide)) (lam : ℝ) (hp : 0 < lam) (hl : lam < 1) :
    (adjustChild G pin C hs ha J ag lam hp hl).map =
      compressedReembedding C (adjustChild G pin C hs ha J ag lam hp hl).height_pos
        (adjustChild G pin C hs ha J ag lam hp hl).height_lt hp hl hs J := by
  subst a
  rfl

omit C' in
theorem old_child_map_eq :
    childMap h41 G pin (certifiedCollars Q) a =
      compressedReembedding (oldHost a) (oldAdjusted h41 G pin a).height_pos
        (oldAdjusted h41 G pin a).height_lt (half_pos Q a) (half_lt_one Q a) rfl
        (theorem42ChildReembeddings h41 G pin).J a :=
  adjust_map_eq G pin a (oldHost a) rfl (seamPort_theorem42RootSeam Q a) _ _ _ _ _

end Poincare4D.B7OffSeam
