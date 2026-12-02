import B7ActualParentLongitude

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7RoofCover

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open B7Roof (positiveFace)
open DifferentialGeometry.Topology (loopCircle)

section BasedRead
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem mapOfEq_fromLoop (f : C(X,Y)) {x : X} {y : Y} (h : f x = y) (p : Path x x) :
    FundamentalGroup.mapOfEq f h (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((p.map f.continuous).cast h.symm h.symm)) := by
  simpa only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast] using
    (FundamentalGroup.mapOfEq_apply f h (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))

theorem mapOfEq_eq_of_basedHomotopy
    {f g : C(X,Y)} {x : X} {y : Y} (hf : f x = y) (hg : g x = y)
    (H : f.HomotopyRel g {x}) :
    FundamentalGroup.mapOfEq f hf = FundamentalGroup.mapOfEq g hg := by
  apply MonoidHom.ext
  intro a
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
  have ha : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = a :=
    congrArg FundamentalGroup.fromPath hp
  rw [← ha, mapOfEq_fromLoop f, mapOfEq_fromLoop g]
  apply congrArg FundamentalGroup.fromPath
  apply Quotient.sound
  refine ⟨{
    toFun := fun q => H (q.1,p q.2)
    continuous_toFun := H.continuous.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd))
    map_zero_left := fun t => H.apply_zero (p t)
    map_one_left := fun t => H.apply_one (p t)
    prop' := ?_ }⟩
  intro t s hs
  have he : p s = x := by
    simp only [mem_insert_iff, mem_singleton_iff] at hs
    rcases hs with rfl | rfl
    · exact p.source
    · exact p.target
  exact H.eq_fst t (show p s ∈ ({x} : Set X) from he)

theorem fundamentalGroup_mapOfEq_comp {Z : Type} [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) {x : X} {y : Y} {z : Z} (hf : f x = y) (hg : g y = z) :
    FundamentalGroup.mapOfEq (g.comp f) ((congrArg g hf).trans hg) =
      (FundamentalGroup.mapOfEq g hg).comp (FundamentalGroup.mapOfEq f hf) := by
  apply MonoidHom.ext
  intro a
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
  have ha : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = a :=
    congrArg FundamentalGroup.fromPath hp
  rw [← ha, MonoidHom.comp_apply, mapOfEq_fromLoop (g.comp f), mapOfEq_fromLoop f, mapOfEq_fromLoop g]
  apply congrArg (fun q : Path z z => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
  apply Path.ext
  rfl

end BasedRead

variable {Q : LevelTree} {J : Input Q} (D : Radii J) (a : PortIndex Q 0)

abbrev leftTorusReadBase := (principalRetraction D).retract (leftTorusLeg D a (markedAnchor D a))

theorem parentLongitudeAnchor_readBase :
    parentLongitudeAnchor D a = leftTorusReadBase D a :=
  (congrArg (fun f : C(↥(torus Q a),↥(positiveFace Q)) => f (markedAnchor D a))
    (leftTorusLeg_retract D a)).symm

/-- The established left torus read, including the endpoint cast, factors
through the literal positive-face longitude and its full phase map. -/
theorem leftTorusPi1_throughLongitude (p : Path (markedAnchor D a) (markedAnchor D a)) :
    (principalRetraction D).pi1Equiv (leftTorusLeg D a (markedAnchor D a))
      (FundamentalGroup.map (leftTorusLeg D a) (markedAnchor D a) (FundamentalGroup.fromPath ⟦p⟧)) =
    FundamentalGroup.mapOfEq (rootMarkedLongitude D a)
      ((rootMarkedLongitude_zero D a).trans (parentLongitudeAnchor_readBase D a))
      (FundamentalGroup.mapOfEq (torusPhaseRead a) (torusPhaseRead_anchor D a)
        (FundamentalGroup.fromPath ⟦p⟧)) := by
  let W := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)
  have h₁ := leftTorusPi1 D a p
  have h₂ := mapOfEq_fromLoop (parentTorusIn D a) (parentLongitudeAnchor_readBase D a) p
  let hphase := torusPhaseRead_anchor D a
  let hbase := (rootMarkedLongitude_zero D a).trans (parentLongitudeAnchor_readBase D a)
  let hcomp := (congrArg (rootMarkedLongitude D a) hphase).trans hbase
  have h₃ := mapOfEq_eq_of_basedHomotopy (parentLongitudeAnchor_readBase D a) hcomp
    (pushToParentLongitude D a)
  have h₄ := fundamentalGroup_mapOfEq_comp (torusPhaseRead a) (rootMarkedLongitude D a) hphase hbase
  exact (h₁.trans h₂.symm).trans
    (DFunLike.congr_fun (h₃.trans h₄) W)

end Poincare4D.B7RoofCover
