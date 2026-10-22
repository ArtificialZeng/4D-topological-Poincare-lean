import IncomingFootprintGeometry

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualIncomingLongitudeRange
open Set Metric Topology unitInterval Function
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open FiniteOuterTorusTwist (phaseCoordinate phaseCoordinate_real)
open FiniteKinkPorts (Label center outerRadius)
open ThreeStageMeridian ThreeStageSmoothAtlas
open ActualCassonMarkedNullityNextSpec ActualSameSeamMeridianNextSpec ActualPureMarkedCutNextSpec
variable {n : ℕ}

theorem exists_seamHoleFill (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (v : Vertex T 1) (a : Label (T.kinkCount 1 v)) :
    ∃ u : C(closedBall (center a) portRadius,saSet T v),
      u.comp (ContinuousMap.inclusion sphere_subset_closedBall)=
        (holeLoopInSeam T v a).comp (holeAngle a) :=
  exists_continuous_closedBall_of_nullhomotopic ((holeLoopInSeam_null T hT v a).comp_left (holeAngle a))

/-- A NEW hole disk PRODUCED in saSet from the proved strict hole contraction. -/
def seamHoleFill (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (v : Vertex T 1) (a : Label (T.kinkCount 1 v)) :
    C(closedBall (center a) portRadius,saSet T v) := Classical.choose (exists_seamHoleFill T hT v a)

theorem seamHoleFill_sphere (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (v : Vertex T 1) (a : Label (T.kinkCount 1 v))
    (x : FiniteKinkCore.SourceDisk (T.kinkCount 1 v)) (hx : dist (x : Plane) (center a)=portRadius) :
    saVal T v (seamHoleFill T hT v a ⟨x,mem_closedBall.mpr hx.le⟩)=
      blockIn T 1 v (FiniteNormalPushOff.pushOff (T.sign 1 v) (fieldN (T.sign 1 v) 1 (x:Plane)) x) := by
  have hh := congrArg (fun g => saVal T v (g ⟨(x:Plane),mem_sphere.mpr hx⟩))
    (Classical.choose_spec (exists_seamHoleFill T hT v a))
  change saVal T v (seamHoleFill T hT v a ⟨x,_⟩)=
    saVal T v (holeLoopInSeam T v a (holeAngle a ⟨(x:Plane),mem_sphere.mpr hx⟩)) at hh
  rw [hh,show saVal T v (holeLoopInSeam T v a (holeAngle a ⟨(x:Plane),mem_sphere.mpr hx⟩))=
    (holeLoop T v a (holeAngle a ⟨(x:Plane),mem_sphere.mpr hx⟩)).val from
      strictHoleHomotopy_zero T v a.1 a.2 _]
  change blockIn T 1 v (FiniteNormalPushOff.pushOff (T.sign 1 v)
    (fieldN (T.sign 1 v) 1 (holePoint a (holeAngle a ⟨(x:Plane),_⟩)))
    (holeSrc a (holeAngle a ⟨(x:Plane),_⟩)))=_
  have hp := holePoint_holeAngle a ⟨(x:Plane),mem_sphere.mpr hx⟩
  have hs : holeSrc a (holeAngle a ⟨(x:Plane),mem_sphere.mpr hx⟩)=x := Subtype.ext hp
  rw [hs,hp]

/-- New explicit closed-cover pieces, retaining the ORIGINAL jointPush outside
holes and NEW range-controlled disks inside every original labeled hole. -/
def incomingDiskPiece (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1) :
    (i : Option (Label (T.kinkCount 1 v))) →
      C(FiniteKinkCore.closedPiece (T.kinkCount 1 v) i,explicitIncomingFootprint T v)
  | none => ⟨fun x => ⟨⟨_,pushOffPoint_mem T v x.1 (outer_ne_center x.1 x.2)⟩,
      outerPush_incoming T v x.1 x.2⟩,by
      have hf : Continuous fun x : FiniteKinkCore.closedPiece (T.kinkCount 1 v) none =>
          fieldN (T.sign 1 v) 1 ((x.1 : FiniteKinkCore.SourceDisk _) : Plane) := by
        have hh : Continuous fun x : FiniteKinkCore.closedPiece (T.kinkCount 1 v) none =>
            fieldAt (T.sign 1 v) 1 ((x.1 : FiniteKinkCore.SourceDisk _) : Plane) :=
          (continuousOn_fieldAt (T.sign 1 v)).comp_continuous
            (continuous_const.prodMk (continuous_subtype_val.comp continuous_subtype_val))
            (fun x a => by rw [one_smul];exact outer_ne_center x.1 x.2 a)
        exact (hh.const_smul meridianRadius).subtype_mk _
      exact ((((blockIn T 1 v).continuous.comp ((FiniteNormalPushOff.jointPush _).continuous.comp
        (continuous_subtype_val.prodMk hf))).subtype_mk _).subtype_mk _)⟩
  | some a => ⟨fun x => seamIntoIncoming T v (seamHoleFill T hT v a ⟨(x.1:Plane),mem_closedBall.mpr x.2⟩),
      (seamIntoIncoming T v).continuous.comp ((seamHoleFill T hT v a).continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))⟩

theorem incomingDiskPiece_compatible (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (v : Vertex T 1) (i i' : Option (Label (T.kinkCount 1 v)))
    (x : FiniteKinkCore.SourceDisk (T.kinkCount 1 v)) (hi : x∈FiniteKinkCore.closedPiece _ i)
    (hi' : x∈FiniteKinkCore.closedPiece _ i') :
    incomingDiskPiece T hT v i ⟨x,hi⟩=incomingDiskPiece T hT v i' ⟨x,hi'⟩ := by
  have key : ∀ (a : Label (T.kinkCount 1 v)) (ho : x∈FiniteKinkCore.outerPiece _)
      (hh : x∈FiniteKinkCore.holePiece a),
      incomingDiskPiece T hT v none ⟨x,ho⟩=incomingDiskPiece T hT v (some a) ⟨x,hh⟩ := by
    intro a ho hh
    apply Subtype.ext
    apply Subtype.ext
    exact (seamHoleFill_sphere T hT v a x (FiniteKinkCore.outer_hole_radius a ho hh)).symm
  cases i with
  | none => cases i' with
    | none => rfl
    | some a => exact key a hi hi'
  | some a => cases i' with
    | none => exact (key a hi' hi).symm
    | some b =>
      by_cases he : a=b
      · subst he;rfl
      · exact (disjoint_left.mp (FiniteKinkCore.disjoint_holePieces _ he) hi hi').elim

/-- Actual NEW disk glued on the ORIGINAL closed cover, in the FIXED footprint. -/
def incomingPushDisk (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1) :
    C(FiniteKinkCore.SourceDisk (T.kinkCount 1 v),explicitIncomingFootprint T v) :=
  ContinuousMap.liftClosedCover (FiniteKinkCore.closedPiece _) (incomingDiskPiece T hT v)
    (incomingDiskPiece_compatible T hT v) (FiniteKinkCore.closedPiece_cover _)
    (FiniteKinkCore.isClosed_closedPiece _) (locallyFinite_of_finite _)

theorem incomingPushDisk_outer (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (v : Vertex T 1) (x : FiniteKinkCore.SourceDisk (T.kinkCount 1 v)) (hx : x∈FiniteKinkCore.outerPiece _) :
    incomingVal T v (incomingPushDisk T hT v x)=
      blockIn T 1 v (FiniteNormalPushOff.pushOff (T.sign 1 v) (fieldN (T.sign 1 v) 1 (x:Plane)) x) := by
  have hh := ContinuousMap.liftClosedCover_coe (S:=FiniteKinkCore.closedPiece (T.kinkCount 1 v))
    (φ:=incomingDiskPiece T hT v) (hφ:=incomingDiskPiece_compatible T hT v)
    (hcov:=FiniteKinkCore.closedPiece_cover _) (hclosed:=FiniteKinkCore.isClosed_closedPiece _)
    (hfinite:=locallyFinite_of_finite _) (i:=none)
    (⟨x,hx⟩ : FiniteKinkCore.closedPiece (T.kinkCount 1 v) none)
  exact congrArg (incomingVal T v) hh

end Poincare4D.ActualIncomingLongitudeRange
