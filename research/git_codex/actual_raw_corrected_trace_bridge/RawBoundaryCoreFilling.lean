import RawBoundaryHoleDisk
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-! A disk mapped into the ORIGINAL boundary: its outside sheet has full
normal radius and each of its two holes is filled by the constructed
plumbing-annulus/transport/cap disk. This proves the original zero-normal
outer core is nullhomotopic, hence nullhomologous, in that real boundary. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualRawCorrectedTraceBridge
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing unitInterval
open FramingInvariant

theorem portCircle_surjective : Surjective portCircle := by
  let e : loopCircle ≃ₜ sphere (0:Plane) portRadius :=
    (FiniteOuterTorusTwist.phaseCoordinate.trans
      BoundaryPhaseCoordinates.phaseCircleHomeomorph.symm).trans
      (BoundaryPhaseCoordinates.sphereScale portRadius (by norm_num [portRadius]))
  have he : ⇑e = portCircle := by
    funext θ
    apply Subtype.ext
    rfl
  rw [←he]
  exact e.surjective

def outsideBoundarySheet (s : Bool) :
    C(FiniteKinkCore.outerPiece 1,RawBoundary s) :=
  ⟨fun x => ⟨FiniteKinkPlumbing.outsideInclusion (OneSign s)
      (⟨(x.1:Plane),x.2⟩,normalBase), by
      rw [FiniteKinkBoundary.outsideInclusion_mem_iff,FiniteKinkBoundary.outsideBoundary_iff]
      right
      norm_num [normalBase,normalRadius]⟩,
    ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion (OneSign s)).continuous.comp
      (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).prodMk
        continuous_const)).subtype_mk _⟩

def holeBoundarySheet (s : Bool) (a : FiniteKinkPorts.Label 1) :
    C(FiniteKinkCore.holePiece a,RawBoundary s) :=
  (portFillingDisk s a.2).comp
    ⟨FiniteKinkCore.holeCoordinate a,FiniteKinkCore.continuous_holeCoordinate a⟩

theorem outsideBoundarySheet_eq_hole (s : Bool) (a : FiniteKinkPorts.Label 1)
    (x : FiniteKinkCore.SourceDisk 1) (ho : x ∈ FiniteKinkCore.outerPiece 1)
    (hh : x ∈ FiniteKinkCore.holePiece a) :
    outsideBoundarySheet s ⟨x,ho⟩ = holeBoundarySheet s a ⟨x,hh⟩ := by
  let z : sphere (0:Plane) portRadius :=
    ⟨(x:Plane)-FiniteKinkPorts.center a,by
      rw [mem_sphere_zero_iff_norm,←dist_eq_norm]
      exact FiniteKinkCore.outer_hole_radius a ho hh⟩
  obtain ⟨θ,hθ⟩ := portCircle_surjective z
  have hcoord : FiniteKinkCore.holeCoordinate a ⟨x,hh⟩ =
      ⟨(portCircle θ:Plane),sphere_subset_closedBall (portCircle θ).property⟩ := by
    apply Subtype.ext
    exact (congrArg Subtype.val hθ).symm
  change outsideBoundarySheet s ⟨x,ho⟩ =
    portFillingDisk s a.2 (FiniteKinkCore.holeCoordinate a ⟨x,hh⟩)
  rw [hcoord,portFillingDisk_rim]
  apply Subtype.ext
  change FiniteKinkPlumbing.outsideInclusion (OneSign s) (⟨(x:Plane),ho⟩,normalBase) =
    FiniteKinkPlumbing.outsideInclusion (OneSign s)
      (FiniteKinkPorts.outsidePort ⟨(0,a.2),(portCircle θ,normalBase)⟩)
  congr 1
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  change (x:Plane) = FiniteKinkPorts.center (0,a.2)+(portCircle θ:Plane)
  have ha : (0,a.2) = a := Prod.ext (Subsingleton.elim _ _) rfl
  rw [ha,hθ]
  change (x:Plane) = FiniteKinkPorts.center a+((x:Plane)-FiniteKinkPorts.center a)
  abel

def boundaryDiskPiece (s : Bool) :
    ∀ i : Option (FiniteKinkPorts.Label 1),
      C(FiniteKinkCore.closedPiece 1 i,RawBoundary s)
  | none => outsideBoundarySheet s
  | some a => holeBoundarySheet s a

theorem boundaryDiskPiece_compatible (s : Bool)
    (i j : Option (FiniteKinkPorts.Label 1)) (x : FiniteKinkCore.SourceDisk 1)
    (hi : x ∈ FiniteKinkCore.closedPiece 1 i) (hj : x ∈ FiniteKinkCore.closedPiece 1 j) :
    boundaryDiskPiece s i ⟨x,hi⟩ = boundaryDiskPiece s j ⟨x,hj⟩ := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some b => exact outsideBoundarySheet_eq_hole s b x hi hj
  | some a =>
    cases j with
    | none => exact (outsideBoundarySheet_eq_hole s a x hj hi).symm
    | some b =>
      by_cases hab : a=b
      · subst b; rfl
      · exact (disjoint_left.mp (FiniteKinkCore.disjoint_holePieces 1 hab) hi hj).elim

/-- An actual continuous disk map into the original physical boundary. -/
def originalBoundaryDisk (s : Bool) : C(FiniteKinkCore.SourceDisk 1,RawBoundary s) :=
  ContinuousMap.liftClosedCover (FiniteKinkCore.closedPiece 1) (boundaryDiskPiece s)
    (boundaryDiskPiece_compatible s) (FiniteKinkCore.closedPiece_cover 1)
    (FiniteKinkCore.isClosed_closedPiece 1) (locallyFinite_of_finite _)

theorem originalBoundaryDisk_on_outside (s : Bool) (x : FiniteKinkCore.outerPiece 1) :
    originalBoundaryDisk s x.1 = outsideBoundarySheet s x :=
  ContinuousMap.liftClosedCover_coe (S:=FiniteKinkCore.closedPiece 1)
    (φ:=boundaryDiskPiece s) (hφ:=boundaryDiskPiece_compatible s)
    (hcov:=FiniteKinkCore.closedPiece_cover 1)
    (hclosed:=FiniteKinkCore.isClosed_closedPiece 1)
    (hfinite:=locallyFinite_of_finite _) (i:=none) x

theorem originalBoundaryDisk_outerCircle (s : Bool)
    (z : sphere (0:Plane) (FiniteKinkPorts.outerRadius 1)) :
    (originalBoundaryDisk s
      ⟨(z:Plane),sphere_subset_closedBall z.property⟩ : RawSpace s) =
      FiniteKinkPlumbing.outerMark (OneSign s) (z,normalBase) := by
  have ho : (z:Plane) ∈ FiniteKinkPorts.outsideBase 1 :=
    FiniteKinkPorts.outer_band_mem_base (mem_sphere_zero_iff_norm.mp z.property).le (by
      rw [mem_sphere_zero_iff_norm.mp z.property]
      dsimp [FiniteKinkPorts.bandRadius]
      linarith)
  rw [originalBoundaryDisk_on_outside s
    ⟨⟨(z:Plane),sphere_subset_closedBall z.property⟩,ho⟩]
  rfl

def fullBoundaryCore (s : Bool) : C(loopCircle,RawBoundary s) :=
  (originalBoundaryDisk s).comp diskBoundary

theorem fullBoundaryCore_original (s : Bool) (θ : loopCircle) :
    (fullBoundaryCore s θ : RawSpace s) = FiniteKinkPlumbing.outerMark (OneSign s)
      ((FiniteOuterCoordinates.circleCoordinate 1).symm θ,normalBase) :=
  originalBoundaryDisk_outerCircle s _

theorem fullBoundaryCore_null (s : Bool) :
    (baseCircleLoop.map (fullBoundaryCore s).continuous).Homotopic
      (Path.refl (fullBoundaryCore s 0)) :=
  ⟨diskLoopContraction.map (originalBoundaryDisk s)⟩

def outerNormalRadius (t : I) : GlobalPlumbingPushOff.NormalDisk :=
  ⟨(t:ℝ) • (normalBase:Plane),by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    have hb : ‖(normalBase:Plane)‖ = normalRadius := by norm_num [normalBase,normalRadius]
    rw [hb]
    nlinarith [t.property.2,show (0:ℝ) ≤ normalRadius by norm_num [normalRadius]]⟩

def coreToFullHomotopy (s : Bool) : (boundaryCore s).Homotopy (fullBoundaryCore s) where
  toFun p := ⟨FiniteKinkPlumbing.outerMark (OneSign s)
      ((FiniteOuterCoordinates.circleCoordinate 1).symm p.2,outerNormalRadius p.1),
    rawOuter_mem_boundary _ _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (FiniteKinkPlumbing.isClosedEmbedding_outerMark (OneSign s)).continuous.comp
    apply Continuous.prodMk ((FiniteOuterCoordinates.circleCoordinate 1).symm.continuous.comp continuous_snd)
    unfold outerNormalRadius
    fun_prop
  map_zero_left θ := by
    apply Subtype.ext
    rw [boundaryCore_original]
    change FiniteKinkPlumbing.outerMark (OneSign s)
        ((FiniteOuterCoordinates.circleCoordinate 1).symm θ,outerNormalRadius 0) = _
    apply congrArg (FiniteKinkPlumbing.outerMark (OneSign s))
    refine Prod.ext rfl ?_
    apply Subtype.ext
    simp [outerNormalRadius,GlobalPlumbingCore.normalZero]
  map_one_left θ := by
    apply Subtype.ext
    rw [fullBoundaryCore_original]
    change FiniteKinkPlumbing.outerMark (OneSign s)
        ((FiniteOuterCoordinates.circleCoordinate 1).symm θ,outerNormalRadius 1) = _
    apply congrArg (FiniteKinkPlumbing.outerMark (OneSign s))
    refine Prod.ext rfl ?_
    apply Subtype.ext
    simp [outerNormalRadius]

/-- The original attaching core is already zero in pi1 of the REAL boundary. -/
theorem boundaryCoreClass_eq_one (s : Bool) : boundaryCoreClass s = 1 := by
  let F := coreToFullHomotopy s
  let γ := F.evalAt (0:loopCircle)
  let p := baseCircleLoop.map (boundaryCore s).continuous
  have h := Path.Homotopic.map_trans_evalAt F baseCircleLoop
  have h' : p.trans γ |>.Homotopic (γ.trans (Path.refl (fullBoundaryCore s 0))) :=
    h.trans ((Path.Homotopic.refl γ).hcomp (fullBoundaryCore_null s))
  have he : (⟦p.trans γ⟧ : Path.Homotopic.Quotient _ _) =
      ⟦γ.trans (Path.refl (fullBoundaryCore s 0))⟧ := Quotient.sound h'
  have hc := congrArg (fun z : Path.Homotopic.Quotient _ _ =>
    z.trans (Path.Homotopic.Quotient.symm ⟦γ⟧)) he
  simp only [Path.Homotopic.Quotient.mk''_eq_mk,
    Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_refl,Path.Homotopic.Quotient.trans_symm] at hc
  exact congrArg FundamentalGroup.fromPath hc

/-- A based nullhomotopy of the original attaching core in the original boundary. -/
theorem boundaryCore_null_in_boundary (s : Bool) :
    (baseCircleLoop.map (boundaryCore s).continuous).Homotopic
      (Path.refl (boundaryCore s 0)) := by
  apply Path.Homotopic.Quotient.exact
  exact congrArg FundamentalGroup.toPath (boundaryCoreClass_eq_one s)

/-- The previously isolated exact local H1 obligation, now discharged. -/
theorem boundaryCoreNullHomologous (s : Bool) : BoundaryCoreNullHomologous s := by
  unfold BoundaryCoreNullHomologous
  rw [boundaryCoreClass_eq_one,map_one]

end Poincare4D.ActualRawCorrectedTraceBridge
