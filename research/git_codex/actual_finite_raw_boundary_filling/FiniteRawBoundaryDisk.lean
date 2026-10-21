import FiniteRawBoundaryHoleFilling

/-! The actual finite closed-cover boundary disk and the original boundary
core nullhomotopy. The only remaining input in this module is the separately
supplied explicit outside-base paths; the zero-kink case needs no such path. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFiniteRawBoundaryFilling
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing unitInterval FramingInvariant
open ActualRawCorrectedTraceBridge (portCircle normalBase portCircle_surjective
  outerNormalRadius rawOuter_mem_boundary)

def outsideBoundarySheet {n : ℕ} (s : Fin n → Bool) :
    C(FiniteKinkCore.outerPiece n,RawBoundary s) :=
  ⟨fun x => ⟨FiniteKinkPlumbing.outsideInclusion s (⟨(x.1:Plane),x.2⟩,normalBase),by
      rw [FiniteKinkBoundary.outsideInclusion_mem_iff,FiniteKinkBoundary.outsideBoundary_iff]
      right
      norm_num [normalBase,normalRadius]⟩,
    ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).continuous.comp
      (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).prodMk
        continuous_const)).subtype_mk _⟩

def holeBoundarySheet {n : ℕ} (s : Fin n → Bool) (d : OutsidePathData n)
    (a : FiniteKinkPorts.Label n) : C(FiniteKinkCore.holePiece a,RawBoundary s) :=
  (portFillingDisk s d a).comp
    ⟨FiniteKinkCore.holeCoordinate a,FiniteKinkCore.continuous_holeCoordinate a⟩

theorem outsideBoundarySheet_eq_hole {n : ℕ} (s : Fin n → Bool) (d : OutsidePathData n)
    (a : FiniteKinkPorts.Label n) (x : FiniteKinkCore.SourceDisk n)
    (ho : x ∈ FiniteKinkCore.outerPiece n) (hh : x ∈ FiniteKinkCore.holePiece a) :
    outsideBoundarySheet s ⟨x,ho⟩ = holeBoundarySheet s d a ⟨x,hh⟩ := by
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
    portFillingDisk s d a (FiniteKinkCore.holeCoordinate a ⟨x,hh⟩)
  rw [hcoord,portFillingDisk_rim]
  apply Subtype.ext
  change FiniteKinkPlumbing.outsideInclusion s (⟨(x:Plane),ho⟩,normalBase) =
    FiniteKinkPlumbing.outsideInclusion s
      (FiniteKinkPorts.outsidePort ⟨a,(portCircle θ,normalBase)⟩)
  congr 1
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  change (x:Plane) = FiniteKinkPorts.center a+(portCircle θ:Plane)
  rw [hθ]
  change (x:Plane) = FiniteKinkPorts.center a+((x:Plane)-FiniteKinkPorts.center a)
  abel

def boundaryDiskPiece {n : ℕ} (s : Fin n → Bool) (d : OutsidePathData n) :
    ∀ i : Option (FiniteKinkPorts.Label n),
      C(FiniteKinkCore.closedPiece n i,RawBoundary s)
  | none => outsideBoundarySheet s
  | some a => holeBoundarySheet s d a

theorem boundaryDiskPiece_compatible {n : ℕ} (s : Fin n → Bool) (d : OutsidePathData n)
    (i j : Option (FiniteKinkPorts.Label n)) (x : FiniteKinkCore.SourceDisk n)
    (hi : x ∈ FiniteKinkCore.closedPiece n i) (hj : x ∈ FiniteKinkCore.closedPiece n j) :
    boundaryDiskPiece s d i ⟨x,hi⟩ = boundaryDiskPiece s d j ⟨x,hj⟩ := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some b => exact outsideBoundarySheet_eq_hole s d b x hi hj
  | some a =>
    cases j with
    | none => exact (outsideBoundarySheet_eq_hole s d a x hj hi).symm
    | some b =>
      by_cases hab : a=b
      · subst b; rfl
      · exact (disjoint_left.mp (FiniteKinkCore.disjoint_holePieces n hab) hi hj).elim

/-- A continuous disk into the actual physical boundary of the finite raw block. -/
def originalBoundaryDisk {n : ℕ} (s : Fin n → Bool) (d : OutsidePathData n) :
    C(FiniteKinkCore.SourceDisk n,RawBoundary s) :=
  ContinuousMap.liftClosedCover (FiniteKinkCore.closedPiece n) (boundaryDiskPiece s d)
    (boundaryDiskPiece_compatible s d) (FiniteKinkCore.closedPiece_cover n)
    (FiniteKinkCore.isClosed_closedPiece n) (locallyFinite_of_finite _)

theorem originalBoundaryDisk_on_outside {n : ℕ} (s : Fin n → Bool) (d : OutsidePathData n)
    (x : FiniteKinkCore.outerPiece n) :
    originalBoundaryDisk s d x.1 = outsideBoundarySheet s x :=
  ContinuousMap.liftClosedCover_coe (S:=FiniteKinkCore.closedPiece n)
    (φ:=boundaryDiskPiece s d) (hφ:=boundaryDiskPiece_compatible s d)
    (hcov:=FiniteKinkCore.closedPiece_cover n)
    (hclosed:=FiniteKinkCore.isClosed_closedPiece n)
    (hfinite:=locallyFinite_of_finite _) (i:=none) x

theorem originalBoundaryDisk_outerCircle {n : ℕ} (s : Fin n → Bool) (d : OutsidePathData n)
    (z : sphere (0:Plane) (FiniteKinkPorts.outerRadius n)) :
    (originalBoundaryDisk s d ⟨(z:Plane),sphere_subset_closedBall z.property⟩ : RawSpace s) =
      FiniteKinkPlumbing.outerMark s (z,normalBase) := by
  have ho : (z:Plane) ∈ FiniteKinkPorts.outsideBase n :=
    FiniteKinkPorts.outer_band_mem_base (mem_sphere_zero_iff_norm.mp z.property).le (by
      rw [mem_sphere_zero_iff_norm.mp z.property]
      dsimp [FiniteKinkPorts.bandRadius]
      linarith)
  rw [originalBoundaryDisk_on_outside s d
    ⟨⟨(z:Plane),sphere_subset_closedBall z.property⟩,ho⟩]
  rfl

def fullBoundaryCore {n : ℕ} (s : Fin n → Bool) (d : OutsidePathData n) :
    C(loopCircle,RawBoundary s) := (originalBoundaryDisk s d).comp (diskBoundary n)

theorem fullBoundaryCore_original {n : ℕ} (s : Fin n → Bool) (d : OutsidePathData n)
    (θ : loopCircle) :
    (fullBoundaryCore s d θ : RawSpace s) = FiniteKinkPlumbing.outerMark s
      ((FiniteOuterCoordinates.circleCoordinate n).symm θ,normalBase) :=
  originalBoundaryDisk_outerCircle s d _

theorem fullBoundaryCore_null {n : ℕ} (s : Fin n → Bool) (d : OutsidePathData n) :
    (baseCircleLoop.map (fullBoundaryCore s d).continuous).Homotopic
      (Path.refl (fullBoundaryCore s d 0)) :=
  ⟨(diskLoopContraction n).map (originalBoundaryDisk s d)⟩

def coreToFullHomotopy {n : ℕ} (s : Fin n → Bool) (d : OutsidePathData n) :
    (boundaryCore s).Homotopy (fullBoundaryCore s d) where
  toFun p := ⟨FiniteKinkPlumbing.outerMark s
      ((FiniteOuterCoordinates.circleCoordinate n).symm p.2,outerNormalRadius p.1),
    rawOuter_mem_boundary _ _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (FiniteKinkPlumbing.isClosedEmbedding_outerMark s).continuous.comp
    apply Continuous.prodMk ((FiniteOuterCoordinates.circleCoordinate n).symm.continuous.comp continuous_snd)
    unfold outerNormalRadius
    fun_prop
  map_zero_left θ := by
    apply Subtype.ext
    rw [boundaryCore_original]
    change FiniteKinkPlumbing.outerMark s
      ((FiniteOuterCoordinates.circleCoordinate n).symm θ,outerNormalRadius 0) = _
    apply congrArg (FiniteKinkPlumbing.outerMark s)
    refine Prod.ext rfl ?_
    apply Subtype.ext
    simp [outerNormalRadius,GlobalPlumbingCore.normalZero]
  map_one_left θ := by
    apply Subtype.ext
    rw [fullBoundaryCore_original]
    change FiniteKinkPlumbing.outerMark s
      ((FiniteOuterCoordinates.circleCoordinate n).symm θ,outerNormalRadius 1) = _
    apply congrArg (FiniteKinkPlumbing.outerMark s)
    refine Prod.ext rfl ?_
    apply Subtype.ext
    simp [outerNormalRadius]

theorem boundaryCoreClass_eq_one_of_paths {n : ℕ} (s : Fin n → Bool) (d : OutsidePathData n) :
    boundaryCoreClass s = 1 := by
  let F := coreToFullHomotopy s d
  let γ := F.evalAt (0:loopCircle)
  let p := baseCircleLoop.map (boundaryCore s).continuous
  have h := Path.Homotopic.map_trans_evalAt F baseCircleLoop
  have h' : p.trans γ |>.Homotopic (γ.trans (Path.refl (fullBoundaryCore s d 0))) :=
    h.trans ((Path.Homotopic.refl γ).hcomp (fullBoundaryCore_null s d))
  have he : (⟦p.trans γ⟧ : Path.Homotopic.Quotient _ _) =
      ⟦γ.trans (Path.refl (fullBoundaryCore s d 0))⟧ := Quotient.sound h'
  have hc := congrArg (fun z : Path.Homotopic.Quotient _ _ =>
    z.trans (Path.Homotopic.Quotient.symm ⟦γ⟧)) he
  simp only [Path.Homotopic.Quotient.mk''_eq_mk,
    Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.trans_symm] at hc
  exact congrArg FundamentalGroup.fromPath hc

theorem boundaryCore_null_in_boundary_of_paths {n : ℕ} (s : Fin n → Bool) (d : OutsidePathData n) :
    (baseCircleLoop.map (boundaryCore s).continuous).Homotopic (Path.refl (boundaryCore s 0)) := by
  apply Path.Homotopic.Quotient.exact
  exact congrArg FundamentalGroup.toPath (boundaryCoreClass_eq_one_of_paths s d)

theorem boundaryCoreNullHomologous_of_paths {n : ℕ} (s : Fin n → Bool) (d : OutsidePathData n) :
    BoundaryCoreNullHomologous s := by
  unfold BoundaryCoreNullHomologous
  rw [boundaryCoreClass_eq_one_of_paths s d,map_one]

def zeroOutsidePathData : OutsidePathData 0 where
  path a := Fin.elim0 a.1
  start a := Fin.elim0 a.1
  outer a := Fin.elim0 a.1

/-- The zero-kink original block is included and needs no port-path input. -/
theorem boundaryCore_null_zero (s : Fin 0 → Bool) :
    (baseCircleLoop.map (boundaryCore s).continuous).Homotopic (Path.refl (boundaryCore s 0)) :=
  boundaryCore_null_in_boundary_of_paths s zeroOutsidePathData

end Poincare4D.ActualFiniteRawBoundaryFilling
