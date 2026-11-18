import B7ParentTieWinding

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
open DifferentialGeometry.Topology unitInterval
namespace Poincare4D.B7ParentTie

open GlobalSelfPlumbing (Ambient normalRadius)
open B7CylinderRim (Kinks N N_pos)
open BlockSpineConstruction (localCoordinates positive_local_iff localBoundary_iff_rim localRim)
open FiniteBranchingPlumbingTower (LevelTree rootVertex childCount)
open PlacementContractR3 (Stage)
open SmoothStageLead B7Thinning B7RetainedScale B7IdentityScale
open B7Parent (NormalDisk patchCoordinates zeroRead)
open B7AngularRepair (Rooms)
open B7OuterCollar (OuterRooms)

variable {Q : LevelTree} (D : RootRooms Q) (k : RootPort Q)

theorem rootIn_injective : Injective (rootIn Q) :=
  blockIn_injective Q 3 0 (Nat.zero_le 3) (rootVertex Q)

theorem continuous_roomPoint : Continuous (point D k) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp ((seamToRoot Q k).continuous.comp
    (continuous_subtype_val.comp (patchCoordinates (collar Q k) (D.upper k)).continuous)))

def radialDisk {r : ℝ} (hr : 0 ≤ r) (hle : r ≤ D.radius k) (t : unitInterval) :
    NormalDisk (D.radius k) :=
  ⟨((t.val*r : ℝ) : ℂ),mem_closedBall_zero_iff.mpr (by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg t.property.1 hr)]
    exact (mul_le_of_le_one_left hr t.property.2).trans hle)⟩

theorem continuous_radialDisk {r : ℝ} (hr : 0 ≤ r) (hle : r ≤ D.radius k) :
    Continuous (radialDisk D k hr hle) :=
  (Complex.continuous_ofReal.comp (continuous_subtype_val.mul_const r)).subtype_mk _

/-- The center is the same generator of the literal original mark, read
through the actual zero-depth collar and its patch homeomorphism. -/
theorem roomPoint_center (θ : loopCircle) (z : NormalDisk (D.radius k)) (hz : (z : ℂ) = 0) :
    (point D k (θ,z)).val = ExplicitFiniteGeneratorTubes.coreCircle (RootSign Q) k θ := by
  let m := childCount Q 0 (rootPort Q k)
  let a : FiniteKinkPorts.OuterTorus m :=
    ((FiniteOuterCoordinates.circleCoordinate m).symm θ,GlobalPlumbingCore.normalZero)
  obtain ⟨s,hs,_,ha⟩ := B7Parent.exists_zeroRead_mark (collar Q k) a
  have ht : (s : loopCircle) = θ := hs.trans ((FiniteOuterCoordinates.circleCoordinate m).apply_symm_apply θ)
  have hq : (point D k (θ,z)).val = (rootAttach Q k a).val := by
    apply rootIn_injective
    rw [← ht,point_stage,rootAttach_stage]
    have he : (delta Q k / N) • (a.2 : ℂ) = (z : ℂ) := by
      rw [hz]
      exact smul_zero _
    rw [he] at ha
    exact ha
  rw [hq]
  change ExplicitFiniteGeneratorTubes.tube (RootSign Q) k
    (FiniteOuterCoordinates.torusCoordinates m _ (ExplicitFiniteGeneratorTubes.radius_pos _ _) a) = _
  unfold a
  rw [FiniteOuterCoordinates.torusCoordinates_core,Homeomorph.apply_symm_apply]
  rfl

def radialTrack {r : ℝ} (hr : 0 ≤ r) (hle : r ≤ D.radius k) :
    C(unitInterval × unitInterval,loopCircle) :=
  ⟨fun t => projection (RootSign Q) k (point D k ((t.2.val : loopCircle),radialDisk D k hr hle t.1)).val,
    (projection _ _).continuous.comp (continuous_subtype_val.comp
      ((continuous_roomPoint D k).comp
      (((show Continuous (fun s : ℝ => (s : loopCircle)) from continuous_quot_mk).comp
        (continuous_subtype_val.comp continuous_snd)).prodMk
        ((continuous_radialDisk D k hr hle).comp continuous_fst))))⟩

theorem radialTrack_starts {r : ℝ} (hr : 0 ≤ r) (hle : r ≤ D.radius k) (t : unitInterval) :
    radialTrack D k hr hle (0,t) = (seed (RootSign Q k) t : loopCircle) := by
  change projection (RootSign Q) k (point D k ((t.val : loopCircle),radialDisk D k hr hle 0)).val = _
  rw [roomPoint_center D k _ _ (by simp [radialDisk])]
  exact seed_projects (RootSign Q) k t

theorem radialTrack_closed {r : ℝ} (hr : 0 ≤ r) (hle : r ≤ D.radius k) (t : unitInterval) :
    radialTrack D k hr hle (t,1) = radialTrack D k hr hle (t,0) := by
  change projection (RootSign Q) k (point D k (((1:ℝ) : loopCircle),radialDisk D k hr hle t)).val =
    projection (RootSign Q) k (point D k (((0:ℝ) : loopCircle),radialDisk D k hr hle t)).val
  rw [AddCircle.coe_period,AddCircle.coe_zero]

/-- Every real radial slice of the literal parent collar, including the
actual outer angular room radius, meets the equal-radius locus of the
selected root plumbing. -/
theorem room_radial_tie {r : ℝ} (hr : 0 ≤ r) (hle : r ≤ D.radius k) :
    ∃ τ : ℝ, ∃ u : GlobalSelfPlumbing.LocalPatch (RootSign Q k),
      (point D k ((τ : loopCircle),radialDisk D k hr hle 1)).val =
        FiniteKinkPlumbing.localInclusion (RootSign Q) k u ∧
      ‖(localCoordinates (RootSign Q k) u : Ambient).1‖ =
        ‖(localCoordinates (RootSign Q k) u : Ambient).2‖ := by
  obtain ⟨t,ht⟩ := half_of_closed_track (radialTrack D k hr hle) (seed (RootSign Q k))
    (radialTrack_starts D k hr hle) (radialTrack_closed D k hr hle)
    (by rw [seed_zero,seed_one,sub_zero])
  obtain ⟨u,hu,hz⟩ := projection_half k ht
  exact ⟨t.val,u,hu,hz⟩

variable {J : Rooms Q} {W : OuterRooms J} {E : Extension Q k} (A : Band W k E)

/-- The tie occurs on the physical constant-scale band at its exact
center radius, at some original collar phase. -/
theorem pointOf_center_tie :
    ∃ τ : ℝ, ∃ u : GlobalSelfPlumbing.LocalPatch (RootSign Q k),
      (pointOf A τ ⟨center k τ,center_mem A τ⟩).val =
        FiniteKinkPlumbing.localInclusion (RootSign Q) k u ∧
      ‖(localCoordinates (RootSign Q k) u : Ambient).1‖ =
        ‖(localCoordinates (RootSign Q k) u : Ambient).2‖ := by
  have hr : 0 ≤ R k := ((B7AngularRepair.port_delta_pos Q k).trans ((rootRooms Q).lower k)).le
  obtain ⟨τ,u,hu,hz⟩ := room_radial_tie E.rooms k hr E.larger.le
  refine ⟨τ,u,?_,hz⟩
  refine (congrArg (fun z : NormalDisk (E.rooms.radius k) => (point E.rooms k ((τ : loopCircle),z)).val)
    (Subtype.ext ?_)).trans hu
  change ((R k : ℝ) : ℂ) = (radialDisk E.rooms k hr E.larger.le 1 : ℂ)
  simp [radialDisk]

end Poincare4D.B7ParentTie
