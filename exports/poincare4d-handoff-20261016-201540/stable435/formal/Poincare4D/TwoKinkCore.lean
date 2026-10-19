import Poincare4D.TwoKinkQuotient
import Poincare4D.GlobalPlumbingCore
import DifferentialGeometry.Topology.ClosedCover

/-! One actual closed disk core in the genuine four-hole/two-local-plumbing
quotient. Five closed source pieces are pasted along their actual port maps. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkCore
open Set Metric Topology
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane portRadius normalRadius OuterTorus Torus)
open TwoKinkPorts (Label)

abbrev SourceDisk := GlobalPlumbingCore.SourceDisk
abbrev SmallDisk := GlobalPlumbingCore.SmallDisk

def outerPiece : Set SourceDisk := {x | (x:Plane)∈TwoKinkPorts.outsideBase}
def holePiece (a : Label) : Set SourceDisk := {x | dist (x:Plane) (TwoKinkPorts.center a)≤portRadius}

theorem isClosed_outerPiece : IsClosed outerPiece :=
  TwoKinkPorts.isCompact_outsideBase.isClosed.preimage continuous_subtype_val

theorem isClosed_holePiece (a : Label) : IsClosed (holePiece a) :=
  isClosed_le (continuous_subtype_val.dist continuous_const) continuous_const

theorem source_cases (x : SourceDisk) : x∈outerPiece ∨ ∃a,x∈holePiece a := by
  classical
  by_cases ho : x∈outerPiece
  · exact Or.inl ho
  · right
    have hh : (x:Plane)∈⋃a : Label,ball (TwoKinkPorts.center a) portRadius := by
      by_contra hn
      exact ho ⟨x.2,hn⟩
    obtain ⟨a,ha⟩ := mem_iUnion.mp hh
    exact ⟨a,(mem_ball.mp ha).le⟩

theorem disjoint_holePieces : Pairwise (fun a b=>Disjoint (holePiece a) (holePiece b)) := by
  intro a b hab
  rw [disjoint_left]
  intro x ha hb
  have ht := dist_triangle (TwoKinkPorts.center a) (x:Plane) (TwoKinkPorts.center b)
  rw [dist_comm (TwoKinkPorts.center a) (x:Plane)] at ht
  have hd := TwoKinkPorts.center_separation a b hab
  change dist (x:Plane) (TwoKinkPorts.center a)≤portRadius at ha
  change dist (x:Plane) (TwoKinkPorts.center b)≤portRadius at hb
  norm_num [portRadius] at ha hb
  linarith

def outsideCore (sign : Bool→Bool) (x : outerPiece) : TwoKinkPlumbing.Space sign :=
  TwoKinkPlumbing.outsideInclusion sign (⟨(x.1:Plane),x.2⟩,GlobalPlumbingCore.normalZero)

def holeCoordinate (a : Label) (x : holePiece a) : SmallDisk :=
  ⟨(x.1:Plane)-TwoKinkPorts.center a,by
    rw [mem_closedBall_zero_iff,←dist_eq_norm]
    exact x.2⟩

def holeCore (sign : Bool→Bool) (a : Label) (x : holePiece a) : TwoKinkPlumbing.Space sign :=
  TwoKinkPlumbing.localInclusion sign a.1
    (GlobalPlumbingCore.localAxis (sign a.1) a.2 (holeCoordinate a x))

theorem continuous_outsideCore (sign : Bool→Bool) : Continuous (outsideCore sign) :=
  (TwoKinkPlumbing.isClosedEmbedding_outsideInclusion sign).continuous.comp
    (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).prodMk continuous_const)

theorem continuous_holeCoordinate (a : Label) : Continuous (holeCoordinate a) :=
  ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const).subtype_mk _

theorem continuous_holeCore (sign : Bool→Bool) (a : Label) : Continuous (holeCore sign a) :=
  (TwoKinkPlumbing.isClosedEmbedding_localInclusion sign a.1).continuous.comp
    ((GlobalPlumbingCore.continuous_localAxis (sign a.1) a.2).comp (continuous_holeCoordinate a))

theorem outer_hole_radius (a : Label) {x : SourceDisk} (ho : x∈outerPiece) (hh : x∈holePiece a) :
    dist (x:Plane) (TwoKinkPorts.center a)=portRadius := by
  apply le_antisymm hh
  exact le_of_not_gt (fun h=>ho.2 (mem_iUnion.mpr ⟨a,mem_ball.mpr h⟩))

theorem outsideCore_eq_holeCore (sign : Bool→Bool) (a : Label) (x : SourceDisk)
    (ho : x∈outerPiece) (hh : x∈holePiece a) :
    outsideCore sign ⟨x,ho⟩=holeCore sign a ⟨x,hh⟩ := by
  let z : sphere (0:Plane) portRadius :=
    ⟨(x:Plane)-TwoKinkPorts.center a,by
      rw [mem_sphere_zero_iff_norm,←dist_eq_norm]
      exact outer_hole_radius a ho hh⟩
  have hlocal : GlobalSelfPlumbing.localPorts (sign a.1) (a.2,z,GlobalPlumbingCore.normalZero)=
      GlobalPlumbingCore.localAxis (sign a.1) a.2 (holeCoordinate a ⟨x,hh⟩) := by
    rcases a with ⟨k,b⟩
    cases b <;> rfl
  have hout : TwoKinkPorts.outsidePort ⟨a,(z,GlobalPlumbingCore.normalZero)⟩=
      (⟨(x:Plane),ho⟩,GlobalPlumbingCore.normalZero) := by
    apply Prod.ext
    · apply Subtype.ext
      change TwoKinkPorts.center a+((x:Plane)-TwoKinkPorts.center a)=(x:Plane)
      abel
    · rfl
  have h := TwoKinkPlumbing.port_coherence sign ⟨a,(z,GlobalPlumbingCore.normalZero)⟩
  rw [hlocal,hout] at h
  exact h.symm

def closedPiece : Option Label→Set SourceDisk
  | none=>outerPiece
  | some a=>holePiece a

def pieceMap (sign : Bool→Bool) : ∀i,C(closedPiece i,TwoKinkPlumbing.Space sign)
  | none=>⟨outsideCore sign,continuous_outsideCore sign⟩
  | some a=>⟨holeCore sign a,continuous_holeCore sign a⟩

theorem pieceMap_compatible (sign : Bool→Bool) (i j : Option Label) (x : SourceDisk)
    (hi : x∈closedPiece i) (hj : x∈closedPiece j) :
    pieceMap sign i ⟨x,hi⟩=pieceMap sign j ⟨x,hj⟩ := by
  cases i with
  | none=>
    cases j with
    | none=>rfl
    | some b=>exact outsideCore_eq_holeCore sign b x hi hj
  | some a=>
    cases j with
    | none=>exact (outsideCore_eq_holeCore sign a x hj hi).symm
    | some b=>
      by_cases hab : a=b
      · subst b; rfl
      · exact (disjoint_left.mp (disjoint_holePieces hab) hi hj).elim

theorem closedPiece_cover : ⋃i,closedPiece i=univ := by
  apply eq_univ_of_forall
  intro x
  rcases source_cases x with ho|⟨a,ha⟩
  · exact mem_iUnion.mpr ⟨none,ho⟩
  · exact mem_iUnion.mpr ⟨some a,ha⟩

theorem isClosed_closedPiece (i : Option Label) : IsClosed (closedPiece i) := by
  cases i with
  | none=>exact isClosed_outerPiece
  | some a=>exact isClosed_holePiece a

/-- The actual disk map is constructed by closed-piece pasting. -/
def coreDisk (sign : Bool→Bool) : C(SourceDisk,TwoKinkPlumbing.Space sign) :=
  ContinuousMap.liftClosedCover closedPiece (pieceMap sign) (pieceMap_compatible sign)
    closedPiece_cover isClosed_closedPiece (locallyFinite_of_finite _)

theorem core_on_outerPiece (sign : Bool→Bool) (x : outerPiece) :
    coreDisk sign x.1=outsideCore sign x :=
  ContinuousMap.liftClosedCover_coe (S:=closedPiece) (φ:=pieceMap sign)
    (hφ:=pieceMap_compatible sign) (hcov:=closedPiece_cover) (hclosed:=isClosed_closedPiece)
    (hfinite:=locallyFinite_of_finite _) (i:=none) x

theorem core_on_holePiece (sign : Bool→Bool) (a : Label) (x : holePiece a) :
    coreDisk sign x.1=holeCore sign a x :=
  ContinuousMap.liftClosedCover_coe (S:=closedPiece) (φ:=pieceMap sign)
    (hφ:=pieceMap_compatible sign) (hcov:=closedPiece_cover) (hclosed:=isClosed_closedPiece)
    (hfinite:=locallyFinite_of_finite _) (i:=some a) x

theorem core_outerCircle (sign : Bool→Bool) (z : sphere (0:Plane) 3) :
    coreDisk sign ⟨(z:Plane),mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp z.2).le⟩=
      TwoKinkPlumbing.outerMark sign (z,GlobalPlumbingCore.normalZero) := by
  have ho : (z:Plane)∈TwoKinkPorts.outsideBase := TwoKinkPorts.outer_band_mem_base
    (mem_sphere_zero_iff_norm.mp z.2).le (by rw [mem_sphere_zero_iff_norm.mp z.2]; norm_num)
  rw [core_on_outerPiece sign ⟨_,ho⟩]
  rfl
end Poincare4D.TwoKinkCore
