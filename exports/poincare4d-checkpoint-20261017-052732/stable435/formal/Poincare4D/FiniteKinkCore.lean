import Poincare4D.FiniteKinkQuotient
import Poincare4D.GlobalPlumbingCore
import DifferentialGeometry.Topology.ClosedCover

/-! One actual closed disk core for every finite signed kink count.
Its 2*n+1 actual closed pieces are pasted along their genuine port maps,
including the zero-kink disk-bundle case. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkCore
open Set Metric Topology
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane portRadius normalRadius Torus)
open FiniteKinkPorts (Label)
variable {n:ℕ}

abbrev SourceDisk (n:ℕ) := closedBall (0:Plane) (FiniteKinkPorts.outerRadius n)
abbrev SmallDisk := GlobalPlumbingCore.SmallDisk

def outerPiece (n:ℕ) : Set (SourceDisk n) := {x | (x:Plane)∈FiniteKinkPorts.outsideBase n}
def holePiece (a : Label n) : Set (SourceDisk n) := {x | dist (x:Plane) (FiniteKinkPorts.center a)≤portRadius}

theorem isClosed_outerPiece (n:ℕ) : IsClosed (outerPiece n) :=
  (FiniteKinkPorts.isCompact_outsideBase n).isClosed.preimage continuous_subtype_val

theorem isClosed_holePiece (a : Label n) : IsClosed (holePiece a) :=
  isClosed_le (continuous_subtype_val.dist continuous_const) continuous_const

theorem source_cases (x : SourceDisk n) : x∈outerPiece n ∨ ∃a,x∈holePiece a := by
  classical
  by_cases ho : x∈outerPiece n
  · exact Or.inl ho
  · right
    have hh : (x:Plane)∈⋃a : Label n,ball (FiniteKinkPorts.center a) portRadius := by
      by_contra hn
      exact ho ⟨x.2,hn⟩
    obtain ⟨a,ha⟩ := mem_iUnion.mp hh
    exact ⟨a,(mem_ball.mp ha).le⟩

theorem disjoint_holePieces (n:ℕ) : Pairwise (fun a b:Label n=>Disjoint (holePiece a) (holePiece b)) := by
  intro a b hab
  rw [disjoint_left]
  intro x ha hb
  have ht := dist_triangle (FiniteKinkPorts.center a) (x:Plane) (FiniteKinkPorts.center b)
  rw [dist_comm (FiniteKinkPorts.center a) (x:Plane)] at ht
  have hd := FiniteKinkPorts.center_separation a b hab
  change dist (x:Plane) (FiniteKinkPorts.center a)≤portRadius at ha
  change dist (x:Plane) (FiniteKinkPorts.center b)≤portRadius at hb
  norm_num [portRadius] at ha hb
  linarith

def outsideCore (sign : Fin n→Bool) (x : outerPiece n) : FiniteKinkPlumbing.Space sign :=
  FiniteKinkPlumbing.outsideInclusion sign (⟨(x.1:Plane),x.2⟩,GlobalPlumbingCore.normalZero)

def holeCoordinate (a : Label n) (x : holePiece a) : SmallDisk :=
  ⟨(x.1:Plane)-FiniteKinkPorts.center a,by
    rw [mem_closedBall_zero_iff,←dist_eq_norm]
    exact x.2⟩

def holeCore (sign : Fin n→Bool) (a : Label n) (x : holePiece a) : FiniteKinkPlumbing.Space sign :=
  FiniteKinkPlumbing.localInclusion sign a.1
    (GlobalPlumbingCore.localAxis (sign a.1) a.2 (holeCoordinate a x))

theorem continuous_outsideCore (sign : Fin n→Bool) : Continuous (outsideCore sign) :=
  (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).continuous.comp
    (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).prodMk continuous_const)

theorem continuous_holeCoordinate (a : Label n) : Continuous (holeCoordinate a) :=
  ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const).subtype_mk _

theorem continuous_holeCore (sign : Fin n→Bool) (a : Label n) : Continuous (holeCore sign a) :=
  (FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign a.1).continuous.comp
    ((GlobalPlumbingCore.continuous_localAxis (sign a.1) a.2).comp (continuous_holeCoordinate a))

theorem outer_hole_radius (a : Label n) {x : SourceDisk n} (ho : x∈outerPiece n) (hh : x∈holePiece a) :
    dist (x:Plane) (FiniteKinkPorts.center a)=portRadius := by
  apply le_antisymm hh
  exact le_of_not_gt (fun h=>ho.2 (mem_iUnion.mpr ⟨a,mem_ball.mpr h⟩))

theorem outsideCore_eq_holeCore (sign : Fin n→Bool) (a : Label n) (x : SourceDisk n)
    (ho : x∈outerPiece n) (hh : x∈holePiece a) :
    outsideCore sign ⟨x,ho⟩=holeCore sign a ⟨x,hh⟩ := by
  let z : sphere (0:Plane) portRadius :=
    ⟨(x:Plane)-FiniteKinkPorts.center a,by
      rw [mem_sphere_zero_iff_norm,←dist_eq_norm]
      exact outer_hole_radius a ho hh⟩
  have hlocal : GlobalSelfPlumbing.localPorts (sign a.1) (a.2,z,GlobalPlumbingCore.normalZero)=
      GlobalPlumbingCore.localAxis (sign a.1) a.2 (holeCoordinate a ⟨x,hh⟩) := by
    rcases a with ⟨k,b⟩
    cases b <;> rfl
  have hout : FiniteKinkPorts.outsidePort ⟨a,(z,GlobalPlumbingCore.normalZero)⟩=
      (⟨(x:Plane),ho⟩,GlobalPlumbingCore.normalZero) := by
    apply Prod.ext
    · apply Subtype.ext
      change FiniteKinkPorts.center a+((x:Plane)-FiniteKinkPorts.center a)=(x:Plane)
      abel
    · rfl
  have h := FiniteKinkPlumbing.port_coherence sign ⟨a,(z,GlobalPlumbingCore.normalZero)⟩
  rw [hlocal,hout] at h
  exact h.symm

def closedPiece (n:ℕ) : Option (Label n)→Set (SourceDisk n)
  | none=>outerPiece n
  | some a=>holePiece a

def pieceMap (sign : Fin n→Bool) : ∀i,C(closedPiece n i,FiniteKinkPlumbing.Space sign)
  | none=>⟨outsideCore sign,continuous_outsideCore sign⟩
  | some a=>⟨holeCore sign a,continuous_holeCore sign a⟩

theorem pieceMap_compatible (sign : Fin n→Bool) (i j : Option (Label n)) (x : SourceDisk n)
    (hi : x∈closedPiece n i) (hj : x∈closedPiece n j) :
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
      · exact (disjoint_left.mp (disjoint_holePieces n hab) hi hj).elim

theorem closedPiece_index_card (n:ℕ):Fintype.card (Option (Label n))=2*n+1:=by
  simp [FiniteKinkPorts.Label,Nat.mul_comm]

theorem closedPiece_cover (n:ℕ) : ⋃i,closedPiece n i=univ := by
  apply eq_univ_of_forall
  intro x
  rcases source_cases x with ho|⟨a,ha⟩
  · exact mem_iUnion.mpr ⟨none,ho⟩
  · exact mem_iUnion.mpr ⟨some a,ha⟩

theorem isClosed_closedPiece (n:ℕ) (i : Option (Label n)) : IsClosed (closedPiece n i) := by
  cases i with
  | none=>exact isClosed_outerPiece n
  | some a=>exact isClosed_holePiece a

/-- The actual disk map is constructed by closed-piece pasting. -/
def coreDisk (sign : Fin n→Bool) : C(SourceDisk n,FiniteKinkPlumbing.Space sign) :=
  ContinuousMap.liftClosedCover (closedPiece n) (pieceMap sign) (pieceMap_compatible sign)
    (closedPiece_cover n) (isClosed_closedPiece n) (locallyFinite_of_finite _)

theorem core_on_outerPiece (sign : Fin n→Bool) (x : outerPiece n) :
    coreDisk sign x.1=outsideCore sign x :=
  ContinuousMap.liftClosedCover_coe (S:=closedPiece n) (φ:=pieceMap sign)
    (hφ:=pieceMap_compatible sign) (hcov:=closedPiece_cover n) (hclosed:=isClosed_closedPiece n)
    (hfinite:=locallyFinite_of_finite _) (i:=none) x

theorem core_on_holePiece (sign : Fin n→Bool) (a : Label n) (x : holePiece a) :
    coreDisk sign x.1=holeCore sign a x :=
  ContinuousMap.liftClosedCover_coe (S:=closedPiece n) (φ:=pieceMap sign)
    (hφ:=pieceMap_compatible sign) (hcov:=closedPiece_cover n) (hclosed:=isClosed_closedPiece n)
    (hfinite:=locallyFinite_of_finite _) (i:=some a) x

theorem core_outerCircle (sign : Fin n→Bool) (z : sphere (0:Plane) (FiniteKinkPorts.outerRadius n)) :
    coreDisk sign ⟨(z:Plane),mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp z.2).le⟩=
      FiniteKinkPlumbing.outerMark sign (z,GlobalPlumbingCore.normalZero) := by
  have ho : (z:Plane)∈FiniteKinkPorts.outsideBase n := FiniteKinkPorts.outer_band_mem_base
    (mem_sphere_zero_iff_norm.mp z.2).le (by
      rw [mem_sphere_zero_iff_norm.mp z.2]
      dsimp [FiniteKinkPorts.bandRadius]
      linarith)
  rw [core_on_outerPiece sign ⟨_,ho⟩]
  rfl
end Poincare4D.FiniteKinkCore
