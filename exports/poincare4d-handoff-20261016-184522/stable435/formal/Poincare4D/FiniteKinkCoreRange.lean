import Poincare4D.FiniteKinkCoreFibers
import Poincare4D.FiniteKinkRetraction

/-! The actual finite-kink disk image equals the outside zero section and
all actual local axes, including the zero-kink case. No image-identification input is used. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkRetraction
open Set Metric Topology ContinuousMap
open GlobalSelfPlumbing (Plane portRadius)
open FiniteKinkCore
open FiniteKinkPorts (Label)

variable {n : ℕ}

def sourceHolePoint (a : Label n) (z : SmallDisk) : SourceDisk n :=
  ⟨FiniteKinkPorts.center a+(z:Plane),by
    apply mem_closedBall_zero_iff.mpr
    have ht := norm_add_le (FiniteKinkPorts.center a) (z:Plane)
    have hc := FiniteKinkPorts.norm_center_le a
    have hz := mem_closedBall_zero_iff.mp z.2
    norm_num [portRadius] at hz
    dsimp [FiniteKinkPorts.outerRadius]
    linarith⟩

theorem sourceHolePoint_mem_hole (a : Label n) (z : SmallDisk) :
    sourceHolePoint a z∈holePiece a := by
  change dist (FiniteKinkPorts.center a+(z:Plane)) (FiniteKinkPorts.center a)≤portRadius
  simpa [dist_eq_norm] using mem_closedBall_zero_iff.mp z.2

theorem holeCoordinate_sourceHolePoint (a : Label n) (z : SmallDisk) :
    holeCoordinate a ⟨sourceHolePoint a z,sourceHolePoint_mem_hole a z⟩=z := by
  apply Subtype.ext
  change FiniteKinkPorts.center a+(z:Plane)-FiniteKinkPorts.center a=(z:Plane)
  abel

/-- Exact image of the one actual disk in the actual finite-local-patch quotient. -/
theorem range_coreDisk (sign : Fin n→Bool) : range (coreDisk sign)=coreSet sign := by
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    rcases source_cases x with ho|⟨a,ha⟩
    · rw [core_on_outerPiece sign ⟨x,ho⟩]
      exact Or.inl ⟨(⟨(x:Plane),ho⟩,GlobalPlumbingCore.normalZero),rfl,rfl⟩
    · rw [core_on_holePiece sign a ⟨x,ha⟩]
      exact Or.inr ⟨⟨a.1,GlobalPlumbingCore.localAxis (sign a.1) a.2 (holeCoordinate a ⟨x,ha⟩)⟩,
        (GlobalPlumbingCore.localAxes_iff (sign a.1) _).mpr ⟨a.2,_,rfl⟩,rfl⟩
  · rintro (⟨x,hx,rfl⟩|⟨⟨k,p⟩,hp,rfl⟩)
    · let sx : SourceDisk n := ⟨(x.1:Plane),x.1.2.1⟩
      have ho : sx∈outerPiece n := x.1.2
      refine ⟨sx,?_⟩
      rw [core_on_outerPiece sign ⟨sx,ho⟩]
      have hz : x.2=GlobalPlumbingCore.normalZero := Subtype.ext hx
      change FiniteKinkPlumbing.outsideInclusion sign (x.1,GlobalPlumbingCore.normalZero)=
        FiniteKinkPlumbing.outsideInclusion sign x
      rw [←hz]
    · obtain ⟨b,z,rfl⟩ := (GlobalPlumbingCore.localAxes_iff (sign k) p).mp hp
      refine ⟨sourceHolePoint (k,b) z,?_⟩
      rw [core_on_holePiece sign (k,b) ⟨_,sourceHolePoint_mem_hole (k,b) z⟩]
      unfold holeCore
      rw [holeCoordinate_sourceHolePoint]
      rfl
/-- The actual constructed finite core disk is a strong deformation retract
of the entire finite-kink space; no abstract spine is supplied. -/
def strongDeformationRetractActualCore (sign : Fin n→Bool) :
    DifferentialGeometry.Topology.Homotopy.StrongDeformationRetract
      (range (FiniteKinkCore.coreDisk sign)) := by
  rw [range_coreDisk]
  exact strongDeformationRetractCore sign

theorem homotopyFun_actualCore (sign : Fin n→Bool) (t : unitInterval)
    (x : FiniteKinkCore.SourceDisk n) :
    homotopyFun sign (t,FiniteKinkCore.coreDisk sign x)=FiniteKinkCore.coreDisk sign x := by
  apply homotopyFun_fixed
  rw [←range_coreDisk]
  exact mem_range_self x

def homotopyEquivActualCore (sign : Fin n→Bool) :
    FiniteKinkPlumbing.Space sign ≃ₕ range (FiniteKinkCore.coreDisk sign) :=
  (strongDeformationRetractActualCore sign).toHomotopyEquiv
end Poincare4D.FiniteKinkRetraction
