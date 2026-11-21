import A9XJoinTrack5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Set Metric Topology
namespace Poincare4D.A9X
open Thm51Rows34 Thm51Rows34.R2
open GlobalSelfPlumbing (normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open ThreeStageSmoothAtlas (diskSource diskPoint diskChart portMap diskSource_norm_lt)

variable {n : ℕ}

theorem coreDisk_in_port_coordinates (sign : Fin n → Bool) (a : Label n)
    (z : Plane) (hp : (z,0) ∈ diskSource a) :
    FiniteKinkCore.coreDisk sign
      ⟨z,mem_closedBall_zero_iff.mpr (diskSource_norm_lt hp).le⟩ =
      diskChart sign a ⟨(z,0),hp⟩ := by
  let x : FiniteKinkCore.SourceDisk n := ⟨z,mem_closedBall_zero_iff.mpr (diskSource_norm_lt hp).le⟩
  let p : diskSource a := ⟨(z,0),hp⟩
  change FiniteKinkCore.coreDisk sign x = diskChart sign a p
  rcases le_or_gt (dist z (center a)) portRadius with h | h
  · let w : FiniteKinkCore.holePiece a := ⟨x,h⟩
    rw [FiniteKinkCore.core_on_holePiece sign a w]
    let q := GlobalPlumbingCore.localAxis (sign a.1) a.2 (FiniteKinkCore.holeCoordinate a w)
    have hq : diskPoint sign a q = (z,0) := by
      have hR : (ThreeStageSmoothAtlas.homeo sign a.1 q : FourSpace) =
          portMap sign a (z-center a,0) := by
        change KinkyPlumbing.closedRealization (sign a.1) (by norm_num : normalRadius ≤ portRadius) q = _
        rw [GlobalPlumbingCore.localAxis_realization]
        unfold portMap
        cases a.2 <;> rfl
      unfold diskPoint
      rw [hR,ThreeStageSmoothAtlas.portMap_portMap]
      exact Prod.ext (sub_add_cancel _ _) (zero_add 0)
    have hd := ThreeStageSmoothAtlas.diskChart_diskPoint sign a q (hq.symm ▸ hp)
    have he : (⟨diskPoint sign a q,hq.symm ▸ hp⟩ : diskSource a) = p := Subtype.ext hq
    rw [he] at hd
    exact hd.symm
  · rw [ThreeStageSmoothAtlas.diskChart_out sign a p h.le]
    let y : FiniteKinkCore.outerPiece n :=
      ⟨x,ThreeStageSmoothAtlas.outside_mem h.le hp.1⟩
    rw [FiniteKinkCore.core_on_outerPiece sign y]
    rfl

theorem coreDisk_in_outside_coordinates (sign : Fin n → Bool)
    (z : Plane) (hp : (z,0) ∈ FiniteNormalGerms.outsideSource n) :
    FiniteKinkCore.coreDisk sign ⟨z,mem_closedBall_zero_iff.mpr hp.1.1.le⟩ =
      FiniteNormalGerms.outsideChart sign ⟨(z,0),hp⟩ := by
  let x : FiniteKinkCore.SourceDisk n := ⟨z,mem_closedBall_zero_iff.mpr hp.1.1.le⟩
  let y : FiniteKinkCore.outerPiece n := ⟨x,FiniteKinkAtlas.freeBase_subset n hp.1⟩
  change FiniteKinkCore.coreDisk sign x = _
  rw [FiniteKinkCore.core_on_outerPiece sign y]
  rfl

end Poincare4D.A9X
