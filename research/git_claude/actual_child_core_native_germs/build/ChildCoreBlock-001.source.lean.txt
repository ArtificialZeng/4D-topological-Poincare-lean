import ChildCoreGermTarget

/-! # The ORIGINAL core disk read in the ORIGINAL CP3 block charts

For every finite signed kink count `n`, each CP3 block chart `blockMap sign i` (`BlockAtlas.lean`) reads the
literal `FiniteKinkCore.coreDisk sign` as the affine plane `y ↦ (y, 0)`. This holds on the whole chart source:
- **Outside chart** (`i = none`, source `freeBase × normal disk`). The chart is `outsideInclusion` and the core on
  the outer piece is `outsideInclusion (y, 0)`.
- **Disk chart of port `a`** (`i = some a`, source `dist (·, center a) < 1/2`). There are two parts:
  - *Collar:* `portRadius ≤ dist`, which includes the PORT TRANSITION CIRCLE `dist = portRadius`. The chart is
    `outsideInclusion` and the core is again on the outer piece.
  - *Hole:* `dist < portRadius`, which includes the KINK DOUBLE POINT at `center a`. The core is
    `localInclusion (localAxis …)`. Its realization is `(z, 0)` on a left port and `signedSwap (z, 0)` on a right
    port; this is `portMap (z, 0)` in both cases (`closedRealization_left/right`, by rfl). Since `portMap` is an
    involution (`portMap_portMap`), `diskPoint = (y, 0)` and `diskChart_diskPoint` applies.

Every interior source point lies in one of these chart sources (`exists_blockSrc`). -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualChildCoreNativeGerms
open Set Metric Function Topology
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open ThreeStageSmoothAtlas (blockSrc blockMap diskSource diskChart diskPoint portMap homeo)

variable {n : ℕ}

/-- The realization of the core axis at port `a` is `portMap (z, 0)`, by the literal realization formulas. -/
theorem homeo_localAxis (sign : Fin n → Bool) (a : Label n) (z : GlobalPlumbingCore.SmallDisk) :
    (homeo sign a.1 (GlobalPlumbingCore.localAxis (sign a.1) a.2 z) : Ambient) = portMap sign a ((z : Plane), 0) := by
  rcases a with ⟨k, b⟩
  cases b <;> rfl

/-- The disk-chart coordinates of the core axis: the affine plane. -/
theorem diskPoint_localAxis (sign : Fin n → Bool) (a : Label n) (z : GlobalPlumbingCore.SmallDisk) :
    diskPoint sign a (GlobalPlumbingCore.localAxis (sign a.1) a.2 z) = ((z : Plane) + center a, 0) := by
  unfold diskPoint
  rw [homeo_localAxis, ThreeStageSmoothAtlas.portMap_portMap]
  ext <;> simp

/-- **The core in the outside chart.** -/
theorem core_outsideChart (sign : Fin n → Bool) (y : Plane) (hy : ((y, 0) : Ambient) ∈ FiniteNormalGerms.outsideSource n)
    (hyR : y ∈ FiniteKinkCore.SourceDisk n) :
    FiniteNormalGerms.outsideChart sign ⟨(y, 0), hy⟩ = FiniteKinkCore.coreDisk sign ⟨y, hyR⟩ := by
  have ho : (⟨y, hyR⟩ : FiniteKinkCore.SourceDisk n) ∈ FiniteKinkCore.outerPiece n :=
    FiniteKinkAtlas.freeBase_subset n hy.1
  rw [FiniteKinkCore.core_on_outerPiece sign ⟨⟨y, hyR⟩, ho⟩]
  rfl

/-- **The core in the disk chart of port `a`**, on the whole chart source. -/
theorem core_diskChart (sign : Fin n → Bool) (a : Label n) (y : Plane) (hy : ((y, 0) : Ambient) ∈ diskSource a)
    (hyR : y ∈ FiniteKinkCore.SourceDisk n) :
    diskChart sign a ⟨(y, 0), hy⟩ = FiniteKinkCore.coreDisk sign ⟨y, hyR⟩ := by
  by_cases h : portRadius ≤ dist y (center a)
  · -- collar, including the port transition circle: both sides are `outsideInclusion (y, 0)`
    have ho : (⟨y, hyR⟩ : FiniteKinkCore.SourceDisk n) ∈ FiniteKinkCore.outerPiece n :=
      ThreeStageSmoothAtlas.outside_mem h hy.1
    rw [FiniteKinkCore.core_on_outerPiece sign ⟨⟨y, hyR⟩, ho⟩]
    unfold diskChart
    split
    · rfl
    · contradiction
  · -- hole, including the kink double point: the plumbed branch is the plane `(y, 0)` in its own port chart
    have hh : (⟨y, hyR⟩ : FiniteKinkCore.SourceDisk n) ∈ FiniteKinkCore.holePiece a := (not_le.mp h).le
    rw [FiniteKinkCore.core_on_holePiece sign a ⟨⟨y, hyR⟩, hh⟩]
    let q := GlobalPlumbingCore.localAxis (sign a.1) a.2 (FiniteKinkCore.holeCoordinate a ⟨⟨y, hyR⟩, hh⟩)
    have hdp : diskPoint sign a q = (y, 0) := by
      rw [diskPoint_localAxis]
      ext <;> simp [FiniteKinkCore.holeCoordinate]
    have key : ∀ p : diskSource a, (p : Ambient) = diskPoint sign a q →
        diskChart sign a p = FiniteKinkPlumbing.localInclusion sign a.1 q := by
      rintro ⟨p, hp⟩ hpq
      change p = diskPoint sign a q at hpq
      subst hpq
      exact ThreeStageSmoothAtlas.diskChart_diskPoint sign a q hp
    exact key ⟨(y, 0), hy⟩ hdp.symm

/-- **The core in every CP3 block chart**, on the whole chart source. -/
theorem core_blockChart (sign : Fin n → Bool) (i : Option (Label n)) (y : Plane) (hy : ((y, 0) : Ambient) ∈ blockSrc i)
    (hyR : y ∈ FiniteKinkCore.SourceDisk n) :
    ((blockMap sign i ⟨(y, 0), hy⟩ : ThreeStageSmoothAtlas.blockInterior sign) : FiniteKinkPlumbing.Space sign) =
      FiniteKinkCore.coreDisk sign ⟨y, hyR⟩ := by
  cases i with
  | none => exact core_outsideChart sign y hy hyR
  | some a => exact core_diskChart sign a y hy hyR

/-- Chart sources lie in the open source disk. -/
theorem norm_lt_of_blockSrc {i : Option (Label n)} {y : Plane} (hy : ((y, 0) : Ambient) ∈ blockSrc i) :
    ‖y‖ < outerRadius n := by
  cases i with
  | none => exact hy.1.1
  | some a => exact ThreeStageSmoothAtlas.diskSource_norm_lt hy

/-- **Every interior source point lies in a chart source**, double points and port circles included. -/
theorem exists_blockSrc {x : Plane} (hx : ‖x‖ < outerRadius n) : ∃ i : Option (Label n), ((x, 0) : Ambient) ∈ blockSrc i := by
  have h0 : ‖(0 : Plane)‖ < normalRadius := by rw [norm_zero]; norm_num [normalRadius]
  by_cases h : ∃ a : Label n, dist x (center a) < 1 / 2
  · obtain ⟨a, ha⟩ := h
    exact ⟨some a, ha, h0⟩
  · simp only [not_exists, not_lt] at h
    refine ⟨none, ⟨hx, fun a => ?_⟩, h0⟩
    have := h a
    norm_num [portRadius] at this ⊢
    linarith

end Poincare4D.ActualChildCoreNativeGerms
#print axioms Poincare4D.ActualChildCoreNativeGerms.core_blockChart
#print axioms Poincare4D.ActualChildCoreNativeGerms.exists_blockSrc
