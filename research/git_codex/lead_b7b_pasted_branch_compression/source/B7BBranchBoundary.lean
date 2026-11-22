import B7BPastedBranch
import SBA5OpenSeamsR2

/-! Physical-boundary pullback and the boundary-free compressed reembedding. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7BBranch
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage physicalBoundary openSeams rootMark RootTorus GeometricTower)
open SmoothStageLead Row4Design SeamCompression

/-- The host seam at the shifted child vertex of the canonical branch. -/
def shiftSeam (Q : LevelTree) (a : PortIndex Q 0) (m : ℕ)
    (r : SeamIndex (B7A.tree Q a) m) : SeamIndex Q (m + 1) :=
  ⟨r.d + 1, Nat.succ_lt_succ r.hd, B7A.vertex Q a (r.d + 1) r.w⟩

/-- Shift the entire original marked seam with its unchanged parameter type and values. -/
theorem into_childMark (Q : LevelTree) (a : PortIndex Q 0) (m : ℕ)
    (r : SeamIndex (B7A.tree Q a) m) (p : FiniteKinkPorts.OuterTorus r.count) :
    B7A.into Q a m (r.childMark p) = (shiftSeam Q a m r).childMark p :=
  B7A.into_block Q a m (r.d + 1) r.hd r.w _

theorem into_mapsTo_openSeams (Q : LevelTree) (a : PortIndex Q 0) (m : ℕ) :
    MapsTo (B7A.into Q a m) (openSeams (B7A.tree Q a) m) (openSeams Q (m + 1)) := by
  intro x hx
  obtain ⟨r, p, hn, rfl⟩ := (SBA5.R2.openSeams_iff x).1 hx
  exact (SBA5.R2.openSeams_iff _).2
    ⟨shiftSeam Q a m r, p, hn, into_childMark Q a m r p⟩

/-- Hitting the host physical boundary forces physical boundary in the original source branch. -/
theorem into_boundary_pullback (Q : LevelTree) (a : PortIndex Q 0) (m : ℕ)
    {x : Stage (B7A.tree Q a) m} (hy : B7A.into Q a m x ∈ physicalBoundary Q (m + 1)) :
    x ∈ physicalBoundary (B7A.tree Q a) m := by
  rcases interior_or_blockBoundary (B7A.tree Q a) m x with hi | hb
  · obtain ⟨d, hi⟩ := mem_iUnion.mp hi
    obtain ⟨v, p, hp, rfl⟩ := mem_iUnion.mp hi
    rw [B7A.into_block Q a m] at hy
    exact (interiorImage_not_physicalBoundary Q (m + 1) (d.val + 1) (by omega)
      (B7A.vertex Q a d.val v) ⟨p, hp, rfl⟩ hy).elim
  · exact ⟨hb, fun ho => hy.2 (into_mapsTo_openSeams Q a m ho)⟩

variable {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
variable {h lam : ℝ}
variable (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε) (hpos : 0 < lam) (hlt : lam < 1)
variable (hs : s.d = 0)

local notation "T" => B7A.tree Q (seamPort s)

theorem canonical_boundary_pullback {x : Stage T m}
    (hy : canonical C hh hhε hpos hlt hs x ∈ physicalBoundary Q (m + 1)) :
    x ∈ physicalBoundary T m := by
  by_cases hx : B7A.into Q (seamPort s) m x ∈ collarBelow C h
  · exact (canonical_below_avoids_boundary C hh hhε hpos hlt hs x hx hy).elim
  · rw [canonical_outside C hh hhε hpos hlt hs x hx] at hy
    exact into_boundary_pullback Q (seamPort s) m hy

/-- Compose the actual child reembedding with the compressed canonical branch inclusion. -/
def compressedReembedding {G : GeometricTower T m} {n : ℕ} (J : Reembedding G n) :
    C(Stage J.tree n, Stage Q (m + 1)) :=
  (canonical C hh hhε hpos hlt hs).comp J.into.into

theorem isEmbedding_compressedReembedding {G : GeometricTower T m} {n : ℕ}
    (J : Reembedding G n) : IsEmbedding (compressedReembedding C hh hhε hpos hlt hs J) :=
  (isEmbedding_canonical C hh hhε hpos hlt hs).comp J.into.embedding

theorem compressedReembedding_rootMark {G : GeometricTower T m} {n : ℕ}
    (J : Reembedding G n) (p : RootTorus J.tree) :
    compressedReembedding C hh hhε hpos hlt hs J (rootMark J.tree n p) =
      B7A.into Q (seamPort s) m
        (rootMark T m (compressMark lam hpos hlt (Thm51Rows34.castTorus J.into.rootKinks_eq p))) := by
  change canonical C hh hhε hpos hlt hs (J.into.into (rootMark J.tree n p)) = _
  rw [J.into.root_eq]
  exact (canonical_rootMark C hh hhε hpos hlt hs _).1

/-- Every point of the compressed child reembedding avoids the host physical boundary. -/
theorem compressedReembedding_disjoint_boundary {G : GeometricTower T m} {n : ℕ}
    (J : Reembedding G n) :
    Disjoint (range (compressedReembedding C hh hhε hpos hlt hs J))
      (physicalBoundary Q (m + 1)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ hy
  have hy' : canonical C hh hhε hpos hlt hs (J.into.into x) ∈ physicalBoundary Q (m + 1) := hy
  have hx := canonical_boundary_pullback C hh hhε hpos hlt hs hy'
  have hm : J.into.into x ∈ range J.into.into ∩ physicalBoundary T m := ⟨mem_range_self _, hx⟩
  rw [J.into.boundary_meet] at hm
  obtain ⟨p, hp⟩ := hm
  rw [← hp] at hy'
  exact (canonical_rootMark C hh hhε hpos hlt hs p).2 hy'

end Poincare4D.B7BBranch
