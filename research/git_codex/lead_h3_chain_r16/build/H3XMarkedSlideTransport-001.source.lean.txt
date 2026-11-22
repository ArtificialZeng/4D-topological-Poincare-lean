import H3XPhysicalSlideHits
import H3XGluedReexport

/-! The signed transition from a native marked band and exact re-export.
Only the parallel-cap hit matching and the native determinant tracks
are geometric inputs after the clean support conditions. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X
open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5PortBridge H3 Matrix

/-- Read the two actual endpoints of a continuous nonzero normal determinant. -/
structure HitDeterminantTrack (source target : ℤ) where
  det : ℝ → ℝ
  continuous : ContinuousOn det (Icc (0 : ℝ) 1)
  nonzero : ∀ t ∈ Icc (0 : ℝ) 1, det t ≠ 0
  source_eq : source = if 0 < det 0 then 1 else -1
  target_eq : target = if 0 < det 1 then 1 else -1

theorem HitDeterminantTrack.sign_eq {s t : ℤ} (H : HitDeterminantTrack s t) : t = s := by
  have h := endpoint_sign_of_nonzero_det H.det H.continuous H.nonzero
  have he : (if 0 < H.det 1 then (1 : ℤ) else -1) =
      if 0 < H.det 0 then (1 : ℤ) else -1 := by
    by_cases hp : 0 < H.det 0
    · simp [hp,h.mp hp]
    · simp [hp,mt h.mpr hp]
  exact H.target_eq.trans (he.trans H.source_eq.symm)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {T : RawMiddle B.core} {a : H3aCertificateR3 T} {i : ℕ} {M : DMatrix (B := B) i}
  {S : PassPresentation (B := B) i M}
  {e : TransvectionStruct (DIndex (B := B) i) ℤ}

private def diskInterior : Set SlideDisk :=
  {p | p.val ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1}

def MarkedBeltPatch.cut (G : MarkedBeltPatch S e) : Set (W U) :=
  S.descendingVal e.j '' (G.movingDisk '' diskInterior)

abbrev MarkedBeltPatch.parallelCap (G : MarkedBeltPatch S e) : Set (W U) :=
  Subtype.val '' range G.patch.right

abbrev MarkedBeltPatch.wallCarrier (G : MarkedBeltPatch S e) : Set (W U) :=
  Subtype.val '' range G.patch.wall

private theorem descVal_injective (k : DIndex (B := B) i) :
    Injective (S.descendingVal k) := by
  intro x y h
  exact (S.passed.descending_emb (Fin.cast S.three_eq.symm k)).injective (Subtype.ext h)

private theorem marked_left_carrier (G : MarkedBeltPatch S e) :
    Subtype.val '' range G.patch.left = beltCarrier S e.j \ G.cut := by
  rw [G.left_carrier]
  exact image_compl_eq_range_sdiff_image (descVal_injective e.j) (G.movingDisk '' diskInterior)

private theorem marked_caps_disjoint (G : MarkedBeltPatch S e) :
    Disjoint (beltCarrier S e.j \ G.cut) G.parallelCap := by
  rw [← marked_left_carrier G]
  apply Set.disjoint_left.mpr
  rintro w ⟨_,⟨x,rfl⟩,rfl⟩ ⟨_,⟨y,rfl⟩,h⟩
  exact G.patch_clean.left_right x y (Subtype.ext h.symm)

private theorem marked_moving_carrier {G : MarkedBeltPatch S e}
    (P₀ : GluedBeltExport G) :
    beltCarrier P₀.exportData e.j = ((beltCarrier S e.j \ G.cut) ∪ G.parallelCap) ∪ G.wallCarrier := by
  change range (P₀.exportData.descendingVal e.j) = _
  rw [P₀.moving_carrier, G.patch.sphere_range]
  simp only [image_union]
  rw [marked_left_carrier G]
  change ((beltCarrier S e.j \ G.cut) ∪ G.wallCarrier) ∪ G.parallelCap =
    ((beltCarrier S e.j \ G.cut) ∪ G.parallelCap) ∪ G.wallCarrier
  ac_rfl

/-- Physical hits for one native re-export, before comparing their orientations. -/
structure MarkedSlidePhysicalRead {G : MarkedBeltPatch S e} (P₀ : GluedBeltExport G)
    (a : H3aCertificateR3 T) where
  hits : OrientedBeltHits a P₀.exportData
  cut_clear : ∀ α : AIndex T i, Disjoint G.cut (augmentedCarrier α)
  wall_clear : ∀ α : AIndex T i, Disjoint G.wallCarrier (augmentedCarrier α)
  parallel_hits : ∀ α : AIndex T i,
    ↥(G.parallelCap ∩ augmentedCarrier α) ≃ ActualBeltHit S e.i α

variable {G : MarkedBeltPatch S e} {P₀ : GluedBeltExport G}

def MarkedSlidePhysicalRead.moved (V : MarkedSlidePhysicalRead P₀ a)
    (α : AIndex T i) :
    ActualBeltHit P₀.exportData e.j α ≃ ActualBeltHit S e.j α ⊕ ActualBeltHit S e.i α :=
  movingHitEquiv a S P₀.exportData e.j e.i α G.cut G.parallelCap G.wallCarrier
    (marked_moving_carrier P₀) (V.cut_clear α) (V.wall_clear α)
    (marked_caps_disjoint G) (V.parallel_hits α)

def MarkedSlidePhysicalRead.other (_V : MarkedSlidePhysicalRead P₀ a)
    (k : DIndex (B := B) i) (hk : k ≠ e.j) (α : AIndex T i) :
    ActualBeltHit P₀.exportData k α ≃ ActualBeltHit S k α :=
  untouchedHitEquiv a S P₀.exportData k α (P₀.untouched k hk)

/-- The exact native oriented-normal tracks. On the parallel cap the
source sign uses the requested ± orientation of the elementary slide. -/
structure MarkedSlideOrientationRead (H : OrientedBeltHits a S)
    (V : MarkedSlidePhysicalRead P₀ a) where
  other_track : ∀ k (hk : k ≠ e.j) α p,
    HitDeterminantTrack (H.table.sign k α (V.other k hk α p)) (V.hits.table.sign k α p)
  moved_track : ∀ α p,
    HitDeterminantTrack
      (Sum.elim (H.table.sign e.j α) (fun q => e.c * H.table.sign e.i α q) (V.moved α p))
      (V.hits.table.sign e.j α p)

def certifiedBandStep_of_marked_tracks (H : OrientedBeltHits a S)
    (V : MarkedSlidePhysicalRead P₀ a) (D : MarkedSlideOrientationRead H V) :
    CertifiedBandStep H e where
  next := P₀.exportData
  band := P₀.geometry
  unchanged := P₀.untouched
  hits := V.hits
  split := {
    other := V.other
    other_sign k hk α p := (D.other_track k hk α p).sign_eq
    moved := V.moved
    moved_sign α p := (D.moved_track α p).sign_eq }

#print axioms HitDeterminantTrack.sign_eq
#print axioms MarkedSlidePhysicalRead.moved
#print axioms MarkedSlidePhysicalRead.other
#print axioms certifiedBandStep_of_marked_tracks
end Poincare4D.H3X
