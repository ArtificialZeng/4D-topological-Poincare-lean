import Section10PhasesR3

/-!
R3 conditional Whitney/exchange specification ONLY. Original theorem INCOMPLETE.
Mandatory action equations refer to THESE imported same-track returned charts,
THESE prescribed motions and the supplier's actual characteristic handle maps.
No Whitney formula, cancellation, collars, placement or gluing is constructed.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.Section10SkeletonR3
open Section10Skeleton OriginalCountableMorseDecomposition
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

namespace RawMiddleR3
variable {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
    {B : BlueprintR3 E} (T : RawMiddleR3 B)
def Bdescending (i : ℕ) (k : Fin (B.raw.Bhandles i).three) : Set (W U) :=
  Subtype.val '' range ((inc (B.raw.Bhandles i).middle (T.N i 7) (T.Bmiddle_in i)).comp
    ((B.raw.Bhandles i).descending k))
def Bascending (i : ℕ) (j : Fin (B.raw.Bhandles i).two) : Set (W U) :=
  Subtype.val '' range ((inc (B.raw.Bhandles i).middle (T.N i 7) (T.Bmiddle_in i)).comp
    ((B.raw.Bhandles i).ascending j))
def Xascending (i : ℕ) (a : Section10SkeletonR2.AIndexR2 (B.raw.Xhandles i) T.K i) : Set (W U) :=
  Subtype.val '' (T.Xsystem i).ascendingCarrier a
end RawMiddleR3

structure WhitneyActionR3 {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} {B : BlueprintR3 E} {T : RawMiddleR3 B}
    (N : PassNormalizationR3 T) {J : RequestFamilyR3 T} (H : ReturnedFamilyR3 J)
    (M : PrescribedMotionR3 H) where
  Bmove : ℕ → Section10SkeletonR2.AmbientIsotopyR2 U
  Xmove : ℕ → Section10SkeletonR2.AmbientIsotopyR2 U
  Bsupport : ∀ i, (Bmove i).support ⊆ ⋃ j, (H.Bchosen i j).tube.box.target
  Xsupport : ∀ i, (Xmove i).support ⊆ ⋃ j, (H.Xchosen i j).tube.box.target
  local_supports : LocallyFinite (fun i => (Bmove i).support ∪ (Xmove i).support)
  Bboundary : ∀ i t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (T.Nsmooth i 7) →
    (Bmove i).map t x = x
  Xboundary : ∀ i t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (T.M2smooth i) →
    (Xmove i).map t x = x
  Blevel : ∀ i t, (Bmove i).map t '' (T.N i 7) = T.N i 7
  Xlevel : ∀ i t, (Xmove i).map t '' (T.M2 i) = T.M2 i
  /-- All-time equations on the ACTUAL imported returned chart, not only an H index. -/
  Bcoordinate_action : ∀ i j t z,
    (Bmove i).map t ((H.Bchosen i j).returned.chart z).val = M.Bformula i j (t,z)
  Xcoordinate_action : ∀ i j t z,
    (Xmove i).map t ((H.Xchosen i j).returned.chart z).val = M.Xformula i j (t,z)
  offB : ∀ i k j, Disjoint ((Bmove i).map 1 '' T.Bdescending i k) (T.Bascending i j)
  delta : ∀ i k a,
    let movedA : Set (W U) := match a with
      | .inl _ => T.Xascending i a
      | .inr (.inl _) => (Bmove i).map 1 '' T.Xascending i a
      | .inr (.inr _) => (Bmove (i+1)).map 1 '' T.Xascending i a
    let movedD : Set (W U) := (Xmove i).map 1 '' (Subtype.val '' range (N.descending i k))
    (N.matching i k = a → ∃ p, movedD ∩ movedA = {p} ∧
      Nonempty (Section10SkeletonR2.StandardTransversePointR2 (T.M2 i) movedA movedD p)) ∧
    (N.matching i k ≠ a → Disjoint movedD movedA)

namespace WhitneyActionR3
variable {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {B : BlueprintR3 E} {T : RawMiddleR3 B} {N : PassNormalizationR3 T}
  {J : RequestFamilyR3 T} {H : ReturnedFamilyR3 J} {M : PrescribedMotionR3 H}
  (I : WhitneyActionR3 N H M)
def movedTrace (i : ℕ) (k : Fin (B.raw.Bhandles i).three) : Set (W U) :=
  (I.Bmove i).map 1 '' B.BhandleTrace i k
def removed (i : ℕ) : Set (W U) := ⋃ k, I.movedTrace i k
def added (i : ℕ) : Set (W U) := ⋃ k, I.movedTrace (i+1) k
end WhitneyActionR3

/-- Topological marked-product output port retained from R1. The imported
supplier's current CompactTriad requires SMOOTH inclusion and cannot be imposed
on the post-Whitney chunks. Intrinsic TOPological triad/collar certification is
still an explicit remaining exchange_geometry obligation, owned by the triad
supplier. No replacement triad interface is implemented here. -/
abbrev TriadProductR3 (Z : RelTriad U) := TriadProduct Z

/-- Still an OUTPUT: source traces are derived canonical cell images and action
maps are fixed. Collared exchange, seam/trajectory identification and production
of these products remain OPEN; the set closure convention is not certified here. -/
structure CancelledChunksR3 {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} {B : BlueprintR3 E} {T : RawMiddleR3 B}
    {N : PassNormalizationR3 T} {J : RequestFamilyR3 T} {H : ReturnedFamilyR3 J}
    {M : PrescribedMotionR3 H} (I : WhitneyActionR3 N H M) where
  Z : ℕ → RelTriad U
  products : ∀ i, TriadProductR3 (Z i)
  cover : ∀ w : W U, ∃ i, w ∈ (Z i).carrier
  locallyFinite : LocallyFinite (fun i => (Z i).carrier)
  exchange : ∀ i, (Z i).carrier = closure ((B.raw.z i).carrier \ I.removed i) ∪ I.added i

end Poincare4D.Section10SkeletonR3
