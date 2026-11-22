import H2FFootStretchR31
import H2FFrameR31

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition H2R5 NativeComparisonTransport B2S
open CompactTriadInterface (Handle Foot)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z} {S : MorseState D} {p : Crit S}

private def compressedFoot (k : ℕ) : C(Foot k, Foot k) :=
  ⟨fun q => ⟨footCompressR31 k q.val,footCompress_maps_R31 k q.property⟩,
    ((footCompressR31 k).continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem compressedFoot_closedEmbedding (k : ℕ) : IsClosedEmbedding (compressedFoot k) := by
  have hF : IsClosed (Foot k) := isClosed_eq
    (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const
  letI : CompactSpace (Foot k) := isCompact_iff_compactSpace.mp hF.isCompact
  exact (compressedFoot k).continuous.isClosedEmbedding (fun a b h =>
    Subtype.ext ((footCompressR31 k).injective (congrArg Subtype.val h)))

private def compressedCell (J : NativeCutR2 S p) : C(Handle (Index S p), W U) :=
  J.cell.comp ⟨footCompressR31 (Index S p),(footCompressR31 (Index S p)).continuous⟩

private theorem compressedCell_range (J : NativeCutR2 S p) :
    range (compressedCell J) = range J.cell := by
  ext x
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨footCompressR31 _ q,rfl⟩
  · rintro ⟨q,rfl⟩
    obtain ⟨a,rfl⟩ := (footCompressR31 _).surjective q
    exact ⟨a,rfl⟩

/-- All fields of the native cut remain valid after moving the foot inside
itself. The before-piece and the exact entire ambient cell range are fixed. -/
def compressedNativeCutR31 (J : NativeCutR2 S p) : NativeCutR2 S p where
  below := J.below
  above := J.above
  levels := J.levels
  onlyCritical := J.onlyCritical
  productCollar := J.productCollar
  before := J.before
  foot := J.foot.comp (compressedFoot (Index S p))
  foot_embedding := J.foot_embedding.comp (compressedFoot_closedEmbedding (Index S p))
  foot_upper q := J.foot_upper (compressedFoot (Index S p) q)
  foot_away q := J.foot_away (compressedFoot (Index S p) q)
  cell := compressedCell J
  cell_embedding := J.cell_embedding.comp (footCompressR31 (Index S p)).isClosedEmbedding
  seam q := J.seam (compressedFoot (Index S p) q)
  before_eq := J.before_eq
  carrier_eq := J.carrier_eq.trans (congrArg (J.before.carrier ∪ ·) (compressedCell_range J).symm)

theorem compressedNativeCut_range_R31 (J : NativeCutR2 S p) :
    range (compressedNativeCutR31 J).cell = range J.cell := compressedCell_range J

/-- The indices 2 and 3 have a real omitted corner in the original foot.
The compressed cell reaches that corner at a point outside its new foot. -/
theorem compressedNativeCut_has_extra_seam_R31 (J : NativeCutR2 S p)
    (hp : B3PositiveR31 p) : ¬ NativeCutOnlyFootR3 (compressedNativeCutR31 J) := by
  obtain ⟨q,hq⟩ := footCompress_omits_R31 (k := Index S p)
    (by rcases hp with h | h <;> omega) (by rcases hp with h | h <;> omega)
  let e := footCompressR31 (Index S p)
  obtain ⟨a,ha⟩ := e.surjective q.val
  intro h
  have hs : (compressedNativeCutR31 J).cell a ∈ (compressedNativeCutR31 J).before.carrier := by
    change J.cell (e a) ∈ range J.before.final
    rw [ha,J.seam]
    exact mem_range_self _
  exact hq ⟨a,h a hs,ha⟩

theorem universal_onlyFoot_iff_empty_R31 (hp : B3PositiveR31 p) :
    (∀ J : NativeCutR2 S p, NativeCutOnlyFootR3 J) ↔ IsEmpty (NativeCutR2 S p) := by
  constructor
  · intro h
    exact ⟨fun J => compressedNativeCut_has_extra_seam_R31 J hp (h _)⟩
  · rintro ⟨h⟩ J
    exact (h J).elim

variable {A : RoundedInput Z} {MS : MorseState A.boundaryData}

/-- The seam change preserves the one chosen normalized core, matching
labels, and the ambient ranges read by B3b. -/
def compressedChosenR31 (M : ChosenB3PresentationR31 MS) : ChosenB3PresentationR31 MS where
  core := M.core
  opening_smooth := M.opening_smooth
  normalized := M.normalized
  cut p hp := compressedNativeCutR31 (M.cut p hp)
  after := M.after
  twoLabel := M.twoLabel
  threeLabel := M.threeLabel
  two_range p hp := by rw [compressedNativeCut_range_R31]; exact M.two_range p hp
  three_range p hp := by rw [compressedNativeCut_range_R31]; exact M.three_range p hp
  two_centre := M.two_centre
  three_centre := M.three_centre

theorem compressedChosen_b3a_fails_R31 (M : ChosenB3PresentationR31 MS)
    (q : Crit MS) (hq : B3PositiveR31 q) : ¬ B3aTargetR31 (compressedChosenR31 M) :=
  fun h => compressedNativeCut_has_extra_seam_R31 (M.cut q hq) hq
    ((b3aTargetR31_iff (compressedChosenR31 M)).1 h |>.1 q hq)

end Poincare4D.H2F
