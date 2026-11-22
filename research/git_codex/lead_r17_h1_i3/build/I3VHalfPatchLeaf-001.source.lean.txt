import I3VReductionR2
import I3VTwoMoveAttachRebase
import I3UHalfIsolation

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3V

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3U I3DiskSource I3AttachingCircle

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Pure geometric disk-patching sub-leaf `HalfPatchCircleLeaf` -/

/-- Any outward (`.attach`) half exchange on a boundary cut carries an attached arc
meeting `X` solely at its two endpoints. -/
theorem half_attach_mode_has_arc {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCut E) (M : HalfExchange B N)
    (hSide : M.side = (E.presentation.mark C.i).side)
    (hDisk : M.site.disk = (E.boundary C.i).upper '' Icc C.a C.d)
    (hm : M.mode = .attach) :
    Nonempty (HalfArcAttachment X M.site.disk M.side) := by
  have hOut : ∀ t ∈ Ioo C.a C.d, (E.boundary C.i).upper t ∉ X := by
    let g : ℝ → ℝ := N.ρ ∘ (E.boundary C.i).upper
    have hgCont : Continuous g := N.smooth.continuous.comp (E.boundary C.i).upper_smooth.continuous
    have hConn : IsPreconnected (g '' Ioo C.a C.d) :=
      isPreconnected_Ioo.image g hgCont.continuousOn
    have hSign : g '' Ioo C.a C.d ⊆ Iio N.c ∨ g '' Ioo C.a C.d ⊆ Ioi N.c :=
      hConn.subset_or_subset isOpen_Iio isOpen_Ioi
        (disjoint_left.mpr fun a ha hb => lt_asymm (show a < N.c from ha) (show N.c < a from hb)) (by
          rintro _ ⟨t, ht, rfl⟩
          exact (lt_or_gt_of_ne (C.off_level t ht)).elim Or.inl Or.inr)
    let t₀ : ℝ := (C.a + C.d) / 2
    have ht₀ : t₀ ∈ Ioo C.a C.d :=
      ⟨by dsimp only [t₀]; linarith [C.ordered], by dsimp only [t₀]; linarith [C.ordered]⟩
    have hx₀D : (E.boundary C.i).upper t₀ ∈ M.site.disk :=
      hDisk.symm ▸ ⟨t₀, ⟨ht₀.1.le, ht₀.2.le⟩, rfl⟩
    obtain ⟨z, hz, he⟩ := hx₀D
    have hzNotAtt : z ∉ attachArc M.site.placement M.site.k := by
      intro ha
      have hFr : (E.boundary C.i).upper t₀ ∈ frontier X := he ▸ M.site.attaching ⟨z, ha, rfl⟩
      exact C.off_level t₀ ht₀ (by rwa [neat_frontier_eq N] at hFr)
    have hx₀Out : (E.boundary C.i).upper t₀ ∉ X := by
      have hCore := M.site.side ⟨z, ⟨hz, hzNotAtt⟩, rfl⟩
      rw [he] at hCore
      simpa only [hm, coreSide, mem_compl_iff] using hCore
    have hlt₀ : g t₀ < N.c := by
      by_contra hge
      exact hx₀Out ((Set.ext_iff.mp N.eq _).mpr (not_lt.mp hge))
    have hNeg : g '' Ioo C.a C.d ⊆ Iio N.c :=
      hSign.resolve_right fun h => lt_asymm hlt₀ (h ⟨t₀, ht₀, rfl⟩)
    intro t ht hX
    have hge : N.c ≤ g t := (Set.ext_iff.mp N.eq _).mp hX
    exact not_lt_of_ge hge (hNeg ⟨t, ht, rfl⟩)
  exact (outward_half_cut_has_attached_arc C hOut M hSide hDisk).2

theorem arcHomotopicIntoOld_mono {X D Z Y : Set (W U)} {s₀ : Side}
    {A : HalfArcAttachment X D s₀} {hXZ : X ⊆ Z} {hDZ : D ⊆ Z}
    (hArc : ArcHomotopicIntoOld A hXZ hDZ) (hZY : Z ⊆ Y) :
    ArcHomotopicIntoOld A (hXZ.trans hZY) (hDZ.trans hZY) := by
  obtain ⟨γ, ⟨H⟩⟩ := hArc
  exact ⟨γ, ⟨(H.map (inc Z Y hZY)).cast (Path.ext (funext fun _ => rfl))
    (Path.ext (funext fun _ => rfl))⟩⟩

/-- Pure geometric disk patch for an inward (`.subtract`) half exchange: only the single
selected disk `C.i` is patched on `r.neat` so that it avoids the untouched disks, keeps
its lower edge, injects its contours into the old contours of `C.i`, and presents a
matching interior `.subtract` cut circle. No presentation transport is required. -/
structure SubtractHalfPatch {B X : Set (W U)} {N : NeatFrontier U X} {n : ℕ}
    (S : ExchangeState B n N) (C : BoundaryCutR2 S.geometry)
    (M : HalfExchange B N) (r : M.Result) where
  V : Set (W U)
  openV : IsOpen V
  inV : V ⊆ B ∩ interiorStratum U
  input : DGP.AdmittedDisk r.neat B V (Disk 2)
  disk : DGP.RelativeDiskResult input
  disjoint_other : ∀ j, j ≠ C.i → Disjoint (disk.read '' cutDisk) ((S.geometry.disk j).read '' cutDisk)
  boundary : ExchangeBoundaryMark r.neat (S.geometry.presentation.mark C.i).side disk.read
  lower_eq : ∀ t : unitInterval,
    disk.read (Complex.orthonormalBasisOneI.repr (lowerSemicircle t).val) =
      lowerBoundaryRead S.geometry C.i t
  contour_inj : ∃ e : contourComponents r.neat disk.read →
      contourComponents N (S.geometry.disk C.i).read, Injective e
  cut : InteriorCutCircle r.neat disk.read
  request : InteriorDiskRequest B r.tail r.neat .subtract
  request_eq : request.seed '' cutDisk = disk.read '' cut.closedCut

/-- Pure geometric disk patch for an outward (`.attach`) half exchange: an intermediate
`ExchangeGeometry` on `r.neat` carrying the untouched disks and the patched disk at `idx C.i`,
with an interior `.attach` cut circle whose core cancels the attached arc `A` inside
`(X ∪ M.site.disk) ∪ request.seed '' cutDisk`. All two-move presentation transport is
handled separately by `two_move_attach_push_presentation`. -/
structure AttachHalfPatch {B X : Set (W U)} {N : NeatFrontier U X} {n : ℕ}
    (S : ExchangeState B n N) (C : BoundaryCutR2 S.geometry)
    (M : HalfExchange B N) (r : M.Result) (A : HalfArcAttachment X M.site.disk M.side) where
  E' : ExchangeGeometry B r.neat
  idx : Fin S.geometry.presentation.count ↪ Fin E'.presentation.count
  other_read : ∀ j, j ≠ C.i → (E'.disk (idx j)).read = (S.geometry.disk j).read
  side_eq : ∀ j, (E'.presentation.mark (idx j)).side = (S.geometry.presentation.mark j).side
  lower_eq : ∀ t : unitInterval,
    (E'.disk (idx C.i)).read (Complex.orthonormalBasisOneI.repr (lowerSemicircle t).val) =
      lowerBoundaryRead S.geometry C.i t
  contour_inj : ∃ e : contourComponents r.neat (E'.disk (idx C.i)).read →
      contourComponents N (S.geometry.disk C.i).read, Injective e
  cut : InteriorCutCircle r.neat (E'.disk (idx C.i)).read
  request : InteriorDiskRequest B r.tail r.neat .attach
  request_eq : request.seed '' cutDisk = (E'.disk (idx C.i)).read '' cut.closedCut
  arc_cancelled : ArcHomotopicIntoOld A
    (subset_union_left.trans subset_union_left : X ⊆ (X ∪ M.site.disk) ∪ request.seed '' cutDisk)
    (subset_union_right.trans subset_union_left)

/-- The residual geometric sub-leaf after factoring out all half-subtract and two-move
attach `π₁`/presentation transport from `LinkedHalfCutUpdateLeafR2`. -/
def HalfPatchCircleLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b n : ℕ) (X : Set (W U)) (N : NeatFrontier U X)
    (S : ExchangeState (H1.band R m b) n N), ExchangeGeometry.MarkedReads S.geometry →
    ∀ (C : BoundaryCutR2 S.geometry) (M : HalfExchange (H1.band R m b) N),
      M.side = (S.geometry.presentation.mark C.i).side →
      M.site.disk = (S.geometry.boundary C.i).upper '' Icc C.a C.d →
      (∀ j, j ≠ C.i → Disjoint ((S.geometry.disk j).read '' cutDisk) (closure M.window)) →
      Disjoint (range (lowerBoundaryRead S.geometry C.i)) (closure M.window) →
      ∀ (r : M.Result), InvUpTo 2 n r.tail →
        (M.mode = .subtract → Nonempty (SubtractHalfPatch S C M r)) ∧
        (M.mode = .attach → ∀ (A : HalfArcAttachment X M.site.disk M.side),
          Nonempty (AttachHalfPatch S C M r A))

end Poincare4D.H1.Handle.I3V
