import I3WTraceRetract
import I3UClosedUnionMap

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3W

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3U I3V I5X

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Retraction of `coreSideClosed` compatible with the trace retraction to `frontier r.tail` -/

def coreSideClosed (Y : Set (W U)) (mode : Mode) : Set (W U) :=
  match mode with
  | .subtract => Y
  | .attach => (interior Y)ᶜ

theorem isClosed_coreSideClosed {Y : Set (W U)} (NY : NeatFrontier U Y) (mode : Mode) :
    IsClosed (coreSideClosed Y mode) := by
  cases mode
  · exact isOpen_interior.isClosed_compl
  · exact neat_isClosed NY

theorem frontier_subset_coreSideClosed {Y : Set (W U)} (NY : NeatFrontier U Y) (mode : Mode) :
    frontier Y ⊆ coreSideClosed Y mode := by
  cases mode
  · exact fun _ h => h.2
  · exact (neat_isClosed NY).frontier_subset

theorem trace_subset_coreSideClosed {B X : Set (W U)} {N : NeatFrontier U X}
    {M : HalfExchange B N} (r : M.Result) :
    trace M.mode X r.tail ⊆ coreSideClosed X M.mode := by
  have hMode : M.mode = .attach ∨ M.mode = .subtract := by
    match M.mode with | .attach => exact Or.inl rfl | .subtract => exact Or.inr rfl
  rcases hMode with hm | hm
  · intro x hx; have hx' : x ∈ r.tail \ interior X := by simpa only [trace, hm] using hx
    simpa only [coreSideClosed, hm, mem_compl_iff] using hx'.2
  · intro x hx; have hx' : x ∈ X \ interior r.tail := by simpa only [trace, hm] using hx
    simpa only [coreSideClosed, hm] using hx'.1

theorem half_coreSideClosed_retract {B X : Set (W U)} {N : NeatFrontier U X}
    (M : HalfExchange B N) (r : M.Result)
    (hFX : frontier X ⊆ B) (hClB : closure M.window ⊆ B) :
    ∃ (ρ : C(coreSideClosed X M.mode, coreSideClosed r.tail M.mode))
      (H : C(unitInterval × trace M.mode X r.tail, trace M.mode X r.tail)),
      (∀ x, H (0, x) = x) ∧
      (∀ x, (H (1, x)).val ∈ frontier r.tail) ∧
      (∀ x : trace M.mode X r.tail,
        (ρ ⟨x.val, trace_subset_coreSideClosed r x.property⟩).val = (H (1, x)).val) ∧
      (∀ x : coreSideClosed X M.mode, x.val ∈ B → (ρ x).val ∈ B) ∧
      (∀ p, (H p).val ∈ B) := by
  obtain ⟨_, H, hH0, hH1, hFix⟩ := half_trace_setRetract_to_frontier M r
  have hBand := trace_subset_band_of_frontier M r hFX hClB
  have hMode : M.mode = .attach ∨ M.mode = .subtract := by
    match M.mode with | .attach => exact Or.inl rfl | .subtract => exact Or.inr rfl
  have hTCl : IsClosed (trace M.mode X r.tail) := by
    rcases hMode with hm | hm
    · simpa only [trace, hm] using r.closed.sdiff isOpen_interior
    · simpa only [trace, hm] using (neat_isClosed N).sdiff isOpen_interior
  have hCCl : IsClosed (coreSideClosed r.tail M.mode) := isClosed_coreSideClosed r.neat M.mode
  have hUnion : coreSideClosed X M.mode = coreSideClosed r.tail M.mode ∪ trace M.mode X r.tail := by
    rcases hMode with hm | hm
    · ext x; simp only [coreSideClosed, trace, hm, mem_union, mem_compl_iff, mem_diff]
      constructor
      · intro hNot; by_cases hxR : x ∈ interior r.tail
        · exact Or.inr ⟨interior_subset hxR, hNot⟩
        · exact Or.inl hxR
      · rintro (hNot | ⟨_, hNot⟩)
        · exact fun hInt => hNot (interior_mono (by simpa only [hm, Nested] using r.nested) hInt)
        · exact hNot
    · ext x; simp only [coreSideClosed, trace, hm, mem_union, mem_diff]
      constructor
      · intro hx; by_cases hxR : x ∈ r.tail
        · exact Or.inl hxR
        · exact Or.inr ⟨hx, fun hInt => hxR (interior_subset hInt)⟩
      · rintro (hxR | ⟨hxX, _⟩)
        · exact (by simpa only [hm, Nested] using r.nested : r.tail ⊆ X) hxR
        · exact hxX
  let f1 : C(coreSideClosed r.tail M.mode, coreSideClosed r.tail M.mode) := ContinuousMap.id _
  let f2 : C(trace M.mode X r.tail, coreSideClosed r.tail M.mode) :=
    ⟨fun x => ⟨(H (1, x)).val, frontier_subset_coreSideClosed r.neat M.mode (hH1 x)⟩,
     (continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hAgree : ∀ x (h1 : x ∈ coreSideClosed r.tail M.mode) (h2 : x ∈ trace M.mode X r.tail),
      f1 ⟨x, h1⟩ = f2 ⟨x, h2⟩ := by
    intro x h1 h2
    have hFr : x ∈ frontier r.tail := by
      rcases hMode with hm | hm
      · have h2' : x ∈ r.tail \ interior X := by simpa only [trace, hm] using h2
        exact ⟨r.closed.closure_eq.symm ▸ h2'.1, by simpa only [coreSideClosed, hm, mem_compl_iff] using h1⟩
      · have h2' : x ∈ X \ interior r.tail := by simpa only [trace, hm] using h2
        exact ⟨r.closed.closure_eq.symm ▸ (by simpa only [coreSideClosed, hm] using h1), h2'.2⟩
    apply Subtype.ext
    exact (congrArg Subtype.val (hFix 1 ⟨x, h2⟩ hFr)).symm
  obtain ⟨ρ0, hρ1, hρ2⟩ := closed_union_map hCCl hTCl f1 f2 hAgree
  let eU : C(coreSideClosed X M.mode, (coreSideClosed r.tail M.mode ∪ trace M.mode X r.tail : Set (W U))) :=
    ⟨fun x => ⟨x.val, hUnion ▸ x.property⟩, continuous_subtype_val.subtype_mk _⟩
  let ρ : C(coreSideClosed X M.mode, coreSideClosed r.tail M.mode) := ρ0.comp eU
  refine ⟨ρ, H, hH0, hH1, ?_, ?_, fun p => hBand.1 (H p).property⟩
  · intro x; exact congrArg Subtype.val (hρ2 x)
  · intro x hxB
    have hxU : x.val ∈ coreSideClosed r.tail M.mode ∪ trace M.mode X r.tail := hUnion ▸ x.property
    rcases hxU with h1 | h2
    · have he := congrArg Subtype.val (hρ1 ⟨x.val, h1⟩)
      change (ρ0 ⟨x.val, _⟩).val ∈ B; rw [he]; exact hxB
    · have he := congrArg Subtype.val (hρ2 ⟨x.val, h2⟩)
      change (ρ0 ⟨x.val, _⟩).val ∈ B; rw [he]
      exact hBand.2 (hH1 ⟨x.val, h2⟩)

end Poincare4D.H1.Handle.I3W
