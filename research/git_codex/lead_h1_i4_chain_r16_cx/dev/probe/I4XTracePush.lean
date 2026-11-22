import I4XTraceGlue
import I4XSurgeryExcision
import Mathlib.Topology.UrysohnsLemma

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem compactSide_compact_of_upper_tail (R : OriginalRealization U) {Y : Set (W U)}
    (h : ℕ) (hdeep : originalTail R h ⊆ Y) : IsCompact (compactSide Y) := by
  have hi : {w | R.inputs.level h < R.function w} ⊆ interior Y :=
    interior_maximal (fun _ (hw : R.inputs.level h < R.function _) => hdeep hw.le)
      (isOpen_lt continuous_const R.data.smooth.continuous)
  apply (R.exhaustion.isCompact h).of_isClosed_subset isOpen_interior.isClosed_compl
  intro w hw
  rw [R.exhaustion_eq h]
  change R.function w ≤ R.inputs.level h
  exact le_of_not_gt (fun hlt => hw (hi hlt))

/-- The trace-to-core equivalence uses the actual trace retraction and extends
its motion across the side by a cutoff in the collar of the new frontier. -/
theorem tracePush_of_compact_buffer {R : OriginalRealization U} {m n b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} {B : Batch R m n b X N} (res : BatchResult B)
    (hcompact : IsCompact (compactSide res.tail)) (hp : FrontierPush res.tail) :
    Bijective (enlargeMap 2 (coreBase_subset_traceBase res)) := by
  obtain ⟨D, H, hDc, _, hroom, h0, hy, hfix, hstr, _, hD1⟩ := hp
  let Y := res.tail
  let K := compactSide Y
  let K' : Set X := Subtype.val ⁻¹' K
  let D' : Set X := Subtype.val ⁻¹' D
  let V : Set X := Subtype.val ⁻¹' sideSet U (minusSide n)
  let E : Set (W U) := frontier X ∪ ⋃ i, (B.sites i).disk
  let C : Set X := Subtype.val ⁻¹' E
  have hKclosed : IsClosed K := isOpen_interior.isClosed_compl
  have hKin : K ⊆ interior (K ∪ D) := by
    intro x hx
    by_cases hxy : x ∈ Y
    · apply hroom
      rw [res.closed.frontier_eq]
      exact ⟨hxy, hx⟩
    · have hsub : Yᶜ ⊆ K ∪ D := fun _ hm =>
        Or.inl (fun hi => hm (interior_subset hi))
      exact interior_maximal hsub res.closed.isOpen_compl hxy
  have := nativeModel.locallyCompactSpace
  have : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  obtain ⟨φ, hφ0, hφ1, hφI⟩ := exists_continuous_zero_one_of_isCompact' hcompact
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKin)
  let cutoff : C(X, unitInterval) :=
    ⟨fun x => ⟨φ x.val, hφI x.val⟩,
      (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hcK : EqOn cutoff 1 K' := by
    intro x hx
    exact Subtype.ext (hφ1 hx)
  have hc0 : EqOn cutoff 0 (interior (K' ∪ D'))ᶜ := by
    intro x hx
    apply Subtype.ext
    apply hφ0
    intro hxm
    apply hx
    have hopen : IsOpen (Subtype.val ⁻¹' interior (K ∪ D) : Set X) :=
      isOpen_interior.preimage continuous_subtype_val
    have hsub : (Subtype.val ⁻¹' interior (K ∪ D) : Set X) ⊆ K' ∪ D' := by
      intro y hy
      change y.val ∈ K ∪ D
      exact interior_subset (show y.val ∈ interior (K ∪ D) from hy)
    exact interior_maximal hsub hopen hxm
  have hHX (t : unitInterval) : MapsTo (fun x => H (t, x)) X X := by
    intro x hx
    by_cases hxy : x ∈ Y
    · exact res.nested (hy t hxy)
    · have he : H (t, x) = x := hfix t (fun hi => hxy (interior_subset hi))
      change H (t, x) ∈ X
      rwa [he]
  let HX : C(unitInterval × X, X) :=
    ⟨fun p => ⟨H (p.1, p.2.val), hHX p.1 p.2.property⟩,
      (H.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  have hHX0 (x : X) : HX (0, x) = x := Subtype.ext (h0 x.val)
  have hHXK (t : unitInterval) : EqOn (fun x => HX (t, x)) id K' :=
    fun x hx => Subtype.ext (hfix t hx)
  have hHXV (t : unitInterval) : MapsTo (fun x => HX (t, x)) V V :=
    fun _ hx => hstr t _ hx
  have hHXD : MapsTo (fun x => HX (1, x)) D' K' := fun _ hx => (hD1 hx).2
  obtain ⟨hsub, F, hF0, hFK, hF1, hFC, hFbottom, hFtop⟩ := res.retract_core
  have hCK : C ⊆ K' := fun _ hx => (hsub hx).2
  let j : C(K', trace .subtract X Y) :=
    ⟨fun x => ⟨x.val.val, x.val.property, x.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let FX : C(unitInterval × K', X) :=
    ⟨fun p => ⟨F (p.1, j p.2), (hFK p.1 (j p.2)).1⟩,
      (F.continuous.comp (continuous_fst.prodMk
        (j.continuous.comp continuous_snd))).subtype_mk _⟩
  have hFX0 (x : K') : FX (0, x) = x.val := Subtype.ext (hF0 (j x))
  have hFXK (t : unitInterval) (x : K') : FX (t, x) ∈ K' := (hFK t (j x)).2
  have hFX1 (x : K') : FX (1, x) ∈ C := hF1 (j x)
  have hFXC (t : unitInterval) (x : K') (hx : x.val ∈ C) :
      FX (t, x) = x.val := Subtype.ext (hFC t (j x) hx)
  have hFXV (t : unitInterval) (x : K') (hx : x.val ∈ V) : FX (t, x) ∈ V := by
    change x.val.val ∈ sideSet U (minusSide n) at hx
    change F (t, j x) ∈ sideSet U (minusSide n)
    cases hs : minusSide n
    · apply hFbottom t (j x)
      change x.val.val ∈ range (bottom (U : Set P))
      simpa only [hs, sideSet] using hx
    · apply hFtop t (j x)
      change x.val.val ∈ range (top (U : Set P))
      simpa only [hs, sideSet] using hx
  have h := trace_union_homotopyEquiv (hKclosed.preimage continuous_subtype_val)
    (hDc.isClosed.preimage continuous_subtype_val) hCK HX hHX0 hHXK hHXV hHXD
    cutoff hcK hc0 FX hFX0 hFXK hFX1 hFXC hFXV
  have hc : V ∪ C = coreBase B := by
    ext x
    change ((x.val ∈ sideSet U (minusSide n)) ∨
      (x.val ∈ frontier X ∨ x.val ∈ ⋃ i, (B.sites i).disk)) ↔
        ((x.val ∈ frontier X ∨ x.val ∈ X ∩ sideSet U (minusSide n)) ∨
          x.val ∈ ⋃ i, (B.sites i).disk)
    simp only [mem_inter_iff, x.property, true_and]
    tauto
  have ht : V ∪ K' = traceBase res := (traceBase_eq_preimage res).symm
  rw [hc, ht] at h
  exact enlargeMap_bijective_of_inclusion_homotopyEquiv 2 h

/-- Controlled trace comparison, with exactly the upper-tail hypotheses
already provided by the frozen I4 geometry input and batch witness. -/
def ControlledTracePushLeaf (R : OriginalRealization U) : Prop :=
  ∀ {m n b h : ℕ} {X : Set (W U)} {N : NeatFrontier U X} {B : Batch R m n b X N}
    (res : BatchResult B), h ≤ b → originalTail R h ⊆ X →
    Bijective (enlargeMap 2 (coreBase_subset_traceBase res))

theorem controlledTracePushLeaf_holds (R : OriginalRealization U) :
    ControlledTracePushLeaf R := by
  intro m n b h X N B res hhb hdeep
  have hd := result_contains_upper_tail res hhb hdeep
  exact tracePush_of_compact_buffer res (compactSide_compact_of_upper_tail R b hd)
    (frontierPush_of_tail R res.tail res.neat b hd)

end Poincare4D.H1.Handle.I4X
