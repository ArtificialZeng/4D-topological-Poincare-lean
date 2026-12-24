import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Q_ThinSimultaneousSourcePush4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushDownAndTube4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Simultaneous sheet-local transfers from paths in prescribed open rooms.
The paths may cross the source annuli. General position in four dimensions
removes crossings with their two-dimensional core traces before thinning. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

private theorem slideSupport {U Z : Set M} (hU : IsOpen U) (hZ : IsClosed Z) (hT : IsSmooth2DTrace Z)
    {p q : M} (hp : p ∉ Z) (hq : q ∉ Z) (hpath : JoinedIn U p q) :
    ∃ (S : Set M) (Φ : SmoothDiffeo4D M), IsClosed S ∧ S ⊆ U \ Z ∧ (∀ x ∉ S, Φ x = x) ∧ Φ p = q := by
  by_cases he : p = q
  · exact ⟨∅, SmoothDiffeo4D.refl M, isClosed_empty, empty_subset _, fun _ _ => rfl, he⟩
  obtain ⟨γ,hγ⟩ := hpath
  obtain ⟨g,hsm,h₀,h₁,hgz,_,_⟩ := exists_smooth_embedded_arc_avoiding_2d_trace_4d hU hZ hT he hp hq γ hγ
  let β : Path p q := ⟨⟨fun t => g t, hsm.continuousOn.comp_continuous continuous_subtype_val
    (fun t => ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)⟩,h₀,h₁⟩
  have hβ : range β ⊆ U \ Z := by
    rintro _ ⟨t,rfl⟩
    exact hgz t ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  obtain ⟨δ,hd,hsub⟩ := (isCompact_range β.continuous).exists_cthickening_subset_open (hU.sdiff hZ) hβ
  let S := cthickening δ (range β)
  let V := thickening δ (range β)
  have hv : V ⊆ S := thickening_subset_cthickening _ _
  obtain ⟨Φ,W,_,hW,hΦ,hm⟩ := exists_guidingArcPushDiffeo (U := V) (K := (∅ : Set M)) (Z := ∅)
    isOpen_thickening isClosed_empty isSmooth2DTrace_empty (by simp) he (notMem_empty _) (notMem_empty _) β
    (fun t => self_subset_thickening hd _ ⟨t,rfl⟩)
  exact ⟨S,Φ,isClosed_cthickening,hsub,fun x hx => hΦ x (fun hw => hx (hv (hW hw).1)),hm⟩

theorem cdxAstraV3B_simultaneous_guided_transfers
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) {n : ℕ}
    (x : Fin n → ClosedD2) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hInt : ∀ i, ball (x i).1 (2 * a i) ⊆ OpenD2)
    (hSep : Pairwise fun i j => Disjoint (ball (x i).1 (2 * a i)) (ball (x j).1 (2 * a j)))
    (U : Fin n → Set M) (e : Fin n → M) (hU : ∀ i, IsOpen (U i))
    (hClean : ∀ i, Disjoint (U i) (K ∪ range b.map))
    (hPath : ∀ i, JoinedIn (U i) (C.disc.core (x i)) (e i))
    (hEnds : ∀ i (v : ClosedD2), a i / 2 ≤ ‖v.1 - (x i).1‖ → ‖v.1 - (x i).1‖ ≤ a i →
      C.disc.core v ≠ C.disc.core (x i) ∧ C.disc.core v ≠ e i) :
    ∃ D : SmoothCap4D b, (∀ i, D.disc.core (x i) = e i) ∧
      (∀ v : ClosedD2, (∀ i, a i ≤ ‖v.1 - (x i).1‖) → D.disc.core v = C.disc.core v) ∧
      (∀ p : StandardHandle, (∀ i, 2 * a i ≤ ‖(p.1 : Euc 2) - (x i).1‖) → D.disc.framing p = C.disc.framing p) ∧
      range D.disc.framing ⊆ range C.disc.framing ∪ ⋃ i, U i := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let A (i : Fin n) := {v : ClosedD2 | a i / 2 ≤ ‖v.1 - (x i).1‖ ∧ ‖v.1 - (x i).1‖ ≤ a i}
  let Z (i : Fin n) := C.disc.core '' A i
  have hZ (i : Fin n) : IsClosed (Z i) :=
    (((isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)).inter
      (isClosed_le ((continuous_subtype_val.sub continuous_const).norm) continuous_const)).isCompact.image
      C.disc.core.continuous).isClosed
  have ht (i : Fin n) : IsSmooth2DTrace (Z i) := isSmooth2DTrace_mono (image_subset_range _ _) C.disc.isSmooth2DTrace_core
  have hs (i : Fin n) := slideSupport (hU i) (hZ i) (ht i)
    (show C.disc.core (x i) ∉ Z i from by rintro ⟨v,h,hv⟩; exact (hEnds i v h.1 h.2).1 hv)
    (show e i ∉ Z i from by rintro ⟨v,h,hv⟩; exact (hEnds i v h.1 h.2).2 hv) (hPath i)
  choose S Φ hcl hsu hfix hmove using hs
  obtain ⟨D,hDi,hDo,hDf,hDsub⟩ := cdxAstraV3B_source_push_of_core_annuli C (fun i => (x i).1) a ha hInt hSep
    S Φ hcl (fun i => (hClean i).mono_left (fun _ h => (hsu i h).1)) hfix
    (fun i v hv₁ hv₂ hm => (hsu i hm).2 ⟨v,⟨hv₁,hv₂⟩,rfl⟩)
  exact ⟨D, fun i => (hDi i _ (by simpa using ha i)).trans (hmove i), hDo,hDf,
    hDsub.trans (union_subset_union_right _ (iUnion_mono fun i _ h => (hsu i h).1))⟩

/-- A small punctured source neighborhood misses both prescribed endpoint
images. This holds even if the same cap has another sheet through the center. -/
private theorem source_neighborhood_avoids_endpoints
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (x : ClosedD2) (e : M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : ClosedD2, 0 < ‖v.1 - x.1‖ → ‖v.1 - x.1‖ < δ →
      C.disc.core v ≠ C.disc.core x ∧ C.disc.core v ≠ e := by
  let zero : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨V, hV, hinj⟩ := C.disc.locally_injective (x, zero)
  have hSec : Continuous (fun v : ClosedD2 => (v, zero)) :=
    continuous_id.prodMk continuous_const
  have hNear := hSec.continuousAt.preimage_mem_nhds hV
  have hEnd : {v : ClosedD2 | C.disc.core x = e ∨ C.disc.core v ≠ e} ∈ 𝓝 x := by
    by_cases h : C.disc.core x = e
    · simp [h]
    · have hopen : IsOpen {v : ClosedD2 | C.disc.core v ≠ e} :=
        (isClosed_eq C.disc.core.continuous continuous_const).isOpen_compl
      exact Filter.mem_of_superset (hopen.mem_nhds h) (fun _ hv => Or.inr hv)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hNear hEnd)
  refine ⟨δ, hδ, ?_⟩
  intro v hd hv
  have hm := hsub (show v ∈ ball x δ from Metric.mem_ball.mpr (by simpa only [Subtype.dist_eq, dist_eq_norm] using hv))
  have hne : C.disc.core v ≠ C.disc.core x := by
    intro he
    have hpair : (v, zero) = (x, zero) := hinj hm.1 (mem_of_mem_nhds hV) he
    have hvx : v = x := congrArg Prod.fst hpair
    subst v
    simp at hd
  exact ⟨hne, hm.2.elim (fun he => he ▸ hne) id⟩

/-- Move a finite set of marked parameters independently to prescribed tips
in clear open rooms. The source annuli and their endpoint clearance are
obtained by shrinking the given disjoint parameter disks. -/
theorem cdxAstraV3B_guided_transfers_in_source_disks
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) {n : ℕ}
    (x : Fin n → ClosedD2) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hInt : ∀ i, ball (x i).1 (2 * a i) ⊆ OpenD2)
    (hSep : Pairwise fun i j => Disjoint (ball (x i).1 (2 * a i)) (ball (x j).1 (2 * a j)))
    (U : Fin n → Set M) (e : Fin n → M) (hU : ∀ i, IsOpen (U i))
    (hClean : ∀ i, Disjoint (U i) (K ∪ range b.map))
    (hPath : ∀ i, JoinedIn (U i) (C.disc.core (x i)) (e i)) :
    ∃ D : SmoothCap4D b, (∀ i, D.disc.core (x i) = e i) ∧
      (∀ v : ClosedD2, (∀ i, a i ≤ ‖v.1 - (x i).1‖) → D.disc.core v = C.disc.core v) ∧
      (∀ p : StandardHandle, (∀ i, 2 * a i ≤ ‖(p.1 : Euc 2) - (x i).1‖) → D.disc.framing p = C.disc.framing p) ∧
      range D.disc.framing ⊆ range C.disc.framing ∪ ⋃ i, U i := by
  choose δ hδ hAvoid using fun i => source_neighborhood_avoids_endpoints C (x i) (e i)
  let d (i : Fin n) := min (a i) (δ i / 2)
  have hd i : 0 < d i := lt_min (ha i) (half_pos (hδ i))
  have hda i : d i ≤ a i := min_le_left _ _
  have hsmall i : d i < δ i := (min_le_right _ _).trans_lt (half_lt_self (hδ i))
  have hrad i : 2 * d i ≤ 2 * a i := by linarith [hda i]
  obtain ⟨D, hMove, hCore, hFrame, hRange⟩ := cdxAstraV3B_simultaneous_guided_transfers
    C x d hd (fun i => (ball_subset_ball (hrad i)).trans (hInt i))
    (fun i j hij => (hSep hij).mono (ball_subset_ball (hrad i)) (ball_subset_ball (hrad j)))
    U e hU hClean hPath (fun i v hlo hhi => hAvoid i v ((half_pos (hd i)).trans_le hlo)
      (hhi.trans_lt (hsmall i)))
  exact ⟨D, hMove, fun v hv => hCore v (fun i => (hda i).trans (hv i)),
    fun p hp => hFrame p (fun i => (hrad i).trans (hp i)), hRange⟩

#print axioms cdxAstraV3B_guided_transfers_in_source_disks
#print axioms cdxAstraV3B_simultaneous_guided_transfers
end Poincare4DModern.Core
