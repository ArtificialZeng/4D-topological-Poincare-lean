import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Q_ThinSimultaneousSourcePush4D
import Poincare4DModern.Core.BKKPR17_18PushDownAndTube4D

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

#print axioms cdxAstraV3B_simultaneous_guided_transfers
end Poincare4DModern.Core
