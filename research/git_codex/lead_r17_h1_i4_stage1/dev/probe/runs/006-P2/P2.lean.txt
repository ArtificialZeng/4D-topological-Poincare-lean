import I4DBandRelPi1
import I4CTunnelStage1

/-! Band-picking helper for Stage 1 + 1.5 (`I4DStage15Pick`). -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff unitInterval Classical

namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Picks `b₁ ≥ h` capturing `frontier X`, frontier joins in `X`, and `frontierSide` joins in `X ∩ V_s`. -/
theorem stage15_pick_band (R : OriginalRealization U) (m n : ℕ) {X : Set (W U)}
    (N : NeatFrontier U X) (hX : IsClosed X) (hInv : InvUpTo 3 n X)
    (habove : X ⊆ {x | R.inputs.level m < R.function x})
    (h : ℕ) (hdeep : {x | R.inputs.level h ≤ R.function x} ⊆ X) :
    let s := minusSide n
    ∃ b₁, h ≤ b₁ ∧ frontier X ⊆ band R m b₁ ∧
      (∀ a b : frontier X, JoinedIn (X ∩ band R m b₁) a.val b.val) ∧
      (∀ a b : frontierSide s X, JoinedIn (X ∩ sideSet U s ∩ band R m b₁) a.val b.val) := by
  intro s
  have hKX : IsCompact (frontier X) :=
    (isCompact_compactCompl_of_deep R hdeep).of_isClosed_subset isClosed_frontier
      (by rw [frontier_eq_closure_inter_closure]; exact inter_subset_right)
  have hjoin_all : ∀ x y : X, Joined x y := H1I2.neat_all_joined R N (hInv.1 (by decide)) h hdeep
  have hEndX : EndComponents (sideSet U s) X := by
    dsimp only [s]
    cases minusSide n
    · exact (hInv.2.1 (by decide)).1
    · exact (hInv.2.1 (by decide)).2
  have hK_fr : ∃ K1 : Set (W U), IsCompact K1 ∧ frontier X ⊆ K1 ∧ K1 ⊆ X ∧
      ∀ a b : frontier X, JoinedIn (X ∩ K1) a.val b.val := by
    by_cases hne : (frontier X).Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have : Finite (ConnectedComponents (frontier X)) := frontier_finite_components N hKX
      let : Fintype (ConnectedComponents (frontier X)) := Fintype.ofFinite _
      let rep (c : ConnectedComponents (frontier X)) : frontier X := (cc_exists_mk c).choose
      have hrep (c) : ConnectedComponents.mk (rep c) = c := (cc_exists_mk c).choose_spec
      have hpath (c) : ∃ γ : Path x0 (rep c).val, range γ ⊆ X := by
        obtain ⟨γ⟩ := hjoin_all ⟨x0, hX.frontier_subset hx0⟩ ⟨(rep c).val, hX.frontier_subset (rep c).property⟩
        exact ⟨γ.map continuous_subtype_val, by rintro _ ⟨t, rfl⟩; exact (γ t).property⟩
      choose γ hγX using hpath
      let K1 : Set (W U) := frontier X ∪ ⋃ c, range (γ c)
      let : LocallyPathConnectedSpace (frontier X) := frontier_locallyPathConnected N
      refine ⟨K1, hKX.union (isCompact_iUnion fun c => isCompact_range (γ c).continuous), subset_union_left,
        union_subset hX.frontier_subset (iUnion_subset fun c => hγX c), fun a b => ?_⟩
      have hto (u : frontier X) : JoinedIn (X ∩ K1) u.val (rep (ConnectedComponents.mk u)).val := by
        obtain ⟨p⟩ := (connectedComponent_eq_iff_joined u _).mp (ConnectedComponents.coe_eq_coe.mp (hrep _).symm)
        exact ⟨p.map continuous_subtype_val, fun t => ⟨hX.frontier_subset (p t).property, Or.inl (p t).property⟩⟩
      have hxr (c) : JoinedIn (X ∩ K1) x0 (rep c).val :=
        ⟨γ c, fun t => ⟨hγX c (mem_range_self t), Or.inr (mem_iUnion.mpr ⟨c, mem_range_self t⟩)⟩⟩
      exact (hto a).trans ((hxr _).symm.trans ((hxr _).trans (hto b).symm))
    · exact ⟨∅, isCompact_empty, fun w hw => False.elim (hne ⟨w, hw⟩), empty_subset _, fun a => False.elim (hne ⟨a.val, a.property⟩)⟩
  have hK_side : ∃ K2 : Set (W U), IsCompact K2 ∧ frontierSide s X ⊆ K2 ∧ K2 ⊆ X ∩ sideSet U s ∧
      ∀ a b : frontierSide s X, JoinedIn (X ∩ sideSet U s ∩ K2) a.val b.val := by
    by_cases hne : (frontierSide s X).Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have : Finite (ConnectedComponents (frontierSide s X)) := frontierSide_finite_components N s hKX
      let : Fintype (ConnectedComponents (frontierSide s X)) := Fintype.ofFinite _
      let rep (c : ConnectedComponents (frontierSide s X)) : frontierSide s X := (cc_exists_mk c).choose
      have hrep (c) : ConnectedComponents.mk (rep c) = c := (cc_exists_mk c).choose_spec
      have hpath (c) : ∃ γ : Path x0 (rep c).val, range γ ⊆ X ∩ sideSet U s := by
        obtain ⟨γ⟩ := hEndX.2 ⟨⟨x0, hX.frontier_subset hx0.1⟩, hx0.2⟩
          ⟨⟨(rep c).val, hX.frontier_subset (rep c).property.1⟩, (rep c).property.2⟩
          (hjoin_all ⟨x0, hX.frontier_subset hx0.1⟩ ⟨(rep c).val, hX.frontier_subset (rep c).property.1⟩)
        exact ⟨γ.map (continuous_subtype_val.comp continuous_subtype_val), by rintro _ ⟨t, rfl⟩; exact ⟨(γ t).val.property, (γ t).property⟩⟩
      choose γ hγS using hpath
      let K2 : Set (W U) := frontierSide s X ∪ ⋃ c, range (γ c)
      let : LocallyPathConnectedSpace (frontierSide s X) := frontierSide_locallyPathConnected N s
      refine ⟨K2, (hKX.inter_right (isClosed_sideSet_uncond s)).union (isCompact_iUnion fun c => isCompact_range (γ c).continuous),
        subset_union_left, union_subset (fun w hw => ⟨hX.frontier_subset hw.1, hw.2⟩) (iUnion_subset fun c => hγS c), fun a b => ?_⟩
      have hto (u : frontierSide s X) : JoinedIn (X ∩ sideSet U s ∩ K2) u.val (rep (ConnectedComponents.mk u)).val := by
        obtain ⟨p⟩ := (connectedComponent_eq_iff_joined u _).mp (ConnectedComponents.coe_eq_coe.mp (hrep _).symm)
        exact ⟨p.map continuous_subtype_val, fun t => ⟨⟨hX.frontier_subset (p t).property.1, (p t).property.2⟩, Or.inl (p t).property⟩⟩
      have hxr (c) : JoinedIn (X ∩ sideSet U s ∩ K2) x0 (rep c).val :=
        ⟨γ c, fun t => ⟨hγS c (mem_range_self t), Or.inr (mem_iUnion.mpr ⟨c, mem_range_self t⟩)⟩⟩
      exact (hto a).trans ((hxr _).symm.trans ((hxr _).trans (hto b).symm))
    · exact ⟨∅, isCompact_empty, fun w hw => False.elim (hne ⟨w, hw⟩), empty_subset _, fun a => False.elim (hne ⟨a.val, a.property⟩)⟩
  obtain ⟨K1, hK1, hfr1, hK1X, hJ1⟩ := hK_fr
  obtain ⟨K2, hK2, _, hK2S, hJ2⟩ := hK_side
  obtain ⟨b₁, hb₁, hlt⟩ := exists_level_gt_on_compact R (hK1.union hK2) h
  have hK1B : K1 ⊆ band R m b₁ := fun w hw => ⟨habove (hK1X hw), hlt w (Or.inl hw)⟩
  have hK2B : K2 ⊆ band R m b₁ := fun w hw => ⟨habove (hK2S hw).1, hlt w (Or.inr hw)⟩
  exact ⟨b₁, hb₁, hfr1.trans hK1B, fun a b => (hJ1 a b).mono (inter_subset_inter_right _ hK1B),
    fun a b => (hJ2 a b).mono (inter_subset_inter_right _ hK2B)⟩

end Poincare4D.H1.Handle.I4C
