import I5XClearContours
import I5XDiskSites

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

/-- Removing a nonempty clopen block removes whole connected components. -/
theorem componentFinite_card_lt_of_clopen_compl_nonempty {A : Type} [TopologicalSpace A]
    [Finite (ConnectedComponents A)] {S : Set A} (hS : IsClopen S) (hz : Sᶜ.Nonempty) :
    Finite (ConnectedComponents S) ∧
      Nat.card (ConnectedComponents S) < Nat.card (ConnectedComponents A) := by
  classical
  let j := (continuous_subtype_val : Continuous (Subtype.val : S → A)).connectedComponentsMap
  have hcomp (s : S) : (Subtype.val : S → A) '' connectedComponent s =
      connectedComponent s.val :=
    (connectedComponentIn_eq_image s.property).symm.trans (hS.connectedComponentIn_eq s.property)
  have hi : Injective j := by
    intro a b he
    obtain ⟨u, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨v, rfl⟩ := ConnectedComponents.surjective_coe b
    have he' : ConnectedComponents.mk u.val = ConnectedComponents.mk v.val := he
    apply ConnectedComponents.coe_eq_coe.mpr
    apply Set.image_injective.mpr Subtype.val_injective
    rw [hcomp, hcomp, ConnectedComponents.coe_eq_coe.mp he']
  have hn : ¬ Surjective j := by
    intro hsur
    obtain ⟨x, hx⟩ := hz
    obtain ⟨a, ha⟩ := hsur (ConnectedComponents.mk x)
    obtain ⟨u, rfl⟩ := ConnectedComponents.surjective_coe a
    have he : ConnectedComponents.mk x = ConnectedComponents.mk u.val := ha.symm
    exact hx (hS.connectedComponent_subset u.property (ConnectedComponents.coe_eq_coe'.mp he))
  let : Finite (ConnectedComponents S) := Finite.of_injective j hi
  let : Fintype (ConnectedComponents S) := Fintype.ofFinite _
  let : Fintype (ConnectedComponents A) := Fintype.ofFinite _
  refine ⟨inferInstance, ?_⟩
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_lt_of_injective_not_surjective j hi hn

theorem componentCard_lt_of_clopen_compl_nonempty {A : Type} [TopologicalSpace A]
    [Finite (ConnectedComponents A)] {S : Set A} (hS : IsClopen S) (hz : Sᶜ.Nonempty) :
    Nat.card (ConnectedComponents S) < Nat.card (ConnectedComponents A) :=
  (componentFinite_card_lt_of_clopen_compl_nonempty hS hz).2

private def componentEquiv {A C : Type} [TopologicalSpace A] [TopologicalSpace C]
    (e : A ≃ₜ C) : ConnectedComponents A ≃ ConnectedComponents C where
  toFun := e.continuous.connectedComponentsMap
  invFun := e.symm.continuous.connectedComponentsMap
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    simp
  right_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    simp

private def sdiffSubtypeHomeomorph {A : Type} [TopologicalSpace A] (S D : Set A) :
    (S \ D : Set A) ≃ₜ {x : S | x.val ∉ D} where
  toFun x := ⟨⟨x.val, x.property.1⟩, x.property.2⟩
  invFun x := ⟨x.val.val, x.val.property, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Choose a support whose closure misses a compact set of protected disk pieces. -/
theorem exists_tradeMove_avoiding_compact {B X : Set (W U)} (hB : IsOpen B)
    {N : NeatFrontier U X} {mode : Mode} (C : InteriorTwoCore X N mode)
    (hCB : C.site.disk ⊆ B) {K : Set (W U)} (hK : IsCompact K)
    (hd : Disjoint C.site.disk K) :
    ∃ M : TradeMove B X N mode, M.core = C ∧ Disjoint (closure M.support) K := by
  have hc : IsCompact C.site.disk := (isCompact_closedBall (0 : Disk 2) 1).image C.smooth.continuous
  obtain ⟨O, V, hO, hV, hCO, hKV, hOV⟩ := SeparatedNhds.of_isCompact_isCompact hc hK hd
  let S := (B ∩ interiorStratum U) ∩ O
  have hs : IsOpen S := (hB.inter isOpen_interiorStratum).inter hO
  let M : TradeMove B X N mode :=
    ⟨C, S, hs, fun _ hw => ⟨⟨hCB hw, C.in_stratum hw⟩, hCO hw⟩, inter_subset_left⟩
  refine ⟨M, rfl, disjoint_left.mpr ?_⟩
  intro w hw hk
  have he : closure S ⊆ Vᶜ :=
    closure_minimal (fun _ hy hv => disjoint_left.mp hOV hy.2 hv) hV.isClosed_compl
  exact he hw (hKV hk)

/-- The geometric clearing equation decreases the actual contour count
whenever it removes a nonempty union of components. -/
theorem TradeMove.innerLevel_finite_card_lt_of_cleared_region {B X : Set (W U)}
    {N : NeatFrontier U X} {mode : Mode} (M : TradeMove B X N mode) (Res : M.Result)
    (f : Disk 2 → W U) (D : Set (Disk 2))
    [Finite (ConnectedComponents (innerLevel N f))]
    (hclear : f '' (ball 0 1 ∩ D) ⊆ M.core.site.disk ∪ protectedSide mode X)
    (hkeep : ∀ z ∈ ball (0 : Disk 2) 1, z ∉ D → f z ∉ closure M.support)
    (hclopen : IsClopen {x : innerLevel N f | x.val ∉ D})
    (hremoved : (innerLevel N f ∩ D).Nonempty) :
    Finite (ConnectedComponents (innerLevel Res.neat f)) ∧
      Nat.card (ConnectedComponents (innerLevel Res.neat f)) <
        Nat.card (ConnectedComponents (innerLevel N f)) := by
  have he := M.innerLevel_eq_sdiff_of_cleared_region Res f D hclear hkeep
  have hnonempty : ({x : innerLevel N f | x.val ∉ D}ᶜ : Set (innerLevel N f)).Nonempty := by
    obtain ⟨z, hz, hd⟩ := hremoved
    exact ⟨⟨z, hz⟩, fun hn => hn hd⟩
  obtain ⟨hF, hlt⟩ := componentFinite_card_lt_of_clopen_compl_nonempty hclopen hnonempty
  rw [he]
  let equiv := componentEquiv (sdiffSubtypeHomeomorph (innerLevel N f) D)
  let : Finite (ConnectedComponents {x : innerLevel N f | x.val ∉ D}) := hF
  exact ⟨Finite.of_injective equiv equiv.injective, (Nat.card_congr equiv).trans_lt hlt⟩

/-- The contour count itself is strictly smaller. -/
theorem TradeMove.innerLevel_card_lt_of_cleared_region {B X : Set (W U)}
    {N : NeatFrontier U X} {mode : Mode} (M : TradeMove B X N mode) (Res : M.Result)
    (f : Disk 2 → W U) (D : Set (Disk 2))
    [Finite (ConnectedComponents (innerLevel N f))]
    (hclear : f '' (ball 0 1 ∩ D) ⊆ M.core.site.disk ∪ protectedSide mode X)
    (hkeep : ∀ z ∈ ball (0 : Disk 2) 1, z ∉ D → f z ∉ closure M.support)
    (hclopen : IsClopen {x : innerLevel N f | x.val ∉ D})
    (hremoved : (innerLevel N f ∩ D).Nonempty) :
    Nat.card (ConnectedComponents (innerLevel Res.neat f)) <
      Nat.card (ConnectedComponents (innerLevel N f)) :=
  (M.innerLevel_finite_card_lt_of_cleared_region Res f D hclear hkeep hclopen hremoved).2

/-- A parametrized region whose image is already covered by the core and
the protected side can be cleared with one support, uniformly over results. -/
theorem exists_tradeMove_clearing_isolated_region {B X : Set (W U)} (hB : IsOpen B)
    {N : NeatFrontier U X} {mode : Mode} (C : InteriorTwoCore X N mode)
    (hCB : C.site.disk ⊆ B) (f : Disk 2 → W U) (hf : Continuous f)
    (D : Set (Disk 2)) (hD : IsOpen D) {K : Set (W U)} (hK : IsCompact K)
    (hdisj : Disjoint C.site.disk (K ∪ f '' (closedBall 0 1 \ D)))
    (hclear : f '' (ball 0 1 ∩ D) ⊆ C.site.disk ∪ protectedSide mode X) :
    ∃ M : TradeMove B X N mode, M.core = C ∧ Disjoint (closure M.support) K ∧
      ∀ Res : M.Result, innerLevel Res.neat f = innerLevel N f \ D := by
  have hrem : IsCompact (f '' (closedBall 0 1 \ D)) :=
    ((isCompact_closedBall (0 : Disk 2) 1).diff hD).image hf
  obtain ⟨M, hM, hd⟩ := exists_tradeMove_avoiding_compact hB C hCB (hK.union hrem) hdisj
  refine ⟨M, hM, hd.mono_right subset_union_left, fun Res => ?_⟩
  apply M.innerLevel_eq_sdiff_of_cleared_region Res f D
  · rwa [hM]
  · intro z hz hn
    intro hO
    exact disjoint_left.mp hd hO (Or.inr (mem_image_of_mem f ⟨ball_subset_closedBall hz, hn⟩))

end Poincare4D.H1.Handle.I5X
