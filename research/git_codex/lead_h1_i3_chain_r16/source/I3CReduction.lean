import I3CStatements

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3DiskSource H1I2
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- Testing the finite marked paths suffices under the given relative path presentation. -/
theorem relations_of_word {X Y : Set (W U)} (h : X ⊆ Y) (A : Presentation X)
    (hA : MarkedRelations h A) {s : Side} {x y : SidePart s X}
    {γ : Path (intoTail s X x) (intoTail s X y)} (hγ : RelativeWord A.mark s γ) :
    ∃ δ : Path (intoSide s h x) (intoSide s h y),
      (γ.map (inc X Y h).continuous).Homotopic (δ.map (intoTail s Y).continuous) := by
  induction hγ with
  | ofSide δ =>
    refine ⟨δ.map (intoSide _ h).continuous, ?_⟩
    have he : ((δ.map (intoTail _ X).continuous).map (inc X Y h).continuous) =
        (δ.map (intoSide _ h).continuous).map (intoTail _ Y).continuous := by
      apply Path.ext
      funext t
      rfl
    rw [he]
    exact Path.Homotopic.refl _
  | ofMark i => exact hA i
  | hom _ he ih =>
    obtain ⟨δ, hδ⟩ := ih
    exact ⟨δ, (he.map (inc X Y h)).symm.trans hδ⟩
  | @reverse s p q γ _ ih =>
    obtain ⟨δ, hδ⟩ := ih
    refine ⟨δ.symm, ?_⟩
    rw [← Path.map_symm γ (inc X Y h).continuous, ← Path.map_symm δ (intoTail s Y).continuous]
    exact hδ.symm₂
  | @concat s p q r γ δ _ _ ihγ ihδ =>
    obtain ⟨α, hα⟩ := ihγ
    obtain ⟨β, hβ⟩ := ihδ
    refine ⟨α.trans β, ?_⟩
    rw [Path.map_trans γ δ (inc X Y h).continuous, Path.map_trans α β (intoTail s Y).continuous]
    exact hα.hcomp hβ

theorem markedRelations_mono {X Y Z : Set (W U)} (hXY : X ⊆ Y) (hYZ : Y ⊆ Z)
    (A : Presentation X) (hA : MarkedRelations hXY A) :
    MarkedRelations (hXY.trans hYZ) A := by
  intro i
  obtain ⟨δ, hδ⟩ := hA i
  refine ⟨δ.map (intoSide (A.mark i).side hYZ).continuous, ?_⟩
  exact hδ.map (inc Y Z hYZ)

theorem relativePiOne_of_batchPathLift {X Y : Set (W U)} (h : X ⊆ Y)
    (A : Presentation X) (hA : MarkedRelations h A) (hLift : BatchPathLift h) (s : Side) :
    RelativePi1Zero (X := W U) (Y ∩ sideSet U s) Y inter_subset_left := by
  intro p q γ
  obtain ⟨x, y, α, β, δ, hγ⟩ := hLift s p q γ
  obtain ⟨ε, hε⟩ := relations_of_word h A hA (A.spans s x y δ)
  refine ⟨(α.trans ε).trans β, hγ.trans ?_⟩
  rw [Path.map_trans (α.trans ε) β (intoTail s Y).continuous,
    Path.map_trans α ε (intoTail s Y).continuous]
  exact ((Path.Homotopic.refl (α.map (intoTail s Y).continuous)).hcomp hε).hcomp
    (Path.Homotopic.refl (β.map (intoTail s Y).continuous))

theorem invUpTo_three_of_lift {X Y : Set (W U)} (n : ℕ) (h : X ⊆ Y)
    (A : Presentation X) (hA : MarkedRelations h A) (hLift : BatchPathLift h)
    (hInv : InvUpTo 2 n Y) : InvUpTo 3 n Y := by
  refine ⟨fun _ => hInv.1 (by decide), fun _ => hInv.2.1 (by decide), fun _ => ?_,
    fun hh => by omega, fun hh => by omega⟩
  exact ⟨relativePiOne_of_batchPathLift h A hA hLift .bottom,
    relativePiOne_of_batchPathLift h A hA hLift .top⟩

theorem coreUnion_subset_result {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    (S : Fin j → HandleSiteR2 X N .attach) {O : Set (W U)}
    (Res : HandleResultR2 X N .attach S O) : coreUnion S ⊆ Res.tail := by
  rintro w (hw | hw)
  · exact Res.nested hw
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hw
    exact interior_subset (Res.core_done i hi)

theorem terminal_step (hEffect : InteriorTwoBatchEffectLeaf U)
    {B X : Set (W U)} {N : NeatFrontier U X} (hB : IsOpen B)
    (n : ℕ) (hX : InvUpTo 2 n X) (hSites : TerminalSites B X N) :
    stepW i3Allowed B X N (fun Y _ => InvUpTo 3 n Y) := by
  obtain ⟨j, S, hS, hd, hIn, A, hA⟩ := hSites
  refine ⟨.attach, j, S, fun i => (S i).le_two, hd, B, hB, hIn, Subset.rfl, ?_⟩
  intro Res
  obtain ⟨hInv, hLift⟩ := hEffect n X N S B hd hS Res hX
  have hC : X ⊆ coreUnion S := subset_union_left
  have hCY := coreUnion_subset_result S Res
  exact invUpTo_three_of_lift n (hC.trans hCY) A (markedRelations_mono hC hCY A hA) hLift hInv

private theorem append_step {B : Set (W U)} {Q Q' : (Y : Set (W U)) → NeatFrontier U Y → Prop}
    (hQ : ∀ Y NY, Q Y NY → stepW i3Allowed B Y NY Q') :
    ∀ l (X : Set (W U)) (N : NeatFrontier U X),
      iterProg (stepW i3Allowed) l B X N Q →
      iterProg (stepW i3Allowed) (l + 1) B X N Q' := by
  intro l
  induction l with
  | zero => exact hQ
  | succ l ih =>
    intro X N h
    obtain ⟨mode, j, S, ha, hd, O, hopen, hs, hOB, hRes⟩ := h
    exact ⟨mode, j, S, ha, hd, O, hopen, hs, hOB, fun Res => ih Res.tail Res.neat (hRes Res)⟩

theorem originalDisks_in_band (R : OriginalRealization U) (m h : ℕ)
    {X : Set (W U)} (A : Presentation X)
    (hX : X ⊆ {x | R.inputs.level (m + 1) < R.function x}) :
    ∃ b, h ≤ b ∧ OriginalDisks R m b A := by
  obtain ⟨b, hb, δ, Δ, D, hδ, hD, hq, hΔ, hl, hu, _⟩ :=
    finite_original_side_disks_in_band R m h
      (fun i : Fin A.count => (A.mark i).side)
      (fun i => (A.mark i).left.val) (fun i => (A.mark i).right.val)
      (fun i => (A.mark i).path.map (f := (Subtype.val : X → W U)) continuous_subtype_val)
      (fun i => (A.mark i).left.property.2) (fun i => (A.mark i).right.property.2)
      (fun i t => hX ((A.mark i).path t).property)
  exact ⟨b, hb, δ, Δ, D, hδ, hD, hq, hΔ, hl, hu⟩

/-- The routing interface once its analytic disk suppliers have been given. -/
def TerminalRouting (R : OriginalRealization U) : Prop :=
  ∀ (m n h b₀ : ℕ) (_ : 0 < n) (_ : h ≤ b₀)
    (X : Set (W U)) (N : NeatFrontier U X), IsClosed X → InvUpTo 2 n X →
    X ⊆ {x | R.inputs.level (m + 1) < R.function x} →
    {x | R.inputs.level h ≤ R.function x} ⊆ X →
    ∀ A : Presentation X, OriginalDisks R m b₀ A →
      ∃ b, b₀ ≤ b ∧ seqProg (stepW i3Allowed) (H1.band R m b) X N
        (fun Y NY => InvUpTo 2 n Y ∧ TerminalSites (H1.band R m b) Y NY)

theorem i3GeometryW_of_terminalRouting (R : OriginalRealization U)
    (hFinite : FinitePresentationLeaf R) (hRoute : TerminalRouting R)
    (hEffect : InteriorTwoBatchEffectLeaf U) : i3GeometryW R := by
  obtain ⟨d, hd, hFinite⟩ := hFinite
  refine ⟨d, ?_⟩
  intro m n hn X N hX hInv hDeep h hHigh
  obtain ⟨A⟩ := hFinite m n hn X N hX hInv hDeep h hHigh
  have hDeep' : X ⊆ {x | R.inputs.level (m + 1) < R.function x} :=
    fun x hx => ((level_strictMono R).monotone (Nat.add_le_add_left hd m)).trans_lt (hDeep hx)
  obtain ⟨b₀, h₀, hDisks⟩ := originalDisks_in_band R m h A hDeep'
  obtain ⟨b, hb, l, hl⟩ := hRoute m n h b₀ hn h₀ X N hX hInv hDeep' hHigh A hDisks
  have hB : IsOpen (H1.band R m b) :=
    (isOpen_lt continuous_const R.data.smooth.continuous).inter
      (isOpen_lt R.data.smooth.continuous continuous_const)
  exact ⟨b, h₀.trans hb, l + 1, append_step
    (fun Y NY h => terminal_step hEffect hB n h.1 h.2) l X N hl⟩

/-- The exact frozen I3 target from the relative generators, the geometric routing and
the terminal index-two batch effect. The original deformation disks are supplied here. -/
theorem i3GeometryW_of_leaves (R : OriginalRealization U)
    (hFinite : FinitePresentationLeaf R) (hAnnulus : MarkedAnnulusLeaf U)
    (hMarked : MarkedSurfaceLeaf U)
    (hSites : InteriorSiteLeaf U) (hRoute : ExchangeRoutingLeaf R)
    (hEffect : InteriorTwoBatchEffectLeaf U) : i3GeometryW R :=
  i3GeometryW_of_terminalRouting R hFinite (hRoute hAnnulus hMarked hSites) hEffect

end Poincare4D.H1.Handle.I3C
