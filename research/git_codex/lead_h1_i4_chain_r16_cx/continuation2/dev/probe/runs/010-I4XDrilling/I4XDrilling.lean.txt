import I4XDetectedCavity
import H1I2LocalNeat

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

/-- Faithfulness of the actual path-homotopy map on all pairs of endpoints. -/
def ReflectsPathHomotopy {Z : Type} [TopologicalSpace Z] {Y X : Set Z} (hYX : Y ⊆ X) : Prop :=
  ∀ {x y : Y} (p q : Path x y),
    Path.Homotopic (p.map (inc Y X hYX).continuous) (q.map (inc Y X hYX).continuous) →
      Path.Homotopic p q

theorem relativePi1Zero_descend {Z : Type} [TopologicalSpace Z]
    {A Y X : Set Z} (hAY : A ⊆ Y) (hYX : Y ⊆ X)
    (hfaithful : ReflectsPathHomotopy hYX) (hπ : RelativePi1Zero A X (hAY.trans hYX)) :
    RelativePi1Zero A Y hAY := by
  intro x y γ
  obtain ⟨δ, hδ⟩ := hπ x y (γ.map (inc Y X hYX).continuous)
  refine ⟨δ, hfaithful _ _ ?_⟩
  have he : (δ.map (inc A Y hAY).continuous).map (inc Y X hYX).continuous =
      δ.map (inc A X (hAY.trans hYX)).continuous := by
    ext t
    rfl
  rw [he]
  exact hδ

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- Certified topological data of a compact drilling in the interior stratum.
The remaining geometric obligation is to supply these on the actual drilled tail. -/
structure InteriorDrilling (X Y K : Set (W U)) : Prop where
  nested : Y ⊆ X
  outside : Y \ K = X \ K
  compact : IsCompact K
  inside : K ⊆ interior X
  off_sides : K ⊆ interiorStratum U
  reflects_joined : ∀ x y : Y, Joined (inc Y X nested x) (inc Y X nested y) → Joined x y
  reflects_homotopy : ReflectsPathHomotopy nested

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem InteriorDrilling.side_eq {X Y K : Set (W U)} (D : InteriorDrilling X Y K) (s : Side) :
    Y ∩ sideSet U s = X ∩ sideSet U s := by
  apply Subset.antisymm (inter_subset_inter_left _ D.nested)
  rintro x ⟨hx, hs⟩
  have hn : x ∉ K := fun hk => interiorStratum_avoids_side s (D.off_sides hk) hs
  have hx' : x ∈ X \ K := ⟨hx, hn⟩
  rw [← D.outside] at hx'
  exact ⟨hx'.1, hs⟩

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem InteriorDrilling.frontier_le {X Y K : Set (W U)} (D : InteriorDrilling X Y K)
    (hX : IsClosed X) (hY : IsClosed Y) : frontier X ⊆ frontier Y := by
  intro x hx
  have hn : x ∉ K := fun hk => hx.2 (D.inside hk)
  have hm : x ∈ X \ K := ⟨hX.frontier_subset hx, hn⟩
  rw [← D.outside] at hm
  rw [hY.frontier_eq]
  exact ⟨hm.1, fun hy => hx.2 (interior_mono D.nested hy)⟩

private theorem inv1_after_drilling {X Y K : Set (W U)} (D : InteriorDrilling X Y K)
    (N : NeatFrontier U X) (hX : IsClosed X) (h : Inv1 X) : Inv1 Y := by
  have := H1I2.neat_locallyPathConnected N
  intro y hy
  let j := inc Y X D.nested
  let x := j y
  let C : Set (W U) := Subtype.val '' (connectedComponent y : Set Y)
  have hc : IsCompact C := hy.image continuous_subtype_val
  have hclosed : IsClosed (connectedComponentIn X x.val) := by
    rw [connectedComponentIn_eq_image x.property]
    exact hX.isClosedMap_subtype_val _ isClosed_connectedComponent
  have hsub : connectedComponentIn X x.val ⊆ K ∪ C := by
    rw [connectedComponentIn_eq_image x.property]
    rintro _ ⟨z, hz, rfl⟩
    by_cases hk : z.val ∈ K
    · exact Or.inl hk
    right
    have hm : z.val ∈ X \ K := ⟨z.property, hk⟩
    rw [← D.outside] at hm
    let zY : Y := ⟨z.val, hm.1⟩
    have hxy : Joined (j y) (j zY) :=
      (connectedComponent_eq_iff_joined x z).mp (connectedComponent_eq hz)
    have hY := D.reflects_joined y zY hxy
    exact ⟨zY, pathComponent_subset_component y hY, rfl⟩
  have hcx := (D.compact.union hc).of_isClosed_subset hclosed hsub
  rw [connectedComponentIn_eq_image x.property] at hcx
  exact h x (Subtype.isCompact_iff.mpr hcx)

private theorem endComponents_after_drilling {X Y K : Set (W U)} (D : InteriorDrilling X Y K)
    (s : Side) (h : EndComponents (sideSet U s) X) : EndComponents (sideSet U s) Y := by
  let V := sideSet U s
  let XS := {x : X | x.val ∈ V}
  let YS := {x : Y | x.val ∈ V}
  let j := inc Y X D.nested
  let i : YS → XS := fun x => ⟨j x.val, x.property⟩
  let r : XS → YS := fun x =>
    ⟨⟨x.val.val, by
      have hm : x.val.val ∈ X ∩ V := ⟨x.val.property, x.property⟩
      rw [← D.side_eq s] at hm
      exact hm.1⟩, x.property⟩
  have hr : Continuous r :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have hri (x : YS) : r (i x) = x := rfl
  constructor
  · intro y
    obtain ⟨x, hx⟩ := h.1 (j y)
    exact ⟨r x, D.reflects_joined (r x).val y hx⟩
  · intro x y hxy
    have hxy' := h.2 (i x) (i y) (hxy.map j.continuous)
    exact hxy'.map hr

theorem invUpTo_three_after_drilling {X Y K : Set (W U)} {n : ℕ}
    (D : InteriorDrilling X Y K) (N : NeatFrontier U X) (hX : IsClosed X)
    (h : InvUpTo 3 n X) : InvUpTo 3 n Y := by
  have h2 := h.2.1 (by decide)
  have h3 := h.2.2.1 (by decide)
  have pi1 (s : Side) (hs : RelativePi1Zero (X ∩ sideSet U s) X inter_subset_left) :
      RelativePi1Zero (Y ∩ sideSet U s) Y inter_subset_left := by
    apply relativePi1Zero_descend inter_subset_left D.nested D.reflects_homotopy
    have transfer (A : Set (W U)) (he : A = X ∩ sideSet U s) (hAX : A ⊆ X) :
        RelativePi1Zero A X hAX := by subst A; exact hs
    exact transfer _ (D.side_eq s) _
  exact ⟨fun _ => inv1_after_drilling D N hX (h.1 (by decide)),
    fun _ => ⟨endComponents_after_drilling D .bottom h2.1,
      endComponents_after_drilling D .top h2.2⟩,
    fun _ => ⟨pi1 .bottom h3.1, pi1 .top h3.2⟩,
    fun h => by omega, fun h => by omega⟩

theorem tailInput_after_interior_drilling (R : OriginalRealization U) {d m n h : ℕ}
    {X Y K : Set (W U)} (D : InteriorDrilling X Y K) (NX : NeatFrontier U X)
    (NY : NeatFrontier U Y) (ht : TailInput R d m n h X) :
    ∃ h', TailInput R d m n h' Y := by
  have hY := neat_isClosed NY
  have hmeet : ComponentsMeetFrontier U (minusSide n) Y := by
    intro x hx
    rw [D.side_eq (minusSide n)] at hx ⊢
    obtain ⟨q, hq, hf⟩ := ht.meets x hx
    exact ⟨q, hq, D.frontier_le ht.closed hY hf⟩
  obtain ⟨k, hk⟩ := R.exhaustion.exists_superset_of_isCompact D.compact
  refine ⟨max h (k+1), ht.positive, hY,
    invUpTo_three_after_drilling D NX ht.closed ht.invariants, hmeet,
    D.nested.trans ht.above, ?_⟩
  intro x hx
  have hxX : x ∈ X := ht.deep (((level_strictMono R).monotone (le_max_left h (k+1))).trans hx)
  have hxK : x ∉ K := by
    intro hxK
    have hv := hk hxK
    rw [R.exhaustion_eq k] at hv
    exact (not_le_of_gt (((level_strictMono R) (by omega : k < max h (k+1))).trans_le hx)) hv
  have hm : x ∈ X \ K := ⟨hxX, hxK⟩
  rw [← D.outside] at hm
  exact hm.1

theorem admissibleObstructedTail_of_drilling (R : OriginalRealization U) {d m n h : ℕ}
    {X Y K : Set (W U)} (D : InteriorDrilling X Y K) (NX : NeatFrontier U X)
    (NY : NeatFrontier U Y) (ht : TailInput R d m n h X)
    (hc : DetectedClopenFrontier n Y) : AdmissibleObstructedTail R d := by
  obtain ⟨h', hin⟩ := tailInput_after_interior_drilling R D NX NY ht
  exact ⟨m, n, h', Y, NY, hin, hasClopenObstruction_of_detected R NY hin hc⟩

end Poincare4D.H1.Handle.I4X
