import I4XSkeleton
import H1I2NetPairMaps

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem relativePi1Zero_of_retract {X C V : Set (W U)} (hCX : C ⊆ X)
    (r : C(X, C)) (hfix : ∀ x : C, r (inc C X hCX x) = x)
    (hside : ∀ x : X, x.val ∈ V → (r x).val ∈ V)
    (h : RelativePi1Zero (X ∩ V) X inter_subset_left) :
    RelativePi1Zero (C ∩ V) C inter_subset_left := by
  let i := inc C X hCX
  let iside := inc (C ∩ V) (X ∩ V) (inter_subset_inter_left V hCX)
  let rs : C((X ∩ V : Set (W U)), (C ∩ V : Set (W U))) :=
    ⟨fun x => ⟨(r ⟨x.val, x.property.1⟩).val,
        (r ⟨x.val, x.property.1⟩).property, hside ⟨x.val, x.property.1⟩ x.property.2⟩,
      (continuous_subtype_val.comp (r.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _⟩
  have hsidfix (x : (C ∩ V : Set (W U))) : rs (iside x) = x := by
    apply Subtype.ext
    exact congrArg (fun z : C => z.val) (hfix ⟨x.val, x.property.1⟩)
  intro x y γ
  let γ' : Path (inc (X ∩ V) X inter_subset_left (iside x))
      (inc (X ∩ V) X inter_subset_left (iside y)) :=
    γ.map i.continuous
  obtain ⟨δ, ⟨H⟩⟩ := h (iside x) (iside y) γ'
  let δ' : Path x y :=
    { toFun := fun t => rs (δ t)
      continuous_toFun := rs.continuous.comp δ.continuous
      source' := by rw [δ.source, hsidfix]
      target' := by rw [δ.target, hsidfix] }
  refine ⟨δ', ⟨?_⟩⟩
  refine
    { toFun := fun p => r (H p)
      continuous_toFun := r.continuous.comp H.continuous
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }
  · intro t
    change r (H (0, t)) = γ t
    have hH : H (0, t) = γ' t := H.apply_zero t
    rw [hH]
    exact hfix (γ t)
  · intro t
    change r (H (1, t)) = inc (C ∩ V) C inter_subset_left (δ' t)
    have hH : H (1, t) = inc (X ∩ V) X inter_subset_left (δ t) := H.apply_one t
    rw [hH]
    rfl
  · intro t u hu
    change r (H (t, u)) = γ u
    have hH : H (t, u) = γ' u := H.eq_fst t hu
    rw [hH]
    exact hfix (γ u)

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem inv1_of_compactly_supported_retract {X C K : Set (W U)} (hX : IsClosed X)
    (hCX : C ⊆ X) (r : C(X, C)) (hfix : ∀ x : C, r (inc C X hCX x) = x)
    (hK : IsCompact K) (houter : ∀ x : X, x.val ∉ K → (r x).val = x.val)
    (hInv : Inv1 X) : Inv1 C := by
  intro x hcompact
  let y := inc C X hCX x
  have hr : r y = x := hfix x
  have hm := r.continuous.mapsTo_connectedComponent y
  rw [hr] at hm
  have hc : IsCompact (Subtype.val '' (connectedComponent x : Set C)) :=
    hcompact.image continuous_subtype_val
  have hclosed : IsClosed (connectedComponentIn X y.val) := by
    rw [connectedComponentIn_eq_image y.property]
    exact hX.isClosedMap_subtype_val _ isClosed_connectedComponent
  have hsub : connectedComponentIn X y.val ⊆ K ∪ Subtype.val '' connectedComponent x := by
    rw [connectedComponentIn_eq_image y.property]
    rintro _ ⟨z, hz, rfl⟩
    by_cases hk : z.val ∈ K
    · exact Or.inl hk
    · exact Or.inr ⟨r z, hm hz, houter z hk⟩
  have hy := (hK.union hc).of_isClosed_subset hclosed hsub
  rw [connectedComponentIn_eq_image y.property] at hy
  exact hInv y (Subtype.isCompact_iff.mpr hy)

theorem invUpTo_three_cocoreSkeleton {R : OriginalRealization U} {m n b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} {B : Batch R m n b X N} (res : BatchResult B)
    (hX : IsClosed X) (h : InvUpTo 3 n X) : InvUpTo 3 n (cocoreSkeleton res) := by
  let C := cocoreSkeleton res
  obtain ⟨hCX, H, _, _, h1, hfix, hbot, htop⟩ := result_stratRetract_cocoreSkeleton res hX
  let r : C(X, C) :=
    ⟨fun x => ⟨H (1, x), h1 x⟩,
      (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let i := inc C X hCX
  have hfix' (x : C) : r (i x) = x := Subtype.ext (hfix 1 (i x) x.property)
  have hrside (s : Side) (x : X) (hx : x.val ∈ sideSet U s) : (r x).val ∈ sideSet U s := by
    cases s with
    | bottom => exact hbot 1 x hx
    | top => exact htop 1 x hx
  have houter (x : X) (hx : x.val ∉ R.exhaustion b) : (r x).val = x.val := by
    have hxO : x.val ∉ B.support := by
      intro ho
      apply hx
      rw [R.exhaustion_eq b]
      exact (B.support_in_band ho).2.le
    have hY : x.val ∈ res.tail \ B.support := by rw [res.outside]; exact ⟨x.property, hxO⟩
    exact hfix 1 x (Or.inl hY.1)
  have pi0 (s : Side) (hp : EndComponents (sideSet U s) X) :
      EndComponents (sideSet U s) C := by
    apply H1I2.endComponents_of_pair_maps r r.continuous i i.continuous
      (hrside s) (fun _ hx => hx) _ _ hp
    · intro y
      rw [hfix' y]
    · intro y
      have ey : (⟨r (i y.val), hrside s (i y.val) y.property⟩ :
          {w : C | w.val ∈ sideSet U s}) = y := Subtype.ext (hfix' y.val)
      rw [ey]
  have hInv2 := h.2.1 (by decide)
  have hInv3 := h.2.2.1 (by decide)
  exact ⟨fun _ => inv1_of_compactly_supported_retract hX hCX r hfix'
      (R.exhaustion.isCompact b) houter (h.1 (by decide)),
    fun _ => ⟨pi0 .bottom hInv2.1, pi0 .top hInv2.2⟩,
    fun _ => ⟨relativePi1Zero_of_retract hCX r hfix' (hrside .bottom) hInv3.1,
      relativePi1Zero_of_retract hCX r hfix' (hrside .top) hInv3.2⟩,
    fun h => by omega, fun h => by omega⟩

/-- The remaining invariant comparison concerns removing the actual cocore union
from its skeleton. No disjointness of those cocores is built into BatchResult. -/
def CocoreRemovalPreserveLeaf (R : OriginalRealization U) : Prop :=
  ∀ {m n b : ℕ} {X : Set (W U)} {N : NeatFrontier U X} {B : Batch R m n b X N}
    (res : BatchResult B), IsClosed X →
    InvUpTo 3 n (cocoreSkeleton res) → InvUpTo 3 n res.tail

theorem preserveLeaf_of_cocore_removal (R : OriginalRealization U)
    (h : CocoreRemovalPreserveLeaf R) : PreserveLeaf R := by
  intro m n b X N B res hX hInv
  exact h res hX (invUpTo_three_cocoreSkeleton res hX hInv)

end Poincare4D.H1.Handle.I4X
