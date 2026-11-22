import H1I2LocalNeat
import H1I2NetPairMaps
import I4CAttachArc

/-!
# Cocore skeleton invariants and interior-stratum side preservation (`I4CSingleCocore`)

Proves unconditionally for any single subtracted handle (`j = 1`):
- `single_stratRetract_cocoreSkeleton`: stratified deformation retraction of `X` onto `Res.tail ∪ (Res.cocore 0).set`.
- `invUpTo_three_cocoreSkeleton_single`: `InvUpTo 3 n X → InvUpTo 3 n (singleCocoreSkeleton Res)` for `O ⊆ band R m b`.
- `single_interior_side_eq` and `single_interior_componentsMeetFrontier`: for `O ⊆ interiorStratum U`,
  `X ∩ V_s` is untouched and `ComponentsMeetFrontier U s` is preserved.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The cocore skeleton of a single-handle subtraction: `Res.tail ∪ (Res.cocore 0).set`. -/
def singleCocoreSkeleton {X : Set (W U)} {N : NeatFrontier U X}
    {S : Fin 1 → HandleSiteR2 X N .subtract} {O : Set (W U)}
    (Res : HandleResultR2 X N .subtract S O) : Set (W U) :=
  Res.tail ∪ (Res.cocore 0).set

private lemma iUnion_fin1_cocore {X : Set (W U)} {N : NeatFrontier U X}
    {S : Fin 1 → HandleSiteR2 X N .subtract} {O : Set (W U)}
    (Res : HandleResultR2 X N .subtract S O) :
    (⋃ i : Fin 1, (Res.cocore i).set) = (Res.cocore 0).set := by
  ext w; constructor
  · rintro ⟨_, ⟨i, rfl⟩, hw⟩; rw [Subsingleton.elim i 0] at hw; exact hw
  · intro hw; exact mem_iUnion.mpr ⟨0, hw⟩

/-- Glue `Res.retract_cocore` to the identity on `Res.tail` to get a stratified retraction of `X`
onto `singleCocoreSkeleton Res`. -/
theorem single_stratRetract_cocoreSkeleton {X : Set (W U)} {N : NeatFrontier U X}
    (hX : IsClosed X) {S : Fin 1 → HandleSiteR2 X N .subtract} {O : Set (W U)}
    (Res : HandleResultR2 X N .subtract S O) :
    StratRetract U X (singleCocoreSkeleton Res) := by
  classical
  let Y := Res.tail
  let T := trace .subtract X Y
  let D := (Res.cocore 0).set
  have hrec := Res.retract_cocore
  rw [iUnion_fin1_cocore Res] at hrec
  obtain ⟨hsub, H, h0, hT, h1, hfix, hbot, htop⟩ := hrec
  have htX : T ⊆ X := sdiff_subset
  have hDX : D ⊆ X := fun _ hx => htX (hsub (Or.inr hx))
  have hYsub : Y ⊆ X := Res.nested
  have hYfr (x : W U) (ht : x ∈ T) (hy : x ∈ Y) : x ∈ frontier Y := by
    rw [Res.closed.frontier_eq]; exact ⟨hy, ht.2⟩
  let E : Set (unitInterval × X) := {p | p.2.val ∈ T}
  let F : Set (unitInterval × X) := {p | p.2.val ∈ Y}
  let lift : C(E, T) :=
    ⟨fun p => ⟨p.val.2.val, p.property⟩,
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
  let g (p : unitInterval × X) := if hp : p ∈ E then H (p.1, lift ⟨p, hp⟩) else p.2.val
  have hgEq (p : E) : g p = H (p.val.1, lift p) := dite_eq_left p.property
  have hgY (p : unitInterval × X) (hp : p ∈ F) : g p = p.2.val := by
    by_cases he : p ∈ E
    · rw [hgEq ⟨p, he⟩]; exact hfix p.1 (lift ⟨p, he⟩) (Or.inl (hYfr p.2.val he hp))
    · exact dite_eq_right he
  have hEF : E ∪ F = univ := eq_univ_iff_forall.mpr fun p =>
    if hy : p.2.val ∈ Y then Or.inr hy else Or.inl ⟨p.2.property, fun hi => hy (interior_subset hi)⟩
  have hE : IsClosed E := (hX.sdiff isOpen_interior).preimage (continuous_subtype_val.comp continuous_snd)
  have hF : IsClosed F := Res.closed.preimage (continuous_subtype_val.comp continuous_snd)
  have hg : Continuous g := by
    apply continuousOn_univ.mp; rw [← hEF]
    apply ContinuousOn.union_of_isClosed _ _ hE hF
    · rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun p : E => g p); simp only [hgEq]
      exact H.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk lift.continuous)
    · exact (continuous_subtype_val.comp continuous_snd).continuousOn.congr hgY
  refine ⟨union_subset hYsub hDX, ⟨g, hg⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; change g (0, x) = x.val
    by_cases he : (0, x) ∈ E
    · rw [hgEq ⟨(0, x), he⟩]; exact h0 (lift ⟨(0, x), he⟩)
    · exact dite_eq_right he
  · intro t x; change g (t, x) ∈ X
    by_cases he : (t, x) ∈ E
    · rw [hgEq ⟨(t, x), he⟩]; exact htX (hT t (lift ⟨(t, x), he⟩))
    · simp only [g, dite_eq_right he]; exact x.property
  · intro x; change g (1, x) ∈ Y ∪ D
    by_cases he : (1, x) ∈ E
    · rw [hgEq ⟨(1, x), he⟩]
      rcases h1 (lift ⟨(1, x), he⟩) with hfr | hd
      · exact Or.inl (Res.closed.frontier_subset hfr)
      · exact Or.inr hd
    · have hy : (1, x) ∈ F := by
        by_contra hn; change x.val ∉ Y at hn; exact he ⟨x.property, fun hi => hn (interior_subset hi)⟩
      rw [hgY _ hy]; exact Or.inl hy
  · intro t x hx; change g (t, x) = x.val
    rcases hx with hy | hd
    · exact hgY _ hy
    · have he : (t, x) ∈ E := hsub (Or.inr hd)
      rw [hgEq ⟨(t, x), he⟩]; exact hfix t (lift ⟨(t, x), he⟩) (Or.inr hd)
  · intro t x hx; change g (t, x) ∈ sideSet U .bottom
    by_cases he : (t, x) ∈ E
    · rw [hgEq ⟨(t, x), he⟩]; exact hbot t (lift ⟨(t, x), he⟩) hx
    · simp only [g, dite_eq_right he]; exact hx
  · intro t x hx; change g (t, x) ∈ sideSet U .top
    by_cases he : (t, x) ∈ E
    · rw [hgEq ⟨(t, x), he⟩]; exact htop t (lift ⟨(t, x), he⟩) hx
    · simp only [g, dite_eq_right he]; exact hx

private lemma relativePi1Zero_of_retract {X C V : Set (W U)} (hCX : C ⊆ X)
    (r : C(X, C)) (hfix : ∀ x : C, r (inc C X hCX x) = x)
    (hside : ∀ x : X, x.val ∈ V → (r x).val ∈ V)
    (h : RelativePi1Zero (X ∩ V) X inter_subset_left) :
    RelativePi1Zero (C ∩ V) C inter_subset_left := by
  let i := inc C X hCX
  let iside := inc (C ∩ V) (X ∩ V) (inter_subset_inter_left V hCX)
  let rs : C((X ∩ V : Set (W U)), (C ∩ V : Set (W U))) :=
    ⟨fun x => ⟨(r ⟨x.val, x.property.1⟩).val, (r ⟨x.val, x.property.1⟩).property,
        hside ⟨x.val, x.property.1⟩ x.property.2⟩,
      (continuous_subtype_val.comp (r.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _⟩
  have hsidfix (x : (C ∩ V : Set (W U))) : rs (iside x) = x :=
    Subtype.ext (congrArg (fun z : C => z.val) (hfix ⟨x.val, x.property.1⟩))
  intro x y γ
  obtain ⟨δ, ⟨H⟩⟩ := h (iside x) (iside y) (γ.map i.continuous)
  refine ⟨⟨⟨fun t => rs (δ t), rs.continuous.comp δ.continuous⟩,
    by change rs (δ 0) = x; rw [δ.source, hsidfix], by change rs (δ 1) = y; rw [δ.target, hsidfix]⟩, ⟨{
    toFun := fun p => r (H p)
    continuous_toFun := r.continuous.comp H.continuous
    map_zero_left := fun t => by change r (H (0, t)) = γ t; rw [H.apply_zero t]; exact hfix (γ t)
    map_one_left := fun t => by change r (H (1, t)) = _; rw [H.apply_one t]; rfl
    prop' := fun t u hu => by change r (H (t, u)) = γ u; rw [H.eq_fst t hu]; exact hfix (γ u) }⟩⟩

private lemma inv1_of_compactly_supported_retract {X C K : Set (W U)} (hX : IsClosed X)
    (hCX : C ⊆ X) (r : C(X, C)) (hfix : ∀ x : C, r (inc C X hCX x) = x)
    (hK : IsCompact K) (houter : ∀ x : X, x.val ∉ K → (r x).val = x.val) (hInv : Inv1 X) : Inv1 C := by
  intro x hcompact
  let y := inc C X hCX x
  have hm := r.continuous.mapsTo_connectedComponent y
  rw [hfix x] at hm
  have hclosed : IsClosed (connectedComponentIn X y.val) := by
    rw [connectedComponentIn_eq_image y.property]
    exact hX.isClosedMap_subtype_val _ isClosed_connectedComponent
  have hsub : connectedComponentIn X y.val ⊆ K ∪ Subtype.val '' connectedComponent x := by
    rw [connectedComponentIn_eq_image y.property]
    rintro _ ⟨z, hz, rfl⟩
    by_cases hk : z.val ∈ K
    · exact Or.inl hk
    · exact Or.inr ⟨r z, hm hz, houter z hk⟩
  have hy := (hK.union (hcompact.image continuous_subtype_val)).of_isClosed_subset hclosed hsub
  rw [connectedComponentIn_eq_image y.property] at hy
  exact hInv y (Subtype.isCompact_iff.mpr hy)

/-- `InvUpTo 3 n` passes from `X` to `singleCocoreSkeleton Res` whenever `O ⊆ band R m b`. -/
theorem invUpTo_three_cocoreSkeleton_single (R : OriginalRealization U) {m n b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} (hX : IsClosed X)
    {S : Fin 1 → HandleSiteR2 X N .subtract} {O : Set (W U)} (hOB : O ⊆ band R m b)
    (Res : HandleResultR2 X N .subtract S O) (hInv : InvUpTo 3 n X) :
    InvUpTo 3 n (singleCocoreSkeleton Res) := by
  let C := singleCocoreSkeleton Res
  obtain ⟨hCX, H, _, _, h1, hfix, hbot, htop⟩ := single_stratRetract_cocoreSkeleton hX Res
  let r : C(X, C) :=
    ⟨fun x => ⟨H (1, x), h1 x⟩,
      (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let i := inc C X hCX
  have hfix' (x : C) : r (i x) = x := Subtype.ext (hfix 1 (i x) x.property)
  have hrside (s : Side) (x : X) (hx : x.val ∈ sideSet U s) : (r x).val ∈ sideSet U s := by
    cases s with | bottom => exact hbot 1 x hx | top => exact htop 1 x hx
  have houter (x : X) (hx : x.val ∉ R.exhaustion b) : (r x).val = x.val := by
    have hxO : x.val ∉ O := fun ho => hx (by rw [R.exhaustion_eq b]; exact (hOB ho).2.le)
    have hY : x.val ∈ Res.tail \ O := by rw [Res.outside]; exact ⟨x.property, hxO⟩
    exact hfix 1 x (Or.inl hY.1)
  have pi0 (s : Side) (hp : EndComponents (sideSet U s) X) : EndComponents (sideSet U s) C :=
    H1I2.endComponents_of_pair_maps r r.continuous i i.continuous (hrside s) (fun _ hx => hx)
      (fun y => by rw [hfix' y])
      (fun y => by
        have ey : (⟨r (i y.val), hrside s (i y.val) y.property⟩ : {w : C | w.val ∈ sideSet U s}) = y :=
          Subtype.ext (hfix' y.val)
        rw [ey]) hp
  have h2 := hInv.2.1 (by decide)
  have h3 := hInv.2.2.1 (by decide)
  exact ⟨fun _ => inv1_of_compactly_supported_retract hX hCX r hfix' (R.exhaustion.isCompact b) houter
      (hInv.1 (by decide)),
    fun _ => ⟨pi0 .bottom h2.1, pi0 .top h2.2⟩,
    fun _ => ⟨relativePi1Zero_of_retract hCX r hfix' (hrside .bottom) h3.1,
      relativePi1Zero_of_retract hCX r hfix' (hrside .top) h3.2⟩,
    fun h => by omega, fun h => by omega⟩

/-- Interior-supported subtraction leaves `X ∩ V_s` unchanged and preserves `frontier X ∩ V_s`. -/
theorem single_interior_side_eq {X : Set (W U)} {N : NeatFrontier U X}
    {S : Fin 1 → HandleSiteR2 X N .subtract} {O : Set (W U)} (hO_int : O ⊆ interiorStratum U)
    (Res : HandleResultR2 X N .subtract S O) (s : Side) :
    Res.tail ∩ sideSet U s = X ∩ sideSet U s ∧ frontier X ∩ sideSet U s ⊆ frontier Res.tail := by
  have hdisj : Disjoint O (sideSet U s) :=
    (disjoint_comm.mp (sideSet_disjoint_interiorStratum s)).mono_left hO_int
  have hside : Res.tail ∩ sideSet U s = X ∩ sideSet U s := by
    apply Subset.antisymm (inter_subset_inter_left _ Res.nested)
    rintro x ⟨hx, hs⟩
    have hxO : x ∈ X \ O := ⟨hx, fun ho => hdisj.le_bot ⟨ho, hs⟩⟩
    rw [← Res.outside] at hxO; exact ⟨hxO.1, hs⟩
  refine ⟨hside, fun x ⟨hfr, hs⟩ => ?_⟩
  have hxY : x ∈ Res.tail := (hside.symm.subset ⟨(neat_isClosed N).frontier_subset hfr, hs⟩).1
  rw [Res.closed.frontier_eq]
  exact ⟨hxY, fun hi => hfr.2 (interior_mono Res.nested hi)⟩

/-- Interior-supported subtraction preserves `ComponentsMeetFrontier`. -/
theorem single_interior_componentsMeetFrontier {X : Set (W U)} {N : NeatFrontier U X}
    {S : Fin 1 → HandleSiteR2 X N .subtract} {O : Set (W U)} (hO_int : O ⊆ interiorStratum U)
    (Res : HandleResultR2 X N .subtract S O) {s : Side}
    (hQ4 : ComponentsMeetFrontier U s X) : ComponentsMeetFrontier U s Res.tail := by
  obtain ⟨hside, hfr⟩ := single_interior_side_eq hO_int Res s
  intro x hx
  rw [hside] at hx ⊢
  obtain ⟨y, hyc, hyfr⟩ := hQ4 x hx
  exact ⟨y, hyc, hfr ⟨hyfr, (connectedComponentIn_subset _ _ hyc).2⟩⟩

end Poincare4D.H1.Handle.I4C
