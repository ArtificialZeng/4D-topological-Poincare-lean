import NativeWhitneyMiddleEdgeRoomsLiteral

noncomputable section
set_option autoImplicit false
open Set Metric Topology Function
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyMiddleEdgeRooms
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualImmersionSelfPairs (doublePointImages selfPairs)

private theorem middle_label_ne_endpoints {A ι : Type}
    (c : ℝ → A) (foot : ι → A) (hc : Injective c)
    {i j k : ι} (h₀ : c 0 = foot i) (h₁ : c 1 = foot j)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) (hk : foot k = c t) :
    k ≠ i ∧ k ≠ j := by
  constructor
  · intro h
    subst k
    exact (ne_of_gt ht₀) (hc (hk.symm.trans h₀.symm))
  · intro h
    subst k
    exact (ne_of_lt ht₁) (hc (hk.symm.trans h₁.symm))

/-- Separate the actual trimmed arcs from the forbidden images, then use
the compact full sources to get relative closed embeddings. -/
theorem nativeWhitneyMiddleEdgeRoomsTarget_holds : nativeWhitneyMiddleEdgeRoomsTarget := by
  classical
  intro X ι _ _ S g R E i j Γ Δ hS hg hΓc hΔc hFiniteS hFiniteG
    hΓ₀ hΓ₁ hΔ₀ hΔ₁ hΓ hΔ hAvoid δ hδ _hδlt
  let J := Icc δ (1 - δ)
  let K := (S ∘ Γ) '' J
  let L := (g ∘ Δ) '' J
  let badA := g '' closedBall (0 : ℂ) R ∪ sphereDoubleImages S
  let badB := range S ∪ doublePointImages g (closedBall (0 : ℂ) R) ∪ g '' sphere (0 : ℂ) R
  have hTime (t : ℝ) (ht : t ∈ J) : 0 < t ∧ t < 1 :=
    ⟨lt_of_lt_of_le hδ ht.1, ht.2.trans_lt (by linarith)⟩
  have hFull (t : ℝ) (ht : t ∈ J) : t ∈ Icc (0 : ℝ) 1 :=
    ⟨(hTime t ht).1.le, (hTime t ht).2.le⟩
  have hUniqueS (t : ℝ) (ht : t ∈ J) (p : CellBoundary 3)
      (h : S (Γ t) = S p) : Γ t = p := by
    by_contra hne
    exact (hAvoid t (hFull t ht)).1 (Or.inl ⟨(Γ t, p), ⟨hne, h⟩, rfl⟩)
  have hUniqueG (t : ℝ) (ht : t ∈ J) (y : ℂ) (hy : y ∈ closedBall (0 : ℂ) R)
      (h : g (Δ t) = g y) : Δ t = y := by
    by_contra hne
    let a : closedBall (0 : ℂ) R := ⟨Δ t, ball_subset_closedBall (hAvoid t (hFull t ht)).2.1⟩
    let b : closedBall (0 : ℂ) R := ⟨y, hy⟩
    have hab : a ≠ b := fun e => hne (congrArg Subtype.val e)
    exact (hAvoid t (hFull t ht)).2.2
      ⟨a, Or.inl ⟨(a,b), ⟨hab,h⟩, rfl⟩, rfl⟩
  have hKA : K ⊆ badAᶜ := by
    rintro x ⟨t,ht,rfl⟩
    intro hx
    rcases hx with ⟨y,hy,he⟩ | ⟨p,⟨⟨a,b⟩,hab,hap⟩,he⟩
    · let h : expandedSphereHits S g R := ⟨(Γ t,⟨y,hy⟩),he.symm⟩
      let k := E.symm h
      have hFoot : (E k).val.1 = Γ t :=
        congrArg (fun z : expandedSphereHits S g R => z.val.1) (E.apply_symm_apply h)
      have hk := middle_label_ne_endpoints Γ (fun j => (E j).val.1) hΓ hΓ₀ hΓ₁
        (hTime t ht).1 (hTime t ht).2 hFoot
      exact (hAvoid t (hFull t ht)).1 (Or.inr ⟨k,hk,hFoot⟩)
    · have hpair : a ≠ b ∧ S a = S b := hab
      have hA : S (Γ t) = S a := he.symm.trans (congrArg S hap).symm
      have hB : S (Γ t) = S b := hA.trans hpair.2
      exact hpair.1 ((hUniqueS t ht a hA).symm.trans (hUniqueS t ht b hB))
  have hLB : L ⊆ badBᶜ := by
    rintro x ⟨t,ht,rfl⟩
    intro hx
    rcases hx with (⟨p,he⟩ | ⟨y,⟨⟨a,b⟩,hab,hay⟩,he⟩) | ⟨y,hy,he⟩
    · let q : closedBall (0 : ℂ) R :=
        ⟨Δ t, ball_subset_closedBall (hAvoid t (hFull t ht)).2.1⟩
      let h : expandedSphereHits S g R := ⟨(p,q),he⟩
      let k := E.symm h
      have hFoot : (E k).val.2 = q :=
        congrArg (fun z : expandedSphereHits S g R => z.val.2) (E.apply_symm_apply h)
      have hk := middle_label_ne_endpoints Δ (fun j => (E j).val.2.val) hΔ hΔ₀ hΔ₁
        (hTime t ht).1 (hTime t ht).2 (congrArg Subtype.val hFoot)
      exact (hAvoid t (hFull t ht)).2.2 ⟨q, Or.inr ⟨k,hk,hFoot⟩, rfl⟩
    · have hpair : a ∈ closedBall (0 : ℂ) R ∧ b ∈ closedBall (0 : ℂ) R ∧
          a ≠ b ∧ g a = g b := hab
      have hA : g (Δ t) = g a := he.symm.trans (congrArg g hay).symm
      have hB : g (Δ t) = g b := hA.trans hpair.2.2.2
      exact hpair.2.2.1 ((hUniqueG t ht a hpair.1 hA).symm.trans
        (hUniqueG t ht b hpair.2.1 hB))
    · have hy' := hUniqueG t ht y (sphere_subset_closedBall hy) he.symm
      have hInner := mem_ball.mp ((hAvoid t (hFull t ht)).2.1)
      rw [hy', mem_sphere.mp hy] at hInner
      exact (lt_irrefl R) hInner
  have hK : IsCompact K := isCompact_Icc.image (hS.comp hΓc)
  have hL : IsCompact L := isCompact_Icc.image (hg.comp hΔc)
  have hKL : Disjoint K L := Set.disjoint_left.mpr (by
    intro x hx hy
    rcases hy with ⟨t,ht,rfl⟩
    exact hKA hx (Or.inl ⟨Δ t,ball_subset_closedBall (hAvoid t (hFull t ht)).2.1,rfl⟩))
  obtain ⟨U₀,V₀,hU₀,hV₀,hKU₀,hLV₀,hDisjoint⟩ :=
    SeparatedNhds.of_isCompact_isCompact_isClosed hK hL hL.isClosed hKL
  have hBadA : IsClosed badA :=
    ((isCompact_closedBall (0 : ℂ) R).image hg).isClosed.union
      ((hFiniteS.image Prod.fst).image S).isClosed
  have hBadB : IsClosed badB :=
    ((isCompact_range hS).isClosed.union hFiniteG.isClosed).union
      ((isCompact_sphere (0 : ℂ) R).image hg).isClosed
  let U := U₀ ∩ badAᶜ
  let V := V₀ ∩ badBᶜ
  have hU : Disjoint U badA := Set.disjoint_left.mpr (fun _ hx hy => hx.2 hy)
  have hV : Disjoint V badB := Set.disjoint_left.mpr (fun _ hx hy => hx.2 hy)
  have hUinj : Injective (U.restrictPreimage S) := by
    intro a b hEq
    apply Subtype.ext
    by_contra hne
    have h : S a.val = S b.val := congrArg Subtype.val hEq
    exact Set.disjoint_left.mp hU a.property
      (Or.inr ⟨a.val,⟨(a.val,b.val),⟨hne,h⟩,rfl⟩,rfl⟩)
  let gDisk : closedBall (0 : ℂ) R → X := fun y => g y.val
  have hgDisk : Continuous gDisk := hg.comp continuous_subtype_val
  have hVinj : Injective (V.restrictPreimage gDisk) := by
    intro a b hEq
    apply Subtype.ext
    apply Subtype.ext
    by_contra hne
    have h : g a.val.val = g b.val.val := congrArg Subtype.val hEq
    exact Set.disjoint_left.mp hV a.property
      (Or.inl (Or.inr
        ⟨a.val.val,⟨(a.val.val,b.val.val),⟨a.val.property,b.val.property,hne,h⟩,rfl⟩,rfl⟩))
  refine ⟨U,V,hU₀.inter hBadA.isOpen_compl,hV₀.inter hBadB.isOpen_compl,
    hDisjoint.mono inter_subset_left inter_subset_left,fun _ hx => ⟨hKU₀ hx,hKA hx⟩,
    fun _ hx => ⟨hLV₀ hx,hLB hx⟩,hU,hV,?_,?_⟩
  · exact IsClosedEmbedding.of_continuous_injective_isClosedMap hS.restrictPreimage hUinj
      (hS.isClosedMap.restrictPreimage U)
  · exact IsClosedEmbedding.of_continuous_injective_isClosedMap hgDisk.restrictPreimage hVinj
      (hgDisk.isClosedMap.restrictPreimage V)

end Poincare4D.ActualNativeWhitneyMiddleEdgeRooms
#print axioms Poincare4D.ActualNativeWhitneyMiddleEdgeRooms.nativeWhitneyMiddleEdgeRoomsTarget_holds
